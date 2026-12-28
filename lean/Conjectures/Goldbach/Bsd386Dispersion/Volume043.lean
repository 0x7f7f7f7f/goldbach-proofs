import Conjectures.Goldbach.Bsd386Dispersion.Volume034
import Conjectures.Goldbach.Bsd386Dispersion.Volume035
import Conjectures.Goldbach.Bsd386Dispersion.Volume040
import Mathlib.CategoryTheory.Abelian.ShortExact
import Mathlib.CategoryTheory.Abelian.Exact
import Mathlib.CategoryTheory.Limits.Preserves.Opposites
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.CategoryTheory.Monoidal.Preadditive
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.RepresentationTheory.Basic
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.Topology.Algebra.Module.Compact
import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.Algebra.CharZero.Defs
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
/- Adapted openai/math@0364b3e06d1c3b91010358658966a9ae79491f15 BSD, Apache-2.0.
Revised proofs, terms, names and dependencies. Source and licence in Bsd386Dispersion.
-/
noncomputable section
namespace CurveBSD.BSD.Common
namespace FrameGrid
variable {R S:Type} [CommRing R] [CommRing S]
 {A B A' B':Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup A'] [AddCommGroup B']
namespace Triv
structure E (R:Type) [CommRing R] (A B:Type) where
 x:A
 y:B
 z:Rˣ
lemma E.ext {R:Type} [CommRing R] {A B:Type} {a₁ a₂:E R A B}
  (h1:a₁.x=a₂.x) (h2:a₁.y=a₂.y) (h3:a₁.z=a₂.z):a₁=a₂:=by
 cases a₁
 cases a₂
 simp only [E.mk.injEq]
 exact ⟨h1,h2,h3⟩
instance:SMul Rˣ (E R A B):=⟨fun r e => ⟨e.x,e.y,r*e.z⟩⟩
instance:MulAction Rˣ (E R A B) where
 one_smul _:=E.ext rfl rfl (one_mul _)
 mul_smul _ _ _:=E.ext rfl rfl (mul_assoc ..)
def horiz:Side (@E.y R _ A B) E.x where
 add e f:=⟨e.x+f.x,e.y,e.z*f.z⟩
 zero b:=⟨0,b,1⟩
 neg e:=⟨-e.x,e.y,e.z⁻¹⟩
 idx_add _:=rfl
 idx_neg _:=rfl
 idx_zero _:=rfl
 proj_add _:=rfl
 assoc _ _:=E.ext (add_assoc ..) rfl (mul_assoc ..)
 comm h:=E.ext (add_comm ..) h (mul_comm ..)
 rightIdentity _:=E.ext (add_zero _) rfl (mul_one _)
 rightInverse _:=E.ext (add_neg_cancel _) rfl (mul_inv_cancel _)
def vert:Side (@E.x R _ A B) E.y where
 add e f:=⟨e.x,e.y+f.y,e.z*f.z⟩
 zero a:=⟨a,0,1⟩
 neg e:=⟨e.x,-e.y,e.z⁻¹⟩
 idx_add _:=rfl
 idx_neg _:=rfl
 idx_zero _:=rfl
 proj_add _:=rfl
 assoc _ _:=E.ext rfl (add_assoc ..) (mul_assoc ..)
 comm h:=E.ext h (add_comm ..) (mul_comm ..)
 rightIdentity _:=E.ext rfl (add_zero _) (mul_one _)
 rightInverse _:=E.ext rfl (add_neg_cancel _) (mul_inv_cancel _)
end Triv
abbrev trivial (R:Type) [CommRing R] (A B:Type) [AddCommGroup A] [AddCommGroup B]:
  FrameGrid R A B where
 E:=Triv.E R A B
 fst:=Triv.E.x
 snd:=Triv.E.y
 h:=Triv.horiz
 v:=Triv.vert
 interchange _ _ _ _:=Triv.E.ext rfl rfl (mul_mul_mul_comm ..)
 fst_smul _ _:=rfl
 snd_smul _ _:=rfl
 torsor {e f} h h':=by
  refine ⟨e.z/f.z,Triv.E.ext h.symm h'.symm (div_mul_cancel ..), ?_⟩
  exact fun r hr => (eq_div_iff_mul_eq' ..).mpr (congrArg Triv.E.z hr)
 smul_h _ _ _ _:=Triv.E.ext rfl rfl (mul_assoc ..).symm
 smul_v _ _ _ _:=Triv.E.ext rfl rfl (mul_assoc ..).symm
end FrameGrid
namespace LineMod.Frame
def oneEquiv (R:Type) [CommRing R]:Rˣ ≃ Frame (1:LineMod R) where
 toFun z:=z•o
 invFun x:=x.ratio o
 left_inv _:=((eq_ratio_iff ..).mpr rfl).symm
 right_inv _:=ratio_smul ..
@[simp] theorem val_oneEquiv {R:Type} [CommRing R] (r:Rˣ):
  (oneEquiv R r).val=(r:R):=mul_one _
end LineMod.Frame
end CurveBSD.BSD.Common
section
open CategoryTheory
open CurveBSD CategoryTheory CategoryTheory.Subobject
namespace CurveBSD.CategoryTheory.Subobject
open CurveBSD
open CategoryTheory CategoryTheory.Subobject
open Limits Opposite
open BSD.SharedCat
variable {C D:Type*} [Category* C] [Abelian C] [Category* D] [Abelian D]
variable {X Y:C} {X' Y':Cᵒᵖ}
def opp (S:Subobject X):Subobject (op X):=kernelSubobject S.arrow.op
def unopp (S:Subobject X'):Subobject X'.unop:=kernelSubobject S.arrow.unop
lemma le_opp {S:Subobject X} {T:Subobject (op X)}:T≤S.opp ↔ S≤T.unopp:=by
 rw [opp,unopp,le_kernel_iff,le_kernel_iff]
 exact Quiver.Hom.unop_inj.eq_iff.symm
lemma le_unopp {S:Subobject X'} {T:Subobject X'.unop}:T≤S.unopp ↔ S≤T.opp:=
 le_opp.symm
lemma opp_image (f:X ⟶ Y):(imageSubobject f).opp=kernelSubobject f.op:=by
 refine eq_of_forall_le_iff fun S => ?_
 rw [le_opp,unopp,image_le_kernel_iff,le_kernel_iff]
 exact Quiver.Hom.unop_inj.eq_iff
lemma unopp_image (f:X' ⟶ Y'):(imageSubobject f).unopp=kernelSubobject f.unop:=by
 refine eq_of_forall_le_iff fun S => ?_
 rw [le_unopp,opp,image_le_kernel_iff,le_kernel_iff]
 exact Quiver.Hom.op_inj.eq_iff
lemma opp_as_image (S:Subobject X):S.opp=imageSubobject S.proj.op:=
 ((ShortComplex.exact_iff_image_eq_kernel _).mp S.subSC_shortExact.op.exact).symm
lemma unopp_as_image (S:Subobject X'):S.unopp=imageSubobject S.proj.unop:=
 ((ShortComplex.exact_iff_image_eq_kernel _).mp S.subSC_shortExact.unop.exact).symm
@[simp] lemma unopp_opp (S:Subobject X):S.opp.unopp=S:=by
 rw [opp_as_image,unopp_image,Quiver.Hom.unop_op,kernel_proj]
@[simp] lemma opp_unopp (S:Subobject X'):S.unopp.opp=S:=by
 rw [unopp_as_image,opp_image,Quiver.Hom.op_unop,kernel_proj]
lemma opp_injective:Function.Injective (opp (X:=X)):=
 Function.LeftInverse.injective unopp_opp
@[simp] lemma opp_inj {S T:Subobject X}:S.opp=T.opp ↔ S=T:=
 opp_injective.eq_iff
@[simp] lemma opp_le_opp {S T:Subobject X}:S.opp≤T.opp ↔ T≤S:=by
 rw [le_opp,unopp_opp]
lemma opp_le {S:Subobject X} {T:Subobject (op X)}:S.opp≤T ↔ T.unopp≤S:=by
 symm
 rw [← opp_le_opp,opp_unopp]
def oppOrderIso (X:C):Subobject X ≃o (Subobject (op X))ᵒᵈ where
 toFun:=opp
 invFun:=unopp
 left_inv:=unopp_opp
 right_inv:=opp_unopp
 map_rel_iff':=opp_le_opp
lemma unopp_injective:Function.Injective (unopp (X':=X')):=
 Function.LeftInverse.injective opp_unopp
@[simp] lemma unopp_inj {S T:Subobject X'}:S.unopp=T.unopp ↔ S=T:=
 unopp_injective.eq_iff
@[simp] lemma unopp_le_unopp {S T:Subobject X'}:S.unopp≤T.unopp ↔ T≤S:=by
 rw [le_unopp,opp_unopp]
def unoppOrderIso (X':Cᵒᵖ):Subobject X' ≃o (Subobject (unop X'))ᵒᵈ where
 toFun:=unopp
 invFun:=opp
 left_inv:=opp_unopp
 right_inv:=unopp_opp
 map_rel_iff':=unopp_le_unopp
instance [SubobjectComplete C]:SubobjectComplete Cᵒᵖ where
 exists_isLUB s:=by
  obtain ⟨T,hT⟩:=SubobjectComplete.exists_isGLB (unopp '' s)
  refine ⟨T.opp,fun S hS => ?_,fun S hS => ?_⟩
  · exact le_opp.mpr (hT.1 ⟨_,hS,rfl⟩)
  · apply opp_le.mpr
    refine hT.2 ?_
    rintro _ ⟨W,hW,rfl⟩
    exact unopp_le_unopp.mpr (hS hW)
@[simp] lemma opp_bot:(⊥:Subobject X).opp=⊤:=(oppOrderIso X).map_bot
@[simp] lemma opp_top:(⊤:Subobject X).opp=⊥:=(oppOrderIso X).map_top
@[simp] lemma unopp_bot:(⊥:Subobject X').unopp=⊤:=(unoppOrderIso X').map_bot
@[simp] lemma unopp_top:(⊤:Subobject X').unopp=⊥:=(unoppOrderIso X').map_top
lemma opp_kernel (f:X ⟶ Y):(kernelSubobject f).opp=imageSubobject f.op:=
 unopp_injective (by rw [unopp_opp,unopp_image,Quiver.Hom.unop_op])
lemma opp_push (f:X ⟶ Y) (S:Subobject X):
  (S.push f).opp=S.opp.pull f.op:=by
 rw [push,opp_image,op_comp,kernel_comp]
 rfl
lemma opp_pull (f:X ⟶ Y) (S:Subobject Y):
  (S.pull f).opp=S.opp.push f.op:=by
 rw [opp_as_image S, ← image_comp, ← op_comp, ← opp_kernel,kernel_comp,kernel_proj]
lemma opp_as_mk (S:Subobject X):S.opp=mk S.proj.op:=by
 rw [opp_as_image,imageSubobject_mono]
def isoOpp (S:Subobject X):op S.quot ≅ S.opp:=
 isoOfMkEq _ _ S.opp_as_mk.symm
@[simp]
lemma isoOpp_arrow (S:Subobject X):S.isoOpp.hom ≫ S.opp.arrow=S.proj.op:=by
 simp [isoOpp]
@[simp] lemma isoOpp_arrow_assoc (S:Subobject X)
  {BXZ} (BXw:_ ⟶ BXZ):
  S.isoOpp.hom ≫ S.opp.arrow ≫ BXw=S.proj.op ≫ BXw:=by
 apply BX.Follow.one
 apply isoOpp_arrow <;> assumption
lemma unopp_push (f:X' ⟶ Y') (S:Subobject X'):
  (S.push f).unopp=S.unopp.pull f.unop:=by
 rw [push,unopp_image,unop_comp,kernel_comp]
 rfl
lemma unopp_as_mk (S:Subobject X'):S.unopp=mk S.proj.unop:=by
 rw [unopp_as_image,imageSubobject_mono]
def isoUnopp (S:Subobject X'):unop S.quot ≅ S.unopp:=
 isoOfMkEq _ _ S.unopp_as_mk.symm
@[simp]
lemma isoUnopp_arrow (S:Subobject X'):S.isoUnopp.hom ≫ S.unopp.arrow=S.proj.unop:=by
 simp [isoUnopp]
@[simp] lemma isoUnopp_arrow_assoc (S:Subobject X')
  {BXZ} (BXw:_ ⟶ BXZ):
  S.isoUnopp.hom ≫ S.unopp.arrow ≫ BXw=S.proj.unop ≫ BXw:=by
 apply BX.Follow.one
 apply isoUnopp_arrow <;> assumption
end CurveBSD.CategoryTheory.Subobject
end
section
universe v u
open CategoryTheory
open CurveBSD CategoryTheory CategoryTheory.Subobject
namespace CurveBSD.CategoryTheory.Subobject
open CurveBSD
open CategoryTheory CategoryTheory.Subobject
open Limits Category Preadditive
variable {C:Type u} [Category.{v} C] [Abelian C]
variable {X Y Z W:C} {f f':X ⟶ Y} {g:Y ⟶ Z}
variable {S S':Subobject X} {T T':Subobject Y} {U:Subobject Z}
def MapsTo (f:X ⟶ Y) (S:Subobject X) (T:Subobject Y):Prop:=S.push f≤T
lemma mapsTo_iff_le_pull:MapsTo f S T ↔ S≤T.pull f:=push_le_iff_le_pull
lemma mapsTo_iff_factors:MapsTo f S T ↔ T.Factors (S.arrow ≫ f):=image_le_iff
lemma mapsTo_iff_zero:MapsTo f S T ↔ S.arrow ≫ f ≫ T.proj=0:=push_le_iff
namespace MapsTo
lemma push_le (h:MapsTo f S T):S.push f≤T:=h
lemma le_pull (h:MapsTo f S T):S≤T.pull f:=mapsTo_iff_le_pull.mp h
lemma factors (h:MapsTo f S T):T.Factors (S.arrow ≫ f):=mapsTo_iff_factors.mp h
lemma condition (h:MapsTo f S T):S.arrow ≫ f ≫ T.proj=0:=mapsTo_iff_zero.mp h
lemma condition_assoc (h:MapsTo f S T)
  {BXZ} (BXw:_ ⟶ BXZ):
  S.arrow ≫ f ≫ T.proj ≫ BXw=0 ≫ BXw:=by
 have bxDiagram:S.arrow ≫ f ≫ T.proj=0:=by
  apply condition <;> assumption
 simpa only [Category.assoc,Category.id_comp,Category.comp_id] using eq_whisker bxDiagram BXw
lemma mono_left (h:MapsTo f S T) (hs:S'≤S):MapsTo f S' T:=
 mapsTo_iff_le_pull.mpr (hs.trans h.le_pull)
lemma mono_right (h:MapsTo f S T) (ht:T≤T'):MapsTo f S T':=
 h.push_le.trans ht
lemma push (f:X ⟶ Y) (S:Subobject X):MapsTo f S (S.push f):=le_rfl
lemma pull (f:X ⟶ Y) (T:Subobject Y):MapsTo f (T.pull f) T:=push_pull_le f T
lemma id_iff:MapsTo (𝟙 X) S S' ↔ S≤S':=by rw [MapsTo,push_id]
lemma id (S:Subobject X):MapsTo (𝟙 X) S S:=id_iff.mpr le_rfl
lemma of_le (h:S≤S'):MapsTo (𝟙 X) S S':=id_iff.mpr h
lemma zero (S:Subobject X) (T:Subobject Y):MapsTo 0 S T:=by simp [MapsTo]
lemma top (f:X ⟶ Y) (S:Subobject X):MapsTo f S ⊤:=le_top
lemma bot (f:X ⟶ Y) (T:Subobject Y):MapsTo f ⊥ T:=mapsTo_iff_le_pull.mpr bot_le
lemma comp_push:MapsTo (f ≫ g) S U ↔ MapsTo g (S.push f) U:=by
 simp only [MapsTo,push_comp]
lemma comp_pull:MapsTo (f ≫ g) S U ↔ MapsTo f S (U.pull g):=by
 simp only [mapsTo_iff_le_pull,pull_comp]
lemma comp (h:MapsTo f S T) (k:MapsTo g T U):MapsTo (f ≫ g) S U:=
 comp_push.mpr (k.mono_left h.push_le)
lemma sq_push (h:MapsTo f S T) {l:X ⟶ W} {b:W ⟶ Z} (e:f ≫ g=l ≫ b):
  MapsTo b (S.push l) (T.push g):=by
 rw [← comp_push, ← e]
 exact h.comp (push _ _)
lemma add (h:MapsTo f S T) (k:MapsTo f' S T):MapsTo (f+f') S T:=
 (push_add_le _ _ _).trans (sup_le h k)
lemma neg (h:MapsTo f S T):MapsTo (-f) S T:=by
 rwa [MapsTo,push_neg]
lemma sub (h:MapsTo f S T) (k:MapsTo f' S T):MapsTo (f-f') S T:=by
 rw [sub_eq_add_neg]
 exact h.add k.neg
lemma sup_left_iff:MapsTo f (S⊔S') T ↔ MapsTo f S T∧MapsTo f S' T:=by
 simp [mapsTo_iff_le_pull]
lemma sup (h:MapsTo f S T) (k:MapsTo f S' T'):MapsTo f (S⊔S') (T⊔T'):=
 sup_left_iff.mpr ⟨h.mono_right le_sup_left,k.mono_right le_sup_right⟩
lemma inf_right_iff:MapsTo f S (T⊓T') ↔ MapsTo f S T∧MapsTo f S T':=by
 simp [MapsTo]
lemma inf (h:MapsTo f S T) (k:MapsTo f S' T'):MapsTo f (S⊓S') (T⊓T'):=
 inf_right_iff.mpr ⟨h.mono_left inf_le_left,k.mono_left inf_le_right⟩
section
variable [BSD.SharedCat.SubobjectComplete C] {ι:Sort*}
 {s:ι → Subobject X} {t:ι → Subobject Y}
end
def restrict (h:MapsTo f S T):(S:C) ⟶ (T:C):=T.factorThru _ h.factors
@[simp]
lemma restrict_arrow (h:MapsTo f S T):h.restrict ≫ T.arrow=S.arrow ≫ f:=
 T.factorThru_arrow _ _
@[simp] lemma restrict_arrow_assoc (h:MapsTo f S T)
  {BXZ} (BXw:_ ⟶ BXZ):
  h.restrict ≫ T.arrow ≫ BXw=S.arrow ≫ f ≫ BXw:=by
 apply BX.Follow.two
 apply restrict_arrow <;> assumption
def quot (h:MapsTo f S T):S.quot ⟶ T.quot:=
 cokernel.desc S.arrow _ h.condition
@[simp]
lemma proj_quot (h:MapsTo f S T):S.proj ≫ h.quot=f ≫ T.proj:=
 cokernel.π_desc _ _ _
@[simp] lemma proj_quot_assoc (h:MapsTo f S T)
  {BXZ} (BXw:_ ⟶ BXZ):
  S.proj ≫ h.quot ≫ BXw=f ≫ T.proj ≫ BXw:=by
 apply BX.Follow.two
 apply proj_quot <;> assumption
lemma restrict_comp (h:MapsTo f S T) (k:MapsTo g T U):
  (h.comp k).restrict=h.restrict ≫ k.restrict:=by
 simp [← cancel_mono U.arrow]
lemma restrict_comp_assoc (h:MapsTo f S T) (k:MapsTo g T U)
  {BXZ} (BXw:_ ⟶ BXZ):
  (h.comp k).restrict ≫ BXw=h.restrict ≫ k.restrict ≫ BXw:=by
 symm
 apply BX.Follow.one
 symm
 apply restrict_comp <;> assumption
lemma quot_comp (h:MapsTo f S T) (k:MapsTo g T U):
  (h.comp k).quot=h.quot ≫ k.quot:=by
 simp [← cancel_epi S.proj]
lemma quot_comp_assoc (h:MapsTo f S T) (k:MapsTo g T U)
  {BXZ} (BXw:_ ⟶ BXZ):
  (h.comp k).quot ≫ BXw=h.quot ≫ k.quot ≫ BXw:=by
 symm
 apply BX.Follow.one
 symm
 apply quot_comp <;> assumption
@[simp]
lemma restrict_id (S:Subobject X):(id S).restrict=𝟙 _:=by
 simp [← cancel_mono S.arrow]
@[simp]
lemma quot_id (S:Subobject X):(id S).quot=𝟙 _:=by
 simp [← cancel_epi S.proj]
instance (h:MapsTo f S T) [Mono f]:Mono h.restrict:=
 mono_of_mono_fac h.restrict_arrow
instance (h:MapsTo f S T) [Epi f]:Epi h.quot:=
 epi_of_epi_fac h.proj_quot
end MapsTo
end CurveBSD.CategoryTheory.Subobject
end
end
section
universe v v' v'' u u' u''
open CategoryTheory
open CurveBSD CategoryTheory
namespace CurveBSD.BSD.SharedCat
open CurveBSD
open CategoryTheory CategoryTheory Limits
variable {R:Type u} {A:Type u'} {B:Type u''}
 [Category.{v} R] [Category.{v'} A] [Abelian A] [Category.{v''} B] [Abelian B]
structure CutMap (F:R ⥤ A) (G:R ⥤ B) where
 map {X:R}:Subobject (F.obj X) → Subobject (G.obj X)
 bot (X:R):map (X:=X) ⊥=⊥
 top (X:R):map (X:=X) ⊤=⊤
 sup {X:R} (a b:Subobject (F.obj X)):map (a⊔b)=map a⊔map b
 inf {X:R} (a b:Subobject (F.obj X)):map (a⊓b)=map a⊓map b
 maps {X Y:R} {f:X ⟶ Y} {a b}:Subobject.MapsTo (F.map f) a b →
  Subobject.MapsTo (G.map f) (map a) (map b)
namespace CutMap
variable [Preadditive R] {F:R ⥤ A} {G:R ⥤ B} [F.Additive] [G.Additive]
 (φ:CutMap F G) {X Y:R}
lemma push_section {i:X ⟶ Y} {r:Y ⟶ X} (h:i ≫ r=𝟙 X)
  (a:Subobject (F.obj X)):
  φ.map (a.push (F.map i))=(φ.map a).push (G.map i):=by
 set b:=a.push (F.map i)
 refine le_antisymm ?_ (φ.maps (.push _ _)).push_le
 let k:=𝟙 Y-r ≫ i
 have ik:i ≫ k=0:=by simp [k,BX.Follow.cancel h]
 have hk:Subobject.MapsTo (F.map k) b ⊥:=by
  apply Subobject.MapsTo.comp_push.mp
  rw [← F.map_comp,ik,F.map_zero]
  exact .zero ..
 have hr:Subobject.MapsTo (F.map r) b a:=
  Subobject.MapsTo.comp_push.mp (by rw [← F.map_comp,h,F.map_id]; exact .id _)
 have hk':=φ.maps hk
 rw [φ.bot] at hk'
 apply Subobject.MapsTo.id_iff.mp
 have e:r ≫ i+k=𝟙 Y:=by simp [k]
 rw [← G.map_id, ← e,G.map_add,G.map_comp]
 exact ((φ.maps hr).comp (.push ..)).add (hk'.mono_right bot_le)
lemma pull_retraction {i:X ⟶ Y} {r:Y ⟶ X} (h:i ≫ r=𝟙 X)
  (a:Subobject (F.obj X)):
  φ.map (a.pull (F.map r))=(φ.map a).pull (G.map r):=by
 set b:=a.pull (F.map r)
 refine le_antisymm (φ.maps (.pull _ _)).le_pull ?_
 let k:=𝟙 Y-r ≫ i
 have kr:k ≫ r=0:=by simp [k,h]
 have hk:Subobject.MapsTo (F.map k) ⊤ b:=
  Subobject.MapsTo.comp_pull.mp (by rw [← F.map_comp,kr,F.map_zero]; exact .zero ..)
 have hi:Subobject.MapsTo (F.map i) a b:=
  Subobject.MapsTo.comp_pull.mp (by rw [← F.map_comp,h,F.map_id]; exact .id _)
 have hk':=φ.maps hk
 rw [φ.top] at hk'
 apply Subobject.MapsTo.id_iff.mp
 have e:r ≫ i+k=𝟙 Y:=by simp [k]
 rw [← G.map_id, ← e,G.map_add,G.map_comp]
 exact (Subobject.MapsTo.comp (.pull ..) (φ.maps hi)).add (hk'.mono_left le_top)
lemma push_retraction {i:X ⟶ Y} {r:Y ⟶ X} (h:i ≫ r=𝟙 X)
  (b:Subobject (F.obj Y)):
  φ.map (b.push (F.map r))=(φ.map b).push (G.map r):=by
 have e:G.map i ≫ G.map r=𝟙 _:=by rw [← G.map_comp,h,G.map_id]
 have:Epi (G.map r):=epi_of_epi_fac e
 apply Subobject.pull_injective (G.map r)
 rw [← φ.pull_retraction h,Subobject.pull_push,Subobject.pull_push,
  φ.sup, ← Subobject.pull_bot,φ.pull_retraction h,φ.bot,Subobject.pull_bot]
lemma pull_section {i:X ⟶ Y} {r:Y ⟶ X} (h:i ≫ r=𝟙 X)
  (b:Subobject (F.obj Y)):
  φ.map (b.pull (F.map i))=(φ.map b).pull (G.map i):=by
 have e:G.map i ≫ G.map r=𝟙 _:=by rw [← G.map_comp,h,G.map_id]
 have:Mono (G.map i):=mono_of_mono_fac e
 apply Subobject.push_injective (G.map i)
 rw [← φ.push_section h,Subobject.push_pull,Subobject.push_pull,
  φ.inf, ← Subobject.push_top,φ.push_section h,φ.top,Subobject.push_top]
variable [HasBinaryBiproducts R]
lemma push (f:X ⟶ Y) (a:Subobject (F.obj X)):
  φ.map (a.push (F.map f))=(φ.map a).push (G.map f):=by
 rw [← biprod.lift_snd (𝟙 X) f,F.map_comp,G.map_comp,
  Subobject.push_comp,Subobject.push_comp,φ.push_retraction biprod.inr_snd,
  φ.push_section (biprod.lift_fst ..)]
lemma pull (f:X ⟶ Y) (b:Subobject (F.obj Y)):
  φ.map (b.pull (F.map f))=(φ.map b).pull (G.map f):=by
 rw [← biprod.lift_snd (𝟙 X) f,F.map_comp,G.map_comp,
  Subobject.pull_comp,Subobject.pull_comp,φ.pull_section (biprod.lift_fst ..),
  φ.pull_retraction biprod.inr_snd]
lemma kernel (f:X ⟶ Y):
  φ.map (kernelSubobject (F.map f))=kernelSubobject (G.map f):=by
 rw [← Subobject.pull_bot,φ.pull,φ.bot,Subobject.pull_bot]
end CutMap
end CurveBSD.BSD.SharedCat
end
noncomputable section
section
universe u
open CategoryTheory
open CurveBSD CategoryTheory
namespace CurveBSD.BSD.H.Bundles
open CurveBSD
open CategoryTheory CategoryTheory Limits MonoidalCategory BraidedCategory
open SharedCat
variable {R A:Type u}
 [SmallCategory R] [MonoidalCategory R] [SymmetricCategory R]
 [SmallCategory A] [Abelian A]
 {F:R ⥤ A}
 {X Y Z X' Y' Z':R}
structure Cyl (F:R ⥤ A) where
 left {X:R} (Y:R):Subobject (F.obj X) → Subobject (F.obj (X ⊗ Y))
 left_bot (X Y:R):left (X:=X) Y ⊥=⊥
 left_top (X Y:R):left (X:=X) Y ⊤=⊤
 left_inf {X:R} (Y:R) (a b:Subobject (F.obj X)):
  left Y (a⊓b)=left Y a⊓left Y b
 left_sup {X:R} (Y:R) (a b:Subobject (F.obj X)):
  left Y (a⊔b)=left Y a⊔left Y b
 left_maps {X Y X' Y':R} {f:X ⟶ X'} (g:Y ⟶ Y') {a b}:
  Subobject.MapsTo (F.map f) a b →
  Subobject.MapsTo (F.map (f ⊗ₘ g)) (left Y a) (left Y' b)
 left_unit {X:R} (a:Subobject (F.obj X)):
  (left (𝟙_ R) a).push (F.map (ρ_ X).hom)=a
 left_assoc {X:R} (Y Z:R) (a:Subobject (F.obj X)):
  (left Z (left Y a)).push (F.map (α_ X Y Z).hom)=left (Y ⊗ Z) a
namespace Cyl
variable (c:Cyl F)
@[simp] theorem rewrite1657L54p1:BsdAux.TypeOf (@left_bot) := @left_bot
@[simp] theorem rewrite1657L54p2:BsdAux.TypeOf (@left_top) := @left_top
omit [SymmetricCategory R] in
lemma left_mono (Y:R):Monotone (c.left (X:=X) Y):=fun _ _ h ↦
 inf_eq_left.mp (by rw [← left_inf,inf_of_le_left h])
omit [SymmetricCategory R] in
lemma left_iso (f:X ⟶ X') [IsIso f] (g:Y ⟶ Y') [IsIso g] (a:Subobject (F.obj X)):
  (c.left Y a).push (F.map (f ⊗ₘ g))=c.left Y' (a.push (F.map f)):=by
 apply le_antisymm (c.left_maps g (.push _ _)).push_le
 have hinv:Subobject.MapsTo (F.map (inv f)) (a.push (F.map f)) a:=
  Subobject.MapsTo.comp_push.mp (by rw [← F.map_comp,IsIso.hom_inv_id,F.map_id]; exact .id a)
 have le:=Subobject.push_mono (f:=F.map (f ⊗ₘ g)) (c.left_maps (inv g) hinv).push_le
 rwa [← Subobject.push_comp, ← F.map_comp,tensorHom_comp_tensorHom,IsIso.inv_hom_id,
  IsIso.inv_hom_id,tensorHom_id,id_whiskerRight,F.map_id,Subobject.push_id] at le
omit [SymmetricCategory R] in
lemma left_iso_whiskerLeft (g:Y ⟶ Y') [IsIso g] (a:Subobject (F.obj X)):
  (c.left Y a).push (F.map (X ◁ g))=c.left Y' a:=by
 simpa using c.left_iso (𝟙 X) g a
omit [SymmetricCategory R] in
lemma left_iso_whiskerRight (f:X ⟶ X') [IsIso f] (Y:R) (a:Subobject (F.obj X)):
  (c.left Y a).push (F.map (f ▷ Y))=c.left Y (a.push (F.map f)):=by
 simpa using c.left_iso f (𝟙 Y) a
def right (X:R) (b:Subobject (F.obj Y)):Subobject (F.obj (X ⊗ Y)):=
 (c.left X b).push (F.map (β_ Y X).hom)
lemma left_braid (Y:R) (a:Subobject (F.obj X)):
  (c.left Y a).push (F.map (β_ X Y).hom)=c.right Y a:=rfl
lemma right_braid (X:R) (b:Subobject (F.obj Y)):
  (c.right X b).push (F.map (β_ X Y).hom)=c.left X b:=by
 rw [right, ← Subobject.push_comp, ← F.map_comp,SymmetricCategory.symmetry,F.map_id,
  Subobject.push_id]
@[simp]
lemma right_bot (X Y:R):c.right (Y:=Y) X ⊥=⊥:=by simp [right]
@[simp]
lemma right_top (X Y:R):c.right (Y:=Y) X ⊤=⊤:=by
 rw [right,left_top,Subobject.push_top,Subobject.image_eq_top_iff]
 infer_instance
lemma right_inf (X:R) (a b:Subobject (F.obj Y)):
  c.right X (a⊓b)=c.right X a⊓c.right X b:=by
 simp only [right,left_inf,Subobject.push_inf]
lemma right_sup (X:R) (a b:Subobject (F.obj Y)):
  c.right X (a⊔b)=c.right X a⊔c.right X b:=by
 simp only [right,left_sup,Subobject.push_sup]
lemma right_mono (X:R):Monotone (c.right (Y:=Y) X):=fun _ _ h ↦
 inf_eq_left.mp (by rw [← right_inf,inf_of_le_left h])
lemma right_maps (f:X ⟶ X') {g:Y ⟶ Y'} {a b} (h:Subobject.MapsTo (F.map g) a b):
  Subobject.MapsTo (F.map (f ⊗ₘ g)) (c.right X a) (c.right X' b):=
 (c.left_maps f h).sq_push (by rw [← F.map_comp, ← F.map_comp,braiding_naturality])
lemma right_iso (f:X ⟶ X') [IsIso f] (g:Y ⟶ Y') [IsIso g] (b:Subobject (F.obj Y)):
  (c.right X b).push (F.map (f ⊗ₘ g))=c.right X' (b.push (F.map g)):=by
 rw [right, ← Subobject.push_comp, ← F.map_comp, ← braiding_naturality,F.map_comp,
  Subobject.push_comp,left_iso,right]
lemma right_iso_whiskerLeft (X:R) (g:Y ⟶ Y') [IsIso g] (b:Subobject (F.obj Y)):
  (c.right X b).push (F.map (X ◁ g))=c.right X (b.push (F.map g)):=by
 simpa using c.right_iso (𝟙 X) g b
lemma right_unit (a:Subobject (F.obj X)):
  (c.right (𝟙_ R) a).push (F.map (λ_ X).hom)=a:=by
 rw [right, ← Subobject.push_comp, ← F.map_comp,braiding_leftUnitor,left_unit]
omit [SymmetricCategory R] in
lemma left_assoc_inv (Y Z:R) (a:Subobject (F.obj X)):
  (c.left (Y ⊗ Z) a).push (F.map (α_ X Y Z).inv)=c.left Z (c.left Y a):=by
 rw [← left_assoc, ← Subobject.push_comp, ← F.map_comp,Iso.hom_inv_id,F.map_id,
  Subobject.push_id]
lemma middle_assoc (X Z:R) (b:Subobject (F.obj Y)):
  (c.left Z (c.right X b)).push (F.map (α_ X Y Z).hom)=c.right X (c.left Z b):=by
 rw [← left_braid c _ (c.left ..),braiding_tensor_left_hom]
 simp only [Functor.map_comp,Subobject.push_comp]
 rw [left_assoc,left_iso_whiskerLeft,left_assoc_inv,left_iso_whiskerRight,left_braid]
lemma right_assoc (X Y:R) (d:Subobject (F.obj Z)):
  (c.right (X ⊗ Y) d).push (F.map (α_ X Y Z).hom)=c.right X (c.right Y d):=by
 rw [right,braiding_tensor_right_hom]
 simp only [Functor.map_comp,Subobject.push_comp]
 rw [left_assoc_inv,left_iso_whiskerRight,left_braid,middle_assoc,right_iso_whiskerLeft,
  left_braid, ← Subobject.push_comp, ← F.map_comp,Iso.inv_hom_id,F.map_id,Subobject.push_id]
def rect (a:Subobject (F.obj X)) (b:Subobject (F.obj Y)):
  Subobject (F.obj (X ⊗ Y)):=
 c.left Y a⊓c.right X b
lemma rect_le_right (a:Subobject (F.obj X)) (b:Subobject (F.obj Y)):
  c.rect a b≤c.right X b:=inf_le_right
lemma rect_mono {a a':Subobject (F.obj X)} {b b':Subobject (F.obj Y)}
  (ha:a≤a') (hb:b≤b'):c.rect a b≤c.rect a' b':=
 inf_le_inf (c.left_mono Y ha) (c.right_mono X hb)
@[simp]
lemma rect_bot (a:Subobject (F.obj X)) (Y:R):c.rect (Y:=Y) a ⊥=⊥:=by simp [rect]
@[simp]
lemma bot_rect (X:R) (b:Subobject (F.obj Y)):c.rect (X:=X) ⊥ b=⊥:=by simp [rect]
@[simp]
lemma rect_top (a:Subobject (F.obj X)) (Y:R):c.rect a ⊤=c.left Y a:=by simp [rect]
@[simp]
lemma top_rect (X:R) (b:Subobject (F.obj Y)):c.rect ⊤ b=c.right X b:=by simp [rect]
lemma rect_inf_rect (a a':Subobject (F.obj X)) (b b':Subobject (F.obj Y)):
  c.rect a b⊓c.rect a' b'=c.rect (a⊓a') (b⊓b'):=by
 simp only [rect,left_inf,right_inf]
 ac_rfl
lemma rect_maps {f:X ⟶ X'} {g:Y ⟶ Y'} {a a' b b'}
  (hf:Subobject.MapsTo (F.map f) a a') (hg:Subobject.MapsTo (F.map g) b b'):
  Subobject.MapsTo (F.map (f ⊗ₘ g)) (c.rect a b) (c.rect a' b'):=
 (c.left_maps g hf).inf (c.right_maps f hg)
lemma rect_braid (a:Subobject (F.obj X)) (b:Subobject (F.obj Y)):
  (c.rect a b).push (F.map (β_ X Y).hom)=c.rect b a:=by
 rw [rect,Subobject.push_inf,left_braid,right_braid,rect,inf_comm]
lemma rect_assoc (a:Subobject (F.obj X)) (b:Subobject (F.obj Y))
  (d:Subobject (F.obj Z)):
  (c.rect (c.rect a b) d).push (F.map (α_ X Y Z).hom)=c.rect a (c.rect b d):=by
 simp only [rect,left_inf,Subobject.push_inf]
 rw [left_assoc,middle_assoc,right_assoc,right_inf,inf_assoc]
def leftCutMap (Y:R):CutMap F (tensorRight Y ⋙ F) where
 map:=c.left Y
 bot X:=c.left_bot X Y
 top X:=c.left_top X Y
 sup:=c.left_sup Y
 inf:=c.left_inf Y
 maps {X X' f a b} h:=by
  simpa using! c.left_maps (𝟙 Y) h
def rightCutMap (X:R):CutMap F (tensorLeft X ⋙ F) where
 map:=c.right X
 bot Y:=c.right_bot X Y
 top Y:=c.right_top X Y
 sup:=c.right_sup X
 inf:=c.right_inf X
 maps {Y Y' g a b} h:=by
  simpa using! c.right_maps (𝟙 X) h
variable [Preadditive R] [HasBinaryBiproducts R] [MonoidalPreadditive R] [F.Additive]
omit [SymmetricCategory R] in
lemma left_push (Y:R) (f:X ⟶ X') (a:Subobject (F.obj X)):
  c.left Y (a.push (F.map f))=(c.left Y a).push (F.map (f ▷ Y)):=
 (c.leftCutMap Y).push f a
omit [SymmetricCategory R] in
lemma left_kernel (Y:R) (f:X ⟶ X'):
  c.left Y (kernelSubobject (F.map f))=kernelSubobject (F.map (f ▷ Y)):=
 (c.leftCutMap Y).kernel f
lemma right_push (X:R) (g:Y ⟶ Y') (b:Subobject (F.obj Y)):
  c.right X (b.push (F.map g))=(c.right X b).push (F.map (X ◁ g)):=
 (c.rightCutMap X).push g b
lemma right_pull (X:R) (g:Y ⟶ Y') (b:Subobject (F.obj Y')):
  c.right X (b.pull (F.map g))=(c.right X b).pull (F.map (X ◁ g)):=
 (c.rightCutMap X).pull g b
end Cyl
end CurveBSD.BSD.H.Bundles
end
section
open CategoryTheory
open CategoryTheory
namespace CurveBSD
open CategoryTheory CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
namespace BSD.P2.H
universe u
variable {A:Arith.{u}}
namespace Depth
variable {X Y Z:A.C}
variable (d:Depth A)
lemma tr_tensor (X Y:A.C):
  d.tr (X ⊗ Y)=(α_ _ _ _).hom ≫ (X ◁ d.tr Y):=by
 unfold tr
 monoidal
lemma tr_tensor_assoc (X Y:A.C)
  {BXZ} (BXw:_ ⟶ BXZ):
  d.tr (X ⊗ Y) ≫ BXw=(α_ _ _ _).hom ≫ (X ◁ d.tr Y) ≫ BXw:=by
 symm
 apply BX.Follow.one
 symm
 apply tr_tensor <;> assumption
lemma tr_tensor' (X Y:A.C):
  d.tr (X ⊗ Y)=((β_ _ _).hom ▷ d.obj) ≫ (α_ _ _ _).hom ≫
   (Y ◁ d.tr X) ≫ (β_ _ _).inv:=by
 rw [← tr_tensor_assoc, ← naturality_assoc,Iso.hom_inv_id,Category.comp_id]
lemma tr_tensor'_assoc (X Y:A.C)
  {BXZ} (BXw:_ ⟶ BXZ):
  d.tr (X ⊗ Y) ≫ BXw=((β_ _ _).hom ▷ d.obj) ≫ (α_ _ _ _).hom ≫ (Y ◁ d.tr X) ≫ (β_ _ _).inv ≫ BXw:=by
 have bxDiagram:d.tr (X ⊗ Y)=((β_ _ _).hom ▷ d.obj) ≫ (α_ _ _ _).hom ≫ (Y ◁ d.tr X) ≫ (β_ _ _).inv:=by
  apply tr_tensor' <;> assumption
 simpa only [Category.assoc,Category.id_comp,Category.comp_id] using eq_whisker bxDiagram BXw
lemma Kills.tensor_left {d:Depth A} (h:d.Kills Y) (X:A.C):d.Kills (X ⊗ Y):=by
 rw [Kills,tr_tensor,h]
 simp
lemma Kills.tensor_right {d:Depth A} (h:d.Kills X) (Y:A.C):d.Kills (X ⊗ Y):=by
 rw [Kills,tr_tensor',h]
 simp
lemma down_tensor (X Y:A.C):
  d.down (X ⊗ Y)=imageSubobject (X ◁ d.tr Y):=by
 simp only [down,tr_tensor,Subobject.image_comp_epi]
lemma kernel_whiskerLeft_π (X Y:A.C):
  kernelSubobject (X ◁ d.π Y)=d.down (X ⊗ Y):=by
 let s:=ShortComplex.mk _ _ (d.tr_π Y)
 have hs:s.Exact:=(s.exact_iff_image_eq_kernel).mpr (d.kernel_π Y).symm
 let:Epi s.g:=inferInstanceAs (Epi (d.π Y))
 have hm:=(s.map (tensorLeft X)).exact_of_g_is_cokernel
  (CokernelCofork.mapIsColimit _ hs.gIsCokernel (tensorLeft X))
 rw [down_tensor]
 exact (((s.map (tensorLeft X)).exact_iff_image_eq_kernel).mp hm).symm
lemma kernel_π_whiskerRight (X Y:A.C):
  kernelSubobject ((d.π X) ▷ Y)=d.down (X ⊗ Y):=by
 apply Subobject.pull_injective (β_ Y X).hom
 rw [← Subobject.kernel_comp, ← BraidedCategory.braiding_naturality_right,
  Subobject.kernel_comp,Subobject.kernel_eq_bot_iff.mpr inferInstance,Subobject.pull_bot,
  kernel_whiskerLeft_π]
 rw [← d.push_down_of_epi (β_ Y X).hom,Subobject.pull_push_of_mono]
lemma Kills.isIso_whiskerLeft_π {d:Depth A} (h:d.Kills X) (Y:A.C):
  IsIso (X ◁ d.π Y):=by
 have:Mono (X ◁ d.π Y):=Subobject.kernel_eq_bot_iff.mp
  ((d.kernel_whiskerLeft_π ..).trans (d.kills_iff_down.mp (h.tensor_right Y)))
 exact isIso_of_mono_of_epi _
lemma Kills.isIso_π_whiskerRight {d:Depth A} (h:d.Kills Y) (X:A.C):
  IsIso ((d.π X) ▷ Y):=by
 have:Mono ((d.π X) ▷ Y):=Subobject.kernel_eq_bot_iff.mp
  ((d.kernel_π_whiskerRight ..).trans (d.kills_iff_down.mp (h.tensor_left X)))
 exact isIso_of_mono_of_epi _
def descIso (f:X ⟶ Y) [Epi f] (h:kernelSubobject f=d.down X):d.red X ≅ Y:=
 let g:=d.desc f (Subobject.image_le_kernel_iff.mp h.ge)
 have hc:d.π X ≫ g=f:=d.π_desc _ _
 have:IsIso g:=by
  have:Epi (d.π X ≫ g):=hc ▸ inferInstanceAs (Epi f)
  have:Epi g:=epi_of_epi (d.π X) _
  have:Mono g:=by
   apply Subobject.kernel_eq_bot_iff.mp
   apply Subobject.pull_injective (d.π X)
   rw [← Subobject.kernel_comp,hc,h,Subobject.pull_bot,kernel_π]
  exact isIso_of_mono_of_epi _
 asIso g
@[simp]
lemma π_descIso_hom (f:X ⟶ Y) [Epi f] (h:kernelSubobject f=d.down X):
  d.π X ≫ (d.descIso f h).hom=f:=
 d.π_desc _ (Subobject.image_le_kernel_iff.mp h.ge)
@[simp] lemma π_descIso_hom_assoc (f:X ⟶ Y) [Epi f] (h:kernelSubobject f=d.down X)
  {BXZ} (BXw:_ ⟶ BXZ):
  d.π X ≫ (d.descIso f h).hom ≫ BXw=f ≫ BXw:=by
 apply BX.Follow.one
 apply π_descIso_hom <;> assumption
def redRight (X Y:A.C):d.red (X ⊗ Y) ≅ X ⊗ d.red Y:=
 d.descIso _ (d.kernel_whiskerLeft_π X Y)
def redLeft (X Y:A.C):d.red (X ⊗ Y) ≅ d.red X ⊗ Y:=
 d.descIso _ (d.kernel_π_whiskerRight X Y)
instance (X Y:A.C):IsIso (d.red X ◁ d.π Y):=
 (d.kills_red X).isIso_whiskerLeft_π _
instance (X Y:A.C):IsIso ((d.π X) ▷ d.red Y):=
 (d.kills_red Y).isIso_π_whiskerRight _
@[simp]
lemma π_redRight_hom (X Y:A.C):
  d.π _ ≫ (d.redRight X Y).hom=X ◁ d.π Y:=
 d.π_descIso_hom _ (d.kernel_whiskerLeft_π X Y)
@[simp] lemma π_redRight_hom_assoc (X Y:A.C)
  {BXZ} (BXw:_ ⟶ BXZ):
  d.π _ ≫ (d.redRight X Y).hom ≫ BXw=X ◁ d.π Y ≫ BXw:=by
 apply BX.Follow.one
 apply π_redRight_hom <;> assumption
@[simp]
lemma π_redLeft_hom (X Y:A.C):
  d.π _ ≫ (d.redLeft X Y).hom=d.π X ▷ Y:=
 d.π_descIso_hom _ (d.kernel_π_whiskerRight X Y)
@[simp] lemma π_redLeft_hom_assoc (X Y:A.C)
  {BXZ} (BXw:_ ⟶ BXZ):
  d.π _ ≫ (d.redLeft X Y).hom ≫ BXw=d.π X ▷ Y ≫ BXw:=by
 apply BX.Follow.one
 apply π_redLeft_hom <;> assumption
def redTensor (X Y:A.C):d.red (X ⊗ Y) ≅ d.red X ⊗ d.red Y:=
 d.redLeft X Y ≪≫ asIso (_ ◁ d.π Y)
@[simp]
lemma π_redTensor_hom (X Y:A.C):
  d.π _ ≫ (d.redTensor X Y).hom=d.π X ⊗ₘ d.π Y:=by
 simp [redTensor,tensorHom_def]
@[simp] lemma π_redTensor_hom_assoc (X Y:A.C)
  {BXZ} (BXw:_ ⟶ BXZ):
  d.π _ ≫ (d.redTensor X Y).hom ≫ BXw=(d.π X ⊗ₘ d.π Y) ≫ BXw:=by
 apply BX.Follow.one
 apply π_redTensor_hom <;> assumption
@[simp]
lemma tensorHom_π_redTensor_inv (X Y:A.C):
  (d.π X ⊗ₘ d.π Y) ≫ (d.redTensor X Y).inv=d.π _:=by
 rw [← π_redTensor_hom,Category.assoc,Iso.hom_inv_id,Category.comp_id]
@[simp] lemma tensorHom_π_redTensor_inv_assoc (X Y:A.C)
  {BXZ} (BXw:_ ⟶ BXZ):
  (d.π X ⊗ₘ d.π Y) ≫ (d.redTensor X Y).inv ≫ BXw=d.π _ ≫ BXw:=by
 apply BX.Follow.one
 apply tensorHom_π_redTensor_inv <;> assumption
variable {W X' Y' X'' Y'':A.C}
lemma redTensor_naturality (f:X ⟶ X') (g:Y ⟶ Y'):
  d.redMap (f ⊗ₘ g) ≫ (d.redTensor ..).hom =
   (d.redTensor ..).hom ≫ (d.redMap f ⊗ₘ d.redMap g):=by
 rw [← cancel_epi (d.π _)]
 simp
lemma redTensor_naturality_assoc (f:X ⟶ X') (g:Y ⟶ Y')
  {BXZ} (BXw:_ ⟶ BXZ):
  d.redMap (f ⊗ₘ g) ≫ (d.redTensor ..).hom ≫ BXw=(d.redTensor ..).hom ≫ (d.redMap f ⊗ₘ d.redMap g) ≫ BXw:=by
 apply BX.Follow.two
 apply redTensor_naturality <;> assumption
lemma redRight_naturality (f:X ⟶ X') (g:Y ⟶ Y'):
  d.redMap (f ⊗ₘ g) ≫ (d.redRight ..).hom =
   (d.redRight ..).hom ≫ (f ⊗ₘ d.redMap g):=by
 rw [← cancel_epi (d.π _)]
 simp [tensorHom_comp_whiskerLeft,whiskerLeft_comp_tensorHom]
lemma redRight_naturality_assoc (f:X ⟶ X') (g:Y ⟶ Y')
  {BXZ} (BXw:_ ⟶ BXZ):
  d.redMap (f ⊗ₘ g) ≫ (d.redRight ..).hom ≫ BXw=(d.redRight ..).hom ≫ (f ⊗ₘ d.redMap g) ≫ BXw:=by
 apply BX.Follow.two
 apply redRight_naturality <;> assumption
lemma redLeft_naturality (f:X ⟶ X') (g:Y ⟶ Y'):
  d.redMap (f ⊗ₘ g) ≫ (d.redLeft ..).hom =
   (d.redLeft ..).hom ≫ (d.redMap f ⊗ₘ g):=by
 rw [← cancel_epi (d.π _)]
 simp [tensorHom_comp_whiskerRight,whiskerRight_comp_tensorHom]
lemma redLeft_naturality_assoc (f:X ⟶ X') (g:Y ⟶ Y')
  {BXZ} (BXw:_ ⟶ BXZ):
  d.redMap (f ⊗ₘ g) ≫ (d.redLeft ..).hom ≫ BXw=(d.redLeft ..).hom ≫ (d.redMap f ⊗ₘ g) ≫ BXw:=by
 apply BX.Follow.two
 apply redLeft_naturality <;> assumption
def redTensorMap (f:d.red X ⟶ d.red X') (g:d.red Y ⟶ d.red Y'):
  d.red (X ⊗ Y) ⟶ d.red (X' ⊗ Y'):=
 (d.redTensor ..).hom ≫ (f ⊗ₘ g) ≫ (d.redTensor ..).inv
lemma redMap_tensorHom (f:X ⟶ X') (g:Y ⟶ Y'):
  d.redMap (f ⊗ₘ g)=d.redTensorMap (d.redMap f) (d.redMap g):=by
 simp [redTensorMap, ← redTensor_naturality_assoc]
lemma redMap_tensorHom_assoc (f:X ⟶ X') (g:Y ⟶ Y')
  {BXZ} (BXw:_ ⟶ BXZ):
  d.redMap (f ⊗ₘ g) ≫ BXw=d.redTensorMap (d.redMap f) (d.redMap g) ≫ BXw:=by
 apply eq_whisker
 apply redMap_tensorHom <;> assumption
@[simp]
lemma redTensorMap_comp (f:d.red X ⟶ d.red X') (g:d.red Y ⟶ d.red Y')
  (f':d.red X' ⟶ d.red X'') (g':d.red Y' ⟶ d.red Y''):
  d.redTensorMap f g ≫ d.redTensorMap f' g'=d.redTensorMap (f ≫ f') (g ≫ g'):=by
 simp [redTensorMap]
@[simp] lemma redTensorMap_comp_assoc (f:d.red X ⟶ d.red X') (g:d.red Y ⟶ d.red Y') (f':d.red X' ⟶ d.red X'') (g':d.red Y' ⟶ d.red Y'')
  {BXZ} (BXw:_ ⟶ BXZ):
  d.redTensorMap f g ≫ d.redTensorMap f' g' ≫ BXw=d.redTensorMap (f ≫ f') (g ≫ g') ≫ BXw:=by
 apply BX.Follow.one
 apply redTensorMap_comp <;> assumption
@[simp]
lemma redTensorMap_zero_left (g:d.red Y ⟶ d.red Y'):
  d.redTensorMap (0:d.red X ⟶ d.red X') g=0:=by
 simp [redTensorMap,tensorHom_def]
@[simp]
lemma redTensorMap_zero_right (f:d.red X ⟶ d.red X'):
  d.redTensorMap f (0:d.red Y ⟶ d.red Y')=0:=by
 simp [redTensorMap,tensorHom_def]
lemma redTensorMap_id_right (f:d.red X ⟶ d.red X') (Y:A.C):
  d.redTensorMap f (𝟙 (d.red Y)) ≫ (d.redLeft ..).hom =
   (d.redLeft ..).hom ≫ (f ▷ Y):=by
 rw [← cancel_mono (d.red X' ◁ d.π Y)]
 simp [redTensorMap,redTensor]
 exact (tensorHom_def' f (d.π Y)).symm.trans (tensorHom_def ..)
lemma redTensorMap_id_right_assoc (f:d.red X ⟶ d.red X') (Y:A.C)
  {BXZ} (BXw:_ ⟶ BXZ):
  d.redTensorMap f (𝟙 (d.red Y)) ≫ (d.redLeft ..).hom ≫ BXw=(d.redLeft ..).hom ≫ (f ▷ Y) ≫ BXw:=by
 apply BX.Follow.two
 apply redTensorMap_id_right <;> assumption
lemma redMap_whiskerRight (f:X ⟶ X') (Y:A.C):
  d.redMap (f ▷ Y) =
   d.redTensorMap (d.redMap f) (𝟙 _):=by
 simpa using d.redMap_tensorHom f (𝟙 Y)
end Depth
end BSD.P2.H
end CurveBSD
end
section
open CategoryTheory
open CurveBSD CategoryTheory
namespace CurveBSD
open CurveBSD
open CategoryTheory CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
namespace BSD.P2.H
universe u
variable {A:Arith.{u}}
namespace Depth
variable {X Y Z:A.C}
variable {c d e:Depth A}
abbrev collapse (X:A.C):(tensorLeft X).obj (𝟙_ A.C) ⟶ X:=(ρ_ X).hom
instance (X:A.C):Epi (collapse X):=inferInstanceAs (Epi (ρ_ X).hom)
lemma down_eq (d:Depth A) (X:A.C):
  d.down X=(d.sub.fmap (tensorLeft X)).push (collapse X):=
 Subobject.image_comp ..
@[simp] lemma coprm_zero (d:Depth A):d.Coprm 0:=by simp [Coprm]
@[simp] lemma zero_coprm (d:Depth A):(0:Depth A).Coprm d:=by simp [Coprm]
lemma Coprm.symm (h:d.Coprm e):e.Coprm d:=by rwa [Coprm,sup_comm]
lemma Coprm.of_le_left (h:d.Coprm e) (hle:c≤d):c.Coprm e:=
 top_le_iff.mp (h.ge.trans (sup_le_sup hle le_rfl))
lemma Coprm.of_le_right (h:d.Coprm e) (hle:c≤e):d.Coprm c:=
 (h.symm.of_le_left hle).symm
lemma Coprm.down_sup (h:d.Coprm e) (X:A.C):
  d.down X⊔e.down X=⊤:=by
 rw [down_eq,down_eq, ← Subobject.push_sup, ← Subobject.fmap_sup,h,
  Subobject.fmap_top,Subobject.push_top,Subobject.image_eq_top_iff]
 infer_instance
lemma Coprm.onSub_sup (h:d.Coprm e) (S:Subobject X):
  d.onSub S⊔e.onSub S=S:=by
 rw [onSub,onSub, ← Subobject.push_sup,h.down_sup,Subobject.push_arrow_top]
lemma Coprm.add_left (h:c.Coprm e) (h':d.Coprm e):(c+d).Coprm e:=by
 rw [Coprm, ← top_le_iff]
 apply h.ge.trans (sup_le ?_ le_sup_right)
 rw [add_sub]
 exact (h'.onSub_sup _).ge.trans (sup_le_sup le_rfl
  ((e.onSub_le_down _).trans_eq (down_unit _)))
lemma Coprm.add_right (h:c.Coprm d) (h':c.Coprm e):c.Coprm (d+e):=
 (h.symm.add_left h'.symm).symm
lemma coprm_sum_right {ι:Type*} {s:Finset ι} {D:ι → Depth A}
  (h : ∀ i∈s,d.Coprm (D i)):d.Coprm (∑ i∈s,D i):=by
 classical
 induction s using Finset.induction_on with
 | empty => simp
 | @insert i s hi ih =>
   simp only [Finset.sum_insert hi]
   exact (h i (Finset.mem_insert_self ..)).add_right (ih (fun j hj =>
    h j (Finset.mem_insert_of_mem hj)))
lemma Coprm.onSub_inf (h:d.Coprm e) (S:Subobject X):
  (d+e).onSub S=d.onSub S⊓e.onSub S:=by
 apply le_antisymm (le_inf (onSub_anti (by simp) _) (onSub_anti (by simp) _))
 apply (h.onSub_sup _).ge.trans
 apply sup_le
 · rw [add_comm,add_onSub]
   exact d.onSub_mono inf_le_right
 · rw [add_onSub]
   exact e.onSub_mono inf_le_left
lemma Coprm.down_inf (h:d.Coprm e) (X:A.C):
  (d+e).down X=d.down X⊓e.down X:=by
 simpa using h.onSub_inf (⊤:Subobject X)
lemma Coprm.crt (h:d.Coprm e) (S:Subobject X):
  (d+e).down X⊔S=(d.down X⊔S)⊓(e.down X⊔S):=by
 have key (x:Depth A):x.down X⊔S=(x.down S.quot).pull S.proj:=by
  rw [← x.push_down_of_epi S.proj,Subobject.pull_push, ← Subobject.pull_bot,
   Subobject.pull_proj_bot,sup_comm]
 rw [key,key,key,h.down_inf,Subobject.pull_inf]
lemma down_finset_sum {ι:Type*} {s:Finset ι} {D:ι → Depth A}
  (h:(s:Set ι).Pairwise (fun i j => (D i).Coprm (D j))) (X:A.C):
  (∑ i∈s,D i).down X=s.inf (fun i => (D i).down X):=by
 classical
 induction s using Finset.induction_on with
 | empty => simp
 | @insert i s hi ih =>
   have hc:(D i).Coprm (∑ j∈s,D j):=coprm_sum_right (fun j hj =>
    h (Finset.mem_insert_self _ _) (Finset.mem_insert_of_mem hj) (by aesop))
   rw [Finset.sum_insert hi,Finset.inf_insert,hc.down_inf,ih (h.mono (by simp))]
lemma Coprm.epi_redMap (h : d.Coprm e) (f : X ⟶ Y) (hf : e.down Y ≤ imageSubobject f) :
  Epi (d.redMap f):=by
 rw [← Subobject.image_eq_top_iff,redMap_image]
 apply Subobject.pull_injective (d.π Y)
 rw [Subobject.pull_push,kernel_π,Subobject.pull_top, ← top_le_iff]
 exact (h.down_sup _).ge.trans (sup_le_sup le_rfl hf)
end Depth
namespace Shift
end Shift
end BSD.P2.H
end CurveBSD
end
section
open CategoryTheory
open CurveBSD CategoryTheory
namespace CurveBSD
open CurveBSD
open CategoryTheory CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
namespace BSD.P2.H
universe u
variable {A:Arith.{u}}
namespace Depth
variable {X Y Z:A.C}
open BSD.SharedCat Subobject
def gap (d:Depth A) (S T:Subobject X):ℝ:=
 dirDist (S.push (d.π X)) (T.push (d.π X))
variable (d e:Depth A) (S T:Subobject X)
lemma gap_nonneg:0≤d.gap S T:=dirDist_nonneg ..
lemma gap_eq:
  d.gap S T=subdeg S-subdeg (S⊓(d.down X⊔T)):=by
 rw [gap,dirDist_eq_size_sup_sub,size_eq_subdeg,size_eq_subdeg]
 have h:=subdeg_exchange (d.π X) S (T.push (d.π X))
 rw [pull_push,kernel_π] at h
 linarith
lemma gap_eq':
  d.gap S T =
   subdeg (d.down X⊔(S⊔T))-subdeg (d.down X⊔T):=by
 rw [gap_eq,sup_left_comm]
 linarith [subdeg_modular S (d.down X⊔T)]
lemma gap_eq_zero:
  d.gap S T=0 ↔ S≤d.down X⊔T:=by
 rw [gap,dirDist_eq_zero,push_le_iff_le_pull,pull_push,kernel_π]
@[simp] theorem zero_gap:(0:Depth A).gap S T=0:=by
 rw [gap_eq_zero,zero_down,top_sup_eq]
 exact le_top
lemma gap_le (h:liftCut S≤liftCut T):
  d.gap S T ≤ subdeg (S ⊔ T) - subdeg T := by
 have h' : subdeg (S ⊓ T) ≤ subdeg (S ⊓ (d.down X ⊔ T)) := by
  apply subdeg_le (inf_le_inf le_rfl le_sup_right)
  rw [liftCut_inf,liftCut_inf,liftCut_sup,liftCut_down,top_sup_eq,inf_top_eq,
   inf_eq_left.mpr h]
 rw [gap_eq]
 linarith [subdeg_modular S T]
variable {d e}
lemma gap_mono (h:d≤e):d.gap S T≤e.gap S T:=by
 rw [gap_eq,gap_eq]
 apply sub_le_sub le_rfl
 apply subdeg_le (inf_le_inf le_rfl (sup_le_sup (down_mono h _) le_rfl))
 simp [liftCut_inf,liftCut_sup]
lemma Coprm.gap_add (h:d.Coprm e):
  (d+e).gap S T=d.gap S T+e.gap S T:=by
 have key (U:Subobject X):
   subdeg ((d+e).down X⊔U)+subdeg (⊤:Subobject X) =
     subdeg (d.down X⊔U)+subdeg (e.down X⊔U):=by
  have h':(d.down X⊔U)⊔(e.down X⊔U)=⊤:=
   top_le_iff.mp ((h.down_sup _).ge.trans (sup_le_sup le_sup_left le_sup_left))
  rw [h.crt, ← h']
  linarith [subdeg_modular (d.down X⊔U) (e.down X⊔U)]
 rw [gap_eq',gap_eq',gap_eq']
 linarith [key (S⊔T),key T]
variable {ι:Type*} {s:Finset ι} {D:ι → Depth A}
lemma gap_sum (h:(s:Set ι).Pairwise (fun i j => (D i).Coprm (D j))):
  (∑ i∈s,D i).gap S T = ∑ i∈s,(D i).gap S T:=by
 classical
 induction s using Finset.induction_on with
 | empty => simp
 | @insert i s hi ih =>
   have hc:(D i).Coprm (∑ j∈s,D j):=coprm_sum_right (fun j hj =>
    h (Finset.mem_insert_self _ _) (Finset.mem_insert_of_mem hj) (by aesop))
   rw [Finset.sum_insert hi,Finset.sum_insert hi,hc.gap_add,ih (h.mono (by simp))]
lemma sum_gap_le (h:(s:Set ι).Pairwise (fun i j => (D i).Coprm (D j)))
  (h':liftCut S≤liftCut T):
  ∑ i ∈ s, (D i).gap S T ≤ subdeg (S ⊔ T) - subdeg T := by
 rw [← gap_sum _ _ h]
 exact gap_le _ _ _ h'
lemma loss_le (d:Depth A):
  dirDist (d.spec (liftCut S)) (S.push (d.π X))≤cutDeg (liftCut S)-subdeg S:=by
 have h:=gap_le d (sat (liftCut S)) S (by rw [(rational_liftCut _).liftCut_sat])
 rw [sup_eq_left.mpr (le_sat_liftCut _)] at h
 exact h
section Isogeny
lemma gap_cokernel (d:Depth A) (f:X ⟶ Y):
  d.gap ⊤ (imageSubobject f)=deg (cokernel (d.redMap f)):=by
 rw [gap, ← redMap_image,push_top,image_eq_top_iff.mpr inferInstance,
  dirDist_eq_size_sup_sub,top_sup_eq,size_eq_subdeg,subdeg_top,size_eq_subdeg,
  deg_cokernel (d.redMap f)]
lemma cokernel_loss_le (d:Depth A) (f:X ⟶ Y) [Epi (A.η.map f)]:
  deg (cokernel (d.redMap f))≤deg (cokernel f):=by
 rw [← gap_cokernel,deg_cokernel, ← subdeg_top]
 exact (gap_le d ⊤ (imageSubobject f)
  (by rw [liftCut_image,image_eq_top_iff.mpr inferInstance]; exact le_top)).trans
   (by rw [top_sup_eq])
variable [Bundle X] [Bundle Y]
lemma kernel_eq_cokernel (d:Depth A) (f:X ⟶ Y) (h:mass X=mass Y):
  deg (kernel (d.redMap f))=deg (cokernel (d.redMap f)):=by
 rw [deg_kernel,deg_cokernel (d.redMap f),deg_red,deg_red,h]
lemma isogeny_loss (d:Depth A) (f:X ⟶ Y) [IsIso (A.η.map f)]:
  deg (kernel (d.redMap f))≤deg Y-deg X:=by
 have:Mono f:=(mono_generic_iff f).mp inferInstance
 rw [kernel_eq_cokernel d f (len_iso (asIso (A.η.map f)))]
 refine (cokernel_loss_le d f).trans ?_
 rw [deg_cokernel,imageSubobject_mono,subdeg_mk]
lemma isogeny_loss_coker (d:Depth A) (f:X ⟶ Y) [IsIso (A.η.map f)]:
  deg (cokernel (d.redMap f))≤deg Y-deg X:=by
 rw [← kernel_eq_cokernel d f (len_iso (asIso (A.η.map f)))]
 exact isogeny_loss d f
lemma sum_isogeny_loss (f:X ⟶ Y) [IsIso (A.η.map f)]
  (h:(s:Set ι).Pairwise (fun i j => (D i).Coprm (D j))):
  ∑ i∈s,deg (kernel ((D i).redMap f))≤deg Y-deg X:=by
 simp only [kernel_eq_cokernel _ f (show mass X=mass Y from
  len_iso (asIso (A.η.map f))), ← gap_cokernel]
 rw [← gap_sum _ _ h,gap_cokernel]
 exact isogeny_loss_coker _ f
end Isogeny
section Intersection
variable [Bundle X] {U V:Cut X}
lemma intersection_excess (d:Depth A) (hu:Rational U) (hv:Rational V):
  size (d.spec U⊓d.spec V)-size (U⊓V)*d.cost =
   dirDist (d.spec (U⊔V)) (d.spec U⊔d.spec V):=by
 rw [dirDist_eq_size_sup_sub,sup_eq_left.mpr (d.sup_spec_le hu hv),
   d.size_spec (hu.sup hv)]
 have h:=size_inf_add_size_sup (d.spec U) (d.spec V)
 rw [d.size_spec hu,d.size_spec hv, ← add_mul, ← size_inf_add_size_sup U V,add_mul] at h
 linarith
lemma intersection_gap (d:Depth A) (hu:Rational U) (hv:Rational V):
  size (d.spec U⊓d.spec V)-size (U⊓V)*d.cost =
   d.gap (sat (U⊔V)) (sat U⊔sat V):=by
 rw [d.intersection_excess hu hv,gap,push_sup]
 rfl
lemma intersection_loss (d:Depth A) (hu:Rational U) (hv:Rational V):
  size (d.spec U⊓d.spec V)-size (U⊓V)*d.cost ≤
   cutDeg (U⊔V)+cutDeg (U⊓V)-cutDeg U-cutDeg V:=by
 rw [d.intersection_gap hu hv]
 apply le_trans (gap_le _ _ _ ?_)
 · rw [sup_eq_left.mpr (hu.sup_sat_le hv), ← subdeg_sat, ← subdeg_sat,
    ← subdeg_sat, ← subdeg_sat,hu.sat_inf hv]
   linarith [subdeg_modular (sat U) (sat V)]
 · rw [liftCut_sup,hu.liftCut_sat,hv.liftCut_sat,(hu.sup hv).liftCut_sat]
lemma sum_intersection_loss (hu:Rational U) (hv:Rational V)
  (h:(s:Set ι).Pairwise (fun i j => (D i).Coprm (D j))):
  ∑ i∈s,(size ((D i).spec U⊓(D i).spec V)-size (U⊓V)*(D i).cost) ≤
   cutDeg (U⊔V)+cutDeg (U⊓V)-cutDeg U-cutDeg V:=by
 simp only [intersection_gap _ hu hv]
 rw [← gap_sum _ _ h, ← intersection_gap _ hu hv]
 exact intersection_loss _ hu hv
end Intersection
end Depth
end BSD.P2.H
end CurveBSD
end
end
namespace CurveBSD.BSD.Common
noncomputable section
structure Tate (p:Nat.Primes) (A:Type*) [AddCommGroup A] where
 seq:ℕ → A
 zero':seq 0=0
 step' (n:ℕ):(p:ℕ)•seq (n+1)=seq n
namespace Tate
variable {p:Nat.Primes} {A B:Type*} [AddCommGroup A] [AddCommGroup B]
instance:FunLike (Tate p A) ℕ A where
 coe:=seq
 coe_injective:=by rintro ⟨⟩ ⟨⟩ rfl; rfl
@[simp] theorem apply_zero (x:Tate p A):x 0=0:=x.zero'
@[simp] theorem step (x:Tate p A) (n:ℕ):(p:ℕ)•x (n+1)=x n:=x.step' n
lemma ext {x y:Tate p A} (h : ∀ n,x n=y n):x=y:=DFunLike.ext _ _ h
lemma pow_smul (x:Tate p A) (n:ℕ):(p:ℕ)^n•x n=0:=by
 induction n with
 | zero => simp
 | succ n ih => rw [pow_succ,mul_smul,step,ih]
instance:Zero (Tate p A):=⟨⟨fun _ => 0,rfl,fun _ => smul_zero _⟩⟩
instance:Add (Tate p A):=
 ⟨fun x y => ⟨fun n => x n+y n,by simp,by simp [smul_add]⟩⟩
instance:Neg (Tate p A):=
 ⟨fun x => ⟨fun n => -(x n),by simp,by simp⟩⟩
instance:Sub (Tate p A):=
 ⟨fun x y => ⟨fun n => x n-y n,by simp,by simp [smul_sub]⟩⟩
instance:SMul ℕ (Tate p A):=
 ⟨fun k x => ⟨fun n => k•x n,by simp,fun _ => by rw [smul_comm,step]⟩⟩
instance:SMul ℤ (Tate p A):=
 ⟨fun k x => ⟨fun n => k•x n,by simp,fun _ => by rw [smul_comm,step]⟩⟩
instance:AddCommGroup (Tate p A):=
 Function.Injective.addCommGroup _ DFunLike.coe_injective rfl (fun _ _ => rfl)
  (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
@[simp] theorem zero_apply (n:ℕ):(0:Tate p A) n=0:=rfl
@[simp] theorem add_apply (x y:Tate p A) (n:ℕ):(x+y) n=x n+y n:=rfl
@[simp] theorem sub_apply (x y:Tate p A) (n:ℕ):(x-y) n=x n-y n:=rfl
@[simp] theorem neg_apply (x:Tate p A) (n:ℕ):(-x) n = -(x n):=rfl
@[simp] theorem nsmul_apply (x:Tate p A) (k n:ℕ):(k•x) n=k•x n:=rfl
@[simp] theorem zsmul_apply (x:Tate p A) (k:ℤ) (n:ℕ):(k•x) n=k•x n:=rfl
def eval (n:ℕ):Tate p A →+ A where
 toFun x:=x n
 map_zero':=rfl
 map_add' _ _:=rfl
@[simp] theorem eval_apply (n:ℕ) (x:Tate p A):eval n x=x n:=rfl
lemma nsmul_congr (x:Tate p A) (n:ℕ) {i j:ℕ}
  (h:(i:ZMod ((p:ℕ)^n))=j):i•x n=j•x n:=by
 have f (k:ℕ):k•x n=(k % ((p:ℕ)^n))•x n:=by
  conv_lhs => rw [← Nat.mod_add_div k ((p:ℕ)^n)]
  rw [add_smul,mul_comm (_^_),mul_smul,pow_smul,smul_zero,add_zero]
 rw [f i,f j,show i % ((p:ℕ)^n)=j % ((p:ℕ)^n) from
  (ZMod.natCast_eq_natCast_iff ..).mp h]
instance:SMul ℤ_[p] (Tate p A) where
 smul z x:=⟨fun n => (PadicInt.toZModPow n z).val•x n,by simp,fun n => by
  rw [smul_comm,step]
  refine nsmul_congr x n ?_
  rw [ZMod.natCast_zmod_val, ← PadicInt.zmod_cast_comp_toZModPow n (n+1) (by omega),
   RingHom.comp_apply]
  exact (map_natCast _ _).symm.trans (congrArg _ (ZMod.natCast_zmod_val _))⟩
lemma smul_apply (x:Tate p A) (z:ℤ_[p]) (n:ℕ):
  (z•x) n=(PadicInt.toZModPow n z).val•x n:=rfl
instance:Module ℤ_[p] (Tate p A) :=
 { smul_add z x y:=by apply Tate.ext; intro n; simp [smul_apply,smul_add]
 , smul_zero z:=by apply Tate.ext; intro n; simp [smul_apply]
 , zero_smul x:=by apply Tate.ext; intro n; simp [smul_apply]
 , one_smul x:=by
    apply Tate.ext; intro n
    rw [smul_apply]
    exact (nsmul_congr x n (j:=1) (by simp)).trans (one_smul _ _)
 , mul_smul z w x:=by
    apply Tate.ext; intro n
    rw [smul_apply,smul_apply,smul_apply, ← mul_smul]
    exact nsmul_congr x n (by simp)
 , add_smul z w x:=by
    apply Tate.ext; intro n
    rw [smul_apply,add_apply,smul_apply,smul_apply, ← add_smul]
    exact nsmul_congr x n (by simp) }
def map (f:A →+ B):Tate p A →ₗ[ℤ_[p]] Tate p B where
 toFun x:=⟨fun n => f (x n),by simp,fun _ => by rw [← map_nsmul,step]⟩
 map_add' _ _:=ext fun _ => map_add f _ _
 map_smul' _ _:=ext fun _ => map_nsmul f _ _
@[simp] theorem map_apply (f:A →+ B) (x:Tate p A) (n:ℕ):
  map f x n=f (x n):=rfl
instance:TopologicalSpace (Tate p A):=
 ⨅ n:ℕ,TopologicalSpace.induced (fun x => x n) ⊥
lemma continuous_iff [TopologicalSpace A] [DiscreteTopology A] {X:Type*}
  [TopologicalSpace X] {f:X → Tate p A}:
  Continuous f ↔ ∀ n,Continuous (fun x => f x n):=by
 rw [continuous_iInf_rng]
 simp_rw [continuous_induced_rng]
 rw [DiscreteTopology.eq_bot (α:=A)]
 rfl
instance:IsTopologicalAddGroup (Tate p A):=by
 let:TopologicalSpace A:=⊥
 have:DiscreteTopology A:=⟨rfl⟩
 exact {
  continuous_add:=continuous_iff.mpr fun n =>
   (continuous_iff.mp continuous_fst n).add (continuous_iff.mp continuous_snd n)
  continuous_neg:=continuous_iff.mpr fun n => (continuous_iff.mp continuous_id n).neg
 }
lemma continuous_val_toZModPow (n:ℕ):
  Continuous (fun z:ℤ_[p] => (PadicInt.toZModPow n z).val):=by
 rw [continuous_iff_continuousAt]
 intro z
 refine (continuousAt_const (y:=(PadicInt.toZModPow n z).val)).congr ?_
 have he:0<((p:ℕ):ℝ)^(-(n:ℤ)):=zpow_pos (by exact_mod_cast p.prop.pos) _
 refine Filter.eventually_of_mem (Metric.ball_mem_nhds _ he) fun w hw => ?_
 refine congrArg _ (Eq.symm ?_)
 rw [← sub_eq_zero, ← map_sub, ← RingHom.mem_ker,PadicInt.ker_toZModPow,
  ← PadicInt.norm_le_pow_iff_mem_span_pow, ← dist_eq_norm]
 exact (Metric.mem_ball.mp hw).le
instance:ContinuousSMul ℤ_[p] (Tate p A):=by
 let:TopologicalSpace A:=⊥
 have:DiscreteTopology A:=⟨rfl⟩
 refine ⟨continuous_iff.mpr fun n => ?_⟩
 exact (continuous_of_discreteTopology (f:=fun x:ℕ×A => x.1•x.2)).comp
  (((continuous_val_toZModPow n).comp continuous_fst).prodMk
   (continuous_iff.mp continuous_snd n))
def rep {G:Type*} [Monoid G] (ρ:Representation ℤ G A):
  Representation ℤ_[p] G (Tate p A) where
 toFun g:=map (ρ g).toAddMonoidHom
 map_one':=by rw [map_one]; rfl
 map_mul' g h:=by rw [map_mul]; rfl
lemma continuous_rep {G:Type*} [Monoid G] [TopologicalSpace G] [TopologicalSpace A]
  [DiscreteTopology A] (ρ:Representation ℤ G A)
  (h:Continuous (fun x:G×A => ρ x.1 x.2)):
  Continuous (fun x:G×Tate p A => rep ρ x.1 x.2):=
 continuous_iff.mpr fun n => h.comp (continuous_fst.prodMk (continuous_iff.mp continuous_snd n))
instance:T2Space (Tate p A):=by
 let:TopologicalSpace A:=⊥
 have:DiscreteTopology A:=⟨rfl⟩
 exact T2Space.of_injective_continuous DFunLike.coe_injective
  (continuous_pi (continuous_iff.mp continuous_id))
def proj (n:ℕ):Tate p A →+ ntors A ((p:ℕ)^n):=
 (eval n).codRestrict _ (fun x => ntors.mem_iff.mpr (pow_smul x n))
@[simp] theorem proj_val (n:ℕ) (x:Tate p A):(proj n x:A)=x n:=rfl
end Tate
end
end CurveBSD.BSD.Common
section
open Filter
namespace CurveBSD.BSD.Common.Tate
noncomputable section
open Filter Topology Function
variable {p:Nat.Primes} {A:Type*} [AddCommGroup A]
lemma pow_step (x:Tate p A) (n k:ℕ):
  (p:ℕ)^n•x (k+n)=x k:=by
 induction n with
 | zero => simp
 | succ n ih => rw [pow_succ,mul_smul, ← Nat.add_assoc,step,ih]
def shift (x:Tate p A) {n:ℕ} (h:x n=0):Tate p A:=
 ⟨fun k => x (k+n),by simpa,fun k => by rw [Nat.add_right_comm,step]⟩
lemma apply_eq_zero_iff (x:Tate p A) (n:ℕ):
  x n=0 ↔ ∃ y:Tate p A,(p:ℕ)^n•y=x:=
 ⟨fun h => ⟨x.shift h,ext fun k => x.pow_step n k⟩,by rintro ⟨y,rfl⟩; exact y.pow_smul n⟩
lemma apply_one_eq_zero_iff (x:Tate p A):
  x 1=0 ↔ ∃ y:Tate p A,(p:ℕ)•y=x:=by
 simpa only [pow_one] using x.apply_eq_zero_iff 1
lemma division_sequence (hp:Surjective (fun x:A => (p:ℕ)•x)) (x:A):
  ∃ f:ℕ → A,f 0=x ∧ ∀ k,(p:ℕ)•f (k+1)=f k:=by
 choose g hg using hp
 exact ⟨fun k => g^[k] x,rfl,fun k => by dsimp only; rw [iterate_succ_apply']; exact hg _⟩
lemma proj_surjective (hp:Surjective (fun x:A => (p:ℕ)•x)) (n:ℕ):
  Surjective (proj (p:=p) (A:=A) n):=by
 intro x
 obtain ⟨f,h₀,h⟩:=division_sequence hp (x:A)
 let y:Tate p A:=⟨fun k => (p:ℕ)^n•f k,by rw [h₀]; exact ntors.smul_val x,
  fun k => by rw [smul_comm,h]⟩
 have e (k:ℕ):(p:ℕ)^k•f k=(x:A):=by
  induction k with
  | zero => simpa
  | succ k ih => rw [pow_succ,mul_smul,h,ih]
 exact ⟨y,Subtype.ext (e n)⟩
instance:Module.IsTorsionFree ℤ_[p] (Tate p A):=by
 constructor
 intro r hr x y h
 change r•x=r•y at h
 rw [PadicInt.unitCoeff_spec hr.ne_zero,mul_smul,mul_smul,
   (PadicInt.unitCoeff hr.ne_zero).isUnit.smul_left_cancel,
   ← Nat.cast_pow,Nat.cast_smul_eq_nsmul,Nat.cast_smul_eq_nsmul] at h
 apply Tate.ext; intro k
 have hh:=DFunLike.congr_fun h (k+r.valuation)
 rwa [nsmul_apply,nsmul_apply,pow_step,pow_step] at hh
lemma top_of_apply_one (S:Submodule ℤ_[p] (Tate p A)) (hS:S.FG)
  (h : ∀ x:Tate p A, ∃ y∈S,(y:Tate p A) 1=x 1):S=⊤:=by
 have approx (n:ℕ) (x:Tate p A) : ∃ y∈S,(y:Tate p A) n=x n:=by
  induction n generalizing x with
  | zero => exact ⟨_,S.zero_mem,by simp⟩
  | succ n ih =>
    obtain ⟨y,hy,hxy⟩:=h x
    obtain ⟨t,ht⟩:=(apply_one_eq_zero_iff (x-y)).mp (by rw [sub_apply,hxy,sub_self])
    obtain ⟨u,hu,hu'⟩:=ih t
    refine ⟨_,S.add_mem (S.toAddSubmonoid.nsmul_mem hu (p:ℕ)) hy, ?_⟩
    rw [← (sub_add_cancel x y:_=x), ← ht,add_apply,add_apply,nsmul_apply,
      nsmul_apply,step,step,hu']
 refine top_unique fun x _ => ?_
 choose y hy he using fun n => approx n x
 refine (Submodule.isCompact_of_fg hS).isClosed.mem_of_tendsto (f:=y) (b:=atTop)
  ?_ (Eventually.of_forall hy)
 rw [nhds_iInf,tendsto_iInf]
 intro k
 let:TopologicalSpace A:=⊥
 rw [nhds_induced,tendsto_comap_iff]
 refine (tendsto_pure.mpr ?_).mono_right (pure_le_nhds _)
 filter_upwards [eventually_ge_atTop k] with n hn
 obtain ⟨d,rfl⟩:=Nat.exists_eq_add_of_le hn
 change y _ k=x k
 rw [← pow_step _ d,he,pow_step]
instance [Finite (ntors A p)]:Module.Finite ℤ_[p] (Tate p A):=by
 have:Finite (ntors A ((p:ℕ)^1)):=by simpa
 choose s hs using fun i:Set.range (proj (p:=p) (A:=A) 1) => i.property
 let S:=Submodule.span ℤ_[p] (Set.range s)
 have hS:S.FG:=Submodule.fg_span (Set.finite_range _)
 have ht:S=⊤:=top_of_apply_one S hS fun x =>
  let i:Set.range (proj (p:=p) (A:=A) 1):=⟨_,x,rfl⟩
  ⟨s i,Submodule.subset_span ⟨_,rfl⟩,congrArg Subtype.val (hs i)⟩
 exact ⟨ht ▸ hS⟩
lemma card_of_kernel {M N:Type*} [AddCommGroup M] [AddCommGroup N]
  [Module ℤ_[p] M] [Module.Finite ℤ_[p] M] [Module.Free ℤ_[p] M] (n:ℕ)
  (f:M →+ N) (hf:Surjective f)
  (hk : ∀ x,f x=0 ↔ ∃ y,(p:ℕ)^n•y=x):
  Nat.card N=((p:ℕ)^n)^Module.finrank ℤ_[p] M:=by
 let d:=Module.finrank ℤ_[p] M
 let e:M ≃ₗ[ℤ_[p]] Fin d → ℤ_[p]:=(Module.finBasis ℤ_[p] M).equivFun
 let g:M →+ Fin d → ZMod ((p:ℕ)^n):={
  toFun x i:=PadicInt.toZModPow n (e x i)
  map_zero':=by ext; simp
  map_add' _ _:=by ext; simp
 }
 have hg:Surjective g:=fun z => ⟨e.symm (fun i => (z i).val),by ext; simp [g]⟩
 have key:f.ker=g.ker:=by
  ext x
  rw [AddMonoidHom.mem_ker,hk,AddMonoidHom.mem_ker]
  constructor
  · rintro ⟨y,rfl⟩
    rw [map_nsmul]
    ext; simp [nsmul_eq_mul]
  · intro hx
    have hi (i):(↑(p:ℕ):ℤ_[p])^n∣e x i:=by
     rw [← Ideal.mem_span_singleton, ← PadicInt.ker_toZModPow,RingHom.mem_ker]
     exact congr_fun hx i
    choose z hz using hi
    refine ⟨e.symm z,e.injective ?_⟩
    rw [map_nsmul,e.apply_symm_apply]
    ext i; simp [nsmul_eq_mul,hz]
 rw [← Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective f hf).toEquiv,
   key,Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective g hg).toEquiv,
   Nat.card_fun,Nat.card_eq_fintype_card,ZMod.card,Nat.card_fin]
lemma card_ntors [Finite (ntors A p)]
  (hp:Surjective (fun x:A => (p:ℕ)•x)) (n:ℕ):
  Nat.card (ntors A ((p:ℕ)^n))=((p:ℕ)^n)^Module.finrank ℤ_[p] (Tate p A):=
 card_of_kernel n (proj n) (proj_surjective hp n) fun x =>
  (Subtype.ext_iff.trans <| x.apply_eq_zero_iff n)
lemma finrank_of_card [Finite (ntors A p)]
  (hp:Surjective (fun x:A => (p:ℕ)•x))
  (n:ℕ) (h:Nat.card (ntors A p)=(p:ℕ)^n):
  Module.finrank ℤ_[p] (Tate p A)=n:=by
 apply (pow_right_strictMono₀ p.prop.one_lt).injective
 refine Eq.trans ?_ h
 simpa only [pow_one] using (card_ntors hp 1).symm
end
end CurveBSD.BSD.Common.Tate
end
noncomputable section
section
open CategoryTheory
open CurveBSD
namespace CurveBSD
open CurveBSD
open CategoryTheory
open scoped TensorProduct RepNotation
namespace BSD.Common.GS
variable {K:Type} [Field K]
variable {G H I:GS K}
abbrev Tp (G:GS K) (p:Nat.Primes):=Tate p (G.pts (AlgebraicClosure K))
abbrev Vp (G:GS K) (p:Nat.Primes):=ℚ_[p] ⊗[ℤ_[p]] G.Tp p
abbrev VpC (G:GS K) (p:Nat.Primes) [Algebra ℚ_[p] ℂ]:=ℂ ⊗[ℚ_[p]] G.Vp p
def ρT (G:GS K) (p:Nat.Primes):Representation ℤ_[p] (GalAbs K) (G.Tp p):=
 Tate.rep (Representation.ofDistribMulAction ℤ _ _)
@[simp] theorem ρT_apply_apply (p:Nat.Primes) (σ:GalAbs K) (x:G.Tp p) (n:ℕ):
  G.ρT p σ x n=σ•x n:=rfl
abbrev ρV (G:GS K) (p:Nat.Primes):Representation ℚ_[p] (GalAbs K) (G.Vp p):=
 (G.ρT p).baseChange ℚ_[p]
abbrev ρVC (G:GS K) (p:Nat.Primes) [Algebra ℚ_[p] ℂ]:
  Representation ℂ (GalAbs K) (G.VpC p):=
 (G.ρV p).baseChange ℂ
@[simp] theorem ρV_tmul (p:Nat.Primes) (σ:GalAbs K) (a:ℚ_[p]) (x:G.Tp p):
  G.ρV p σ (a ⊗ₜ x)=a ⊗ₜ G.ρT p σ x:=rfl
@[simp] theorem ρVC_tmul (p:Nat.Primes) [Algebra ℚ_[p] ℂ] (σ:GalAbs K)
  (a:ℂ) (x:G.Vp p):
  G.ρVC p σ (a ⊗ₜ x)=a ⊗ₜ G.ρV p σ x:=rfl
section
def NatHom.onTp (f:G ⟶ H) (p:Nat.Primes):G.Tp p →ₗ[ℤ_[p]] H.Tp p:=
 Tate.map (f.onPts _)
variable (p:Nat.Primes)
@[simp] theorem onTp_apply (f:G ⟶ H) (x:G.Tp p) (n:ℕ):
  f.onTp p x n=(f.onPts _) (x n):=rfl
@[simp] theorem onTp_comp (f:G ⟶ H) (g:H ⟶ I):
  (f ≫ g).onTp p=g.onTp p ∘ₗ f.onTp p:=rfl
@[simp] theorem onTp_id:(𝟙 G:G ⟶ G).onTp p=LinearMap.id:=rfl
@[simp] theorem onTp_add (f g:G ⟶ H):
  (f+g).onTp p=f.onTp p+g.onTp p:=rfl
@[simp] theorem onTp_zero:(0:G ⟶ H).onTp p=0:=rfl
lemma onTp_comm (f:G ⟶ H) (σ:GalAbs K):
  f.onTp p ∘ₗ G.ρT p σ=H.ρT p σ ∘ₗ f.onTp p:=by
 apply LinearMap.ext; intro x; apply Tate.ext; intro n
 exact f.onPts_smul σ (x n)
lemma onTp_intertwines (f:G ⟶ H) (σ:GalAbs K) (x:G.Tp p):
  f.onTp p (G.ρT p σ x)=H.ρT p σ (f.onTp p x):=
 LinearMap.congr_fun (onTp_comm p f σ) x
end
section
def NatHom.onVp (f:G ⟶ H) (p:Nat.Primes):G.Vp p →ₗ[ℚ_[p]] H.Vp p:=
 (f.onTp p).baseChange ℚ_[p]
variable (p:Nat.Primes)
@[simp] theorem onVp_tmul (f:G ⟶ H) (a:ℚ_[p]) (x:G.Tp p):
  f.onVp p (a ⊗ₜ x)=a ⊗ₜ (f.onTp p x):=rfl
@[simp] theorem onVp_comp (f:G ⟶ H) (g:H ⟶ I):
  (f ≫ g).onVp p=g.onVp p ∘ₗ f.onVp p:=by
 unfold NatHom.onVp
 rw [onTp_comp,LinearMap.baseChange_comp]
@[simp] theorem onVp_id:(𝟙 G:G ⟶ G).onVp p=LinearMap.id:=by
 unfold NatHom.onVp
 rw [onTp_id,LinearMap.baseChange_id]
@[simp] theorem onVp_add (f g:G ⟶ H):
  (f+g).onVp p=f.onVp p+g.onVp p:=by
 unfold NatHom.onVp
 rw [onTp_add,LinearMap.baseChange_add]
@[simp] theorem onVp_zero:(0:G ⟶ H).onVp p=0:=by
 unfold NatHom.onVp
 rw [onTp_zero,LinearMap.baseChange_zero]
lemma onVp_comm (f:G ⟶ H) (σ:GalAbs K):
  f.onVp p ∘ₗ G.ρV p σ=H.ρV p σ ∘ₗ f.onVp p:=by
 unfold NatHom.onVp ρV
 rw [Representation.baseChange_apply,Representation.baseChange_apply,
  ← LinearMap.baseChange_comp, ← LinearMap.baseChange_comp,onTp_comm]
lemma onVp_intertwines (f:G ⟶ H) (σ:GalAbs K) (x:G.Vp p):
  f.onVp p (G.ρV p σ x)=H.ρV p σ (f.onVp p x):=
 LinearMap.congr_fun (onVp_comm p f σ) x
end
section
def NatHom.onVpC (f:G ⟶ H) (p:Nat.Primes) [Algebra ℚ_[p] ℂ]:
  G.VpC p →ₗ[ℂ] H.VpC p:=
 (f.onVp p).baseChange ℂ
variable (p:Nat.Primes) [Algebra ℚ_[p] ℂ]
@[simp] theorem onVpC_tmul (f:G ⟶ H) (a:ℂ) (x:G.Vp p):
  f.onVpC p (a ⊗ₜ x)=a ⊗ₜ (f.onVp p x):=rfl
@[simp] theorem onVpC_comp (f:G ⟶ H) (g:H ⟶ I):
  (f ≫ g).onVpC p=g.onVpC p ∘ₗ f.onVpC p:=by
 unfold NatHom.onVpC
 rw [onVp_comp,LinearMap.baseChange_comp]
@[simp] theorem onVpC_id:(𝟙 G:G ⟶ G).onVpC p=LinearMap.id:=by
 unfold NatHom.onVpC
 rw [onVp_id,LinearMap.baseChange_id]
@[simp] theorem onVpC_add (f g:G ⟶ H):
  (f+g).onVpC p=f.onVpC p+g.onVpC p:=by
 unfold NatHom.onVpC
 rw [onVp_add,LinearMap.baseChange_add]
@[simp] theorem onVpC_zero:(0:G ⟶ H).onVpC p=0:=by
 unfold NatHom.onVpC
 rw [onVp_zero,LinearMap.baseChange_zero]
lemma onVpC_comm (f:G ⟶ H) (σ:GalAbs K):
  f.onVpC p ∘ₗ G.ρVC p σ=H.ρVC p σ ∘ₗ f.onVpC p:=by
 unfold NatHom.onVpC ρVC
 rw [Representation.baseChange_apply ℂ,Representation.baseChange_apply ℂ,
  ← LinearMap.baseChange_comp, ← LinearMap.baseChange_comp,onVp_comm]
lemma onVpC_intertwines (f:G ⟶ H) (σ:GalAbs K) (x:G.VpC p):
  f.onVpC p (G.ρVC p σ x)=H.ρVC p σ (f.onVpC p x):=
 LinearMap.congr_fun (onVpC_comm p f σ) x
end
section
variable (p:Nat.Primes)
def onTpAdd:(G ⟶ H) →+ (G.Tp p →ₗ[ℤ_[p]] H.Tp p) where
 toFun f:=f.onTp p
 map_zero':=onTp_zero p
 map_add':=onTp_add p
@[simp] theorem onTp_nsmul (n:ℕ) (f:G ⟶ H):
  (n•f).onTp p=n•f.onTp p:=map_nsmul (onTpAdd p) _ _
@[simp] theorem onTp_zsmul (n:ℤ) (f:G ⟶ H):
  (n•f).onTp p=n•f.onTp p:=map_zsmul (onTpAdd p) _ _
@[simp] theorem onTp_neg (f:G ⟶ H):
  (-f).onTp p = -f.onTp p:=map_neg (onTpAdd p) _
@[simp] theorem onTp_sub (f g:G ⟶ H):
  (f-g).onTp p=f.onTp p-g.onTp p:=map_sub (onTpAdd p) _ _
def onTpEnd:End G →+* Module.End ℤ_[p] (G.Tp p) where
 toFun f:=f.asHom.onTp p
 map_zero':=onTp_zero p
 map_add' f g:=onTp_add p f.asHom g.asHom
 map_one':=onTp_id p
 map_mul' f g:=onTp_comp p g.asHom f.asHom
@[simp] theorem onTpEnd_apply (u:End G):onTpEnd p u=u.asHom.onTp p:=rfl
def isoTp (e:G ≅ H):(Representation.Equiv (G.ρT p) (H.ρT p)):=
 .ofLinearEquiv (.ofLinearMap (e.hom.onTp p) (e.inv.onTp p)
  (by rw [← onTp_comp,e.inv_hom_id,onTp_id])
  (by rw [← onTp_comp,e.hom_inv_id,onTp_id]))
  (onTp_intertwines p e.hom)
@[simp] theorem isoTp_apply (e:G ≅ H) (x:G.Tp p):
  isoTp p e x=e.hom.onTp p x:=rfl
end
section
variable (p:Nat.Primes)
def onVpAdd:(G ⟶ H) →+ (G.Vp p →ₗ[ℚ_[p]] H.Vp p) where
 toFun f:=f.onVp p
 map_zero':=onVp_zero p
 map_add':=onVp_add p
@[simp] theorem onVp_nsmul (n:ℕ) (f:G ⟶ H):
  (n•f).onVp p=n•f.onVp p:=map_nsmul (onVpAdd p) _ _
@[simp] theorem onVp_zsmul (n:ℤ) (f:G ⟶ H):
  (n•f).onVp p=n•f.onVp p:=map_zsmul (onVpAdd p) _ _
@[simp] theorem onVp_neg (f:G ⟶ H):
  (-f).onVp p = -f.onVp p:=map_neg (onVpAdd p) _
@[simp] theorem onVp_sub (f g:G ⟶ H):
  (f-g).onVp p=f.onVp p-g.onVp p:=map_sub (onVpAdd p) _ _
def onVpEnd:End G →+* Module.End ℚ_[p] (G.Vp p) where
 toFun f:=f.asHom.onVp p
 map_zero':=onVp_zero p
 map_add' f g:=onVp_add p f.asHom g.asHom
 map_one':=onVp_id p
 map_mul' f g:=onVp_comp p g.asHom f.asHom
@[simp] theorem onVpEnd_apply (u:End G):onVpEnd p u=u.asHom.onVp p:=rfl
def isoVp (e:G ≅ H):(Representation.Equiv (G.ρV p) (H.ρV p)):=
 .ofLinearEquiv (.ofLinearMap (e.hom.onVp p) (e.inv.onVp p)
  (by rw [← onVp_comp,e.inv_hom_id,onVp_id])
  (by rw [← onVp_comp,e.hom_inv_id,onVp_id]))
  (onVp_intertwines p e.hom)
@[simp] theorem isoVp_apply (e:G ≅ H) (x:G.Vp p):
  isoVp p e x=e.hom.onVp p x:=rfl
end
section
variable (p:Nat.Primes) [Algebra ℚ_[p] ℂ]
def onVpCAdd:(G ⟶ H) →+ (G.VpC p →ₗ[ℂ] H.VpC p) where
 toFun f:=f.onVpC p
 map_zero':=onVpC_zero p
 map_add':=onVpC_add p
@[simp] theorem onVpC_nsmul (n:ℕ) (f:G ⟶ H):
  (n•f).onVpC p=n•f.onVpC p:=map_nsmul (onVpCAdd p) _ _
@[simp] theorem onVpC_zsmul (n:ℤ) (f:G ⟶ H):
  (n•f).onVpC p=n•f.onVpC p:=map_zsmul (onVpCAdd p) _ _
@[simp] theorem onVpC_neg (f:G ⟶ H):
  (-f).onVpC p = -f.onVpC p:=map_neg (onVpCAdd p) _
@[simp] theorem onVpC_sub (f g:G ⟶ H):
  (f-g).onVpC p=f.onVpC p-g.onVpC p:=map_sub (onVpCAdd p) _ _
def onVpCEnd:End G →+* Module.End ℂ (G.VpC p) where
 toFun f:=f.asHom.onVpC p
 map_zero':=onVpC_zero p
 map_add' f g:=onVpC_add p f.asHom g.asHom
 map_one':=onVpC_id p
 map_mul' f g:=onVpC_comp p g.asHom f.asHom
@[simp] theorem onVpCEnd_apply (u:End G):onVpCEnd p u=u.asHom.onVpC p:=rfl
def isoVpC (e:G ≅ H):(Representation.Equiv (G.ρVC p) (H.ρVC p)):=
 .ofLinearEquiv (.ofLinearMap (e.hom.onVpC p) (e.inv.onVpC p)
  (by rw [← onVpC_comp,e.inv_hom_id,onVpC_id])
  (by rw [← onVpC_comp,e.hom_inv_id,onVpC_id]))
  (onVpC_intertwines p e.hom)
@[simp] theorem isoVpC_apply (e:G ≅ H) (x:G.VpC p):
  isoVpC p e x=e.hom.onVpC p x:=rfl
end
end BSD.Common.GS
end CurveBSD
end
section
open CategoryTheory
namespace CurveBSD
open CategoryTheory
namespace BSD.Common
namespace CRep
variable {G:Type} [Group G] [TopologicalSpace G]
variable {X Y:CRep ℤ G}
abbrev ctors (X:CRep ℤ G) (n:ℕ):CRep ℤ G:=
 of (W:=ntors X n) {
  toFun:=fun g => (ntors.map n (X.ρ g).toAddMonoidHom).toIntLinearMap
  map_one':=by rw [map_one]; rfl
  map_mul':=fun g h => by rw [map_mul]; rfl
 } ((X.cont.comp (continuous_fst.prodMk
  (continuous_subtype_val.comp continuous_snd))).subtype_mk _)
@[simp] theorem ctors_ρ_val (X:CRep ℤ G) (n:ℕ) (g:G) (x:X.ctors n):
  ((X.ctors n).ρ g x:X)=X.ρ g (x:X):=rfl
def ctorsIncl (X:CRep ℤ G) (n:ℕ):X.ctors n ⟶ X:=
 Hom.ofAdd (ntors X n).subtype (fun _ _ => rfl) continuous_subtype_val
def Hom.ctors (f:X ⟶ Y) (n:ℕ):X.ctors n ⟶ Y.ctors n:=
 Hom.ofAdd (ntors.map n f.hom.toAddMonoidHom)
  (fun _ _ => Subtype.ext (f.comm _ _))
  ((f.cont.comp continuous_subtype_val).subtype_mk _)
@[simp] theorem ctorsIncl_apply (X:CRep ℤ G) (n:ℕ) (x:X.ctors n):
  X.ctorsIncl n x=(x:X):=rfl
@[simp] theorem ctors_apply_val (f:X ⟶ Y) (n:ℕ) (x:X.ctors n):
  (f.ctors n x:Y)=f (x:X):=rfl
abbrev tate (X:CRep ℤ G) [DiscreteTopology X] (p:Nat.Primes):CRep ℤ_[p] G:=
 of (W:=Tate p X) (Tate.rep X.ab.ρ) (Tate.continuous_rep _ X.cont)
@[simp] theorem tate_ρ_apply (X:CRep ℤ G) [DiscreteTopology X] (p:Nat.Primes)
  (g:G) (x:X.tate p) (n:ℕ):
  (X.tate p).ρ g x n=X.ρ g (x n):=rfl
def Hom.tate [DiscreteTopology X] [DiscreteTopology Y] (f:X ⟶ Y)
  (p:Nat.Primes):X.tate p ⟶ Y.tate p:=
 ⟨Tate.map f.hom.toAddMonoidHom,
  fun _ _ => Tate.ext fun _ => f.comm _ _,
  Tate.continuous_iff.mpr fun n => f.cont.comp (Tate.continuous_iff.mp continuous_id n)⟩
@[simp] theorem tate_apply [DiscreteTopology X] [DiscreteTopology Y] (f:X ⟶ Y)
  (p:Nat.Primes) (x:X.tate p) (n:ℕ):
  f.tate p x n=f (x n):=rfl
end CRep
namespace ntors
variable {p n:ℕ} {A:Type*} [AddCommGroup A]
lemma nsmul_congr (x:ntors A n) {i j:ℕ} (h:(i:ZMod n)=j):
  i•x=j•x:=by
 have f (k:ℕ):k•x=(k % n)•x:=by
  conv_lhs => rw [← Nat.mod_add_div k n]
  rw [add_smul,mul_comm n,mul_smul,ntors.smul,smul_zero,add_zero]
 rw [f i,f j,show i % n=j % n from (ZMod.natCast_eq_natCast_iff ..).mp h]
variable [Fact p.Prime]
instance:SMul ℤ_[p] (ntors A (p^n)):=
 ⟨fun z x => (PadicInt.toZModPow n z).val•x⟩
lemma padic_smul (z:ℤ_[p]) (x:ntors A (p^n)):
  z•x=(PadicInt.toZModPow n z).val•x:=rfl
instance:Module ℤ_[p] (ntors A (p^n)) :=
 { smul_zero _:=by rw [padic_smul,smul_zero]
 , zero_smul x:=by simp [padic_smul]
 , smul_add _ _ _:=by rw [padic_smul,smul_add]; rfl
 , one_smul x:=(nsmul_congr x (j:=1) (by simp)).trans (one_smul ℕ x)
 , mul_smul _ _ _:=by
    rw [padic_smul,padic_smul,padic_smul, ← mul_smul]
    exact nsmul_congr _ (by simp)
 , add_smul _ _ _:=by
    rw [padic_smul,padic_smul,padic_smul, ← add_smul]
    exact nsmul_congr _ (by simp) }
instance [TopologicalSpace A] [IsTopologicalAddGroup A]:
  ContinuousSMul ℤ_[p] (ntors A (p^n)) where
 continuous_smul:=by
  have:ContinuousSMul ℕ (ntors A (p^n)):=
   ⟨continuous_prod_of_discrete_left.mpr fun _ => continuous_id.nsmul _⟩
  exact ((Tate.continuous_val_toZModPow (p:=⟨p,Fact.out⟩) n).comp continuous_fst).smul
   continuous_snd
end ntors
def Tate.projP {p:Nat.Primes} {A:Type*} [AddCommGroup A] (n:ℕ):
  Tate p A →ₗ[ℤ_[p]] ntors A ((p:ℕ)^n) where
 __:=Tate.proj n
 map_smul' _ _:=rfl
namespace CRep
variable {G:Type} [Group G] [TopologicalSpace G]
variable {X Y:CRep ℤ G}
abbrev ctorsP (X:CRep ℤ G) (p:Nat.Primes) (n:ℕ):CRep ℤ_[p] G:=
 of (W:=ntors X ((p:ℕ)^n)) {
  toFun:=fun g => {
   __:=((X.ctors _).ρ g).toAddMonoidHom
   map_smul':=fun _ x => map_nsmul ((X.ctors _).ρ g) _ x
  }
  map_one':=LinearMap.ext fun x => LinearMap.congr_fun (map_one (X.ctors _).ρ) x
  map_mul':=fun g h => LinearMap.ext fun x => LinearMap.congr_fun (map_mul (X.ctors _).ρ g h) x
 } (X.ctors _).cont
@[simp] theorem ctorsP_ρ_val (X:CRep ℤ G) (p:Nat.Primes) (n:ℕ)
  (g:G) (x:X.ctorsP p n):
  ((X.ctorsP p n).ρ g x:X)=X.ρ g (x:X):=rfl
def Hom.ctorsP (f:X ⟶ Y) (p:Nat.Primes) (n:ℕ):
  X.ctorsP p n ⟶ Y.ctorsP p n where
 hom:={
  __:=(f.ctors _).hom.toAddMonoidHom
  map_smul':=fun _ x => map_nsmul (f.ctors _).hom _ x
 }
 comm:=(f.ctors _).comm
 cont:=(f.ctors _).cont
@[simp] theorem ctorsP_apply_val (f:X ⟶ Y) (p:Nat.Primes)
  (n:ℕ) (x:X.ctorsP p n):
  (f.ctorsP p n x:Y)=f (x:X):=rfl
def tateProj (X:CRep ℤ G) [DiscreteTopology X] (p:Nat.Primes) (n:ℕ):
  X.tate p ⟶ X.ctorsP p n where
 hom:=Tate.projP n
 comm _ _:=rfl
 cont:=(Tate.continuous_iff.mp continuous_id n).subtype_mk _
@[simp] theorem tateProj_val (X:CRep ℤ G) [DiscreteTopology X] (p:Nat.Primes)
  (n:ℕ) (x:X.tate p):
  (X.tateProj p n x:X)=x n:=rfl
end CRep
namespace ntors
variable {A B:Type*} [AddCommGroup A] [AddCommGroup B] {p m n:ℕ} [Fact p.Prime]
lemma padic_smul_eq_of_le (z:ℤ_[p]) (x:ntors A (p^m)) (h:m≤n):
  z•x=(PadicInt.toZModPow n z).val•x:=by
 rw [padic_smul]
 apply nsmul_congr
 rw [ZMod.natCast_zmod_val, ← PadicInt.zmod_cast_comp_toZModPow m n h,
  RingHom.comp_apply]
 exact (congrArg _ (ZMod.natCast_zmod_val _).symm).trans (map_natCast _ _)
def toPadicLinear (f:ntors A (p^m) →+ ntors B (p^n)):
  ntors A (p^m) →ₗ[ℤ_[p]] ntors B (p^n) where
 __:=f
 map_smul' z x:=by
  rw [RingHom.id_apply,padic_smul_eq_of_le _ _ (le_max_left m n),
   padic_smul_eq_of_le _ _ (le_max_right m n)]
  exact map_nsmul f _ _
def lower (h:m≤n):
  ntors A (p^n) →ₗ[ℤ_[p]] ntors A (p^m):=
 toPadicLinear ((p^(n-m)•(ntors A (p^n)).subtype).codRestrict _
  fun x => mem_iff.mpr (by
   rw [AddMonoidHom.smul_apply, ← mul_smul, ← pow_add,Nat.add_sub_of_le h]
   exact smul_val x))
@[simp] theorem lower_val (h:m≤n) (x:ntors A (p^n)):
  (lower h x:A)=p^(n-m)•(x:A):=rfl
def raise (h:m≤n):
  ntors A (p^m) →ₗ[ℤ_[p]] ntors A (p^n):=
 toPadicLinear ((ntors A (p^m)).subtype.codRestrict _
  fun x => mem_iff.mpr (by
   rw [← Nat.sub_add_cancel h,pow_add,mul_smul]
   exact (congrArg _ (smul_val x)).trans (smul_zero _)))
@[simp] theorem raise_val (h:m≤n) (x:ntors A (p^m)):
  (raise h x:A)=x:=rfl
end ntors
@[simp] theorem Tate.lower_proj {p:Nat.Primes} {A:Type*} [AddCommGroup A]
  (x:Tate p A) {m n:ℕ} (h:m≤n):
  ntors.lower h (x.proj n)=x.proj m:=by
 apply Subtype.ext
 rw [ntors.lower_val,Tate.proj_val,Tate.proj_val]
 induction n,h using Nat.le_induction with
 | base => simp
 | succ n h ih => rw [Nat.succ_sub h,pow_succ,mul_smul,Tate.step,ih]
namespace CRep
variable {G:Type} [Group G] [TopologicalSpace G]
variable (X:CRep ℤ G) (p:Nat.Primes) {m n:ℕ}
def ctorsLower (h:m≤n):X.ctorsP p n ⟶ X.ctorsP p m where
 hom:=ntors.lower h
 comm g _:=Subtype.ext (map_nsmul (X.ρ g) _ _).symm
 cont:=(continuous_subtype_val.nsmul _).subtype_mk _
@[simp] theorem ctorsLower_val (h:m≤n) (x:X.ctorsP p n):
  (X.ctorsLower p h x:X)=(p:ℕ)^(n-m)•(x:X):=rfl
def ctorsRaise (h:m≤n):X.ctorsP p m ⟶ X.ctorsP p n where
 hom:=ntors.raise h
 comm _ _:=rfl
 cont:=continuous_subtype_val.subtype_mk _
@[simp] theorem ctorsRaise_val (h:m≤n) (x:X.ctorsP p m):
  (X.ctorsRaise p h x:X)=x:=rfl
@[simp] theorem tateProj_ctorsLower [DiscreteTopology X] (h:m≤n):
  X.tateProj p n ≫ X.ctorsLower p h=X.tateProj p m:=
 hom_ext fun x => Tate.lower_proj x h
end CRep
end BSD.Common
end CurveBSD
end
section
open CategoryTheory
namespace CurveBSD.BSD.H.Row
open CategoryTheory
open scoped Classical
namespace Reg
variable {I:Type} {m:Menu I} {R:Type} [CommRing R]
 {X Y Z W:Reg m R}
def frame (e:X.grade=Y.grade):SumFrame X Y (X.add Y e):=
 have h₁:Allowed (X:=X) (Y:=X.add Y e) (Mat.inl X.shape Y.shape R):=
  Allowed.graph (X:=X) (Y:=X.add Y e) (f:=fun _ => Sum.inl) rfl fun _ => Sum.inl_injective
 have h₂:Allowed (X:=Y) (Y:=X.add Y e) (Mat.inr X.shape Y.shape R):=
  Allowed.graph (X:=Y) (Y:=X.add Y e) (f:=fun _ => Sum.inr) e.symm fun _ => Sum.inr_injective
 {
 inl:=⟨_,h₁⟩
 inr:=⟨_,h₂⟩
 fst:=⟨_,h₁.tr⟩
 snd:=⟨_,h₂.tr⟩
 inl_fst:=ext Mat.fst_inl
 inr_fst:=ext Mat.fst_inr
 inl_snd:=ext Mat.snd_inl
 inr_snd:=ext Mat.snd_inr
 total:=ext Mat.sum_proj }
@[simp] theorem tr_frame_inl (e:X.grade=Y.grade):tr (frame e).inl=(frame e).fst:=rfl
@[simp] theorem tr_frame_inr (e:X.grade=Y.grade):tr (frame e).inr=(frame e).snd:=rfl
@[simp] theorem tr_frame_fst (e:X.grade=Y.grade):tr (frame e).fst=(frame e).inl:=rfl
@[simp] theorem tr_frame_snd (e:X.grade=Y.grade):tr (frame e).snd=(frame e).inr:=rfl
lemma iso_of (g:X.grade=Y.grade) (h:X.cnt=Y.cnt):Nonempty (X ≅ Y):=by
 obtain ⟨e⟩:=Reindex.of_card_eq (A:=X.shape) (B:=Y.shape)
  fun i => by rw [card,card,g,h]
 exact ⟨perm ⟨g,e⟩⟩
section
variable [Nonempty I] [CharZero R]
lemma nonzero (X:Reg m R):𝟙 X≠0:=by
 intro h
 obtain ⟨i⟩ := ‹Nonempty I›
 obtain ⟨a⟩:Nonempty (X.shape i):=inferInstance
 have:=congrArg (fun f => mat f i a a) h
 simp at this
lemma same {f:X ⟶ Y} {g:Y ⟶ X} (e:f ≫ g=𝟙 X):X.grade=Y.grade:=by
 by_contra h
 rw [cross h f,Limits.zero_comp] at e
 exact X.nonzero e.symm
lemma of_iso (e:X ≅ Y):X.grade=Y.grade∧X.cnt=Y.cnt:=by
 have g:=same e.hom_inv_id
 refine ⟨g, ?_⟩
 obtain ⟨i⟩ := ‹Nonempty I›
 have h:=congrArg (fun f => Matrix.trace (mat f i)) e.hom_inv_id
 have k:=congrArg (fun f => Matrix.trace (mat f i)) e.inv_hom_id
 simp only [mat_comp,Mat.mm_apply,mat_id,Mat.one_apply,Matrix.trace_one] at h k
 rw [Matrix.trace_mul_comm,k] at h
 have q:X.shape.card i=Y.shape.card i:=Nat.cast_injective h.symm
 rw [card,card,g] at q
 exact Nat.eq_of_mul_eq_mul_left (Y.grade_pos i) q
end
section
variable (s:SumFrame X Y Z)
def joinMat:Mat Z.shape (X.shape+Y.shape) R:=Mat.cols (mat s.inl) (mat s.inr)
def splitMat:Mat (X.shape+Y.shape) Z.shape R:=Mat.rows (mat s.fst) (mat s.snd)
@[simp] theorem join_split:(Mat.mm (joinMat s) (splitMat s))=1:=by
 unfold joinMat splitMat
 rw [Mat.cols_rows]
 exact congrArg mat s.total
@[simp] theorem split_join:(Mat.mm (splitMat s) (joinMat s))=1:=by
 apply Mat.ext_rows <;> apply Mat.ext_cols <;>
  simp [joinMat,splitMat, ← mat_comp]
@[simp] theorem join_split_assoc {A} (x:Mat Z.shape A R):
  (Mat.mm (joinMat s) ((Mat.mm (splitMat s) x)))=x:=by rw [← Mat.mm_assoc]; simp
@[simp] theorem split_join_assoc {A} (x:Mat (X.shape+Y.shape) A R):
  (Mat.mm (splitMat s) ((Mat.mm (joinMat s) x)))=x:=by rw [← Mat.mm_assoc]; simp
variable {A B} (t:SumFrame A B W)
end
end Reg
end CurveBSD.BSD.H.Row
end
section
open CategoryTheory
namespace CurveBSD.BSD.H.Row
open CategoryTheory MonoidalCategory H2
variable {I:Type} [Nonempty I]
abbrev Menu.rig (m:Menu I) (R:Type) [CommRing R] [CharZero R]:Rig where
 Ob:=Reg m R
 count:=Reg.cnt
 pos':=Reg.cnt_pos
 mul' _ _:=rfl
 unit':=rfl
 iso' e:=(Reg.of_iso e).2
 rel x y:=x.grade=y.grade
 equiv':=⟨fun _ => rfl,Eq.symm,Eq.trans⟩
 single' x:=by obtain ⟨y,h,e⟩:=x.exists_bare; exact ⟨y,e.symm,h⟩
 sum' {x y} h:=⟨x.add y h,rfl,⟨Reg.frame h⟩⟩
 has_iso':=Reg.iso_of
 nz':=Reg.nonzero
 sparse' f h:=of_not_not fun g => h (Reg.cross g f)
variable {m:Menu I} {R:Type} [CommRing R] [CharZero R]
lemma rig_gd (X Y:m.rig R):Gd X Y ↔ Reg.grade X=Reg.grade Y:=Iff.rfl
abbrev Reg.obj (X:Reg m R):m.rig R:=X
namespace Menu
variable {X Y:m.rig R}
abbrev sum (X Y:m.rig R) (h:X.grade=Y.grade):m.rig R:=X.add Y h
abbrev frame (h:X.grade=Y.grade):SumFrame X Y (sum X Y h):=Reg.frame h
abbrev perm (e:Reg.Renum X Y):X ≅ Y:=Reg.perm e
end Menu
end CurveBSD.BSD.H.Row
end
section
open Filter
namespace CurveBSD.BSD.P1.Hecke
open Common ArtinRep CFT
open Topology Filter
open scoped ComplexConjugate
variable {K:Type} [Field K] [NumberField K] [Places K]
section Ship
variable (m:GChar K)
private structure Match (r:Ray K):Prop where
 ker:r.χ.ker=m.classNorm
 unr (v):r.Unr v ↔ m.unr v
 pi (v) (h:m.unr v):
  r.atV (.finite v) (DVR.π v)=QZ.e (m.χ v.arithFrob)
 arch (w:IPlace K):r.atV (.infinite w) (-1)=1 ↔ m.χ w.conj=1
 loc (v) (x):r.atV (.finite v) x=1 ↔ x∈m.N (.finite v)
private lemma partner : ∃ r,Match m r:=by
 obtain ⟨b⟩:=exists_artinLift m.χ m.small
 have norm v x:b.loc v x=1 ↔ x∈m.N v:=b.norm v x
 have cont v:Continuous (b.loc v):=by
  refine continuous_of_continuousAt_one _ (tendsto_const_nhds.congr' ?_)
  filter_upwards [(m.N_open v).mem_nhds (m.N v).one_mem] with x hx
  exact (map_one _).trans ((norm v x).mpr hx).symm
 obtain ⟨f,_,prod,loc⟩:=assemble b.loc cont
  (m.N_tail.mono fun v hv x hx => (norm _ _).mpr (hv hx)) b.prod
 have ho:IsOpen (f.ker:Set (Classes K)):=by
  refine Subgroup.isOpen_mono ?_ m.classNorm_open
  rintro _ ⟨x,hx,rfl⟩
  have hv v:=(norm _ _).mpr (hx v)
  exact (prod x).trans (by simp [hv])
 have matchV v (h:m.unr v):m.Match f v:=by
  refine ⟨h,fun x => (loc _ _).trans ?_⟩
  exact b.frob v h _ _ (DVR.mod v x)
 have ke:m.classNorm=f.ker:=m.reciprocity f ho (m.tail.mono matchV)
 let r:Ray K:={
  χ:=QZ.e.comp f
  small:=by
   filter_upwards [ho.mem_nhds f.ker.one_mem] with x hx
   exact (map_eq_one_iff _ QZ.inj).mpr hx
  finite:=⟨_,m.pos,fun x => by
   rw [← map_pow,MonoidHom.comp_apply,map_eq_one_iff _ QZ.inj, ← m.classNorm_index,ke]
   exact f.ker.pow_index_mem x⟩ }
 have eq v x:r.atV v x=1 ↔ b.loc v x=1:=
  (map_eq_one_iff _ QZ.inj).trans (by rw [MonoidHom.comp_apply,loc])
 refine ⟨r, ?_, ?_, ?_, ?_,fun v x => (eq _ _).trans (norm _ _)⟩
 · rw [ke]
   ext x; exact map_eq_one_iff _ QZ.inj
 · intro v
   simp_rw [Ray.Unr,eq]
   refine Iff.trans ?_ (b.unram v).symm
   exact forall_congr' fun x => imp_congr (U_finite v x) Iff.rfl
 · intro v h
   change QZ.e (f (lip _ _))=_
   rw [(matchV v h).2,DVR.ord_pi,zpow_one]
 · intro w
   rw [eq,norm,m.arch_minus]
variable {m}
private lemma Match.triv {r:Ray K} (g:Match m r):r.χ=1 ↔ m.χ.ker=⊤:=by
 have:r.χ=1 ↔ r.χ.ker=⊤:=by
  constructor
  · intro h
    rw [h]; exact top_unique (fun _ _ => rfl)
  · intro h
    apply DFunLike.ext; intro x; change x∈r.χ.ker
    rw [h]; trivial
 rw [this,g.ker, ← Subgroup.index_eq_one,m.classNorm_index,GChar.order,
  ← Subgroup.index_ker,Subgroup.index_eq_one]
end Ship
variable (A:ArtinRep K) (d:A.dim=1)
omit [Places K] in
include d in
private lemma lift : ∃ m:GChar K,
  (∀ g,QZ.e (m.χ g)=A.character g)∧m.χ.ker=A.ρ.ker:=by
 obtain ⟨μ,h⟩:=QZ.lift_hom (A.linearCharacter d)
  (fun g => ⟨_,A.imageOrder_pos,A.character_pow_imageOrder d g⟩)
 have k:μ.ker=A.ρ.ker:=by
  ext g
  rw [MonoidHom.mem_ker, ← map_eq_one_iff _ QZ.inj,h]
  exact A.character_eq_one_iff d _
 exact ⟨⟨μ,k.symm ▸ A.openKer⟩,h,k⟩
private def line:GChar K:=(lift A d).choose
omit [Places K] in
private lemma line_e (g):QZ.e ((line A d).χ g)=A.character g:=
 (lift A d).choose_spec.1 _
omit [Places K] in
private lemma line_ker:(line A d).χ.ker=A.ρ.ker:=(lift A d).choose_spec.2
private def ray:Ray K:=(partner (line A d)).choose
private lemma ray_match:Match (line A d) (ray A d):=(partner (line A d)).choose_spec
private lemma ray_triv:(ray A d).χ=1 ↔ A.ρ.ker=⊤:=by rw [(ray_match A d).triv,line_ker]
open Module
private lemma inv_zero {G V:Type} [Group G] [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  (ρ:Representation ℂ G V) (hd:finrank ℂ V=1) (h:ρ.ker≠⊤):
  finrank ℂ ρ.invariants=0:=by
 by_contra e
 have b:ρ.invariants=⊤:=
  Submodule.eq_top_of_finrank_eq (le_antisymm (Submodule.finrank_le _) (by omega))
 refine h (top_unique (fun g _ => ?_))
 ext x
 exact (show x∈ρ.invariants by rw [b]; trivial) g
private lemma pole:(ray A d).pole=A.invDim:=by
 unfold Ray.pole FiniteRep.invDim
 split
 next h =>
  have e:A.ρ.invariants=⊤:=by
   refine top_unique (fun x _ g => ?_)
   have:A.ρ g=1:=show g∈A.ρ.ker by rw [(ray_triv _ _).mp h]; trivial
   rw [this]; rfl
  rw [e,finrank_top]
  exact d.symm
 next h => rw [inv_zero _ d ((ray_triv _ _).not.mp h)]
open Polynomial
omit [Places K] [NumberField K] in
include d in
private lemma charpoly (g):(A.ρ g).charpoly=X-C (A.character g):=by
 rw [A.action d]
 simpa only [neg_smul,neg_neg,zero_add,LinearMap.charpoly_zero,
  show finrank ℂ A=1 from d,pow_one,X_comp,map_neg,sub_eq_add_neg] using
   LinearMap.charpoly_sub_smul (0:Module.End ℂ A) (-A.character g)
private lemma euler:(ray A d).euler=A.euler:=by
 funext v
 have g:=ray_match A d
 unfold ArtinRep.euler
 have k:(line A d).unr v ↔ v.inertia≤A.ρ.ker:=by rw [GChar.unr,line_ker]
 by_cases h:(line A d).unr v
 · rw [Ray.euler_unr _ ((g.unr v).mpr h),g.pi _ h,line_e,
    frobPoly_unramified _ _ _ (k.mp h),FPlace.frob_false,charpoly A d]
 · rw [Ray.euler_ram _ ((g.unr v).not.mpr h)]
   refine ((frobPoly_monic ..).natDegree_eq_zero.mp ?_).symm
   rw [frobPoly_eq,LinearMap.charpoly_natDegree]
   apply inv_zero _ d
   intro e
   apply h
   refine k.mpr (fun x hx => ?_)
   exact e.ge (show (⟨x,hx⟩:v.inertia)∈(⊤:Subgroup _) from trivial)
private lemma sign (w:IPlace K):
  (ray A d).pos w=A.dPlusAt w∧(ray A d).neg w=A.dMinusAt w:=by
 have t:(ray A d).atV (.infinite w) (-1)=1 ↔ A.character w.conj=1:=
  ((ray_match A d).arch w).trans (by rw [← line_e A d,map_eq_one_iff _ QZ.inj])
 unfold Ray.pos Ray.neg
 by_cases h:w.IsReal
 · rcases A.sign_even_odd w h d with ⟨c,p,n⟩ | ⟨c,p,n⟩ <;>
    norm_num [t,w.localDegree_eq_one_iff.mpr h,c,p,n]
 · simp [w.localDegree_eq_one_iff,h,A.dPlusAt_complex _ h,A.dMinusAt_complex _ h,d]
private lemma plus:(ray A d).plus=(A.coind ℚ).dPlus:=by
 let:=Fintype.ofFinite (IPlace K)
 rw [Ray.plus,finsum_eq_sum_of_fintype,dPlus_coind]
 exact Finset.sum_congr rfl (fun w _ => (sign A d w).1)
private lemma minus:(ray A d).minus=(A.coind ℚ).dMinus:=by
 let:=Fintype.ofFinite (IPlace K)
 rw [Ray.minus,finsum_eq_sum_of_fintype,dMinus_coind]
 exact Finset.sum_congr rfl (fun w _ => (sign A d w).2)
private lemma triv_ray (h:(triv K).dim=1):(ray (triv K) h).χ=1:=
 (ray_triv ..).mpr (top_unique (fun _ _ => rfl))
include d in
lemma line_continuation:
  ∃ f:ℂ → ℂ,
   (∀ s:ℂ,1<s.re →
    f s=(s*(s-1))^A.invDim*Y (A.coind ℚ) s*A.euler.L s) ∧
   Differentiable ℂ f ∧
   (∃ C:ℝ,0<C ∧ ∀ z:ℂ,z.re∈Set.Icc (-1) 2 → ‖f z‖ ≤ C*(1 + ‖z‖)^2) ∧
   ∃ ε:ℂ, ‖ε‖ = 1∧(A=ArtinRep.triv K → ε=1) ∧
    ∀ z:ℂ,conj (f (1-conj z))=ε*f z:=by
 obtain ⟨f,h⟩:=(ray A d).continuation
 obtain ⟨ε,u,t,e⟩:=h.fe
 refine ⟨f,fun s hs => ?_,h.diff,h.growth,ε,u, ?_,e⟩
 · rw [h.right _ hs,pole,Ray.completed,Ray.unscaled,plus,minus,euler,
    Duty.line_logConductor A d _ (line_ker A d) _ (ray_match A d).loc,Y,arch]
   ring
 · rintro rfl
   exact t (triv_ray d)
end CurveBSD.BSD.P1.Hecke
end
end
namespace CurveBSD.BSD.P1
section
open Common
open scoped ComplexConjugate
lemma hecke {K:Type} [Field K] [NumberField K] [Places K]
  (A:ArtinRep K) (hd:A.dim=1):
  ∃ f:ℂ → ℂ,
   (∀ s:ℂ,1<s.re →
    f s=(s*(s-1))^A.invDim*Y (A.coind ℚ) s*A.euler.L s) ∧
   Differentiable ℂ f ∧
   (∃ C:ℝ,0<C ∧ ∀ z:ℂ,z.re∈Set.Icc (-1) 2 → ‖f z‖ ≤ C*(1 + ‖z‖)^2) ∧
   ∃ ε:ℂ, ‖ε‖ = 1∧(A=ArtinRep.triv K → ε=1) ∧
    ∀ z:ℂ,conj (f (1-conj z))=ε*f z:=by
 exact Hecke.line_continuation A hd
end
section
open Common ArtinRep MFunc
open scoped ComplexConjugate
variable {K:Type} [Field K] [NumberField K]
private lemma line_aux (A:ArtinRep K) (hd:A.dim=1):
  let f:=xi (A.coind ℚ)
  Matches (raw (A.coind ℚ)) f∧f.FE∧(∀ z,0≤f.ord z) ∧
  (∃ C:ℝ,0<C ∧ ∀ z:ℂ,z.re∈Set.Icc (-1) 2 → ‖f z‖ ≤ C*(1 + ‖z‖)^2) ∧
  (A=triv K → ∀ z,conj (f (1-conj z))=f z):=by
 let:=Places.canonical K
 obtain ⟨F,hr,hf,hg,ε,he,ht,eqn⟩:=hecke A hd
 have hm (s:ℂ) (hs:1<s.re):F s=raw (A.coind ℚ) s:=(hr s hs).trans (raw_coind A hs).symm
 have h₂:1<(2:ℂ).re:=by norm_num
 let g:=ofEntire F (fun z => hf.analyticAt z) ⟨2,(hm 2 h₂).trans_ne (raw_ne _ h₂)⟩
 dsimp only
 rw [xi,continuation_eq (show Matches _ g from hm)]
 refine ⟨hm,FE.of_equation ε he eqn,fun z => ord_nonneg.mpr (hf.analyticAt z),hg, ?_⟩
 intro h z
 change conj (F _)=F z
 rw [eqn,ht h,one_mul]
private lemma xi_exists (A:ArtinRep ℚ):Matches (raw A) (xi A)∧(xi A).FE:=by
 obtain ⟨n,B,c,hd,h⟩:=brauer A
 have hm:=match_combo h _ (fun i => (line_aux _ (hd i)).1)
 rw [xi,continuation_eq hm]
 exact ⟨hm,FE.prod _ _ (fun i _ => (line_aux _ (hd i)).2.1.zpow _)⟩
lemma xi_right (A:ArtinRep ℚ):Matches (raw A) (xi A):=
 (xi_exists A).1
lemma xi_fe (A:ArtinRep ℚ):(xi A).FE:=
 (xi_exists A).2
lemma xi_coind_right [Places K] (A:ArtinRep K) (s:ℂ) (hs:1<s.re):
  xi (A.coind ℚ) s=(s*(s-1))^A.invDim*Y (A.coind ℚ) s*A.euler.L s:=
 (xi_right _ s hs).trans (raw_coind A hs)
section Relations
variable {A A':ArtinRep ℚ} {ι:Type} [Fintype ι] {B:ι → ArtinRep ℚ} {c:ι → ℤ}
lemma xi_combo (h:Combo A B c):xi A = ∏ i,xi (B i)^c i:=
 continuation_eq (match_combo h _ (fun _ => xi_right _))
lemma ord_combo (h:Combo A B c) (z:ℂ):
  (xi A).ord z = ∑ i,c i*(xi (B i)).ord z:=by
 simp [xi_combo h]
lemma xi_conj (h:Conj A A'):xi A=(xi A').conjugate:=by
 apply ext_right
 intro z hz
 rw [conjugate_apply,xi_right _ z hz,xi_right _ _ (by simpa),raw_conj h hz]
lemma xi_eq (h : ∀ g,A.character g=A'.character g):xi A=xi A':=by
 have he:Combo A (fun _:Unit => A') (fun _ => 1):=by intro g; simp [h]
 simpa using xi_combo he
lemma xi_coind_self (R:ArtinRep ℚ):xi (R.coind ℚ)=xi R:=
 xi_eq (character_coind_self _ R)
end Relations
lemma xi_line_nonneg (A:ArtinRep K) (hd:A.dim=1) (z:ℂ):
  0≤(xi (A.coind ℚ)).ord z:=
 (line_aux A hd).2.2.1 z
lemma xi_line_strip (A:ArtinRep K) (hd:A.dim=1):
  ∃ C:ℝ,0<C ∧ ∀ z:ℂ,z.re∈Set.Icc (-1) 2 →
   ‖xi (A.coind ℚ) z‖ ≤ C*(1 + ‖z‖)^2:=
 (line_aux _ hd).2.2.2.1
section Dedekind
variable (K)
lemma xi_triv_nonneg (z:ℂ):0≤(xi ((triv K).coind ℚ)).ord z:=
 xi_line_nonneg _ dim_triv z
private lemma xi_triv_boundary {s:ℂ} (hs:s.re=1):
  (xi ((triv K).coind ℚ)).ord s=0:=by
 let:=Places.canonical K
 have hm:=xi_coind_right (triv K)
 rw [invDim_triv] at hm
 exact trivial_boundary K (xi_triv_nonneg K) hm hs
end Dedekind
private lemma xi_line_boundary (A:ArtinRep K) (hd:A.dim=1) {s:ℂ} (hs:s.re=1):
  (xi (A.coind ℚ)).ord s=0:=by
 obtain ⟨E,_,_,_,n,B,hB,⟨i,hi⟩,h⟩:=cyclic A hd
 have he:=(ord_combo h s).symm.trans (xi_triv_boundary E hs)
 simp only [one_mul] at he
 rw [← hi]
 exact (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => xi_line_nonneg _ (hB j) s)).mp he i (Finset.mem_univ i)
theorem xi_right_ord (A : ArtinRep ℚ) {s : ℂ} (hs : 1 ≤ s.re) : (xi A).ord s = 0 := by
 rcases hs.eq_or_lt with he | he
 · obtain ⟨n,B,c,hd,h⟩:=brauer A
   rw [ord_combo h]
   exact Finset.sum_eq_zero fun i _ => by rw [xi_line_boundary _ (hd i) he.symm,mul_zero]
 · exact ord_zero.mpr ((xi_right A s he).trans_ne (raw_ne A he))
lemma xi_outside (A:ArtinRep ℚ) {s:ℂ} (hs : ¬InStrip s):(xi A).ord s=0:=by
 by_cases hs' : 1 ≤ s.re
 · exact xi_right_ord A hs'
 rw [← (xi_fe A).ord_reflect]
 exact xi_right_ord A (by
  simp
  exact le_of_not_gt fun hp => hs ⟨hp,not_le.mp hs'⟩)
lemma xi_inStrip (A:ArtinRep ℚ) {s:ℂ} (h:(xi A).ord s≠0):InStrip s:=by
 by_contra hs; exact h (xi_outside A hs)
end
end CurveBSD.BSD.P1
section
open Filter
namespace CurveBSD
namespace BSD.P1.MFunc
open Common Complex Filter Topology
variable {ι:Type*} [Euler.Base ι] {E:Euler ι}
variable {n p q:ℕ} {c:ℝ} {f:MFunc} {s:ℂ}
lemma right_ld (hE:E.Good 0)
  (h : ∀ s,1<s.re → f s=(s*(s-1))^n*arch p q c s*E.L s) (hs:1<s.re):
  logDeriv (f/poleFactor n:MFunc) s=archLD p q c s+logDeriv E.L s:=by
 have he:(f/poleFactor n:MFunc).toFun =ᶠ[𝓝 s] fun z => arch p q c z*E.L z:=by
  filter_upwards [(continuous_re.tendsto s).eventually (lt_mem_nhds hs)] with z hz
  have hp:=poleFactor_right n hz
  rw [div_eq_mul_inv,mul_comm,mul_apply_left (by simp [hp]),inv_apply,h z hz,
   ← poleFactor_apply,mul_assoc,inv_mul_cancel_left₀ (ord_zero.mp hp)]
 have h₀:0<s.re:=by linarith
 have h₁:0+1<s.re:=by simpa
 rw [logDeriv_congr he,logDeriv_fun_mul s (arch_ne _ _ _ h₀) (hE.L_ne_zero h₁)
  (arch_analytic _ _ _ h₀).differentiableAt (hE.analyticAt_L h₁).differentiableAt,
  logDeriv_arch _ _ _ h₀]
theorem poleFactor_bound (n : ℕ) (hs : 2 ≤ s.re) :
  ‖logDeriv (poleFactor n) s‖ ≤ n*(2:ℝ):=by
 rw [poleFactor_log n (by linarith),norm_mul,norm_natCast]
 apply mul_le_mul_of_nonneg_left _ (by positivity)
 refine (norm_add_le ..).trans ?_
 rw [norm_inv,norm_inv]
 have hf:Far s := .inl hs
 have h0:1 ≤ ‖s‖ := by simpa using hf.dist (a:=0) (by simp)
 have h1:=hf.dist (a:=1) (by simp)
 linarith [inv_le_one_of_one_le₀ h0,inv_le_one_of_one_le₀ h1]
end BSD.P1.MFunc
namespace BSD.P1
open Set Common Complex MFunc
private lemma gamma_est:
  ∃ C:ℝ,0<C ∧ ∀ (z:ℂ),2≤z.re → ∀ T, ‖z‖ ≤ 8*T → T≤8*‖z‖ →
   ‖logDeriv Gammaℝ z - ↑(Real.log T/2:ℝ)‖ ≤ C:=by
 obtain ⟨C,hC,H⟩:=norm_logDeriv_Gammaℝ_sub_log_le 2 (by norm_num)
 have h8:0<Real.log 8:=Real.log_pos (by norm_num)
 refine ⟨(C+(Real.log 8+Real.pi))/2,by positivity,fun z hz T h₁ h₂ => ?_⟩
 have hn:0 < ‖z‖ := by linarith [re_le_norm z]
 have hp:0<T:=by linarith
 have hu:=Real.log_le_log hn h₁
 have hl:=Real.log_le_log hp h₂
 rw [Real.log_mul (by norm_num) hp.ne'] at hu
 rw [Real.log_mul (by norm_num) hn.ne'] at hl
 rw [le_div_iff₀' (by norm_num)]
 nth_rw 1 [← show ‖(2:ℂ)‖ = 2 by norm_num]
 rw [← norm_mul,mul_sub]
 push_cast
 rw [mul_div_cancel₀ _ (by norm_num)]
 refine (norm_sub_le_norm_sub_add_norm_sub _ (log z) _).trans (add_le_add (H _ hz) ?_)
 refine (norm_le_abs_re_add_abs_im _).trans ?_
 simp only [sub_re,sub_im,log_re,log_im,ofReal_re,ofReal_im,sub_zero]
 exact add_le_add (abs_le.mpr ⟨by linarith,by linarith⟩) (abs_arg_le_pi _)
lemma xi_ld_split (A:ArtinRep ℚ) {z:ℂ} (hz:1<z.re):
  logDeriv (xi A) z=logDeriv (poleFactor A.invDim) z +
   logDeriv (xi A/poleFactor A.invDim:MFunc) z:=by
 have hp:=poleFactor_right A.invDim hz
 have hu:(xi A/poleFactor A.invDim).ord z=0:=by
  rw [ord_div,hp,xi_right_ord _ hz.le,sub_zero]
 simpa only [mul_div_cancel] using log_mul hp hu
lemma xi_ld_sharp:
  ∃ C:ℝ,0<C ∧ ∀ (A:ArtinRep ℚ) (z:ℂ),2≤z.re →
   ∀ T, ‖z‖ ≤ 4*T → T≤4*‖z‖ →
   ‖logDeriv (xi A) z - ↑((A.logConductor+A.dim*Real.log T)/2:ℝ)‖ ≤ A.dim*C:=by
 obtain ⟨C,hC,hc⟩:=gamma_est
 let B:=Euler.bound (FPlace ℚ) 2 0
 have hB:0≤B:=Euler.bound_nonneg ..
 refine ⟨2+(C+B),by positivity,fun A z hz T h₁ h₂ => ?_⟩
 have hn:=hz.trans (re_le_norm z)
 let L:=Real.log T/2
 have hg : ‖logDeriv Gammaℝ z - ↑L‖ ≤ C:=hc z hz T (by linarith) (by linarith)
 have hg' : ‖logDeriv Gammaℝ (z+1) - ↑L‖ ≤ C:=by
  have h:=norm_add_le z 1
  have h':=norm_sub_le (z+1) 1
  simp only [norm_one,add_sub_cancel_right] at h h'
  exact hc (z+1) (by simp; linarith) T (by linarith) (by linarith)
 have ha : ‖archLD A.dPlus A.dMinus A.logConductor z -
   ↑((A.logConductor+A.dim*Real.log T)/2:ℝ)‖ ≤ A.dim*C:=by
  rw [← A.dPlus_add_dMinus,archLD,Nat.cast_add,add_mul _ _ C]
  have hp (n:ℕ) {w:ℂ} (hw : ‖w - ↑L‖ ≤ C) : ‖n*(w - ↑L)‖ ≤ n*C:=by
   rw [norm_mul,norm_natCast]
   gcongr
  refine le_trans ?_ ((norm_add_le ..).trans (add_le_add (hp _ hg) (hp _ hg')))
  apply le_of_eq
  congr 1
  unfold L; push_cast; ring
 have hz':1<z.re:=by linarith
 rw [xi_ld_split A hz',right_ld A.euler_good (xi_right _) hz',add_sub_assoc, add_sub_right_comm,mul_add,mul_add _ C]

 refine (norm_add_le ..).trans (add_le_add ((poleFactor_bound _ hz).trans ?_)
  ((norm_add_le ..).trans (add_le_add ha ?_)))
 · gcongr
   exact A.invDim_le
 · exact A.euler_good.norm_logDeriv_le A.euler_degree (by norm_num) (by simpa)
lemma xi_ld_bound:
  ∃ C:ℝ,0<C ∧ ∀ (A:ArtinRep ℚ) (z:ℂ),2≤z.re →
   ∀ T,2≤T → ‖z‖ ≤ 4*T → T≤4*‖z‖ →
   ‖logDeriv (xi A) z‖ ≤ C*(A.logConductor+A.dim*Real.log T):=by
 obtain ⟨C,hC,hc⟩:=xi_ld_sharp
 have h2:0<Real.log 2:=Real.log_pos (by norm_num)
 let D:=C/Real.log 2
 have hD:0<D:=by unfold D; positivity
 refine ⟨D+1/2,by positivity,fun A z hz T hT h₁ h₂ => ?_⟩
 rw [add_mul]
 refine (norm_le_norm_sub_add _ _).trans (add_le_add ((hc A z hz T h₁ h₂).trans ?_) ?_)
 · rw [mul_add]
   refine le_add_of_nonneg_of_le (mul_nonneg hD.le A.logConductor_nonneg) ?_
   rw [mul_left_comm]
   have hd:C≤D*Real.log T:=by
    rw [← div_mul_cancel₀ C h2.ne']
    exact mul_le_mul_of_nonneg_left (Real.log_le_log (by norm_num) hT) hD.le
   gcongr
 · have:0≤A.logConductor+A.dim*Real.log T:= add_nonneg A.logConductor_nonneg (mul_nonneg (by positivity) (Real.log_nonneg (by linarith)))

   rw [norm_real,Real.norm_of_nonneg (by positivity)]
   exact le_of_eq (by ring)
end BSD.P1
end CurveBSD
end
section
open Filter
namespace CurveBSD.BSD.P1
open Set Filter Topology Common MFunc
open Complex
private lemma log_norm {f:ℂ → ℂ} {z:ℂ} (hf:DifferentiableAt ℂ f z) (hn:f z≠0)
  {p:ℝ → ℂ} {v:ℂ} {x:ℝ} (hp:HasDerivAt p v x) (he:p x=z):
  HasDerivAt (fun t => Real.log ‖f (p t)‖) ((logDeriv f z)*v).re x:=by
 subst z
 have hd:HasDerivAt (fun t => log (f t/f (p x))) (logDeriv f (p x)) (p x):=by
  simpa [logDeriv_apply,hn] using
   (hf.hasDerivAt.div_const (f (p x))).clog (by simp [hn])
 have hr:=reCLM.hasFDerivAt.comp_hasDerivAt x (hd.comp x hp)
 apply (hr.add_const (Real.log ‖f (p x)‖)).congr_of_eventuallyEq
 filter_upwards [(hf.hasDerivAt.comp x hp).continuousAt.eventually_ne hn] with t ht
 dsimp at ht ⊢
 rw [log_re,norm_div,Real.log_div (by simpa) (by simpa),sub_add_cancel]
private lemma lip {g g':ℝ → ℝ} {s:Set ℝ} (hs:Convex ℝ s) {C:ℝ}
  (h : ∀ x∈s,HasDerivAt g (g' x) x ∧ |g' x| ≤ C) {x y} (hx:x∈s) (hy:y∈s):
  |g y-g x| ≤ C * |y-x| :=
 hs.norm_image_sub_le_of_norm_hasDerivWithin_le
  (fun x hx => (h x hx).1.hasDerivWithinAt) (fun x hx => (h x hx).2) hx hy
private lemma right_est (A:ArtinRep ℚ):
  ∃ C:ℝ,0<C ∧ ∀ z:ℂ,2≤z.re →
   |Real.log ‖xi A z‖ - (A.dim:ℝ)/2*(z.re*Real.log z.re)| ≤
    C*(z.re + |z.im|):=by
 let d:ℝ:=A.dim
 have hd:0≤d:=Nat.cast_nonneg _
 let c:=A.logConductor
 have hc:0≤c:=A.logConductor_nonneg
 let L (z:ℂ):=Real.log ‖xi A z‖
 let ld:=logDeriv (xi A)
 have hl {p:ℝ → ℂ} {x v} (hp:HasDerivAt p v x) (hx:2≤(p x).re):
   HasDerivAt (fun t => L (p t)) (ld (p x)*v).re x:=by
  have h0:=xi_right_ord A (le_trans (by norm_num) hx)
  exact log_norm (analyticAt h0).differentiableAt (ord_zero.mp h0) hp rfl
 obtain ⟨C,hC,hh⟩:=xi_ld_sharp
 have hb {z:ℂ} (hz:2≤z.re):
   ‖ld z - ↑((c+d*Real.log ‖z‖)/2:ℝ)‖ ≤ d*C:=by
  have hn:=norm_nonneg z
  exact hh A z hz _ (by linarith) (by linarith)
 let g (x:ℝ):=L x-d/2*(x*Real.log x)
 let g' (x:ℝ):=(ld x).re-d/2*(Real.log x+1)
 let D:=d*C+(c+d)/2
 have cast (x:ℝ):HasDerivAt (fun x:ℝ => (x:ℂ)) 1 x:=by
  simpa using! (ofRealCLM.hasFDerivAt (x:=x)).hasDerivAt
 have hg (x:ℝ) (hx:x∈Ici 2):HasDerivAt g (g' x) x ∧ |g' x| ≤ D:=by
  change 2≤x at hx
  have hp:0<x:=by linarith
  constructor
  · simpa [hp.ne'] using! (hl (cast x) hx).sub
     (((hasDerivAt_id' x).mul (Real.hasDerivAt_log hp.ne')).const_mul (d/2))
  · have h:=(abs_re_le_norm _).trans (hb (z:=x) hx)
    rw [sub_re,ofReal_re,norm_real,Real.norm_of_nonneg hp.le] at h
    dsimp [D,g']
    exact abs_le.mpr ⟨by linarith [abs_le.mp h],by linarith [abs_le.mp h]⟩
 have hD:0≤D:=by unfold D; positivity
 refine ⟨D+(|g 2| + 1),by positivity,fun z hz => ?_⟩
 have hhor:=lip (convex_Ici _) hg self_mem_Ici hz
 let p (y:ℝ):=z.re+I*y
 have hv (y:ℝ) (_:y∈univ):HasDerivAt (fun t => L (p t)) (ld (p y)*I).re y ∧
   |(ld (p y)*I).re| ≤ D:=by
  have hp:HasDerivAt p I y:=by
   simpa only [mul_one] using! ((cast y).const_mul I).const_add (z.re:ℂ)
  have hpy:2≤(p y).re:=by simpa [p]
  refine ⟨hl hp hpy,le_trans ?_ (show d*C≤D by
   unfold D; exact le_add_of_nonneg_right (by positivity))⟩
  have h:=(abs_im_le_norm _).trans (hb hpy)
  rw [sub_im,ofReal_im,sub_zero] at h
  simpa using h
 have hvert:=lip convex_univ hv (mem_univ 0) (mem_univ z.im)
 rw [show p z.im=z by apply Complex.ext <;> simp [p],show p 0=(z.re:ℂ) by simp [p],
  sub_zero] at hvert
 rw [abs_of_nonneg (sub_nonneg.mpr hz)] at hhor
 refine (abs_sub_le _ (L z.re) _).trans ?_
 have ht : |g z.re| ≤ D*(z.re-2) + |g 2| :=
  le_trans (norm_le_norm_sub_add (g z.re) (g 2)) (add_le_add_left hhor _)
 refine (add_le_add hvert ht).trans ?_
 have : |g 2| ≤ (|g 2| + 1)*(z.re + |z.im|):=
  (le_add_of_nonneg_right zero_le_one).trans
   (le_mul_of_one_le_right (by positivity) (by linarith [abs_nonneg z.im]))
 linarith
open scoped ComplexConjugate
variable {K:Type} [Field K] [NumberField K]
lemma xi_line_order (A:ArtinRep K) (hd:A.dim=1):
  let B:=A.coind ℚ
  ∃ C:ℝ,0<C ∧ ∀ R:ℝ,2≤R →
   Real.exp ((B.dim:ℝ)/2*(R*Real.log R)-C*R) ≤ ‖xi B R‖ ∧
   ∀ z:ℂ,z.re∈Icc (1-R) R → |z.im| ≤ R →
    ‖xi B z‖ ≤ Real.exp ((B.dim:ℝ)/2*(R*Real.log R)+C*R):=by
 intro B
 obtain ⟨C,hC,hc⟩:=right_est B
 obtain ⟨D,hD,hstrip⟩:=xi_line_strip A hd
 let E:=2*C+(D+4)
 have hE:2*C≤E:=le_add_of_nonneg_right (by positivity)
 refine ⟨E,by linarith,fun R hR => ?_⟩
 have hp:0<R:=by linarith
 constructor
 · have hn:=ord_zero.mp (xi_right_ord B (s:=R) (by simp; linarith))
   rw [← Real.le_log_iff_exp_le (norm_pos_iff.mpr hn)]
   have h:=(abs_le.mp (hc R hR)).1
   simp at h
   linarith [mul_le_mul_of_nonneg_right (show C≤E by linarith) hp.le]
 let M:=(B.dim:ℝ)/2*(R*Real.log R)
 have hlog:0≤Real.log R:=Real.log_nonneg (by linarith)
 have hr (z:ℂ) (hz:2≤z.re) (hu:z.re≤R) (hi : |z.im| ≤ R):
   ‖xi B z‖ ≤ Real.exp (M+E*R):=by
  have hn:=ord_zero.mp (xi_right_ord B (s:=z) (by linarith))
  rw [← Real.log_le_iff_le_exp (norm_pos_iff.mpr hn)]
  refine ((sub_le_iff_le_add').mp (abs_le.mp (hc z hz)).2).trans (add_le_add ?_ ?_)
  · unfold M
    have hz':0<z.re:=by linarith
    have:0≤Real.log z.re:=Real.log_nonneg (by linarith)
    gcongr
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right hE hp.le)
    linarith [mul_le_mul_of_nonneg_left (add_le_add hu hi) hC.le]
 rintro z ⟨hl,hu⟩ hi
 rcases le_total 2 z.re with hz | hz
 · exact hr z hz hu hi
 rcases le_total z.re (-1) with hzl | hzl
 · obtain ⟨u,hu',he⟩:=xi_fe B
   have eq : ‖xi B (1-conj z)‖ = ‖xi B z‖ := by
    rw [← norm_conj, ← reflected_apply,he,const_mul_apply,norm_mul,hu',one_mul]
   rw [← eq]
   exact hr _ (by simp; linarith) (by simp; linarith) (by simpa)
 refine (hstrip z ⟨hzl,hz⟩).trans ?_
 rw [← Real.log_le_iff_le_exp (by positivity),Real.log_mul hD.ne' (by positivity),
  Real.log_pow]
 have hM:0≤M:=by unfold M; positivity
 apply le_add_of_nonneg_of_le hM
 have hre : |z.re| ≤ R:=abs_le.mpr ⟨by linarith,hu⟩
 have hn:Real.log (1 + ‖z‖)≤R+R:=by
  refine (Real.log_le_sub_one_of_pos (by positivity)).trans ?_
  rw [add_sub_cancel_left]
  exact (norm_le_abs_re_add_abs_im z).trans (add_le_add hre hi)
 unfold E
 push_cast
 linarith [Real.log_le_sub_one_of_pos hD,
  mul_le_mul_of_nonneg_left hR hD.le,mul_nonneg hC.le hp.le]
private lemma eventual_growth (d C:ℝ) {δ:ℝ} (hδ:0<δ):
  ∀ᶠ R in atTop,d*(2*R*Real.log (2*R))+C*(2*R)≤δ*R^2:=by
 have ht:=Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
 have hm:Tendsto (fun R:ℝ => 2*R) atTop atTop:=
  tendsto_id.const_mul_atTop (by norm_num)
 have hl:Tendsto (fun R:ℝ => d*(Real.log (2*R)/(2*R))+C/(2*R)) atTop (𝓝 0):=by
  simpa using ((ht.comp hm).const_mul d).add (hm.const_div_atTop C)
 filter_upwards [eventually_gt_atTop 0,
  hl.eventually (ge_mem_nhds (show 0<δ/4 by positivity))] with R hR hl'
 rw [← mul_div_assoc, ← add_div,div_le_iff₀ (by positivity)] at hl'
 linarith [mul_le_mul_of_nonneg_right hl' hR.le]
private lemma xi_sub (A:ArtinRep K) (hd:A.dim=1):
  Subquadratic (xi (A.coind ℚ)):=by
 obtain ⟨C,_,h⟩:=xi_line_order A hd
 intro δ hδ
 filter_upwards [eventually_ge_atTop 1,eventual_growth ((A.coind ℚ).dim/2) C hδ]
  with R hR hb z hz
 refine ((h (2*R) (by linarith)).2 z ?_ ?_).trans (Real.exp_le_exp.mpr hb)
 · obtain ⟨_,_⟩:=abs_le.mp (abs_re_le_norm z)
   exact ⟨by linarith,by linarith⟩
 · linarith [abs_im_le_norm z]
open ArtinRep
private lemma xi_line_had (A:ArtinRep K) (hd:A.dim=1):(xi (A.coind ℚ)).Had:=by
 refine Had.of_subquadratic (xi_line_nonneg A hd) (xi_outside _ (by simp [InStrip])) ?_ ?_
 · intro z h
   have hs:=xi_inStrip _ h
   exact ⟨hs.1.le,hs.2.le⟩
 exact xi_sub A hd
lemma xi_had (A:ArtinRep ℚ):(xi A).Had:=by
 obtain ⟨n,B,c,hd,h⟩:=brauer A
 rw [xi_combo h]
 exact Had.prod _ _ (fun i _ => (xi_line_had _ (hd i)).zpow _)
end CurveBSD.BSD.P1
end
noncomputable section
namespace CurveBSD.BSD.P1.Precount
open MFunc Common ArtinRep
variable (A:ArtinRep ℚ)
private lemma xi_bound:(xi A).BoundRight:=by
 obtain ⟨C,hC,h⟩:=xi_ld_bound
 have hc:=A.logConductor_nonneg
 refine ⟨C*(2*A.logConductor+A.dim+1),by positivity,fun y => ?_⟩
 have hlo:=Complex.re_le_norm (rt y)
 have hi:=Complex.abs_im_le_norm (rt y)
 have hu:=Complex.norm_le_abs_re_add_abs_im (rt y)
 rw [rt_re] at hlo
 rw [rt_im] at hi
 rw [rt_re,rt_im,abs_of_pos (by norm_num:(0:ℝ)<2)] at hu
 refine (h A _ (rt_re _).ge (2 + |y|) (by simp) (by linarith) (by linarith)).trans ?_
 rw [mul_assoc]
 apply mul_le_mul_of_nonneg_left _ hC.le
 change A.logConductor+_*lcost y≤_
 linarith [mul_le_mul_of_nonneg_left (lcost_lb y) hc,lcost_pos y]
private lemma pole_bound (n:ℕ):(poleFactor n).BoundRight:=by
 refine ⟨4*(n:ℝ)+1,by positivity,fun y => (poleFactor_bound n (rt_re y).ge).trans ?_⟩
 linarith [mul_le_mul_of_nonneg_left (lcost_lb y) (Nat.cast_nonneg (α:=ℝ) n),lcost_pos y]
lemma bound:(xi A/poleFactor A.invDim).BoundRight:=by
 obtain ⟨C,hC,hc⟩:=xi_bound A
 obtain ⟨D,hD,hd⟩:=pole_bound A.invDim
 refine ⟨C+D,by positivity,fun y => ?_⟩
 rw [← add_sub_cancel_left (logDeriv (poleFactor _) (rt y)) (logDeriv _ _),
  ← xi_ld_split A (by norm_num),add_mul]
 exact (norm_sub_le ..).trans (add_le_add (hc y) (hd y))
structure Expression where
 n:ℕ
 B:Fin n → ArtinTerm
 c:Fin n → ℤ
 line (i):(B i).A.dim=1
 eqn:Combo A (fun i => (B i).A.coind ℚ) c
lemma exists_expression:Nonempty (Expression A):=by
 obtain ⟨n,B,c,hd,h⟩:=brauer A
 exact ⟨n,B,c,hd,h⟩
variable {A}
def budget (e:Expression A):ℂ → ℕ:=
 (∑ i,((e.c i).natAbs+1)•(xi ((e.B i).A.coind ℚ)).mass)+(poleFactor A.invDim).mass
lemma mass_le (e:Expression A):(xi A/poleFactor A.invDim).mass≤budget e:=by
 intro z
 rw [MFunc.mass,ord_div,ord_combo e.eqn,budget,Pi.add_apply,Finset.sum_apply]
 refine (Int.natAbs_sub_le ..).trans (add_le_add ((Int.natAbs_sum_le ..).trans ?_) le_rfl)
 refine Finset.sum_le_sum fun i _ => ?_
 rw [Int.natAbs_mul,Pi.smul_apply,smul_eq_mul]
 exact Nat.mul_le_mul_right _ (Nat.le_add_right ..)
lemma light (e:Expression A):Light (budget e):=by
 apply Light.add
 · exact Light.sum _ fun i =>
    ((xi_had _).light (xi_fe _) (xi_line_nonneg _ (e.line i)) (xi_bound _)).nsmul _
 · refine (poleFactor_had _).light (poleFactor_fe _) (fun z => ?_) (pole_bound _)
   rw [poleFactor_ord]
   split_ifs <;> positivity
end CurveBSD.BSD.P1.Precount
section
open CategoryTheory
open CurveBSD CategoryTheory
namespace CurveBSD
open CurveBSD
open CategoryTheory CategoryTheory Limits
namespace BSD.P2
variable {P Q:Pole} {w v u:ℝ}
namespace Pole
structure Drop (P:Pole) (w v:ℝ):Prop where
 nonneg:0≤P
 isPin:P.IsPin
 eq:v=w+P.width
lemma Drop.le (h:P.Drop w v):w≤v:=h.eq ▸ le_add_of_nonneg_right (width_nonneg h.nonneg)
lemma Drop.width_eq (h:P.Drop w v):P.width=v-w:=by rw [h.eq]; abel
lemma Drop.add (h:P.Drop w v) (k:Q.Drop v u):(P+Q).Drop w u:=
 ⟨add_nonneg h.nonneg k.nonneg,h.isPin.add k.isPin,by rw [k.eq,h.eq,width_add,add_assoc]⟩
lemma radix_drop (p:Nat.Primes) (h:w≤v):((v-w)•atBase (.finite p)).Drop w v:=
 ⟨smul_nonneg (sub_nonneg.mpr h) (atBase_nonneg _),(isPin_atBase _).smul _,by simp⟩
lemma drop_sub_width (v:ℝ) (hP:0≤P) (pP:P.IsPin):P.Drop (v-P.width) v:=
 ⟨hP,pP,(sub_add_cancel ..).symm⟩
lemma inf_eq_zero_of_pin_anchor (hP:0≤P) (pP:P.IsPin)
  (hQ:0≤Q) (aQ:Q.IsAnchor):P⊓Q=0:=by
 apply le_antisymm _ (le_inf hP hQ)
 intro x
 cases x with
 | inl x => exact le_trans inf_le_right (aQ x).le
 | inr z => exact le_trans inf_le_left (pP z).le
lemma Drop.inf_anchor (h:P.Drop w v) (hQ:0≤Q) (aQ:Q.IsAnchor):P⊓Q=0:=
 inf_eq_zero_of_pin_anchor h.nonneg h.isPin hQ aQ
end Pole
namespace Tape
open H SharedCat
variable {A:Arith} (T:Tape A) [T.Base]
lemma isZero_obj (hw:w≤0):IsZero (T.obj w):=by
 apply mass_eq_zero_iff.mp
 rw [T.mass_obj,posPart_eq_zero.mpr hw]
@[simp] theorem cut_zero (w:ℝ):T.cut w 0=⊤:=by
 apply (size_eq_mass _).mp
 rw [T.size_cut w le_rfl,T.mass_obj,Pole.width_zero,sub_zero]
lemma cut_eq_bot (hP:0≤P) (hw:w≤P.width):T.cut w P=⊥:=by
 apply size_eq_zero.mp
 rw [T.size_cut w hP,posPart_eq_zero.mpr (sub_nonpos.mpr hw)]
lemma incl_comp (h:P.Drop w v) (k:Q.Drop v u):
  T.incl w v P ≫ T.incl v u Q=T.incl w u (P+Q):=by
 rcases le_total 0 w with hw|hw
 · exact Base.add hw h.nonneg h.isPin k.nonneg k.isPin h.eq k.eq
 · exact (T.isZero_obj hw).eq_of_src _ _
lemma push_incl_cut (h:P.Drop w v) (hQ:0≤Q):
  pushCut (T.incl w v P) (T.cut w Q)=T.cut v (P+Q):=by
 rcases le_total 0 w with hw|hw
 · exact Base.map_cut hw h.nonneg h.isPin hQ h.eq
 · rw [T.cut_eq_bot hQ (hw.trans (Pole.width_nonneg hQ)),pushCut_bot]
   symm
   apply T.cut_eq_bot (add_nonneg h.nonneg hQ)
   rw [h.eq,Pole.width_add]
   linarith [Pole.width_nonneg hQ]
lemma push_incl_top (h:P.Drop w v):
  pushCut (T.incl w v P) ⊤=T.cut v P:=by
 simpa using T.push_incl_cut h (le_refl 0)
lemma mono_incl (h:P.Drop w v):Mono (T.incl w v P):=by
 apply (mono_generic_iff _).mp
 apply mono_of_len_le_rk
 change P2.H.mass (T.obj w) ≤ size (imageSubobject (A.η.map (T.incl w v P)))
 rw [← Subobject.push_top]
 change _ ≤ size (pushCut (T.incl w v P) ⊤)
 rw [T.push_incl_top h,T.size_cut _ h.nonneg,T.mass_obj,h.eq,add_sub_cancel_right]
lemma push_incl_cut_le (h:P.Drop w v) (hQ:0≤Q):
  pushCut (T.incl w v P) (T.cut w Q)≤T.cut v Q:=by
 rw [T.push_incl_cut h hQ]; exact T.cut_antitone v hQ (le_add_of_nonneg_left h.nonneg)
lemma pull_incl_cut_disjoint (h:P.Drop w v) (hQ:0≤Q) (disj:P⊓Q=0):
  pullCut (T.incl w v P) (T.cut v Q)=T.cut w Q:=by
 have:=T.mono_incl h
 apply pushCut_injective (T.incl w v P)
 rw [pushCut_pullCut,T.push_incl_top h,T.push_incl_cut h hQ,
  ← inf_add_sup P Q,disj,zero_add,T.cut_sup _ h.nonneg hQ]
lemma pull_incl_cut_anchor (h:P.Drop w v) (hQ:0≤Q) (aQ:Q.IsAnchor):
  pullCut (T.incl w v P) (T.cut v Q)=T.cut w Q:=
 T.pull_incl_cut_disjoint h hQ (h.inf_anchor hQ aQ)
lemma image_incl (h:P.Drop w v):
  imageSubobject (T.incl w v P)=sat (T.cut v P):=by
 symm
 apply (saturated_image _).sat_eq
 rw [← pushCut_top,T.push_incl_top h]
lemma clear_cut_pin (w:ℝ) (hP:0≤P) (pP:P.IsPin):Clear (T.cut w P):=by
 rw [← T.push_incl_top (Pole.drop_sub_width w hP pP)]
 exact (clear_top _).push _
lemma size_cut_of_le (hP:0≤P) (hw:P.width≤w):
  size (T.cut w P)=w-P.width:=by
 rw [T.size_cut _ hP,posPart_eq_self.mpr (sub_nonneg.mpr hw)]
lemma cut_inf (hP:0≤P) (hQ:0≤Q) (hw:(P⊔Q).width≤w):
  T.cut w (P⊓Q)=T.cut w P⊔T.cut w Q:=by
 have hwP:=(Pole.width_le_width le_sup_left).trans hw
 have hwQ:=(Pole.width_le_width le_sup_right).trans hw
 symm
 refine eq_of_le_of_size_eq
  (sup_le (T.cut_antitone w (le_inf hP hQ) inf_le_left)
   (T.cut_antitone w (le_inf hP hQ) inf_le_right)) ?_
 have h:=size_inf_add_size_sup (T.cut w P) (T.cut w Q)
 rw [← T.cut_sup w hP hQ,T.size_cut_of_le (hP.trans le_sup_left) hw,
  T.size_cut_of_le hP hwP,T.size_cut_of_le hQ hwQ] at h
 rw [T.size_cut_of_le (le_inf hP hQ) ((Pole.width_le_width inf_le_left).trans hwP)]
 have hwidth:=congrArg Pole.width (inf_add_sup P Q)
 rw [Pole.width_add,Pole.width_add] at hwidth
 linarith
lemma sup_cut_disjoint (hP:0≤P) (hQ:0≤Q) (disj:P⊓Q=0)
  (hw:P.width+Q.width≤w):
  T.cut w P⊔T.cut w Q=⊤:=by
 rw [← Pole.width_add, ← inf_add_sup P Q,disj,zero_add] at hw
 rw [← T.cut_inf hP hQ hw,disj,T.cut_zero]
section Radix
variable (p:Nat.Primes)
lemma mono_radix (h:w≤v):Mono (T.radix p w v):=T.mono_incl (Pole.radix_drop p h)
lemma radix_comp (h:w≤v) (k:v≤u):
  T.radix p w v ≫ T.radix p v u=T.radix p w u:=by
 rw [radix,radix,radix,T.incl_comp (Pole.radix_drop p h) (Pole.radix_drop p k),
  ← add_smul,show v-w+(u-v)=u-w by abel]
lemma image_radix (h:w≤v):
  imageSubobject (T.radix p w v)=sat (T.cut v ((v-w)•Pole.atBase (.finite p))):=
 T.image_incl (Pole.radix_drop p h)
lemma push_radix_top (h:w≤v):
  pushCut (T.radix p w v) ⊤=T.cut v ((v-w)•Pole.atBase (.finite p)):=
 T.push_incl_top (Pole.radix_drop p h)
lemma push_radix_cut (h:w≤v) (hQ:0≤Q):
  pushCut (T.radix p w v) (T.cut w Q) =
   T.cut v ((v-w)•Pole.atBase (.finite p)+Q):=T.push_incl_cut (Pole.radix_drop p h) hQ
lemma push_radix_cut_le (h:w≤v) (hQ:0≤Q):
  pushCut (T.radix p w v) (T.cut w Q)≤T.cut v Q:=
 T.push_incl_cut_le (Pole.radix_drop p h) hQ
lemma radix_comm (q:Nat.Primes) {v':ℝ}
  (h:w≤v) (k:v≤u) (e:v-w=u-v'):
  T.radix p w v ≫ T.radix q v u=T.radix q w v' ≫ T.radix p v' u:=by
 unfold radix
 rw [T.incl_comp (Pole.radix_drop p h) (Pole.radix_drop q k),
  T.incl_comp (Pole.radix_drop q (show w≤v' by linarith)) (Pole.radix_drop p (show v'≤u by linarith)),
  e,show u-v=v'-w by linarith,add_comm]
end Radix
lemma epi_desc_incl (h:P.Drop w u) (k:Q.Drop v u) (disj:P⊓Q=0)
  (hu:u≤w+v):
  Epi (biprod.desc (T.incl w u P) (T.incl v u Q)):=by
 apply (epi_generic_iff _).mp
 apply Subobject.image_eq_top_iff.mp
 rw [← Subobject.push_top]
 let d:=biprod.desc (T.incl w u P) (T.incl v u Q)
 change pushCut d ⊤=⊤
 have hw:P.width+Q.width≤u:=by linarith [h.eq,k.eq]
 refine top_unique ((T.sup_cut_disjoint h.nonneg k.nonneg disj hw).symm.trans_le (sup_le ?_ ?_))
 · refine Eq.trans_le ?_ (pushCut_mono d (show pushCut biprod.inl ⊤≤_ from le_top))
   rw [← pushCut_comp,show biprod.inl ≫ d=_ from biprod.inl_desc .., T.push_incl_top h]
 · refine Eq.trans_le ?_ (pushCut_mono d (show pushCut biprod.inr ⊤≤_ from le_top))
   rw [← pushCut_comp,show biprod.inr ≫ d=_ from biprod.inr_desc .., T.push_incl_top k]
lemma iso_desc_incl (h:P.Drop w u) (k:Q.Drop v u) (disj:P⊓Q=0)
  (hu:u=w+v):
  IsIso (biprod.desc (T.incl w u P) (T.incl v u Q)):=by
 have:=T.epi_desc_incl h k disj hu.le
 apply isIso_of_epi_of_deg_le
 · have hw:0≤w:=by linarith [k.le]
   have hv:0≤v:=by linarith [h.le]
   simp [hu,hw,hv,add_nonneg hw hv]
 · rw [deg_eq_zero,deg_eq_zero]
end Tape
theorem Pole.disjoint_smul_atBase {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) {b c : Place ℚ} (h : b ≠ c) :
  s•Pole.atBase b⊓t•Pole.atBase c=0:=by
 apply Pole.ext'
 · intro x
   by_cases h1:x.base=b
   · simp [Pole.atBase_inl,h1,h,hs]
   · by_cases h2:x.base=c
     · simp [Pole.atBase_inl,h2,h.symm,ht]
     · simp [Pole.atBase_inl,h1,h2]
 · simp
namespace Tape
open H
variable {A:Arith} (T:Tape A) [T.Base]
lemma iso_desc_radix {p q:Nat.Primes} (hpq:p≠q) (hw:0≤w) (hv:0≤v)
  (hu:u=w+v):
  IsIso (biprod.desc (T.radix p w u) (T.radix q v u)):=
 T.iso_desc_incl (Pole.radix_drop _ (by linarith)) (Pole.radix_drop _ (by linarith))
  (Pole.disjoint_smul_atBase (by linarith) (by linarith) (fun h => hpq (Place.finite.inj h))) hu
end Tape
end BSD.P2
end CurveBSD
end
section
open CategoryTheory
open CurveBSD CategoryTheory
namespace CurveBSD
open CurveBSD
open CategoryTheory CategoryTheory Limits
namespace BSD.P2
open H SharedCat
variable {A:Arith}
namespace H
variable {X Y Z:A.C} {s:Cut X} {t:Cut Y} {u:Cut Z} {f:X ⟶ Y} {g:Y ⟶ Z}
lemma Rational.bundle_face (hs:Rational s):Bundle (face s):=
 hs.saturated.bundle
lemma Rational.mass_face (hs:Rational s):
  mass (face s)=mass X-size s:=by
 rw [face,mass_quot, ← size_liftCut,hs.liftCut_sat]
lemma deg_face [Neutral X] (s:Cut X):
  deg (face s) = -cutDeg s:=by rw [face,deg_quot,deg_eq_zero,zero_sub]; rfl
lemma Rational.pull_faceπ_bot (hs:Rational s):
  pullCut (faceπ s) ⊥=s:=(pullCut_proj_bot _).trans hs.liftCut_sat
lemma Rational.push_sat_le_sat (ht:Rational t) (h:pushCut f s≤t):
  (sat s).push f ≤ sat t := by
 rw [ht.le_sat_iff,liftCut_push]; exact (pushCut_mono f (liftCut_sat_le s)).trans h
private lemma faceMap_eq_quotMap (ht:Rational t) (h:pushCut f s≤t):
  faceMap f s t=Subobject.quotMap f (ht.push_sat_le_sat h):=
 faceMap_eq f (Subobject.proj_quotMap f _)
lemma faceπ_faceMap (ht:Rational t) (h:pushCut f s≤t):
  faceπ s ≫ faceMap f s t=f ≫ faceπ t:=by
 rw [faceMap_eq_quotMap ht h]; exact Subobject.proj_quotMap _ _
lemma faceπ_faceMap_assoc (ht:Rational t) (h:pushCut f s≤t)
  {BXZ} (BXw:_ ⟶ BXZ):
  faceπ s ≫ faceMap f s t ≫ BXw=f ≫ faceπ t ≫ BXw:=by
 apply BX.Follow.two
 apply faceπ_faceMap <;> assumption
lemma mono_faceMap (ht:Rational t) (h:pullCut f t=s):Mono (faceMap f s t):=by
 rw [faceMap_eq_quotMap ht (pushCut_le_iff.mpr h.ge),Subobject.mono_quotMap_iff,
  ← ht.sat_pull,h]
lemma iso_generic_faceMap (ht:Rational t) (h:pullCut f t=s)
  (mass_le : mass (face t) ≤ mass (face s)) : IsIso (A.η.map (faceMap f s t)) := by
 have:=mono_faceMap ht h
 exact isIso_of_mono_of_len_le _ mass_le
@[simp] theorem faceMap_id (s:Cut X):faceMap (𝟙 X) s s=𝟙 _:=
 faceMap_eq _ (by simp)
end H
namespace Tape
variable (T:Tape A) [T.Base] {w v u:ℝ} {P Q:Pole}
lemma mass_face_cut (w:ℝ) (hQ:0≤Q):
  P2.H.mass (face (T.cut w Q))=min w⁺ Q.width:=by
 rw [(T.rational_cut _ hQ).mass_face,T.mass_obj,T.size_cut _ hQ,posPart_def,posPart_def]
 have h:=Pole.width_nonneg hQ
 rcases le_total Q.width w with hw|hw
 · rw [sup_eq_left.mpr (h.trans hw),sup_eq_left.mpr (sub_nonneg.mpr hw),min_eq_right hw]
   abel
 · rw [sup_eq_right.mpr (sub_nonpos.mpr hw),min_eq_left (sup_le hw h),sub_zero]
lemma mass_face_cut_of_le (hQ:0≤Q) (hw:Q.width≤w):
  P2.H.mass (face (T.cut w Q))=Q.width:=by
 rw [T.mass_face_cut w hQ,min_eq_right (hw.trans (le_posPart _))]
def inclFace (w v:ℝ) (P Q:Pole):face (T.cut w Q) ⟶ face (T.cut v Q):=
 faceMap (T.incl w v P) _ _
lemma faceπ_inclFace (h:P.Drop w v) (hQ:0≤Q):
  faceπ _ ≫ T.inclFace w v P Q=T.incl w v P ≫ faceπ _:=
 faceπ_faceMap (T.rational_cut _ hQ) (T.push_incl_cut_le h hQ)
lemma faceπ_inclFace_assoc (h:P.Drop w v) (hQ:0≤Q)
  {BXZ} (BXw:_ ⟶ BXZ):
  faceπ _ ≫ T.inclFace w v P Q ≫ BXw=T.incl w v P ≫ faceπ _ ≫ BXw:=by
 apply BX.Follow.two
 apply faceπ_inclFace <;> assumption
lemma iso_generic_inclFace (h:P.Drop w v) (hQ:0≤Q) (disj:P⊓Q=0)
  (hw:Q.width≤w):IsIso (A.η.map (T.inclFace w v P Q)):=by
 apply iso_generic_faceMap (T.rational_cut _ hQ) (T.pull_incl_cut_disjoint h hQ disj)
 rw [T.mass_face_cut_of_le hQ hw,T.mass_face_cut_of_le hQ (hw.trans h.le)]
@[simp] theorem inclFace_zero (w:ℝ) (Q:Pole):T.inclFace w w 0 Q=𝟙 _:=by
 rw [inclFace,T.incl_zero,faceMap_id]
variable (p:Nat.Primes)
def radial (w v:ℝ) (Q:Pole):face (T.cut w Q) ⟶ face (T.cut v Q):=
 faceMap (T.radix p w v) _ _
lemma faceπ_radial (h:w≤v) (hQ:0≤Q):
  faceπ _ ≫ T.radial p w v Q=T.radix p w v ≫ faceπ _:=
 T.faceπ_inclFace (Pole.radix_drop p h) hQ
lemma faceπ_radial_assoc (h:w≤v) (hQ:0≤Q)
  {BXZ} (BXw:_ ⟶ BXZ):
  faceπ _ ≫ T.radial p w v Q ≫ BXw=T.radix p w v ≫ faceπ _ ≫ BXw:=by
 apply BX.Follow.two
 apply faceπ_radial <;> assumption
lemma iso_generic_radial (h:w≤v) (hQ:0≤Q) (aQ:Q.IsAnchor) (hw:Q.width≤w):
  IsIso (A.η.map (T.radial p w v Q)):=
 T.iso_generic_inclFace (Pole.radix_drop p h) hQ ((Pole.radix_drop p h).inf_anchor hQ aQ) hw
lemma radial_comp (h:w≤v) (k:v≤u) (hQ:0≤Q):
  T.radial p w v Q ≫ T.radial p v u Q=T.radial p w u Q:=by
 rw [← cancel_epi (faceπ _),T.faceπ_radial_assoc p h hQ,T.faceπ_radial p k hQ,
  T.faceπ_radial p (h.trans k) hQ, ← Category.assoc,T.radix_comp p h k]
@[simp] theorem radial_self (w:ℝ) (Q:Pole):T.radial p w w Q=𝟙 _:=by
 rw [radial,T.radix_self,faceMap_id]
end Tape
end BSD.P2
end CurveBSD
end
section
open Filter
namespace CurveBSD
open MeasureTheory Filter Topology
namespace BSD.P2.Tape.Extend
open H SharedCat Film
open scoped Profile.MassTopology
variable {A:Arith} (T:Tape A) [T.Base] {p q:Profile} {P Q:Pole}
private def prof (P:Pole):Profile where
 toFun z:=P (.inr z)
 level':=by obtain ⟨F,hF⟩:=P.exists_atLevel; exact ⟨F,hF.time⟩
 meas g:=P.measurable.comp (measurable_inr.comp (TimeType.continuous_mk (f:=fun t:ℝ => t) (h:=fun _ => g) continuous_id continuous_const).measurable)
 tail:=by
  obtain ⟨C,-,h⟩:=P.exists_timeBound
  obtain ⟨D,-,g⟩:=P.exists_bound
  exact Profile.Tail.of_compact ⟨C,fun z hz => (h z hz).le⟩ ⟨D,fun _ => g _⟩
private lemma mu_prof (h:P.IsAnchor):(prof P).mu=P.width:=
 (P.anchor_width.symm.trans (congrArg _ h.anchor_eq))
private lemma step_anchor {F:Level} {m:Mesh} (s:Step F m):
  ∃ P,0≤P∧P.IsAnchor∧prof P=s.prof:=by
 refine ⟨∑ i∈s.supp,s.h i•(m.stripe i).cell.pole, ?_, ?_, ?_⟩
 · exact Finset.sum_nonneg fun i _ => smul_nonneg (s.nn i) (TimeCell.pole_nonneg _)
 · exact Pole.IsAnchor.sum fun i _ => (TimeCell.isAnchor _).smul _
 · apply Profile.ext; intro z
   simp only [prof,Pole.sum_apply,Pole.smul_apply,Step.prof,Profile.sum_apply]
   refine Finset.sum_congr rfl fun i _ => ?_
   rw [TimeCell.pole_inr,Stripe.packet,Profile.smul_apply,TimeCell.profile_apply]
   rfl
private lemma approx (hp:0≤p):
  ∃ P:ℕ → Pole,(∀ n,0≤P n)∧(∀ n,(P n).IsAnchor) ∧
   Tendsto (fun n => prof (P n)) atTop (𝓝 p):=by
 obtain ⟨F,hF⟩:=p.level
 obtain ⟨s,hs,-⟩:=Profile.exists_steps hp hF Mesh.tendsto_test
 choose P hP aP e using fun n => step_anchor (s n)
 exact ⟨P,hP,aP,hs.congr (fun n => (e n).symm)⟩
private lemma prof_sup:prof (P⊔Q)=prof P⊔prof Q:=Profile.ext (fun _ => rfl)
private lemma dir_cut (w) (hP:0≤P) (aP:P.IsAnchor) (hQ:0≤Q) (aQ:Q.IsAnchor):
  dirDist (T.cut w P) (T.cut w Q)≤(prof Q-prof P)⁺.mu:=by
 have he:(prof Q-prof P)⁺ = prof (P⊔Q)-prof P:=by
  rw [prof_sup,sup_sub,sub_self,sup_comm]
  rfl
 rw [he,Profile.mu_sub,mu_prof (aP.sup aQ),mu_prof aP,dirDist, ← T.cut_sup w hP hQ,
  T.size_cut w hP,T.size_cut w (hP.trans le_sup_left),sub_le_iff_le_add]
 exact max_le
  (by linarith only [le_posPart (w-(P⊔Q).width)])
  (add_nonneg (sub_nonneg.mpr (Pole.width_le_width le_sup_left)) (posPart_nonneg _))
private lemma dist_cut (w) (hP:0≤P) (aP:P.IsAnchor) (hQ:0≤Q) (aQ:Q.IsAnchor):
  dist (T.cut w P) (T.cut w Q)≤dist (prof P) (prof Q):=by
 rw [dist_eq_dirDist_add,add_comm,Profile.dist_mass,
  ← posPart_add_negPart,Profile.mu_add]
 rw [← posPart_neg,neg_sub]
 exact add_le_add (dir_cut T w hQ aQ hP aP) (dir_cut T w hP aP hQ aQ)
private lemma kernel_spec (w:ℝ) (hp:0≤p):
  ∀ P:Pole,0≤P → P.IsAnchor → dist (T.kernel w p) (T.cut w P)≤dist p (prof P):=by
 let spec:=fun s => ∀ P:Pole,0≤P → P.IsAnchor → dist s (T.cut w P)≤dist p (prof P)
 change spec (Classical.epsilon spec)
 apply Classical.epsilon_spec
 obtain ⟨Q,hQ,aQ,g⟩:=approx hp
 have c:CauchySeq (fun n => T.cut w (Q n)):=by
  refine Metric.cauchySeq_iff.mpr fun ε hε => ?_
  obtain ⟨N,hN⟩:=Metric.cauchySeq_iff.mp g.cauchySeq ε hε
  exact ⟨N,fun i hi j hj => (dist_cut T w (hQ _) (aQ _) (hQ _) (aQ _)).trans_lt (hN i hi j hj)⟩
 obtain ⟨s,t⟩:=cauchySeq_tendsto_of_complete c
 exact ⟨s,fun P hP aP =>
  le_of_tendsto_of_tendsto' (t.dist tendsto_const_nhds) (g.dist tendsto_const_nhds)
   (fun _ => dist_cut T w (hQ _) (aQ _) hP aP)⟩
private lemma kernel_limit (w:ℝ) (hp:0≤p)
  {Q:ℕ → Pole} (hQ : ∀ n,0≤Q n) (aQ : ∀ n,(Q n).IsAnchor)
  (g:Tendsto (fun n => prof (Q n)) atTop (𝓝 p)):
  Tendsto (fun n => T.cut w (Q n)) atTop (𝓝 (T.kernel w p)):=by
 refine tendsto_iff_dist_tendsto_zero.mpr
  (squeeze_zero (fun _ => dist_nonneg) ?_ (tendsto_iff_dist_tendsto_zero.mp g))
 intro n
 rw [dist_comm,dist_comm (prof _)]
 exact kernel_spec T w hp _ (hQ _) (aQ _)
lemma dist_kernel_le (w:ℝ) (hp:0≤p) (hq:0≤q):
  dist (T.kernel w p) (T.kernel w q) ≤ |p-q|.mu:=by
 obtain ⟨Q,hQ,aQ,g⟩:=approx hq
 change _≤dist p q
 exact le_of_tendsto_of_tendsto'
  (tendsto_const_nhds.dist (kernel_limit T w hq hQ aQ g))
  (tendsto_const_nhds.dist g) (fun _ => kernel_spec T w hp _ (hQ _) (aQ _))
lemma kernel_eq_cut (w:ℝ) (hp:0≤p) (hP:0≤P) (ha:P.IsAnchor)
  (he:p.toFun =ᵐ[volume] fun z => P (.inr z)):
  T.kernel w p=T.cut w P:=by
 rw [← dist_le_zero]
 apply (kernel_spec T w hp _ hP ha).trans
 change ∫ z, |p z-P (.inr z)| ≤ 0
 exact (integral_eq_zero_of_ae (he.mono fun z hz => by simp [hz])).le
lemma kernel_zero (w:ℝ):T.kernel w 0=⊤:=
 (kernel_eq_cut T w le_rfl le_rfl Pole.IsAnchor.zero (.of_forall (fun _ => rfl))).trans
  (T.cut_zero w)
lemma size_kernel (w:ℝ) (hp:0≤p):
  size (T.kernel w p)=(w-p.mu)⁺ := by
 obtain ⟨Q,hQ,aQ,g⟩:=approx hp
 apply tendsto_nhds_unique (continuous_size.tendsto' _ _ rfl |>.comp
  (kernel_limit T w hp hQ aQ g))
 refine (((Profile.continuous_mu.tendsto _).comp g).const_sub w |>.max tendsto_const_nhds).congr
  (fun n => ?_)
 change (w-(prof (Q n)).mu)⁺ = size (T.cut w (Q n))
 rw [T.size_cut w (hQ n),mu_prof (aQ n)]
lemma kernel_sup (w:ℝ) (hp:0≤p) (hq:0≤q):
  T.kernel w (p⊔q)=T.kernel w p⊓T.kernel w q:=by
 obtain ⟨P,hP,aP,f⟩:=approx hp
 obtain ⟨Q,hQ,aQ,g⟩:=approx hq
 have h:Tendsto (fun n => prof (P n⊔Q n)) atTop (𝓝 (p⊔q)):=by
  simp_rw [prof_sup]
  exact f.sup_nhds g
 exact tendsto_nhds_unique
  (kernel_limit T w (hp.trans le_sup_left)
   (fun n => (hP n).trans le_sup_left) (fun n => (aP n).sup (aQ n)) h)
  (((kernel_limit T w hp hP aP f).inf_nhds (kernel_limit T w hq hQ aQ g)).congr
   (fun n => (T.cut_sup w (hP n) (hQ n)).symm))
lemma pull_incl_kernel {w v:ℝ} (hP:0≤P) (ha:P.IsPin)
  (hv:v=w+P.width) (hp:0≤p):
  pullCut (T.incl w v P) (T.kernel v p)=T.kernel w p:=by
 obtain ⟨Q,hQ,aQ,g⟩:=approx hp
 refine tendsto_nhds_unique ?_ (kernel_limit T w hp hQ aQ g)
 exact (((continuous_pullCut _).tendsto _).comp (kernel_limit T v hp hQ aQ g)).congr
  (fun n => T.pull_incl_cut_anchor ⟨hP,ha,hv⟩ (hQ n) (aQ n))
lemma pull_radix_kernel {w v:ℝ} (r:Nat.Primes) (h:w≤v) (hp:0≤p):
  pullCut (T.radix r w v) (T.kernel v p)=T.kernel w p:=by
 have d:=Pole.radix_drop r h
 exact pull_incl_kernel T d.nonneg d.isPin d.eq hp
lemma kernel_inf {w:ℝ} (hp:0≤p) (hq:0≤q) (hw:(p⊔q).mu≤w):
  T.kernel w (p⊓q)=T.kernel w p⊔T.kernel w q:=by
 have le {r:Profile} (hr:0≤r) (hr':p⊓q≤r):
   T.kernel w r≤T.kernel w (p⊓q):=by
  have h:=kernel_sup T w (le_inf hp hq) hr
  rw [sup_eq_right.mpr hr'] at h
  exact h.le.trans inf_le_left
 have sz {r:Profile} (hr:0≤r) (hr':r≤p⊔q):
   size (T.kernel w r)=w-r.mu:=by
  rw [size_kernel T _ hr,posPart_eq_self]
  exact sub_nonneg.mpr ((Profile.mu_mono hr').trans hw)
 symm
 apply eq_of_le_of_size_eq (sup_le (le hp inf_le_left) (le hq inf_le_right))
 have h:=size_inf_add_size_sup (T.kernel w p) (T.kernel w q)
 rw [← kernel_sup T w hp hq,sz (hp.trans le_sup_left) le_rfl,
  sz hp le_sup_left,sz hq le_sup_right] at h
 rw [sz (le_inf hp hq) (inf_le_left.trans le_sup_left)]
 have hm:=congrArg Profile.mu (inf_add_sup p q)
 rw [Profile.mu_add,Profile.mu_add] at hm
 linarith only [h,hm]
end BSD.P2.Tape.Extend
end CurveBSD
end
section
open CategoryTheory
open CurveBSD CategoryTheory
namespace CurveBSD
open CurveBSD
open CategoryTheory CategoryTheory Limits
namespace BSD.P2.H
open SharedCat
variable {A:Arith} {X Y Z:A.C}
section Colength
variable [Torsion X] [Torsion Y] {S T:Subobject X}
def colen (S:Subobject X):ℝ:=dirDist ⊤ S
lemma colen_anti (h:S≤T):colen T≤colen S:=dirDist_mono le_rfl h
@[simp] theorem colen_top:colen (⊤:Subobject X)=0:=dirDist_self _
lemma colen_eq (S:Subobject X):colen S=size (⊤:Subobject X)-size S:=
 dirDist_top_left _
lemma colen_eq' (S:Subobject X):colen S=deg X-size S:=by
 rw [colen_eq,size_eq_subdeg,subdeg_top]
@[simp] theorem colen_bot:colen (⊥:Subobject X)=deg X:=by rw [colen_eq',size_bot,sub_zero]
omit [Torsion X] in
lemma colen_image (f:X ⟶ Y):colen (imageSubobject f)=deg (cokernel f):=by
 rw [colen_eq',size_eq_subdeg,deg_cokernel]
lemma colen_modular (S T:Subobject X):
  colen (S⊔T)+colen (S⊓T)=colen S+colen T:=by
 simp only [colen_eq]
 linarith only [size_inf_add_size_sup S T]
lemma colen_inf (h:S⊔T=⊤):colen (S⊓T)=colen S+colen T:=by
 simpa [h] using colen_modular S T
lemma colen_eq_iff (h:S≤T):colen S=colen T ↔ S=T:=by
 refine ⟨fun e => eq_of_le_of_size_eq h ?_,fun e => e ▸ rfl⟩
 rw [colen_eq,colen_eq] at e
 exact sub_right_inj.mp e
lemma colen_pull (f:X ⟶ Y) [Epi f] (S:Subobject Y):colen (S.pull f)=colen S:=by
 simpa only [colen,Subobject.pull_top] using Torsion.dirDist_pull_epi f ⊤ S
lemma colen_push (f:X ⟶ Y) [Epi f] (S:Subobject X):
  colen (S.push f)=colen (kernelSubobject f⊔S):=by
 rw [← colen_pull f,Subobject.pull_push]
end Colength
namespace Depth
variable (d:Depth A) {s t:Cut X}
lemma colen_spec [Bundle X] (hs:Rational s):
  colen (d.spec s)=(mass X-size s)*d.cost:=by
 rw [colen_eq,size_top_red,size_spec _ hs,sub_mul]
lemma spec_le_iff:
  d.spec s ≤ d.spec t ↔ sat s ≤ sat t ⊔ d.down X := by
 rw [spec,spec,Subobject.push_le_iff_le_pull,Subobject.pull_push,kernel_π,sup_comm]
lemma sup_spec_eq_top_iff:
  d.spec s⊔d.spec t=⊤ ↔ sat s⊔sat t⊔d.down X=⊤:=by
 rw [spec,spec, ← Subobject.push_sup]
 have : ∀ U:Subobject (d.red X),U=⊤ ↔ U.pull (d.π X)=⊤:=
  fun _ => by simpa using ((Subobject.pull_injective (d.π X)).eq_iff (b:=⊤)).symm
 rw [this,Subobject.pull_push,kernel_π,sup_comm]
lemma spec_le_of_le {d e:Depth A} (h:d≤e) (hle:e.spec s≤e.spec t):
  d.spec s≤d.spec t:=by
 rw [← proj_spec h, ← proj_spec h]; exact Subobject.push_mono _ hle
lemma sup_spec_eq_top_of_le {d e:Depth A} (h:d≤e) (htop:e.spec s⊔e.spec t=⊤):
  d.spec s⊔d.spec t=⊤:=by
 rw [sup_spec_eq_top_iff] at *
 exact top_unique (htop.symm.trans_le (sup_le_sup_left (down_mono h X) _))
lemma colen_sup_spec_mono {d e:Depth A} (h:d≤e) (s t:Cut X):
  colen (d.spec s⊔d.spec t)≤colen (e.spec s⊔e.spec t):=by
 rw [← proj_spec h, ← proj_spec h, ← Subobject.push_sup,colen_push]
 exact colen_anti le_sup_right
lemma spec_inf [Bundle X] (hs:Rational s) (ht:Rational t) (h:d.spec s⊔d.spec t=⊤):
  d.spec (s⊓t)=d.spec s⊓d.spec t:=by
 apply eq_of_le_of_size_le (spec_inf_le _ hs ht)
 have ha:=size_inf_add_size_sup (d.spec s) (d.spec t)
 rw [h,size_top_red,size_spec _ hs,size_spec _ ht] at ha
 have hb : size s + size t ≤ size (s ⊓ t) + mass X := by
  rw [← size_inf_add_size_sup]; exact add_le_add le_rfl (size_cut_le _)
 rw [size_spec _ (hs.inf ht)]
 apply le_of_add_le_add_right
 rw [ha, ← add_mul, ← add_mul]
 exact mul_le_mul_of_nonneg_right hb d.cost_nonneg
def defect (f:X ⟶ Y):ℝ:=size (kernelSubobject (d.redMap f))
lemma defect_nonneg (f:X ⟶ Y):0≤d.defect f:=size_nonneg _
lemma defect_eq (f:X ⟶ Y):
  d.defect f=deg (kernel (d.redMap f)):=by
 rw [defect,size_eq_subdeg,subdeg_kernelSubobject]
lemma defect_le_comp (f:X ⟶ Y) (g:Y ⟶ Z):
  d.defect f≤d.defect (f ≫ g):=by
 unfold defect
 simp only [redMap_comp,Subobject.kernel_comp]
 exact size_mono (Subobject.kernel_le_pull ..)
section
variable [Bundle X] [Bundle Y] (f:X ⟶ Y) (hm:mass X=mass Y)
include hm
lemma defect_eq_colen:
  d.defect f=colen (imageSubobject (d.redMap f)):=by
 rw [colen_image,defect_eq,kernel_eq_cokernel d f hm]
lemma defect_mono {d e:Depth A} (h:d≤e):
  d.defect f≤e.defect f:=by
 rw [defect_eq,defect_eq,kernel_eq_cokernel d f hm,kernel_eq_cokernel e f hm,
  ← gap_cokernel, ← gap_cokernel]
 exact gap_mono _ _ h
lemma defect_add {d e:Depth A} (h:d.Coprm e):
  (d+e).defect f=d.defect f+e.defect f:=by
 simp only [defect_eq,kernel_eq_cokernel _ f hm, ← gap_cokernel]
 exact h.gap_add _ _
lemma defect_sum {ι:Type*} {D:ι → Depth A} {s:Finset ι}
  (h:(s:Set ι).Pairwise (fun i j => (D i).Coprm (D j))):
  (∑ i∈s,D i).defect f = ∑ i∈s,(D i).defect f:=by
 simp only [defect_eq,kernel_eq_cokernel _ f hm, ← gap_cokernel]
 exact gap_sum _ _ h
end
lemma defect_le [Bundle X] [Bundle Y] (f:X ⟶ Y) [IsIso (A.η.map f)]:
  d.defect f≤deg Y-deg X:=by
 rw [defect_eq]; exact isogeny_loss _ _
end Depth
end BSD.P2.H
end CurveBSD
end
end
