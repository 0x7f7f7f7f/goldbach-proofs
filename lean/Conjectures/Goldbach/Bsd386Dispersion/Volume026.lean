import Conjectures.Goldbach.Bsd386Dispersion.Volume001
import Conjectures.Goldbach.Bsd386Dispersion.Volume015
import Conjectures.Goldbach.Bsd386Dispersion.Volume022
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.CategoryTheory.Limits.Types.Pullbacks
import Mathlib.Algebra.Homology.ShortComplex.ShortExact
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.CategoryTheory.Monoidal.Preadditive
import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLogExp
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.WithTopBot
import Mathlib.Analysis.Complex.ExponentialBounds
/- Adapted openai/math@0364b3e06d1c3b91010358658966a9ae79491f15 BSD, Apache-2.0.
Revised proofs, terms, names and dependencies. Source and licence in Bsd386Dispersion.
-/
noncomputable section
section
universe v u
open CategoryTheory
namespace CurveBSD
open CategoryTheory Limits
namespace BSD.SharedCat.FM
variable {C:Type u} [Category.{v} C] [Abelian C] {X Y Z:C}
lemma exact_iff (s:ShortComplex C):
  s.Exact ↔ ∀ y,ap s.g y=0 → ∃ x,ap s.f x=y:=
 (s.exact_map_iff_of_faithful (embedding C)).symm.trans
  (ShortComplex.moduleCat_exact_iff _)
lemma exact_iff_function_exact (s:ShortComplex C):
  s.Exact ↔ Function.Exact (ap s.f) (ap s.g):=
 (s.exact_map_iff_of_faithful (embedding C)).symm.trans
  (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _)
@[simp] lemma ap_g_f (s:ShortComplex C) (x:El s.X₁):
  ap s.g (ap s.f x)=0:=by
 rw [← ap_comp,s.zero,ap_zero]
end FM
end SharedCat
end BSD
section
open CurveBSD.BSD
open CurveBSD.BSD.SharedCat
open CurveBSD.BSD.SharedCat.FM
variable {C:Type u} [Category.{v} C] [Abelian C] {X Y Z:C}
lemma CategoryTheory.ShortComplex.Exact.ex_ap
  {s:ShortComplex C} (h:s.Exact) (y:El s.X₂) (hy:ap s.g y=0):
  ∃ x,ap s.f x=y:=
 (exact_iff s).mp h y hy
end
namespace BSD
namespace SharedCat
namespace FM
variable {C:Type u} [Category.{v} C] [Abelian C] {X Y Z:C}
lemma shortExact_iff (s:ShortComplex C):
  s.ShortExact ↔ Function.Injective (ap s.f) ∧
   (∀ y,ap s.g y=0 → ∃ x,ap s.f x=y)∧Function.Surjective (ap s.g):=by
 rw [← exact_iff s, ← mono_iff_injective, ← epi_iff_surjective]
 exact ⟨fun h => ⟨h.mono_f,h.exact,h.epi_g⟩,fun ⟨_,h,_⟩ => ⟨h⟩⟩
lemma shortExact_mk_iff (f:X ⟶ Y) (g:Y ⟶ Z) (w:f ≫ g=0):
  (ShortComplex.mk f g w).ShortExact ↔ Function.Injective (ap f) ∧
   (∀ y,ap g y=0 → ∃ x,ap f x=y)∧Function.Surjective (ap g):=
 shortExact_iff _
lemma kernel_iff (f:X ⟶ Y) (x:El X):
  ap f x=0 ↔ ∃ z,ap (kernel.ι f) z=x:=
 (exact_iff_function_exact _).mp (ShortComplex.kernelSequence_exact f) x
lemma cokernel_iff (f:X ⟶ Y) (y:El Y):
  ap (cokernel.π f) y=0 ↔ ∃ x,ap f x=y:=
 (exact_iff_function_exact _).mp (ShortComplex.cokernelSequence_exact f) y
@[simp] lemma ap_kernel_ι (f:X ⟶ Y) (z:El (kernel f)):
  ap f (ap (kernel.ι f) z)=0:=
 (kernel_iff f _).mpr ⟨z,rfl⟩
@[simp] lemma ap_cokernel_π (f:X ⟶ Y) (x:El X):
  ap (cokernel.π f) (ap f x)=0:=
 (cokernel_iff f _).mpr ⟨x,rfl⟩
@[simp] lemma ap_kernel_ι_lift (f:X ⟶ Y) (g:Y ⟶ Z) (w:f ≫ g=0) (x:El X):
  ap (kernel.ι g) (ap (kernel.lift g f w) x)=ap f x:=by
 rw [← ap_comp,kernel.lift_ι]
@[simp] lemma ap_cokernel_desc_π (f:X ⟶ Y) (g:Y ⟶ Z) (w:f ≫ g=0) (y:El Y):
  ap (cokernel.desc f g w) (ap (cokernel.π f) y)=ap g y:=by
 rw [← ap_comp,cokernel.π_desc]
@[simp] lemma ap_image_ι (f:X ⟶ Y) (x:El X):
  ap (image.ι f) (ap (factorThruImage f) x)=ap f x:=by
 rw [← ap_comp,image.fac]
lemma image_iff (f:X ⟶ Y) (y:El Y):
  (∃ z,ap (image.ι f) z=y) ↔ ∃ x,ap f x=y:=by
 constructor
 · rintro ⟨z,rfl⟩
   obtain ⟨x,rfl⟩:=surjective_ap (factorThruImage f) z
   exact ⟨x,(ap_image_ι f x).symm⟩
 · rintro ⟨x,rfl⟩
   exact ⟨_,ap_image_ι f x⟩
end BSD.SharedCat.FM
end CurveBSD
end
section
universe v u
open CategoryTheory
open CurveBSD CategoryTheory
namespace CurveBSD
open CurveBSD
open CategoryTheory CategoryTheory Limits
namespace BSD.SharedCat.FM
variable {C:Type u} [Category.{v} C] [Abelian C] {X Y Z:C} {W:C}
section Biprod
@[simp] lemma ap_fst_inl (x:El X):
  ap biprod.fst (ap biprod.inl x:El (X ⊞ Y))=x:=by
 rw [← ap_comp,biprod.inl_fst,ap_id]
@[simp] lemma ap_snd_inl (x:El X):
  ap biprod.snd (ap biprod.inl x:El (X ⊞ Y))=0:=by
 rw [← ap_comp,biprod.inl_snd,ap_zero]
@[simp] lemma ap_fst_inr (y:El Y):
  ap biprod.fst (ap biprod.inr y:El (X ⊞ Y))=0:=by
 rw [← ap_comp,biprod.inr_fst,ap_zero]
@[simp] lemma ap_snd_inr (y:El Y):
  ap biprod.snd (ap biprod.inr y:El (X ⊞ Y))=y:=by
 rw [← ap_comp,biprod.inr_snd,ap_id]
def biPair (x:El X) (y:El Y):El (X ⊞ Y):=
 ap biprod.inl x+ap biprod.inr y
@[simp] lemma ap_fst_biPair (x:El X) (y:El Y):
  ap biprod.fst (biPair x y)=x:=by simp [biPair]
@[simp] lemma ap_snd_biPair (x:El X) (y:El Y):
  ap biprod.snd (biPair x y)=y:=by simp [biPair]
@[simp] lemma biPair_eta (x:El (X ⊞ Y)):
  biPair (ap biprod.fst x) (ap biprod.snd x)=x:=by
 rw [biPair, ← ap_comp, ← ap_comp, ← ap_add,biprod.total,ap_id]
lemma biprod_ext {x y:El (X ⊞ Y)} (h₁:ap biprod.fst x=ap biprod.fst y)
  (h₂:ap biprod.snd x=ap biprod.snd y):x=y:=by
 rw [← biPair_eta x,h₁,h₂,biPair_eta]
lemma biPair_surjective (z:El (X ⊞ Y)) : ∃ x y,biPair x y=z:=
 ⟨_,_,biPair_eta z⟩
@[simp] lemma ap_biprod_lift (f:X ⟶ Y) (g:X ⟶ Z) (x:El X):
  ap (biprod.lift f g) x=biPair (ap f x) (ap g x):=by
 apply biprod_ext
 · rw [← ap_comp,biprod.lift_fst,ap_fst_biPair]
 · rw [← ap_comp,biprod.lift_snd,ap_snd_biPair]
@[simp] lemma ap_biprod_desc (f:X ⟶ Z) (g:Y ⟶ Z) (x:El (X ⊞ Y)):
  ap (biprod.desc f g) x=ap f (ap biprod.fst x)+ap g (ap biprod.snd x):=by
 obtain ⟨x,y,rfl⟩:=biPair_surjective x
 rw [ap_fst_biPair,ap_snd_biPair,biPair,map_add,
  ← ap_comp, ← ap_comp,biprod.inl_desc,biprod.inr_desc]
lemma ap_biprod_map (f:W ⟶ Y) (g:X ⟶ Z) (x:El (W ⊞ X)):
  ap (biprod.map f g) x=biPair (ap f (ap biprod.fst x)) (ap g (ap biprod.snd x)):=by
 apply biprod_ext
 · rw [← ap_comp,biprod.map_fst,ap_comp,ap_fst_biPair]
 · rw [← ap_comp,biprod.map_snd,ap_comp,ap_snd_biPair]
@[simp] lemma ap_fst_map (f:W ⟶ Y) (g:X ⟶ Z) (x:El (W ⊞ X)):
  ap biprod.fst (ap (biprod.map f g) x)=ap f (ap biprod.fst x):=by
 rw [ap_biprod_map,ap_fst_biPair]
@[simp] lemma ap_snd_map (f:W ⟶ Y) (g:X ⟶ Z) (x:El (W ⊞ X)):
  ap biprod.snd (ap (biprod.map f g) x)=ap g (ap biprod.snd x):=by
 rw [ap_biprod_map,ap_snd_biPair]
@[simp] lemma ap_biprod_map_biPair (f:W ⟶ Y) (g:X ⟶ Z) (w:El W) (x:El X):
  ap (biprod.map f g) (biPair w x)=biPair (ap f w) (ap g x):=by
 rw [ap_biprod_map,ap_fst_biPair,ap_snd_biPair]
end Biprod
section Pullback
lemma isPullback_iff (t:W ⟶ X) (l:W ⟶ Y) (r:X ⟶ Z) (b:Y ⟶ Z):
  IsPullback t l r b ↔ t ≫ r=l ≫ b ∧
   (∀ x y,ap t x=ap t y∧ap l x=ap l y → x=y) ∧
   (∀ x y,ap r x=ap b y → ∃ w,ap t w=x∧ap l w=y):=by
 by_cases hc:t ≫ r=l ≫ b
 · let F:=embedding C ⋙ forget _
   rw [← IsPullback.map_iff F hc,Types.isPullback_iff,
    ← F.map_comp, ← F.map_comp]
   simp only [hc]
   rfl
 · exact ⟨fun h => (hc h.w).elim,fun h => (hc h.1).elim⟩
end Pullback
end FM
end SharedCat
end BSD
section
open CurveBSD.BSD
open CurveBSD.BSD.SharedCat
open CurveBSD.BSD.SharedCat.FM
variable {C:Type u} [Category.{v} C] [Abelian C] {X Y Z:C} {W:C}
lemma CategoryTheory.IsPullback.ex_el {t:W ⟶ X} {l:W ⟶ Y}
  {r:X ⟶ Z} {b:Y ⟶ Z} (pb:IsPullback t l r b)
  (x:El X) (y:El Y) (h:ap r x=ap b y):
  ∃ w,ap t w=x∧ap l w=y:=
 ((isPullback_iff ..).mp pb).2.2 _ _ h
end
namespace BSD
namespace SharedCat
namespace FM
variable {C:Type u} [Category.{v} C] [Abelian C] {X Y Z:C} {W:C}
section Pullback
end Pullback
end FM
end SharedCat
end BSD
section
open CurveBSD.BSD
open CurveBSD.BSD.SharedCat
open CurveBSD.BSD.SharedCat.FM
variable {C:Type u} [Category.{v} C] [Abelian C] {X Y Z:C} {W:C}
lemma CategoryTheory.IsPullback.el_ext {t:W ⟶ X} {l:W ⟶ Y}
  {r:X ⟶ Z} {b:Y ⟶ Z} (pb:IsPullback t l r b)
  {x y:El W} (ht:ap t x=ap t y) (hl:ap l x=ap l y):
  x=y:=
 ((isPullback_iff ..).mp pb).2.1 _ _ ⟨ht,hl⟩
end
namespace BSD
namespace SharedCat
namespace FM
variable {C:Type u} [Category.{v} C] [Abelian C] {X Y Z:C} {W:C}
section Pullback
end Pullback
end BSD.SharedCat.FM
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
variable {C:Type*} [Category* C] [Abelian C]
namespace EulerAux
open SharedCat SharedCat.FM
def Extension (X Y Z:C):Prop:=
 ∃ f:X ⟶ Y, ∃ g:Y ⟶ Z, ∃ h,(ShortComplex.mk f g h).ShortExact
variable {P Q:C}
lemma horseshoe {s:ShortComplex C} (hs:s.ShortExact) (u:P ⟶ s.X₁)
  (v:Q ⟶ s.X₃) [Epi u] [Epi v] [Projective Q]:
  ∃ e:P ⊞ Q ⟶ s.X₂,Epi e∧Extension (kernel u) (kernel e) (kernel v):=by
 have:=hs.mono_f
 have:=hs.epi_g
 obtain ⟨l,hl⟩:=Projective.factors v s.g
 let e:=biprod.desc (u ≫ s.f) l
 have sq:biprod.snd ≫ v=e ≫ s.g:=by ext <;> simp [e,hl]
 have solve (y:El s.X₂) (q:El Q) (h:ap v q=ap s.g y):
   ∃ w,ap e w=y∧ap biprod.snd w=q:=by
  have hy:ap s.g (y-ap l q)=0:=by rw [map_sub, ← ap_comp,hl,h,sub_self]
  obtain ⟨x,hx⟩:=hs.exact.ex_ap _ hy
  obtain ⟨p,hp⟩:=surjective_ap u x
  exact ⟨biPair p q,by simp [e,hp,hx],by simp⟩
 refine ⟨e,(FM.epi_iff_surjective _).mpr (fun y => ?_), ?_⟩
 · obtain ⟨q,hq⟩:=surjective_ap v (ap s.g y)
   obtain ⟨w,hw, -⟩:=solve y q hq
   exact ⟨w,hw⟩
 let i:=kernel.lift e (kernel.ι u ≫ biprod.inl) (by simp [e])
 let j:=kernel.lift v (kernel.ι e ≫ biprod.snd) (by rw [Category.assoc,sq]; simp)
 have h:i ≫ j=0:=by rw [← cancel_mono (kernel.ι v)]; simp [i,j]
 refine ⟨i,j,h,(shortExact_mk_iff ..).mpr ⟨?_, ?_, ?_⟩⟩
 · intro x y hxy
   apply injective_ap (kernel.ι u)
   apply injective_ap (biprod.inl:P ⟶ P ⊞ Q)
   simpa [i] using congrArg (ap (kernel.ι e)) hxy
 · intro y hy
   let w:=ap (kernel.ι e) y
   have hsnd:ap biprod.snd w=0:=by
    simpa [w,j] using congrArg (ap (kernel.ι v)) hy
   let p:=ap biprod.fst w
   have hp:ap biprod.inl p=w:=by apply biprod_ext <;> simp [p,hsnd]
   have hp':ap u p=0:=by
    apply injective_ap s.f
    rw [map_zero, ← ap_comp,
     show u ≫ s.f=biprod.inl ≫ e by simp [e],ap_comp,hp]
    exact ap_kernel_ι e y
   obtain ⟨x,hx⟩:=(kernel_iff ..).mp hp'
   refine ⟨x,injective_ap (kernel.ι e) ?_⟩
   simpa [i,hx] using hp
 · intro z
   obtain ⟨w,hw,hz⟩:=solve 0 (ap (kernel.ι v) z) (by simp)
   obtain ⟨y,hy⟩:=(kernel_iff ..).mp hw
   exact ⟨y,injective_ap (kernel.ι v) (by simp [j,hy,hz])⟩
lemma pull_extension {X Y:C} {i:X ⟶ P} {j:X ⟶ Q} {f:P ⟶ Y} {g:Q ⟶ Y}
  (h:IsPullback i j f g) [Epi j]:
  Extension (kernel f) X Q:=by
 obtain ⟨l,hl,he⟩:=h.exists_lift (kernel.ι f) 0 (by simp)
 refine ⟨l,j,he,(shortExact_mk_iff ..).mpr ⟨?_, ?_,surjective_ap _⟩⟩
 · intro x y e
   apply injective_ap (kernel.ι f)
   rw [← hl,ap_comp,ap_comp,e]
 · intro x hx
   have:ap f (ap i x)=0:=by rw [← ap_comp,h.w,ap_comp,hx,map_zero]
   obtain ⟨y,hy⟩:=(kernel_iff ..).mp this
   refine ⟨y,h.el_ext ?_ ?_⟩
   · rw [← ap_comp,hl,hy]
   · rw [← ap_comp,he,hx]; simp
end EulerAux
variable {E:Type*} [Category* E] [Preadditive E] [HasBinaryBiproducts E] {M:Type*} [AddCommGroup M]
  (j:E ⥤ C) (w:E → M)
structure Euler:Prop where
 full:j.Full
 faithful:j.Faithful
 additive:j.Additive
 leftExact:PreservesFiniteLimits j
 projective (X:E):Projective (j.obj X)
 generate (Y:C) : ∃ (X:E) (f:j.obj X ⟶ Y),Epi f
 iso {X Y}:(X ≅ Y) → w X=w Y
 add (X Y):w (X ⊞ Y)=w X+w Y
namespace Euler
open EulerAux
variable {j w} (L:Euler j w)
def Free (_L:Euler j w) (X:C) (d:M):Prop:=
 ∃ P:E,Nonempty (X ≅ j.obj P)∧w P=d
lemma free (P):L.Free (j.obj P) (w P):=⟨P,⟨Iso.refl _⟩,rfl⟩
variable {L} {X Y:C} {a b:M}
lemma Free.projective (h:L.Free X a):Projective X:=by
 obtain ⟨P,⟨i⟩, -⟩:=h
 exact Projective.of_iso i.symm (L.projective _)
lemma Free.unique (h:L.Free X a) (k:L.Free X b):a=b:=by
 have:=L.full
 have:=L.faithful
 obtain ⟨P,⟨i⟩,rfl⟩:=h
 obtain ⟨Q,⟨i'⟩,rfl⟩:=k
 exact L.iso (j.preimageIso (i.symm ≪≫ i'))
lemma Free.of_iso (h:L.Free X a) (e:Y ≅ X):L.Free Y a:=by
 obtain ⟨P,⟨i⟩,rfl⟩:=h
 exact ⟨P,⟨e ≪≫ i⟩,rfl⟩
section
noncomputable local instance projection1677L142p1:BsdAux.TypeOf (@preservesBinaryBiproduct_of_preservesBiproduct) := @preservesBinaryBiproduct_of_preservesBiproduct
lemma Free.add (h:L.Free X a) (k:L.Free Y b):
  L.Free (X ⊞ Y) (a+b):=by
 have:=L.additive
 obtain ⟨P,⟨i⟩,rfl⟩:=h
 obtain ⟨Q,⟨i'⟩,rfl⟩:=k
 exact ⟨_,⟨biprod.mapIso i i' ≪≫ (j.mapBiprod _ _).symm⟩,L.add ..⟩
end
variable (L)
open scoped ZeroObject
lemma zero_free [HasZeroObject E]:L.Free 0 0:=by
 have:=L.additive
 have h:IsZero ((0:E) ⊞ 0):=by
  rw [IsZero.iff_id_eq_zero]
  ext
 refine ⟨0,⟨(isZero_zero C).iso (j.map_isZero (isZero_zero E))⟩, ?_⟩
 apply add_left_cancel (a:=w 0)
 rw [← L.add,add_zero]
 exact L.iso (h.iso (isZero_zero E))
def Val:ℕ → C → M → Prop
 | 0 => L.Free
 | n+1 => fun X d =>
   ∃ (P:C) (p:P ⟶ X) (a b:M),Epi p∧L.Free P a∧Val n (kernel p) b∧d=a-b
variable {L}
lemma Free.val [HasZeroObject E] (h:L.Free X a) (n:ℕ):L.Val n X a:=by
 induction n generalizing X a with
 | zero => rwa [Val]
 | succ n ih =>
   rw [Val]
   exact ⟨_,𝟙 X,_,0,inferInstance,h,ih (L.zero_free.of_iso (kernel.ofMono _)),by simp⟩
variable {n:ℕ}
lemma horse {s:ShortComplex C} (hs:s.ShortExact)
  (h:L.Val n s.X₁ a) (k:L.Val n s.X₃ b):
  L.Val n s.X₂ (a+b):=by
 induction n generalizing s a b with
 | zero =>
   rw [Val] at *
   have:=k.projective
   exact (h.add k).of_iso hs.splittingOfProjective.isoBinaryBiproduct
 | succ n ih =>
   rw [Val] at h k ⊢
   obtain ⟨P,p,r,u,ep,fp,vp,rfl⟩:=h
   obtain ⟨Q,q,t,v,eq',fq,vq,rfl⟩:=k
   have:=fq.projective
   obtain ⟨e,he,f,g,z,ex⟩:=horseshoe hs p q
   exact ⟨_,e,_,_,he,fp.add fq,ih ex vp vq,by abel⟩
variable [HasZeroObject E]
lemma unique (h:L.Val n X a) (k:L.Val n X b):a=b:=by
 induction n generalizing X a b with
 | zero => rw [Val] at h k; exact h.unique k
 | succ n ih =>
   rw [Val] at h k
   obtain ⟨P,p,r,u,ep,fp,vp,rfl⟩:=h
   obtain ⟨Q,q,t,v,eq',fq,vq,rfl⟩:=k
   obtain ⟨_,_,_,ex⟩:=pull_extension (IsPullback.of_hasPullback p q)
   obtain ⟨_,_,_,ex'⟩:=pull_extension (IsPullback.of_hasPullback p q).flip
   have e:=ih (X:=pullback p q) (horse ex vp (fq.val _)) (horse ex' vq (fp.val _))
   rw [sub_eq_sub_iff_add_eq_add,add_comm, ← e,add_comm]
variable (L) [HasKernels E]
omit [HasZeroObject E] in
lemma exists_val (X:C) : ∃ d,L.Val 2 X d:=by
 have:=L.full
 have:=L.additive
 have:=L.leftExact
 obtain ⟨P,p,ep⟩:=L.generate X
 obtain ⟨Q,q,eq'⟩:=L.generate (kernel p)
 obtain ⟨f,hf⟩:=j.map_surjective (q ≫ kernel.ι p)
 refine ⟨w P-(w Q-w (kernel f)), ?_⟩
 rw [Val]
 refine ⟨_,p,_,_,ep,L.free _, ?_,rfl⟩
 rw [Val]
 refine ⟨_,q,_,_,eq',L.free _, ?_,rfl⟩
 rw [Val]
 exact (L.free _).of_iso ((kernelCompMono _ (kernel.ι p)).symm ≪≫
  kernel.mapIso _ (j.map f) (Iso.refl _) (Iso.refl _) (by simp [hf]) ≪≫
  (PreservesKernel.iso j f).symm)
def value (X:C):M:=(L.exists_val X).choose
lemma value_obj (P:E):L.value (j.obj P)=w P:=
 unique (L.exists_val _).choose_spec ((L.free P).val _)
lemma value_exact {s:ShortComplex C} (hs:s.ShortExact):
  L.value s.X₂=L.value s.X₁+L.value s.X₃:=
 unique (L.exists_val _).choose_spec
  (horse hs (L.exists_val _).choose_spec (L.exists_val _).choose_spec)
end Euler
end Envelope
end BSD.H.Bundles
end CurveBSD
end
section
open Filter
namespace CurveBSD
open Filter Topology
namespace BSD.H.Bundles.Election
structure Contest (K B:Type*) where
 pts:K → B → ℝ
 bounds (k:K) : ∃ l h, ∀ b,l≤pts k b∧pts k b≤h
 err:B → ℝ
 pos (b:B):0<err b
 seed (η:ℝ):0<η → ∃ b,err b≤η
namespace Contest
variable {K B:Type*} [LinearOrder K] (C:Contest K B)
structure Result where
 ξ:K → ℝ
 constraint (k:K) (ε:ℝ):0<ε →
  ∃ (s:Finset K) (δ:ℝ),(∀ j∈s,j<k)∧0<δ ∧
   ∀ b,C.err b≤δ → (∀ j∈s,ξ j-δ≤C.pts j b) → C.pts k b<ξ k+ε
 u:Ultrafilter B
 small:Tendsto C.err u (𝓝 0)
 tendsto (k:K):Tendsto (C.pts k) u (𝓝 (ξ k))
section Existence
private def below (k:K) (g : ∀ j:K,j<k → ℝ):Set ℝ:=
 {x | ∀ (s:Finset K) (hs : ∀ j∈s,j<k) (δ:ℝ),0<δ →
  ∃ b,C.err b≤δ∧(∀ j (hj:j∈s),g j (hs j hj)-δ≤C.pts j b)∧x≤C.pts k b}
private lemma below_bdd (k:K) (g : ∀ j:K,j<k → ℝ):BddAbove (C.below k g):=by
 obtain ⟨l,h,p⟩:=C.bounds k
 refine ⟨h,fun x hx ↦ ?_⟩
 obtain ⟨b, -, -, h'⟩:=hx ∅ (by simp) 1 one_pos
 exact h'.trans (p b).2
private def hit (g:K → ℝ) (s:Finset K):Prop:=
 ∀ δ,0<δ → ∃ b,C.err b≤δ ∧ ∀ j∈s,g j-δ≤C.pts j b
omit [LinearOrder K] in
private lemma hit_empty (g:K → ℝ):C.hit g ∅ := by
 intro δ hδ
 obtain ⟨b,h⟩:=C.seed δ hδ
 exact ⟨b,h,by simp⟩
private lemma hit_all [WellFoundedLT K] (g:K → ℝ)
  (hg : ∀ k,g k=sSup (C.below k (fun j _ ↦ g j))) (s:Finset K):
  C.hit g s:=by
 suffices ∀ k (s:Finset K),(∀ j∈s,j≤k) → C.hit g s by
  rcases s.eq_empty_or_nonempty with rfl|h
  · exact C.hit_empty g
  exact this (s.max' h) s s.le_max'
 intro k
 induction k using WellFoundedLT.induction with
 | ind k ih =>
   have ne:(C.below k (fun j _ ↦ g j)).Nonempty:=by
    obtain ⟨l,h,p⟩:=C.bounds k
    refine ⟨l,fun s hs δ hδ ↦ ?_⟩
    have:C.hit g s:=by
     rcases s.eq_empty_or_nonempty with rfl|h
     · exact C.hit_empty g
     exact ih (s.max' h) (hs _ (s.max'_mem h)) s s.le_max'
    obtain ⟨b,h₁,h₂⟩:=this δ hδ
    exact ⟨b,h₁,h₂,(p b).1⟩
   intro s hs δ hδ
   obtain ⟨x,hx,h⟩:=exists_lt_of_lt_csSup ne ((sub_lt_self _ hδ).trans_eq (hg k))
   have r (j) (hj:j∈s.erase k):j<k:=
    lt_of_le_of_ne (hs j (Finset.mem_of_mem_erase hj)) (Finset.mem_erase.mp hj).1
   obtain ⟨b,h₁,h₂,h₃⟩:=hx _ r δ hδ
   refine ⟨b,h₁,fun j hj ↦ ?_⟩
   rcases eq_or_ne j k with rfl|hjk
   · exact h.le.trans h₃
   exact h₂ j (Finset.mem_erase.mpr ⟨hjk,hj⟩)
omit [LinearOrder K] in
private lemma via_ultra (g:K → ℝ) (h : ∀ s,C.hit g s):
  ∃ u:Ultrafilter B, ∀ (s:Finset K) (δ:ℝ),0<δ →
   ∀ᶠ b in u,C.err b≤δ ∧ ∀ j∈s,g j-δ≤C.pts j b:=by
 classical
 let I:=Finset K×(Set.Ioi (0:ℝ))ᵒᵈ
 let δ (i:I):ℝ:=(OrderDual.ofDual i.2).val
 choose m hm using fun i:I ↦ h i.1 (δ i) (OrderDual.ofDual i.2).property
 refine ⟨(Ultrafilter.of atTop).map m,fun s d hd ↦ ?_⟩
 rw [Ultrafilter.coe_map,eventually_map]
 apply Ultrafilter.of_le
 refine eventually_atTop.mpr ⟨(s,OrderDual.toDual ⟨d,hd⟩),fun i hi ↦ ?_⟩
 have hs:s⊆i.1:=hi.1
 have hd':δ i≤d:=hi.2
 exact ⟨(hm i).1.trans hd',fun j hj ↦ (sub_le_sub_left hd' _).trans ((hm i).2 j (hs hj))⟩
lemma exists_result [WellFoundedLT K]:Nonempty C.Result:=by
 let step:=fun k g ↦ sSup (C.below k g)
 let g:K → ℝ:=wellFounded_lt.fix step
 have eq (k):g k=sSup (C.below k (fun j _ ↦ g j)):=
  wellFounded_lt.fix_eq step k
 obtain ⟨u,hu⟩:=C.via_ultra g (C.hit_all g eq)
 have hc (k:K) (ε:ℝ) (he:0<ε):
   ∃ (s:Finset K) (δ:ℝ),(∀ j∈s,j<k)∧0<δ ∧
    ∀ b,C.err b≤δ → (∀ j∈s,g j-δ≤C.pts j b) → C.pts k b<g k+ε:=by
  by_contra! h
  have:g k+ε∈C.below k (fun j _ ↦ g j):=
   fun s hs δ hd ↦ h s δ hs hd
  have h':=le_csSup (C.below_bdd ..) this
  rw [← eq] at h'
  linarith only [he,h']
 refine ⟨⟨g,hc,u,?_,?_⟩⟩
 · apply tendsto_order.mpr
   constructor
   · exact fun x hx ↦ Eventually.of_forall fun b ↦ hx.trans (C.pos b)
   · intro x hx
     obtain ⟨d,hd,hd'⟩:=exists_between hx
     exact (hu ∅ d hd).mono fun _ hb ↦ hb.1.trans_lt hd'
 · intro k
   apply tendsto_order.mpr
   constructor
   · intro x hx
     obtain ⟨d,hd,hd'⟩:=exists_between (sub_pos.mpr hx)
     exact (hu {k} d hd).mono fun _ hb ↦
      (show x<g k-d by linarith only [hd']).trans_le (hb.2 k (by simp))
   · intro x hx
     obtain ⟨s,d,-,hd,h⟩:=hc k (x-g k) (sub_pos.mpr hx)
     rw [add_sub_cancel] at h
     exact (hu s d hd).mono fun b hb ↦ h b hb.1 hb.2
end Existence
namespace Result
variable {C} (r:C.Result)
lemma le {I:Type*} {u:Filter I} [u.NeBot] (k:K) (b:I → B)
  (small:Tendsto (fun i ↦ C.err (b i)) u (𝓝 0))
  (hit : ∀ j<k,Tendsto (fun i ↦ C.pts j (b i)) u (𝓝 (r.ξ j)))
  {f:I → ℝ} {a:ℝ} (hf:Tendsto f u (𝓝 a)) (h : ∀ᶠ i in u,f i≤C.pts k (b i)):
  a≤r.ξ k:=by
 by_contra! h'
 obtain ⟨ε,he,he'⟩:=exists_between (sub_pos.mpr h')
 obtain ⟨s,d,hs,hd,hc⟩:=r.constraint k ε he
 have s₁:=small.eventually (ge_mem_nhds hd)
 have s₂ : ∀ᶠ i in u, ∀ j∈s,r.ξ j-d≤C.pts j (b i):=
  (eventually_all_finset s).mpr fun j hj ↦
   (hit j (hs j hj)).eventually (le_mem_nhds (sub_lt_self _ hd))
 have ha:a≤r.ξ k+ε:=by
  apply le_of_tendsto hf
  filter_upwards [h,s₁,s₂] with i hi₀ hi₁ hi₂
  exact hi₀.trans (hc _ hi₁ hi₂).le
 linarith only [he',ha]
lemma penalty (k:K) (ε:ℝ) (he:0<ε):
  ∃ (s:Finset K) (M:ℝ),(∀ j∈s,j<k) ∧ ∀ b,
   max (C.pts k b-r.ξ k) 0≤ε+M*(C.err b + ∑ j∈s, |C.pts j b-r.ξ j|):=by
 obtain ⟨s,d,hs,hd,h⟩:=r.constraint k ε he
 obtain ⟨l,H,hH⟩:=C.bounds k
 let M := |H-r.ξ k| / d
 have hm:0≤M:=div_nonneg (abs_nonneg _) hd.le
 refine ⟨s,M,hs,fun b ↦ ?_⟩
 let S := ∑ j∈s, |C.pts j b-r.ξ j|
 let T:=C.err b+S
 have hS:0≤S:=Finset.sum_nonneg (fun _ _ ↦ abs_nonneg _)
 have h₁:C.err b≤T:=le_add_of_nonneg_right hS
 have h₂:S≤T:=le_add_of_nonneg_left (C.pos b).le
 have h₃:=mul_nonneg hm (hS.trans h₂)
 change _≤ε+M*T
 refine max_le ?_ (add_nonneg he.le h₃)
 rcases le_total d T with hdT|hTd
 · have h₄:M*d = |H-r.ξ k| := div_mul_cancel₀ _ hd.ne'
   have h₅:C.pts k b≤H:=(hH b).2
   linarith only [h₅,he,le_abs_self (H-r.ξ k),h₄,mul_le_mul_of_nonneg_left hdT hm]
 · have hz : ∀ j∈s,r.ξ j-d≤C.pts j b:=by
    intro j hj
    have : |C.pts j b-r.ξ j| ≤ S:=
     Finset.single_le_sum (fun i _ ↦ abs_nonneg (C.pts i b-r.ξ i)) hj
    linarith only [(abs_le.mp (this.trans (h₂.trans hTd))).1]
   linarith only [h b (h₁.trans hTd) hz,h₃]
end Result
end Contest
structure Mixture {I:Type*} (u:Filter I) (J:I → Type*) [∀ i,Fintype (J i)] where
 m:ℝ
 w : ∀ i,J i → ℝ
 nn (i) (j):0≤w i j
 total (i) : ∑ j,w i j=m
namespace Mixture
variable {I:Type*} {u:Filter I} {J:I → Type*} [∀ i,Fintype (J i)] (p:Mixture u J)
section
variable (f g : ∀ i,J i → ℝ)
def mean (i:I) := ∑ j,p.w i j*f i j
def Small:Prop:=(∀ i j,0≤f i j)∧Tendsto (p.mean f) u (𝓝 0)
def Hits (a:ℝ):Prop:=p.Small (fun i j ↦ |f i j-a|)
lemma mono (i) (h : ∀ j,f i j≤g i j):p.mean f i≤p.mean g i:=
 Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (h j) (p.nn i j)
lemma simple (c:I → ℝ) (i):p.mean (fun i _ ↦ c i) i=p.m*c i:=by
 rw [mean, ← Finset.sum_mul,p.total]
lemma add (i):
  p.mean (fun i j ↦ f i j+g i j) i=p.mean f i+p.mean g i:=by
 simp only [mean,mul_add,Finset.sum_add_distrib]
lemma sub (i):
  p.mean (fun i j ↦ f i j-g i j) i=p.mean f i-p.mean g i:=by
 simp only [mean,mul_sub,Finset.sum_sub_distrib]
lemma scale (c:ℝ) (i):
  p.mean (fun i j ↦ c*f i j) i=c*p.mean f i:=by
 simp only [mean,Finset.mul_sum,mul_left_comm _ c]
lemma sum {L:Type*} (s:Finset L) (g:L → ∀ i,J i → ℝ) (i):
  p.mean (fun i j ↦ ∑ l∈s,g l i j) i = ∑ l∈s,p.mean (g l) i:=by
 simp only [mean,Finset.mul_sum]
 exact Finset.sum_comm
variable {p f g}
lemma Small.add (hf:p.Small f) (hg:p.Small g):
  p.Small (fun i j ↦ f i j+g i j):=by
 refine ⟨fun i j ↦ add_nonneg (hf.1 i j) (hg.1 i j), ?_⟩
 rw [show p.mean (fun i j ↦ f i j+g i j)=_ from funext (p.add f g)]
 simpa only [add_zero] using hf.2.add hg.2
lemma small_sum {L:Type*} (s:Finset L) (g:L → ∀ i,J i → ℝ)
  (hg : ∀ l∈s,p.Small (g l)):p.Small (fun i j ↦ ∑ l∈s,g l i j):=by
 refine ⟨fun i j ↦ Finset.sum_nonneg (fun l h ↦ (hg l h).1 i j), ?_⟩
 rw [show p.mean _=_ from funext (p.sum s g)]
 simpa only [Finset.sum_const_zero] using tendsto_finsetSum s (fun l h ↦ (hg l h).2)
lemma small_of_approx (hf : ∀ i j,0≤f i j)
  (approx : ∀ ε>(0:ℝ), ∃ (g : ∀ i,J i → ℝ) (c:ℝ),
   p.Small g ∧ ∀ᶠ i in u, ∀ j,f i j≤ε+c*g i j):p.Small f:=by
 refine ⟨hf,tendsto_order.mpr ⟨?_,?_⟩⟩
 · exact fun x hx ↦ Eventually.of_forall fun i ↦ hx.trans_le
    (Finset.sum_nonneg fun j _ ↦ mul_nonneg (p.nn i j) (hf i j))
 intro x hx
 let ε:=x/(|p.m| + 1)
 have pos:0 < |p.m| + 1:=add_pos_of_nonneg_of_pos (abs_nonneg _) one_pos
 have he:0<ε:=div_pos hx pos
 have e:p.m*ε<x:=by
  calc
   _<(|p.m| + 1)*ε:=
    mul_lt_mul_of_pos_right (by linarith only [le_abs_self p.m]) he
   _=x:=mul_div_cancel₀ _ pos.ne'
 obtain ⟨g,c,hg,h⟩:=approx ε he
 have l:Tendsto (fun i ↦ p.m*ε+c*p.mean g i) u (𝓝 (p.m*ε)):=by
  simpa only [mul_zero,add_zero] using (hg.2.const_mul c).const_add (p.m*ε)
 filter_upwards [h,l.eventually (gt_mem_nhds e)] with i hi hi'
 apply lt_of_le_of_lt _ hi'
 change p.mean f i≤_
 rw [← p.simple (fun _ ↦ ε) i, ← p.scale, ← p.add]
 exact p.mono _ _ i hi
lemma Small.smaller (hg:p.Small g) (hf : ∀ i j,0≤f i j) (le : ∀ i j,f i j≤g i j):
  p.Small f:=
 small_of_approx hf (fun _ he ↦ ⟨g,1,hg,Eventually.of_forall fun i j ↦ by
  rw [one_mul]
  exact (le i j).trans (le_add_of_nonneg_left he.le)⟩)
lemma concentrate {a b:ℝ} [u.NeBot]
  (up:p.Small (fun i j ↦ max (f i j-a) 0))
  {h:I → ℝ} (th:Tendsto h u (𝓝 b)) (ge:p.m*a≤b)
  (lo : ∀ᶠ i in u,h i≤p.mean f i):p.m*a=b∧p.Hits f a:=by
 let gap:=p.mean (fun i j ↦ |f i j-a|)
 let bound (i):=(2*p.mean (fun i j ↦ max (f i j-a) 0) i+p.m*a)-h i
 have nn (i):0≤gap i:=
  Finset.sum_nonneg fun j _ ↦ mul_nonneg (p.nn i j) (abs_nonneg _)
 have le:gap ≤ᶠ[u] bound:=by
  filter_upwards [lo] with i hi
  unfold bound gap
  refine le_trans ?_ (sub_le_sub_left hi _)
  rw [← p.simple (fun _ ↦ a) i, ← p.scale, ← p.add, ← p.sub]
  refine p.mono _ _ i (fun j ↦ abs_le.mpr ⟨?_,?_⟩)
  · linarith only [le_max_right (f i j-a) 0]
  · linarith only [le_max_left (f i j-a) 0]
 have t:Tendsto bound u (𝓝 (p.m*a-b)):=by
  simpa only [mul_zero,zero_add] using
   ((up.2.const_mul 2).add_const (p.m*a)).sub th
 have e:p.m*a=b:=
  ge.antisymm (sub_nonneg.mp <| ge_of_tendsto t
   (by filter_upwards [le] with i hi using (nn i).trans hi))
 rw [e,sub_self] at t
 exact ⟨e,fun _ _ ↦ abs_nonneg _,
  tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds t
   (Eventually.of_forall nn) le⟩
lemma small_simple (p:Mixture u J) {g:I → ℝ}
  (nn : ∀ i,0≤g i) (t:Tendsto g u (𝓝 0)):
  p.Small (fun i _ ↦ g i):=by
 refine ⟨fun i _ ↦ nn i, ?_⟩
 rw [show p.mean _=_ from funext (p.simple g)]
 simpa only [mul_zero] using t.const_mul p.m
lemma Hits.moving {a:ℝ} (hf:p.Hits f a) {h:I → ℝ} (t:Tendsto h u (𝓝 a)):
  p.Small (fun i j ↦ |f i j-h i|):=by
 have hh:p.Small (fun i _ ↦ |a-h i|):=
  p.small_simple (fun i ↦ abs_nonneg _) (by
   simpa only [sub_self,abs_zero] using ((tendsto_const_nhds (x:=a)).sub t).abs)
 exact (Small.add hf hh).smaller (fun _ _ ↦ abs_nonneg _)
  (fun i j ↦ abs_sub_le (f i j) a (h i))
end
lemma small_moving {L:Type*} [PseudoMetricSpace L] {f:L → ∀ i,J i → ℝ}
  (hf : ∀ x,p.Small (f x))
  (uc : ∀ ε>(0:ℝ), ∃ δ>(0:ℝ), ∀ x y,dist x y<δ →
   ∀ i j,f x i j≤ε+f y i j)
  {K:Set L} (cp:IsCompact K) {z : ∀ i,J i → L}
  (hz : ∀ᶠ i in u, ∀ j,z i j∈K):
  p.Small (fun i j ↦ f (z i j) i j):=by
 apply small_of_approx (fun i j ↦ (hf _).1 i j)
 intro ε he
 obtain ⟨δ,hd,h⟩:=uc ε he
 obtain ⟨s,-,hs,cover⟩:=Metric.finite_approx_of_totallyBounded cp.totallyBounded δ hd
 refine ⟨_,1,small_sum hs.toFinset f (fun x _ ↦ hf x), ?_⟩
 filter_upwards [hz] with i hi
 intro j
 obtain ⟨x,hx⟩:=Set.mem_iUnion.mp (cover (hi j))
 obtain ⟨xm,hdx⟩:=Set.mem_iUnion.mp hx
 rw [one_mul]
 exact (h (z i j) x hdx i j).trans (add_le_add le_rfl
  (Finset.single_le_sum (f:=fun y ↦ f y i j) (fun y _ ↦ (hf y).1 i j)
   (hs.mem_toFinset.mpr xm)))
lemma overshoot {K B:Type*} [LinearOrder K] {C:Contest K B}
  (r:C.Result) (k:K) (b : ∀ i,J i → B)
  (err:p.Small (fun i j ↦ C.err (b i j)))
  (hits : ∀ l<k,p.Hits (fun i j ↦ C.pts l (b i j)) (r.ξ l)):
  p.Small (fun i j ↦ max (C.pts k (b i j)-r.ξ k) 0):=by
 apply small_of_approx (fun _ _ ↦ le_max_right _ _)
 intro ε he
 obtain ⟨s,M,hs,hM⟩:=r.penalty k ε he
 exact ⟨_,M,err.add (small_sum s (fun l i j ↦ |C.pts l (b i j)-r.ξ l|)
  (fun l hl ↦ hits l (hs l hl))),Eventually.of_forall fun _ _ ↦ hM _⟩
end Mixture
end BSD.H.Bundles.Election
end CurveBSD
end
namespace CurveBSD.BSD.H.Row
open scoped Classical
variable {I:Type} {A B C D E:Shape I} {R:Type} [CommRing R]
namespace Mat
variable (A B R)
def inl:Mat (A+B) A R := .graph R fun _ => Sum.inl
def inr:Mat (A+B) B R := .graph R fun _ => Sum.inr
def fst:Mat A (A+B) R:=(inl A B R).tr
def snd:Mat B (A+B) R:=(inr A B R).tr
@[simp] theorem tr_inl:(inl A B R).tr=fst A B R:=rfl
@[simp] theorem tr_inr:(inr A B R).tr=snd A B R:=rfl
@[simp] theorem tr_fst:(fst A B R).tr=inl A B R:=rfl
@[simp] theorem tr_snd:(snd A B R).tr=inr A B R:=rfl
variable {A B R}
@[simp] theorem mm_inl_apply (i:I) {U:Type} (x:Matrix U ((A+B) i) R) (v a):
  (x*inl A B R i) v a=x v (.inl a):=mm_graph_apply ..
@[simp] theorem fst_mm_apply (i:I) {U:Type} (x:Matrix ((A+B) i) U R) (a v):
  (fst A B R i*x) a v=x (.inl a) v:=tr_graph_mm_apply ..
@[simp] theorem fst_inl_apply (i:I) (a b):
  (fst A B R) i a (.inl b)=if a=b then 1 else 0:=
 if_congr Sum.inl.inj_iff rfl rfl
@[simp] theorem fst_inr_apply (i:I) (a b):
  (fst A B R) i a (.inr b)=0:=ite_eq_right (by intro h; cases h)
@[simp] theorem inl_inr_apply (i:I) (a b):
  (inl A B R) i (.inr b) a=0:=fst_inr_apply ..
@[simp] theorem fst_inl:(Mat.mm (fst A B R) (inl A B R))=1:=by
 apply Mat.ext; intro i a b
 rw [mm_apply,one_apply,mm_inl_apply,fst_inl_apply]
 rfl
@[simp] theorem fst_inr:(Mat.mm (fst A B R) (inr A B R))=0:=by
 apply Mat.ext; intro i a b
 rw [mm_apply,fst_mm_apply]
 exact ite_eq_right (by intro h; cases h)
@[simp] theorem fst_inl_assoc (x:Mat A C R):
  (Mat.mm (fst A B R) ((Mat.mm (inl A B R) x)))=x:=by rw [← mm_assoc,fst_inl,one_mm]
@[simp] theorem fst_inr_assoc (x:Mat B C R):
  (Mat.mm (fst A B R) ((Mat.mm (inr A B R) x)))=0:=by rw [← mm_assoc,fst_inr,zero_mm]
@[simp] theorem mm_inr_apply (i:I) {U:Type} (x:Matrix U ((A+B) i) R) (v a):
  (x*inr A B R i) v a=x v (.inr a):=mm_graph_apply ..
@[simp] theorem snd_mm_apply (i:I) {U:Type} (x:Matrix ((A+B) i) U R) (a v):
  (snd A B R i*x) a v=x (.inr a) v:=tr_graph_mm_apply ..
@[simp] theorem snd_inr_apply (i:I) (a b):
  (snd A B R) i a (.inr b)=if a=b then 1 else 0:=
 if_congr Sum.inr.inj_iff rfl rfl
@[simp] theorem snd_inl_apply (i:I) (a b):
  (snd A B R) i a (.inl b)=0:=ite_eq_right (by intro h; cases h)
lemma inr_inr_apply (i:I) (a b):
  (inr A B R) i (.inr b) a=if a=b then 1 else 0:=snd_inr_apply ..
@[simp] theorem inr_inl_apply (i:I) (a b):
  (inr A B R) i (.inl b) a=0:=snd_inl_apply ..
@[simp] theorem snd_inr:(Mat.mm (snd A B R) (inr A B R))=1:=by
 apply Mat.ext; intro i a b
 rw [mm_apply,one_apply,mm_inr_apply,snd_inr_apply]
 rfl
@[simp] theorem snd_inl:(Mat.mm (snd A B R) (inl A B R))=0:=by
 apply Mat.ext; intro i a b
 rw [mm_apply,snd_mm_apply]
 exact ite_eq_right (by intro h; cases h)
@[simp] theorem snd_inr_assoc (x:Mat B C R):
  (Mat.mm (snd A B R) ((Mat.mm (inr A B R) x)))=x:=by rw [← mm_assoc,snd_inr,one_mm]
@[simp] theorem snd_inl_assoc (x:Mat A C R):
  (Mat.mm (snd A B R) ((Mat.mm (inl A B R) x)))=0:=by rw [← mm_assoc,snd_inl,zero_mm]
lemma ext_rows {x y:Mat (A+B) C R}
  (h:(Mat.mm (fst A B R) x)=(Mat.mm (fst A B R) y))
  (g:(Mat.mm (snd A B R) x)=(Mat.mm (snd A B R) y)):x=y:=by
 apply Mat.ext; intro i a c
 rcases a with a|b
 · simpa using congrArg (fun z:Mat A C R => z i a c) h
 · simpa using congrArg (fun z:Mat B C R => z i b c) g
lemma ext_cols {x y:Mat C (A+B) R}
  (h:(Mat.mm x (inl A B R))=(Mat.mm y (inl A B R)))
  (g:(Mat.mm x (inr A B R))=(Mat.mm y (inr A B R))):x=y:=by
 apply Mat.ext; intro i c a
 rcases a with a|b
 · simpa using congrArg (fun z:Mat C A R => z i c a) h
 · simpa using congrArg (fun z:Mat C B R => z i c b) g
lemma sum_proj:(Mat.mm (inl A B R) (fst A B R))+(Mat.mm (inr A B R) (snd A B R))=1:=by
 apply ext_rows <;> simp
def rows (x:Mat A C R) (y:Mat B C R):Mat (A+B) C R:=
 fun i => Matrix.of (Sum.elim (x i) (y i))
def cols (x:Mat A B R) (y:Mat A C R):Mat A (B+C) R:=(x.tr.rows y.tr).tr
def block (x:Mat A B R) (y:Mat A D R) (z:Mat C B R) (w:Mat C D R):
  Mat (A+C) (B+D) R:=rows (cols x y) (cols z w)
def bidi (x:Mat A B R) (y:Mat C D R):Mat (A+C) (B+D) R:=block x 0 0 y
section
variable (x:Mat A C R) (y:Mat B C R)
omit [CommRing R] in
@[simp] theorem rows_inl (i a c):rows x y i (.inl a) c=x i a c:=rfl
omit [CommRing R] in
@[simp] theorem rows_inr (i b c):rows x y i (.inr b) c=y i b c:=rfl
@[simp] theorem fst_rows:(Mat.mm (fst A B R) (rows x y))=x:=by apply Mat.ext; intro i a b; simp
@[simp] theorem snd_rows:(Mat.mm (snd A B R) (rows x y))=y:=by apply Mat.ext; intro i a b; simp
omit [CommRing R] in
@[simp] theorem tr_rows:(rows x y).tr=cols x.tr y.tr:=rfl
lemma rows_eq:rows x y=(Mat.mm (inl A B R) x)+(Mat.mm (inr A B R) y):=by
 apply ext_rows <;> simp
lemma rows_mm (z:Mat C D R):
  (Mat.mm (rows x y) z)=rows ((Mat.mm x z)) ((Mat.mm y z)):=by rw [rows_eq,rows_eq]; simp
@[simp] theorem fst_rows_assoc (z:Mat C D R):
  (Mat.mm (fst A B R) ((Mat.mm (rows x y) z)))=(Mat.mm x z):=by rw [← mm_assoc,fst_rows]
@[simp] theorem snd_rows_assoc (z:Mat C D R):
  (Mat.mm (snd A B R) ((Mat.mm (rows x y) z)))=(Mat.mm y z):=by rw [← mm_assoc,snd_rows]
@[simp] theorem rows_fst_snd:rows (fst A B R) (snd A B R)=1:=by
 apply ext_rows <;> simp
end
omit [CommRing R] in
@[simp] theorem cols_inl_apply (x:Mat C A R) (y:Mat C B R) (i c a):
  cols x y i c (.inl a)=x i c a:=rfl
omit [CommRing R] in
@[simp] theorem cols_inr_apply (x:Mat C A R) (y:Mat C B R) (i c b):
  cols x y i c (.inr b)=y i c b:=rfl
section
variable (x:Mat C A R) (y:Mat C B R)
@[simp] theorem cols_inl:(Mat.mm (cols x y) (inl A B R))=x:=by apply Mat.ext; intro i a b; simp
@[simp] theorem cols_inr:(Mat.mm (cols x y) (inr A B R))=y:=by apply Mat.ext; intro i a b; simp
@[simp] theorem cols_inl_assoc (z:Mat A D R):
  (Mat.mm (cols x y) ((Mat.mm (inl A B R) z)))=(Mat.mm x z):=by rw [← mm_assoc,cols_inl]
@[simp] theorem cols_inr_assoc (z:Mat B D R):
  (Mat.mm (cols x y) ((Mat.mm (inr A B R) z)))=(Mat.mm y z):=by rw [← mm_assoc,cols_inr]
omit [CommRing R] in
@[simp] theorem tr_cols:(cols x y).tr=rows x.tr y.tr:=rfl
lemma cols_eq:cols x y=(Mat.mm x (fst A B R))+(Mat.mm y (snd A B R)):=by
 apply ext_cols <;> simp
lemma mm_cols (z:Mat D C R):
  (Mat.mm z (cols x y))=cols ((Mat.mm z x)) ((Mat.mm z y)):=by apply ext_cols <;> simp
@[simp] theorem cols_inl_inr:cols (inl A B R) (inr A B R)=1:=by
 apply ext_cols <;> simp
@[simp] theorem cols_rows (z:Mat A D R) (w:Mat B D R):
  (Mat.mm (cols x y) (rows z w))=(Mat.mm x z)+(Mat.mm y w):=by rw [cols_eq]; simp
end
section
variable (x:Mat A B R) (y:Mat A D R) (z:Mat C B R) (w:Mat C D R)
omit [CommRing R] in
lemma block_apply (i):
  block x y z w i=Matrix.fromBlocks (x i) (y i) (z i) (w i):=by
 ext a b
 rcases a with _|_ <;> rcases b with _|_ <;> rfl
omit [CommRing R] in
lemma block_cols:block x y z w=cols (rows x z) (rows y w):=by
 apply Mat.ext; intro i a b
 rcases a with _|_ <;> rcases b with _|_ <;> rfl
omit [CommRing R] in
@[simp] theorem tr_block:(block x y z w).tr=block x.tr z.tr y.tr w.tr:=by
 rw [block_cols]; rfl
@[simp] theorem fst_block:(Mat.mm (fst A C R) (block x y z w))=cols x y:=fst_rows ..
@[simp] theorem snd_block:(Mat.mm (snd A C R) (block x y z w))=cols z w:=snd_rows ..
@[simp] theorem block_inl:(Mat.mm (block x y z w) (inl B D R))=rows x z:=by
 rw [block_cols,cols_inl]
@[simp] theorem block_inr:(Mat.mm (block x y z w) (inr B D R))=rows y w:=by
 rw [block_cols,cols_inr]
@[simp] theorem fst_block_assoc (u:Mat (B+D) E R):
  (Mat.mm (fst A C R) ((Mat.mm (block x y z w) u)))=(Mat.mm (cols x y) u):=fst_rows_assoc ..
@[simp] theorem snd_block_assoc (u:Mat (B+D) E R):
  (Mat.mm (snd A C R) ((Mat.mm (block x y z w) u)))=(Mat.mm (cols z w) u):=snd_rows_assoc ..
@[simp] theorem block_inl_assoc (u:Mat B E R):
  (Mat.mm (block x y z w) ((Mat.mm (inl B D R) u)))=(Mat.mm (rows x z) u):=by rw [← mm_assoc,block_inl]
@[simp] theorem block_inr_assoc (u:Mat D E R):
  (Mat.mm (block x y z w) ((Mat.mm (inr B D R) u)))=(Mat.mm (rows y w) u):=by rw [← mm_assoc,block_inr]
@[simp] theorem block_rows (a:Mat B E R) (b:Mat D E R):
  (Mat.mm (block x y z w) (rows a b))=rows ((Mat.mm x a)+(Mat.mm y b)) ((Mat.mm z a)+(Mat.mm w b)):=by
 apply ext_rows <;> simp
@[simp] theorem cols_block (a:Mat E A R) (b:Mat E C R):
  (Mat.mm (cols a b) (block x y z w))=cols ((Mat.mm a x)+(Mat.mm b z)) ((Mat.mm a y)+(Mat.mm b w)):=by
 apply ext_cols <;> simp
lemma block_mm {F} (a:Mat B E R) (b:Mat B F R) (c:Mat D E R) (d:Mat D F R):
  (Mat.mm (block x y z w) (block a b c d))=block ((Mat.mm x a)+(Mat.mm y c)) ((Mat.mm x b)+(Mat.mm y d))
   ((Mat.mm z a)+(Mat.mm w c)) ((Mat.mm z b)+(Mat.mm w d)):=by
 apply ext_rows <;> simp
end
section
variable (x:Mat A B R) (y:Mat C D R)
@[simp] theorem tr_bidi:(bidi x y).tr=bidi x.tr y.tr:=tr_block ..
@[simp] theorem fst_bidi:(Mat.mm (fst A C R) (bidi x y))=(Mat.mm x (fst B D R)):=by
 unfold bidi
 rw [fst_block,cols_eq]; simp
@[simp] theorem snd_bidi:(Mat.mm (snd A C R) (bidi x y))=(Mat.mm y (snd B D R)):=by
 unfold bidi
 rw [snd_block,cols_eq]; simp
@[simp] theorem bidi_inl:(Mat.mm (bidi x y) (inl B D R))=(Mat.mm (inl A C R) x):=by
 unfold bidi
 rw [block_inl,rows_eq]; simp
@[simp] theorem bidi_inr:(Mat.mm (bidi x y) (inr B D R))=(Mat.mm (inr A C R) y):=by
 unfold bidi
 rw [block_inr,rows_eq]; simp
@[simp] theorem fst_bidi_assoc (u:Mat (B+D) E R):
  (Mat.mm (fst A C R) ((Mat.mm (bidi x y) u)))=(Mat.mm x ((Mat.mm (fst B D R) u))):=by
 rw [← mm_assoc,fst_bidi,mm_assoc]
@[simp] theorem snd_bidi_assoc (u:Mat (B+D) E R):
  (Mat.mm (snd A C R) ((Mat.mm (bidi x y) u)))=(Mat.mm y ((Mat.mm (snd B D R) u))):=by
 rw [← mm_assoc,snd_bidi,mm_assoc]
@[simp] theorem bidi_inl_assoc (u:Mat B E R):
  (Mat.mm (bidi x y) ((Mat.mm (inl B D R) u)))=(Mat.mm (inl A C R) (Mat.mm x u)):=by
 rw [← mm_assoc,bidi_inl,mm_assoc]
@[simp] theorem bidi_inr_assoc (u:Mat D E R):
  (Mat.mm (bidi x y) ((Mat.mm (inr B D R) u)))=(Mat.mm (inr A C R) (Mat.mm y u)):=by
 rw [← mm_assoc,bidi_inr,mm_assoc]
@[simp] theorem bidi_rows (a:Mat B E R) (b:Mat D E R):
  (Mat.mm (bidi x y) (rows a b))=rows ((Mat.mm x a)) ((Mat.mm y b)):=by
 simp [bidi]
@[simp] theorem cols_bidi (a:Mat E A R) (b:Mat E C R):
  (Mat.mm (cols a b) (bidi x y))=cols ((Mat.mm a x)) ((Mat.mm b y)):=by
 simp [bidi]
lemma bidi_mm {F} (z:Mat B E R) (w:Mat D F R):
  (Mat.mm (bidi x y) (bidi z w))=bidi ((Mat.mm x z)) ((Mat.mm y w)):=by
 simp [bidi,block_mm]
@[simp] theorem bidi_one:bidi (1:Mat A A R) (1:Mat B B R)=1:=by
 apply ext_cols <;> simp
end
variable {S:Type} [CommRing S] (f:R →+* S)
@[simp] theorem map_inl:map f (inl A B R)=inl A B S:=map_graph ..
@[simp] theorem map_inr:map f (inr A B R)=inr A B S:=map_graph ..
@[simp] theorem map_fst:map f (fst A B R)=fst A B S:=by simp only [fst,map_tr,map_inl]
@[simp] theorem map_snd:map f (snd A B R)=snd A B S:=by simp only [snd,map_tr,map_inr]
@[simp] theorem map_rows (x:Mat A C R) (y:Mat B C R):
  map f (rows x y)=rows (map f x) (map f y):=by simp [rows_eq]
@[simp] theorem map_cols (x:Mat A B R) (y:Mat A C R):
  map f (cols x y)=cols (map f x) (map f y):=by simp [cols_eq]
@[simp] theorem map_block (x:Mat A B R) (y:Mat A D R) (z:Mat C B R) (w:Mat C D R):
  map f (block x y z w)=block (map f x) (map f y) (map f z) (map f w):=by simp [block]
@[simp] theorem map_bidi (x:Mat A B R) (y:Mat C D R):
  map f (bidi x y)=bidi (map f x) (map f y):=by simp [bidi]
end Mat
end CurveBSD.BSD.H.Row
section
open CategoryTheory
namespace CurveBSD.BSD.H.Row
variable {I:Type}
structure Menu (I:Type) where
 Tok:Type
 shape:Tok → Shape I
 pos (a:Tok) (i:I):0<(shape a).card i
inductive Word (m:Menu I)
| atom:m.Tok → Word m
| nil
| mul:Word m → Word m → Word m
| add:Word m → Word m → Word m
variable {m:Menu I} {R:Type}
namespace Word
abbrev shape:Word m → Shape I:=
 Word.rec m.shape 1 (fun _ _ => (· * ·)) (fun _ _ => (· + ·))
@[simp] theorem shape_atom (a:m.Tok):(atom a).shape=m.shape a:=rfl
@[simp] theorem shape_nil:(nil:Word m).shape=1:=rfl
@[simp] theorem shape_mul (g h:Word m):(g.mul h).shape=g.shape*h.shape:=rfl
@[simp] theorem shape_add (g h:Word m):(g.add h).shape=g.shape+h.shape:=rfl
abbrev cnt:Word m → ℕ:=
 Word.rec (fun _ => 1) 1 (fun _ _ => (· * ·)) (fun _ _ => (· + ·))
@[simp] theorem cnt_atom (a:m.Tok):(atom a).cnt=1:=rfl
@[simp] theorem cnt_nil:(nil:Word m).cnt=1:=rfl
@[simp] theorem cnt_mul (g h:Word m):(g.mul h).cnt=g.cnt*h.cnt:=rfl
@[simp] theorem cnt_add (g h:Word m):(g.add h).cnt=g.cnt+h.cnt:=rfl
lemma cnt_pos (g:Word m):0<g.cnt:=by
 induction g with
 | atom | nil => exact Nat.succ_pos _
 | mul _ _ ih jh => exact Nat.mul_pos ih jh
 | add _ _ ih => exact Nat.add_pos_left ih _
abbrev grade:Word m → (I → ℕ):=
 Word.rec (fun a => (m.shape a).card) 1 (fun _ _ => (· * ·)) (fun _ _ x _ => x)
@[simp] theorem grade_atom (a:m.Tok):(atom a).grade=(m.shape a).card:=rfl
@[simp] theorem grade_nil:(nil:Word m).grade=1:=rfl
@[simp] theorem grade_mul (g h:Word m):(g.mul h).grade=g.grade*h.grade:=rfl
@[simp] theorem grade_add (g h:Word m):(g.add h).grade=g.grade:=rfl
lemma grade_pos (g:Word m) (i:I):0<g.grade i:=by
 induction g with
 | atom => exact m.pos ..
 | nil => exact Nat.succ_pos _
 | mul _ _ ih jh => exact Nat.mul_pos ih jh
 | add _ _ ih => exact ih
def Good:Word m → Prop
| atom _ | nil => True
| mul g h => g.Good∧h.Good
| add g h => g.Good∧h.Good∧g.grade=h.grade
lemma card {g:Word m} (hg:g.Good) (i):
  g.shape.card i=g.grade i*g.cnt:=by
 induction g with
 | atom => rw [cnt_atom,mul_one]
 | nil => exact Fintype.card_unit
 | mul _ _ ih jh =>
   rw [shape_mul,Shape.card_mul,ih hg.1,jh hg.2]
   exact mul_mul_mul_comm ..
 | add _ _ ih jh =>
   rw [shape_add,Shape.card_add,ih hg.1,jh hg.2.1, ← hg.2.2, ← mul_add]
lemma exists_bare (g:Word m):
  ∃ h:Word m,h.Good∧h.cnt=1∧h.grade=g.grade:=by
 induction g with
 | atom a => exact ⟨.atom a,trivial,rfl,rfl⟩
 | nil => exact ⟨.nil,trivial,rfl,rfl⟩
 | add _ _ ih => exact ih
 | mul _ _ ih jh =>
   obtain ⟨x,hx,cx,gx⟩:=ih
   obtain ⟨y,hy,cy,gy⟩:=jh
   exact ⟨x.mul y,⟨hx,hy⟩,by rw [cnt_mul,cx,cy,mul_one],by rw [grade_mul,gx,gy]⟩
end Word
structure Reg (m:Menu I) (_R:Type) where
 word:Word m
 good:word.Good
namespace Reg
abbrev shape (g:Reg m R):Shape I:=g.1.shape
abbrev grade (g:Reg m R):I → ℕ:=g.1.grade
abbrev cnt (g:Reg m R):ℕ:=g.1.cnt
abbrev atom (a:m.Tok):Reg m R:=⟨.atom a,trivial⟩
abbrev nil:Reg m R:=⟨.nil,trivial⟩
abbrev mul (g h:Reg m R):Reg m R:=⟨g.1.mul h.1,g.2,h.2⟩
abbrev add (g h:Reg m R) (e:g.grade=h.grade):Reg m R:=
 ⟨g.1.add h.1,g.2,h.2,e⟩
lemma cnt_pos (g:Reg m R):0<g.cnt:=g.1.cnt_pos
lemma grade_pos (g:Reg m R) (i):0<g.grade i:=g.1.grade_pos i
lemma card (g:Reg m R) (i):g.shape.card i=g.grade i*g.cnt:=Word.card g.2 i
lemma pos (g:Reg m R) (i):0<g.shape.card i:=
 g.card i ▸ Nat.mul_pos (g.grade_pos i) g.cnt_pos
instance (g:Reg m R) (i:I):Nonempty (g.shape i):=
 Fintype.card_pos_iff.mp (g.pos i)
lemma exists_bare (g:Reg m R):
  ∃ h:Reg m R,h.cnt=1∧h.grade=g.grade:=by
 obtain ⟨h,e,z⟩:=g.1.exists_bare
 exact ⟨⟨h,e⟩,z⟩
@[simp] theorem shape_atom (a:m.Tok):(atom a:Reg m R).shape=m.shape a:=rfl
@[simp] theorem grade_atom (a:m.Tok):(atom a:Reg m R).grade=(m.shape a).card:=rfl
@[simp] theorem cnt_atom (a:m.Tok):(atom a:Reg m R).cnt=1:=rfl
@[simp] theorem shape_add (g h:Reg m R) e:(g.add h e).shape=g.shape+h.shape:=rfl
@[simp] theorem grade_add (g h:Reg m R) e:(g.add h e).grade=g.grade:=rfl
@[simp] theorem cnt_add (g h:Reg m R) e:(g.add h e).cnt=g.cnt+h.cnt:=rfl
variable {X Y Z:Reg m R}
structure Renum (X Y:Reg m R) where
 grade:X.grade=Y.grade
 reix:Reindex X.shape Y.shape
namespace Renum
def refl (X:Reg m R):Renum X X:=⟨rfl, .refl _⟩
def trans (e:Renum X Y) (f:Renum Y Z):Renum X Z:=
 ⟨e.grade.trans f.grade,e.reix.trans f.reix⟩
def symm (e:Renum X Y):Renum Y X:=⟨e.grade.symm,e.reix.symm⟩
variable (X Y Z) in
def assoc:Renum ((X.mul Y).mul Z) (X.mul (Y.mul Z)):=
 ⟨mul_assoc X.grade Y.grade Z.grade, .assoc _ _ _⟩
variable (X Y) in
def swap:Renum (X.mul Y) (Y.mul X):=⟨mul_comm X.grade Y.grade, .swap _ _⟩
variable (X) in
def unitL:Renum (nil.mul X) X:=⟨one_mul X.grade, .unitL _⟩
variable (X) in
def unitR:Renum (X.mul nil) X:=⟨mul_one X.grade, .unitR _⟩
abbrev mul {W} (e:Renum X Y) (f:Renum Z W):Renum (X.mul Z) (Y.mul W):=
 ⟨congrArg₂ (·*·) e.grade f.grade,e.reix.mul f.reix⟩
end Renum
end Reg
variable {A B C D:Shape I} [CommRing R]
open scoped Classical
namespace Mat
def Single (x:Mat A B R):Prop:=
 ∀ i b,(∀ a,x i a b=0) ∨ ∃ t, ∀ a,x i a b=if t=a then 1 else 0
namespace Single
lemma graph (f : ∀ i,B i → A i):(Mat.graph R f).Single:=
 fun i b => .inr ⟨f i b,fun _ => rfl⟩
lemma tr_graph (f : ∀ i,B i → A i) (hf : ∀ i,Function.Injective (f i)):
  (Mat.graph R f).tr.Single:=by
 intro i a
 by_cases ha : ∃ b,f i b=a
 · obtain ⟨b,rfl⟩:=ha
   exact .inr ⟨b,by simp [Mat.graph,(hf i).eq_iff,eq_comm]⟩
 · exact .inl (fun b => by simp [Mat.graph,not_exists.mp ha b])
lemma mm {x:Mat A B R} {y:Mat B C R} (hx:x.Single) (hy:y.Single):
  ((Mat.mm x y)).Single:=by
 intro i c
 rcases hy i c with hc|⟨t,hc⟩
 · exact .inl (by simp [Matrix.mul_apply,hc])
 · simpa [Matrix.mul_apply,hc] using hx i t
lemma kron {x:Mat A B R} {y:Mat C D R} (hx:x.Single) (hy:y.Single):
  ((Mat.kron x y)).Single:=by
 intro i bd
 rcases hx i bd.1 with h|⟨t,h⟩
 · exact .inl (by simp [h])
 rcases hy i bd.2 with g|⟨u,g⟩
 · exact .inl (by simp [g])
 right
 refine ⟨(t,u),fun a => ?_⟩
 rcases a with ⟨a,c⟩
 simp only [kron_apply,h,g]
 simp [← ite_and]
 congr 1
 change _=((t,u)=(a,c))
 simp [and_comm]
end Single
inductive Little:Mat A B R → Prop
| single {x}:x.Single → Little x
| zero:Little 0
| add {x y}:Little x → Little y → Little (x+y)
| neg {x}:Little x → Little (-x)
namespace Little
lemma mm {x:Mat A B R} {y:Mat B C R} (hx:x.Little) (hy:y.Little):
  ((Mat.mm x y)).Little:=by
 induction hx with
 | single e =>
   induction hy with
   | single f => exact single (e.mm f)
   | zero => rw [Mat.mm_zero]; exact zero
   | add _ _ ih jh => rw [Mat.mm_add]; exact add ih jh
   | neg _ ih => rw [Mat.mm_neg]; exact neg ih
 | zero => rw [Mat.zero_mm]; exact zero
 | add _ _ ih jh => rw [Mat.add_mm]; exact add ih jh
 | neg _ ih => rw [Mat.neg_mm]; exact neg ih
lemma kron {x:Mat A B R} {y:Mat C D R} (hx:x.Little) (hy:y.Little):
  ((Mat.kron x y)).Little:=by
 induction hx with
 | single e =>
   induction hy with
   | single f => exact single (e.kron f)
   | zero => rw [Mat.kron_zero]; exact zero
   | add _ _ ih jh => rw [Mat.kron_add]; exact add ih jh
   | neg _ ih => rw [Mat.kron_neg]; exact neg ih
 | zero => rw [Mat.zero_kron]; exact zero
 | add _ _ ih jh => rw [Mat.add_kron]; exact add ih jh
 | neg _ ih => rw [Mat.neg_kron]; exact neg ih
end Little
end Mat
namespace Reg
variable {X Y Z W:Reg m R}
structure Allowed {X Y:Reg m R} (f:Mat Y.shape X.shape R):Prop where
 cross:X.grade≠Y.grade → f=0
 little:f.Little
 little_tr:f.tr.Little
namespace Allowed
lemma tr {f:Mat Y.shape X.shape R} (hf:Allowed f):Allowed f.tr:=
 ⟨fun h => by rw [hf.cross (mt Eq.symm h)]; rfl,hf.little_tr,hf.little⟩
lemma graph (e:X.grade=Y.grade) {f} (hf : ∀ i,Function.Injective (f i)):
  Allowed (X:=X) (Y:=Y) (Mat.graph R f):=
 ⟨fun h => (h e).elim, .single (.graph _), .single (.tr_graph _ hf)⟩
lemma perm (e:Renum X Y):Allowed (e.reix.mat R):=
 graph e.grade fun i => (e.reix i).injective
lemma one:Allowed (1:Mat X.shape X.shape R):=by
 rw [← Reindex.mat_refl]
 exact perm (Renum.refl _)
lemma mm {f:Mat Y.shape X.shape R} {g:Mat X.shape Z.shape R} (hf:Allowed f)
  (hg:Allowed g):Allowed ((Mat.mm f g)):=by
 refine ⟨fun h => ?_,hf.little.mm hg.little,by rw [Mat.tr_mm]; exact hg.little_tr.mm hf.little_tr⟩
 by_cases e:Z.grade=X.grade
 · rw [hf.cross (fun e' => h (e.trans e')),Mat.zero_mm]
 · rw [hg.cross e,Mat.mm_zero]
lemma kron {f:Mat Y.shape X.shape R} {g:Mat Z.shape W.shape R} (hf:Allowed f)
  (hg:Allowed g):Allowed (X:=X.mul W) (Y:=Y.mul Z) ((Mat.kron f g)):=by
 refine ⟨fun h => ?_,hf.little.kron hg.little,hf.little_tr.kron hg.little_tr⟩
 by_cases e:X.grade=Y.grade
 · rw [hg.cross (fun e' => h (congrArg₂ (·*·) e e'))]; exact Mat.kron_zero _
 · rw [hf.cross e]; exact Mat.zero_kron _
def group (X Y:Reg m R):AddSubgroup (Mat Y.shape X.shape R) :=
 { carrier:={ f | Allowed (X:=X) (Y:=Y) f }
 , zero_mem':=⟨fun _ => rfl, .zero, .zero⟩
 , add_mem' {f g} hf hg:=by
    change Allowed f at hf; change Allowed g at hg
    exact ⟨fun h => by rw [hf.cross h,hg.cross h,add_zero], .add hf.little hg.little,
     .add hf.little_tr hg.little_tr⟩
 , neg_mem' {f} hf:=by
    change Allowed f at hf
    exact ⟨fun h => by rw [hf.cross h,neg_zero], .neg hf.little, .neg hf.little_tr⟩ }
end Allowed
open CategoryTheory
abbrev Hom (X Y:Reg m R) := ↥(Allowed.group X Y)
instance:SmallCategory (Reg m R) where
 Hom:=Hom
 id _:=⟨1,Allowed.one⟩
 comp f g:=⟨(Mat.mm g.1 f.1),Allowed.mm g.2 f.2⟩
 id_comp _:=Subtype.ext (Mat.mm_one ..)
 comp_id _:=Subtype.ext (Mat.one_mm ..)
 assoc _ _ _:=Subtype.ext (Mat.mm_assoc ..).symm
def mat (f:X ⟶ Y):Mat Y.shape X.shape R:=f.1
lemma ext {f g:X ⟶ Y} (e:mat f=mat g):f=g:=Subtype.ext e
lemma allowed (f:X ⟶ Y):Allowed (mat f):=f.2
instance:Preadditive (Reg m R) :=
 { homGroup X Y:=inferInstanceAs (AddCommGroup (Hom X Y))
 , add_comp _ _ _ _ _ _:=Subtype.ext (Mat.mm_add ..)
 , comp_add _ _ _ _ _ _:=Subtype.ext (Mat.add_mm ..) }
@[simp] theorem mat_id:mat (𝟙 X)=1:=rfl
@[simp] theorem mat_comp (f:X ⟶ Y) (g:Y ⟶ Z):mat (f ≫ g)=(Mat.mm (mat g) (mat f)):=rfl
@[simp] theorem mat_zero:mat (0:X ⟶ Y)=0:=rfl
@[simp] theorem mat_add (f g:X ⟶ Y):mat (f+g)=mat f+mat g:=rfl
@[simp] theorem mat_sub (f g:X ⟶ Y):mat (f-g)=mat f-mat g:=rfl
@[simp] theorem mat_neg (f:X ⟶ Y):mat (-f) = -(mat f):=rfl
def matAdd:(X ⟶ Y) →+ Mat Y.shape X.shape R where
 toFun:=mat
 map_zero':=rfl
 map_add' _ _:=rfl
@[simp] theorem mat_sum {ι:Type*} (t:Finset ι) (f:ι → (X ⟶ Y)):
  mat (∑ i∈t,f i) = ∑ i∈t,mat (f i):=map_sum matAdd f t
def perm (e:Renum X Y):X ≅ Y where
 hom:=⟨_,Allowed.perm e⟩
 inv:=⟨_,Allowed.perm e.symm⟩
 hom_inv_id:=ext e.reix.sx
 inv_hom_id:=ext e.reix.xs
@[simp] theorem mat_perm_hom (e:Renum X Y):
  mat (perm e).hom=e.reix.mat R:=rfl
@[simp] theorem mat_perm_inv (e:Renum X Y):
  mat (perm e).inv=e.symm.reix.mat R:=rfl
lemma perm_refl:perm (Renum.refl X)=Iso.refl X:=Iso.ext (ext Reindex.mat_refl)
open MonoidalCategory
def tensor (f:X ⟶ Y) (g:Z ⟶ W):X.mul Z ⟶ Y.mul W:=
 ⟨_,(allowed f).kron (allowed g)⟩
instance:MonoidalCategoryStruct (Reg m R) where
 tensorObj:=mul
 tensorUnit:=nil
 tensorHom:=tensor
 whiskerLeft X _ _ g:=tensor (𝟙 X) g
 whiskerRight f Z:=tensor f (𝟙 Z)
 associator _ _ _:=perm (.assoc _ _ _)
 leftUnitor _:=perm (.unitL _)
 rightUnitor _:=perm (.unitR _)
lemma perm_mul (e:Renum X Y) (f:Renum Z W):
  (perm (X:=X ⊗ Z) (Y:=Y ⊗ W) (e.mul f)).hom=(perm e).hom ⊗ₘ (perm f).hom:=
 ext (Reindex.mat_mul ..)
lemma perm_refl_hom:(perm (Renum.refl X)).hom=𝟙 X:=by rw [perm_refl]; rfl
lemma perm_trans_hom (e:Renum X Y) (f:Renum Y Z):
  (perm (e.trans f)).hom=(perm e).hom ≫ (perm f).hom:=
 ext (Reindex.mat_trans ..)
lemma perm_symm_hom (e:Renum X Y):(perm e.symm).hom=(perm e).inv:=rfl
lemma associator_eq:α_ X Y Z=perm (.assoc _ _ _):=rfl
lemma leftUnitor_eq:λ_ X=perm (.unitL _):=rfl
lemma rightUnitor_eq:ρ_ X=perm (.unitR _):=rfl
instance:MonoidalCategory (Reg m R):=by
 refine MonoidalCategory.ofTensorHom
  (fun _ _ => ext Mat.kron_one)
  (fun _ _ _ _ => rfl) (fun _ _ => rfl)
  (fun _ _ _ _ => ext (Mat.kron_mm ..))
  (fun _ _ _ => ext (Reindex.assoc_nat ..))
  (fun _ => ext (Reindex.unitL_nat ..))
  (fun _ => ext (Reindex.unitR_nat ..)) ?_ ?_
 · intros
   simp only [associator_eq, ← perm_refl_hom, ← perm_mul, ← perm_trans_hom]
   rfl
 · intros
   simp only [associator_eq,leftUnitor_eq,rightUnitor_eq, ← perm_refl_hom, ← perm_mul, ← perm_trans_hom]
   rfl
instance:SymmetricCategory (Reg m R) where
 braiding _ _:=perm (.swap _ _)
 braiding_naturality_right _ _ _ _:=ext (Reindex.swap_nat ..)
 braiding_naturality_left _ _:=ext (Reindex.swap_nat ..)
 hexagon_forward _ _ _:=by
  simp only [associator_eq, ← id_tensorHom, ← tensorHom_id, ← perm_refl_hom, ← perm_mul,
   ← perm_trans_hom]; rfl
 hexagon_reverse _ _ _:=by
  simp only [associator_eq, ← perm_symm_hom, ← id_tensorHom, ← tensorHom_id,
   ← perm_refl_hom, ← perm_mul, ← perm_trans_hom]; rfl
 symmetry _ _:=Iso.hom_inv_id _
instance:MonoidalPreadditive (Reg m R) :=
 { whiskerLeft_zero:=ext (Mat.kron_zero ..)
 , zero_whiskerRight:=ext (Mat.zero_kron ..)
 , whiskerLeft_add _ _:=ext (Mat.kron_add ..)
 , add_whiskerRight _ _:=ext (Mat.add_kron ..) }
lemma braiding_eq:β_ X Y=perm (.swap _ _):=rfl
@[simp] theorem shape_tensor:(X ⊗ Y).shape=X.shape*Y.shape:=rfl
@[simp] theorem grade_tensor:(X ⊗ Y).grade=X.grade*Y.grade:=rfl
@[simp] theorem cnt_tensor:(X ⊗ Y).cnt=X.cnt*Y.cnt:=rfl
@[simp] theorem shape_unit:(𝟙_ (Reg m R)).shape=1:=rfl
@[simp] theorem grade_unit:(𝟙_ (Reg m R)).grade=1:=rfl
@[simp] theorem cnt_unit:(𝟙_ (Reg m R)).cnt=1:=rfl
lemma cross (h:X.grade≠Y.grade) (f:X ⟶ Y):f=0:=
 ext ((allowed f).cross h)
def tr (f:X ⟶ Y):Y ⟶ X:=⟨_,(allowed f).tr⟩
@[simp] theorem mat_tr (f:X ⟶ Y):mat (tr f)=(mat f).tr:=rfl
@[simp] theorem tr_tr (f:X ⟶ Y):tr (tr f)=f:=rfl
@[simp] theorem tr_id:tr (𝟙 X)=𝟙 X:=ext Mat.tr_one
@[simp] theorem tr_comp (f:X ⟶ Y) (g:Y ⟶ Z):tr (f ≫ g)=tr g ≫ tr f:=
 ext (Mat.tr_mm ..)
@[simp] theorem tr_add (f g:X ⟶ Y):tr (f+g)=tr f+tr g:=rfl
@[simp] theorem tr_neg (f:X ⟶ Y):tr (-f) = -(tr f):=rfl
@[simp] theorem tr_tensor (f:X ⟶ Y) (g:Z ⟶ W):tr (f ⊗ₘ g)=tr f ⊗ₘ tr g:=rfl
def dual (e:X ≅ Y):X ≅ Y where
 hom:=tr e.inv
 inv:=tr e.hom
 hom_inv_id:=by rw [← tr_comp]; simp
 inv_hom_id:=by rw [← tr_comp]; simp
@[simp] theorem dual_hom (e:X ≅ Y):(dual e).hom=tr e.inv:=rfl
@[simp] theorem dual_inv (e:X ≅ Y):(dual e).inv=tr e.hom:=rfl
end Reg
end CurveBSD.BSD.H.Row
end
namespace CurveBSD.BSD.H.Row.Mat
variable {I J:Type} {R:Type} [CommRing R] {A B:Shape I} {x:Mat A B R}
lemma Little.bound (h:x.Little):
  ∃ M:ℝ, ∀ v:R → ℝ,v 0=0 → v 1=1 → (∀ r,v (-r)=v r) →
   (∀ r s,v (r+s)≤v r+v s) → ∀ i b, ∑ a,v (x i a b)≤M:=by
 classical
 induction h with
 | single hx =>
   refine ⟨1,fun v z one _ _ i b => ?_⟩
   rcases hx i b with hz | ⟨t,ht⟩
   · simp [hz,z]
   · simp [ht,apply_ite v,z,one]
 | zero => exact ⟨0,fun _ z _ _ _ _ _ => by simp [z]⟩
 | neg _ ih =>
   obtain ⟨M,h⟩:=ih
   exact ⟨M,fun v z o n a i b => by simpa [neg_apply,n] using h v z o n a i b⟩
 | add _ _ ih jh =>
   obtain ⟨M,h⟩:=ih
   obtain ⟨N,k⟩:=jh
   refine ⟨M+N,fun v z o n a i b => le_trans ?_ (add_le_add (h v z o n a i b) (k v z o n a i b))⟩
   rw [← Finset.sum_add_distrib]
   exact Finset.sum_le_sum fun _ _ => a _ _
end CurveBSD.BSD.H.Row.Mat
section
open Filter
namespace CurveBSD.BSD.H.Row
open Flat Filter Topology
open scoped ENNReal
def fire (d:ℝ) (a:WithBot ℝ):ℝ≥0∞ := wbExp (wbScale d⁻¹ a)
@[simp] theorem fire_bot (d):fire d ⊥=0:=rfl
lemma fire_coe (d x:ℝ):fire d (↑x)=ENNReal.ofReal (Real.exp (x/d)):=by
 rw [fire,wbScale_coe,div_eq_inv_mul, ← wbExp_coe]
 simp
@[simp] theorem fire_zero (d):fire d 0=1:=by simp [fire]
@[simp] theorem fire_add (d x y):fire d (x+y)=fire d x*fire d y:=by
 simp [fire,wbScale_add]
lemma fire_mono {d} (hd:0≤d):Monotone (fire d):=
 fun _ _ h => ENNReal.coe_le_coe.mpr <| wbExp.monotone <| wbScale_mono (by positivity) h
lemma fire_rpow {d e} (hd:0<d) (he:0<e) (x):
  (fire d x)^(d/e)=fire e x:=by
 induction x with
 | bot => rw [fire_bot,fire_bot,ENNReal.zero_rpow_of_pos (by positivity)]
 | coe x =>
   rw [fire_coe,fire_coe,ENNReal.ofReal_rpow_of_pos (Real.exp_pos _), ← Real.exp_mul]
   rw [← mul_div_assoc,div_mul_cancel₀ _ hd.ne']
lemma tendsto_ennrpow {I:Type*} {l:Filter I} {x:I → ℝ≥0∞} {y:I → ℝ}
  {a b} (hx:Tendsto x l (𝓝 a)) (hy:Tendsto y l (𝓝 b)) (hb:b≠0):
  Tendsto (fun i => x i^y i) l (𝓝 (a^b)):=by
 apply ENNReal.logHomeomorph.isEmbedding.tendsto_nhds_iff.mpr
 simp only [Function.comp_def,ENNReal.logHomeomorph_apply,ENNReal.log_rpow]
 apply EReal.Tendsto.mul (EReal.tendsto_coe.mpr hy)
  ((ENNReal.continuous_log.tendsto _).comp hx) <;> simp [hb]
lemma fire_lse {d} (hd:0<d) {I:Type*} [Fintype I] (f:I → WithBot ℝ):
  fire d (lse d f) = ∑ i,fire d (f i):=by
 change (wbExpScaled d hd _:ℝ≥0∞)=_
 rw [wbExpScaled_lse hd,finsum_eq_sum_of_fintype,ENNReal.ofNNReal_finsetSum]
 rfl
variable {J:Type} (u:Ultrafilter J)
def weight (u:Ultrafilter J) (d:ℝ) (s:J → ℝ) (x:J → WithBot ℝ):ℝ≥0∞ :=
 limUnder u (fun j => fire d (x j + ↑(-s j)))
lemma weight_lim (d s x):Tendsto (fun j => fire d (x j + ↑(-s j))) u
  (𝓝 (weight u d s x)):=
 (u.map _).le_nhds_lim
variable {u} {d e:ℝ} {s t:J → ℝ} {x y:J → WithBot ℝ}
lemma weight_rpow (hd:0<d) (he:0<e):
  weight u d s x^(d/e)=weight u e s x:=by
 apply tendsto_nhds_unique _ (weight_lim ..)
 simpa only [fire_rpow hd he] using
  (weight_lim u d s x).ennrpow_const (d/e)
lemma weight_lim' (hd:0<d) {w:J → ℝ} (hw:Tendsto w u (𝓝 d)) (s x):
  Tendsto (fun j => fire (w j) (x j + ↑(-s j))) u (𝓝 (weight u d s x)):=by
 have h:Tendsto (fun j => d/w j) u (𝓝 1):=by
  simpa [hd.ne'] using! (tendsto_const_nhds (x:=d)).div hw hd.ne'
 have k:=tendsto_ennrpow (weight_lim u d s x) h one_ne_zero
 rw [ENNReal.rpow_one] at k
 refine k.congr' ?_
 filter_upwards [hw.eventually (lt_mem_nhds hd)] with j hj
 exact fire_rpow hd hj _
lemma weight_mono' (hd:0≤d) (h : ∀ᶠ j in u,x j≤y j):
  weight u d s x≤weight u d s y:=
 le_of_tendsto_of_tendsto (weight_lim ..) (weight_lim ..)
  (h.mono fun _ hj => fire_mono hd (by gcongr))
lemma weight_mono (hd:0≤d) (h:x≤y):weight u d s x≤weight u d s y:=
 weight_mono' hd (Eventually.of_forall h)
lemma weight_add
  (hx:weight u d s x≠0∨weight u d t y ≠ ∞)
  (hy:weight u d t y≠0∨weight u d s x ≠ ∞):
  weight u d (s+t) (x+y)=weight u d s x*weight u d t y:=by
 refine tendsto_nhds_unique (weight_lim ..)
  ((ENNReal.Tendsto.mul (weight_lim ..) hx (weight_lim ..) hy).congr (fun j => ?_))
 rw [← fire_add,add_add_add_comm]
 simp only [Pi.add_apply,neg_add, ← WithBot.coe_add]
lemma weight_add_finite
  (hx:weight u d s x ≠ ∞) (hy:weight u d t y ≠ ∞):
  weight u d (s+t) (x+y)=weight u d s x*weight u d t y:=
 weight_add (.inr hy) (.inr hx)
lemma weight_add_pos
  (hx:weight u d s x≠0) (hx':weight u d s x ≠ ∞):
  weight u d (s+t) (x+y)=weight u d s x*weight u d t y:=
 weight_add (.inl hx) (.inr hx')
lemma weight_bot:weight u d s (fun _ => ⊥)=0:=by simp [← WithBot.coe_add,weight]; exact tendsto_const_nhds.limUnder_eq
lemma weight_const (a:WithBot ℝ):weight u d 0 (fun _ => a)=fire d a:=by
 simp [← WithBot.coe_add,weight]; exact tendsto_const_nhds.limUnder_eq
@[simp] theorem weight_zero:weight u d 0 0=1:=by simp [← WithBot.coe_add,weight]; exact tendsto_const_nhds.limUnder_eq
@[simp] theorem weight_self:weight u d s (fun j => ↑(s j))=1:=by simp [← WithBot.coe_add,weight]; exact tendsto_const_nhds.limUnder_eq
lemma fire_coe_ne_zero (d c:ℝ):fire d (↑c)≠0:=by simp [← WithBot.coe_add,fire_coe,Real.exp_pos]
lemma fire_ne_top (d c):fire d c ≠ ∞ := ENNReal.coe_ne_top
lemma weight_add_const (c:ℝ):
  weight u d s (fun j => ↑c+x j)=fire d (↑c)*weight u d s x:=by
 simpa only [weight_const,zero_add] using!
  weight_add_pos (u:=u) (d:=d) (s:=0) (x:=fun _ => ↑c) (t:=s) (y:=x)
   (by rw [weight_const]; exact fire_coe_ne_zero _ _)
   (by rw [weight_const]; exact fire_ne_top _ _)
lemma weight_add_real (r:J → ℝ):
  weight u d (r+s) (fun j => ↑(r j)+x j)=weight u d s x:=by
 simpa only [weight_self,one_mul] using!
  weight_add_pos (u:=u) (d:=d) (s:=r) (x:=fun j => ↑(r j)) (t:=s) (y:=x)
   (by rw [weight_self]; exact one_ne_zero)
   (by rw [weight_self]; exact ENNReal.one_ne_top)
lemma weight_add_zero {r:J → ℝ} (hr:Tendsto r u (𝓝 0)):
  weight u d s (fun j => x j + ↑(r j))=weight u d s x:=by
 have h:weight u d 0 (fun j => ↑(r j))=1:=by
  apply tendsto_nhds_unique (weight_lim ..)
  simp only [Pi.zero_apply,neg_zero,WithBot.coe_zero,add_zero,fire_coe]
  simpa [← WithBot.coe_add] using ENNReal.tendsto_ofReal ((hr.div_const d).rexp)
 simp_rw [add_comm (x _)]
 simpa [← WithBot.coe_add,h] using! weight_add_pos (u:=u) (d:=d) (s:=0) (x:=fun j => ↑(r j)) (t:=s) (y:=x)
  (by simp [← WithBot.coe_add,h]) (by simp [← WithBot.coe_add,h])
lemma weight_max (hd:0≤d):
  weight u d s (x⊔y)=max (weight u d s x) (weight u d s y):=by
 refine tendsto_nhds_unique (weight_lim ..) (((weight_lim ..).max
  (weight_lim ..)).congr (fun j => ?_))
 exact (((fire_mono hd).comp add_left_mono).map_sup _ _).symm
lemma weight_lse (hd:0<d) {w:J → ℝ} (hw:Tendsto w u (𝓝 d))
  {I:Type*} [Fintype I] (f:I → J → WithBot ℝ):
  weight u d s (fun j => lse (w j) (fun i => f i j)) =
   ∑ i,weight u d s (f i):=by
 apply tendsto_nhds_unique (weight_lim' hd hw ..)
 refine (tendsto_finsetSum _ fun i _ => weight_lim' hd hw s (f i)).congr' ?_
 filter_upwards [hw.eventually (lt_mem_nhds hd)] with j hj
 rw [← lse_add,fire_lse hj]
lemma weight_lse_bool (hd:0<d) {w:J → ℝ} (hw:Tendsto w u (𝓝 d)):
  weight u d s (fun j => lse (w j) (cond · (x j) (y j))) =
   weight u d s x+weight u d s y:=by
 have e : ∀ j,(cond · (x j) (y j))=fun b => cond b x y j:=by
  intro j; funext b; cases b <;> rfl
 simp_rw [e]
 rw [weight_lse hd hw,Fintype.sum_bool]
 rfl
def Cheap (u:Ultrafilter J) (x:J → WithBot ℝ):Prop:=
 weight u 1 0 x≤1
namespace Cheap
lemma mono' (h:Cheap u y) (g : ∀ᶠ j in u,x j≤y j):Cheap u x:=
 (weight_mono' zero_le_one g).trans h
lemma mono (h:Cheap u y) (g:x≤y):Cheap u x:=
 (weight_mono zero_le_one g).trans h
lemma zero:Cheap u 0:=le_of_eq weight_zero
lemma weight_le (h:Cheap u x) (hd:0<d):
  weight u d 0 x≤1:=by
 rw [← weight_rpow one_pos hd]
 exact (ENNReal.rpow_le_rpow h (by positivity)).trans (by simp [← WithBot.coe_add])
lemma add_left (h:Cheap u x) (hd:0<d):
  weight u d s (x+y)≤weight u d s y:=by
 rcases eq_or_ne (weight u d s y) ∞ with he|he
 · rw [he]
   exact le_top
 have h':=h.weight_le hd
 have e:=weight_add_finite (ne_top_of_le_ne_top ENNReal.one_ne_top h') he
 rw [zero_add] at e
 rw [e]
 exact mul_le_of_le_one_left' h'
lemma add_right (h:Cheap u y) (hd:0<d):
  weight u d s (x+y)≤weight u d s x:=by
 rw [add_comm x]
 exact h.add_left hd
lemma add (hx:Cheap u x) (hy:Cheap u y):Cheap u (x+y):=
 (hx.add_left one_pos).trans hy
lemma sup (hx:Cheap u x) (hy:Cheap u y):Cheap u (x⊔y):=by
 rw [Cheap,weight_max zero_le_one]
 exact max_le hx hy
lemma of_zero {r:J → ℝ} (hr:Tendsto r u (𝓝 0)):
  Cheap u (fun j => ↑(r j)):=by
 have:=weight_add_zero (d:=1) (s:=0) (x:=0) hr
 simpa [← WithBot.coe_add,Cheap] using this.le
end Cheap
end CurveBSD.BSD.H.Row
end
section
open Filter
namespace CurveBSD.BSD.H.Row.Exchange
open Real MeasureTheory Filter Set
open scoped Topology
private def rate (f:ℝ → ℝ) (x:ℝ):=derivWithin f (Ioi x) x
variable {f g:ℝ → ℝ}
private lemma lower (hf:ConvexOn ℝ univ f) (x y):
  (y-x)*rate f x≤f y-f x:=by
 have hx:x∈interior (univ:Set ℝ):=by simp
 rcases lt_trichotomy x y with h|rfl|h
 · have t:=hf.rightDeriv_le_slope_of_mem_interior hx (mem_univ y) h
   rw [slope_def_field,le_div_iff₀ (by linarith),mul_comm] at t
   exact t
 · simp
 · have t:=le_trans (hf.slope_le_leftDeriv_of_mem_interior (mem_univ y) hx h)
    (hf.leftDeriv_le_rightDeriv_of_mem_interior hx)
   rw [slope_def_field,div_le_iff₀ (by linarith)] at t
   unfold rate; linarith
private lemma speed (hf:ConvexOn ℝ univ f):Monotone (rate f):=
 fun _ _ h => hf.monotoneOn_rightDeriv (by simp) (by simp) h
private lemma along (hf:ConvexOn ℝ univ f) {x b} (h : ∀ y,x<y →
  (y-x)*b≤f y-f x):b≤rate f x:=by
 have hi:x∈interior (univ:Set ℝ):=by simp
 have s:=hf.hasDerivWithinAt_rightDeriv_of_mem_interior hi
 rw [hasDerivWithinAt_iff_tendsto_slope' (by simp)] at s
 refine ge_of_tendsto s ?_
 filter_upwards [self_mem_nhdsWithin] with y (hy:x<y)
 rw [slope_def_field,le_div_iff₀ (sub_pos.mpr hy),mul_comm]
 exact h y hy
private lemma Profile.deriveLimit (hf:Profile f) (a:ℝ)
  {l:Filter ℝ} [l.NeBot] {d}
  (h:Tendsto id l (𝓝 a))
  (hd:Tendsto (rate f) l (𝓝 d)) (y):
  (y-a)*d≤f y-f a:=
 le_of_tendsto_of_tendsto' ((h.const_sub y).mul hd)
  (((hf.continuous.tendsto _).comp h).const_sub _) (fun _ => lower hf.convex _ _)
private lemma Profile.right (hf:Profile f) (x):
  Tendsto (rate f) (𝓝[>] x) (𝓝 (rate f x)):=by
 have h:=(speed hf.convex).tendsto_rightLim x
 rwa [show Function.rightLim (rate f) x=rate f x from le_antisymm
  (along hf.convex fun y _ => hf.deriveLimit x
   (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id) h y)
  (ge_of_tendsto h (mem_of_superset self_mem_nhdsWithin (fun _ h =>
   speed hf.convex (le_of_lt h))))] at h
lemma Profile.law {f} (hf:Profile f)
  (he:Tendsto (fun c => f c-c) atTop (𝓝 0)):
  ∃ μ,Law f μ:=by
 let r x:=1-rate f x
 have anti:Antitone r:=fun _ _ h => sub_le_sub_left (speed hf.convex h) _
 have hi:Tendsto r atTop (𝓝 0):=by
  refine squeeze_zero (fun x => ?_) (fun x => ?_)
   (he.comp (tendsto_atTop_add_const_right _ (-1) tendsto_id))
  · unfold r; linarith [hf.excess (show x≤x+1 by linarith),lower hf.convex x (x+1)]
  · change 1-rate f x≤f (x + -1)-(x + -1)
    linarith [hf.bound x,lower hf.convex x (x + -1)]
 have neg x (hx:x<0):r x=1:=by
  have a:0≤rate f x:=along hf.convex fun y hy => by simpa using hf.mono hy.le
  have b:=lower hf.convex x 0
  rw [hf.clipped hx.le] at b
  unfold r; nlinarith
 have lo:Tendsto r atBot (𝓝 1):=
  tendsto_const_nhds.congr' ((eventually_lt_atBot 0).mono fun x h => (neg x h).symm)
 let u x:=Function.leftLim (rate f) x
 have hl x:Tendsto (rate f) (𝓝[<] x) (𝓝 (u x)):=(speed hf.convex).tendsto_leftLim x
 obtain ⟨μ,_,mass,cdf,-⟩:=P2.exists_law_of_tail anti hi lo
  (ge:=fun x => 1-u x) (fun x => (hl x).const_sub 1) (fun x => (hf.right x).const_sub 1)
 have:IsProbabilityMeasure μ:=⟨(ENNReal.toReal_eq_one_iff _).mp mass⟩
 have hn : ∀ᵐ w ∂μ,0≤w:=by
  have h:1-u 0=1:=tendsto_nhds_unique ((hl 0).const_sub 1)
   (tendsto_const_nhds.congr' (mem_of_superset self_mem_nhdsWithin (fun _ hx => (neg _ hx).symm)))
  rw [ae_iff]; change μ (Ici 0)ᶜ=_
  rw [← measureReal_eq_zero_iff,measureReal_compl measurableSet_Ici,cdf,h,mass,sub_self]
 have k:=P2.integral_call_eq (μ:=μ) measurable_id'
  (fun x y => by
   change (y-x) * -μ.real (Ici x)≤_
   rw [cdf]
   linarith [hf.deriveLimit x (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id) (hl x) y]) he
 refine ⟨μ,this,hn,(k 0).1.congr ?_,fun c => ?_⟩
 · filter_upwards [hn] with w h; simp [max_eq_left h]
 · simp_rw [show ∀ w,max w c=max (w-c) 0+c from fun w => by grind]
   rw [integral_add (k c).1 (integrable_const c),(k c).2]; simp
private lemma clean (hf:Profile f) {x} (hx:ContinuousAt (rate f) x):
  HasDerivAt f (rate f x) x:=by
 rw [hasDerivAt_iff_tendsto_slope]
 let b:=rate f x
 have t:Tendsto (rate f) (𝓝[≠] x) (𝓝 b):=hx.continuousWithinAt
 have d (y) (hne:y≠x):
   min (rate f y) b≤slope f x y∧slope f x y≤max (rate f y) b:=by
  rw [slope_def_field]
  dsimp [b]
  have p:=lower hf.convex x y
  have q:=lower hf.convex y x
  rcases lt_or_gt_of_ne hne with h|h
  · constructor
    · exact (min_le_left ..).trans ((le_div_iff_of_neg (sub_neg.mpr h)).mpr (by linarith))
    · exact le_trans ((div_le_iff_of_neg (sub_neg.mpr h)).mpr (by linarith)) (le_max_right ..)
  · constructor
    · exact (min_le_right ..).trans ((le_div_iff₀ (sub_pos.mpr h)).mpr (by linarith))
    · exact le_trans ((div_le_iff₀ (sub_pos.mpr h)).mpr (by linarith)) (le_max_left ..)
 apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (g:=fun y => min (rate f y) b)
  (h:=fun y => max (rate f y) b)
 · simpa using t.min (tendsto_const_nhds (x:=b))
 · simpa using t.max (tendsto_const_nhds (x:=b))
 · exact mem_of_superset self_mem_nhdsWithin fun y h => (d y h).1
 · exact mem_of_superset self_mem_nhdsWithin fun y h => (d y h).2
variable {c:ℝ} {μ ν:Measure ℝ} {H:ℝ → ℝ → ℝ}
private lemma smooth (hf:Profile f) (hg:Profile g) (hc:0<c) (y:ℝ):
  ∃ᶠ x in 𝓝[<] y,HasDerivAt f (rate f (c/x)) (c/x)∧HasDerivAt g (rate g x) x:=by
 intro he
 obtain ⟨l,h,sub⟩:=mem_nhdsLT_iff_exists_Ioo_subset.mp he
 have inj:Function.Injective (fun x => c/x):=by
  simp only [div_eq_mul_inv]
  exact fun x y eq => inv_injective (mul_left_cancel₀ hc.ne' eq)
 apply not_le.mpr (show l<y from h)
 apply Cardinal.Real.Ioo_countable_iff.mp
 refine (((speed hf.convex).countable_not_continuousAt.preimage inj).union
  (speed hg.convex).countable_not_continuousAt).mono ?_
 intro x hx
 by_contra he'
 simp only [mem_union,mem_preimage,Set.mem_ofPred,not_or,not_not] at he'
 exact sub hx ⟨clean hf he'.1,clean hg he'.2⟩
private def light (v:ℝ):=(Iic v).indicator fun _ => (1:ℝ)
private def heavy (v:ℝ):=(Ioi v).indicator fun w => w
private lemma parts (v w:ℝ):
  max w v=heavy v w+v*light v w:=by
 by_cases h:w≤v
 · simp [heavy,light,indicator,not_lt.mpr h,h]
 · simp [heavy,light,indicator,not_le.mp h,h,max_eq_left (not_le.mp h).le]
private lemma integrate (hμ:Law f μ) {v a} (h:HasDerivAt f a v):
  (∫ w,light v w ∂μ)=a∧(∫ w,heavy v w ∂μ)=f v-v*a:=by
 have:=hμ.prob
 let p := ∫ w,light v w ∂μ
 let q := ∫ w,heavy v w ∂μ
 have ip:Integrable (light v) μ:=(integrable_const 1).indicator measurableSet_Iic
 have iq:Integrable (heavy v) μ:=hμ.mean.indicator measurableSet_Ioi
 have lin (x:ℝ):q+x*p = ∫ w,heavy v w+x*light v w ∂μ:=by
  symm
  rw [integral_add iq (ip.const_mul x),integral_const_mul]
 have hv:f v=q+v*p:=by simp_rw [hμ.price,parts,lin]
 have lo:IsLocalMin (fun x => f x-x*p) v:=by
  apply Eventually.of_forall
  intro x
  change f v-v*p≤_
  rw [hv,add_sub_cancel_right]
  rw [le_sub_iff_add_le,lin,hμ.price]
  refine integral_mono (iq.add (ip.const_mul x)) (hμ.mean.sup (integrable_const x)) ?_
  intro w; dsimp only
  by_cases h:w≤v
  · simp [heavy,light,indicator,h,not_lt.mpr h]
  · simp [heavy,light,indicator,h,not_le.mp h]
 have e:=lo.hasDerivAt_eq_zero (h.sub ((hasDerivAt_id' v).mul_const p))
 change p=a∧q=_
 have:p=a:=by linarith
 subst a; exact ⟨rfl,by linarith⟩
private def pay (c u v:ℝ) (z:ℝ×ℝ):ℝ:=
 max (u*z.1) (max (v*z.2) (max (z.1*z.2) c))
private def model (μ ν:Measure ℝ) (c u v:ℝ):=
 open scoped Classical in
 let F:=fun x ↦ ν.map (Prod.mk x)
 ∫ z,pay c u v z ∂(Measure.join
  (if h:AEMeasurable F μ then Measure.mapₗ (h.mk F) μ else 0))
private lemma model_eq (hν:Law g ν) (c u v:ℝ):
  model μ ν c u v = ∫ z,pay c u v z ∂μ.prod ν:=by
 have:=hν.prob
 have h:AEMeasurable (fun x ↦ ν.map (Prod.mk x)) μ:=
  Measurable.map_prodMk_left.aemeasurable
 simp only [model,dite_eq_left h,
  Measure.mapₗ_mk_apply_of_aemeasurable h,Measure.prod_eq_of_sfinite,Measure.bind]
private lemma ae_pos (hμ:Law f μ) (hν:Law g ν):
  ∀ᵐ z ∂μ.prod ν,0≤z.1∧0≤z.2:=by
 have:=hν.prob
 exact (Measure.quasiMeasurePreserving_fst.ae hμ.nonneg).and
  (Measure.quasiMeasurePreserving_snd.ae hν.nonneg)
private lemma price (hμ:Law f μ) (hν:Law g ν) (c u v:ℝ):
  Integrable (pay c u v) (μ.prod ν):=by
 have:=hμ.prob; have:=hν.prob
 exact ((hμ.mean.comp_fst ν).const_mul u).sup (((hν.mean.comp_snd μ).const_mul v).sup
  ((hμ.mean.mul_prod hν.mean).sup (integrable_const c)))
private lemma tidy (hμ:Law f μ) (hν:Law g ν) (c v:ℝ):
  Continuous (model μ ν c · v):=by
 refine continuousOn_univ.mp (ConvexOn.continuousOn isOpen_univ ?_)
 refine ⟨convex_univ,fun x _ y _ a b ha hb h => ?_⟩
 simp only [smul_eq_mul,model_eq hν]
 have ix:=(price hμ hν c x v).const_mul a
 have iy:=(price hμ hν c y v).const_mul b
 rw [← integral_const_mul,← integral_const_mul,← integral_add ix iy]
 refine integral_mono (price hμ hν _ _ _) (ix.add iy) fun z => ?_
 unfold pay; dsimp only
 refine max_le ?_ ?_
 · rw [add_mul,mul_assoc,mul_assoc]
   gcongr <;> exact le_max_left ..
 · generalize max (v*z.2) _=t
   exact le_trans (show t≤a*t+b*t by rw [← add_mul,h,one_mul]) (by
    gcongr <;> exact le_max_right ..)
private lemma tangent_BX909129dd9cfc {x u v t} (ht:v≤t) (q:0<u)
  (e:u*t=c) (z:ℝ×ℝ) (h1:0≤z.1) (h2:0≤z.2):
  (x-u)*(heavy t z.1*light u z.2)≤pay c x v z-pay c u v z:=by
 unfold pay heavy light
 let b:=max (v*z.2) (max (z.1*z.2) c)
 by_cases hw:z.1∈Ioi t
 · rw [indicator_of_mem hw]; change t<z.1 at hw
   by_cases hk:z.2∈Iic u
   · rw [indicator_of_mem hk,mul_one]
     change z.2≤u at hk
     have h:b≤u*z.1:=by
      rw [mul_comm u]
      exact max_le (mul_le_mul (ht.trans hw.le) hk h2 h1) (max_le
       (mul_le_mul_of_nonneg_left hk h1) (by nlinarith))
     change _ ≤ max _ b - max _ b
     rw [max_eq_left h,sub_mul]; exact sub_le_sub (le_max_left ..) le_rfl
   · rw [indicator_of_notMem hk,mul_zero,mul_zero]
     have h:u*z.1≤b:=by
      rw [mul_comm]
      exact le_max_of_le_right (le_max_of_le_left (mul_le_mul_of_nonneg_left
       (le_of_not_ge hk) h1))
     exact sub_nonneg.mpr ((max_eq_right h).le.trans (le_max_right ..))
 · rw [indicator_of_notMem hw,zero_mul,mul_zero]
   have h:u*z.1≤b:=
    le_max_of_le_right (le_max_of_le_right ((mul_le_mul_of_nonneg_left
     (le_of_not_gt hw) q.le).trans_eq e))
   exact sub_nonneg.mpr ((max_eq_right h).le.trans (le_max_right ..))
private lemma smooth_step (hs:Slice f g c H) (hμ:Law f μ) (hν:Law g ν)
  {x u v t a b} (xu:x<u) (vt:v≤t) (p:0<t) (q:0<u) (e:u*t=c)
  (ha:HasDerivAt f a t) (hb:HasDerivAt g b u):
  model μ ν c u v-model μ ν c x v≤(u-x)*rate (H · v) u:=by
 let d:=(f t-t*a)*b
 have dtop:rate (H · t) u=d:=
  (hs.partials q p e ha hb).1.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ioi u)
 have lo:d≤rate (H · v) u:=by
  refine along (hs.convex_u v) fun y hy => ?_
  rw [← dtop]
  refine le_trans (lower (hs.convex_u t) u y) ?_
  linarith [hs.submod hy.le vt]
 refine le_trans ?_ (mul_le_mul_of_nonneg_left lo (by linarith))
 rw [← neg_le_neg_iff,← neg_mul,neg_sub,neg_sub]
 have:=hμ.prob; have:=hν.prob
 have i:Integrable (light u) ν:=(integrable_const 1).indicator measurableSet_Iic
 have j:Integrable (heavy t) μ:=hμ.mean.indicator measurableSet_Ioi
 simp only [d,model_eq hν]
 rw [← (integrate hμ ha).2, ← (integrate hν hb).1,
  ← integral_prod_mul, ← integral_const_mul,
  ← integral_sub (price hμ hν ..) (price hμ hν ..)]
 exact integral_mono_ae ((j.mul_prod i).const_mul _) ((price hμ hν ..).sub (price hμ hν ..))
  ((ae_pos hμ hν).mono fun z h => tangent_BX909129dd9cfc vt q e z h.1 h.2)
private lemma path (hs:Slice f g c H) (hc:0<c)
  (hf:Profile f) (hg:Profile g) (hμ:Law f μ) (hν:Law g ν)
  {w v} (hw:0≤w) (hv:0≤v) (h:w*v≤c):
  model μ ν c w v-model μ ν c 0 v≤H w v-H 0 v:=by
 refine P2.incr_le_incr (model μ ν c · v) (H · v) (rate (H · v)) hw ?_
 intro x y hx xy hy
 have hy':Tendsto id (𝓝[<] y) (𝓝 y):=tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
 have s:model μ ν c y v-model μ ν c x v≤(y-x)*rate (H · v) y:=by
  refine le_of_tendsto_of_tendsto_of_frequently (((tidy hμ hν c v).tendsto y).comp hy'
   |>.sub_const _) ((hy'.sub_const x).mul_const _) ?_
  refine ((smooth hf hg hc y).and_eventually (Ioo_mem_nhdsLT xy)).mono ?_
  rintro u ⟨⟨p,q⟩,xu,uy⟩
  have pos:0<u:=hx.trans_lt xu
  refine (smooth_step hs hμ hν xu ((le_div_iff₀ pos).mpr ?_)
   (div_pos hc pos) pos (by field_simp) p q).trans (mul_le_mul_of_nonneg_left
    (speed (hs.convex_u v) uy.le) (by linarith))
  nlinarith
 linarith [lower (hs.convex_u v) x y]
lemma Slice.compare {f g c H μ ν} (hs:Slice f g c H)
  (hc:0<c) (hf:Profile f) (hg:Profile g) (hμ:Law f μ) (hν:Law g ν):
  H 0 0 ≤ ∫ z,max (z.1*z.2) c ∂(μ.prod ν):=by
 have:=hμ.prob; have:=hν.prob
 have ht:Slice g f c (fun v u => H u v):=
  ⟨hs.convex_v,hs.convex_u,
   fun p q => (hs.submod q p).trans_eq (add_comm ..),
   fun p q e => (hs.factor q p ((mul_comm ..).trans e)).trans (mul_comm ..),
   fun p q e a b => (hs.partials q p ((mul_comm ..).trans e) b a).symm⟩
 have swap (v u):model ν μ c v u=model μ ν c u v:=by
  rw [model_eq hμ,model_eq hν, ← integral_prod_swap]
  congr 1
  funext z; simp only [pay,Prod.fst_swap,Prod.snd_swap]
  ac_rfl
 have last:model μ ν c 1 c=H 1 c:=by
  rw [model_eq hν,hs.factor one_pos hc (one_mul _),hμ.price,hν.price, ← integral_prod_mul]
  refine integral_congr_ae ?_
  filter_upwards [ae_pos hμ hν] with z h
  unfold pay
  rw [max_mul_of_nonneg _ _ (le_max_of_le_left h.2),
   mul_max_of_nonneg _ _ h.1,mul_max_of_nonneg _ _ hc.le]
  simp only [one_mul,mul_one]
  ac_rfl
 have first:=path hs hc hf hg hμ hν zero_le_one le_rfl (by simpa using hc.le)
 have then':=path ht hc hg hf hν hμ hc.le zero_le_one (by simp)
 rw [swap,swap,last] at then'
 refine le_trans (show _ ≤ model μ ν c 0 0 by linarith) (le_of_eq ?_)
 rw [model_eq hν]
 congr 1; funext z
 unfold pay
 rw [zero_mul,zero_mul]
 have p : 0 ≤ max (z.1*z.2) c := le_max_of_le_right hc.le
 rw [max_eq_right p,max_eq_right p]
end CurveBSD.BSD.H.Row.Exchange
end
section
open Filter
namespace CurveBSD.BSD.H.Row.Exchange
open Real MeasureTheory Filter Set
open scoped Topology
def ticket (p x:ℝ):=p*(p-1)*exp (-p*x)
def premium (f:ℝ → ℝ) (x:ℝ):=exp x*f (exp (-x))-1
def payout (p:ℝ) (f:ℝ → ℝ) (x:ℝ):=ticket p x*premium f x
variable {p:ℝ} {f g:ℝ → ℝ}
lemma ticket_pos (hp:1<p) (x):0<ticket p x:=
 mul_pos (mul_pos (by linarith) (sub_pos.mpr hp)) (exp_pos _)
lemma premium_eq (f:ℝ → ℝ) (x:ℝ):
  premium f x=exp x*(f (exp (-x))-exp (-x)):=by
 rw [premium,mul_sub, ← exp_add,add_neg_cancel,exp_zero]
namespace Profile
lemma continuous_payout (hf:Profile f) (p:ℝ):
  Continuous (payout p f):=by
 have:=hf.continuous
 unfold payout ticket premium
 fun_prop
lemma premium_nonneg (hf:Profile f) (x):0≤premium f x:=by
 rw [premium_eq]
 exact mul_nonneg (exp_pos _).le (sub_nonneg.mpr (hf.bound _))
lemma payout_nonneg (hf:Profile f) (hp:1<p) (x):
  0≤payout p f x:=
 mul_nonneg (ticket_pos hp _).le (hf.premium_nonneg x)
lemma integrate (hf:Profile f) (hp:1<p)
  {z:ℝ → ℝ} (hz:Integrable z) (hle:payout p f≤z):
  Integrable (payout p f):=
 hz.mono' (hf.continuous_payout p).aestronglyMeasurable (.of_forall fun x => by
  rw [norm_of_nonneg (hf.payout_nonneg hp x)]; exact hle x)
lemma expires (hf:Profile f) (hp:1<p) (hi:Integrable (payout p f)):
  Tendsto (fun c => f c-c) atTop (𝓝 0):=by
 refine tendsto_order.mpr
  ⟨fun _ h => .of_forall fun c => h.trans_le (sub_nonneg.mpr (hf.bound _)), ?_⟩
 intro a ha
 suffices ∃ c,f c-c<a by
  obtain ⟨c,hc⟩:=this
  exact (eventually_ge_atTop c).mono fun _ h => (hf.excess h).trans_lt hc
 by_contra! h
 have k:=mul_pos (lt_trans zero_lt_one hp) (sub_pos.mpr hp)
 have:IntegrableOn (fun _:ℝ => p*(p-1)*a) (Iic 0):=by
  refine hi.restrict.mono' aestronglyMeasurable_const ?_
  filter_upwards [ae_restrict_mem measurableSet_Iic] with x (hx:x≤0)
  rw [norm_of_nonneg (mul_pos k ha).le,payout,premium_eq,ticket, ← mul_assoc _ (exp x),
   mul_assoc _ (exp (-p*x)) (exp x), ← exp_add]
  exact mul_le_mul (le_mul_of_one_le_right k.le (one_le_exp_iff.mpr (by nlinarith)))
   (h _) ha.le (by positivity)
 rw [integrableOn_const_iff,volume_Iic,enorm_eq_zero] at this
 exact (mul_pos k ha).ne' (this.resolve_right (lt_irrefl _))
end Profile
def moment (p:ℝ) (f:ℝ → ℝ) := ∫ x,payout p f x
lemma payout_mono (hp:1<p) (hle : ∀ c,0<c → f c≤g c):
  payout p f≤payout p g:=
 fun _ => mul_le_mul_of_nonneg_left
  (sub_le_sub_right (mul_le_mul_of_nonneg_left (hle _ (exp_pos _)) (exp_pos _).le) 1)
  (ticket_pos hp _).le
lemma Profile.mono_moment (hf:Profile f) (hp:1<p)
  (hg:Integrable (payout p g)) (hle : ∀ c,0<c → f c≤g c):
  Integrable (payout p f) ∧ moment p f ≤ moment p g :=
 have h:=payout_mono hp hle
 have i:=hf.integrate hp hg h
 ⟨i,integral_mono i hg h⟩
private lemma premium_flat (x w:ℝ):premium (max w) x=max (exp x*w) 1-1:=by
 rw [premium,mul_max_of_nonneg _ _ (exp_pos _).le, ← exp_add,add_neg_cancel,exp_zero]
lemma moment_flat (hp:1<p) {w:ℝ} (hw:0≤w):
  Integrable (payout p (max w))∧moment p (max w)=w^p:=by
 rcases hw.eq_or_lt with rfl|hw
 · have e:payout p (max 0)=0:=by ext; simp [payout,premium_flat]
   simp [moment,e,zero_rpow (by linarith)]
 have e:moment p (max w)=w^p:=by
  rw [moment, ← integral_add_right_eq_self _ (-log w),
   ← setIntegral_eq_integral_of_forall_compl_eq_zero (s:=Ioi (0:ℝ))]
  · calc
     _ = ∫ x in Ioi (0:ℝ),
       (w^p*(p*(p-1)))*(exp ((1-p)*x)-exp (-p*x)):=
      setIntegral_congr_fun measurableSet_Ioi fun x (hx:0<x) => by
       rw [payout,premium_flat,ticket,exp_add x,exp_neg,exp_log hw,
        inv_mul_cancel_right₀ hw.ne',max_eq_left (one_le_exp hx.le),
        show -p*(x + -log w) = -p*x+log w*p by ring,exp_add,
        ← rpow_def_of_pos hw,show (1-p)*x=x + -p*x by ring,exp_add]
       ring
     _=_:=by
      have h1:1-p<0:=by linarith
      have h2 : -p<0:=by linarith
      rw [integral_const_mul,
       integral_sub (integrableOn_exp_mul_Ioi h1 _) (integrableOn_exp_mul_Ioi h2 _),
       integral_exp_mul_Ioi h1,integral_exp_mul_Ioi h2]
      simp; field_simp [h1.ne,(lt_trans zero_lt_one hp).ne']; ring
  · intro x hx
    rw [payout,premium_flat,exp_add,exp_neg,exp_log hw,
     inv_mul_cancel_right₀ hw.ne',max_eq_right (exp_le_one_iff.mpr (le_of_not_gt hx))]
    simp
 refine ⟨?_,e⟩
 by_contra h
 rw [moment,integral_undef h] at e
 exact (rpow_pos_of_pos hw p).ne e
lemma Profile.lower (hf:Profile f) (hp:1<p) (hi:Integrable (payout p f)):
  (f 0) ^ p ≤ moment p f := by
 obtain ⟨h,k⟩:=moment_flat hp (hf.bound 0)
 rw [← k]
 exact integral_mono h hi (payout_mono hp fun c hc => max_le (hf.mono hc.le) (hf.bound c))
lemma transfer {Ω:Type*} [MeasurableSpace Ω] {μ:Measure Ω} [IsProbabilityMeasure μ]
  {w:Ω → ℝ} (hw:Measurable w) (hn : ∀ᵐ a ∂μ,0≤w a) (hi:Integrable w μ)
  (hf : ∀ c,f c = ∫ a,max (w a) c ∂μ) (hp:1<p):
  (Integrable (payout p f) ↔ Integrable (fun a => w a^p) μ) ∧
  (Integrable (payout p f) → moment p f = ∫ a,w a^p ∂μ):=by
 let F x a:=payout p (max (w a)) x
 have hm:AEStronglyMeasurable (Function.uncurry F) (volume.prod μ):=by
  unfold Function.uncurry F payout premium ticket; fun_prop
 have he x:payout p f x = ∫ a,F x a ∂μ:=by
  unfold F payout premium
  rw [integral_const_mul,integral_sub,integral_const_mul,hf,
   integral_const,probReal_univ,one_smul]
  · exact (hi.sup (integrable_const _)).const_mul _
  · exact integrable_const _
 have he':(fun a => ∫ x,F x a) =ᵐ[μ] fun a => w a^p:=
  hn.mono fun _ h => (moment_flat hp h).2
 have hn' x a : ‖F x a‖ = F x a:=by
  unfold F payout; rw [premium_flat]
  exact norm_of_nonneg (mul_nonneg (ticket_pos hp _).le (sub_nonneg.mpr (le_max_right ..)))
 have hl:Integrable (Function.uncurry F) (volume.prod μ) ↔ Integrable (payout p f):=by
  rw [integrable_prod_iff hm]
  simp only [Function.uncurry,hn', ← he]
  exact and_iff_right (.of_forall fun _ =>
   (((hi.sup (integrable_const _)).const_mul _).sub (integrable_const _)).const_mul _)
 have hr:Integrable (Function.uncurry F) (volume.prod μ) ↔
   Integrable (fun a => w a^p) μ:=by
  rw [integrable_prod_iff' hm]
  simp only [Function.uncurry,hn']
  exact (and_iff_right (hn.mono fun _ h => (moment_flat hp h).1)).trans
   (integrable_congr he')
 refine ⟨hl.symm.trans hr,fun h => ?_⟩
 rw [moment,funext he,integral_integral_swap (hl.mpr h),integral_congr_ae he']
lemma Law.moment_eq {μ} (h:Law f μ) (hp:1<p) (hi:Integrable (payout p f)):
  Integrable (fun w => w^p) μ∧moment p f = ∫ w,w^p ∂μ:=by
 have:=h.prob
 obtain ⟨a,b⟩:=transfer measurable_id h.nonneg h.mean h.price hp
 exact ⟨a.mp hi,b hi⟩
lemma Profile.sell (hf:Profile f) (hp:1<p) (hi:Integrable (payout p f)):
  ∃ μ,Law f μ:=
 hf.law (hf.expires hp hi)
lemma Profile.submul {h:ℝ → ℝ} (hf:Profile f) (hg:Profile g) (hh:Profile h)
  (hp:1<p) (hi:Integrable (payout p f)) (hj:Integrable (payout p g))
  (slice : ∀ c:ℝ,0<c → ∃ H,Slice f g c H∧h c=H 0 0):
  Integrable (payout p h) ∧ moment p h ≤ moment p f * moment p g := by
 obtain ⟨μ,hμ⟩:=hf.sell hp hi
 obtain ⟨ν,hν⟩:=hg.sell hp hj
 have:=hμ.prob
 have:=hν.prob
 obtain ⟨im,em⟩:=hμ.moment_eq hp hi
 obtain ⟨inu,en⟩:=hν.moment_eq hp hj
 let model c := ∫ z,max (z.1*z.2) c ∂μ.prod ν
 have hm : ∀ᵐ z ∂μ.prod ν,0≤z.1∧0≤z.2:=
  (Measure.quasiMeasurePreserving_fst.ae hμ.nonneg).and
   (Measure.quasiMeasurePreserving_snd.ae hν.nonneg)
 obtain ⟨ih,eh⟩:=transfer (f:=model) (w:=fun z:ℝ×ℝ => z.1*z.2)
  (measurable_fst.mul measurable_snd)
  (hm.mono fun _ k => mul_nonneg k.1 k.2) (hμ.mean.mul_prod hν.mean) (fun _ => rfl) hp
 have mh:(fun z => (z.1*z.2)^p) =ᵐ[μ.prod ν] fun z => z.1^p*z.2^p:=
  hm.mono fun _ k => mul_rpow k.1 k.2
 have k:=ih.mpr ((im.mul_prod inu).congr mh.symm)
 have eq:=eh k
 rw [integral_congr_ae mh,integral_prod_mul (· ^ p) (· ^ p), ← em, ← en] at eq
 rw [← eq]
 refine hh.mono_moment hp k fun c hc => ?_
 obtain ⟨H,hs,e⟩:=slice c hc
 rw [e]
 exact hs.compare hc hf hg hμ hν
end CurveBSD.BSD.H.Row.Exchange
end
section
open Filter
namespace CurveBSD.BSD.H.Row.Exchange
open Real MeasureTheory Filter Set
open scoped Topology
def Funded (f:ℝ → ℝ):Prop := ∀ {p:ℝ},1<p → Integrable (payout p f)
variable {p q:ℝ} {f g:ℝ → ℝ}
lemma moment_shift (hi:Integrable (payout p f)) (t)
  (he : ∀ x,premium g x=premium f (x+t)):
  Integrable (payout p g)∧moment p g=exp (p*t)*moment p f:=by
 have eq:payout p g=fun x => exp (p*t)*payout p f (x+t):=by
  funext x
  rw [payout,payout,he, ← mul_assoc,ticket,ticket,mul_left_comm (exp _), ← exp_add]
  ring_nf
 rw [moment,moment,eq,integral_const_mul,integral_add_right_eq_self]
 exact ⟨(hi.comp_add_right t).const_mul _,rfl⟩
lemma Profile.funded (hf:Profile f)
  (h : ∀ q:ℝ,1<q → ∃ k, ∀ x,premium f x≤k*exp (q*x)):
  Funded f:=by
 intro p hp
 have part (q:ℝ) (hq:1<q) (s:Set ℝ)
   (hi:IntegrableOn (fun x => exp ((q-p)*x)) s):IntegrableOn (payout p f) s:=by
  obtain ⟨k,hk⟩:=h q hq
  refine (hi.integrable.const_mul (p*(p-1)*k)).mono'
   (hf.continuous_payout p).aestronglyMeasurable (.of_forall fun x => ?_)
  rw [norm_of_nonneg (hf.payout_nonneg hp _)]
  exact (mul_le_mul_of_nonneg_left (hk x) (ticket_pos hp _).le).trans_eq (by
   rw [ticket,sub_mul,exp_sub,neg_mul,exp_neg]; ring)
 rw [← integrableOn_univ, ← Iic_union_Ioi (a:= (0:ℝ))]
 exact (part (p+1) (by linarith) _ (integrableOn_exp_mul_Iic (by linarith) _)).union
  (part ((1+p)/2) (by linarith) _ (integrableOn_exp_mul_Ioi (by linarith) _))
private lemma tail_scale (hf:Profile f) (hp:1<p) (hq:(1+p)/2≤q)
  (x y:ℝ) (h:(q-p)*x≤y):
  payout p f x≤(exp y*4)*payout q f x:=by
 have hq1:1<q:=by linarith
 rw [payout,payout, ← mul_assoc]
 refine mul_le_mul_of_nonneg_right ?_ (hf.premium_nonneg _)
 calc
  _≤(2*q)*(2*(q-1))*exp (y + -q*x):=by
   unfold ticket
   gcongr <;> linarith
  _=_:=by rw [ticket,exp_add]; ring
lemma linear_envelope (hp:1<p) {d:ℝ} (hd:0<d)
  (rates:ℝ → ℝ) (hr : ∀ q,1<q → 0≤rates q):
  ∃ C:ℝ,0≤C ∧ ∀ (n:ℕ) (f:ℝ → ℝ),Profile f → Funded f →
   (∀ q,1<q → moment q f≤rates q^n) →
   (∀ x,premium f x≤d^n*exp (p*x)/p) →
   moment p f≤(C*n+8)*d^n:=by
 let δ:=(p-1)/2
 have hdlt:0<δ:=by unfold δ; linarith
 have hlo:(1+p)/2≤p-δ:=by unfold δ; linarith
 have hhi:(1+p)/2≤p+δ:=by linarith
 have hm:1<p-δ:=by linarith
 have hp':1<p+δ:=by linarith
 have pick q : ∀ᶠ L in atTop,exp (-δ*L)*rates q≤d:=by
  have:=((tendsto_exp_atBot.comp
   (tendsto_id.const_mul_atTop_of_neg (neg_neg_of_pos hdlt))).mul_const (rates q))
  rw [zero_mul] at this
  exact this.eventually (ge_mem_nhds hd)
 obtain ⟨L,hL,hl,hg⟩:=((eventually_ge_atTop (0:ℝ)).and ((pick (p-δ)).and (pick (p+δ)))).exists
 have hp0:0<p-1:=by linarith
 refine ⟨2*L*(p-1),by positivity, ?_⟩
 intro n f hf hfin hrates hmoves
 let a:=exp (-δ*L*(n:ℝ))*4
 let main:=(Icc (-(L*n)) (L*n)).indicator (fun _ => (p-1)*d^n)
 have i:Integrable main:=(integrable_indicator_iff measurableSet_Icc).mpr
  (integrableOn_const isCompact_Icc.measure_ne_top)
 have ha:0≤a:=by unfold a; positivity
 have charge x:
   payout p f x ≤ main x + a * payout (p-δ) f x + a * payout (p+δ) f x := by
  have h₀:=mul_nonneg ha (hf.payout_nonneg hm x)
  have h₁:=mul_nonneg ha (hf.payout_nonneg hp' x)
  unfold main
  by_cases h:x∈Icc (-(L*(n:ℝ))) (L*n)
  · rw [indicator_of_mem h]
    refine le_add_of_le_of_nonneg (le_add_of_le_of_nonneg ?_ h₀) h₁
    exact (mul_le_mul_of_nonneg_left (hmoves x) (ticket_pos hp x).le).trans_eq (by
     rw [ticket,neg_mul,exp_neg]; field_simp)
  rw [indicator_of_notMem h,zero_add]
  rcases lt_or_ge (L*n) x with k|k
  · exact le_add_of_le_of_nonneg (tail_scale hf hp hlo _ _ (by
     linarith [mul_le_mul_of_nonneg_left k.le hdlt.le])) h₁
  · have z:x < -(L*n):=lt_of_not_ge fun hx => h ⟨hx,k⟩
    exact le_add_of_nonneg_of_le h₀ (tail_scale hf hp hhi _ _ (by
     linarith [mul_le_mul_of_nonneg_left z.le hdlt.le]))
 have fee q (hq:1<q) (k:exp (-δ*L)*rates q≤d):
   a*moment q f≤d^n*4:=by
  apply (mul_le_mul_of_nonneg_left (hrates q hq) ha).trans
  unfold a
  rw [mul_comm _ (n:ℝ),exp_nat_mul,mul_right_comm, ← mul_pow]
  exact mul_le_mul_of_nonneg_right
   (pow_le_pow_left₀ (mul_nonneg (exp_pos _).le (hr q hq)) k _) (by norm_num)
 have il:=(hfin hm).const_mul a
 have ih:=(hfin hp').const_mul a
 have estimate:moment p f ≤ ∫ x,main x+a*payout (p-δ) f x+a*payout (p+δ) f x:=
  integral_mono (hfin hp) ((i.add il).add ih) charge
 have k:Integrable (fun x => main x+a*payout (p-δ) f x):=i.add il
 rw [integral_add k ih,integral_add i il,integral_const_mul,integral_const_mul] at estimate
 apply (estimate.trans (add_le_add (add_le_add_right (fee _ hm hl) _) (fee _ hp' hg))).trans_eq
 unfold main
 rw [integral_indicator_const _ measurableSet_Icc,volume_real_Icc,
  max_eq_left (by rw [sub_neg_eq_add]; positivity),smul_eq_mul]
 ring
lemma amplify {u d e C:ℝ} (hd:0<d) (he:0≤e) (hC:0≤C)
  (m:ℕ → ℕ → ℝ)
  (low : ∀ k, u^k ≤ m k 0)
  (seed : ∀ j:ℕ,m 0 j≤(C*j+8)*d^j)
  (step : ∀ k j, m (k+1) j ≤ m k (j+1) + e * m k j) :
  u≤d+e:=by
 have h : ∀ k j:ℕ,m k j≤(C*(k+j)+8)*d^j*(d+e)^k:=by
  intro k
  induction k with
  | zero => simpa using seed
  | succ k ih =>
    intro j
    have hk:m k j≤(C*(k+(j+1))+8)*d^j*(d+e)^k:=by
     apply (ih j).trans
     gcongr; linarith
    apply ((step k j).trans (add_le_add (ih (j+1)) (mul_le_mul_of_nonneg_left hk he))).trans_eq
    push_cast
    rw [pow_succ,pow_succ]
    ring
 by_contra! hu
 let r:=u/(d+e)
 have hr:1<r:=(one_lt_div (by positivity)).mpr hu
 have t:=((tendsto_pow_const_div_const_pow_of_one_lt 1 hr).const_mul C).add
  ((tendsto_pow_const_div_const_pow_of_one_lt 0 hr).const_mul 8)
 simp only [pow_one,pow_zero, ← mul_div_assoc,mul_one, ← add_div,
  mul_zero,add_zero] at t
 obtain ⟨k,hk⟩:=(t.eventually (gt_mem_nhds zero_lt_one)).exists
 have hr0:0<r:=zero_lt_one.trans hr
 have k':=(div_lt_one (by positivity:0<r^k)).mp hk
 rw [show r=u/(d+e) from rfl,div_pow,lt_div_iff₀ (by positivity)] at k'
 exact k'.not_ge (by simpa using (low k).trans (h k 0))
end CurveBSD.BSD.H.Row.Exchange
end
end
section
section
noncomputable section
open Filter
namespace CurveBSD.BSD.H.Restrict
open Real Filter Finset
open scoped BigOperators
def InRat (x:ℝ):Prop := ∃ q:ℚ,(q:ℝ)=x
structure Round (ι:Type) where
 N:ℕ
 W:ℝ
 tint:ℝ
 k:ℕ
 three:3≤k
variable {ι:Type} (r:Round ι)
lemma Round.k_pos:0<r.k:=lt_of_lt_of_le (by decide) r.three
def Round.turns:ℕ:=r.k^(r.k+6)
instance:NeZero r.turns:=⟨pow_ne_zero _ r.k_pos.ne'⟩
abbrev Round.Face:=Fin r.turns
structure Stage where
 face:WithBot ι → r.Face
section
variable {r}
lemma Stage.ext {a₁ a₂:Stage r}
  (h1:a₁.face=a₂.face):a₁=a₂:=by
 cases a₁
 cases a₂
 simp only [Stage.mk.injEq]
 exact h1
end
def Stage.equiv:Stage r ≃ (WithBot ι → r.Face):=
 ⟨fun s ↦ s.face,fun f ↦ ⟨f⟩,fun _ ↦ rfl,fun _ ↦ rfl⟩
instance [Fintype ι]:Fintype (Stage r):=by
 classical
 exact Fintype.ofEquiv _ (Stage.equiv r).symm
instance:Nonempty (Stage r):=⟨⟨Classical.ofNonempty⟩⟩
namespace Round
def L:ℝ:=log r.N
def D (_r:Round ι):ℕ:=Nat.card ι+1
def ε:ℝ:=1/r.k
def A (i:WithBot ι):ℕ:=r.N^(200*r.D+WithBot.recBotCoe 4 (fun _ ↦ 1) i)
abbrev Band:=Fin (r.A ⊥)
def nominal (a:r.Band):ℝ:=
 -((r.N:ℝ)^(500*r.D))+2+(a:ℕ)
abbrev Bin:=Fin r.k
noncomputable def mData:{ f:Round ι → ℕ // ∀ r,f r=max 1 (⌈r.L^13⌉₊ * r.N^(200*r.D)) }:=
 ⟨_,fun _ => rfl⟩
def M:ℕ:=mData.val r
lemma M_def:r.M=max 1 (⌈r.L^13⌉₊ * r.N^(200*r.D)):=mData.property r
abbrev Cell:=Fin r.M
def pitch:ℝ:=(1-r.ε)/r.k
def mid (b:r.Bin):ℝ:=((b:ℝ)+1/2)*r.pitch-(1-r.ε)/2
def spacing:ℝ:=r.pitch/r.M
def center (b:r.Bin) (c:r.Cell):ℝ:=
 r.mid b-r.pitch/2+((c:ℝ)+1/2)*r.spacing
lemma M_pos:0<r.M:=by
 rw [r.M_def]
 exact lt_of_lt_of_le (by decide) (le_max_left 1 _)
lemma ε_pos:0<r.ε:=one_div_pos.mpr (by exact_mod_cast r.k_pos)
lemma ε_le:r.ε≤1/3:=
 one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast r.three)
lemma ε_lt:r.ε<1:=r.ε_le.trans_lt (by norm_num)
instance:NeZero r.k:=⟨r.k_pos.ne'⟩
instance:NeZero r.M:=⟨r.M_pos.ne'⟩
def scale (x:ℕ):ℝ:=(r.k:ℝ)^(3*x+4)
def den:ℝ := ↑(max r.N 1)
def pad:ℝ:=(⌈r.L⌉₊ : ℝ)+1
def ratio:ℝ:=(⌈√(√r.N)⌉₊ : ℝ)+1
noncomputable def depthData:
  { f:Round ι → WithBot ι → ℕ → ℝ //
    ∀ r i x,f r i x=WithBot.recBotCoe
     (r.scale x*r.pad/(r.den^2*r.ratio))
     (fun _ ↦ r.scale x/r.den) i }:=
 ⟨_,fun _ _ _ => rfl⟩
noncomputable def sweepData:
  { f:Round ι → ℕ → ℝ //
    ∀ r x,f r x=r.scale x*r.pad*r.ratio/r.den^2 }:=
 ⟨_,fun _ _ => rfl⟩
def depth:WithBot ι → ℕ → ℝ:=depthData.val r
def sweep:ℕ → ℝ:=sweepData.val r
lemma scale_pos (x):0<r.scale x:=
 pow_pos (by exact_mod_cast r.k_pos) _
lemma pad_pos:0<r.pad:=by unfold pad; positivity
lemma den_pos:0<r.den:=by
 apply lt_of_lt_of_le (by norm_num:(0:ℝ)<1)
 unfold den
 exact_mod_cast le_max_right _ _
lemma ratio_pos:0<r.ratio:=by unfold ratio; positivity
lemma depth_bot (x):
  r.depth ⊥ x=r.scale x*r.pad/(r.den^2*r.ratio):=
 depthData.property r ⊥ x
lemma depth_coe (i:ι) (x):r.depth i x=r.scale x/r.den:=
 depthData.property r i x
lemma sweep_def (x):r.sweep x=r.scale x*r.pad*r.ratio/r.den^2:=
 sweepData.property r x
lemma depth_pos (i x):0<r.depth i x:=by
 cases i with
 | bot =>
   rw [r.depth_bot]
   exact div_pos (mul_pos (r.scale_pos x) r.pad_pos)
    (mul_pos (pow_pos r.den_pos _) r.ratio_pos)
 | coe => rw [r.depth_coe]; exact div_pos (r.scale_pos x) r.den_pos
lemma sweep_pos (x):0<r.sweep x:=by
 rw [r.sweep_def]
 exact div_pos (mul_pos (mul_pos (r.scale_pos x) r.pad_pos) r.ratio_pos) (pow_pos r.den_pos _)
end Round
namespace Stage
variable {r} (s:Stage r)
def turn (i:WithBot ι):=(s.face i).val+1
def depth (i:WithBot ι):ℝ:=r.depth i (s.turn i)
def h:ℝ:=s.depth ⊥
def ℓ:ℝ:=r.sweep (s.turn ⊥)
lemma turn_le (i):s.turn i≤r.turns:=(s.face i).isLt
lemma depth_pos (i):0<s.depth i:=r.depth_pos _ _
lemma h_pos:0<s.h:=s.depth_pos _
lemma ℓ_pos:0<s.ℓ:=r.sweep_pos _
def v:WithBot ι → ℝ:=
 WithBot.recBotCoe (s.h*s.ℓ/r.W*r.tint) (fun i ↦ s.depth i)
lemma v_bot:s.v ⊥=s.h*s.ℓ/r.W*r.tint:=rfl
lemma v_coe (i:ι):s.v i=s.depth i:=rfl
variable [Fintype ι]
def V:ℝ := ∏ i,s.v i
def m:ℝ:=s.V/(r.D+1).factorial
def σ:ℝ := √(2*s.m/(r.D+2))
noncomputable def zoomData:{f:Stage r → ℝ // ∀ s,f s=(r.N:ℝ)^(100*r.D)*s.m/s.σ}:=
 Classical.choice ⟨⟨_,fun _ => rfl⟩⟩
def Λ:ℝ:=zoomData.val s
lemma Λ_def:s.Λ=(r.N:ℝ)^(100*r.D)*s.m/s.σ:=zoomData.property s
def Δ:ℝ := √r.W*s.Λ
def T:ℝ:=s.Λ*s.σ/s.m
def K (i:WithBot ι):ℝ:=s.T*s.Λ/(s.σ*s.v i)
end Stage
namespace Round
structure Ok [Fintype ι]:Prop where
 k_L:(r.k:ℝ)≤r.L
 L_N:r.L^100≤(r.N:ℝ)
 W_lo:1/r.L≤r.W
 W_hi:r.W≤r.L
 D_lo:1≤r.D
 D_up:(r.D:ℝ)+2≤r.L
 fact:((r.D+1).factorial:ℝ)≤r.L
 tint_lo:1/r.L≤r.tint
 tint_hi:r.tint≤1
 span:r.scale r.turns≤r.L
 kD:r.D+2≤r.k
namespace Ok
variable [Fintype ι]
variable {r} (hr:r.Ok)
include hr
lemma L_ge:3≤r.L:=le_trans (by exact_mod_cast r.three) hr.k_L
lemma L_pos:0<r.L:=lt_of_lt_of_le (by norm_num) hr.L_ge
lemma N_pos:(0:ℝ)<r.N:=
 lt_trans zero_lt_one ((Real.log_pos_iff (Nat.cast_nonneg r.N)).mp hr.L_pos)
lemma W_pos:0<r.W:=(one_div_pos.mpr hr.L_pos).trans_le hr.W_lo
lemma tint_pos:0<r.tint:=(one_div_pos.mpr hr.L_pos).trans_le hr.tint_lo
lemma A_pos (i:WithBot ι):0<r.A i:=pow_pos (by exact_mod_cast hr.N_pos) _
variable (s:Stage r)
lemma v_pos (i:WithBot ι):0<s.v i:=by
 cases i with
 | bot =>
   exact mul_pos (div_pos (mul_pos s.h_pos s.ℓ_pos) hr.W_pos) hr.tint_pos
 | coe i => exact s.depth_pos _
lemma V_pos:0<s.V:=prod_pos (fun i _ ↦ hr.v_pos s i)
lemma m_pos:0<s.m:=div_pos (hr.V_pos s) (by exact_mod_cast Nat.factorial_pos _)
lemma σ_pos:0<s.σ:=
 sqrt_pos_of_pos (div_pos (mul_pos (by norm_num) (hr.m_pos s)) (by positivity))
lemma σ_sq:s.σ^2=2*s.m/(r.D+2):=
 sq_sqrt (div_nonneg (mul_nonneg (by norm_num) (hr.m_pos s).le) (by positivity))
set_option maxRecDepth 4096 in
lemma Λ_pos:0<s.Λ:=by
 rw [s.Λ_def]
 have pos (n:ℕ):0<(r.N:ℝ)^n*s.m/s.σ:=
  div_pos (mul_pos (pow_pos hr.N_pos n) (hr.m_pos s)) (hr.σ_pos s)
 exact pos (100*r.D)
lemma Δ_pos:0<s.Δ:=
 mul_pos (sqrt_pos_of_pos hr.W_pos) (hr.Λ_pos s)
lemma T_pos:0<s.T:=div_pos (mul_pos (hr.Λ_pos s) (hr.σ_pos s)) (hr.m_pos s)
lemma K_pos (i:WithBot ι):0<s.K i:=
 div_pos (mul_pos (hr.T_pos s) (hr.Λ_pos s)) (mul_pos (hr.σ_pos s) (hr.v_pos s i))
end Ok
end Round
end CurveBSD.BSD.H.Restrict
end
end
end
noncomputable section
section
open Filter
namespace CurveBSD.BSD.H.Restrict
open Real Filter Finset
variable {ι:Type} [Fintype ι]
namespace Round.Ok
variable {r:Round ι} (hr:r.Ok)
include hr
lemma one_le_L:1≤r.L:=le_trans (by norm_num) hr.L_ge
lemma two_le_L:2≤r.L:=le_trans (by norm_num) hr.L_ge
lemma one_le_N:(1:ℝ)≤r.N:=(one_le_pow₀ hr.one_le_L).trans hr.L_N
omit hr in
lemma ε_pos' (_hr:r.Ok):0<r.ε:=r.ε_pos
end Round.Ok
lemma Round.Ok.positiveRound {r:Round ι} (h:r.Ok):
  0<r.L∧(0:ℝ)<r.N∧0<r.W∧0<r.tint∧0<r.ε:=
 ⟨h.L_pos,h.N_pos,h.W_pos,h.tint_pos,r.ε_pos⟩
lemma Round.Ok.positiveStage {r:Round ι} (h:r.Ok) (s:Stage r):
  0<r.L∧(0:ℝ)<r.N∧0<r.W∧0<r.tint∧0<r.ε ∧
  0<s.h∧0<s.ℓ∧0<s.V∧0<s.m∧0<s.σ ∧
  0<s.T∧0<s.Λ∧0<s.Δ:=
 ⟨h.L_pos,h.N_pos,h.W_pos,h.tint_pos,r.ε_pos,
  s.h_pos,s.ℓ_pos,h.V_pos s,h.m_pos s,h.σ_pos s,
  h.T_pos s,h.Λ_pos s,h.Δ_pos s⟩
lemma Round.Ok.positiveScale {r:Round ι} (h:r.Ok) (x:ℕ):
  0<r.L∧(0:ℝ)<r.N∧0<r.W∧0<r.tint∧0<r.ε ∧
  0<r.pad∧0<r.ratio∧0<r.scale x:=
 ⟨h.L_pos,h.N_pos,h.W_pos,h.tint_pos,r.ε_pos,
  r.pad_pos,r.ratio_pos,r.scale_pos x⟩
namespace Round.Ok
variable {r:Round ι} (hr:r.Ok) (s:Stage r)
include hr
lemma den_eq:r.den=r.N:=by
 rw [den,max_eq_left (by exact_mod_cast hr.one_le_N)]
omit [Fintype ι] hr in
lemma pad_lo (r:Round ι):r.L≤r.pad:=
 (Nat.le_ceil _).trans (le_add_of_nonneg_right zero_le_one)
omit [Fintype ι] hr in
lemma ratio_lo (r:Round ι) : √(√r.N)≤r.ratio:=
 (Nat.le_ceil _).trans (le_add_of_nonneg_right zero_le_one)
lemma pad_hi:r.pad≤r.L^2:=by
 rw [pad]
 nlinarith only [Nat.ceil_lt_add_one hr.L_pos.le,hr.L_ge]
lemma ratio_hi:r.ratio≤r.L * √(√r.N):=by
 have a:1 ≤ √(√r.N):=by simpa using Real.sqrt_le_sqrt (Real.sqrt_le_sqrt hr.one_le_N)
 rw [ratio]
 nlinarith only [Nat.ceil_lt_add_one (zero_le_one.trans a),a,hr.L_ge]
omit [Fintype ι] hr in
lemma scale_lo (r:Round ι) (x):(r.k:ℝ)^4≤r.scale x:=
 pow_le_pow_right₀ (by exact_mod_cast r.k_pos) (by omega)
omit [Fintype ι] hr in
lemma scale_one (r:Round ι) (x):1≤r.scale x:=
 (one_le_pow₀ (by exact_mod_cast r.k_pos)).trans (scale_lo r x)
lemma scale_hi {x} (hx:x≤r.turns):r.scale x≤r.L:=
 (pow_le_pow_right₀ (by exact_mod_cast r.k_pos) (by omega)).trans hr.span
omit [Fintype ι] hr in
lemma scale_sep (r:Round ι) {x y} (h:x<y):r.scale x≤r.ε^2*r.scale y:=by
 unfold ε scale
 have:0<(r.k:ℝ):=by exact_mod_cast r.k_pos
 rw [one_div,inv_pow,le_inv_mul_iff₀ (by positivity), ← pow_add]
 exact pow_le_pow_right₀ (by exact_mod_cast r.k_pos) (by omega)
lemma depth_coe_lo (i:ι) (x):1/(r.N:ℝ)≤r.depth i x:=by
 rw [r.depth_coe,hr.den_eq]
 exact div_le_div_of_nonneg_right (scale_one r x) hr.N_pos.le
lemma depth_coe_hi (i:ι) {x} (hx:x≤r.turns):r.depth i x≤r.L/(r.N:ℝ):=by
 rw [r.depth_coe,hr.den_eq]
 exact div_le_div_of_nonneg_right (hr.scale_hi hx) hr.N_pos.le
lemma depth_bot_lo (x):1/(r.N:ℝ)^3≤r.depth ⊥ x:=by
 rw [r.depth_bot,hr.den_eq]
 obtain ⟨hBxL,hBxN,hBxW,hBxtint,hBxε,hBxpad,hBxratio,hBxscale⟩:=hr.positiveScale x
 have a:=hr.ratio_hi
 have b:=pad_lo r
 have c:=scale_one r x
 have d:=hr.one_le_N
 refine (Real.log_le_log_iff (by with_reducible_and_instances positivity) (by with_reducible_and_instances positivity)).mp ?_
 have a:=Real.log_le_log (by with_reducible_and_instances positivity) a
 have b:=Real.log_le_log (by with_reducible_and_instances positivity) b
 have c:=Real.log_le_log (by with_reducible_and_instances positivity) c
 have d:=Real.log_le_log (by with_reducible_and_instances positivity) d
 simp (failIfUnchanged:=false) (disch:=with_reducible_and_instances positivity) only [PowerLog.identities,Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,Int.cast_ofNat] at a b c d ⊢
 linarith only [a,b,c,d]
lemma depth_bot_hi {x} (hx:x≤r.turns):r.depth ⊥ x≤1/(r.N:ℝ)^2:=by
 rw [r.depth_bot,hr.den_eq]
 obtain ⟨hBxL,hBxN,hBxW,hBxtint,hBxε,hBxpad,hBxratio,hBxscale⟩:=hr.positiveScale x
 have a:=ratio_lo r
 have b:=hr.pad_hi
 have c:=hr.scale_hi hx
 have d:=hr.L_N
 have e:=hr.one_le_L
 refine (Real.log_le_log_iff (by with_reducible_and_instances positivity) (by with_reducible_and_instances positivity)).mp ?_
 have a:=Real.log_le_log (by with_reducible_and_instances positivity) a
 have b:=Real.log_le_log (by with_reducible_and_instances positivity) b
 have c:=Real.log_le_log (by with_reducible_and_instances positivity) c
 have d:=Real.log_le_log (by with_reducible_and_instances positivity) d
 have e:=Real.log_le_log (by with_reducible_and_instances positivity) e
 simp (failIfUnchanged:=false) (disch:=with_reducible_and_instances positivity) only [PowerLog.identities,Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,Int.cast_ofNat] at a b c d e ⊢
 linarith only [a,b,c,d,e]
lemma sweep_lo (x):1/(r.N:ℝ)^2≤r.sweep x:=by
 rw [r.sweep_def,hr.den_eq]
 obtain ⟨hBxL,hBxN,hBxW,hBxtint,hBxε,hBxpad,hBxratio,hBxscale⟩:=hr.positiveScale x
 have a:=ratio_lo r
 have b:=pad_lo r
 have c:=scale_one r x
 have d:=hr.one_le_L
 have e:=hr.one_le_N
 refine (Real.log_le_log_iff (by with_reducible_and_instances positivity) (by with_reducible_and_instances positivity)).mp ?_
 have a:=Real.log_le_log (by with_reducible_and_instances positivity) a
 have b:=Real.log_le_log (by with_reducible_and_instances positivity) b
 have c:=Real.log_le_log (by with_reducible_and_instances positivity) c
 have d:=Real.log_le_log (by with_reducible_and_instances positivity) d
 have e:=Real.log_le_log (by with_reducible_and_instances positivity) e
 simp (failIfUnchanged:=false) (disch:=with_reducible_and_instances positivity) only [PowerLog.identities,Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,Int.cast_ofNat] at a b c d e ⊢
 linarith only [a,b,c,d,e]
lemma sweep_hi {x} (hx:x≤r.turns):r.sweep x≤1/((r.N:ℝ) * √r.N):=by
 rw [r.sweep_def,hr.den_eq]
 obtain ⟨hBxL,hBxN,hBxW,hBxtint,hBxε,hBxpad,hBxratio,hBxscale⟩:=hr.positiveScale x
 have a:=hr.ratio_hi
 have b:=hr.pad_hi
 have c:=hr.scale_hi hx
 have d:=hr.L_N
 have e:=hr.one_le_L
 refine (Real.log_le_log_iff (by with_reducible_and_instances positivity) (by with_reducible_and_instances positivity)).mp ?_
 have a:=Real.log_le_log (by with_reducible_and_instances positivity) a
 have b:=Real.log_le_log (by with_reducible_and_instances positivity) b
 have c:=Real.log_le_log (by with_reducible_and_instances positivity) c
 have d:=Real.log_le_log (by with_reducible_and_instances positivity) d
 have e:=Real.log_le_log (by with_reducible_and_instances positivity) e
 simp (failIfUnchanged:=false) (disch:=with_reducible_and_instances positivity) only [PowerLog.identities,Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,Int.cast_ofNat] at a b c d e ⊢
 linarith only [a,b,c,d,e]
lemma thin_band (x):r.depth ⊥ x≤r.sweep x / √r.N:=by
 rw [r.depth_bot,r.sweep_def,hr.den_eq]
 obtain ⟨hBxL,hBxN,hBxW,hBxtint,hBxε,hBxpad,hBxratio,hBxscale⟩:=hr.positiveScale x
 have a:=ratio_lo r
 refine (Real.log_le_log_iff (by with_reducible_and_instances positivity) (by with_reducible_and_instances positivity)).mp ?_
 have a:=Real.log_le_log (by with_reducible_and_instances positivity) a
 simp (failIfUnchanged:=false) (disch:=with_reducible_and_instances positivity) only [PowerLog.identities,Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,Int.cast_ofNat] at a ⊢
 linear_combination 2*a
lemma h_lo : 1/(r.N:ℝ)^3 ≤ s.h := hr.depth_bot_lo _
lemma h_hi:s.h≤1/(r.N:ℝ)^2:=hr.depth_bot_hi (s.turn_le _)
lemma ℓ_lo : 1/(r.N:ℝ)^2 ≤ s.ℓ := hr.sweep_lo _
lemma ℓ_hi:s.ℓ≤1/((r.N:ℝ) * √r.N):=hr.sweep_hi (s.turn_le _)
lemma thin : s.h ≤ s.ℓ / √r.N := hr.thin_band _
lemma v_coe_lo (i : ι) : 1/(r.N:ℝ) ≤ s.v i := hr.depth_coe_lo i _
lemma v_coe_hi (i:ι):s.v i≤r.L/(r.N:ℝ):=hr.depth_coe_hi i (s.turn_le _)
lemma v_coe_strong (i : ι) : (r.k:ℝ)^4 /(r.N:ℝ) ≤ s.v i := by
 rw [s.v_coe,Stage.depth,r.depth_coe,hr.den_eq]
 exact div_le_div_of_nonneg_right (scale_lo _ _) hr.N_pos.le
lemma v_bot_strong : (r.k:ℝ)^4 /(r.N:ℝ)^4 ≤ s.v ⊥ := by
 rw [s.v_bot,Stage.h,Stage.depth,Stage.ℓ,r.depth_bot,r.sweep_def,hr.den_eq]
 obtain ⟨hBxL,hBxN,hBxW,hBxtint,hBxε,hBxpad,hBxratio,hBxscale⟩:=hr.positiveScale (s.turn ⊥)
 have:0<(r.k:ℝ):=by exact_mod_cast r.k_pos
 have a:=pad_lo r
 have b:=scale_lo r (s.turn ⊥)
 have c:=scale_one r (s.turn ⊥)
 have d:=hr.W_hi
 have e:=hr.tint_lo
 refine (Real.log_le_log_iff (by with_reducible_and_instances positivity) (by with_reducible_and_instances positivity)).mp ?_
 have a:=Real.log_le_log (by with_reducible_and_instances positivity) a
 have b:=Real.log_le_log (by with_reducible_and_instances positivity) b
 have c:=Real.log_le_log (by with_reducible_and_instances positivity) c
 have d:=Real.log_le_log (by with_reducible_and_instances positivity) d
 have e:=Real.log_le_log (by with_reducible_and_instances positivity) e
 simp (failIfUnchanged:=false) (disch:=with_reducible_and_instances positivity) only [PowerLog.identities,Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,Int.cast_ofNat] at a b c d e ⊢
 linear_combination 2*a+b+c+d+e
lemma v_bot_lo : 1/(r.N:ℝ)^4 ≤ s.v ⊥ :=
 (div_le_div_of_nonneg_right (one_le_pow₀ (by exact_mod_cast r.k_pos))
  (pow_pos hr.N_pos _).le).trans (hr.v_bot_strong s)
lemma v_bot_hi:s.v ⊥≤r.L^7/(r.N:ℝ)^4:=by
 rw [s.v_bot,Stage.h,Stage.depth,Stage.ℓ,r.depth_bot,r.sweep_def,hr.den_eq]
 obtain ⟨hBxL,hBxN,hBxW,hBxtint,hBxε,hBxpad,hBxratio,hBxscale⟩:=hr.positiveScale (s.turn ⊥)
 have a:=hr.pad_hi
 have b:=hr.scale_hi (s.turn_le ⊥)
 have c:=hr.W_lo
 have d:=hr.tint_hi
 refine (Real.log_le_log_iff (by with_reducible_and_instances positivity) (by with_reducible_and_instances positivity)).mp ?_
 have a:=Real.log_le_log (by with_reducible_and_instances positivity) a
 have b:=Real.log_le_log (by with_reducible_and_instances positivity) b
 have c:=Real.log_le_log (by with_reducible_and_instances positivity) c
 have d:=Real.log_le_log (by with_reducible_and_instances positivity) d
 simp (failIfUnchanged:=false) (disch:=with_reducible_and_instances positivity) only [PowerLog.identities,Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,Int.cast_ofNat] at a b c d ⊢
 linear_combination 2*a+2*b+c+d
lemma v_min_strong (i : WithBot ι) : 1/(r.N:ℝ)^4 ≤ s.v i := by
 cases i with
 | bot => exact hr.v_bot_lo s
 | coe i =>
   exact (one_div_le_one_div_of_le hr.N_pos
    (le_self_pow₀ hr.one_le_N (by decide))).trans (hr.v_coe_lo s i)
lemma v_min (i : WithBot ι) : 1/(r.N:ℝ)^5 / r.L^2 ≤ s.v i := by
 apply le_trans _ (hr.v_min_strong s i)
 obtain ⟨hBxL,hBxN,hBxW,hBxtint,hBxε⟩:=hr.positiveRound
 have a:=hr.one_le_L
 have b:=hr.one_le_N
 refine (Real.log_le_log_iff (by with_reducible_and_instances positivity) (by with_reducible_and_instances positivity)).mp ?_
 have a:=Real.log_le_log (by with_reducible_and_instances positivity) a
 have b:=Real.log_le_log (by with_reducible_and_instances positivity) b
 simp (failIfUnchanged:=false) (disch:=with_reducible_and_instances positivity) only [PowerLog.identities,Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,Int.cast_ofNat] at a b ⊢
 linear_combination 2*a+b
lemma v_max (i:WithBot ι):s.v i≤r.L/r.N:=by
 cases i with
 | coe i => exact hr.v_coe_hi s i
 | bot =>
   obtain ⟨hBxL,hBxN,hBxW,hBxtint,hBxε⟩:=hr.positiveRound
   refine (hr.v_bot_hi s).trans ?_
   have a:=hr.L_N
   have b:=hr.one_le_L
   refine (Real.log_le_log_iff (by with_reducible_and_instances positivity) (by with_reducible_and_instances positivity)).mp ?_
   have a:=Real.log_le_log (by with_reducible_and_instances positivity) a
   have b:=Real.log_le_log (by with_reducible_and_instances positivity) b
   simp (failIfUnchanged:=false) (disch:=with_reducible_and_instances positivity) only [PowerLog.identities,Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,Int.cast_ofNat] at a b ⊢
   linear_combination 3*a+294*b
lemma v_le (i:WithBot ι):s.v i≤r.ε^2:=by
 refine (hr.v_max s i).trans ?_
 obtain ⟨hBxL,hBxN,hBxW,hBxtint,hBxε⟩:=hr.positiveRound
 have:(0:ℝ)<r.k:=by exact_mod_cast r.k_pos
 unfold ε
 have a:=hr.L_N
 have b:=hr.k_L
 have c:=hr.one_le_L
 refine (Real.log_le_log_iff (by with_reducible_and_instances positivity) (by with_reducible_and_instances positivity)).mp ?_
 have a:=Real.log_le_log (by with_reducible_and_instances positivity) a
 have b:=Real.log_le_log (by with_reducible_and_instances positivity) b
 have c:=Real.log_le_log (by with_reducible_and_instances positivity) c
 simp (failIfUnchanged:=false) (disch:=with_reducible_and_instances positivity) only [PowerLog.identities,Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,Int.cast_ofNat] at a b c ⊢
 linear_combination a+2*b+97*c
lemma h_mul:s.h*(2*s.ℓ)≤r.W:=by
 obtain ⟨hBxL,hBxN,hBxW,hBxtint,hBxε,hBxh,hBxℓ,hBxV,hBxm,hBxσ,hBxT,hBxΛ,hBxΔ⟩:=hr.positiveStage s
 have a:=hr.h_hi s
 have b:=hr.ℓ_hi s
 have c:=hr.W_lo
 have d:=hr.L_N
 have e:=hr.two_le_L
 have f:=hr.one_le_L
 refine (Real.log_le_log_iff (by with_reducible_and_instances positivity) (by with_reducible_and_instances positivity)).mp ?_
 have a:=Real.log_le_log (by with_reducible_and_instances positivity) a
 have b:=Real.log_le_log (by with_reducible_and_instances positivity) b
 have c:=Real.log_le_log (by with_reducible_and_instances positivity) c
 have d:=Real.log_le_log (by with_reducible_and_instances positivity) d
 have e:=Real.log_le_log (by with_reducible_and_instances positivity) e
 have f:=Real.log_le_log (by with_reducible_and_instances positivity) f
 simp (failIfUnchanged:=false) (disch:=with_reducible_and_instances positivity) only [PowerLog.identities,Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,Int.cast_ofNat] at a b c d e f ⊢
 linear_combination a+b+c+7*d/2+e+348*f
lemma ℓ_small:2*s.ℓ≤1/2:=by
 obtain ⟨hBxL,hBxN,hBxW,hBxtint,hBxε,hBxh,hBxℓ,hBxV,hBxm,hBxσ,hBxT,hBxΛ,hBxΔ⟩:=hr.positiveStage s
 have a:=hr.ℓ_hi s
 have b:=hr.L_N
 have c:=hr.two_le_L
 have d:=hr.one_le_L
 refine (Real.log_le_log_iff (by with_reducible_and_instances positivity) (by with_reducible_and_instances positivity)).mp ?_
 have a:=Real.log_le_log (by with_reducible_and_instances positivity) a
 have b:=Real.log_le_log (by with_reducible_and_instances positivity) b
 have c:=Real.log_le_log (by with_reducible_and_instances positivity) c
 have d:=Real.log_le_log (by with_reducible_and_instances positivity) d
 simp (failIfUnchanged:=false) (disch:=with_reducible_and_instances positivity) only [PowerLog.identities,Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,Int.cast_ofNat] at a b c d ⊢
 linear_combination a+3*b/2+2*c+148*d
omit hr in
lemma V_eq:s.V=s.v ⊥ * ∏ i:ι,s.v i:=
 by rw [Stage.V]; exact Fintype.prod_option (α:=ι) s.v
lemma V_lo : 1/(r.N:ℝ)^(r.D+3) ≤ s.V := by
 obtain ⟨hBxL,hBxN,hBxW,hBxtint,hBxε⟩:=hr.positiveRound
 rw [V_eq]
 calc
  _=(1/(r.N:ℝ)^4) * ∏ _i:ι,(1/(r.N:ℝ)):=by
   rw [prod_const,card_univ,D,Nat.card_eq_fintype_card]
   refine PowerLog.log_inj (by with_reducible_and_instances positivity) (by with_reducible_and_instances positivity) ?_
   simp (failIfUnchanged:=false) (disch:=with_reducible_and_instances positivity) only [PowerLog.identities,Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,Int.cast_ofNat]
   ring
  _≤_:=mul_le_mul (hr.v_bot_lo s)
   (prod_le_prod₀ (by intros; positivity) (fun i _ ↦ hr.v_coe_lo s i))
   (prod_nonneg (by intros; positivity)) (hr.v_pos s ⊥).le
lemma m_lo : 1/(r.N:ℝ)^(r.D+3) / r.L ≤ s.m := by
 obtain ⟨hBxL,hBxN,hBxW,hBxtint,hBxε,hBxh,hBxℓ,hBxV,hBxm,hBxσ,hBxT,hBxΛ,hBxΔ⟩:=hr.positiveStage s
 unfold Stage.m
 have:(0:ℝ)<(r.D+1).factorial:=by exact_mod_cast Nat.factorial_pos _
 have a:=hr.V_lo s
 have b:=hr.fact
 refine (Real.log_le_log_iff (by with_reducible_and_instances positivity) (by with_reducible_and_instances positivity)).mp ?_
 have a:=Real.log_le_log (by with_reducible_and_instances positivity) a
 have b:=Real.log_le_log (by with_reducible_and_instances positivity) b
 simp (failIfUnchanged:=false) (disch:=with_reducible_and_instances positivity) only [PowerLog.identities,Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,Int.cast_ofNat] at a b ⊢
 linear_combination a+b
lemma T_eq:s.T=(r.N:ℝ)^(100*r.D):=by
 obtain ⟨hBxL,hBxN,hBxW,hBxtint,hBxε,hBxh,hBxℓ,hBxV,hBxm,hBxσ,hBxT,hBxΛ,hBxΔ⟩:=hr.positiveStage s
 rw [Stage.T,s.Λ_def]
 refine PowerLog.log_inj (by with_reducible_and_instances positivity) (by with_reducible_and_instances positivity) ?_
 simp (failIfUnchanged:=false) (disch:=with_reducible_and_instances positivity) only [PowerLog.identities,Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,Int.cast_ofNat]
 linear_combination
lemma V_hi:s.V≤r.L^(r.D+6)/(r.N:ℝ)^(r.D+3):=by
 obtain ⟨hBxL,hBxN,hBxW,hBxtint,hBxε⟩:=hr.positiveRound
 rw [V_eq]
 calc
  _≤(r.L^7/(r.N:ℝ)^4) * ∏ _i:ι,(r.L/(r.N:ℝ)):=
   mul_le_mul (hr.v_bot_hi s)
    (prod_le_prod₀ (fun (i:ι) _ ↦ (hr.v_pos s i).le) (fun i _ ↦ hr.v_coe_hi s i))
    (prod_nonneg (fun (i:ι) _ ↦ (hr.v_pos s i).le)) (by positivity)
  _=_:=by
   rw [prod_const,card_univ,D,Nat.card_eq_fintype_card]
   refine PowerLog.log_inj (by with_reducible_and_instances positivity) (by with_reducible_and_instances positivity) ?_
   simp (failIfUnchanged:=false) (disch:=with_reducible_and_instances positivity) only [PowerLog.identities,Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,Int.cast_ofNat]
   ring
lemma Λ_rate:s.Λ^2/s.T^2*(r.N:ℝ)^(r.D+3)∈Set.Icc (1/r.L) (r.L^(r.D+7)):=by
 obtain ⟨hBxL,hBxN,hBxW,hBxtint,hBxε,hBxh,hBxℓ,hBxV,hBxm,hBxσ,hBxT,hBxΛ,hBxΔ⟩:=hr.positiveStage s
 rw [Stage.T]
 have b:=hr.σ_sq s
 constructor
 · have a:=hr.m_lo s
   have c:2≤(r.D:ℝ)+2:=le_add_of_nonneg_left (by positivity)
   refine (Real.log_le_log_iff (by with_reducible_and_instances positivity) (by with_reducible_and_instances positivity)).mp ?_
   have a:=Real.log_le_log (by with_reducible_and_instances positivity) a
   have b:=congrArg Real.log b
   have c:=Real.log_le_log (by with_reducible_and_instances positivity) c
   simp (failIfUnchanged:=false) (disch:=with_reducible_and_instances positivity) only [PowerLog.identities,Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,Int.cast_ofNat] at a b c ⊢
   linarith only [a,b,c]
 · have a : s.m ≤ s.V := by
    rw [Stage.m]
    exact div_le_self (hr.V_pos s).le (by exact_mod_cast Nat.factorial_pos _)
   have c:=hr.V_hi s
   have d:=hr.D_up
   have t:(1:ℝ)≤2:=by norm_num
   refine (Real.log_le_log_iff (by with_reducible_and_instances positivity) (by with_reducible_and_instances positivity)).mp ?_
   have a:=Real.log_le_log (by with_reducible_and_instances positivity) a
   have b:=congrArg Real.log b
   have c:=Real.log_le_log (by with_reducible_and_instances positivity) c
   have d:=Real.log_le_log (by with_reducible_and_instances positivity) d
   have t:=Real.log_le_log (by with_reducible_and_instances positivity) t
   simp (failIfUnchanged:=false) (disch:=with_reducible_and_instances positivity) only [PowerLog.identities,Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,Int.cast_ofNat] at a b c d t ⊢
   linarith only [a,b,c,d,t]
lemma Λ_ge : (r.N:ℝ)^(97*r.D) ≤ s.Λ := by
 obtain ⟨hBxL,hBxN,hBxW,hBxtint,hBxε,hBxh,hBxℓ,hBxV,hBxm,hBxσ,hBxT,hBxΛ,hBxΔ⟩:=hr.positiveStage s
 have a:=(hr.Λ_rate s).1
 have b:=hr.T_eq s
 have d:=hr.L_N
 have e:=hr.one_le_L
 have f:(r.N:ℝ)≤(r.N:ℝ)^r.D:=le_self_pow₀ hr.one_le_N (Nat.ne_of_gt hr.D_lo)
 refine (Real.log_le_log_iff (by with_reducible_and_instances positivity) (by with_reducible_and_instances positivity)).mp ?_
 have a:=Real.log_le_log (by with_reducible_and_instances positivity) a
 have b:=congrArg Real.log b
 have d:=Real.log_le_log (by with_reducible_and_instances positivity) d
 have e:=Real.log_le_log (by with_reducible_and_instances positivity) e
 have f:=Real.log_le_log (by with_reducible_and_instances positivity) f
 simp (failIfUnchanged:=false) (disch:=with_reducible_and_instances positivity) only [PowerLog.identities,Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,Int.cast_ofNat] at a b d e f ⊢
 linarith only [a,b,d,e,f]
lemma Λ_ten : (r.N:ℝ)^10 ≤ s.Λ :=
 (pow_le_pow_right₀ hr.one_le_N (by have:=hr.D_lo; omega)).trans (hr.Λ_ge s)
lemma T_sq:s.T^2=(r.N:ℝ)^(200*r.D):=by
 rw [hr.T_eq,← pow_mul]
 ring_nf
lemma T_ge : (r.N:ℝ)^(99*r.D) ≤ s.T := by
 rw [hr.T_eq]
 exact pow_le_pow_right₀ hr.one_le_N (by omega)
lemma T_ten : (r.N:ℝ)^10 ≤ s.T :=
 (pow_le_pow_right₀ hr.one_le_N (by have:=hr.D_lo; omega)).trans (hr.T_ge s)
lemma T_one : 1 ≤ s.T := (one_le_pow₀ hr.one_le_N).trans (hr.T_ten s)
lemma T_log:log s.T≤100*r.L^2:=by
 have h:s.T≤(r.N:ℝ)^(100*r.D):=(hr.T_eq s).le
 apply (log_le_log (hr.T_pos s) h).trans
 rw [log_pow]
 push_cast
 have d:(r.D:ℝ)≤r.L:=by linarith only [hr.D_up]
 nlinarith only [show log r.N=r.L from rfl,hr.L_pos,d]
lemma M_eq:r.M = ⌈r.L^13⌉₊ * r.N^(200*r.D):=by
 rw [r.M_def,max_eq_right]
 have hn:0<r.N:=by exact_mod_cast hr.N_pos
 have:=hr.L_pos
 exact Nat.succ_le_of_lt (by positivity)
lemma M_lo:r.L^13*s.T^2≤(r.M:ℝ):=by
 rw [hr.M_eq,Nat.cast_mul,Nat.cast_pow,←hr.T_sq s]
 exact mul_le_mul_of_nonneg_right (Nat.le_ceil _) (by positivity)
lemma M_hi':(r.M:ℝ)≤r.L^14*(r.N:ℝ)^(200*r.D):=by
 rw [hr.M_eq,Nat.cast_mul,Nat.cast_pow]
 apply mul_le_mul_of_nonneg_right _ (by positivity)
 calc
  _≤r.L^13+1:=(Nat.ceil_lt_add_one (pow_pos hr.L_pos _).le).le
  _≤r.L^13*2:=by linarith only [one_le_pow₀ hr.one_le_L (n:=13)]
  _≤r.L^14:=by
   rw [pow_succ _ 13]
   exact mul_le_mul_of_nonneg_left hr.two_le_L (pow_pos hr.L_pos _).le
lemma M_hi:(r.M:ℝ)≤r.L^14*s.T^2:=by
 rw [hr.T_sq]
 exact hr.M_hi'
lemma M_log:log r.M≤200*r.L^2:=by
 apply (log_le_log (by exact_mod_cast r.M_pos) hr.M_hi').trans
 obtain ⟨hBxL,hBxN,hBxW,hBxtint,hBxε⟩:=hr.positiveRound
 simp (failIfUnchanged:=false) (disch:=with_reducible_and_instances positivity) only [PowerLog.identities,Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,Int.cast_ofNat]
 change 14*log r.L+200*(r.D:ℝ)*r.L≤_
 nlinarith only [log_le_sub_one_of_pos hr.L_pos,hr.D_up,hr.L_pos]
lemma K_eq (i):s.K i=s.T^2*(r.D+2)/(2*s.v i):=by
 obtain ⟨hBxL,hBxN,hBxW,hBxtint,hBxε,hBxh,hBxℓ,hBxV,hBxm,hBxσ,hBxT,hBxΛ,hBxΔ⟩:=hr.positiveStage s
 have:=hr.v_pos s i
 have a:=hr.σ_sq s
 unfold Stage.K Stage.T
 refine PowerLog.log_inj (by with_reducible_and_instances positivity) (by with_reducible_and_instances positivity) ?_
 have a:=congrArg Real.log a
 simp (failIfUnchanged:=false) (disch:=with_reducible_and_instances positivity) only [PowerLog.identities,Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,Int.cast_ofNat] at a ⊢
 linear_combination -a
lemma v_lo (i:WithBot ι):
  s.T^2 / r.A i * (r.k:ℝ)^4 ≤ s.v i := by
 obtain ⟨hBxL,hBxN,hBxW,hBxtint,hBxε⟩:=hr.positiveRound
 have:0<(r.k:ℝ):=by exact_mod_cast r.k_pos
 rw [hr.T_sq]
 cases i with
 | bot =>
   apply le_trans _ (hr.v_bot_strong s)
   simp only [A,WithBot.recBotCoe_bot,Nat.cast_pow]
   refine (Real.log_le_log_iff (by with_reducible_and_instances positivity) (by with_reducible_and_instances positivity)).mp ?_
   simp (failIfUnchanged:=false) (disch:=with_reducible_and_instances positivity) only [PowerLog.identities,Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,Int.cast_ofNat]
   linear_combination
 | coe i =>
   apply le_trans _ (hr.v_coe_strong s i)
   simp only [A,WithBot.recBotCoe_coe,Nat.cast_pow]
   refine (Real.log_le_log_iff (by with_reducible_and_instances positivity) (by with_reducible_and_instances positivity)).mp ?_
   simp (failIfUnchanged:=false) (disch:=with_reducible_and_instances positivity) only [PowerLog.identities,Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,Int.cast_ofNat]
   linear_combination
lemma v_hi (i:WithBot ι):
  s.v i ≤ s.T^2 / r.A i * r.L^7 := by
 obtain ⟨hBxL,hBxN,hBxW,hBxtint,hBxε,hBxh,hBxℓ,hBxV,hBxm,hBxσ,hBxT,hBxΛ,hBxΔ⟩:=hr.positiveStage s
 rw [hr.T_sq]
 cases i with
 | bot =>
   refine (hr.v_bot_hi s).trans ?_
   simp only [A,WithBot.recBotCoe_bot,Nat.cast_pow]
   refine (Real.log_le_log_iff (by with_reducible_and_instances positivity) (by with_reducible_and_instances positivity)).mp ?_
   simp (failIfUnchanged:=false) (disch:=with_reducible_and_instances positivity) only [PowerLog.identities,Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,Int.cast_ofNat]
   linear_combination
 | coe i =>
   refine (hr.v_coe_hi s i).trans ?_
   simp only [A,WithBot.recBotCoe_coe,Nat.cast_pow]
   have a:=hr.one_le_L
   refine (Real.log_le_log_iff (by with_reducible_and_instances positivity) (by with_reducible_and_instances positivity)).mp ?_
   have a:=Real.log_le_log (by with_reducible_and_instances positivity) a
   simp (failIfUnchanged:=false) (disch:=with_reducible_and_instances positivity) only [PowerLog.identities,Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,Int.cast_ofNat] at a ⊢
   linear_combination 6*a
lemma K_lo (i) : r.A i / r.L^22 ≤ s.K i := by
 obtain ⟨hBxL,hBxN,hBxW,hBxtint,hBxε,hBxh,hBxℓ,hBxV,hBxm,hBxσ,hBxT,hBxΛ,hBxΔ⟩:=hr.positiveStage s
 rw [hr.K_eq]
 have:(0:ℝ)<r.A i:=by exact_mod_cast hr.A_pos i
 have:=hr.v_pos s i
 have b:=hr.v_hi s i
 have c:=hr.one_le_L
 have d:2≤(r.D:ℝ)+2:=le_add_of_nonneg_left (by positivity)
 refine (Real.log_le_log_iff (by with_reducible_and_instances positivity) (by with_reducible_and_instances positivity)).mp ?_
 have b:=Real.log_le_log (by with_reducible_and_instances positivity) b
 have c:=Real.log_le_log (by with_reducible_and_instances positivity) c
 have d:=Real.log_le_log (by with_reducible_and_instances positivity) d
 simp (failIfUnchanged:=false) (disch:=with_reducible_and_instances positivity) only [PowerLog.identities,Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,Int.cast_ofNat] at b c d ⊢
 linear_combination b+15*c+d
lemma K_room (i):4*r.k*s.K i≤r.A i:=by
 obtain ⟨hBxL,hBxN,hBxW,hBxtint,hBxε,hBxh,hBxℓ,hBxV,hBxm,hBxσ,hBxT,hBxΛ,hBxΔ⟩:=hr.positiveStage s
 have:=hr.v_pos s i
 have:(0:ℝ)<r.A i:=by exact_mod_cast hr.A_pos i
 have:0<(r.k:ℝ):=by exact_mod_cast r.k_pos
 rw [hr.K_eq]
 have h:4≤(r.k:ℝ)^2:=by
  nlinarith only [show 3≤(r.k:ℝ) by exact_mod_cast r.three]
 have a:=hr.v_lo s i
 have b:(r.D:ℝ)+2≤(r.k:ℝ):=by exact_mod_cast hr.kD
 have c:4≤(r.k:ℝ)^2:=h
 have d:(1:ℝ)≤2:=by norm_num
 refine (Real.log_le_log_iff (by with_reducible_and_instances positivity) (by with_reducible_and_instances positivity)).mp ?_
 have a:=Real.log_le_log (by with_reducible_and_instances positivity) a
 have b:=Real.log_le_log (by with_reducible_and_instances positivity) b
 have c:=Real.log_le_log (by with_reducible_and_instances positivity) c
 have d:=Real.log_le_log (by with_reducible_and_instances positivity) d
 simp (failIfUnchanged:=false) (disch:=with_reducible_and_instances positivity) only [PowerLog.identities,Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,Int.cast_ofNat] at a b c d ⊢
 linear_combination a+b+c+d
lemma K_ge_sq (i) : s.T^2 ≤ s.K i := by
 have hv:s.v i≤1:=(hr.v_le s i).trans (pow_le_one₀ r.ε_pos.le r.ε_lt.le)
 rw [hr.K_eq,le_div_iff₀ (mul_pos (by norm_num) (hr.v_pos s i))]
 gcongr
 linarith only [hv,show (0:ℝ)≤r.D from Nat.cast_nonneg _]
lemma K_one (i) : 1 ≤ s.K i :=
 (one_le_pow₀ (hr.T_one s)).trans (hr.K_ge_sq s i)
end Round.Ok
end CurveBSD.BSD.H.Restrict
end
section
open Filter
namespace CurveBSD.BSD.H.Restrict
open Real Filter Finset
variable {ι:Type}
def Round.δ (r:Round ι):ℝ:=1/r.L
variable [Fintype ι] {r:Round ι}
namespace Stage
variable (s:Stage r)
def cut (z:ℝ):ℝ:=s.T+z/s.T
def q:ℝ:=exp (-(s.T^2/2))/s.T
end Stage
namespace Round.Ok
variable (hr:r.Ok) (s:Stage r)
include hr
lemma δ_pos:0<r.δ:=one_div_pos.mpr hr.L_pos
lemma δ_le:r.δ≤r.ε:=one_div_le_one_div_of_le (by exact_mod_cast r.k_pos) hr.k_L
lemma hundred_le:100≤r.L:=by
 have h:=log_le_log (pow_pos hr.L_pos _) hr.L_N
 rw [log_pow] at h
 norm_num at h
 change 100*log r.L≤r.L at h
 have h1:=one_sub_inv_le_log_of_pos hr.L_pos
 have h2:(r.L)⁻¹≤1/3:=by
  rw [← one_div]
  exact one_div_le_one_div_of_le (by norm_num) hr.L_ge
 have h3:=log_le_log (show 0<(2:ℝ)^2 by norm_num) (show (2:ℝ)^2≤r.L by linarith)
 rw [log_pow] at h3
 push_cast at h3
 linarith [one_sub_inv_le_log_of_pos (by norm_num:(0:ℝ)<2)]
lemma steps:
  log (r.N:ℝ)=r.L∧log 2≤1∧100≤r.L ∧
  100*log r.L≤r.L ∧
  - log r.L≤log r.ε∧log r.δ = - log r.L ∧
  log 100≤log r.L∧log 1000≤2*log r.L∧1≤log 100:=by
 refine ⟨rfl,by linarith only [log_le_sub_one_of_pos (by norm_num:(0:ℝ)<2)],
  hr.hundred_le,?_,?_,?_,log_le_log (by norm_num) hr.hundred_le,?_,?_⟩
 · have:=log_le_log (pow_pos hr.L_pos _) hr.L_N
   rw [log_pow] at this
   exact_mod_cast this
 · have:=log_le_log hr.δ_pos hr.δ_le
   simpa [δ] using this
 · simp [δ]
 · have:=log_le_log (by norm_num) (show (1000:ℝ)≤r.L^2 by nlinarith only [hr.hundred_le])
   rw [log_pow] at this
   exact_mod_cast this
 · exact (le_log_iff_exp_le (by norm_num)).mpr (by linarith only [exp_one_lt_d9])
lemma climb_Λ:10*r.L≤log s.Λ:=by
 have:=log_le_log (pow_pos hr.N_pos _) (hr.Λ_ten s)
 rw [log_pow] at this
 exact_mod_cast this
lemma climb:20*r.L≤log s.T:=by
 have h : (r.N:ℝ)^20 ≤ s.T :=
  (pow_le_pow_right₀ hr.one_le_N (by have:=hr.D_lo; omega)).trans (hr.T_ge s)
 have:=log_le_log (pow_pos hr.N_pos _) h
 rw [log_pow] at this
 exact_mod_cast this
lemma cliff:
  100*r.L≤r.L^2 ∧
  1000000*r.L^2≤r.N:=by
 refine ⟨by nlinarith [hr.hundred_le], ?_⟩
 calc
  _≤r.L^3*r.L^2:=mul_le_mul_of_nonneg_right (by
   linarith only [pow_le_pow_left₀ (by norm_num) hr.hundred_le 3]) (sq_nonneg _)
  _≤r.N:=by
   rw [← pow_add]
   exact (pow_le_pow_right₀ hr.one_le_L (by decide:3+2≤100)).trans hr.L_N
lemma big_N:(2:ℝ)≤r.N:=by linarith only [hr.steps,hr.cliff]
lemma q_pos:0<s.q:=by
 rw [Stage.q]
 exact div_pos (exp_pos _) (hr.T_pos s)
lemma T_mul_cut (z):s.T*s.cut z=s.T^2+z:=by
 have:=hr.T_pos s
 rw [Stage.cut]
 field_simp
lemma window {z:ℝ} (hz : |z| ≤ log r.L):
  |z| ≤ r.N:=by linarith only [hz,hr.steps,hr.cliff]
lemma exp_window {z:ℝ} (hz : |z| ≤ log r.L):
  exp (-z)≤r.L:=(le_log_iff_exp_le hr.L_pos).mp ((neg_le_abs z).trans hz)
end Round.Ok
end CurveBSD.BSD.H.Restrict
end
end
