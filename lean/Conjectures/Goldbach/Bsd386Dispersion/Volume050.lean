import Conjectures.Goldbach.Bsd386Dispersion.Volume034
import Conjectures.Goldbach.Bsd386Dispersion.Volume035
import Conjectures.Goldbach.Bsd386Dispersion.Volume037
import Conjectures.Goldbach.Bsd386Dispersion.Volume039
import Conjectures.Goldbach.Bsd386Dispersion.Volume045
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.RingTheory.LocalProperties.Projective
import Mathlib.RingTheory.LocalProperties.FinitePresentation
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Group.IntegralConvolution
/- Adapted openai/math@0364b3e06d1c3b91010358658966a9ae79491f15 BSD, Apache-2.0.
Revised proofs, terms, names and dependencies. Source and licence in Bsd386Dispersion.
-/
noncomputable section
section
open CategoryTheory
namespace CurveBSD
open CategoryTheory Preadditive Limits
namespace BSD.Common.GS
variable {R S:Type} [CommRing R] [CommRing S] {a:R →+* S}
variable (G:GS R)
abbrev tors (n:ℕ):GS R:=ker (n•𝟙 G)
abbrev torsι (n:ℕ):G.tors n ⟶ G:=kerι _
instance (n:ℕ):Mono (G.torsι n):=inferInstanceAs (Mono (kerι (n•𝟙 G)))
variable {G} {m n:ℕ} {H L:GS R}
@[simp] lemma torsι_app (x:(G.tors n).pt a):(G.torsι n).app a x=x.val:=rfl
@[simp] lemma tors_val_nsmul (x:(G.tors n).pt a):n•x.val=0:=x.property
@[simp] lemma tors_nsmul (x:(G.tors n).pt a):n•x=0:=
 Subtype.ext x.property
@[simp] lemma tors_killed (G:GS R) (n:ℕ):n•𝟙 (G.tors n)=0:=
 hom_ext fun _ => tors_nsmul
@[simp] lemma torsι_nsmul (G:GS R) (n:ℕ):n•G.torsι n=0:=
 hom_ext fun _ => tors_val_nsmul
abbrev torsLift (f:G ⟶ H) (hf:n•f=0):G ⟶ H.tors n:=
 kerLift f (by simp [hf])
@[simp] lemma torsLift_ι (f:G ⟶ H) (hf:n•f=0):
  torsLift f hf ≫ H.torsι n=f:=rfl
@[simp] lemma torsLift_ι_assoc (f:G ⟶ H) (hf:n•f=0)
  {BXZ} (BXw:_ ⟶ BXZ):
  torsLift f hf ≫ H.torsι n ≫ BXw=f ≫ BXw:=by
 apply BX.Follow.one
 apply torsLift_ι <;> assumption
abbrev torsMap (n:ℕ) (f:G ⟶ H):G.tors n ⟶ H.tors n:=
 torsLift (G.torsι n ≫ f) (by simp [← nsmul_comp])
lemma torsMap_ι (n:ℕ) (f:G ⟶ H):
  torsMap n f ≫ H.torsι n=G.torsι n ≫ f:=rfl
lemma torsMap_ι_assoc (n:ℕ) (f:G ⟶ H)
  {BXZ} (BXw:_ ⟶ BXZ):
  torsMap n f ≫ H.torsι n ≫ BXw=G.torsι n ≫ f ≫ BXw:=by
 apply BX.Follow.two
 apply torsMap_ι <;> assumption
@[simp] lemma torsMap_app (f:G ⟶ H) (x:(G.tors n).pt a):
  ((torsMap n f).app a x).val=f.app a x.val:=rfl
@[simp] lemma torsMap_id (G:GS R) (n:ℕ):torsMap n (𝟙 G)=𝟙 _:=rfl
lemma torsMap_comp (n:ℕ) (f:G ⟶ H) (g:H ⟶ L):
  torsMap n (f ≫ g)=torsMap n f ≫ torsMap n g:=rfl
lemma torsMap_comp_assoc (n:ℕ) (f:G ⟶ H) (g:H ⟶ L)
  {BXZ} (BXw:_ ⟶ BXZ):
  torsMap n (f ≫ g) ≫ BXw=torsMap n f ≫ torsMap n g ≫ BXw:=by
 symm
 apply BX.Follow.one
 symm
 apply torsMap_comp <;> assumption
@[simp] lemma torsMap_add (n:ℕ) (f g:G ⟶ H):
  torsMap n (f+g)=torsMap n f+torsMap n g:=rfl
@[simp] lemma torsMap_zero (G H:GS R) (n:ℕ):
  torsMap n (0:G ⟶ H)=0:=rfl
instance (n:ℕ) (f:G ⟶ H) [Mono f]:Mono (torsMap n f):=
 have:Mono (torsMap n f ≫ H.torsι n):=by rw [torsMap_ι]; infer_instance
 mono_of_mono _ (H.torsι n)
abbrev torsFunctor (R:Type) [CommRing R] (n:ℕ):GS R ⥤ GS R where
 obj G:=G.tors n
 map:=torsMap n
 map_id G:=torsMap_id G n
 map_comp:=torsMap_comp n
instance (R:Type) [CommRing R] (n:ℕ):(torsFunctor R n).Additive where
 map_add:=torsMap_add n _ _
instance (n:ℕ) (f:G ⟶ H) [IsIso f]:IsIso (torsMap n f):=
 CategoryTheory.Functor.map_isIso (torsFunctor R n) f
variable {k:ℕ}
abbrev torsIncl (G:GS R) (h:m∣n):G.tors m ⟶ G.tors n:=
 torsLift (G.torsι m) (by obtain ⟨k,rfl⟩:=h; rw [mul_comm,mul_smul]; simp)
@[simp] lemma torsIncl_app (h:m∣n) (x:(G.tors m).pt a):
  ((G.torsIncl h).app a x).val=x.val:=rfl
@[simp] lemma torsIncl_ι (G:GS R) (h:m∣n):
  G.torsIncl h ≫ G.torsι n=G.torsι m:=rfl
@[simp] lemma torsIncl_ι_assoc (G:GS R) (h:m∣n)
  {BXZ} (BXw:_ ⟶ BXZ):
  G.torsIncl h ≫ G.torsι n ≫ BXw=G.torsι m ≫ BXw:=by
 apply BX.Follow.one
 apply torsIncl_ι <;> assumption
@[simp] lemma torsIncl_trans (G:GS R) (h:m∣n) (h':n∣k):
  G.torsIncl h ≫ G.torsIncl h'=G.torsIncl (h.trans h'):=rfl
@[simp] lemma torsIncl_trans_assoc (G:GS R) (h:m∣n) (h':n∣k)
  {BXZ} (BXw:_ ⟶ BXZ):
  G.torsIncl h ≫ G.torsIncl h' ≫ BXw=G.torsIncl (h.trans h') ≫ BXw:=by
 apply BX.Follow.one
 apply torsIncl_trans <;> assumption
instance (G:GS R) (h:m∣n):Mono (G.torsIncl h):=
 have:Mono (G.torsIncl h ≫ G.torsι n):=by rw [torsIncl_ι]; infer_instance
 mono_of_mono _ (G.torsι n)
lemma torsIncl_map (h:m∣n) (f:G ⟶ H):
  G.torsIncl h ≫ torsMap n f=torsMap m f ≫ H.torsIncl h:=rfl
lemma torsIncl_map_assoc (h:m∣n) (f:G ⟶ H)
  {BXZ} (BXw:_ ⟶ BXZ):
  G.torsIncl h ≫ torsMap n f ≫ BXw=torsMap m f ≫ H.torsIncl h ≫ BXw:=by
 apply BX.Follow.two
 apply torsIncl_map <;> assumption
abbrev torsMul (G:GS R) (k:ℕ) (h:m∣n*k):G.tors m ⟶ G.tors n:=
 torsLift (k•G.torsι m) (by obtain ⟨e,he⟩:=h; rw [← mul_smul,he,mul_comm,mul_smul]; simp)
@[simp] lemma torsMul_ι (G:GS R) (h:m∣n*k):
  G.torsMul k h ≫ G.torsι n=k•G.torsι m:=rfl
@[simp] lemma torsMul_ι_assoc (G:GS R) (h:m∣n*k)
  {BXZ} (BXw:_ ⟶ BXZ):
  G.torsMul k h ≫ G.torsι n ≫ BXw=(k•G.torsι m) ≫ BXw:=by
 apply BX.Follow.one
 apply torsMul_ι <;> assumption
@[simp] lemma torsMul_app (h:m∣n*k) (x:(G.tors m).pt a):
  ((G.torsMul k h).app a x).val=k•x.val:=rfl
lemma torsMul_map (h:m∣n*k) (f:G ⟶ H):
  G.torsMul k h ≫ torsMap n f=torsMap m f ≫ H.torsMul k h:=
 (cancel_mono (H.torsι n)).mp (by simp [torsMap_ι])
lemma torsMul_map_assoc (h:m∣n*k) (f:G ⟶ H)
  {BXZ} (BXw:_ ⟶ BXZ):
  G.torsMul k h ≫ torsMap n f ≫ BXw=torsMap m f ≫ H.torsMul k h ≫ BXw:=by
 apply BX.Follow.two
 apply torsMul_map <;> assumption
lemma torsIncl_mul (G:GS R) (h:m∣n) (e:n∣m*k):
  G.torsIncl h ≫ G.torsMul k e=k•𝟙 _:=
 (cancel_mono (G.torsι m)).mp (by simp)
lemma torsIncl_mul_assoc (G:GS R) (h:m∣n) (e:n∣m*k)
  {BXZ} (BXw:_ ⟶ BXZ):
  G.torsIncl h ≫ G.torsMul k e ≫ BXw=(k•𝟙 _) ≫ BXw:=by
 apply BX.Follow.one
 apply torsIncl_mul <;> assumption
lemma torsMul_incl (G:GS R) (e:n∣m*k) (h:m∣n):
  G.torsMul k e ≫ G.torsIncl h=k•𝟙 _:=
 (cancel_mono (G.torsι n)).mp (by simp)
lemma torsMul_incl_assoc (G:GS R) (e:n∣m*k) (h:m∣n)
  {BXZ} (BXw:_ ⟶ BXZ):
  G.torsMul k e ≫ G.torsIncl h ≫ BXw=(k•𝟙 _) ≫ BXw:=by
 apply BX.Follow.one
 apply torsMul_incl <;> assumption
abbrev torsKerIso (n:ℕ) (f:G ⟶ H):(ker f).tors n ≅ ker (torsMap n f) where
 hom:=kerLift (torsMap n (kerι f)) (by rw [← torsMap_comp]; simp)
 inv:=torsLift
  (kerLift (kerι (torsMap n f) ≫ G.torsι n)
   (by rw [Category.assoc, ← torsMap_ι, ← Category.assoc,kerι_comp,zero_comp]))
  ((cancel_mono (kerι f)).mp (by rw [nsmul_comp,kerLift_ι, ← comp_nsmul]; simp))
 hom_inv_id:=rfl
 inv_hom_id:=rfl
@[simp] lemma torsKerIso_ι (n:ℕ) (f:G ⟶ H):
  (torsKerIso n f).hom ≫ kerι (torsMap n f)=torsMap n (kerι f):=rfl
@[simp] lemma torsKerIso_ι_assoc (n:ℕ) (f:G ⟶ H)
  {BXZ} (BXw:_ ⟶ BXZ):
  (torsKerIso n f).hom ≫ kerι (torsMap n f) ≫ BXw=torsMap n (kerι f) ≫ BXw:=by
 apply BX.Follow.one
 apply torsKerIso_ι <;> assumption
abbrev torsProdIso (G H:GS R) (n:ℕ):
  (G.prod H).tors n ≅ (G.tors n).prod (H.tors n) where
 hom:=prodLift (torsMap n (prodFst G H)) (torsMap n (prodSnd G H))
 inv:=torsLift (prodMap (G.torsι n) (H.torsι n)) (hom_ext fun _ x =>
  Prod.ext x.1.property x.2.property)
 hom_inv_id:=rfl
 inv_hom_id:=rfl
@[simp] lemma torsProdIso_hom_app (x:((G.prod H).tors n).pt a):
  (torsProdIso G H n).hom.app a x =
   (⟨x.val.1,(torsMap n (prodFst G H)).app a x |>.property⟩,
    ⟨x.val.2,(torsMap n (prodSnd G H)).app a x |>.property⟩):=rfl
@[simp] lemma torsProdIso_inv_app (x:((G.tors n).prod (H.tors n)).pt a):
  ((torsProdIso G H n).inv.app a x).val=(x.1.val,x.2.val):=rfl
end BSD.Common.GS
end CurveBSD
end
section
open CategoryTheory
namespace CurveBSD
open AlgebraicGeometry CategoryTheory
namespace BSD.Common
variable {R A B C:Type} [CommRing R] [CommRing A] [CommRing B] [CommRing C]
 {p:A →+* B} {f:R →+* A} {g:R →+* B}
 {M:Type} [AddCommGroup M] [Module A M] [Module Aᵐᵒᵖ M] [IsCentralScalar A M]
structure SqZero (p:A →+* B):Prop where
 surj:Function.Surjective p
 sq {x y}:p x=0 → p y=0 → x*y=0
namespace SqZero
lemma nilSurj (h:SqZero p):NilSurj p where
 surj:=h.surj
 nil hx:=⟨2,(pow_two _).trans (h.sq hx hx)⟩
lemma ker_sq (h:SqZero p):RingHom.ker p^2=⊥:=by
 rw [pow_two, ← le_bot_iff,Ideal.mul_le]
 exact fun _ hx _ hy => h.sq hx hy
lemma quotient (I:Ideal A) (hI:I^2=⊥):SqZero (Ideal.Quotient.mk I) where
 surj:=Ideal.Quotient.mk_surjective
 sq {x y} hx hy:=by
  rw [← Ideal.mem_bot, ← hI,pow_two]
  exact Ideal.mul_mem_mul (Ideal.Quotient.eq_zero_iff_mem.mp hx)
   (Ideal.Quotient.eq_zero_iff_mem.mp hy)
variable (A M) in
lemma proj:SqZero (SplitSq.proj A M):=
 ⟨(SplitSq.nilSurj_proj _ _).surj,SplitSq.sq_proj⟩
open BasicLoc
lemma locMap (h:SqZero p) {s:A} {t:B} (e:p s=t):SqZero (map p e):=by
 refine ⟨(BasicLoc.nilSurj h.nilSurj e).surj, ?_⟩
 have aux {x} (hx:map p e x=0):
   ∃ n:ℕ, ∃ a,loc s a=x*loc s s^n∧p a=0:=by
  obtain ⟨n,a,ha⟩:=IsLocalization.Away.surj s x
  have:loc t (p a)=loc t 0:=by
   rw [← map_loc e, ← ha,map_mul,hx,zero_mul,map_zero]
  obtain ⟨m,hm⟩:=IsLocalization.Away.exists_of_eq t this
  exact ⟨n+m,s^m*a,
   by rw [pow_add, ← mul_assoc,ha,map_mul,map_pow,mul_comm],
   by rw [map_mul,map_pow,e,hm,mul_zero]⟩
 intro x y hx hy
 obtain ⟨n,a,ha,ha'⟩:=aux hx
 obtain ⟨m,b,hb,hb'⟩:=aux hy
 apply ((unit s).pow (n+m)).mul_left_eq_zero.mp
 rw [pow_add,mul_mul_mul_comm, ← ha, ← hb, ← map_mul,h.sq ha' hb',map_zero]
end SqZero
namespace SplitSq
variable {I:Ideal A}
def realize (hI:I^2=⊥):TrivSqZeroExt A I →+* A where
 toFun x:=x.fst+(x.snd:A)
 map_one':=by simp
 map_zero':=by simp
 map_add' _ _:=by simp; abel
 map_mul' x y:=by
  have h:(x.snd:A)*y.snd=0:=by
   rw [← Ideal.mem_bot, ← hI,pow_two]
   exact Ideal.mul_mem_mul x.snd.property y.snd.property
  simp [op_smul_eq_smul,add_mul,mul_add,h]
  ring
lemma realize_apply (hI:I^2=⊥) (x):
  realize hI x=x.fst+(x.snd:A):=rfl
lemma realize_incl (hI:I^2=⊥) (f:R →+* A):
  (realize hI).comp ((incl A I).comp f)=f:=
 RingHom.ext fun _ => add_zero _
lemma setPullback_realize (hI:I^2=⊥) (h:RingHom.ker p=I):
  SetPullback (proj A I) (realize hI) p p:=by
 subst I
 constructor
 · intro x
   rw [realize_apply,map_add,show p x.snd=0 from x.snd.property,add_zero]
   rfl
 · intro x y e k
   change x.fst=y.fst at e
   rw [realize_apply,realize_apply,e] at k
   exact TrivSqZeroExt.ext e (Subtype.ext (add_left_cancel k))
 · intro x y e
   exact ⟨⟨x,y-x,by rw [RingHom.mem_ker,map_sub,e,sub_self]⟩,rfl,add_sub_cancel ..⟩
end SplitSq
namespace Sch
variable {X Y:Sch R}
namespace Split
variable {I:Ideal A} {x:X.pt f}
def realize (hI:I^2=⊥) (v:X.Split x I):X.pt f:=
 X.map _ (SplitSq.realize_incl hI f) v.val
@[simp]
lemma realize_zero (hI:I^2=⊥):
  realize hI (0:X.Split x I)=x:=by
 rw [realize,zero_val]
 exact (X.map_map_eq (hij:=show (RingHom.id A).comp f=f from rfl)
  (SplitSq.realize_incl hI (.id A)) _).trans (X.map_id _)
lemma app_realize (hI:I^2=⊥) (u:X ⟶ Y)
  {y:Y.pt f} (e:u.app f x=y) (v:X.Split x I):
  u.app f (realize hI v)=realize hI (u.splitTo e I v):=
 u.naturality _ (SplitSq.realize_incl hI f) _
lemma realize_injective (hI:I^2=⊥):Function.Injective (realize (x:=x) hI):=by
 have sq:=Sch.setPullback (X:=X) (SplitSq.setPullback_realize hI
  (Ideal.mk_ker ..)) (SqZero.quotient I hI).nilSurj
  (a:=f) rfl (SplitSq.realize_incl hI f) rfl rfl
 exact fun v w e => ext (sq.ext (v.reduce.trans w.reduce.symm) e)
lemma range_realize (hI:I^2=⊥) (h:SqZero p) (h':RingHom.ker p=I)
  (hp:p.comp f=g) (y:X.pt f):
  y∈Set.range (realize (x:=x) hI) ↔ X.map p hp y=X.map p hp x:=by
 have sq:=Sch.setPullback (X:=X) (SplitSq.setPullback_realize hI h')
  h.nilSurj (a:=f) rfl (SplitSq.realize_incl hI f) hp hp
 constructor
 · rintro ⟨v,rfl⟩
   have e:=sq.comm v.val
   rw [v.reduce] at e
   exact e.symm
 · intro e
   obtain ⟨v,hv,k⟩:=sq.lift x y e.symm
   exact ⟨⟨v,hv⟩,k⟩
lemma reduce_realize (hI:I^2=⊥) (h:SqZero p) (h':RingHom.ker p=I)
  (hp:p.comp f=g) (v:X.Split x I):
  X.map p hp (realize hI v)=X.map p hp x:=
 (range_realize hI h h' hp _).mp ⟨v,rfl⟩
lemma map_realize (hI:I^2=⊥) {J:Ideal B} (hJ:J^2=⊥)
  (i:A →+* B) (hi:i.comp f=g)
  {y:X.pt g} (h:X.map i hi x=y) (L:I →ₛₗ[i] J)
  (hL : ∀ m,(L m:B)=i m) (v:X.Split x I):
  X.map i hi (realize hI v)=realize hJ (map i hi h L v):=by
 rw [realize,realize,map_val,X.map_map,X.map_map]
 apply X.map_congr
 ext
 simp [SplitSq.realize_apply,hL]
end Split
end Sch
lemma SqZero.smooth_lift (h:SqZero p) {r:R →+* C} (hr:r.Smooth)
  (f:R →+* A) (k:C →+* B) (e:k.comp r=p.comp f):
  ∃ l:C →+* A,l.comp r=f∧p.comp l=k:=by
 let:=r.toAlgebra
 let:=f.toAlgebra
 let:=(p.comp f).toAlgebra
 have:Algebra.Smooth R C:=hr
 let k':C →ₐ[R] B:=⟨k,RingHom.congr_fun e⟩
 let p':A →ₐ[R] B:=⟨p,fun _ => rfl⟩
 let l:=Algebra.FormallySmooth.liftOfSurjective k' p' h.surj ⟨2,h.ker_sq⟩
 exact ⟨l.toRingHom,l.comp_algebraMap,
  RingHom.ext (Algebra.FormallySmooth.liftOfSurjective_apply k' p' h.surj ⟨2,h.ker_sq⟩)⟩
namespace Sch
variable {X Y:Sch R} {u:X ⟶ Y}
namespace AffChart
lemma exists_lift_sq (c:X.AffChart) (hc:c.a.Smooth)
  (h:SqZero p) (hp:p.comp f=g)
  (x:X.pt g) (hx:c.contains x):
  ∃ z:X.pt f,X.map p hp z=x:=by
 obtain ⟨k,hk,rfl⟩:=c.exists_lift hx
 obtain ⟨l,hl,e⟩:=h.smooth_lift hc f k (hk.trans hp.symm)
 exact ⟨X.map l hl c.pt,X.map_map_eq e _⟩
lemma MapsTo.exists_lift_sq {c:X.AffChart} {d:Y.AffChart}
  (hcd:c.MapsTo u d) (hs:hcd.map.Smooth)
  (h:SqZero p) (hp:p.comp f=g)
  (x:X.pt g) (y:Y.pt f) (hx:c.contains x) (e:u.app g x=Y.map p hp y):
  ∃ z:X.pt f,X.map p hp z=x∧u.app f z=y:=by
 have hy:=d.contains_of_nilSurj h.nilSurj hp y (e ▸ hcd.contains hx)
 obtain ⟨k,hk,rfl⟩:=c.exists_lift hx
 obtain ⟨i,hi,rfl⟩:=d.exists_lift hy
 rw [u.naturality, ← hcd.app_pt,Y.map_map,Y.map_map] at e
 obtain ⟨l,hl,eq⟩:=h.smooth_lift hs i k (d.map_inj e)
 have he:l.comp c.a=f:=by rw [← hcd.triangle, ← RingHom.comp_assoc,hl,hi]
 refine ⟨X.map l he c.pt,X.map_map_eq eq _, ?_⟩
 rw [u.naturality, ← hcd.app_pt]
 exact Y.map_map_eq hl _
end AffChart
lemma exists_pair_charts (u:X ⟶ Y) (x:X.scheme.left):
  ∃ (c:X.AffChart) (d:Y.AffChart),x∈c.opens∧c.MapsTo u d:=by
 obtain ⟨d,hd⟩:=Y.exists_affChart (u.scheme.left x)
 obtain ⟨c,hc,h⟩:=exists_affChart_le (p:=x) (V:=u.scheme.left ⁻¹ᵁ d.opens) hd
 exact ⟨c,d,hc,(c.mapsTo_iff u d).mpr h⟩
open BasicLoc
lemma exists_affChart_nilSurj (h:NilSurj p) (x:X.pt g)
  (P:X.AffChart → Prop) (hP : ∀ x:X.scheme.left, ∃ c,x∈c.opens∧P c)
  (m:PrimeSpectrum A):
  ∃ s,s∉m.asIdeal ∧ ∃ c:X.AffChart,c.contains (X.atLoc (p s) x)∧P c:=by
 obtain ⟨m,rfl⟩:=h.spec m
 obtain ⟨c,hm,hc⟩:=hP (X.probe x m)
 obtain ⟨t,ht,hx⟩:=c.exists_contains_atLoc x m hm
 obtain ⟨s,rfl⟩:=h.surj t
 exact ⟨s,ht,c,hx,hc⟩
lemma exists_local_lift_sq [Smooth X.scheme.hom]
  (h:SqZero p) (hp:p.comp f=g) (x:X.pt g) (m:PrimeSpectrum A):
  ∃ s,s∉m.asIdeal ∧ ∃ z:X.pt ((loc s).comp f),
   X.map _ (mapBase_loc rfl hp) z=X.atLoc (p s) x:=by
 obtain ⟨s,hs,c,hc,-⟩:=exists_affChart_nilSurj h.nilSurj x (fun _ => True)
  (by simpa using X.exists_affChart) m
 exact ⟨s,hs,c.exists_lift_sq c.smooth (h.locMap rfl) (mapBase_loc rfl hp) _ hc⟩
namespace NatHom
variable (u)
lemma exists_local_lift_sq [hu:Smooth u.scheme.left]
  (h:SqZero p) (hp:p.comp f=g)
  (x:X.pt g) (y:Y.pt f) (e:u.app g x=Y.map p hp y)
  (m:PrimeSpectrum A):
  ∃ (s:A) (_:s∉m.asIdeal) (z:X.pt ((loc s).comp f)),
   X.map _ (mapBase_loc rfl hp) z=X.atLoc (p s) x∧u.app _ z=Y.atLoc s y:=by
 obtain ⟨s,hs,c,hc,d,hcd⟩:=exists_affChart_nilSurj h.nilSurj x (fun c => ∃ d,c.MapsTo u d)
  (by simpa only [exists_and_left] using exists_pair_charts u) m
 refine ⟨s,hs,hcd.exists_lift_sq (hcd.ringProp (@Smooth) hu) (h.locMap rfl)
  (mapBase_loc rfl hp) _ _ hc ?_⟩
 rw [map_atLoc _ hp, ← e]
 exact u.naturality _ _ _
open Limits in
lemma ext_nilSurj [FormallyUnramified u.scheme.left] [LocallyOfFiniteType u.scheme.left]
  (h:NilSurj p) (hp:p.comp f=g) {x x':X.pt f}
  (h₁:X.map p hp x=X.map p hp x') (h₂:u.app f x=u.app f x'):x=x':=by
 let d:=pullback.diagonal u.scheme.left
 have:IsOpenImmersion d:=by unfold d; infer_instance
 have e:X.probe x ≫ u.scheme.left=X.probe x' ≫ u.scheme.left:=by
  rw [← probe_app, ← probe_app,h₂]
 let k:=pullback.lift _ _ e
 have he:spMap p ≫ k=X.probe (X.map p hp x) ≫ d:=by
  apply pullback.hom_ext
  · simp [k,d,probe_map]
  · rw [h₁]; simp [k,d,probe_map]
 have hh:Set.range k⊆Set.range d:=by
  rintro _ ⟨a,rfl⟩
  obtain ⟨a,rfl⟩:=h.spec a
  change k (spMap p a)∈_
  rw [← Scheme.Hom.comp_apply (spMap p) k a,he]
  exact ⟨_,rfl⟩
 apply X.probe_injective
 refine (pullback.lift_fst _ _ e).symm.trans (Eq.trans ?_ (pullback.lift_snd _ _ e))
 change k ≫ pullback.fst _ _=k ≫ pullback.snd _ _
 rw [← IsOpenImmersion.lift_fac d k hh,Category.assoc,Category.assoc]
 unfold d
 rw [pullback.diagonal_fst,pullback.diagonal_snd]
lemma etale_setPullback [Etale u.scheme.left]
  (h:SqZero p) (hp:p.comp f=g):
  SetPullback (X.map p hp) (u.app f) (u.app g) (Y.map p hp) where
 comm:=u.naturality _ _
 ext:=u.ext_nilSurj h.nilSurj hp
 lift x y e:=by
  choose s hs z hz using u.exists_local_lift_sq h hp x y e
  have cov:BasicCover s:=fun m => ⟨m,hs m⟩
  obtain ⟨z',hz'⟩:=glue_loc cov z (by
   intro m n
   apply u.ext_nilSurj (h.locMap rfl).nilSurj (mapBase_loc rfl hp)
   · rw [map_res_loc rfl _ _ (map_dvd p (dvd_mul_right _ _)) hp,
      map_res_loc rfl _ _ (map_dvd p (dvd_mul_left _ _)) hp,
      (hz m).1,(hz n).1,res_atLoc,res_atLoc]
   · rw [u.naturality,u.naturality,(hz m).2,(hz n).2,res_atLoc,res_atLoc])
  refine ⟨z',ext_loc (cov.map p) (fun m => ?_),ext_loc cov (fun m => ?_)⟩
  · rw [← map_atLoc rfl,hz',(hz m).1]
  · exact (u.naturality (loc (s m)) rfl z').symm.trans
     ((congrArg _ (hz' m)).trans (hz m).2)
variable (M) in
lemma bijective_splitTo [Etale u.scheme.left] {x:X.pt f} {y:Y.pt f}
  (e:u.app f x=y):Function.Bijective (u.splitTo e M):=by
 have sq:=u.etale_setPullback (f:=(SplitSq.incl A M).comp f) (g:=f) (SqZero.proj A M) rfl
 constructor
 · intro v w k
   have t:=congrArg Split.val k
   exact Split.ext (sq.ext (v.reduce.trans w.reduce.symm) t)
 · intro v
   obtain ⟨z,h,k⟩:=sq.lift x v.val (e.trans v.reduce.symm)
   exact ⟨⟨z,h⟩,Split.ext k⟩
variable (M) in
lemma bijective_split [Etale u.scheme.left] (x:X.pt f):Function.Bijective (u.split x M):=
 u.bijective_splitTo M rfl
lemma bijective_tangent [Etale u.scheme.left] (x:X.pt f):
  Function.Bijective (u.tangent x):=
 u.bijective_split A x
end NatHom
end Sch
end BSD.Common
end CurveBSD
end
section
open CategoryTheory
namespace CurveBSD
open AlgebraicGeometry CategoryTheory
namespace BSD.Common.Sch
variable {R A B:Type} [CommRing R] [CommRing A] [CommRing B]
 {X Y:Sch R} {f:R →+* A} {g:R →+* B}
 {ι:Type}
 {M:Type} [AddCommGroup M] [Module A M] [Module Aᵐᵒᵖ M] [IsCentralScalar A M]
 {N:Type} [AddCommGroup N] [Module A N] [Module Aᵐᵒᵖ N] [IsCentralScalar A N]
 {Q:Type} [AddCommGroup Q] [Module B Q] [Module Bᵐᵒᵖ Q] [IsCentralScalar B Q]
namespace AffineSpace
variable {x:(affineSpace R ι).pt f}
def d (v:(affineSpace R ι).Split x M) (j:ι):M:=
 (v.val j).snd
def splitEquiv (x:(affineSpace R ι).pt f) (M:Type) [AddCommGroup M]
  [Module A M] [Module Aᵐᵒᵖ M] [IsCentralScalar A M]:
  (affineSpace R ι).Split x M ≃ₗ[A] (ι → M) where
 toFun:=d
 invFun t:=⟨fun j => ⟨x j,t j⟩,rfl⟩
 left_inv v:=Split.ext (funext fun j =>
  TrivSqZeroExt.ext (congrFun v.reduce.symm j) rfl)
 right_inv _:=rfl
 map_add' u v:=by
  obtain ⟨w,rfl,rfl⟩:=Split.exists_pair u v
  rw [← Split.post_add_coeff]
  rfl
 map_smul' _ _:=rfl
end AffineSpace
namespace AffChart
variable (c:X.AffChart) {x:X.pt f} {y:X.pt g}
lemma contains_split (hx:c.contains x) (v:X.Split x M):
  c.contains v.val:=
 c.contains_of_nilSurj (SplitSq.nilSurj_proj _ _) (a:=f) rfl _ (v.reduce.symm ▸ hx)
lemma snd_post (hx:c.contains x) (s:c.S) (L:M →ₗ[A] N) (v:X.Split x M):
  (c.coord s (Split.post L v).val).snd=L (c.coord s v.val).snd:=by
 rw [Split.post_val,c.coord_map (c.contains_split hx v)]
 rfl
def dsplit (hx:c.contains x) (s:c.S):X.Split x M →ₗ[A] M where
 toFun v:=(c.coord s v.val).snd
 map_add' u v:=by
  obtain ⟨w,rfl,rfl⟩:=Split.exists_pair u v
  rw [← Split.post_add_coeff,c.snd_post hx,c.snd_post hx,c.snd_post hx]
  rfl
 map_smul' _ _:=by rw [Split.smul_eq_post,c.snd_post hx]; rfl
abbrev dcoord (hx:c.contains x) (s:c.S):X.Tangent x →ₗ[A] A:=
 c.dsplit hx s
lemma dsplit_apply (hx:c.contains x) (s:c.S) (v:X.Split x M):
  c.dsplit hx s v=(c.coord s v.val).snd:=rfl
lemma dsplit_post (hx:c.contains x) (s:c.S)
  (L:M →ₗ[A] N) (v:X.Split x M):
  c.dsplit hx s (Split.post L v)=L (c.dsplit hx s v):=
 c.snd_post hx s L v
lemma dsplit_map (hx:c.contains x) (hy:c.contains y) (s:c.S)
  (i:A →+* B) (hi:i.comp f=g) (h:X.map i hi x=y)
  (L:M →ₛₗ[i] Q) (v:X.Split x M):
  c.dsplit hy s (Split.map i hi h L v)=L (c.dsplit hx s v):=by
 rw [dsplit_apply,Split.map_val,c.coord_map (c.contains_split hx v)]
 rfl
lemma dcoord_map (hx:c.contains x) (hy:c.contains y) (s:c.S)
  (i:A →+* B) (hi:i.comp f=g) (h:X.map i hi x=y)
  (v:X.Tangent x):
  c.dcoord hy s (X.tangentMap i hi h v)=i (c.dcoord hx s v):=
 c.dsplit_map hx hy s i hi h i.toSemilinearMap v
lemma MapsTo.dsplit_splitTo {c:X.AffChart} {u:X ⟶ Y} {d:Y.AffChart} (h:c.MapsTo u d)
  {z:Y.pt f} (e:u.app f x=z) (hx:c.contains x) (hz:d.contains z)
  (s:d.S) (v:X.Split x M):
  d.dsplit hz s (u.splitTo e M v)=c.dsplit hx (h.map s) v:=
 congrArg TrivSqZeroExt.snd (h.coord (c.contains_split hx v) s)
def dcoords (hx:c.contains x) (t:ι → c.S):X.Split x M →ₗ[A] (ι → M):=
 LinearMap.pi fun j => c.dsplit hx (t j)
lemma bijective_dcoords (hx:c.contains x) (t:ι → c.S)
  (het:Etale (c.toAffine t).scheme.left):
  Function.Bijective (c.dcoords (M:=M) hx t):=by
 obtain ⟨x,rfl⟩:=(c.contains_iff_range x).mp hx
 have e:c.dcoords hx t∘c.hom.split x M =
   AffineSpace.splitEquiv _ M∘(c.toAffine t).split x M:=by
  ext v j
  exact congrArg TrivSqZeroExt.snd (c.coord_app (t j) v.val)
 exact (Function.Bijective.of_comp_iff _ (c.hom.bijective_split M x)).mp
  (e.symm ▸ (AffineSpace.splitEquiv _ M).bijective.comp ((c.toAffine t).bijective_split M x))
def etaleEquiv (hx:c.contains x) (t:ι → c.S) (het:Etale (c.toAffine t).scheme.left)
  (M:Type) [AddCommGroup M] [Module A M] [Module Aᵐᵒᵖ M] [IsCentralScalar A M]:
  X.Split x M ≃ₗ[A] (ι → M):=
 LinearEquiv.ofBijective _ (c.bijective_dcoords hx t het)
lemma etaleEquiv_apply (hx:c.contains x) (t:ι → c.S) (het:Etale (c.toAffine t).scheme.left)
  (v:X.Split x M) (j:ι):
  c.etaleEquiv hx t het M v j=c.dsplit hx (t j) v:=rfl
lemma finrank_tangent [Nontrivial A] [Finite ι] (hx:c.contains x) (t:ι → c.S)
  (het:Etale (c.toAffine t).scheme.left):
  Module.finrank A (X.Tangent x)=Nat.card ι:=by
 let:=Fintype.ofFinite ι
 exact (c.etaleEquiv hx t het A).finrank_eq.trans (by simp [Nat.card_eq_fintype_card])
end AffChart
variable {n:ℕ}
lemma finrank_tangent (X:Sch R) (n:ℕ)
  [SmoothOfRelativeDimension n X.scheme.hom] [IsLocalRing A] (x:X.pt f):
  Module.finrank A (X.Tangent x)=n:=by
 obtain ⟨c,t,hx,het⟩:=X.exists_etale_chart_dim n x
 exact (c.finrank_tangent hx t het).trans (by simp)
variable {K:Type} [Field K]
end BSD.Common.Sch
end CurveBSD
end
section
open CategoryTheory
namespace CurveBSD
open AlgebraicGeometry CategoryTheory TensorProduct
namespace BSD.Common.Sch
variable {R A B:Type} [CommRing R] [CommRing A] [CommRing B]
 {X:Sch R} {f:R →+* A} {g:R →+* B}
 {M:Type} [AddCommGroup M] [Module A M] [Module Aᵐᵒᵖ M] [IsCentralScalar A M]
 {N:Type} [AddCommGroup N] [Module A N] [Module Aᵐᵒᵖ N] [IsCentralScalar A N]
section Localization
namespace Split
section
variable (s:A) (L:M →ₗ[A] N) [IsLocalizedModule (.powers s) L]
omit [Module Aᵐᵒᵖ M] [IsCentralScalar A M] [Module Aᵐᵒᵖ N] [IsCentralScalar A N] in
include L in
private lemma powBij (n:ℕ):Function.Bijective fun y:N => s^n•y:=
 (Module.End.isUnit_iff _).mp
  (IsLocalizedModule.map_units (S := .powers s) L ⟨s^n,n,rfl⟩)
private def divide (n:ℕ):M →ₗ[A] N:=
 ((LinearEquiv.ofBijective (s^n•LinearMap.id:N →ₗ[A] N) (powBij s L n)).symm.toLinearMap).comp L
omit [Module Aᵐᵒᵖ M] [IsCentralScalar A M] [Module Aᵐᵒᵖ N] [IsCentralScalar A N] in
private lemma smul_divide (n:ℕ) (m:M):s^n•divide s L n m=L m:=by
 let e:=LinearEquiv.ofBijective (s^n•LinearMap.id:N →ₗ[A] N) (powBij s L n)
 exact e.apply_symm_apply (L m)
private abbrev net:RingNet ℕ (TrivSqZeroExt A N) where
 obj _:=TrivSqZeroExt A M
 map {i j} _:=SplitSq.map (s^(j-i)•LinearMap.id)
 ι i:=SplitSq.map (divide s L i)
 map_refl i:=by rw [Nat.sub_self,pow_zero,one_smul]; rfl
 map_trans {i j k} h h':=by
  ext x
  · rfl
  · change s^(k-j)•(s^(j-i)•x.snd)=s^(k-i)•x.snd
    rw [← mul_smul, ← pow_add,show k-j+(j-i)=k-i by omega]
 ι_map {i j} h:=by
  ext x
  · rfl
  · change divide s L j (s^(j-i)•x.snd)=divide s L i x.snd
    apply (powBij s L i).1
    dsimp only
    rw [map_smul, ← mul_smul, ← pow_add,Nat.add_sub_of_le h,smul_divide,smul_divide]
 surj y:=by
  obtain ⟨⟨m,_,i,rfl⟩,hm⟩:=IsLocalizedModule.surj (.powers s) L y.snd
  refine ⟨i,⟨y.fst,m⟩,TrivSqZeroExt.ext rfl ?_⟩
  change divide s L i m=y.snd
  exact (powBij s L i).1 ((smul_divide s L i m).trans hm.symm)
 inj {i x y} h:=by
  have h₁:=congrArg TrivSqZeroExt.fst h
  have h₂:L x.snd=L y.snd:=by
   have k:=congrArg TrivSqZeroExt.snd h
   rw [← smul_divide s L i, ← smul_divide s L i y.snd]
   exact congrArg _ k
  obtain ⟨⟨_,n,rfl⟩,hn⟩:=IsLocalizedModule.exists_of_eq (S := .powers s) h₂
  refine ⟨i+n,Nat.le_add_right .., TrivSqZeroExt.ext h₁ ?_⟩
  rw [Nat.add_sub_cancel_left]
  exact hn
private abbrev netBase (f:R →+* A):
  (net s L).Base ((SplitSq.incl A N).comp f) where
 of _:=(SplitSq.incl A M).comp f
 map_of _:=SplitSq.map_comp rfl _
 ι_of _:=SplitSq.map_comp rfl _
lemma isLocalizedModule_post [LocallyOfFinitePresentation X.scheme.hom] (x:X.pt f):
  IsLocalizedModule (.powers s) (postLinear X x L) where
 map_units:=by
  rintro ⟨_,n,rfl⟩
  apply (Module.End.isUnit_iff _).mpr
  change Function.Bijective (post (x:=x) (s^n•LinearMap.id:N →ₗ[A] N))
  exact bijective_map (x:=x) _ _ (X.map_id _) _ (powBij s L n)
 surj v:=by
  obtain ⟨n,w,e⟩:=(netBase s L f).exists_pt v.val
  have h:=congrArg (X.map (SplitSq.proj A N) (g:=f) rfl) e
  erw [X.map_map,v.reduce] at h
  let w':X.Split x M:=⟨w,h⟩
  have e':post (divide s L n) w'=v:=ext e
  refine ⟨⟨w',s^n,n,rfl⟩, ?_⟩
  change s^n•v=post L w'
  rw [← e', ← post_smul_coeff,show s^n•divide s L n=L from LinearMap.ext (smul_divide s L n)]
 exists_of_eq {v w} h:=by
  have e:post (divide s L 0) v=post (divide s L 0) w:=by
   have e:divide s L 0=L:=LinearMap.ext fun _ => by simpa using smul_divide s L 0 _
   rw [e]; exact h
  have e':=congrArg val e
  obtain ⟨n,_,hn⟩:=(netBase s L f).exists_pt_eq (i:=0) (X:=X) (x:=v.val) (y:=w.val) e'
  exact ⟨⟨s^n,n,rfl⟩,ext hn⟩
end
lemma exists_right (A M:Type) [CommRing A] [AddCommGroup M] [Module A M]:
  ∃ _:Module Aᵐᵒᵖ M,IsCentralScalar A M:=by
 let i:Aᵐᵒᵖ →+* A:=
  { toFun:=MulOpposite.unop,map_zero':=rfl,map_one':=rfl
    map_add':=fun _ _ => rfl,map_mul':=fun _ _ => mul_comm .. }
 let:=Module.compHom M i
 exact ⟨Module.compHom M i,⟨fun _ _ => rfl⟩⟩
variable [Algebra A B] [Module B M] [IsScalarTower A B M] [Module Bᵐᵒᵖ M]
 [IsCentralScalar B M]
 {x:X.pt f} {y:X.pt g}
def towerId (A B M:Type) [CommRing A] [CommRing B] [Algebra A B]
  [AddCommGroup M] [Module A M] [Module B M] [IsScalarTower A B M]:
  M →ₛₗ[algebraMap A B] M:=
 ⟨⟨id,fun _ _ => rfl⟩,fun a m => (IsScalarTower.algebraMap_smul B a m).symm⟩
def extendEquiv (hg:(algebraMap A B).comp f=g) (hy:X.map _ hg x=y):
  X.Split x M ≃ₗ[A] X.Split y M:=
 LinearEquiv.ofBijective
  (show X.Split x M →ₗ[A] X.Split y M from
  { toFun:=map _ hg hy (towerId A B M)
    map_add':=map_add_vec _ _ _ _
    map_smul':=map_smul_vec _ _ _ _ })
  (bijective_map _ hg hy (towerId A B M) Function.bijective_id)
lemma extendEquiv_apply (hg:(algebraMap A B).comp f=g)
  (hy:X.map _ hg x=y) (v:X.Split x M):
  extendEquiv hg hy v=map _ hg hy (towerId A B M) v:=rfl
end Split
variable [Algebra A B] {x:X.pt f} {y:X.pt g}
def tangentExtend (X:Sch R) {x:X.pt f} {y:X.pt g}
  (hg:(algebraMap A B).comp f=g) (hy:X.map _ hg x=y):
  X.Tangent x →ₗ[A] X.Tangent y where
 toFun:=X.tangentMap _ hg hy
 map_add':=map_add _
 map_smul':=(X.tangentMap _ hg hy).map_smulₛₗ
variable (hg:(algebraMap A B).comp f=g) (hy:X.map _ hg x=y)
lemma tangentExtend_factor [Module Aᵐᵒᵖ B] [IsCentralScalar A B]:
  X.tangentExtend hg hy=(Split.extendEquiv hg hy).toLinearMap.comp
   (Split.postLinear X x (Algebra.linearMap A B)):=by
 refine LinearMap.ext fun v => Eq.symm ?_
 exact Split.map_post _ hg hy (Split.towerId A B B) (Algebra.linearMap A B) v
lemma isLocalizedModule_tangentExtend [LocallyOfFinitePresentation X.scheme.hom]
  (s:A) [IsLocalization.Away s B]:
  IsLocalizedModule (.powers s) (X.tangentExtend hg hy):=by
 obtain ⟨_,_⟩:=Split.exists_right A B
 rw [tangentExtend_factor]
 have:=Split.isLocalizedModule_post s (Algebra.linearMap A B) x
 exact IsLocalizedModule.of_linearEquiv _ _ _
end Localization
section Tensor
variable {x:X.pt f}
def tangentTensor (X:Sch R) (x:X.pt f) (M:Type) [AddCommGroup M] [Module A M]
  [Module Aᵐᵒᵖ M] [IsCentralScalar A M]:
  M ⊗[A] X.Tangent x →ₗ[A] X.Split x M:=
 TensorProduct.lift ((Split.postLinear X x).comp (LinearMap.lsmul A M).flip)
lemma tangentTensor_tmul (m:M) (v:X.Tangent x):
  X.tangentTensor x M (m ⊗ₜ v) =
   Split.post (LinearMap.toSpanSingleton A M m) v:=by
 rw [tangentTensor,lift.tmul]
 rfl
lemma tangentTensor_rTensor (L:M →ₗ[A] N) (t:M ⊗[A] X.Tangent x):
  X.tangentTensor x N (L.rTensor _ t)=Split.post L (X.tangentTensor x M t):=by
 induction t with
 | add _ _ h k => simp [h,k]
 | tmul m v =>
   rw [LinearMap.rTensor_tmul,tangentTensor_tmul,tangentTensor_tmul,Split.post_post]
   congr 1
   ext
   simp
variable (M) in
lemma AffChart.bijective_tangentTensor {ι:Type} [Finite ι]
  (c:X.AffChart) (hx:c.contains x) (u:ι → c.S)
  (het:Etale (c.toAffine u).scheme.left):
  Function.Bijective (X.tangentTensor x M):=by
 classical
 let:=Fintype.ofFinite ι
 let e:=TensorProduct.congr (LinearEquiv.refl A M) (c.etaleEquiv hx u het A) ≪≫ₗ
  piScalarRight A A M ι
 suffices (c.etaleEquiv hx u het M)∘X.tangentTensor x M = ⇑e from
  (Function.Bijective.of_comp_iff' (c.etaleEquiv hx u het M).bijective _).mp
   (this.symm ▸ e.bijective)
 funext t
 change c.etaleEquiv hx u het M (X.tangentTensor x M t)=e t
 induction t with
 | add _ _ h k => simp [h,k]
 | tmul m v =>
   ext j
   simp [e,tangentTensor_tmul,etaleEquiv_apply,c.dsplit_post hx]
lemma bijective_tangentTensor_of_extend [Algebra A B] [Module B M] [IsScalarTower A B M]
  [Module Bᵐᵒᵖ M] [IsCentralScalar B M] {y:X.pt g}
  (hg:(algebraMap A B).comp f=g) (hy:X.map _ hg x=y)
  (hbc:IsBaseChange B (X.tangentExtend hg hy))
  (h:Function.Bijective (X.tangentTensor y M)):
  Function.Bijective (X.tangentTensor x M):=by
 let e:=(AlgebraTensorModule.cancelBaseChange A B B M (X.Tangent x)).symm ≪≫ₗ
  TensorProduct.congr (LinearEquiv.refl B M) hbc.equiv
 refine (Function.Bijective.of_comp_iff' (Split.extendEquiv hg hy (M:=M)).bijective _).mp ?_
 suffices Split.extendEquiv hg hy∘X.tangentTensor x M=X.tangentTensor y M∘e from
  this.symm ▸ h.comp e.bijective
 funext t
 change Split.extendEquiv hg hy (X.tangentTensor x M t)=X.tangentTensor y M (e t)
 induction t with
 | add _ _ h k => simp [h,k]
 | tmul m v =>
   have he:e (m ⊗ₜ v)=m ⊗ₜ (Split.map _ hg hy (algebraMap A B).toSemilinearMap v):=by
    simp [e,hbc.equiv_tmul]
    rfl
   rw [he,tangentTensor_tmul,tangentTensor_tmul,Split.extendEquiv_apply,Split.map_post,
    Split.post_map]
   congr 1
   apply LinearMap.ext
   intro a
   exact (IsScalarTower.algebraMap_smul B a m).symm
end Tensor
lemma etale_chart_cover (X:Sch R) [Smooth X.scheme.hom] (x:X.pt f):
  ∃ t:Set A,Ideal.span t=⊤ ∧ ∀ s∈t,
   ∃ (c:X.AffChart) (n:ℕ) (v:Fin n → c.S),
    c.contains (X.atLoc s x)∧Etale (c.toAffine v).scheme.left:=by
 refine ⟨{s | ∃ (c:X.AffChart) (n:ℕ) (v:Fin n → c.S),
    c.contains (X.atLoc s x)∧Etale (c.toAffine v).scheme.left}, ?_,fun _ => id⟩
 by_contra hn
 obtain ⟨p,hp,h⟩:=Ideal.exists_le_maximal _ hn
 let m:PrimeSpectrum A:=⟨p,hp.isPrime⟩
 obtain ⟨K,_,_,y,hy⟩:=exists_support_field (X.probe x m)
 obtain ⟨c,n,v,hc,e⟩:=X.exists_etale_chart y
 rw [c.contains_iff,hy] at hc
 obtain ⟨s,hs,k⟩:=c.exists_contains_atLoc x m hc
 exact hs (h (Ideal.subset_span ⟨c,n,v,k,e⟩))
variable (X) [Smooth X.scheme.hom]
lemma tangent_finitePresentation (x:X.pt f):
  Module.FinitePresentation A (X.Tangent x):=by
 obtain ⟨t,ht,h⟩:=X.etale_chart_cover x
 let L (s:t):X.Tangent x →ₗ[A] X.Tangent (X.atLoc s.1 x):=X.tangentExtend rfl rfl
 have hl (s:t):IsLocalizedModule (.powers s.val) (L s):=
  isLocalizedModule_tangentExtend ..
 apply Module.FinitePresentation.of_localizationSpan' t ht
  (Rₚ:=fun s => Localization.Away s.val) L
 intro s
 obtain ⟨c,n,v,hc,het⟩:=h _ s.property
 exact Module.FinitePresentation.of_equiv (c.etaleEquiv hc v het _).symm
lemma bijective_tangentTensor (x:X.pt f) (M:Type) [AddCommGroup M] [Module A M]
  [Module Aᵐᵒᵖ M] [IsCentralScalar A M]:
  Function.Bijective (X.tangentTensor x M):=by
 obtain ⟨t,ht,h⟩:=X.etale_chart_cover x
 apply bijective_of_localized_span t ht
 rintro ⟨s,hs⟩
 obtain ⟨c,n,v,hc,het⟩:=h _ hs
 let B:=Localization.Away s
 let N:=B ⊗[A] M
 let L:M →ₗ[A] N:=TensorProduct.mk A B M 1
 obtain ⟨_,_⟩:=Split.exists_right A N
 obtain ⟨_,_⟩:=Split.exists_right B N
 let k:X.Tangent x →ₗ[A] X.Tangent (X.atLoc s x):=X.tangentExtend rfl rfl
 have hk:IsLocalizedModule (.powers s) k:=isLocalizedModule_tangentExtend ..
 have ht':Function.Bijective (X.tangentTensor x N):=
  bijective_tangentTensor_of_extend rfl rfl (hk.isBaseChange (.powers s) B k)
   (c.bijective_tangentTensor _ hc v het)
 have:=Split.isLocalizedModule_post s L x
 have:IsLocalizedModule (.powers s) (L.rTensor (X.Tangent x)):=
  IsLocalizedModule.rTensor A _ L
 apply (IsLocalizedModule.map_bijective_iff_localizedModuleMap_bijective
  (L.rTensor _) (Split.postLinear X x L)).mp
 convert ht' using 2
 apply IsLocalizedModule.linearMap_ext (.powers s) (L.rTensor _) (Split.postLinear X x L)
 refine LinearMap.ext fun t => ?_
 rw [LinearMap.comp_apply,IsLocalizedModule.map_apply]
 exact (tangentTensor_rTensor L t).symm
lemma isBaseChange_tangentExtend [Algebra A B] {x:X.pt f} {y:X.pt g}
  (hg:(algebraMap A B).comp f=g) (hy:X.map _ hg x=y):
  IsBaseChange B (X.tangentExtend hg hy):=by
 obtain ⟨_,_⟩:=Split.exists_right A B
 let e:=(X.tangentExtend hg hy).liftBaseChange B
 suffices Function.Bijective e from
  IsBaseChange.of_equiv (LinearEquiv.ofBijective e this) (fun v => by simp [e])
 suffices ⇑e=Split.extendEquiv hg hy∘X.tangentTensor x B by
  rw [this]
  exact (Split.extendEquiv hg hy).bijective.comp (X.bijective_tangentTensor x B)
 funext t
 change e t=Split.extendEquiv hg hy (X.tangentTensor x B t)
 induction t with
 | add _ _ h k => simp [h,k]
 | tmul b v =>
   rw [show e (b ⊗ₜ v)=b•Split.map _ hg hy (algebraMap A B).toSemilinearMap v from
    LinearMap.liftBaseChange_tmul ..]
   rw [tangentTensor_tmul,Split.extendEquiv_apply,Split.map_post,Split.smul_eq_post,
    Split.post_map]
   congr 1
   apply LinearMap.ext
   intro a
   exact (mul_comm _ _).trans (Algebra.smul_def a b).symm
lemma tangent_finite_projective (x:X.pt f):
  Module.Finite A (X.Tangent x)∧Module.Projective A (X.Tangent x):=by
 have:=X.tangent_finitePresentation x
 refine ⟨inferInstance, ?_⟩
 let y (p:Ideal A) [p.IsMaximal]:=
  X.map (algebraMap A (Localization.AtPrime p)) rfl x
 let L (p:Ideal A) [p.IsMaximal]:X.Tangent x →ₗ[A] X.Tangent (y p):=
  X.tangentExtend rfl rfl
 have hl (p:Ideal A) [p.IsMaximal]:IsLocalizedModule p.primeCompl (L p):=
  (isLocalizedModule_iff_isBaseChange _ (Localization.AtPrime p) _).mpr
   (X.isBaseChange_tangentExtend ..)
 apply Module.projective_of_localization_maximal'
  (fun p => Localization.AtPrime p) (fun p => X.Tangent (y p)) L (inst:=hl)
 intro p _
 obtain ⟨c,n,v,hc,het⟩:=X.exists_etale_chart (y p)
 exact Module.Projective.of_equiv (c.etaleEquiv hc v het _).symm
lemma surjective_post (x:X.pt f) (L:M →ₗ[A] N) (h:Function.Surjective L):
  Function.Surjective (Split.post (x:=x) L):=by
 intro v
 obtain ⟨t,rfl⟩:=(X.bijective_tangentTensor _ _).2 v
 obtain ⟨t,rfl⟩:=LinearMap.rTensor_surjective _ h t
 exact ⟨_,(tangentTensor_rTensor L t).symm⟩
lemma surjective_split_map
  {Q:Type} [AddCommGroup Q] [Module B Q] [Module Bᵐᵒᵖ Q] [IsCentralScalar B Q]
  {x:X.pt f} {y:X.pt g} (i:A →+* B) (hi:i.comp f=g)
  (e:X.map i hi x=y) (L:M →ₛₗ[i] Q) (h:Function.Surjective L):
  Function.Surjective (Split.map i hi e L):=by
 let:=Module.compHom Q i
 obtain ⟨_,_⟩:=Split.exists_right A Q
 let l:M →ₗ[A] Q:=
  { toFun:=L,map_add':=map_add _,map_smul':=L.map_smulₛₗ }
 let j:Q →ₛₗ[i] Q:=⟨⟨id,fun _ _ => rfl⟩,fun _ _ => rfl⟩
 intro w
 obtain ⟨w,rfl⟩:=(Split.bijective_map i hi e j Function.bijective_id).2 w
 obtain ⟨v,rfl⟩:=X.surjective_post x l h w
 exact ⟨v,(Split.map_post i hi e j l v).symm⟩
omit [Smooth X.scheme.hom] in
lemma tangentTensor_naturality {Y:Sch R} (u:X ⟶ Y)
  {x:X.pt f} {y:Y.pt f} (e:u.app f x=y) (t:M ⊗[A] X.Tangent x):
  u.splitTo e M (X.tangentTensor x M t) =
   Y.tangentTensor y M ((u.tangentTo e).lTensor M t):=by
 induction t with
 | add _ _ h k => simp [h,k]
 | tmul m v =>
   rw [LinearMap.lTensor_tmul,tangentTensor_tmul,tangentTensor_tmul,u.splitTo_post]
variable {X}
variable (M) in
lemma NatHom.bijective_splitTo_of_tangent {Y:Sch R} [Smooth Y.scheme.hom]
  (u:X ⟶ Y) {x:X.pt f} {y:Y.pt f}
  (e:u.app f x=y) (h:Function.Bijective (u.tangentTo e)):
  Function.Bijective (u.splitTo e M):=by
 apply (Function.Bijective.of_comp_iff _ (X.bijective_tangentTensor x M)).mp
 have he:u.splitTo e M∘X.tangentTensor x M =
   Y.tangentTensor y M∘(u.tangentTo e).lTensor M:=
  funext (X.tangentTensor_naturality u e)
 rw [he]
 exact (Y.bijective_tangentTensor y M).comp ((LinearEquiv.ofBijective _ h).lTensor M).bijective
end BSD.Common.Sch
end CurveBSD
end
section
open Filter
namespace CurveBSD.BSD.H.Row
open Flat Filter Topology Mat
open scoped Classical ENNReal
variable {J K:Type} [Field K] {A B C D:Shape J} {m:Hub J K}
open Plane
namespace Plane
variable (p q:Plane m A) (v w:ℝ)
theorem shift_le_iff : shift v p ≤ q ↔ p ≤ shift (-v) q :=
 ⟨fun h => by simpa using shift_mono (-v) h,fun h => by simpa using shift_mono v h⟩
@[simp] theorem shift_le_shift_iff : shift v p ≤ shift v q ↔ p ≤ q := by
 rw [shift_le_iff]; simp
@[simp] theorem act_cash (a:Mat B A K):
  act (m.cash v•a) p=shift v (act a p):=
 act_smul ..
end Plane
namespace Hub
def Limited (m:Hub J K) (a:Mat A B K):Prop:=
 ∃ v, act a (base m B) ≤ shift v (base m A)
variable {a a':Mat A B K}
lemma OK.limited (h:m.OK a):m.Limited a:=
 ⟨0,by rw [shift_zero,act_base_le]; exact h⟩
lemma bound_iff (v):
  act a (base m B) ≤ shift v (base m A) ↔ m.OK (m.cash (-v) • a) := by
 rw [← act_base_le,act_cash,shift_le_iff,neg_neg]
lemma Limited.tr (h:m.Limited a):m.Limited a.tr:=by
 obtain ⟨v,h⟩:=h
 rw [bound_iff] at h
 exact ⟨v,(bound_iff _).mpr h.tr⟩
lemma Limited.neg (h:m.Limited a):m.Limited (-a):=by simpa [Limited]
lemma Limited.add (h:m.Limited a) (g:m.Limited a'):m.Limited (a+a'):=by
 obtain ⟨v,h⟩:=h
 obtain ⟨w,g⟩:=g
 exact ⟨max v w,(act_add _ _ _).trans <| sup_le
  (h.trans (shift_le _ (le_max_left ..))) (g.trans (shift_le _ (le_max_right ..)))⟩
lemma Limited.sub (h:m.Limited a) (g:m.Limited a'):m.Limited (a-a'):=by
 rw [sub_eq_add_neg]; exact h.add g.neg
lemma Limited.mm (h:m.Limited a) {b:Mat B C K} (g:m.Limited b):
  m.Limited ((Mat.mm a b)):=by
 obtain ⟨v,h⟩:=h
 obtain ⟨w,g⟩:=g
 refine ⟨w+v,?_⟩
 rw [← act_act, ← shift_shift]
 refine (act_mono _ g).trans ?_
 rw [act_shift]; exact shift_mono _ h
lemma Limited.kron (h:m.Limited a) {b:Mat C D K} (g:m.Limited b):
  m.Limited ((Mat.kron a b)):=by
 obtain ⟨v,h⟩:=h
 obtain ⟨w,g⟩:=g
 refine ⟨v+w,?_⟩
 rw [← ten_base,kron_ten]
 exact (ten_le h g).trans_eq (by rw [shift_ten,ten_shift,shift_shift,ten_base])
lemma Limited.smul (h:m.Limited a) {r c} (hr:m.Pays r (fun _ => c)):
  m.Limited (r•a):=by
 obtain ⟨v,h⟩:=h
 exact ⟨c+v,by rw [act_smul,scale_eq_shift _ hr,← shift_shift]; exact shift_mono _ h⟩
lemma Limited.cash (h:m.Limited a) (v):
  m.Limited (m.cash v•a):=h.smul (m.pays_cash _)
variable (m)
lemma limited_zero (A B:Shape J):m.Limited (0:Mat A B K):=(m.ok_zero ..).limited
lemma limited_one (A:Shape J):m.Limited (1:Mat A A K):=(m.ok_one ..).limited
lemma limited_inl (A B:Shape J):m.Limited (inl A B K):=(m.ok_inl ..).limited
lemma limited_inr (A B:Shape J):m.Limited (inr A B K):=(m.ok_inr ..).limited
lemma limited_fst (A B:Shape J):m.Limited (fst A B K):=(m.ok_fst ..).limited
lemma limited_snd (A B:Shape J):m.Limited (snd A B K):=(m.ok_snd ..).limited
variable {m}
lemma Limited.rows (h:m.Limited a) {b:Mat C B K} (g:m.Limited b):
  m.Limited (rows a b):=by
 rw [rows_eq]; exact ((m.limited_inl ..).mm h).add ((m.limited_inr ..).mm g)
lemma Limited.cols (h:m.Limited a) {b:Mat A D K} (g:m.Limited b):
  m.Limited (cols a b):=(h.tr.rows g.tr).tr
lemma Limited.block (h:m.Limited a) {b:Mat A D K} {c:Mat C B K} {d:Mat C D K}
  (g:m.Limited b) (i:m.Limited c) (j:m.Limited d):
  m.Limited (Mat.block a b c d):=
 (h.cols g).rows (i.cols j)
lemma Limited.bidi (h:m.Limited a) {b:Mat C D K} (g:m.Limited b):
  m.Limited (bidi a b):=h.block (m.limited_zero ..) (m.limited_zero ..) g
end Hub
structure Inverts (a:Mat A B K) (b:Mat B A K):Prop where
 ab:(Mat.mm a b)=1
 ba:(Mat.mm b a)=1
variable {a:Mat A B K} {b:Mat B A K}
namespace Inverts
lemma symm (h:Inverts a b):Inverts b a:=⟨h.ba,h.ab⟩
lemma ab_assoc (h:Inverts a b) (x:Mat A C K):
  (Mat.mm a (Mat.mm b x))=x:=by rw [← mm_assoc,h.ab,one_mm]
lemma ba_assoc (h:Inverts a b) (x:Mat B C K):
  (Mat.mm b (Mat.mm a x))=x:=h.symm.ab_assoc x
lemma card_le (h:(Mat.mm a b)=1) (j):A.card j≤B.card j:=by
 rw [Shape.card, ← Matrix.rank_one (R:=K), ← Mat.one_apply, ← h,mm_apply]
 exact (Matrix.rank_mul_le_left ..).trans (Matrix.rank_le_card_width _)
lemma card (h:Inverts a b):A.card=B.card:=
 funext fun j => (card_le h.ab j).antisymm (card_le h.ba j)
lemma size (h:Inverts a b) (g:Lot J):g.size m A=g.size m B:=by
 unfold Lot.size; rw [h.card]
lemma fits (h:Inverts a b) {g} (hb:Lot.Fits g B):g.Fits A:=hb.of_le h.card.le
lemma mm {x:Mat B C K} {y} (h:Inverts a b) (g:Inverts x y):
  Inverts ((Mat.mm a x)) ((Mat.mm y b)):=
 ⟨by rw [mm_assoc,g.ab_assoc,h.ab],by rw [mm_assoc,h.ba_assoc,g.ba]⟩
lemma kron {x:Mat C D K} {y} (h:Inverts a b) (g:Inverts x y):
  Inverts ((Mat.kron a x)) ((Mat.kron b y)):=
 ⟨by rw [kron_mm,h.ab,g.ab,kron_one],by rw [kron_mm,h.ba,g.ba,kron_one]⟩
lemma bidi {x:Mat C D K} {y} (h:Inverts a b) (g:Inverts x y):
  Inverts (bidi a x) (bidi b y):=
 ⟨by rw [bidi_mm,h.ab,g.ab,bidi_one],by rw [bidi_mm,h.ba,g.ba,bidi_one]⟩
lemma tr (h:Inverts a b):Inverts a.tr b.tr:=
 ⟨by rw [← tr_mm,h.ba,tr_one],by rw [← tr_mm,h.ab,tr_one]⟩
lemma act_ab (h:Inverts a b) (p:Plane m A):
  act a (act b p)=p:=by rw [act_act,h.ab,act_one]
lemma act_ba (h:Inverts a b) (p:Plane m B):
  act b (act a p)=p:=h.symm.act_ab p
lemma act_le (h:Inverts a b) (p:Plane m B) (q:Plane m A):
  act a p≤q ↔ p≤act b q:=
 ⟨fun g => (h.act_ba p).ge.trans (act_mono b g),
  fun g => (act_mono a g).trans (h.act_ab q).le⟩
end Inverts
namespace Hub
structure Basis (m:Hub J K) (a:Mat A B K) (b:Mat B A K):Prop extends Inverts a b where
 ha:m.Limited a
 hb:m.Limited b
namespace Basis
lemma symm (h:m.Basis a b):m.Basis b a:=⟨h.toInverts.symm,h.hb,h.ha⟩
lemma mm (h:m.Basis a b) {x:Mat B C K} {y} (g:m.Basis x y):
  m.Basis ((Mat.mm a x)) ((Mat.mm y b)):=
 ⟨h.toInverts.mm g.toInverts,h.ha.mm g.ha,g.hb.mm h.hb⟩
lemma kron (h:m.Basis a b) {x:Mat C D K} {y} (g:m.Basis x y):
  m.Basis ((Mat.kron a x)) ((Mat.kron b y)):=
 ⟨h.toInverts.kron g.toInverts,h.ha.kron g.ha,h.hb.kron g.hb⟩
lemma bidi (h:m.Basis a b) {x:Mat C D K} {y} (g:m.Basis x y):
  m.Basis (bidi a x) (bidi b y):=
 ⟨h.toInverts.bidi g.toInverts,h.ha.bidi g.ha,h.hb.bidi g.hb⟩
lemma tr (h:m.Basis a b):m.Basis a.tr b.tr:=
 ⟨h.toInverts.tr,h.ha.tr,h.hb.tr⟩
end Basis
structure Frame (m:Hub J K) (a:Mat A B K) (b:Mat B A K):Prop extends Inverts a b where
 ha:m.OK a
 hb:m.OK b
namespace Frame
lemma symm (h:m.Frame a b):m.Frame b a:=⟨h.toInverts.symm,h.hb,h.ha⟩
lemma kron (h:m.Frame a b) {x:Mat C D K} {y} (g:m.Frame x y):
  m.Frame ((Mat.kron a x)) ((Mat.kron b y)):=
 ⟨h.toInverts.kron g.toInverts,h.ha.kron g.ha,h.hb.kron g.hb⟩
lemma bidi (h:m.Frame a b) {x:Mat C D K} {y} (g:m.Frame x y):
  m.Frame (bidi a x) (bidi b y):=
 ⟨h.toInverts.bidi g.toInverts,h.ha.bidi g.ha,h.hb.bidi g.hb⟩
lemma tr (h:m.Frame a b):m.Frame a.tr b.tr:=
 ⟨h.toInverts.tr,h.ha.tr,h.hb.tr⟩
end Frame
lemma Frame.basis (h:m.Frame a b):m.Basis a b:=
 ⟨h.toInverts,h.ha.limited,h.hb.limited⟩
lemma Frame.act_base (h:m.Frame a b):act a (base m B)=base m A:=
 le_antisymm ((act_base_le _).mpr h.ha)
  ((h.symm.act_le ..).mp ((act_base_le _).mpr h.hb))
variable (m)
lemma frame_one (A:Shape J):m.Frame (1:Mat A A K) 1:=
 ⟨⟨one_mm _,one_mm _⟩,m.ok_one _,m.ok_one _⟩
lemma frame_mat (e:Reindex B A):m.Frame (e.mat K) (e.symm.mat K):=
 ⟨⟨e.xs,e.sx⟩,m.ok_mat e,m.ok_mat _⟩
variable {m}
lemma basis_scalar (A:Shape J) {r v} (h:m.Pays r (fun _ => v)):
  m.Basis (r•(1:Mat A A K)) (r⁻¹•1):=
 ⟨⟨by rw [smul_mm,one_mm,← mul_smul,h.mul_inv,one_smul],
  by rw [smul_mm,one_mm,← mul_smul,h.inv_mul,one_smul]⟩,
  (m.limited_one A).smul h,(m.limited_one A).smul (c:= -v) h.inv⟩
lemma Limited.perturb {a:Mat A A K} (h:m.Limited a) (ha:(Mat.mm a a)=0) (t:ℝ):
  ∃ b,m.Basis (a+m.cash t•1) b:=by
 let p:=m.pays_cash t
 let x:=(m.cash t)⁻¹•a
 have hx:m.Limited x:=h.smul (c := -t) p.inv
 have hx0:(Mat.mm x x)=0:=by simp [x,ha]
 have k:m.Basis (x+1) (-x+1):=
  ⟨⟨by simp [hx0],by simp [hx0]⟩,hx.add (m.limited_one A),hx.neg.add (m.limited_one A)⟩
 have:=(basis_scalar A p).mm k
 rw [mm_add,mm_one,smul_mm,one_mm,
   show m.cash t•x=a by rw [← mul_smul,p.mul_inv,one_smul]] at this
 exact ⟨_,this⟩
private lemma invol:
  (Mat.mm (block 1 a 0 (-1)) (block 1 a 0 (-1))) =
   (1:Mat (A+B) (A+B) K):=by
 simp [block_mm]
 exact bidi_one
lemma Limited.shear (h:m.Limited a):
  m.Basis (Mat.block (1:Mat A A K) a 0 (-1:Mat B B K)) (Mat.block 1 a 0 (-1)):=by
 have k:=(m.limited_one A).block h (m.limited_zero B A) (m.limited_one B).neg
 exact ⟨⟨invol,invol⟩,k,k⟩
end Hub
end CurveBSD.BSD.H.Row
end
namespace CurveBSD.BSD.P1.ArchTime
open Common MeasureTheory
open Set hiding center
variable {F:Type} [Field F] [NumberField F] [IsGalois ℚ F] {g:ℝ → ℂ}
variable (hi:Integrable g)
 (hl:Integrable fun y ↦ ‖g y‖ * Real.log (2 + |y|))
include hi hl
private lemma integrable_joint {a:ℝ} (ha:0≤a):
  Integrable (fun z:ℝ×ℝ ↦ g z.1*gammaNoise (center z.1+a) z.2)
   (volume.prod (volume.restrict (Ioi 0))):=by
 have hm:=gammaNoise_measurable.comp
  (show Measurable (fun z:ℝ×ℝ ↦ (center z.1+a,z.2)) by unfold center; fun_prop)
 have hm':AEStronglyMeasurable
   (fun z:ℝ×ℝ ↦ g z.1*gammaNoise (center z.1+a) z.2)
   (volume.prod (volume.restrict (Ioi 0))):=
  (hi.aestronglyMeasurable.comp_quasiMeasurePreserving
   Measure.quasiMeasurePreserving_fst).mul hm.aestronglyMeasurable
 refine (integrable_prod_iff hm').mpr ⟨?_, ?_⟩
 · filter_upwards with y
   exact (integrableOn_gammaNoise (by simp; linarith)).integrable.const_mul _
 · obtain ⟨C,_,hc⟩:=integral_norm_gammaNoise_le (1/2+a) (1/2+a) (by positivity)
   apply (hl.const_mul C).mono' hm'.norm.integral_prod_right'
   filter_upwards with y
   rw [Real.norm_of_nonneg (integral_nonneg (fun _ ↦ norm_nonneg _))]
   simp only [norm_mul,integral_const_mul]
   rw [mul_left_comm C]
   exact mul_le_mul_of_nonneg_left (by simpa using hc (center y+a) (by simp)) (norm_nonneg _)
omit hi hl
private def buzz (r:Irr Gal(F/ℚ)) (y t:ℝ):=
 r.artin.dPlus*gammaNoise (center y) t +
  r.artin.dMinus*gammaNoise (center y+1) t
def tail (r:Irr Gal(F/ℚ)):=
 (r.artin.logConductor:ℂ)/2+r.d*logDeriv Complex.Gammaℝ 2
lemma dim (r:Irr Gal(F/ℚ)):
  (r.d:ℂ)=(r.artin.dPlus:ℂ)+r.artin.dMinus:=by
 rw [← Nat.cast_add,r.artin.dPlus_add_dMinus,r.dim_artin]
private lemma ld (r:Irr Gal(F/ℚ)) (y:ℝ):
  archLogDeriv r (center y)=tail r + ∫ t in Ioi (0:ℝ),buzz r y t:=by
 have h₀:0<(center y).re:=by simp
 have h₁:0<(center y+1).re:=by norm_num
 unfold buzz
 rw [integral_add ((integrableOn_gammaNoise h₀).integrable.const_mul _)
   ((integrableOn_gammaNoise h₁).integrable.const_mul _),
  integral_const_mul,integral_const_mul,archLogDeriv,archLD,
  logDeriv_Gammaℝ_eq_integral h₀,logDeriv_Gammaℝ_eq_integral h₁,tail,dim]
 ring
include hi hl
private lemma integrable_buzz (r:Irr Gal(F/ℚ)):
  Integrable (fun z:ℝ×ℝ ↦ g z.1*buzz r z.1 z.2)
   (volume.prod (volume.restrict (Ioi 0))):=by
 have h₀:=integrable_joint hi hl (le_refl 0)
 have h₁:=integrable_joint hi hl zero_le_one
 rw [Complex.ofReal_zero] at h₀
 simp only [add_zero] at h₀
 rw [Complex.ofReal_one] at h₁
 simp only [buzz,mul_add,mul_left_comm (g _)]
 exact (h₀.const_mul _).add (h₁.const_mul _)
def beat (r:Irr Gal(F/ℚ)) (g:ℝ → ℂ) (t:ℝ):=
 ∫ y,g y*buzz r y t
lemma pairing (r:Irr Gal(F/ℚ)):
  (∫ y,g y*archLogDeriv r (center y)) =
   (∫ y,g y)*tail r + ∫ t in Ioi (0:ℝ),beat r g t:=by
 have hI:=integrable_buzz hi hl r
 simp only [ld,mul_add, ← integral_const_mul]
 rw [integral_add (hi.mul_const _) hI.integral_prod_left,
  integral_mul_const,integral_integral_swap hI]
 rfl
lemma integrable_beat (r:Irr Gal(F/ℚ)):IntegrableOn (beat r g) (Ioi (0:ℝ)):=
 (integrable_buzz hi hl r).integral_prod_right
omit hi hl
def spike (t:ℝ):ℂ:=
 Complex.exp (-2*t)/(1-Complex.exp (-2*t))
def multt (r:Irr Gal(F/ℚ)) (t:ℝ):ℂ:=
 ((r.artin.dPlus:ℂ)+Complex.exp (-t)*r.artin.dMinus) /
  (1-Complex.exp (-2*t))
private lemma buzz_eq (r:Irr Gal(F/ℚ)) (y t:ℝ):
  buzz r y t =
   spike t*r.d-multt r t*Complex.exp (-center y*t):=by
 rw [multt,buzz,gammaNoise,gammaNoise,spike,dim,
  show -(center y+1)*t = -(t:ℂ) + -center y*t by ring,Complex.exp_add]
 ring
include hi
lemma beat_eq (r:Irr Gal(F/ℚ)) {t:ℝ} (ht:0<t):
  beat r g t =
   spike t*(r.d*(∫ y,g y))-multt r t*(∫ y:ℝ,Complex.exp (-center y*t)*g y):=by
 have hI:Integrable (fun y ↦ Complex.exp (-center y*t)*g y):=by
  apply hi.bdd_mul (c:=1)
   (by unfold center; fun_prop)
  filter_upwards with y
  simp only [Complex.norm_exp,Complex.mul_re,Complex.ofReal_im,Complex.ofReal_re,mul_zero,
   sub_zero,Real.exp_le_one_iff,Complex.neg_re]
  simp; linarith
 rw [← mul_assoc, ← integral_const_mul, ← integral_const_mul,
  ← integral_sub (hi.const_mul _) (hI.const_mul _),beat]
 refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
 dsimp only
 rw [buzz_eq]
 ring
end CurveBSD.BSD.P1.ArchTime
section
open Filter
namespace CurveBSD.BSD.P2.H
open Filter SharedCat
open scoped Topology
variable {A:Arith} {X:A.C}
variable {L U P Q:Cut X} {b c s t:ℝ}
def HasRational (L U:Cut X):Prop:=
 ∃ P:Cut X,Rational P∧L≤P∧P≤U
structure Wins (L U:Cut X) (b:ℝ) (P:Cut X):Prop where
 rational:Rational P
 lower:L≤P
 upper:P≤U
 value:cutChi P b=betweenH L U b
lemma cutChi_super (hP:Rational P) (hQ:Rational Q) (b:ℝ):
  cutChi P b+cutChi Q b≤cutChi (P⊓Q) b+cutChi (P⊔Q) b:=by
 unfold cutChi
 linarith only [Rational.supermodular hP hQ,congrArg (b * ·) (LengthLattice.isSize.modular P Q)]
lemma Wins.hasRational (h:Wins L U b P):HasRational L U:=
 ⟨P,h.rational,h.lower,h.upper⟩
lemma Rational.has_left (hl:Rational L) (h:L≤U):HasRational L U:=
 ⟨L,hl,le_rfl,h⟩
lemma Rational.has_right (hu:Rational U) (h:L≤U):HasRational L U:=
 ⟨U,hu,h,le_rfl⟩
lemma hasRational_bot (U:Cut X):HasRational ⊥ U:=
 (rational_bot X).has_left bot_le
lemma hasRational_top (L:Cut X):HasRational L ⊤:=
 (rational_top X).has_right le_top
namespace HasRational
variable (h:HasRational L U)
include h
lemma le:L≤U:=
 let ⟨_,_,hl,hu⟩:=h
 hl.trans hu
private def max:MaxProblem (Cut X) where
 dom:={P | Rational P∧L≤P∧P≤U}
 deg:=cutDeg
 nonempty:=h
 bounded:=by
  obtain ⟨b,hb⟩:=cutDeg_bounded X
  exact ⟨b,fun P hP ↦ hb P hP.1⟩
 closed t:=by
  convert (isClosed_cutDeg X t).inter (isClosed_Icc (a:=L) (b:=U)) using 1
  ext P
  simp only [Set.mem_ofPred_eq,Set.mem_inter_iff,Set.mem_Icc,and_assoc]
  tauto
 inf_mem:=fun _ _ hP hQ ↦ ⟨hP.1.inf hQ.1,le_inf hP.2.1 hQ.2.1,inf_le_left.trans hP.2.2⟩
 sup_mem:=fun _ _ hP hQ ↦ ⟨hP.1.sup hQ.1,hP.2.1.trans le_sup_left,sup_le hP.2.2 hQ.2.2⟩
 supermodular:=fun _ _ hP hQ ↦ (hP.1.supermodular hQ.1).trans_eq (add_comm ..)
private lemma transform (s:ℝ):h.max.transform s=betweenH L U (-s):=by
 apply congrArg sSup
 ext x
 constructor
 · rintro ⟨P,⟨hP,l,u⟩,rfl⟩
   exact ⟨P,hP,l,u,rfl⟩
 · rintro ⟨P,hP,l,u,rfl⟩
   exact ⟨P,⟨hP,l,u⟩,rfl⟩
private lemma wins_iff (s:ℝ) (P:Cut X):h.max.Wins s P ↔ Wins L U (-s) P:=by
 unfold MaxProblem.Wins
 rw [h.transform]
 exact ⟨fun ⟨⟨hP,l,u⟩,v⟩ ↦ ⟨hP,l,u,v⟩,fun ⟨hP,l,u,v⟩ ↦ ⟨⟨hP,l,u⟩,v⟩⟩
private lemma winners (s:ℝ):
  (h.max.price s).winners =
  {P | Rational P∧L≤P∧P≤U∧cutChi P (-s)=betweenH L U (-s)}:=by
 ext P
 change h.max.Wins s P ↔ _
 rw [h.wins_iff]
 constructor <;> rintro ⟨a,b,c,d⟩ <;> exact ⟨a,b,c,d⟩
private lemma level (s:ℝ):h.max.level s=betweenGE L U s:=
 congrArg sSup (h.winners s)
private lemma strict (s:ℝ):h.max.strict s=betweenGT L U s:=
 congrArg sInf (h.winners s)
lemma winsGE (s:ℝ):Wins L U (-s) (betweenGE L U s):=by
 rw [← h.wins_iff, ← h.level]
 exact h.max.wins_level _
lemma winsGT (s:ℝ):Wins L U (-s) (betweenGT L U s):=by
 rw [← h.wins_iff, ← h.strict]
 exact h.max.wins_strict _
lemma winsGE_neg (b:ℝ):Wins L U b (betweenGE L U (-b)):=by
 simpa only [neg_neg] using h.winsGE (-b)
lemma winsGT_neg (b:ℝ):Wins L U b (betweenGT L U (-b)):=by
 simpa only [neg_neg] using h.winsGT (-b)
lemma exists_wins (b:ℝ) : ∃ P,Wins L U b P:=
 ⟨_,h.winsGE_neg b⟩
end HasRational
lemma Rational.le_betweenH (hP:Rational P) (hl:L≤P) (hu:P≤U) (b:ℝ):
  cutChi P b≤betweenH L U b:=by
 have h:HasRational L U:=⟨P,hP,hl,hu⟩
 have le:cutChi P (- -b)≤h.max.transform (-b):=
  h.max.le_transform ⟨hP,hl,hu⟩ _
 simpa only [h.transform,neg_neg] using le
lemma Rational.wins_of_ge (hP:Rational P) (hl:L≤P) (hu:P≤U)
  (h:betweenH L U b≤cutChi P b):Wins L U b P:=
 ⟨hP,hl,hu,(hP.le_betweenH hl hu b).antisymm h⟩
lemma HasRational.betweenH_le (h:HasRational L U) {r:ℝ}
  (hr : ∀ P:Cut X,Rational P → L≤P → P≤U → cutChi P b≤r):
  betweenH L U b≤r:=by
 obtain ⟨P,hP⟩:=h.exists_wins b
 exact hP.value.ge.trans (hr P hP.rational hP.lower hP.upper)
namespace Wins
lemma le_GE (h:Wins L U (-s) P):P≤betweenGE L U s:=
 le_sSup (show _ from ⟨h.rational,h.lower,h.upper,h.value⟩)
lemma GT_le (h:Wins L U (-s) P):betweenGT L U s≤P:=
 sInf_le (show _ from ⟨h.rational,h.lower,h.upper,h.value⟩)
lemma le_GE_neg (h:Wins L U b P):P≤betweenGE L U (-b):=
 le_GE (by simpa)
lemma subgradient (h:Wins L U b P) (c:ℝ):
  (c-b)*size P≤betweenH L U c-betweenH L U b:=by
 rw [← h.value]
 have:=h.rational.le_betweenH h.lower h.upper c
 unfold cutChi at *
 linarith only [this]
variable {L' U':Cut X}
lemma exchange (hp:Wins L U b P) (hq:Wins L' U' c Q)
  (hl:L≤L') (hu:U≤U') (hbc:b≤c):
  Wins L U b (P⊓Q)∧Wins L' U' c (P⊔Q)∧(b<c → P≤Q):=by
 have ri:=hp.rational.inf hq.rational
 have rs:=hp.rational.sup hq.rational
 have il:=le_inf hp.lower (hl.trans hq.lower)
 have iu:P⊓Q≤U:=inf_le_left.trans hp.upper
 have sl:L'≤P⊔Q:=hq.lower.trans le_sup_right
 have su:=sup_le (hp.upper.trans hu) hq.upper
 have cost:betweenH L U b+betweenH L' U' c+(c-b)*(size P-size (P⊓Q))
   ≤ cutChi (P⊓Q) b+cutChi (P⊔Q) c:=by
  rw [← hp.value, ← hq.value]
  unfold cutChi
  linarith only [Rational.supermodular hp.rational hq.rational,
   congrArg (c * ·) (LengthLattice.isSize.modular P Q)]
 have gap:=mul_nonneg (sub_nonneg.mpr hbc)
  (sub_nonneg.mpr (LengthLattice.isSize.strictMono.monotone
   (inf_le_left:P⊓Q≤P)))
 refine ⟨ri.wins_of_ge il iu ?_,rs.wins_of_ge sl su ?_, ?_⟩
 · linarith only [cost,gap,rs.le_betweenH sl su c]
 · linarith only [cost,gap,ri.le_betweenH il iu b]
 · intro hlt
   by_contra h
   have hsize:=LengthLattice.isSize.strictMono
    (lt_of_le_of_ne inf_le_left (mt inf_eq_left.mp h))
   linarith only [cost,rs.le_betweenH sl su c,ri.le_betweenH il iu b,
    mul_pos (sub_pos.mpr hlt) (sub_pos.mpr hsize)]
end Wins
namespace HasRational
variable (h:HasRational L U)
include h
lemma antitone_GE:Antitone (betweenGE L U):=by
 simpa only [← funext h.level] using h.max.antitone_level
lemma antitone_GT:Antitone (betweenGT L U):=by
 simpa only [← funext h.strict] using h.max.antitone_strict
lemma GE_mono {L' U':Cut X} (h':HasRational L' U') (hl:L≤L') (hu:U≤U')
  (s:ℝ):betweenGE L U s≤betweenGE L' U' s:=
 le_sup_left.trans ((h.winsGE s).exchange (h'.winsGE s) hl hu le_rfl).2.1.le_GE
variable {f:ℝ → Cut X}
lemma tendsto_GE (hf : ∀ s,Wins L U (-s) (f s)) (s:ℝ):
  Tendsto f (𝓝[<] s) (𝓝 (betweenGE L U s)):=by
 rw [← h.level]
 exact h.max.tendsto_level (fun t ↦ (h.wins_iff ..).mpr (hf t)) s
lemma tendsto_GT (hf : ∀ s,Wins L U (-s) (f s)) (s:ℝ):
  Tendsto f (𝓝[>] s) (𝓝 (betweenGT L U s)):=by
 rw [← h.strict]
 exact h.max.tendsto_strict (fun t ↦ (h.wins_iff ..).mpr (hf t)) s
lemma tendsto_atTop (hl:Rational L) (hf : ∀ s,Wins L U (-s) (f s)):
  Tendsto f atTop (𝓝 L):=
 h.max.wins_atTop ⟨hl,le_rfl,h.le⟩ (fun _ hx ↦ hx.2.1) (fun t ↦ (h.wins_iff ..).mpr (hf t))
lemma tendsto_atBot (hu:Rational U) (hf : ∀ s,Wins L U (-s) (f s)):
  Tendsto f atBot (𝓝 U):=
 h.max.wins_atBot ⟨hu,h.le,le_rfl⟩ (fun _ hx ↦ hx.2.2) (fun t ↦ (h.wins_iff ..).mpr (hf t))
lemma lim_upper (hu:Rational U):
  Tendsto (fun b ↦ betweenH L U b-b*size U) atTop (𝓝 (cutDeg U)):=by
 have lim:=h.max.transform_atBot ⟨hu,h.le,le_rfl⟩ (fun _ hx ↦ hx.2.2)
 simpa only [Function.comp_def,h.transform,neg_neg,neg_mul, ← sub_eq_add_neg] using!
  lim.comp tendsto_neg_atTop_atBot
lemma lim_lower (hl:Rational L):
  Tendsto (fun b ↦ betweenH L U b-b*size L) atBot (𝓝 (cutDeg L)):=by
 have lim:=h.max.transform_atTop ⟨hl,le_rfl,h.le⟩ (fun _ hx ↦ hx.2.1)
 simpa only [Function.comp_def,h.transform,neg_neg,neg_mul, ← sub_eq_add_neg] using!
  lim.comp tendsto_neg_atBot_atTop
lemma lim_upper_not_rat (hu : ¬ Rational U):
  Tendsto (fun b ↦ betweenH L U b-b*size U) atTop atBot:=by
 have lim:=h.max.transform_atBot_notMem (x:=U) (fun hx ↦ hu hx.1) (fun _ hx ↦ hx.2.2)
 simpa only [Function.comp_def,h.transform,neg_neg,neg_mul, ← sub_eq_add_neg] using
  lim.comp tendsto_neg_atTop_atBot
lemma rational_upper (r:ℝ) (hr : ∃ᶠ b in atTop,r+b*size U≤betweenH L U b):
  Rational U∧r≤cutDeg U:=by
 have hu:Rational U:=by
  by_contra hn
  exact hr ((h.lim_upper_not_rat hn).eventually (eventually_lt_atBot r) |>.mono fun _ hb ↦
   (sub_lt_iff_lt_add.mp hb).not_ge)
 exact ⟨hu,isClosed_Ici.mem_of_frequently_of_tendsto
  (hr.mono fun _ hb ↦ le_sub_iff_add_le.mpr hb) (h.lim_upper hu)⟩
lemma incr_lower (hbc:b≤c):
  (c-b)*size L≤betweenH L U c-betweenH L U b:=by
 obtain ⟨P,hP⟩:=h.exists_wins b
 exact (mul_le_mul_of_nonneg_left (LengthLattice.isSize.strictMono.monotone hP.lower)
  (sub_nonneg.mpr hbc)).trans (hP.subgradient c)
lemma incr_upper (hbc:b≤c):
  betweenH L U c-betweenH L U b≤(c-b)*size U:=by
 obtain ⟨P,hP⟩:=h.exists_wins c
 linarith only [hP.subgradient b,mul_le_mul_of_nonneg_left
  (LengthLattice.isSize.strictMono.monotone hP.upper) (sub_nonneg.mpr hbc)]
lemma monotone:Monotone (betweenH L U):=by
 intro b c hbc
 have nn : 0 ≤ size L := (LengthLattice.isSize.bot.ge).trans
  (LengthLattice.isSize.strictMono.monotone bot_le)
 exact sub_nonneg.mp ((mul_nonneg (sub_nonneg.mpr hbc) nn).trans (h.incr_lower hbc))
end HasRational
end CurveBSD.BSD.P2.H
end
section
open Filter
namespace CurveBSD.BSD.P2.H
open Filter SharedCat
open scoped Topology
variable {A:Arith} {X:A.C} {P Q:Cut X} {b c s t:ℝ}
@[simp] lemma cutChi_top (X:A.C) (b:ℝ):
  cutChi (⊤:Cut X) b=chi X b:=by
 rw [cutChi,cutDeg_top,size_cut_top,chi]
lemma cutChi_bot_eq (X:A.C) (b:ℝ):
  cutChi (⊥:Cut X) b=cutDeg (⊥:Cut X):=by
 rw [cutChi,LengthLattice.isSize.bot,mul_zero,add_zero]
@[simp] lemma cutChi_bot (X:A.C) [Bundle X] (b:ℝ):
  cutChi (⊥:Cut X) b=0:=
 (cutChi_bot_eq X b).trans (cutDeg_bot X)
lemma Rational.le_Hcut (h:Rational P) (he:P≤Q) (b:ℝ):
  cutChi P b≤Hcut Q b:=
 h.le_betweenH bot_le he b
lemma Rational.le_H0 (h:Rational P) (b:ℝ):cutChi P b≤H0 X b:=
 h.le_Hcut le_top b
lemma Hcut_le {r:ℝ} (h : ∀ P:Cut X,Rational P → P≤Q → cutChi P b≤r):
  Hcut Q b≤r:=
 (hasRational_bot Q).betweenH_le fun P hp _ ↦ h P hp
lemma exists_Hcut (Q:Cut X) (b:ℝ):
  ∃ P:Cut X,Rational P∧P≤Q∧cutChi P b=Hcut Q b:=
 ((hasRational_bot Q).exists_wins b).imp fun _ h ↦ ⟨h.rational,h.upper,h.value⟩
lemma H0_le_cuts {r:ℝ} (h : ∀ P:Cut X,Rational P → cutChi P b≤r):
  H0 X b≤r:=
 Hcut_le fun P hp _ ↦ h P hp
lemma Hcut_mono (h:P≤Q) (b:ℝ):Hcut P b≤Hcut Q b:=
 Hcut_le fun _ hp hp' ↦ hp.le_Hcut (hp'.trans h) b
lemma Hcut_super (P Q:Cut X) (b:ℝ):
  Hcut P b+Hcut Q b≤Hcut (P⊓Q) b+Hcut (P⊔Q) b:=by
 obtain ⟨P',hp,lp,ep⟩:=exists_Hcut P b
 obtain ⟨Q',hq,lq,eq⟩:=exists_Hcut Q b
 rw [← ep, ← eq]
 exact (cutChi_super hp hq b).trans (add_le_add
  ((hp.inf hq).le_Hcut (inf_le_inf lp lq) b)
  ((hp.sup hq).le_Hcut (sup_le_sup lp lq) b))
@[simp] lemma Hcut_top (X:A.C) (b:ℝ):Hcut (⊤:Cut X) b=H0 X b:=rfl
lemma Hcut_bot_eq (X:A.C) (b:ℝ):Hcut (⊥:Cut X) b=cutDeg (⊥:Cut X):=by
 obtain ⟨P,hp,lp,ep⟩:=exists_Hcut (⊥:Cut X) b
 rw [← ep,le_bot_iff.mp lp,cutChi_bot_eq]
@[simp] lemma Hcut_bot (X:A.C) [Bundle X] (b:ℝ):Hcut (⊥:Cut X) b=0:=
 (Hcut_bot_eq X b).trans (cutDeg_bot X)
lemma Hcut_nonneg (P:Cut X) (b:ℝ):0≤Hcut P b:=
 (cutDeg_bot_nonneg X).trans ((Hcut_bot_eq X b).ge.trans (Hcut_mono bot_le b))
lemma monotone_Hcut (P:Cut X):Monotone (Hcut P):=(hasRational_bot P).monotone
lemma lim_Hcut_atBot (P:Cut X):
  Tendsto (Hcut P) atBot (𝓝 (cutDeg (⊥:Cut X))):=by
 simpa only [LengthLattice.isSize.bot,mul_zero,sub_zero] using!
  (hasRational_bot P).lim_lower (rational_bot X)
lemma Rational.lim_Hcut (h:Rational P):
  Tendsto (fun b ↦ Hcut P b-b*size P) atTop (𝓝 (cutDeg P)):=
 (hasRational_bot P).lim_upper h
lemma rational_of_Hcut (r:ℝ) (h : ∃ᶠ b in atTop,r+b*size P≤Hcut P b):
  Rational P∧r≤cutDeg P:=
 (hasRational_bot P).rational_upper r h
variable (X)
lemma chi_le_H0 (b:ℝ):chi X b≤H0 X b:=by
 rw [← cutChi_top]
 exact (rational_top X).le_H0 b
lemma H0_nonneg (b:ℝ):0≤H0 X b:=Hcut_nonneg ⊤ b
lemma H1_nonneg (b:ℝ):0≤H1 X b:=sub_nonneg.mpr (chi_le_H0 X b)
lemma H0_sub_H1 (b:ℝ):H0 X b-H1 X b=chi X b:=sub_sub_cancel _ _
lemma monotone_H0:Monotone (H0 X):=monotone_Hcut _
lemma H0_sub_H0_le (hbc:b≤c):
  H0 X c-H0 X b≤(c-b)*mass X:=by
 rw [← size_cut_top]
 exact (hasRational_bot (⊤:Cut X)).incr_upper hbc
lemma antitone_H1:Antitone (H1 X):=by
 intro b c hbc
 unfold H1 chi
 linarith only [H0_sub_H0_le X hbc]
lemma H1_sub_H1_le (hbc:b≤c):
  H1 X b-H1 X c≤(c-b)*mass X:=by
 unfold H1 chi
 linarith only [monotone_H0 X hbc]
lemma lim_H0_tors:Tendsto (H0 X) atBot (𝓝 (cutDeg (⊥:Cut X))):=
 lim_Hcut_atBot ⊤
lemma lim_H0 [Bundle X]:Tendsto (H0 X) atBot (𝓝 0):=by
 simpa only [cutDeg_bot] using lim_H0_tors X
lemma lim_H1:Tendsto (H1 X) atTop (𝓝 0):=by
 have ht:=(rational_top (X:=X)).lim_Hcut
 rw [cutDeg_top,size_cut_top] at ht
 rw [← sub_self (deg X)]
 convert ht.sub_const (deg X) using 1
 ext b
 rw [H1,chi,Hcut_top,add_comm,sub_add_eq_sub_sub]
lemma wins_geCut (s:ℝ):Wins ⊥ ⊤ (-s) (geCut X s):=
 (hasRational_bot _).winsGE s
lemma wins_gtCut (s:ℝ):Wins ⊥ ⊤ (-s) (gtCut X s):=
 (hasRational_bot _).winsGT s
lemma rational_geCut (s:ℝ):Rational (geCut X s):=(wins_geCut X s).rational
lemma rational_gtCut (s:ℝ):Rational (gtCut X s):=(wins_gtCut X s).rational
lemma cutChi_geCut (s:ℝ):cutChi (geCut X s) (-s)=H0 X (-s):=
 (wins_geCut X s).value
lemma antitone_geCut:Antitone (geCut X):=(hasRational_bot _).antitone_GE
lemma antitone_gtCut:Antitone (gtCut X):=(hasRational_bot _).antitone_GT
lemma tendsto_geCut_left (s:ℝ):Tendsto (geCut X) (𝓝[<] s) (𝓝 (geCut X s)):=
 (hasRational_bot _).tendsto_GE (wins_geCut X) s
lemma tendsto_geCut_atTop:Tendsto (geCut X) atTop (𝓝 ⊥):=
 (hasRational_bot _).tendsto_atTop (rational_bot X) (wins_geCut X)
lemma tendsto_geCut_atBot:Tendsto (geCut X) atBot (𝓝 ⊤):=
 (hasRational_bot _).tendsto_atBot (rational_top X) (wins_geCut X)
lemma tendsto_gtCut_left (s:ℝ):Tendsto (gtCut X) (𝓝[<] s) (𝓝 (geCut X s)):=
 (hasRational_bot _).tendsto_GE (wins_gtCut X) s
lemma tendsto_gtCut_right (s:ℝ):Tendsto (gtCut X) (𝓝[>] s) (𝓝 (gtCut X s)):=
 (hasRational_bot _).tendsto_GT (wins_gtCut X) s
lemma tendsto_gtCut_atTop:Tendsto (gtCut X) atTop (𝓝 ⊥):=
 (hasRational_bot _).tendsto_atTop (rational_bot X) (wins_gtCut X)
lemma tendsto_gtCut_atBot:Tendsto (gtCut X) atBot (𝓝 ⊤):=
 (hasRational_bot _).tendsto_atBot (rational_top X) (wins_gtCut X)
lemma H0_support_ge (s b:ℝ):
  (b - -s)*size (geCut X s)≤H0 X b-H0 X (-s):=
 (wins_geCut X s).subgradient b
lemma H0_support_gt (s b:ℝ):
  (b - -s)*size (gtCut X s)≤H0 X b-H0 X (-s):=
 (wins_gtCut X s).subgradient b
variable {X} {L U:Cut X}
private lemma eventually_pos : ∀ᶠ u:ℝ in 𝓝[>] 0,0<u:=self_mem_nhdsWithin
lemma HasRational.deriv_right (h:HasRational L U) (b:ℝ):
  Tendsto (fun u ↦ (betweenH L U (b+u)-betweenH L U b)/u)
   (𝓝[>] 0) (𝓝 (size (betweenGE L U (-b)))):=by
 have ht:Tendsto (fun u ↦ -(b+u)) (𝓝[>] 0) (𝓝[<] (-b)):=by
  apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
  · apply tendsto_nhdsWithin_of_tendsto_nhds
    simpa using ((tendsto_id (x:=𝓝 (0:ℝ))).const_add b).neg
  · exact eventually_pos.mono fun u hu ↦ neg_lt_neg (show b<b+u by linarith)
 refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
  ((continuous_size.tendsto _).comp ((h.tendsto_GE h.winsGE (-b)).comp ht)) ?_ ?_
 · exact eventually_pos.mono fun u hu ↦ (le_div_iff₀ hu).mpr (by
    linarith only [(h.winsGE_neg b).subgradient (b+u)])
 · simp only [Function.comp_def]
   exact eventually_pos.mono fun u hu ↦ (div_le_iff₀ hu).mpr (by
    linarith only [(h.winsGE_neg (b+u)).subgradient b])
variable (X)
lemma deriv_right_H0 (b:ℝ):
  Tendsto (fun u ↦ (H0 X (b+u)-H0 X b)/u)
   (𝓝[>] 0) (𝓝 (size (geCut X (-b)))):=
 (hasRational_bot (⊤:Cut X)).deriv_right b
end CurveBSD.BSD.P2.H
end
section
open CategoryTheory
open CategoryTheory
namespace CurveBSD.BSD.P2.H
open SharedCat CategoryTheory CategoryTheory
variable {A:Arith} {X:A.C} {S:Subobject X} {b s t:ℝ} {P:Cut X}
abbrev subchi (S:Subobject X):=chi (S:A.C)
lemma subchi_le_cutChi (S:Subobject X) (b:ℝ):
  subchi S b≤cutChi (liftCut S) b:=by
 unfold subchi chi cutChi
 rw [size_liftCut]
 exact add_le_add (subdeg_le_cutDeg S) le_rfl
lemma subchi_eq_cutChi_iff (S:Subobject X) (b:ℝ):
  subchi S b=cutChi (liftCut S) b ↔ Saturated S:=by
 unfold subchi chi cutChi
 rw [size_liftCut,add_left_inj]
 exact subdeg_eq_cutDeg S
lemma Rational.subchi_sat (h:Rational P) (b:ℝ):
  subchi (sat P) b=cutChi P b:=by
 rw [(subchi_eq_cutChi_iff ..).mpr h.saturated,h.liftCut_sat]
lemma subchi_le_Hcut (h:liftCut S≤P) (b:ℝ):
  subchi S b≤Hcut P b:=
 (subchi_le_cutChi ..).trans (Rational.le_Hcut ⟨S,rfl⟩ h b)
lemma subchi_le_H0 (S:Subobject X) (b:ℝ):
  subchi S b≤H0 X b:=
 subchi_le_Hcut le_top b
lemma H0_le {r:ℝ} (h : ∀ S:Subobject X,subchi S b≤r):H0 X b≤r:=
 H0_le_cuts fun _ hT ↦ (hT.subchi_sat b).ge.trans (h _)
@[simp] lemma subchi_bot (X:A.C) (b:ℝ):
  subchi (⊥:Subobject X) b=0:=by
 rw [subchi,chi, ← size_liftCut,liftCut_bot,size_bot,mul_zero,add_zero]
 exact subdeg_bot X
@[simp] lemma subchi_top (X:A.C) (b:ℝ):
  subchi (⊤:Subobject X) b=chi X b:=by
 rw [subchi,chi, ← size_liftCut,liftCut_top,size_cut_top,chi,add_left_inj]
 exact subdeg_top X
def Winning (S:Subobject X) (s:ℝ):Prop:=
 subchi S (-s)=H0 X (-s)
lemma winning_of_ge (h : H0 X (-s) ≤ subchi S (-s)) : Winning S s :=
 (subchi_le_H0 ..).antisymm h
lemma Winning.value (h:Winning S s):subchi S (-s)=H0 X (-s):=h
lemma Winning.wins (h:Winning S s):Wins ⊥ ⊤ (-s) (liftCut S):=
 Rational.wins_of_ge ⟨S,rfl⟩ bot_le le_top (h.value.ge.trans (subchi_le_cutChi ..))
lemma Winning.saturated (h:Winning S s):Saturated S:=
 (subchi_eq_cutChi_iff S (-s)).mp (h.value.trans h.wins.value.symm)
lemma Wins.winning (h:Wins ⊥ ⊤ (-s) P):Winning (sat P) s:=
 (h.rational.subchi_sat _).trans h.value
lemma winning_geSub (X:A.C) (s:ℝ):Winning (geSub X s) s:=
 (wins_geCut X s).winning
lemma subchi_geSub (X:A.C) (s:ℝ):
  subchi (geSub X s) (-s)=H0 X (-s):=
 winning_geSub X s
@[simp] lemma liftCut_geSub (X:A.C) (s:ℝ):liftCut (geSub X s)=geCut X s:=
 (rational_geCut X s).liftCut_sat
lemma antitone_geSub (X:A.C):Antitone (geSub X):=
 fun _ _ h ↦ (rational_geCut X _).sat_mono (rational_geCut X _) (antitone_geCut X h)
lemma winning_gtSub (X:A.C) (s:ℝ):Winning (gtSub X s) s:=
 (wins_gtCut X s).winning
@[simp] lemma liftCut_gtSub (X:A.C) (s:ℝ):liftCut (gtSub X s)=gtCut X s:=
 (rational_gtCut X s).liftCut_sat
lemma antitone_gtSub (X:A.C):Antitone (gtSub X):=
 fun _ _ h ↦ (rational_gtCut X _).sat_mono (rational_gtCut X _) (antitone_gtCut X h)
lemma Winning.le_geSub (h:Winning S s):S≤geSub X s:=by
 rw [← h.saturated.sat_liftCut]
 exact h.wins.rational.sat_mono (rational_geCut X _) h.wins.le_GE
lemma Winning.gtSub_le (h:Winning S s):gtSub X s≤S:=by
 rw [← h.saturated.sat_liftCut]
 exact (rational_gtCut X _).sat_mono h.wins.rational h.wins.GT_le
lemma gtSub_le_geSub (X:A.C) (s:ℝ):gtSub X s≤geSub X s:=
 (winning_gtSub X s).le_geSub
lemma exists_subchi_eq (X:A.C) (b:ℝ):
  ∃ S:Subobject X,subchi S b=H0 X b:=
 ⟨geSub X (-b),by simpa only [neg_neg] using subchi_geSub X (-b)⟩
lemma SlopesGE.H1_zero (h:SlopesGE X s):H1 X (-s)=0:=h
lemma SlopesLE.H0_zero (h:SlopesLE X s):H0 X (-s)=0:=h
lemma slopesGE_iff_winning:SlopesGE X s ↔ Winning (⊤:Subobject X) s:=by
 rw [SlopesGE,Winning,subchi_top,H1,sub_eq_zero,eq_comm]
lemma slopesLE_iff_winning:SlopesLE X s ↔ Winning (⊥:Subobject X) s:=by
 rw [SlopesLE,Winning,subchi_bot,eq_comm]
lemma slopesGE_iff:SlopesGE X s ↔ geSub X s=⊤:=by
 rw [slopesGE_iff_winning]
 exact ⟨fun h ↦ top_le_iff.mp h.le_geSub,fun h ↦ h ▸ winning_geSub X s⟩
lemma slopesLE_iff:SlopesLE X s ↔ gtSub X s=⊥:=by
 rw [slopesLE_iff_winning]
 exact ⟨fun h ↦ le_bot_iff.mp h.gtSub_le,fun h ↦ h ▸ winning_gtSub X s⟩
lemma SlopesLT.le (h:SlopesLT X s):SlopesLE X s:=
 slopesLE_iff.mpr (le_bot_iff.mp ((gtSub_le_geSub ..).trans_eq h))
lemma SlopesGE.H0_eq_chi (h:SlopesGE X s):H0 X (-s)=chi X (-s):=
 sub_eq_zero.mp h
lemma SlopesLE.subchi_nonpos (h:SlopesLE X s) (S:Subobject X):
  subchi S (-s)≤0:=
 (subchi_le_H0 ..).trans_eq h
lemma slopesGE_of_subchi_le (h : ∀ S:Subobject X,subchi S (-s)≤chi X (-s)):
  SlopesGE X s:=
 sub_eq_zero.mpr ((H0_le h).antisymm (chi_le_H0 ..))
lemma slopesLE_of_subchi_nonpos (h : ∀ S:Subobject X,subchi S (-s)≤0):
  SlopesLE X s:=
 (H0_le h).antisymm (H0_nonneg ..)
lemma SlopesGE.mono (h:SlopesGE X t) (hst:s≤t):SlopesGE X s:=
 slopesGE_iff.mpr (top_le_iff.mp ((slopesGE_iff.mp h).ge.trans (antitone_geSub X hst)))
lemma SlopesLE.mono (h:SlopesLE X s) (hst:s≤t):SlopesLE X t:=
 slopesLE_iff.mpr (le_bot_iff.mp ((antitone_gtSub X hst).trans (slopesLE_iff.mp h).le))
lemma SlopesGE.chi_nonneg (h:SlopesGE X s):0≤chi X (-s):=
 (H0_nonneg ..).trans_eq h.H0_eq_chi
lemma SlopesLE.chi_nonpos (h:SlopesLE X s):chi X (-s)≤0:=
 (chi_le_H0 ..).trans_eq h
lemma SlopesGE.le_deg (h:SlopesGE X s):s*mass X≤deg X:=by
 simpa only [chi,neg_mul, ← sub_eq_add_neg,sub_nonneg] using h.chi_nonneg
lemma SlopesLE.deg_le (h : SlopesLE X s) : deg X ≤ s * mass X := by
 simpa only [chi,neg_mul, ← sub_eq_add_neg,sub_nonpos] using h.chi_nonpos
lemma Semistable.deg_eq (h:Semistable X s):deg X=s*mass X:=
 h.le.deg_le.antisymm h.ge.le_deg
lemma SlopesLE.bundle (h:SlopesLE X s):Bundle X:=by
 refine ⟨fun S hS ↦ ?_⟩
 by_contra hn
 have pos:0<deg (S:A.C):=A.deg_pos_torsion _ hS hn
 have zero:mass (S:A.C)=0:=(Length.std _).zero' hS
 have le:=h.subchi_nonpos S
 rw [subchi,chi,zero,mul_zero,add_zero] at le
 exact pos.not_ge le
lemma semistable_of_le (h:SlopesLE X s) (hdeg:s*mass X≤deg X):
  Semistable X s:=by
 refine ⟨h,slopesGE_of_subchi_le fun S ↦ (h.subchi_nonpos S).trans ?_⟩
 rw [chi,neg_mul, ← sub_eq_add_neg]
 exact sub_nonneg.mpr hdeg
lemma semistable_zero (X:A.C) [Neutral X]:Semistable X 0:=by
 refine semistable_of_le (slopesLE_of_subchi_nonpos fun S ↦ ?_) ?_
 · rw [subchi,neg_zero,chi,zero_mul,add_zero]
   exact Neutral.deg_sub S
 · rw [zero_mul,Neutral.deg_zero]
lemma Semistable.neutral (h:Semistable X 0):Neutral X:=by
 let:=h.le.bundle
 refine ⟨?_,fun S ↦ ?_⟩
 · rw [h.deg_eq,zero_mul]
 · simpa only [subchi,neg_zero,chi,zero_mul,add_zero] using h.le.subchi_nonpos S
lemma Semistable.H0_eq (h:Semistable X s) (b:ℝ):
  H0 X b=max (s+b) 0*mass X:=by
 rcases le_total s (-b) with hsb | hbs
 · have:=(h.le.mono hsb).H0_zero
   rw [neg_neg] at this
   rw [this,max_eq_right (by linarith),zero_mul]
 · have:=(h.ge.mono hbs).H0_eq_chi
   rw [neg_neg] at this
   rw [this,chi,h.deg_eq,max_eq_left (by linarith),add_mul]
lemma H0_neutral (X:A.C) [Neutral X] (b:ℝ):H0 X b=max b 0*mass X:=by
 simpa only [zero_add] using (semistable_zero X).H0_eq b
lemma H1_neutral (X:A.C) [Neutral X] {b:ℝ} (hb:0≤b):H1 X b=0:=by
 have h:=((semistable_zero X).ge.mono (neg_nonpos.mpr hb)).H1_zero
 rwa [neg_neg] at h
end CurveBSD.BSD.P2.H
end
section
open CategoryTheory
open CurveBSD CategoryTheory
namespace CurveBSD.BSD.P2.H
open CurveBSD
open CategoryTheory CategoryTheory CategoryTheory.Limits
variable {A:Arith} {X Y:A.C} {b s t:ℝ}
private lemma subchi_def (S:Subobject X) (b:ℝ):
  subchi S b=subdeg S+b*SharedCat.size (liftCut S):=by
 rw [size_liftCut]
 rfl
lemma subchi_modular (S T:Subobject X) (b:ℝ):
  subchi (S⊓T) b+subchi (S⊔T) b=subchi S b+subchi T b:=by
 simp only [subchi_def,liftCut_inf,liftCut_sup]
 linarith only [subdeg_modular S T,congrArg (b * ·)
  (SharedCat.size_inf_add_size_sup (liftCut S) (liftCut T))]
lemma subchi_push (f:X ⟶ Y) (S:Subobject X) (b:ℝ):
  subchi S b=subchi (S⊓kernelSubobject f) b+subchi (S.push f) b:=by
 simp only [subchi_def,liftCut_inf,liftCut_push,size_pushCut,pullCut_bot,subdeg_push]
 ring
lemma subchi_push_of_mono (f:X ⟶ Y) [Mono f] (S:Subobject X) (b:ℝ):
  subchi (S.push f) b=subchi S b:=by
 simpa only [Subobject.kernel_eq_bot_iff.mpr (inferInstance:Mono f),
  inf_bot_eq,subchi_bot,zero_add] using (subchi_push f S b).symm
lemma subchi_exchange (f:X ⟶ Y) (S:Subobject X) (T:Subobject Y) (b:ℝ):
  subchi (S⊓T.pull f) b+subchi (S.push f⊔T) b =
   subchi S b+subchi T b:=by
 rw [subchi_push f (S⊓T.pull f),Subobject.push_inf_pull,inf_assoc,
   inf_eq_right.mpr (Subobject.kernel_le_pull f T)]
 rw [add_assoc,subchi_modular, ← add_assoc, ← subchi_push]
lemma Winning.exchange {S:Subobject X} {T:Subobject Y}
  (hS:Winning S s) (hT:Winning T s) (f:X ⟶ Y):
  Winning (S⊓T.pull f) s∧Winning (S.push f⊔T) s:=by
 refine ⟨winning_of_ge ?_,winning_of_ge ?_⟩ <;>
  linarith only [subchi_exchange f S T (-s),hS.value,hT.value,
   subchi_le_H0 (S⊓T.pull f) (-s),subchi_le_H0 (S.push f⊔T) (-s)]
lemma push_geSub_le (f:X ⟶ Y) (s:ℝ):
  (geSub X s).push f≤geSub Y s:=
 le_sup_left.trans ((winning_geSub X s).exchange (winning_geSub Y s) f).2.le_geSub
lemma push_geCut_le (f:X ⟶ Y) (s:ℝ):
  pushCut f (geCut X s)≤geCut Y s:=by
 rw [← liftCut_geSub, ← liftCut_geSub]
 unfold pushCut liftCut
 rw [← Subobject.fmap_push]
 exact Subobject.fmap_mono _ (push_geSub_le ..)
lemma H0_le_of_mono (f:X ⟶ Y) [Mono f] (b:ℝ):H0 X b≤H0 Y b:=
 H0_le fun S ↦ (subchi_push_of_mono f S b).ge.trans (subchi_le_H0 ..)
lemma H0_sub_le (S:Subobject X) (b:ℝ):H0 (S:A.C) b≤H0 X b:=
 H0_le_of_mono S.arrow b
lemma H0_sub_mono {S T:Subobject X} (h:S≤T) (b:ℝ):
  H0 (S:A.C) b≤H0 (T:A.C) b:=
 H0_le_of_mono (Subobject.ofLE _ _ h) b
lemma subchi_le_chi {S:Subobject X} (h:liftCut S=⊤) (b:ℝ):
  subchi S b≤chi X b:=by
 simpa only [h,cutChi_top] using subchi_le_cutChi S b
lemma H1_le_of_genEpi (f:X ⟶ Y) [Epi (A.η.map f)] (b:ℝ):H1 Y b≤H1 X b:=by
 obtain ⟨T,hT⟩:=exists_subchi_eq Y b
 have hlift:liftCut (Subobject.push f ⊤⊔T)=⊤:=by
  rw [top_le_iff.symm]
  refine le_trans ?_ (Subobject.fmap_mono _ le_sup_left)
  rw [Subobject.push_top,Subobject.fmap_image,Subobject.image_eq_top_iff.mpr inferInstance]
 have he:=subchi_exchange f ⊤ T b
 rw [subchi_top,top_inf_eq] at he
 unfold H1
 linarith only [he,hT,subchi_le_H0 (T.pull f) b,subchi_le_chi hlift b]
lemma H1_le_of_epi (f:X ⟶ Y) [Epi f] (b:ℝ):H1 Y b≤H1 X b:=
 H1_le_of_genEpi f b
lemma H1_quot_le (S:Subobject X) (b:ℝ):H1 S.quot b≤H1 X b:=
 H1_le_of_epi S.proj b
lemma H0_iso (e:X ≅ Y) (b:ℝ):H0 X b=H0 Y b:=
 (H0_le_of_mono e.hom b).antisymm (H0_le_of_mono e.inv b)
lemma H1_iso (e:X ≅ Y) (b:ℝ):H1 X b=H1 Y b:=
 (H1_le_of_epi e.inv b).antisymm (H1_le_of_epi e.hom b)
lemma H0_le_add_deg_sub (f:X ⟶ Y) [Mono f] [Epi (A.η.map f)] (b:ℝ):
  H0 Y b≤H0 X b+(deg Y-deg X):=by
 have m:mass X=mass Y:=by
  have:=isIso_of_mono_of_epi (A.η.map f)
  exact (SharedCat.Length.std _).iso' (asIso (A.η.map f))
 have h:=H1_le_of_genEpi f b
 rw [H1,H1,chi,chi,m] at h
 linarith only [h]
section Pair
variable {Z:A.C} {f:X ⟶ Y} {g:Y ⟶ Z} [Mono f]
lemma subchi_pair (h:imageSubobject f=kernelSubobject g)
  (S:Subobject Y) (b:ℝ):
  subchi S b=subchi (S.pull f) b+subchi (S.push g) b:=by
 rw [← subchi_push_of_mono f (S.pull f),Subobject.push_pull,h,inf_comm]
 exact subchi_push ..
lemma H0_pair (h:imageSubobject f=kernelSubobject g) (b:ℝ):
  H0 Y b≤H0 X b+H0 Z b:=
 H0_le fun S ↦ (subchi_pair h S b).trans_le (add_le_add (subchi_le_H0 ..) (subchi_le_H0 ..))
variable [Epi g]
lemma chi_pair (h:imageSubobject f=kernelSubobject g) (b:ℝ):
  chi Y b=chi X b+chi Z b:=by
 simpa only [Subobject.pull_top,Subobject.push_top,
  Subobject.image_eq_top_iff.mpr (inferInstance:Epi g),subchi_top] using subchi_pair h ⊤ b
lemma subchi_pull_pair (h:imageSubobject f=kernelSubobject g)
  (T:Subobject Z) (b:ℝ):
  subchi (T.pull g) b=chi X b+subchi T b:=by
 rw [subchi_pair h (T.pull g),Subobject.push_pull_of_epi]
 have eq:(T.pull g).pull f=⊤:=by
  rw [Subobject.pull_eq_top_iff,h]
  exact Subobject.kernel_le_pull ..
 rw [eq,subchi_top]
omit [Epi g] in
lemma H0_split_pair (h:imageSubobject f=kernelSubobject g)
  (s:Z ⟶ Y) (hs:s ≫ g=𝟙 Z) (b:ℝ):
  H0 Y b=H0 X b+H0 Z b:=by
 refine (H0_pair h b).antisymm ?_
 obtain ⟨S,hS⟩:=exists_subchi_eq X b
 obtain ⟨T,hT⟩:=exists_subchi_eq Z b
 let U:=S.push f⊔T.push s
 suffices U.pull f=S∧U.push g=T by
  have le:=subchi_le_H0 U b
  rwa [subchi_pair h U,this.1,this.2,hS,hT] at le
 unfold U
 constructor
 · have eq:(T.push s).pull f=⊥:=by
    apply Subobject.push_injective f
    rw [Subobject.push_pull,Subobject.push_bot,h,inf_comm,
      ← Subobject.push_inf_pull, ← Subobject.pull_bot, ← Subobject.pull_comp,hs,
      Subobject.pull_id,inf_bot_eq,Subobject.push_bot]
   rw [sup_comm,Subobject.pull_sup_push,eq,bot_sup_eq]
 · have eq:(S.push f).push g=⊥:=by
    rw [Subobject.push_eq_bot_iff, ← h]
    exact Subobject.push_le_image ..
   rw [Subobject.push_sup,eq,bot_sup_eq, ← Subobject.push_comp,hs,Subobject.push_id]
end Pair
section
variable {c:ShortComplex A.C} (hc:c.ShortExact)
include hc
lemma H0_shortExact (b:ℝ):
  H0 c.X₂ b≤H0 c.X₁ b+H0 c.X₃ b:=by
 have:=hc.mono_f
 exact H0_pair (c.exact_iff_image_eq_kernel.mp hc.exact) b
end
variable (X Y) in
private lemma biprod_exact:
  imageSubobject (biprod.inl:X ⟶ X ⊞ Y)=kernelSubobject biprod.snd:=by
 let c:ShortComplex A.C := .mk (biprod.inl:X ⟶ X ⊞ Y) biprod.snd biprod.inl_snd
 let sp:c.Splitting:=⟨biprod.fst,biprod.inr,biprod.inl_fst,biprod.inr_snd,biprod.total⟩
 exact c.exact_iff_image_eq_kernel.mp sp.shortExact.exact
@[simp] lemma chi_biprod (X Y:A.C) (b:ℝ):
  chi (X ⊞ Y) b=chi X b+chi Y b:=
 chi_pair (biprod_exact X Y) b
@[simp] lemma H0_biprod (X Y:A.C) (b:ℝ):
  H0 (X ⊞ Y) b=H0 X b+H0 Y b:=
 H0_split_pair (biprod_exact X Y) biprod.inr biprod.inr_snd b
@[simp] lemma H1_biprod (X Y:A.C) (b:ℝ):
  H1 (X ⊞ Y) b=H1 X b+H1 Y b:=by
 unfold H1
 rw [H0_biprod,chi_biprod]
 ring
lemma image_arrow_eq_kernel_proj (S:Subobject X):
  imageSubobject S.arrow=kernelSubobject S.proj:=by
 rw [← Subobject.push_top, ← Subobject.pull_bot,
  Subobject.push_arrow_top,Subobject.pull_proj_bot]
lemma subchi_pull_proj (S:Subobject X) (T:Subobject S.quot) (b:ℝ):
  subchi (T.pull S.proj) b=subchi S b+subchi T b:=
 subchi_pull_pair (image_arrow_eq_kernel_proj S) T b
lemma H0_sub_le_of_le {S:Subobject X} {r:ℝ}
  (h : ∀ T≤S,subchi T b≤r):H0 (S:A.C) b≤r:=by
 refine H0_le fun T ↦ ?_
 rw [← subchi_push_of_mono S.arrow]
 exact h _ ((Subobject.push_mono S.arrow le_top).trans_eq (Subobject.push_arrow_top _))
lemma subchi_le_H0_sub {S T:Subobject X} (h:T≤S) (b:ℝ):
  subchi T b≤H0 (S:A.C) b:=
 (chi_le_H0 ..).trans (H0_sub_mono h b)
lemma H0_sub_le_Hcut (S:Subobject X) (b:ℝ):
  H0 (S:A.C) b≤Hcut (liftCut S) b:=
 H0_sub_le_of_le fun _ h ↦ subchi_le_Hcut (Subobject.fmap_mono _ h) b
lemma Rational.H0_sat {P:Cut X} (h:Rational P) (b:ℝ):
  H0 (sat P:A.C) b=Hcut P b:=by
 apply le_antisymm
 · exact (H0_sub_le_Hcut ..).trans_eq (by rw [h.liftCut_sat])
 · exact Hcut_le fun Q hQ hQP ↦ (hQ.subchi_sat b).ge.trans (subchi_le_H0_sub
    (hQ.sat_mono h hQP) b)
end CurveBSD.BSD.P2.H
end
section
open Filter
namespace CurveBSD.BSD.P2.H
open Filter SharedCat MeasureTheory Set
open scoped Topology
variable {A:Arith} (X:A.C)
private lemma exists_measure:
  ∃ μ:Measure ℝ,IsFiniteMeasure μ∧μ.real univ=mass X ∧
   (∀ s,μ.real (Ici s)=size (geCut X s)) ∧
   (∀ s,μ.real (Ioi s)=size (gtCut X s)):=by
 refine exists_law_of_tail (fun _ _ h ↦
  LengthLattice.isSize.strictMono.monotone (antitone_gtCut X h)) ?_ ?_ ?_ ?_
 · simpa only [LengthLattice.isSize.bot] using!
    (continuous_size.tendsto _).comp (tendsto_gtCut_atTop X)
 · simpa only [size_cut_top] using! (continuous_size.tendsto _).comp (tendsto_gtCut_atBot X)
 · exact fun s ↦ (continuous_size.tendsto _).comp (tendsto_gtCut_left X s)
 · exact fun s ↦ (continuous_size.tendsto _).comp (tendsto_gtCut_right X s)
lemma sigma_Ici (s:ℝ):(sigma X).real (Ici s)=size (geCut X s):=by
 obtain ⟨μ,fin,_,h,_⟩:=exists_measure X
 unfold sigma
 split
 · rename_i hex
   exact hex.choose_spec.2 s
 · rename_i hn
   exact (hn ⟨μ,fin,h⟩).elim
lemma sigma_eq_of_Ici {μ:Measure ℝ} [IsFiniteMeasure μ]
  (h : ∀ s,μ.real (Ici s)=size (geCut X s)):
  sigma X=μ:=by
 refine Measure.ext_of_Ici _ _ fun s ↦ ?_
 rw [← ofReal_measureReal (μ:=μ), ← ofReal_measureReal (μ:=sigma X),sigma_Ici,h]
lemma sigma_univ:(sigma X).real univ=mass X:=by
 obtain ⟨μ,fin,m,h,_⟩:=exists_measure X
 rw [sigma_eq_of_Ici X h]
 exact m
lemma sigma_Ioi (s:ℝ):(sigma X).real (Ioi s)=size (gtCut X s):=by
 obtain ⟨μ,fin,_,h,h'⟩:=exists_measure X
 rw [sigma_eq_of_Ici X h]
 exact h' s
lemma sigma_Iic (s:ℝ):(sigma X).real (Iic s)=mass X-size (gtCut X s):=by
 rw [← compl_Ioi,measureReal_compl measurableSet_Ioi,sigma_univ,sigma_Ioi]
lemma sigma_Iio (s:ℝ):(sigma X).real (Iio s)=mass X-size (geCut X s):=by
 rw [← compl_Ici,measureReal_compl measurableSet_Ici,sigma_univ,sigma_Ici]
private lemma sigma_call_aux (b:ℝ):
  Integrable (fun x ↦ max (x+b) 0) (sigma X) ∧
  ∫ x,max (x+b) 0 ∂sigma X=H0 X b-cutDeg (⊥:Cut X):=by
 let k:=cutDeg (⊥:Cut X)
 let f:=fun s ↦ H0 X (-s)-k
 have ht:Tendsto f atTop (𝓝 0):=by
  simpa only [k,sub_self] using!
   ((lim_H0_tors X).comp tendsto_neg_atTop_atBot).sub_const k
 have h (s t:ℝ):
   (t-s) * -(sigma X).real (Ici s)≤f t-f s:=by
  rw [sigma_Ici]
  dsimp only [f]
  linarith only [H0_support_ge X s (-t)]
 simpa only [f,neg_neg,sub_neg_eq_add] using!
  integral_call_eq measurable_id' h ht (-b)
private lemma sigma_put_aux (b:ℝ):
  Integrable (fun x ↦ max (-(x+b)) 0) (sigma X) ∧
  ∫ x,max (-(x+b)) 0 ∂sigma X=H1 X b:=by
 have h (s t:ℝ):
   (t-s) * -(sigma X).real {x | s ≤ -x}≤H1 X t-H1 X s:=by
  have eq:{x | s ≤ -x}=Iic (-s):=by
   ext x
   change s ≤ -x ↔ x ≤ -s
   constructor <;> intro hx <;> linarith
  rw [eq,sigma_Iic]
  unfold H1 chi
  have:=H0_support_gt X (-s) t
  rw [neg_neg] at this
  linarith only [this]
 simpa only [Pi.neg_apply,sub_eq_add_neg,neg_add] using
  integral_call_eq measurable_id'.neg h (lim_H1 X) b
lemma integrable_sigma_call (b:ℝ):
  Integrable (fun x ↦ max (x+b) 0) (sigma X):=
 (sigma_call_aux X b).1
lemma integrable_sigma_put (b:ℝ):
  Integrable (fun x ↦ max (-(x+b)) 0) (sigma X):=
 (sigma_put_aux X b).1
lemma H0_eq_tors_add (b:ℝ):
  H0 X b=cutDeg (⊥:Cut X) + ∫ x,max (x+b) 0 ∂sigma X:=by
 rw [(sigma_call_aux X b).2,add_sub_cancel]
lemma H0_eq_integral [Bundle X] (b:ℝ):
  H0 X b = ∫ x,max (x+b) 0 ∂sigma X:=by
 rw [H0_eq_tors_add,cutDeg_bot,zero_add]
lemma H1_eq_integral (b:ℝ):
  H1 X b = ∫ x,max (-(x+b)) 0 ∂sigma X:=
 (sigma_put_aux X b).2.symm
private lemma pos_neg (x:ℝ):max (x+0) 0-max (-(x+0)) 0=x:=by
 rw [add_zero]
 rcases le_total 0 x with h|h
 · rw [max_eq_left h,max_eq_right (neg_nonpos.mpr h),sub_zero]
 · rw [max_eq_right h,max_eq_left (neg_nonneg.mpr h),zero_sub,neg_neg]
lemma integrable_sigma:Integrable (fun x ↦ x) (sigma X):=
 ((integrable_sigma_call X 0).sub (integrable_sigma_put X 0)).congr
  (Eventually.of_forall pos_neg)
lemma deg_eq_tors_add:deg X=cutDeg (⊥:Cut X) + ∫ x,x ∂sigma X:=by
 have hd:deg X=H0 X 0-H1 X 0:=by rw [H0_sub_H1,chi,zero_mul,add_zero]
 rw [hd,H0_eq_tors_add,H1_eq_integral,add_sub_assoc,
   ← integral_sub (integrable_sigma_call ..) (integrable_sigma_put ..)]
 simp only [pos_neg]
lemma deg_eq_integral [Bundle X]:deg X = ∫ x,x ∂sigma X:=by
 rw [deg_eq_tors_add,cutDeg_bot,zero_add]
lemma sigma_eq_of_call [Bundle X] {μ:Measure ℝ} [IsFiniteMeasure μ]
  (hi:Integrable (fun x ↦ x) μ)
  (h : ∀ b,H0 X b = ∫ x,max (x+b) 0 ∂μ):
  sigma X=μ:=by
 refine ext_of_integral_call (integrable_sigma X) hi fun t ↦ ?_
 simp only [sub_eq_add_neg, ← H0_eq_integral,h]
lemma slopesLE_iff_ae [Bundle X] (s:ℝ):
  SlopesLE X s ↔ ∀ᵐ x ∂sigma X, x ≤ s := by
 rw [SlopesLE,H0_eq_integral,integral_eq_zero_iff_of_nonneg
  (by intro x; exact le_max_right _ _) (integrable_sigma_call ..)]
 simp only [EventuallyEq,Pi.zero_apply,max_eq_right_iff, ← sub_eq_add_neg,sub_nonpos]
lemma slopesGE_iff_ae (s:ℝ):
  SlopesGE X s ↔ ∀ᵐ x ∂sigma X,s≤x:=by
 rw [SlopesGE,H1_eq_integral,integral_eq_zero_iff_of_nonneg
  (by intro x; exact le_max_right _ _) (integrable_sigma_put ..)]
 simp only [EventuallyEq,Pi.zero_apply,max_eq_right_iff,
  neg_nonpos, ← sub_eq_add_neg,sub_nonneg]
lemma semistable_iff_ae [Bundle X] (s:ℝ):
  Semistable X s ↔ ∀ᵐ x ∂sigma X,x=s:=by
 simp only [le_antisymm_iff,eventually_and, ← slopesLE_iff_ae, ← slopesGE_iff_ae]
 exact ⟨fun h ↦ ⟨h.le,h.ge⟩,fun h ↦ ⟨h.1,h.2⟩⟩
def deviation (s:ℝ):ℝ:=H0 X (-s)+H1 X (-s)
lemma H0_le_deviation (s:ℝ):H0 X (-s)≤deviation X s:=
 le_add_of_nonneg_right (H1_nonneg ..)
lemma deviation_nonneg (s:ℝ):0≤deviation X s:= add_nonneg (H0_nonneg ..) (H1_nonneg ..)

lemma abs_deg_sub_le_deviation (s:ℝ):
  |deg X-s*mass X| ≤ deviation X s:=by
 rw [deviation,abs_le]
 have:=H0_sub_H1 X (-s)
 unfold chi at this
 constructor <;> linarith only [this,H0_nonneg X (-s),H1_nonneg X (-s)]
lemma deviation_eq_integral [Bundle X] (s:ℝ):
  deviation X s = ∫ x, |x-s| ∂sigma X:=by
 rw [deviation,H0_eq_integral,H1_eq_integral,
   ← integral_add (integrable_sigma_call ..) (integrable_sigma_put ..)]
 refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
 dsimp only
 rw [← sub_eq_add_neg]
 rcases le_total 0 (x-s) with h|h
 · rw [abs_of_nonneg h,max_eq_left h,max_eq_right (neg_nonpos.mpr h),add_zero]
 · rw [abs_of_nonpos h,max_eq_right h,max_eq_left (neg_nonneg.mpr h),zero_add]
lemma integrable_sigma_abs (s:ℝ):
  Integrable (fun x ↦ |x-s|) (sigma X):=
 ((integrable_sigma X).sub (integrable_const s)).abs
lemma deviation_eq_zero_iff (s:ℝ):
  deviation X s=0 ↔ Semistable X s:=by
 rw [deviation,add_eq_zero_iff_of_nonneg (H0_nonneg ..) (H1_nonneg ..)]
 exact ⟨fun h ↦ ⟨h.1,h.2⟩,fun h ↦ ⟨h.le,h.ge⟩⟩
lemma deviation_triangle (s t:ℝ):
  deviation X s≤deviation X t + |s-t| * mass X:=by
 unfold deviation
 rcases le_total s t with h|h
 · rw [abs_of_nonpos (sub_nonpos.mpr h)]
   linarith only [H0_sub_H0_le X (neg_le_neg h),antitone_H1 X (neg_le_neg h)]
 · rw [abs_of_nonneg (sub_nonneg.mpr h)]
   linarith only [H1_sub_H1_le X (neg_le_neg h),monotone_H0 X (neg_le_neg h)]
end CurveBSD.BSD.P2.H
end
section
open Filter
open CategoryTheory
open CategoryTheory
namespace CurveBSD.BSD.P2.H
open Filter SharedCat MeasureTheory CategoryTheory CategoryTheory CategoryTheory.MonoidalCategory
variable {A:Arith} [TensorSlope A]
variable (X Y:A.C) [Bundle X] [Bundle Y]
lemma integral_sigma_tensor (f:ℝ → ℝ)
  (hf:Integrable f (sigma (X ⊗ Y))):
  ∫ t,f t ∂sigma (X ⊗ Y) = ∫ x, ∫ y,f (x+y) ∂sigma Y ∂sigma X:=by
 rw [sigma_tensor] at hf ⊢
 exact integral_conv hf
lemma H0_tensor (b:ℝ):
  H0 (X ⊗ Y) b = ∫ x,H0 Y (x+b) ∂sigma X:=by
 rw [H0_eq_integral,integral_sigma_tensor X Y _ (integrable_sigma_call ..)]
 refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
 dsimp only
 rw [H0_eq_integral]
 refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
 dsimp only
 rw [add_comm x y,add_assoc]
lemma H1_tensor (b:ℝ):
  H1 (X ⊗ Y) b = ∫ x,H1 Y (x+b) ∂sigma X:=by
 rw [H1_eq_integral,integral_sigma_tensor X Y _ (integrable_sigma_put ..)]
 refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
 dsimp only
 rw [H1_eq_integral]
 refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
 dsimp only
 rw [add_comm x y,add_assoc]
lemma H0_tensor_le (a b:ℝ):
  H0 (X ⊗ Y) (a+b)≤H0 X a*mass Y+mass X*H0 Y b:=by
 rw [H0_tensor,H0_eq_integral X]
 calc
  _ ≤ ∫ x,max (x+a) 0*mass Y+H0 Y b ∂sigma X:=by
   refine integral_mono_of_nonneg (Eventually.of_forall fun x ↦ H0_nonneg ..)
    (((integrable_sigma_call X a).mul_const _).add (integrable_const _))
    (Eventually.of_forall fun x ↦ ?_)
   dsimp only
   rcases le_total (x+a) 0 with h|h
   · rw [max_eq_right h,zero_mul,zero_add]
     exact monotone_H0 Y (by linarith)
   · rw [max_eq_left h]
     linarith only [H0_sub_H0_le Y (show b≤x+(a+b) by linarith)]
  _=_:=by
   rw [integral_add ((integrable_sigma_call ..).mul_const _) (integrable_const _),
     integral_mul_const,integral_const,smul_eq_mul,sigma_univ]
lemma H1_tensor_le (a b:ℝ):
  H1 (X ⊗ Y) (a+b)≤H1 X a*mass Y+mass X*H1 Y b:=by
 rw [H1_tensor,H1_eq_integral X]
 calc
  _ ≤ ∫ x,max (-(x+a)) 0*mass Y+H1 Y b ∂sigma X:=by
   refine integral_mono_of_nonneg (Eventually.of_forall fun x ↦ H1_nonneg ..)
    (((integrable_sigma_put X a).mul_const _).add (integrable_const _))
    (Eventually.of_forall fun x ↦ ?_)
   dsimp only
   rcases le_total (-(x+a)) 0 with h|h
   · rw [max_eq_right h,zero_mul,zero_add]
     exact antitone_H1 Y (by linarith)
   · rw [max_eq_left h]
     linarith only [H1_sub_H1_le Y (show x+(a+b)≤b by linarith)]
  _=_:=by
   rw [integral_add ((integrable_sigma_put ..).mul_const _) (integrable_const _),
     integral_mul_const,integral_const,smul_eq_mul,sigma_univ]
lemma deviation_tensor_le (s t:ℝ):
  deviation (X ⊗ Y) (s+t)≤deviation X s*mass Y+mass X*deviation Y t:=by
 unfold deviation
 rw [neg_add]
 linarith only [H0_tensor_le X Y (-s) (-t),H1_tensor_le X Y (-s) (-t)]
variable {X Y} {s t:ℝ}
lemma SlopesGE.tensor (hx:SlopesGE X s) (hy:SlopesGE Y t):
  SlopesGE (X ⊗ Y) (s+t):=by
 refine le_antisymm ?_ (H1_nonneg ..)
 rw [neg_add]
 unfold SlopesGE at hx hy
 simpa only [hx,hy,zero_mul,mul_zero,add_zero] using H1_tensor_le X Y (-s) (-t)
variable (Y)
lemma Semistable.H0_tensor (h:Semistable X s) (b:ℝ):
  H0 (X ⊗ Y) b=mass X*H0 Y (s+b):=by
 rw [BSD.P2.H.H0_tensor, ← sigma_univ, ← smul_eq_mul, ← integral_const]
 rw [semistable_iff_ae] at h
 exact integral_congr_ae (h.mono fun x hx ↦ by dsimp only; rw [hx])
variable (X)
lemma ae_sigma_tensor_iff {p:ℝ → Prop} (hp:MeasurableSet {x | p x}):
  (∀ᵐ z ∂sigma (X ⊗ Y),p z) ↔ ∀ᵐ x ∂sigma X, ∀ᵐ y ∂sigma Y,p (x+y):=by
 have hm:Measurable (fun z:ℝ×ℝ ↦ z.1+z.2):=by fun_prop
 rw [sigma_tensor,Measure.conv,ae_map_iff hm.aemeasurable hp]
 exact Measure.ae_prod_iff_ae_ae (hm hp)
lemma integrable_sigma_tensor_inner (f:ℝ → ℝ)
  (hf:Integrable f (sigma (X ⊗ Y))):
  Integrable (fun x ↦ ∫ y,f (x+y) ∂sigma Y) (sigma X):=by
 rw [sigma_tensor,Measure.conv] at hf
 exact (hf.comp_measurable (by fun_prop)).integral_prod_left
lemma integrable_H0_tensor (b:ℝ):
  Integrable (fun x ↦ H0 Y (x+b)) (sigma X):=by
 refine (integrable_sigma_tensor_inner X Y _ (integrable_sigma_call _ b)).congr ?_
 simp_rw [H0_eq_integral]
 exact Eventually.of_forall fun x ↦ integral_congr_ae (Eventually.of_forall fun y ↦ by
  dsimp only; rw [add_comm x y,add_assoc])
end CurveBSD.BSD.P2.H
end
section
open Filter
open CategoryTheory
open CurveBSD CategoryTheory
namespace CurveBSD.BSD.P2.H
open CurveBSD
open CategoryTheory CategoryTheory CategoryTheory.Limits
variable {A:Arith} {X Y:A.C} {S:Subobject X} {b s t:ℝ}
lemma SlopesLE.of_mono (h:SlopesLE Y s) (f:X ⟶ Y) [Mono f]:SlopesLE X s:=
 le_antisymm ((H0_le_of_mono f _).trans_eq h) (H0_nonneg ..)
lemma SlopesGE.of_genEpi (h:SlopesGE X s) (f:X ⟶ Y) [Epi (A.η.map f)]:SlopesGE Y s:=
 le_antisymm ((H1_le_of_genEpi f _).trans_eq h) (H1_nonneg ..)
lemma SlopesGE.of_epi (h:SlopesGE X s) (f:X ⟶ Y) [Epi f]:SlopesGE Y s:=
 h.of_genEpi f
lemma geSub_eq_bot_iff [Bundle X]:geSub X s=⊥ ↔ geCut X s=⊥:=by
 refine ⟨fun h ↦ ?_,fun h ↦ ?_⟩
 · rw [← liftCut_geSub,h,liftCut_bot]
 · rw [geSub,h,sat_bot]
lemma SlopesLT.of_mono (h:SlopesLT Y s) (f:X ⟶ Y) [Mono f]:SlopesLT X s:=by
 apply Subobject.push_injective f
 rw [Subobject.push_bot]
 exact le_bot_iff.mp ((push_geSub_le f s).trans_eq h)
lemma SlopesGE.image_le (h:SlopesGE X s) (f:X ⟶ Y):
  imageSubobject f≤geSub Y s:=by
 rw [← Subobject.push_top, ← slopesGE_iff.mp h]
 exact push_geSub_le f s
lemma SlopesGE.hom_eq_zero (hx:SlopesGE X s) (hy:SlopesLT Y s) (f:X ⟶ Y):
  f=0:=
 Subobject.image_eq_bot_iff.mp <| le_bot_iff.mp ((hx.image_le f).trans_eq hy)
lemma Winning.ge (h:Winning S s):SlopesGE (S:A.C) s:=by
 rw [SlopesGE,H1,sub_eq_zero]
 exact le_antisymm ((H0_sub_le S _).trans_eq h.value.symm) (chi_le_H0 ..)
lemma slopesGE_geSub (X:A.C) (s:ℝ):SlopesGE (geSub X s:A.C) s:=
 (winning_geSub X s).ge
section Extensions
variable {Z:A.C} {f:X ⟶ Y} {g:Y ⟶ Z} [Mono f]
end Extensions
open Filter SharedCat
open scoped Topology
end CurveBSD.BSD.P2.H
end
section
open CategoryTheory
open CurveBSD CategoryTheory
namespace CurveBSD.BSD.P2.H
open CurveBSD
open SharedCat CategoryTheory CategoryTheory MeasureTheory Filter Set
variable {A:Arith} {X Y:A.C} {s t:ℝ}
lemma slopesLT_iff_ae [Bundle X]:
  SlopesLT X s ↔ ∀ᵐ x ∂sigma X,x<s:=by
 rw [SlopesLT,geSub_eq_bot_iff, ← size_eq_zero, ← sigma_Ici,ae_iff]
 simp only [not_lt]
 exact measureReal_eq_zero_iff (measure_ne_top _ _)
lemma sigma_eq_of_H0_eq (h : ∀ b,H0 X b=H0 Y b):sigma X=sigma Y:=by
 refine sigma_eq_of_Ici X (fun s ↦ ?_)
 rw [sigma_Ici]
 have hx:=deriv_right_H0 X (-s)
 simp_rw [h] at hx
 simpa only [neg_neg] using tendsto_nhds_unique (deriv_right_H0 Y (-s)) hx
open CategoryTheory.Limits
lemma SlopesLT.ae (h:SlopesLT X s):
  ∀ᵐ x ∂sigma X,x<s:=by
 let:=h.le.bundle
 exact slopesLT_iff_ae.mp h
lemma SlopesLE.ae (h:SlopesLE X s):
  ∀ᵐ x ∂sigma X, x ≤ s := by
 let:=h.bundle
 exact (slopesLE_iff_ae X s).mp h
open CategoryTheory.MonoidalCategory
variable [TensorSlope A] [Bundle X] [Bundle Y]
lemma SlopesLE.tensor_lt (hx:SlopesLE X s) (hy:SlopesLT Y t):
  SlopesLT (X ⊗ Y) (s+t):=by
 rw [slopesLT_iff_ae,ae_sigma_tensor_iff X Y measurableSet_Iio]
 exact hx.ae.mono fun _ h ↦ hy.ae.mono fun _ k ↦ add_lt_add_of_le_of_lt h k
end CurveBSD.BSD.P2.H
end
section
open CategoryTheory
open CategoryTheory
namespace CurveBSD
open CategoryTheory CategoryTheory MonoidalCategory Filter Topology
namespace BSD.P2.Edges.Opp
open H hiding Cut
open SharedCat
structure Glass (A:Arith) where
 obj:A.C
 [neutral:Neutral obj]
noncomputable instance projection1562L29p1:BsdAux.TypeOf (@Glass.neutral) := @Glass.neutral
variable {A:Arith} {U:Glass A}
def Cut (U:Glass A):=(H.Cut U.obj)ᵒᵈ
instance:CompleteLattice (Cut U):=inferInstanceAs (CompleteLattice (_ᵒᵈ))
instance:MetricSpace (Cut U):=inferInstanceAs (MetricSpace (_ᵒᵈ))
instance:CompleteSpace (Cut U):=inferInstanceAs (CompleteSpace (_ᵒᵈ))
instance:LengthLattice (Cut U):=inferInstanceAs (LengthLattice ((H.Cut U.obj)ᵒᵈ))
def pr (x:Cut U):H.Cut U.obj:=x
def du (U:Glass A) (x:H.Cut U.obj):Cut U:=x
section
variable {L:Type*} [Lattice L] [BoundedOrder L] [MetricSpace L] [LengthLattice L] {x y z:L}
lemma size_mod (x y:L):size (x⊔y)+size (x⊓y)=size x+size y:=
 (add_comm ..).trans (size_inf_add_size_sup ..)
theorem size_sup_le (x y : L) : size (x ⊔ y) ≤ size x + size y :=
 (size_mod x y).le.trans' (le_add_of_nonneg_right (size_nonneg _))
lemma dirDist_of_le (h:x≤y):dirDist x y=0:=by
 rw [dirDist,inf_of_le_left h,sub_self]
lemma dirDist_of_ge (h:y≤x):dirDist x y=size x-size y:=by
 rw [dirDist,inf_of_le_right h]
@[simp] theorem dirDist_nonpos:dirDist x y≤0 ↔ x≤y:=by
 refine ⟨fun h => ?_,fun h => (dirDist_of_le h).le⟩
 have:x⊓y=x:=eq_of_le_of_size_le inf_le_left (sub_nonpos.mp h)
 exact inf_eq_left.mp this
@[simp] theorem dirDist_self (x:L):dirDist x x=0:=dirDist_of_le le_rfl
@[simp] theorem dirDist_bot (x:L):dirDist x ⊥=size x:=by simp [dirDist]
@[simp] theorem bot_dirDist (x:L):dirDist ⊥ x=0:=dirDist_of_le bot_le
@[simp] theorem dirDist_top (x:L):dirDist x ⊤=0:=dirDist_of_le le_top
theorem size_le_add_dirDist (x y : L) : size x ≤ size y + dirDist x y :=
 sub_le_iff_le_add'.mp (size_sub_le_dirDist x y)
lemma dirDist_mono_left (h:x≤y) (z:L):dirDist x z≤dirDist y z:=by
 rw [dirDist_eq_size_sup_sub,dirDist_eq_size_sup_sub]
 exact sub_le_sub_right (size_mono (sup_le_sup_right h z)) _
lemma dirDist_anti_right (x:L) (h:y≤z):dirDist x z≤dirDist x y:=
 sub_le_sub_left (size_mono (inf_le_inf le_rfl h)) _
lemma dirDist_sup_of_le (x:L) (h:y≤z):dirDist (x⊔y) z=dirDist x z:=by
 rw [dirDist_eq_size_sup_sub,dirDist_eq_size_sup_sub,sup_assoc,sup_of_le_right h]
lemma dirDist_inf_of_le (h:x≤z) (y:L):dirDist x (y⊓z)=dirDist x y:=by
 rw [dirDist,dirDist,inf_comm y, ← inf_assoc,inf_of_le_left h]
@[simp] theorem sup_dirDist_right (x y:L):dirDist (x⊔y) y=dirDist x y:=dirDist_sup_of_le _ le_rfl
@[simp] theorem sup_dirDist_left (x y:L):dirDist (x⊔y) x=dirDist y x:=by
 rw [sup_comm,sup_dirDist_right]
@[simp] theorem dirDist_inf_self_right (x y:L):dirDist y (x⊓y)=dirDist y x:=dirDist_inf_of_le le_rfl _
@[simp] theorem dirDist_inf_self_left (x y:L):dirDist x (x⊓y)=dirDist x y:=by
 rw [inf_comm,dirDist_inf_self_right]
lemma dirDist_chain_left (h:x≤y) (z:L):
  dirDist y z=dirDist y (x⊔z)+dirDist x z:=by
 simp only [dirDist_eq_size_sup_sub, ← sup_assoc,sup_of_le_left h]
 rw [sub_add_sub_cancel]
lemma dirDist_chain_right (x:L) (h:y≤z):
  dirDist x y=dirDist x z+dirDist (x⊓z) y:=by
 simp only [dirDist,inf_assoc,inf_of_le_right h]
 rw [sub_add_sub_cancel]
lemma dirDist_sup (x z y w:L):
  dirDist (x⊔z) (y⊔w)≤dirDist x y+dirDist z w:=
 (dirDist_triangle _ (y⊔z) _).trans (add_le_add (dirDist_sup_right_le ..) (dirDist_sup_left_le ..))
lemma dirDist_sup_le (x y z:L):dirDist (x⊔y) z≤dirDist x z+dirDist y z:=by
 simpa only [sup_idem] using dirDist_sup x y z z
section Finset
variable {ι:Type*}
lemma dirDist_fin_sup (s:Finset ι) (f g:ι → L):
  dirDist (s.sup f) (s.sup g) ≤ ∑ i∈s,dirDist (f i) (g i):=by
 classical
 induction s using Finset.induction_on with
 | empty => simp
 | @insert i s h ih =>
   rw [Finset.sup_insert,Finset.sup_insert,Finset.sum_insert h]
   exact (dirDist_sup ..).trans (add_le_add le_rfl ih)
lemma dirDist_fin_sup_le (s:Finset ι) (f:ι → L) (z:L):
  dirDist (s.sup f) z ≤ ∑ i∈s,dirDist (f i) z:=
 (dirDist_anti_right _ (Finset.sup_le fun _ _ => le_rfl)).trans (dirDist_fin_sup ..)
lemma dirDist_shrink_eq (s:Finset ι) (f g:ι → L) (z:L)
  (h : ∀ i∈s,g i≤f i)
  (he:(∑ i∈s,dirDist (f i) z)≤dirDist (s.sup f) z):
  dirDist (s.sup g) z = ∑ i∈s,dirDist (g i) z:=by
 refine le_antisymm (dirDist_fin_sup_le ..) ?_
 have hsum : ∑ i∈s,dirDist (f i) z =
   (∑ i∈s,dirDist (f i) (g i⊔z))+(∑ i∈s,dirDist (g i) z):=by
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i hi => dirDist_chain_left (h i hi) _
 have hs : s.sup g ≤ s.sup f := Finset.sup_mono_fun h
 have hd:dirDist (s.sup f) (s.sup g⊔z) ≤ ∑ i∈s,dirDist (f i) (g i⊔z):=
  (dirDist_anti_right _ (Finset.sup_le fun _ hi =>
   sup_le_sup_right (Finset.le_sup (f:=g) hi) _)).trans (dirDist_fin_sup ..)
 linarith only [hsum,he,hd,dirDist_chain_left hs z]
end Finset
end
def dim (U:Glass A):=size (⊤:Cut U)
def cod (x:Cut U):=dim U-size x
lemma size_pr (x:Cut U):size x=P2.H.mass U.obj-size (pr x):=by
 exact (size_toDual (pr x)).trans (congrArg (· - _) (size_top _))
lemma dim_mass (U:Glass A):dim U=P2.H.mass U.obj:=by
 rw [dim,size_pr]
 rw [show pr ⊤=(⊥:H.Cut U.obj) from rfl]
 simp
lemma cod_pr (x:Cut U):cod x=size (pr x):=by
 rw [cod,dim_mass,size_pr,sub_sub_cancel]
lemma dirDist_pr (x y:Cut U):dirDist x y=dirDist (pr y) (pr x):=
 dirDist_toDual (pr x) (pr y)
lemma dim_nonneg (U:Glass A):0≤dim U:=size_nonneg _
lemma size_le (x:Cut U):size x≤dim U:=size_mono le_top
@[simp] theorem size_cut_top:size (⊤:Cut U)=dim U:=rfl
lemma size_add_cod (x:Cut U):size x+cod x=dim U:=add_sub_cancel ..
@[simp] theorem cod_bot:cod (⊥:Cut U)=dim U:=by simp [cod]
@[simp] theorem cod_top:cod (⊤:Cut U)=0:=by simp [cod]
@[simp] theorem top_dirDist (x:Cut U):dirDist ⊤ x=cod x:=dirDist_of_ge le_top
lemma cod_nonneg (x:Cut U):0≤cod x:=sub_nonneg.mpr (size_le x)
lemma cod_le (x:Cut U):cod x≤dim U:=sub_le_self _ (size_nonneg _)
variable {x y:Cut U}
lemma cod_anti (h:x≤y):cod y≤cod x:=sub_le_sub_left (size_mono h) _
@[simp] theorem cod_eq_zero:cod x=0 ↔ x=⊤:=by
 rw [← top_dirDist,dirDist_eq_zero,top_le_iff]
@[simp] theorem cod_eq_dim:cod x=dim U ↔ x=⊥:=by
 rw [cod,sub_eq_self,size_eq_zero]
lemma cod_eq_of_le (h:x≤y) (g:cod x≤cod y):x=y:=
 eq_of_le_of_size_le h (sub_le_sub_iff_left _ |>.mp g)
lemma dirDist_cod (x y:Cut U):dirDist x y=cod y-cod (x⊔y):=by
 rw [dirDist_eq_size_sup_sub,cod,cod,sub_sub_sub_cancel_left]
lemma dirDist_cod' (x y:Cut U):dirDist x y=cod (x⊓y)-cod x:=by
 rw [dirDist,cod,cod,sub_sub_sub_cancel_left]
def Ratl (x:Cut U):=Rational (pr x)
def cost (x:Cut U) := -cutDeg (pr x)
lemma Ratl.primal (hx:Ratl x):Rational (pr x):=hx
lemma Ratl.inf (hx:Ratl x) (hy:Ratl y):Ratl (x⊓y):=
 hx.primal.sup hy
lemma Ratl.sup (hx:Ratl x) (hy:Ratl y):Ratl (x⊔y):=
 hx.primal.inf hy
lemma cost_nonneg (x:Cut U):0≤cost x:=
 neg_nonneg.mpr (cutDeg_nonpos _)
lemma Ratl.nonneg (_:Ratl x):0≤cost x:=cost_nonneg _
lemma cost_submod (hx:Ratl x) (hy:Ratl y):
  cost (x⊔y)+cost (x⊓y)≤cost x+cost y:=by
 unfold cost
 rw [← neg_add, ← neg_add,neg_le_neg_iff]
 exact (hx.primal.supermodular hy).trans_eq (add_comm ..)
lemma cost_sup_le (hx:Ratl x) (hy:Ratl y):cost (x⊔y)≤cost x+cost y:=
 (le_add_of_nonneg_right (hx.inf hy).nonneg).trans (cost_submod hx hy)
lemma cost_inf_le (hx:Ratl x) (hy:Ratl y):cost (x⊓y)≤cost x+cost y:=
 (le_add_of_nonneg_left (hx.sup hy).nonneg).trans (cost_submod hx hy)
structure Free (x:Cut U):Prop where
 rat:Ratl x
 cost_zero:cost x=0
lemma free_pr:Free x ↔ Clear (pr x):=
 ⟨fun h => ⟨h.rat,neg_eq_zero.mp h.cost_zero⟩,
  fun h => ⟨h.rational,neg_eq_zero.mpr h.cutDeg_zero⟩⟩
@[simp] lemma free_bot:Free (⊥:Cut U):=free_pr.mpr (clear_top _)
@[simp] lemma free_top:Free (⊤:Cut U):=free_pr.mpr (clear_bot _)
@[simp] lemma rat_bot:Ratl (⊥:Cut U):=free_bot.rat
@[simp] lemma rat_top:Ratl (⊤:Cut U):=free_top.rat
@[simp] lemma cost_bot:cost (⊥:Cut U)=0:=free_bot.cost_zero
@[simp] lemma cost_top:cost (⊤:Cut U)=0:=free_top.cost_zero
lemma cost_closed (r:ℝ):IsClosed {x:Cut U | Ratl x∧cost x≤r}:=by
 change IsClosed {x:H.Cut U.obj | Rational x ∧ -cutDeg x≤r}
 simpa only [neg_le] using isClosed_cutDeg U.obj (-r)
namespace Free
lemma sup_cost (hx:Free x) (hy:Ratl y):cost (x⊔y)≤cost y:=by
 simpa only [hx.cost_zero,zero_add] using cost_sup_le hx.rat hy
lemma inf_cost (hx:Free x) (hy:Ratl y):cost (x⊓y)≤cost y:=by
 simpa only [hx.cost_zero,zero_add] using cost_inf_le hx.rat hy
lemma sup (hx:Free x) (hy:Free y):Free (x⊔y):=
 ⟨hx.rat.sup hy.rat,le_antisymm ((hx.sup_cost hy.rat).trans hy.cost_zero.le)
  (hx.rat.sup hy.rat).nonneg⟩
lemma inf (hx:Free x) (hy:Free y):Free (x⊓y):=
 ⟨hx.rat.inf hy.rat,le_antisymm ((hx.inf_cost hy.rat).trans hy.cost_zero.le)
  (hx.rat.inf hy.rat).nonneg⟩
end Free
lemma cost_closed_epigraph:IsClosed {p:Cut U×ℝ | Ratl p.1∧cost p.1≤p.2}:=by
 rw [← isOpen_compl_iff,isOpen_iff_mem_nhds]
 intro p hp
 obtain ⟨r,hr,hr'⟩ : ∃ r:ℝ,p.2<r∧p.1∉{x | Ratl x∧cost x≤r}:=by
  by_cases hx:Ratl p.1
  · have h:p.2<cost p.1:=lt_of_not_ge fun h => hp ⟨hx,h⟩
    obtain ⟨r,hr,hr'⟩:=exists_between h
    exact ⟨r,hr,fun h => hr'.not_ge h.2⟩
  · exact ⟨_,lt_add_one _,fun h => hx h.1⟩
 filter_upwards [continuous_snd.continuousAt.eventually (gt_mem_nhds hr),
  continuous_fst.continuousAt.eventually ((cost_closed _).isOpen_compl.mem_nhds hr')]
  with q h h'
 exact fun k => h' ⟨k.1,k.2.trans h.le⟩
end BSD.P2.Edges.Opp
end CurveBSD
end
section
open Filter
namespace CurveBSD.BSD.H.Row
open Flat Filter Topology Mat
open scoped Classical ENNReal
variable {J K:Type} [Field K] {A B C D:Shape J} {m:Hub J K}
open Plane
variable {e:Axis} {g l:Lot J} {d:ℝ}
variable {p q p' q':Plane m A} {u v:Plane m B}
structure Good (e:Axis) (g:Lot J) (p:Plane m A):Prop where
 fits:g.Fits A
 fin : ∀ {d},0<d → rate e g.val d p (base m A) ≠ ∞
namespace Good
lemma opp_opp (hp:Good e g p):Good (rev (rev e)) g p:=by simpa
lemma fin' (hq:Good (rev e) g q) (hd:0<d):
  rate e g.val d (base m A) q ≠ ∞ := by
 rw [← rate_rev hd]; exact hq.fin hd
lemma finite (hp:Good e g p) (hq:Good (rev e) g q) (hd:0<d):
  rate e g.val d p q ≠ ∞ := by
 have h:=rate_sq hd (hp.fin (half_pos hd)) (hq.fin' (half_pos hd))
 have:=ne_top_of_le_ne_top (ENNReal.mul_ne_top
  (hp.fin (half_pos hd)) (hq.fin' (half_pos hd))) h
 intro he; exact this (by simp [he,sq])
lemma of_le (hp:Good e g p) (h:p'≤p):Good e g p':=
 ⟨hp.fits,fun hd => ne_top_of_le_ne_top (hp.fin hd) (rate_mono hd h le_rfl)⟩
lemma origin (h:g.Fits A):Good e g (base m A):=
 ⟨h,fun hd => by rw [rate_mass hd h]; exact ENNReal.ofReal_ne_top⟩
lemma shift (hp:Good e g p) (c):Good e g (shift c p):=
 ⟨hp.fits,fun hd => by rw [rate_shift hd]; exact ENNReal.mul_ne_top (fire_ne_top _ _) (hp.fin hd)⟩
lemma sup (hp:Good e g p) (hp':Good e g p'):Good e g (p⊔p'):=
 ⟨hp.fits,fun hd => ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hp.fin hd,hp'.fin hd⟩)
  (rate_sup hd ..)⟩
lemma act (hp:Good e g p) (hb:g.Fits B)
  {a:Mat B A K} (ha:m.Limited a):Good e g (act a p):=by
 obtain ⟨c,h⟩:=ha.tr
 exact ⟨hb,fun hd => by
  rw [rate_act hd]; exact hp.finite (((origin hp.fits).shift c).of_le h) hd⟩
lemma basis (hp:Good e g p) {a:Mat B A K} {b} (ha:m.Basis a b):
  Good e g (Plane.act a p):=hp.act (ha.fits hp.fits) ha.ha
lemma sum (hp:Good e g p) (hu:Good e g u):Good e g (p.sum u):=by
 have hf:=hp.fits.add hu.fits
 exact (hp.act hf (m.limited_inl ..)).sup (hu.act hf (m.limited_inr ..))
lemma ten (hp:Good e g p) (hu:Good e l u):
  Good e (g*l) (p.ten u):=by
 constructor
 · exact hp.fits.mul hu.fits
 · intro d hd
   change rate e (g.val*l.val) _ _ _ ≠ ∞
   rw [← ten_base,rate_ten hd g.property l.property (hp.fin hd) (hu.fin hd)]
   exact ENNReal.mul_ne_top (hp.fin hd) (hu.fin hd)
end Good
def Q (e:Axis) (g:Lot J) (d:ℝ) (p q:Plane m A):ℝ:=
 (rate e g.val d p q).toReal
lemma Q_nonneg:0≤Q e g d p q:=ENNReal.toReal_nonneg
section
variable (hd:0<d)
include hd
lemma Q_rev (p q:Plane m A):
  Q (rev e) g d q p=Q e g d p q:=by rw [Q,rate_rev hd]; rfl
lemma Q_act (p:Plane m A) (q:Plane m B) (a:Mat B A K):
  Q e g d (act a p) q=Q e g d p (act a.tr q):=by rw [Q,rate_act hd]; rfl
lemma Q_act' (p:Plane m A) (q:Plane m B) (a:Mat A B K):
  Q e g d p (act a q)=Q e g d (act a.tr p) q:=by rw [Q,rate_act' hd]; rfl
lemma Q_shift (c) (p q:Plane m A):
  Q e g d (shift c p) q=Real.exp (c/d)*Q e g d p q:=by
 rw [Q,rate_shift hd,ENNReal.toReal_mul,fire_coe,ENNReal.toReal_ofReal (by positivity)]
 rfl
lemma Q_shift' (c) (p q:Plane m A):
  Q e g d p (shift c q)=Real.exp (c/d)*Q e g d p q:=by
 rw [← Q_rev hd,Q_shift hd,Q_rev hd]
lemma Q_mass (h:g.Fits A):Q e g d (base m A) (base m A)=g.size m A:=by
 rw [Q,rate_mass hd h,ENNReal.toReal_ofReal h.nonneg]
lemma Q_mono (hp:Good e g p') (hq:Good (rev e) g q')
  (h:p≤p') (k:q≤q'):Q e g d p q≤Q e g d p' q':=
 ENNReal.toReal_mono (hp.finite hq hd) (rate_mono hd h k)
lemma Q_sum (hp:Good e g p) (hq:Good (rev e) g q)
  (hu:Good e g u) (hv:Good (rev e) g v):
  Q e g d (p.sum u) (q.sum v)=Q e g d p q+Q e g d u v:=by
 rw [Q,rate_sum hd]
 exact ENNReal.toReal_add (hp.finite hq hd) (hu.finite hv hd)
lemma Q_ten (hp:Good e g p) (hq:Good (rev e) g q)
  (hu:Good e l u) (hv:Good (rev e) l v):
  Q e (g*l) d (p.ten u) (q.ten v)=Q e g d p q*Q e l d u v:=by
 unfold Q
 rw [← ENNReal.toReal_mul,← rate_ten hd g.property l.property (hp.finite hq hd) (hu.finite hv hd)]
 rfl
lemma Q_sup (hp:Good e g p) (hp':Good e g p') (hq:Good (rev e) g q):
  Q e g d (p⊔p') q≤Q e g d p q+Q e g d p' q:=by
 unfold Q
 rw [← ENNReal.toReal_add (hp.finite hq hd) (hp'.finite hq hd)]
 exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hp.finite hq hd,hp'.finite hq hd⟩)
  (rate_sup hd ..)
lemma Q_sup' (hp:Good e g p) (hq:Good (rev e) g q) (hq':Good (rev e) g q'):
  Q e g d p (q⊔q')≤Q e g d p q+Q e g d p q':=by
 simpa only [Q_rev hd] using Q_sup hd hq hq' hp.opp_opp
lemma Q_triangle {i:Mat A B K} {j:Mat A C K} {v:Plane m C}
  (hp:Good e g p) (hq:Good (rev e) g q)
  (h:act i u≤p) (k:act j v≤q) (z:(Mat.mm i.tr j)=0):
  Q e g d u (act i.tr q)+Q e g d (act j.tr p) v≤Q e g d p q:=by
 have ht:=rate_triangle (n:=g.val) (e:=e) hd h k z
 obtain ⟨hl,hr⟩:=ENNReal.add_ne_top.mp (ne_top_of_le_ne_top (hp.finite hq hd) ht)
 unfold Q
 rw [← ENNReal.toReal_add hl hr]; exact ENNReal.toReal_mono (hp.finite hq hd) ht
lemma Q_cross (hp:Good e g p) (hp':Good e g p')
  (hq:Good (rev e) g q) (hq':Good (rev e) g q'):
  Q e g d p' q+Q e g d p q'≤Q e g d (p⊔p') (q⊔q')+Q e g d p' q':=by
 have h:=(hp.sup hp').finite (hq.sup hq') hd
 unfold Q
 rw [← ENNReal.toReal_add (hp'.finite hq hd) (hp.finite hq' hd),
  ← ENNReal.toReal_add h (hp'.finite hq' hd)]
 exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨h,hp'.finite hq' hd⟩) (rate_cross hd ..)
lemma Q_mid (hp:Good e g p) (hq:Good (rev e) g q):
  Q e g d p q ≤
   (Q e g (d/2) p (base m A)+Q (rev e) g (d/2) q (base m A))/2:=by
 have h:=half_pos hd
 rw [Q_rev h]
 set x:=Q e g (d/2) p (base m A)
 set y:=Q e g (d/2) (base m A) q
 have h1:Q e g d p q ^2≤x*y:=by
  unfold x y Q
  rw [← ENNReal.toReal_mul,← ENNReal.toReal_pow]
  exact ENNReal.toReal_mono (ENNReal.mul_ne_top (hp.fin h) (hq.fin' h))
   (rate_sq hd (hp.fin h) (hq.fin' h))
 exact le_of_sq_le_sq (h1.trans (by nlinarith [sq_nonneg (x-y)]))
  (div_nonneg (add_nonneg Q_nonneg Q_nonneg) (by norm_num))
end
def R (e:Axis) (d:ℝ) (p q:Plane m A):=
 (rate e A.card d p q).toReal
lemma R_nonneg:0≤R e d p q:=ENNReal.toReal_nonneg
lemma Q_size (hd:0<d) (h:g.Fits A) (ha:0<g.size m A) (p q:Plane m A):
  Q e g d p q=g.size m A*R e d p q:=by
 rw [Q,rate_size hd h ha,ENNReal.toReal_mul,ENNReal.toReal_ofReal ha.le,R]
lemma Good.finite_row (hp:Good e g p) (hq:Good (rev e) g q)
  (hd:0<d) (ha:0<g.size m A):
  rate e A.card d p q ≠ ∞ := by
 intro he; apply hp.finite hq hd
 rw [rate_size hd hp.fits ha,he,ENNReal.mul_top (by positivity)]
lemma Q_interp {s t} (hs:0<s) (hst:s≤t)
  (hp:Good e g p) (hq:Good (rev e) g q):
  Q e g t p q≤Q e g s p q ^(s/t)*g.size m A ^(1-s/t):=by
 rcases hst.eq_or_lt with rfl|h
 · simp [hs.ne']
 have ht:=hs.trans h
 have k:=hp.finite hq hs
 have mov:=rate_move hs h hp.fits k
 have hn:0≤1-s/t:=sub_nonneg.mpr ((div_le_one ht).mpr hst)
 have mov':=ENNReal.toReal_mono (ENNReal.mul_ne_top
  (ENNReal.rpow_ne_top_of_nonneg (by positivity) k)
  (ENNReal.rpow_ne_top_of_nonneg hn ENNReal.ofReal_ne_top)) mov
 rw [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ← ENNReal.toReal_rpow,
  ENNReal.toReal_ofReal hp.fits.nonneg] at mov'
 exact mov'
lemma Q_null (hd:0<d) (hp:Good e g p) (hq:Good (rev e) g q)
  (hz:g.size m A=0):Q e g d p q=0:=by
 have h:=Q_interp (half_pos hd) (half_le_self hd.le) hp hq
 rw [hz,show 1-d/2/d=1/2 by field_simp; ring,Real.zero_rpow (by norm_num),mul_zero] at h
 exact h.antisymm Q_nonneg
lemma Q_move {s t} (hs:0<s) (hst:s≤t)
  (hp:Good e g p) (hq:Good (rev e) g q):
  t * (Q e g t p q - g.size m A) ≤ s * (Q e g s p q - g.size m A) := by
 have ht:=hs.trans_le hst
 have hn:0≤1-s/t:=sub_nonneg.mpr ((div_le_one ht).mpr hst)
 have h:=(Q_interp hs hst hp hq).trans
  (Real.geom_mean_le_arith_mean2_weighted (by positivity) hn Q_nonneg hp.fits.nonneg (by ring))
 refine (mul_le_mul_of_nonneg_left (sub_le_sub_right h (g.size m A)) ht.le).trans_eq ?_
 field_simp; ring
structure Opp (e:Axis) (g:Lot J) (p q:Plane m A):Prop where
 left:Good e g p
 right:Good (rev e) g q
 equal : ∀ {d},0<d → Q e g d p q=g.size m A
namespace Opp
lemma fits (h:Opp e g p q):g.Fits A:=h.left.fits
lemma origin (h:g.Fits A):Opp e g (base m A) (base m A):=
 ⟨.origin h,.origin h,fun hd => Q_mass hd h⟩
lemma flip (h:Opp e g p q):Opp (rev e) g q p:=
 ⟨h.right,h.left.opp_opp,fun hd => (Q_rev hd ..).trans (h.equal hd)⟩
lemma one (h:Opp e g p q) (ha:0<g.size m A) (hd:0<d):
  R e d p q=1:=by
 apply mul_left_cancel₀ (a:= (g.size m A:ℝ)) (by positivity)
 rw [← Q_size hd h.fits ha,h.equal hd,mul_one]
lemma shift (h:Opp e g p q) (v):
  Opp e g (shift v p) (shift (-v) q):=by
 refine ⟨h.left.shift _,h.right.shift _,?_⟩
 intro d hd
 rw [Q_shift hd,Q_shift' hd,h.equal hd, ← mul_assoc, ← Real.exp_add]
 simp [neg_div]
lemma basis (h:Opp e g p q) {a:Mat B A K} {b} (ha:m.Basis a b):
  Opp e g (act a p) (act b.tr q):=by
 refine ⟨h.left.basis ha,h.right.basis ha.symm.tr,?_⟩
 intro d hd
 rw [Q_act hd,ha.tr.act_ab,h.equal hd,ha.size]
lemma sum (h:Opp e g p q) (k:Opp e g u v):Opp e g (p.sum u) (q.sum v):=by
 refine ⟨h.left.sum k.left,h.right.sum k.right,?_⟩
 intro d hd
 rw [Q_sum hd h.left h.right k.left k.right,h.equal hd,k.equal hd,Lot.size_add h.fits k.fits]
lemma ten (h:Opp e g p q) (k:Opp e l u v):Opp e (g*l) (p.ten u) (q.ten v):=by
 refine ⟨h.left.ten k.left,h.right.ten k.right,?_⟩
 intro d hd
 rw [Q_ten hd h.left h.right k.left k.right,h.equal hd,k.equal hd,Lot.size_mul h.fits k.fits]
end Opp
def Aligned (e:Axis) (g:Lot J) (p:Plane m A) := ∃ q,Opp e g p q
lemma Opp.aligned (h:Opp e g p q):Aligned e g p:=⟨_,h⟩
namespace Aligned
lemma good (h:Aligned e g p):Good e g p:=
 h.elim (fun _ h => h.left)
lemma origin (h:g.Fits A):Aligned e g (base m A):=(Opp.origin h).aligned
lemma shift (h:Aligned e g p) (c):Aligned e g (shift c p):=
 h.elim (fun _ h => (h.shift c).aligned)
lemma basis (h:Aligned e g p) {a:Mat B A K} {b} (ha:m.Basis a b):
  Aligned e g (act a p):=h.elim (fun _ h => (h.basis ha).aligned)
lemma sum (h:Aligned e g p) (k:Aligned e g u):Aligned e g (p.sum u):=by
 obtain ⟨_,h⟩:=h; obtain ⟨_,k⟩:=k; exact (h.sum k).aligned
lemma ten (h:Aligned e g p) (k:Aligned e l u):Aligned e (g*l) (p.ten u):=by
 obtain ⟨_,h⟩:=h; obtain ⟨_,k⟩:=k; exact (h.ten k).aligned
end Aligned
end CurveBSD.BSD.H.Row
end
section
open Filter
namespace CurveBSD
open MeasureTheory Set
open scoped ENNReal
namespace BSD.P2
variable {F L K:Level}
namespace Level
def belowF (h:F≤L) (w:FPlace L):FPlace F:=
 letI:Algebra F L:=(incl h).toAlgebra
 w.below F
lemma below_finite (h:F≤L) (w:FPlace L):
  below h (.finite w) = .finite (belowF h w):=rfl
@[simp] lemma belowF_rfl (h:F≤F) (w:FPlace F):
  belowF h w=w:=
 Place.finite.inj (below_rfl h (.finite w))
@[simp] lemma belowF_trans (h:F≤L) (k:L≤K) (w:FPlace K):
  belowF h (belowF k w)=belowF (h.trans k) w:=
 Place.finite.inj (below_trans h k (.finite w))
@[simp] lemma belowF_base (h:F≤L) (w:FPlace L):
  (belowF h w).below ℚ=w.below ℚ:=
 Place.finite.inj (below_base h (.finite w))
def belowI (h:F≤L) (w:IPlace L):IPlace F:=
 letI:Algebra F L:=(incl h).toAlgebra
 w.below F
lemma below_infinite (h:F≤L) (w:IPlace L):
  below h (.infinite w) = .infinite (belowI h w):=rfl
@[simp] lemma belowI_rfl (h:F≤F) (w:IPlace F):
  belowI h w=w:=
 Place.infinite.inj (below_rfl h (.infinite w))
@[simp] lemma belowI_trans (h:F≤L) (k:L≤K) (w:IPlace K):
  belowI h (belowI k w)=belowI (h.trans k) w:=
 Place.infinite.inj (below_trans h k (.infinite w))
@[simp] lemma belowI_base (h:F≤L) (w:IPlace L):
  (belowI h w).below ℚ=w.below ℚ:=
 Place.infinite.inj (below_base h (.infinite w))
variable (h:F≤L)
@[simp] lemma p_belowF (w:FPlace L):(belowF h w).p=w.p:=
 letI:Algebra F L:=(incl h).toAlgebra
 w.p_below F
lemma restr_image_frobCoset (w:FPlace L) (n:ℤ):
  restr h '' w.frobCoset ℚ n=(belowF h w).frobCoset ℚ n:=
 letI:Algebra F L:=(incl h).toAlgebra
 w.image_frobCoset ℚ F n
lemma restr_conjOver (w:IPlace L):
  restr h (w.conjOver ℚ)=(belowI h w).conjOver ℚ:=by
 let:Algebra F L:=(incl h).toAlgebra
 exact w.restrictNormal_conjOver ℚ F
end Level
namespace Guard
open Level
variable (h:F≤L)
def restrPoint (x:Point L):Point F:=x.map (restrTime h)
@[simp] lemma restrPoint_none:restrPoint h none=none:=rfl
@[simp] lemma restrPoint_some (x):
  restrPoint h (some x)=some (restrTime h x):=rfl
@[simp] lemma radius_restrPoint (x:Point L):
  radius (restrPoint h x)=radius x:=by cases x <;> rfl
section Restriction
variable (w:FPlace L)
@[simp] lemma period_below:period (belowF h w)=period w:=by simp [period]
lemma restrTime_wind (x:L.Time) (k:ℤ) (σ:L.G):
  restrTime h (wind w x k σ) =
  wind (belowF h w) (restrTime h x) k (restr h σ):=by
 apply TimeType.ext <;> simp
lemma image_deck:restrTime h '' deck w=deck (belowF h w):=by
 apply Subset.antisymm
 · rintro _ ⟨x,⟨k,hk,hg⟩,rfl⟩
   refine ⟨k,by simpa, ?_⟩
   rw [← restr_image_frobCoset]
   exact ⟨_,hg,rfl⟩
 · rintro ⟨t,g⟩ ⟨k,hk,hg⟩
   rw [← restr_image_frobCoset] at hg
   change g∈_ at hg
   obtain ⟨g,hg,rfl⟩:=hg
   rw [period_below] at hk
   exact ⟨⟨t,g⟩,⟨k,hk,hg⟩,rfl⟩
lemma SameOrbit.restr {w:FPlace L} {x y} (hxy:SameOrbit w x y):
  SameOrbit (belowF h w) (restrTime h x) (restrTime h y):=by
 rw [sameOrbit_def, ← image_deck, ← map_inv, ← map_mul]
 exact mem_image_of_mem _ hxy
lemma restrPoint_mem_orbit {x z} (hx:x∈points (orbit w z)):
  restrPoint h x∈points (orbit (belowF h w) (restrTime h z)):=by
 cases x with
 | none => simp
 | some x =>
   rw [restrPoint_some,some_mem_points]
   rw [some_mem_points] at hx
   exact SameOrbit.restr h hx
variable (v:IPlace L) (g:L.G)
end Restriction
section Inversion
variable (w:FPlace F)
@[simp] lemma period_smul (g:F.G):period (g•w)=period w:=by
 simp [period,FPlace.p_smul]
@[simp] lemma index_smul (g:F.G):index (g•w)=index w:=
 w.card_inertiaOver_smul g
@[simp] lemma density_smul (g:F.G):density (g•w)=density w:=
 funext fun _ => by simp [density,FPlace.card_upper_smul]
lemma deck_conj {x} (hx:x∈deck w) (c:F.Time):
  c*x*c⁻¹∈deck (c.g•w):=by
 obtain ⟨k,ht,hg⟩:=hx
 refine ⟨k,by simp [ht], ?_⟩
 rw [FPlace.frobCoset_smul]
 exact ⟨x.g,hg,rfl⟩
variable {w} {x y:F.Time}
@[simp] lemma deck_conj_iff (c:F.Time):
  c*x*c⁻¹∈deck (c.g•w) ↔ x∈deck w:=by
 refine ⟨fun h => ?_,fun h => deck_conj w h c⟩
 simpa [mul_assoc] using deck_conj _ h c⁻¹
@[simp] lemma sameOrbit_inv_iff:
  SameOrbit (x.g•w) x⁻¹ y⁻¹ ↔ SameOrbit w x y:=by
 rw [sameOrbit_def,inv_inv]
 convert deck_conj_iff (w:=w) (x:=y⁻¹*x) x using 1
 · simp [mul_assoc]
 · exact ⟨SameOrbit.symm,SameOrbit.symm⟩
lemma SameOrbit.inv (h:SameOrbit w x y):SameOrbit (x.g•w) x⁻¹ y⁻¹:=
 sameOrbit_inv_iff.mpr h
variable (w) (x)
lemma inv_bijOn_orbit:BijOn Inv.inv (orbit w x) (orbit (x.g•w) x⁻¹):=by
 refine ⟨fun _ h => SameOrbit.inv h,inv_injective.injOn,fun y hy => ⟨y⁻¹, ?_,inv_inv y⟩⟩
 rwa [mem_orbit, ← sameOrbit_inv_iff,inv_inv]
def invOrbit:(orbit w x) ≃ orbit (x.g•w) x⁻¹:=
 (inv_bijOn_orbit w x).equiv
@[simp] lemma coe_invOrbit (y):(invOrbit w x y).val=y.val⁻¹:=rfl
@[simp] lemma coe_invOrbit_symm (y):((invOrbit w x).symm y).val=y.val⁻¹:=by
 obtain ⟨_,rfl⟩:=(invOrbit w x).surjective y
 simp
end Inversion
section Spacing
variable (w:FPlace F) {x y:F.Time}
lemma orbit_finite_of_bdd {A:Set F.Time} (h:A⊆orbit w x) {a b:ℝ}
  (ht : ∀ y∈A,y.t∈Icc a b):A.Finite:=by
 obtain ⟨m,hm⟩:=exists_nat_gt ((b-a)/period w)
 rw [div_lt_iff₀ (period_pos w)] at hm
 exact (orbit_ncard h (fun y hy z hz =>
  lt_of_le_of_lt (sub_le_sub (ht z hz).2 (ht y hy).1) hm)).1
lemma orbit_finite_compact {A:Set F.Time} (hc:IsCompact A):
  (orbit w x∩A).Finite:=by
 have h:=hc.image TimeType.continuous_t
 obtain ⟨a,ha⟩:=h.bddBelow
 obtain ⟨b,hb⟩:=h.bddAbove
 apply orbit_finite_of_bdd w inter_subset_left (a:=a) (b:=b)
 intro y hy
 exact ⟨ha (mem_image_of_mem _ hy.2),hb (mem_image_of_mem _ hy.2)⟩
open Filter Topology in
lemma orbit_closed_discrete (x):IsClosed (orbit w x)∧IsDiscrete (orbit w x):=by
 rw [← compl_mem_codiscrete_iff,codiscrete,codiscreteWithin_iff_locallyFiniteComplementWithin]
 intro y _
 obtain ⟨A,hc,hy⟩:=exists_compact_mem_nhds y
 exact ⟨A,hy,by simpa [inter_comm] using orbit_finite_compact w (x:=x) hc⟩
lemma orbit_one:orbit w 1=deck w:=ext fun _ => by simp [mem_orbit,sameOrbit_def]
lemma deck_closed_discrete:IsClosed (deck w)∧IsDiscrete (deck w):=by
 rw [← orbit_one]; apply orbit_closed_discrete
lemma deck_countable:(deck w).Countable:=by
 rw [← orbit_one]; exact countable_coe_iff.mp inferInstance
end Spacing
end Guard
end BSD.P2
end CurveBSD
end
namespace CurveBSD
open MeasureTheory Set
open scoped ENNReal
namespace BSD.P2
namespace Guard
open Level
variable {F K:Level}
section Parts
variable (w:FPlace F)
def base (b:F.Time) (f:F.Time → ℝ≥0∞):ℝ≥0∞ :=
 (index w:ℝ≥0∞)⁻¹ * ∑' z:orbit w b,f z
def shell (b:F.Time) (u:ℝ) (f:F.Time → ℝ≥0∞):ℝ≥0∞ :=
 density w u * ∑' σ:w.upper ℚ u,f ⟨b.t,b.g*σ⟩
lemma upper_orbit (b:F.Time) (u:ℝ) (σ:w.upper ℚ u):
  (⟨b.t,b.g*σ⟩:F.Time)∈orbit w b:=by
 apply (sameOrbit_iff_of_eq ?_).mpr
 swap; · rfl
 simpa using w.upper_le ℚ u σ.prop
private lemma shell_eq (b:F.Time) {u} (hu:0<u) (f):
  shell w b u f =
   ∑' z:orbit w b,(indices w (some b) (some z)).indicator (density w) u*f z:=by
 let φ (σ:w.upper ℚ u):orbit w b:=⟨_,upper_orbit w b u σ⟩
 have inj:Function.Injective φ:=by
  intro σ τ h
  apply Subtype.ext
  exact mul_left_cancel (congrArg (fun z:orbit w b => z.val.g) h)
 rw [← inj.tsum_eq,shell, ← ENNReal.tsum_mul_left]
 · apply tsum_congr
   intro σ
   rw [indicator_of_mem]
   simp [φ,hu]
 · intro z hz
   have:u∈indices w (some b) (some z):=by
    by_contra h
    exact hz (by simp [indicator_of_notMem h])
   exact ⟨⟨_,this.2.2⟩,Subtype.ext (TimeType.ext this.2.1 (mul_inv_cancel_left ..))⟩
private lemma integral_shell {b x} (hx:x∈points (orbit w b)) (y) (f):
  (∫⁻ u in indices w x y,shell w (x.getD b) u f) =
   ∑' z:orbit w b,(∫⁻ u in indices w x y∩indices w x (some z),density w u)*f z:=by
 rcases x with _ | x
 · simp
 rw [some_mem_points] at hx
 simp only [Option.getD_some]
 rw [← orbit_eq_of_mem hx]
 rw [setLIntegral_congr_fun (measurableSet_indices ..)
  (fun u hu => shell_eq w x (indices_subset w _ _ hu) f)]
 rw [lintegral_tsum]
 · apply tsum_congr
   intro z
   have hm:=measurableSet_indices w (some x) (some z)
   rw [lintegral_mul_const _ ((measurable_density w).indicator hm),
    lintegral_indicator hm,Measure.restrict_restrict hm,inter_comm]
 · exact fun z => (((measurable_density w).indicator (measurableSet_indices ..)).mul_const _).aemeasurable
def cap (b:F.Time) (x y:Point F) (f:F.Time → ℝ≥0∞):ℝ≥0∞ :=
 ∑' z:orbit w b,f z*min (M w x y) (M w x (some z))
lemma cap_eq {b x} (hx:x∈points (orbit w b)) (y f):
  cap w b x y f =
   let g (z:F.Time):=min (min (radius x) (radius y)) (radius (some z))*f z
   ENNReal.ofReal (period w) *
    (base w b g + ∫⁻ u in indices w x y,shell w (x.getD b) u g):=by
 dsimp only
 rw [integral_shell w hx,base, ← ENNReal.tsum_mul_left,
  ← ENNReal.tsum_add, ← ENNReal.tsum_mul_left]
 unfold cap
 apply tsum_congr
 intro z
 rw [min_M, ← min_assoc]
 ring
end Parts
section Restriction
open Common
private def avg {α:Type} [Finite α] (d:Common.Law α) (f:α → ℝ≥0∞):=
 ∑' a,ENNReal.ofReal (d a)*f a
private lemma avg_map {α β:Type} [Finite α] [Finite β] (d:Common.Law α)
  (i:α → β) (f):avg (d.map i) f=avg d (fun a => f (i a)):=by
 classical
 let:=Fintype.ofFinite α
 let:=Fintype.ofFinite β
 have map_eq (b:β):ENNReal.ofReal (d.map i b) =
   ∑ a,if i a=b then ENNReal.ofReal (d a) else 0:=by
  rw [Law.map_apply,Law.expect_eq,ENNReal.ofReal_sum_of_nonneg]
  · apply Finset.sum_congr rfl
    intro a _
    split <;> simp
  · exact fun a _ => mul_nonneg (d.nonneg _) (by split <;> simp)
 unfold avg
 simp only [tsum_fintype,map_eq,Finset.sum_mul]
 rw [Finset.sum_comm]
 simp
private lemma base_avg (w:FPlace F) (b f):
  base w b f = ∑' k:ℤ,avg (w.frobDist ℚ k) (fun σ => f (wind w b k σ)):=by
 classical
 rw [base,tsum_orbit, ← ENNReal.tsum_mul_left]
 apply tsum_congr
 intro k
 rw [tsum_subtype _ (fun σ => f (wind w b k σ)), ← ENNReal.tsum_mul_left,avg]
 apply tsum_congr
 intro σ
 rw [FPlace.frobDist_apply,indicator_apply]
 split
 · rw [ENNReal.ofReal_inv_of_pos (Nat.cast_pos.mpr Nat.card_pos),ENNReal.ofReal_natCast]
   rfl
 · simp
private lemma shell_avg (w:FPlace F) (b u f):
  shell w b u f=avg (w.ramDist ℚ u) (fun σ => f ⟨b.t,b.g*σ⟩):=by
 classical
 rw [shell]
 erw [tsum_subtype (w.upper ℚ u) (fun σ => f ⟨b.t,b.g*σ⟩),
  ← ENNReal.tsum_mul_left,avg]
 apply tsum_congr
 intro σ
 rw [FPlace.ramDist_apply,indicator_apply]
 simp only [SetLike.mem_coe]
 split
 · rw [ENNReal.ofReal_inv_of_pos (Nat.cast_pos.mpr Nat.card_pos),ENNReal.ofReal_natCast]
   rfl
 · simp
variable (h:F≤K) (w:FPlace K)
lemma base_restr (b) (f:F.Time → ℝ≥0∞):
  base w b (fun z => f (restrTime h z)) =
   base (belowF h w) (restrTime h b) f:=by
 rw [base_avg,base_avg]
 apply tsum_congr
 intro k
 have e:(w.frobDist ℚ k).map (restr h)=(belowF h w).frobDist ℚ k:=
  letI:Algebra F K:=(incl h).toAlgebra
  FPlace.map_frobDist ..
 rw [← e,avg_map]
 simp only [restrTime_wind]
lemma shell_restr (b u) (f:F.Time → ℝ≥0∞):
  shell w b u (fun z => f (restrTime h z)) =
   shell (belowF h w) (restrTime h b) u f:=by
 have e:(w.ramDist ℚ u).map (restr h)=(belowF h w).ramDist ℚ u:=
  letI:Algebra F K:=(incl h).toAlgebra
  FPlace.map_ramDist ..
 rw [shell_avg,shell_avg, ← e,avg_map]
 simp
lemma cap_restr_eq {b x} (hx:x∈points (orbit w b)) {y}
  (hi:indices w x y=indices (belowF h w) (restrPoint h x) (restrPoint h y))
  (f:F.Time → ℝ≥0∞):
  cap w b x y (fun z => f (restrTime h z)) =
   cap (belowF h w) (restrTime h b) (restrPoint h x) (restrPoint h y) f:=by
 have e:(restrPoint h x).getD (restrTime h b)=restrTime h (x.getD b):=by
  cases x <;> rfl
 rw [cap_eq w hx,cap_eq _ (restrPoint_mem_orbit h w hx)]
 simp only [period_below,radius_restrPoint,e, ← base_restr, ← shell_restr,hi]
 rfl
lemma tsum_orbit_M_restr (x) (f:F.Time → ℝ≥0∞):
  ∑' y:orbit w x,f (restrTime h y)*M w (some x) (some y) =
  ∑' y:orbit (belowF h w) (restrTime h x),f y *
   M (belowF h w) (some (restrTime h x)) (some y):=by
 simpa [cap] using cap_restr_eq h w
  (show some x∈points (orbit w x) by simp)
  (y:=some x) (by simp) f
end Restriction
section Estimates
variable (w:FPlace F)
end Estimates
end Guard
end BSD.P2
end CurveBSD
end
