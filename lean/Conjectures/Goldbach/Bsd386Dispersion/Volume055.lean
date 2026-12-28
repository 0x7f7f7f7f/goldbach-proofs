import Conjectures.Goldbach.Bsd386Dispersion.Volume051
import Mathlib.NumberTheory.NumberField.Units.DirichletTheorem
import Mathlib.Data.Matrix.Basic
/- Adapted openai/math@0364b3e06d1c3b91010358658966a9ae79491f15 BSD, Apache-2.0.
Revised proofs, terms, names and dependencies. Source and licence in Bsd386Dispersion.
-/
noncomputable section
section
open CategoryTheory
namespace CurveBSD.BSD.Common
open CategoryTheory
variable {R S:Type} [CommRing R] [CommRing S]
namespace LineMod.Trans
variable {i:R →+* S} {M:LineMod R} {N:LineMod S} (f:Trans i M N)
lemma injective_of_injective (hi:Function.Injective i):Function.Injective f:=by
 intro x y h
 refine M.ext_pair fun d => hi ?_
 rw [← f.pair_dual, ← f.pair_dual,h]
lemma map_eq_top_ff (hi:i.FaithfullyFlat) (I:Ideal R):I.map i=⊤ ↔ I=⊤:=by
 have inj:Function.Injective (Ideal.map i):=by
  let:=i.toAlgebra
  have:Module.FaithfullyFlat R S:=hi
  exact Ideal.map_injective_of_faithfullyFlat (B:=S)
 rw [← Ideal.map_top (f:=i),inj.eq_iff]
lemma isFrame_ff (hi:i.FaithfullyFlat) (x:M):N.IsFrame (f x) ↔ M.IsFrame x:=by
 rw [isFrame_iff_coeff,isFrame_iff_coeff,coeff,map_eq_top_ff hi]
end LineMod.Trans
namespace LineMod
variable (M:LineMod R)
lemma eq_top_of_pair {D:Submodule R M}
  (h : ∀ I:Ideal R,(∀ x∈D, ∀ d,M.pair d x∈I) → I=⊤):D=⊤:=by
 have:D.map M.doubleDual.toLinearMap=⊤:=
  (M⁻¹).eq_top_of_dual fun I k => h I fun x hx d => k _ ⟨x,hx,rfl⟩ d
 apply top_unique
 intro x _
 obtain ⟨y,hy,e⟩:=SetLike.ext_iff.mp this (M.doubleDual x) |>.mpr Submodule.mem_top
 exact (M.doubleDual.injective e) ▸ hy
lemma span_eq_top_iff_coeff {ι:Type*} (v:ι → M):
  Submodule.span R (Set.range v)=⊤ ↔ ⨆ j,M.coeff (v j)=⊤:=by
 constructor
 · intro h
   apply top_unique
   intro r hr; clear hr
   induction r using M.pair_ind with
   | pair d x =>
     have:x∈Submodule.span R (Set.range v):=by rw [h]; trivial
     induction this using Submodule.span_induction with
     | mem _ h => obtain ⟨j,rfl⟩:=h; exact (le_iSup (fun j => M.coeff (v j)) j) (M.pair_mem_coeff ..)
     | zero => simp
     | add => rw [map_add]; exact Submodule.add_mem _ ‹_› ‹_›
     | smul => rw [map_smul]; exact Submodule.smul_mem _ _ ‹_›
   | zero => simp
   | add => exact Submodule.add_mem _ ‹_› ‹_›
 · intro h
   apply M.eq_top_of_pair
   intro I k
   apply top_unique
   rw [← h]
   refine iSup_le fun j => ?_
   rintro _ ⟨d,rfl⟩
   exact k _ (Submodule.subset_span ⟨j,rfl⟩) d
lemma Trans.span_ff {M:LineMod R} {N:LineMod S} {i:R →+* S}
  (f:Trans i M N) (hi:i.FaithfullyFlat) {ι:Type*} (v:ι → M):
  Submodule.span S (Set.range fun j => f (v j))=⊤ ↔
   Submodule.span R (Set.range v)=⊤:=by
 rw [span_eq_top_iff_coeff,span_eq_top_iff_coeff,← Trans.map_eq_top_ff hi,Ideal.map_iSup]
 simp only [Trans.coeff]
end LineMod
variable {X Y:Sch R} {p q r:X.Arg} {C D:Ctx X}
namespace LineBundle
variable (L:LineBundle X)
abbrev modAt (p:X.Arg):LineMod p:=L.fiber p.x
abbrev transport (i:p ⟶ q):LineMod.Trans i.φ (L.modAt p) (L.modAt q):=
 L.map i.φ i.base.w i.comm
@[simp] lemma transport_id (v:L.modAt p):L.transport (𝟙 _) v=v:=L.map_id _ _
@[simp] lemma transport_transport (i:p ⟶ q) (j:q ⟶ r) (v):
  L.transport j (L.transport i v)=L.transport (i ≫ j) v:=
 L.map_map _ _ i.comm _ _ j.comm v
lemma framesFpqcEpi:Sch.FpqcEpi L.framesProj:=
 Sch.fpqcEpi_smooth _
abbrev frameCtx:Ctx X where
 obj p:=(L.modAt p).Frame
 map i:=(L.transport i).frame
 map_id s:=LineMod.Frame.ext (L.transport_id s.val)
 map_map i j s:=LineMod.Frame.ext (L.transport_transport i j s.val)
 cover p:=by
  obtain ⟨_,_,i,h,⟨y,e⟩,hy⟩:=L.framesFpqcEpi p.x
  change y=_ at hy
  subst y
  exact ⟨_,p.underHom (.of i),h,⟨e⟩⟩
variable {L} {M:LineBundle X}
abbrev Section.atArg (s:L.Section) (p:X.Arg):L.modAt p:=s.app p.x
@[simp] lemma Section.transport (s:L.Section) (i:p ⟶ q):
  L.transport i (s.atArg p)=s.atArg q:=s.naturality _ _ _
abbrev Iso.atArg (f:L.Iso M) (p:X.Arg):(L.modAt p).LEq (M.modAt p):=f.app p.x
lemma Iso.transport (f:L.Iso M) (i:p ⟶ q) (v):
  M.transport i (f.atArg p v)=f.atArg q (L.transport i v):=f.naturality _ _ _ _
end LineBundle
namespace Ctx
variable {L M:LineBundle X} (C:Ctx X)
lemma section_ext {s t:L.Section}
  (h : ∀ (p:X.Arg) (_:C p),s.atArg p=t.atArg p):s=t:=by
 apply LineBundle.Section.hom_injective
 exact C.hom_ext fun p t => congrArg (LineBundle.VecRaw.mk _) (h p t)
lemma section_desc (v : ∀ p:X.Arg,C p → L.modAt p)
  (hn : ∀ {p q:X.Arg} (i:p ⟶ q) (s:C p),L.transport i (v p s)=v q (C.map i s))
  (hi : ∀ p s t,v p s=v p t):
  ∃ u:L.Section, ∀ p s,u.atArg p=v p s:=by
 obtain ⟨f,h⟩:=C.desc (Y:=L.vectors) (fun p s => ⟨p.x,v p s⟩)
  (fun {p q} i s => (L.mapVec_mk _ _ i.comm _).trans (congrArg _ (hn i s)))
  (fun p s t => congrArg _ (hi p s t))
 have e:f ≫ L.vectorProj=𝟙 X:=by
  refine C.hom_ext fun p s => ?_
  rw [Sch.comp_app,h p s]
  rfl
 obtain ⟨u,rfl⟩:=L.exists_vectorLift e
 exact ⟨u,fun p s => (LineBundle.VecRaw.mk.inj (h p s)).2.eq⟩
lemma isFrame (u:L.Section)
  (h : ∀ (p:X.Arg) (_:C p),(L.modAt p).IsFrame (u.atArg p)):
  u.IsFrame:=by
 suffices ∀ p:X.Arg,(L.modAt p).IsFrame (u.atArg p) from
  u.isFrame_iff.mpr fun x => this (.of x)
 intro p
 obtain ⟨q,i,hi,⟨s⟩⟩:=C.cover p
 rw [← (L.transport i).isFrame_ff hi,u.transport]
 exact h q s
structure Recipe (L:LineBundle X) where
 app {a:X.Arg}:C a → (L.modAt a).Frame
 naturality {a b:X.Arg} (i:a ⟶ b) (s:C a):
  (L.transport i).frame (app s)=app (C.map i s)
namespace Recipe
variable {C}
lemma ext {u v:C.Recipe L}
  (h : ∀ (p:X.Arg) (s:C p),u.app s=v.app s):u=v:=by
 cases u; cases v; congr; funext; apply h
def weight (u:C.Recipe L):C.Code where
 app s t:=(u.app s).ratio (u.app t)
 cocycle _ _ _:=(LineMod.Frame.eq_ratio_iff ..).mpr (by simp [mul_smul])
 naturality i s t:=Eq.symm <| (LineMod.Frame.eq_ratio_iff ..).mpr (by
  rw [← u.naturality, ← u.naturality, ← LineMod.Trans.frame_smul,LineMod.Frame.ratio_smul])
@[simp] lemma weight_smul (u:C.Recipe L) (s t:C p):
  u.weight.app s t•u.app t=u.app s:=LineMod.Frame.ratio_smul ..
lemma weight_eq (u:C.Recipe L) (w:C.Code)
  (h : ∀ (p:X.Arg) (s t:C p),w.app s t•u.app t=u.app s):
  u.weight=w:=
 Code.ext fun p s t => ((LineMod.Frame.eq_ratio_iff ..).mpr (h p s t)).symm
def taut (L:LineBundle X):L.frameCtx.Recipe L:=
 ⟨id,fun _ _ => rfl⟩
def restrict (u:C.Recipe L) (v:D ⟶ C):D.Recipe L where
 app s:=u.app (v.app s)
 naturality i s:=by rw [u.naturality,v.naturality]
@[simp] lemma weight_restrict (u:C.Recipe L) (v:D ⟶ C):
  (u.restrict v).weight=Code.restrict v u.weight:=rfl
def pull (u:C.Recipe L) (v:Y ⟶ X):(C.pull v).Recipe (L.pull v) where
 app:=u.app
 naturality i:=u.naturality (i.push v)
@[simp] lemma weight_pull (u:C.Recipe L) (v:Y ⟶ X):
  (u.pull v).weight=Code.pull v u.weight:=rfl
def bc (u:C.Recipe L) (v:R →+* S):(C.bc v).Recipe (L.bc v) where
 app:=u.app
 naturality i:=u.naturality i.unbc
@[simp] lemma weight_bc (u:C.Recipe L) (v:R →+* S):
  (u.bc v).weight=Code.bc v u.weight:=rfl
def map (u:C.Recipe L) (f:L.Iso M):C.Recipe M where
 app s:=(u.app s).map (f.atArg _)
 naturality i s:=by
  rw [← u.naturality]
  exact LineMod.Frame.ext (f.transport _ _)
@[simp] lemma map_app (u:C.Recipe L) (f:L.Iso M) (s:C p):
  (u.map f).app s=(u.app s).map (f.atArg p):=rfl
@[simp] lemma weight_map (u:C.Recipe L) (f:L.Iso M):(u.map f).weight=u.weight:=
 weight_eq _ _ fun _ _ _ => by rw [map_app,← LineMod.Frame.smul_map,weight_smul,map_app]
def one (C:Ctx X):C.Recipe 1 where
 app _:=LineMod.Frame.o
 naturality _ _:=LineMod.Trans.frame_one
@[simp] lemma weight_one:(one C).weight=1:=
 weight_eq _ _ fun _ _ _ => one_smul _ _
def mul (u:C.Recipe L) (v:C.Recipe M):C.Recipe (L*M) where
 app s:=(u.app s).mul (v.app s)
 naturality i s:=by
  rw [← u.naturality, ← v.naturality]
  exact (L.transport i).frame_tensor (M.transport i) _ _
lemma mul_app (u:C.Recipe L) (v:C.Recipe M) (s:C p):
  (u.mul v).app s=(u.app s).mul (v.app s):=rfl
@[simp] lemma weight_mul (u:C.Recipe L) (v:C.Recipe M):
  (u.mul v).weight=u.weight*v.weight:=by
 refine weight_eq _ _ fun _ _ _ => ?_
 rw [mul_app,mul_app,Code.mul_app,mul_smul,← LineMod.Frame.mul_smul,← LineMod.Frame.smul_mul]
 simp
def dual (u:C.Recipe L):C.Recipe L⁻¹ where
 app s:=(u.app s).dual
 naturality i s:=by rw [← u.naturality]; exact (L.transport i).dual_frame _
lemma dual_app (u:C.Recipe L) (s:C p):u.dual.app s=(u.app s).dual:=rfl
@[simp] lemma weight_dual (u:C.Recipe L):u.dual.weight=u.weight⁻¹:=
 weight_eq _ _ fun _ _ _ => by
  rw [dual_app,dual_app,Code.inv_app,← LineMod.Frame.smul_dual,weight_smul]
def pow (u:C.Recipe L) (n:ℕ):C.Recipe (L^n) where
 app s:=(u.app s).pow n
 naturality i s:=by rw [← u.naturality]; exact (L.transport i).frame_pow _ _
lemma pow_app (u:C.Recipe L) (n:ℕ) (s:C p):(u.pow n).app s=(u.app s).pow n:=rfl
@[simp] lemma weight_pow (u:C.Recipe L) (n:ℕ):(u.pow n).weight=u.weight^n:=
 weight_eq _ _ fun _ _ _ => by
  rw [pow_app,pow_app,Code.pow_app,← LineMod.Frame.smul_pow,weight_smul]
lemma desc_frame (u:C.Recipe L) (h:u.weight=1):
  ∃ v:L.Section,v.IsFrame ∧ ∀ (p:X.Arg) (s:C p),v.atArg p=(u.app s).val:=by
 have eq {p} (s t:C p):u.app s=u.app t:=by simpa [h] using u.weight_smul t s
 obtain ⟨v,e⟩:=C.section_desc (fun _ s => (u.app s).val)
  (fun i s => congrArg LineMod.Frame.val (u.naturality i s))
  (fun _ s t => by rw [eq s t])
 exact ⟨v,C.isFrame v (fun p s => by rw [e p s]; exact (u.app s).spans),e⟩
lemma cl_zero (u:C.Recipe L) (h:u.weight=1):L.cl=0:=by
 obtain ⟨_,e,_⟩:=u.desc_frame h
 exact e.trivialize.cl
lemma cl_eq (u:C.Recipe L) (v:C.Recipe M) (h:u.weight=v.weight):
  L.cl=M.cl:=sub_eq_zero.mp (by
   rw [sub_eq_add_neg]
   exact (u.mul v.dual).cl_zero (by simp [h]))
end Recipe
end Ctx
namespace Sch.Arg
abbrev eval (p:X.Arg):X.Func →+* p:=X.eval p.x
def evalUnit (p:X.Arg):X.Funcˣ →* pˣ:=Units.map p.eval.toMonoidHom
@[simp] lemma val_evalUnit (p:X.Arg) (u:X.Funcˣ):
  (p.evalUnit u:p)=p.eval u:=rfl
lemma eval_map (i:p ⟶ q) (a:X.Func):q.eval a=i.φ (p.eval a):=
 (congrArg (fun x => X.eval x a) i.comm.symm).trans (Sch.eval_map_apply _ _ _ _)
end Sch.Arg
namespace Ctx
variable (C:Ctx X)
lemma func_ext {a b:X.Func}
  (h : ∀ (p:X.Arg) (_:C p),p.eval a=p.eval b):a=b:=by
 suffices ∀ p:X.Arg,p.eval a=p.eval b from Sch.func_ext fun x => this (.of x)
 intro p
 obtain ⟨q,i,hi,⟨s⟩⟩:=C.cover p
 apply hi.injective
 rw [← Sch.Arg.eval_map i, ← Sch.Arg.eval_map i,h q s]
lemma func_desc (f : ∀ p:X.Arg,C p → p)
  (hn : ∀ {p q:X.Arg} (i:p ⟶ q) (s:C p),i.φ (f p s)=f q (C.map i s))
  (hi : ∀ p s t,f p s=f p t):
  ∃ a:X.Func, ∀ (p:X.Arg) (s:C p),p.eval a=f p s:=by
 obtain ⟨v,h⟩:=C.section_desc (L:=1) f hn hi
 obtain ⟨a,e⟩:=X.exists_func v.app fun i w _ => (v.naturality i w rfl).symm
 exact ⟨a,fun p s => (e _).trans (h p s)⟩
lemma unit_desc (f : ∀ p:X.Arg,C p → pˣ)
  (hn : ∀ {p q:X.Arg} (i:p ⟶ q) (s:C p),
   Units.map i.φ.toMonoidHom (f p s)=f q (C.map i s))
  (hi : ∀ p s t,f p s=f p t):
  ∃ a:X.Funcˣ, ∀ (p:X.Arg) (s:C p),p.evalUnit a=f p s:=by
 obtain ⟨a,ha⟩:=C.func_desc (fun p s => f p s)
  (fun i s => congrArg Units.val (hn i s)) (fun _ _ _ => congrArg _ (hi _ _ _))
 obtain ⟨b,hb⟩:=C.func_desc (fun p s => (f p s)⁻¹.val)
  (fun i s => by rw [← hn,← map_inv]; rfl)
  (fun p s t => by rw [hi p s t])
 have e:a*b=1:=C.func_ext fun p s => by rw [map_mul,map_one,ha p s,hb p s]; simp
 exact ⟨⟨a,b,e,(mul_comm ..).trans e⟩,fun p s => Units.ext (ha p s)⟩
end Ctx
namespace LineBundle.Iso
variable (L:LineBundle X)
def scale (u:X.Funcˣ):L.Iso L where
 app x:=LinearEquiv.smulOfUnit ((Sch.Arg.of x).evalUnit u)
 naturality:=by
  intro _ _ _ _ _ _ x y i w e a
  change L.map i w e (X.eval x u•a)=X.eval y u•L.map i w e a
  subst y
  simp
lemma scale_frame (u:X.Funcˣ) (a:(L.modAt p).Frame):
  a.map ((scale L u).atArg p)=p.evalUnit u•a:=LineMod.Frame.ext rfl
variable {L} {M:LineBundle X}
lemma exists_normalized (h:L.cl=M.cl) (x:X.pt (.id R))
  (a:(L.fiber x).Frame) (b:(M.fiber x).Frame):
  ∃ e:L.Iso M,a.map (e.app x)=b:=by
 obtain ⟨e⟩:=cl_eq.mp h
 let r:=b.ratio (a.map (e.app x))
 let u:=Units.map (algebraMap R X.Func).toMonoidHom r
 refine ⟨e.trans (scale M u),?_⟩
 have hu:(Sch.Arg.of x).evalUnit u=r:=Units.ext (Sch.eval_algebraMap _ _)
 exact (scale_frame (p := .of x) M u (a.map (e.app x))).trans (by
  rw [hu]; exact LineMod.Frame.ratio_smul ..)
end LineBundle.Iso
variable {L M:LineBundle X}
namespace Ctx.Recipe
lemma ratio_exists (u v:C.Recipe L) (h:u.weight=v.weight):
  ∃ a:X.Funcˣ, ∀ (p:X.Arg) (s:C p),p.evalUnit a•v.app s=u.app s:=by
 let f (p:X.Arg) (s:C p):=(u.app s).ratio (v.app s)
 refine (C.unit_desc f ?_ ?_).imp (fun a e p s => by rw [e p s]; exact LineMod.Frame.ratio_smul ..)
 · intro p q i s
   unfold f
   rw [LineMod.Frame.eq_ratio_iff,← v.naturality,← u.naturality,
    ← LineMod.Trans.frame_smul,LineMod.Frame.ratio_smul]
 · intro p s t
   unfold f
   apply (LineMod.Frame.eq_ratio_iff ..).mpr
   rw [← v.weight_smul t s, ← mul_smul,mul_comm,mul_smul,
    LineMod.Frame.ratio_smul, ← h,weight_smul]
lemma rigid (u v:C.Recipe L) (h:u.weight=v.weight)
  (p:X.Arg) (hp:Function.Injective p.eval) (s:C p)
  (hs:u.app s=v.app s):u=v:=by
 obtain ⟨a,e⟩:=u.ratio_exists v h
 have k:p.evalUnit a=1:=
  (v.app s).smul_injective ((e p s).trans (hs.trans (one_smul ..).symm))
 have ha:a=1:=Units.ext (hp ((congrArg Units.val k).trans (map_one _).symm))
 subst a
 exact ext fun q t => by rw [← e,map_one,one_smul]
end Ctx.Recipe
namespace LineBundle.Iso
end LineBundle.Iso
end CurveBSD.BSD.Common
end
section
open CategoryTheory
namespace CurveBSD.BSD.Common
open CategoryTheory
variable {R S:Type} [CommRing R] [CommRing S]
variable {X:Sch R}
private lemma Sch.Arg.scalar_descent {p q:X.Arg} {i:p ⟶ q} (hi:i.FF) (x:q)
  (h : ∀ {r} (a b:q ⟶ r),i ≫ a=i ≫ b → a.φ x=b.φ x):
  ∃ y,i.φ y=x:=Sch.Arg.descend_ff (Y:=(GS.Ga R).space) hi x h
namespace Ctx.Code
variable {C:Ctx X}
private structure Coords (c:C.Code) (p:X.Arg) where
 val {q:X.Arg} (i:p ⟶ q) (s:C q):q
 compatible {q r:X.Arg} (i:p ⟶ q) (s:C q) (a:q ⟶ r) (t:C r):
  a.φ (val i s)*(c.app (C.map a s) t:r)=val (i ≫ a) t
variable {c:C.Code} {p q r z w:X.Arg} {i:p ⟶ q}
private lemma Coords.ext {v u:Coords c p}
  (h : ∀ (q:X.Arg) (i:p ⟶ q) (s),v.val i s=u.val i s):v=u:=by
 cases v; cases u; congr; funext; apply h
private lemma Coords.naturality (v:Coords c p) (i:p ⟶ q) (s:C q) (a:q ⟶ r):
  a.φ (v.val i s)=v.val (i ≫ a) (C.map a s):=by
 rw [← v.compatible i s a,app_self]; simp
private def move (c:C.Code) (s:C q) (x:q) (a:q ⟶ r) (t:C r):r:=
 a.φ x*(c.app (C.map a s) t:r)
@[local simp] private lemma move_map (s:C q) (x:q) (a:q ⟶ r):
  c.move s x a (C.map a s)=a.φ x:=by simp [move]
private lemma move_move (s:C q) (x:q) (a:q ⟶ r) (t:C r)
  (b:r ⟶ z) (u:C z):
  c.move t (c.move s x a t) b u=c.move s x (a ≫ b) u:=by
 unfold move
 have e:=congrArg Units.val (c.naturality b (C.map a s) t)
 change _=b.φ _ at e
 rw [map_mul,← e,mul_assoc,← Units.val_mul,cocycle,C.map_map]
 rfl
private lemma move_naturality (s:C q) (x:q) (a:q ⟶ r) (t:C r)
  (b:r ⟶ z):
  b.φ (c.move s x a t)=c.move s x (a ≫ b) (C.map b t):=by
 rw [← move_move (t:=t),move_map]
private def Fixed (c:C.Code) (i:p ⟶ q) (s:C q) (x:q):Prop:=
 ∀ {r} (a b:q ⟶ r),i ≫ a=i ≫ b → c.move s x a (C.map b s)=b.φ x
private def Sat (c:C.Code) (i:p ⟶ q) (s:C q) (x:q)
  (j:p ⟶ r) (t:C r) (y:r):Prop:=
 ∀ {z} (a:q ⟶ z) (b:r ⟶ z),i ≫ a=j ≫ b → c.move s x a (C.map b t)=b.φ y
private lemma Coords.sat (v:Coords c p) (i:p ⟶ q) (s:C q)
  (j:p ⟶ r) (t:C r):c.Sat i s (v.val i s) j t (v.val j t):=by
 intro z a b e
 rw [move,v.compatible,e,v.naturality]
private lemma Coords.fixed (v:Coords c p) (i:p ⟶ q) (s:C q):
  c.Fixed i s (v.val i s):=v.sat i s i s
variable {s:C q} {x:q} {j:p ⟶ r} {t:C r} {y:r}
private lemma Sat.iff_move:
  c.Sat i s x j t y ↔
  ∀ {z} (a:q ⟶ z) (b:r ⟶ z),i ≫ a=j ≫ b → ∀ u,c.move s x a u=c.move t y b u:=by
 constructor
 · intro h z a b e u
   rw [← Category.comp_id a,← Category.comp_id b,← move_move (t:=C.map b t),h a b e,
     ← move_move (a:=b) (t:=C.map b t),move_map]
 · intro h z a b e
   rw [h a b e,move_map]
private lemma Fixed.move_eq (h:c.Fixed i s x)
  (a b:q ⟶ r) (e:i ≫ a=i ≫ b) (u):c.move s x a u=c.move s x b u:=
 Sat.iff_move.mp h _ _ e _
private lemma Sat.map (h:c.Sat i s x j t y) (a:r ⟶ z) (u:C z):
  c.Sat i s x (j ≫ a) u (c.move t y a u):=by
 rw [iff_move]
 intro w b d e v
 rw [move_move]
 exact iff_move.mp h _ _ e _
private lemma Sat.unique (hi:i.FF)
  (h:c.Sat i s x j t y) {y'} (h':c.Sat i s x j t y'):y=y':=by
 obtain ⟨_,a,b,hb,e⟩:=Sch.Arg.ff_square hi j
 exact hb.injective ((h a b e).symm.trans (h' a b e))
private lemma Coords.uniq (hi:i.FF) (s:C q) {v u:Coords c p}
  (h:v.val i s=u.val i s):v=u:=
 ext fun _ j t => Sat.unique hi (v.sat i s j t) (by rw [h]; exact u.sat i s j t)
private lemma Fixed.exists_sat (h:c.Fixed i s x) (hi:i.FF) (j:p ⟶ r) (t:C r):
  ∃ y,c.Sat i s x j t y:=by
 obtain ⟨z,a,b,hb,e⟩:=Sch.Arg.ff_square hi j
 obtain ⟨y,hy⟩:=Sch.Arg.scalar_descent hb (c.move s x a (C.map b t)) (by
  intro w k l g
  rw [move_naturality,move_naturality,C.map_map,C.map_map,g]
  apply h.move_eq
  rw [← Category.assoc,← Category.assoc,e,Category.assoc,g,Category.assoc])
 refine ⟨y,?_⟩
 intro w k l g
 obtain ⟨_,d,f,hf,df⟩:=Sch.Arg.ff_square hb l
 apply hf.injective
 rw [move_naturality,C.map_map]
 change _=(l ≫ f).φ y
 rw [← df,Sch.Arg.comp_φ,RingHom.comp_apply,hy,move_naturality,C.map_map]
 apply h.move_eq
 rw [← Category.assoc,← Category.assoc,g,e,Category.assoc,Category.assoc,df]
private lemma Fixed.lift (h:c.Fixed i s x) (hi:i.FF):
  ∃ v:Coords c p,v.val i s=x:=by
 choose y hy using fun {r:X.Arg} (j:p ⟶ r) t => h.exists_sat hi j t
 exact ⟨⟨y,fun _ _ _ _ => Sat.unique hi (Sat.map (hy _ _) _ _) (hy _ _)⟩,
  Sat.unique hi (hy _ _) h⟩
namespace Coc
variable {T U V:Type} [CommRing T] [CommRing U] [CommRing V]
 [Algebra p T] [Algebra p U] [Algebra p V]
private abbrev pt (p:X.Arg) (T:Type) [CommRing T] [Algebra p T]:X.Arg:=
 p.under (.of (algebraMap p T))
private abbrev arr (p:X.Arg) (T:Type) [CommRing T] [Algebra p T]:p ⟶ pt p T:=p.underHom _
private def hom (a:T →ₐ[p] U):pt p T ⟶ pt p U:=
 Sch.Arg.factor (arr p T) (arr p U) a.toRingHom a.comp_algebraMap
private lemma arr_hom (a:T →ₐ[p] U):arr p T ≫ hom a=arr p U:=
 Sch.Arg.hom_ext a.comp_algebraMap
variable (c) (t:C (pt p T))
private def cocycle:UnitCocycle p T where
 c a b:=(c.app (C.map (hom a) t) (C.map (hom b) t)).val
 self _:=by rw [app_self]; rfl
 trans _ _ _:=congrArg Units.val (c.cocycle _ _ _)
 map a b d:=by
  have e:=c.naturality (hom d) (C.map (hom a) t) (C.map (hom b) t)
  rw [C.map_map,C.map_map] at e
  exact congrArg Units.val e.symm
open scoped TensorProduct
open Algebra.TensorProduct (includeLeft includeRight)
private lemma fixed_eq {v:T} (h:v∈(cocycle c t).fixed)
  (j:p ⟶ q) (a b:pt p T ⟶ q) (ha:arr p T ≫ a=j) (hb:arr p T ≫ b=j):
  c.move t v a (C.map b t)=b.φ v:=by
 induction j using Sch.Arg.under_induction with
 | _ U =>
   let:=U.ι.toAlgebra
   let α:T →ₐ[p] U:=⟨a.φ,DFunLike.congr_fun (congrArg Sch.Arg.Hom.φ ha)⟩
   let β:T →ₐ[p] U:=⟨b.φ,DFunLike.congr_fun (congrArg Sch.Arg.Hom.φ hb)⟩
   exact (cocycle c t).fixed_eq h α β
private lemma fixed_iff (v:T):
  v∈(cocycle c t).fixed ↔ c.Fixed (arr p T) t v:=by
 refine ⟨fun h _ a b e => fixed_eq c t h _ a b e rfl,fun h => ?_⟩
 let a:T →ₐ[p] T ⊗[p] T:=includeLeft
 let b:T →ₐ[p] T ⊗[p] T:=includeRight
 change (cocycle c t).δ v=b v
 rw [UnitCocycle.δ_formula]
 exact h (hom a) (hom b) ((arr_hom a).trans (arr_hom b).symm)
end Coc
private structure Germ (c:C.Code) (p:X.Arg) where
 Q:X.Arg
 k:p ⟶ Q
 ff:k.FF
 lift:C Q
 M:LineMod p
 eval:M →ₛₗ[k.φ] Q
 span:Ideal.span (Set.range eval)=⊤
 range (v):v∈Set.range eval ↔ c.Fixed k lift v
private lemma exists_germ (c:C.Code) (p:X.Arg):Nonempty (Germ c p):=by
 obtain ⟨T,h,⟨t⟩⟩:=C.cover_under p
 let:=T.ι.toAlgebra
 have:Module.FaithfullyFlat p T:=h
 change C (Coc.pt p T) at t
 let d:=Coc.cocycle c t
 refine ⟨⟨_,Coc.arr p T,h,t,LineMod.of p d.fixedUnit,?_,?_,?_⟩⟩
 · exact {
    toFun:=fun v => v.val
    map_add':=fun _ _ => rfl
    map_smul':=fun a v => Algebra.smul_def a v.val }
 · change Ideal.span (Set.range (d.fixed.subtype))=⊤
   let I:=Ideal.span (Set.range d.fixed.subtype)
   have sub:⊤≤(I.restrictScalars p):=by
    rw [← d.top_mul,Submodule.mul_le]
    exact fun x _ y hy => I.mul_mem_left x (Ideal.subset_span ⟨⟨y,hy⟩,rfl⟩)
   exact top_unique fun _ _ => sub Submodule.mem_top
 · intro v
   rw [← Coc.fixed_iff c t]
   exact ⟨by rintro ⟨x,rfl⟩; exact x.prop,fun h => ⟨⟨_,h⟩,rfl⟩⟩
private local instance:Add (Coords c p):=⟨fun u v => {
 val i s:=u.val i s+v.val i s
 compatible _ _ _ _:=by rw [map_add,add_mul,u.compatible,v.compatible] }⟩
private local instance:SMul p (Coords c p):=⟨fun a v => {
 val i s:=i.φ a*v.val i s
 compatible _ _ _ _:=by rw [map_mul,mul_assoc,v.compatible]; rfl }⟩
private def Coords.map (v:Coords c p) (i:p ⟶ q):Coords c q where
 val j:=v.val (i ≫ j)
 compatible j:=v.compatible (i ≫ j)
namespace Germ
variable (g:Germ c p)
private lemma injective:Function.Injective g.eval:=
 (LineMod.Trans.mk (N:=1) g.eval g.span).injective_of_injective g.ff.injective
private lemma extends_coord (v:g.M):
  ∃ u:Coords c p,u.val g.k g.lift=g.eval v:=
 Fixed.lift ((g.range _).mp ⟨v,rfl⟩) g.ff
private def coord (v:g.M):Coords c p:=(g.extends_coord v).choose
private lemma coord_k (v):(g.coord v).val g.k g.lift=g.eval v:=
 (g.extends_coord v).choose_spec
private lemma coord_eq (v) (u:Coords c p):
  g.coord v=u ↔ g.eval v=u.val g.k g.lift:=by
 rw [← g.coord_k]
 exact ⟨fun e => by rw [e],Coords.uniq g.ff g.lift⟩
private lemma coord_surj (u) : ∃ v,g.coord v=u:=
 let ⟨v,h⟩:=(g.range _).mpr (Coords.fixed u g.k g.lift)
 ⟨v,(g.coord_eq _ _).mpr h⟩
private lemma coord_add (v w):g.coord (v+w)=g.coord v+g.coord w:=by
 rw [coord_eq,map_add,← g.coord_k,← g.coord_k]; rfl
private lemma coord_smul (a:p) (v):g.coord (a•v)=a•g.coord v:=by
 rw [coord_eq,g.eval.map_smulₛₗ,← g.coord_k]; rfl
private def val (i:p ⟶ q) (s:C q):g.M →ₛₗ[i.φ] q where
 toFun v:=(g.coord v).val i s
 map_add' _ _:=by rw [coord_add]; rfl
 map_smul' _ _:=by rw [coord_smul]; rfl
private lemma val_k (v):g.val g.k g.lift v=g.eval v:=g.coord_k v
private lemma val_compat (i:p ⟶ q) (s:C q) (j:q ⟶ r) (t:C r) (v):
  j.φ (g.val i s v)*(c.app (C.map j s) t:r)=g.val (i ≫ j) t v:=
 (g.coord v).compatible i s j t
private lemma val_span (i:p ⟶ q) (s:C q):Ideal.span (Set.range (g.val i s))=⊤:=by
 obtain ⟨z,a,b,hb,e⟩:=Sch.Arg.ff_square g.ff i
 rw [← LineMod.Trans.map_eq_top_ff hb]
 apply top_unique
 rw [← Ideal.map_top (f:=a.φ), ← g.span,Ideal.map_le_iff_le_comap,Ideal.span_le]
 rintro _ ⟨v,rfl⟩
 rw [SetLike.mem_coe,Ideal.mem_comap,← g.val_k]
 have E:=g.val_compat g.k g.lift a (C.map a g.lift) v
 rw [app_self,Units.val_one,mul_one,e] at E
 rw [E,← g.val_compat i s b]
 exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ (Ideal.subset_span ⟨v,rfl⟩))
variable (f:Germ c q)
private def push (i:p ⟶ q) (v:g.M):f.M:=
 (f.coord_surj ((g.coord v).map i)).choose
private lemma val_push (i:p ⟶ q) (v) (j:q ⟶ r) (t:C r):
  f.val j t (g.push f i v)=g.val (i ≫ j) t v:=
 congrArg (fun u => u.val j t) (f.coord_surj ((g.coord v).map i)).choose_spec
private lemma ext {v w} (h : ∀ (q:X.Arg) (i:p ⟶ q) (s),g.val i s v=g.val i s w):v=w:=
 g.injective (by rw [← val_k,← val_k]; apply h)
private def transport (i:p ⟶ q):LineMod.Trans i.φ g.M f.M where
 linear:={
  toFun:=g.push f i
  map_add' _ _:=f.ext fun _ _ _ => by rw [map_add,val_push,val_push,val_push,map_add]
  map_smul' _ _:=f.ext fun _ _ _ => by rw [map_smulₛₗ,val_push,val_push,map_smulₛₗ]; rfl }
 spans:=by
  let t:=LineMod.Trans.mk (N:=1) f.eval f.span
  apply (t.span_ff f.ff (g.push f i)).mp
  have e:(fun v => f.eval (g.push f i v))=(g.val (i ≫ f.k) f.lift:_ → _):=
   funext fun _ => by rw [← f.val_k,val_push]
  change Ideal.span (Set.range (fun v => f.eval (g.push f i v)))=⊤
  rw [e]
  exact g.val_span _ _
private def ebasis (s:C p):g.M ≃ₗ[p] p:=by
 let l:g.M →ₗ[p] p:=g.val (𝟙 _) s
 refine LinearEquiv.ofBijective l ⟨?_,?_⟩
 · exact (LineMod.Trans.mk (N:=1) _ (g.val_span (𝟙 _) s)).injective_of_injective
    Function.injective_id
 · apply LinearMap.range_eq_top.mp
   have h:Submodule.span p (l.range:Set p)=⊤:=g.val_span (𝟙 _) s
   simpa using h
private def frame (s:C p):g.M.Frame:=LineMod.Frame.ofEquiv (g.ebasis s).symm
private lemma frame_one (s:C p):g.val (𝟙 _) s (g.frame s).val=1:=
 (g.ebasis s).apply_symm_apply _
private lemma frame_val (s:C p) (i:p ⟶ q) (t:C q):
  g.val i t (g.frame s).val=(c.app (C.map i s) t:q):=by
 have h:=g.val_compat (𝟙 _) s i t (g.frame s).val
 rwa [frame_one,map_one,one_mul,Category.id_comp,eq_comm] at h
private lemma transport_id (v):g.transport g (𝟙 _) v=v:=
 g.ext fun _ i s => (g.val_push _ _ v i s).trans (by rw [Category.id_comp])
private lemma transport_transport (h:Germ c r) (i:p ⟶ q) (j:q ⟶ r) (v):
  f.transport h j (g.transport f i v)=g.transport h (i ≫ j) v:=
 h.ext fun _ a t => by
  change h.val _ _ (f.push _ _ (g.push _ _ v))=h.val _ _ (g.push _ _ v)
  rw [val_push,val_push,val_push,Category.assoc]
private lemma transport_frame (i:p ⟶ q) (s:C p):
  (g.transport f i).frame (g.frame s)=f.frame (C.map i s):=
 LineMod.Frame.ext <| f.ext fun _ j t =>
  (g.val_push f i _ j t).trans (by rw [frame_val,frame_val,C.map_map])
private lemma frame_change (s t:C p):c.app s t•g.frame t=g.frame s:=by
 refine LineMod.Frame.ext ((g.ebasis t).injective ?_)
 change g.val (𝟙 _) t ((c.app s t:p)•(g.frame t).val)=g.val (𝟙 _) t _
 rw [map_smulₛₗ,frame_one,smul_eq_mul,mul_one,frame_val,C.map_id]; rfl
end Germ
private abbrev bundle (g : ∀ p,Germ c p):LineBundle X where
 fiber x:=(g (.of x)).M
 map i h e:=Germ.transport _ _ (Sch.Arg.hom i h e)
 map_id _:=Germ.transport_id _
 map_map i h e j k d:=Germ.transport_transport _ _ _ (Sch.Arg.hom i h e) (Sch.Arg.hom j k d)
lemma effective (c:C.Code):
  ∃ (L:LineBundle X) (u:C.Recipe L),u.weight=c:=by
 let g:=fun p => (c.exists_germ p).some
 let u:C.Recipe (bundle g):={
  app:=(g _).frame
  naturality i s:=Germ.transport_frame (g _) (g _) i s }
 exact ⟨_,u,u.weight_eq c fun p => (g p).frame_change⟩
end Ctx.Code
end CurveBSD.BSD.Common
end
section
open CategoryTheory
namespace CurveBSD
open AlgebraicGeometry CategoryTheory Limits
namespace BSD.Common
variable {R I:Type} [CommRing R] {X:Sch R}
namespace LineBundle
open Sch
variable (P:I → X.OpenSub)
abbrev Has (p:X.Arg) (i:I):Prop:=(P i).contains p.x
lemma has_map {p q:X.Arg} (h:p ⟶ q) {i} (s:Has P p i):Has P q i:=
 show (P i).contains q.x from h.comm ▸ (P i).contains_map s _ _
structure ZCocycle where
 g {p:X.Arg} {i j}:Has P p i → Has P p j → pˣ
 naturality : ∀ {p q:X.Arg} (h:p ⟶ q) {i j} (s:Has P p i) (t:Has P p j),
  g (has_map P h s) (has_map P h t)=Units.map h.φ.toMonoidHom (g s t)
 cocycle : ∀ {p:X.Arg} {i j k} (s:Has P p i) (t:Has P p j) (u:Has P p k),
  g s t*g t u=g s u
variable {P}
namespace ZCocycle
variable (c:ZCocycle P)
structure Realized (L:LineBundle X) where
 frame {p:X.Arg} {i}:Has P p i → (L.fiber p.x).Frame
 naturality : ∀ {p q:X.Arg} (h:p ⟶ q) {i} (s:Has P p i),
  (L.map h.φ h.base.w h.comm).frame (frame s)=frame (has_map P h s)
 ratio : ∀ {p:X.Arg} {i j} (s:Has P p i) (t:Has P p j),
  (frame s).ratio (frame t)=c.g s t
section
variable (P)
private structure Index (p:X.Arg) where
 atIdx:p.S.sp → I
 isOpen : ∀ i,IsOpen {x | atIdx x=i}
 good : ∀ x,X.probe p.x x∈(P (atIdx x)).opens
section
variable {P}
private lemma Index.ext {p:X.Arg} {a₁ a₂:Index P p}
  (h1:a₁.atIdx=a₂.atIdx):a₁=a₂:=by
 cases a₁
 cases a₂
 simp only [Index.mk.injEq]
 exact h1
end
private lemma refinement (S:Test R) (U:I → S.sp.Opens)
  (h : ∀ x, ∃ i,x∈U i):
  ∃ (T:Test S) (a:T.sp → I),T.ι.FaithfullyFlat ∧
   (∀ i,IsOpen {x | a x=i}) ∧ ∀ x,(S.underHom T).sp x∈U (a x):=by
 let D (i):=(U i).toScheme
 let v:(∐ D) ⟶ S.sp:=Sigma.desc (fun i => (U i).ι)
 have face (i):Sigma.ι D i ≫ v=(U i).ι:=CategoryTheory.Limits.Sigma.ι_comp_desc _ _
 have:Surjective v:=by
  constructor
  intro x
  obtain ⟨i,xi⟩:=h x
  obtain ⟨y,rfl⟩:=(U i).range_ι.symm.subset xi
  exact ⟨Sigma.ι D i y,by rw [← Scheme.Hom.comp_apply,face]⟩
 letI:IsZariskiLocalAtSource (@AlgebraicGeometry.Smooth:MorphismProperty Scheme.{0}):=
  @HasRingHomProperty.instIsZariskiLocalAtSource _ RingHom.Smooth inferInstance
 have:Smooth v:=IsZariskiLocalAtSource.sigmaDesc (fun _ => by infer_instance)
 letI:IsZariskiLocalAtSource (@AlgebraicGeometry.Flat:MorphismProperty Scheme.{0}):=
  @HasRingHomProperty.instIsZariskiLocalAtSource _ _ AlgebraicGeometry.Flat.instHasRingHomPropertyFlat
 obtain ⟨A,p,hp,b⟩:=LocalLift.refine_affine (@Flat) v (by infer_instance)
  (.inr v.isOpenMap)
 let T:Test S := .of (spPreimage (p ≫ v))
 have e:spMap T.ι=p ≫ v:=spMap_spPreimage _
 rw [← e] at hp b
 refine ⟨T,(fun x => ((sigmaMk D).symm (p x)).1),
  (fpqc_spMap_iff _).mp ⟨⟨b,hp⟩,inferInstance⟩, ?_, ?_⟩
 · intro i
   have o:IsOpen {x:Σ j,D j | x.1=i}:=by
    rw [isOpen_sigma_iff]
    intro j
    by_cases k:j=i <;> simp [Set.preimage,k]
   exact o.preimage ((sigmaMk D).symm.continuous.comp p.continuous)
 · intro x
   change spMap T.ι x∈_
   rw [e,Scheme.Hom.comp_apply]
   obtain ⟨⟨i,y⟩,k⟩:=(sigmaMk D).surjective (p x)
   change v (p x)∈U ((sigmaMk D).symm (p x)).fst
   rw [← k,Homeomorph.symm_apply_apply,sigmaMk_mk, ← Scheme.Hom.comp_apply,face]
   exact (U i).range_ι.subset ⟨_,rfl⟩
variable {P} {p q r:X.Arg}
private def Index.map (h:p ⟶ q) (a:Index P p):Index P q where
 atIdx x:=a.atIdx (h.base.sp x)
 isOpen i:=(a.isOpen i).preimage h.base.sp.continuous
 good x:=by
  rw [← h.comm,Sch.probe_mapT]
  exact a.good _
private lemma Index.map_id (a:Index P p):a.map (𝟙 p)=a:=by
 apply Index.ext
 funext x
 change a.atIdx (spMap (.id _) x)=_
 rw [spMap_id]; rfl
private lemma Index.map_map (a:Index P p) (h:p ⟶ q) (k:q ⟶ r):
  (a.map h).map k=a.map (h ≫ k):=by
 apply Index.ext
 funext x
 change a.atIdx _=a.atIdx (spMap (k.φ.comp h.φ) x)
 rw [spMap_comp]
 rfl
private def Index.const {i} (s:Has P p i):Index P p where
 atIdx _:=i
 isOpen j:=by by_cases h:i=j <;> simp [h]
 good x:=((P i).contains_iff _).mp s ⟨_,rfl⟩
private def context (H : ∀ x, ∃ i,x∈(P i).opens):Ctx X where
 obj:=Index P
 map:=Index.map
 map_id:=Index.map_id
 map_map i j s:=s.map_map i j
 cover p:=by
  obtain ⟨T,a,h,o,g⟩:=refinement p.S (fun i => X.probe p.x ⁻¹ᵁ (P i).opens)
   (fun _ => H _)
  refine ⟨_,p.underHom T,h,⟨a,o,fun x => ?_⟩⟩
  change X.probe (X.mapT (p.S.underHom T) p.x) x∈_
  rw [Sch.probe_mapT]
  exact g _
private def Single (a:Index P p) (i:I):Prop := ∀ x,a.atIdx x=i
variable {a:Index P p} {i j:I}
private lemma Single.has (s:Single a i):Has P p i:=by
 rw [Has,OpenSub.contains_iff]
 rintro _ ⟨x,rfl⟩
 exact s x ▸ a.good x
private lemma Single.map (s:Single a i) (h:p ⟶ q):
  Single (a.map h) i:=fun _ => s _
private lemma Single.eq [Nontrivial p.S] (s:Single a i) (t:Single a j):i=j:=by
 let x:PrimeSpectrum p.S:=Classical.ofNonempty
 exact (s x).symm.trans (t x)
private def Rel (a b:Index P p) (x:pˣ):Prop:=
 ∃ (i j:I) (s:Single a i) (t:Single b j),c.g s.has t.has=x
private lemma rel_map {a b:Index P p} {x} (h:c.Rel a b x) (u:p ⟶ q):
  c.Rel (a.map u) (b.map u) (Units.map u.φ.toMonoidHom x):=by
 obtain ⟨i,j,s,t,rfl⟩:=h
 exact ⟨i,j,s.map u,t.map u,c.naturality u _ _⟩
private lemma rel_unique {a b:Index P p} {x y} (h:c.Rel a b x) (k:c.Rel a b y):x=y:=by
 cases subsingleton_or_nontrivial p.S
 · exact Units.ext (Subsingleton.elim ..)
 · obtain ⟨i,j,s,t,rfl⟩:=h
   obtain ⟨i',j',s',t',rfl⟩:=k
   cases s.eq s'
   cases t.eq t'
   rfl
private abbrev arr (p:X.Arg) {T} (h:p.S ⟶ T):
  p ⟶ (⟨T,X.mapT h p.x⟩:X.Arg):=⟨h,rfl⟩
private lemma local3 (a b d:Index P p) (x:p.S.sp):
  ∃ (T:Test R) (h:p.S ⟶ T),h.Around x ∧ ∃ i j k,
   Single (a.map (arr p h)) i∧Single (b.map (arr p h)) j∧Single (d.map (arr p h)) k:=by
 obtain ⟨T,h,w,k⟩:=Test.exists_around (S:=p.S) (p:=x)
  (V:=⟨_,(a.isOpen (a.atIdx x)).inter
   ((b.isOpen (b.atIdx x)).inter (d.isOpen (d.atIdx x)))⟩) ⟨rfl,rfl,rfl⟩
 exact ⟨T,h,w,_,_,_,fun y => (k ⟨y,rfl⟩).1,
  fun y => (k ⟨y,rfl⟩).2.1,fun y => (k ⟨y,rfl⟩).2.2⟩
private def family (a b:Index P p):(GS.Gm R).space.testFun.Family p.S where
 rel h x:=c.Rel (a.map (arr p h)) (b.map (arr p h)) x
 unique:=c.rel_unique
 map:=by
  intro T U h x hx k
  let u:=Arg.factor (arr p h) (arr p (h ≫ k)) k.φ rfl
  have m:=c.rel_map hx u
  rw [Index.map_map,Index.map_map,show arr p h ≫ u=arr p (h ≫ k) from Arg.hom_ext rfl] at m
  exact m
 cover x:=by
  obtain ⟨T,h,w,i,j,-,s,t,-⟩:=local3 a b b x
  exact ⟨T,h,w,_,i,j,s,t,rfl⟩
private lemma units_eq {p:X.Arg} {x y:pˣ}
  (h : ∀ z, ∃ (T:Test R) (u:p.S ⟶ T),u.Around z ∧
   Units.map u.φ.toMonoidHom x=Units.map u.φ.toMonoidHom y):
  x=y:=
 (GS.Gm R).space.testFun_isSheaf.sep (S:=p.S) (x:=x) (y:=y) h
private def app (a b:Index P p):pˣ:=
 ((GS.Gm R).space.testFun_isSheaf.glue (c.family a b)).choose
private lemma app_map_of_rel (a b:Index P p) (h:p ⟶ q)
  {y} (k:c.Rel (a.map h) (b.map h) y):
  Units.map h.φ.toMonoidHom (c.app a b)=y:=by
 induction h using Arg.under_induction with
 | _ T =>
   exact ((GS.Gm R).space.testFun_isSheaf.glue (c.family a b)).choose_spec
    (i:=p.S.underHom T) (y:=y) k
private lemma app_map (a b:Index P p) (h:p ⟶ q) {i j}
  (s:Single (a.map h) i) (t:Single (b.map h) j):
  Units.map h.φ.toMonoidHom (c.app a b)=c.g s.has t.has:=
 c.app_map_of_rel a b h ⟨_,_,s,t,rfl⟩
private lemma natural (a b:Index P p) (h:p ⟶ q):
  c.app (a.map h) (b.map h)=Units.map h.φ.toMonoidHom (c.app a b):=by
 apply units_eq (p:=q)
 intro x
 obtain ⟨T,k,w,i,j,-,s,t,-⟩:=local3 (a.map h) (b.map h) (b.map h) x
 refine ⟨T,k,w,(c.app_map _ _ _ s t).trans ?_⟩
 have s':=s
 have t':=t
 rw [Index.map_map] at s' t'
 exact (c.app_map _ _ _ s' t').symm
private lemma app_cocycle (a b d:Index P p):c.app a b*c.app b d=c.app a d:=by
 apply units_eq (p:=p)
 intro x
 obtain ⟨T,k,w,i,j,l,s,t,u⟩:=local3 a b d x
 refine ⟨T,k,w,?_⟩
 rw [map_mul]
 change Units.map (arr p k).φ.toMonoidHom _ * Units.map (arr p k).φ.toMonoidHom _=_
 exact (congrArg₂ _ (c.app_map _ _ _ s t) (c.app_map _ _ _ t u)).trans
  ((c.cocycle _ _ _).trans (c.app_map _ _ _ s u).symm)
private def code (H : ∀ x, ∃ i,x∈(P i).opens):(context H).Code where
 app:=c.app
 cocycle:=c.app_cocycle
 naturality _ _ _:=c.natural _ _ _
private lemma app_const (s:Has P p i) (t:Has P p j):
  c.app (Index.const s) (Index.const t)=c.g s t:=by
 have e:=c.app_map (Index.const s) (Index.const t) (𝟙 p) (i:=i) (j:=j)
  (fun _ => rfl) (fun _ => rfl)
 exact Units.ext (congrArg Units.val e)
end
lemma effective (H : ∀ x, ∃ i,x∈(P i).opens):
  ∃ L:LineBundle X,Nonempty (c.Realized L):=by
 obtain ⟨L,u,e⟩:=(c.code H).effective
 refine ⟨L,⟨{
  frame:=fun s => u.app (Index.const s)
  naturality:=fun h _ s => u.naturality h (Index.const s)
  ratio := ?_
 }⟩⟩
 intro p i j s t
 change u.weight.app (Index.const s) (Index.const t)=_
 rw [e]
 exact c.app_const s t
end ZCocycle
end LineBundle
end BSD.Common
end CurveBSD
end
section
open CategoryTheory
open CategoryTheory
namespace CurveBSD.BSD.P2.H
open CategoryTheory CategoryTheory Limits MonoidalCategory BSD.SharedCat
open scoped ZeroObject
universe u
variable {A:Arith.{u}} {X Y Z:A.C}
variable {S T:Subobject X} {r:ℝ}
private lemma mass_sup (h:liftCut S≤liftCut T):
  mass ((S⊔T:Subobject X):A.C)=mass (T:A.C):=by
 rw [← size_liftCut, ← size_liftCut,liftCut_sup,sup_eq_right.mpr h]
lemma dgap_tensor_top (h:liftCut S≤liftCut T) (Y:A.C) [Bundle Y]:
  dgap ((Subobject.tensor S (⊤:Subobject Y))) ((Subobject.tensor T ⊤))=dgap S T*mass Y:=by
 unfold dgap
 rw [← Subobject.sup_tensor,subdeg_tensor_top,subdeg_tensor_top,mass_sup h]; ring
lemma dgap_top_tensor (Y:A.C) [Bundle Y] (h:liftCut S≤liftCut T):
  dgap ((Subobject.tensor (⊤:Subobject Y) S)) ((Subobject.tensor ⊤ T))=mass Y*dgap S T:=by
 unfold dgap
 rw [← Subobject.tensor_sup,subdeg_top_tensor,subdeg_top_tensor,mass_sup h]; ring
lemma GapLE.tensor_top (h:GapLE S T r) (Y:A.C) [Bundle Y]:
  GapLE ((Subobject.tensor S (⊤:Subobject Y))) ((Subobject.tensor T ⊤)) (r*mass Y) where
 lift:=by rw [liftCut_tensor,liftCut_tensor]; exact tensorCut_mono h.lift le_rfl
 le:=by rw [dgap_tensor_top h.lift]; exact mul_le_mul_of_nonneg_right h.le (mass_nonneg _)
lemma GapLE.top_tensor (h:GapLE S T r) (Y:A.C) [Bundle Y]:
  GapLE ((Subobject.tensor (⊤:Subobject Y) S)) ((Subobject.tensor ⊤ T)) (mass Y*r) where
 lift:=by rw [liftCut_tensor,liftCut_tensor]; exact tensorCut_mono le_rfl h.lift
 le:=by rw [dgap_top_tensor _ h.lift]; exact mul_le_mul_of_nonneg_left h.le (mass_nonneg _)
variable [Bundle X] [Bundle Y]
lemma dgap_tensor_right (h:liftCut S≤liftCut T) (U:Subobject Y):
  dgap ((Subobject.tensor S U)) ((Subobject.tensor T U))=dgap S T*mass (U:A.C):=by
 unfold dgap
 rw [← Subobject.sup_tensor,subdeg_tensor,subdeg_tensor,mass_sup h]; ring
lemma dgap_tensor_left (U:Subobject Y) (h:liftCut S≤liftCut T):
  dgap ((Subobject.tensor U S)) ((Subobject.tensor U T))=mass (U:A.C)*dgap S T:=by
 unfold dgap
 rw [← Subobject.tensor_sup,subdeg_tensor,subdeg_tensor,mass_sup h]; ring
lemma GapLE.tensor_right (h:GapLE S T r) (U:Subobject Y):
  GapLE ((Subobject.tensor S U)) ((Subobject.tensor T U)) (r*mass (U:A.C)) where
 lift:=by rw [liftCut_tensor,liftCut_tensor]; exact tensorCut_mono h.lift le_rfl
 le:=by rw [dgap_tensor_right h.lift]; exact mul_le_mul_of_nonneg_right h.le (mass_nonneg _)
lemma GapLE.tensor_left (h:GapLE S T r) (U:Subobject Y):
  GapLE ((Subobject.tensor U S)) ((Subobject.tensor U T)) (mass (U:A.C)*r) where
 lift:=by rw [liftCut_tensor,liftCut_tensor]; exact tensorCut_mono le_rfl h.lift
 le:=by rw [dgap_tensor_left _ h.lift]; exact mul_le_mul_of_nonneg_left h.le (mass_nonneg _)
variable {L U:Subobject Y}
lemma dgap_interval_left (hl:Saturated L) (hle:L≤U) (h:liftCut S≤liftCut T):
  dgap ((Subobject.tensor U S)) ((Subobject.tensor L ⊤)⊔(Subobject.tensor U T)) =
   (mass (U:A.C)-mass (L:A.C))*dgap S T:=by
 have m (S:Subobject X):
   subdeg ((Subobject.tensor L ⊤)⊔(Subobject.tensor U S)) =
    subdeg ((Subobject.tensor L (⊤:Subobject X)))+subdeg ((Subobject.tensor U S))-subdeg ((Subobject.tensor L S)):=by
  have e:(Subobject.tensor L ⊤)⊓(Subobject.tensor U S)=(Subobject.tensor L S):=by
   apply le_antisymm
   · rw [hl.tensor_eq_inf S]
     exact inf_le_inf le_rfl (Subobject.tensor_mono le_top le_rfl)
   · exact le_inf (Subobject.tensor_mono le_rfl le_top) (Subobject.tensor_mono hle le_rfl)
  exact eq_sub_of_add_eq (e ▸ subdeg_modular _ _)
 rw [dgap,sup_left_comm, ← Subobject.tensor_sup,m,m,sub_mul,
   ← dgap_tensor_left _ h, ← dgap_tensor_left _ h]
 rw [dgap,dgap,← Subobject.tensor_sup,← Subobject.tensor_sup]
 ring
lemma GapLE.interval_left (h:GapLE S T r) (hl:Saturated L) (hle:L≤U):
  GapLE ((Subobject.tensor U S)) ((Subobject.tensor L ⊤)⊔(Subobject.tensor U T)) ((mass (U:A.C)-mass (L:A.C))*r) where
 lift:=((h.tensor_left U).mono le_rfl le_sup_right).lift
 le:=by
  rw [dgap_interval_left hl hle h.lift]
  apply mul_le_mul_of_nonneg_left h.le
  rw [← size_liftCut, ← size_liftCut]
  exact sub_nonneg.mpr (size_mono (liftCut_mono hle))
end CurveBSD.BSD.P2.H
end
end
section
open CategoryTheory
open CategoryTheory
namespace CurveBSD
open CategoryTheory CategoryTheory MonoidalCategory
noncomputable section
namespace BSD.P2.H
open SharedCat
variable {A:Arith} {X Y:A.C}
def curtain (U:Cut X) (V:Cut Y):Cut (X ⊗ Y):=
 (BSD.P2.H.tensorCut U ⊤)⊔(BSD.P2.H.tensorCut ⊤ V)
lemma curtain_mono {U U':Cut X} {V V':Cut Y}
  (hu:U≤U') (hv:V≤V'):curtain U V≤curtain U' V':=
 sup_le_sup (tensorCut_mono hu le_rfl) (tensorCut_mono le_rfl hv)
lemma size_curtain (U:Cut X) (V:Cut Y):
  size (curtain U V)=size U*mass Y+mass X*size V-size U*size V:=by
 have h:=size_inf_add_size_sup ((BSD.P2.H.tensorCut U ⊤)) ((BSD.P2.H.tensorCut ⊤ V))
 simpa only [← tensorCut_eq_inf,size_tensorCut,size_cut_top,eq_sub_iff_add_eq',
  curtain] using h
private lemma curtain_iInf_aux {Z:A.C} (f:Cut X → Cut Z)
  (hf:Monotone f) (hc:Continuous f) (ht:f ⊤=⊤)
  (hs : ∀ x y,f (x⊔y)=f x⊔f y) (a b:ℝ)
  (hv : ∀ x,size (f x)=a*size x+b) {ι:Sort*} (U:ι → Cut X):
  f (⨅ i,U i) = ⨅ i,f (U i):=by
 cases isEmpty_or_nonempty ι
 · simp [ht]
 refine map_iInf_of_inf_of_continuous (fun x y => ?_) hc _
 apply eq_of_le_of_size_le (le_inf (hf inf_le_left) (hf inf_le_right))
 have e:=size_inf_add_size_sup (f x) (f y)
 rw [← hs,hv,hv,hv] at e
 rw [hv]
 linarith only [e,congrArg (a * ·) (size_inf_add_size_sup x y)]
lemma curtain_iInf_left {ι:Sort*} (U:ι → Cut X) (V:Cut Y):
  curtain (⨅ i,U i) V = ⨅ i,curtain (U i) V:=by
 refine curtain_iInf_aux _ (fun _ _ h => curtain_mono h le_rfl)
  ((lipschitz_tensorCut_right X ⊤).continuous.sup continuous_const)
  (by simp [curtain]) ?_ (mass Y-size V) (mass X*size V) ?_ U
 · intro x y; unfold curtain; rw [sup_tensorCut]; ac_rfl
 · intro x; rw [size_curtain]; ring
lemma curtain_iInf_right (U:Cut X) {ι:Sort*} (V:ι → Cut Y):
  curtain U (⨅ i,V i) = ⨅ i,curtain U (V i):=by
 refine curtain_iInf_aux _ (fun _ _ h => curtain_mono le_rfl h)
  (continuous_const.sup (lipschitz_tensorCut_left ⊤ Y).continuous)
  (by simp [curtain]) ?_ (mass X-size U) (size U*mass Y) ?_ V
 · intro x y; unfold curtain; rw [tensorCut_sup]; ac_rfl
 · intro x; rw [size_curtain]; ring
end BSD.P2.H
namespace BSD.P2.Score
open H
variable {A:Arith} {X Y Z:A.C}
section
variable {f:Score (Cut X)} {g:Score (Cut Y)} {k:Score (Cut (X ⊗ Y))}
lemma boxtimes_lower (f:Score (Cut X)) (g:Score (Cut Y)) (a b:ℝ):
  (BSD.P2.H.tensorCut (f.level a) (g.level b))≤((BSD.P2.Score.boxtimes f g)).level (a+b):=by
 rw [tensorCut_eq_inf]; exact inf_le_level_add (f:=f.leftCy Y) (g:=g.rightCy X) le_rfl
lemma boxtimes_upper (f:Score (Cut X)) (g:Score (Cut Y)) (a b:ℝ):
  ((BSD.P2.Score.boxtimes f g)).level (a+b)≤curtain (f.level a) (g.level b):=
 level_add_le_sup le_rfl
lemma le_boxtimes_iff:
  k≤(BSD.P2.Score.boxtimes f g) ↔ ∀ a b,k.level (a+b)≤curtain (f.level a) (g.level b):=
 le_add_iff'
end
lemma boxtimes_add_add (f f':Score (Cut X)) (g g':Score (Cut Y)):
  (BSD.P2.Score.boxtimes (f+f') (g+g'))=(BSD.P2.Score.boxtimes f g)+(BSD.P2.Score.boxtimes f' g'):=by
 apply le_antisymm
 · rw [boxtimes,add_le_iff]
   intro a b t h
   obtain ⟨c,d,hc,hd,rfl⟩ : ∃ c d,c<a∧d<b∧t=c+d:=
    ⟨(t+a-b)/2,(t+b-a)/2,by linarith,by linarith,by ring⟩
   rw [level_leftCy,level_rightCy, ← tensorCut_eq_inf]
   apply (tensorCut_mono ((f+f').level_le_strict hc) ((g+g').level_le_strict hd)).trans
   rw [strict_add,strict_add]
   simp only [iSup_tensorCut]
   simp only [tensorCut_iSup,iSup_le_iff]
   intro x x' h₁ y y' h₂
   rw [tensorCut_inf_inf]
   exact (inf_le_inf (boxtimes_lower ..) (boxtimes_lower ..)).trans
    (inf_le_level_add (by linarith))
 · rw [le_boxtimes_iff]
   intro a b
   rw [level_add f,level_add g]
   simp only [curtain_iInf_left]
   simp only [curtain_iInf_right,le_iInf_iff]
   intro x x' h₁ y y' h₂
   exact (level_add_le_sup (show (x+y)+(x'+y')≤a+b by linarith)).trans
    (sup_le ((boxtimes_upper ..).trans (curtain_mono le_sup_left le_sup_left))
     ((boxtimes_upper ..).trans (curtain_mono le_sup_right le_sup_right)))
variable (f:Score (Cut X)) (g:Score (Cut Y)) (h:Score (Cut Z))
@[simp] theorem scale_boxtimes (a:ℝ):
  ((BSD.P2.Score.boxtimes f g)).scale a=(BSD.P2.Score.boxtimes (f.scale a) (g.scale a)):=by simp [boxtimes]
variable {f g h}
section
variable [Neutral X] [Neutral Y]
lemma hyaline_const (X:A.C) [Neutral X] (c:ℝ):
  (const (L:=Cut X) c).Hyaline:=by
 intro a
 rw [level_const]
 split <;> simp
@[simp] theorem hyaline_zero (X:A.C) [Neutral X]:
  (0:Score (Cut X)).Hyaline:=hyaline_const X 0
variable {k:Score (Cut X)}
end
end BSD.P2.Score
namespace BSD.P2.H.BitRack
open Obs
open scoped Score
variable {A:Arith} (D:BitRack A)
variable {α β γ:Type} [FinAlphabet α] [FinAlphabet β] [FinAlphabet γ]
def fuse (f:Score (Cut (D.obj α))) (g:Score (Cut (D.obj β))):
  Score (Cut (D.obj (α×β))):=
 (BSD.P2.Score.slideIso (D.pair α β) (((BSD.P2.Score.boxtimes f g))))
variable (f:Score (Cut (D.obj α))) (g:Score (Cut (D.obj β)))
variable (h:Score (Cut (D.obj γ)))
open Score
end BSD.P2.H.BitRack
end
end CurveBSD
end
noncomputable section
open CategoryTheory
open Filter
open CurveBSD CategoryTheory
namespace CurveBSD.BSD.P2
open CurveBSD
open CategoryTheory CategoryTheory MonoidalCategory Limits Filter Topology Set SharedCat H
open Tape.K10.Far
variable {A:Arith} {X Y:A.C}
namespace H.Depth
variable (d:Depth A) {U V:Cut X}
def sp (U:Cut X):=
 (𝓝[{u | Rational u}] U).limUnder d.spec
def fee (U V:Cut X):=dirDist (d.sp U) (d.sp V)
def excess (U V:Cut X):=dirDist U V*d.cost-d.fee U V
variable [Shifts A] [Good A] [Bundle X]
lemma lim_spec (h:Visible U):
  Tendsto d.spec (𝓝[{u | Rational u}] U) (𝓝 (d.sp U)):=by
 let:=Good.walk A
 let:=torsion_complete (d.red X)
 have:=mem_closure_iff_nhdsWithin_neBot.mp h
 apply Cauchy.le_nhds_lim
 refine Metric.cauchy_iff.mpr ⟨by infer_instance, ?_⟩
 have hl:LipschitzOnWith ⟨d.cost,d.cost_nonneg⟩ d.spec {u:Cut X | Rational u}:=
  LipschitzOnWith.of_dist_le_mul fun _ hu _ hv => d.dist_spec_le hu hv
 intro ε hε
 obtain ⟨δ,H,D⟩:=Metric.uniformContinuousOn_iff.mp hl.uniformContinuousOn ε hε
 refine ⟨d.spec '' ({u | Rational u}∩Metric.ball U (δ/2)),image_mem_map
  (inter_mem_nhdsWithin _ (Metric.ball_mem_nhds _ (half_pos H))), ?_⟩
 rintro _ ⟨x,⟨rx,hx⟩,rfl⟩ _ ⟨y,⟨ry,hy⟩,rfl⟩
 exact D x rx y ry ((dist_triangle_right ..).trans_lt
  ((add_lt_add hx hy).trans_eq (add_halves _)))
lemma lim_sp {ι:Type*} {u:ι → Cut X} {l:Filter ι}
  (h:Visible U) (r : ∀ i,Rational (u i)) (t:Tendsto u l (𝓝 U)):
  Tendsto (fun i => d.spec (u i)) l (𝓝 (d.sp U)):=
 (d.lim_spec h).comp (tendsto_nhdsWithin_iff.mpr ⟨t,Eventually.of_forall r⟩)
lemma sp_eq (h:Rational U):d.sp U=d.spec U:=
 tendsto_nhds_unique (d.lim_sp (l:=pure ()) h.visible (fun _ => h) tendsto_const_nhds)
  tendsto_const_nhds
lemma lim_fee {ι:Type*} {u v:ι → Cut X} {l:Filter ι}
  (hu:Visible U) (ru : ∀ i,Rational (u i)) (tu:Tendsto u l (𝓝 U))
  (hv:Visible V) (rv : ∀ i,Rational (v i)) (tv:Tendsto v l (𝓝 V)):
  Tendsto (fun i => dirDist (d.spec (u i)) (d.spec (v i))) l (𝓝 (d.fee U V)):=
 binary_tendsto dirDist continuous_dirDist (d.lim_sp hu ru tu) (d.lim_sp hv rv tv)
lemma fee_le (hu:Visible U) (hv:Visible V):
  d.fee U V≤dirDist U V*d.cost:=by
 obtain ⟨u,ru,tu⟩:=hu.approx
 obtain ⟨v,rv,tv⟩:=hv.approx
 exact le_of_tendsto_of_tendsto' (d.lim_fee hu ru tu hv rv tv)
  ((binary_tendsto dirDist continuous_dirDist tu tv).mul_const _)
  (fun _ => d.dirDist_spec_le (ru _) (rv _))
lemma excess_nonneg (hu:Visible U) (hv:Visible V):
  0≤d.excess U V:=
 sub_nonneg.mpr (d.fee_le hu hv)
lemma sp_mono (hu:Visible U) (hv:Visible V) (h:U≤V):d.sp U≤d.sp V:=by
 rw [← dirDist_eq_zero]
 refine le_antisymm ((d.fee_le hu hv).trans_eq ?_) (dirDist_nonneg ..)
 rw [dirDist_eq_zero.mpr h,zero_mul]
lemma dist_sp_le (hu:Visible U) (hv:Visible V):
  dist (d.sp U) (d.sp V)≤dist U V*d.cost:=by
 rw [dist_eq_dirDist_add,dist_eq_dirDist_add,add_mul]
 exact add_le_add (d.fee_le hu hv) (d.fee_le hv hu)
lemma size_sp (hu:Visible U):size (d.sp U)=size U*d.cost:=by
 obtain ⟨u,ru,tu⟩:=hu.approx
 refine tendsto_nhds_unique ((continuous_size.tendsto _).comp (d.lim_sp hu ru tu))
  ((((continuous_size.tendsto _).comp tu).mul_const _).congr' ?_)
 exact Eventually.of_forall fun _ => (d.size_spec (ru _)).symm
lemma sp_top:d.sp (⊤:Cut X)=⊤:=by rw [sp_eq _ (rational_top _),spec_top]
lemma project_sp {d e:Depth A} (h:e≤d) (hu:Visible U):
  (d.sp U).push (proj h X)=e.sp U:=by
 obtain ⟨u,ru,tu⟩:=hu.approx
 refine tendsto_nhds_unique
  (((Torsion.continuous_push _).tendsto _).comp (d.lim_sp hu ru tu))
  ((e.lim_sp hu ru tu).congr' (Eventually.of_forall fun i => ?_))
 rw [Function.comp_apply,spec,spec, ← Subobject.push_comp,π_proj]
lemma excess_eq (hu:Visible U) (V:Cut X):
  d.excess U V=size (d.sp U⊓d.sp V)-size (U⊓V)*d.cost:=by
 unfold excess fee dirDist
 rw [d.size_sp hu]
 ring
lemma excess_inf (hu:Visible U) (hv:Visible V):
  d.excess U V=dirDist (d.sp U⊓d.sp V) (d.sp (U⊓V)):=by
 have hi:=hu.inf hv
 rw [excess_eq _ hu,dirDist,inf_eq_right.mpr (le_inf
  (d.sp_mono hi hu inf_le_left) (d.sp_mono hi hv inf_le_right)),size_sp _ hi]
lemma excess_sup (hu:Visible U) (hv:Visible V):
  d.excess U V=dirDist (d.sp (U⊔V)) (d.sp U⊔d.sp V):=by
 have hi:=hu.sup hv
 rw [dirDist,inf_eq_right.mpr (sup_le
  (d.sp_mono hu hi le_sup_left) (d.sp_mono hv hi le_sup_right)),size_sp _ hi,
  excess,fee,dirDist_eq_size_sup_sub,dirDist_eq_size_sup_sub,size_sp _ hv]
 ring
lemma excess_mono {d e:Depth A} (h:d≤e) (hu:Visible U) (hv:Visible V):
  d.excess U V≤e.excess U V:=by
 rw [d.excess_sup hu hv,e.excess_sup hu hv, ← project_sp h (hu.sup hv),
  ← project_sp h hu, ← project_sp h hv, ← Subobject.push_sup]
 exact Torsion.dirDist_push_le ..
lemma excess_le (hu:Rational U) (hv:Rational V):
  d.excess U V≤cutDeg (U⊔V)+cutDeg (U⊓V)-cutDeg U-cutDeg V:=by
 rw [excess_eq _ hu.visible,sp_eq _ hu,sp_eq _ hv]
 exact d.intersection_loss hu hv
lemma fee_sum (hu:Visible U) (hv:Visible V) {ι:Type*} {s:Finset ι} {D:ι → Depth A}
  (h:(s:Set ι).Pairwise (fun i j => (D i).Coprm (D j))):
  (∑ i∈s,D i).fee U V = ∑ i∈s,(D i).fee U V:=by
 obtain ⟨u,ru,tu⟩:=hu.approx
 obtain ⟨v,rv,tv⟩:=hv.approx
 exact tendsto_nhds_unique (lim_fee _ hu ru tu hv rv tv)
  ((tendsto_finsetSum s fun i _ => (D i).lim_fee hu ru tu hv rv tv).congr'
   (Eventually.of_forall fun _ => (gap_sum _ _ h).symm))
lemma excess_sum (hu:Visible U) (hv:Visible V) {ι:Type*} {s:Finset ι} {D:ι → Depth A}
  (h:(s:Set ι).Pairwise (fun i j => (D i).Coprm (D j))):
  (∑ i∈s,D i).excess U V = ∑ i∈s,(D i).excess U V:=by
 unfold excess
 rw [cost_sum,fee_sum hu hv h,Finset.mul_sum,Finset.sum_sub_distrib]
variable [Bundle Y]
lemma fee_push (f:X ⟶ Y) [Mono f] (hs:Saturated (imageSubobject f))
  (hu:Visible U) (hv:Visible V):
  d.fee (pushCut f U) (pushCut f V)=d.fee U V:=by
 obtain ⟨u,ru,tu⟩:=hu.approx
 obtain ⟨v,rv,tv⟩:=hv.approx
 refine tendsto_nhds_unique (d.lim_fee (hu.push f) (fun _ => (ru _).push f)
  (((continuous_pushCut f).tendsto _).comp tu) (hv.push f) (fun _ => (rv _).push f)
  (((continuous_pushCut f).tendsto _).comp tv)) ((d.lim_fee hu ru tu hv rv tv).congr' ?_)
 exact Eventually.of_forall fun _ => (spec_dir_push d f hs (ru _) (rv _)).symm
lemma fee_pull (f:Y ⟶ X) [Epi f] (hu:Visible U) (hv:Visible V):
  d.fee (pullCut f U) (pullCut f V)=d.fee U V:=by
 obtain ⟨u,ru,tu⟩:=hu.approx
 obtain ⟨v,rv,tv⟩:=hv.approx
 refine tendsto_nhds_unique (d.lim_fee (hu.pull f) (fun _ => (ru _).pull f)
  (((continuous_pullCut f).tendsto _).comp tu) (hv.pull f) (fun _ => (rv _).pull f)
  (((continuous_pullCut f).tendsto _).comp tv)) ((d.lim_fee hu ru tu hv rv tv).congr' ?_)
 exact Eventually.of_forall fun _ => (spec_dir_pull d f (ru _) (rv _)).symm
lemma fee_box_left (hu:Visible U) (hv:Visible V) {S:Cut Y} (hs:Visible S):
  d.fee (box U S) (box V S)=d.fee U V*(mass Y-size S):=by
 obtain ⟨u,ru,tu⟩:=hu.approx
 obtain ⟨v,rv,tv⟩:=hv.approx
 obtain ⟨s,rs,ts⟩:=hs.approx
 refine tendsto_nhds_unique (d.lim_fee (hu.box hs) (fun _ => box_rat (ru _) (rs _))
  (box_tendsto tu ts) (hv.box hs) (fun _ => box_rat (rv _) (rs _)) (box_tendsto tv ts))
  (((d.lim_fee hu ru tu hv rv tv).mul
   (tendsto_const_nhds.sub ((continuous_size.tendsto _).comp ts))).congr' ?_)
 exact Eventually.of_forall fun _ => (spec_dir_box_left d (ru _) (rv _) (rs _)).symm
lemma fee_box_right (hu:Visible U) {S T:Cut Y} (hs:Visible S) (ht:Visible T):
  d.fee (box U S) (box U T)=(mass X-size U)*d.fee S T:=by
 obtain ⟨u,ru,tu⟩:=hu.approx
 obtain ⟨s,rs,ts⟩:=hs.approx
 obtain ⟨t,rt,tt⟩:=ht.approx
 refine tendsto_nhds_unique (d.lim_fee (hu.box hs) (fun _ => box_rat (ru _) (rs _))
  (box_tendsto tu ts) (hu.box ht) (fun _ => box_rat (ru _) (rt _)) (box_tendsto tu tt))
  (((tendsto_const_nhds.sub ((continuous_size.tendsto _).comp tu)).mul
   (d.lim_fee hs rs ts ht rt tt)).congr' ?_)
 exact Eventually.of_forall fun _ => (spec_dir_box_right d (ru _) (rs _) (rt _)).symm
end H.Depth
namespace Tape.K10.Far
section
open Depth
variable {d e:Depth A} {U V P:Cut X}
def spec_runoff (h:e≤d) (U V P:Cut X):=
 dirDist ((d.spec U⊓d.spec V).push (proj h X)) (e.spec P)
lemma spec_runoff_pull (h:e≤d) (f:Y ⟶ X) [Epi f]
  (hu:Rational U) (hv:Rational V) (hp:Rational P):
  spec_runoff h (pullCut f U) (pullCut f V) (pullCut f P)=spec_runoff h U V P:=by
 rw [spec_runoff,Torsion.dirDist_push, ← d.spec_pull_epi _ hu,
  ← d.spec_pull_epi _ hv, ← e.spec_pull_epi _ hp,
  ← Subobject.pull_inf, ← Subobject.pull_comp, ← proj_naturality,
  Subobject.pull_comp,Torsion.dirDist_pull_epi,spec_runoff,Torsion.dirDist_push]
lemma inf_tensor_top [Torsion X] (S T:Subobject X) (Y:A.C) [Bundle Y]:
  (S⊓T).tensor (⊤:Subobject Y)=S.tensor ⊤⊓T.tensor ⊤:=by
 refine eq_of_le_of_size_eq (le_inf
  (Subobject.tensor_mono inf_le_left le_rfl)
  (Subobject.tensor_mono inf_le_right le_rfl)) ?_
 rw [← sub_eq_iff_eq_add.mpr (size_inf_add_size_sup _ _).symm, ← Subobject.sup_tensor]
 simp_rw [size_tensor_top, ← add_mul, ← sub_mul]
 rw [← size_inf_add_size_sup,add_sub_cancel_right]
lemma spec_runoff_cyl (h:e≤d) (hu:Rational U) (hv:Rational V) (hp:Rational P)
  (Y:A.C) [Bundle Y]:
  spec_runoff h ((BSD.P2.H.tensorCut U (⊤:Cut Y))) ((BSD.P2.H.tensorCut V ⊤)) ((BSD.P2.H.tensorCut P ⊤))=spec_runoff h U V P*P2.H.mass Y:=by
 have eq:proj h _ ≫ (e.redLeft X Y).hom =
   (d.redLeft X Y).hom ≫ ((proj h X) ▷ Y):=by
  rw [← cancel_epi (d.π _),π_proj_assoc,π_redLeft_hom,π_redLeft_hom_assoc,
   ← comp_whiskerRight,π_proj]
 rw [spec_runoff, ← Torsion.dirDist_push_mono (e.redLeft ..).hom,
  ← Subobject.push_comp,eq,Subobject.push_comp,Subobject.push_inf,
  d.redLeft_spec hu,d.redLeft_spec hv, ← inf_tensor_top,e.redLeft_spec hp,
  Subobject.push_tensor_whiskerRight,dirDist_tensor_top,spec_runoff]
lemma box_proj' {B:Cut Y} (hb:Rational B) (U:Cut X):
  pullCut (X ◁ (sat B).proj) ((BSD.P2.H.tensorCut U ⊤))=box U B:=by
 rw [← id_tensorHom,pullCut_tensor,pullCut_tensor_bot,
   pullCut_proj_bot,hb.liftCut_sat,pullCut_id,pullCut_id,pullCut_top,
   bot_tensorCut,bot_sup_eq,sup_comm]
lemma spec_runoff_box (h:e≤d) (hu:Rational U) (hv:Rational V) (hp:Rational P)
  {B:Cut Y} (hb:Rational B):
  spec_runoff h (box U B) (box V B) (box P B)=spec_runoff h U V P*(P2.H.mass Y-size B):=by
 have:=hb.saturated.bundle
 simp_rw [← box_proj' hb]
 rw [spec_runoff_pull _ _ (hu.tensor (rational_top _)) (hv.tensor (rational_top _))
  (hp.tensor (rational_top _)),spec_runoff_cyl h hu hv hp,mass_quot,hb.mass_sat]
end
open Depth
variable {d e:Depth A} {U V P:Cut X}
def runoff (h:e≤d) (U V P:Cut X):=
 dirDist ((d.sp U⊓d.sp V).push (proj h X)) (e.sp P)
variable [Shifts A] [H.Good A] [Bundle X]
lemma runoff_lim (h:e≤d) {u v p:ℕ → Cut X}
  (hu:Visible U) (ru : ∀ n,Rational (u n)) (tu:Tendsto u atTop (𝓝 U))
  (hv:Visible V) (rv : ∀ n,Rational (v n)) (tv:Tendsto v atTop (𝓝 V))
  (hp:Visible P) (rp : ∀ n,Rational (p n)) (tp:Tendsto p atTop (𝓝 P)):
  Tendsto (fun n => spec_runoff h (u n) (v n) (p n)) atTop (𝓝 (runoff h U V P)):=
 binary_tendsto dirDist continuous_dirDist
  (((Torsion.continuous_push _).tendsto _).comp
   (binary_tendsto (· ⊓ ·) (by fun_prop) (d.lim_sp hu ru tu) (d.lim_sp hv rv tv)))
  (e.lim_sp hp rp tp)
lemma runoff_box [Bundle Y] (h:e≤d)
  (hu:Visible U) (hv:Visible V) (hp:Visible P) {B:Cut Y} (hb:Visible B):
  runoff h (box U B) (box V B) (box P B)=runoff h U V P*(P2.H.mass Y-size B):=by
 obtain ⟨u,ru,tu⟩:=hu.approx
 obtain ⟨v,rv,tv⟩:=hv.approx
 obtain ⟨p,rp,tp⟩:=hp.approx
 obtain ⟨b,rb,tb⟩:=hb.approx
 refine tendsto_nhds_unique (runoff_lim h
  (hu.box hb) (fun _ => box_rat (ru _) (rb _)) (box_tendsto tu tb)
  (hv.box hb) (fun _ => box_rat (rv _) (rb _)) (box_tendsto tv tb)
  (hp.box hb) (fun _ => box_rat (rp _) (rb _)) (box_tendsto tp tb))
  (((runoff_lim h hu ru tu hv rv tv hp rp tp).mul
   (tendsto_const_nhds.sub ((continuous_size.tendsto _).comp tb))).congr' ?_)
 exact Eventually.of_forall fun _ => (spec_runoff_box h (ru _) (rv _) (rp _) (rb _)).symm
end Tape.K10.Far
end CurveBSD.BSD.P2
end
section
open CategoryTheory
open Filter
open CategoryTheory
namespace CurveBSD
open CategoryTheory CategoryTheory Limits Filter
open scoped Topology
namespace BSD.P2.Tape
open H
variable {A:Arith} [Shifts A] (T:Tape A) [T.Good]
variable {B:FreqBox} {w v:ℝ} {r q:Nat.Primes}
omit [Shifts A] [T.Good] in
private lemma spec_radix_span [T.Base] (ne:r≠q) (hw:0≤w) (h:w≤v) (d:Depth A):
  d.spec (T.cut v (w•Pole.atBase (.finite r))) ⊔
  d.spec (T.cut v ((v-w)•Pole.atBase (.finite q)))=⊤:=by
 have a:=Pole.radix_drop r (sub_le_self v hw)
 rw [sub_sub_cancel] at a
 have b:=Pole.radix_drop q h
 rw [Depth.sup_spec_eq_top_iff, ← (T.clear_cut_pin _ a.nonneg a.isPin).sat_sup
  (T.clear_cut_pin _ b.nonneg b.isPin),T.sup_cut_disjoint a.nonneg b.nonneg,sat_top,top_sup_eq]
 · exact Pole.disjoint_smul_atBase hw (sub_nonneg.mpr h) (mt Place.finite.inj ne)
 · rw [a.width_eq,b.width_eq]
   linarith
variable (t:Tint)
private lemma defect_strict (ne:r≠q) (ha:B.h*logPeriod r<w)
  (h:w≤v) (D:ℝ):
  (A.shiftP r D).defect (T.radial q w v (B.pole t))=0:=by
 have act:B.Active r w:=ha.le
 have hw:=(B.width_pole_le_μ t).trans act.μ_lt.le
 refine Depth.defect_zero_shift _ (T.radial_mass h (B.pole_nonneg t) hw) _
  (show 0<B.digitDur r w from mul_pos (Real.exp_pos _) (sub_pos.mpr ha)) ?_ D
 rw [T.defect_radial_eq q _ h (B.pole_nonneg t) hw]
 refine (colen_eq_iff le_top).mpr ?_ |>.trans colen_top
 exact top_unique ((T.spec_radix_span ne act.pos.le h _).symm.trans_le
  (sup_le_sup (T.spec_digit_whole r B t h le_rfl) le_rfl))
lemma defect_radial_away (ne:r≠q) (act:B.Active r w)
  (h:w≤v) (D:ℝ):
  (A.shiftP r D).defect (T.radial q w v (B.pole t))=0:=by
 rcases h.eq_or_lt with rfl | lt
 · rw [T.radial_self,Depth.defect_id_zero]
 have hw:=(B.width_pole_le_μ t).trans act.μ_lt.le
 let d:=A.shiftP r D
 have lim:Tendsto (fun u => (u-w)*d.cost) (𝓝[>] w) (𝓝 0):=by
  have hi:Tendsto id (𝓝[>] w) (𝓝 w):=nhdsWithin_le_nhds
  simpa using (hi.sub_const w).mul_const d.cost
 refine le_antisymm (ge_of_tendsto lim ?_) (Depth.defect_nonneg ..)
 filter_upwards [Ioc_mem_nhdsGT lt] with u ⟨hu,hv⟩
 rw [← T.radial_comp q hu.le hv (B.pole_nonneg t)]
 refine (d.defect_comp_bound ..).trans ?_
 rw [T.defect_strict t ne (lt_of_le_of_lt act hu) hv,add_zero,
  T.defect_radial_eq q _ hu.le (B.pole_nonneg t) hw]
 refine (colen_anti le_sup_right).trans ?_
 have hd:=Pole.radix_drop q hu.le
 rw [T.colen_spec_cut _ hd.nonneg,hd.width_eq]
 rw [hd.width_eq]
 exact sub_le_self _ act.pos.le
omit [Shifts A] [T.Good] in
private lemma radial_comm [T.Base] (r q) {u w'} (h:w≤v) (k:v≤u) (e:v-w=u-w')
  {P:Pole} (hp:0≤P):
  T.radial r w v P ≫ T.radial q v u P=T.radial q w w' P ≫ T.radial r w' u P:=by
 rw [← cancel_epi (faceπ _),T.faceπ_radial_assoc r h hp,T.faceπ_radial q k hp,
  T.faceπ_radial_assoc q (show w≤w' by linarith) hp,
  T.faceπ_radial r (show w'≤u by linarith) hp, ← Category.assoc,
  T.radix_comm r q h k e,Category.assoc]
private lemma shift_anti (act:B.Active r w) (D:ℝ) {u w'} (h:w≤v) (k:v≤u)
  (e:v-w=u-w'):
  (A.shiftP r D).defect (T.radial r w' u (B.pole t)) ≤
  (A.shiftP r D).defect (T.radial r w v (B.pole t)):=by
 obtain ⟨q,ne⟩:=exists_ne r
 have hw:=(B.width_pole_le_μ t).trans act.μ_lt.le
 have hk:w≤w':=by linarith
 refine le_trans (Depth.defect_slide _ (T.radial_comm r q h k e (B.pole_nonneg t)).symm
  (T.radial_mass hk (B.pole_nonneg t) hw)
  (T.radial_mass (by linarith) (B.pole_nonneg t) (hw.trans hk))) ?_
 rw [T.defect_radial_away t ne.symm (act.mono h) k,add_zero]
private lemma defect_amp (act:B.Active r w) (D:ℝ) (h:w≤v) (n:ℕ):
  (A.shiftP r D).defect (T.radial r w (w+n*(v-w)) (B.pole t)) ≤
  n*(A.shiftP r D).defect (T.radial r w v (B.pole t)):=by
 induction n with
 | zero => rw [Nat.cast_zero,zero_mul,zero_mul,add_zero,T.radial_self,Depth.defect_id_zero]
 | succ n ih =>
   have hx:w≤w+n*(v-w):=
    le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr h))
   rw [Nat.cast_succ, ← T.radial_comp r hx (by linarith) (B.pole_nonneg t)]
   conv_rhs => rw [add_mul,one_mul]
   exact (Depth.defect_comp_bound ..).trans
    (add_le_add ih (T.shift_anti t act D h (by linarith) (by ring)))
lemma defect_radial_covers (act:B.Active r w) (h:w≤v) (ε:ℝ) (he:0<ε):
  ∃ D,(v-w)*(B.ν/t.deg)≤(A.shiftP r D).defect (T.radial r w v (B.pole t))+ε:=by
 obtain ⟨n,hn⟩:=exists_nat_gt (max 0 (B.h*logPeriod r*(B.ν/t.deg)/ε))
 obtain ⟨hn0,hn'⟩:=max_lt_iff.mp hn
 have hx:w≤w+n*(v-w):=
  le_add_of_nonneg_right (mul_nonneg hn0.le (sub_nonneg.mpr h))
 have hc:=(T.defect_radial_ge r t act.μ_lt.le hx).trans (T.defect_amp t act _ h n)
 unfold FreqBox.bound at hc
 use Real.exp B.y*(w+n*(v-w)-w-B.h*logPeriod r)
 refine le_of_mul_le_mul_left ?_ hn0
 linarith only [hc,(div_lt_iff₀ he).mp hn']
private lemma deg_radial_growth (act:B.Active r w) (h:w≤v):
  (v-w)*(B.ν/t.deg) ≤
   deg (face (T.cut v (B.pole t)))-deg (face (T.cut w (B.pole t))):=by
 refine le_of_forall_pos_le_add fun ε he => ?_
 obtain ⟨D,hD⟩:=T.defect_radial_covers t act h ε he
 have:=T.iso_generic_radial r h (B.pole_nonneg t) (B.isAnchor_pole t)
  ((B.width_pole_le_μ t).trans act.μ_lt.le)
 exact hD.trans (add_le_add (Depth.defect_le ..) le_rfl)
lemma asymptote_box (B:FreqBox):
  ∃ ξ:ℝ,Tendsto (fun w => -cutDeg (T.cut w (B.pole t))-w*(B.ν/t.deg))
   atTop (𝓝 ξ):=by
 let r:Nat.Primes:=Classical.ofNonempty
 let a:=B.h*logPeriod r
 let f (w):=deg (face (T.cut (max w a) (B.pole t)))-max w a*(B.ν/t.deg)
 have act (w):B.Active r (max w a):=le_max_right ..
 have hm:Monotone f:=by
  intro w v h
  unfold f
  linarith only [T.deg_radial_growth t (act w) (max_le_max h le_rfl)]
 have hb:BddAbove (Set.range f):=by
  refine ⟨B.bound t T.rates 0,Set.forall_mem_range.mpr fun w => ?_⟩
  refine sub_le_iff_le_add.mpr ((T.deg_face_le t (act w).μ_lt.le).trans ?_)
  unfold FreqBox.bound; exact le_of_eq (by ring)
 refine ⟨_,(tendsto_atTop_ciSup hm hb).congr' ?_⟩
 filter_upwards [eventually_ge_atTop a] with w hw
 unfold f
 rw [max_eq_left hw,deg_face]
end BSD.P2.Tape
end CurveBSD
end
noncomputable section
section
open Filter
namespace CurveBSD
open Real Filter Topology
namespace BSD.P2
open H SharedCat Film
variable {F:Level}
namespace Level
def jump (F:Level) (v:FPlace F) (i:ℤ):F.Time:=
 ⟨i*logPeriod v.p,(v.frobOver ℚ:F.G)^i⟩
@[simp] lemma jump_t (F:Level) (v:FPlace F) (i):(F.jump v i).t=i*logPeriod v.p:=rfl
@[simp] lemma jump_g (F:Level) (v:FPlace F) (i):
  (F.jump v i).g=(v.frobOver ℚ:F.G)^i:=rfl
@[simp] lemma jump_zero (F:Level) (v:FPlace F):F.jump v 0=1:=by
 apply TimeType.ext <;> simp
@[simp] lemma jump_neg (F:Level) (v:FPlace F) (i):F.jump v (-i)=(F.jump v i)⁻¹:=by
 apply TimeType.ext <;> simp
end Level
namespace Film.Stripe
variable (I:Stripe F)
def pole (a:ℝ):Pole:=a•I.cell.pole
lemma pole_nonneg {a} (ha:0≤a):0≤I.pole a:=
 smul_nonneg ha (TimeCell.pole_nonneg _)
lemma anchor (a):(I.pole a).IsAnchor:=
 fun x => by rw [pole,Pole.smul_apply,I.cell.isAnchor x,mul_zero]
lemma pole_width (a):(I.pole a).width=a*I.κ:=by
 rw [pole,Pole.width_smul,TimeCell.width_pole]; rfl
open scoped Classical in
lemma pole_inr (a z):I.pole a (.inr z)=I.packet a z:=by
 rw [pole,Pole.smul_apply,TimeCell.pole_inr,packet,Profile.smul_apply,TimeCell.profile_apply]
 rfl
lemma width_le_period {a} (ha:0≤a) (p:Nat.Primes):
  (I.pole a).width≤a*logPeriod p:=by
 rw [pole_width]
 have:(1:ℝ)≤F.degree:=by exact_mod_cast F.degree_pos
 exact mul_le_mul_of_nonneg_left
  ((div_le_self I.len_pos.le this).trans (I.len_le.trans (lt_logPeriod p).le)) ha
end Film.Stripe
namespace Tape
variable {A:Arith} (T:Tape A) {w a b:ℝ}
def K (w:ℝ) (I:Stripe F) (a:ℝ):Cut (T.obj w):=T.cut w (I.pole a)
variable (I:Stripe F)
section
variable [T.Base]
lemma K_rat (w) (ha:0≤a):Rational (T.K w I a):=
 T.rational_cut w (I.pole_nonneg ha)
lemma kernel_packet (w) (ha:0≤a):
  T.kernel w (I.packet a)=T.K w I a:=
 T.kernel_eq_cut w (I.packet_nonneg ha) (I.pole_nonneg ha) (I.anchor _)
  (.of_forall fun _ => (I.pole_inr ..).symm)
@[simp] lemma K_zero (w):T.K w I 0=⊤:=by
 rw [← T.kernel_packet _ _ le_rfl,Stripe.packet_zero,kernel_zero]
lemma K_anti (w) {I J:Stripe F} (h:I≤J) (ha:0≤a) (hab:a≤b):
  T.K w J b≤T.K w I a:=by
 rw [← T.kernel_packet _ _ ha, ← T.kernel_packet _ _ (ha.trans hab)]
 exact T.kernel_antitone w (I.packet_nonneg ha) (Stripe.packet_mono h hab (ha.trans hab))
lemma kernel_sup' (w) {ι:Type*} {s:Finset ι} (hs:s.Nonempty)
  {p:ι → Profile} (hp : ∀ i∈s,0≤p i):
  T.kernel w (s.sup' hs p)=s.inf (fun i => T.kernel w (p i)):=by
 classical
 induction hs using Finset.Nonempty.cons_induction with
 | singleton => simp
 | @cons i t hi ht ih =>
   rw [Finset.sup'_cons ht,Finset.inf_cons]
   obtain ⟨j,hj⟩:=ht
   simp only [Finset.forall_mem_cons] at hp
   rw [T.kernel_sup w hp.1 ((hp.2 j hj).trans (Finset.le_sup' p hj)),ih hp.2]
variable {m:Mesh} (s:Step F m)
lemma kernel_step_map (w)
  {t:Finset (Index F)} (hs:s.supp⊆t)
  (g:Profile → Profile) (I:Index F → Stripe F)
  (g0:g 0=0) (gs : ∀ x y,g (x⊔y)=g x⊔g y)
  (gp : ∀ i a,g ((m.stripe i).packet a)=(I i).packet a):
  T.kernel w (g s.prof)=t.inf (fun i => T.K w (I i) (s.h i)):=by
 rcases t.eq_empty_or_nonempty with rfl|ht
 · rw [s.prof_eq_zero (by simpa using hs),g0,kernel_zero,Finset.inf_empty]
 have e:g s.prof=t.sup' ht (fun i => (I i).packet (s.h i)):=by
  rw [s.prof_eq_sup ht hs]
  clear hs
  induction ht using Finset.Nonempty.cons_induction with
  | singleton => simp [gp]
  | @cons i t hi ht ih =>
    rw [Finset.sup'_cons ht,Finset.sup'_cons ht,gs,gp,ih]
 rw [e,T.kernel_sup' w ht (fun i _ => (I i).packet_nonneg (s.nn i))]
 exact Finset.inf_congr rfl fun i _ => T.kernel_packet _ _ (s.nn i)
lemma kernel_step_right (w z) {t} (hs:s.supp⊆t):
  T.kernel w (s.prof.right z) =
   t.inf (fun i => T.K w ((m.stripe i).shift (F.resTime z)) (s.h i)):=
 T.kernel_step_map s w hs (fun p => p.right z) _ (Profile.right_zero z) (fun _ _ => Profile.right_sup ..)
  (fun _ _ => Stripe.right_packet ..)
end
section
variable [T.Base]
lemma K_spec_colen (d:Depth A) (ha:0≤a) (hw:a*I.κ≤w):
  colen (d.spec (T.K w I a))=a*I.κ*d.cost:=by
 rw [K,T.colen_spec_cut d (I.pole_nonneg ha) (by rwa [I.pole_width]),I.pole_width]
lemma K_spec_colen_of_active (d:Depth A) {p} (ha:0≤a)
  (hw:a*logPeriod p≤w):
  colen (d.spec (T.K w I a))=a*I.κ*d.cost:=
 T.K_spec_colen _ _ ha (((I.pole_width a).symm.trans_le (I.width_le_period ha p)).trans hw)
end
section
variable [Shifts A] [T.Good]
lemma K_cost (ha:0≤a) (hw:a*I.len≤w):
  -cutDeg (T.K w I a)≤a*I.ικ*(w+T.rates (some F)*a*I.len⁻¹):=by
 rcases ha.eq_or_lt with ha|ha
 · subst a; simp [deg_eq_zero]
 · refine (T.cost_bound (I.box ha) (.single F I.g) hw).trans_eq ?_
   simp [FreqBox.bound,FreqBox.ν,Stripe.ικ,Tint.deg,Tint.level,mul_div_assoc]
lemma K_spec_half {p} (ha:0≤a) (hw:a*logPeriod p≤w)
  {d:Depth A} {D} (hd:d≤A.shiftP p D):
  d.spec (T.K w I a) =
   d.spec (T.K w I.halfL a)⊓d.spec (T.K w I.halfR a):=by
 rcases ha.eq_or_lt with ha|ha
 · subst a; simp
 · exact T.spec_half (B:=I.box ha) hw hd (.single F I.g)
lemma K_spec_half_span {p} (ha:0≤a) (hw:a*logPeriod p≤w)
  {d:Depth A} {D} (hd:d≤A.shiftP p D):
  d.spec (T.K w I.halfL a)⊔d.spec (T.K w I.halfR a)=⊤:=by
 rcases ha.eq_or_lt with ha|ha
 · subst a; simp
 · exact T.spec_half_span (B:=I.box ha) hw hd (.single F I.g)
lemma K_digit (p:Nat.Primes) (ha:0≤a) {s} (hs:s≤w) {d:Depth A}
  (hd:d≤A.shiftP p (exp I.x*(s-a*logPeriod p))):
  d.spec (T.cut w (s•Pole.atBase (.finite p)))≤d.spec (T.K w I a):=by
 rcases ha.eq_or_lt with ha|ha
 · subst a; simp
 · exact T.spec_digit_whole p (I.box ha) (.single F I.g) hs hd
lemma K_cross {v:FPlace F} (hu:F.Unram v.p) (i:ℤ)
  (ha:0≤a) (hab:a≤b) (hw:b*logPeriod v.p≤w) {d:Depth A}
  (hd:d≤A.shiftAt F (.finite v)
   (min (exp I.x) (exp (I.shift (F.jump v i)).x)*logPeriod v.p*(b-a))):
  d.spec (T.K w (I.shift (F.jump v i)) b)≤d.spec (T.K w I a):=by
 rcases ha.eq_or_lt with ha|ha
 · subst a; simp
 · exact T.spec_cross (B:=I.box ha)
    (C:=(I.shift (F.jump v i)).box (ha.trans_le hab))
    (.single F v I.g) i hu rfl hw hd
end
end Tape
namespace Film.Stripe
variable (I:Stripe F)
def trim (e:ℝ):Stripe F:=
 if h:0≤e∧2*e<I.len then
  { x:=I.x+e
    y:=I.y-e
    g:=I.g
    xy:=by linarith only [show 2*e<I.y-I.x from h.2]
    len_le:=by linarith only [I.len_le,h.1] }
 else I
variable {e:ℝ}
@[simp] lemma trim_g:(I.trim e).g=I.g:=by
 unfold trim; split <;> rfl
end Film.Stripe
namespace Tape
variable {A:Arith} (T:Tape A) [T.Base]
section
variable {m:Mesh} (s:Step F m)
end
end Tape
end BSD.P2
end CurveBSD
end
section
open Filter
namespace CurveBSD.BSD.P2
open Filter Topology Set Film SharedCat H
open Real
namespace Tape.K10.Far
def low (n:ℝ):TimeAxis:=⟨-n,1⟩
@[simp] lemma low_t (n):(low n).t = -n:=rfl
@[simp] lemma low_g (n):(low n).g=1:=rfl
lemma tendsto_low:Tendsto (fun n => (low n).R) atTop (𝓝 0):=
 tendsto_exp_neg_atTop_nhds_zero
def tick (p:Nat.Primes):ℝ:=logPeriod p/p
lemma tick_pos (p:Nat.Primes):0<tick p:=
 div_pos (logPeriod_pos p) (by exact_mod_cast p.prop.pos)
end Tape.K10.Far
open Tape.K10.Far
variable {F:Level}
def Level.θ (F:Level) (n:ℝ) (v:FPlace F):F.Time:=
 F.resTime (low n)*F.jump v 1
lemma Level.θ_t (F:Level) (n) (v):
  (F.θ n v).t=logPeriod v.p-n:=by
 simp [Level.θ,sub_eq_add_neg,add_comm]
lemma Level.θ_g (F:Level) (n) (v):
  (F.θ n v).g=v.frobOver ℚ:=by
 simp [Level.θ]
namespace Level
variable (F:Level) (A:Arith) [Shifts A]
def slice (v:FPlace F) (b:ℝ):Depth A:=
 A.shiftAt F (.finite v) (tick v.p*b)
lemma slice_mono (v:FPlace F):Monotone (F.slice A v):=
 fun {_ _} h => Shift.monotone _ (mul_le_mul_of_nonneg_left h (tick_pos _).le)
lemma slice_add (v:FPlace F) {b c} (hb:0≤b) (hc:0≤c):
  F.slice A v (b+c)=F.slice A v b+F.slice A v c:=by
 unfold slice
 rw [mul_add,Shift.map_add _ (mul_nonneg (tick_pos _).le hb) (mul_nonneg (tick_pos _).le hc)]
@[simp] lemma slice_zero (v:FPlace F):F.slice A v 0=0:=by simp [slice]
lemma slice_cost (v:FPlace F) {b} (hb:0≤b):
  (F.slice A v b).cost=b*(F.mass (.finite v)*tick v.p):=by
 unfold slice
 rw [Shift.cost_apply _ (mul_nonneg (tick_pos _).le hb),A.weight_shiftAt]
 ring
lemma slice_coprm {v v':FPlace F} (h:v≠v') (b c):
  (F.slice A v b).Coprm (F.slice A v' c):=
 A.shiftAt_finite_coprm F h _ _
end Level
namespace Tape.K10.Far
lemma levels:
  ∃ L:Nat.Primes → Level,Tendsto L cofinite atTop ∧ ∀ᶠ p in cofinite,(L p).Unram p:=by
 classical
 obtain ⟨F,hF⟩:=exists_seq_tendsto (atTop:Filter Level)
 let r (p:Nat.Primes):=Nat.findGreatest (fun i => (F i).Unram p) p
 refine ⟨F∘r,hF.comp ?_, ?_⟩
 · have t:Tendsto (fun p:Nat.Primes => (p:ℕ)) cofinite atTop:=
    Nat.cofinite_eq_atTop ▸ Nat.Primes.coe_nat_injective.tendsto_cofinite
   apply tendsto_atTop.2
   intro i
   filter_upwards [(F i).eventually_unram,t.eventually (eventually_ge_atTop i)] with p hu h
   exact Nat.le_findGreatest h hu
 · filter_upwards [(F 0).eventually_unram] with p hu
   exact Nat.findGreatest_spec (P:=fun i => (F i).Unram p) (Nat.zero_le _) hu
def level:Nat.Primes → Level:=levels.choose
lemma tendsto_level:Tendsto level cofinite atTop:=levels.choose_spec.1
structure Chair where
 p:Nat.Primes
 v:FPlace (level p)
 over:v.p=p
namespace Chair
variable (s:Chair)
def σ:ℝ:=(level s.p).mass (.finite s.v)*tick s.v.p
lemma σ_pos:0<s.σ:=mul_pos ((level _).mass_pos _) (tick_pos _)
def θ (n:ℝ):TimeAxis:=
 ⟨logPeriod s.p-n,((level _).surjective_res (s.v.frobOver ℚ)).choose⟩
lemma θ_t (n):(s.θ n).t=logPeriod s.p-n:=rfl
lemma θ_g (n):(level s.p).res (s.θ n).g=s.v.frobOver ℚ:=
 ((level _).surjective_res _).choose_spec
variable (A:Arith) [Shifts A]
def slice (b:ℝ):=(level _).slice A s.v b
lemma slice_cost {b} (hb:0≤b):(s.slice A b).cost=b*s.σ:=
 (level _).slice_cost A s.v hb
lemma slice_mono:Monotone (s.slice A):=(level _).slice_mono A s.v
lemma slice_add {b c} (hb:0≤b) (hc:0≤c):
  s.slice A (b+c)=s.slice A b+s.slice A c:=(level _).slice_add A s.v hb hc
@[simp] lemma slice_zero:s.slice A 0=0:=(level _).slice_zero A s.v
lemma coprm_shiftP (p:Nat.Primes) (h:s.p≠p) (b c):
  (s.slice A b).Coprm (A.shiftP p c):=
 A.shiftAt_coprm_shiftP (level _) (s.over.trans_ne h) _ _
lemma slice_coprm {s t:Chair} (h:s≠t) (b c):
  (s.slice A b).Coprm (t.slice A c):=by
 by_cases e:s.p=t.p
 · rcases s with ⟨p,v,hv⟩
   rcases t with ⟨_,w,hw⟩
   cases e
   exact (level p).slice_coprm A (fun h' => h (by cases h'; rfl)) b c
 · exact (s.coprm_shiftP A t.v.p (by rw [t.over]; exact e) b _).of_le_right (A.shiftAt_le_shiftP _ t.v _)
end Chair
lemma Chair.tendsto_p:Tendsto Chair.p cofinite cofinite:=by
 rw [Tendsto,le_cofinite_iff_eventually_ne]
 intro p
 rw [eventually_map,eventually_cofinite]
 let S:={v:FPlace (level p) | v.p=p}
 have hf:S.Finite:=by
  simpa using eventually_cofinite.mp ((FPlace.tendsto_p (K:=(level p))).eventually
   (le_cofinite_iff_eventually_ne.mp le_rfl p))
 let g:S → Chair:=fun v => ⟨p,v,v.2⟩
 have:=hf.to_subtype
 refine (finite_range g).subset ?_
 rintro ⟨q,v,hv⟩ h
 have:q=p:=not_ne_iff.mp h
 subst q
 exact ⟨⟨v,hv⟩,rfl⟩
lemma Chair.tendsto_t (n:ℝ):
  Tendsto (fun s:Chair => (s.θ n).t) cofinite atTop:=by
 apply tendsto_atTop_add_const_right
 exact tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp
  ((Nat.cofinite_eq_atTop ▸ Nat.Primes.coe_nat_injective.tendsto_cofinite).comp tendsto_p))
structure Germ where
 ultra:Ultrafilter (ℝ×Chair)
 high:Tendsto Prod.fst ultra.toFilter atTop
 θ:TimeAxis
 tendsto:Tendsto (fun i => i.2.θ i.1) ultra.toFilter (𝓝 θ)
 avoid (B:ℝ → Finset Chair):
  Tendsto (fun n => ∑ s∈B n,s.σ) (ultra.map Prod.fst).toFilter (𝓝 0) →
  ∀ᶠ i in ultra.toFilter,i.2∉B i.1
abbrev Germ.ω (G:Germ):=G.ultra.map Prod.fst
lemma Germ.ω_top (G:Germ):G.ω.toFilter≤atTop:=G.high
end Tape.K10.Far
namespace TimeCell
variable (C:TimeCell)
lemma finite_sectors (n):{s:Chair | s.θ n∈C.set}.Finite:=by
 refine (eventually_cofinite.mp ((Chair.tendsto_t n).eventually
  (eventually_ge_atTop C.b))).subset ?_
 exact fun s h => not_le.mpr (((C.mem_set _).mp h).1.2)
def sectors (n):=(C.finite_sectors n).toFinset
lemma mem_sectors (n) (s:Chair):
  s∈C.sectors n ↔ s.θ n∈C.set:=
 Set.Finite.mem_toFinset _
lemma sectors_avoid (p:Nat.Primes):
  ∀ᶠ n in atTop, ∀ s∈C.sectors n,s.p≠p:=by
 filter_upwards [eventually_gt_atTop (logPeriod p-C.a)] with n hn s hs e
 have hx:=((C.mem_set _).mp ((C.mem_sectors _ _).mp hs)).1.1
 rw [Chair.θ_t,e] at hx
 linarith
lemma sectors_eventually {P:Chair → Prop} (h : ∀ᶠ s in cofinite,P s):
  ∀ᶠ n in atTop, ∀ s∈C.sectors n,P s:=by
 have e : ∀ᶠ n in atTop, ∀ s∈{s | ¬P s}, ∀ t∈C.sectors n,t.p≠s.p:=
  (eventually_cofinite.mp h).eventually_all.mpr fun s _ => C.sectors_avoid s.p
 filter_upwards [e] with n hn s hs
 by_contra h'
 exact hn s h' s hs rfl
lemma sectors_sum_vanish {f:Chair → ℝ} (hf:Summable f):
  Tendsto (fun n => ∑ v∈C.sectors n,f v) atTop (𝓝 0):=by
 intro S hS
 obtain ⟨s,hs⟩:=summable_iff_vanishing.mp hf S hS
 rw [mem_map]
 have hc : ∀ᶠ n in atTop, ∀ v∈s, ∀ u∈C.sectors n,u.p≠v.p:=
  s.eventually_all.mpr fun v _ => C.sectors_avoid v.p
 filter_upwards [hc] with n hn
 exact hs _ (Finset.disjoint_right.mpr fun v hv hv' => hn v hv v hv' rfl)
variable (A:Arith) [Shifts A]
def depth (b:ℝ) (n:ℝ):Depth A := ∑ s∈C.sectors n,s.slice A b
lemma slice_pairwise (b n):
  (C.sectors n:Set Chair).Pairwise fun s s' => (s.slice A b).Coprm (s'.slice A b):=
 fun _ _ _ _ h => Chair.slice_coprm A h _ _
end TimeCell
namespace Film.Stripe
variable (W:Stripe F)
abbrev sectors:=W.cell.sectors
lemma mem_sectors (n) (s:Chair):
  s∈W.sectors n ↔ s.θ n∈W.set:=W.cell.mem_sectors ..
lemma sectors_avoid (p:Nat.Primes):
  ∀ᶠ n in atTop, ∀ s∈W.sectors n,s.p≠p:=
 W.cell.sectors_avoid p
section
variable (A:Arith) [Shifts A]
abbrev depth:=W.cell.depth A
lemma depth_coprm {K:Level} {W:Stripe F} {U:Stripe K}
  (h:Disjoint W.set U.set) (b c n):
  (W.depth A b n).Coprm (U.depth A c n):=by
 refine Depth.coprm_sum_right fun s hs =>
  Depth.Coprm.symm (Depth.coprm_sum_right fun t ht =>
   Chair.slice_coprm A ?_ _ _)
 rintro rfl
 exact Set.disjoint_left.mp h ((W.mem_sectors _ _).mp ht) ((U.mem_sectors _ _).mp hs)
lemma depth_coprm_p (p:Nat.Primes) {n} (h : ∀ s∈W.sectors n,s.p≠p) (b c):
  (W.depth A b n).Coprm (A.shiftP p c):=
 Depth.Coprm.symm (Depth.coprm_sum_right fun s hs =>
  (s.coprm_shiftP A p (h s hs) _ _).symm)
lemma eventually_depth_coprm {K:Level} (U:Stripe K) (m):
  ∀ᶠ n in atTop, ∀ b c,(W.depth A b n).Coprm (U.depth A c m):=by
 have e : ∀ᶠ n in atTop, ∀ t∈U.sectors m, ∀ s∈W.sectors n,s.p≠t.p:=
  (U.sectors m).eventually_all.mpr fun t _ => W.sectors_avoid t.p
 filter_upwards [e] with n h b c
 refine Depth.coprm_sum_right fun t ht =>
  Depth.Coprm.symm (Depth.coprm_sum_right fun s hs =>
   Chair.slice_coprm A ?_ _ _)
 rintro rfl
 exact h _ ht _ hs rfl
lemma depth_mono {b c} (h:b≤c) (n):
  W.depth A b n≤W.depth A c n:=
 Finset.sum_le_sum fun s _ => s.slice_mono A h
lemma depth_add {b c} (hb:0≤b) (hc:0≤c) (n):
  W.depth A (b+c) n=W.depth A b n+W.depth A c n:=by
 simp [depth,TimeCell.depth,Chair.slice_add _ _ hb hc,Finset.sum_add_distrib]
end
lemma disjoint_atSet {W U:Stripe F}:
  Disjoint W.atSet U.atSet ↔ Disjoint W.set U.set:=by
 rw [Set.disjoint_left,Set.disjoint_left,F.surjective_resTime.forall]
 simp
variable (J I:Stripe F)
def Sends:Prop:=
 ∀ θ∈W.atSet,I.shift θ⁻¹≤J
def Receives:Prop:=
 ∀ θ∈W.atSet,J.shift θ≤I
def window:Stripe F:=
 if h:I.len<J.len then
  { x:=I.y-J.y
    y:=I.x-J.x
    g:=J.g⁻¹*I.g
    xy:=by unfold len at h; linarith only [h]
    len_le:=by linarith only [I.xy,J.len_le] }
 else if h:J.len<I.len then
  { x:=I.x-J.x
    y:=I.y-J.y
    g:=J.g⁻¹*I.g
    xy:=by unfold len at h; linarith only [h]
    len_le:=by linarith only [J.xy,I.len_le] }
 else I
variable {J I}
lemma window_sends (h:I.len<J.len):(J.window I).Sends J I:=by
 intro θ hθ
 rw [window,dite_eq_left h] at hθ
 change ((I.y-J.y≤θ.t∧θ.t<I.x-J.x)∧θ.g=J.g⁻¹*I.g) at hθ
 simp [le_iff,hθ.2]
 constructor <;> linarith only [hθ.1]
lemma window_sends_κ (h:I.len<J.len):(J.window I).κ=J.κ-I.κ:=by
 rw [window,dite_eq_left h]
 simp only [κ,len]
 ring
variable {W} {U J' I':Stripe F}
lemma Sends.disjoint (h:W.Sends J I) (h':U.Sends J' I) (hd:Disjoint J.set J'.set):
  Disjoint W.set U.set:=by
 rw [← disjoint_atSet,Set.disjoint_left]
 intro θ hW hU
 obtain ⟨x,hx⟩:=(I.shift θ⁻¹).nonempty_set
 exact Set.disjoint_left.mp hd (h _ hW hx) (h' _ hU hx)
end Film.Stripe
namespace Tape.K10.Far
open Level
def lower {L:Level} (h:F≤L) (v:FPlace L):FPlace F:=
 letI:Algebra F L:=(Level.incl h).toAlgebra
 v.below F
lemma lower_p {L:Level} (h:F≤L) (v:FPlace L):
  (lower h v).p=v.p:=
 letI:Algebra F L:=(Level.incl h).toAlgebra
 v.p_below F
lemma lower_frob {L:Level} (h:F≤L) (v:FPlace L) (hu:F.Unram v.p):
  restr h (v.frobOver ℚ)=(lower h v).frobOver ℚ:=by
 let:Algebra F L:=(Level.incl h).toAlgebra
 have hb:(lower h v).inertiaOver ℚ=⊥:=by
  rw [← Subgroup.card_eq_one,FPlace.card_inertiaOver, ← unram_iff_ramificationIdx,lower_p]
  exact hu
 rw [← mul_inv_eq_one, ← Subgroup.mem_bot, ← hb]
 exact v.restrictNormal_frobOver ℚ F
lemma Chair.lower_θ (s:Chair) (h:F≤level s.p) (hu:F.Unram s.p) (n):
  F.resTime (s.θ n)=F.θ n (lower h s.v):=by
 apply TimeType.ext
 · simp [θ_t,Level.θ_t,lower_p,s.over]
 · rw [Level.θ_g, ← lower_frob _ _ (by rw [s.over]; exact hu),
    ← Chair.θ_g s n,restr_res]
   rfl
lemma Chair.eventually_lower (F:Level) (A:Arith) [Shifts A]:
  ∀ᶠ s:Chair in cofinite, ∃ v:FPlace F,v.p=s.p∧F.Unram v.p ∧
   (∀ n,F.resTime (s.θ n)=F.θ n v) ∧ ∀ b,s.slice A b≤F.slice A v b:=by
 filter_upwards [(tendsto_level.comp tendsto_p).eventually (eventually_ge_atTop F),
  tendsto_p.eventually F.eventually_unram] with s h hu
 change F≤level s.p at h
 refine ⟨lower h s.v,(lower_p ..).trans s.over, ?_,s.lower_θ h hu,fun b => ?_⟩
 · rwa [lower_p,s.over]
 · unfold slice Level.slice
   rw [lower_p]
   exact A.shiftAt_le h _ _
end Tape.K10.Far
end CurveBSD.BSD.P2
end
section
open CategoryTheory
open Filter
open CategoryTheory
namespace CurveBSD
open CategoryTheory CategoryTheory Limits Filter MeasureTheory
open scoped Topology Classical
namespace BSD.P2
namespace FreqBox
variable (B:FreqBox) (t:Tint)
private def full (F:Level):Profile := ∑ g,B.pulse F g
def chorus:Profile:=match t with
 | .all => B.full Classical.ofNonempty
 | .single F g => B.pulse F g
@[simp] lemma chorus_single (F:Level) (g:F.G):B.chorus (.single F g)=B.pulse F g:=by
 exact rfl
lemma chorus_apply (z):
  B.chorus t z=if z.t∈Set.Ioo B.x B.y∧z.g∈t.colors then B.h else 0:=by
 cases t with
 | all =>
   have ha (F):B.full F z=if z.t∈Set.Ioo B.x B.y then B.h else 0:=by
    simp [full,Profile.sum_apply,pulse_apply,ite_and]
   simp [chorus,ha,Tint.colors]
 | single F g => simp [pulse_apply,Tint.colors]
lemma chorus_nonneg:0≤B.chorus t:=by
 intro z
 rw [chorus_apply]
 split
 · exact B.pos.le
 · exact le_rfl
private lemma ae_t_ne (a) : ∀ᵐ z:TimeAxis ∂volume,z.t≠a:=by
 have h:MeasurePreserving (TimeType.t:TimeAxis → ℝ):=
  measurePreserving_fst.comp TimeType.measurePreserving_homeo
 exact h.quasiMeasurePreserving.ae (volume.ae_ne a)
lemma chorus_ae:
  B.chorus t =ᵐ[volume] (fun z => B.pole t (.inr z)):=by
 filter_upwards [ae_t_ne B.x] with z hz
 rw [chorus_apply,pole_inr]
 exact if_congr (by simp [band,hz.symm.le_iff_lt]) rfl rfl
private lemma full_mass (F:Level):(B.full F).mu=B.μ∧(B.full F).nu=B.ν:=by
 have hF:(F.degree:ℝ)≠0:=Nat.cast_ne_zero.mpr F.degree_pos.ne'
 simp [full,mu_pulse,nu_pulse, ← Nat.card_eq_fintype_card,F.card_G,
  mul_div_cancel₀ _ hF]
lemma mu_chorus:(B.chorus t).mu=B.μ/t.deg:=by
 cases t with
 | all => simp [chorus,(B.full_mass _).1,Tint.deg]
 | single F g => exact B.mu_pulse F g
lemma nu_chorus:(B.chorus t).nu=B.ν/t.deg:=by
 cases t with
 | all => simp [chorus,(B.full_mass _).2,Tint.deg]
 | single F g => exact B.nu_pulse F g
lemma mu_chorus_le:(B.chorus t).mu≤B.μ:=by
 rw [mu_chorus, ← width_pole]
 exact B.width_pole_le_μ _
private lemma chorus_small:
  ∃ x, ∀ᵐ z ∂volume,B.chorus t z≠0 → z.t∈Set.Icc x (x+0.54):=by
 refine ⟨B.x,Eventually.of_forall fun z hz => ?_⟩
 rw [chorus_apply] at hz
 split at hz
 · next h => exact ⟨h.1.1.le,h.1.2.le.trans (by linarith [B.len_le])⟩
 · contradiction
private lemma chorus_covers (p:Profile) {x:ℝ}
  (h : ∀ᵐ z ∂volume,p z≠0 → z.t∈Set.Icc x (x+0.54)):
  ∃ B:FreqBox,p ≤ᵐ[volume] B.chorus .all:=by
 obtain ⟨c,hc⟩:=p.bounded
 let B:FreqBox:=⟨x,x+0.54, |c|+1,by linarith,by linarith,by positivity⟩
 refine ⟨B, ?_⟩
 filter_upwards [h,ae_t_ne x,ae_t_ne (x+0.54)] with z hz l r
 by_cases e:p z=0
 · exact e.trans_le (B.chorus_nonneg .all z)
 rw [chorus_apply,ite_eq_left]
 · exact (le_abs_self _).trans ((hc z).trans ((le_abs_self c).trans (le_add_of_nonneg_right zero_le_one)))
 · exact ⟨⟨l.symm.lt_of_le (hz e).1,r.lt_of_le (hz e).2⟩,Set.mem_univ _⟩
end FreqBox
namespace Tape
open H
variable {A:Arith} [Shifts A] (T:Tape A) [T.Good]
variable (B:FreqBox) (t:Tint)
variable {w v:ℝ} {r q:Nat.Primes}
omit [Shifts A] [T.Good] in
lemma kernel_chorus [T.Base] (w):T.kernel w (B.chorus t)=T.cut w (B.pole t):=
 T.kernel_eq_cut w (B.chorus_nonneg t) (B.pole_nonneg t) (B.isAnchor_pole t) (B.chorus_ae t)
lemma spoken_chorus:T.Spoken (B.chorus t) where
 nonneg:=B.chorus_nonneg t
 rational w:=by rw [T.kernel_chorus]; exact T.rational_cut _ (B.pole_nonneg t)
 limit:=by
  simp only [T.kernel_chorus,B.nu_chorus]
  exact T.asymptote_box t B
 small:=B.chorus_small t
private lemma defect_face (ne:r≠q) (act:B.Active r w) (h:w≤v) (D):
  (A.shiftP r D).defect
   (faceMap (T.radix q w v) (T.kernel w (B.chorus t)) (T.kernel v (B.chorus t)))=0:=by
 rw [T.kernel_chorus,T.kernel_chorus]
 exact T.defect_radial_away t ne act h D
variable [H.Good A]
private lemma defect_toSlot (act:B.Active r w) (D):
  (A.shiftP r D).defect (T.toSlot w (B.chorus t))=0:=by
 have hp:=(T.spoken_chorus B t).toEcho
 obtain ⟨q,ne⟩:=exists_ne r
 refine le_antisymm (ge_of_tendsto hp.tendsto_loss_toSlot ?_) (Depth.defect_nonneg ..)
 filter_upwards [eventually_ge_atTop w] with v h
 refine le_trans (Depth.defect_le_comp _ _ (T.slotRadix q w v _)) ?_
 rw [hp.toSlot_slotRadix q h]
 refine (Depth.defect_comp_bound ..).trans ?_
 rw [T.defect_face B t ne.symm act h,zero_add]
 have:=hp.iso_generic_toSlot (((B.mu_chorus_le t).trans act.μ_lt.le).trans h)
 have:=(hp.rational v).bundle_face
 exact Depth.defect_le ..
lemma iso_red_toSlot_chorus (act:B.Active r w) {d:Depth A} {D} (hd:d≤A.shiftP r D):
  IsIso (d.redMap (T.toSlot w (B.chorus t))):=by
 have hp:=(T.spoken_chorus B t).toEcho
 have hm:=(hp.mass_face ((B.mu_chorus_le t).trans act.μ_lt.le)).trans (hp.mass_slot w).symm
 have:=(hp.rational w).bundle_face
 exact d.iso_of_defect_nonpos _ hm ((Depth.defect_mono _ hm hd).trans_eq (T.defect_toSlot B t act D))
private lemma defect_away (ne:r≠q) (act:B.Active r w) (h:w≤v) (D):
  (A.shiftP r D).defect (T.slotRadix q w v (B.chorus t))≤0:=by
 have hp:=(T.spoken_chorus B t).toEcho
 have:=(hp.rational w).bundle_face
 refine le_trans (Depth.defect_slide _ (hp.toSlot_slotRadix q h)
  ((hp.mass_face ((B.mu_chorus_le t).trans act.μ_lt.le)).trans (hp.mass_slot w).symm)
  ((hp.mass_slot w).trans (hp.mass_slot v).symm)) ?_
 rw [T.defect_face B t ne act h,T.defect_toSlot B t (act.mono h),zero_add]
private lemma captures_active (act:B.Active r w) (h:w≤v) (ε:ℝ) (he:0<ε):
  ∃ D,(v-w)*(B.chorus t).nu ≤
   (A.shiftP r D).defect (T.slotRadix r w v (B.chorus t))+ε:=by
 have hp:=(T.spoken_chorus B t).toEcho
 obtain ⟨D,hD⟩:=T.defect_radial_covers t act h ε he
 rw [B.nu_chorus]
 refine ⟨D,hD.trans (add_le_add ?_ le_rfl)⟩
 have hf:=(A.shiftP r D).defect_le_comp
  (faceMap (T.radix r w v) (T.kernel w (B.chorus t)) _) (T.toSlot v (B.chorus t))
 rw [← hp.toSlot_slotRadix r h] at hf
 replace hf:=hf.trans (Depth.defect_comp_bound ..)
 rw [T.defect_toSlot B t act,zero_add,T.kernel_chorus,T.kernel_chorus] at hf
 exact hf
lemma sharp_chorus:T.Sharp (B.chorus t):=by
 have hp:=(T.spoken_chorus B t).toEcho
 refine ⟨hp, ?_⟩
 intro r w v h ε he
 let u:=max v (B.h*logPeriod r)
 have k:v≤u:=le_max_left ..
 have act:B.Active r u:=le_max_right ..
 have l:u≤u+(u-w):=le_add_of_nonneg_right (sub_nonneg.mpr (h.trans k))
 obtain ⟨D,a⟩:=T.captures_active B t act l ε he
 obtain ⟨q,ne⟩:=exists_ne r
 have b:=hp.defect_move (A.shiftP r D) r q (h.trans k) l (show u-w=u+(u-w)-u by ring)
 rw [← hp.slotRadix_comp r h k] at b
 replace b:=b.trans (add_le_add (Depth.defect_comp_bound ..) (T.defect_away B t ne.symm act l D))
 exact ⟨D,by
  linarith only [a,b,hp.defect_slotRadix_le (A.shiftP r D) r k,hp.deg_slot_ge w,
   hp.deg_slot act.pos.le]⟩
lemma Spoken.sharp {T:Tape A} [T.Good] {p} (hp:T.Spoken p):T.Sharp p:=by
 obtain ⟨_,h⟩:=hp.small
 obtain ⟨B,le⟩:=FreqBox.chorus_covers p h
 exact (T.sharp_chorus B .all).restrict hp.toEcho le
lemma degree_slot_chorus_le (w):
  deg (T.slot w (B.chorus t))≤B.bound t T.rates w:=by
 rw [(T.sharp_chorus B t).degree]
 refine le_of_tendsto ((T.sharp_chorus B t).tendsto.const_add _) ?_
 filter_upwards [eventually_ge_atTop B.μ] with v hv
 rw [T.kernel_chorus,B.nu_chorus]
 have hc:=T.cost_bound B t hv
 unfold FreqBox.bound at *
 linarith only [hc]
lemma degree_slot_single_le (F:Level) (g:F.G) (w):
  deg (T.slot w (B.pulse F g)) ≤
   (B.pulse F g).nu*(w+T.rates (some F)*B.h*B.len⁻¹):=by
 rw [B.nu_pulse]
 exact T.degree_slot_chorus_le B (.single F g) w
end Tape
end BSD.P2
end CurveBSD
end
section
open CategoryTheory
open CategoryTheory
namespace CurveBSD
open CategoryTheory CategoryTheory Limits Filter MeasureTheory
open scoped Topology
namespace BSD.P2.Tape
open H
variable {A:Arith}
variable [Shifts A]
lemma spoken_pulse [H.Good A] (T:Tape A) [T.Good]
  (B:FreqBox) (F:Level) (g:F.G):
  T.Spoken (B.pulse F g):=by
 simpa only [FreqBox.chorus_single] using T.spoken_chorus B (.single F g)
variable [H.Good A] (T:Tape A) [T.Good] {w v:ℝ}
lemma deg_slot_pulse_le (B:FreqBox) (F:Level) (g:F.G) (w):
  deg (T.slot w (B.pulse F g)) ≤
   (B.pulse F g).nu*(w+T.rates (some F)*B.h*B.len⁻¹):=by
 exact T.degree_slot_single_le B F g w
lemma iso_red_toSlot_pulse (B:FreqBox) (F:Level) (g:F.G)
  {r} (act:B.Active r w) {d:Depth A} {D} (hd:d≤A.shiftP r D):
  IsIso (d.redMap (T.toSlot w (B.pulse F g))):=by
 rw [← FreqBox.chorus_single]; exact T.iso_red_toSlot_chorus B _ act hd
variable {T} {p q:Profile}
namespace Spoken
variable (hp:T.Spoken p)
include hp
lemma slot_degree (w):deg (T.slot w p)=w*p.nu+T.overtone p:=by
 exact hp.sharp.degree w
lemma epi_slotRestrict (hq:T.Echo q) (le:q ≤ᵐ[volume] p) (w):
  Epi (T.slotRestrict w p q):=by
 exact hp.sharp.epi_slotRestrict hq le w
lemma iso_red_slotRadix (r) (h:w≤v)
  {d:Depth A} (off : ∀ D,d.Coprm (A.shiftP r D)):
  IsIso (d.redMap (T.slotRadix r w v p)):=by
 exact hp.sharp.iso_red_slotRadix r h off
end Spoken
end BSD.P2.Tape
end CurveBSD
end
namespace CurveBSD.BSD.H.Gates
structure ScaleInk (R:Type) [CommRing R] [Spectra R] where
 ink:ℕ → Ink R
 mix (m n):(ink m).Mix (ink n) (ink (m+n))
variable {R:Type} [CommRing R] [Spectra R]
instance:CoeFun (ScaleInk R) (fun _ => ℕ → Ink R):=⟨ScaleInk.ink⟩
lemma ScaleInk.pow (g:ScaleInk R) {x} (hx:g 1 x) {p:ℕ} (hp:0<p):
  g p (x^p):=by
 induction p,hp using Nat.le_induction with
 | base => simpa
 | succ n _ ih => rw [pow_succ]; exact g.mix n 1 ih hx
def Spans (p:ℕ) (h:ℝ) (I J:Band):=
 J.a≤(1/(p:ℝ)-1000*h)*I.a ∧
 (1/(p:ℝ)+1000*h)*I.a≤J.b
def Power (p:ℕ) (h:ℝ) (x v:R):=
 ∀ I,Thin h I → ∀ J,Spans p h I J →
  ∀ g:ScaleInk R,g 1 (listen J x) → ∃ z,g p z ∧
   listen I v=listen I ((listen J x)^p+(p:R)*z)
lemma Power.ink {p h} {x v:R} (q:Power p h x v) (hp:0<p)
  {I J} (hi:Thin h I) (hj:Spans p h I J)
  {g:ScaleInk R} (hx:g 1 (listen J x)):
  g p (listen I v):=by
 obtain ⟨z,hz,e⟩:=q I hi J hj g hx
 rw [e]
 exact (g p).listen ((g p).add (g.pow hx hp) ((g p).natCast_mul hz p)) _
def Fine (h:ℝ):=0<h∧h≤1/1000000
end Gates
namespace Row
section
open Flat Mat
open scoped Classical ENNReal
variable {J K I:Type} [Field K] {m:Hub J K}
 {A B C D A' B' C' D':Shape J}
structure Pulse (m:Hub J K) where
 axis:Axis
 d:ℝ
 pos:0<d
namespace Pulse
variable (r:Pulse m)
def remote:=Row.pos (rev r.axis) r.d
variable (F:Col m A) (G:Col m B) (H:Col m C) (L:Col m D)
def bid (x:Mat A B K):=m.w r.d 0 F.deck (G.deck.atPos r.remote) x
structure FiniteBid (x:Mat A B K):Prop where
 ne:r.bid F G x ≠ ∞
def val (x:Mat A B K):=(r.bid F G x).toReal
structure Sound (x:I → Mat A B K):Prop where
 at_i (i:I):r.FiniteBid F G (x i)
lemma val_nonneg (x:Mat A B K):0≤r.val F G x:=ENNReal.toReal_nonneg
@[simp] theorem bid_zero:r.bid F G 0=0:=m.w_zero ..
@[simp] theorem val_zero:r.val F G 0=0:=by simp [val]
lemma finite_zero:r.FiniteBid F G 0:=⟨by simp⟩
lemma sound_zero:r.Sound F G (0:I → Mat A B K):=⟨fun _ => r.finite_zero ..⟩
@[simp] theorem bid_neg (x):r.bid F G (-x)=r.bid F G x:=Market.w_neg
@[simp] theorem val_neg (x):r.val F G (-x)=r.val F G x:=by simp [val]
lemma bid_smul {a v} (h:m.Pays a (fun _ => v)) (x):
  r.bid F G (a•x)=ENNReal.ofReal (Real.exp (v/r.d))*r.bid F G x:=by
 unfold bid; rw [h.w_smul_const,fire_coe]
lemma val_smul {a v} (h:m.Pays a (fun _ => v)) (x):
  r.val F G (a•x)=Real.exp (v/r.d)*r.val F G x:=by
 rw [val,r.bid_smul _ _ h,ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity),val]
abbrev root (m:Hub J K):=m.here 1
@[simp] theorem bid_unit:r.bid (root m) (root m) 1=1:=by
 rw [bid,← show tariff (1:Shape J).card ‖r.remote‖ = 0 by
  funext; simp [tariff,Shape.card]]
 exact m.here_wire _ (by simp [Shape.card])
@[simp] theorem val_unit:r.val (root m) (root m) 1=1:=by simp [val]
lemma finite_unit:r.FiniteBid (root m) (root m) 1:=⟨by simp⟩
lemma bid_add (x y):r.bid F G (x+y)≤r.bid F G x+r.bid F G y:=
 (m.pair_edge _ r.pos F G).band.add_le r.pos ..
lemma bid_bidi (x y):
  r.bid (F.sum H) (G.sum L) (bidi x y)=r.bid F G x+r.bid H L y:=
 (m.pair_edge _ r.pos _ _).bidi r.pos (F.stack _).raw ((G.stack _).place _) ..
variable {F G H L}
lemma bid_left {a} (ha:H.Free F a) (G:Col m B) (x):
  r.bid H G ((Mat.mm a x))≤r.bid F G x:=ha.raw.left r.pos ..
lemma bid_right {a} (ha:G.Free L a) (F:Col m A) (x):
  r.bid F L ((Mat.mm x a))≤r.bid F G x:=(ha.place _).right r.pos ..
variable {r} {x y:Mat A B K} {z:Mat C D K}
namespace FiniteBid
lemma neg (hx:r.FiniteBid F G x):r.FiniteBid F G (-x):=
 ⟨by rw [bid_neg]; exact hx.ne⟩
lemma smul (hx:r.FiniteBid F G x) {a v} (h:m.Pays a (fun _ => v)):
  r.FiniteBid F G (a•x):=
 ⟨by rw [bid_smul _ _ _ h]; exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hx.ne⟩
lemma cash (hx:r.FiniteBid F G x) (t):
  r.FiniteBid F G (m.cash t•x):=hx.smul (m.pays_cash _)
lemma add (hx:r.FiniteBid F G x) (hy:r.FiniteBid F G y):
  r.FiniteBid F G (x+y):=⟨ne_top_of_le_ne_top
 (ENNReal.add_ne_top.mpr ⟨hx.ne,hy.ne⟩) (r.bid_add ..)⟩
lemma left (hx:r.FiniteBid F G x) {a} (ha:H.Free F a):
  r.FiniteBid H G ((Mat.mm a x)):=⟨ne_top_of_le_ne_top hx.ne (r.bid_left ha ..)⟩
lemma right (hx:r.FiniteBid F G x) {a} (ha:G.Free L a):
  r.FiniteBid F L ((Mat.mm x a)):=⟨ne_top_of_le_ne_top hx.ne (r.bid_right ha ..)⟩
lemma rows (hx:r.FiniteBid F G x) {y} (hy:r.FiniteBid H G y):
  r.FiniteBid (F.sum H) G (rows x y):=by
 rw [rows_eq]; exact (hx.left (F.free_inl _)).add (hy.left (F.free_inr _))
lemma cols (hx:r.FiniteBid F G x) {y} (hy:r.FiniteBid F L y):
  r.FiniteBid F (G.sum L) (cols x y):=by
 rw [cols_eq]; exact (hx.right (G.free_fst _)).add (hy.right (G.free_snd _))
lemma block (hx:r.FiniteBid F G x) {b c} (hb:r.FiniteBid F L b)
  (hc:r.FiniteBid H G c) (hz:r.FiniteBid H L z):
  r.FiniteBid (F.sum H) (G.sum L) (block x b c z):=
 (hx.cols hb).rows (hc.cols hz)
lemma val_bidi (hx:r.FiniteBid F G x) (hz:r.FiniteBid H L z):
  r.val (F.sum H) (G.sum L) (bidi x z)=r.val F G x+r.val H L z:=by
 rw [val,bid_bidi,ENNReal.toReal_add hx.ne hz.ne]; rfl
lemma bidi (hx:r.FiniteBid F G x) (hz:r.FiniteBid H L z):
  r.FiniteBid (F.sum H) (G.sum L) (bidi x z):=
 hx.block (r.finite_zero ..) (r.finite_zero ..) hz
lemma bid_kron (hx:r.FiniteBid F G x) (hz:r.FiniteBid H L z):
  r.bid (F.prod H) (G.prod L) ((Mat.kron x z))=r.bid F G x*r.bid H L z:=by
 rw [bid,Col.deck_prod,Col.deck_prod,Deck.atPos_prod]
 have h:=Market.w_kron hx.ne hz.ne
 rw [add_zero] at h; exact h
lemma val_kron (hx:r.FiniteBid F G x) (hz:r.FiniteBid H L z):
  r.val (F.prod H) (G.prod L) ((Mat.kron x z))=r.val F G x*r.val H L z:=by
 rw [val,hx.bid_kron hz,ENNReal.toReal_mul]; rfl
lemma kron (hx:r.FiniteBid F G x) (hz:r.FiniteBid H L z):
  r.FiniteBid (F.prod H) (G.prod L) ((Mat.kron x z)):=
 ⟨by rw [hx.bid_kron hz]; exact ENNReal.mul_ne_top hx.ne hz.ne⟩
end FiniteBid
namespace Sound
variable {x y:I → Mat A B K} {z:I → Mat C D K}
lemma neg (hx:r.Sound F G x):r.Sound F G (-x):=
 ⟨fun i => (hx.at_i i).neg⟩
lemma smul (hx:r.Sound F G x) {a v} (h:m.Pays a (fun _ => v)):
  r.Sound F G (a•x):=
 ⟨fun i => (hx.at_i i).smul h⟩
lemma cash (hx:r.Sound F G x) (t):
  r.Sound F G (m.cash t•x):=
 ⟨fun i => (hx.at_i i).cash t⟩
lemma add (hx:r.Sound F G x) (hy:r.Sound F G y):
  r.Sound F G (x+y):=
 ⟨fun i => (hx.at_i i).add (hy.at_i i)⟩
lemma left (hx:r.Sound F G x) {a} (ha:H.Free F a):
  r.Sound H G (fun i => (Mat.mm a (x i))):=
 ⟨fun i => (hx.at_i i).left ha⟩
lemma right (hx:r.Sound F G x) {a} (ha:G.Free L a):
  r.Sound F L (fun i => (Mat.mm (x i) a)):=
 ⟨fun i => (hx.at_i i).right ha⟩
lemma block (hx:r.Sound F G x) {b c} (hb:r.Sound F L b)
  (hc:r.Sound H G c) (hz:r.Sound H L z):
  r.Sound (F.sum H) (G.sum L) (fun i => block (x i) (b i) (c i) (z i)):=
 ⟨fun i => (hx.at_i i).block (hb.at_i i) (hc.at_i i) (hz.at_i i)⟩
lemma bidi (hx:r.Sound F G x) (hz:r.Sound H L z):
  r.Sound (F.sum H) (G.sum L) (fun i => bidi (x i) (z i)):=
 ⟨fun i => (hx.at_i i).bidi (hz.at_i i)⟩
end Sound
lemma FiniteBid.cross (hx:r.FiniteBid F G x) {z:I → Mat C D K} (hz:r.Sound H L z):
  r.Sound (F.prod H) (G.prod L) (fun i => (Mat.kron x (z i))):=
 ⟨fun i => hx.kron (hz.at_i i)⟩
variable (r)
structure Tune (I:Type) where
 price {A B:Shape J}:Col m A → Col m B → (I → Mat A B K) → ℝ
 nonneg {A B:_} (F:Col m A) (G:Col m B) (x:_):0≤price F G x
 mono {A B C D:_} {F:Col m A} {G:Col m B} {H:Col m C} {L:Col m D}
  {x:I → Mat A B K} {a:_} {b:_}:
  r.Sound F G x → H.Free F a → G.Free L b →
  price H L (fun i => (Mat.mm a ((Mat.mm (x i) b))))≤price F G x
 bidi {A B C D:_} {F:Col m A} {G:Col m B} {H:Col m C} {L:Col m D}
  {x:I → Mat A B K} {z:I → Mat C D K}:
  r.Sound F G x → r.Sound H L z →
  price (F.sum H) (G.sum L) (fun i => bidi (x i) (z i))=price F G x+price H L z
 cross {A B C D:_} {F:Col m A} {G:Col m B} {H:Col m C} {L:Col m D}
  {x:Mat A B K} {z:I → Mat C D K}:
  r.FiniteBid F G x → r.Sound H L z →
  price (F.prod H) (G.prod L) (fun i => (Mat.kron x (z i)))=r.val F G x*price H L z
 tri {A B C D E T:_} {F:Col m A} {G:Col m B} {H:Col m C} {L:Col m D}
  {N:Col m E} {V:Col m T}
  {x:I → Mat A B K} {a:_} {b:_} {c:_} {d:_}:
  r.Sound F G x → H.Free F a → G.Free L b → N.Free F c → G.Free V d →
  (∀ i,(Mat.mm c ((Mat.mm (x i) b)))=0) →
  price H L (fun i => (Mat.mm a ((Mat.mm (x i) b))))+price N V (fun i => (Mat.mm c ((Mat.mm (x i) d))))≤price F G x
end Pulse
end
namespace Pinboard
open scoped Classical
open Pulse Mat
structure Slot where
 place:Type
 [finite:Fintype place]
noncomputable instance projection2377L23p1:BsdAux.TypeOf (@Slot.finite) := @Slot.finite
instance:CoeSort Slot Type:=⟨Slot.place⟩
instance:Zero Slot:=⟨⟨Empty⟩⟩
instance:One Slot:=⟨⟨Unit⟩⟩
instance:Add Slot:=⟨fun P Q => ⟨P⊕Q⟩⟩
instance:IsEmpty (0:Slot):=inferInstanceAs (IsEmpty Empty)
instance:Unique (1:Slot):=inferInstanceAs (Unique Unit)
structure Stitch (I:Type) (P:Slot) where
 wire:P ≃ P
 color:P → I
lemma Stitch.ext {I:Type} {P:Slot} {a₁ a₂:Stitch I P}
  (h1:a₁.wire=a₂.wire) (h2:a₁.color=a₂.color):a₁=a₂:=by
 cases a₁
 cases a₂
 simp only [Stitch.mk.injEq]
 exact ⟨h1,h2⟩
lemma Stitch.ext_iff {I:Type} {P:Slot} {a₁ a₂:Stitch I P}:
  a₁=a₂ ↔ a₁.wire=a₂.wire∧a₁.color=a₂.color:=by
 constructor
 · rintro rfl
   exact ⟨rfl,rfl⟩
 · exact fun h => Stitch.ext h.1 h.2
variable {J K I:Type} [Field K] {m:Hub J K} {r:Pulse m}
 {P Q R P' Q':Slot} {A B C D:Shape J}
namespace Stitch
instance [Finite I]:Finite (Stitch I P):=
 Finite.of_injective (fun s => (s.wire,s.color)) (by simp [Function.Injective,Stitch.ext_iff])
def line (f:P → I):Stitch I P:=⟨.refl _,f⟩
instance:Unique (Stitch I 0):=
 ⟨⟨line (isEmptyElim)⟩,by intro; refine Stitch.ext (Equiv.ext ?_) (funext ?_) <;> intro a <;> exact isEmptyElim a⟩
def via (s:Stitch I Q) (α β:P ≃ Q):Stitch I P:=
 ⟨α.trans (s.wire.trans β.symm),s.color∘α⟩
@[simp] theorem via_refl (s:Stitch I P):s.via (.refl _) (.refl _)=s:=rfl
lemma via_via (s:Stitch I R) (a b:Q ≃ R) (c d:P ≃ Q):
  (s.via a b).via c d=s.via (c.trans a) (d.trans b):=rfl
@[simp] theorem via_symm (s:Stitch I Q) (a b:P ≃ Q):
  (s.via a b).via a.symm b.symm=s:=by rw [via_via]; simp
@[simp] theorem via_symm_via (s:Stitch I P) (a b:P ≃ Q):
  (s.via a.symm b.symm).via a b=s:=via_symm ..
lemma via_eq (s:Stitch I Q) (a b:P ≃ Q) (t):
  s.via a b=t ↔ s=t.via a.symm b.symm:=by
 constructor <;> rintro rfl <;> simp
def cat (s:Stitch I P) (t:Stitch I Q):Stitch I (P+Q):=
 ⟨s.wire.sumCongr t.wire,Sum.elim s.color t.color⟩
@[simp] theorem cat_inj (s s':Stitch I P) (t t':Stitch I Q):
  s.cat t=s'.cat t' ↔ s=s'∧t=t':=by
 constructor; swap
 · rintro ⟨rfl,rfl⟩; rfl
 intro e; constructor <;> refine Stitch.ext (Equiv.ext ?_) (funext ?_) <;> intro a
 · exact Sum.inl.inj (congrArg (fun k => k.wire (.inl a)) e)
 · exact congrArg (fun k => k.color (.inl a)) e
 · exact Sum.inr.inj (congrArg (fun k => k.wire (.inr a)) e)
 · exact congrArg (fun k => k.color (.inr a)) e
end Stitch
namespace Slot
abbrev plus (a:P ≃ P') (b:Q ≃ Q'):(P+Q:Slot) ≃ (P'+Q':Slot):=a.sumCongr b
abbrev swap (P Q:Slot):(P+Q:Slot) ≃ (Q+P:Slot):=Equiv.sumComm ..
abbrev assoc (P Q R:Slot):(P+Q+R:Slot) ≃ (P+(Q+R):Slot):=Equiv.sumAssoc ..
abbrev erase (P:Slot):(0+P:Slot) ≃ P:=Equiv.emptySum _ _
end Slot
namespace Stitch
@[simp] theorem cat_via (s:Stitch I P') (t:Stitch I Q') (a b:P ≃ P') (c d:Q ≃ Q'):
  (s.cat t).via (Slot.plus a c) (Slot.plus b d)=(s.via a b).cat (t.via c d):=by
 refine Stitch.ext (Equiv.ext ?_) (funext ?_) <;> rintro (x|y) <;> rfl
lemma cat_swap (s:Stitch I P) (t:Stitch I Q):
  (t.cat s).via (Slot.swap P Q) (Slot.swap P Q)=s.cat t:=by
 refine Stitch.ext (Equiv.ext ?_) (funext ?_) <;> rintro (x|y) <;> rfl
lemma cat_assoc (s:Stitch I P) (t:Stitch I Q) (u:Stitch I R):
  (s.cat (t.cat u)).via (Slot.assoc P Q R) (Slot.assoc P Q R)=(s.cat t).cat u:=by
 refine Stitch.ext (Equiv.ext ?_) (funext ?_) <;> rintro ((x|y)|z) <;> rfl
lemma cat_zero (s:Stitch I P):
  s.via (Slot.erase P) (Slot.erase P)=cat default s:=by
 refine Stitch.ext (Equiv.ext ?_) (funext ?_) <;> rintro (x|y)
 all_goals first | rfl | exact isEmptyElim x
end Stitch
structure Sheet (r:Pulse m) (I:Type) (P:Slot) where
 {a:Shape J}
 {b:Shape J}
 F:Col m a
 G:Col m b
 atSt:Stitch I P → Mat a b K
 sound:r.Sound F G atSt
namespace Sheet
instance:CoeFun (Sheet r I P) (fun x => Stitch I P → Mat x.a x.b K):=⟨atSt⟩
abbrev old {F:Col m A} {G:Col m B} {x} (h:r.FiniteBid F G x):Sheet r I 0:=
 ⟨F,G,fun _ => x,⟨fun _ => h⟩⟩
instance:One (Sheet r I 0):=⟨old r.finite_unit⟩
abbrev pair (x y:Sheet r I P):Sheet r I P:=
 ⟨_,_,fun s => bidi (x s) (y s),x.sound.bidi y.sound⟩
def joinFn (x:Sheet r I P) (y:Sheet r I Q):
  Stitch I (P+Q) → Mat (x.a*y.a) (x.b*y.b) K:=
 Function.extend (Function.uncurry Stitch.cat) (fun p => (Mat.kron (x p.1) (y p.2))) 0
variable (x:Sheet r I P) (y:Sheet r I Q)
@[simp] theorem lin_cat (s t):joinFn x y (Stitch.cat s t)=(Mat.kron (x s) (y t)):=
 Function.Injective.extend_apply (f:=Function.uncurry Stitch.cat)
  (by simp [Function.Injective]) _ _ (s,t)
private lemma lin_zero {u} (h : ¬∃ s t,Stitch.cat s t=u):
  joinFn x y u=0:=
 Function.extend_apply' _ _ u (by rintro ⟨⟨s,t⟩,e⟩; exact h ⟨s,t,e⟩)
abbrev join:Sheet r I (P+Q):=
 ⟨x.F.prod y.F,x.G.prod y.G,joinFn x y,⟨by
  intro u
  by_cases h : ∃ s t,Stitch.cat s t=u
  · obtain ⟨s,t,rfl⟩:=h
    rw [lin_cat]; exact (x.sound.at_i _).kron (y.sound.at_i _)
  · rw [lin_zero x y h]; exact r.finite_zero ..⟩⟩
lemma join_cat (s t):x.join y (Stitch.cat s t)=(Mat.kron (x s) (y t)):=lin_cat ..
lemma join_zero {u} (h : ¬∃ s t,Stitch.cat s t=u):
  x.join y u=0:=lin_zero x y h
lemma support {u} (h:x.join y u≠0):
  ∃ s t,Stitch.cat s t=u∧x s≠0∧y t≠0:=by
 obtain ⟨s,t,rfl⟩:=not_not.mp (mt (join_zero x y) h)
 exact ⟨s,t,rfl,by rintro e; simp [e] at h,by rintro e; simp [e] at h⟩
end Sheet
end CurveBSD.BSD.H.Row.Pinboard
section
open Filter
namespace CurveBSD.BSD.P7
open NumberField
open Filter Topology Arch
lemma Radix.one_lt_real (p:Radix):1<(p.q:ℝ):=by exact_mod_cast p.one_lt_q
lemma Radix.log_pos (p:Radix):0<Real.log p.q:=Real.log_pos p.one_lt_real
structure Plan extends Radix where
 r:ℕ
 u:ℕ
 r_pos:0<r
 u_pos:0<u
 loss:ℕ
 star:InfinitePlace E
 α:InfinitePlace E → ℝ
 α_nonneg : ∀ j,0≤α j
 a:ℝ
 θ:ℝ
 σ:ℝ
 a_pos:0<a
 a_lt:a<1
 θ_pos:0<θ
 θ_le:θ≤1
 σ_pos:0<σ
 σ_lt:σ<1
 X:ℕ → ℝ
 B:ℕ → ℝ
 R:ℕ → ℝ
 X_ge : ∀ n,toRadix.q≤X n
 X_tendsto:Tendsto X atTop atTop
 B_ge : ∀ n,2≤B n
 slow:Tendsto (fun n => Real.log (B n)/Real.log (X n)) atTop (𝓝 0)
 score_le' : ∀ n,Real.log (X n)/Real.log toRadix.q≤B n
 R_ge : ∀ n,1≤R n
 R_tendsto:Tendsto R atTop atTop
 R_bound : ∃ C:ℝ,1≤C ∧ ∀ n,R n≤C*X n^a
 e:ℕ → Fin u → ℕ
 e_le' : ∀ n i,e n i ≤ ⌊σ*(Real.log (X n)/Real.log toRadix.q)⌋₊
 margin:ℝ
 margin_pos : 0 < margin
 budget' : ∀ ε:ℝ,0<ε → ∀ᶠ n in atTop,
  (r*(∑ j,j.mult*(a*α j+θ))+margin-ε) *
   (Real.log (X n)/Real.log toRadix.q) ≤ ∑ i,(e n i:ℝ)
namespace Plan
variable (p:Plan)
def N:=p.r+p.u
instance:NeZero p.r:=⟨p.r_pos.ne'⟩
instance:NeZero p.u:=⟨p.u_pos.ne'⟩
instance:NeZero p.N:=⟨by unfold N; have:=p.r_pos; omega⟩
def κ (j):=p.a*p.α j+p.θ
def kappa := ∑ j:InfinitePlace p.E,j.mult*p.κ j
def d:ℝ:=p.star.mult
def K:=8+Finset.univ.sup' Finset.univ_nonempty p.α
variable (n:ℕ)
def score:=Real.log (p.X n)/Real.log p.q
def b := ⌊p.σ*p.score n⌋₊
def low:=p.b n + ⌊p.kappa*p.score n⌋₊
def s := ⌊(deg p.E*p.K)*p.score n⌋₊
def M:=p.b n+p.s n
def tail (i):=p.b n-p.e n i
def short:=p.b n-p.loss
def trim:=min p.loss (p.b n)
def free:=p.r*p.low n + ∑ i,p.tail n i
def nearErr:=(p.B n)⁻¹
def farErr:=p.B n^2*Real.sqrt (p.R n/p.X n)
def vel:=Real.sqrt (p.X n/p.R n)/(p.score n*p.B n^3)
def sh:=p.B n^(11*p.u)
def fee (i:Fin p.u):ℝ:=(p.q:ℝ)^((p.e n i:ℝ)/p.d)
lemma one_lt_X:1<p.X n:=p.one_lt_real.trans_le (p.X_ge n)
lemma log_X_pos:0<Real.log (p.X n):=Real.log_pos (p.one_lt_X n)
lemma score_mul:p.score n*Real.log p.q=Real.log (p.X n):=
 div_mul_cancel₀ _ p.log_pos.ne'
lemma score_le:p.score n≤p.B n:=p.score_le' n
lemma score_ge:1≤p.score n:=by
 exact (one_le_div p.log_pos).mpr
  (Real.log_le_log (zero_lt_one.trans p.one_lt_real) (p.X_ge n))
lemma score_pos:0<p.score n:=zero_lt_one.trans_le (p.score_ge n)
lemma X_pos:0<p.X n:=zero_lt_one.trans (p.one_lt_X n)
lemma one_le_X:1≤p.X n:=(p.one_lt_X n).le
lemma B_pos:0<p.B n:=by linarith [p.B_ge n]
lemma one_le_B:1≤p.B n:=by linarith [p.B_ge n]
lemma R_pos:0<p.R n:=zero_lt_one.trans_le (p.R_ge n)
lemma κ_pos (j):0<p.κ j:= add_pos_of_nonneg_of_pos

  (mul_nonneg p.a_pos.le (p.α_nonneg _)) p.θ_pos
lemma kappa_pos:0<p.kappa:=
 Finset.sum_pos (fun j _ => mul_pos
  (Nat.cast_pos.mpr j.mult_pos) (p.κ_pos j)) Finset.univ_nonempty
lemma d_ge:1≤p.d:=by
 unfold d
 exact_mod_cast p.star.mult_pos
lemma K_bound (j):8+p.α j≤p.K:=by
 unfold K
 gcongr
 exact Finset.le_sup' p.α (Finset.mem_univ _)
lemma K_ge:8≤p.K:=by linarith [p.K_bound p.star,p.α_nonneg p.star]
lemma b_bound:p.b n≤p.σ*p.score n:=
 Nat.floor_le (mul_nonneg p.σ_pos.le (p.score_pos n).le)
lemma low_bound:p.low n≤(p.b n:ℝ)+p.kappa*p.score n:=by
 rw [low,Nat.cast_add]
 gcongr
 exact Nat.floor_le (mul_nonneg p.kappa_pos.le (p.score_pos n).le)
lemma M_bound:p.M n≤(p.σ+deg p.E*p.K)*p.score n:=by
 rw [M,Nat.cast_add,add_mul]
 exact add_le_add (p.b_bound n) (Nat.floor_le (mul_nonneg
  (mul_nonneg (Nat.cast_nonneg _) (by linarith [p.K_ge])) (p.score_pos n).le))
lemma fee_ge (i):1≤p.fee n i:=by
 exact Real.one_le_rpow p.one_lt_real.le
  (div_nonneg (Nat.cast_nonneg _) (zero_le_one.trans p.d_ge))
lemma fee_le (i):p.fee n i≤(p.q:ℝ)^p.b n:=by
 rw [← Real.rpow_natCast]
 apply Real.rpow_le_rpow_of_exponent_le p.one_lt_real.le
 exact (div_le_self (Nat.cast_nonneg _) p.d_ge).trans
  (Nat.cast_le.mpr (p.e_le' n i))
lemma pow_b_le:(p.q:ℝ)^p.b n≤p.X n:=by
 rw [← Real.log_le_log_iff (pow_pos (zero_lt_one.trans p.one_lt_real) _) (p.X_pos n),
  Real.log_pow, ← score_mul]
 exact mul_le_mul_of_nonneg_right ((p.b_bound n).trans
  (mul_le_of_le_one_left (p.score_pos n).le p.σ_lt.le)) p.log_pos.le
lemma b_le_low:p.b n≤p.low n:=Nat.le_add_right ..
lemma low_le_s:p.low n≤p.s n:=by
 have hk:p.kappa≤deg p.E*(p.K-1):=by
  rw [deg, ← InfinitePlace.sum_mult_eq,Nat.cast_sum,Finset.sum_mul]
  refine Finset.sum_le_sum (fun j _ => ?_)
  gcongr
  unfold κ
  nlinarith [p.a_lt,p.α_nonneg j,p.K_bound j,p.θ_le]
 have hs:p.σ+p.kappa≤deg p.E*p.K:=by
  have:(1:ℝ)≤deg p.E:=by exact_mod_cast Module.finrank_pos (R:=ℚ) (M:=p.E)
  linarith [p.σ_lt]
 apply Nat.le_floor
 refine (p.low_bound n).trans ((add_le_add (p.b_bound n) le_rfl).trans ?_)
 rw [← add_mul]
 exact mul_le_mul_of_nonneg_right hs (p.score_pos n).le
lemma s_le_M:p.s n≤p.M n:=Nat.le_add_left ..
lemma low_le_M:p.low n≤p.M n:=(p.low_le_s n).trans (p.s_le_M n)
lemma b_le_M:p.b n≤p.M n:=Nat.le_add_right ..
lemma e_le (i):p.e n i≤p.b n:=p.e_le' n i
lemma tail_add (i):p.tail n i+p.e n i=p.b n:=Nat.sub_add_cancel (p.e_le n i)
lemma short_add:p.short n+p.trim n=p.b n:=by unfold short trim; omega
lemma b_le_free:p.b n≤p.free n:=by
 refine (p.b_le_low n).trans ?_
 unfold free
 exact (Nat.le_mul_of_pos_left _ p.r_pos).trans (Nat.le_add_right ..)
lemma budget (ε:ℝ) (hε:0<ε) : ∀ᶠ n in atTop,
  (p.r*p.kappa+p.margin-ε)*p.score n ≤ ∑ i,(p.e n i:ℝ):=
 p.budget' ε hε
lemma score_tendsto:Tendsto p.score atTop atTop:=
 (Real.tendsto_log_atTop.comp p.X_tendsto).atTop_div_const p.log_pos
lemma B_tendsto:Tendsto p.B atTop atTop:=tendsto_atTop_mono p.score_le p.score_tendsto
lemma b_tendsto:Tendsto p.b atTop atTop:=
 tendsto_nat_floor_atTop.comp
  (p.score_tendsto.const_mul_atTop p.σ_pos)
lemma b_score:Tendsto (fun n => p.b n/p.score n) atTop (𝓝 p.σ):=
 (tendsto_nat_floor_mul_div_atTop p.σ_pos.le).comp p.score_tendsto
lemma short_score:Tendsto (fun n => p.short n/p.score n) atTop (𝓝 p.σ):=by
 have e:=p.b_score.sub (p.score_tendsto.const_div_atTop p.loss)
 rw [sub_zero] at e
 refine e.congr' ?_
 filter_upwards [p.b_tendsto.eventually (eventually_ge_atTop p.loss)] with n hn
 rw [short,Nat.cast_sub hn,sub_div]
lemma free_bound (ε:ℝ) (hε:0<ε):
  ∀ᶠ n in atTop,p.free n≤(p.N-p.margin/p.σ+ε)*(p.b n:ℝ):=by
 let η:=min p.margin (ε*p.σ)
 filter_upwards [p.budget η (lt_min p.margin_pos (mul_pos hε p.σ_pos))] with n hn
 have h:(p.free n:ℝ)≤p.N*(p.b n:ℝ)-(p.margin-η)*p.score n:=by
  simp only [free,tail,N,Nat.cast_add,Nat.cast_mul,Nat.cast_sum,Nat.cast_sub (p.e_le n _),
   Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  linarith [mul_le_mul_of_nonneg_left (p.low_bound n) (Nat.cast_nonneg (α:=ℝ) p.r)]
 have b:(p.margin/p.σ-ε)*p.b n≤(p.margin-η)*p.score n:=by
  calc
   _≤((p.margin-η)/p.σ)*p.b n:=by
    rw [sub_div]
    gcongr
    exact (div_le_iff₀ p.σ_pos).mpr (min_le_right ..)
   _≤_:=by
    rw [div_mul_eq_mul_div,mul_div_assoc]
    exact mul_le_mul_of_nonneg_left ((div_le_iff₀' p.σ_pos).mpr (p.b_bound n))
     (sub_nonneg.mpr (min_le_left ..))
 linarith
lemma margin_bound:1≤p.N-p.margin/p.σ:=by
 refine le_of_forall_pos_le_add fun ε hε => ?_
 obtain ⟨n,h,b⟩:=((p.free_bound ε hε).and
  (p.b_tendsto.eventually (eventually_gt_atTop 0))).exists
 apply le_of_mul_le_mul_right _ (Nat.cast_pos.mpr b)
 rw [one_mul]
 exact le_trans (Nat.cast_le.mpr (p.b_le_free n)) h
abbrev scale:Speed.Scale (atTop:Filter ℕ):=⟨p.X,p.B,p.X_tendsto,p.B_tendsto,p.slow⟩
lemma nearErr_pos:0<p.nearErr n:=inv_pos.mpr (p.B_pos n)
lemma farErr_pos:0<p.farErr n:=
 mul_pos (pow_pos (p.B_pos n) _)
  (Real.sqrt_pos.mpr (div_pos (p.R_pos n) (p.X_pos n)))
lemma vel_pos:0<p.vel n:=
 div_pos
  (Real.sqrt_pos.mpr (div_pos (p.X_pos n) (p.R_pos n)))
  (mul_pos (p.score_pos n) (pow_pos (p.B_pos n) _))
lemma nearErr_tendsto:Tendsto p.nearErr atTop (𝓝 0):=p.B_tendsto.inv_tendsto_atTop
lemma farErr_tendsto:Tendsto p.farErr atTop (𝓝 0):=by
 obtain ⟨C,hC,h⟩:=p.R_bound
 have H:Tendsto (fun n => p.B n^2*Real.sqrt (C*p.X n^p.a/p.X n)) atTop (𝓝 0):=by
  have x:=Speed.Rate.fast p.scale
  have b:=Speed.Rate.slow p.scale
  have c:=Speed.Rate.const p.scale (zero_lt_one.trans_le hC)
  refine Speed.Rate.tendsto_zero p.scale
   ((b.pow 2).mul (((c.mul (x.rpow p.a)).div x).sqrt)) (Or.inl ?_)
  push_cast
  linarith only [p.a_lt]
 refine squeeze_zero (fun n => (p.farErr_pos n).le) (fun n => ?_) H
 have:=p.X_pos n
 unfold farErr
 gcongr
 exact h n
lemma farErr_vel:p.farErr n*p.vel n=(p.score n*p.B n)⁻¹:=by
 rw [farErr,vel,show p.X n/p.R n=(p.R n/p.X n)⁻¹ by rw [inv_div],
  Real.sqrt_inv]
 have:=p.B_pos n
 have:=p.score_pos n
 have:=Real.sqrt_pos.mpr (div_pos (p.R_pos n) (p.X_pos n))
 field_simp
end Plan
end CurveBSD.BSD.P7
end
section
open Filter
namespace CurveBSD.BSD.P7
open NumberField
open Filter Topology Arch
namespace Radix
structure Balancer (p:Radix) where
 C:ℝ
 C_ge:1≤C
 gen:(m:ℕ) → (InfinitePlace p.E → ℝ) → p.Gen m
 bounds (m:ℕ) (U:InfinitePlace p.E → ℝ):
  |(∑ j:InfinitePlace p.E,j.mult*U j)-m*Real.log p.q| ≤ Real.log p.q →
  ∀ j,
   ‖(gen m U).arch j‖ ≤ C*Real.exp (U j) ∧
   ‖(gen m U).arch j‖⁻¹≤C*Real.exp (- U j)
lemma Gen.log_sum {p:Radix} {m} (g:p.Gen m):
  ∑ j:InfinitePlace p.E,j.mult*Real.log ‖g.arch j‖ = m*Real.log p.q:=by
 have e : ∏ j:InfinitePlace p.E, ‖g.arch j‖ ^ j.mult=(p.q:ℝ)^m:=by
  simp only [Gen.arch,embed_norm]
  have h:=InfinitePlace.prod_eq_abs_norm (g.val:p.E)
  apply h.trans
  rw [← Nat.cast_pow,q, ← map_pow,Ideal.span_singleton_pow,
   ← Ideal.span_singleton_eq_span_singleton.mpr g.assoc,Ideal.absNorm_span_singleton,
   ← Algebra.coe_norm_int]
  push_cast
  rw [Nat.cast_natAbs,Int.cast_abs]
 rw [← Real.log_pow, ← e,Real.log_prod (by
  intro j _
  exact pow_ne_zero _ (norm_ne_zero_iff.mpr (g.arch_ne j)))]
 simp only [Real.log_pow]
open NumberField.Units NumberField.Units.dirichletUnitTheorem
open scoped Classical in
private lemma net (E:Type) [Field E] [NumberField E]:
  ∃ R:ℝ,0<R ∧ ∀ x:InfinitePlace E → ℝ, ∃ u:(𝓞 E)ˣ,
   ∀ j:InfinitePlace E,j≠w₀ →
    |j.mult*Real.log (j u)+x j| ≤ R:=by
 let b:=(basisUnitLattice E).ofZLatticeBasis ℝ
 obtain ⟨R,r,H⟩:=(ZSpan.fundamentalDomain_isBounded b).exists_pos_norm_le
 refine ⟨R,r,fun x => ?_⟩
 let y:logSpace E:=fun j => x j
 obtain ⟨⟨z,zmem⟩,hz⟩:=(ZSpan.exist_unique_vadd_mem_fundamentalDomain b y).exists
 change z+y∈_ at hz
 unfold b at zmem
 rw [Module.Basis.ofZLatticeBasis_span] at zmem
 obtain ⟨u,_,rfl⟩:=zmem
 exact ⟨u.toMul,fun j hj => (norm_le_pi_norm (logEmbedding E u+y) ⟨j,hj⟩).trans (H _ hz)⟩
private lemma fill_hole {ι:Type} [Fintype ι] (i:ι)
  {R q:ℝ} (r:0<R) (h:0<q) (f:ι → ℝ)
  (off : ∀ j,j≠i → |f j| ≤ R)
  (tot : |∑ j,f j| ≤ q) (j) : |f j| ≤ R+q+Fintype.card ι*R:=by
 classical
 by_cases hi:j=i
 · subst j
   let s:=Finset.univ.erase i
   calc
    _ = |(∑ j,f j) - ∑ j∈s,f j| := by
      rw [Finset.sum_erase_eq_sub (h:=Finset.mem_univ i),sub_sub_cancel]
    _≤q+s.card*R:=by
      refine (abs_sub _ _).trans (add_le_add tot ((Finset.abs_sum_le_sum_abs ..).trans ?_))
      simpa only [Finset.sum_const,nsmul_eq_mul] using Finset.sum_le_sum (s:=s)
       (fun j hj => off j (Finset.mem_erase.mp hj).1)
    _≤_:=add_le_add (le_add_of_nonneg_left r.le)
       (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr s.card_le_univ) r.le)
 · exact (off j hi).trans (by rw [add_assoc]; exact le_add_of_nonneg_right (by positivity))
instance (p:Radix):Nonempty p.Balancer:=by
 classical
 obtain ⟨R,r,unit⟩:=net p.E
 let A:=R+Real.log p.q+Fintype.card (InfinitePlace p.E)*R
 have hA:0<A:=by unfold A; have:=p.log_pos; positivity
 have get (m:ℕ) (U:InfinitePlace p.E → ℝ):
   ∃ g:p.Gen m, |(∑ j:InfinitePlace p.E,j.mult*U j)-m*Real.log p.q|
    ≤ Real.log p.q → ∀ j,
    ‖g.arch j‖ ≤ Real.exp A*Real.exp (U j) ∧
    ‖g.arch j‖⁻¹≤Real.exp A*Real.exp (- U j):=by
  let g₀:=p.standard m
  obtain ⟨u,hu⟩:=unit (fun j => j.mult*(Real.log ‖g₀.arch j‖ - U j))
  let g:p.Gen m:=⟨g₀.val*u,Associated.symm ⟨u,rfl⟩⟩
  refine ⟨g,fun hc => ?_⟩
  let f:=fun j:InfinitePlace p.E => j.mult*(Real.log ‖g.arch j‖ - U j)
  have off (j) (hj:j≠w₀) : |f j| ≤ R:=by
   have e : ‖g.arch j‖ = ‖g₀.arch j‖ * j u:=by
    rw [Gen.arch,Gen.arch,show g.val=g₀.val*u from rfl,map_mul,
     Pi.mul_apply,norm_mul,embed_norm (u:𝓞 p.E)]
   unfold f
   rw [e,Real.log_mul (norm_ne_zero_iff.mpr (g₀.arch_ne j)) (pos_at_place u j).ne', add_comm (Real.log ‖g₀.arch j‖),add_sub_assoc,mul_add]

   exact hu j hj
  have tot : |∑ j,f j| ≤ Real.log p.q:=by
   simp only [f,mul_sub,Finset.sum_sub_distrib,g.log_sum,abs_sub_comm (_*_)]
   exact hc
  intro j
  have hf : |f j| ≤ A:=fill_hole w₀ r p.log_pos f off tot j
  unfold f at hf
  rw [abs_mul,Nat.abs_cast] at hf
  have hm:(1:ℝ)≤j.mult:=by exact_mod_cast j.mult_pos
  obtain ⟨lo,hi⟩:=abs_le.mp ((le_mul_of_one_le_left (abs_nonneg _) hm).trans hf)
  have hp:=norm_pos_iff.mpr (g.arch_ne j)
  rw [← Real.exp_add, ← Real.exp_add, ← Real.log_le_iff_le_exp hp,
   ← Real.log_le_iff_le_exp (inv_pos.mpr hp),Real.log_inv]
  exact ⟨by linarith,by linarith⟩
 choose g hg using get
 exact ⟨Real.exp A,Real.one_le_exp hA.le,g,hg⟩
def balancer (p:Radix):p.Balancer:=Classical.ofNonempty
end Radix
namespace Plan
variable (p:Plan)
def slack:=p.balancer.C^2
lemma slack_ge:1≤p.slack:=by
 exact one_le_pow₀ p.balancer.C_ge
open scoped Classical in
def focus (m:ℕ):p.Gen m:=
 p.balancer.gen m fun j =>
  if j=p.star then (m:ℝ)/p.d*Real.log p.q else 0
private lemma cpos:0<p.balancer.C:=zero_lt_one.trans_le p.balancer.C_ge
private lemma c_le:p.balancer.C≤p.slack:=le_self_pow₀ p.balancer.C_ge (by decide)
open scoped Classical in
private lemma focus_est (m:ℕ) (j:InfinitePlace p.E):
  let H:=if j=p.star then (m:ℝ)/p.d*Real.log p.q else 0
  0 ≤ H ∧ H ≤ m * Real.log p.q ∧
   ‖(p.focus m).arch j‖ ≤ p.balancer.C*Real.exp H ∧
   ‖(p.focus m).arch j‖⁻¹≤p.balancer.C*Real.exp (-H):=by
 have hd:0<p.d:=zero_lt_one.trans_le p.d_ge
 have hq:=p.log_pos
 dsimp only
 refine ⟨by split <;> positivity, ?_,p.balancer.bounds m _ ?_ j⟩
 · split
   · exact mul_le_mul_of_nonneg_right (div_le_self (Nat.cast_nonneg _) p.d_ge) hq.le
   · positivity
 · simp only [mul_ite,mul_zero,Finset.sum_ite_eq',Finset.mem_univ, ↓reduceIte]
   rw [← d, ← mul_assoc,mul_div_cancel₀ _ hd.ne',sub_self,abs_zero]
   exact hq.le
private lemma focus_inv (m) : ‖(p.focus m).arch⁻¹‖ ≤ p.slack:=by
 classical
 suffices h : ‖(p.focus m).arch⁻¹‖ ≤ p.balancer.C from h.trans p.c_le
 rw [pi_norm_le_iff_of_nonneg p.cpos.le]
 intro j
 rw [Pi.inv_apply,norm_inv]
 obtain ⟨h,-,-,g⟩:=p.focus_est m j
 exact g.trans (mul_le_of_le_one_right p.cpos.le
  (Real.exp_le_one_iff.mpr (neg_nonpos.mpr h)))
open scoped Classical in
private lemma focus_div (m l:ℕ) (j):
  ‖(p.focus (m+l)).arch j/(p.focus m).arch j‖ ≤
   p.slack*Real.exp (if j=p.star then (l:ℝ)/p.d*Real.log p.q else 0):=by
 rw [norm_div,div_eq_mul_inv]
 obtain ⟨-,-,f,-⟩:=p.focus_est (m+l) j
 obtain ⟨-,-,-,g⟩:=p.focus_est m j
 apply (mul_le_mul f g (by positivity) (by have:=p.cpos; positivity)).trans
 rw [mul_mul_mul_comm, ← sq, ← Real.exp_add, ← slack,Nat.cast_add]
 split
 · rw [add_div,add_mul,add_comm (_*_),add_neg_cancel_right]
 · rw [neg_zero,add_zero]
variable (n:ℕ)
def main:p.Gen (p.b n):=p.focus _
def rowGen (i):p.Gen (p.tail n i):=p.focus _
def lowGen:p.Gen (p.low n):=
 (p.main n).mul (p.balancer.gen _ fun j => p.κ j*Real.log (p.X n))
def speed:p.Gen (p.s n):=
 p.balancer.gen _ fun _ => p.K * Real.log (p.X n)
def unit:Arch p.E:=(p.speed n).arch/(p.main n).arch
lemma unit_ne (j):p.unit n j≠0:=by
 exact div_ne_zero ((p.speed n).arch_ne j) ((p.main n).arch_ne j)
private lemma main_bound : ‖(p.main n).arch‖ ≤ p.balancer.C*p.X n:=by
 classical
 rw [pi_norm_le_iff_of_nonneg (mul_nonneg p.cpos.le (p.X_pos n).le)]
 intro j
 obtain ⟨-,h,f,-⟩:=p.focus_est (p.b n) j
 apply f.trans
 apply mul_le_mul_of_nonneg_left _ p.cpos.le
 apply (Real.exp_le_exp.mpr h).trans
 rw [Real.exp_nat_mul,Real.exp_log (zero_lt_one.trans p.one_lt_real)]
 exact p.pow_b_le n
lemma main_le : ‖(p.main n).arch‖ ≤ p.slack*p.X n:=by
 exact (p.main_bound n).trans (mul_le_mul_of_nonneg_right p.c_le (p.X_pos n).le)
lemma main_inv : ‖(p.main n).arch⁻¹‖ ≤ p.slack:=by
 exact p.focus_inv _
lemma row_inv (i) : ‖(p.rowGen n i).arch⁻¹‖ ≤ p.slack:=by
 exact p.focus_inv _
lemma main_row (i):
  ‖(p.main n).arch/(p.rowGen n i).arch‖ ≤ p.slack*p.fee n i:=by
 classical
 have hs:=zero_le_one.trans p.slack_ge
 rw [pi_norm_le_iff_of_nonneg (mul_nonneg hs (zero_le_one.trans (p.fee_ge n i)))]
 intro j
 have h:=p.focus_div (p.tail n i) (p.e n i) j
 rw [tail_add] at h
 apply h.trans
 apply mul_le_mul_of_nonneg_left _ hs
 split
 · rw [fee,Real.rpow_def_of_pos (zero_lt_one.trans p.one_lt_real),mul_comm]
 · rw [Real.exp_zero]
   exact p.fee_ge n i
lemma main_row_off (i) {j} (hj:j≠p.star):
  ‖(p.main n).arch j/(p.rowGen n i).arch j‖ ≤ p.slack:=by
 classical
 have h:=p.focus_div (p.tail n i) (p.e n i) j
 rw [tail_add,ite_eq_right hj,Real.exp_zero,mul_one] at h
 exact h
private lemma gen_X_inv (d:ℝ) (hd:0≤d)
  (t:InfinitePlace p.E → ℝ)
  (e : ∑ j:InfinitePlace p.E,j.mult*t j=d) (j):
  ‖(p.balancer.gen ⌊d*p.score n⌋₊ (fun j => t j*Real.log (p.X n))).arch j‖⁻¹ ≤
   p.balancer.C*p.X n^(-t j):=by
 rw [Real.rpow_def_of_pos (p.X_pos n),mul_neg,mul_comm (Real.log _)]
 refine (p.balancer.bounds _ _ ?_ j).2
 simp only [← mul_assoc, ← Finset.sum_mul,e]
 rw [← p.score_mul, ← mul_assoc, ← sub_mul,abs_mul,abs_of_pos p.log_pos,
  abs_of_nonneg (sub_nonneg.mpr (Nat.floor_le (mul_nonneg hd (p.score_pos n).le)))]
 exact mul_le_of_le_one_left p.log_pos.le (by linarith [Nat.lt_floor_add_one (d*p.score n)])
private lemma speed_bound:
  ‖(p.speed n).arch⁻¹‖ ≤ p.balancer.C*p.X n^(-p.K):=by
 rw [pi_norm_le_iff_of_nonneg (mul_nonneg p.cpos.le (Real.rpow_nonneg (p.X_pos n).le _))]
 intro j
 rw [Pi.inv_apply,norm_inv]
 refine p.gen_X_inv n ((deg p.E:ℝ)*p.K)
  (mul_nonneg (Nat.cast_nonneg _) (by linarith [p.K_ge])) (fun _ => p.K) ?_ j
 rw [deg, ← InfinitePlace.sum_mult_eq,Nat.cast_sum,Finset.sum_mul]
lemma main_low (j):
  ‖(p.main n).arch j/(p.lowGen n).arch j‖ ≤
   p.slack*p.X n^(-p.κ j):=by
 let g:=p.balancer.gen ⌊p.kappa*p.score n⌋₊ (fun j => p.κ j*Real.log (p.X n))
 have hg : ‖g.arch j‖⁻¹≤p.balancer.C*p.X n^(-p.κ j):=
  p.gen_X_inv n p.kappa p.kappa_pos.le p.κ rfl j
 have e:(p.lowGen n).arch=(p.main n).arch*g.arch:=map_mul embed _ _
 rw [e,Pi.mul_apply, ← div_div,div_self ((p.main n).arch_ne j),
  one_div,norm_inv]
 exact hg.trans (mul_le_mul_of_nonneg_right p.c_le (Real.rpow_nonneg (p.X_pos n).le _))
lemma speed_inv : ‖(p.speed n).arch⁻¹‖ ≤ p.slack*p.X n^(-p.K):=by
 exact (p.speed_bound n).trans (mul_le_mul_of_nonneg_right p.c_le
  (Real.rpow_nonneg (p.X_pos n).le _))
lemma unit_inv : ‖(p.unit n)⁻¹‖ ≤ p.slack*p.X n^(1-p.K):=by
 rw [unit,inv_div,div_eq_mul_inv]
 refine (norm_mul_le _ _).trans ((mul_le_mul (p.main_bound n) (p.speed_bound n)
  (norm_nonneg _) (mul_nonneg p.cpos.le (p.X_pos n).le)).trans ?_)
 rw [mul_mul_mul_comm,sub_eq_add_neg,Real.rpow_add (p.X_pos n),
  Real.rpow_one,slack,sq]
def radius:=p.B n^(1000*p.u)
def cap:=(box p.E (p.radius n)).card^(2*p.u)*p.q^p.loss
lemma radius_ge:1≤p.radius n:=by
 exact one_le_pow₀ (p.one_le_B n)
lemma box_pos:0<(box p.E (p.radius n)).card:=by
 exact Finset.card_pos.mpr ⟨0,mem_box.mpr (by
  rw [map_zero,norm_zero]
  exact zero_le_one.trans (p.radius_ge n))⟩
lemma box_le_cap:(box p.E (p.radius n)).card≤p.cap n:=by
 exact (le_self_pow₀ (p.box_pos n) (mul_ne_zero (by decide) p.u_pos.ne')).trans
  (Nat.le_mul_of_pos_right _ (pow_pos (NeZero.pos p.q) _))
lemma cap_pos:0<p.cap n:=by
 exact (p.box_pos n).trans_le (p.box_le_cap n)
lemma cap_small:
  Tendsto (fun n => Real.log (p.cap n)/(Real.log p.q*p.score n))
   atTop (𝓝 0):=by
 simp only [mul_comm (Real.log _),score_mul]
 let d:ℕ:=2*p.u
 let k:ℕ:=1000*p.u
 have h:=(((Real.tendsto_log_atTop.comp p.X_tendsto).const_div_atTop
  (Real.log (apron p.E))).add (p.slow.const_mul (k:ℝ))).const_mul (deg p.E:ℝ)
 have H:=(h.const_mul (d:ℝ)).add ((Real.tendsto_log_atTop.comp p.X_tendsto).const_div_atTop
  (p.loss*Real.log p.q))
 simp only [Function.comp_apply,mul_zero,add_zero] at H
 apply squeeze_zero _ _ H
 · intro n
   exact div_nonneg (Real.log_nonneg (by exact_mod_cast p.cap_pos n)) (p.log_X_pos n).le
 intro n
 simp only [← mul_div_assoc, ← add_div]
 apply div_le_div_of_nonneg_right _ (p.log_X_pos n).le
 have ha:0<apron p.E:=by linarith [apron_ge p.E]
 have hb:=p.B_pos n
 have hq:=zero_lt_one.trans p.one_lt_real
 rw [← Real.log_pow, ← Real.log_mul ha.ne' (pow_pos hb _).ne',
   ← Real.log_pow, ← Real.log_pow, ← Real.log_pow,
   ← Real.log_mul (by positivity) (by positivity)]
 apply Real.log_le_log (Nat.cast_pos.mpr (p.cap_pos n))
 rw [cap,Nat.cast_mul,Nat.cast_pow,Nat.cast_pow]
 gcongr
 exact box_card _ (p.radius_ge n)
structure Good:Prop where
 B:100≤p.B n
 apron:Arch.apron p.E≤p.B n
 r:p.r≤p.B n
 u:p.u≤p.B n
 mb : ‖(p.main n).arch⁻¹‖ ≤ p.B n
 rb (i) : ‖(p.rowGen n i).arch⁻¹‖ ≤ p.B n
 unit : ‖(p.unit n)⁻¹‖ ≤ 1
lemma eventually_good : ∀ᶠ n in atTop,p.Good n:=by
 have lim:Tendsto (fun n => p.slack*p.X n^(1-p.K)) atTop (𝓝 0):=by
  have:=zero_lt_one.trans_le p.slack_ge
  refine Speed.Rate.tendsto_zero p.scale
   ((Speed.Rate.const p.scale this).mul ((Speed.Rate.fast p.scale).rpow (1-p.K))) (Or.inl ?_)
  linarith only [p.K_ge]
 filter_upwards [p.B_tendsto.eventually (eventually_ge_atTop 100),
  p.B_tendsto.eventually (eventually_ge_atTop (apron p.E)),
  p.B_tendsto.eventually (eventually_ge_atTop (p.r:ℝ)),
  p.B_tendsto.eventually (eventually_ge_atTop (p.u:ℝ)),
  p.B_tendsto.eventually (eventually_ge_atTop p.slack),
  lim.eventually (ge_mem_nhds zero_lt_one)] with n B ap r u hs hu
 exact ⟨B,ap,r,u,(p.main_inv n).trans hs,
  fun i => (p.row_inv n i).trans hs,(p.unit_inv n).trans hu⟩
end Plan
end CurveBSD.BSD.P7
end
section
open Filter
namespace CurveBSD.BSD.P7
open NumberField
open Filter Topology Arch
structure Bip (I J Y Z:Type) [Fintype Y] [Fintype Z] (δ:ℝ) where
 μ:I×Y → ℝ
 f:I×Y → J×Z → ℝ
 μ_pos : ∀ y,0<μ y
 μ_sum : ∀ i, ∑ y,μ (i,y)=1
 f_nonneg : ∀ y z,0≤f y z
 f_le : ∀ y z,f y z≤δ
 outgoing : ∀ i j, ∑ y,μ (i,y) * |∑ z,f (i,y) (j,z)-1| ≤ δ
structure Source (p:Plan) (n:ℕ) (Y:Type) where
 col:Fin p.N×Y → Fin p.r → p.W (p.M n)
 pick:Fin p.N×Y → Fin p.r → p.W (p.M n)
 pick_dot : ∀ y,pick y ⬝ᵥ col y=1
 wt:Fin p.N×Y → Fin p.u → Arch p.E
 wt_le : ∀ y i, ‖wt y i‖ ≤ p.B n
variable {p:Plan} {n:ℕ} {Y Z:Type}
structure Spread (col:Fin p.N×Y → Fin p.r → (p.W (p.M n))) where
 aug:Fin p.N×Y → Fin p.u → (p.W (p.b n))
 D:((Fin p.r → (p.W (p.b n)))×(Fin p.u → (p.W (p.b n)))) →ₗ[(p.W (p.b n))] (Fin p.N → (p.W (p.b n)))
 D_surj : ∀ i:Fin p.N, ∃ x,D x=Pi.single i (p.t (p.b n)^p.trim n)
 k:Fin p.N×Y → Fin p.N → (p.W (p.b n))
 D_aug : ∀ y,D (p.red (p.b_le_M n)∘col y,aug y)=(p.t (p.b n)^p.trim n)•k y
 parity : ∀ y j,p.t (p.b n)∣k y j-(if j=y.1 then 1 else 0)
variable [Fintype Y] [Fintype Z]
structure Near (s:Source p n Y) (g:Bip (Fin p.N) (Fin p.r) Y Z (p.nearErr n)) where
 spread:Spread s.col
 row:Fin p.r×Z → Fin p.r → (p.W (p.M n))
 parity : ∀ z j,p.t (p.M n)∣row z j-(if j=z.1 then 1 else 0)
 near : ∀ y z,0<g.f y z →
  ∃ t, ‖embed t*(p.main n).arch/(p.lowGen n).arch‖ ≤ 1 ∧
   row z ⬝ᵥ s.col y=p.wd _ t
 A:Z → Matrix (Fin p.u) (Fin p.u) (Arch p.E)
 bound : ∀ z i j, ‖A z i j‖ ≤ p.sh n
 change:Z → (Fin p.u → (p.W (p.b n))) →ₗ[(p.W (p.b n))] (Fin p.u → (p.W (p.b n)))
 shear : ∀ y z,0<g.f y (0,z) →
  ∃ v:Fin p.u → 𝓞 p.E,change z (p.wd _∘v)=spread.aug y ∧
   ∀ i, ‖((A z i) ⬝ᵥ (s.wt y)-embed (v i))*(p.main n).arch‖ ≤ 1
structure Far (s:Source p n Y) (g:Bip (Fin p.N) (Fin 2) Y Z (p.farErr n)) where
 Phase:Type
 [fintype:Fintype Phase]
 per:Phase → Fin p.N×Y → 𝓞 p.E
 per_le : ∀ y, ∑ a, ‖embed (per a y)/p.unit n‖ ≤ 1
 ω:Fin p.u → Z → Fin p.N×Y → Arch p.E
 span : ∀ i z,ω i z∈Submodule.span ℝ
  ((fun a y => embed (per a y)/p.unit n) ''
   {a | ∃ row, ∀ y,0<g.f y (0,z) →
    row ⬝ᵥ s.col y=p.wd _ (per a y)})
 ω_le : ∀ i z y, ‖ω i z y‖ ≤ p.vel n
 kick : ∀ i,0<p.e n i → ∀ y,
  ‖(∑ z,g.f y (0,z)•ω i z y) -
   s.wt y i*(p.main n).arch/(p.rowGen n i).arch‖ ≤ p.B n
noncomputable instance projection57L89p1:BsdAux.TypeOf (@Far.fintype) := @Far.fintype
end CurveBSD.BSD.P7
end
end
namespace CurveBSD.BSD.P7
open BSD.SharedCat
noncomputable def codim {X:Type*} [Lattice X] [BoundedOrder X] [MetricSpace X]
  [LengthLattice X] (x:X):ℝ:=
 size (⊤:X)-size x
variable {I J Y Z:Type} [Fintype Y] [Fintype Z] {δ:ℝ}
structure Diagram (g:Bip I J Y Z δ) (X:Type*)
  [Lattice X] [BoundedOrder X] [MetricSpace X] [LengthLattice X] where
 S:I×Y → X
 T:J×Z → X
 E:I×Y → J×Z → X
 size_top:size (⊤:X)=1
 S_le_E (y z):S y≤E y z
 T_le_E (y z):T z≤E y z
 inf_S (i):(Finset.univ.inf fun y => S (i,y))=⊥
 inf_T (j):(Finset.univ.inf fun z => T (j,z))=⊥
 le_S (y):g.μ y≤codim (S y)
 S_le (y):codim (S y)≤g.μ y*(1+δ)
 sum_T_le (j) : ∑ z,codim (T (j,z))≤1+δ
 codim_E (y z):codim (E y z)=g.μ y*g.f y z
 erasure (y) (s:Finset (J×Z)):
  codim (S y)-codim (s.inf (E y))≤g.μ y*(max (1 - ∑ z∈s,g.f y z) 0+δ)
end CurveBSD.BSD.P7
