import Conjectures.Bsd.ClosureErVerbatimHxArchiveW28Reserve.V026A
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2 -/
namespace OAI.NumberTheory.RankCircuits
open NSA.Pin21 hiding im ad ask
open NSA.Pin25
open NSA (Hy Arr ProdObj)
open OAI_S2Pin.NumberTheory.RankCircuits.Growth renaming Much→PMuch
noncomputable section
private abbrev sr25:=ad sx Igneous.rack
private abbrev se25 (E:EC.Env):=ad sr25 (Igneous.job E)
namespace Ramp
open NSA Growth ScaleSeq
private lemma costScale {x g:Hy ℝ} (p:0≤x) (e:x≤g):Grow g x 1:=
 ⟨1,by rw[abs_of_nonneg p,pow_one,abs_one,mul_one];exact e.trans ((le_abs_self g).trans (le_max_right _ _))⟩
private lemma qG {i j:ℕ} (e:i≤j):Grow (Q j) (Q i) 1:=
 costScale (Q_pos i).le (Q_strictMono.monotone e)
private lemma gp {g x:Hy ℝ} (a:Grow g x 1) (n:ℕ):Grow g (x^n) 1:=by
 simpa only[one_pow] using a.pow n
private lemma gm {g x y:Hy ℝ} (a:Grow g x 1) (b:Grow g y 1):Grow g (x*y) 1:=by
 simpa only[one_mul] using a.mul b
private lemma gd {g x y:Hy ℝ} (p:Grow g x 1) (h:Much g 1 y):Much 2 x y:=
 λ q=>p.trans_much h q.weaken
private lemma gn {g:Hy ℝ} (n:ℕ):Grow g n 1:=by
 simpa only[nsmul_eq_mul,mul_one] using Grow.nsmul (g:=g) 1 n
private lemma gl {g:Hy ℝ}:Grow g (hlog 2) 1:=
 Grow.of_abs_le (by rw[abs_one,abs_of_nonneg ((by norm_num:(0:Hy ℝ)≤1/2).trans hlog_two.1)];exact hlog_two.2)
end Ramp
namespace Harp
open NSA Growth ScaleSeq Igneous Matrix MatTrop NSA.ShelfModel NSA.Transfer NSA.Transfer.Prog
section
variable {Γ:Type*} {C:Context Γ} {S:Obj} [HIdx S] {s:Γ→Type}
private lemma fi25 (h:Val C S s) (f:∀ t,Fintype (s t)):
   Val C (idxFin (I:=S)) (a:=fun t=>Fintype (s t)) f:=by
 constructor
 intro j p w
 obtain ⟨x,hx⟩:=(rep_FintObj (h.get w)).exists_represented (fun i=>f (p i))
 have e:x=idxFin (I:=S):=congrArg (@HIdx.idxFin S) (Subsingleton.elim (α:=HIdx S) ⟨x,idxDec⟩ inferInstance)
 exact e ▸ hx
private lemma de25 (h:Val C S s) (f:∀ t,DecidableEq (s t)):
   Val C (idxDec (I:=S)) (a:=fun t=>DecidableEq (s t)) f:=by
 constructor
 intro j p w
 obtain ⟨x,hx⟩:=(rep_DecEqObj (h.get w)).exists_represented (fun i=>f (p i))
 have e:x=idxDec (I:=S):=congrArg (@HIdx.idxDec S) (Subsingleton.elim (α:=HIdx S) ⟨idxFin,x⟩ inferInstance)
 exact e ▸ hx
end
private lemma bi25:Val sr25 Bit (fun t=>t.2.Bit):=(im sr25 Bit).val
private lemma bf25:Val sr25 (idxFin (I:=Bit)) (a:=fun t=>Fintype t.2.Bit) (fun _=>inferInstance):=fi25 bi25 _
private lemma bd25:Val sr25 (idxDec (I:=Bit)) (a:=fun t=>DecidableEq t.2.Bit) (fun _=>inferInstance):=de25 bi25 _
private lemma mi25:Val sr25 Marker (fun t=>t.2.Marker):=(im sr25 Marker).val
private lemma mf25:Val sr25 (idxFin (I:=Marker)) (a:=fun t=>Fintype t.2.Marker) (fun _=>inferInstance):=fi25 mi25 _
private lemma md25:Val sr25 (idxDec (I:=Marker)) (a:=fun t=>DecidableEq t.2.Marker) (fun _=>inferInstance):=de25 mi25 _
private lemma ci25:Val sr25 Col (fun t=>t.2.Col):=(im sr25 Col).val
private lemma cf25:Val sr25 (idxFin (I:=Col)) (a:=fun t=>Fintype t.2.Col) (fun _=>inferInstance):=fi25 ci25 _
private lemma cd25:Val sr25 (idxDec (I:=Col)) (a:=fun t=>DecidableEq t.2.Col) (fun _=>inferInstance):=de25 ci25 _
namespace Stencil
private lemma high {x y:Hy ℝ} (p:0< y) (h:Much x 1 y):x≤y:=by
 have a:=((Grow.scale_self x).trans_much h).abs_lt.le
 rw[abs_of_pos (scale_pos _),abs_of_pos p] at a
 exact (le_abs_self _).trans ((le_max_right ..).trans a)
end Stencil
end Harp
-- OAI.NumberTheory.RankCircuits.Archive.Clones
namespace Square.NF
open NSA
def ditto (k:NF) (S:Obj.{0}) {I:Obj.{0}} (A:k.mat I I):
  k.mat (ProdObj S I) (ProdObj S I):=
 k.bundle (iconst S A)
variable {k:NF} {S I J:Obj.{0}}
structure Clones [HFinite I] [HFinite J] (F:k.mat I I→k.mat J J):Prop where
 one:F 1=1
 add (A B):F (A+B)=F A+F B
 mul (A B):F (A*B)=F A*F B
 smul (c:k.K) (A):F (c•A)=c•F A
 entry (A) (i j:J):(F A) i j=0∨ ∃ a b:I,(F A) i j=A a b
 ht (A):k.ht (F A)≤k.ht A
set_option maxHeartbeats 420000 in
lemma clones_ditto (k:NF) (S I:Obj.{0}) [s:HFinite S] [i:HFinite I]:
   Clones (k.ditto S (I:=I)) where
 one:=by
   refine (ask (ad (ad (ad sx k) S) I) _).use ?_;rintro ⟨⟨⟨_,k⟩,S⟩,I⟩
   classical
   convert Pas.bundle_one (S:=S)
 add a b:=by refine (ask (ad (ad (ad (ad (ad sx k) S) I) a) b) _).use ?_;rintro ⟨⟨⟨⟨⟨_,k⟩,S⟩,I⟩,a⟩,b⟩;exact Pas.bundle_add ..
 mul a b:=by
   refine (ask ((ask ((ask (ad (ad (ad (ad (ad sx k) S) I) a) b) (IsHFinite S)).keep s.out) (IsHFinite I)).keep i.out) _).use ?_;rintro ⟨⟨⟨⟨⟨⟨⟨_,k⟩,S⟩,I⟩,a⟩,b⟩,fS⟩,fI⟩;letI:Finite S:=fS;letI:Finite I:=fI
   let:=Fintype.ofFinite S;let:=Fintype.ofFinite I
   convert Pas.bundle_mul (λ _:S=>a) (λ _=>b)
 smul a b:=by
   refine (ask (ad (ad (ad (ad (ad sx k) S) I) a) b) _).use ?_;rintro ⟨⟨⟨⟨⟨_,k⟩,S⟩,I⟩,a⟩,b⟩
   exact Pas.bundle_map (λ _:S=>b) (a•·) (smul_zero a)
 entry a u v:=by
   revert u v;refine (ask (ad (ad (ad (ad sx k) S) I) a) _).use ?_;rintro ⟨⟨⟨⟨_,k⟩,S⟩,I⟩,a⟩ u v;classical
   have h:=Pas.bundle_apply (λ _:S=>a) u v
   split at h
   · exact Or.inr ⟨u.2,v.2,h⟩
   · exact Or.inl h
 ht a:=by
   refine (show IsHFinite S→IsHFinite I→_ from ?_) s.out i.out
   refine (ask (ad (ad (ad (ad sx k) S) I) a) _).use ?_
   rintro ⟨⟨⟨⟨_,k⟩,S⟩,I⟩,a⟩ fS fI;letI:Finite S:=fS;letI:Finite I:=fI
   exact Pas.rowHt_bundle (A:=fun _:S=>a) (rowHt_nonneg a) (fun _=>le_rfl)
lemma clones_strand (k:NF) (S I:Obj.{0}) [s:HFinite S] [i:HFinite I]:
   Clones (k.strand I (S:=S)) where
 one:=k.strand_one _
 add:=k.strand_add _
 mul:=k.strand_mul _
 smul a b:=by
   refine (ask (ad (ad (ad (ad (ad sx k) S) I) a) b) _).use ?_;rintro ⟨⟨⟨⟨⟨_,k⟩,S⟩,I⟩,a⟩,b⟩
   exact Pas.strand_map I b (a•·) (smul_zero a)
 entry a u v:=by
   revert u v;refine (ask (ad (ad (ad (ad sx k) S) I) a) _).use ?_;rintro ⟨⟨⟨⟨_,k⟩,S⟩,I⟩,a⟩ u v;classical
   have h:=Pas.strand_apply a u v
   split at h
   · exact Or.inr ⟨u.1,v.1,h⟩
   · exact Or.inl h
 ht a:=by
   refine (ask ((ask ((ask (ad (ad (ad (ad sx k) S) I) a) (IsHFinite S)).keep s.out) (IsHFinite I)).keep i.out) _).use ?_;rintro ⟨⟨⟨⟨⟨⟨_,k⟩,S⟩,I⟩,a⟩,fS⟩,fI⟩;letI:Finite S:=fS;letI:Finite I:=fI
   exact Pas.rowHt_strand ..
variable [i:HFinite I] [j:HFinite J]
variable {F:k.mat I I→k.mat J J}
lemma Clones.comp [HFinite S] {G:k.mat J J→k.mat S S}
   (hh:Clones G) (h:Clones F):
   Clones (λ A=>G (F A)) where
 one:=by rw [h.one,hh.one]
 add _ _:=by rw [h.add,hh.add]
 mul _ _:=by rw [h.mul,hh.mul]
 smul _ _:=by rw [h.smul,hh.smul]
 entry A u v:=by
   rcases hh.entry (F A) u v with g | ⟨b,c,e⟩
   · exact Or.inl g
   · rw [e];exact h.entry A b c
 ht _:=(hh.ht _).trans (h.ht _)
open NSA.Transfer NSA.ShelfModel
private lemma zscale (A:k.mat I I):(0:k.K)•A=0:=by
 refine (ask (ad (ad (ad sx k) I) A) _).use ?_;rintro ⟨⟨⟨_,k⟩,I⟩,A⟩;exact zero_smul ..
private lemma matrixNegEq (A B:k.mat I I):B+A=0↔B= -A:=by
 refine (ask (ad (ad (ad (ad sx k) I) A) B) _).use ?_;rintro ⟨⟨⟨⟨_,k⟩,I⟩,A⟩,B⟩;exact add_eq_zero_iff_eq_neg
lemma Clones.zero (h:Clones F):F 0=0:=by
 have e:=h.smul (0:k.K) 0
 rw [zscale] at e
 exact e.trans (zscale _)
lemma Clones.neg (h:Clones F) (A):F (-A)= - F A:=by
 have e:=h.add (-A) A
 rw [(matrixNegEq A (-A)).mpr rfl,h.zero] at e
 exact (matrixNegEq _ _).mp e.symm
lemma Clones.scalar (h:Clones F) (c:k.K):
  F (NF.scalar I c)=NF.scalar J c:=by
 rw [NF.scalar,h.smul,h.one]
 rfl
private lemma ok25 (a:k.mat I I):OK a↔∀ x y:I,Whole (a x y):=by
 exact (ask (ad (ad (ad sx k) I) a) _).use fun _=>Iff.rfl
lemma Clones.ok (h:Clones F) {A} (ha:OK A):OK (F A):=by
 rw [ok25] at ha ⊢
 intro x y
 rcases h.entry A x y with e|⟨a,b,e⟩
 · rw [e];exact (ask (ad sx k) _).use fun _=>isIntegral_zero
 · rw [e];exact ha a b
open NSA.Transfer NSA.ShelfModel
private lemma full_criterion (A:k.mat I I):
  Full A↔ ∃ B:k.mat I I,A*B=1∧B*A=1:=by
 classical
 have ⟨j,a,b,h,l⟩:=pair_rep_hy k I
 have ⟨r,_,e⟩:=reindex_of_eventually ((rep_finite l).mp i.out)
 have ⟨s,x,t⟩:=(rep_mat (h.reidx r) (l.reidx r) (l.reidx r)).exists_rep A
 have u:=(h.reidx r).reidx s
 have v:=(l.reidx r).reidx s
 let d w:=e (s w)
 let f (w):=Fintype.ofFinite (b (r (s w)))
 have q:=rep_matrixOne u v
 refine (rep_fullCore u v t i.out d).trans ?_
 symm
 have z: ∀ w,Function.Injective (x w).mulVec↔
   ∃ B,x w*B=1∧B*x w=1:=by
  intro w
  rw [Matrix.mulVec_injective_iff_isUnit,isUnit_iff_exists]
 simp_rw [z]
 refine tr_ex _ _ _ _ (rep_mat u v v) ?_
 intro B p y g
 have a' :=u.reidx p
 have b' :=v.reidx p
 exact tr_and _ _ _ _ ((rep_mmul a' b' b' b' (t.reidx p) g i.out (λ w=>d (p w))).eq_iff (q.reidx p))
  ((rep_mmul a' b' b' b' g (t.reidx p) i.out (λ w=>d (p w))).eq_iff (q.reidx p))
lemma Clones.full (h:Clones F) {A} (ha:Full A):Full (F A):=by
 have ⟨B,e,e'⟩:=(full_criterion A).mp ha
 exact (full_criterion _).mpr ⟨F B,by rw [← h.mul,e,h.one],by rw [← h.mul,e',h.one]⟩
def passes {I J:Obj.{0}} (A:k.mat I I) (B:k.mat J J):=
 (NSA.Pin21.pred (ad (ad (ad (ad (ad sx k) I) J) A) B) (by rintro ⟨⟨⟨⟨⟨_,k⟩,I⟩,J⟩,A⟩,B⟩;exact ∀ d c,Clear A d c→Clear B d c))
lemma Clones.passes (h:Clones F) (A):NF.passes A (F A):=by
 have t (d:k.K):(OK (d•A)→OK (d•F A))∧NF.ht (d•F A)≤NF.ht (d•A):=by
  rw [← h.smul];exact ⟨h.ok,h.ht _⟩
 generalize F A=B at t ⊢
 revert t;refine (ask (ad (ad (ad (ad (ad sx k) I) J) A) B) _).use ?_;rintro ⟨⟨⟨⟨⟨_,k⟩,I⟩,J⟩,A⟩,B⟩ t
 intro d c g
 exact ⟨g.ne,g.whole,(t d).1 g.integral,g.house,(t d).2.trans g.row⟩
lemma Clones.price (h:Clones F) (A):NF.price (F A)≤NF.price A:=by
 have t:=h.passes A
 generalize F A=B at t ⊢
 revert t;refine (ask ((ask (ad (ad (ad (ad (ad sx k) I) J) A) B) (IsHFinite I)).keep i.out) _).use ?_;rintro ⟨⟨⟨⟨⟨⟨_,k⟩,I⟩,J⟩,A⟩,B⟩,fI⟩ t;letI:Finite I:=fI
 exact le_of_forall_gt_imp_ge_of_dense (λ c hc=>
  (rowPrice_exists hc).elim λ d g=>(t d c g).rowPrice_le)
lemma Clones.total {P:Obj.{0}} [p:HFinite P] [n:Nonempty P] (h:Clones F)
  {A:Arr P (k.mat I I)} {B:Arr P (k.mat J J)} (e: ∀ t,B t=F (A t)):
  NF.total B≤NF.total A:=by
 have ht (t:P):NF.passes (A t) (B t):=e t ▸ h.passes (A t)
 revert ht;refine (show Nonempty P→_ from ?_) n;refine (ask ((ask ((ask (ad (ad (ad (ad (ad (ad sx k) I) J) P) A) B) (IsHFinite I)).keep i.out) (IsHFinite P)).keep p.out) _).use ?_;rintro ⟨⟨⟨⟨⟨⟨⟨⟨_,k⟩,I⟩,J⟩,P⟩,A⟩,B⟩,fI⟩,fP⟩ n ht;letI:Finite I:=fI;letI:Finite P:=fP;letI:Nonempty P:=n
 exact le_of_forall_gt_imp_ge_of_dense (λ c hc=>
  (commonPrice_exists hc).elim λ d g=>commonPrice_le (λ t=>ht t d c (g t)))
lemma ditto_comm (A:k.mat I I) (B:k.mat J J):
  k.ditto J A*k.strand I B=k.strand I B*k.ditto J A:=by
 symm
 refine (ask ((ask ((ask (ad (ad (ad (ad (ad sx k) I) J) A) B) (IsHFinite I)).keep i.out) (IsHFinite J)).keep j.out) _).use ?_;rintro ⟨⟨⟨⟨⟨⟨⟨_,k⟩,I⟩,J⟩,A⟩,B⟩,fI⟩,fJ⟩;letI:Finite I:=fI;letI:Finite J:=fJ
 let:=Fintype.ofFinite I
 let:=Fintype.ofFinite J

 convert Pas.strand_slide B (λ _=>A) (λ _=>A) (λ _ _ _=>rfl)
end Square.NF
end
-- OAI.NumberTheory.RankCircuits.Analytic.PNT
-- provider reuse.
-- OAI.NumberTheory.RankCircuits.Marker.Packet
noncomputable section
namespace Igneous
open EC NSA Growth ScaleSeq
open Matrix hiding mul_inv_rev
section Stir
variable {G I J K:Type*} [AddCommGroup G] [Fintype J]
def stir (A:Matrix I J ℤ):(J→G) →+(I→G) where
 toFun x i:= ∑ j,A i j•x j
 map_zero' :=by funext;simp
 map_add' x y:=by funext i;simp [Finset.sum_add_distrib]
lemma stir_apply (A:Matrix I J ℤ) (x:J→G) (i:I):
  stir A x i= ∑ j,A i j•x j:=rfl
@[simp] lemma stir_one [DecidableEq J] (x:J→G):stir 1 x=x:=by
 funext j
 simp [stir_apply,Matrix.one_apply]
lemma stir_mul [Fintype K] (A:Matrix I J ℤ) (B:Matrix J K ℤ) (x:K→G):
  stir (A*B) x=stir A (stir B x):=by
 funext i
 simp only [stir_apply,Matrix.mul_apply,Finset.sum_smul,Finset.smul_sum,mul_smul]
 exact Finset.sum_comm
end Stir
lemma zsmul_grid_congr {n:ℕ} (p:Grid n) {a b:ℤ}
  (h:(a:ZMod n)=b):a•p=b•p:=by
 have hd:(n:ℤ)∣ a - b:=(ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp (by simp [h])
 have ⟨c,e⟩:=hd
 rw [← sub_eq_zero, ← sub_smul,e,mul_comm,mul_smul,Nat.cast_smul_eq_nsmul]
 simp [show n•p=0 from Subtype.ext (Grid.val_killed p)]
namespace Rack
variable {E:Env} {r:Rack} {u:Job E}
abbrev Paint (r:Rack):=Payload r.Marker r.Bit
variable (s t:r.Paint)
def hue (x:r.Marks u) (z:r.Bits E):r.Col→ZMod u.d:=
 Sum.elim x λ k=>(z k).val
lemma signal_cast (x:r.Marks u) (z:r.Bits E) (c:r.Col):
   (signal x z c:ZMod u.d)=hue x z c:=by
 cases c <;> simp [signal,hue]
def repaint (x:r.Marks u) (z:r.Bits E):r.Marks u:=
 λ i=>stir s.mat.val (hue x z) (.inl i)
lemma repaint_eq (x:r.Marks u) (z:r.Bits E):
  repaint s x z=stir s.bend.val x+stir s.delta (λ j=>((z j).val:ZMod u.d)):=by
 funext i
 rw [repaint,stir_apply,Fintype.sum_sum_type]
 rfl
lemma hue_repaint (x:r.Marks u) (z:r.Bits E):
   hue (repaint s x z) z=stir s.mat.val (hue x z):=by
 funext c
 cases c with
 | inl i=> rfl
 | inr j=>
   rw [stir_apply,Fintype.sum_sum_type]
   simp [Payload.mat_val,Matrix.one_apply,hue]
@[simp] lemma repaint_one (x:r.Marks u) (z:r.Bits E):
  repaint 1 x z=x:=by
 funext i
 simp [repaint,hue]
lemma repaint_mul (x:r.Marks u) (z:r.Bits E):
  repaint (s*t) x z=repaint s (repaint t x z) z:=by
 funext i
 rw [repaint,repaint,Payload.mat_mul,Units.val_mul,stir_mul,hue_repaint]
variable (u) in
def paintPacket:Equiv.Perm (r.Packet u) where
 toFun v:=(repaint s v.1 v.2.1,v.2)
 invFun v:=(repaint s⁻¹ v.1 v.2.1,v.2)
 left_inv v:=Prod.ext (by simp only [← repaint_mul,inv_mul_cancel,repaint_one]) rfl
 right_inv v:=Prod.ext (by simp only [← repaint_mul,mul_inv_cancel,repaint_one]) rfl
variable (u) in
@[simp] lemma paintPacket_one:paintPacket (r:=r) u 1=1:=
 Equiv.ext λ _=>Prod.ext (repaint_one ..) rfl
variable (u) in
lemma paintPacket_mul:
  paintPacket u (s*t)=paintPacket u s*paintPacket u t:=
 Equiv.ext λ _=>Prod.ext (repaint_mul ..) rfl
def tug:r.Registry u→+r.Registry u where
 toFun ρ p:=stir s.mat.valᵀ (λ c=>ρ (p.1,c)) p.2
 map_zero' :=by funext p;simp [stir_apply]
 map_add' _ _:=by funext p;simp [stir_apply,Finset.sum_add_distrib]
lemma tug_apply (ρ:r.Registry u) (a:r.Row) (c:r.Col):
  tug s ρ (a,c)= ∑ k,s.mat.val k c•ρ (a,k):=rfl
@[simp] lemma tug_one (ρ:r.Registry u):tug 1 ρ=ρ:=by
 funext p
 rcases p with ⟨a,c⟩
 simp [tug_apply,Matrix.one_apply]
lemma tug_mul (ρ:r.Registry u):
  tug (s*t) ρ=tug t (tug s ρ):=by
 funext p
 change stir _ _ _=_
 rw [Payload.mat_mul,Units.val_mul,transpose_mul,stir_mul]
 rfl
lemma modulate_repaint (x:r.Marks u) (z:r.Bits E) (ρ:r.Registry u):
  modulate (repaint s x z) z ρ=modulate x z (tug s ρ):=by
 funext a
 change r.chop u a.1 (∑ k,signal (repaint s x z) z k•ρ (a,k))=
  r.chop u a.1 (∑ c,signal x z c•tug s ρ (a,c))
 apply congrArg
 simp only [tug_apply,Finset.smul_sum, ← mul_smul]
 conv=>rhs;rw [Finset.sum_comm]
 refine Finset.sum_congr rfl λ k _=> ?_
 rw [← Finset.sum_smul]
 apply zsmul_grid_congr
 rw [signal_cast,hue_repaint,stir_apply,Int.cast_sum]
 exact Finset.sum_congr rfl λ c _=> by rw [Int.cast_mul,signal_cast,zsmul_eq_mul,mul_comm]
lemma paint_advance (ρ:r.Registry u):
  paintPacket u s*advance (tug s ρ)=advance ρ*paintPacket u s:=by
 apply Equiv.ext
 rintro ⟨x,z,y,d,S⟩
 simp only [Equiv.Perm.mul_apply,paintPacket,advance,Equiv.coe_fn_mk,modulate_repaint]
variable (u) in
def paintCell:Equiv.Perm (r.Cell u):=
 Equiv.prodCongr
  { toFun:=tug s⁻¹
    invFun:=tug s
    left_inv v:=by simp only [← tug_mul,inv_mul_cancel,tug_one]
    right_inv v:=by simp only [← tug_mul,mul_inv_cancel,tug_one] }
  (hearPod (paintPacket u s))
lemma paintCell_apply (v:r.Cell u):
  paintCell u s v=(tug s⁻¹ v.1,hearPod (paintPacket u s) v.2):=rfl
variable (u) in
@[simp] lemma paintCell_one:paintCell (r:=r) u 1=1:=by
 apply Equiv.ext
 intro v
 simp [paintCell_apply]
variable (u) in
lemma paintCell_mul:paintCell u (s*t)=paintCell u s*paintCell u t:=by
 apply Equiv.ext
 intro v
 simp only [Equiv.Perm.mul_apply,paintCell_apply,mul_inv_rev,tug_mul,paintPacket_mul,map_mul]
lemma paintCell_shift (ρ:r.Registry u) (v:r.Cell u):
  paintCell u s (cellShift (tug s ρ) v)=cellShift ρ (paintCell u s v):=by
 simp [cellShift,paintCell_apply,← tug_mul]
lemma observe_paintCell (v:r.Cell u):
  observe (paintCell u s v)=hearPod (paintPacket u s) (observe v):=by
 rw [paintCell_apply]
 unfold observe
 dsimp only
 rw [← Equiv.Perm.mul_apply,← map_mul,← paint_advance, ← tug_mul,inv_mul_cancel,tug_one,map_mul,Equiv.Perm.mul_apply]
end Rack
end Igneous
-- OAI.NumberTheory.RankCircuits.Marker.Move
namespace Igneous
open EC NSA Growth ScaleSeq
open Matrix
structure PaintedPerm (T G:Type*) where
 perm:Equiv.Perm T
 paint:T→G
namespace PaintedPerm
variable {T G:Type*} [Group G]
instance:One (PaintedPerm T G):= ⟨⟨1,λ _=>1⟩⟩
instance:Mul (PaintedPerm T G):=
 ⟨λ s t=>⟨s.perm*t.perm,λ b=>s.paint (t.perm b)*t.paint b⟩⟩
instance:Inv (PaintedPerm T G):=
 ⟨λ s=>⟨s.perm⁻¹,λ b=>(s.paint (s.perm⁻¹ b))⁻¹⟩⟩
omit [Group G] in
lemma ext {s t:(PaintedPerm T G)} (h:s.perm=t.perm) (hp: ∀ b,s.paint b=t.paint b):
  s=t:=by cases s;cases t;exact congr (congrArg _ h) (funext hp)
lemma paint_one (b:T):(1:PaintedPerm T G).paint b=1:=rfl
lemma paint_mul (s t:PaintedPerm T G) (b:T):
  (s*t).paint b=s.paint (t.perm b)*t.paint b:=rfl
instance:Group (PaintedPerm T G) where
 one_mul _:=ext rfl λ _=> by rw[paint_mul,paint_one,one_mul]
 mul_one _:=ext rfl λ _=> by rw[paint_mul,paint_one,mul_one];rfl
 mul_assoc _ _ _:=ext rfl λ _=> by simp only[paint_mul,mul_assoc];rfl
 inv_mul_cancel s:=ext (inv_mul_cancel s.perm) λ b=>by
  change (s.paint (s.perm⁻¹ (s.perm b)))⁻¹*s.paint b=1
  simp
end PaintedPerm
abbrev Rack.Move (r:Rack):=PaintedPerm r.Tile r.Paint
def Move:Obj:=P743Read.typeOf (λ r:Rack=>r.Move) rack
instance:One Move:= ⟨(by refine (im sr25 _).pick ?_;rintro _;exact 1)⟩
instance:Mul Move:= ⟨λ s t=>(by refine (im (ad (ad sr25 s) t) _).pick ?_;rintro⟨⟨_,s⟩,t⟩;exact s*t)⟩
instance:Inv Move:= ⟨λ s=>(by refine (im (ad sr25 s) _).pick ?_;rintro⟨_,s⟩;exact s⁻¹)⟩
instance:Group Move where
 one_mul s:=by refine (ask (ad sr25 s) _).use ?_;rintro⟨_,s⟩;exact one_mul _
 mul_one s:=by refine (ask (ad sr25 s) _).use ?_;rintro⟨_,s⟩;exact mul_one _
 mul_assoc s t u:=by refine (ask (ad (ad (ad sr25 s) t) u) _).use ?_;rintro⟨⟨⟨_,s⟩,t⟩,u⟩;exact mul_assoc _ _ _
 inv_mul_cancel s:=by refine (ask (ad sr25 s) _).use ?_;rintro⟨_,s⟩;exact inv_mul_cancel _
variable (E:Env) (s t:Move) (b:Tile)
def moveTile:HPerm Tile:= (by refine (im (ad sr25 s) _).pick ?_;rintro⟨_,s⟩;exact s.perm)
def moveBend:HGL Marker ℤ:= (by refine (im (ad (ad sr25 s) b) _).pick ?_;rintro⟨⟨_,s⟩,b⟩;exact (s.paint b).bend)
def moveDelta:HMatrix Marker Bit ℤ:= (by refine (im (ad (ad sr25 s) b) _).pick ?_;rintro⟨⟨_,s⟩,b⟩;exact (s.paint b).delta)
def moveMat:HGL Col ℤ:= (by refine (im (ad (ad sr25 s) b) _).pick ?_;rintro⟨⟨_,s⟩,b⟩;exact (s.paint b).mat)
@[simp] lemma moveTile_one:moveTile 1=1:=by exact (ask sr25 _).use fun _=>rfl
lemma moveTile_mul:moveTile (s*t)=moveTile s*moveTile t:=by exact (ask (ad (ad sr25 s) t) _).use fun _=>rfl
@[simp] lemma moveTile_inv:moveTile (s⁻¹)=(moveTile s)⁻¹:=by exact (ask (ad sr25 s) _).use fun _=>rfl
open NSA.Transfer NSA.Transfer.Prog NSA.ShelfModel
open OAI.NumberTheory.RankCircuits.NSA.Pin21 renaming prev→w6,pushV→p6,here2→j6,here1→h6,emptyV→e6,dataD→d6
private lemma mv26:Val sr25 Move (fun t=>t.2.Move):=(im sr25 Move).val
private lemma tl26:Val sr25 Tile (fun t=>t.2.Tile):=(im sr25 Tile).val
@[simp] lemma moveMat_one:moveMat 1 b=1:=by
 refine (ask (ad sr25 b ⟨_,tl26⟩) _ (by constructor;apply eqV;exact (by apply d6;apply p6;apply p6;apply p6;exact e6;exact h6;exact (by apply d6;apply p6;exact e6;exact h6;rfl;rfl);exact here;rfl;rfl);exact (by apply d6;apply p6;apply p6;apply p6;exact e6;exact (w6 Harp.ci25);exact (w6 Harp.cf25);exact (w6 Harp.cd25);rfl;rfl))).use ?_;rintro⟨_,b⟩;exact Payload.mat_one
lemma moveMat_mul:moveMat (s*t) b=moveMat s (moveTile t b)*moveMat t b:=by
 refine (ask (ad (ad (ad sr25 s ⟨_,mv26⟩) t ⟨_,w6 mv26⟩) b ⟨_,w6 (w6 tl26)⟩) _ (by constructor;apply eqV;exact (by apply d6;apply p6;apply p6;apply p6;exact e6;exact (w6 j6);exact (by apply d6;apply p6;apply p6;apply p6;exact e6;exact (w6 j6);exact j6;exact h6;rfl;rfl);exact here;rfl;rfl);exact (by apply d6;apply p6;apply p6;apply p6;apply p6;apply p6;exact e6;exact (w6 (w6 (w6 Harp.ci25)));exact (w6 (w6 (w6 Harp.cf25)));exact (w6 (w6 (w6 Harp.cd25)));exact (by apply d6;apply p6;apply p6;apply p6;exact e6;exact (w6 j6);exact j6;exact (by apply d6;apply p6;apply p6;apply p6;apply p6;exact e6;exact (w6 (w6 (w6 tl26)));exact (w6 (w6 (w6 tl26)));exact (by apply d6;apply p6;apply p6;exact e6;exact (w6 j6);exact h6;rfl;rfl);exact here;rfl;rfl);rfl;rfl);exact (by apply d6;apply p6;apply p6;apply p6;exact e6;exact (w6 j6);exact h6;exact here;rfl;rfl);rfl;rfl))).use ?_;rintro⟨⟨⟨⟨_,rk⟩,s⟩,t⟩,b⟩;exact Payload.mat_mul (s.paint (t.perm b)) (t.paint b)
lemma moveMat_inv:moveMat (s⁻¹) b=(moveMat s ((moveTile s)⁻¹ b))⁻¹:=by
 refine (ask (ad (ad sr25 s ⟨_,mv26⟩) b ⟨_,w6 tl26⟩) _ (by constructor;apply eqV;exact (by apply d6;apply p6;apply p6;apply p6;exact e6;exact j6;exact (by apply d6;apply p6;apply p6;exact e6;exact j6;exact h6;rfl;rfl);exact here;rfl;rfl);exact (by apply d6;apply p6;apply p6;apply p6;apply p6;exact e6;exact (w6 (w6 Harp.ci25));exact (w6 (w6 Harp.cf25));exact (w6 (w6 Harp.cd25));exact (by apply d6;apply p6;apply p6;apply p6;exact e6;exact j6;exact h6;exact (by apply d6;apply p6;apply p6;apply p6;apply p6;exact e6;exact (w6 (w6 tl26));exact (w6 (w6 tl26));exact (by apply d6;apply p6;apply p6;apply p6;exact e6;exact (w6 (w6 tl26));exact (w6 (w6 tl26));exact (by apply d6;apply p6;apply p6;exact e6;exact j6;exact h6;rfl;rfl);rfl;rfl);exact here;rfl;rfl);rfl;rfl);rfl;rfl))).use ?_;rintro⟨⟨_,s⟩,b⟩;exact Payload.mat_inv _
def move (p:HPerm Tile) (a:Arr Tile (HGL Marker ℤ))
  (d:Arr Tile (HMatrix Marker Bit ℤ)):Move:=
 (by refine (im (ad (ad (ad sr25 p) a) d) _).pick ?_;rintro⟨⟨⟨_,p⟩,a⟩,d⟩;exact⟨p,λ b=>⟨a b,d b⟩⟩)
section
variable (p:HPerm Tile) (a:Arr Tile (HGL Marker ℤ)) (d:Arr Tile (HMatrix Marker Bit ℤ))
@[simp] lemma moveTile_move:moveTile (move p a d)=p:=by exact (ask (ad (ad (ad sr25 p) a) d) _).use fun _=>rfl
@[simp] lemma moveBend_move:moveBend (move p a d) b=a b:=by exact (ask (ad (ad (ad (ad sr25 p) a) d) b) _).use fun _=>rfl
@[simp] lemma moveDelta_move:moveDelta (move p a d) b=d b:=by exact (ask (ad (ad (ad (ad sr25 p) a) d) b) _).use fun _=>rfl
end
private lemma reg26 (E:Env):Val (se25 E) (Registry E) (fun t=>t.1.2.Registry t.2):=(im (se25 E) (Registry E)).val
private lemma cell26 (E:Env):Val (se25 E) (Cell E) (fun t=>t.1.2.Cell t.2):=(im (se25 E) (Cell E)).val
private lemma pack26 (E:Env):Val (se25 E) (Packet E) (fun t=>t.1.2.Packet t.2):=(im (se25 E) (Packet E)).val
private lemma perm26 {Γ:Type} {C:Context Γ} {I:Obj} {a:Γ→Type} (h:Val C I a):
 Val C (HPerm I) (fun t=>Equiv.Perm (a t)):=⟨fun g=>rep_equiv (h.get g) (h.get g)⟩
private abbrev ec26 (E:Env) (s:Move):=extend (se25 E) s (prev mv26)
private abbrev et26 (E:Env) (s:Move) (b:Tile):=extend (ec26 E s) b (prev (prev tl26))
def moveCell:HPerm (Cell E):=(Image.pick (C:=et26 E s b) ⟨_,prev (prev (perm26 (cell26 E)))⟩ (fun t=>Rack.paintCell t.1.1.2 (t.1.2.paint t.2)))
def movePacket:HPerm (Packet E):=(Image.pick (C:=et26 E s b) ⟨_,prev (prev (perm26 (pack26 E)))⟩ (fun t=>Rack.paintPacket t.1.1.2 (t.1.2.paint t.2)))
@[simp] lemma moveCell_one:moveCell E 1 b=1:=by
 refine (ask (ad (se25 E) b ⟨_,(prev tl26)⟩) _ (by constructor;apply eqV;exact (by apply d6;apply p6;apply p6;apply p6;apply p6;exact e6;exact j6;exact h6;exact (by apply d6;apply p6;exact e6;exact j6;rfl;rfl);exact here;rfl;rfl);exact (by apply d6;apply p6;exact e6;exact (w6 (cell26 E));rfl;rfl))).use ?_;rintro⟨_,b⟩;exact Rack.paintCell_one _
lemma moveCell_mul:
  moveCell E (s*t) b=moveCell E s (moveTile t b)*moveCell E t b:=by
 refine (ask (ad (ad (ad (se25 E) s ⟨_,(prev mv26)⟩) t ⟨_,(prev (prev mv26))⟩) b ⟨_,(prev (prev (prev tl26)))⟩) _ (by constructor;apply eqV;exact (by apply d6;apply p6;apply p6;apply p6;apply p6;exact e6;exact (w6 (w6 j6));exact (w6 j6);exact (by apply d6;apply p6;apply p6;apply p6;exact e6;exact (w6 (w6 j6));exact j6;exact h6;rfl;rfl);exact here;rfl;rfl);exact (by apply d6;apply p6;apply p6;apply p6;apply p6;apply p6;exact e6;exact (w6 (w6 (w6 (cell26 E))));exact (w6 (w6 (w6 (cell26 E))));exact (w6 (w6 (w6 (cell26 E))));exact (by apply d6;apply p6;apply p6;apply p6;apply p6;exact e6;exact (w6 (w6 j6));exact (w6 j6);exact h6;exact here;rfl;rfl);exact (by apply d6;apply p6;apply p6;apply p6;apply p6;exact e6;exact (w6 (w6 j6));exact (w6 j6);exact j6;exact (by apply d6;apply p6;apply p6;apply p6;apply p6;exact e6;exact (w6 (w6 (w6 (w6 tl26))));exact (w6 (w6 (w6 (w6 tl26))));exact (by apply d6;apply p6;apply p6;exact e6;exact (w6 (w6 j6));exact h6;rfl;rfl);exact here;rfl;rfl);rfl;rfl);rfl;rfl))).use ?_;rintro⟨⟨⟨⟨⟨_,rk⟩,s⟩,u⟩,t⟩,b⟩;exact Rack.paintCell_mul s (u.paint (t.perm b)) (t.paint b)
variable {E}
def moveTug (ρ:Registry E):Registry E:=
 Image.pick (C:=extend (et26 E s b) ρ (prev (prev (reg26 E)))) ⟨_,prev (prev (prev (reg26 E)))⟩ (fun t=>Rack.tug (t.1.1.2.paint t.1.2) t.2)
private lemma pod26 (E:Env):Val (se25 E) (Pod E) (fun t=>t.1.2.Pod t.2):= (im (se25 E) (Pod E)).val
private lemma grid26 (E:Env):Val (se25 E) (GridM E) (fun t=>Grid t.2.d):= (im (se25 E) (GridM E)).val
private lemma ax26 (E:Env):Val (se25 E) (Axis) (fun t=>t.1.2.Axis):= (im (se25 E) (Axis)).val
private lemma rw26 (E:Env):Val (se25 E) (Row) (fun t=>t.1.2.Row):= (im (se25 E) (Row)).val
lemma moveCell_shift (ρ:Registry E) (v:Cell E):
  moveCell E s b (cellShift (moveTug s b ρ) v)=cellShift ρ (moveCell E s b v):=by
 refine (ask (ad (ad (ad (ad (se25 E) s ⟨_,(prev mv26)⟩) b ⟨_,(prev (prev tl26))⟩) ρ ⟨_,(prev (prev (reg26 E)))⟩) v ⟨_,(prev (prev (prev (cell26 E))))⟩) _ (by constructor;apply eqV;exact (by apply d6;apply p6;apply p6;apply p6;apply p6;exact e6;exact (w6 (w6 (w6 (w6 (cell26 E)))));exact (w6 (w6 (w6 (w6 (cell26 E)))));exact (by apply d6;apply p6;apply p6;apply p6;apply p6;exact e6;exact (w6 (w6 (w6 j6)));exact (w6 (w6 j6));exact (w6 j6);exact j6;rfl;rfl);exact (by apply d6;apply p6;apply p6;apply p6;apply p6;exact e6;exact (w6 (w6 (w6 (w6 (cell26 E)))));exact (w6 (w6 (w6 (w6 (cell26 E)))));exact (by apply d6;apply p6;apply p6;apply p6;exact e6;exact (w6 (w6 (w6 j6)));exact (w6 (w6 j6));exact (by apply d6;apply p6;apply p6;apply p6;apply p6;apply p6;exact e6;exact (w6 (w6 (w6 j6)));exact (w6 (w6 j6));exact (w6 j6);exact j6;exact h6;rfl;rfl);rfl;rfl);exact here;rfl;rfl);rfl;rfl);exact (by apply d6;apply p6;apply p6;apply p6;apply p6;exact e6;exact (w6 (w6 (w6 (w6 (cell26 E)))));exact (w6 (w6 (w6 (w6 (cell26 E)))));exact (by apply d6;apply p6;apply p6;apply p6;exact e6;exact (w6 (w6 (w6 j6)));exact (w6 (w6 j6));exact h6;rfl;rfl);exact (by apply d6;apply p6;apply p6;apply p6;apply p6;exact e6;exact (w6 (w6 (w6 (w6 (cell26 E)))));exact (w6 (w6 (w6 (w6 (cell26 E)))));exact (by apply d6;apply p6;apply p6;apply p6;apply p6;exact e6;exact (w6 (w6 (w6 j6)));exact (w6 (w6 j6));exact (w6 j6);exact j6;rfl;rfl);exact here;rfl;rfl);rfl;rfl))).use ?_;rintro⟨⟨⟨⟨_,s⟩,b⟩,ρ⟩,v⟩;exact Rack.paintCell_shift ..
lemma observe_moveCell (v:Cell E):
  observe (moveCell E s b v)=hearPod (movePacket E s b) (observe v):=by
 refine (ask (ad (ad (ad (se25 E) s ⟨_,(prev mv26)⟩) b ⟨_,(prev (prev tl26))⟩) v ⟨_,(prev (prev (cell26 E)))⟩) _ (by constructor;apply eqV;exact (by apply d6;apply p6;apply p6;apply p6;exact e6;exact (w6 (w6 j6));exact (w6 j6);exact (by apply d6;apply p6;apply p6;apply p6;apply p6;exact e6;exact (w6 (w6 (w6 (cell26 E))));exact (w6 (w6 (w6 (cell26 E))));exact (by apply d6;apply p6;apply p6;apply p6;apply p6;exact e6;exact (w6 (w6 j6));exact (w6 j6);exact j6;exact h6;rfl;rfl);exact here;rfl;rfl);rfl;rfl);exact (by apply d6;apply p6;apply p6;apply p6;apply p6;exact e6;exact (w6 (w6 (w6 (pod26 E))));exact (w6 (w6 (w6 (pod26 E))));exact (by apply d6;apply p6;apply p6;apply p6;exact e6;exact (w6 (w6 j6));exact (w6 j6);exact (by apply d6;apply p6;apply p6;apply p6;apply p6;exact e6;exact (w6 (w6 j6));exact (w6 j6);exact j6;exact h6;rfl;rfl);rfl;rfl);exact (by apply d6;apply p6;apply p6;apply p6;exact e6;exact (w6 (w6 j6));exact (w6 j6);exact here;rfl;rfl);rfl;rfl))).use ?_;rintro⟨⟨⟨_,s⟩,b⟩,v⟩;exact Rack.observe_paintCell ..
lemma moveTug_apply (ρ:Registry E) (a:Row) (c:Col):
  moveTug s b ρ (ipair a c)=
  ((by refine (im (ad (ad (ad (ad (se25 E) (hm (moveMat s b)) ⟨_,(im (se25 E) (HMatrix Col Col ℤ)).val⟩) c ⟨_,(prev (im (se25 E) (Col)).val)⟩) ρ ⟨_,(prev (prev (im (se25 E) (Registry E)).val))⟩) a ⟨_,(prev (prev (prev (im (se25 E) (Row)).val)))⟩) _ ⟨_,(prev (prev (prev (prev (im (se25 E) (GridM E)).val))))⟩).pick ?_;rintro⟨⟨⟨⟨⟨⟨_,rk⟩,je⟩,mm⟩,c⟩,ρ⟩,a⟩;exact ∑ k,mm k c•ρ (a,k)):GridM E):=by
 refine (ask (ad (ad (ad (ad (ad (se25 E) s ⟨_,(prev mv26)⟩) b ⟨_,(prev (prev tl26))⟩) ρ ⟨_,(prev (prev (reg26 E)))⟩) a ⟨_,(prev (prev (prev (rw26 E))))⟩) c ⟨_,(prev (prev (prev (prev (prev Harp.ci25)))))⟩) _ (by constructor;apply eqV;exact (by apply d6;apply p6;apply p6;apply p6;apply p6;exact e6;exact (w6 (w6 (w6 (w6 (w6 (ax26 E))))));exact (w6 (w6 (w6 (w6 (w6 (grid26 E))))));exact (by apply d6;apply p6;apply p6;apply p6;apply p6;apply p6;exact e6;exact (w6 (w6 (w6 (w6 j6))));exact (w6 (w6 (w6 j6)));exact (w6 (w6 j6));exact (w6 j6);exact j6;rfl;rfl);exact (by apply d6;apply p6;apply p6;apply p6;apply p6;exact e6;exact (w6 (w6 (w6 (w6 (w6 (rw26 E))))));exact (w6 (w6 (w6 (w6 (w6 (w6 Harp.ci25))))));exact h6;exact here;rfl;rfl);rfl;rfl);exact (by apply d6;apply p6;apply p6;apply p6;apply p6;apply p6;apply p6;exact e6;exact (w6 (w6 (w6 (w6 j6))));exact (w6 (w6 (w6 j6)));exact (by apply d6;apply p6;apply p6;apply p6;apply p6;exact e6;exact (w6 (w6 (w6 (w6 (w6 (w6 Harp.ci25))))));exact (w6 (w6 (w6 (w6 (w6 (w6 Harp.cf25))))));exact (w6 (w6 (w6 (w6 (w6 (w6 Harp.cd25))))));exact (by apply d6;apply p6;apply p6;apply p6;exact e6;exact (w6 (w6 (w6 (w6 j6))));exact (w6 (w6 j6));exact (w6 j6);rfl;rfl);rfl;rfl);exact here;exact j6;exact h6;rfl;rfl))).use ?_;rintro⟨⟨⟨⟨⟨_,s⟩,b⟩,ρ⟩,a⟩,c⟩;exact Rack.tug_apply ..
lemma marks_movePacket (v:Packet E):
  marks (movePacket E s b v)=
   ((by refine (im (ad (ad (ad (ad (ad (se25 E) (hm (moveBend s b)) ⟨_,(im (se25 E) (HMatrix Marker Marker ℤ)).val⟩) (moveDelta s b) ⟨_,(prev (im (se25 E) (HMatrix Marker Bit ℤ)).val)⟩) (marks v) ⟨_,(prev (prev (im (se25 E) (Marks E)).val))⟩) (bits v) ⟨_,(prev (prev (prev (im (se25 E) (Bits E)).val)))⟩) (masterN E) ⟨_,(prev (prev (prev (prev (im (se25 E) (fixed ℕ)).val))))⟩) _ ⟨_,(prev (prev (prev (prev (prev (im (se25 E) (Marks E)).val)))))⟩).pick ?_;rintro⟨⟨⟨⟨⟨⟨⟨_,rk⟩,je⟩,aa⟩,dd⟩,ms⟩,bs⟩,_⟩;change rk.Marks je;change rk.Marks je at ms;change Matrix rk.Marker rk.Marker ℤ at aa;change Matrix rk.Marker rk.Bit ℤ at dd;let nn:=je.d;exact stir aa ms+stir dd (λ j=>((bs j).val:ZMod nn))):Marks E):=by
 refine (ask (ad (ad (ad (se25 E) s ⟨_,(prev mv26)⟩) b ⟨_,(prev (prev tl26))⟩) v ⟨_,(prev (prev (pack26 E)))⟩) _ (by constructor;apply eqV;exact (by apply d6;apply p6;apply p6;apply p6;exact e6;exact (w6 (w6 j6));exact (w6 j6);exact (by apply d6;apply p6;apply p6;apply p6;apply p6;exact e6;exact (w6 (w6 (w6 (pack26 E))));exact (w6 (w6 (w6 (pack26 E))));exact (by apply d6;apply p6;apply p6;apply p6;apply p6;exact e6;exact (w6 (w6 j6));exact (w6 j6);exact j6;exact h6;rfl;rfl);exact here;rfl;rfl);rfl;rfl);exact (by apply d6;apply p6;apply p6;apply p6;apply p6;apply p6;apply p6;apply p6;exact e6;exact (w6 (w6 j6));exact (w6 j6);exact (by apply d6;apply p6;apply p6;apply p6;apply p6;exact e6;exact (w6 (w6 (w6 (w6 Harp.mi25))));exact (w6 (w6 (w6 (w6 Harp.mf25))));exact (w6 (w6 (w6 (w6 Harp.md25))));exact (by apply d6;apply p6;apply p6;apply p6;exact e6;exact (w6 (w6 j6));exact j6;exact h6;rfl;rfl);rfl;rfl);exact (by apply d6;apply p6;apply p6;apply p6;exact e6;exact (w6 (w6 j6));exact j6;exact h6;rfl;rfl);exact (by apply d6;apply p6;apply p6;apply p6;exact e6;exact (w6 (w6 j6));exact (w6 j6);exact here;rfl;rfl);exact (by apply d6;apply p6;apply p6;apply p6;exact e6;exact (w6 (w6 j6));exact (w6 j6);exact here;rfl;rfl);exact (by apply d6;apply p6;exact e6;exact (w6 j6);rfl;rfl);rfl;rfl))).use ?_;rintro⟨⟨⟨⟨⟨_,rk⟩,je⟩,s⟩,b⟩,v⟩;exact Rack.repaint_eq (s.paint b) v.1 v.2.1
@[simp] lemma bits_movePacket (v:Packet E):
  bits (movePacket E s b v)=bits v:=by
 refine (ask (ad (ad (ad (se25 E) s ⟨_,(prev mv26)⟩) b ⟨_,(prev (prev tl26))⟩) v ⟨_,(prev (prev (pack26 E)))⟩) _ (by constructor;apply eqV;exact (by apply d6;apply p6;apply p6;apply p6;exact e6;exact (w6 (w6 j6));exact (w6 j6);exact (by apply d6;apply p6;apply p6;apply p6;apply p6;exact e6;exact (w6 (w6 (w6 (pack26 E))));exact (w6 (w6 (w6 (pack26 E))));exact (by apply d6;apply p6;apply p6;apply p6;apply p6;exact e6;exact (w6 (w6 j6));exact (w6 j6);exact j6;exact h6;rfl;rfl);exact here;rfl;rfl);rfl;rfl);exact (by apply d6;apply p6;apply p6;apply p6;exact e6;exact (w6 (w6 j6));exact (w6 j6);exact here;rfl;rfl))).use ?_;exact fun _=>rfl
@[simp] lemma letters_movePacket (v:Packet E):
  letters (movePacket E s b v)=letters v:=by
 refine (ask (ad (ad (ad (se25 E) s ⟨_,(prev mv26)⟩) b ⟨_,(prev (prev tl26))⟩) v ⟨_,(prev (prev (pack26 E)))⟩) _ (by constructor;apply eqV;exact (by apply d6;apply p6;apply p6;apply p6;exact e6;exact (w6 (w6 j6));exact (w6 j6);exact (by apply d6;apply p6;apply p6;apply p6;apply p6;exact e6;exact (w6 (w6 (w6 (pack26 E))));exact (w6 (w6 (w6 (pack26 E))));exact (by apply d6;apply p6;apply p6;apply p6;apply p6;exact e6;exact (w6 (w6 j6));exact (w6 j6);exact j6;exact h6;rfl;rfl);exact here;rfl;rfl);rfl;rfl);exact (by apply d6;apply p6;apply p6;apply p6;exact e6;exact (w6 (w6 j6));exact (w6 j6);exact here;rfl;rfl))).use ?_;exact fun _=>rfl
end Igneous
-- OAI.NumberTheory.EllipticRank.Oscillator.Radio
namespace Igneous
open NSA Growth ScaleSeq
open scoped Rack
namespace Radio
def echoes:(Hy ℕ):=Lift.map (λ r:Rack=>r.radio.echoes) rack
def flips:(Hy ℕ):=Lift.map (λ r:Rack=>r.radio.flips) rack
def slips:(Hy ℕ):=Lift.map (λ r:Rack=>r.radio.slips) rack
def rooms:(Hy ℕ):=Lift.map (λ r:Rack=>r.radio.rooms) rack
def aepBatch:(Hy ℕ):=Lift.map (λ r:Rack=>r.radio.aepBatch) rack
def replicas:(Hy ℕ):=Lift.map (λ r:Rack=>r.radio.replicas) rack
def dirty:(Hy ℕ):=Lift.map (λ r:Rack=>r.radio.dirty) rack
set_option maxHeartbeats 4800000 in
private lemma rEq25:echoes=QN 890∧flips=QN 975∧slips=QN 1100000∧rooms=QN 995∧aepBatch=QN 1400000∧replicas=SlackN 690000000∧dirty=QN 50000:=by
 have r (p:RadioCfg→ℕ):Lift.map (λ t:Rack=>p t.radio) rack=Lift.map p radioCfg:=by
  unfold rack
  generalize JN=a,copiesN=b,mN=c,breadthN=d,WN=e,QN 500=f,radioCfg=g
  exact (ask (ad (ad (ad (ad (ad (ad (ad sx a) b) c) d) e) f) g) _).use fun _=>rfl
 unfold echoes flips slips rooms aepBatch replicas dirty
 rw[r RadioCfg.echoes,r RadioCfg.flips,r RadioCfg.slips,r RadioCfg.rooms,r RadioCfg.aepBatch,r RadioCfg.replicas,r RadioCfg.dirty]
 let c:=(ad (ad (ad (ad (ad (ad (ad sx (QN 890)) (QN 975)) (QN 1100000)) (QN 995)) (QN 1400000)) (SlackN 690000000)) (QN 50000))
 obtain⟨j,s,h⟩:=c.ok
 have t:Rep j radioCfg (λ i=>RadioCfg.mk (s i).1.1.1.1.1.1.2 (s i).1.1.1.1.1.2 (s i).1.1.1.1.2 (s i).1.1.1.2 (s i).1.1.2 (s i).1.2 (s i).2):=by
  unfold radioCfg Image.pick
  exact Transfer.Prog.rep_read _ _ _ _ _ _ _ (c.sound h)
 exact⟨(Lift.rep_map RadioCfg.echoes t).unique h.1.1.1.1.1.1.2,
  (Lift.rep_map RadioCfg.flips t).unique h.1.1.1.1.1.2,
  (Lift.rep_map RadioCfg.slips t).unique h.1.1.1.1.2,
  (Lift.rep_map RadioCfg.rooms t).unique h.1.1.1.2,
  (Lift.rep_map RadioCfg.aepBatch t).unique h.1.1.2,
  (Lift.rep_map RadioCfg.replicas t).unique h.1.2,
  (Lift.rep_map RadioCfg.dirty t).unique h.2⟩
lemma echoes_eq:echoes=QN 890:= rEq25.1

lemma flips_eq:flips=QN 975:= rEq25.2.1

lemma slips_eq:slips=QN 1100000:= rEq25.2.2.1

lemma rooms_eq:rooms=QN 995:= rEq25.2.2.2.1

lemma aepBatch_eq:aepBatch=QN 1400000:= rEq25.2.2.2.2.1

lemma replicas_eq:replicas=SlackN 690000000:= rEq25.2.2.2.2.2.1

lemma dirty_eq:dirty=QN 50000:= rEq25.2.2.2.2.2.2

lemma echoes_cast:(echoes:(Hy ℝ))=Q 890:=by
 rw[echoes_eq];rfl
lemma flips_cast:(flips:(Hy ℝ))=Q 975:=by
 rw[flips_eq];rfl
lemma slips_cast:(slips:(Hy ℝ))=Q 1100000:=by
 rw[slips_eq];rfl
lemma rooms_cast:(rooms:(Hy ℝ))=Q 995:=by
 rw[rooms_eq];rfl
lemma aepBatch_cast:(aepBatch:(Hy ℝ))=Q 1400000:=by
 rw[aepBatch_eq];rfl
lemma replicas_cast:(replicas:(Hy ℝ))=Slack 690000000:=by
 rw[replicas_eq];rfl
lemma dirty_cast:(dirty:(Hy ℝ))=Q 50000:=by
 rw[dirty_eq];rfl
abbrev Dirt:=HFin (2^dirty)
abbrev Coin:=HFin (2^flips)
abbrev Bank:=Arr (HFin slips) (ProdObj (ProdObj Coin Coin) (ProdObj Coin Coin))
instance:Nonempty Dirt:=P743Read.finPow dirty
instance:Nonempty Coin:=P743Read.finPow flips
end Radio
variable (E:EC.Env)
abbrev Soundings:=Arr (HFin Radio.echoes) (HZMod (masterN E))
abbrev Annex:=ProdObj (Marks E) (Soundings E)
namespace Radio
abbrev Feed:=ProdObj (Packet E) Bank
def Feedstock:Obj:=P743Read.typeOf₂ Rack.Radio.Feedstock rack (job E)
set_option synthInstance.maxSize 2048 in
instance:HFinite (Feedstock E):=
 by constructor;refine (ask (se25 E) _).use ?_;rintro⟨⟨_,rk⟩,je⟩;infer_instance
set_option synthInstance.maxHeartbeats 200000 in
set_option synthInstance.maxSize 2048 in
instance:Nonempty (Feedstock E):=
 by refine (ask (se25 E) _).use ?_;rintro⟨⟨_,rk⟩,je⟩;change Nonempty (Rack.Radio.Feedstock rk je);infer_instance
def wordLength:(Hy ℕ):=P743Read.map₂ Rack.Radio.wordLength rack (job E)
abbrev Button:=HFin (wordLength E)
abbrev Blob:=XTR.Packet (Button E)
abbrev Reel:=XTR.Lane (Button E) replicas
variable {E}
def feed (p:HPerm (Packet E)):HPerm (Feedstock E):=
 (by refine (im (ad (se25 E) p) _).pick ?_;rintro⟨_,p⟩;exact Rack.Radio.feed _ _ p)
def hear (p:HPerm (Packet E)):HPerm (Reel E):=
 XTR.relay (XTR.AEP.hact (Feedstock E) (Blob E) aepBatch (feed p))
def duo (d:Dirt) (ω:Reel E):Pod E:= (by refine (im (ad (ad (se25 E) d) ω) _).pick ?_;rintro⟨⟨_,d⟩,ω⟩;exact (d,ω))
def peel (b:Pod E):ProdObj Dirt (Reel E):= (by refine (im (ad (se25 E) b) _).pick ?_;rintro⟨_,b⟩;exact b)
lemma hearPod_duo (p:HPerm (Packet E)) (d:Dirt) (ω:Reel E):
  hearPod p (duo d ω)=duo d (hear p ω):=by
 exact (ask (ad (ad (ad (se25 E) p) d) ω) _).use fun _=>rfl
end Radio
end Igneous
-- OAI.NumberTheory.RankCircuits.Ramp.Size
namespace Ramp
open NSA Growth ScaleSeq Igneous
open scoped Rack
universe u v
def info (A:Obj):(Hy ℝ):=hlog (hcard A)
open NSA.Transfer NSA.Transfer.Prog NSA.ShelfModel NSA.P743Read
private lemma infoRep {j:Stage} {A:Obj.{u}} {a:Sample→Type u} (h:Rep j A a):
  Rep j (info A) (λ i=>Real.log (Nat.card (a i):ℝ)):=
 Lift.rep_map Real.log (Lift.rep_map (Nat.cast:ℕ→ℝ) (rep_hcard h))
private lemma lowCost {g x y:Hy ℝ} (p:0< y) (h:Much g 1 y)
  (b:Grow g x 1): |x| ≤y:=by
 simpa only[abs_of_pos p] using (b.trans_much h).abs_lt.le
private lemma budget {x:Hy ℝ} (h:Grow (Q 509999999) x 1):x≤Slack 1:=
 (le_abs_self _).trans (lowCost (Slack_positive 1) (Q_Slack_gap 1) h)
private lemma qCost {x:Hy ℝ} {i:ℕ} (e:i≤509999999)
  (h:Much 2 x (Q i)):x≤Slack 1:=
 (le_abs_self _).trans (lowCost (Slack_positive 1) (Q_Slack_gap 1)
  (h.grow.weaken.trans (costScale (Q_pos i).le (Q_strictMono.monotone e))))
private lemma sCost {x:Hy ℝ} {i:ℕ} (e:1< i)
  (h:Much 2 x (Slack i)):x≤Slack 1:=
 (le_abs_self _).trans (lowCost (Slack_positive 1) (Slack_gap e)
  (h.grow.weaken.trans (costScale (Slack_positive i).le le_rfl)))
lemma info_nonneg (A:Obj):0 ≤ info A:=by
 have ⟨j,a,h⟩:=exists_rep_hy A
 apply (predRep₂ (· ≤ ·) (rep_std j (0:ℝ)) (infoRep h)).mpr
 apply Filter.Eventually.of_forall
 intro i
 cases Nat.card (a i) with
 | zero=> simp
 | succ n=> apply Real.log_nonneg;exact_mod_cast Nat.succ_pos n
lemma info_prod (A:Obj.{u}) (B:Obj.{v})
   [fa:HFinite A] [fb:HFinite B] [na:Nonempty A] [nb:Nonempty B]:
   info (ProdObj A B)=info A+info B:=by
 have ⟨j,a,b,h,k⟩:=pair_rep_hy A B
 apply ((infoRep (rep_prod h k)).eq_iff (Lift.rep_map₂ (· + ·) (infoRep h) (infoRep k))).mpr
 filter_upwards [(rep_finite h).mp fa.out,(rep_finite k).mp fb.out,
   (tr_nonempty _ _ h).mp na,(tr_nonempty _ _ k).mp nb] with i f g x y
 rw[Nat.card_prod,Nat.cast_mul,Real.log_mul]
 · exact Nat.cast_ne_zero.mpr Nat.card_pos.ne'
 · exact Nat.cast_ne_zero.mpr Nat.card_pos.ne'
lemma info_array (A:Obj.{u}) (B:Obj.{v}) [fa:HFinite A] [fb:HFinite B]:
   info (Arr A B)=hcard A*info B:=by
 have ⟨j,a,b,h,k⟩:=pair_rep_hy A B
 apply ((infoRep (rep_arr h k)).eq_iff
   (Lift.rep_map₂ (· * ·) (Lift.rep_map (Nat.cast:ℕ→ℝ) (rep_hcard h)) (infoRep k))).mpr
 filter_upwards [(rep_finite h).mp fa.out,(rep_finite k).mp fb.out] with i f g
 classical
 let:=Fintype.ofFinite (a i)
 let:=Fintype.ofFinite (b i)
 simp[Nat.card_eq_fintype_card,Real.log_pow]
private lemma boolCard:hcard (fixed Bool)=2:=
 ((rep_hcard (rep_std .first Bool)).eq_iff (rep_std .first (2:ℕ))).mpr
  (.of_forall λ _=> by simp)
private lemma lpow (x:Hy ℝ) (n:ℕ):hlog (x^n)=n*hlog x:=by
 have ⟨j,a,h⟩:=exists_rep_hy x
 have t:Rep j (x^n) (λ i=>a i^n):=by
   induction n with
   | zero=> simp only[pow_zero];exact rep_std _ _
   | succ n ih=> simp only[pow_succ];exact mapRep₂ (· * ·) ih h
 exact ((Lift.rep_map Real.log t).eq_iff
   (mapRep₂ (· * ·) (rep_std j (n:ℝ)) (Lift.rep_map Real.log h))).mpr
   (.of_forall λ _=>Real.log_pow _ _)
lemma info_zmod (n:(Hy ℕ)) [NeZero n]:
  info (HZMod n)=hlog n:=by
 have ⟨j,a,h⟩:=exists_rep_hy n
 have e:hcard (HZMod n)=n:=by
  apply ((rep_hcard (objRep ZMod _ h)).eq_iff h).mpr
  filter_upwards [neq_std h 0 (NeZero.ne n)] with i w
  let:NeZero (a i):= ⟨w⟩
  rw[Nat.card_eq_fintype_card,ZMod.card]
 rw[info,e]
lemma info_grid (n:(Hy ℕ)) [NeZero n]:
  info (EC.HGrid n)=2*hlog n:=by
 rw[info,EC.HGrid.card n (NeZero.ne _),hnatCast_pow,lpow];norm_num
variable (E:EC.Env)
lemma radix_mass:(radix E:(Hy ℝ))=primeBase E:=hnatCast_std _
lemma info_marks:info (Marks E)=m*hlog (master E):=by
 rw[Marks,info_array,info_zmod,master_cast]
 rw[← markerCount_cast,Marker,hcard_hFin]
lemma info_bits:info (Bits E)=hcard Bit*primeLog E:=by
 rw[Bits,info_array,info_zmod,radix_mass,primeLog]
lemma info_letter (i:Level):info (Letter E i)=2*hlog (side E i):=by
 rw[Igneous.Letter,info_grid,side_cast]
lemma info_dummy:info (Dummy E)=48*hlog (step E):=by
 rw[Dummy,info_zmod, ← step_cast]
 rw[hnatCast_pow,lpow];norm_num
lemma info_packet:info (Packet E)=
  info (Marks E)+(info (Bits E)+
   (info (Letters E)+(info (Dummy E)+info (Annex E)))):=by
 rw[← info_prod (Dummy E), ← info_prod (Letters E),
  ← info_prod (Bits E), ← info_prod (Marks E)]
 exact (ask (se25 E) _).use fun _=>rfl
private lemma pi_bound_std {I:Type} {X:I→Type}
  [Finite I] [∀ i,Finite (X i)] [∀ i,Nonempty (X i)] {b:ℝ}
  (h: ∀ i,Real.log (Nat.card (X i))≤b):
  Real.log (Nat.card (∀ i,X i))≤Nat.card I*b:=by
 classical
 let:=Fintype.ofFinite I
 rw[Nat.card_pi,Nat.cast_prod,Real.log_prod (by
  intros;exact Nat.cast_ne_zero.mpr Nat.card_pos.ne')]
 rw[Nat.card_eq_fintype_card, ← Finset.card_univ, ← nsmul_eq_mul, ← Finset.sum_const]
 exact Finset.sum_le_sum (λ i _=>h i)
lemma info_letters_bound:PMuch (2) (info (Letters E)) (Q 451):=by
 have l (r:Row):info (Letter E (rowLevel r))≤Q 201:=by
  rw[info_letter,log_side,height_eq,stride_eq]
  have ⟨p,m⟩:=primeLog_size E
  have r:=(level_range (rowLevel r)).1
  have e:=gm (gp (qG (le_refl 200)) 8) m.weaken
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
   (sub_le_self _ (mul_nonneg (mul_nonneg (by norm_num) r) (pow_nonneg (pow_nonneg (Q_pos 0).le _) _))) (zero_le_one.trans p))
   (by norm_num)).trans ((le_abs_self _).trans (lowCost (Q_pos _) (Q_gap (by decide))
    (gm (by simpa using gn (g:=Q 200) 2) e)))
 have upper:info (Letters E)≤hcard Row*Q 201:=by
  revert l;refine (ask (ad (se25 E) (Q 201)) _).use ?_;rintro⟨⟨⟨_,rk⟩,je⟩,qq⟩ l
  exact pi_bound_std l
 rw[row_card,hnatCast_mul,hnatCast_mul,levelCount_cast,copyCount_cast,hnatCast_ofNat] at upper
 have a:=info_nonneg (Letters E)
 refine gd ((Grow.of_abs_le ?_).trans (gm (gm (qG (by decide:200≤450))
  (gm (by simpa using gn (g:=Q 450) 2) (qG le_rfl))) (qG (by decide:201≤450)))) (Q_gap (by decide))
 rw[abs_of_nonneg a]
 exact upper.trans (le_abs_self _)
lemma info_bits_bound:PMuch (2) (info (Bits E)) (Q 500^8):=by
 have n:(hcard Bit:(Hy ℝ))=slotCount*maskCount*batchCount*2:=by
  unfold Bit BitSlot Mask Batch
  simp only[hcard_prod,hcard_hFin,boolCard,hnatCast_mul,hnatCast_ofNat,mul_assoc]
 rw[info_bits,n,slotCount_cast,maskCount_cast,batchCount_cast]
 have m:=(primeLog_size E).2
 have t:Grow (Q 0) 2 1:=by simpa using gn (g:=Q 0) 2
 have k:=gm (gm ((gm t (gp (qG le_rfl) 1024)).add t) t) m.weaken
 have h:Much 2 ((2*Q 0^1024+2)*2*primeLog E) (Q 500):=gd k (Q_gap (by decide))
 have q:=(Q_pos 500).ne'
 intro e
 have w:=e.mul (Grow.refl ((Q 500^6)⁻¹))
 rw[show Q 500^8=Q 500^2*Q 500^6 by ring,
  show (2*Q 0^1024+2)*Q 500^5*Q 500*2*primeLog E=(2*Q 0^1024+2)*2*primeLog E*Q 500^6 by ring,
  mul_inv_cancel_right₀ (pow_ne_zero _ q),mul_inv_cancel_right₀ (pow_ne_zero _ q)] at w
 apply h
 refine Grow.trans (Grow.of_abs_le ?_) w
 rw[abs_pow]
 exact le_self_pow₀ (by simpa using (Q_large 500).2.abs_lt.le) (by decide)
open Radio
lemma fin_card (n:(Hy ℕ)):hcard (HFin n)=n:=hcard_hFin n
lemma info_packet_bound:PMuch (2) (info (Packet E)) (Q 891):=by
 rw[info_packet,Annex,info_prod,info_marks,info_dummy,Soundings,
  info_array (HFin Radio.echoes),info_zmod,master_cast,fin_card]
 rw[Radio.echoes_cast,log_master,log_step,stride_eq]
 have m:=(primeLog_size E).2;have bh:=info_bits_bound E;have lh:=info_letters_bound E
 have f:=gm (gp (qG (by decide:200≤890)) 8) m.weaken
 have a:=gm (gp (qG (by decide:500≤890)) 1000) f
 have b:=bh.grow.weaken.trans (gp (qG (by decide:500≤890)) 8)
 have l:=lh.grow.weaken.trans (qG (by decide:451≤890))
 have d:=gm (by simpa using gn (g:=Q 890) 48)
  (gm (gp (gp (qG (by decide:0≤890)) 1024) 8) m.weaken)
 exact gd (a.add (b.add (l.add (d.add (a.add (gm (qG le_rfl) f)))))) (Q_gap (by decide))
lemma info_pow_two (n:(Hy ℕ)):info (HFin (2^n))=n*hlog 2:=by
 rw[info,hcard_hFin]
 refine (ask (ad sx n) _).use ?_;rintro⟨_,n⟩;simp[Real.log_pow]
lemma info_bank:info Bank=Radio.slips*((flips*hlog 2)*4):=by
 rw[Bank,info_array,info_prod,info_prod,fin_card,Coin,info_pow_two]
 ring
lemma info_feed:PMuch (2) (info (Feed E)) (Q 1101000):=by
 rw[Feed,info_prod,info_bank]
 rw[slips_cast,flips_cast]
 exact gd (((info_packet_bound E).grow.weaken.trans (qG (by decide))).add
  (gm (qG le_rfl) (gm (gm (qG (by decide)) gl) (by simpa using gn (g:=Q 1100000) 4))))
  (Q_gap (by decide:1100000 < 1101000))
lemma info_stock_eq:
  info (Feedstock E)=info (Feed E)+rooms*info (Feed E):=by
 rw[← show hcard (HFin rooms)=rooms from fin_card _, ← info_array, ← info_prod]
 exact (ask (se25 E) _).use fun _=>rfl
lemma info_stock:PMuch (2) (info (Feedstock E)) (Q 1200000):=by
 rw[info_stock_eq,rooms_cast]
 have k:=(info_feed E).grow.weaken.trans (qG le_rfl)
 exact gd (k.add (gm (qG (by decide)) k)) (Q_gap (by decide))
lemma wordLength_eq:
  wordLength E=hnceil
   ((aepBatch:(Hy ℝ))*(info (Feedstock E)/hlog 2)+hsqrt aepBatch):=by
 exact (ask (se25 E) _).use fun _=>rfl
private lemma ceilBounds {x:(Hy ℝ)} (h:0≤x):x≤hnceil x∧(hnceil x:(Hy ℝ))≤x+1:=by
 revert h;refine (ask (ad sx x) _).use ?_;rintro⟨_,x⟩ h;exact⟨Nat.le_ceil _,(Nat.ceil_lt_add_one h).le⟩
private lemma ceil_add_one {x:(Hy ℝ)} (h:0≤x):(hnceil x:(Hy ℝ))≤x+1:=(ceilBounds h).2
lemma wordLength_bound:PMuch (2) ((wordLength E:(Hy ℝ))) (Q 1401000):=by
 have p:0≤(aepBatch:(Hy ℝ))*(info (Feedstock E)/hlog 2)+hsqrt aepBatch:=by
  exact add_nonneg (mul_nonneg (trop_hnatCast _)
   (div_nonneg (info_nonneg _) ((by norm_num:(0:Hy ℝ)≤1/2).trans hlog_two.1))) (trop_hsqrt _).1
 have n:0≤(wordLength E:(Hy ℝ)):=trop_hnatCast (wordLength E)
 have c:=ceil_add_one p
 rw[wordLength_eq] at n ⊢
 rw[aepBatch_cast] at c n ⊢
 have h:=info_stock E
 have u:=(Q_pos 1400000).le
 have l:0<hlog 2:=lt_of_lt_of_le (by norm_num) hlog_two.1
 have ⟨t,s⟩:=trop_hsqrt (Q 1400000)
 rw[max_eq_left u] at s
 have d:=qG (le_refl 1400000)
 have one:=Grow.refl (g:=Q 1400000) 1
 have v:Grow (Q 1400000) (hlog 2)⁻¹ 2:=Grow.of_abs_le (by
  rw[abs_of_pos (inv_pos.mpr l),abs_of_pos (by norm_num:(0:Hy ℝ)<2),←one_div,div_le_iff₀ l]
  linarith only [hlog_two.1])
 have w:=gm (h.grow.weaken.trans (qG (by decide))) (v.trans (by simpa using gn (g:=Q 1400000) 2))
 rw[← div_eq_mul_inv] at w
 have f:Grow (Q 1400000) (hsqrt (Q 1400000)) 1:=by
  refine (Grow.of_abs_le ?_).trans (d.add one)
  rw[abs_of_nonneg t]
  exact le_trans (by linarith only [s,t,sq_nonneg (hsqrt (Q 1400000)-1)]) (le_abs_self _)
 refine gd ((Grow.of_abs_le ?_).trans (((gm d w).add f).add one)) (Q_gap (by decide))
 rw[abs_of_nonneg n]
 exact c.trans (le_abs_self _)
lemma info_reel:PMuch (2) (info (Radio.Reel E)) (Slack 689000000):=by
 have b:info XTR.Bit=hlog 2:=by rw[info,XTR.Bit,boolCard,hnatCast_ofNat]
 rw[Radio.Reel,XTR.Lane,info_array,info_prod,XTR.Packet,info_array,b,
  Button,fin_card,fin_card]
 rw[replicas_cast]
 have h:=wordLength_bound E
 have k:=gm (h.grow.weaken.trans (qG (by decide:1401000≤509999999))) gl
 have d:=costScale (Slack_positive 690000000).le le_rfl
 exact gd (gm d (((gd k (Q_Slack_gap _)).grow.weaken.trans d).add gl)) (Slack_gap (by decide))
lemma info_pod:PMuch (2) (info (Pod E)) (Slack 688000000):=by
 rw[show info (Pod E)=info (ProdObj Dirt (Radio.Reel E)) by refine (ask (se25 E) _).use ?_;rintro⟨⟨_,rk⟩,je⟩;rfl,info_prod,
  Dirt,info_pow_two]
 rw[dirty_cast]
 have h:=info_reel E
 exact (gd (gm (qG (by decide)) gl) (Q_Slack_gap _)).add
  (gd (h.grow.weaken.trans (costScale (Slack_positive _).le le_rfl)) (Slack_gap (by decide)))
lemma info_registry:PMuch (2) (info (Registry E)) (Q 502):=by
 rw[Registry,GridM,info_array,info_grid,master_cast]
 have axis:(hcard Axis:(Hy ℝ))=hcard Row*(hcard Col:(Hy ℝ)):=by
  rw[Axis,hcard_prod,hnatCast_mul]
 have rn:0≤(hcard Row:(Hy ℝ)):=trop_hnatCast (hcard Row)
 have cn:0≤(hcard Col:(Hy ℝ)):=trop_hnatCast (hcard Col)
 rw[axis,log_master]
 exact gd (gm (gm (costScale rn (row_card_bound.le.trans (Q_strictMono.monotone (by decide)))) (costScale cn col_card_bound.le))
  (gm (by simpa using gn (g:=Q 501) 2) (gm (gp (qG (by decide)) 8) (primeLog_size E).2.weaken))) (Q_gap (by decide))
lemma info_cell:PMuch (2) (info (Cell E)) (Slack 687000000):=by
 rw[Cell,info_prod]
 exact (gd ((info_registry E).grow.weaken.trans (qG (by decide))) (Q_Slack_gap _)).add
  (gd ((info_pod E).grow.weaken.trans (costScale (Slack_positive _).le le_rfl)) (Slack_gap (by decide)))
lemma card_limits_step (i:ℕ) (A:Obj) [fa:HFinite A] [na:Nonempty A]
   (h:info A≤Slack i):
   1≤(hcard A:(Hy ℝ))∧(hcard A:(Hy ℝ))≤Cloud i:=by
 have ⟨j,a,b,u,v⟩:=pair_rep_hy A (Slack i)
 have c:=Lift.rep_map (Nat.cast:ℕ→ℝ) (rep_hcard u)
 have g:=((rep_finite u).mp fa.out).and ((tr_nonempty _ _ u).mp na)
 constructor
 · apply (predRep₂ (· ≤ ·) (rep_std j (1:ℝ)) c).mpr
   filter_upwards [g] with r ⟨f,x⟩
   exact_mod_cast Nat.card_pos (α:=a r)
 · apply (predRep₂ (· ≤ ·) c (Lift.rep_map Real.exp v)).mpr
   filter_upwards [g,(predRep₂ (· ≤ ·) (infoRep u) v).mp h] with r ⟨f,x⟩ w
   exact (Real.log_le_iff_le_exp (Nat.cast_pos.mpr Nat.card_pos)).mp w
private lemma within {i:ℕ} (t:0< i) {x:Hy ℝ} (p:0≤x) (u:x≤Cloud i):
  Grow horizonH x 1:=by
 have m:Much (Cloud i) 1 horizonH:=Cloud_below t
 have g:=costScale (Cloud_pos i).le le_rfl
 refine Grow.trans (Grow.of_abs_le ?_) (Grow.scale_self horizonH)
 rw[abs_of_nonneg p,abs_of_pos (Growth.scale_pos horizonH)]
 exact u.trans ((le_abs_self _).trans ((g.trans_much m).abs_lt.le.trans (le_max_right _ _)))
lemma info_testable {A:Obj} [HFinite A] [Nonempty A] (h:info A≤Slack 1):
  Testable A:=by
 have ⟨a,b⟩:=card_limits_step _ A h
 exact (testable_iff_card A).mpr (within (by decide:0 < 1) (zero_le_one.trans a) b)
instance:Testable (Packet E):=
 info_testable (qCost (by decide) (info_packet_bound E))
instance:Testable (Marks E):=
 info_testable (by rw[info_marks,log_master];exact budget (gm (gp (qG (by decide)) 1000) (gm (gp (qG (by decide)) 8) (primeLog_size E).2.weaken)))
instance:Testable (Bits E):=
 info_testable (budget ((info_bits_bound E).grow.weaken.trans (gp (qG (by decide)) 8)))
instance:Testable (Letters E):=
 info_testable (qCost (by decide) (info_letters_bound E))
instance:Testable (Dummy E):=
 info_testable (by rw[info_dummy,log_step,stride_eq];exact budget (gm (by simpa using gn (g:=Q 509999999) 48) (gm (gp (gp (qG (by decide)) 1024) 8) (primeLog_size E).2.weaken)))
instance:Testable (GridM E):=
 info_testable (by rw[GridM,info_grid,master_cast,log_master];exact budget (gm (by simpa using gn (g:=Q 509999999) 2) (gm (gp (qG (by decide)) 8) (primeLog_size E).2.weaken)))
instance:Testable (HZMod (masterN E)):=
 info_testable (by rw[info_zmod,master_cast,log_master];exact budget (gm (gp (qG (by decide)) 8) (primeLog_size E).2.weaken))
instance:Testable (Registry E):=
 info_testable (qCost (by decide) (info_registry E))
instance:Testable (Pod E):=
 info_testable (sCost (by decide) (info_pod E))
instance:Testable Dirt:=
 info_testable (by rw[Dirt,info_pow_two,dirty_cast];exact budget (gm (qG (by decide)) gl))
instance:Testable Coin:=
 info_testable (by rw[Coin,info_pow_two,flips_cast];exact budget (gm (qG (by decide)) gl))
instance:Testable Bank:=
 info_testable (by rw[info_bank,slips_cast,flips_cast];exact budget (gm (qG (by decide)) (gm (gm (qG (by decide)) gl) (by simpa using gn (g:=Q 509999999) 4))))
instance:Testable (Feedstock E):=
 info_testable (qCost (by decide) (info_stock E))
instance:Testable (Radio.Reel E):=
 info_testable (sCost (by decide) (info_reel E))
end Ramp
-- OAI.NumberTheory.RankCircuits.Archive.Actor
namespace Igneous
open NSA Growth ScaleSeq
def ensemble {I A:Type*} (p:Equiv.Perm I) (f:I→Equiv.Perm A):
  Equiv.Perm (I×A) where
 toFun x:=(p x.1,f x.1 x.2)
 invFun x:=(p⁻¹ x.1,(f (p⁻¹ x.1))⁻¹ x.2)
 left_inv:=by intro x;simp
 right_inv:=by intro x;simp
namespace Rack
variable {E:EC.Env} {r:Rack} {u:EC.Job E}
abbrev Actor (r:Rack) (u:EC.Job E):=r.Tile×r.Cell u
abbrev Stroke (r:Rack) (u:EC.Job E):=r.Tile→ r.Registry u
def actorShift (x:r.Stroke u):Equiv.Perm (r.Actor u):=
 ensemble 1 (λ b=>cellShift (x b))
lemma actorShift_apply (x:r.Stroke u) (a:r.Actor u):
  actorShift x a=(a.1,x a.1+a.2.1,a.2.2):=rfl
lemma actorShift_zero:actorShift (0:r.Stroke u)=1:=by
 apply Equiv.ext;intro a;simp[actorShift_apply]
lemma actorShift_add (x y:r.Stroke u):
  actorShift (x+y)=actorShift x*actorShift y:=by
 apply Equiv.ext;intro a;simp[actorShift_apply,add_assoc]
def moveActor (u:EC.Job E) (s:r.Move):Equiv.Perm (r.Actor u):=
 ensemble s.perm (λ b=>paintCell u (s.paint b))
lemma moveActor_apply (s:r.Move) (a:r.Actor u):
  moveActor u s a=(s.perm a.1,paintCell u (s.paint a.1) a.2):=rfl
lemma moveActor_one (u:EC.Job E):
  moveActor u (1:r.Move)=1:=by
 apply Equiv.ext
 intro a
 rw[moveActor_apply,PaintedPerm.paint_one,paintCell_one]
 rfl
lemma moveActor_mul (u:EC.Job E) (s t:r.Move):
  moveActor u (s*t)=moveActor u s*moveActor u t:=by
 apply Equiv.ext
 intro a
 rw[moveActor_apply,PaintedPerm.paint_mul,paintCell_mul]
 rfl
def moveStroke (s:r.Move) (x:r.Stroke u):r.Stroke u:=
 λ b=>tug (s.paint b) (x (s.perm b))
lemma moveActor_shift (s:r.Move) (x:r.Stroke u):
  moveActor u s*actorShift (moveStroke s x)=actorShift x*moveActor u s:=by
 apply Equiv.ext;intro a
 exact Prod.ext rfl (paintCell_shift (s.paint a.1) (x (s.perm a.1)) a.2)
end Rack
variable {E:EC.Env}
abbrev Actor (E:EC.Env):=ProdObj Tile (Cell E)
abbrev Stroke (E:EC.Env):=Arr Tile (Registry E)
def actorShift (x:Stroke E):HPerm (Actor E):= (by refine (im (ad (se25 E) x) _).pick ?_;rintro⟨_,x⟩;exact Rack.actorShift x)
def moveActor (E:EC.Env) (s:Move):HPerm (Actor E):=
 (by refine (im (ad (se25 E) s) _).pick ?_;rintro⟨⟨_,je⟩,s⟩;exact Rack.moveActor je s)
def moveStroke (s:Move) (x:Stroke E):Stroke E:=
 (by refine (im (ad (ad (se25 E) s) x) _).pick ?_;rintro⟨⟨_,s⟩,x⟩;exact Rack.moveStroke s x)
open OAI.NumberTheory.RankCircuits.NSA.Pin21 renaming prev→w6,pushV→p6,here2→j6,here1→h6,emptyV→e6,dataD→d6
open EC
private lemma act26 (E:Env):Val (se25 E) (Actor E) (fun t=>t.1.2.Actor t.2):= (im (se25 E) (Actor E)).val
private lemma st26 (E:Env):Val (se25 E) (Stroke E) (fun t=>t.1.2.Stroke t.2):= (im (se25 E) (Stroke E)).val
lemma moveActor_one (E:EC.Env):moveActor E 1=1:=by
 refine (ask (se25 E) _ (by constructor;apply eqV;exact (by apply d6;apply p6;apply p6;apply p6;exact e6;exact h6;exact here;exact (by apply d6;apply p6;exact e6;exact h6;rfl;rfl);rfl;rfl);exact (by apply d6;apply p6;exact e6;exact (act26 E);rfl;rfl))).use ?_;rintro _;exact Rack.moveActor_one _
lemma moveActor_mul (E:EC.Env) (s t:Move):
  moveActor E (s*t)=moveActor E s*moveActor E t:=by
 refine (ask (ad (ad (se25 E) s ⟨_,(prev mv26)⟩) t ⟨_,(prev (prev mv26))⟩) _ (by constructor;apply eqV;exact (by apply d6;apply p6;apply p6;apply p6;exact e6;exact (w6 j6);exact j6;exact (by apply d6;apply p6;apply p6;apply p6;exact e6;exact (w6 j6);exact h6;exact here;rfl;rfl);rfl;rfl);exact (by apply d6;apply p6;apply p6;apply p6;apply p6;apply p6;exact e6;exact (w6 (w6 (act26 E)));exact (w6 (w6 (act26 E)));exact (w6 (w6 (act26 E)));exact (by apply d6;apply p6;apply p6;apply p6;exact e6;exact (w6 j6);exact j6;exact here;rfl;rfl);exact (by apply d6;apply p6;apply p6;apply p6;exact e6;exact (w6 j6);exact j6;exact h6;rfl;rfl);rfl;rfl))).use ?_;rintro⟨⟨_,s⟩,t⟩;exact Rack.moveActor_mul ..
lemma moveActor_shift (s:Move) (x:Stroke E):
  moveActor E s*actorShift (moveStroke s x)=actorShift x*moveActor E s:=by
 refine (ask (ad (ad (se25 E) s ⟨_,w6 mv26⟩) x ⟨_,w6 (st26 E)⟩) _ (by constructor;apply eqV;exact (by apply d6;apply p6;apply p6;apply p6;apply p6;apply p6;exact e6;exact (w6 (w6 (act26 E)));exact (w6 (w6 (act26 E)));exact (w6 (w6 (act26 E)));exact (by apply d6;apply p6;apply p6;apply p6;exact e6;exact (w6 j6);exact j6;exact (by apply d6;apply p6;apply p6;apply p6;apply p6;exact e6;exact (w6 j6);exact j6;exact h6;exact here;rfl;rfl);rfl;rfl);exact (by apply d6;apply p6;apply p6;apply p6;exact e6;exact (w6 j6);exact j6;exact h6;rfl;rfl);rfl;rfl);exact (by apply d6;apply p6;apply p6;apply p6;apply p6;apply p6;exact e6;exact (w6 (w6 (act26 E)));exact (w6 (w6 (act26 E)));exact (w6 (w6 (act26 E)));exact (by apply d6;apply p6;apply p6;apply p6;exact e6;exact (w6 j6);exact j6;exact h6;rfl;rfl);exact (by apply d6;apply p6;apply p6;apply p6;exact e6;exact (w6 j6);exact j6;exact here;rfl;rfl);rfl;rfl))).use ?_;rintro⟨⟨_,s⟩,x⟩;exact Rack.moveActor_shift ..
instance Rack.tiles (r:Rack):Nonempty r.Tile:=Fin.pos_iff_nonempty.mp (Frames.length_pos _)
instance hasTile:Nonempty Tile:=by refine (ask sr25 _).use ?_;rintro _;exact Rack.tiles _
example:Nonempty (Actor E):=inferInstance
example:HFinite (Actor E):=inferInstance
lemma actor_log (E:EC.Env):
  PMuch (2) (hlog (hcard (Actor E))) (Slack 680000000):=by
 change PMuch (2) (Ramp.info (ProdObj Tile (Cell E))) (_)
 rw[Ramp.info_prod]
 have:Ramp.info Tile=hlog tileCount:=by rw[Ramp.info,Tile,hcard_hFin]
 rw[this]
 exact (Ramp.gd ((Grow.of_abs_le (g:=Q 509999999) (by
  rw[abs_of_nonneg tileCount_log.1];exact tileCount_log.2.trans (le_abs_self _)):
  Grow (Q 509999999) (hlog tileCount) ((Q 500^1000)^4)).trans
  (Ramp.gp (Ramp.gp (Ramp.qG (by decide)) 1000) 4)) (Q_Slack_gap _)).add
  (Ramp.gd ((Ramp.info_cell E).grow.weaken.trans (Ramp.costScale (Slack_positive _).le le_rfl))
   (Slack_gap (by decide)))
lemma actor_card (E:EC.Env):
  1≤(hcard (Actor E):(Hy ℝ))∧(hcard (Actor E):(Hy ℝ))≤Cloud 680000000:=
 Ramp.card_limits_step _ _ ((le_abs_self _).trans (by simpa only[abs_of_pos (Slack_positive _)] using! (actor_log E).abs_lt.le))
example:Testable (Actor E):=inferInstance
end Igneous
-- OAI.NumberTheory.RankCircuits.Leaf.Platform
namespace Leaf
open NSA Growth ScaleSeq Igneous Ramp
abbrev EPR (_:EC.Env):=fixed Unit
instance:Nonempty (fixed Unit):= ⟨std ()⟩
open NSA.P743Read NSA.Transfer NSA.ShelfModel
lemma unitCard:hcard (fixed Unit)=1:=by
 exact ((rep_hcard (rep_std .first Unit)).eq_iff (rep_std .first (1:ℕ))).mpr
  (.of_forall λ _=> by simp)
instance:Testable (fixed Unit):=by
 refine⟨inferInstance,0,?_⟩
 rw[unitCard]
 have ⟨j,_,h⟩:=exists_rep_hy horizonN
 exact (rep_under h (rep_std j (1:ℕ)) 0).mpr (.of_forall λ _=> by simp)
end Leaf
-- OAI.NumberTheory.RankCircuits.Archive.Pack
namespace Igneous
open Igneous NSA Growth ScaleSeq Square
abbrev Active (E:EC.Env):=ProdObj (Actor E) (Leaf.EPR E)
abbrev Facade (E:EC.Env):=(field E).arch
def radixCopies:=hnfloor (Cloud 649999989)
def scratchCopies:=hnfloor (Cloud 649999996)
abbrev addrBits:=SlackN 649999997
def addrPow:(Hy ℕ):=2^addrBits
def extraCopies (E:EC.Env):=
 hnceil ((addrPow:(Hy ℝ))/(hcard (Active E)*(hcard (Facade E):(Hy ℝ))))
abbrev Radix:=HFin radixCopies
abbrev Scratch:=HFin scratchCopies
abbrev Extra (E:EC.Env):=HFin (extraCopies E)
abbrev Pack (E:EC.Env):=ProdObj (ProdObj (Facade E) (ProdObj (Extra E) Scratch)) Radix
abbrev Addr (E:EC.Env):=ProdObj (Active E) (ProdObj (Facade E) (Extra E))
variable (E:EC.Env)
open NSA.Transfer NSA.Transfer.Prog NSA.ShelfModel NSA.P743Read Ramp
lemma card_prod (A B:Obj):
  (hcard (ProdObj A B):(Hy ℝ))=hcard A*(hcard B:(Hy ℝ)):=by
 rw[hcard_prod,hnatCast_mul]
lemma active_card:
  1≤(hcard (Active E):(Hy ℝ))∧(hcard (Active E):(Hy ℝ))≤Cloud 680000000:=by
 rw[Active,card_prod,show (hcard (Leaf.EPR E):(Hy ℝ))=1 by rw[Leaf.EPR,Leaf.unitCard,hnatCast_one],mul_one]
 exact actor_card E
instance arch_nonempty (k:NF):Nonempty k.arch:=by
 refine (ask (ad sx k) _).use ?_;rintro⟨_,k⟩;unfold Arch;infer_instance
private lemma arch_eq (k:NF):(hcard k.arch:Hy ℝ)=k.dg:=by
 refine (ask (ad sx k) _).use ?_;rintro⟨_,k⟩;simp[Arch,NumberField.Embeddings.card,Nat.card_eq_fintype_card]
private lemma scaleCost {x:Hy ℝ} (h:(QS 1000000).Mod x):x≤Slack 680000000:=by
 have e:=h.mono (QS_strictMono.monotone (by decide:1000000≤509999999))
 have p:=(QS 509999999).two_le
 have c:Grow (Q 509999999) (scale (QS 509999999).v) 1:=by
  rw[scale,abs_of_nonneg ((by norm_num:(0:Hy ℝ)≤2).trans p),max_eq_right p]
  exact (Scale.v_of _ (Q_below _)).1
 have d:=Grow.mono_scale e c
 exact (le_abs_self _).trans (by simpa only[abs_of_pos (Slack_positive _)] using
  (d.trans_much (Q_Slack_gap 680000000)).abs_lt.le)
private lemma fieldCost {x:Hy ℝ} (h:Grow 2 x (Q 200^8)):(QS 200000000).Mod x:=
 h.weaken.trans (((Scale.of_le (h:=Q_below 200)).mp (QS_strictMono.monotone (by decide:200≤200000000))).pow 8)
lemma arch_card:
  1≤(hcard (field E).arch:(Hy ℝ))∧(hcard (field E).arch:(Hy ℝ))≤Cloud 680000000:=by
 apply Ramp.card_limits_step
 unfold Ramp.info
 rw[arch_eq]
 exact scaleCost ((field_deg E).2.weaken.trans (((Scale.of_le (h:=Q_below 200)).mp (QS_strictMono.monotone (by decide:200≤1000000))).pow 8))
instance:Testable (field E).arch:=by
 rw[testable_iff_card]
 exact within (by decide:0 < 680000000) (zero_le_one.trans (arch_card E).1) (arch_card E).2
private lemma natFloor (x:(Hy ℝ)) (p:0≤x):
   x-1< hnfloor x∧(hnfloor x:(Hy ℝ))≤x:=by
 revert p;refine (ask (ad sx x) _).use ?_;rintro⟨_,x⟩ p;exact⟨Nat.sub_one_lt_floor _,Nat.floor_le p⟩
lemma radixCopies_bounds:
  Cloud 649999989 - 1< radixCopies∧(radixCopies:(Hy ℝ))≤Cloud 649999989:=
 natFloor _ (Cloud_pos _).le
lemma scratchCopies_bounds:
  Cloud 649999996 - 1< scratchCopies∧(scratchCopies:(Hy ℝ))≤Cloud 649999996:=
 natFloor _ (Cloud_pos _).le
lemma addrPow_bounds:
   Cloud 649999998≤(addrPow:(Hy ℝ))∧(addrPow:(Hy ℝ))≤Cloud 649999997:=by
 have e:(addrPow:Hy ℝ)=hexp ((addrBits:Hy ℝ)*hlog 2):=by
   refine (ask (ad sx addrBits) _).use ?_;rintro⟨_,addrBits⟩;simp[Real.exp_nat_mul,Real.exp_log (by norm_num:(0:ℝ)<2)]
 have m {x y:Hy ℝ} (p:x≤y):hexp x≤hexp y:=by
   revert p;refine (ask (ad (ad sx x) y) _).use ?_;rintro⟨⟨_,x⟩,y⟩ p;exact Real.exp_le_exp.mpr p
 rw[e,addrBits,SlackN_cast]
 constructor <;> apply m
 · have t:=costScale (Slack_positive 649999998).le le_rfl
   have r:=lowCost (Slack_positive _) (Slack_gap (by decide:649999997 < 649999998)) (t.add t)
   apply le_trans _ (mul_le_mul_of_nonneg_left hlog_two.1 (Slack_positive _).le)
   linarith only [(le_abs_self _).trans r]
 · exact mul_le_of_le_one_right (Slack_positive _).le hlog_two.2
lemma addrExact:
  (addrPow:(Hy ℝ))≤(hcard (Addr E):(Hy ℝ))∧
  (hcard (Addr E):(Hy ℝ))≤addrPow+hcard (Active E)*(hcard (Facade E):(Hy ℝ)):=by
 rw[Addr,card_prod,card_prod (Facade E),←mul_assoc,hcard_hFin]
 have p:=active_card E;have q:=arch_card E;have f:=addrPow_bounds
 have hy:=mul_pos (zero_lt_one.trans_le p.1) (zero_lt_one.trans_le q.1)
 have c:=ceilBounds (div_nonneg ((Cloud_pos _).le.trans f.1) hy.le)
 exact⟨(div_le_iff₀' hy).mp c.1,(le_div_iff₀' hy).mp (by rw[add_div,div_self hy.ne'];exact c.2)⟩
private lemma cloudLt {i j:ℕ} (t:i<j):Cloud j≤Cloud i:=
 (le_abs_self _).trans (lowCost (Cloud_pos _) (Cloud_gap t) (costScale (Cloud_pos _).le le_rfl))
private lemma cloudG {i j:ℕ} (t:i<j) {x:Hy ℝ} (p:0≤x) (u:x≤Cloud j):Grow (Cloud i) x 1:=
 costScale p (u.trans (cloudLt t))
private lemma cloudB {i j:ℕ} (t:i<j) {x:Hy ℝ} (h:Grow (Cloud j) x 1):x≤Cloud i:=
 (le_abs_self _).trans (lowCost (Cloud_pos _) (Cloud_gap t) h)
lemma extraCopies_bounds:
   0<(extraCopies E:(Hy ℝ))∧(extraCopies E:(Hy ℝ))≤Cloud 649999996:=by
 have e:=addrExact E
 rw[Addr,card_prod,card_prod (Facade E),hcard_hFin] at e
 have aa:=active_card E;have bb:=arch_card E;have ab:=addrPow_bounds
 rw[←mul_assoc] at e
 have p:=one_le_mul_of_one_le_of_one_le aa.1 bb.1
 have f:=mul_pos (zero_lt_one.trans_le aa.1) (zero_lt_one.trans_le bb.1)
 constructor
 · exact pos_of_mul_pos_right ((Cloud_pos _).trans_le (ab.1.trans e.1)) f.le
 apply le_trans _ (cloudB (by decide :649999996<649999997)
   ((costScale ((Cloud_pos _).le.trans ab.1) ab.2).add
     (gm (cloudG (by decide) (zero_le_one.trans aa.1) aa.2) (cloudG (by decide) (zero_le_one.trans bb.1) bb.2))))
 exact (le_mul_of_one_le_left (pos_of_mul_pos_right ((Cloud_pos _).trans_le (ab.1.trans e.1)) f.le).le p).trans e.2
private lemma fin_ne {n:(Hy ℕ)} (h:0<(n:(Hy ℝ))):Nonempty (HFin n):=by
 revert h;refine (ask (ad sx n) _).use ?_;rintro⟨_,n⟩ h;exact Fin.pos_iff_nonempty.mp (by exact_mod_cast h)
private lemma floor_pos {i:ℕ} {x:Hy ℝ} (h:Cloud i - 1< x):0< x:=by
 have g:=(Cloud_growth i).2.1.abs_lt
 rw[abs_one,abs_of_pos (Cloud_pos i)] at g
 exact (sub_pos.mpr g).trans h
private lemma fin_test {n:(Hy ℕ)} (h:Growth.Grow (horizonH) ((n:(Hy ℝ))) (1)):
  Testable (HFin n):=by rwa [testable_iff_card,hcard_hFin]
instance:Nonempty Radix:=fin_ne (floor_pos radixCopies_bounds.1)
instance:Nonempty Scratch:=fin_ne (floor_pos scratchCopies_bounds.1)
instance:Nonempty (Extra E):=fin_ne (extraCopies_bounds E).1
instance:Testable Radix:=fin_test (within (by decide:0 < 649999989)
 (floor_pos radixCopies_bounds.1).le radixCopies_bounds.2)
instance:Testable Scratch:=fin_test (within (by decide:0 < 649999996)
 (floor_pos scratchCopies_bounds.1).le scratchCopies_bounds.2)
instance:Testable (Extra E):=fin_test (within (by decide:0 < 649999996)
 (extraCopies_bounds E).1.le (extraCopies_bounds E).2)
set_option synthInstance.maxSize 2048 in
example:Testable (ProdObj (Active E) (Pack E)):=inferInstance
lemma pack_card:
  0<(hcard (Pack E):(Hy ℝ))∧(hcard (Pack E):(Hy ℝ))≤Cloud 649999988:=by
 rw[Pack,card_prod,card_prod,card_prod,hcard_hFin,hcard_hFin,hcard_hFin]
 have aa:=arch_card E;have ee:=extraCopies_bounds E
 have ss:=scratchCopies_bounds;have rr:=radixCopies_bounds
 have s:=floor_pos ss.1
 have r:=floor_pos rr.1
 have a:=zero_lt_one.trans_le aa.1
 exact⟨mul_pos (mul_pos a (mul_pos ee.1 s)) r,cloudB (by decide :649999988<649999989)
  (gm (gm (cloudG (by decide) a.le aa.2)
   (gm (cloudG (by decide) ee.1.le ee.2) (cloudG (by decide) s.le ss.2))) (costScale r.le rr.2))⟩
end Igneous
-- OAI.NumberTheory.RankCircuits.Archive.Foundation
section
open Igneous NSA Growth ScaleSeq Square
structure Filing where
 E:EC.Env
 effective:PNT.Effective
 Spect:Obj.{0}
 [indices:HIdx Spect]
 [nonempty:Nonempty Spect]
 even:Even (hcard Spect)
 spect_mod:gS.Mod (hlog (hcard Spect))
 staff:Staff E
 K0:(Hy ℝ)
 bound_K0:1≤K0∧Growth.Grow (2) (K0) (1)
namespace Filing
instance (z:Filing):HIdx z.Spect:=z.indices
instance (z:Filing):Nonempty z.Spect:=z.nonempty
variable (z:Filing)
abbrev k:=field z.E
abbrev job:=Igneous.job z.E
abbrev ambient:Ambient where
 k:=z.k
 kit:=z.staff.kit
 complex:=field_complex z.E
 K0:=z.K0
 bound_K0:=z.bound_K0
lemma kit_mod:
  (QS 200).Mod (z.k.kitCost z.staff.kit):=z.staff.kit_mod
lemma rd_mod:(QS 200).Mod z.k.rd:=z.staff.rd_mod
abbrev paramsAt (s:Camp) (L:Obj.{0}) [HFinite L] [Nonempty L]:Params where
 toAmbient:=z.ambient
 toSettings:=s.settings z.E L
 fits:= {
  log_dg:=show s.u.Mod (hlog z.k.dg) from fieldCost (field_deg z.E).2
  rd:=show s.u.Mod z.k.rd from z.rd_mod.mono (QS_strictMono.monotone (by decide))
  kit:=show s.u.Mod (z.k.kitCost z.staff.kit) from z.kit_mod.mono (QS_strictMono.monotone (by decide))
  ram:=λ p h=>s.bad_mem z.E p (z.staff.ram _ h)
 }
set_option synthInstance.maxSize 2048 in
abbrev lanes:=ProdObj z.Spect (ProdObj (Active z.E) (Pack z.E))
set_option synthInstance.maxSize 2048 in
abbrev params:=z.paramsAt .main z.lanes
set_option synthInstance.maxSize 2048 in
lemma spect_card:
  1≤(hcard z.Spect:(Hy ℝ))∧(hcard z.Spect:(Hy ℝ))≤Cloud 680000000:=
 Ramp.card_limits_step _ _ (scaleCost z.spect_mod)
set_option synthInstance.maxSize 2048 in
instance:Testable z.Spect:=by
 rw[testable_iff_card]
 exact Ramp.within (by decide:0 < 680000000) (zero_le_one.trans z.spect_card.1) z.spect_card.2
set_option synthInstance.maxSize 2048 in
example:Testable z.lanes:=inferInstance
set_option synthInstance.maxSize 2048 in
lemma lanes_card:(hcard z.lanes:(Hy ℝ))≤Cloud 640000000:=by
 rw[lanes,card_prod,card_prod]
 have ss:=z.spect_card;have aa:=active_card z.E;have pp:=pack_card z.E
 exact cloudB (by decide :640000000<649999988)
  (Ramp.gm (cloudG (by decide) (zero_le_one.trans ss.1) ss.2)
   (Ramp.gm (cloudG (by decide) (zero_le_one.trans aa.1) aa.2) (Ramp.costScale pp.1.le pp.2)))
end Filing
end
-- OAI.NumberTheory.RankCircuits.Archive.Record
section
open Igneous NSA Growth ScaleSeq Square
namespace Square
set_option synthInstance.maxSize 2048 in
structure Shell (q:Params) where
 motor:Motor q
 liner:Liner true ⟨q,motor⟩
 printing:Printing (plain:=true) ⟨⟨q,motor⟩,liner⟩
set_option synthInstance.maxSize 2048 in
abbrev Shell.plates {q} (s:Shell q):Plates true:=
 ⟨⟨⟨q,s.motor⟩,s.liner⟩,s.printing⟩
set_option synthInstance.maxSize 2048 in
structure Moor (t:Plates true) where
 pages:Pages t
 unit_eq:t.unit=1
 discount:PMuch (t.h.v) (t.rate.val) (1)
 price_page:PricePage t
 anchor:Anchorage ⟨⟨t,pages⟩,unit_eq,discount,price_page⟩
 grid:GridAction t.toSheets
set_option synthInstance.maxSize 2048 in
structure Dock (q:Params) where
 shell:Shell q
 moor:Moor shell.plates
set_option synthInstance.maxSize 2048 in
abbrev Dock.station {q} (s:Dock q):Station:=
 ⟨⟨⟨s.shell.plates,s.moor.pages⟩,s.moor.unit_eq,s.moor.discount,s.moor.price_page⟩,s.moor.anchor,s.moor.grid⟩
set_option synthInstance.maxSize 2048 in
lemma Dock.ofStation {q:Params} (z:Station) (e:z.toParams=q):
  ∃ s:Dock q,s.station=z:=by
 subst q
 exact⟨⟨⟨z.motor,z.liner,z.printing⟩,⟨z.pages,z.unit_eq,z.discount,z.price_page,z.anchor,z.grid⟩⟩,rfl⟩
end Square
set_option synthInstance.maxSize 2048 in
structure Archive extends Filing where
 dock:Dock toFiling.params
namespace Archive
set_option synthInstance.maxSize 2048 in
abbrev main (z:Archive):=z.dock.station
set_option synthInstance.maxSize 2048 in
instance (z:Archive):Pages z.main.toPlates:=z.main.pages
set_option synthInstance.maxSize 2048 in
instance (z:Archive):PricePage z.main.toPlates:=z.main.price_page
set_option synthInstance.maxSize 2048 in
instance (z:Archive):z.main.C.Compact:=z.main.compact
open NSA.P743Read NSA.ShelfModel in
set_option synthInstance.maxSize 2048 in
instance:Camp.main.G.Pocket:=by
 constructor
 have h:logHorizonCore≤hlog horizonH:=by
   have ⟨j,_,_,p,q⟩:=pair_rep_hy logHorizonCore horizonH
   apply (predRep₂ (· ≤ ·) p (Lift.rep_map Real.log q)).mpr
   exact ((predRep₂ (· ≤ ·) (Lift.rep_map Real.exp p) q).mp horizonH_bounds.1).mono
     λ _ e=>(Real.le_log_iff_exp_le ((Real.exp_pos _).trans_le e)).mpr e
 intro a
 apply Slack_horizon_gap (i:=600000000) (by decide)
 refine (Grow.of_abs_le ?_).trans (a.mono_scale ?_)
 · rw[abs_of_pos logHorizonCore_pos];exact h.trans (le_abs_self _)
 · have v:=(SlackS 600000000).two_le
   rw[scale,abs_of_nonneg ((by norm_num:(0:Hy ℝ)≤2).trans v),max_eq_right v]
   exact (SlackS_cmp 600000000).1
set_option synthInstance.maxSize 2048 in
instance (z:Archive) (g:Scale) [Fact (g< Camp.main.G)]:
  Arena.BoxCompact (z.main.C.views g):=z.main.box g
set_option synthInstance.maxSize 2048 in
example (z:Archive):Pages z.main.toPlates:=inferInstance
set_option synthInstance.maxSize 2048 in
example (z:Archive):z.main.C.Compact:=inferInstance
set_option synthInstance.maxSize 2048 in
example (z:Archive):z.main.G.Pocket:=inferInstance
end Archive
end
-- OAI.NumberTheory.RankCircuits.Archive.Lane
section
open Igneous NSA Growth ScaleSeq Square
namespace Archive
variable (z:Archive)
set_option synthInstance.maxSize 2048 in
lemma main_primes (p:HPrime):z.main.Has p↔p.num≤Q 100000000:=
 Camp.main.mem_primes _
set_option synthInstance.maxSize 2048 in
lemma main_n:z.main.n=pencilWidthN:=rfl
set_option synthInstance.maxSize 2048 in
lemma main_slots:hiSlot.Good z.main.u:=by
 have a:=good_hi
 have u:=QS_strictMono.monotone (by decide:10000000≤200000000)
 exact⟨⟨a.1.1.mono u,a.1.2.1.mono u,a.1.2.2.mono u⟩,a.2.1.mono u,a.2.2.mono u⟩
end Archive
namespace Igneous
variable (E:EC.Env)
set_option synthInstance.maxSize 2048 in
def TestPrime (p:HPrime):=P743Read.pred₂ (λ (j:EC.Job E) q=>j.Test q) (job E) p
end Igneous
namespace Archive
open Harp.Stencil NSA.Transfer NSA.ShelfModel NSA.P743Read
private lemma main26 (E:EC.Env) (p:HPrime) (hcap:p.num≤Q 100000000)
 (h:PMuch (2) (1) (p.num)):TestPrime E p:=by
 have ha:std (E.C:ℝ)<p.num:=by
  have a:=((grow_std (E.C:ℝ)).trans_much h).abs_lt
  rw[abs_of_pos p.num_pos] at a
  exact (le_abs_self _).trans_lt a
 have hb:p.num≤master E:=by
  exact hcap.trans ((high (expU_large 0).1 (Q_expU_gap 100000000 0).2).trans
   ((high (expJ_large 6).1 (expU_expJ_gap 0 6).2).trans (high (master_pos E) (master_size E).2.1)))
 revert ha hb
 refine (ask (ad (ad sx (job E)) p) _).use ?_
 rintro ⟨⟨_,j⟩,q⟩ x y
 exact ⟨fun hn=>x.not_ge (by exact_mod_cast E.bad_le q hn),by exact_mod_cast y⟩
set_option synthInstance.maxSize 2048 in
lemma main_test (z:Archive) (p:HPrime) (hp:z.main.Has p)
   (h:PMuch (2) (1) (p.num)):TestPrime z.E p:=by
 exact main26 z.E p ((z.main_primes p).mp hp) h
end Archive
end
-- OAI.NumberTheory.RankCircuits.Archive.Lift
section
open Igneous NSA Growth ScaleSeq Square
namespace Igneous
variable (E:EC.Env)
abbrev ActorMat:=(field E).mat (Actor E) (Actor E)
abbrev ActiveMat:=(field E).mat (Active E) (Active E)
abbrev awaken:ActorMat E→ActiveMat E:=(field E).strand _
lemma awaken_clone:NF.Clones (awaken E):=
 (field E).clones_strand ..
end Igneous
namespace Archive
variable (z:Archive)
set_option synthInstance.maxSize 2048 in
def mainLift (A:ActiveMat z.E):z.main.mat:=
 z.k.ditto z.Spect (z.k.strand (Pack z.E) A)
set_option synthInstance.maxSize 2048 in
lemma mainLift_clone:NF.Clones z.mainLift:=
 (z.k.clones_ditto ..).comp (z.k.clones_strand ..)
set_option synthInstance.maxSize 2048 in
example (A B:ActorMat z.E):
  z.mainLift (awaken z.E (A+B))=
   z.mainLift (awaken z.E A)+z.mainLift (awaken z.E B):=by
 rw[(awaken_clone z.E).add,z.mainLift_clone.add]
end Archive
end
-- OAI.NumberTheory.RankCircuits.Grid.Permute
namespace Square.NF
open NSA
variable (k:NF) {I:Obj.{0}}
open Classical in
def pm (f:HPerm I):k.mat I I:=
 (by refine (im (ad (ad (ad sx k) I) f) _).pick ?_;rintro⟨⟨⟨_,k⟩,I⟩,f⟩;exact Matrix.of λ i j=>if i=f j then 1 else 0)
lemma pm_apply (f:HPerm I) (i j:I) [Decidable (i=f j)]:
   k.pm f i j=if i=f j then 1 else 0:=by
 split <;> rename_i h <;> revert h <;> refine (ask (ad (ad (ad (ad (ad sx k) I) f) i) j) _).use ?_ <;> rintro⟨⟨⟨⟨⟨_,k⟩,I⟩,f⟩,i⟩,j⟩ h <;> simp[h] <;> exact h
lemma ok_pm (f:HPerm I):OK (k.pm f):=by
 refine (ask (ad (ad (ad sx k) I) f) _).use ?_;rintro⟨⟨⟨_,k⟩,I⟩,f⟩;intro i j;simp only[Matrix.of_apply];split
 · exact isIntegral_one
 · exact isIntegral_zero
variable [h:HFinite I]
lemma ht_pm (f:HPerm I):ht (k.pm f)=0:=by
 have hh:=h.out
 revert hh;refine (ask (ad (ad (ad sx k) I) f) _).use ?_;rintro⟨⟨⟨_,k⟩,I⟩,f⟩ hh;letI:Finite I:=hh;classical
 let:=Fintype.ofFinite I
 refine le_antisymm (rowHt_le.mpr ⟨le_rfl, ?_⟩) (rowHt_nonneg _)
 intro φ i
 simp only[Matrix.of_apply]
 obtain⟨j,rfl⟩:=f.surjective i
 simp[apply_ite]
lemma clears_pm (f:HPerm I):Clears (k.pm f) 1 0:=by
 rw[← k.ht_pm f];have g:=k.ok_pm f
 revert g;refine (ask (ad (ad (ad sx k) I) f) _).use ?_;rintro⟨⟨⟨_,k⟩,I⟩,f⟩ g;exact g.clear
lemma price_pm (f:HPerm I):price (k.pm f)=0:=
 le_antisymm (k.clears_pm f).price (price_nonneg _)
omit h in
lemma pm_one:k.pm (1:HPerm I)=1:=by
 refine (ask (ad (ad sx k) I) _).use ?_;rintro⟨⟨_,k⟩,I⟩;classical
 ext i j
 by_cases hij:i=j <;> simp[Matrix.one_apply,hij]
variable {k}
lemma mul_pm_apply (A:k.mat I I) (f:HPerm I) (i j:I):
  (A*k.pm f) i j=A i (f j):=by
 refine (ask (ad (ad ((ask (ad (ad (ad (ad sx k) I) A) f) (IsHFinite I)).keep (inferInstance:HFinite I).out) i) j) _).use ?_;rintro⟨⟨⟨⟨⟨⟨⟨_,k⟩,I⟩,A⟩,f⟩,fI⟩,i⟩,j⟩;letI:Finite I:=fI;classical
 let:=Fintype.ofFinite I
 simp[Matrix.mul_apply]
lemma pm_mul_apply (f:HPerm I) (A:k.mat I I) (i j:I):
  (k.pm f*A) (f i) j=A i j:=by
 refine (ask (ad (ad ((ask (ad (ad (ad (ad sx k) I) A) f) (IsHFinite I)).keep (inferInstance:HFinite I).out) i) j) _).use ?_;rintro⟨⟨⟨⟨⟨⟨⟨_,k⟩,I⟩,A⟩,f⟩,fI⟩,i⟩,j⟩;letI:Finite I:=fI;classical
 let:=Fintype.ofFinite I
 simp[Matrix.mul_apply]
variable (k)
lemma pm_mul (f g:HPerm I):k.pm (f*g)=k.pm f*k.pm g:=by
 refine (ask ((ask (ad (ad (ad (ad sx k) I) f) g) (IsHFinite I)).keep (inferInstance:HFinite I).out) _).use ?_;rintro⟨⟨⟨⟨⟨_,k⟩,I⟩,f⟩,g⟩,fI⟩;letI:Finite I:=fI;classical
 let:=Fintype.ofFinite I
 ext i j
 by_cases hij:i=f (g j) <;> simp[Matrix.mul_apply,hij]
lemma full_pm (f:HPerm I):Full (k.pm f):=by
 have h₁:k.pm f*k.pm f⁻¹=1:=by rw[← pm_mul,mul_inv_cancel,pm_one]
 have h₂:k.pm f⁻¹*k.pm f=1:=by rw[← pm_mul,inv_mul_cancel,pm_one]
 exact (full_criterion _).mpr ⟨_,h₁,h₂⟩
end Square.NF
-- OAI.NumberTheory.RankCircuits.Harp.Harp
namespace Igneous.Rack
open EC Spectral Classical
variable {E:Env} (r:Rack) (j:Job E)
abbrev Line:=r.ToneSpace j→j.K
abbrev Stage:=Matrix (r.Actor j) (r.Actor j) j.K
def pitch:Bichar (r.Registry j) j.K:=j.bow.pi _
lemma pitch_perfect:(r.pitch j).Perfect:=j.bow_perfect.pi _
def strum:Shift (r.Registry j) (r.Actor j) r.Tile where
 go x:=actorShift (λ _=>x)
 color:=Prod.fst
 zero:=by
  intro a;simp only[actorShift_apply,zero_add,Prod.mk.eta]
 add:=by
  intro x y a;simp only[actorShift_apply,add_assoc]
 inv _ _:=rfl
def soundboard [Fintype (r.Actor j)] [DecidableEq (r.Actor j)]:
  Spectrum j.K (r.Actor j) (r.ToneSpace j):=
 (r.strum j).spec (r.pitch_perfect j)
variable {r j}
def play (u:r.Line j):r.Stage j:=
 letI:=Classical.typeDecidableEq (r.Actor j)
 (r.strum j).mat (r.pitch j) u
def shade (c:r.Tile→j.K):r.Line j:=
 λ p=>c p.1
def hum (x:r.Stroke j):r.Line j:=
 λ p=>r.pitch j p.2 (x p.1)
lemma hum_ne (x:r.Stroke j) (p:r.ToneSpace j):hum x p≠0:=
 (r.pitch j).ne_zero _ _
lemma recall_bow (v:r.Cord) (p:r.ToneSpace j) (z):
  j.bow (Rack.recall v p) z=hum (strikeCord v z) p:=by
 simp only[Rack.recall,hum,pitch,strikeCord,Bichar.pi_apply,Bichar.sum_left,
  Bichar.zsmul_left,Bichar.zsmul_right]
section
variable [DecidableEq (r.Actor j)]
lemma play_eq (u:r.Line j):
  play u=(r.strum j).mat (r.pitch j) u:=by
 rename_i d
 have:d=Classical.typeDecidableEq _:=Subsingleton.elim ..
 subst d;rfl
lemma play_shade (c:r.Tile→j.K):
  play (shade c)=Matrix.diagonal (λ a=>c a.1):=by
 rw[play_eq];exact (r.strum j).color_mat (r.pitch_perfect j) c
omit [DecidableEq (r.Actor j)] in
lemma strum_eq (a b:r.Actor j) (x:r.Stroke j):
   a=(r.strum j).go (x a.1) b↔a=actorShift x b:=by
 change (a=(b.1,x a.1+b.2.1,b.2.2))↔_
 rw[actorShift_apply]
 constructor
 · intro h
   have e:=congrArg Prod.fst h
   change a.1=b.1 at e
   rwa [e] at h
 · rintro rfl;rfl
lemma play_const (x:j.K):
   play (r:=r) (j:=j) (λ _=>x)=x•(1:r.Stage j):=
 (play_shade (λ _=>x)).trans (by
   ext;rw[Matrix.diagonal_apply,Matrix.smul_apply,Matrix.one_apply]
   split <;> simp)
lemma play_hum (x:r.Stroke j) (a b:r.Actor j):
  play (hum x) a b=if a=actorShift x b then 1 else 0:=by
 simp only[play_eq, ← strum_eq]
 simpa only[one_mul] using! (r.strum j).mode (r.pitch_perfect j) (λ _=>1) x a b
variable [Fintype (r.Actor j)]
lemma soundboard_mat (u:r.Line j):
  (r.soundboard j).mat u=play u:=(play_eq u).symm
lemma soundboard_den:
  (r.soundboard j).den=Nat.card (r.Registry j):=(Nat.card_eq_fintype_card).symm
end
lemma play_mul [Fintype (r.Actor j)] (u v:r.Line j):
  play (u*v)=play u*play v:=by
 rw[← soundboard_mat,map_mul,soundboard_mat,soundboard_mat]
lemma play_add (u v:r.Line j):
  play (u+v)=play u+play v:=
 letI:=Classical.typeDecidableEq (r.Actor j)
 (r.strum j).mat_add (r.pitch j) u v
@[simp] lemma play_one [DecidableEq (r.Actor j)]:play 1=(1:r.Stage j):=
 play_shade (λ _=>1)
@[simp] lemma play_zero:play 0=(0:r.Stage j):=
 letI:=Classical.typeDecidableEq (r.Actor j)
 (play_shade (λ _=>0)).trans Matrix.diagonal_zero
def pluck (rod:r.Rod j) (f:Grid j.d→j.K):r.Line j:=f ∘ rod
lemma play_recall [DecidableEq (r.Actor j)] (v:r.Cord) (f:Grid j.d→j.K)
  (a b:r.Actor j):
  play (pluck (Rack.recall v) f) a b=
   ∑ z,if a=actorShift (strikeCord v z) b then kern j.bow f z else 0:=by
 rw[play_eq]
 have h:=Shift.row_affine (s:=r.strum j) (r.pitch_perfect j) j.bow_perfect
  (λ x=>Rack.recall v (a.1,x)) (λ z=>strikeCord v z a.1) (λ _=>1)
  (λ x z=> by rw[one_mul];exact recall_bow v (a.1,x) z)
  (i:=a) (v:=f) (u:=pluck (Rack.recall v) f) (λ _=>rfl) b
 simpa only[mul_one,strum_eq] using h
end Igneous.Rack
-- OAI.NumberTheory.RankCircuits.Harp.Play
namespace Harp
open NSA Square EC Igneous
abbrev Line (E:Env):=Arr (ToneSpace E) (field E).K
variable {E:Env}
def Ringing (u:Line E):= ∀ p,u p≠0
section
open NSA.Transfer NSA.ShelfModel Square.NF
private lemma nz {k:NF} {x y:k.K} (p:x≠0) (q:y≠0):
  x*y≠0∧x/y≠0∧x⁻¹≠0∧x*x⁻¹=1∧x⁻¹*x=1:=by
 revert p q;refine (ask (ad (ad (ad sx k) x) y) _).use ?_;rintro⟨⟨⟨_,k⟩,x⟩,y⟩ p q
 exact⟨mul_ne_zero p q,div_ne_zero p q,inv_ne_zero p,mul_inv_cancel₀ p,inv_mul_cancel₀ p⟩
lemma readMulComm {k:NF} (x y:k.K):x*y=y*x:=by
 refine (ask (ad (ad (ad sx k) x) y) _).use ?_;rintro⟨⟨⟨_,k⟩,x⟩,y⟩;exact mul_comm ..
private lemma nzOne (k:NF):(1:k.K)≠0:=by
 refine (ask (ad sx k) _).use ?_;rintro⟨_,k⟩;exact one_ne_zero
end
lemma Ringing.mul {u v:Line E} (hu:Ringing u) (hv:Ringing v):
  Ringing (u*v):=
 λ p=> by rw[NF.row_mul];exact (nz (hu p) (hv p)).1
lemma Ringing.div {u v:Line E} (hu:Ringing u) (hv:Ringing v):
  Ringing (u/v):=
 λ p=> by rw[NF.row_div];exact (nz (hu p) (hv p)).2.1
lemma Ringing.inv {u:Line E} (hu:Ringing u):Ringing u⁻¹:=
 λ p=> by rw[NF.row_inv];exact (nz (hu p) (hu p)).2.2.1
lemma Ringing.mul_inv {u:Line E} (hu:Ringing u):u*u⁻¹=1:=
 arr_ext λ p=> by rw[NF.row_mul,NF.row_inv,NF.row_one];exact (nz (hu p) (hu p)).2.2.2.1
lemma Ringing.inv_mul {u:Line E} (hu:Ringing u):u⁻¹*u=1:=
 arr_ext λ p=> by rw[NF.row_mul,NF.row_inv,NF.row_one];exact (nz (hu p) (hu p)).2.2.2.2
lemma ringing_one:Ringing (1:Line E):=
 λ p=> by rw[NF.row_one];exact nzOne _
def play (u:Line E):ActorMat E:= (by refine (im (ad (se25 E) u) _).pick ?_;rintro⟨_,u⟩;exact Rack.play u)
def shade (c:Arr Tile (field E).K):Line E:= (by refine (im (ad (se25 E) c) _).pick ?_;rintro⟨_,c⟩;exact Rack.shade c)
def hum (x:Stroke E):Line E:= (by refine (im (ad (se25 E) x) _).pick ?_;rintro⟨_,x⟩;exact Rack.hum x)
def pluck (rod:Rod E) (f:Arr (GridM E) (field E).K):Line E:=
 icomp f rod
lemma shade_apply (c:Arr Tile (field E).K) (p:ToneSpace E):
  shade c p=c (ifst p):=by exact (ask (ad (ad (se25 E) c) p) _).use fun _=>rfl
lemma pluck_apply (rod:Rod E) (f:Arr (GridM E) (field E).K) (p):
  pluck rod f p=f (rod p):=icomp_apply f rod p
lemma ringing_hum (x:Stroke E):Ringing (hum x):=by
 refine (ask (ad (se25 E) x) _).use ?_;rintro⟨_,x⟩;exact Rack.hum_ne _
open NSA.Transfer NSA.Transfer.Prog NSA.ShelfModel
open OAI.NumberTheory.RankCircuits.NSA.Pin21 renaming prev→w6,pushV→p6,here2→j6,here1→h6,emptyV→e6,dataD→d6
private lemma ts26 (E:Env):Val (se25 E) (ToneSpace E) (fun t=>t.1.2.ToneSpace t.2):= (im (se25 E) (ToneSpace E)).val
private lemma ac26 (E:Env):Val (se25 E) (Actor E) (fun t=>t.1.2.Actor t.2):= (im (se25 E) (Actor E)).val
private lemma kk26 (E:Env):Val (se25 E) ((field E).K) (fun t=>t.2.K):= (im (se25 E) ((field E).K)).val
private lemma ln26 (E:Env):Val (se25 E) (Line E) (fun t=>t.1.2.Line t.2):= (im (se25 E) (Line E)).val
lemma play_add (u v:Line E):play (u+v)=play u+play v:=by
 refine (ask (ad (ad (se25 E) u ⟨_,ln26 E⟩) v ⟨_,w6 (ln26 E)⟩) _ (by constructor;apply eqV;exact (by apply d6;apply p6;apply p6;apply p6;exact e6;exact (w6 j6);exact j6;exact (by apply packV (w6 (w6 (ts26 E))) (w6 (w6 (kk26 E)));intro x;exact (by apply d6;apply p6;apply p6;apply p6;exact e6;exact (by apply d6;apply p6;exact e6;exact (w6 j6);rfl;rfl);exact (by apply d6;apply p6;apply p6;apply p6;apply p6;exact e6;exact (w6 (w6 (w6 (ts26 E))));exact (w6 (w6 (w6 (kk26 E))));exact (w6 h6);exact here;rfl;rfl);exact (by apply d6;apply p6;apply p6;apply p6;apply p6;exact e6;exact (w6 (w6 (w6 (ts26 E))));exact (w6 (w6 (w6 (kk26 E))));exact (w6 here);exact here;rfl;rfl);rfl;rfl));rfl;rfl);exact (by apply d6;apply p6;apply p6;apply p6;apply p6;apply p6;exact e6;exact (by apply d6;apply p6;exact e6;exact j6;rfl;rfl);exact (w6 (w6 (ac26 E)));exact (w6 (w6 (ac26 E)));exact (by apply d6;apply p6;apply p6;apply p6;exact e6;exact (w6 j6);exact j6;exact h6;rfl;rfl);exact (by apply d6;apply p6;apply p6;apply p6;exact e6;exact (w6 j6);exact j6;exact here;rfl;rfl);rfl;rfl))).use ?_;rintro⟨⟨_,u⟩,v⟩;exact Rack.play_add ..
lemma play_mul (u v:Line E):play (u*v)=play u*play v:=by
 refine (ask (ad (ad (se25 E) u ⟨_,ln26 E⟩) v ⟨_,w6 (ln26 E)⟩) _ (by constructor;apply eqV;exact (by apply d6;apply p6;apply p6;apply p6;exact e6;exact (w6 j6);exact j6;exact (by apply packV (w6 (w6 (ts26 E))) (w6 (w6 (kk26 E)));intro x;exact (by apply d6;apply p6;apply p6;apply p6;exact e6;exact (by apply d6;apply p6;exact e6;exact (w6 j6);rfl;rfl);exact (by apply d6;apply p6;apply p6;apply p6;apply p6;exact e6;exact (w6 (w6 (w6 (ts26 E))));exact (w6 (w6 (w6 (kk26 E))));exact (w6 h6);exact here;rfl;rfl);exact (by apply d6;apply p6;apply p6;apply p6;apply p6;exact e6;exact (w6 (w6 (w6 (ts26 E))));exact (w6 (w6 (w6 (kk26 E))));exact (w6 here);exact here;rfl;rfl);rfl;rfl));rfl;rfl);exact (by apply d6;apply proofV;apply p6;apply p6;apply p6;apply p6;apply p6;apply p6;exact e6;exact (by apply d6;apply p6;exact e6;exact j6;rfl;rfl);exact (w6 (w6 (ac26 E)));exact (w6 (w6 (ac26 E)));exact (w6 (w6 (ac26 E)));exact (by apply d6;apply p6;apply p6;apply p6;exact e6;exact (w6 j6);exact j6;exact h6;rfl;rfl);exact (by apply d6;apply p6;apply p6;apply p6;exact e6;exact (w6 j6);exact j6;exact here;rfl;rfl);intro t;infer_instance;rfl;rfl))).use ?_;rintro⟨⟨_,u⟩,v⟩;exact @Rack.play_mul _ _ _ (Fintype.ofFinite _) _ _
lemma play_comm (u v:Line E):play u*play v=play v*play u:=by
 rw[← play_mul, ← play_mul]
 congr 1;exact arr_ext λ p=>by rw[NF.row_mul,NF.row_mul];exact readMulComm ..
lemma play_zero:play (0:Line E)=0:=by refine (ask (se25 E) _).use ?_;rintro _;exact Rack.play_zero
lemma play_one:play (1:Line E)=1:=by
 refine (ask (se25 E) _).use ?_;rintro _;exact @Rack.play_one _ _ _ (Classical.typeDecidableEq _)
lemma play_hum (x:Stroke E):
  play (hum x)=(field E).pm (actorShift x):=by
 refine (ask (ad (se25 E) x) _).use ?_;rintro⟨⟨⟨_,rk⟩,je⟩,x⟩;ext;exact @Rack.play_hum _ _ _ (Classical.typeDecidableEq _) _ _ _
lemma play_const (x:(field E).K):
  play (iconst (ToneSpace E) x)=NF.scalar (Actor E) x:=by
 refine (ask (ad (se25 E) x) _).use ?_;rintro⟨⟨⟨_,rk⟩,je⟩,x⟩
 exact @Rack.play_const _ _ _ (Classical.typeDecidableEq _) _
private lemma full_of_inv {k:NF} {I:Obj} [i:HFinite I] {A B:k.mat I I}
  (hab:A*B=1) (hba:B*A=1):NF.Full A:=by
 exact (NF.full_criterion _).mpr ⟨_,hab,hba⟩

lemma Ringing.full {u:Line E} (hu:Ringing u):NF.Full (play u):=
 full_of_inv (B:=play u⁻¹)
  (by rw[← play_mul,hu.mul_inv,play_one])
  (by rw[← play_mul,hu.inv_mul,play_one])
end Harp
end
end OAI.NumberTheory.RankCircuits
