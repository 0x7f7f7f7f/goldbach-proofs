import Conjectures.Bsd.ClosureErCabLaunchV1Reserve.B009
-- SPDX-License-Identifier: Apache-2.0
-- openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2
section
open OAI.NumberTheory.RankCircuits.NSA OAI.NumberTheory.RankCircuits.NSA.Transfer OAI.NumberTheory.RankCircuits.NSA.Transfer.Prog
open OAI.NumberTheory.RankCircuits.NSA.ShelfModel in
private theorem wdGet.{u} {I:Obj.{u}} (x:I) (j:Stage) (a:Sample→ Type u)
   (h:Rep j I a:=by solve_by_elim (maxDepth:=32) [rep_std,rep_readType,models_push,models_empty,rep_read,Rep.reidx]) :
   ∃ r:Reidx j, ∃ y:∀ i, a (r i), Rep r.stage x y:=h.exists_rep x
open OAI.NumberTheory.RankCircuits.NSA.ShelfModel in
private theorem wdHave {q:Prop} (h:q) (j:Stage) (a:Sample→ Prop)
   (t:Tr j q a:=by solve_by_elim (maxDepth:=32) [tr_readProp,tr_nonempty,rep_readType,models_push,models_empty,rep_read,rep_std,Rep.reidx]) :
   ∃ r:Reidx j, ∀ i, a (r i):=by
 obtain ⟨r,_,g⟩:=reindex_of_eventually (t.mp h)
 exact ⟨r,g⟩
end
namespace OAI.NumberTheory.RankCircuits
-- Collision.Dye.LeakRefund
section
noncomputable section
namespace Collision
open NSA HX HX.Obj Growth
open Square
variable {G:Scale} {κC:HX.Sig G} {C:HX G κC} {κH:HX.Sig G} {H:HX G κH} {t:Roof G} {W:Curve C H t}
 {X Y:C.Obj} {X' Y':HPrime→ H.Obj} {p:HPrime}
 {a:W.Bundle X X'} {b:W.Bundle Y Y'}
 [H.Rolls] [W.Sound] [W.IsFree]
theorem leak_refund
   {f g:HX.Hom X Y} {f' g':HX.Hom (X' p) (Y' p)}
   (hf:a.Spec b p f f') (hg:a.Spec b p g g')
   (U:X.Sub) (V:Y.Sub) {r:G.R} (hr:0≤ r) (hs:r≤ G.res t.bar)
   (h:f'.image (a.red p U)≤ g'.image (a.red p U)⊔(Y' p).rollIm r) :
   r*(f.image U).leak V≤ a.refund b f U V p+r*(g.image U).leak V:=by
 let D:=(Y' p).rollIm r
 have k:f'.pass (a.red p U) (b.red p V)≤ b.red p (g.pass U V)⊔D:=by
   apply le_trans _ (sup_le_sup_right (hg.pass_le U V) D)
   exact sup_le (h.trans (sup_le_sup_right le_sup_left D)) (le_sup_right.trans le_sup_left)
 have low:r*(f.pass U V).dim≤ a.refund b f U V p+r*(g.pass U V).dim:=by
   have len (T):r*T.dim=(b.red p T).leak D:=by
     rw [show D=_ from rfl, (b.free_red hf.mem T).leak_rollIm (b.free hf.mem),
       max_eq_left hr,min_eq_left hs]
   rw [len,len,hf.refund_eq]
   apply le_trans (Sub.leak_triangle ..)
   apply add_le_add le_rfl
   apply le_trans (Sub.leak_mono_left k D)
   rw [Sub.leak_eq, Sub.leak_eq, sup_assoc, sup_idem]
 rw [Sub.leak_eq,Sub.leak_eq,mul_sub,mul_sub,← add_sub_assoc]
 exact sub_le_sub low le_rfl
end Collision
end
end
-- Pas.Board.Mask
section
noncomputable section
namespace Pas
open NSA Growth Matrix NSA.Pin21
abbrev Swatch (S:Obj.{0}):Obj:=NSA.Arr S (fixed Bool)
variable {G:Scale} {κC:HX.Sig G} {C:HX G κC} {X:C.Obj}
variable {S A:Obj.{0}}
def toggle (c:Swatch S):Swatch S:=by
 refine (im (ad (ad start S) c) _).pick ?_;rintro ⟨⟨_,S⟩,c⟩
 exact fun s=>!(c s)
variable [HIdx S]
open NSA.HMatrix
def zMask (c:Swatch S):zMat S :=
 by
 refine (im (ad (ad (ad (ad start S ⟨_,constV⟩) c (vecImage Bool here)) (idxFin (I:=S)) (finImage here1)) (idxDec (I:=S)) (decImage here2)) _ (matImage ℤ (prev here2) (prev here2))).pick ?_
 exact (fun η=> letI:=η.1.2; letI:=η.2; diagonal (fun s=> if η.1.1.2 s then 1 else 0))
def zRot (σ:HPerm S):zMat S :=
 by
 refine (im (ad (ad (ad (ad start S ⟨_,constV⟩) σ ⟨_,typeV (pushV (pushV emptyV here) here)⟩) (idxFin (I:=S)) (finImage here1)) (idxDec (I:=S)) (decImage here2)) _ (matImage ℤ (prev here2) (prev here2))).pick ?_
 exact (fun η=> letI:=η.1.2; letI:=η.2; Matrix.of (fun s t=> if (η.1.1.2 s=t) then 1 else 0))
set_option maxHeartbeats 1200000 in
lemma zHt_mask (c:Swatch S):zHt (zMask c)=0:=by
 have h:HFinite S:=inferInstance
 revert h;refine (ask (ad (ad (ad (ad start S) c) (idxFin (I:=S))) (idxDec (I:=S))) _).use ?_;rintro ⟨⟨⟨⟨_,S⟩,c⟩,fS⟩,dS⟩ h;letI:=fS;letI:=dS
 letI:=h
 change zHeight (diagonal (fun s=> if c s then (1:ℤ) else 0))=0
 apply le_antisymm _ (zHeight_nonneg _)
 refine zHeight_le.mpr ⟨le_rfl,fun s=>?_⟩
 rw [Finset.sum_eq_single s]
 · rw [diagonal_apply_eq]; split <;> simp
 · intro t _ h; simp [h.symm]
 · simp
set_option maxHeartbeats 1200000 in
lemma zHt_rot (σ:HPerm S):zHt (zRot σ)=0:=by
 have h:HFinite S:=inferInstance
 revert h;refine (ask (ad (ad (ad (ad start S) σ) (idxFin (I:=S))) (idxDec (I:=S))) _).use ?_;rintro ⟨⟨⟨⟨_,S⟩,σ⟩,fS⟩,dS⟩ h;letI:=fS;letI:=dS
 letI:=h
 change zHeight (Matrix.of (fun s t=> if σ s=t then (1:ℤ) else 0))=0
 apply le_antisymm _ (zHeight_nonneg _)
 refine zHeight_le.mpr ⟨le_rfl,fun s=>?_⟩
 rw [Finset.sum_eq_single (σ s)]
 · simp
 · intro t _ h; simp [h.symm]
 · simp
omit [HIdx S] in
set_option maxHeartbeats 1200000 in
lemma toggle_toggle (c:Swatch S):toggle (toggle c)=c:=by
 refine (ask (ad (ad start S) c) _).use ?_;rintro ⟨⟨_,S⟩,c⟩;funext s;exact Bool.not_not _
set_option maxHeartbeats 1200000 in
lemma fits_mask {c:Swatch S} {f g:NSA.Arr S A}
   (h:∀ s, c s=std true→ f s=g s):Fits (zMask c) f g:=by
 intro i j t
 have u:i=j∧c i=std true:=by
   revert t;refine (ask (ad (ad (ad (ad (ad (ad start S) c) (idxFin (I:=S))) (idxDec (I:=S))) i) j) _).use ?_;rintro ⟨⟨⟨⟨⟨⟨_,S⟩,c⟩,fS⟩,dS⟩,i⟩,j⟩ t;letI:=fS;letI:=dS
   change (diagonal (fun s=> if c s then (1:ℤ) else 0)) i j≠0 at t
   by_cases e:i=j
   · subst j;exact ⟨rfl,by simpa using t⟩
   exact (t (diagonal_apply_ne _ e)).elim
 rw [← u.1];exact h i u.2
section
open NSA.ShelfModel NSA.Transfer NSA.Transfer.Prog
variable {j:Stage} {s t:Sample→ Type} {x:HP S A} {X:∀i,Port (s i) (t i)}
 {f:∀i,Fintype (s i)} {d:∀i,DecidableEq (s i)}
private lemma indices (a:Rep j S s):
   ∃ (r:Reidx j) (u:∀i,Fintype (s (r i))) (v:∀i,DecidableEq (s (r i))),
   Rep r.stage (idxFin (I:=S)) u∧Rep r.stage (idxDec (I:=S)) v:=by
 obtain ⟨r,_,u⟩:=(rep_FintObj a).exists_rep (idxFin (I:=S))
 obtain ⟨q,_,v⟩:=(rep_DecEqObj (a.reidx r)).exists_rep (idxDec (I:=S))
 exact ⟨r.comp q,_,_,u.reidx q,v⟩
private lemma rInf {P:zMat A} {M:∀i,Matrix (t i) (t i) ℤ} (a:Rep j S s) (b:Rep j A t)
   (p:Rep j x X) (q:Rep j P M):Rep j (hpInf x P) (fun i=>(X i).infM (M i)):=
 rep_read _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ models_empty a) b) p) q)
private lemma rGet (a:Rep j S s) (b:Rep j A t) (p:Rep j x X):Rep j (hpGet x) (fun i=>(X i).get):=
 rep_read _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ models_empty a) b) p)
private lemma rMask {c:Swatch S} {y:∀i,s i→ Bool} (a:Rep j S s) (u:Rep j (idxFin (I:=S)) f)
   (v:Rep j (idxDec (I:=S)) d) (p:Rep j c y):
   Rep j (zMask c) (fun i=> letI:=d i;diagonal (fun l=> if y i l then (1:ℤ) else 0)):=
 rep_read _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ models_empty a) p) u) v)
private lemma rOne (a:Rep j S s) (u:Rep j (idxFin (I:=S)) f) (v:Rep j (idxDec (I:=S)) d):
   Rep j (1:zMat S) (fun i=> letI:=d i;(1:Matrix (s i) (s i) ℤ)):=
 rep_read _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ models_empty a) u) v)
private lemma rMul {P Q:zMat S} {M N:∀i,Matrix (s i) (s i) ℤ} (a:Rep j S s) (u:Rep j (idxFin (I:=S)) f)
   (v:Rep j (idxDec (I:=S)) d) (p:Rep j P M) (q:Rep j Q N):
   Rep j (P*Q) (fun i=> letI:=f i;M i*N i):=
 rep_read _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ models_empty a) a) a) u) v) p) q)
set_option maxHeartbeats 1200000 in
lemma zMask_inf [HIdx A] (x:HP S A) (c:Swatch A) :
   hpInf x (zMask c)=zMask (icomp c (hpGet x)):=by
 obtain ⟨_,w,⟨⟨⟨⟨_,a⟩,b⟩,p⟩,h⟩⟩:=(ad (ad (ad (ad start S) A) x) c).ok
 obtain ⟨r,F,D,u,v⟩:=indices a
 obtain ⟨q,G,E,l,m⟩:=indices (b.reidx r)
 have a:=(a.reidx r).reidx q
 have b:=(b.reidx r).reidx q
 have p:=(p.reidx r).reidx q
 have h:=(h.reidx r).reidx q
 have u:=u.reidx q
 have v:=v.reidx q
 refine ((rInf a b p (rMask b l m h)).eq_iff
   (rMask a u v (rep_icomp a b (rep_std _ Bool) h (rGet a b p)))).mpr (Filter.Eventually.of_forall ?_)
 intro i;letI:=D (q i);letI:=E i
 exact (w (r (q i))).1.2.vary_diagonal (fun _ j=> if (w (r (q i))).2 j then (1:ℤ) else 0)
private lemma oneInf [HIdx A] (x:HP S A):hpInf x 1=1:=by
 obtain ⟨_,w,⟨⟨⟨_,a⟩,b⟩,p⟩⟩:=(ad (ad (ad start S) A) x).ok
 obtain ⟨r,F,D,u,v⟩:=indices a
 obtain ⟨q,G,E,l,m⟩:=indices (b.reidx r)
 have a:=(a.reidx r).reidx q
 have b:=(b.reidx r).reidx q
 have p:=(p.reidx r).reidx q
 have u:=u.reidx q
 have v:=v.reidx q
 refine ((rInf a b p (rOne b l m)).eq_iff (rOne a u v)).mpr (Filter.Eventually.of_forall ?_)
 intro i;letI:=D (q i);letI:=E i
 exact (w (r (q i))).2.vary_one
private lemma mulInf [HIdx A] (x:HP S A) (P Q:zMat A):hpInf x (P*Q)=hpInf x P*hpInf x Q:=by
 obtain ⟨_,w,⟨⟨⟨⟨⟨_,a⟩,b⟩,p⟩,k⟩,h⟩⟩:=(ad (ad (ad (ad (ad start S) A) x) P) Q).ok
 obtain ⟨r,F,D,u,v⟩:=indices a
 obtain ⟨q,G,E,l,m⟩:=indices (b.reidx r)
 have a:=(a.reidx r).reidx q
 have b:=(b.reidx r).reidx q
 have p:=(p.reidx r).reidx q
 have k:=(k.reidx r).reidx q
 have h:=(h.reidx r).reidx q
 have u:=u.reidx q
 have v:=v.reidx q
 refine ((rInf a b p (rMul b l m k h)).eq_iff
   (rMul a u v (rInf a b p k) (rInf a b p h))).mpr (Filter.Eventually.of_forall ?_)
 intro i;letI:=F (q i);letI:=G i
 exact (w (r (q i))).1.1.2.infM_mul _ _
end
private lemma rotMat {T:Type} [Fintype T] [DecidableEq T] (σ:T≃T):
   (Matrix.of (fun s t=> if σ s=t then (1:ℤ) else 0))*(Matrix.of (fun s t=> if σ.symm s=t then 1 else 0))=1:=by
 apply Matrix.ext;intro i j
 rw [Matrix.mul_apply,Finset.sum_eq_single (σ i)]
 · simp [Matrix.one_apply]
 · intro t _ h;simp [h.symm]
 · simp
set_option maxHeartbeats 1200000 in
lemma zRot_mul_inv (σ:HPerm S):zRot σ*zRot σ⁻¹=1:=by
 refine (ask (ad (ad (ad (ad start S) σ) (idxFin (I:=S))) (idxDec (I:=S))) _).use ?_;rintro ⟨⟨⟨⟨_,S⟩,σ⟩,fS⟩,dS⟩;letI:=fS;letI:=dS;exact rotMat σ
open NSA.Transfer.Prog
private theorem hpPlot {I:Probe} {s a:I→ Obj.{0}} {x:∀i,HP (s i) (a i)} {p:∀i,zMat (a i)}
   (u:Plot s) (v:Plot a) (w:Plot x) (b:Plot p):Plot (fun i=> hpInf (x i) (p i)):=by
 simp only [hpInf,Image.pick,ad,extend,start]
 exact plot_read _ _ _ (plot_push _ _ (plot_push _ _ (plot_push _ _ (plot_push _ _ (legal_all _).plot u) v) w) b)
private theorem maskPlot {I:Probe} {s:I→ Obj.{0}} {d:∀i,HIdx (s i)} {x:∀i,Swatch (s i)}
   (u:Plot s) (v:Plot d) (w:Plot x):Plot (fun i=>@zMask (s i) (d i) (x i)):=by
 let C (i:I):=ad (ad (ad (ad start (s i)) (x i)) (@idxFin (s i) (d i))) (@idxDec (s i) (d i))
 let F (t:(d:(c:(b:(_:Unit) × Type) × (b.2→ Bool)) × Fintype c.1.2) × DecidableEq d.1.1.2):=
   Matrix t.1.1.1.2 t.1.1.1.2 ℤ
 let f:∀t,F t:=(fun η=> letI:=η.1.2; letI:=η.2; diagonal (fun s=> if η.1.1.2 s then 1 else 0))
 have m (i:I):NSA.Transfer.Prog.Fits _ F f (C i).e (zMat (s i)):=by
   obtain ⟨j,r,h⟩:=(C i).ok
   exact fits _ _ _ _ _ _ ((C i).sound h) ((im (C i) (zMat (s i))).val.get h)
 have g:Plot (fun i=>(C i).e):=by
   dsimp only [C,ad,extend,start]
   exact plot_push _ _ (plot_push _ _ (plot_push _ _ (plot_push _ _ (legal_all _).plot u) w)
     ((legal_idxFin.map u).app v)) ((legal_idxDec.map u).app v)
 exact plot_read _ _ _ (h:=m) g
set_option maxHeartbeats 350000 in
private theorem rotPlot {I:Probe} {s:I→ Obj.{0}} {d:∀i,HIdx (s i)} {x:∀i,HPerm (s i)}
   (u:Plot s) (v:Plot d) (w:Plot x):Plot (fun i=>@zRot (s i) (d i) (x i)):=by
 let C (i:I):=ad (ad (ad (ad start (s i)) (x i)) (@idxFin (s i) (d i))) (@idxDec (s i) (d i))
 let F (t:(d:(c:(b:(_:Unit) × Type) × (b.2≃b.2)) × Fintype c.1.2) × DecidableEq d.1.1.2):=
   Matrix t.1.1.1.2 t.1.1.1.2 ℤ
 let f:∀t,F t:=(fun η=> letI:=η.1.2; letI:=η.2; Matrix.of (fun s t=> if (η.1.1.2 s=t) then 1 else 0))
 have m (i:I):NSA.Transfer.Prog.Fits _ F f (C i).e (zMat (s i)):=by
   obtain ⟨j,r,h⟩:=(C i).ok
   exact fits _ _ _ _ _ _ ((C i).sound h) ((im (C i) (zMat (s i))).val.get h)
 have g:Plot (fun i=>(C i).e):=by
   dsimp only [C,ad,extend,start]
   exact plot_push _ _ (plot_push _ _ (plot_push _ _ (plot_push _ _ (legal_all _).plot u) w)
     ((legal_idxFin.map u).app v)) ((legal_idxDec.map u).app v)
 exact plot_read _ _ _ (h:=m) g
private theorem invPlot {I:Probe} {s:I→ Obj.{0}} {x:∀i,HPerm (s i)} (u:Plot s) (w:Plot x):
   Plot (fun i=>(x i)⁻¹):=by
 exact plot_read _ _ _ (plot_push _ _ (plot_push _ _ (plot_push _ _ (legal_all _).plot u) u) w)
namespace Board
def mask (b:Board S X) (c:Swatch S):X.End :=
 b.seat (zMask c)
def rot (b:Board S X) (σ:HPerm S):X.Aut :=
 b.mount (zRot σ) (zRot σ⁻¹)
set_option maxHeartbeats 1000000 in
theorem legal_mask:Legal (@mask G _ C):=by
 exact legal_fun fun _ _ hx=> plot_fun fun _ rs _ hs=> plot_fun fun _ rd _ hd=> plot_fun fun _ rb _ hb=> plot_fun fun _ ry _ hy=>
   by
   have zs:=(((hs.reindex rd).reindex rb).reindex ry)
   exact (((legal_seat.map zs).app ((((hx.reindex rs).reindex rd).reindex rb).reindex ry)).app (hb.reindex ry)).app (maskPlot zs ((hd.reindex rb).reindex ry) hy)
set_option maxHeartbeats 1000000 in
theorem legal_rot:Legal (@rot G _ C):=by
 exact legal_fun fun _ _ hx=> plot_fun fun _ rs _ hs=> plot_fun fun _ rd _ hd=> plot_fun fun _ rb _ hb=> plot_fun fun _ ry _ hy=>
   by
   have zs:=(((hs.reindex rd).reindex rb).reindex ry)
   have zd:=((hd.reindex rb).reindex ry)
   exact ((((legal_mount.map zs).app ((((hx.reindex rs).reindex rd).reindex rb).reindex ry)).app (hb.reindex ry)).app (rotPlot zs zd hy)).app (rotPlot zs zd (invPlot zs hy))
namespace Covers
variable {b:Board S X} {ok} (h:b.Covers ok)
include h
lemma ok_mask (c:Swatch S):ok (zMask c):=h.cheap (by rw [zHt_mask];exact Grow.zero _)
lemma ok_rot (σ:HPerm S):ok (zRot σ):=h.cheap (by rw [zHt_rot];exact Grow.zero _)
lemma rot_hom (σ:HPerm S) :
   (b.rot σ).hom=b.seat (zRot σ) :=
 h.mount (h.ok_rot _) (h.ok_rot _) (zRot_mul_inv σ)
   (by simpa only [inv_inv] using zRot_mul_inv σ⁻¹)
set_option maxHeartbeats 1200000 in
lemma mask_false:b.mask (iconst S (std false))=0:=by
 unfold mask
 refine (congrArg _ ?_).trans h.zero
 refine (ask (ad (ad (ad start S) (idxFin (I:=S))) (idxDec (I:=S))) _).use ?_;rintro ⟨⟨⟨_,S⟩,fS⟩,dS⟩;letI:=fS;letI:=dS;exact Matrix.diagonal_zero
set_option maxHeartbeats 1200000 in
lemma mask_true:b.mask (iconst S (std true))=1:=by
 unfold mask
 refine (congrArg _ ?_).trans h.one
 refine (ask (ad (ad (ad start S) (idxFin (I:=S))) (idxDec (I:=S))) _).use ?_;rintro ⟨⟨⟨_,S⟩,fS⟩,dS⟩;letI:=fS;letI:=dS;rfl
set_option maxHeartbeats 1200000 in
lemma mask_add_toggle (c:Swatch S) :
   b.mask c+b.mask (toggle c)=1:=by
 unfold mask
 rw [← h.add (h.ok_mask _) (h.ok_mask _), ← h.one]
 congr 1
 refine (ask (ad (ad (ad (ad start S) c) (idxFin (I:=S))) (idxDec (I:=S))) _).use ?_;rintro ⟨⟨⟨⟨_,S⟩,c⟩,fS⟩,dS⟩;letI:=fS;letI:=dS;try dsimp +instances only [im,Sigma.casesOn] at *
 change (diagonal (fun i=> if c i then (1:ℤ) else 0)+diagonal (fun i=> if !(c i) then 1 else 0))=(1:Matrix S S ℤ)
 apply Matrix.ext;intro i j;simp only [Matrix.add_apply,diagonal_apply,Matrix.one_apply]
 by_cases e:c i=true <;> simp [e]
set_option maxHeartbeats 1200000 in
lemma mask_idem (c:Swatch S):b.mask c*b.mask c=b.mask c:=by
 unfold mask
 rw [← h.mul (h.ok_mask _) (h.ok_mask _)]
 congr 1;refine (ask (ad (ad (ad (ad start S) c) (idxFin (I:=S))) (idxDec (I:=S))) _).use ?_;rintro ⟨⟨⟨⟨_,S⟩,c⟩,fS⟩,dS⟩;letI:=fS;letI:=dS;try dsimp +instances only [im,Sigma.casesOn] at *
 simp
lemma mask_toggle (c:Swatch S) :
   b.mask c*b.mask (toggle c)=0:=by
 apply add_left_cancel (a:=b.mask c*b.mask c)
 rw [← mul_add, h.mask_add_toggle,mul_one,add_zero,h.mask_idem]
lemma toggle_mask (c:Swatch S) :
   b.mask (toggle c)*b.mask c=0:=by
 simpa only [toggle_toggle] using h.mask_toggle (toggle c)
set_option maxHeartbeats 1200000 in
lemma slide_mask {P:zMat S} (hp:ok P)
   {c d:Swatch S} (hf:Fits P c d) :
   b.seat P*b.mask c=b.mask d*b.seat P:=by
 unfold mask
 rw [← h.mul hp (h.ok_mask _), ← h.mul (h.ok_mask _) hp]
 congr 1
 unfold Fits at hf;revert hf;refine (askM (ad (ad (ad (ad (ad (ad start S) P) c) d) (idxFin (I:=S))) (idxDec (I:=S))) _).use ?_;rintro ⟨⟨⟨⟨⟨⟨_,S⟩,P⟩,c⟩,d⟩,fS⟩,dS⟩ hf;letI:=fS;letI:=dS;try dsimp +instances only [im,Sigma.casesOn] at *
 change Matrix S S ℤ at P
 change ∀i j,P i j≠0→ c j=d i at hf
 change P*diagonal (fun i=> if c i then (1:ℤ) else 0)=diagonal (fun i=> if d i then (1:ℤ) else 0)*P
 apply Matrix.ext;intro i j
 rw [mul_diagonal,diagonal_mul]
 by_cases e:P i j=0
 · rw [e,mul_zero,zero_mul]
 rw [hf i j e,mul_comm]
set_option maxHeartbeats 1200000 in
lemma mask_mul_of_le {c d:Swatch S} (hle:∀ i, c i=std true→ d i=std true) :
   b.mask d*b.mask c=b.mask c:=by
 unfold mask; rw [← h.mul (h.ok_mask _) (h.ok_mask _)]
 congr 1
 revert hle;refine (askM (ad (ad (ad (ad (ad start S) c) d) (idxFin (I:=S))) (idxDec (I:=S))) _).use ?_;rintro ⟨⟨⟨⟨⟨_,S⟩,c⟩,d⟩,fS⟩,dS⟩ hle;letI:=fS;letI:=dS;try dsimp +instances only [im,Sigma.casesOn] at *
 change diagonal (fun i=> if d i then (1:ℤ) else 0)*diagonal (fun i=> if c i then (1:ℤ) else 0)=diagonal (fun i=> if c i then (1:ℤ) else 0)
 rw [diagonal_mul_diagonal]
 congr 1; funext i
 by_cases e:c i=true
 · simp [e,hle i e]
 · simp [e]
end Covers
set_option maxHeartbeats 1000000 in
def focus (b:Board S X) (x:HP S A):Board A X where
 seat P:=b.seat (hpInf x P)
 mount P Q:=b.mount (hpInf x P) (hpInf x Q)
 seat_legal:=legal_fun fun I _ h=> b.seat_legal.map
   (hpPlot (legal_auto S I) (legal_auto A I) (legal_auto x I) h)
 mount_legal:=legal_fun fun _ _ h=> plot_fun fun I r _ k=>
   (b.mount_legal.map (hpPlot (legal_auto S I) (legal_auto A I) (legal_auto x I) (h.reindex r))).app
   (hpPlot (legal_auto S I) (legal_auto A I) (legal_auto x I) k)
set_option maxHeartbeats 1000000 in
theorem legal_focus:Legal (@focus G _ C):=by
 exact legal_fun fun _ _ hx=> plot_fun fun _ rs _ hs=> plot_fun fun _ ra _ ha=> plot_fun fun _ ru _ hu=> plot_fun fun _ rb _ hb=>
   by
   have zx:=((((hx.reindex rs).reindex ra).reindex ru).reindex rb)
   have zs:=(((hs.reindex ra).reindex ru).reindex rb)
   have za:=((ha.reindex ru).reindex rb)
   have zu:=(hu.reindex rb)
   have f:=((legal_seat.map zs).app zx).app zu
   have g:=((legal_mount.map zs).app zx).app zu
   refine ⟨plot_fun fun _ r _ h=>?_,plot_fun fun _ r _ h=> plot_fun fun _ t _ k=>?_⟩
   · exact (f.reindex r).app (hpPlot (zs.reindex r) (za.reindex r) (hb.reindex r) h)
   · have u:=(zs.reindex r).reindex t
     have v:=(za.reindex r).reindex t
     have w:=(hb.reindex r).reindex t
     exact (((g.reindex r).reindex t).app (hpPlot u v w (h.reindex t))).app (hpPlot u v w k)
omit [HIdx S] in
lemma focus_seat (b:Board S X) (x:HP S A) (P:zMat A) :
   (b.focus x).seat P=b.seat (hpInf x P):=rfl
lemma focus_mask [HIdx A] (b:Board S X) (x:HP S A) (c:Swatch A) :
   (b.focus x).mask c=b.mask (icomp c (hpGet x)) :=
 congrArg _ (zMask_inf x c)
set_option maxHeartbeats 1200000 in
lemma Covers.focus [HIdx A] {b:Board S X} {ok} (h:b.Covers ok)
   (x:HP S A):(b.focus x).Covers (fun P=> ok (hpInf x P)):=by
 have add (P Q:zMat A):hpInf x (P+Q)=hpInf x P+hpInf x Q:=by
   refine (ask (ad (ad (ad (ad (ad start S) A) x) P) Q) _).use ?_;rintro ⟨⟨⟨⟨⟨_,S⟩,A⟩,x⟩,P⟩,Q⟩;exact x.vary_add _ _
 have mul (P Q:zMat A):hpInf x (P*Q)=hpInf x P*hpInf x Q:=by
   exact mulInf x P Q
 have one:hpInf x 1=1:=oneInf x
 constructor
 · intro P hp; apply h.cheap
   exact Grow.trans (K36.rise (zHt_nonneg _) (zHt_inf x P)) hp
 · intro P Q hp hq; simp only [focus_seat, add]; exact h.add hp hq
 · intro P Q hp hq; simp only [focus_seat, mul]; exact h.mul hp hq
 · rw [focus_seat,one,h.one]
 · intro P Q hp hq pq qp
   exact Covers.mount h hp hq (by rw [← mul,pq,one]) (by rw [← mul,qp,one])
lemma Fueled.focus [HIdx A] {b:Board S X} (h:b.Fueled)
   (x:HP S A):(b.focus x).Fueled :=
 ⟨(h.toCovers.focus x).weaken LoadsMat.of_limited (fun hp=> hp.inf x)⟩
end Board
end Pas
end
end
-- Pas.Pack.Quant
namespace Pas
open scoped BigOperators
variable {A I:Type*} {ε:ℝ}
def splice (p:A→ Bool) (f g:A→ I):A→ I :=
 fun a=> if p a then g a else f a
private lemma mean_close {B:Type*} [Fintype B] [Nonempty B] (f g:B→ℝ)
   (h:∀ b, |f b - g b|≤ε) :
   |(𝔼 b, f b) - 𝔼 b, g b|≤ε:=by
 rw [← Finset.expect_sub_distrib]
 exact (Finset.abs_expect_le ..).trans (Finset.expect_le Finset.univ_nonempty
   (fun b _=> h b))
private lemma splice_step (F:(A→ I)→ℝ)
   {B:Type*} [Fintype B] [Nonempty B] (f:B→ A→ I) (σ:Equiv.Perm B) (p:A→ Bool)
   (hs:let h:=fun b=> splice p (f Classical.ofNonempty) (f b)
     ∀ b, |(F (splice p (f b) (h (σ b)))+F (splice p (h (σ b)) (f b))) -
       (F (f b)+F (h (σ b)))|≤ε) :
   |(𝔼 b, F (splice p (f b) (f (σ b)))) - 𝔼 b, F (f b)|≤ε:=by
 let h (b:B):=splice p (f Classical.ofNonempty) (f b)
 have he:(𝔼 b, F (h (σ b)))=𝔼 b, F (h b) :=
   Fintype.expect_equiv σ _ _ (fun _=> rfl)
 rw [← add_sub_add_right_eq_sub _ _ (𝔼 b, F (h b))]
 nth_rw 2 [← he]
 rw [← Finset.expect_add_distrib, ← Finset.expect_add_distrib]
 apply mean_close
 intro b
 have h₁:splice p (f b) (h (σ b))=splice p (f b) (f (σ b)):=by
   funext a; cases hp:p a <;> simp [splice, h, hp]
 have h₂:splice p (h (σ b)) (f b)=h b:=by
   funext a; cases hp:p a <;> simp [splice, h, hp]
 rw [← h₁, ← h₂]; exact hs b
open scoped Fin.CommRing
private def row {n:ℕ} [NeZero n] (e:A ≃ Fin n) (f:A→ I)
   (k:ℕ) (i:Fin n) (a:A):I :=
 f (e.symm (i+(((e a).val % 2^k:ℕ):Fin n)))
private lemma row_next {n:ℕ} [NeZero n] (e:A ≃ Fin n) (f:A→ I) (k:ℕ) :
   ∃ (σ:Equiv.Perm (Fin n)) (p:A→ Bool), ∀ i,
     row e f (k+1) i=splice p (row e f k i) (row e f k (σ i)):=by
 let b a:=(e a).val/2^k % 2
 refine ⟨Equiv.addRight ((2^k:ℕ):Fin n), fun a=> b a == 1, fun i=>?_⟩
 funext a
 rw [row, pow_succ, Nat.mod_mul]
 rw [show (e a).val/2^k % 2=b a from rfl]
 have hb:b a=0∨b a=1:=by unfold b; omega
 rcases hb with h | h
 · simp [splice, row, h]
 · simp [splice, row, h]
   rw [← add_assoc, add_right_comm i]
theorem pack_support [Fintype A] [Nonempty A] (f:A→ I) :
   ∃ S:Finset (A→ I),
     S.card≤2*(Fintype.card A+1)*Fintype.card A+1∧
     f∈ S∧(∀ a, (fun _=> f a)∈ S)∧
     ∀ (F:(A→ I)→ℝ) (ε:ℝ),
     (∀ σ:Equiv.Perm A, (fun a=> f (σ a))∈ S→
       |F (fun a=> f (σ a)) - F f|≤ε)→
     (∀ p g h, g∈ S→ h∈ S→ splice p g h∈ S→ splice p h g∈ S→
       |(F (splice p g h)+F (splice p h g)) - (F g+F h)|≤ε)→
     |F f - 𝔼 a, F (fun _=> f a)|≤((Nat.clog 2 (Fintype.card A):ℝ)+1)*ε:=by
 classical
 let n:=Fintype.card A
 let:NeZero n:=⟨Fintype.card_pos.ne'⟩
 let e:A ≃ Fin n:=Fintype.equivFin A
 choose σ p hs using row_next e f
 let h (k:ℕ) (i):=splice (p k) (row e f k Classical.ofNonempty) (row e f k i)
 let k:=Nat.clog 2 n
 let J:=(Finset.range (k+1)) ×ˢ (Finset.univ (α:=Fin n))
 let S:=insert f (J.image (Function.uncurry (row e f))∪J.image (Function.uncurry h))
 have R {j} (l:j≤ k) (i):row e f j i∈ S :=
   Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_image.mpr
     ⟨(j,i), by simp [J,Nat.lt_succ_of_le l], rfl⟩))
 have H {j} (l:j≤ k) (i):h j i∈ S :=
   Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_image.mpr
     ⟨(j,i), by simp [J,Nat.lt_succ_of_le l], rfl⟩))
 refine ⟨S, ?_, Finset.mem_insert_self .., ?_, ?_⟩
 · refine (Finset.card_insert_le ..).trans (Nat.add_le_add_right ?_ _)
   refine ((Finset.card_union_le ..).trans (Nat.add_le_add Finset.card_image_le
     Finset.card_image_le)).trans ?_
   have kn:k≤ n:=(Nat.clog_le_iff_le_pow (by decide:1<2)).mpr (Nat.lt_two_pow_self).le
   simpa [J,n, two_mul, add_mul] using Nat.add_le_add
     (Nat.mul_le_mul_right n (Nat.succ_le_succ kn))
     (Nat.mul_le_mul_right n (Nat.succ_le_succ kn))
 · intro a
   have e0:(fun _=> f a)=row e f 0 (e a):=by funext b; simp [row, Nat.mod_one]
   rw [e0]; exact R (Nat.zero_le _) _
 intro F ε hp hu
 let c:=𝔼 a, F (fun _=> f a)
 let r (k):=𝔼 i, F (row e f k i)
 have hr (k:ℕ) (l:k≤ Nat.clog 2 n):|r k - c|≤ k*ε:=by
   induction k with
   | zero=>
     have hz:r 0=c:=by
       apply Fintype.expect_equiv e.symm
       intro i; congr 1; funext a; simp [row, Nat.mod_one]
     simp [hz]
   | succ k ih=>
     rw [Nat.cast_succ, add_comm (k:ℝ), add_mul, one_mul]
     apply (abs_sub_le _ (r k) _).trans
     apply add_le_add _ (ih (Nat.le_of_succ_le l))
     simp only [r, hs k]
     apply splice_step
     intro _ b
     refine hu _ _ (h k (σ k b)) (R (Nat.le_of_succ_le l) b)
       (H (Nat.le_of_succ_le l) _) ?_ ?_
     · convert R l b using 1
       rw [hs k b]; funext a; cases e:p k a <;> simp [splice,h,e]
     · convert H (Nat.le_of_succ_le l) b using 1
       funext a; cases e:p k a <;> simp [splice,h,e]
 have hk:n≤2^k:=(Nat.clog_le_iff_le_pow (by decide:1<2)).mp le_rfl
 rw [add_mul, one_mul, add_comm _ ε]
 apply (abs_sub_le _ (r k) _).trans
 apply add_le_add _ (hr k le_rfl)
 rw [abs_sub_comm, ← Fintype.expect_const (ι:=Fin n) (F f)]
 apply mean_close
 intro i
 let σ:Equiv.Perm A:=e.trans ((Equiv.addLeft i).trans e.symm)
 have he:row e f k i=fun a=> f (σ a):=by
   funext a
   rw [row, Nat.mod_eq_of_lt ((e a).isLt.trans_le hk), Fin.cast_val_eq_self]
   rfl
 rw [he]
 exact hp σ (he ▸ R le_rfl i)
end Pas
-- Torque.Probe.Denominator
section
noncomputable section
section
namespace HX.Hom
open NSA Growth
variable {G:Scale} {κ:Sig G} {C:HX G κ} {X:C.Obj} {f g:HX.Hom X X}
lemma Bijective.of_comp_outer (h:(f.comp g).Bijective):f.Bijective:=by
 apply Surjective.bijective _ le_rfl
 rw [surjective_iff]; intro y
 obtain ⟨x,hx⟩:=surjective_iff.mp h.2 y
 exact ⟨g x, by rwa [comp_apply] at hx⟩
lemma Bijective.of_comp_inner (h:(f.comp g).Bijective):g.Bijective:=by
 apply Injective.bijective _ le_rfl
 intro _ x y e
 apply h.1
 rw [comp_apply, comp_apply, e]
end HX.Hom
namespace Square.Plates
open NSA Growth HX Params NSA.Pin35
def hdigit (p:HPrime) (n:(fixed ℕ)):(fixed ℕ):=(Lift.map₂ (fun (p:Nat.Primes) (n:ℕ)=> padicValNat p.val n) p n)
set_option maxHeartbeats 900000 in
lemma split_digit (p:HPrime) {n:(fixed ℕ)} (hn:0< n) :
   ∃ k:(fixed ℕ), p.nat^hdigit p n*k=n∧¬p.nat ∣ k:=by
 revert hn; refine (ask (ad (ad start p) n) _).use ?_; rintro ⟨⟨_,p⟩,n⟩ hn
 letI:Fact p.val.Prime:=⟨p.prop⟩
 change ∃ k:ℕ,p.val^padicValNat p.val n*k=n∧¬p.val∣k
 rw [Nat.padicValNat_def]
 obtain ⟨k,hk⟩:=pow_padicValNat_dvd p.val n
 refine ⟨k,hk.symm,?_⟩
 intro d
 suffices g:p.val^(multiplicity p.val n+1)∣n from Nat.not_succ_le_self _ ((padicValNat_dvd_iff_le hn.ne').mp g)
 rw [pow_succ]
 exact dvd_trans (mul_dvd_mul_left _ d) (dvd_of_eq hk.symm)
variable {plain:Bool} (z:Plates plain)
open NSA.Pin27 NSA.Transfer NSA.ShelfModel NF NSA.Lift
open scoped Classical
set_option maxHeartbeats 900000 in
lemma digit_inverse (p:HPrime) {n:(fixed ℕ)} (hn:0< n) :
   ∃ A:z.mat, z.k.IntegralAt p A∧
     z.natMat n*A=z.powMat p (hdigit p n):=by
 obtain ⟨k,hk,hu⟩:=split_digit p hn
 refine ⟨z.scalar (z.k.nn k)⁻¹, ?_, ?_⟩
 · obtain ⟨j,K,L,P,M,g,l,v,w⟩:=reps₄ z.k z.L p k
   have t:=rep_matrixSMul g l l (rep_fieldInv g (rep_nn g w)) (rep_matrixOne g l)
   apply (FlightRep.ia g l v t).mpr
   rw [internal_dvd] at hu
   have h:=rep_truth (rep_map₂ (· ∣ ·) (rep_map (fun q:Nat.Primes=> q.val) v) w)
   filter_upwards [(tr_not _ _ h).mp hu] with b u
   classical
   intro σ i j
   rw [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
   split
   · rw [mul_one, map_inv₀, map_natCast, norm_inv, cp_norm_nat_unit.mpr u, inv_one]
   · simp
 · generalize hdigit p n=e at hk ⊢
   rw [powMat_ofNat, ← hk]
   unfold natMat
   rw [← z.scalar_mul]
   congr 1
   have nz:k≠0:=fun d=> hu (d ▸ dvd_zero _)
   obtain ⟨j,K,N,M,g,l,m⟩:=reps₃ z.k (p.nat^e) k
   apply ((rep_fieldMul g (rep_nn g (pm l m)) (rep_fieldInv g (rep_nn g m))).eq_iff (rep_nn g l)).mpr
   filter_upwards [(tr_not _ _ (m.eq_iff (rep_std j (0:ℕ)))).mp nz] with i hi
   rw [Nat.cast_mul,mul_assoc,mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hi),mul_one]
variable [FlightPage z] [HotPage z]
variable {s:Slot} {p:HPrime} {m:Mode}
variable (hs:z.Live s) (hp:z.Has p) (hm:z.Valid m)
include hs hp hm
set_option maxHeartbeats 900000 in
lemma powY_bij {e:(fixed ℕ)} (he:z.G.Tiny (z.fare p e)) :
   (z.powY s p m e).Bijective:=by
 have d:=(B35.gap z.gaps_d.2 z.on_r.2).trans z.rG.le
 apply Hom.Surjective.bijective _ le_rfl
 rw [Hom.surjective_iff_dim_le_rank, Hom.rank, z.dim_powY hs hp hm (by
   apply B35.fareUndo p.log_bounds.1;rw [← z.fare_eq];exact (he.mono d).mod),
     (z.free_Y_mass hs hp hm).dim]
 have eq:z.G.res (z.fare p e*s.nu)=0:=by
   exact B35.resTiny (he.mul_mod (Slot.nu35 (Slot.later35 hs.mod d)))
 rw [eq]
 exact le_of_eq (by ring)
lemma natY_bij_of_digit {n:(fixed ℕ)} (hn:0< n) (h:z.G.Tiny (z.fare p (hdigit p n))) :
   (z.verY s p m m (z.natMat n)).Bijective:=by
 obtain ⟨A,hA,eq⟩:=z.digit_inverse p hn
 apply Hom.Bijective.of_comp_outer (g:=z.verY s p m m A)
 rw [← z.verY_mul hs hp hm hm hm ((z.ok_natMat _).flies ..) (z.fliesV hA ..), eq]
 exact z.powY_bij hs hp hm h
omit hs hm hp [FlightPage z] [HotPage z] in
set_option maxHeartbeats 900000 in
lemma fare_digit_le {n k:(fixed ℕ)} (h:p.nat^hdigit p n≤ k) :
   z.fare p (hdigit p n)≤ z.logSize k:=by
 rw [← logSize_power]
 unfold logSize
 apply div_le_div_of_nonneg_right _ z.on_n.1.le
 revert h; refine (ask (ad (ad (ad start p) n) k) _).use ?_; rintro ⟨⟨⟨_,p⟩,n⟩,k⟩ h;try dsimp +instances only [Sigma.casesOn,im] at *
 have p0:=p.prop.pos
 exact Real.log_le_log (by positivity) (by exact_mod_cast h)
set_option maxHeartbeats 900000 in
lemma natY_bij {n:(fixed ℕ)} (hn:0< n) (h:z.G.Tiny (z.logSize n)) :
   (z.verY s p m m (z.natMat n)).Bijective:=by
 apply z.natY_bij_of_digit hs hp hm hn
 have d:=z.fare_digit_le (n:=n) (k:=n) (p:=p) (by
   revert hn; refine (ask (ad (ad start p) n) _).use ?_; rintro ⟨⟨_,p⟩,n⟩ hn;try dsimp +instances only [Sigma.casesOn,im] at *
   change p.val^padicValNat p.val n≤ n
   rw [Nat.padicValNat_def]
   exact Nat.le_of_dvd hn (pow_padicValNat_dvd ..))
 have nn:0≤ z.fare p (hdigit p n):=by
   exact (z.ht_nonneg _).trans (z.ht_powMat p _)
 exact Grow.trans_much (K36.rise nn d) h
end Square.Plates
open NSA Square Growth NSA.Pin35
namespace Pas
def mahDenom (k:(fixed ℕ)):(fixed ℕ):=(Lift.map (fun k=>(denom k).natAbs) k)
end Pas
namespace Square.Plates
open Params
variable {plain:Bool} (z:Plates plain)
set_option maxHeartbeats 900000 in
lemma mah_digit_le (p) {k} (hk:0< k) :
   z.fare p (hdigit p (Pas.mahDenom k))≤ z.logSize k:=by
 apply z.fare_digit_le
 revert hk; refine (ask (ad (ad start p) k) _).use ?_; rintro ⟨⟨_,p⟩,k⟩ hk;try dsimp +instances only [Sigma.casesOn,im] at *
 rw [Pas.padic_denom p.prop]
 exact Nat.pow_log_le_self _ hk.ne'
variable [FlightPage z] [HotPage z]
set_option maxHeartbeats 900000 in
lemma mahY_bij {s p m} (hs:z.Live s) (hp:z.Has p) (hm:z.Valid m)
   {k} (hk:0< k) (h:z.G.Tiny (z.logSize k)) :
   (z.verY s p m m (z.natMat (Pas.mahDenom k))).Bijective:=by
 apply z.natY_bij_of_digit hs hp hm
 · refine (ask (ad start k) _).use ?_; rintro ⟨_,k⟩;exact Int.natAbs_pos.mpr (Pas.denom_pos k).ne'
 have d:=z.mah_digit_le p hk
 have nn:0≤ z.fare p (hdigit p (Pas.mahDenom k)):=by
   exact (z.ht_nonneg _).trans (z.ht_powMat p _)
 exact Grow.trans_much (K36.rise nn d) h
end Square.Plates
end
end
end
-- Shield.API
section
noncomputable section
namespace Square.Shield
open NSA Growth HX Pas NSA.Pin21
abbrev Line (L:NSA.Obj.{0}):=NSA.Arr L (fixed ℕ)
abbrev Button:=fixed (ℕ→ Bool)
def select {L:NSA.Obj.{0}} (index:Line L) (b:Button):Pas.Swatch L :=
 by
 refine (im (ad (ad (ad start L) index) b) _).pick ?_;rintro ⟨⟨⟨_,L⟩,index⟩,b⟩
 exact fun i=> b (index i)
end Square.Shield
section
open Square Square.Shield
open NSA Growth HX Pas NSA.Pin21
def Square.Params.squareInt
   (z:Params) (A:zMat z.L):z.intSquare:=by
 refine (im (ad (ad start z.L) A) _).pick ?_;rintro ⟨⟨_,I⟩,A⟩;exact A
abbrev Square.Params.front (z:Params) (A:zMat z.L) :=
 z.fromInt (z.squareInt A)
end
namespace Square.Shield
open NSA Growth HX Pas NSA.Pin21
structure Deck {plain:Bool} (z:Plates plain) [HIdx z.L] where
 s:Slot
 live:z.Live s
 p:HPrime
 has:z.Has p
 index:Line z.L
 E:zMat z.L
 F:zMat z.L
 w:(fixed ℕ)
 positive:0< w
 charge:z.sharp.Tiny (z.fare p (Plates.hdigit p w))
 undo:F*E=(w:(fixed ℤ)) • (1:zMat z.L)
 U:zMat z.L
 N:zMat z.L
 B:zMat z.L
 factor:E*U=N
 inverse:N*B=(w:(fixed ℤ)) • (1:zMat z.L)
 upper:pred (ad (ad (ad start z.L) index) U) (by rintro ⟨⟨⟨_,L⟩,u⟩,x⟩;exact ∀ i j, x i j≠0→ u i≤ u j)
 lower:pred (ad (ad (ad start z.L) index) N) (by rintro ⟨⟨⟨_,L⟩,u⟩,x⟩;exact ∀ i j, x i j≠0→ u j≤ u i)
 J:NSA.Obj.{0}
 f:NSA.Arr J (NSA.Arr z.k.Gal z.k.K)
 label:NSA.Arr z.L J
 k:NSA.Arr z.L (fixed ℤ)
 tensor:∀ j, z.k.TensorUnit p (f j)
 order (l r:Button) (d:(fixed ℕ)) :
   (∀ i j, select index l i=std true→ select index r j=std true→
     d≤ index i - index j)→
   z.HasOrder (z.squareInt (zMask (select index l)*F))
     (z.squareInt (E*zMask (select index r))) label k d
section
variable {plain:Bool} {z:Plates plain} [HIdx z.L] (t:Deck z)
namespace Deck
abbrev spin:=z.spin t.f t.label t.k
abbrev Sep:=z.Y t.s t.p .sep
abbrev Can:=z.Y t.s t.p .canon
abbrev br (g:z.branch):HX.Hom t.Sep t.Sep:=z.brY t.s t.p .sep .sep g
abbrev vert (M:z.mat):HX.Hom t.Sep t.Sep:=z.verY t.s t.p .sep .sep M
abbrev encode:=t.vert (z.front t.E)
abbrev decode:=t.vert (z.front t.F)
abbrev mask (b:Button):=t.vert (z.front (zMask (select t.index b)))
abbrev C:HX.Hom t.Can t.Sep:=z.changeY t.s t.p .canon .sep
structure Pivot (g:z.branch) (M:z.mat):Prop where
 flies:z.FliesB t.s t.p .sep .sep g
 integral:z.k.IntegralAt t.p M
 cross:g*z.vert M=z.vert M*t.spin
 bij:(t.vert M).Bijective
 encode:z.front t.E*M=M*z.front t.E
 mask (b:Button) :
   let m:=z.front (zMask (select t.index b))
   m*M=M*m
structure Sleeve (lo hi:Line z.L) (V W:t.Sep.Sub):Prop where
 slope (i j):lo i≤ hi j+(t.index i - t.index j)
 bound (i):lo i≤ t.s.m z.n
 high (b:Button) (a:(fixed ℕ)) (h:∀ i, select t.index b i=std true→ a≤ hi i) :
   (t.mask b).image W≤ z.tailY t.s t.p .sep a
 low (b:Button) (a:(fixed ℕ)) (h:∀ i, select t.index b i=std true→ lo i≤ a) :
   ∃ T:t.Sep.Sub, T≤ z.tailY t.s t.p .sep a∧
     T.Free z.B (z.unit*z.G.res t.s.mu - z.unit*z.G.res (z.notch t.s a).mu)∧
     (t.mask b).image T≤ V
end Deck
end
def Wear {plain:Bool} (z:Plates plain):Prop :=
 ∀ [HIdx z.L] (t:Deck z) (g:z.branch) (M:z.mat),
   t.Pivot g M→
   ∀ (lo hi:Line z.L) (V W:t.Sep.Sub),
     t.Sleeve lo hi V W→
     ((t.br g).image (t.encode.image W)).leak t.C.range≤
       (t.encode.image V).leak t.C.range
end Square.Shield
end
end
-- Pas.Pack.Residue
section
noncomputable section
namespace Pas
open NSA Growth NSA.Pin21
def PackLog {g:Scale} (z:g.R) (A:Obj.{0}):Prop :=
 Growth.Grow z.val (hlog (hcard A)) 1
variable {A I:Obj.{0}}
def hsplice (p:NSA.Arr A (fixed Bool)) (f g:NSA.Arr A I) :
   NSA.Arr A I:=by
 refine (im (ad (ad (ad (ad (ad start A) I) p) f) g) _).pick ?_;rintro ⟨⟨⟨⟨⟨_,A⟩,I⟩,p⟩,f⟩,g⟩
 exact splice p f g
def hrotate (σ:HPerm A) (f:NSA.Arr A I) :
   NSA.Arr A I:=by
 refine (im (ad (ad (ad (ad start A) I) σ) f) _).pick ?_;rintro ⟨⟨⟨⟨_,A⟩,I⟩,σ⟩,f⟩
 exact fun a=> f (σ a)
set_option maxHeartbeats 650000 in
lemma hsplice_apply (p:NSA.Arr A (fixed Bool)) (f g:NSA.Arr A I) (a:A) :
   hsplice p f g a=if p a=std true then g a else f a:=by
 by_cases u:p a=std true
 · rw [if_pos u]
   revert u;refine (ask (ad (ad (ad (ad (ad (ad start A) I) p) f) g) a) _).use ?_;rintro ⟨⟨⟨⟨⟨⟨_,A⟩,I⟩,p⟩,f⟩,g⟩,a⟩ u
   simp [splice,show p a=true from u]
 rw [if_neg u]
 revert u;refine (ask (ad (ad (ad (ad (ad (ad start A) I) p) f) g) a) _).use ?_;rintro ⟨⟨⟨⟨⟨⟨_,A⟩,I⟩,p⟩,f⟩,g⟩,a⟩ u
 simp [splice,show p a≠true from u]
set_option maxHeartbeats 650000 in
lemma hrotate_apply (σ:HPerm A) (f:NSA.Arr A I) (a:A) :
   hrotate σ f a=f (σ a):=by refine (ask (ad (ad (ad (ad (ad start A) I) σ) f) a) _).use ?_;rintro ⟨⟨⟨⟨⟨_,A⟩,I⟩,σ⟩,f⟩,a⟩;rfl
open NSA.ShelfModel NSA.Transfer
private def avgFn (A I:Type) (f:A→ I) (F:(A→ I)→ℝ):ℝ:=by
 classical
 exact if h:Finite A then
   letI:=Fintype.ofFinite A
   (∑ a:A,F (fun _=> f a))/(Nat.card A:ℝ) else 0
private def avgVal (f:Arr A I) (F:Arr (Arr A I) (fixed ℝ)):Hy ℝ:=by
 refine (im (ad (ad (ad (ad start A) I) f) F) _).pick ?_;rintro ⟨⟨⟨⟨_,A⟩,I⟩,f⟩,F⟩
 exact avgFn A I f F
set_option maxHeartbeats 600000 in
private lemma avgVal_eq [ha:HFinite A] [hn:Nonempty A] (f:Arr A I) (F:Arr (Arr A I) (fixed ℝ)):
   avgVal f F=hexpect (HDist.unif A) (fun a=> F (iconst A (f a))):=by
 obtain ⟨j,T,U,a,b⟩:=pair_rep_hy A I
 obtain ⟨r,X,x⟩:=(rep_arr a b).exists_rep f
 obtain ⟨s,Y,y⟩:=(rep_arr (rep_arr (a.reidx r) (b.reidx r)) (rep_std r.stage ℝ)).exists_rep F
 obtain ⟨t,_,u⟩:=reindex_of_eventually (((rep_finite ((a.reidx r).reidx s)).mp ha.out).and
   ((tr_nonempty _ _ ((a.reidx r).reidx s)).mp hn))
 have l:=((a.reidx r).reidx s).reidx t
 have n:=((b.reidx r).reidx s).reidx t
 have e:Rep t.stage (avgVal f F) (fun i=> avgFn (T (r (s (t i)))) (U (r (s (t i)))) (X (s (t i))) (Y (t i))):=by
   exact Transfer.Prog.rep_read _ _ _ _ _ _ _ (Transfer.Prog.models_push _ _ _ _ _ _ _
     (Transfer.Prog.models_push _ _ _ _ _ _ _ (Transfer.Prog.models_push _ _ _ _ _ _ _
     (Transfer.Prog.models_push _ _ _ _ _ _ _ Transfer.Prog.models_empty l) n) ((x.reidx s).reidx t)) (y.reidx t))
 letI:∀ i,Finite (T (r (s (t i)))):=fun i=>(u i).1
 letI:∀ i,Nonempty (T (r (s (t i)))):=fun i=>(u i).2
 letI:∀ i,Fintype (T (r (s (t i)))):=fun i=> Fintype.ofFinite _
 have m:=HDist.rep_measure l (HDist.rep_uniform l (HFinset.rep_allS l ha.out (fun i=>(u i).1))
   ⟨Classical.ofNonempty,HFinset.mem_univ _⟩ (fun _=> Finset.univ_nonempty))
 refine (e.eq_iff (rep_heval l m (fun a=> F (iconst A (f a))) (fun i a=> Y (t i) (fun _=> X (s (t i)) a)) ?_)).mpr ?_
 · intro k q h v
   have j:=l.reidx q
   have w:=n.reidx q
   exact rep_ieval (rep_arr j w) (rep_std _ ℝ) ((y.reidx t).reidx q)
     (rep_iconst j w (rep_ieval j w (((x.reidx s).reidx t).reidx q) v))
 · exact Filter.Eventually.of_forall fun i=> by
     simp only [avgFn,dif_pos (u i).1,FProb.eval_uniform,Nat.card_eq_fintype_card,Finset.card_univ]
open NSA.Transfer.Prog
private def testSp {A I:Type} (S:Finset (A→ I)) (F:(A→ I)→ℝ) (ε:ℝ) (p:A→ Bool) (g h:A→ I):Prop:=
 g∈ S→ h∈ S→ splice p g h∈ S→ splice p h g∈ S→
 |(F (splice p g h)+F (splice p h g))-(F g+F h)|≤ε
private def testRo {A I:Type} (f:A→ I) (S:Finset (A→ I)) (F:(A→ I)→ℝ) (ε:ℝ) (σ:Equiv.Perm A):Prop:=
 (fun a=> f (σ a))∈ S→|F (fun a=> f (σ a))-F f|≤ε
private def testF {A I:Type} (f:A→ I) (S:Finset (A→ I)) (F:(A→ I)→ℝ) (ε:ℝ):Prop:=
 0≤ε→(∀σ,testRo f S F ε σ)→(∀p g h,testSp S F ε p g h)→
 |F f-avgFn A I f F|≤(Real.log (Nat.card A)/Real.log 2+2)*ε
private def testS {A I:Type} (f:A→ I) (S:Finset (A→ I)):Prop:=
 (S.card:ℝ)≤2*((Nat.card A:ℝ)+1)*Nat.card A+1∧f∈ S∧
 (∀a,(fun _=> f a)∈ S)∧∀ F ε,testF f S F ε
section
variable {j:Stage} {a b:Sample→ Type} {t:∀i,Finset (a i→ b i)} {u:∀i,(a i→ b i)→ℝ}
   {f:Arr A I} {x:∀i,a i→ b i} {S:HFinset (Arr A I)} {F:Arr (Arr A I) (fixed ℝ)}
   {e:Sample→ℝ} {ε:Hy ℝ}
private lemma rspl {p:Arr A (fixed Bool)} {y:∀i,a i→ Bool} {g:Arr A I} {z:∀i,a i→ b i}
   (l:Rep j A a) (m:Rep j I b) (o:Rep j p y) (r:Rep j f x) (s:Rep j g z):
   Rep j (hsplice p f g) (fun i=> splice (y i) (x i) (z i)):=
 rep_read _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ models_empty l) m) o) r) s)
private lemma rrot {σ:HPerm A} {y:∀i,Equiv.Perm (a i)}
   (l:Rep j A a) (m:Rep j I b) (o:Rep j σ y) (r:Rep j f x):
   Rep j (hrotate σ f) (fun i z=> x i (y i z)):=
 rep_read _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ models_empty l) m) o) r)
private lemma rav (l:Rep j A a) (m:Rep j I b) (r:Rep j f x) (b₀:Rep j F u):
   Rep j (avgVal f F) (fun i=> avgFn (a i) (b i) (x i) (u i)):=
 rep_read _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ models_empty l) m) r) b₀)
private lemma rabs {x:Hy ℝ} {y:Sample→ℝ} (g:Rep j x y):Rep j |x| (fun i=>|y i|):=by
 rw [internal_abs];exact Lift.rep_map _ g
private lemma trRo (l:Rep j A a) (m:Rep j I b) (r:Rep j f x) (h:Rep j S t) (v:Rep j F u) (w:Rep j ε e):
   Tr j (∀σ,hrotate σ f∈ S→|F (hrotate σ f)-F f|≤ε)
     (fun i=>∀σ,testRo (x i) (t i) (u i) (e i) σ):=by
 refine tr_all _ _ _ (fun i=> testRo (x i) (t i) (u i) (e i)) (rep_equiv l l) ?_
 intro σ k y d
 have z:=rrot (l.reidx k) (m.reidx k) d (r.reidx k)
 have g:=(rep_arr l m).reidx k
 exact tr_arrow _ _ _ _ (HFinset.rep_mem g (h.reidx k) z)
   (ple (rabs (ps (rep_ieval g (rep_std _ ℝ) (v.reidx k) z)
   (rep_ieval g (rep_std _ ℝ) (v.reidx k) (r.reidx k)))) (w.reidx k))
set_option maxHeartbeats 550000 in
private lemma trSp (l:Rep j A a) (m:Rep j I b) (h:Rep j S t) (v:Rep j F u) (w:Rep j ε e):
   Tr j (∀p g k,g∈ S→ k∈ S→ hsplice p g k∈ S→ hsplice p k g∈ S→
      |(F (hsplice p g k)+F (hsplice p k g))-(F g+F k)|≤ε)
     (fun i=>∀p g k,testSp (t i) (u i) (e i) p g k):=by
 refine tr_all _ _ _ (fun i p=>∀g k,testSp (t i) (u i) (e i) p g k) (rep_arr l (rep_std _ Bool)) ?_
 intro p o y d
 refine tr_all _ _ _ (fun i g=>∀k,testSp (t (o i)) (u (o i)) (e (o i)) (y i) g k) ((rep_arr l m).reidx o) ?_
 intro g q z r
 refine tr_all _ _ _ (fun i=> testSp (t (o (q i))) (u (o (q i))) (e (o (q i))) (y (q i)) (z i))
   (((rep_arr l m).reidx o).reidx q) ?_
 intro k n _ s
 have A₀:=((l.reidx o).reidx q).reidx n
 have I₀:=((m.reidx o).reidx q).reidx n
 have D:=rep_arr A₀ I₀
 have S₀:=((h.reidx o).reidx q).reidx n
 have F₀:=((v.reidx o).reidx q).reidx n
 have p₀:=(d.reidx q).reidx n
 have g₀:=r.reidx n
 have G:=rspl A₀ I₀ p₀ g₀ s
 have K:=rspl A₀ I₀ p₀ s g₀
 refine tr_arrow _ _ _ _ (HFinset.rep_mem D S₀ g₀) (tr_arrow _ _ _ _ (HFinset.rep_mem D S₀ s)
   (tr_arrow _ _ _ _ (HFinset.rep_mem D S₀ G) (tr_arrow _ _ _ _ (HFinset.rep_mem D S₀ K) ?_)))
 exact ple (rabs (ps (pa (rep_ieval D (rep_std _ ℝ) F₀ G) (rep_ieval D (rep_std _ ℝ) F₀ K))
   (pa (rep_ieval D (rep_std _ ℝ) F₀ g₀) (rep_ieval D (rep_std _ ℝ) F₀ s)))) (((w.reidx o).reidx q).reidx n)
end
private lemma testSample {A I:Type} [Finite A] [Nonempty A] (f:A→ I):∃S,testS f S:=by
 classical
 letI:=Fintype.ofFinite A
 have hc:=Fintype.card_pos (α:=A)
 obtain ⟨S,c,u,v,q⟩:=pack_support f
 refine ⟨S,?_,u,v,?_⟩
 · rw [Nat.card_eq_fintype_card];exact_mod_cast c
 intro F ε hε hp hs
 have h:=q F ε hp hs
 simp only [avgFn,dif_pos (inferInstance:Finite A),Nat.card_eq_fintype_card]
 rw [Finset.expect_eq_sum_div_card,Finset.card_univ] at h
 refine h.trans (mul_le_mul_of_nonneg_right ?_ hε)
 rw [← Real.natCeil_logb_natCast]
 norm_num
 have hn:(1:ℝ)≤ Fintype.card A:=by exact_mod_cast hc
 have k:=Nat.ceil_lt_add_one (Real.logb_nonneg (by norm_num:(1:ℝ)<2) hn)
 unfold Real.logb at *
 linarith only [k]
set_option maxHeartbeats 1200000 in
private lemma pack_hyper [ha:HFinite A] [hne:Nonempty A] (f:NSA.Arr A I) :
   ∃ S:HFinset (NSA.Arr A I),
     (HFinset.card S:(fixed ℝ))≤2*((hcard A:(fixed ℝ))+1)*hcard A+1∧
     f∈ S∧(∀ a, iconst A (f a)∈ S)∧
     ∀ (F:NSA.Arr (NSA.Arr A I) (fixed ℝ)) (ε:(fixed ℝ)), 0≤ε→
     (∀ σ, hrotate σ f∈ S→|F (hrotate σ f) - F f|≤ε)→
     (∀ p g h, g∈ S→ h∈ S→ hsplice p g h∈ S→ hsplice p h g∈ S→
       |(F (hsplice p g h)+F (hsplice p h g)) - (F g+F h)|≤ε)→
     |F f - hexpect (HDist.unif A) (fun a=> F (iconst A (f a)))|≤
       (hlog (hcard A)/std (Real.log 2)+2)*ε:=by
 simp_rw [← avgVal_eq]
 obtain ⟨j,a,b,l,m⟩:=pair_rep_hy A I
 obtain ⟨o,x,r⟩:=(rep_arr l m).exists_rep f
 have d:=l.reidx o
 have k:=m.reidx o
 refine (tr_ex _ _ _ (fun i=> testS (x i)) (rep_hFinset (rep_arr d k)) ?_).mpr ?_
 · intro S v t h
   have a₀:=d.reidx v
   have b₀:=k.reidx v
   have D:=rep_arr a₀ b₀
   have X:=r.reidx v
   have N:Rep v.stage (hnatCast (hcard A):Hy ℝ) _:=phnat (rep_hcard a₀)
   have O:=rep_std v.stage (1:ℝ)
   have T:=rep_std v.stage (2:ℝ)
   refine tr_and _ _ _ _ (ple (phnat (HFinset.rep_card D h)) (pa (pm (pm T (pa N O)) N) O))
     (tr_and _ _ _ _ (HFinset.rep_mem D h X) (tr_and _ _ _ _ ?_ ?_))
   · refine tr_all _ _ _ (fun i z=>(fun _=> x (v i) z)∈ t i) a₀ ?_
     intro _ q _ g
     have A₀:=a₀.reidx q
     have I₀:=b₀.reidx q
     exact HFinset.rep_mem (D.reidx q) (h.reidx q) (rep_iconst A₀ I₀ (rep_ieval A₀ I₀ (X.reidx q) g))
   refine tr_all _ _ _ (fun i F=>∀ε,testF (x (v i)) (t i) F ε) (rep_arr D (rep_std _ ℝ)) ?_
   intro F w u H
   refine tr_all _ _ _ (fun i=> testF (x (v (w i))) (t (w i)) (u i)) (rep_std _ ℝ) ?_
   intro ε z _ E
   have A₀:=(a₀.reidx w).reidx z
   have I₀:=(b₀.reidx w).reidx z
   have S₀:=(h.reidx w).reidx z
   have X₀:=(X.reidx w).reidx z
   have F₀:=H.reidx z
   refine tr_arrow _ _ _ _ (ple (pz _) E) (tr_arrow _ _ _ _ (trRo A₀ I₀ X₀ S₀ F₀ E)
     (tr_arrow _ _ _ _ (trSp A₀ I₀ S₀ F₀ E) ?_))
   exact ple (rabs (ps (rep_ieval (rep_arr A₀ I₀) (rep_std _ ℝ) F₀ X₀) (rav A₀ I₀ X₀ F₀)))
     (pm (pa (pd (Lift.rep_map Real.log (phnat (rep_hcard A₀))) (rep_std _ (Real.log 2))) (rep_std _ (2:ℝ))) E)
 · filter_upwards [(rep_finite d).mp ha.out,(tr_nonempty _ _ d).mp hne] with i y z
   letI:=y;letI:=z
   exact testSample (x i)
variable {g:Scale} [HFinite A] [Nonempty A]
open HMeasure
variable [Testable A]
private lemma liftConst (A I:Obj.{0}):Legal (fun v:I=> iconst A v):=by
 refine legal_fun fun J _ h=>?_
 exact plot_read _ _ _ (plot_push _ _ (plot_push _ _ (plot_push _ _ (legal_all _).plot
   (legal_auto A J)) (legal_auto I J)) h)
private lemma packBound {g₀ B D:Hy ℝ} (hb:Grow g₀ B 1)
   (h:∀ε:Hy ℝ,0<ε→ Grow g₀ 1 ε→|D|≤ B*ε):Much g₀ D 1:=by
   intro hn
   let ε:=|D|/max 1 B/2
   have he:0<ε∧Growth.Grow g₀ 1 ε:=by
     have m:0< max 1 B:=zero_lt_one.trans_le (le_max_left ..)
     have j:0 < |D|:=abs_pos.mpr (Grow.nonzero hn one_ne_zero)
     refine ⟨div_pos (div_pos j m) zero_lt_two,?_⟩
     have k:Grow g₀ (max 1 B) 1:=by
       rcases le_total 1 B with e|e
       · rwa [max_eq_right e]
       rw [max_eq_left e];exact Grow.refl _
     have w:=Grow.mul (Grow.weaken B35.twice) k
     rw [one_mul] at w
     have t:=Grow.mul w (Grow.refl ε)
     rw [one_mul,show 2*max 1 B*ε=|D| by unfold ε;field_simp] at t
     exact Grow.trans hn (Grow.trans (Grow.of_abs_le (abs_abs _).ge) t)
   have e:=h ε he.1 he.2
   have m:0< max 1 B:=lt_of_lt_of_le zero_lt_one (le_max_left ..)
   have t:2*(max 1 B*ε)=|D|:=by unfold ε; field_simp
   nlinarith only [t,mul_pos m he.1,e,mul_le_mul_of_nonneg_right (le_max_right 1 B) he.1.le]
set_option maxHeartbeats 600000 in
private lemma fitPack {z a b:g.R}:AlmostEq z a b↔AlmostEq z.val a.val b.val:=Iff.rfl
private lemma downPack {z:g.R} {a b:Hy ℝ} (e:AlmostEq g.v a b):AlmostEq z.val a b:=
 fun u=> e (Grow.change u z.mod)
private lemma addPack {z a b c d:g.R} {x y t w:Hy ℝ}
   (e:AlmostEq z (a+b) (c+d)) (l:AlmostEq g.v x a.val) (m:AlmostEq g.v y b.val)
   (n:AlmostEq g.v t c.val) (k:AlmostEq g.v w d.val):AlmostEq z.val (x+y) (t+w):=by
 have h:=fitPack.mp e
 rw [Scale.R.val_add,Scale.R.val_add] at h
 exact AlmostEq.trans (downPack (AlmostEq.add l m)) (AlmostEq.trans h (AlmostEq.symm (downPack (AlmostEq.add n k))))
private lemma endPack {z a b:g.R} {x y:Hy ℝ} (l:AlmostEq g.v x a.val)
   (p:AlmostEq z.val x y) (m:AlmostEq g.v y b.val):AlmostEq z a b:=
 fitPack.mpr (AlmostEq.trans (AlmostEq.symm (downPack l)) (AlmostEq.trans p (downPack m)))
set_option maxHeartbeats 1300000 in
theorem pack {z:g.R} (ha:PackLog z A) {F:(NSA.Arr A I)→ g.R} (hf:Legal F)
   (hp:∀ σ f,AlmostEq z (F (hrotate σ f)) (F f))
   (hs:∀ p g h,AlmostEq z (F (hsplice p g h)+F (hsplice p h g)) (F g+F h))
   (f:NSA.Arr A I) :
   AlmostEq z (F f) (rexpect (HDist.unif A) (fun a=> F (iconst A (f a)))):=by
 obtain ⟨S,c,u,v,q⟩:=pack_hyper f
 have:SlimSupport (count S):=by
   rw [slim_iff, supp_count]
   have l:=testable_card A
   have w:=Grow.mul (Grow.weaken B35.twice) (Grow.add l (Grow.refl _))
   rw [one_mul] at w
   have d:=Grow.mul w l
   rw [one_mul] at d
   exact Grow.trans (K36.rise (trop_hnatCast _) c) (Grow.add d (Grow.refl 1))
 obtain ⟨G,hG⟩:=hf.approxRes_on (count S)
 rw [supp_count] at hG
 have p:AlmostEq z.val (G f) (hexpect (HDist.unif A) (fun a=> G (iconst A (f a)))):=by
   let B:=hlog (hcard A)/std (Real.log 2)+2
   have h2:0< std (Real.log 2):=by exact std_lt.mpr (Real.log_pos (by norm_num))
   have hb:Growth.Grow z.val B 1:=by
     have u:=Grow.mul (show Grow z.val (hlog (hcard A)) 1 from ha) (Grow.weaken (grow_std (Real.log 2)⁻¹))
     rw [one_mul,std_inv,← div_eq_mul_inv] at u
     exact Grow.add u (Grow.weaken B35.twice)
   refine packBound hb ?_
   intro ε ε0 εg
   have bnd {a b:Hy ℝ} (l:AlmostEq z.val a b):|a-b|≤ε:=by
     have v:=Much.abs_lt (Much.trans_grow l εg)
     rw [abs_of_pos ε0] at v;exact v.le
   refine q G ε ε0.le ?_ ?_
   · intro σ h
     exact bnd (AlmostEq.trans (downPack (hG _ h)) (AlmostEq.trans (fitPack.mp (hp σ f)) (AlmostEq.symm (downPack (hG _ u)))))
   · intro p x y hx hy ha hb
     exact bnd (addPack (hs p x y) (hG _ ha) (hG _ hb) (hG _ hx) (hG _ hy))
 have m:AlmostEq g.v (hexpect (HDist.unif A) (fun a=> G (iconst A (f a))))
     (rexpect (HDist.unif A) (fun a=> F (iconst A (f a)))).val :=
   reval_approx (HDist.measure (HDist.unif A))
     (f:=fun a=> F (iconst A (f a)))
     (g:=fun a=> G (iconst A (f a)))
     (legal_fun fun _ _ l=>(legal_ieval_const G).map ((liftConst A I).map ((legal_ieval_const f).map l))) (fun a=> hG _ (v a))
 exact endPack (hG _ u) p m
set_option maxHeartbeats 650000 in
theorem pack_exact (ha:g.Mod (hlog (hcard A))) {F:(NSA.Arr A I)→ g.R} (hf:Legal F)
   (hp:∀ σ f, F (hrotate σ f)=F f)
   (hs:∀ p g h, F (hsplice p g h)+F (hsplice p h g)=F g+F h)
   (f:NSA.Arr A I) :
   F f=rexpect (HDist.unif A) (fun a=> F (iconst A (f a))):=by
 have hL:PackLog (g.res g.v) A:=by exact C38.rise le_rfl ha
 have h:=pack hL hf (fun σ f=> by rw [hp];exact AlmostEq.refl _)
   (fun p f h=> by rw [hs];exact AlmostEq.refl _) f
 exact Scale.R.eq_iff.mpr ((C38.same le_rfl).mp h)
end Pas
end
end
-- Shield.Rank
section
noncomputable section
namespace Square.Shield
open NSA Growth HX Pas NSA.Pin35 NSA.P743Read
variable {G:Scale} {κ:Sig G} {C:HX G κ} {X:C.Obj}
lemma ker_rank {Y:C.Obj} (f:HX.Hom X Y):f.ker.dim+f.rank=X.dim:=by
 simpa only [top_inf_eq, Obj.Sub.dim_top, Hom.rank, Hom.range] using f.dim_inf_ker_add_image ⊤
lemma mem_pi_ker {I:NSA.Obj.{0}} [G.Small I] {Y:I→ C.Obj}
   {f:∀ i, HX.Hom X (Y i)} {x:X.El ⊤}
   (hY:Legal Y:=by solve_by_elim [legal_all,legal_ieval_const,Legal.app,Legal.map,Legal.plot,Plot.app,legal_fun,plot_fun]) (hf:Legal f:=by solve_by_elim [legal_all,legal_ieval_const,Legal.app,Legal.map,Legal.plot,Plot.app,legal_fun,plot_fun]) :
   (Hom.pi f).ker.contains x↔∀i,f i x=0:=by
 rw [Hom.mem_ker]
 refine ⟨fun e i=>?_, fun h=> HX.Obj.El.pi_ext (fun i=>?_)⟩
 · rw [← Hom.eval_pi hY hf, e, HX.Obj.El.eval_zero]
 · rw [Hom.eval_pi hY hf, h, HX.Obj.El.eval_zero]
variable {n:(fixed ℕ)} [G.Small (HFin n)] {Y:HFin n→ C.Obj}
variable (f:∀ i, HX.Hom X (Y i))
def past (k:(fixed ℕ)):X.Sub :=
 Obj.Sub.meet (fun i=> if hval i< k then (f i).ker else ⊤)
variable {f} (hY:Legal Y) (hf:Legal f)
include hY hf
private lemma tests:Legal (fun k:fixed ℕ=> fun i=> if hval i< k then (f i).ker else ⊤):=by
 refine legal_fun fun _ _ k=> plot_fun fun J r _ j=>?_
 exact plot_ite (legal_truth.map (Lift.plot_map₂ (fun x y:ℕ=> x< y) (indexLeg.map j) (k.reindex r)))
   (((Hom.legal_ker.map (legal_auto X J)).app (hY.map j)).app (hf.map j)) (legal_auto (⊤:X.Sub) J)
private lemma lpast:Legal (past f):=by
 refine legal_fun fun I _ x=>?_
 exact (((Obj.Sub.legal_meet.map (legal_auto (HFin n) I)).app (plot_proof _)).app
   (legal_auto X I)).app ((tests hY hf).map x)
private lemma sumLegal:Legal (fun i=>((f i).image (past f (hval i))).dim):=by
 refine legal_fun fun I _ h=>?_
 have y:=hY.map h
 exact (Obj.Sub.legal_dim.map y).app ((((Hom.legal_image.map (legal_auto X I)).app y).app (hf.map h)).app
   ((lpast hY hf).map (indexLeg.map h)))
lemma mem_past {x:X.El ⊤} {k:(fixed ℕ)} :
   (past f k).contains x↔∀ i, hval i< k→ f i x=0:=by
 rw [past,Obj.Sub.mem_meet ((tests hY hf).app (legal_all k))]
 refine forall_congr' fun i=>?_
 split <;> simp [*]
set_option maxHeartbeats 540000 in
lemma rank_pi :
   (Hom.pi f).rank=Scale.sum (fun i=>((f i).image (past f (hval i))).dim):=by
 have zero:past f 0=⊤:=by
   apply Obj.Sub.ext;intro x
   rw [mem_past hY hf]
   simp [show ∀k:fixed ℕ,¬k<0 from fun k=> by refine (ask (ad start k) _).use ?_; rintro ⟨_,k⟩;exact Nat.not_lt_zero _]
 have last:past f n=(Hom.pi f).ker:=by
   apply Obj.Sub.ext;intro x
   rw [mem_past hY hf,mem_pi_ker hY hf]
   simp [show ∀i:HFin n,hval i< n from fun i=> by refine (ask (ad (ad start n) i) _).use ?_; rintro ⟨⟨_,n⟩,i⟩;exact i.isLt]
 have step (i:HFin n):past f (hval i+1)=past f (hval i)⊓(f i).ker:=by
   apply Obj.Sub.ext;intro x
   rw [Obj.Sub.mem_inf, mem_past hY hf, mem_past hY hf, Hom.mem_ker]
   have stepIndex (j:HFin n):hval j< hval i+1↔hval j< hval i∨j=i:=by
     refine (ask (ad (ad (ad start n) i) j) _).use ?_; rintro ⟨⟨⟨_,n⟩,i⟩,j⟩
     change Fin n at i j
     change j.val< i.val+1↔j.val< i.val∨j=i
     constructor
     · intro h
       rcases lt_or_eq_of_le (Nat.le_of_lt_succ h) with e|e
       · exact Or.inl e
       exact Or.inr (Fin.ext e)
     · rintro (e|e)
       · exact Nat.lt_succ_of_lt e
       rw [e];exact Nat.lt_succ_self _
   simp [stepIndex,or_imp,forall_and]
 have tel:=Legal.sum_step (f:=fun k=>-(past f k).dim)
   (legal_fun fun I _ h=> Scale.legal_neg.map
     ((Obj.Sub.legal_dim.map (legal_auto X I)).app ((lpast hY hf).map h))) n
 rw [zero,last,Obj.Sub.dim_top] at tel
 rw [show (Hom.pi f).rank=- (Hom.pi f).ker.dim - -X.dim by
   linarith only [ker_rank (Hom.pi f)], ← tel]
 congr 1; funext i
 rw [step]
 linarith only [(f i).dim_inf_ker_add_image (past f (hval i))]
lemma rank_pi_le :
   (Hom.pi f).rank≤ Scale.sum (fun i=>(f i).rank):=by
 rw [rank_pi hY hf]
 exact Scale.sum_mono (sumLegal hY hf) (legal_fun fun I _ h=>
   ((Hom.legal_rank.map (legal_auto X I)).app (hY.map h)).app (hf.map h)) fun i=>
   Obj.Sub.dim_mono (Hom.image_le_range ..)
set_option maxHeartbeats 540000 in
lemma le_rank_pi {m:HFin n→ X.End} (hm:Legal m)
   (h:∀ i j, hval i< hval j→(f i).comp (m j)=0) :
   Scale.sum (fun i=>((f i).comp (m i)).rank)≤(Hom.pi f).rank:=by
 rw [rank_pi hY hf]
 refine Scale.sum_mono (legal_fun fun I _ h=>?_) (sumLegal hY hf) fun i=> Obj.Sub.dim_mono ?_
 · have l:=legal_auto X I
   have r:=hY.map h
   exact ((Hom.legal_rank.map l).app r).app ((((Hom.legal_comp.map l).app l).app r).app (hf.map h) |>.app (hm.map h))
 unfold Hom.range
 rw [Hom.image_comp]
 apply Hom.image_mono
 rw [Hom.image_le_iff]
 intro x _
 rw [mem_past hY hf]
 intro j hj
 rw [← Hom.comp_apply, h j i hj]
 simp
end Square.Shield
end
end
-- Pas.Pack.Switch
section
noncomputable section
namespace Pas
open NSA HX NSA.Pin21
variable {G:Scale} {κC:HX.Sig G} {C:HX G κC} {X:C.Obj} {s:Obs G}
variable {S A:Obj.{0}}
lemma hrotate_symm (σ:HPerm S) (f:NSA.Arr S A) :
   hrotate σ⁻¹ (hrotate σ f)=f:=by
 apply arr_ext;intro i;rw [hrotate_apply,hrotate_apply,HPerm.apply_inv_self]
lemma hsplice_twice (c:Swatch S) (f g:NSA.Arr S A) :
   hsplice c (hsplice c f g) (hsplice c g f)=f:=by
 apply arr_ext;intro i;by_cases h:c i=std true <;> simp only [hsplice_apply,h,if_true,if_false]
variable [HIdx S]
lemma fits_hrotate (σ:HPerm S) (f:NSA.Arr S A) :
   Fits (zRot σ) f (hrotate σ f):=by
 intro i j h;rw [hrotate_apply]
 suffices σ i=j by rw [this]
 revert h;refine (ask (ad (ad (ad (ad (ad (ad start S) σ) i) j) (idxFin (I:=S))) (idxDec (I:=S))) _).use ?_;rintro ⟨⟨⟨⟨⟨⟨_,S⟩,σ⟩,i⟩,j⟩,fS⟩,dS⟩ h;letI:=fS;letI:=dS
 change (if σ i=j then (1:ℤ) else 0)≠0 at h
 split at h
 · assumption
 · contradiction
lemma fits_splice (c:Swatch S) (f g:NSA.Arr S A) :
   Fits (zMask c) g (hsplice c f g):=by
 apply fits_mask; intro i h; rw [hsplice_apply, ite_eq_left h]
lemma fits_toggle (c:Swatch S) (f g:NSA.Arr S A) :
   Fits (zMask (toggle c)) f (hsplice c f g):=by
 apply fits_mask; intro i h; rw [hsplice_apply, ite_eq_right]
 revert h;refine (ask (ad (ad (ad start S) c) i) _).use ?_;rintro ⟨⟨⟨_,S⟩,c⟩,i⟩ h;change (!(c i))=true at h;simpa using h
namespace Board
def switch (b:Board S X) (c:Swatch S):(HX.Obj.prod X X).End :=
 ((b.mask (toggle c)).copair (b.mask c)).pair
   ((b.mask c).copair (b.mask (toggle c)))
lemma switch_apply (b:Board S X) (c:Swatch S) (v:(HX.Obj.prod X X).El s) :
   b.switch c v =
     (b.mask (toggle c) v.fst+b.mask c v.snd).pair
       (b.mask c v.fst+b.mask (toggle c) v.snd):=by simp [switch]
namespace Covers
variable {b:Board S X} {ok} (h:b.Covers ok)
include h
lemma switch_comp (c:Swatch S) :
   (b.switch c).comp (b.switch c)=Hom.id _:=by
 have e (x:X.El ⊤):b.mask c x+b.mask (toggle c) x=x:=by
   rw [← Hom.add_apply,h.mask_add_toggle,Hom.one_apply]
 apply Hom.ext
 intro v
 rw [Hom.comp_apply, switch_apply,switch_apply,Hom.id_apply]
 simp only [Obj.El.fst_pair,Obj.El.snd_pair,Hom.apply_add, ← Hom.mul_apply,
   h.toggle_mask,h.mask_toggle,h.mask_idem,Hom.zero_apply, add_zero,zero_add]
 rw [add_comm _ (b.mask c v.fst), e,e,Obj.El.eta]
lemma switch_twice (c:Swatch S) (v:(HX.Obj.prod X X).El s) :
   b.switch c (b.switch c v)=v:=by
 rw [← Hom.comp_apply,h.switch_comp,Hom.id_apply]
def switchIso (c:Swatch S):(HX.Obj.prod X X).Aut :=
 ⟨b.switch c, Hom.bijective_of_inverse _ (h.switch_twice c) (h.switch_twice c)⟩
lemma rot_inv (σ:HPerm S) :
   b.rot σ⁻¹=(b.rot σ)⁻¹:=by
 symm; rw [inv_eq_iff_mul_eq_one]
 apply Obj.Iso.hom_injective
 rw [Obj.Iso.hom_mul,Obj.Iso.hom_one,h.rot_hom,h.rot_hom,
   ← h.mul (h.ok_rot _) (h.ok_rot _), zRot_mul_inv,h.one]
theorem pack_sub [Testable S] [Nonempty S] (hl:G.Mod (hlog (hcard S)))
   {U:(NSA.Arr S A)→ X.Sub} (hu:Legal U)
   (hc:∀ ⦃P f g⦄, zHt P=0→ Fits P f g→(b.seat P).image (U f)≤ U g)
   (f:NSA.Arr S A) :
   (U f).dim=rexpect (HDist.unif S) (fun s=>(U (iconst S (f s))).dim):=by
 refine pack_exact (F:=fun g=>(U g).dim) hl (legal_fun fun I _ f=>
   (Obj.Sub.legal_dim.map (legal_auto X I)).app (hu.map f)) ?_ ?_ f
 · have hp (σ:HPerm S) (g:NSA.Arr S A) :
       (U g).dim≤(U (hrotate σ g)).dim:=by
     rw [← (b.rot σ).dim_image (U g), h.rot_hom]
     exact Obj.Sub.dim_mono (hc (zHt_rot _) (fits_hrotate σ g))
   intro σ g
   exact le_antisymm ((hp σ⁻¹ _).trans_eq (by rw [hrotate_symm])) (hp σ g)
 · intro c
   have hp (g k:NSA.Arr S A) :
       (U g).dim+(U k).dim≤
         (U (hsplice c g k)).dim+(U (hsplice c k g)).dim:=by
     rw [← Obj.Sub.dim_prod, ← Obj.Sub.dim_prod,
       ← (h.switchIso c).dim_image ((U g).prod (U k))]
     apply Obj.Sub.dim_mono
     rw [Hom.image_le_iff]
     intro v hv
     change Obj.Sub.contains _ (b.switch c v)
     rw [switch_apply, Obj.Sub.mem_prod,Obj.El.fst_pair,Obj.El.snd_pair]
     rw [Obj.Sub.mem_prod] at hv
     exact ⟨Obj.Sub.add_mem _
       (Hom.image_le_iff.mp (hc (zHt_mask _) (fits_toggle c g k)) hv.1)
       (Hom.image_le_iff.mp (hc (zHt_mask _) (fits_splice c g k)) hv.2),
       Obj.Sub.add_mem _
       (Hom.image_le_iff.mp (hc (zHt_mask _) (fits_splice c k g)) hv.1)
       (Hom.image_le_iff.mp (hc (zHt_mask _) (fits_toggle c k g)) hv.2)⟩
   intro g k
   exact le_antisymm ((hp _ _).trans_eq (by rw [hsplice_twice,hsplice_twice])) (hp g k)
end Covers
end Board
end Pas
end
end
-- Analytic.HW.Euler
section
noncomputable section
namespace HW
open Window DirSeries
def angles (S:Set Nat.Primes) (θ:Nat.Primes→ℝ):Table where
 a q:=S.indicator (fun p=>2*Real.cos (q.k*θ p)) q.p
 bound q:=by
   unfold Set.indicator
   split
   · rw [abs_mul, abs_of_pos (zero_lt_two:(0:ℝ)<2)]
     exact mul_le_of_le_one_right (by norm_num) (Real.abs_cos_le_one _)
   · norm_num
section
open Complex
private def aroot (p:Nat.Primes) (a:ℝ) (s:ℂ):ℂ :=
 exp (a*I)*exp (-(s+1/2)*logp p)
variable (p:Nat.Primes) (a:ℝ) {s:ℂ}
private lemma root_lt (hs:0< s.re):‖aroot p a s‖ < 1:=by
 simp [aroot, norm_exp]
 nlinarith [logp_pos p]
private lemma root_pair (n:ℕ) :
   aroot p a s^n+aroot p (-a) s^n =
     ((2*Real.cos (n*a):ℝ):ℂ)*exp (-(s+1/2)*(n*logp p)):=by
 rw [aroot, aroot, mul_pow, mul_pow, ← add_mul]
 simp_rw [← exp_nat_mul]
 push_cast
 rw [cos]
 ring_nf
private lemma root_z :
   exp (-(s+1/2)*logp p)=(Real.sqrt p.val:ℂ)*basePow p (1+s):=by
 have hsqrt:Real.sqrt p.val=Real.exp (logp p/2):=by
   rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos (by exact_mod_cast p.property.pos)]
   congr 1
   unfold logp; ring
 rw [hsqrt, ofReal_exp, ofReal_div, basePow_eq, ← exp_add]
 congr 1
 unfold logp
 push_cast
 ring
private lemma root_den (E:WeierstrassCurve ℚ) (hn:Nice E p a) :
   (1 - aroot p a s)*(1 - aroot p (-a) s)=den E p (1+s):=by
 have hp:aroot p a s*aroot p (-a) s=p.val*basePow p (1+s)^2:=by
   rw [aroot, aroot, mul_mul_mul_comm, ← exp_add]
   rw [ofReal_neg, neg_mul, add_neg_cancel, exp_zero, one_mul, root_z, ← sq, mul_pow,
     ← ofReal_pow, Real.sq_sqrt (by positivity), ofReal_natCast]
 have h:=root_pair (s:=s) p a 1
 rw [pow_one, pow_one, Nat.cast_one, one_mul, Nat.cast_one, one_mul, root_z] at h
 rw [hn]
 push_cast at h ⊢
 linear_combination hp - h
private lemma logsum {z:ℂ} (hz:‖z‖ < 1) :
   HasSum (fun k:ℕ+=> z^k.val/k.val) (-log (1-z)):=by
 refine (Function.Injective.hasSum_iff (g:=fun k:ℕ+=> k.val)
   Subtype.val_injective ?_).mpr (hasSum_taylorSeries_neg_log hz)
 rintro (_|n) hn
 · simp
 · exact False.elim (hn ⟨⟨_, n.succ_pos⟩, rfl⟩)
variable {S:Set Nat.Primes} {θ:Nat.Primes→ℝ} {E:WeierstrassCurve ℚ}
private lemma per_p (hs:0< s.re) (hp:p∈ S) (hn:Nice E p (θ p)) :
   exp (∑' k, term (angles S θ).coeff (s+1/2) (p,k))=localFactor E (1+s) p:=by
 have ht:=(logsum (root_lt p (θ p) hs)).add (logsum (root_lt p (-(θ p)) hs))
 have he (k:ℕ+):term (angles S θ).coeff (s+1/2) (p,k) =
     aroot p (θ p) s^k.val/k.val+aroot p (-(θ p)) s^k.val/k.val:=by
   rw [← add_div, root_pair, term, Table.coeff]
   change (↑(S.indicator (fun q=>2*Real.cos (k.val*θ q)) p:ℝ)/(k.val:ℂ)) *
     exp (-(s+1/2)*↑(k.val*logp p))=_
   rw [Set.indicator_of_mem hp]
   push_cast
   ring
 have hroot (b):1 - aroot p b s≠0 :=
   sub_ne_zero.mpr (fun e=>(root_lt p b hs).ne (by rw [← e, norm_one]))
 simp_rw [he]
 rw [ht.tsum_eq, exp_add, exp_neg, exp_neg, exp_log (hroot _), exp_log (hroot _),
   ← mul_inv, root_den _ _ E hn]
 rfl
end
def badPart (E:WeierstrassCurve ℚ) {S:Set Nat.Primes} (hS:Sᶜ.Finite) (s:ℂ) :=
 ∏ p∈ hS.toFinset, localFactor E s p
variable {E:WeierstrassCurve ℚ} {S:Set Nat.Primes}
lemma badPart_reg (hS:Sᶜ.Finite) {s:ℂ} (hs:1≤ s.re) :
   AnalyticAt ℂ (badPart E hS) s∧badPart E hS s≠0:=by
 refine ⟨?_, Finset.prod_ne_zero_iff.mpr (fun p _=>(localFactor_reg _ p hs).2)⟩
 unfold badPart
 exact Finset.analyticAt_fun_prod _ (fun p _=>(localFactor_reg E p hs).1)
lemma angles_prod (hS:Sᶜ.Finite) {θ:Nat.Primes→ℝ} (hn:∀ p∈ S, Nice E p (θ p))
   {s:ℂ} (hs:1/2< s.re) :
   HasProd (localFactor E (1+s))
     (badPart E hS (1+s)*Complex.exp (total (angles S θ).coeff (s+1/2))):=by
 classical
 have ha:=((angles S θ).coeff_abs (show 1<(s+1/2).re by simp; linarith)).sum
 have hg:HasProd (fun p=> Complex.exp (∑' k, term (angles S θ).coeff (s+1/2) (p,k)))
     (Complex.exp (total (angles S θ).coeff (s+1/2))):=by
   rw [total, ha.tsum_prod]
   unfold HasProd
   simp_rw [← Complex.exp_sum]
   exact (Complex.continuous_exp.tendsto _).comp ha.prod.hasSum
 have hb:HasProd (fun p=> if p∈ S then 1 else localFactor E (1+s) p)
     (badPart E hS (1+s)):=by
   unfold badPart
   have he:∀ p∈ hS.toFinset, (if p∈ S then 1 else localFactor E (1+s) p)=localFactor E (1+s) p :=
     fun p hp=> ite_eq_right (hS.mem_toFinset.mp hp)
   rw [← Finset.prod_congr rfl he]
   exact hasProd_prod_of_ne_finset_one (fun p hp=> ite_eq_left (by simpa using hp))
 refine (hb.mul hg).congr_fun (fun p=>?_)
 split
 · rename_i hp
   rw [one_mul, per_p p (by linarith) hp (hn p hp)]
 · rename_i hp
   simp [term, Table.coeff, angles, DirSeries.PP.p, hp]
end HW
end
end
-- Analytic.HW.Model
-- Reused 4 checked declarations from Conjectures.Bsd.LfunctionRational.Part60
-- Assembly.Mesh
noncomputable section
section
namespace Assembly
open Filter Real
open NSA Growth NSA.Pin35 NSA.Transfer NSA.ShelfModel
open scoped Topology
structure Mesh where
 d:ℝ
 n:(fixed ℕ)
 hd:0< d
 inf:Growth.Much 2 1 (n:(fixed ℝ))
 test:Testable (HFin n)
instance (m:Mesh):Testable (HFin m.n):=m.test
namespace Mesh
variable (P:Mesh)
abbrev I:=HFin P.n
def ℓ:(fixed ℝ):=std P.d/(P.n:(fixed ℝ))
lemma npos:0<(P.n:(fixed ℝ)):=by
 exact lt_of_le_of_ne (trop_hnatCast _) P.inf.nonzero.symm
lemma short:0< P.ℓ∧Growth.Much 2 P.ℓ 1:=by
 refine ⟨div_pos (by simpa only [std_zero] using std_lt.mpr P.hd) P.npos,?_⟩
 rw [ℓ,div_eq_mul_inv,mul_comm]
 exact Much.mul_bounded (K36.inv P.inf) (grow_std _)
def left (i:P.I):=(hval i:(fixed ℝ))*P.ℓ
set_option maxHeartbeats 450000 in
lemma placement (i:P.I):0≤ P.left i∧P.left i+P.ℓ≤ std P.d:=by
 have pos:=P.short.1
 have np:=P.npos
 unfold left ℓ at *
 revert pos np; refine (ask (ad (ad start P.n) i) _).use ?_; rintro ⟨⟨_,n⟩,i⟩ pos np
 change 0< P.d/(n:ℝ) at pos
 change 0<(n:ℝ) at np
 change 0≤(i.val:ℝ)*(P.d/n)∧(i.val:ℝ)*(P.d/n)+P.d/n≤ P.d
 constructor
 · exact mul_nonneg (by positivity) pos.le
 rw [← add_one_mul]
 exact (mul_le_mul_of_nonneg_right (by exact_mod_cast i.isLt) pos.le).trans
   (mul_div_cancel₀ _ np.ne').le
def place (i:P.I):ℝ:=sts (P.left i)
lemma shadow (i:P.I):HasSt (P.left i) (P.place i) :=
 has_sts (Grow.trans (K36.rise (P.placement i).1 (le_trans (le_add_of_nonneg_right P.short.1.le)
   (P.placement i).2)) (grow_std _))
lemma site (i:P.I):P.place i∈ Set.Icc 0 P.d:=by
 rw [Set.mem_Icc]
 have u:=(P.placement i).1
 have v:=(le_add_of_nonneg_right P.short.1.le).trans (P.placement i).2
 exact ⟨(HasSt.zero.le (P.shadow i)).mpr (AlmostLE.of_le u),
   ((P.shadow i).le (HasSt.of_std P.d)).mpr (AlmostLE.of_le v)⟩
def measure:HMeasure P.I :=
 HMeasure.density (HMeasure.count (HFinset.univ P.I)) (iconst P.I P.ℓ) (by
   intro i _;rw [iconst_apply];exact P.short.1.le)
private lemma countFin {j:Stage} {n:Sample→ℕ} (h:Rep j P.n n):
   Rep j (HMeasure.count (HFinset.univ P.I)) (fun i=> FMeasure.count (Finset.univ:Finset (Fin (n i)))):=by
 apply HMeasure.rep_count (rep_hfin h)
 convert HFinset.rep_allS (rep_hfin h) (inferInstance:HFinite P.I).out (fun _=> inferInstance) using 1
 all_goals try rfl
 all_goals try apply heq_of_eq
 funext i
 exact congrArg (@Finset.univ (Fin (n i))) (Subsingleton.elim ..)
private lemma mr {j:Stage} {n:Sample→ℕ} (h:Rep j P.n n) (w:∀i,0< P.d/(n i:ℝ)):
   Rep j P.measure (fun i=>(FMeasure.count (Finset.univ:Finset (Fin (n i)))).density
     (fun _=> P.d/(n i:ℝ)) (fun _ _=>(w i).le)):=by
 have t:=rep_hfin h
 have c:=P.countFin h
 have d:Rep j P.ℓ (fun i=> P.d/(n i:ℝ)):=pd (rep_std _ _) (phnat h)
 exact HMeasure.rep_density t c (rep_iconst t (rep_std _ ℝ) d)
   (by intro i _;rw [iconst_apply];exact P.short.1.le) (fun i _ _=>(w i).le)
private lemma takeN:∃j,∃n:Sample→ℕ,Rep j P.n n∧(∀i,0<(n i:ℝ))∧(∀i,0< P.d/(n i:ℝ)):=by
 obtain ⟨j,n,h⟩:=exists_rep_hy P.n
 obtain ⟨r,_,g⟩:=reindex_of_eventually ((plt (pz _) (phnat h)).mp P.npos)
 exact ⟨_,_,h.reidx r,g,fun i=> div_pos P.hd (g i)⟩
lemma mass:HMeasure.mass P.measure=std P.d:=by
 obtain ⟨j,n,h,u,v⟩:=P.takeN
 refine ((HMeasure.rep_mass (rep_hfin h) (P.mr h v)).eq_iff (rep_std _ _)).mpr (Eventually.of_forall ?_)
 intro i
 simp [mul_div_cancel₀ _ (u i).ne']
set_option maxHeartbeats 450000 in
lemma weigh (f:P.I→(fixed ℝ)) (hf:Legal f) :
   heval P.measure f=hsum (fun i=> P.ℓ*f i):=by
 obtain ⟨f,rfl⟩:=hf.internal
 obtain ⟨j,n,h,u,v⟩:=P.takeN
 obtain ⟨r,X,t⟩:=(rep_arr (rep_hfin h) (rep_std _ ℝ)).exists_rep f
 have g:=h.reidx r
 have b:=rep_hfin g
 have c:=P.countFin g
 have a:=rep_heval b (P.mr g (fun i=> v (r i))) (fun i=> f i) X
   (fun _ s _ k=> rep_ieval (b.reidx s) (rep_std _ _) (t.reidx s) k)
 have d:Rep r.stage P.ℓ (fun i=> P.d/(n (r i):ℝ)):=pd (rep_std _ _) (phnat g)
 exact a.unique (rep_heval b c (fun i=> P.ℓ*f i) (fun i y=> P.d/(n (r i):ℝ)*X i y)
   fun _ s _ k=> pm (d.reidx s) (rep_ieval (b.reidx s) (rep_std _ _) (t.reidx s) k))
open intervalIntegral
def avg (f:ℝ→ℝ) (x l:(fixed ℝ)):(fixed ℝ):=(Lift.map₂ (fun x l:ℝ=>(∫ t in x..x+l, f t)/l) x l)
set_option maxHeartbeats 450000 in
lemma weigh_avg (f:ℝ→ℝ) (hf:Continuous f) :
   heval P.measure (fun i=> avg f (P.left i) P.ℓ)=std (∫ t in 0..P.d, f t):=by
 obtain ⟨j,N,h,u,v⟩:=P.takeN
 have t:Rep j P.ℓ (fun i=> P.d/(N i:ℝ)):=pd (rep_std _ _) (phnat h)
 have d:=rep_heval (rep_hfin h) (P.mr h v) (fun i=> avg f (P.left i) P.ℓ)
   (fun i k=>(∫ y in ((k.val:ℝ)*(P.d/N i))..((k.val:ℝ)*(P.d/N i))+P.d/N i, f y)/(P.d/N i))
   (fun _ s _ g=> Lift.rep_map₂ (fun x l:ℝ=>(∫ y in x..x+l, f y)/l)
     (pm (phnat (rep_hval (h.reidx s) g)) (t.reidx s)) (t.reidx s))
 refine (d.eq_iff (rep_std _ _)).mpr (Eventually.of_forall ?_)
 intro i
 have hp:=u i
 have hl:=v i
 simp_rw [FMeasure.eval_density, FMeasure.eval_count, mul_div_cancel₀ _ hl.ne']
 let n:=N i
 change 0<(n:ℝ) at hp
 let a (k:ℕ):=(k:ℝ)*(P.d/n)
 have h:=sum_integral_adjacent_intervals (μ:=MeasureTheory.volume) (a:=a) (n:=n)
   (fun _ _=> hf.intervalIntegrable ..)
 rw [← Fin.sum_univ_eq_sum_range] at h
 simpa only [a,Nat.cast_add,Nat.cast_one,Nat.cast_zero,add_mul,one_mul,zero_mul,
   mul_div_cancel₀ _ hp.ne'] using h
set_option maxHeartbeats 450000 in
lemma avg_st (f:ℝ→ℝ) (hf:Continuous f) {x l:(fixed ℝ)} (hl:0< l)
   (hs:Growth.Much 2 l 1) {a:ℝ} (hx:HasSt x a) :
   HasSt (avg f x l) (f a):=by
 apply tiny_of_le_real
 intro c hc
 change |avg f x l - std (f a)|≤ std c
 obtain ⟨δ,hδ,h⟩:=Metric.continuousAt_iff.mp (hf.continuousAt (x:=a)) c hc
 have near (y) (low:x≤ y) (high:y≤ x+l):|y - std a| < std δ:=by
   have t:Much 2 (y-std a) 1:=by
     rw [← sub_add_sub_cancel y x (std a)]
     exact Much.add (Grow.trans_much (K36.rise (sub_nonneg.mpr low) (by linarith only [high])) hs) hx
   have d:0< std δ:=by simpa only [std_zero] using std_lt.mpr hδ
   obtain k|k:=EmbedStd.estimates (K:=Hy ℝ) δ |>.2
   · exact (d.ne' k).elim
   change Grow 2 1 (std δ) at k
   simpa only [abs_of_pos d] using (t.trans_grow k).abs_lt
 unfold avg;revert hl near; refine (ask (ad (ad start x) l) _).use ?_; rintro ⟨⟨_,x⟩,l⟩ hl near
 change 0< l at hl
 change |(∫ t in x..x+l, f t)/l-f a|≤ c
 rw [div_sub' hl.ne',abs_div,abs_of_pos hl,div_le_iff₀ hl]
 have e:l*f a=∫ _t:ℝ in x..x+l, f a:=by simp
 rw [e, ← integral_sub (hf.intervalIntegrable ..) intervalIntegrable_const, ← norm_eq_abs]
 simpa [abs_of_pos hl] using
   (norm_integral_le_of_norm_le_const (a:=x) (b:=x+l) (f:=fun t=> f t - f a) (C:=c)
     (fun y hy=> by
       rw [Set.uIoc_of_le (by linarith)] at hy
       exact (h (near y hy.1.le hy.2)).le))
open HSpan
lemma finite:Growth.Grow 2 (HMeasure.mass P.measure) 1:=by rw [P.mass];exact grow_std _
def span:Span P.I:=(exists_extends P.measure P.finite).choose
lemma extends_span:Extends P.measure P.span:=(exists_extends _ P.finite).choose_spec
set_option maxHeartbeats 450000 in
lemma position (f:ℝ→ℝ) (hf:Continuous f) :
   P.span.eval (f ∘ P.place)=∫ t in 0..P.d, f t:=by
 have e:=P.extends_span.eq (f ∘ P.place) (fun i=> avg f (P.left i) P.ℓ)
   (legal_fun fun J _ h=> Lift.plot_map₂ (fun x l:ℝ=>(∫ y in x..x+l,f y)/l)
     (PV.mul (PV.castN (Transfer.Prog.plot_read _ _ _ (Transfer.Prog.plot_push _ _
       (Transfer.Prog.plot_push _ _ (legal_all _).plot (legal_auto P.n J)) h))) (legal_auto P.ℓ J)) (legal_auto P.ℓ J))
   (fun i=> avg_st f hf P.short.1 P.short.2 (P.shadow i))
 rw [P.weigh_avg f hf] at e
 exact e.unique (HasSt.of_std _)
lemma riemann (f:ℝ→ℝ) (hf:Continuous f) (g:P.I→(fixed ℝ)) (hg:Legal g)
   (h:∀ i, HasSt (g i) (f (P.place i))) :
   HasSt (heval P.measure g) (∫ t in 0..P.d, f t):=by
 rw [← P.position f hf]
 exact P.extends_span.eq _ g hg h
end Mesh
end Assembly
end
end
-- Pas.Pack.Density
section
noncomputable section
namespace Pas
open NSA HX Growth NSA.Pin21
variable {G:Scale} {κC:HX.Sig G} {C:HX G κC} {X:C.Obj} {S:Obj.{0}}
def density [HIdx S] (c:Swatch S):(fixed ℝ) :=
 by
 refine (im (ad (ad (ad (ad start S) c) (idxFin (I:=S))) (idxDec (I:=S))) _).pick ?_;rintro ⟨⟨⟨⟨_,S⟩,c⟩,fS⟩,dS⟩;letI:=fS;letI:=dS
 exact (∑ s, if c s then (1:ℝ) else 0)/Fintype.card S
set_option maxHeartbeats 350000 in
lemma density_hexpect [HIdx S] [Nonempty S] (c:Swatch S) :
   hexpect (HDist.unif S) (fun s=> if c s=std true then (1:(fixed ℝ)) else 0) =
     density c:=by
 let s:S:=Classical.ofNonempty
 let F:Arr (Swatch S) (fixed ℝ):=by
   refine (im (ad (ad start S) s) _).pick ?_
   rintro ⟨⟨_,S⟩,s⟩;exact fun c=> if c s then 1 else 0
 have h (i:S):F (iconst S (c i))=(if c i=std true then 1 else 0):=by
   unfold F
   by_cases k:c i=std true
   · rw [if_pos k]
     revert k;refine (ask (ad (ad (ad (ad start S) s) c) i) _).use ?_;rintro ⟨⟨⟨⟨_,S⟩,s⟩,c⟩,i⟩ k
     exact if_pos k
   rw [if_neg k]
   revert k;refine (ask (ad (ad (ad (ad start S) s) c) i) _).use ?_;rintro ⟨⟨⟨⟨_,S⟩,s⟩,c⟩,i⟩ k
   exact if_neg k
 simp_rw [← h]
 rw [← avgVal_eq]
 unfold F
 refine (ask (ad (ad (ad (ad (ad start S) s) c) (idxFin (I:=S))) (idxDec (I:=S))) _).use ?_;rintro ⟨⟨⟨⟨⟨_,S⟩,s⟩,c⟩,fS⟩,dS⟩;letI:=fS;letI:=dS
 change avgFn S Bool c (fun d=> if d s then 1 else 0)=(∑ i,if c i then (1:ℝ) else 0)/Fintype.card S
 have e:Fintype.ofFinite S=fS:=Subsingleton.elim ..
 simp only [avgFn,dif_pos (inferInstance:Finite S),e,Nat.card_eq_fintype_card]
 congr!
set_option maxHeartbeats 350000 in
lemma density_rexpect_mul [Testable S] [HIdx S] [Nonempty S] (c:Swatch S) (x:G.R) :
   rexpect (HDist.unif S) (fun s=> if c s=std true then x else 0) =
     x*G.res (density c):=by
 let y (s:S):=if c s=std true then (1:(fixed ℝ)) else 0
 let z (s:S):=if c s=std true then (1:G.R) else 0
 have e:rexpect (HDist.unif S) z=G.res (density c):=by
   have p:z=(fun s=> G.res (y s)):=by funext s; unfold z y; split <;> simp
   rw [p, rexpect, reval_res (G:=G) (HDist.measure (HDist.unif S)) (g:=y)
     (legal_fun fun I _ h=> plot_ite
       (((legal_internal_eq.map (legal_auto (fixed Bool) I)).app ((legal_ieval_const c).map h)).app
       (legal_auto (std true) I)) (legal_auto (1:Hy ℝ) I) (legal_auto (0:Hy ℝ) I)) (by intro s;unfold y;split;exact G.mod_one;exact G.mod_zero)]
   exact congrArg _ (density_hexpect c)
 rw [← e, rexpect, rexpect, ← reval_mul (HDist.measure (HDist.unif S)) (f:=z) x (legal_fun fun I _ h=> plot_ite
       (((legal_internal_eq.map (legal_auto (fixed Bool) I)).app ((legal_ieval_const c).map h)).app
       (legal_auto (std true) I)) (legal_auto (1:G.R) I) (legal_auto (0:G.R) I))]
 apply congrArg; funext s; unfold z; split <;> simp
lemma end_rank_zero:Hom.rank (0:X.End)=0:=by
 have h:Hom.range (0:X.End)=⊥:=by
   apply Obj.Sub.ext;intro x;rw [Hom.mem_range];simp [eq_comm]
 rw [Hom.rank,h,Obj.Sub.dim_bot]
lemma end_rank_one:Hom.rank (1:X.End)=X.dim :=
 (1:X.Aut).injective.rank
namespace Board.Covers
variable [HIdx S] {b:Board S X} {ok} (h:b.Covers ok)
include h
lemma image_mask_le {P:zMat S} (hp:ok P)
   {c d:Swatch S} (hf:Fits P c d) :
   (b.seat P).image (b.mask c).range≤(b.mask d).range:=by
 rw [Hom.image_le_iff]
 intro x hx
 obtain ⟨y,rfl⟩:=Hom.mem_range.mp hx
 rw [← Hom.mul_apply, h.slide_mask hp hf, Hom.mul_apply]
 exact Hom.apply_mem_range ..
lemma range_mask_le {c d:Swatch S} (hle:∀ i, c i=std true→ d i=std true) :
   (b.mask c).range≤(b.mask d).range:=by
 rw [← h.mask_mul_of_le hle, Obj.Sub.le_iff]
 intro x hx
 obtain ⟨y,rfl⟩:=Hom.mem_range.mp hx
 rw [Hom.mul_apply]
 exact Hom.apply_mem_range ..
lemma rank_mask [Testable S] [Nonempty S] (hl:G.Mod (hlog (hcard S))) (c:Swatch S) :
   (b.mask c).rank=X.dim*G.res (density c):=by
 have t:=h.pack_sub hl (U:=fun c=>(b.mask c).range)
   (legal_fun fun J _ u=>((Hom.legal_range.map (legal_auto X J)).app (legal_auto X J)).app
    (((((Board.legal_mask.map (legal_auto X J)).app (legal_auto S J)).app
       (legal_auto (inferInstance:HIdx S) J)).app (legal_auto b J)).app u))
   (fun _ _ _ hp=> h.image_mask_le (h.cheap (by rw [hp];exact Grow.zero _))) c
 rw [Hom.rank,t, ← density_rexpect_mul]
 apply congrArg; funext s
 rw [← Hom.rank]
 obtain e|e:c s=std true∨c s=std false:=by refine (ask (ad (ad (ad start S) c) s) _).use ?_;rintro ⟨⟨⟨_,S⟩,c⟩,s⟩;exact (show ∀ x:Bool,x=true∨x=false from fun x=> by cases x <;> simp) (c s)
 · rw [ite_eq_left e,e,h.mask_true,end_rank_one]
 · rw [e,ite_eq_right (by simp),h.mask_false,end_rank_zero]
end Board.Covers
def lastRows (m k:(fixed ℕ)):Swatch (HFin m) :=
 by
 refine (im (ad (ad start m) k) _).pick ?_;rintro ⟨⟨_,m⟩,k⟩
 exact fun i=> decide (m-k≤ i.val)
private lemma rowsFin {m k:ℕ} (h:k≤ m):
   (∑ i:Fin m,if decide (m-k≤ i.val) then (1:ℝ) else 0)/Fintype.card (Fin m)=(k:ℝ)/m:=by
 obtain ⟨a,rfl⟩:=Nat.exists_eq_add_of_le' h
 simp only [Nat.add_sub_cancel, decide_eq_true_eq,Fintype.card_fin]
 rw [Fin.sum_univ_add]
 simp [show ∀ i:Fin a, ¬ a≤ i.val from fun i=> i.isLt.not_ge]
set_option maxHeartbeats 350000 in
lemma density_lastRows {m k:(fixed ℕ)} (h:k≤ m) :
   density (lastRows m k)=(k:(fixed ℝ))/m:=by
 revert h;refine (ask (ad (ad start m) k) _).use ?_;rintro ⟨⟨_,m⟩,k⟩ h
 change (∑ i:Fin m,if decide (m-k≤ i.val) then (1:ℝ) else 0)/Fintype.card (Fin m)=(k:ℝ)/m
 exact rowsFin h
set_option maxHeartbeats 350000 in
lemma density_toggle [HIdx S] [Nonempty S] (c:Swatch S) :
   density (toggle c)=1 - density c:=by
 have h:Nonempty S:=inferInstance
 revert h;refine (ask (ad (ad (ad (ad start S) c) (idxFin (I:=S))) (idxDec (I:=S))) _).use ?_;rintro ⟨⟨⟨⟨_,S⟩,c⟩,fS⟩,dS⟩ h;letI:=fS;letI:=dS
 letI:=h
 change (∑ s,if !(c s) then (1:ℝ) else 0)/Fintype.card S=1-(∑ s,if c s then (1:ℝ) else 0)/Fintype.card S
 rw [eq_sub_iff_add_eq, ← add_div, ← Finset.sum_add_distrib,
   div_eq_one_iff_eq (by positivity)]
 calc
   _=∑ _s:S, (1:ℝ):=Finset.sum_congr rfl fun s _=> by
     by_cases e:c s=true <;> simp [e]
   _=_:=by simp
end Pas
end
end
-- Pas.Pack.Parcel
section
noncomputable section
namespace Pas
open NSA Growth NSA.Pin21
variable {G g:Scale} {κC:HX.Sig G} {C:HX G κC} {V:C.View g}
variable {S I:Obj.{0}} [HIdx S]
structure Stacks (z:g.R) {X:C.Obj} (b:Board S X):Prop where
 log:PackLog z S
 covers:b.Covers (fun P=> Growth.Grow 2 (zHt P) 1)
structure Wrapped (z:g.R) (b:Board S V.carrier) (p:V.Pt)
:Prop extends Stacks z b where
 bound:∃ r, Growth.Grow z r 1∧p.box r
 quiet ⦃P⦄:zHt P=0→ Growth.Much z (p.leak (b.seat P) p) 1
structure Packed (z:g.R) (b:Board S V.carrier) (X:(NSA.Arr S I)→ V.Pt)
:Prop extends Stacks z b where
 reg:Legal X
 bound (d):∃ r, Growth.Grow z r 1∧(X d).box r
 follows ⦃d e P⦄:zHt P=0→ Fits P d e→ Growth.Much z ((X d).leak (b.seat P) (X e)) 1
variable {z:g.R} {b:Board S V.carrier}
lemma Wrapped.repeat {p} (hp:Wrapped z b p) :
   Packed z b (fun (_:NSA.Arr S I)=> p) :=
 ⟨hp.toStacks, legal_fun fun J _ _=> legal_auto p J, fun _=> hp.bound, fun _ _ _ h _=> hp.quiet h⟩
namespace Packed
variable {X Y:(NSA.Arr S I)→ V.Pt} (hx:Packed z b X)
lemma const (h:Stacks z b) {a:g.R} (ha:Growth.Grow z a 1) :
   Packed z b (fun (_:NSA.Arr S I)=> V.const a):=by
 apply Wrapped.repeat
 refine ⟨h, ⟨|a|, Grow.trans (Grow.of_abs_le (abs_abs _).le) ha, ?_⟩, ?_⟩
 · have mono {r s:g.R} (e:r≤ s):V.const r≤ V.const s:=by
     rw [← Arena.Pt.zero_shift,← Arena.Pt.zero_shift]
     exact Arena.Pt.shift_mono le_rfl e
   exact ⟨mono (neg_abs_le a),mono (le_abs_self a)⟩
 · intros; rw [Arena.Pt.leak_const]; exact fun u=> one_ne_zero u.eq_zero
include hx
lemma act {f:(NSA.Arr S I)→ V.carrier.Aut} (lf:Legal f)
   (hf:∀ ⦃d e P⦄, zHt P=0→ Fits P d e→
     SemiconjBy (b.seat P) (f d).hom (f e).hom) :
   Packed z b (fun d=> V.act (f d) (X d)):=by
 have lx:=hx.reg
 refine ⟨hx.toStacks,legal_fun fun J _ a=>?_,?_,?_⟩
 · have v:=legal_auto V J
   exact (((Arena.Obj.Iso.legal_toFun.map v).app v).app ((Arena.Obj.legal_act.map v).app (lf.map a))).app (lx.map a)
 · simpa only [Arena.Obj.Iso.box] using hx.bound
 · intro d e P h k
   have l:(b.seat P).comp (f d).hom=(f e).hom.comp (b.seat P):=hf h k
   rw [Arena.Obj.act_eq, Arena.Obj.act_eq, Arena.Obj.leak_move, l,
     Arena.Obj.leak_move_right]
   rw [show (f e).symm.hom.comp ((f e).hom.comp (b.seat P))=b.seat P by apply HX.Hom.ext;intro t;simp]
   exact hx.follows h k
lemma add (hy:Packed z b Y):Packed z b (fun d=> X d+Y d):=by
 have lx:=hx.reg; have ly:=hy.reg
 refine ⟨hx.toStacks,legal_fun fun J _ l=>((((C.views g).legal_add.map (legal_auto V J)).app (lx.map l)).app (ly.map l)),?_,?_⟩
 · intro d
   obtain ⟨r,m,l⟩:=hx.bound d
   obtain ⟨s,n,u⟩:=hy.bound d
   exact ⟨_, Grow.add m n, l.add u⟩
 · intro d e P h k
   refine Grow.trans_much (Grow.of_abs_le ?_) (Much.add (hx.follows h k) (hy.follows h k))
   rw [abs_of_nonneg (Arena.Pt.leak_nonneg ..)]
   exact le_abs_self _ |>.trans' ((X d).leak_add_add (b.seat P) (X e) (Y d) (Y e))
lemma shift {a:g.R} (ha:Growth.Grow z a 1) :
   Packed z b (fun d=>(X d).shift a) :=
 hx.add (const hx.toStacks ha)
lemma inf (hy:Packed z b Y):Packed z b (fun d=> X d⊓Y d):=by
 have lx:=hx.reg; have ly:=hy.reg
 refine ⟨hx.toStacks,legal_fun fun J _ l=>((((C.views g).legal_inf.map (legal_auto V J)).app (lx.map l)).app (ly.map l)),?_,?_⟩
 · intro d
   obtain ⟨r,m,l⟩:=hx.bound d
   obtain ⟨s,n,u⟩:=hy.bound d
   refine ⟨max r s,?_,?_⟩
   · rcases le_total r s with e|e
     · rwa [max_eq_right e]
     rwa [max_eq_left e]
   have a:=l.mono (le_max_left r s)
   have b:=u.mono (le_max_right r s)
   exact ⟨le_inf a.1 b.1,inf_le_of_left_le a.2⟩
 · intro d e P h k
   refine Grow.trans_much (Grow.of_abs_le ?_) (Much.add (hx.follows h k) (hy.follows h k))
   rw [abs_of_nonneg (Arena.Pt.leak_nonneg ..)]
   exact le_abs_self _ |>.trans' ((le_add_of_nonneg_right (Arena.Pt.leak_nonneg ..)).trans ((X d).leak_sort (b.seat P) (X e) (Y d) (Y e)))
lemma sup (hy:Packed z b Y):Packed z b (fun d=> X d⊔Y d):=by
 have lx:=hx.reg; have ly:=hy.reg
 refine ⟨hx.toStacks,legal_fun fun J _ l=>((((C.views g).legal_sup.map (legal_auto V J)).app (lx.map l)).app (ly.map l)),?_,?_⟩
 · intro d
   obtain ⟨r,m,l⟩:=hx.bound d
   obtain ⟨s,n,u⟩:=hy.bound d
   refine ⟨max r s,?_,?_⟩
   · rcases le_total r s with e|e
     · rwa [max_eq_right e]
     rwa [max_eq_left e]
   have a:=l.mono (le_max_left r s)
   have b:=u.mono (le_max_right r s)
   exact ⟨le_sup_of_le_left a.1,sup_le a.2 b.2⟩
 · intro d e P h k
   refine Grow.trans_much (Grow.of_abs_le ?_) (Much.add (hx.follows h k) (hy.follows h k))
   rw [abs_of_nonneg (Arena.Pt.leak_nonneg ..)]
   exact le_abs_self _ |>.trans' ((le_add_of_nonneg_left (Arena.Pt.leak_nonneg ..)).trans ((X d).leak_sort (b.seat P) (X e) (Y d) (Y e)))
end Packed
variable {A:Obj.{0}} [HIdx A] [Nonempty S]
omit [HIdx S] [HIdx A] in
lemma hp_nonempty (x:HP S A):Nonempty A :=
 ⟨hpGet x (Classical.ofNonempty)⟩
omit [HIdx A] in
lemma PackLog.focus (x:HP S A) (h:PackLog z S):PackLog z A:=by
 have l:0≤ hlog (hcard A)∧hlog (hcard A)≤ hlog (hcard S):=by
   have hs:HFinite S:=inferInstance
   have hn:Nonempty S:=inferInstance
   revert hs hn;refine (ask (ad (ad (ad start S) A) x) _).use ?_;rintro ⟨⟨⟨_,S⟩,A⟩,x⟩ hs hn
   have:Nonempty A:=hn.map x.get
   have:=Finite.of_surjective x.get x.surject
   have ha:(1:ℝ)≤ Nat.card A:=by exact_mod_cast (Nat.card_pos (α:=A))
   exact ⟨Real.log_nonneg ha, Real.log_le_log (by positivity)
     (by exact_mod_cast Nat.card_le_card_of_surjective x.get x.surject)⟩
 exact Grow.trans (K36.rise l.1 l.2) h
lemma Wrapped.focus (x:HP S A) {p} (hp:Wrapped z b p) :
   Wrapped z (b.focus x) p:=by
 refine ⟨⟨hp.log.focus x, (hp.covers.focus x).slim⟩, hp.bound, ?_⟩
 intro P h
 exact hp.quiet (le_antisymm ((zHt_inf x P).trans_eq h) (zHt_nonneg _))
end Pas
end
end
-- Torque.Prism.Steer
section
noncomputable section
namespace Prism
open Pas Sticky
def bin:Bool→ Bin
 | false=>.main
 | true=>.store
def steer (D:Dir) (σ:ℝ):Route where
 first:=decide (D.d=1)
 rev b:=decide (D.m (bin b)*σ≠1)
lemma high (D:Dir) (σ b) :
   D.b (bin b)=if b=(steer D σ).first then -1 else 1:=by
 rcases D.sign with h|h <;> cases b <;> norm_num [bin, steer, h, Dir.b]
lemma slopeSign (D:Dir) {σ} (h:IsSign σ) (b) :
   D.m (bin b)*σ=if (steer D σ).rev b then -1 else 1:=by
 rcases D.slope (bin b) with e|e <;> rcases h with rfl|rfl <;> norm_num [steer, e]
lemma spun {m r} (t:Teeth m r) (D:Dir) {σ} (h:IsSign σ) (b i) :
   jitter r (orient ((steer D σ).rev b) (i:Fin m))=D.m (bin b)*σ*jitter r i:=by
 rw [slopeSign D h]
 cases (steer D σ).rev b
 · simp [orient]
 · simpa [orient] using t.jitter_rev i
lemma spoke_steer {m r} (t:Teeth m r) (D:Dir) {σ} (h:IsSign σ) (b i) :
   2*spoke (m:=m) r 1 ((steer D σ).pos (b,i)) =
     -D.b (bin b) - D.m (bin b)*(σ*jitter r i):=by
 rw [← mul_assoc, ← spun t D h, high D σ]
 split
 next e=>
   rw [show (steer D σ).pos (b,i)=fstRow (orient ((steer D σ).rev b) i) from ?_,
     t.spoke_fst, neg_neg]
   exact Fin.ext (by rw [Route.pos_apply, ite_eq_left e, val_fstRow, zero_add])
 next e=>
   rw [show (steer D σ).pos (b,i)=sndRow (orient ((steer D σ).rev b) i) from ?_,
     t.spoke_snd]
   exact Fin.ext (by rw [Route.pos_apply, ite_eq_right e, val_sndRow])
lemma range_order {A:Card} {D} (h:A.Sorted D 0) {i j}
   (p:D.b i=-1) (q:D.b j=1) {u v} (hu:|u|≤1) (hv:|v|≤1) :
   A.b i+A.m i*u≤ A.b j+A.m j*v:=by
 have a:A.m i*u≤|A.m i|:=by
   apply (le_abs_self _).trans; rw [abs_mul]
   exact mul_le_of_le_one_right (abs_nonneg _) hu
 have b:-(A.m j*v)≤|A.m j|:=by
   apply (neg_le_abs _).trans; rw [abs_mul]
   exact mul_le_of_le_one_right (abs_nonneg _) hv
 have g:=h.gap
 rcases D.sign with e|e <;> cases i <;> cases j <;>
   simp [Dir.b, e] at p q g <;> linarith
namespace Rail
variable {S:Type*} {m:ℕ} (R:Rail S m) {r:ℕ} {σ:S→ℝ}
def wind (r:ℕ) (σ:S→ℝ) (s:S):=σ s*jitter r (R.page.get s)
def stripe (r:ℕ) (σ:S→ℝ) (A:Card) (s:S) :=
 A.b (bin (R.bit.get s))+A.m (bin (R.bit.get s))*R.wind r σ s
lemma wind_abs (p:∀ s, IsSign (σ s)) (h:Teeth m r) (s):|R.wind r σ s|≤1:=by
 rw [wind, abs_mul, (p s).abs, one_mul]
 exact h.jitter_abs _
lemma spoke_wind (p:∀ s, IsSign (σ s)) (h:Teeth m r) (D s) :
   2*spoke r 1 (R.pos (fun u=> steer D (σ u)) s) =
     -D.b (bin (R.bit.get s)) - D.m (bin (R.bit.get s))*R.wind r σ s :=
 spoke_steer h D (p s) ..
lemma stripe_rank (p:∀ s, IsSign (σ s)) (h:Teeth m r) (A:Card) (D w s) :
   R.stripe r σ (A.rank D w) s=R.stripe r σ A s +
     2*w*spoke r 1 (R.pos (fun u=> steer D (σ u)) s):=by
 dsimp [stripe, Card.rank]
 linear_combination -w*R.spoke_wind p h D s
lemma stripe_ordered (p:∀ s, IsSign (σ s)) (h:Teeth m r) {A:Card} {D}
   (d:A.Sorted D 0) :
   R.Ordered (fun s=> steer D (σ s)) (R.stripe r σ A):=by
 intro s t _ l
 unfold stripe
 by_cases e:R.bit.get s=R.bit.get t
 · have v:=mul_le_mul_of_nonneg_left (spoke_mono r zero_le_one l) (by norm_num:(0:ℝ)≤2)
   rw [R.spoke_wind p h D, R.spoke_wind p h D, e] at v
   rw [e]
   have b:=d.slope (bin (R.bit.get t))
   rcases D.slope (bin (R.bit.get t)) with z|z <;> rw [z] at b v <;> nlinarith
 have f:R.bit.get t≠(steer D (σ t)).first:=by
   intro ht
   have pt:=(R.pos_chunk (r:=fun u=> steer D (σ u)) t).mpr ht
   have hs:=(R.pos_chunk (r:=fun u=> steer D (σ u)) s).mp (lt_of_le_of_lt l pt)
   exact e (hs.trans ht.symm)
 have g:R.bit.get s=(steer D (σ t)).first:=by
   revert e f
   cases R.bit.get s <;> cases R.bit.get t <;> cases (steer D (σ t)).first <;> decide
 exact range_order d (by rw [high D (σ t), ite_eq_left g]) (by rw [high D (σ t), ite_eq_right f])
   (R.wind_abs p h s) (R.wind_abs p h t)
end Rail
end Prism
end
end
-- Torque.Probe.LiftOrder
section
noncomputable section
namespace Prism
open Pas Matrix
variable {S L:Type*} [Fintype S] [Fintype L] [DecidableEq S] [DecidableEq L]
variable {A:Type*} [CommRing A]
lemma sandwich (X Y:Matrix S S A) (d:S × L→ A) (i j:S × L) :
   (strand L X*diagonal d*strand L Y) i j =
     if i.2=j.2 then
       (X*diagonal (fun s=> d (s,i.2))*Y) i.1 j.1 else 0:=by
 rw [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.mul_apply]
 simp only [mul_diagonal, strand_apply]
 by_cases h:i.2=j.2 <;> simp [h]
def stencil (c:S→ Bool):Matrix S S ℤ :=
 diagonal (fun i=> if c i then 1 else 0)
omit [Fintype S] in
lemma stencil_cast (c:S→ Bool) :
   icast A (stencil c)=diagonal (fun i=> if c i then 1 else 0):=by
 ext i j; simp [icast_apply, stencil, diagonal_apply]
omit [Fintype L] [Fintype S] [DecidableEq S] [DecidableEq L] in
private lemma cast_strand (Z:Matrix S S ℤ) :
   icast A (strand L Z)=strand L (icast A Z) :=
 (strand_map L Z (fun x=>(x:A)) (by simp)).symm
lemma Rail.strand_ideal {m:ℕ} (R:Rail S m) {k} (hk:R.Fits k)
   {power} (ha:R.Affine power) {h:ℕ} (left right:S→ Bool)
   (apart:∀ i j, left i→ right j→ h≤(R.index i).val - (R.index j).val)
   (I:Ideal A) (u:L→ Aˣ) (hu:∀ l, (u l - 1:A)∈ I)
   (i j:S × L) :
   (icast A (strand L (stencil left*R.decode k)) *
     diagonal (fun v:S × L=>((u v.2^power v.1:Aˣ):A)) *
     icast A (strand L (R.encode*stencil right))) i j∈ I^h:=by
 rw [cast_strand, cast_strand, sandwich]
 split
 · rw [icast_mul, stencil_cast, Matrix.mul_assoc, Matrix.mul_assoc, diagonal_mul,
     icast_mul, stencil_cast]
   simp only [← Matrix.mul_assoc, mul_diagonal]
   split
   · rename_i a
     split
     · rename_i b
       rw [one_mul, mul_one]
       exact Ideal.pow_le_pow_right (apart _ _ a b)
         (R.conjugate_ideal hk ha I _ (hu i.2) _ _)
     · simp
   · simp
 · exact Ideal.zero_mem _
end Prism
end
end
-- Torque.Sticky.Machine
section
noncomputable section
namespace Sticky
open Velo Filter
open scoped Topology
variable {P:Type*} [Lattice P] [Zero P] [Kit P]
structure Screen (P:Type*) [Lattice P] [Zero P] [Kit P] where
 reads:ℝ→ Label→ P→ Prop
 strand {a} (ha:0≤ a) (A:Card) (k:ℝ):∃ x, reads a (A.stripe k) x
 mono' {a b f g x y}:reads a f x→ reads b g y→
   (∀ i v z, |z|≤1→ f i v z+|b-a|≤ g i v z)→ x≤ y
 inf {a f g x y}:reads a f x→ reads a g y→ reads a (f⊓g) (x⊓y)
 sup {a f g x y}:reads a f x→ reads a g y→ reads a (f⊔g) (x⊔y)
 mid {a f g x y}:reads a f x→ reads a g y→ reads a (halfSum f g) (seg x y (1/2))
 trace {a b f g f' g' x y x' y'}:reads a f x→ reads a g y→
   reads b f' x'→ reads b g' y'→
   f-g=f'-g'→ tr x - tr y=tr x' - tr y'
 control {ε:ℝ}:0<ε→∃ δ>(0:ℝ), ∀ {a f g x y},
   reads a f x→ reads a g y→
   (∀ i v z, |z|≤1→|f i v z - g i v z|≤δ*(1+v^2))→
   D x y<ε
lemma Screen.mono (S:Screen P) {a f g x y} (h:S.reads a f x) (k:S.reads a g y)
   (l:∀ i v z, |z|≤1→ f i v z≤ g i v z):x≤ y :=
 S.mono' h k fun i v z hz=> by simpa using l i v z hz
lemma Screen.unique (S:Screen P) {a f x y} (h:S.reads a f x) (k:S.reads a f y):x=y :=
 (S.mono h k fun _ _ _ _=> le_rfl).antisymm (S.mono k h fun _ _ _ _=> le_rfl)
structure Tick (q:Round) (S:Screen P) (t h:ℝ) where
 kick:ℝ→ P→ P
 hit {s} (hs:IsSign s) {A:Card} {k x} :
   S.reads (q.ramp t) (A.stripe k) x→
   ∀ D, (A.pulse s t h).Sorted D h→
   S.reads (q.ramp (t+h)) ((A.kick s t h D).stripe k) (kick s x)
 step:P→ P
 average (x):step x=seg (kick 1 x) (kick (-1) x) (1/2)
 mono:Monotone step
 trace (x y):tr (step x) - tr (step y)=tr x - tr y
structure Machine (q:Round) (S:Screen P) (reach:ℝ→ P→ Prop):Prop where
 start:∃ x, reach 0 x∧S.reads (q.ramp 0) (q.path 0) x
 idle {t u}:0≤ t→ t≤ u→ u≤ q.c→∀ x, reach t x→ reach u x
 run {t h}:0≤ t→0< h→ t+h≤ q.c→
   ∃ T:Tick q S t h, ∀ x, reach t x→ reach (t+h) (T.step x)
variable {q:Round} {S:Screen P} {t h:ℝ}
private lemma tr_antisymm {x y:P} (l:x≤ y) (p:tr x=tr y):x=y :=
 l.eq_or_lt.resolve_right (fun u=>(tr_strict u).ne p)
lemma Tick.split (T:Tick q S t h) {a b f g f' g' x y}
   (hx:S.reads a f x) (hy:S.reads a g y)
   (tx:S.reads b f' (T.step x)) (ty:S.reads b g' (T.step y))
   (d:g-f=g'-f') :
   S.reads b (f'⊓g') (T.step (x⊓y))∧
   S.reads b (f'⊔g') (T.step (x⊔y)):=by
 constructor
 · have e:T.step (x⊓y)=T.step x⊓T.step y:=by
     refine tr_antisymm (le_inf (T.mono inf_le_left) (T.mono inf_le_right)) ?_
     rw [← sub_left_inj (a:=tr (T.step x)), T.trace]
     apply S.trace (S.inf hx hy) hx (S.inf tx ty) tx
     rw [inf_sub, inf_sub, sub_self, sub_self, d]
   rw [e]
   exact S.inf tx ty
 · have e:T.step x⊔T.step y=T.step (x⊔y):=by
     refine tr_antisymm (sup_le (T.mono le_sup_left) (T.mono le_sup_right)) ?_
     symm
     rw [← sub_left_inj (a:=tr (T.step x)), T.trace]
     apply S.trace (S.sup hx hy) hx (S.sup tx ty) tx
     rw [sup_sub, sup_sub, sub_self, sub_self, d]
   rw [← e]
   exact S.sup tx ty
lemma Round.strand_step (q:Round) (S:Screen P) {t} (ht:0≤ t) (lt:t≤ q.c) (v) :
   ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ (T:Tick q S t h) k r x,
     S.reads (q.ramp t) (q.line k r t v) x→
     S.reads (q.ramp (t+h)) (q.line k r (t+h) v) (T.step x):=by
 filter_upwards [q.tick ht v, q.strand_sorted (Or.inl rfl) ht lt v,
   q.strand_sorted (Or.inr rfl) ht lt v] with h b p n T k r x hx
 rw [← b, T.average]
 exact S.mid (T.hit (Or.inl rfl) hx _ (p k r)) (T.hit (Or.inr rfl) hx _ (n k r))
namespace Round
variable (q)
def lo (t v r:ℝ):=q.line q.lip (-r) t v⊓q.line (-q.lip) (-r) t v
def hi (t v r:ℝ):=q.line q.lip r t v⊔q.line (-q.lip) r t v
lemma lo_eq (t v r i w z) :
   q.lo t v r i w z=q.path t i v z - r - q.lip*|w-v|:=by
 change q.line q.lip (-r) t v i w z⊓q.line (-q.lip) (-r) t v i w z=_
 rw [line_eq, line_eq, neg_mul, ← add_inf]
 have e (a:ℝ):a⊓-a=-|a|:=by
   change _=-(a⊔-a)
   rw [neg_sup, neg_neg, inf_comm]
 rw [e, abs_mul, abs_of_pos q.lip_pos]
 rfl
lemma hi_eq (t v r i w z) :
   q.hi t v r i w z=q.path t i v z+r+q.lip*|w-v|:=by
 change q.line q.lip r t v i w z⊔q.line (-q.lip) r t v i w z=_
 rw [line_eq, line_eq, neg_mul, ← add_sup]
 change _+|q.lip*(w - v)|=_
 rw [abs_mul, abs_of_pos q.lip_pos]
lemma enclose (t v) {r} (hr:0≤ r) (i w z) (hz:|z|≤1) :
   q.lo t v r i w z≤ q.path t i w z∧q.path t i w z≤ q.hi t v r i w z:=by
 rw [lo_eq, hi_eq]
 constructor <;> linarith [abs_le.mp (q.lip_bound t i w v hz)]
lemma strand_points (S:Screen P) {t} (ht:0≤ t) (v r) :
   ∃ x y, S.reads (q.ramp t) (q.line q.lip r t v) x∧
     S.reads (q.ramp t) (q.line (-q.lip) r t v) y:=by
 obtain ⟨x,hx⟩:=S.strand (q.ramp_nn ht) (q.strand q.lip r t v) q.lip
 obtain ⟨y,hy⟩:=S.strand (q.ramp_nn ht) (q.strand (-q.lip) r t v) (-q.lip)
 exact ⟨x,y,hx,hy⟩
lemma endpoints (S:Screen P) {t} (ht:0≤ t) (v r) :
   ∃ x y, S.reads (q.ramp t) (q.lo t v r) x∧S.reads (q.ramp t) (q.hi t v r) y:=by
 obtain ⟨_,_,a,b⟩:=q.strand_points S ht v (-r)
 obtain ⟨_,_,c,d⟩:=q.strand_points S ht v r
 exact ⟨_,_,S.inf a b, S.sup c d⟩
def Band (S:Screen P) (t v r:ℝ) (x:P):Prop :=
 ∃ l u, S.reads (q.ramp t) (q.lo t v r) l∧S.reads (q.ramp t) (q.hi t v r) u∧l≤ x∧x≤ u
lemma band_of_reads {t x} (ht:0≤ t) (hx:S.reads (q.ramp t) (q.path t) x)
   {r} (hr:0≤ r) (v):q.Band S t v r x:=by
 obtain ⟨l,u,hl,hu⟩:=q.endpoints S ht v r
 exact ⟨l,u,hl,hu, S.mono hl hx fun i w z hz=>(q.enclose t v hr i w z hz).1,
   S.mono hx hu fun i w z hz=>(q.enclose t v hr i w z hz).2⟩
lemma band_step (S:Screen P) {t} (ht:0≤ t) (lt:t≤ q.c) (v) :
   ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ (T:Tick q S t h) r x, q.Band S t v r x→
     q.Band S (t+h) v r (T.step x):=by
 filter_upwards [q.strand_step S ht lt v] with h e T r x ⟨l,u,hl,hu,le,ge⟩
 have d k k' r':q.line k r' t v - q.line k' r' t v =
     q.line k r' (t+h) v - q.line k' r' (t+h) v:=by
   funext i w z
   simp only [Pi.sub_apply, line_eq]
   ring
 refine ⟨_,_,?_,?_, T.mono le, T.mono ge⟩
 · obtain ⟨_,_,a,b⟩:=q.strand_points S ht v (-r)
   rw [S.unique hl (S.inf a b)]
   exact (T.split a b (e T _ _ _ a) (e T _ _ _ b) (d ..)).1
 · obtain ⟨_,_,a,b⟩:=q.strand_points S ht v r
   rw [S.unique hu (S.sup a b)]
   exact (T.split a b (e T _ _ _ a) (e T _ _ _ b) (d ..)).2
lemma band_slack {t v r t' r' x} (h:q.Band S t v r x)
   (ht':0≤ t') (hr:r+4*|t-t'|≤ r'):q.Band S t' v r' x:=by
 obtain ⟨l,u,hl,hu,le,ge⟩:=h
 obtain ⟨l',u',a,b⟩:=q.endpoints S ht' v r'
 refine ⟨_,_,a,b,(S.mono' a hl ?_).trans le, ge.trans (S.mono' hu b ?_)⟩
 · intro i w z hz
   rw [lo_eq, lo_eq]
   linarith [abs_le.mp (q.tick_bound t t' i v hz), q.ramp_sub t t']
 · intro i w z hz
   rw [hi_eq, hi_eq, abs_sub_comm (q.ramp t')]
   linarith [abs_le.mp (q.tick_bound t t' i v hz), q.ramp_sub t t']
end Round
end Sticky
end
end
-- Torque.Velocity.Labels
section
noncomputable section
namespace Velo
abbrev Phase:=ℝ × ℝ
abbrev Label:=Phase→ℝ
inductive PL:Label→ Prop
 | aff (a b c:ℝ):PL (fun z=> a*z.1+b*z.2+c)
 | sup {f g}:PL f→ PL g→ PL (fun z=> max (f z) (g z))
 | inf {f g}:PL f→ PL g→ PL (fun z=> min (f z) (g z))
variable {f g:Label}
theorem PL.const (c:ℝ):PL (fun _=> c):=by simpa using PL.aff 0 0 c
theorem PL.first:PL (fun z=> z.1):=by simpa using PL.aff 1 0 0
theorem PL.second:PL (fun z=> z.2):=by simpa using PL.aff 0 1 0
theorem PL.add (h:PL f) (k:PL g):PL (fun z=> f z+g z):=by
 induction h with
 | sup _ _ i j=> simpa only [max_add_add_right] using i.sup j
 | inf _ _ i j=> simpa only [min_add_add_right] using i.inf j
 | aff a b c=>
   induction k with
   | sup _ _ i j=> simpa only [max_add_add_left] using i.sup j
   | inf _ _ i j=> simpa only [min_add_add_left] using i.inf j
   | aff a' b' c'=>
     convert PL.aff (a+a') (b+b') (c+c') using 1
     funext z
     ring
theorem PL.neg (h:PL f):PL (fun z=>-f z):=by
 induction h with
 | sup _ _ i j=> simpa only [min_neg_neg] using i.inf j
 | inf _ _ i j=> simpa only [max_neg_neg] using i.sup j
 | aff a b c=>
   convert PL.aff (-a) (-b) (-c) using 1
   funext z
   ring
theorem PL.sub (h:PL f) (k:PL g):PL (fun z=> f z - g z):=by
 simpa only [sub_eq_add_neg] using h.add k.neg
theorem PL.scale (h:PL f) (t:ℝ):PL (fun z=> t*f z):=by
 have k s (hs:0≤ s):PL (fun z=> s*f z):=by
   induction h with
   | sup _ _ i j=> simpa only [mul_max_of_nonneg _ _ hs] using i.sup j
   | inf _ _ i j=> simpa only [mul_min_of_nonneg _ _ hs] using i.inf j
   | aff a b c=>
     convert PL.aff (s*a) (s*b) (s*c) using 1
     funext z
     ring
 rcases le_total 0 t with ht|ht
 · exact k t ht
 · simpa only [neg_mul,neg_neg] using (k (-t) (neg_nonneg.mpr ht)).neg
theorem PL.absolute (h:PL f):PL (fun z=>|f z|):=h.sup h.neg
structure Plane (P:Type*) [Lattice P] [Zero P] [Kit P] where
 base:Phase→ P
 flat:Flat base
namespace Plane
variable {P:Type*} [Lattice P] [Zero P] [Kit P] (A:Plane P) {x y:P}
def frm:Frame P:=⟨_,A.base,A.flat⟩
def atom (x:P):Phase :=
 (pair (A.base (1,0)) x/tr x, pair (A.base (0,1)) x/tr x)
structure Reads (f:Label) (x:P):Prop where
 core:A.frm.Core x
 sample:A.frm.Dense (fun u=> pair x u=tr u*f (A.atom u))
variable {A}
lemma tr_pos (h:0< x):0< tr x:=by simpa [tr_zero] using tr_strict h
lemma Reads.mono (r:A.Reads f x) (s:A.Reads g y) (h:f≤ g):x≤ y:=by
 refine r.core.le_of_dense s.core ((r.sample.and s.sample).imp ?_)
 rintro z _ p ⟨a,b⟩
 rw [a,b]
 exact mul_le_mul_of_nonneg_left (h _) (tr_pos p).le
lemma Reads.unique (r:A.Reads f x) (s:A.Reads f y):x=y :=
 le_antisymm (r.mono s le_rfl) (s.mono r le_rfl)
lemma Reads.sup (r:A.Reads f x) (s:A.Reads g y) :
   A.Reads (fun z=> max (f z) (g z)) (x⊔y) where
 core:=r.core.sup s.core
 sample:=((r.sample.and s.sample).and (r.core.dense_sup s.core)).imp (by
   rintro z _ p ⟨⟨a,b⟩,e⟩
   rw [e,a,b,mul_max_of_nonneg _ _ (tr_pos p).le])
lemma Reads.inf (r:A.Reads f x) (s:A.Reads g y) :
   A.Reads (fun z=> min (f z) (g z)) (x⊓y) where
 core:=r.core.inf s.core
 sample:=((r.sample.and s.sample).and (r.core.dense_sup s.core)).imp (by
   rintro z hz p ⟨⟨a,b⟩,e⟩
   rw [mul_min_of_nonneg _ _ (tr_pos p).le, ← a, ← b]
   apply add_right_cancel (b:=pair (x⊔y) z)
   rw [r.core.pair_sort s.core hz,e,min_add_max])
lemma Reads.segment (r:A.Reads f x) (s:A.Reads g y) {t} (ht:UnitSeg t) :
   A.Reads (fun z=>(1-t)*f z+t*g z) (seg x y t) where
 core:=r.core.segment s.core ht
 sample:=(r.sample.and s.sample).imp (by
   rintro z hz _ ⟨a,b⟩
   rw [r.core.pair_seg s.core hz ht,a,b]
   ring)
lemma Reads.shifted (r:A.Reads f x) (c:ℝ) :
   A.Reads (fun z=> f z+c) (shift x c) where
 core:=r.core.shifted c
 sample:=r.sample.imp (by
   intro z _ _ h
   rw [pair_shift,h]
   ring)
variable (A)
lemma core_base (v:Phase):A.frm.Core (A.base v):=A.frm.core v
lemma reads_dir (a b:ℝ) :
   A.Reads (fun z=> a*z.1+b*z.2) (A.base (a,b)) where
 core:=A.core_base _
 sample:=Frame.dense_of (by
   intro z hz p
   have h (t:ℝ) (v:Phase) :
       pair (A.base (t • v)) z=t*pair (A.base v) z:=by
     obtain ⟨_,g,rfl⟩:=hz
     have e:=(A.frm.good v).pair_scale g t
     erw [Frame.ray_one A.frm v] at e
     exact e
   have c:=(A.core_base ((2*a) • (1,0))).pair_seg
     (A.core_base ((2*b) • (0,1))) hz half
   rw [h,h,A.flat.seg_eq _ _ half] at c
   have k:(1-1/2:ℝ) • (2*a) • ((1,0):Phase)+(1/2:ℝ) • (2*b) • (0,1)=(a,b):=by
     ext <;> simp
     ring
   rw [k] at c
   rw [c]
   have:=tr_pos p
   simp only [atom]
   field_simp
   ring)
theorem reads_pl (h:PL f):∃ x, A.Reads f x:=by
 induction h with
 | aff a b c=> exact ⟨_,(A.reads_dir a b).shifted c⟩
 | sup _ _ i j=> exact ⟨_,i.choose_spec.sup j.choose_spec⟩
 | inf _ _ i j=> exact ⟨_,i.choose_spec.inf j.choose_spec⟩
open Classical in
def render (f:Label):P :=
 if h:∃ x, A.Reads f x then h.choose else 0
lemma Reads.eval {A:Plane P} (h:A.Reads f x):A.render f=x:=by
 unfold render
 split
 next e=> exact e.choose_spec.unique h
 next e=> exact (e ⟨_,h⟩).elim
lemma reads (h:PL f):A.Reads f (A.render f):=by
 obtain ⟨x,k⟩:=A.reads_pl h
 rwa [k.eval]
lemma mono (h:PL f) (k:PL g) (le:f≤ g):A.render f≤ A.render g :=
 (A.reads h).mono (A.reads k) le
lemma render_dir (a b:ℝ) :
   A.render (fun z=> a*z.1+b*z.2)=A.base (a,b) :=
 (A.reads_dir ..).eval
@[simp] lemma render_zero:A.render (fun _=>0)=0:=by
 simpa [show A.base (0,0)=0 from A.flat.base] using A.render_dir 0 0
lemma render_shift (h:PL f) (c:ℝ) :
   A.render (fun z=> f z+c)=shift (A.render f) c :=
 ((A.reads h).shifted c).eval
lemma render_aff (a b c:ℝ) :
   A.render (fun z=> a*z.1+b*z.2+c)=shift (A.base (a,b)) c :=
 ((A.reads_dir ..).shifted c).eval
lemma render_const (c:ℝ) :
   A.render (fun _=> c)=shift 0 c:=by
 simpa using A.render_shift (PL.const 0) c
lemma render_sup (h:PL f) (k:PL g) :
   A.render (fun z=> max (f z) (g z))=A.render f⊔A.render g :=
 ((A.reads h).sup (A.reads k)).eval
lemma render_inf (h:PL f) (k:PL g) :
   A.render (fun z=> min (f z) (g z))=A.render f⊓A.render g :=
 ((A.reads h).inf (A.reads k)).eval
lemma render_seg (h:PL f) (k:PL g) {t} (ht:UnitSeg t) :
   A.render (fun z=>(1-t)*f z+t*g z)=seg (A.render f) (A.render g) t :=
 ((A.reads h).segment (A.reads k) ht).eval
lemma pair_linear (h:PL f) (k:PL g) (hx:A.frm.Core x) (a b:ℝ) :
   pair (A.render (fun z=> a*f z+b*g z)) x =
     a*pair (A.render f) x+b*pair (A.render g) x:=by
 let r:=A.reads h
 let s:=A.reads k
 obtain ⟨u,cu,p⟩:=r.core.scale (2*a)
 obtain ⟨v,cv,q⟩:=s.core.scale (2*b)
 have e z (hz:A.frm.Core z) :
     pair (seg u v (1/2)) z =
       a*pair (A.render f) z+b*pair (A.render g) z:=by
   rw [cu.pair_seg cv hz half,p z hz,q z hz]
   ring
 have d:A.Reads (fun z=> a*f z+b*g z) (seg u v (1/2)):=by
   refine ⟨cu.segment cv half, (r.sample.and s.sample).imp ?_⟩
   rintro z hz _ ⟨i,j⟩
   rw [e z hz,i,j]
   ring
 rw [d.eval,e x hx]
lemma tr_linear (h:PL f) (k:PL g) (a b:ℝ) :
   tr (A.render (fun z=> a*f z+b*g z)) =
     a*tr (A.render f)+b*tr (A.render g):=by
 have e (x:P):pair x (shift 0 1)=tr x:=by
   rw [pair_sym, pair_shift]; simp
 simpa only [e] using A.pair_linear h k (Frame.Core.zero.shifted 1) a b
lemma tr_scale (h:PL f) (a:ℝ) :
   tr (A.render (fun z=> a*f z))=a*tr (A.render f):=by
 simpa using A.tr_linear h h a 0
lemma tr_add (h:PL f) (k:PL g) :
   tr (A.render (fun z=> f z+g z))=tr (A.render f)+tr (A.render g):=by
 simpa using A.tr_linear h k 1 1
lemma tr_sub (h:PL f) (k:PL g) :
   tr (A.render (fun z=> f z - g z))=tr (A.render f) - tr (A.render g):=by
 simpa [sub_eq_add_neg] using A.tr_linear h k 1 (-1)
end Plane
lemma PL.dir (a b:ℝ):PL (fun z=> a*z.1+b*z.2):=by
 simpa using PL.aff a b 0
end Velo
end
end
-- Window.Cell.Tests
noncomputable section
section
namespace Window
open Filter MeasureTheory Real
open scoped Topology
abbrev Color:=Nat.Primes→ Bool
def clear:Color:=fun _=> false
def colored (θ:Nat.Primes→ℝ) (χ:Color) (p:Nat.Primes):ℝ :=
 if χ p then θ p+π else θ p
def hue (χ:Color) (q:PPIdx):ℝ :=
 (if χ q.1 then (-1:ℝ) else 1)^ppow q
structure Tracks (S:Set Nat.Primes) (θ:Nat.Primes→ℝ) where
 rail:∀ p∈ S, Rail (logp p) (θ p)
variable {S:Set Nat.Primes} {θ:Nat.Primes→ℝ}
open Classical in
def Tracks.strip (R:Tracks S θ) (p:Nat.Primes) (s:Set ℝ):Measure RailPoint :=
 if h:p∈ S then (R.rail p h).strip s else 0
def band:=Set.Ioc 0 width
def stripe (x y:ℝ) (q:PPIdx) (t:ℝ) :=
 Set.Ioc (t+max x (y-shift q)) (t+min x (y-shift q)+width)
def bank (X:ℝ):ℝ:=10^5*X^4
def jitter (X:ℝ):ℝ:=(2*⌈exp (100*X)⌉₊:ℝ)⁻¹
def jitWeight (X:ℝ):=jitter X^2/3
abbrev Two:=Style × Style
namespace Palette
variable (P:Palette) (X:ℝ)
def b (a:Style):=bank X*P.z a.1
def fb (a:Style):=P.f a.1*P.b X a
def ff (a:Two):=P.f a.1.1*P.f a.2.1
def payoff (h:ℝ) (a:Two) (u v:ℝ) :=
 P.ff a*(P.b X a.1*P.b X a.2 +
   h*(clip (P.C a.1) u*clip (P.C a.2) v) +
   jitWeight X*(clip (P.C a.1/jitter X) u*clip (P.C a.2/jitter X) v))
def moment (a:Style) (g:ℝ→ℝ) :=
 ∫ z in band, P.fb X (P.atStyle z a)*g z
def charge (d:ℝ) (a:Two) :=
 exp (d/2) *
   (P.moment X a.1 (fun z=> exp (-z/2))*P.moment X a.2 (fun z=> exp (z/2))) +
 exp (-d/2) *
   (P.moment X a.1 (fun z=> exp (z/2))*P.moment X a.2 (fun z=> exp (-z/2)))
variable (R:Tracks S θ) (χ:Color)
def reward (q:PPIdx) (x y i t:ℝ) (a:Two) :=
 ∫ z, P.payoff X (i*hue χ q)
   (P.atStyle (z.1 - (t+x)) a.1, P.atStyle (z.1+shift q - (t+y)) a.2)
   z.2.1 (rot (ppAngle θ q) z.2).1
   ∂R.strip q.1 (stripe x y q t)
def cellScore (x y i t:ℝ) (a:Two) :=
 (∑ q∈ patch S (y-x), weight q*P.reward X R χ q x y i t a) -
   P.charge X (y-x) a
def echoScore (ζ g x y i t:ℝ) (a:Two) :=
 P.cellScore X R χ x y i t a+exp (-g/2)*(
   P.cellScore X R χ (x-g) y (ζ*i) t a +
   P.cellScore X R χ (y-g) x (ζ*i) t a.swap)
def sortedScore (ζ g x y i t:ℝ) (a:Two) :=
 if x< y then P.echoScore X R χ ζ g x y i t a
 else P.echoScore X R χ ζ g y x i t a.swap
end Palette
def mark (spin a b:Bool):ℝ :=
 if spin=true∧a≠b then -1 else 1
variable (S θ)
def LayoutBound (χ:Color) (spin:Bool) (P:Palette) (X U D c ζ g:ℝ):Prop :=
 ∃ R:Tracks S θ,
   ∀ (n:ℕ) (s:Finset (Fin n)) (x m:Fin n→ℝ) (σ:Fin n→ Bool),
   (∀ i∈ s, x i∈ Set.Icc 0 U)→ Separated s x→(∀ i, 0< m i)→
     ∀ (t:ℝ) (a:Fin n→ Style),
       off s m (fun i j=>
         P.sortedScore X R χ ζ g (x i) (x j) (mark spin (σ i) (σ j)) t (a i, a j) +
         (width^2*c - X⁻¹/4))≤
         D*∑ i∈ s, m i^2
def CellBound (χ:Color) (spin:Bool) (P:Palette) (X U D c ζ:ℝ):Prop :=
 ∃ T:ℝ, ∃ δ:ℝ, 0<δ∧
   ∀ p∈ S, T< logp p→∀ k:ℕ, 0< k→|cos (2*k*θ p) - -ζ| < δ→
     LayoutBound S θ χ spin P X U D c ζ (2*k*logp p)
def CellShort (χ:Color):Prop :=
 ∀ᶠ X in atTop, ∀ P:Palette, P.cap≤4*X^4→ P.n≤ exp (2*X)→
   ∀ ζ, ζ=1∨ζ=-1→ CellBound S θ χ true P X X (X^10) 0 ζ
def CellLong (χ:Color) (r:ℕ):Prop :=
 ∀ c:ℝ, c< r→∃ c'≥ c, ∃ k:ℕ, 11≤ k∧
   ∀ᶠ X in atTop, ∀ P:Palette, P.cap≤4*X^4→(∀ a, 2*X^4≤ P.c a)→ P.n=1→
     CellBound S θ χ true P X (X^(k+3)) (X^10) 0 1∧
     CellBound S θ χ false P X (X^(k+3)) (X^k) c' 1
structure CellTests (χ:Color) (r:ℕ):Prop where
 raw:CellShort S θ clear
 twist:CellShort S θ χ
 long:CellLong S θ χ r
end Window
end
end
-- Window.Echo.Pair
noncomputable section
section
namespace Window
open Filter MeasureTheory Real
open scoped Topology
namespace Echo
open UnitAddTorus
private def triple (a b c:ℝ):UnitAddTorus (Fin 3) :=
 ![(a:UnitAddCircle), (b:UnitAddCircle), (c:UnitAddCircle)]
private lemma criterion (k:Fin 3→ℤ) (a b c:ℝ) :
   mFourier k (triple a b c)=1↔∃ m:ℤ, k 0*a+k 1*b+k 2*c=m:=by
 simp [mFourier, triple, Fin.prod_univ_succ, ← Complex.exp_add,
   Complex.exp_eq_one_iff]
 refine exists_congr fun m=>?_
 let s:=k 0*a+k 1*b+k 2*c
 calc
   _↔(s:ℂ)*(2*π*Complex.I)=m*(2*π*Complex.I):=by
     unfold s; push_cast; ring_nf
   _↔(s:ℂ)=m:=mul_left_inj' (by simp [pi_ne_zero])
   _↔s=m:=by exact_mod_cast Iff.rfl
variable {θ:Nat.Primes→ℝ}
private lemma resonance (k:Fin 3→ℤ) {p:Nat.Primes} (hp:TraceAngle p (θ p)) :
   ∀ᶠ q in abundant, TraceAngle q (θ q)→
     mFourier k (triple (logp q/logp p) (logp q/logp p*(θ p/π)) (θ q/π))=1→
     mFourier k (triple 0 (1/2) 0)=1:=by
 simp_rw [criterion]
 by_cases hz:k 0+k 1*(θ p/π)=0
 · obtain ⟨n, hn⟩:=hp.even_of_relation hz
   exact Eventually.of_forall fun _ _ _=>⟨n, by rw [hn]; push_cast; ring⟩
 · filter_upwards [no_resonance θ (l:=k 2)
     (div_ne_zero hz (logp_pos p).ne')] with q hq ht h
   obtain ⟨m, hm⟩:=h
   exact (hq ht m (by rw [← hm]; ring)).elim
private lemma round_lift {n:ℤ} {a b δ:ℝ}
   (h:dist (n • (a:UnitAddCircle)) (b:UnitAddCircle)<δ) :
   ∃ m:ℤ, |n*a - b - m| < δ:=by
 rw [← AddCircle.coe_zsmul, dist_eq_norm, ← AddCircle.coe_sub, AddCircle.norm_eq,
   mul_one, zsmul_eq_mul] at h
 exact ⟨_, h⟩
private lemma cos_close {n j:ℤ} {a b δ:ℝ}
   (h:|n*(a/π) - b - j| < δ) :
   |cos (2*n.natAbs*a) - cos (2*π*b)| < 2*π*δ:=by
 have:cos (2*n.natAbs*a)=cos (2*n*a):=by
   rw [Nat.cast_natAbs, Int.cast_abs]
   rcases abs_cases (n:ℝ) with h|h <;> simp [h.1]
 rw [this, ← cos_add_int_mul_two_pi (2*π*b) j]
 apply (abs_cos_sub_cos_le _ _).trans_lt
 convert! mul_lt_mul_of_pos_left h (show 0<2*π by positivity) using 1
 nth_rw 3 [← abs_of_pos (show 0<2*π by positivity)]
 rw [← abs_mul]
 congr 1
 field_simp; ring
private lemma gap_close {n m:ℤ} {p q:Nat.Primes} {δ:ℝ}
   (h:|n*(logp q/logp p) - 0 - m| < δ) :
   |2*m.natAbs*logp p - 2*n.natAbs*logp q| < 2*logp p*δ:=by
 have heq (a:ℤ) (b:Nat.Primes):2*a.natAbs*logp b=|2*a*logp b|:=by
   rw [Nat.cast_natAbs, Int.cast_abs, abs_mul, abs_mul,
     abs_of_pos (logp_pos b), abs_of_pos (show (0:ℝ)<2 by norm_num)]
 rw [heq, heq, abs_sub_comm]
 apply (abs_abs_sub_abs_le_abs_sub _ _).trans_lt
 have hp:=logp_pos p
 have hz:0<2*logp p:=by positivity
 convert! mul_lt_mul_of_pos_left h hz using 1
 rw [← abs_of_pos hz, ← abs_mul]
 congr 1
 field_simp; ring
theorem exists_pair {S:Set Nat.Primes} (hs:Sᶜ.Finite)
   (ht:∀ p∈ S, TraceAngle p (θ p))
   (T:ℝ) {ε:ℝ} (he:0<ε) :
   ∃ p∈ S, ∃ q∈ S, ∃ m n:ℕ, 0< m∧0< n∧
     T< logp p∧T< logp q∧
     |2*m*logp p - 2*n*logp q| < ε∧
     |cos (2*m*θ p) - (-1)| < ε∧|cos (2*n*θ q) - 1| < ε:=by
 have hlarge:∀ᶠ p in abundant, p∈ S∧T< logp p:=by
   apply abundant_le_cofinite
   filter_upwards [hs, (finite_logp_le T).eventually_cofinite_notMem] with p hp hT
   exact ⟨hp, lt_of_not_ge (show ¬ logp p≤ T from hT)⟩
 obtain ⟨p, hp, hp'⟩:=hlarge.exists
 obtain ⟨δ, hd, hd₁, hd₂⟩:∃ δ:ℝ, 0<δ∧
     2*logp p*δ< min ε 1∧2*π*(δ+δ)< min ε 1:=by
   have h₁:ContinuousAt (fun δ=>2*logp p*δ) 0:=by fun_prop
   have h₂:ContinuousAt (fun δ=>2*π*(δ+δ)) 0:=by fun_prop
   have this:∀ᶠ δ:ℝ in 𝓝 0, 2*logp p*δ< min ε 1∧2*π*(δ+δ)< min ε 1 :=
     (h₁.eventually (gt_mem_nhds (by simp [he]))).and
       (h₂.eventually (gt_mem_nhds (by simp [he])))
   exact ((show ∀ᶠ δ:ℝ in 𝓝[>] 0, 0<δ from eventually_mem_nhdsWithin).and
     (this.filter_mono nhdsWithin_le_nhds)).exists
 obtain ⟨F, hF⟩:=approx_gen (d:=Fin 3) hd
 obtain ⟨q, ⟨hq,hq'⟩, hr⟩:=(hlarge.and
   ((eventually_all_finset F).mpr (fun k _=> resonance k (ht p hp)))).exists
 let t:=logp q/logp p
 obtain ⟨n, hn⟩:=hF (triple t (t*(θ p/π)) (θ q/π)) (triple 0 (1/2) 0)
   (fun k hk=> hr k hk (ht q hq))
 have hn' (i:Fin 3):=(dist_le_pi_dist _ _ i).trans_lt hn
 obtain ⟨m, hm⟩:=round_lift (n:=n) (a:=t) (b:=0) (hn' 0)
 obtain ⟨j, hj⟩:=round_lift (n:=n) (a:=t*(θ p/π)) (b:=1/2) (hn' 1)
 obtain ⟨k, hk⟩:=round_lift (n:=n) (a:=θ q/π) (b:=0) (hn' 2)
 have hj':|m*(θ p/π) - 1/2 - j| < δ+δ:=by
   rw [show (m:ℝ)*(θ p/π) - 1/2 - j =
     (n*(t*(θ p/π)) - 1/2 - j) - (n*t-0-m)*(θ p/π) by ring]
   refine (abs_sub _ _).trans_lt (add_lt_add hj ?_)
   rw [abs_mul, abs_div, abs_of_nonneg (ht p hp).mem.1, abs_of_pos pi_pos]
   exact (mul_le_of_le_one_right (abs_nonneg _)
     ((div_le_one pi_pos).mpr (ht p hp).mem.2)).trans_lt hm
 have hg:=lt_min_iff.mp ((gap_close hm).trans hd₁)
 have hc:=lt_min_iff.mp ((cos_close hj').trans hd₂)
 rw [show 2*π*(1/2)=π by ring, cos_pi] at hc
 have hc':=lt_min_iff.mp ((cos_close (hk.trans (lt_add_of_pos_right _ hd))).trans hd₂)
 rw [mul_zero, cos_zero] at hc'
 have hmpos:0< m.natAbs:=by
   by_contra! h
   have:=hc.2
   rw [Nat.eq_zero_of_le_zero h, Nat.cast_zero, mul_zero, zero_mul, cos_zero] at this
   norm_num at this
 refine ⟨p, hp, q, hq, m.natAbs, n.natAbs, hmpos, ?_, hp', hq', hg.1, hc.1, hc'.1⟩
 by_contra! h
 have hlt:=(abs_lt.mp hg.2).2
 rw [Nat.eq_zero_of_le_zero h, Nat.cast_zero, mul_zero, zero_mul] at hlt
 have:(1:ℝ)≤ m.natAbs:=by exact_mod_cast hmpos
 nlinarith only [this, hlt, half_le_logp p]
end Echo
end Window
end
end
-- Window.Heat.Cov
noncomputable section
section
namespace Window
open Filter MeasureTheory Real
open scoped Topology
def clipCov (θ a b:ℝ):ℝ :=
 ∫ z, clip a z.1*clip b z.2 ∂pair θ
lemma clip_prod_le (a b x y:ℝ) :
   |clip a x*clip b y|≤|a| *|b|:=by
 rw [abs_mul]; gcongr 1 <;> exact clip_le_left ..
lemma clip_prod_int {μ:Measure (ℝ × ℝ)} [IsFiniteMeasure μ] (a b:ℝ) :
   Integrable (fun z=> clip a z.1*clip b z.2) μ :=
 intable_c (by fun_prop [clip]) _ (fun _=> clip_prod_le ..)
lemma clipCov_comm (θ a b:ℝ):clipCov θ a b=clipCov θ b a:=by
 unfold clipCov
 rw [← int_map (pair_swap θ) (fun z=> clip a z.1*clip b z.2) (by fun_prop [clip])]
 simp [mul_comm]
lemma clipCov_neg_left (θ a b:ℝ):clipCov θ (-a) b=-clipCov θ a b:=by
 simp [clipCov, clip_neg_left, integral_neg]
lemma clipCov_neg_right (θ a b:ℝ):clipCov θ a (-b)=-clipCov θ a b:=by
 simp [clipCov, clip_neg_left, integral_neg]
lemma clipCov_le (θ a b:ℝ):|clipCov θ a b|≤2:=by
 have ix:Integrable (fun z=> z.1^2) (pair θ) :=
   (pair_fst θ).integrable_comp_of_integrable gauss_intable_sq
 have iy:Integrable (fun z=> z.2^2) (pair θ) :=
   (pair_snd θ).integrable_comp_of_integrable gauss_intable_sq
 apply abs_int_bound (fun z=>(z.1^2+z.2^2)/2) ((ix.add iy).div_const 2)
 · intro z
   rw [abs_mul]
   apply (mul_le_mul (clip_le _ _) (clip_le _ _) (abs_nonneg _) (abs_nonneg _)).trans
   linarith only [sq_nonneg (|z.1| - |z.2|), sq_abs z.1, sq_abs z.2]
 · rw [integral_div, integral_add ix iy,
     int_map (pair_fst θ) (fun x=> x^2) (by fun_prop),
     int_map (pair_snd θ) (fun x=> x^2) (by fun_prop), gauss_sq]
   norm_num
lemma clipCov_sub_left (θ a b c:ℝ) :
   |clipCov θ a b - clipCov θ c b|≤|a-c| *2:=by
 rw [clipCov, clipCov, ← integral_sub (clip_prod_int ..) (clip_prod_int ..)]
 apply abs_int_bound (fun z=>|a-c| *|z.2|) <|
   ((pair_snd θ).integrable_comp_of_integrable gauss_intable.abs).const_mul _
 · intro z
   rw [← sub_mul, abs_mul]
   exact mul_le_mul (clip_sub_left_le ..) (clip_le ..) (abs_nonneg _) (abs_nonneg _)
 · rw [integral_const_mul, int_map (pair_snd θ) abs (by fun_prop)]
   gcongr
   exact gauss_abs
lemma clipCov_sub (θ a b c d:ℝ) :
   |clipCov θ a b - clipCov θ c d|≤2*(|a-c|+|b-d|):=by
 rw [mul_comm, add_mul]
 apply (abs_sub_le _ (clipCov θ c b) _).trans
 apply add_le_add (clipCov_sub_left ..)
 rw [clipCov_comm θ c b, clipCov_comm θ c d]
 exact clipCov_sub_left ..
lemma continuous_clipCov (θ:ℝ) :
   Continuous fun p:ℝ × ℝ=> clipCov θ p.1 p.2:=by
 apply LipschitzWith.continuous (K:=4)
 apply LipschitzWith.of_dist_le_mul
 intro x y
 rw [Real.dist_eq, Prod.dist_eq, Real.dist_eq, Real.dist_eq]
 norm_num
 exact (clipCov_sub ..).trans (by
   linarith only [le_max_left |x.1-y.1| |x.2-y.2|, le_max_right |x.1-y.1| |x.2-y.2|])
lemma measurable_clipCov (θ:ℝ) :
   Measurable fun p:ℝ × ℝ=> clipCov θ p.1 p.2 :=
 (continuous_clipCov θ).measurable
def gain (a:ℝ):ℝ:=(∫ x, x*clip a x ∂gauss)/2
private lemma x_clip_int (a:ℝ):Integrable (fun x=> x*clip a x) gauss:=by
 apply intable_of_bound (fun x=> x^2) gauss_intable_sq (by fun_prop [clip])
 intro x
 rw [abs_mul, ← sq_abs, sq]
 gcongr 1
 exact clip_le ..
lemma gain_sub_one {a:ℝ} (ha:0≤ a) :
   |gain a - 1|≤64*exp (-(a^2/16)):=by
 have h:|∫ x, x*clip a x - x^2 ∂gauss|≤128*exp (-(a^2/16)):=by
   apply gauss_product_tail (MeasurePreserving.id _) (MeasurePreserving.id _) ha
   · intro x
     apply (abs_sub _ _).trans
     rw [abs_mul, sq, abs_mul, two_mul]
     exact add_le_add (mul_le_mul_of_nonneg_left (clip_le ..) (abs_nonneg x)) le_rfl
   · intro x (hx:|x|≤ a)
     rw [clip_of_abs_le hx, sq, sub_self]
 rw [integral_sub (x_clip_int _) gauss_intable_sq, gauss_sq, abs_le] at h
 rw [gain, abs_le]
 constructor <;> linarith
lemma clip_regression (θ a:ℝ) :
   ∫ z, z.2*clip a z.1 ∂pair θ=2*cos θ*gain a:=by
 rw [← int_map (pair_mp θ) (fun z=> z.2*clip a z.1) (by fun_prop [clip])]
 have heq (z:ℝ × ℝ) :
     (pairAt θ z).2*clip a (pairAt θ z).1 =
     cos θ*(z.1*clip a z.1)+sin θ*(clip a z.1*z.2):=by
   simp only [pairAt]; ring
 simp_rw [heq]
 have hi:Integrable (clip a) gauss:=intable_c (by fun_prop [clip]) _ (clip_le_left a)
 rw [integral_add, integral_const_mul, integral_const_mul,
   integral_fun_fst (fun x=> x*clip a x), probReal_univ, one_smul,
   integral_prod_mul (clip a) (fun x=> x), gauss_mean, gain]
 · ring
 · exact ((x_clip_int a).comp_fst gauss).const_mul _
 · exact (hi.mul_prod gauss_intable).const_mul _
lemma clipCov_tail (θ:ℝ) {a:ℝ} (ha:0≤ a) (b:ℝ) :
   |clipCov θ a b - 2*cos θ*gain b|≤128*exp (-(a^2/16)):=by
 rw [← clip_regression,
   ← int_map (pair_swap θ) (fun z=> z.2*clip b z.1) (by fun_prop [clip])]
 simp only [Prod.fst_swap, Prod.snd_swap]
 rw [clipCov, ← integral_sub (clip_prod_int ..)]
 · apply gauss_product_tail (pair_fst θ) (pair_snd θ) ha
   · intro z
     apply (abs_sub _ _).trans
     rw [abs_mul, abs_mul, two_mul]
     gcongr 2 <;> exact clip_le ..
   · intro z hz
     rw [clip_of_abs_le hz, sub_self]
 · apply intable_of_bound (fun z=>|z.1| *|b|)
     (((pair_fst θ).integrable_comp_of_integrable gauss_intable.abs).mul_const _)
     (by fun_prop [clip])
   intro z
   rw [abs_mul]
   gcongr 1
   exact clip_le_left ..
private lemma symmetry {f g:ℝ→ℝ}
   (hf:Integrable f gauss) (hg:Integrable g gauss)
   (h:∀ x, f x+f (-x)=g x+g (-x)) :
   ∫ x, f x ∂gauss=∫ x, g x ∂gauss:=by
 have heq:∫ x, f x+f (-x) ∂gauss=∫ x, g x+g (-x) ∂gauss:=by simp_rw [h]
 rw [integral_add hf, integral_add hg,
   int_map gauss_neg f hf.aestronglyMeasurable,
   int_map gauss_neg g hg.aestronglyMeasurable] at heq
 · linarith
 · exact gauss_neg.integrable_comp_of_integrable hg
 · exact gauss_neg.integrable_comp_of_integrable hf
private lemma clipCov_heat_single (θ a b t:ℝ) {u:ℝ} (hu:0< u) :
   ∫ x, clipCov θ a (u*b+t*x) ∂gauss =
     u*∫ z, clip a z.1*clip b z.2 ∂heatPair θ t u:=by
 let G (x:ℝ) (z:ℝ × ℝ):=clip a z.1*clip (u*b) (z.2+t*x)
 have hG (x:ℝ):Integrable (G x) (pair θ) :=
   intable_c (by unfold G; fun_prop [clip]) _ (fun _=> clip_prod_le ..)
 have hG':Integrable (Function.uncurry G) (gauss.prod (pair θ)) :=
   intable_c (by unfold Function.uncurry G; fun_prop [clip]) _ (fun _=> clip_prod_le ..)
 calc
   _=∫ x, ∫ z, G x z ∂pair θ ∂gauss:=by
     apply symmetry (intable_c (by exact ((continuous_clipCov θ).comp (show Continuous (fun x:ℝ=>(a, u*b+t*x)) by fun_prop)).aestronglyMeasurable) _ (fun _=> clipCov_le ..))
       hG'.integral_prod_left
     intro x
     simp only [Function.uncurry_apply_pair]
     rw [clipCov, clipCov, ← integral_add (clip_prod_int ..) (clip_prod_int ..),
       ← integral_add (hG _) (hG _)]
     congr 1
     funext z
     unfold G
     rw [← mul_add, ← mul_add, mul_neg, ← sub_eq_add_neg, clip_wave]
     rfl
   _=_:=by
     rw [heatPair, integral_map (by fun_prop [clip]) (by fun_prop [clip]),
       ← integral_const_mul, integral_integral hG']
     congr 1
     funext p
     dsimp
     rw [mul_left_comm u, ← clip_scale hu.le, mul_div_cancel₀ _ hu.ne']
lemma clipCov_heat (θ a b t:ℝ) {u:ℝ} (hu:0< u) (hu':u^2=1+t^2) :
   ∫ x, clipCov θ a (u*b+t*x) ∂gauss =
     ∫ x, clipCov θ (u*a+t*x) b ∂gauss:=by
 simp_rw [show ∀ c, clipCov θ c b=clipCov θ b c from (clipCov_comm θ · b)]
 rw [clipCov_heat_single _ _ _ _ hu, clipCov_heat_single _ _ _ _ hu,
   ← int_map (heatPair_swap θ hu') (fun z=> clip a z.1*clip b z.2) (by fun_prop [clip])]
 simp [mul_comm]
end Window
end
end
-- Window.Rail.Gaussian
noncomputable section
section
namespace Window
open Filter MeasureTheory Real
open scoped Topology
lemma denseAngle {θ:ℝ} (h:Irrational (θ/π)) :
   DenseRange (fun n:ℕ=> n • (θ:Angle)):=by
 have:Fact (0<2*π):=⟨by positivity⟩
 change DenseRange (fun n:ℕ=> n • (θ:AddCircle (2*π)))
 apply denseRange_zsmul_iff_nsmul.mp
 apply AddCircle.denseRange_zsmul_coe_iff.mpr
 rw [mul_comm, ← div_div]
 exact_mod_cast h.div_natCast (by decide:2≠0)
private lemma ext_angle {θ:ℝ} (h:Irrational (θ/π)) (μ ν:Measure RailPoint)
   [IsFiniteMeasure μ] [IsFiniteMeasure ν]
   (hchar:∀ (n:ℕ) (a r:ℝ),
     ∫ z, phase (a*z.1+r*(rot (n*θ) z.2).1) ∂μ =
     ∫ z, phase (a*z.1+r*(rot (n*θ) z.2).1) ∂ν) :
   μ=ν:=by
 apply Measure.ext_of_charFunDual
 funext L
 rw [charFunDual_apply, charFunDual_apply]
 let a:=L (1,0,0)
 let b:ℂ:=⟨L (0,1,0), L (0,0,1)⟩
 let v (φ:Angle) (z:RailPoint) :=
   a*z.1+‖b‖*(φ.cos*z.2.1+φ.sin*z.2.2)
 have eq (z:RailPoint):L z=v b.arg z:=calc
   _=L (z.1 • (1,0,0)+z.2.1 • (0,1,0)+z.2.2 • (0,0,1)):=by
     congr; ext <;> simp
   _=_:=by
     rw [map_add, map_add, map_smul, map_smul, map_smul]
     simp [v, mul_add, ← mul_assoc, Complex.norm_mul_cos_arg, Complex.norm_mul_sin_arg]
     simp only [a, b]
     ring
 simp_rw [eq]
 let I (ρ:Measure RailPoint) (φ:Angle):=∫ z, phase (v φ z) ∂ρ
 have hc:=Angle.continuous_cos
 have hs:=Angle.continuous_sin
 have cont (ρ:Measure RailPoint) [IsFiniteMeasure ρ]:Continuous (I ρ) :=
   continuous_of_dominated (by unfold v; fun_prop [phase])
     (fun _=>.of_forall fun _=>(Complex.norm_exp_ofReal_mul_I _).le)
     (integrable_const _) (.of_forall fun _=> by unfold v; fun_prop [phase])
 refine (denseAngle h).induction_on (p:=fun φ=> I μ φ=I ν φ)
   b.arg (isClosed_eq (cont _) (cont _)) ?_
 intro n
 rw [← Angle.coe_nsmul, nsmul_eq_mul]
 exact hchar n a ‖b‖
lemma Rail.strip_gaussian {d θ:ℝ} (R:Rail d θ) (hirr:Irrational (θ/π))
   {s:Set ℝ} (hs:MeasurableSet s) (hf:volume s≠⊤) :
   R.strip s=(volume.restrict s).prod (gauss.prod gauss):=by
 have:=isFiniteMeasure_restrict.mpr hf
 have:=R.strip_finite hs hf
 apply ext_angle hirr
 intro n a r
 let g:=fun z:ℝ × ℝ=> phase (a*z.1+r*z.2)
 have gm:Measurable g:=by unfold g; fun_prop [phase]
 exact (int_map (R.strip_rot hs n) g gm.aestronglyMeasurable).trans
   (int_map ((MeasurePreserving.id (volume.restrict s)).prod
     ((pair_snd (n*θ)).comp (pair_mp _))) g gm.aestronglyMeasurable).symm
end Window
end
end
-- Window.Thin.Lift
noncomputable section
section
namespace Window
open Filter MeasureTheory Real
open scoped Topology
open Finset
def SepBound (U D:ℝ) (F:Bool→ Bool→ℝ→ℝ):Prop :=
 ∀ (n:ℕ) (t:Finset (Fin n)) (x m:Fin n→ℝ) (σ:Fin n→ Bool),
   (∀ i∈ t, x i∈ Set.Icc 0 U)→ Separated t x→(∀ i, 0< m i)→
   off t m (fun i j=> F (σ i) (σ j) |x i - x j|)≤ D*∑ i∈ t, m i^2
def patchScore (U D:ℝ) (F:Bool→ Bool→ℝ→ℝ) (a b:Bool) (d:ℝ):ℝ :=
 if 100< d∧d≤ U then F a b d else -D
def LawBound (F:Bool→ Bool→ℝ→ℝ):Prop :=
 ∀ (μ:Measure (Bool × ℝ)) [IsProbabilityMeasure μ],
   let G:=fun p:(Bool × ℝ) × Bool × ℝ=>
     F p.1.1 p.2.1 |p.1.2 - p.2.2|
   Integrable G (μ.prod μ)→∫ p, G p ∂μ.prod μ≤0
namespace Thin
private lemma empirical {Ω:Type*} [MeasurableSpace Ω] (μ:Measure Ω)
   [IsProbabilityMeasure μ] (F:Ω × Ω→ℝ) (hf:Integrable F (μ.prod μ))
   (D:ℝ)
   (h:∀ n (x:Fin n→Ω),
     ∑ p∈ univ.offDiag, F (x p.1, x p.2)≤ D*n) :
   ∫ p, F p ∂μ.prod μ≤0:=by
 by_contra! hp
 obtain ⟨n, hn⟩:=exists_nat_gt (D/(∫ p, F p ∂μ.prod μ))
 have hr:=random_pairs (fun _:Fin (n+1)=>μ) univ.offDiag Prod.fst Prod.snd
   (fun _ h=>(mem_offDiag.mp h).2.2) (fun _=> F) (fun _ _=> hf) (h _)
 rw [sum_const, nsmul_eq_mul, offDiag_card, card_univ, Fintype.card_fin,
   Nat.cast_sub (by nlinarith)] at hr
 push_cast at hr
 rw [div_lt_iff₀ hp] at hn
 linarith only [hr, mul_lt_mul_of_pos_right hn (show (0:ℝ)< n+1 by positivity)]
private lemma shift_to_interval {ι:Type*} {U:ℝ} (hU:0≤ U)
   (t:Finset ι) (x:ι→ℝ)
   (h:∀ i∈ t, ∀ j∈ t, i≠j→|x i - x j|≤ U) :
   ∃ c, ∀ i∈ t, x i - c∈ Set.Icc 0 U:=by
 rcases t.eq_empty_or_nonempty with rfl | ht
 · exact ⟨0, by simp⟩
 obtain ⟨k,hk,hmin⟩:=t.exists_min_image x ht
 refine ⟨x k, fun i hi=>⟨sub_nonneg.mpr (hmin i hi), ?_⟩⟩
 by_cases he:i=k
 · simpa [he]
 exact (le_abs_self _).trans (h i hi k hk he)
theorem lift_law (A:ℕ) :
   ∀ᶠ X in atTop, ∀ D:ℝ, 0≤ D→∀ F, SepBound (X^A) D F→
     LawBound (patchScore (X^A) (X*D) F):=by
 filter_upwards [eventually_ge_atTop 0, sparsify.{0} A] with X hX hs
 intro D hD F hf μ _ G hG
 apply empirical μ G hG (X*D)
 intro n y
 let σ (i:Fin n):=(y i).1
 let x (i:Fin n):=(y i).2
 let L (i j):=G (y i, y j)
 let R (i j):=100 < |x i - x j|∧|x i - x j|≤ X^A
 have hlow (i j) (h:¬ R i j):L i j=-(X*D):=ite_eq_right h
 suffices off univ (fun _=>1) L≤ X*D*∑ _i:Fin n, (1:ℝ)^2 by
   simpa [off, L] using this
 apply collapse L R (X*D) (fun i=> hlow i i (by norm_num [R]))
   (fun i j h=>⟨hlow i j h, hlow j i (by unfold R; rwa [abs_sub_comm])⟩) _ _ _
   (fun _=> zero_lt_one)
 intro t ht m hm
 obtain ⟨c,hc⟩:=shift_to_interval (by positivity) t x
   (fun i hi j hj he=>(ht i hi j hj he).2)
 have hsp:Spaced t (fun i=> x i - c):=by
   intro i hi j hj he
   rw [sub_sub_sub_cancel_right]
   exact (ht i hi j hj he).1
 rw [mul_assoc]
 apply hs t (fun i=> x i - c) (fun p=> m p.1*m p.2*L p.1 p.2)
   _ (by positivity) hc hsp
 intro s hst hsep
 have hsub:=hf n s (fun i=> x i - c) m σ (fun i hi=> hc i (hst hi)) hsep hm
 calc
   _=off s m (fun i j=> F (σ i) (σ j) |(x i - c) - (x j - c)|):=by
     apply off_congr (F:=L)
     intro i hi j hj he
     rw [sub_sub_sub_cancel_right]
     exact ite_eq_left (ht i (hst hi) j (hst hj) he)
   _≤_:=hsub.trans (mul_le_mul_of_nonneg_left
     (sum_le_sum_of_subset_of_nonneg hst (fun _ _ _=> sq_nonneg _)) hD)
end Thin
end Window
end
end
end OAI.NumberTheory.RankCircuits
