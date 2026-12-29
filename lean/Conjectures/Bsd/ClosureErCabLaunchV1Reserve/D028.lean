import Conjectures.Bsd.ClosureErCabLaunchV1Reserve.D027
import Conjectures.Bsd.ClosureErCabLaunchV1Reserve.D026
section
-- SPDX-License-Identifier: Apache-2.0
-- openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA
open ShelfModel Transfer Transfer.Prog
universe u v
variable {j b:Stage} {p:Prop} {G:Type u} {A:G→ Type v} {I:Obj.{v}} {e:Prog.Env G}
variable {s:Sample→ G} {y: ∀ i,A (s i)} {x:I} {f: ∀ t,A t}
private abbrev zm:= @models_empty j
private abbrev zp:= @models_push j G A I e x s y
private abbrev zt:= @rep_readType j G A e s
private abbrev zr {h:Fits G A f e I}:= @rep_read j G A f e I h s
private abbrev zf:= @Prog.fits j G A f e I s
private abbrev zd (w:I) (a:Sample→ Type v):= @discharge j b p I w a
private abbrev zx (w:I) (a:Type v):= @dischargeFixed j b p I w a
private abbrev zb:=doneBase j p
private abbrev zc:=doneClose b p
private abbrev zs {C:Type u}:= @rep_std j C
private abbrev zi {C:Sample→ Type v} {w: ∀ i,C i}:= @Rep.reidx j I C x w
private abbrev zu (F:G→ Type v) {J:Obj.{v}}:=Prog.push G F J
end
section
noncomputable section
open scoped Classical
namespace OAI.NumberTheory.EllipticRank.Apex
namespace Burke
inductive Side | rain | drain
structure Strip (I:Type) (l m:ℕ) where
 v:Fin l→ I
 h:Fin m→ I
 bulk:Fin l→ Fin m→ I
 iv:Function.Injective v
 ih:Function.Injective h
 ib {i k j f}:bulk i k= bulk j f→ i=j∧ k=f
 vh (i k):v i≠ h k
 bv (i k j):bulk i k≠ v j
 bh (i k j):bulk i k≠ h j
namespace Strip
variable {I:Type} {l m:ℕ}
variable (s:Strip I l m) (d:Side)
def step (k:Fin m) (i:Fin l):State I→ State I:=
 match d with
 | .rain=> turn (s.v i) (s.bulk i k) (s.h k)
 | .drain=> turn (s.v i) (s.h k) (s.bulk i k)
def col (k:Fin m) (z):=run (s.step d k) z (Fin.last l)
def flow (z):=run (s.col d) z (Fin.last m)
variable (k:Fin m) (i:Fin l)
theorem stable [Fintype I] {A:I→ ℝ}
   (cond: ∀ i k,match d with
    | .rain=> ratio (A (s.h k))= ratio (A (s.v i))*ratio (A (s.bulk i k))
    | .drain=> ratio (A (s.bulk i k))= ratio (A (s.v i))*ratio (A (s.h k))):
   Stable A (s.flow d):=by
 refine stable_run (f:=s.col d) (fun k=> stable_run ?_ _) _
 intro i
 cases d
 · exact stable_turn (cond i k) (s.bv _ _ _).symm (s.vh _ _) (s.bh _ _ _)
 · exact stable_turn (cond i k) (s.vh _ _) (s.bv _ _ _).symm (s.bh _ _ _).symm
theorem fixed (z:State I) {a:I} (v:a≠ s.v i) (h:a≠ s.h k)
  (b:a≠ s.bulk i k):s.step d k i z a= z a:=by
 cases d<;> simp [step,turn,v,h,b]
theorem outside (z) {a:I} (v: ∀ i,a≠ s.v i) (h: ∀ k,a≠ s.h k)
  (b: ∀ i k,a≠ s.bulk i k):s.flow d z a= z a:=
 run_fixed _ (fun _ _=> run_fixed _ (fun _ _=> s.fixed d _ _ _ (v _) (h _) (b _ _)) _) _
def grid (z) (k):=run (s.col d) z k
def scan (z) (k:Fin m):=run (s.step d k) (s.grid d z k.castSucc)
theorem top (z):s.scan d z k 0 (s.h k)= z (s.h k):=
 run_before _ _ (fun _ e _=> run_fixed _ (fun _ _=>
  s.fixed d _ _ _ (s.vh _ _).symm (s.ih.ne e) (s.bh _ _ _).symm) _)
theorem cell (z):s.scan d z k i.castSucc (s.bulk i k)= z (s.bulk i k):=by
 rw [scan,run_before]
 · exact run_before _ _ (fun _ e _=> run_fixed _ (fun _ _=>
    s.fixed d _ _ _ (s.bv _ _ _) (s.bh _ _ _) (fun p=> e (s.ib p).2)) _)
 · exact fun _ e _=> s.fixed d _ _ _ (s.bv _ _ _) (s.bh _ _ _) (fun p=> e (s.ib p).1)
theorem left (z):s.scan d z k i.castSucc (s.v i)= s.grid d z k.castSucc (s.v i):=
 run_before _ _ (fun _ e _=> s.fixed d _ _ _ (s.iv.ne e) (s.vh _ _) (s.bv _ _ _).symm)
theorem right (z):s.scan d z k i.succ (s.v i)= s.grid d z k.succ (s.v i):=by
 rw [grid,run_succ]
 symm
 exact run_after _ _ (fun _ e _=> s.fixed d _ _ _ (s.iv.ne e) (s.vh _ _) (s.bv _ _ _).symm)
def δ (x:ℕ):ℤ:=match d with
 | .rain=> x
 | .drain=> -(x:ℤ)
theorem flux (z):
   δ d (s.scan d z k i.succ (s.h k))=
    δ d (s.scan d z k i.castSucc (s.h k))+
    s.grid d z k.castSucc (s.v i)- s.grid d z k.succ (s.v i):=by
 rw [←left, ←right]
 unfold scan
 rw [run_succ]
 cases d
 · simp [step,turn,δ,(s.vh i k).symm,(s.bh i k k).symm]
   omega
 · simp [step,turn,δ]
   omega
variable (p:ℤ) (z:State I)
def level (k:Fin (m+1)) (i:Fin (l+1)):ℤ:=
 run (fun r a=> a- s.grid d z k (s.v r))
  (run (fun j a=> a+ δ d (z (s.h j))) p k) i
theorem level_succ (j):
  s.level d p z j i.succ= s.level d p z j i.castSucc- s.grid d z j (s.v i):=
 run_succ ..
theorem level_top (j:Fin m):
  s.level d p z j.succ 0= s.level d p z j.castSucc 0+ δ d (z (s.h j)):=
 run_succ (fun j a=> a+ δ d (z (s.h j))) p j
theorem level_next (r):
  s.level d p z k.succ r= s.level d p z k.castSucc r+
   δ d (s.scan d z k r (s.h k)):=by
 induction r using Fin.induction with
 | zero=> rw [level_top,top]
 | succ i ih=> rw [level_succ,level_succ,ih,flux]; omega
theorem rain:
  s.level .rain p z k.succ i.succ=
   min (s.level .rain p z k.castSucc i.castSucc)
    (s.level .rain p z k.castSucc i.succ+ z (s.bulk i k)):=by
 rw [level_next,level_succ,←left]
 have hit:s.scan .rain z k i.succ (s.h k)=
   min (s.scan .rain z k i.castSucc (s.v i)) (z (s.bulk i k)):=by
  rw [←cell s .rain k i z]
  unfold scan
  rw [run_succ]
  simp [step,turn,(s.vh i k).symm,(s.bh i k k).symm]
 rw [hit]
 simp only [δ]; omega
theorem drain:
  s.level .drain p z k.succ i.succ=
   min (s.level .drain p z k.succ i.castSucc)
    (s.level .drain p z k.castSucc i.succ)- z (s.bulk i k):=by
 have hit:s.scan .drain z k i.succ (s.h k)=
   s.scan .drain z k i.castSucc (s.h k)-
    min (s.scan .drain z k i.castSucc (s.v i))
     (s.scan .drain z k i.castSucc (s.h k))+ z (s.bulk i k):=by
  rw [←cell s .drain k i z]
  unfold scan
  rw [run_succ]; simp [step,turn]
 rw [level_next,level_next,level_succ,←left,hit]
 simp only [δ]; omega
theorem last_top:
  s.level d p z (Fin.last m) 0= p+ ∑ k,δ d (z (s.h k)):=
 tel (fun k=> s.level d p z k 0) _ (s.level_top d p z)
theorem last_base:
  s.level d p z (Fin.last m) (Fin.last l)=
   s.level d p z (Fin.last m) 0- ∑ i,(s.flow d z (s.v i):ℤ):=by
 rw [sub_eq_add_neg, ←Finset.sum_neg_distrib]
 exact tel _ _ (fun i=> (s.level_succ d i p z _).trans (sub_eq_add_neg ..))
end Strip
end Burke
end OAI.NumberTheory.EllipticRank.Apex
end
end
noncomputable section
open OAI_S2Pin.NumberTheory.RankCircuits.Growth renaming AlmostLE → plg, Much → mt
section
namespace OAI.NumberTheory.RankCircuits.Assembly
open Filter Real
open NSA Growth
open scoped Topology
open Param St
variable {g:Scale} {A:Arena g}
structure Bench (V:A.Obj) (F:Type*) where
 pt:F→ V.Pt
 test:F→ Prop
 cost:F→ g.R
variable {V:A.Obj} {F:Type*}
namespace Bench
variable (B:Bench V F)
def Reach (X:V.Pt) (D H:ℝ):=
 ∀ e:ℝ,0< e→ ∃ f,B.test f∧ Capped ((B.pt f).d X) (D+e)∧ Capped (B.cost f) (H+e)
def Recovery (X:V.Pt) (H:ℝ):=B.Reach X 0 H
def Floor:= ∀ f,B.test f→ (plg 2 0 (B.cost f))
def Moreau (X:V.Pt) (weight bound:ℝ):=
 ∀ f,B.test f→
 (plg 2 (g.ofReal bound) (B.cost f+ g.ofReal weight* (B.pt f).d X^ 2))
variable {B} {X Y:V.Pt} {D H:ℝ}
theorem Reach.of_test {f} (h:B.test f) (d:Capped ((B.pt f).d X) D)
  (c:Capped (B.cost f) H):
  B.Reach X D H:=
 fun _ he=> ⟨_,h,d.mono (by nlinarith),c.mono (by nlinarith)⟩
theorem Reach.nonneg (h:B.Reach X D H):0≤ D:=by
 apply le_of_forall_pos_le_add
 intro e he
 obtain ⟨f,_,d,_⟩:=h e he
 exact (d.down (AlmostLE.of_le ((B.pt f).d_nonneg X))).nonneg
theorem Reach.trans (h:B.Reach X D H) {R:ℝ} (r:Capped (X.d Y) R):
  B.Reach Y (D+R) H:=by
 intro e he
 obtain ⟨f,hf,d,c⟩:=h e he
 refine ⟨f,hf,?_,c⟩
 rw [add_right_comm]
 exact (d.add r).down (AlmostLE.of_le ((B.pt f).d_triangle X Y))
theorem Moreau.lower {w m:ℝ} (h:B.Moreau X w m) (hw:0≤ w) (k:B.Reach X D H):
  m≤ H+ w* D^2:=by
 have a (e:ℝ) (he:0< e):m≤ H+ e+ w* (D+e)^2:=by
  obtain ⟨f,hf,d,c⟩:=k e he
  exact ((c.add ((d.square ((B.pt f).d_nonneg X)).scale hw)).down
   (h f hf)).back (HasSt.ofReal g m)
 have c:Continuous (fun e=> H+e+w*(D+e)^2):=by fun_prop
 have:=ge_of_tendsto (c.continuousWithinAt (s:=Set.Ioi 0) (x:=0))
  (eventually_mem_nhdsWithin.mono (fun _ he=> a _ he))
 simpa
theorem Floor.moreau {w m:ℝ} (h:B.Floor) (hw:0< w)
  (k: ∀ D H,B.Reach X D H→ m≤ H+ w* D^2):B.Moreau X w m:=by
 intro f hf
 by_contra c
 have fin {x:g.R} {a:ℝ} (l:plg 2 0 x) (r:Capped x a):Grow 2 x 1:=by
  rcases le_total x 0 with e|e
  · have u:mt 2 (max (0-x) 0) 1:=l
    apply Grow.trans _ u.grow
    apply Grow.of_abs_le
    rw [abs_of_nonpos e]
    exact (by simpa using (le_max_left (0-x) 0).trans (le_abs_self _))
  have u:mt 2 (max (x-g.ofReal a) 0) 1:=r
  refine Grow.trans (Grow.of_abs_le ?_) (u.grow.add (HasSt.ofReal g a).bdd)
  rw [abs_of_nonneg e]
  exact (show x≤ max (x-g.ofReal a) 0+g.ofReal a from
    sub_le_iff_le_add.mp (le_max_left ..)).trans (le_abs_self _)
 have hw' :0< g.ofReal w:=by rwa [← St.cast_zero g,St.cast_lt]
 have r:=lt_of_not_ge (fun i=> c (AlmostLE.of_le i))
 have u:=h f hf
 have v:=(Capped.refl (K:=g.R) m).down (AlmostLE.of_le r.le)
 have t:=has_sts (fin u (v.down
  (AlmostLE.of_le (le_add_of_nonneg_right (mul_nonneg hw'.le (sq_nonneg _))))))
 have j:=AlmostLE.add u (AlmostLE.refl (g.ofReal w* (B.pt f).d X^ 2))
 rw [zero_add] at j
 have z:Capped (g.ofReal w* (B.pt f).d X^ 2/ g.ofReal w) (m/w):=(v.down j).div hw.le
 rw [mul_div_cancel_left₀ _ hw'.ne'] at z
 have s:=has_sts (fin (AlmostLE.of_le ((B.pt f).d_nonneg X))
  ((z.add Capped.one).down (AlmostLE.of_le (by nlinarith [sq_nonneg ((B.pt f).d X-1)]))))
 exact c (((HasSt.ofReal g m).le (t.add ((HasSt.ofReal g w).mul (s.pow 2)))).mp
  (k _ _ (Reach.of_test hf (Capped.st s) (Capped.st t))))
theorem Recovery.reach (h:B.Recovery X H) (r:Capped (X.d Y) D):
 B.Reach Y D H:=by simpa using Reach.trans h r
theorem Recovery.mono (h:B.Recovery X H) {S:ℝ} (hs:H≤ S):B.Recovery X S:=by
 intro e he
 obtain ⟨f,hf,d,c⟩:=h e he
 exact ⟨f,hf,d,c.mono (by nlinarith)⟩
theorem Recovery.refine (h:B.Recovery X H)
  {test:F→ Prop} (hs: ∀ f,B.test f→ test f):
  { B with test }.Recovery X H:=by
 intro e he
 obtain ⟨f,hf,d,c⟩:=h e he
 exact ⟨f,hs _ hf,d,c⟩
end Bench
structure Rig (r:ℝ) (W:ℝ→ Param→ V.Pt) (B:Bench V F):Prop where
 hr:0< r
 floor:B.Floor
 short: ∀ a,Short r (W a)
 ray (p:Param) (h:p.θ≠ 0) (t:ℝ) (ht:0< t):
  B.Moreau (W p.θ (step r p t)) (L r p/ (2*t)) (L r p* (1+b r*t/2))
 recover (p:Param):B.Recovery (W p.θ p) (J r p)
 link (a:ℝ) (q:Param) (D H:ℝ):B.Reach (W 0 q) D H↔ B.Reach (W a q) D H
namespace Rig
variable {r:ℝ} {W:ℝ→ Param→ V.Pt} {B:Bench V F}
theorem cone (s:Rig r W B) {a D H:ℝ} {q:Param} (h:B.Reach (W a q) D H):
  J r q* exp (-√(b r)* D)≤ H:=by
 by_contra! hh
 obtain ⟨p,hp,hl,t,ht,k⟩:=shoot s.hr q h.nonneg hh
 have h' :=(s.link p.θ q D H).mp ((s.link _ _ _ _).mpr h)
 have u:Capped _ _:=s.short p.θ q (step r p t)
 have hb:=b_pos s.hr
 have hn:=L_nonneg s.hr p
 have m:=(s.ray p hp t ht).lower (div_nonneg hn (by positivity)) (h'.trans u)
 have l:(D+ ρ r q (step r p t))^2< b r* t^2:=by
  rw [← sq_sqrt hb.le, ← mul_pow]
  exact pow_lt_pow_left₀ k (add_nonneg h.nonneg (ρ_nonneg ..)) (by decide)
 field_simp at m
 nlinarith [mul_le_mul_of_nonneg_left l.le hn,mul_lt_mul_of_pos_right hl ht]
theorem recovery (s:Rig r W B) (a:ℝ) (q:Param):B.Recovery (W a q) (J r q):=
 (s.link ..).mp ((s.link ..).mpr (s.recover q))
theorem sheet (s:Rig r W B) (a:ℝ) (h:Slip (W a))
  (e: ∀ p q:Param,p.θ= q.θ→ HasSt ((W a p).d (W a q)) (ρ r p q)):
  Sheet r (W a):=by
 refine (s.short a).cone s.hr h ?_ e
 intro p q
 apply s.cone (a:=a)
 rw [(W a p).d_comm]
 exact (s.recovery a q).reach (.st (has_sts ((s.short a).finite q p)))
theorem moreau (s:Rig r W B) (a:ℝ) {m:ℝ} (hm:0< m) (v:ℝ):
  B.Moreau (W a (x r m v)) (m/2) (r+ m/2* (b r* (r/m)^2)):=by
 apply s.floor.moreau (by nlinarith)
 intro D H h
 rw [← dsq_xy s.hr m v]
 exact (horizontal s.hr hm v D).trans (by gcongr; exact s.cone h)
end Rig
end OAI.NumberTheory.RankCircuits.Assembly
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square
open NSA Growth ScaleSeq Stairs HX HX.Obj
namespace Station
open Params Chassis Sheets Plates Trial Factory
variable (z:Station) (s:Slot) (p:HPrime) (m:Mode)
set_option synthInstance.maxSize 2048 in
def suffixY (r:(fixed ℝ)):(z.Y s p m).Sub:=(z.resY s (s.thin r) p m).ker
-- Private thinning argument adapted from the verified B027 proof of legal_suffixX.
open NSA.Transfer
private def thinStamp44 (a:Stamp) (b:ℝ):Stamp:=
 if h:0< b∧ b≤ 1 then ⟨a.toBand,b*a.t,mul_pos h.1 a.t_pos,a.b_le⟩ else a
private lemma thinMap44 (a:Slot) (b:Hy ℝ):
   a.thin b= Lift.map₂ thinStamp44 a b:=by
 obtain ⟨j,x,y,u,v⟩:=pair_rep_hy a b
 have w:=Lift.rep_map₂ thinStamp44 u v
 apply Slot.ext
 · rw [Slot.thin_I]
   apply ((Lift.rep_map Stamp.toBand u).eq_iff (Lift.rep_map Stamp.toBand w)).mpr
   exact Filter.Eventually.of_forall fun i=> by unfold thinStamp44; split<;> rfl
 · have t:=tr_and _ _ _ _ (plt (pz j) v) (ple v (po j))
   unfold Slot.thin
   split
   · rename_i h
     rw [Slot.t_mk]
     apply ((pm v (Lift.rep_map Stamp.t u)).eq_iff (Lift.rep_map Stamp.t w)).mpr
     exact (t.mp h).mono fun i hi=> by simp [thinStamp44,hi]
   · rename_i h
     apply ((Lift.rep_map Stamp.t u).eq_iff (Lift.rep_map Stamp.t w)).mpr
     exact ((tr_not _ _ t).mp h).mono fun i hi=> by simp [thinStamp44,hi]
private lemma stair_thin44:Legal Slot.thin:=by
 rw [show Slot.thin= Lift.map₂ thinStamp44 from funext fun a=> funext (thinMap44 a)]
 exact legal_fun fun _ _ v=> plot_fun fun _ q _ y=> Lift.plot_map₂ thinStamp44 (v.reindex q) y
set_option maxHeartbeats 1200000 in
lemma legal_suffixY:Legal z.suffixY:=by
 refine legal_fun fun _ _ h=> plot_fun fun _ i _ y=>
  plot_fun fun _ j _ u=> plot_fun fun _ k _ v=> ?_
 have S:=((h.reindex i).reindex j).reindex k
 have T:=(stair_thin44.map S).app v
 have P:=(y.reindex j).reindex k
 have M:=u.reindex k
 exact ((Hom.legal_ker.map (((z.legal_Y.map S).app P).app M)).app
  (((z.legal_Y.map T).app P).app M)).app ((((z.legal_resY.map S).app T).app P).app M)
end Station
end OAI.NumberTheory.RankCircuits.Square
end
end
section
noncomputable section
open scoped Classical
namespace OAI.NumberTheory.EllipticRank.Apex
namespace Burke
structure Patch (I:Type) (l m n:ℕ) where
 x:Fin l→ Fin n→ I
 y:Fin l→ Fin m→ I
 ix {i j i' j'}:x i j= x i' j'→ i=i'∧ j=j'
 iy {i k i' k'}:y i k= y i' k'→ i=i'∧ k=k'
 ne (i j r k):x i j≠ y r k
namespace Patch
variable {I:Type} {l m n:ℕ} (P:Patch I l m n)
def win (z:State I):ℕ:=bonus (fun i j=> z (P.x i j)) (fun i k=> z (P.y i k))
theorem win_mono:Monotone P.win:=
 fun _ _ h=> bonus_mono (fun _ _=> h _) (fun _ _=> h _)
abbrev World (I:Type) (l m n:ℕ):=I⊕ (Fin l⊕ Fin m⊕ Fin n)
def first:Strip (World I l m n) l m where
 v:=Sum.inr∘ Sum.inl
 h:=Sum.inr∘ Sum.inr∘ Sum.inl
 bulk i:=Sum.inl∘ P.y i
 iv:=by simp [Function.Injective]
 ih:=by simp [Function.Injective]
 ib e:=P.iy (Sum.inl.inj e)
 vh:=by simp
 bv:=by simp
 bh:=by simp
def last:Strip (World I l m n) l n where
 v:=Sum.inr∘ Sum.inl
 h:=Sum.inr∘ Sum.inr∘ Sum.inr
 bulk i:=Sum.inl∘ P.x i
 iv:=by simp [Function.Injective]
 ih:=by simp [Function.Injective]
 ib e:=P.ix (Sum.inl.inj e)
 vh:=by simp
 bv:=by simp
 bh:=by simp
variable (z:State (World I l m n))
def middle:=P.first.flow .rain z
def season:=P.last.flow .drain (P.middle z)
theorem middle_h (j):P.middle z (P.last.h j)= z (P.last.h j):=
 P.first.outside .rain _ (by simp [last,first]) (by simp [last,first])
  (by simp [last,first])
theorem middle_x (i j):P.middle z (P.last.bulk i j)= z (P.last.bulk i j):=
 P.first.outside .rain _ (by simp [last,first]) (by simp [last,first])
  (by simp [last,first,P.ne])
def colors:Colors (fun i j=> z (P.last.bulk i j)) (fun i k=> z (P.first.bulk i k)) where
 before:=P.first.level .rain 0 z
 after:=P.last.level .drain (P.first.level .rain 0 z (Fin.last m) 0) (P.middle z)
 mid i:=by
  induction i using Fin.induction with
  | zero=> rfl
  | succ i ih=>
   rw [Strip.level_succ,Strip.level_succ,ih]
   rfl
 origin:=rfl
 bStep i k:=P.first.rain k i 0 z
 aStep i j:=by rw [Strip.drain,middle_x]
 bDown k:=by rw [Fin.antitone_iff_succ_le]; intro; rw [Strip.level_succ]; omega
 aDown k:=by rw [Fin.antitone_iff_succ_le]; intro; rw [Strip.level_succ]; omega
 bNext i:=by rw [Fin.monotone_iff_le_succ]; intro; rw [Strip.level_next]; simp [Strip.δ]
 aNext i:=by rw [Fin.antitone_iff_succ_le]; intro; rw [Strip.level_next]; simp [Strip.δ]
def drops:= ∑ k,(z (P.first.h k):ℝ)
def drains:= ∑ j,(z (P.last.h j):ℝ)
def exit:= ∑ i,(P.season z (P.last.v i):ℝ)
theorem gather:
  (∑ i, ∑ j,(z (P.last.bulk i j):ℝ))≤ P.win (z∘ Sum.inl)+
   max (P.drains z+ P.exit z- P.drops z) 0* n:=by
 have base: -((P.colors z).bot:ℝ)= P.drains z+ P.exit z- P.drops z:=by
  simp only [Colors.bot,colors]
  rw [Strip.last_base,Strip.last_top,Strip.last_top]
  simp_rw [middle_h]
  simp [Strip.δ,drains,drops,exit,season]
  ring
 have earn:=(P.colors z).earned
 rw [←base, ← Int.cast_neg, ←Int.cast_zero (R:=ℝ), ←Int.cast_max,
  show max (-(P.colors z).bot) 0= ((-(P.colors z).bot).toNat:ℤ) by simp]
 exact_mod_cast earn
end Patch
end Burke
end OAI.NumberTheory.EllipticRank.Apex
end
end
noncomputable section
open OAI_S2Pin.NumberTheory.RankCircuits.Growth renaming AlmostLE → plg, Much → pmg
section
namespace OAI.NumberTheory.RankCircuits.Assembly
open Filter Real
open NSA Growth
open scoped Topology
open Param St
variable {g:Scale} {A:Arena g} {V:A.Obj} {F:Type*}
namespace Bench
variable (B:Bench V F)
def Deal (X:V.Pt) (d c:ℝ):=
 ∃ f,B.test f∧ Capped ((B.pt f).d₁ X) d∧ Capped (B.cost f) c
def bids (X:V.Pt) (radius:ℝ):Set ℝ:=
 {c | ∃ d< radius,B.Deal X d c}
def Spreads:=
 ∀ f h,B.test f→ B.test h→ ∀ t∈ Set.Icc (0:ℝ) 1,
  ∃ j,B.test j∧ B.pt j= (B.pt f).seg (B.pt h) (g.ofReal t)∧
   (plg 2 (B.cost j) ((g.ofReal (1-t))* B.cost f+ g.ofReal t* B.cost h))
variable {B} {X Y Z:V.Pt} {d c:ℝ}
lemma Floor.deal (h:B.Floor) (k:B.Deal X d c):0≤ c:=by
 obtain ⟨f,hf,_,hc⟩:=k
 exact (hc.down (h _ hf)).nonneg
lemma Deal.nonneg (h:B.Deal X d c):0≤ d:=by
 obtain ⟨f,_,k,_⟩:=h
 exact (k.down (AlmostLE.of_le (add_nonneg ((B.pt f).owe_nonneg X 0) (X.owe_nonneg (B.pt f) 0)))).nonneg
lemma Deal.mono (h:B.Deal X d c) {d' c' :ℝ} (hd:d≤ d') (hc:c≤ c'):
  B.Deal X d' c' :=by
 obtain ⟨f,hf,k,l⟩:=h
 exact ⟨f,hf,k.mono hd,l.mono hc⟩
lemma Floor.bounded (h:B.Floor) (X radius):BddBelow (B.bids X radius):=
 ⟨0,by rintro c ⟨_,_,k⟩; exact h.deal k⟩
end Bench
structure Low (r:ℝ) (W:Param→ V.Pt) (B:Bench V F):Prop where
 m:(Grow 2 V.mass 1)
 sheet:Sheet r W
 floor:B.Floor
 spread:B.Spreads
 witness: ∃ (p₀:Param) (C:ℝ→ ℝ), ∀ q k R,0< k→ 0< R→
  B.Deal (W q)
   (R+ ρ r p₀ q^ 2/ k)
   (C (J r q)* (1+k/R))
namespace Low
variable {r:ℝ} {W:Param→ V.Pt} {B:Bench V F}
lemma bids (s:Low r W B) (q) {e:ℝ} (he:0< e):
  (B.bids (W q) e).Nonempty:=by
 obtain ⟨p,C,h⟩:=s.witness
 have u:0< (2*ρ r p q^2+ 1)/e:=by positivity
 refine ⟨_,_,?_,h q _ (e/2) u (by positivity)⟩
 rw [←lt_sub_iff_add_lt',div_lt_iff₀ u]
 field_simp
 nlinarith
lemma near (s:Low r W B) {p q} {X Y:V.Pt} {d e t:ℝ}
  (x:Capped (X.d₁ (W p)) d) (y:Capped (Y.d₁ (W q)) e)
  (ht:0≤ t) (ht' :t≤ 1):
  Capped ((X.seg Y (g.ofReal t)).d₁ (W (p.chord q t))) ((1-t)*d+ t*e):=by
 let Z:=(W p).seg (W q) (g.ofReal t)
 let P:=W (p.chord q t)
 have a:(pmg 2 (Z.d P) 1):=s.sheet.chord _ _ ht ht'
 apply ((x.scale (sub_nonneg.mpr ht')).add (y.scale ht)).down
 change (plg 2 _ (g.ofReal (1-t)* _+ g.ofReal t* _))
 rw [cast_sub,cast_one]
 have l:0≤ g.ofReal t:=by rwa [←cast_zero g,cast_le]
 have i:g.ofReal t≤ 1:=by rwa [←cast_one g,cast_le]
 have u:Grow 2 V.mass.sqrt 1:=by
  obtain ⟨nn,sq⟩:=V.mass.sqrt_props
  have g:Grow 2 (max V.mass 0) 1:=by
   rcases le_total V.mass 0 with e|e
   · rw [max_eq_right e];exact Grow.zero _
   rw [max_eq_left e];exact s.m
  refine Grow.trans (Grow.of_abs_le ?_) (g.add (Grow.refl 1))
  rw [abs_of_nonneg nn,←sq]
  exact (show V.mass.sqrt≤V.mass.sqrt^2+1 by nlinarith [sq_nonneg (V.mass.sqrt-1)]).trans (le_abs_self _)
 have b:pmg 2 (Z.d₁ P) 1:=
  Grow.trans_much (Grow.of_abs_le ((abs_of_nonneg
   (add_nonneg (Z.owe_nonneg P 0) (P.owe_nonneg Z 0))).le.trans
   ((Z.d₁_le_d P).trans (le_abs_self _)))) (Much.mul_bounded a u)
 apply AlmostLE.trans _ (AlmostLE.of_le (X.d₁_seg (W p) Y (W q) l i))
 let R:=X.seg Y (g.ofReal t)
 have p0:plg 2 (Z.d₁ P) 0:=by
  have h:=Capped.tiny b
  change plg 2 _ (g.ofReal 0) at h
  rwa [cast_zero] at h
 have m:=AlmostLE.add (AlmostLE.refl (R.d₁ Z)) p0
 rw [add_zero] at m
 exact AlmostLE.trans (AlmostLE.of_le (R.d₁_triangle Z P)) m
lemma chord (s:Low r W B) {p q} {d e c a t:ℝ}
  (x:B.Deal (W p) d c) (y:B.Deal (W q) e a)
  (ht:0≤ t) (ht' :t≤ 1):
  B.Deal (W (p.chord q t)) ((1-t)*d+ t*e) ((1-t)*c+ t*a):=by
 obtain ⟨f,hf,df,cf⟩:=x
 obtain ⟨j,hj,dj,cj⟩:=y
 obtain ⟨z,hz,k,l⟩:=s.spread f j hf hj t ⟨ht,ht'⟩
 exact ⟨z,hz,by rw [k]; exact s.near df dj ht ht',
  ((cf.scale (sub_nonneg.mpr ht')).add (cj.scale ht)).down l⟩
private lemma tri (s:Low r W B) (p q a):ρ r p a≤ ρ r p q+ ρ r q a:=by
 exact ((s.sheet p a).le ((s.sheet p q).add (s.sheet q a))).mpr
  (AlmostLE.of_le ((W p).d_triangle (W q) (W a)))
private lemma far (s:Low r W B) (p q:Param)
   (h: ∀ t,J r (p.chord q t)= J r p):
   ∃ a b:ℝ, ∀ n≥ (1:ℝ),
    B.Deal (W (p.chord q (n^3))) (a*n^2) (b*n^2):=by
 obtain ⟨p₀,C,w⟩:=s.witness
 let K:=ρ r p₀ p+ ρ r p q
 refine ⟨1+K^2,2*|C (J r p)|,fun n hn=> ?_⟩
 have pn:0<n:=zero_lt_one.trans_le hn
 apply (w _ (n^4) (n^2) (by positivity) (by positivity)).mono
 · have d:ρ r p₀ (p.chord q (n^3))≤ n^3*K:=by
    apply (s.tri _ p _).trans
    have l:=ρ_chord r p q 0 (n^3)
    rw [chord_zero,sub_zero,abs_of_pos (by positivity)] at l
    rw [l]
    (simp only [K] at*; nlinarith [one_le_pow₀ (n:=3) hn,ρ_nonneg r p₀ p])
   have j:=pow_le_pow_left₀ (ρ_nonneg ..) d 2
   rw [← le_sub_iff_add_le',div_le_iff₀ (by positivity)]
   exact j.trans (by apply le_of_eq;ring)
 · rw [h,show n^4/n^2= n^2 by field_simp]
   have g:=one_le_pow₀ (n:=2) hn
   exact (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)).trans (by
    nlinarith [mul_le_mul_of_nonneg_right g (abs_nonneg (C (J r p)))])
lemma relay (s:Low r W B) (p q:Param) (h: ∀ t,J r (p.chord q t)= J r p)
  {c e:ℝ} (hp:c∈ B.bids (W p) e) {δ:ℝ} (hδ:0< δ):
  c+δ∈ B.bids (W q) e:=by
 obtain ⟨a,b,u⟩:=s.far p q h
 obtain ⟨d,hd,k⟩:=hp
 obtain ⟨n,hn,ha,hb⟩: ∃ n≥ (1:ℝ),a/n< e-d∧ b/n< δ:=by
  obtain ⟨n,hn⟩:=exists_gt (max 1 (max (a/(e-d)) (b/δ)))
  obtain ⟨p,i⟩:=max_lt_iff.mp hn
  obtain ⟨x,y⟩:=max_lt_iff.mp i
  have k:=zero_lt_one.trans p
  exact ⟨n,p.le,(div_lt_iff₀ k).mpr (by rw [mul_comm];exact (div_lt_iff₀ (sub_pos.mpr hd)).mp x),
    (div_lt_iff₀ k).mpr (by rw [mul_comm];exact (div_lt_iff₀ hδ).mp y)⟩
 have np:=zero_lt_one.trans_le hn
 have m:=s.chord k (u n hn) (t:=(n^3)⁻¹) (by positivity)
  (inv_le_one_of_one_le₀ (one_le_pow₀ hn))
 have j:=chord_chord p q 0 (n^3) ((n^3)⁻¹)
 rw [chord_zero,mul_zero,zero_add,inv_mul_cancel₀ (by positivity),chord_one] at j
 have alg (d a:ℝ) (hd:0≤ d):(1-(n^3)⁻¹)*d+ (n^3)⁻¹*(a*n^2)≤ d+a/n:=by
  rw [show (n^3)⁻¹*(a*n^2)= a/n by field_simp]
  exact add_le_add (mul_le_of_le_one_left hd (sub_le_self _ (by positivity))) le_rfl
 rw [j] at m
 exact ⟨d+a/n,by nlinarith,m.mono (alg _ _ k.nonneg) ((alg _ _ (s.floor.deal k)).trans (by nlinarith))⟩
theorem jam (s:Low r W B) (p q:Param) (h: ∀ t,J r (p.chord q t)= J r p)
  {e:ℝ} (he:0< e):
  ∃ f j,B.test f∧ B.test j∧
    Capped ((B.pt f).d₁ (W p)) e∧ Capped ((B.pt j).d₁ (W q)) e∧
    (Grow 2 (B.cost f) 1)∧ (Grow 2 (B.cost j) 1)∧
    ∀ z,B.test z→ B.pt z= (B.pt f).seg (B.pt j) (1/2)→
     B.cost f+ B.cost j≤ 2*B.cost z+ g.ofReal e:=by
 let m:=p.chord q (1/2)
 let S:=B.bids (W m) e
 obtain ⟨c,hc,l⟩:=exists_lt_of_csInf_lt
  (s.bids m he) (show sInf S< sInf S+ e/8 by nlinarith)
 have k (u):c+e/8∈ B.bids (W (p.chord q u)) e:=
  s.relay m _ (by intro; unfold m; rw [chord_chord,h,h]) hc (by nlinarith)
 have kp:=k 0
 have kq:=k 1
 rw [chord_zero] at kp
 rw [chord_one] at kq
 obtain ⟨a,ha,f,hf,df,cf⟩:=kp
 obtain ⟨b,hb,j,hj,dj,cj⟩:=kq
 have fin {x:g.R} {a:ℝ} (l:plg 2 0 x) (r:Capped x a):Grow 2 x 1:=by
  rcases le_total x 0 with e|e
  · have u:pmg 2 (max (0-x) 0) 1:=l
    apply Grow.trans _ u.grow
    apply Grow.of_abs_le
    rw [abs_of_nonpos e]
    exact (by simpa using (le_max_left (0-x) 0).trans (le_abs_self _))
  have u:pmg 2 (max (x-g.ofReal a) 0) 1:=r
  refine Grow.trans (Grow.of_abs_le ?_) (u.grow.add (HasSt.ofReal g a).bdd)
  rw [abs_of_nonneg e]
  exact (show x≤ max (x-g.ofReal a) 0+g.ofReal a from
    sub_le_iff_le_add.mp (le_max_left ..)).trans (le_abs_self _)
 have ff:=fin (s.floor f hf) cf
 have fj:=fin (s.floor j hj) cj
 refine ⟨_,_,hf,hj,df.mono ha.le,dj.mono hb.le,ff,fj, ?_⟩
 intro z hz mid
 by_contra! save
 have ep:0< g.ofReal e:=by rwa [←cast_zero g,cast_lt]
 have fz:Grow 2 (B.cost z) 1:=by
  have j:=AlmostLE.add (s.floor z hz) (AlmostLE.refl (B.cost z))
  rw [zero_add,←two_mul] at j
  exact fin (s.floor z hz) ((cf.add cj).down (AlmostLE.trans j (AlmostLE.of_le (by linarith only [save,ep]))))
 have near:=s.near df dj (t:=1/2) (by nlinarith) (by nlinarith)
 have j2:g.ofReal 2= 2:=cast_ofNat ..
 rw [cast_div,cast_one,j2,←mid] at near
 have deal:sts (B.cost z)∈ S:=⟨_,by nlinarith,z,hz,near,.st (has_sts fz)⟩
 have lim:sInf S≤ sts (B.cost z):=csInf_le (s.floor.bounded ..) deal
 have h' :2*sts (B.cost z)+e≤ sts (B.cost f)+ sts (B.cost j):=by
  exact ((((HasSt.ofNat 2).mul (has_sts fz)).add (HasSt.ofReal g e)).le
    ((has_sts ff).add (has_sts fj))).mpr (AlmostLE.of_le save.le)
 nlinarith [cf.back (has_sts ff),cj.back (has_sts fj)]
end Low
end OAI.NumberTheory.RankCircuits.Assembly
end
end
noncomputable section
open OAI_S2Pin.NumberTheory.RankCircuits.Growth renaming AlmostLE → plg
section
namespace OAI.NumberTheory.RankCircuits.Assembly
open Filter Real
open NSA Growth
open scoped Topology
namespace Bench
open Param St
variable {g:Scale} {A:Arena g} {V:A.Obj} {F:Type*}
def Seeds (B:Bench V F) (room:F→ Prop) (Y:V.Pt):Prop:=
 ∀ e:ℝ,0< e→ ∃ z k,room z∧ Capped (B.cost z) e∧
  0< k∧ Capped (((B.pt z).grab Y (g.ofReal k)).d Y) e
def Trade (B:Bench V F) (room:F→ Prop) (X Y:V.Pt):Prop:=
 ∀ (k e:ℝ),0< k→ 0< e→
  ∃ u:V.Pt→ V.Pt,Capped ((u X).gap Y (2*g.ofReal k)) e∧
  (∀ P Q,(u P).d (u Q)= P.d Q)∧
  ∀ f z,B.test f→ room z→ ∃ w,B.test w∧
   (plg 2 (B.cost w) (B.cost f+ B.cost z+ g.ofReal e))∧
   Capped ((B.pt w).d ((B.pt z).grab (u (B.pt f)) (g.ofReal k))) e
variable {B:Bench V F} {room:F→ Prop} {X Y:V.Pt}
theorem trade_step (P Q T:V.Pt) {k e:ℝ} (hk:0< k) (he:0< e)
  (gap:Capped (P.gap Q (2*g.ofReal k)) (e^2/(2*k))):
  Capped ((T.grab P (g.ofReal k)).d (T.grab Q (g.ofReal k))) e:=by
 have kk:0≤ g.ofReal k:=by rw [←cast_zero g,cast_le];exact hk.le
 let x:=(T.grab P (g.ofReal k)).d (T.grab Q (g.ofReal k))
 have g' :=gap.mul ((show HasSt (2:g.R) 2 from HasSt.ofNat 2).mul (.ofReal g k)) (by positivity)
 have h:Capped (x^2) (e^2):=
  (g'.mono (by apply le_of_eq;field_simp)).down (AlmostLE.of_le (P.d_grab_gap Q T _ kk))
 exact Capped.root he.le h
private theorem chain {P Q R:V.Pt} {a b:ℝ}
  (p:Capped (P.d Q) a) (q:Capped (Q.d R) b):Capped (P.d R) (a+b):=
 (p.add q).down (AlmostLE.of_le (P.d_triangle Q R))
theorem Trade.reach (t:B.Trade room X Y) (y:B.Seeds room Y) {D H:ℝ}
   (x:B.Reach X D H):B.Reach Y D H:=by
 intro r hr
 let e:=r/4
 have he:0< e:=by (simp only [e] at*; nlinarith)
 obtain ⟨z,k,hz,cz,hk,j⟩:=y e he
 obtain ⟨f,hf,d,cf⟩:=x e he
 obtain ⟨u,p,iso,a⟩:=t k (min e (e^2/(2*k))) hk (by positivity)
 obtain ⟨w,hw,cw,l⟩:=a f z hf hz
 refine ⟨w,hw,?_,?_⟩
 · rw [← iso] at d
   have b:=d.down (AlmostLE.of_le ((u (B.pt f)).d_grab (u X) (B.pt z) (g.ofReal k)))
   exact (chain (chain l b) (chain (trade_step _ _ _ hk he (p.mono (min_le_right ..))) j)).mono
    (by have v:=min_le_left e (e^2/(2*k));unfold e at*;linarith)
 · exact (((cf.add cz).add (Capped.refl _)).down cw).mono (by have v:=min_le_left e (e^2/(2*k));unfold e at*;linarith)
theorem rescue (u:X.UI Y) {e:ℝ} (he:0< e) (T:V.Pt) (h:Capped (T.d X) (e/8)):
   ∃ k> (0:ℝ),Capped ((T.grab Y (g.ofReal k)).d Y) e:=by
 change (plg 2 _ (g.ofReal _)) at h
 rw [St.cast_div] at h
 have e8:g.ofReal 8= 8:=St.cast_ofNat _ _
 rw [e8] at h
 have pe:0< g.ofReal e:=by rwa [←cast_zero g,cast_lt]
 have i:T.d X≤ g.ofReal e/ 4:=by
   by_contra! bad
   have d:HasSt (g.ofReal e/ 8) (e/8):=(HasSt.ofReal g e).div (HasSt.ofNat 8) (by norm_num)
   have q:HasSt (g.ofReal e/ 4) (e/4):=(HasSt.ofReal g e).div (HasSt.ofNat 4) (by norm_num)
   exact ((d.lt q).mp (by linarith)) (AlmostLE.trans (AlmostLE.of_le bad.le) h)
 have r:0< g.ofReal e/ 4:=by positivity
 have m:Grow 2 1 (g.ofReal e/4):=by
   have d:HasSt (g.ofReal e/4) (e/4):=(HasSt.ofReal g e).div (HasSt.ofNat 4) (by norm_num)
   have a:=(d.inv (by positivity)).bdd
   have b:=(Grow.refl (g.ofReal e/4)).mul a
   rwa [mul_inv_cancel₀ r.ne',mul_one] at b
 obtain ⟨a,ha,fa,ta⟩:=u.pos.cut r m
 obtain ⟨b,hb,fb,tb⟩:=u.neg.cut r m
 obtain ⟨k,hk⟩:=bdd_by_real (((Grow.refl (g:=(2:g.R)) 1).add fa).add fb)
 change _≤ g.ofReal k at hk
 have le:1+a+b≤ g.ofReal k:=(le_abs_self _).trans hk
 have pk:0< g.ofReal k:=by linarith
 refine ⟨k,?_,AlmostLE.of_le ?_⟩
 · rwa [←cast_zero g,cast_lt] at pk
 change _≤ g.ofReal e
 have p:T.tail Y (-g.ofReal k)≤ g.ofReal e/ 2:=by
   have l:X.tail Y (-g.ofReal k)≤ _:=X.tail_mono Y X Y le_rfl le_rfl (by nlinarith:_≤ -a)
   linarith [(le_abs_self _).trans (T.abs_tail_sub Y X Y (-g.ofReal k)),Y.d_self]
 have q:Y.tail T (-g.ofReal k)≤ g.ofReal e/ 2:=by
   have l:Y.tail X (-g.ofReal k)≤ _:=Y.tail_mono X Y X le_rfl le_rfl (by nlinarith:_≤ -b)
   linarith [(le_abs_self _).trans (Y.abs_tail_sub T Y X (-g.ofReal k)),Y.d_self]
 have j:=sq_le_sq₀ (T.tail_nonneg Y (-g.ofReal k)) (by positivity:0≤ g.ofReal e/2)
 have l:=sq_le_sq₀ (Y.tail_nonneg T (-g.ofReal k)) (by positivity:0≤ g.ofReal e/2)
 nlinarith [T.miss_grab Y _ pk.le,j.mpr p,l.mpr q]
theorem seeds {W:Param→ V.Pt} {r a:ℝ} (ui: ∀ p q,(W p).UI (W q))
  (recov: ∀ p:Param,p.θ= a→ { B with test:=room }.Recovery (W p) (J r p))
  (q):B.Seeds room (W q):=by
 intro e he
 obtain ⟨p,hp,low⟩:=exists_cheap r a (by nlinarith:0< e/2)
 obtain ⟨z,hz,d,c⟩:=recov p hp (e/8) (by nlinarith)
 rw [zero_add] at d
 obtain ⟨k,hk,kd⟩:=rescue (ui p q) he _ d
 exact ⟨z,k,hz,c.mono (by nlinarith),hk,kd⟩
theorem relay {W:ℝ→ Param→ V.Pt} {r:ℝ} (ui: ∀ a p q,(W a p).UI (W a q))
  (recov: ∀ p:Param,{ B with test:=room }.Recovery (W p.θ p) (J r p))
  (t: ∀ a q,B.Trade room (W 0 q) (W a q)∧ B.Trade room (W a q) (W 0 q))
  (a q D H):B.Reach (W 0 q) D H↔ B.Reach (W a q) D H:=by
 have s (b):B.Seeds room (W b q):=
  seeds (a:=b) (r:=r) (ui b) (by rintro p rfl; exact recov p) q
 exact ⟨(t a q).1.reach (s a),(t a q).2.reach (s 0)⟩
end Bench
end OAI.NumberTheory.RankCircuits.Assembly
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square
open NSA HX Growth
variable {G:Scale} {κC:HX.Sig G} {C:HX G κC} {X:C.Obj} {s:Slot} {P:RadialView X} {k:G.R}
namespace RadialView.Sized
variable (p:P.Sized s k) {x y:(fixed ℝ)} {U:X.Sub}
private lemma rise44 {u v:Hy ℝ} (n:0≤u) (e:u≤v):Grow 2 u v:=
 Grow.of_abs_le ((abs_of_nonneg n).le.trans (e.trans (le_abs_self _)))
private lemma res44 {u:Hy ℝ} (n:0≤u) (l:G.Mod u):Grow 2 (G.res u).val u:=by
 by_cases t:G.Tiny u
 · rw [B35.resTiny t,Scale.R.val_zero]
   exact rise44 le_rfl n
 have p:0<u:=lt_of_le_of_ne n fun h=>t (by rw [←h];exact G.tiny_zero)
 have k:=(Scale.Tiny.mul_mod (Scale.res_approx l) (B36.inv t p)).mul_mod (B35.twoMod G)
 have a:=Much.abs_lt k
 rw [abs_one] at a
 have e:=(abs_lt.mp a).1
 rw [mul_right_comm,← div_eq_mul_inv,lt_div_iff₀ p] at e
 exact (rise44 (B36.pos l n) (show (G.res u).val≤u+u by linarith only [e,p])).trans
   ((Grow.refl u).add (Grow.refl u))
include p
theorem dim_density (m:s.Mod G) (c:s.Cell x y) (h:U≤ (P.slice x y).range):
  (Grow 2 U.dim.val (s.muOn x y)):=by
 have d:U.dim≤ k* G.res (s.muOn x y):=by rw [← p.rank c]; exact Obj.Sub.dim_mono h
 have e:=Scale.R.val_le.mpr d
 rw [Scale.R.val_mul] at e
 have r:=p.klim.mul (res44 (s.muOn_nonneg c.2.1) (Slot.mm36 m x y))
 rw [one_mul] at r
 exact (rise44 (by simpa only [Scale.R.val_zero] using Scale.R.val_le.mpr U.dim_nonneg) e).trans r
theorem len_density (m:s.Mod G) (c:s.Cell x y) (U:X.Sub):
  (Grow 2 ((P.lenUp U y).val- (P.lenUp U x).val) (s.muOn x y)):=by
 rw [←Scale.R.val_sub,p.len_increment U c.2.1]
 exact p.dim_density m c (P.gain_range U x y)
theorem hl_density (m:s.Mod G) (hs:s.InRange G) (c:s.Cell x y) (U:X.Sub):
  (Grow 2 ((P.hlUp s U y).val- (P.hlUp s U x).val) (s.nu* (s.muOn x y/ s.mu))):=by
 rw [←Scale.R.val_sub,p.hl_increment U c.2.1]
 let D:=P.gain U x y
 have e:=Scale.R.val_le.mpr (p.hl_le hs D)
 rw [Scale.R.val_mul] at e
 refine (rise44 (by simpa only [Scale.R.val_zero] using Scale.R.val_le.mpr (p.hl_nonneg D)) e).trans ?_
 have z:=(res44 (inv_nonneg.mpr s.a_pos.le) m.2.1).mul (p.dim_density m c (P.gain_range U x y))
 refine z.trans ?_
 have h:=(div_le_iff₀ s.b_pos).mp s.nu_bounds.1
 have a:s.a⁻¹*s.mu≤ s.nu+s.nu:=by
  rw [inv_mul_eq_div]
  apply (div_le_iff₀ s.a_pos).mpr
  exact h.trans ((mul_le_mul_of_nonneg_left s.b_le s.nu_pos.le).trans_eq (by ring))
 have v:=(rise44 (mul_nonneg (inv_nonneg.mpr s.a_pos.le) s.mu_pos.le) a).trans
  ((Grow.refl s.nu).add (Grow.refl s.nu))
 simpa only [mul_assoc,mul_div_cancel₀ _ s.mu_pos.ne'] using
  v.mul (Grow.refl (s.muOn x y/s.mu))
theorem clip (x:(fixed ℝ)):P (s.clip x)= P x:=by
 unfold Slot.clip
 rw [← p.comp,p.right,HX.Hom.id_comp]
 rcases le_total s.a x with l|l
 · rw [max_eq_right l]
 · have e:=p.comp s.a x
   rw [min_eq_right l,p.left] at e
   rw [max_eq_left l,p.left,← e]
   exact Hom.ext fun _=>by simp
set_option synthInstance.maxSize 2048 in
theorem len_mass (good:s.Good G) (U:X.Sub) {E:(fixed ℝ)} (e:0< E) (m:G.Mod E⁻¹):
  s.AsMass G (fun x=> (P.lenUp U x).val) s.mu E:=by
 have lp:Legal P:=p.legal
 refine Slot.AsMass.of_monotone (f:=P.lenUp U) s.mu_pos (Slot.miMu37 good) e m good (Slot.mu35 good.1)
  (by intro x; rw [lenUp,p.clip]; rfl) (p.lenUp_mono U) ?_ (((legal_lenUp.app (legal_all X)).app lp).app (legal_all U))
 intro x y c
 rw [mul_div_cancel₀ _ s.mu_pos.ne']
 exact p.len_density good.1 c U
theorem hl_mass (good:s.Good G) (hs:s.InRange G) (U:X.Sub)
  {E:(fixed ℝ)} (e:0< E) (m:G.Mod E⁻¹):
  s.AsMass G (fun x=> (P.hlUp s U x).val) s.nu E:=by
 have lp:Legal P:=p.legal
 refine Slot.AsMass.of_monotone (f:=P.hlUp s U) s.nu_pos (Slot.miNu37 good) e m good (Slot.nu35 good.1)
  (by intro x; rw [hlUp,p.clip]; rfl) (p.hlUp_mono U) ?_ ((((legal_hlUp.app (legal_all X)).app lp).app (legal_all s)).app (legal_all U))
 intro x y c
 exact p.hl_density good.1 hs c U
end RadialView.Sized
end OAI.NumberTheory.RankCircuits.Square
end
end
section
noncomputable section
open scoped Classical
namespace OAI.NumberTheory.EllipticRank.Apex
namespace Burke
open Die Finset
variable {l m n:ℕ} {I:Type}
structure Wet (l m n:ℕ) (a b q:ℝ):Prop where
 q_pos:0< q
 q_le:q≤ 1/10
 n_pos:0< n
 plenty:n≤ q^2* (l:ℝ)
 high:1/q≤ a
 b_pos:0< b
 reach:(l:ℝ)* (a+b)≤ m*b
structure Sky (l m n:ℕ) where
 a:ℝ
 b:ℝ
 q:ℝ
 wet:Wet l m n a b q
namespace Sky
variable (s:Sky l m n)
def C:=(1+s.q)*s.a
def D:=s.C*s.b/(1+s.C+s.b)
def U:=(1+s.C)/s.q
theorem rates:
   0< s.C∧ 0< s.D∧ 0< s.U∧
   ratio s.D= ratio s.C* ratio s.b∧
   ratio s.a= ratio s.C* ratio s.U:=by
 obtain ⟨qp,ql,_,_,ha,bp,_⟩:=s.wet
 have ap:0< s.a:=by exact lt_of_lt_of_le (by positivity) ha
 have cp:0< s.C:=by unfold C; positivity
 have dp:0< s.D:=by unfold D; positivity
 have up:0< s.U:=by
   unfold U; positivity
 simp only [ratio,max_eq_left cp.le,max_eq_left dp.le,max_eq_left bp.le,
   max_eq_left ap.le,max_eq_left up.le]
 refine ⟨cp,dp,up,?_,?_⟩
 · field_simp
   unfold D; field_simp; ring
 · field_simp
   unfold U; field_simp; unfold C; ring
def md:=m* s.D
def lc:=l* s.C
def slopeD:=1/ (s.q* s.md)
def slopeC:=1/ (s.q* s.lc)
def loss:=8* s.q* l* s.a
include s in
theorem counts:0< (l:ℝ)∧ 0< (m:ℝ):=by
 obtain ⟨q,_,np,h,ha,bp,reach⟩:=s.wet
 have lp:0< (l:ℝ):=by
  by_contra! hn
  have:=mul_nonpos_of_nonneg_of_nonpos (sq_nonneg s.q) hn
  exact (show 0< (n:ℝ) by exact_mod_cast np).not_ge (h.trans this)
 have ap:0< s.a:=lt_of_lt_of_le (by positivity) ha
 exact ⟨lp,pos_of_mul_pos_left ((mul_pos lp (add_pos ap bp)).trans_le reach) bp.le⟩
theorem funding:(1+s.q)*s.lc≤ (1-s.q)*s.md+ s.loss:=by
 obtain ⟨q,ql,_,_,ha,bp,pay⟩:=s.wet
 have cp:=s.rates.1
 have w:1+s.C+s.b≤ (1+2*s.q)*(s.a+s.b):=by unfold C; linarith only [(div_le_iff₀ q).mp ha,mul_pos q bp]
 have h:s.lc≤ (1+2*s.q)*s.md:=by
  unfold lc md D
  rw [←mul_div_assoc,←mul_div_assoc,
   le_div_iff₀ (show 0< 1+s.C+s.b by positivity)]
  calc
   _≤ l*s.C*((1+2*s.q)*(s.a+s.b)):=by gcongr
   _≤ _:=by linarith only [mul_le_mul_of_nonneg_left pay (show 0≤ (1+2*s.q)*s.C by positivity)]
 have ap:0< s.a:=lt_of_lt_of_le (by positivity) ha
 have mdp:0≤ s.md:=mul_nonneg (Nat.cast_nonneg _) s.rates.2.1.le
 have hlow:(1-4*s.q)* s.lc≤ (1-s.q)* s.md:=by
  have hh:=mul_le_mul_of_nonneg_left h (show 0≤ 1-4*s.q by linarith only [ql])
  exact hh.trans (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (by nlinarith only [q,sq_nonneg s.q]) mdp)
 have e:s.lc≤ (11/10)*l*s.a:=by
  unfold lc C
  linarith only [mul_le_mul_of_nonneg_right ql (show 0≤ (l:ℝ)*s.a by positivity)]
 unfold loss
 linarith only [hlow,mul_le_mul_of_nonneg_left e q.le,show 0≤ s.q*l*s.a by positivity]
private theorem curve (a x:ℝ) (ha:0< a):x≤ a+ 1/a*x^2:=by
 field_simp
 nlinarith [sq_nonneg (x-a)]
theorem deficit (d u c:ℝ) (un:0≤ u):
  max (u+c-d) 0≤ u+ s.slopeC*(c-s.lc)^2+ s.slopeD*(d-s.md)^2+ s.loss:=by
 obtain ⟨cp,dp,_⟩:=s.rates
 obtain ⟨lp,mp⟩:=s.counts
 have qp:=s.wet.q_pos
 have ap:=lt_of_lt_of_le (by positivity) s.wet.high
 have dpos:0< s.md:=by unfold md; positivity
 have cpos:0< s.lc:=by unfold lc; positivity
 unfold slopeC slopeD
 refine max_le ?_ (by unfold loss; positivity)
 linarith only [curve (s.q*s.md) (-(d-s.md)) (by positivity),
  curve (s.q*s.lc) (c-s.lc) (by positivity),s.funding]
theorem mean_fee:
  n*s.U+ s.slopeC* (l*(s.C*(s.C+1)))+
   s.slopeD* (m*(s.D*(s.D+1)))+ s.loss≤ 20* s.q* l* s.a:=by
 obtain ⟨q,ql,_,_,_,bp,_⟩:=s.wet
 obtain ⟨cp,dp,_⟩:=s.rates
 obtain ⟨lp,mp⟩:=s.counts
 rw [show s.slopeC* (l*(s.C*(s.C+1)))= (s.C+1)/s.q by
    unfold slopeC lc; field_simp,
   show s.slopeD* (m*(s.D*(s.D+1)))= (s.D+1)/s.q by
    unfold slopeD md; field_simp]
 have d:s.D≤ s.C:=by unfold D; rw [div_le_iff₀ (by positivity)]; nlinarith
 have c:s.C+ 1≤ 2*s.a:=by have ha:=(div_le_iff₀ q).mp s.wet.high; have ap:0< s.a:=lt_of_lt_of_le (by positivity) s.wet.high; unfold C; linarith only [ha,mul_le_mul_of_nonneg_right ql ap.le]
 have u:n* s.U≤ 2*s.q*l*s.a:=by
  rw [U, ← mul_div_assoc,div_le_iff₀ q]
  calc
   _≤ (s.q^2*l)*(2*s.a):=by
    rw [add_comm 1 s.C]
    exact mul_le_mul s.wet.plenty c (by positivity) (by positivity)
   _= _:=by ring
 have ex:(s.C+1)/s.q≤ 2*s.q*l*s.a:=by
  rw [div_le_iff₀ q]
  have ap:0< s.a:=lt_of_lt_of_le (by positivity) s.wet.high
  have h₁:(1:ℝ)≤ n:=by exact_mod_cast s.wet.n_pos
  linarith only [c,mul_le_mul_of_nonneg_right (h₁.trans s.wet.plenty) ap.le]
 have h' :=div_le_div_of_nonneg_right (add_le_add d (le_refl (1:ℝ))) q.le
 have ap:0< s.a:=lt_of_lt_of_le (by positivity) s.wet.high
 unfold loss
 linarith only [h',u,ex,show 0≤ s.q*l*s.a by positivity]
def cumulus (A:I→ ℝ):Patch.World I l m n→ ℝ:=
 Sum.elim A (Sum.elim (fun _=> s.C) (Sum.elim (fun _=> s.D) (fun _=> s.U)))
end Sky
theorem iid_enlarge {I J:Type} [Fintype I] [Fintype J]
  (A:I→ ℝ) (B:J→ ℝ) {f:State I→ ℝ} {a:ℝ}
  (h:(iid A).Mean f a):
  (iid (Sum.elim A B)).Mean (fun z=> f (z∘ Sum.inl)) a:=by
 apply pull (Equiv.sumArrowEquivProdArrow I J ℕ) _ (h.fst (iid B))
 intro z
 simp only [iid,Die.pi,Die.pair,Fintype.prod_sum_type]
 rfl
namespace Patch
variable [Fintype I] (P:Patch I l m n)
theorem storm {A:I→ ℝ} (h: ∀ i,0≤ A i) (s:Sky l m n)
  (hx: ∀ i j,A (P.x i j)= s.a)
  (hy: ∀ i k,A (P.y i k)= s.b)
  {p:ℝ} (hp:(iid A).Mean (fun z=> (P.win z:ℝ)) p):
  (1-20*s.q)* l* n* s.a≤ p:=by
 let B:=s.cumulus A
 obtain ⟨cp,dp,up,dr,ur⟩:=s.rates
 have nn: ∀ i,0≤ B i:=by
  rintro (_|(_|(_|_)))
  · exact h _
  · exact cp.le
  · exact dp.le
  · exact up.le
 have stable:Stable B P.season:=by
  unfold season middle
  change Stable B (P.last.flow .drain∘ P.first.flow .rain)
  refine Stable.comp (A:=B) (f:=P.last.flow .drain) (g:=P.first.flow .rain)
    (P.last.stable .drain ?_) (P.first.stable .rain ?_)
  · intro i k; change ratio (A (P.x i k))= _
    rw [hx]; exact ur
  · intro i k; change ratio s.D= _* ratio (A (P.y i k))
    rw [hy]; exact dr
 have d:(iid B).Mean (fun z=> (P.drops z- s.md)^2) (m*(s.D*(s.D+1))):=by
  have t:=iid_second nn P.first.ih
  have e (j):B (P.first.h j)= s.D:=rfl
  simpa [e,drops,Sky.md] using t
 have u:(iid B).Mean P.drains (n*s.U):=by
  have e (j):B (P.last.h j)= s.U:=rfl
  unfold drains
  simpa [e] using iid_first nn P.last.h
 have c:(iid B).Mean (fun z=> (P.exit z- s.lc)^2) (l*(s.C*(s.C+1))):=by
  have t:=stable.mean
    (v:=fun z=> ((∑ i,(z (P.last.v i):ℝ))- ∑ i,B (P.last.v i))^2) (iid_second nn P.last.iv)
  have e (j):B (P.last.v j)= s.C:=rfl
  simpa [e,exit,Sky.lc] using t
 have w:(iid B).Mean (fun z=> (P.win (z∘ Sum.inl):ℝ)) p:=
  iid_enlarge (f:=fun z=> (P.win z:ℝ)) A _ hp
 have x:(iid B).Mean (fun z=> ∑ i, ∑ j,(z (P.last.bulk i j):ℝ)) (l*(n*s.a)):=by
  have e i j:B (P.last.bulk i j)= s.a:=hx i j
  simpa [e] using Mean.sum (fun i=> iid_first nn (P.last.bulk i))
 have fee:=((u.add (c.scale s.slopeC)).add (d.scale s.slopeD)).add
  (mean_const (iid B) s.loss)
 have cmp:=x.le (w.add (fee.scale n)) fun z=>
  (P.gather z).trans (by
    apply add_le_add le_rfl
    rw [mul_comm _ (n:ℝ)]
    exact mul_le_mul_of_nonneg_left
     (s.deficit _ _ _ (sum_nonneg fun _ _=> Nat.cast_nonneg _)) (Nat.cast_nonneg _))
 linarith only [cmp,mul_le_mul_of_nonneg_left s.mean_fee (Nat.cast_nonneg n)]
end Patch
end Burke
end OAI.NumberTheory.EllipticRank.Apex
end
end
noncomputable section
open OAI_S2Pin.NumberTheory.RankCircuits.Growth renaming Much → pmg
section
namespace OAI.NumberTheory.RankCircuits.Assembly
open Filter Real
open NSA Growth
open scoped Topology
open Param St
variable {g:Scale} {A:Arena g} {V:A.Obj} {F:Type*}
variable {B:Bench V F} {W:Param→ V.Pt} {r:ℝ}
theorem Bench.liftDeal (p q:Param) (s:Sheet r W) {k R C:ℝ} (hk:0< k)
  (Ref Z:V.Pt)
  (hRef:(pmg 2 (Ref.d (W p)) 1)) (gap:Capped (Z.gap (W q) (2*g.ofReal k)) R)
  {w:F} (hw:B.test w) (dw:(pmg 2 ((B.pt w).d₁ (Ref.grab Z (g.ofReal k))) 1))
  (cw:Capped (B.cost w) C):
  B.Deal (W q) (R+ ρ r p q^ 2/ k) C:=by
 have d:HasSt (Ref.d (W q)) (ρ r p q):=(s p q).of_approx
  (Grow.trans_much (Grow.of_abs_le ((Ref.abs_d_sub (W p) (W q)).trans (le_abs_self _))) hRef)
 have b:=Capped.st ((d.pow 2).div (.ofReal _ _) hk.ne')
 have hk:0<g.ofReal k:=by rwa [←cast_zero g,cast_lt]
 refine ⟨w,hw,(gap.add b).down ?_,cw⟩
 have l:=Ref.miss₁_grab (W q) _ hk.le
 rw [mul_comm] at l
 have e:=(le_div_iff₀ hk).mpr l
 have m:=AlmostLE.add (show OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE 2 ((B.pt w).d₁ (Ref.grab Z (g.ofReal k))) 0 from by
  have m:=Capped.tiny dw
  change OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE 2 _ (g.ofReal 0) at m
  rwa [cast_zero] at m) (AlmostLE.refl (Z.gap (W q) (2*g.ofReal k)+ Ref.d (W q)^2/g.ofReal k))
 rw [zero_add] at m
 apply AlmostLE.trans _ m
 apply AlmostLE.of_le
 linarith [Z.d₁_grab_gap (W q) Ref _ hk.le,(B.pt w).d₁_triangle (Ref.grab Z (g.ofReal k)) (W q),(Ref.grab Z (g.ofReal k)).d₁_triangle (Ref.grab (W q) (g.ofReal k)) (W q)]
end OAI.NumberTheory.RankCircuits.Assembly
end
end
noncomputable section
open OAI_S2Pin.NumberTheory.RankCircuits.Growth renaming AlmostEq → peg, AlmostLE → plg, Much → pmg
section
namespace OAI.NumberTheory.RankCircuits.Assembly
open Filter Real
open NSA Growth
open scoped Topology
open Param St Arena
variable {g:Scale} {A A' :Arena g} {V:A.Obj} {U:A'.Obj}
theorem tail_change_error (X Y:V.Pt) (Z W:U.Pt) {a b e:g.R} (hab:a≤ b)
  (h: ∀ t,a≤ t→ t≤ b→ X.owe Y t≤ Z.owe W t+ e):
  X.tail Y b^ 2- X.tail Y a^ 2≤ Z.tail W b^ 2- Z.tail W a^ 2+ 2*e*(b-a):=by
 have l:=Scale.mean_value_sq hab (fun t=> X.tail Y t^ 2- Z.tail W t^ 2- 2*e*t)
  (by
   simp only [sq]
   refine legal_fun fun I _ p=>?_
   have x:=(((Pt.legal_tail.map (legal_auto V I)).app (legal_auto X I)).app (legal_auto Y I)).app p
   have z:=(((Pt.legal_tail.map (legal_auto U I)).app (legal_auto Z I)).app (legal_auto W I)).app p
   exact (Scale.legal_sub.map ((Scale.legal_sub.map ((Scale.legal_mul.map x).app x)).app
    ((Scale.legal_mul.map z).app z))).app ((Scale.legal_mul.map (legal_auto (2*e) I)).app p)) V.mass (by
   intro p q hp pq hq
   have:=mul_le_mul_of_nonneg_left (h p hp (pq.trans hq)) (sub_nonneg.mpr pq)
   nlinarith [X.tail_sq_upper Y p q,Z.tail_sq_lower W p q])
 nlinarith
private lemma invBound44 {a:g.R} (m:Grow 2 a 1) (e:a≠0):Grow 2 1 a⁻¹:=by
 have k:=Grow.mul m (Grow.refl a⁻¹)
 rwa [mul_inv_cancel₀ e,one_mul] at k
private lemma relax44 {x y r:g.R} (h:plg 2 x y) (p:0<r) (m:Grow 2 1 r):
  x≤y+r:=by
 have a:pmg 2 (max (x-y) 0) 1:=h
 have b:=Much.abs_lt (Much.trans_grow a m)
 rw [abs_of_pos p] at b
 linarith [(le_max_left (x-y) 0).trans (le_abs_self _)]
theorem tail_zero_le (X Y:V.Pt) (Z W:U.Pt) (u:X.UITail Y)
  (h: ∀ t,t≤ 0→ (Grow 2 t 1)→ (plg 2 (X.owe Y t) (Z.owe W t))):
  (plg 2 (X.tail Y 0^ 2) (Z.tail W 0^ 2)):=by
 by_contra l
 let r:=min 1 ((X.tail Y 0^ 2- Z.tail W 0^ 2)/4)
 have w:X.tail Y 0^ 2> Z.tail W 0^ 2:=lt_of_not_ge fun k=>l (AlmostLE.of_le k)
 have p:0<r:=lt_min zero_lt_one (div_pos (sub_pos.mpr w) (by norm_num))
 have q:Grow 2 1 r:=by
  unfold r
  rcases le_total 1 ((X.tail Y 0^ 2- Z.tail W 0^ 2)/4) with u|u
  · rw [min_eq_left u];exact Grow.refl _
  rw [min_eq_right u,div_eq_mul_inv]
  have v:Grow 2 1 (X.tail Y 0^ 2- Z.tail W 0^ 2):=by
    by_contra d
    apply l
    change pmg 2 (max _ 0) 1
    rwa [max_eq_left (sub_nonneg.mpr w.le)]
  simpa only [one_mul] using Grow.mul v (invBound44 (HasSt.ofNat (K:=g.R) 4).bdd (by norm_num))
 obtain ⟨a,ha,fa,k⟩:=u.cut p q
 have ap:0<a+1:=by linarith
 have b:=tail_change_error X Y Z W (neg_nonpos.mpr ha) (e:=r/(a+1)) (by
  intro t lt rt
  have mt:Grow 2 t 1:=Grow.trans (Grow.of_abs_le (by rw [abs_of_nonpos rt,abs_of_nonneg ha];linarith)) fa
  exact relax44 (h t rt mt) (div_pos p ap) (by
    simpa only [one_mul,div_eq_mul_inv] using Grow.mul q (invBound44 (fa.add (Grow.refl 1)) ap.ne')))
 have g:r≤ 1:=min_le_left ..
 have d:2*(r/(a+1))*(0- -a)≤ 2*r:=by field_simp;linarith
 have t:X.tail Y (-a)^ 2≤ r:=by
  nlinarith [pow_le_pow_left₀ (X.tail_nonneg Y (-a)) k 2]
 have j:r≤ (X.tail Y 0^ 2- Z.tail W 0^ 2)/4:=min_le_right ..
 nlinarith [sq_nonneg (Z.tail W (-a))]
variable {F:Type*}
structure Rebates (B:Bench V F) (red:V.Pt→ U.Pt) (bar:g.R):Prop where
 pos:0< bar
 deep:(Grow 2 1 bar)
 owe (X Y t):(red X).owe (red Y) t≤ X.owe Y t
 mid (f j):B.test f→ B.test j→ (Grow 2 (B.cost f) 1)→ (Grow 2 (B.cost j) 1)→
  ∀ t,(Grow 2 t 1)→ ∃ z,B.test z∧ B.pt z= (B.pt f).seg (B.pt j) (1/2)∧
  (plg 2 (2*B.cost z+ bar*((B.pt f).owe (B.pt j) t- (red (B.pt f)).owe (red (B.pt j)) t)) (B.cost f+ B.cost j))
namespace Rebates
variable {r:ℝ} {W:Param→ V.Pt} {B:Bench V F} {red:V.Pt→ U.Pt} {bar:g.R}
lemma d₁ (b:Rebates B red bar) (X Y):(red X).d₁ (red Y)≤ X.d₁ Y:=add_le_add (b.owe ..) (b.owe ..)
lemma short (b:Rebates B red bar) (s:Short r W):Short r (red∘ W):=by
 intro p q
 apply AlmostLE.trans _ (s p q)
 exact AlmostLE.of_le (Pt.d_le_of_owe_le _ _ _ _ (fun _ _=> b.owe ..) (fun _ _=> b.owe ..))
lemma preserve (b:Rebates B red bar) (s:Low r W B) (p q:Param)
  (h: ∀ t,J r (p.chord q t)= J r p) (t:g.R) (ft:(Grow 2 t 1)):
  (peg 2 ((W p).owe (W q) t) ((red (W p)).owe (red (W q)) t)):=by
 let loss (X Y:V.Pt):=X.owe Y t- (red X).owe (red Y) t
 have key:(pmg 2 (loss (W p) (W q)/ (10+2/bar)) 1):=by
  apply tiny_of_le_real
  intro e he
  obtain ⟨f,j,hf,hj,df,dj,ff,fj,jam⟩:=s.jam p q h he
  obtain ⟨z,hz,m,k⟩:=b.mid f j hf hj ff fj t ft
  have l:=jam z hz m
  have pe:0<g.ofReal e:=by rwa [←cast_zero g,cast_lt]
  have ge:Grow 2 1 (g.ofReal e):=by
   have m:=invBound44 (((HasSt.ofReal g e).inv he.ne').bdd) (inv_ne_zero pe.ne')
   rwa [inv_inv] at m
  have df':(B.pt f).d₁ (W p)≤g.ofReal e+g.ofReal e:=relax44 df pe ge
  have dj':(B.pt j).d₁ (W q)≤g.ofReal e+g.ofReal e:=relax44 dj pe ge
  have u:bar* loss (B.pt f) (B.pt j)≤ 2*g.ofReal e:=by
   unfold loss
   linarith [relax44 k pe ge]
  have v:loss (B.pt f) (B.pt j)≤ 2/bar* g.ofReal e:=by
   rw [div_mul_eq_mul_div,le_div_iff₀ b.pos,mul_comm]
   exact u
  have c:loss (W p) (W q)≤ loss (B.pt f) (B.pt j)+ 10*g.ofReal e:=by
   unfold loss
   linarith [(le_abs_self _).trans ((red (B.pt f)).abs_owe_sub (red (B.pt j)) (red (W p)) (red (W q)) t),
    (neg_le_abs _).trans ((B.pt f).abs_owe_sub (B.pt j) (W p) (W q) t),
    b.d₁ (B.pt f) (W p),b.d₁ (B.pt j) (W q)]
  have n:0≤ loss (W p) (W q):=sub_nonneg.mpr (b.owe ..)
  have y:0<10+2/bar:=by have:=b.pos;positivity
  change _≤ g.ofReal e
  rw [abs_of_nonneg (div_nonneg n y.le),div_le_iff₀ y]
  linarith
 have m:Grow 2 (10+2/bar) 1:=by
  have v:=Grow.mul b.deep (Grow.refl bar⁻¹)
  rw [one_mul,mul_inv_cancel₀ b.pos.ne'] at v
  rw [div_eq_mul_inv]
  exact (HasSt.ofNat 10).bdd.add (by simpa only [one_mul] using (Grow.mul (HasSt.ofNat (K:=g.R) 2).bdd v))
 have e:=Much.mul_bounded key m
 rwa [div_mul_cancel₀ _ (by have:=b.pos;positivity)] at e
theorem retain (b:Rebates B red bar) (hr:0< r) (s:Low r W B)
   (u: ∀ p q,(W p).UI (W q)) (k:Slip (red∘ W)):
   Sheet r (red∘ W):=by
 let v:=b.short s.sheet.short
 apply v.null hr k
 intro p q h
 rw [← v.eq_iff hr, ← sq_ρ hr]
 apply le_antisymm
 · nlinarith [v.le p q,v.nonneg p q]
 have h' (t):J r (q.chord p t)= J r q:=by
   simpa using show J r ((p.chord q 1).chord (p.chord q 0) t)= J r (p.chord q 1) from
    by rw [chord_chord,h,h]
 apply (((s.sheet p q).pow 2).le ((has_sts (v.finite p q)).pow 2)).mpr
 have d {A:Arena g} {V:A.Obj} (X Y:V.Pt):
    X.d Y^ 2= X.tail Y 0^ 2+ Y.tail X 0^ 2:=by
   have d:=X.tail_sum Y 0
   rw [Pt.shift_zero,neg_zero] at d
   exact d.symm
 rw [d,d]
 exact AlmostLE.add (tail_zero_le _ _ _ _ (u p q).pos (fun t _ f=> AlmostEq.le (b.preserve s p q h t f)))
   (tail_zero_le _ _ _ _ (u p q).neg (fun t _ f=> AlmostEq.le (b.preserve s q p h' t f)))
end Rebates
end OAI.NumberTheory.RankCircuits.Assembly
end
end
noncomputable section
open OAI_S2Pin.NumberTheory.RankCircuits.Growth renaming AlmostLE → plg, Much → pmg
section
namespace OAI.NumberTheory.RankCircuits
open NSA Growth HX HX.Obj Square
namespace Assembly
open Square Curve
variable {G:Scale} {κC:HX.Sig G} {C:HX G κC} {κH:HX.Sig G} {H:HX G κH} {t:Roof G} {w:Curve C H t}
 {V:C.Obj} {V' :HPrime→ H.Obj}
variable {a:w.Bundle V V'}
set_option synthInstance.maxSize 2048 in
def BoxBench (a:w.Bundle V V') (b:(fixed ℝ)):Bench V.unitView V.Flag:=
 ⟨Flag.unitPt,fun X=> X.box b,a.height⟩
structure Clear (a:w.Bundle V V') (b:(fixed ℝ)):Prop extends Quiet a where
 large:(pmg 2 1 b)
 pos:0< b
 cap:t.r.Mod b
 base:(BoxBench a (2*b)).Floor
variable {P Q:V.unitView.Pt} {b:(fixed ℝ)}
lemma Clear.valid (s:Clear a b):(BoxBench a b).Floor:=
 fun _ h=> s.base _ (Flag.box.mono h (by linarith only [s.pos]))
lemma Clear.trade (s:Clear a b) (h: ∀ k e,0< k→ 0< e→ Steers a P Q k e e):
   (BoxBench a b).Trade (fun X=> X.box (b/2)) P Q:=by
 intro k e kp ep
 have d:0<2*k+1:=by positivity
 obtain ⟨u,c,tr⟩:=h k (e/(2*k+1)) kp (div_pos ep d)
 have j:2*k*(e/(2*k+1))≤e:=by
   rw [← mul_div_assoc]
   exact (div_le_iff₀ d).mpr (by nlinarith only [ep])
 refine ⟨view u,c.mono ((div_le_iff₀ d).mpr (by nlinarith only [mul_pos ep kp])),(view u).d,?_⟩
 intro X F x f
 change X.box b at x
 have m:t.r.Mod (b/2):=B35.down s.cap (half_pos s.pos).le (half_le_self s.pos.le)
 obtain ⟨X',F',g⟩:=tr X F (x.fits s.cap) (f.fits m)
 have l:=Much.abs_lt (Grow.trans_much ((grow_std k).add (grow_std k)) s.large)
 rw [abs_of_pos s.pos] at l
 have z:std k+std k≤b:=(le_abs_self _).trans l.le
 have i:plg 2 0 (a.height X'):=s.base X' ((g.left.box x).mono (by linarith only [z,s.pos]))
 refine ⟨F',(g.right.box f).mono (by linarith only [z]),?_,?_⟩
 · have v:2*G.ofReal k*G.ofReal (e/(2*k+1))≤G.ofReal e:=by
    simpa only [St.cast_mul,St.cast_ofNat] using (St.cast_le G _ _).mpr j
   change plg 2 (a.height F') (a.height X+a.height F+G.ofReal e)
   exact AlmostLE.trans (almost_shift g.price i (y:=a.height X+a.height F+2*G.ofReal k*G.ofReal (e/(2*k+1))) (by ring))
    (AlmostLE.of_le (add_le_add le_rfl v))
 · have u:=g.y
   rw [Scale.res_std] at u
   exact (Capped.tiny u).mono ep.le
open Param
structure Thin (a:w.Bundle V V') (b:(fixed ℝ)) (r:ℝ)
  (W:ℝ→ Param→ V.unitView.Pt):Prop extends Clear a b where
 hr:0< r
 short: ∀ u,Short r (W u)
 ui: ∀ u p q,(W u p).UI (W u q)
 ray (p:Param) (h:p.θ≠ 0) (t:ℝ) (ht:0< t):
  (BoxBench a b).Moreau (W p.θ (step r p t))
   (L r p/ (2*t)) (L r p* (1+Param.b r*t/2))
 recover (p:Param):
  (BoxBench a (b/2)).Recovery (W p.θ p) (J r p)
 gauge (u:ℝ) (q:Param) (e:ℝ) (he:0< e):
  Gauge a (W 0 q) (W u q) e e
theorem Thin.rig [C.Compact] [w.Graded] {r W}
   (s:Thin a b r W):Rig r W (BoxBench a b):=by
 refine ⟨s.hr,s.valid,s.short,s.ray,?_,?_⟩
 · intro p
   exact (s.recover p).refine (test:=fun X=> X.box b)
    (fun _ h=> Flag.box.mono h (by linarith only [s.pos]))
 · apply Bench.relay (r:=r) (room:=fun X=> X.box (b/2)) s.ui s.recover
   intro u q
   exact ⟨s.trade fun _ e k he=> (s.gauge u q e he).steers s.toQuiet k,
    s.trade fun _ e k he=> ((s.gauge u q e he).steers s.toQuiet k).symm⟩
end Assembly
end OAI.NumberTheory.RankCircuits
end
end
section
open OAI_S2Pin.NumberTheory.RankCircuits.Growth renaming AlmostEq → peg, AlmostLE → plg
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square
open NSA HX Growth
variable {g d G:Scale} {κC:HX.Sig G} {C:HX G κC}
namespace RadialView
variable {X:C.Obj}
set_option synthInstance.maxSize 2048 in
def hard (P:RadialView X) (s:Slot) (U:X.Sub):X.Sub:=
 U⊓ (P.slice s.a s.b).range
set_option synthInstance.maxSize 2048 in
def spread (P:RadialView X) (s:Slot) (U:X.Sub):X.Sub:=
 (P.slice s.a s.b).image U
set_option synthInstance.maxSize 2048 in
def lenShare (P:RadialView X) (s:Slot) (U:X.Sub):(fixed ℝ):=
 ((P.lenUp U s.b).val- (P.lenUp U s.a).val)/ s.mu
set_option synthInstance.maxSize 2048 in
def hlShare (P:RadialView X) (s S:Slot) (U:X.Sub):(fixed ℝ):=
 ((P.hlUp S U s.b).val- (P.hlUp S U s.a).val)/ s.nu
set_option synthInstance.maxSize 2048 in
abbrev Bracket (P:RadialView X) (s:Slot) (U:X.Sub) (g:Scale):=
 s.ShareBracket g (P.hard s U).dim.val (P.spread s U).dim.val
theorem legal_hard:Legal (@hard G _ C):=by
 refine legal_fun fun _ _ i=>plot_fun fun _ r _ x=>plot_fun fun _ t _ w=>plot_fun fun _ j _ z=>?_
 have v:=((i.reindex r).reindex t).reindex j
 have u:=Lift.plot_map Stamp.toBand (w.reindex j)
 have q:=(((legal_slice.map v).app ((x.reindex t).reindex j)).app (Lift.plot_map Band.a u)).app (Lift.plot_map Band.b u)
 exact ((Obj.Sub.legal_inf.map v).app z).app (((Hom.legal_range.map v).app v).app q)
set_option synthInstance.maxSize 2048 in
theorem legal_spread:Legal (@spread G _ C):=by
 refine legal_fun fun _ _ i=>plot_fun fun _ r _ x=>plot_fun fun _ t _ w=>plot_fun fun _ j _ z=>?_
 have v:=((i.reindex r).reindex t).reindex j
 have u:=Lift.plot_map Stamp.toBand (w.reindex j)
 have q:=(((legal_slice.map v).app ((x.reindex t).reindex j)).app (Lift.plot_map Band.a u)).app (Lift.plot_map Band.b u)
 exact (((Hom.legal_image.map v).app v).app q).app z
variable {P:RadialView X} {s S:Slot} {U:X.Sub} {k:G.R}
namespace On
theorem len_bracket (p:P.On S.a S.b) (s:Slot) (U:X.Sub) (g:Scale):
  P.Bracket s U g 0 (s.nu* P.lenShare s U):=by
 have e:=p.len_increment U s.lt.le
 rw [lenShare,← Scale.R.val_sub,e]
 exact Slot.ShareBracket.from_rank
  (Obj.Sub.dim_nonneg _) (Obj.Sub.dim_mono (p.le_gain U s.lt.le))
  (Obj.Sub.dim_mono (P.gain_le ..))
theorem hl_endpoints (p:P.On S.a S.b) (w:S.Warm d G) (r:s.RadSub S)
  (u:U≤ (P.slice s.a s.b).range) (m:d.Mod U.dim.val):
  (plg d.v U.dim.val (s.b* (P.hl' S U).val))∧
  (plg d.v (s.a* (P.hl S U).val) U.dim.val):=by
 obtain ⟨l,h⟩:=p.hl_slice_at w r.cell u m
 have w' :=r.mod w.1
 have l:=B36.scale l s.b_pos.le (Slot.mb36 w')
 have h:=B36.scale h s.a_pos.le w'.1
 rw [← mul_assoc,mul_inv_cancel₀ s.b_pos.ne',one_mul] at l
 conv_rhs at h=> rw [← mul_assoc,mul_inv_cancel₀ s.a_pos.ne',one_mul]
 exact ⟨l,h⟩
end On
set_option synthInstance.maxSize 2048 in
def Locked (P:RadialView X) (g:Scale) (s:Slot) (U:X.Sub):=
 HX.LeAt (Scale.eye g G) (P.spread s U) U
theorem Split.locked (h:P.Split g U) (s:Slot):P.Locked g s U:=
 h.slice_le _ _
theorem On.locked_full (p:P.On S.a S.b) (g:Scale) (U:X.Sub):P.Locked g S U:=by
 rw [Locked,spread,p.slice_all]
 intro x h
 obtain ⟨y,yu,rfl⟩:=Hom.mem_image.mp h
 simpa
theorem Locked.close (h:P.Locked g s U) (p:P.On S.a S.b):
  (peg g.v ((P.hard s U).dim.val) ((P.spread s U).dim.val)):=by
 rw [Locked,spread] at h
 have e:=h.tiny
 rw [Obj.Sub.leak,inf_comm _ U,(p.slice_proj s.lt.le).inf_image] at e
 rw [hard,spread]
 rw [Scale.R.val_sub] at e
 exact AlmostEq.symm e
namespace Sized
theorem tight (p:P.Sized S k) (m:S.Mod G) (r:s.RadSub S)
  (ell:g.Mod s.ell⁻¹) (th:g.Mod s.t⁻¹)
  (h:P.Locked g s U):
  s.TightShare g (P.hard s U).dim.val (P.spread s U).dim.val where
 ell:=ell
 mu:=by rw [Slot.mu,mul_inv];exact th.mul ell
 close:=h.close p.toOn
 size:=by
  rw [← r.muOn]
  exact p.dim_density m r.cell (Hom.image_le_range ..)
theorem hl_bracket (p:P.Sized S k) (w:S.Warm d G) (gd:g≤ d)
  (r:s.RadSub S) (U:X.Sub):
  P.Bracket s U g 0 (s.nu* P.hlShare s S U):=by
 obtain ⟨l,u⟩:=p.hl_endpoints w r (P.gain_range U s.a s.b) (p.dim_mod w.1 _)
 have l:(plg d.v ((P.gain U s.a s.b).dim.val) (s.b* (P.hl S (P.gain U s.a s.b)).val)):=
   AlmostLE.trans l (AlmostLE.of_le (mul_le_mul_of_nonneg_left (Scale.R.val_le.mpr (p.hl'_le _)) s.b_pos.le))
 have a:(P.hard s U).dim≤ _:=Obj.Sub.dim_mono (p.le_gain U s.lt.le)
 have b:_≤ (P.spread s U).dim:=Obj.Sub.dim_mono (P.gain_le U s.a s.b)
 rw [hlShare,mul_div_cancel₀ _ s.nu_pos.ne',← Scale.R.val_sub,p.hl_increment U s.lt.le,
    Bracket,Slot.ShareBracket,sub_zero,add_zero,one_mul,one_mul]
 exact ⟨le_rfl,B35.seq (B35.le (Scale.R.val_le.mpr a)) (B35.weaken gd l),
  B35.seq (B35.weaken gd u) (B35.le (Scale.R.val_le.mpr b))⟩
end Sized
end RadialView
end OAI.NumberTheory.RankCircuits.Square
end
end
section
noncomputable section
open scoped Classical
namespace OAI.NumberTheory.EllipticRank.Apex
open Burke Die
def Fleet.patch (F:Fleet) (k:F.I):
  Patch F.Slot (F.c k).l (F.c k).m (F.c k).n where
 x:=F.x k
 y i r:=F.y k r i
 ix:=by simp [Fleet.x,Chunk.x]
 iy:=by simp+contextual [Fleet.y,Chunk.y]
 ne:=by simp [Fleet.x,Chunk.x,Fleet.y,Chunk.y]
variable {I:Type} [Fintype I] {l m n:ℕ}
theorem Burke.Patch.win_mean (P:Patch I l m n)
  {A:I→ ℝ} (nn: ∀ i,0≤ A i):
  (iid A).Mean (fun z=> (P.win z:ℝ)) ((iid A).avg (fun z=> (P.win z:ℝ))):=by
 refine (Mean.sum (fun i=> iid_first nn (P.x i))).of_le (fun z=> Nat.cast_nonneg _) ?_
 intro z
 have h:=(Burke.win (fun i j=> z (P.x i j)) (fun i k=> z (P.y i k))).le
 unfold win
 exact_mod_cast h
theorem Burke.Patch.win_est (P:Patch I l m n)
   (R:(Chunk.mk l m n).Slot→ ℝ) {q:ℝ} (wet:Chunk.Wet R q)
   (t:ℝ) (tp:0< t)
   {A:I→ ℝ} (high: ∀ i,1/ q≤ A i)
   (ax: ∀ i j,A (P.x i j)= t* R ((Chunk.mk l m n).x i j))
   (ay: ∀ i k,A (P.y i k)= t* R ((Chunk.mk l m n).y k i)):
   t* Chunk.payoff R q≤ (iid A).avg (fun z=> (P.win z:ℝ)):=by
 have qp:=wet.q_pos
 have ql:=wet.q_le
 have nn i:=le_trans (by positivity:0≤ 1/q) (high i)
 have cost:t* Chunk.payoff R q= (1-20*q)* ∑ i, ∑ j,A (P.x i j):=by
   unfold Chunk.payoff
   simp_rw [ax, ←Finset.mul_sum]
   exact mul_left_comm ..
 rw [cost]
 rcases Nat.eq_zero_or_pos n with rfl|pos
 · simp only [Finset.univ_eq_empty,Finset.sum_empty,Finset.sum_const_zero,mul_zero]
   exact (mean_const _ 0).le (P.win_mean nn) fun z=> Nat.cast_nonneg _
 rcases wet.service pos with ⟨hl,hm,reach⟩|⟨a,b,ha,hb,hx,hy,ll,rr⟩
 · change l= 1 at hl
   change m= 1 at hm
   subst l m
   rw [Fin.sum_univ_one]
   refine le_trans ?_ (single nn
     (x:=P.x 0) (y:=P.y 0 0)
     (fun _ _ e=> (P.ix e).2) (fun j=> P.ne _ j _ _)
     (f:=fun z=> (P.win z:ℝ))
     (fun z h=> by
      unfold win
      exact_mod_cast bonus_unit (fun i j=> z (P.x i j)) (fun i k=> z (P.y i k)) h)
     (fun z=> Nat.cast_nonneg _) (P.win_mean nn))
   rw [mul_comm]
   apply mul_le_mul_of_nonneg_left _ (Finset.sum_nonneg fun _ _=> nn _)
   have reach' :(∑ j,A (P.x 0 j))≤ 4*q*A (P.y 0 0):=by
     simp_rw [ax,ay, ←Finset.mul_sum]
     rw [mul_left_comm (4*q)]
     exact mul_le_mul_of_nonneg_left (reach _ _) tp.le
   have hq:=(div_le_iff₀ qp).mp (high (P.y 0 0))
   have hy:=nn (P.y 0 0)
   rw [sub_le_sub_iff_left,div_le_iff₀ (by positivity)]
   linarith only [hq,reach',qp]
 · dsimp only at hx hy ll rr
   simp_rw [hx] at ax
   simp_rw [hy] at ay
   have lp:0< l:=by
     by_contra! h
     have he:l= 0:=by omega
     rw [he,Nat.cast_zero,mul_zero] at ll
     exact (show (0:ℝ)< n by exact_mod_cast pos).not_ge ll
   let s:Sky l m n:={
     a:=t*a
     b:=t*b
     q:=q
     wet:={
      q_pos:=qp
      q_le:=by linarith only [ql]
      n_pos:=pos
      plenty:=ll
      high:=by rw [←ax ⟨0,lp⟩ ⟨0,pos⟩]; apply high
      b_pos:=by positivity
      reach:=by
       rw [←mul_add,mul_left_comm (l:ℝ),mul_left_comm (m:ℝ)]
       exact mul_le_mul_of_nonneg_left rr tp.le
     }
   }
   refine le_trans ?_ (P.storm nn s ax ay (P.win_mean nn))
   simp [s,ax,mul_assoc]
namespace Fleet
variable (F:Fleet)
def income (h:F.I→ ℝ) (z:State F.Slot):ℝ:=
 ∑ k,h k* (F.patch k).win z
variable {F}
local instance (priority:=high) (a b:F.Slot):Decidable (a=b):=Classical.propDecidable _
theorem Wet.survey {R:F.Slot→ ℝ} {q:ℝ} (w:F.Wet R q)
   {t:ℝ} (tp:0< t) (high: ∀ s,1/q≤ t*R s)
   {h:F.I→ ℝ} (hn: ∀ k,0≤ h k)
   {b:ℝ} (hb:b< t* F.payoff R q h):
   ∃ N:ℕ, ∀ (J:Type) [Fintype J] (i:J) (D:F.Slot→ ℕ),
     (∀ s,Fintype.card J* (t*R s)+ N≤ D s)→
     b≤ (∑ m:Reg J D,F.income h (m.copy i))/ Fintype.card (Reg J D):=by
 let A s:=t* R s
 have nn: ∀ s,0≤ A s:=by
   rintro ⟨k,s⟩; exact mul_nonneg tp.le ((w k).rate s).le
 have mean:=Mean.sum fun k=> ((F.patch k).win_mean nn).scale (h k)
 unfold income
 refine Apex.survey nn _ ?_ ?_ mean (hb.trans_le ?_)
 · exact fun _ _ le=> Finset.sum_le_sum fun k _=> mul_le_mul_of_nonneg_left
     (Nat.cast_le.mpr ((F.patch k).win_mono le)) (hn k)
 · exact fun z=> Finset.sum_nonneg fun _ _=> mul_nonneg (hn _) (Nat.cast_nonneg _)
 · rw [payoff,Finset.mul_sum]
   refine Finset.sum_le_sum fun k _=> ?_
   rw [mul_left_comm]
   exact mul_le_mul_of_nonneg_left
     ((F.patch k).win_est (A:=A) (fun s=> R ⟨k,s⟩) (w k) _ tp high
      (fun _ _=> rfl) (fun _ _=> rfl)) (hn k)
end Fleet
end OAI.NumberTheory.EllipticRank.Apex
end
end
noncomputable section
open OAI_S2Pin.NumberTheory.RankCircuits.Growth renaming AlmostLE → plg, Much → pmg
section
namespace OAI.NumberTheory.RankCircuits
open NSA Growth HX HX.Obj Square
namespace Assembly
open Square Curve
variable {G:Scale} {κC:HX.Sig G} {C:HX G κC} {κH:HX.Sig G} {H:HX G κH} {t:Roof G} {w:Curve C H t}
 {V:C.Obj} {V' :HPrime→ H.Obj}
structure Guard (a:w.Bundle V V') (P:V.unitView.Pt) (c:ℝ)
  (F:V.Flag):Prop where
 fits:F.Fits t.r
 cost:t.r.Mod (a.dg F)
 near:(pmg 2 (F.unitPt.d P) 1)
 protect (L):L.Close F→ Capped (a.height F- a.height L) c
set_option synthInstance.maxSize 2048 in
def Safe (a:w.Bundle V V') (P:V.unitView.Pt) (c:ℝ):=
 ∃ F,Guard a P c F
set_option synthInstance.maxSize 2048 in
def radiusBench (a:w.Bundle V V') (c:ℝ) (F:V.Flag):
   Bench V.unitView V.Flag:=
 ⟨Flag.unitPt,fun L=> L.Close F,fun L=> a.height L- a.height F+ G.ofReal c⟩
variable {a:w.Bundle V V'} {c:ℝ} {P:V.unitView.Pt} {F:V.Flag}
lemma Guard.floor (g:Guard a P c F):(radiusBench a c F).Floor:=by
 intro L h
 change plg 2 0 (a.height L-a.height F+G.ofReal c)
 have d:plg 2 (a.height F-a.height L) (G.ofReal c):=g.protect L h
 exact almost_shift d (AlmostLE.refl 0) (by ring)
variable [C.Compact] [w.Graded]
lemma Guard.spread (g:Guard a P c F) (n:Normal w V):
   (radiusBench a c F).Spreads:=by
 unfold Bench.Spreads radiusBench; dsimp
 rintro X Y x y u ⟨hu,hv⟩
 have l:0≤(std u:Hy ℝ):=(EmbedStd.le (K:=Hy ℝ) 0 u).mpr hu
 have r:(std u:Hy ℝ)≤1:=(EmbedStd.le (K:=Hy ℝ) u 1).mpr hv
 refine ⟨_,x.seg y l r,?_,?_⟩
 · rw [← Scale.res_std]
   exact X.unitPt_seg Y (G.mod_std u)
 have k:=a.dg_seg ((x.fits g.fits).up t.gaps.2.1.le) ((y.fits g.fits).up t.gaps.2.1.le) l r t.fast
 rw [Scale.res_std] at k
 rw [St.cast_sub,St.cast_one]
 have md:Grow (G.res t.h.v) 1 V.volumeUnit:=
   Grow.change n.floor (D37.grow t.gaps.2.2.le (B35.resMod t.gaps.2.2.le (Scale.le_def.mp t.gaps.2.1.le)))
 have j:=AlmostLE.mul_right_nonneg k (inv_pos.mpr V.volumeUnit_pos).le md.inv_bounded
 have down {g x y:G.R} (h:plg g x y):plg 2 x y:=fun r=>h r.weaken
 simp only [Bundle.height,div_eq_mul_inv]
 exact almost_shift (down j) (AlmostLE.refl 0) (by ring)
open Param
omit [C.Compact] in
private lemma tiny_L1 {D:V.unitView.Pt} (h:(pmg 2 (P.d D) 1)):(pmg 2 (P.d₁ D) 1):=by
 obtain ⟨s,e⟩:=Scale.R.sqrt_props V.unitView.mass
 have u:V.unitView.mass.sqrt≤1:=le_of_sq_le_sq (by rw [e,one_pow];exact max_le V.mass_unitView_le zero_le_one) zero_le_one
 apply Grow.trans_much _ h
 apply Grow.of_abs_le
 rw [abs_of_nonneg (P.d₁_nonneg D),abs_of_nonneg (P.d_nonneg D)]
 exact (P.d₁_le_d D).trans (mul_le_of_le_one_right (P.d_nonneg D) u)
variable {r:ℝ} {W:Param→ V.unitView.Pt}
lemma Guard.witness (n:Quiet a) (s:Sheet r W) {p q:Param}
   (g:Guard a (W p) c F) {m charge cost k:ℝ}
   (pk:0< k)
   (h:Gauge a P (W q) m charge)
   (z:Safe a P cost):
   (radiusBench a c F).Deal (W q)
    (m+ ρ r p q^ 2/ k) (c+ cost+ 2*k*charge):=by
 obtain ⟨X,x⟩:=z
 obtain ⟨u,l,trade⟩:=h.steers n pk
 obtain ⟨X',F',e⟩:=trade X F x.fits g.fits
 refine Bench.liftDeal (B:=radiusBench a c F) p q s pk F.unitPt (view u X.unitPt) g.near ?_
   (w:=F') (e.right.close (grow_std k)) ?_ ?_
 · apply l.down
   let w:=2*G.ofReal k
   have b:=(view u X.unitPt).gap_triangle (view u P) (W q) w
   rw [view_gap] at b
   have d:plg 2 (X.unitPt.d₁ P) 0:=by
    have h:=Capped.tiny (tiny_L1 x.near)
    change plg 2 _ (G.ofReal 0) at h
    rwa [St.cast_zero] at h
   exact AlmostLE.trans (AlmostLE.of_le (b.trans (add_le_add (X.unitPt.gap_le_d₁ P w) le_rfl)))
    (almost_shift d (AlmostLE.refl 0) (by ring))
 · have d:=tiny_L1 e.y
   rwa [Scale.res_std] at d
 · change plg 2 (a.height F'-a.height F+G.ofReal c) (G.ofReal (c+cost+2*k*charge))
   simp only [St.cast_add,St.cast_mul,St.cast_ofNat]
   have d:plg 2 (a.height X-a.height X') (G.ofReal cost):=x.protect X' (e.left.close (grow_std k))
   exact almost_shift e.price d (by ring)
set_option synthInstance.maxSize 2048 in
def LowGauge (a:w.Bundle V V') (r:ℝ) (W:Param→ V.unitView.Pt):=
 ∃ c:ℝ→ ℝ, ∀ q R,0< R→
  Gauge a (W {q with θ:=0}) (W q) R (c (J r q)/ R)
structure Shelter (a:w.Bundle V V') (r:ℝ) (W:Param→ V.unitView.Pt):Prop where
 hr:0< r
 quiet:Quiet a
 sheet:Sheet r W
 safe (q:Param):q.θ= 0→ Safe a (W q) (J r q)
 gauge:LowGauge a r W
lemma Guard.low (s:Shelter a r W) {p} (g:Guard a (W p) c F):
  Low r W (radiusBench a c F):=by
 refine ⟨Grow.of_abs_le (by rw [abs_of_nonneg V.unitView.mass_nonneg,abs_one];exact V.mass_unitView_le),s.sheet,g.floor,g.spread s.quiet.toNormal,?_⟩
 obtain ⟨C,h⟩:=s.gauge
 refine ⟨p,fun j=> |c| + j+ 2*|C j|, ?_⟩
 intro q k R pk pos
 refine (g.witness s.quiet s.sheet pk (h q R pos) (s.safe _ rfl)).mono le_rfl ?_
 have x:J r {q with θ:=0}≤ J r q:=by
  rw [J_zero _ _ rfl,J_eq]
  exact le_add_of_nonneg_right (L_nonneg s.hr _)
 have a:=le_abs_self c
 have b:=le_abs_self (C (J r q))
 have w:=mul_le_mul_of_nonneg_right b (div_pos pk pos).le
 have t:=mul_nonneg (add_nonneg (abs_nonneg c) (J_pos s.hr q).le) (div_pos pk pos).le
 rw [show 2*k*(C (J r q)/R)=2*(C (J r q)*(k/R)) by ring]
 linarith only [a,x,w,t,abs_nonneg (C (J r q))]
end Assembly
end OAI.NumberTheory.RankCircuits
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square
open NSA HX Growth
namespace RadialModel
open HX.Obj
variable {G:Scale} {κC:HX.Sig G} {C:HX G κC} {κH:HX.Sig G} {H:HX G κH} [H.Rolls]
variable {X:C.Obj} {Y Z:H.Obj} {B:G.R} {R:X.Sub→ Y.Sub}
variable {L:Slot} {P:RadialView X} {E:RadialView Y}
variable (r:RadialModel B R L P E)
include r
variable {s:Slot} {q:(OAI.NumberTheory.RankCircuits.HX.Hom Y Z)}
theorem project_hard (s:Slot) (q:(OAI.NumberTheory.RankCircuits.HX.Hom Y Z)) (U:X.Sub):
  q.image (R (P.hard s U))≤ q.image (R U):=
 q.image_mono (r.mono inf_le_left)
theorem project_spread (via_slice:q.comp (E.slice s.a s.b)= q) (U:X.Sub):
  q.image (R U)≤ q.image (R (P.spread s U)):=by
 conv_lhs=> rw [← via_slice,q.image_comp]
 exact q.image_mono (r.slice s.a s.b U)
theorem project_upper (via_slice:q.comp (E.slice s.a s.b)= q)
  {A:Y.Sub} (ker:A≤ q.ker) (U:X.Sub):
  (q.image (R U)).dim≤ (R (P.spread s U)).leak A:=by
 apply le_trans (Sub.dim_mono (r.project_spread via_slice U))
 rw [← Sub.leak_bot,Hom.leak_image,Hom.preimage_bot]
 exact Sub.leak_anti_right _ ker
theorem project_lower {A:Y.Sub} (ker:(E.slice s.a s.b).image q.ker≤ A)
  (U:X.Sub):
  (R (P.hard s U)).leak A≤ (q.image (R U)).dim:=by
 apply le_trans (Sub.leak_mono_left (r.le_slice s.lt.le U) _)
 rw [Hom.leak_image,← Sub.leak_bot,Hom.leak_image,Hom.preimage_bot]
 exact Sub.leak_anti_right _ (Hom.image_le.mp ker)
theorem project_locked {g:Scale} (via_slice:q.comp (E.slice s.a s.b)= q)
   {U:X.Sub} (lock:P.Locked g s U)
   {t:G.R} (ker:Y.rollIm t≤ q.ker) (tm:g.Mod t.val):
   HX.EqAt (Scale.eye g G) (q.image (R U)) (q.image (R (P.spread s U))):=
 ⟨fun _ hx=> r.project_spread via_slice U hx,r.image_mono ker tm lock⟩
theorem project_zero (via_slice:q.comp (E.slice s.a s.b)= q)
  {U:X.Sub} (ker:U≤ (P.slice s.a s.b).ker):
  q.image (R U)= ⊥ :=by
 have e:P.spread s U= ⊥ :=bot_unique (Hom.image_le.mpr ker)
 have h:=r.project_spread via_slice U
 simpa [e,r.bot] using h
end RadialModel
end OAI.NumberTheory.RankCircuits.Square
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square
open NSA HX Growth
namespace RadialView
section
variable {G:Scale} {κC:HX.Sig G} {C:HX G κC} {X:C.Obj}
set_option synthInstance.maxSize 2048 in
def LowQuote (P:RadialView X) (g:Scale) (s t:Slot) (p:HPrime)
  (k:(fixed ℕ)) (U:X.Sub) (price:(fixed ℝ)):Prop:=
 P.Bracket s U g (s.t/ t.t) (price/ (t.t* p.log/ (p.num^ k)))
set_option synthInstance.maxSize 2048 in
def HighQuote (P:RadialView X) (g:Scale) (s t:Slot) (p:HPrime)
  (k:(fixed ℕ)) (U:X.Sub) (price:(fixed ℝ)):Prop:=
 P.Bracket t U g (t.t/ ((p.num^ k)* s.t)) (price/ (s.t* p.log))
end
variable {z:Station} {κC:HX.Sig z.G} {C:HX z.G κC} {X:C.Obj} {P:RadialView X}
variable {g:Scale} {s t L H:Slot} {p:HPrime} {k:(fixed ℕ)} {price:(fixed ℝ)}
variable {m:z.G.R} {U:X.Sub}
theorem LowQuote.hit (q:P.LowQuote g s t p k U price)
  (h:z.Pairing s t p k) (live:z.Live L) (r:s.RadSub L) (size:P.Sized L m)
  (gd:g≤ z.d) (rd:HitReads s t g) (lock:P.Locked g s U):
  (Grow 2 (price- hitDim s t p* P.hlShare s L U) (hitDim s t p* (s.ell+ s.t/ t.t))):=by
 have tight:=size.tight live.inRange.1 r rd.2.2.2.2 rd.2.1 lock
 refine tight.estimate q (div_pos (mul_pos t.t_pos p.log_pos) h.align.pos) ?_ (size.hl_bracket live.warm gd r U)
 rw [h.align.dim_low]
 ring
theorem HighQuote.hit (q:P.HighQuote g s t p k U price)
  (h:z.Pairing s t p k) (live:z.Live H) (r:t.RadSub H) (size:P.Sized H m)
  (rd:HitReads s t g) (lock:P.Locked g t U):
  (Grow 2 (price- hitDim s t p* P.lenShare t U) (hitDim s t p* (t.ell+ t.t/ ((p.num^ k)* s.t)))):=by
 have tight:=size.tight live.inRange.1 r (by rw [←h.align.ell];exact rd.2.2.2.2) rd.2.2.2.1 lock
 exact tight.estimate q (mul_pos s.t_pos p.log_pos) (by rw [hitDim]; ring) (size.len_bracket t U g)
theorem LowQuote.len_hit (q:P.LowQuote g s t p k U price)
  (h:z.Pairing s t p k) (live:z.Live L) (r:s.RadSub L) (size:P.Sized L m)
  (rd:HitReads s t g) (lock:P.Locked g s U):
  (Grow 2 (price- hitDim s t p* P.lenShare s U) (hitDim s t p* (s.ell+ s.t/ t.t))):=by
 have tight:=size.tight live.inRange.1 r rd.2.2.2.2 rd.2.1 lock
 refine tight.estimate q (div_pos (mul_pos t.t_pos p.log_pos) h.align.pos) ?_ (size.len_bracket s U g)
 rw [h.align.dim_low]; ring
end RadialView
namespace Station
open Params Chassis Sheets Plates Trial Factory
section
variable (z:Station) (g:Scale) (n:HitSide) (L H:Slot) (S:HFinset hPrimes)
variable {κC:HX.Sig z.G} {C:HX z.G κC} {X:C.Obj} (P:RadialView X) (U:X.Sub) (f:HPrime→ z.G.R)
structure LowRead:Prop where
 cross:z.LensCross n L H S
 gd:g≤ z.d
 reads:n.Reads L H g
 sized: ∃ m,P.Sized L m
 split:n= .hi→ P.Split g U
 prices: ∀ ⦃p:HPrime⦄,p∈ S→
  P.LowQuote g (n.low L H p) (n.high L H p) p 1 U (f p).val
 legal:Legal f
structure HighRead:Prop where
 cross:z.LensCross n L H S
 gd:g≤ z.d
 reads:n.Reads L H g
 sized: ∃ m,P.Sized H m
 split:n= .lo→ P.Split g U
 prices: ∀ ⦃p:HPrime⦄,p∈ S→
  P.HighQuote g (n.low L H p) (n.high L H p) p 1 U (f p).val
 legal:Legal f
end
end Station
end OAI.NumberTheory.RankCircuits.Square
end
end
section
open OAI_S2Pin.NumberTheory.RankCircuits.Growth renaming AlmostEq → peg, AlmostLE → plg
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square
open NSA HX Growth
variable {z:Station} {s t:Slot} {p:HPrime} {θ:(fixed ℝ)}
variable {X:z.C.Obj} {Y:z.H.Obj}
variable {P:RadialView X} {v:z.mat→ (OAI.NumberTheory.RankCircuits.HX.Hom X X)} {R:X.Sub→ Y.Sub}
variable {E:RadialView Y} {f:(fixed ℕ)→ (OAI.NumberTheory.RankCircuits.HX.Hom Y Y)}
namespace VLModel
variable {g:Scale} {x c:(fixed ℝ)} {U:X.Sub} {i:(fixed ℕ)}
variable (h:VLModel z s p θ P v R E f)
include h
private theorem fee_hyp (gd:g≤ z.d) (tm:g.Mod θ) (cm:g.Mod c)
  (fare:(peg z.G.v (z.fare p i) c))
  (um:g.Mod U.dim.val) (st:ScalarStableFor z v g U)
  (ax:s.a≤ x) (xb:x≤ s.b):
  (plg g.v (c* (x* (P.hl' s U).val)) (x* ((R U).leak (f i).range).val))∧
  (plg g.v (x* ((R U).leak (f i).range).val) (c* (x* (P.hl s U).val))):=by
 have gG:=gd.trans z.dg35
 have drop {a b:Hy ℝ} (e:peg z.G.v a b):peg g.v a b:=Scale.Tiny.mono e gG
 have fm:g.Mod (z.fare p i):=B35.approx (drop fare) cm
 have xp:=s.a_pos.le.trans ax
 have xm:=B35.down (Slot.mb36 h.live.inRange.1) xp xb
 have sx:g.Mod (z.G.res x* s.hrate z.G).val:=by
  rw [h.live.inRange.hrate,←Scale.res_mul xm h.live.inRange.1.2.1]
  apply B35.resMod gG
  refine B35.down (B35.twoMod g) (mul_nonneg xp (inv_nonneg.mpr s.a_pos.le)) ?_
  rw [←div_eq_mul_inv]
  exact (div_le_iff₀ s.a_pos).mpr (xb.trans s.b_le)
 have x0:0≤z.G.res x:=by
  apply Scale.R.val_le.mp
  rw [Scale.R.val_zero]
  exact B36.pos xm xp
 obtain ⟨l,r⟩:=h.fee_sharp_scaled gd x0 sx tm fm um (st.pow fm)
 have xe:peg z.G.v x (z.G.res x).val:=Scale.res_approx xm
 have ce:=AlmostEq.trans (AlmostEq.symm fare) (Scale.res_approx (fm.mono gG))
 have e (y:z.G.R):peg g.v (c*(x*y.val)) ((z.G.res x*(z.G.res (z.fare p i)*y)).val):=by
  rw [Scale.R.val_mul,Scale.R.val_mul,mul_left_comm,←mul_assoc,←mul_assoc]
  exact drop (AlmostEq.mul_right (AlmostEq.trans (AlmostEq.mul_right xe (cm.mono gG))
   (AlmostEq.mul_left ce (z.G.res x).mod)) y.mod)
 have q (y:z.G.R):peg g.v (x*y.val) ((z.G.res x*y).val):=by
  rw [Scale.R.val_mul];exact drop (AlmostEq.mul_right xe y.mod)
 exact ⟨B35.seq (AlmostEq.le (e _)) (B35.seq l (AlmostEq.le (AlmostEq.symm (q _)))),
  B35.seq (AlmostEq.le (q _)) (B35.seq r (AlmostEq.le (AlmostEq.symm (e _))))⟩
theorem fee_range (gd:g≤ z.d) (tm:g.Mod θ)
  (cm:g.Mod c) (c0:0≤ c)
  (fare:(peg z.G.v (z.fare p i) c))
  (r:t.RadSub s) (u:U≤ (P.slice t.a t.b).range)
  (um:g.Mod U.dim.val) (st:ScalarStableFor z v g U):
  (plg g.v (c* U.dim.val) (t.b* ((R U).leak (f i).range).val))∧
  (plg g.v (t.a* ((R U).leak (f i).range).val) (c* U.dim.val)):=by
 obtain ⟨l,h'⟩:=h.cold.hl_endpoints h.live.warm r u (um.mono gd)
 have lo:=(h.fee_hyp gd tm cm fare um st (r.cell.1.trans t.lt.le) r.cell.2.2).1
 have hi:=(h.fee_hyp gd tm cm fare um st r.cell.1 (t.lt.le.trans r.cell.2.2)).2
 have mul {a b:(fixed ℝ)} (e:(plg z.d.v a b)):(plg g.v (c* a) (c* b)):=by
  exact B36.scale (B35.weaken gd e) c0 cm
 exact ⟨B35.seq (mul l) lo,B35.seq hi (mul h')⟩
end VLModel
end OAI.NumberTheory.RankCircuits.Square
end
end
section
open OAI.NumberTheory.RankCircuits.NSA.Transfer OAI.NumberTheory.RankCircuits.NSA.Transfer.Prog
noncomputable section
namespace OAI.NumberTheory.RankCircuits
open NSA Growth ScaleSeq Square Igneous Freeze HX Pas
namespace Pas
set_option synthInstance.maxSize 2048 in
abbrev Radio (z:Archive) (p:HPrime):=(Arr (z.k.fin p) (Swarm z))
variable {z:Archive} (T:Torch z) {p:HPrime}
open NSA.Pin21 hiding im ad ask
open NSA.Pin25
variable {u w:Radio z p}
open NSA.ShelfModel Filter NF
private abbrev Sw44 {E:EC.Env} (J:EC.Job E) (S:Type):=
 J.Gal→ S→ Keys.Board J→ J.K
private abbrev Ra44 {E:EC.Env} (J:EC.Job E) (P:Nat.Primes) (S:Type):=
 FinEmb J.K P→ Sw44 J S
private def Bell44 {E:EC.Env} {J:EC.Job E} {P:Nat.Primes} {S:Type} (U:Ra44 J P S):Prop:=
 ∀ v σ i q, ‖verticalAt v σ (U v σ i q)‖=1
private abbrev ctx44 (z:Archive) (p:HPrime):=
 zu (fun _=>Type) (zu (fun _=>Nat.Primes) (zu (fun _=>EC.Job z.E) Prog.empty (job z.E)) p) z.Spect
private abbrev A44 (E:EC.Env):=Σ _:(Σ _:(Σ _:Unit,EC.Job E),Nat.Primes),Type
private abbrev channel44 {E:EC.Env} (r:A44 E):=Ra44 r.1.1.2 r.1.2 r.2
private abbrev withU44 (u:Radio z p):=zu channel44 (ctx44 z p) u
private abbrev withW44 (u w:Radio z p):=zu (fun r=>channel44 r.1) (withU44 u) w
def Ringing (u:Radio z p):Prop:=Prog.readProp _ (fun r=>Bell44 r.2) (withU44 u)
section
variable {j:Stage} {J:Sample→EC.Job z.E} {P:Sample→Nat.Primes} {S L:Sample→Type}
 {U W:∀i,Ra44 (J i) (P i) (S i)} {Y:∀i,Sw44 (J i) (S i)} {F:∀i,Keys.Action (J i) (L i)}
private lemma fld44 (a:Rep j (job z.E) J):Rep j z.k (fun i=>Igneous.Job.nf (J i)):=
 rep_read _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ models_empty a)
private lemma sen44 (a:Rep j (job z.E) J):Rep j (Igneous.Freeze.Sensor z.E) (fun i=>Keys.Board (J i)):=by
 have r:Rep j (masterN z.E) (fun i=>(J i).d):=rep_read _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ models_empty a)
 exact rep_arr (rep_std _ (Keys.Button z.E)) (EC.rep_hgrid r)
private lemma sw44 (a:Rep j (job z.E) J) (c:Rep j z.Spect S):
  Rep j (Swarm z) (fun i=>Sw44 (J i) (S i)):=
 rep_arr (rep_Gal (fld44 a)) (rep_arr c (rep_arr (sen44 a) (rep_K (fld44 a))))
private lemma rad44 (a:Rep j (job z.E) J) (b:Rep j p P) (c:Rep j z.Spect S):
  Rep j (Radio z p) (fun i=>Ra44 (J i) (P i) (S i)):=
 rep_arr (rep_fin (fld44 a) b) (sw44 a c)
private lemma ctxRep44 (a:Rep j (job z.E) J) (b:Rep j p P) (c:Rep j z.Spect S):
  Models j (ctx44 z p) (fun i=>⟨⟨⟨(),J i⟩,P i⟩,S i⟩):=
 models_push _ _ _ _ _ _ _ (NSA.Pin27.model₂ a b) c
private lemma uRep44 (a:Rep j (job z.E) J) (b:Rep j p P) (c:Rep j z.Spect S) (d:Rep j u U):
  Models j (withU44 u) (fun i=>⟨⟨⟨⟨(),J i⟩,P i⟩,S i⟩,U i⟩):=
 models_push _ _ _ _ _ _ _ (ctxRep44 a b c) d
private lemma wRep44 (a:Rep j (job z.E) J) (b:Rep j p P) (c:Rep j z.Spect S)
  (d:Rep j u U) (e:Rep j w W):
  Models j (withW44 u w) (fun i=>⟨⟨⟨⟨⟨(),J i⟩,P i⟩,S i⟩,U i⟩,W i⟩):=
 models_push _ _ _ _ _ _ _ (uRep44 a b c d) e
set_option maxHeartbeats 450000 in
private lemma bell44 (a:Rep j (job z.E) J) (b:Rep j p P) (c:Rep j z.Spect S) (d:Rep j u U):
 Tr j (Ringing u) (fun i=>Bell44 (U i)):=
by
 unfold Ringing
 have h:=tr_readProp (Sigma (@channel44 z.E)) (fun r=>Bell44 r.2) (withU44 u) _ (uRep44 a b c d)
 exact h
private lemma all44 (p:HPrime) (z:Archive):∃ (j:Stage) (J:Sample→EC.Job z.E) (P:Sample→Nat.Primes)
  (S:Sample→Type),Rep j (job z.E) J∧ Rep j p P∧ Rep j z.Spect S:=by
 obtain ⟨j,J,P,a,b⟩:=pair_rep_hy (job z.E) p
 obtain ⟨r,S,c⟩:=(rep_std j Type).exists_rep z.Spect
 exact ⟨_,_,_,_,a.reidx r,b.reidx r,c⟩
private lemma both44 (u w:Radio z p):∃ (j:Stage) (J:Sample→EC.Job z.E) (P:Sample→Nat.Primes)
  (S:Sample→Type) (U W:∀i,Ra44 (J i) (P i) (S i)),
  Rep j (job z.E) J∧ Rep j p P∧ Rep j z.Spect S∧ Rep j u U∧ Rep j w W:=by
 obtain ⟨j,J,P,S,a,b,c⟩:=all44 p z
 have t:=rad44 a b c
 obtain ⟨r,U,d⟩:=t.exists_rep u
 obtain ⟨s,W,e⟩:=(t.reidx r).exists_rep w
 exact ⟨_,_,_,_,_,_,(a.reidx r).reidx s,(b.reidx r).reidx s,(c.reidx r).reidx s,d.reidx s,e⟩
namespace Radio
scoped instance:One (Radio z p):=⟨Prog.read _ channel44 (fun _=>1) (ctx44 z p) _ (by
 obtain ⟨j,J,P,S,a,b,c⟩:=all44 p z
 exact Prog.fits _ _ _ _ _ _ (ctxRep44 a b c) (rad44 a b c))⟩
scoped instance:Mul (Radio z p):=⟨fun u w=>Prog.read _ (fun r=>channel44 r.1.1)
  (fun r=>r.1.2*r.2) (withW44 u w) _ (by
 obtain ⟨j,J,P,S,U,W,a,b,c,d,e⟩:=both44 u w
 exact Prog.fits _ _ _ _ _ _ (wRep44 a b c d e) (rad44 a b c))⟩
scoped instance:Inv (Radio z p):=⟨fun u=>Prog.read _ (fun r=>channel44 r.1)
  (fun r=>r.2⁻¹) (withU44 u) _ (by
 obtain ⟨j,J,P,S,U,W,a,b,c,d,e⟩:=both44 u u
 exact Prog.fits _ _ _ _ _ _ (uRep44 a b c d) (rad44 a b c))⟩
end Radio
open scoped Radio
private lemma one44 (a:Rep j (job z.E) J) (b:Rep j p P) (c:Rep j z.Spect S):
  Rep j (1:Radio z p) (fun i=>(1:Ra44 (J i) (P i) (S i))):=
 rep_read _ _ _ _ _ _ _ (ctxRep44 a b c)
private lemma mul44 (a:Rep j (job z.E) J) (b:Rep j p P) (c:Rep j z.Spect S)
  (d:Rep j u U) (e:Rep j w W):Rep j (u*w) (fun i=>U i*W i):=
 rep_read _ _ _ _ _ _ _ (wRep44 a b c d e)
private lemma inv44 (a:Rep j (job z.E) J) (b:Rep j p P) (c:Rep j z.Spect S)
  (d:Rep j u U):Rep j u⁻¹ (fun i=>(U i)⁻¹):=
 rep_read _ _ _ _ _ _ _ (uRep44 a b c d)
lemma Ringing.one:Ringing (1:Radio z p):=by
 obtain ⟨j,J,P,S,a,b,c⟩:=all44 p z
 apply (bell44 a b c (one44 a b c)).mpr
 exact .of_forall fun i v σ r s=>by simp
lemma Ringing.mul (h:Ringing u) (g:Ringing w):Ringing (u*w):=by
 obtain ⟨j,J,P,S,U,W,a,b,c,d,e⟩:=both44 u w
 apply (bell44 a b c (mul44 a b c d e)).mpr
 filter_upwards [(bell44 a b c d).mp h,(bell44 a b c e).mp g] with i h g
 intro v σ r s
 simp only [Pi.mul_apply,map_mul,norm_mul,h v σ r s,g v σ r s,one_mul]
lemma Ringing.inv (h:Ringing u):Ringing u⁻¹:=by
 obtain ⟨j,J,P,S,U,_,a,b,c,d,_⟩:=both44 u u
 apply (bell44 a b c (inv44 a b c d)).mpr
 filter_upwards [(bell44 a b c d).mp h] with i h
 intro v σ r s
 simp only [Pi.inv_apply,map_inv₀,norm_inv,h v σ r s,inv_one]
lemma Ringing.cancel (h:Ringing u):u* u⁻¹= 1:=by
 obtain ⟨j,J,P,S,U,_,a,b,c,d,_⟩:=both44 u u
 apply ((mul44 a b c d (inv44 a b c d)).eq_iff (one44 a b c)).mpr
 filter_upwards [(bell44 a b c d).mp h] with i h
 funext v σ r s
 exact mul_inv_cancel₀ (show U i v σ r s≠0 by
  intro e
  have m:=h v σ r s
  simp [e] at m)
private lemma comm44 (u w:Radio z p):u*w=w*u:=by
 obtain ⟨j,J,P,S,U,W,a,b,c,d,e⟩:=both44 u w
 exact ((mul44 a b c d e).eq_iff (mul44 a b c e d)).mpr (.of_forall fun i=>mul_comm ..)
open NSA.Pin21 hiding im ad ask
open NSA.Pin25
set_option maxHeartbeats 800000 in
private lemma keys44 (a:Rep j (job z.E) J) (l:Rep j (Rest z) L):
 Rep j (console z.E (Rest z)) (fun i=>Keys.Action (J i) (L i)):=
by
 let env:=Pin21.ad (Pin21.ad start (job z.E)) (Rest z)
 have e:env.valid j (fun i=>⟨⟨(),J i⟩,L i⟩):=⟨⟨rfl,a⟩,l⟩
 exact (Pin21.im env (console z.E (Rest z))).val.get e
set_option maxHeartbeats 850000 in
private lemma getT44 (u w:Radio z p):∃ (j:Stage) (J:Sample→EC.Job z.E) (P:Sample→Nat.Primes)
  (S L:Sample→Type) (F:∀i,Keys.Action (J i) (L i)) (U W:∀i,Ra44 (J i) (P i) (S i)),
  Rep j (job z.E) J∧ Rep j p P∧ Rep j z.Spect S∧ Rep j (Rest z) L∧
  Rep j T.keys F∧ Rep j u U∧ Rep j w W∧ (∀i,Finite (S i))∧ (∀i,Finite (L i)):=by
 obtain ⟨j,J,P,S,U,W,a,b,c,d,e⟩:=both44 u w
 obtain ⟨r,L,l⟩:=(rep_std j Type).exists_rep (Rest z)
 obtain ⟨s,F,f⟩:=(keys44 (a.reidx r) l).exists_rep T.keys
 have m:=(c.reidx r).reidx s
 have n:=l.reidx s
 obtain ⟨q,_,h⟩:=reindex_of_eventually (((rep_finite m).mp (inferInstance:HFinite z.Spect).out).and
  ((rep_finite n).mp (inferInstance:HFinite (Rest z)).out))
 exact ⟨_,_,_,_,_,_,_,_,((a.reidx r).reidx s).reidx q,((b.reidx r).reidx s).reidx q,
  m.reidx q,n.reidx q,f.reidx q,((d.reidx r).reidx s).reidx q,((e.reidx r).reidx s).reidx q,
  fun i=>(h i).1,fun i=>(h i).2⟩
private abbrev rig44 (T:Torch z) (u:Radio z p):=
 zu (fun r=>Ra44 r.1.1.1.1.2 r.1.1.1.2 r.1.1.2)
  (zu (fun r=>Keys.Action r.1.1.1.2 r.2) (zu (fun _=>Type) (ctx44 z p) (Rest z)) T.keys) u
set_option maxHeartbeats 700000 in
private lemma rigRep44 (a:Rep j (job z.E) J) (b:Rep j p P) (c:Rep j z.Spect S)
  (l:Rep j (Rest z) L) (f:Rep j T.keys F) (d:Rep j u U):
  Models j (rig44 T u) (fun i=>⟨⟨⟨⟨⟨⟨(),J i⟩,P i⟩,S i⟩,L i⟩,F i⟩,U i⟩):=
 models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _
  (ctxRep44 a b c) l) f) d
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 1600000 in
def tuner (T:Torch z) (u:Radio z p):z.main.localMat p:=
 Prog.read _ (fun r=>FlightRep.Box (Igneous.Job.nf r.1.1.1.1.1.2) (r.1.1.1.2× r.1.1.2) r.1.1.1.1.2)
  (fun r v σ=>bundle (fun i=>Keys.mat r.1.2 (r.2 v σ i)))
  (rig44 T u) (z.main.localMat p) (by
   obtain ⟨j,J,P,S,L,F,U,W,a,b,c,l,f,d,e,t,m⟩:=getT44 T u u
   have hh:=fld44 a
   have hL:=rep_prod c l
   exact Prog.fits _ _ _ _ _ _ (rigRep44 T a b c l f d)
    (rep_arr (rep_fin hh b) (rep_arr (rep_Gal hh) (rep_mat hh hL hL))))
set_option maxHeartbeats 850000 in
private lemma tun44 (a:Rep j (job z.E) J) (b:Rep j p P) (c:Rep j z.Spect S)
  (l:Rep j (Rest z) L) (f:Rep j T.keys F) (d:Rep j u U):
  Rep j (tuner T u) (fun i v σ=>bundle (fun x=>Keys.mat (F i) (U i v σ x))):=
 rep_read _ _ _ _ _ _ _ (rigRep44 T a b c l f d)
open FlightRep Classical
private lemma diag44 {E:EC.Env} {J:EC.Job E} {S L:Type} (f:Keys.Action J L):
  bundle (fun _:S=>Keys.mat f 1)=(letI:=Classical.typeDecidableEq (S×L);(1:Matrix (S×L) (S×L) J.K)):=by
 letI:=Classical.typeDecidableEq (S×L)
 simp_rw [Keys.mat_one]
 ext ⟨i,j⟩ ⟨i',j'⟩
 by_cases a:i=i'<;> by_cases b:j=j'<;> simp [bundle_apply,Matrix.one_apply,a,b]
private lemma matrix44 {E:EC.Env} {J:EC.Job E} {S L:Type}
  (f:Keys.Action J L) (s:Finite S) (l:Finite L)
  (x y:S→Keys.Board J→J.K) (ff:Fintype (S×L)):
  (letI:=ff;bundle (fun a=>Keys.mat f (x a*y a))=
   bundle (fun a=>Keys.mat f (x a))*bundle (fun a=>Keys.mat f (y a))):=by
 letI:=Fintype.ofFinite S
 letI:=Fintype.ofFinite L
 obtain rfl:=Subsingleton.elim ff (instFintypeProd S L)
 simp_rw [Keys.mat_mul]
 exact bundle_mul ..
set_option maxHeartbeats 1200000 in
lemma tuner_one:tuner T (1:Radio z p)= 1:=by
 obtain ⟨j,J,P,S,L,F,_,_,a,b,c,l,f,_,_,_,_⟩:=getT44 T (1:Radio z p) 1
 have k:=fld44 a
 have m:=rep_prod c l
 have r:=rep_mat k m m
 have g:=rep_Gal k
 have t:=rep_iconst (rep_fin k b) (rep_arr g r) (rep_iconst g r (rep_matrixOne k m))
 apply ((tun44 T a b c l f (one44 a b c)).eq_iff t).mpr
 refine .of_forall fun i=>?_
 funext v σ
 exact diag44 (F i)
set_option maxHeartbeats 1400000 in
lemma tuner_mul (u w:Radio z p):tuner T (u*w)= tuner T u* tuner T w:=by
 obtain ⟨j,J,P,S,L,F,U,W,a,b,c,l,f,d,e,t,m⟩:=getT44 T u w
 have r:=rep_prod c l
 have fi:∀i,Finite (S i× L i):=fun i=>by letI:=t i;letI:=m i;infer_instance
 have y:=loc (fld44 a) r b (tun44 T a b c l f d) (tun44 T a b c l f e) z.main.finite.out fi
 apply ((tun44 T a b c l f (mul44 a b c d e)).eq_iff y).mpr
 refine .of_forall fun i=>?_
 funext v σ
 exact matrix44 (F i) (t i) (m i) (U i v σ) (W i v σ) (@Fintype.ofFinite _ (fi i))
set_option maxHeartbeats 1200000 in
lemma Ringing.ok (hp:TestPrime z.E p) (h:Ringing u):z.main.OkLocal (tuner T u):=by
 obtain ⟨j,J,P,S,L,F,U,_,a,b,c,l,f,d,_,_,m⟩:=getT44 T u u
 apply (ol (fld44 a) (rep_prod c l) b (tun44 T a b c l f d)).mpr
 filter_upwards [(bell44 a b c d).mp h,(Pin27.predRep₂ (fun (x:EC.Job z.E) q=>x.Test q) a b).mp hp] with i h hp
 letI:=m i
 intro v σ x y
 change ‖v (σ (bundle (fun k=>Keys.mat (F i) (U i v σ k)) x y))‖≤1
 rw [bundle_apply,←verticalAt_apply]
 split
 · exact Keys.floor_mat _ hp _ (fun q=>(h _ _ _ q).le) ..
 · simp
set_option synthInstance.maxSize 2048 in
lemma Ringing.unit (hp:TestPrime z.E p) (h:Ringing u):z.main.UnitLocal (tuner T u):=
 ⟨h.ok T hp,_,h.inv.ok T hp,by rw [← tuner_mul,h.cancel,tuner_one]⟩
private abbrev airCtx44 (p:HPrime) (b:Swarm z) (j:Hy ℤ):=
 zu (fun _=>ℤ) (zu (fun r=>Sw44 r.1.1.2 r.2) (ctx44 z p) b) j
private lemma airRep44 {b:Swarm z} {t:Hy ℤ} {n:Sample→ℤ}
  (a:Rep j (job z.E) J) (q:Rep j p P) (c:Rep j z.Spect S)
  (l:Rep j b Y) (e:Rep j t n):
  Models j (airCtx44 p b t) (fun i=>⟨⟨⟨⟨⟨(),J i⟩,P i⟩,S i⟩,Y i⟩,n i⟩):=
 models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (ctxRep44 a q c) l) e
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 850000 in
def broadcast (p) (j:(fixed ℤ)) (b:Swarm z):Radio z p:=
 Prog.read _ (fun r=>Ra44 r.1.1.1.1.2 r.1.1.1.2 r.1.1.2)
  (fun r v σ=>r.1.2 (tag v r.2 σ))
  (airCtx44 p b j) (Radio z p) (by
   obtain ⟨k,J,P,S,a,v,c⟩:=all44 p z
   obtain ⟨r,Y,l⟩:=(sw44 a c).exists_rep b
   obtain ⟨s,N,t⟩:=(rep_std r.stage ℤ).exists_rep j
   have g:=(a.reidx r).reidx s
   have q:=(v.reidx r).reidx s
   have m:=(c.reidx r).reidx s
   exact Prog.fits _ _ _ _ _ _ (airRep44 g q m (l.reidx s) t) (rad44 g q m))
set_option synthInstance.maxSize 2048 in
def emit (p) (a:Vibe z):Radio z p:=broadcast p 0 (uniform a)
open NSA.Pin27
set_option maxHeartbeats 1600000 in
private lemma rt44 {s:Stage} {K:Sample→StationField} {N:Sample→Type} {q:Sample→Nat.Primes}
  {a:Sample→ℤ} {X:∀i,Box (K i) (N i) (q i)} {z:Params} {p:HPrime} {j:Hy ℤ} {A:z.localMat p}
  (h:Rep s z.k K) (l:Rep s z.L N) (m:Rep s p q) (u:Rep s A X) (e:Rep s j a):
  Rep s (z.retag j A) (fun i v σ=>X i v (tag v (a i) σ)):=by
 have b:=rep_mat h l l
 have g:=rep_Gal h
 have f:=rep_fin h m
 unfold Params.retag
 refine opack_rep _ _ _ _ _ (fun i v σ=>X i v (tag v (a i) σ)) f (rep_arr g b) ?_
 intro v r x t
 have d:=rep_ieval (f.reidx r) ((rep_arr g b).reidx r) (u.reidx r) t
 refine opack_rep _ _ _ _ _ (fun i σ=>X (r i) (x i) (tag (x i) (a (r i)) σ)) (g.reidx r) (b.reidx r) ?_
 intro σ w y o
 refine rep_ieval ((g.reidx r).reidx w) ((b.reidx r).reidx w) (d.reidx w) ?_
 exact rep_read _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _
  (models_push _ _ _ _ _ _ _ (NSA.Pin27.model₂ ((h.reidx r).reidx w) ((m.reidx r).reidx w)) (t.reidx w)) ((e.reidx r).reidx w)) o)
set_option maxHeartbeats 850000 in
private lemma air44 {b:Swarm z} {t:Hy ℤ} {n:Sample→ℤ}
  (a:Rep j (job z.E) J) (q:Rep j p P) (c:Rep j z.Spect S)
  (l:Rep j b Y) (e:Rep j t n):Rep j (broadcast p t b) (fun i (v:FinEmb (J i).K (P i)) σ=>Y i (tag v (n i) σ)):=
 rep_read _ _ _ _ _ _ _ (airRep44 a q c l e)
private lemma un44 {k:NF} {K:Sample→StationField} {x:k.K} {b:∀i,(K i).K}
   (h:Rep j k K) (l:Rep j x b) (w:Rep j p P):Tr j (UnitOver p x)
   (fun i=>b i≠0∧∀σ:FinEmb (K i).K (P i),‖σ (b i)‖=1):=by
 let e:=models_push _ (fun _=>Nat.Primes) _ _ p _ P (Pin27.extModel (F:=StationField.K) h l) w
 apply tr_and _ _ _ _
 · exact tr_not _ _ (l.eq_iff (NF.rep_fieldZero h))
 · exact tr_readProp _ (fun r:Σ _:Pin27.Ext StationField.K,Nat.Primes=>
    ∀σ:FinEmb r.1.1.2.K r.2,‖σ r.1.2‖=1) _ _ e
private lemma cool44 {b:Swarm z} (a:Rep j (job z.E) J) (q:Rep j p P)
  (c:Rep j z.Spect S) (l:Rep j b Y):
  Tr j (Cooled p b) (fun i=>∀σ x y,Y i σ x y≠0∧ ∀v:FinEmb (J i).K (P i),‖v (Y i σ x y)‖=1):=by
 have k:=fld44 a
 have v:=rep_Gal k
 have r:=sen44 a
 have w:=rep_K k
 have g:=rep_arr r w
 refine tr_all _ _ _ _ v ?_
 intro σ e X h
 have u:=rep_ieval (v.reidx e) ((rep_arr c g).reidx e) (l.reidx e) h
 refine tr_all _ _ _ _ (c.reidx e) ?_
 intro x o D hx
 have t:=rep_ieval ((c.reidx e).reidx o) ((g.reidx e).reidx o) (u.reidx o) hx
 refine tr_all _ _ _ _ ((r.reidx e).reidx o) ?_
 intro y m Z hy
 exact un44 (((k.reidx e).reidx o).reidx m) (rep_ieval (((r.reidx e).reidx o).reidx m)
  (((w.reidx e).reidx o).reidx m) (t.reidx m) hy) (((q.reidx e).reidx o).reidx m)
lemma ringing_broadcast {b:Swarm z} (h:Cooled p b) (j):Ringing (broadcast p j b):=by
 obtain ⟨k,J,P,S,a,v,c⟩:=all44 p z
 obtain ⟨r,Y,l⟩:=(sw44 a c).exists_rep b
 obtain ⟨s,N,t⟩:=(rep_std r.stage ℤ).exists_rep j
 have g:=(a.reidx r).reidx s
 have q:=(v.reidx r).reidx s
 have m:=(c.reidx r).reidx s
 apply (bell44 g q m (air44 g q m (l.reidx s) t)).mpr
 exact ((cool44 g q m (l.reidx s)).mp h).mono fun _ e _ _ i w=>(e _ i w).2 _
set_option maxHeartbeats 850000 in
private lemma br44 {b:Swarm z} (a:Rep j (job z.E) J) (c:Rep j z.Spect S)
  (l:Rep j (Rest z) L) (f:Rep j T.keys F) (d:Rep j b Y):
  Rep j (T.branch b) (fun i σ=>bundle (fun x=>Keys.mat (F i) (Y i σ x))):=
 rep_read _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _
  (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _
   (models_push _ _ _ _ _ _ _ models_empty a) c) l) f) d)
set_option maxHeartbeats 520000 in
private lemma retag44 {b:Swarm z} {t:Hy ℤ} {n:Sample→ℤ}
  (a:Rep j (job z.E) J) (q:Rep j p P) (c:Rep j z.Spect S)
  (l:Rep j (Rest z) L) (f:Rep j T.keys F) (d:Rep j b Y) (e:Rep j t n):
  Rep j (z.main.retag t (z.main.atPrime p (T.branch b)))
   (fun i (v:FinEmb (J i).K (P i)) σ=>bundle (fun x=>Keys.mat (F i) (Y i (tag v (n i) σ) x))):=by
 have g:=fld44 a
 have m:=rep_prod c l
 have k:=rep_iconst (rep_fin g q) (rep_arr (rep_Gal g) (rep_mat g m m)) (br44 T a c l f d)
 exact rt44 g m q (z:=z.main.toParams) (A:=z.main.atPrime p (T.branch b)) k e
set_option maxHeartbeats 550000 in
private lemma eqSample44 {b:Swarm z} {t:Hy ℤ} {n:Sample→ℤ}
  (a:Rep j (job z.E) J) (q:Rep j p P) (c:Rep j z.Spect S)
  (l:Rep j (Rest z) L) (f:Rep j T.keys F) (d:Rep j b Y) (e:Rep j t n):
  tuner T (broadcast p t b)=z.main.retag t (z.main.atPrime p (T.branch b)):=
 Rep.unique (tun44 T a q c l f (air44 a q c d e)) (retag44 T a q c l f d e)
set_option maxHeartbeats 1400000 in
private lemma eq44 (p:HPrime) (b:Swarm z) (j:Hy ℤ):
  tuner T (broadcast p j b)=z.main.retag j (z.main.atPrime p (T.branch b)):=by
 obtain ⟨k,J,P,S,L,F,_,_,a,v,c,l,f,_,_,_,_⟩:=getT44 T (1:Radio z p) 1
 obtain ⟨r,Y,u⟩:=(sw44 a c).exists_rep b
 obtain ⟨s,N,t⟩:=(rep_std r.stage ℤ).exists_rep j
 have g:=(a.reidx r).reidx s
 have q:=(v.reidx r).reidx s
 have m:=(c.reidx r).reidx s
 have o:=(l.reidx r).reidx s
 have d:=(f.reidx r).reidx s
 exact eqSample44 T g q m o d (u.reidx s) t
end
open scoped Radio
lemma ringing_emit {a} (h:Cooled p (uniform a)):Ringing (emit (z:=z) p a):=
 ringing_broadcast h 0
namespace Deck
variable {p:HPrime} {u w:Radio z p} {X:z.main.H.Obj} (K:Deck z p X)
set_option synthInstance.maxSize 2048 in
def play (u:Radio z p):X.Aut:=K.unit (tuner T u)
set_option maxHeartbeats 1200000 in
theorem legal_play:Legal (@play z T):=by
 refine legal_fun fun _ _ p=>plot_fun fun _ r _ x=>plot_fun fun _ u _ k=>plot_fun fun I j y m=>?_
 have q:=((p.reindex r).reindex u).reindex j
 have f:=((legal_unit.map q).app ((x.reindex u).reindex j)).app (k.reindex j)
 apply f.app
 unfold tuner
 apply plot_read
 apply plot_push
 · apply plot_push
   · apply plot_push
     · apply plot_push
       · apply plot_push
         · exact (legal_all _).plot
         exact q
       exact legal_auto _ _
     exact legal_auto _ _
   exact legal_auto _ _
 exact m
lemma play_one:K.play T 1= 1:=by rw [play,tuner_one,K.unit_one]
set_option synthInstance.maxSize 2048 in
lemma play_mul (h:Ringing u) (g:Ringing w):K.play T (u*w)= K.play T u* K.play T w:=by
 rw [play,tuner_mul,K.unit_mul (h.unit T K.test) (g.unit T K.test)]
 rfl
lemma play_comm (h:Ringing u) (g:Ringing w):Commute (K.play T u) (K.play T w):=by
 show _* _= _* _
 rw [← play_mul T K h g,← play_mul T K g h,comm44 u w]
lemma play_inv (h:Ringing u):K.play T u⁻¹= (K.play T u)⁻¹:=by
 apply (inv_eq_of_mul_eq_one_right _).symm
 rw [← play_mul T K h h.inv,h.cancel,K.play_one]
lemma play_hom (h:Ringing u):(K.play T u).hom= K.spin (tuner T u):=
 K.unit_hom (h.unit T K.test)
lemma play_emit (a):K.play T (emit p a)= K.wind T (uniform a):=by
 unfold play wind
 rw [emit,eq44,Params.retag_zero_tag]
variable [PlaceAPI]
lemma play_broadcast {b} (h:Cooled p b) (j):
  K.play T (broadcast p j b)= (K.retag j).wind T b:=by
 rw [play,wind,K.retag_unit j (h.unitLocal T K.test)]
 rw [eq44]
lemma play_rock (j k):
  K.play T (broadcast p j (T.rock k))= (K.retag j).gun T k:=
 K.play_broadcast T (T.rock_cooled K.test k) j
lemma gun_comm (i k j l):
  Commute ((K.retag i).gun T k) ((K.retag j).gun T l):=by
 rw [← play_rock,← play_rock]
 exact K.play_comm T (ringing_broadcast (T.rock_cooled K.test k) _)
  (ringing_broadcast (T.rock_cooled K.test l) _)
end Deck
end Pas
end OAI.NumberTheory.RankCircuits
end
end
end
section
-- SPDX-License-Identifier: Apache-2.0
-- openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.PF
open OAI.NumberTheory.Transcendence.Tensor
open Real (log exp)
variable {V S K:Type} [Field K] {P:Market V S}
open Filter Topology
lemma max_two {A B:Type*} [TopologicalSpace A] [TopologicalSpace B]
  [CompactSpace A] [CompactSpace B] [Nonempty A] [Nonempty B]
  (f:A→B→ℝ) (c:Continuous (Function.uncurry f)):
  ∃ x y,∀ a b,f a b≤f x y:=by
 obtain ⟨⟨x,y⟩,_,h⟩:=isCompact_univ.exists_isMaxOn Set.univ_nonempty c.continuousOn
 exact ⟨x,y,fun a b=>h (Set.mem_univ (a,b))⟩
structure Auction {A E:Type*} [TopologicalSpace A]
  (f:A→Stock E) (score:A→ℝ):Prop where
 offers:Offers f
 nn: ∀ a,0≤f a
 cont:Continuous score
 mix: ∀ a b,∀ t:ℝ,0≤t→t≤1→
  ∃ c,f c=t•f a+(1-t)•f b∧t*score a+(1-t)*score b≤ score c
namespace Session
variable (s:Session P K)
def Exchange (x y z:Stock (Goods S K)) (g:ℝ):Prop:=
 ∀ b,0≤b→ ∀ r:ℝ,0< r→ ∃ t:ℝ,0≤t∧t≤1∧
  s.Q (b+r•x)+r*g≤ s.Q (b+r•(t•y+(1-t)•z))
def Stable (p:(Goods S K)→ℝ):Prop:=
 ∀ x y z g,s.Exchange x y z g→
  bill p x+g≤ max (bill p y) (bill p z)
variable {A:Type*} [TopologicalSpace A] {f:A→Stock (Goods S K)} {score:A→ℝ}
private structure Best (f:A→Stock (Goods S K)) (score:A→ℝ) (p:Penalty (Goods S K))
  (a:A) (m:Stock (Goods S K)):Prop where
 ok:p.Ok m
 top (b:A) (n:Stock (Goods S K)) (hn:p.Ok n):
  s.Q (f b+n)+score b- p.cost n≤
   s.Q (f a+m)+score a- p.cost m
variable {s} (h:Auction f score) {p:Penalty (Goods S K)} {a:A} {m:Stock (Goods S K)}
include h
private lemma clears (hb:s.Best f score p a m) (hi:p.Inside m)
  (hf: ∀ a,On p.s (f a)) (b:A):
  bill (p.price m) (f b)+score b≤bill (p.price m) (f a)+score a:=by
 by_contra! hh
 have hd:bill (p.price m) (f a- f b)< score b- score a:=by
  rw [map_sub]
  linarith
 have hon:=(hf a).sub (hf b)
 have hp: ∀ᶠ t in 𝓝[>] (0:ℝ),t∈Set.Ioc (0:ℝ) 1:=
  Ioc_mem_nhdsGT zero_lt_one
 obtain ⟨t,⟨⟨ht,ht'⟩,ho⟩,he⟩:=
  ((hp.and (p.feasible hi hon)).and (p.expense m hon hd)).exists
 obtain ⟨c,hc,hs⟩:=h.mix b a t ht.le ht'
 have v:=hb.top c _ ho
 rw [show f c+(m+t•(f a- f b))=f a+m by rw [hc]; module] at v
 nlinarith only [v,hs,he,ht]
private lemma obeys (hb:s.Best f score p a m) (hi:p.Inside m)
   {x y z g} (hx:On p.s x) (hy:On p.s y) (hz:On p.s z) (he:s.Exchange x y z g):
   let q:=bill (p.price m)
   q x+g≤ max (q y) (q z):=by
 intro q
 by_contra! hh
 have h1:q (y-x)< g:=by rw [map_sub]; linarith only [(max_lt_iff.mp hh).1]
 have h2:q (z-x)< g:=by rw [map_sub]; linarith only [(max_lt_iff.mp hh).2]
 have hn:On p.s (-x):=by simpa using hx.smul (-1)
 obtain ⟨r,hr,hw,hY,hZ,eY,eZ⟩:
     ∃ r:ℝ,0< r∧p.Ok (m+r• -x)∧p.Ok (m+r•(y-x))∧p.Ok (m+r•(z-x))∧
      p.cost (m+r•(y-x))< p.cost m+r*g∧
      p.cost (m+r•(z-x))< p.cost m+r*g:=by
   apply Eventually.exists (f:=𝓝[>] (0:ℝ))
   filter_upwards [self_mem_nhdsWithin,p.feasible hi hn,p.feasible hi (hy.sub hx),
     p.feasible hi (hz.sub hx),p.expense m (hy.sub hx) h1,p.expense m (hz.sub hx) h2]
     with _ a b c d e f using ⟨a,b,c,d,e,f⟩
 obtain ⟨t,t0,t1,ht⟩:=he _ (add_nonneg (h.nn a) hw.lo) r hr
 let Y:=m+r•(y-x)
 let Z:=m+r•(z-x)
 rw [show f a+(m+r• -x)+r•x=f a+m by module,
     show f a+(m+r• -x)+r•(t•y+(1- t)•z)=
      f a+(t•Y+(1-t)•Z) by dsimp [Y,Z]; module] at ht
 have htop:=hb.top a _ (p.mix_ok hY hZ t0 t1)
 have cv:=p.convex t0 t1 Y Z
 unfold Y Z at cv ht
 rcases t0.eq_or_lt with ht0|ht0
 · rw [← ht0] at cv ht htop
   linarith only [ht,htop,cv,eZ]
 linarith only [ht,htop,cv,mul_lt_mul_of_pos_left eY ht0,
   mul_le_mul_of_nonneg_left eZ.le (sub_nonneg.mpr t1)]
omit h
private def weight (s:Session P K) (i:Goods S K):=
 |s.k*s.high i| + P.spread*size i+1
include h
variable [Fintype V] [Nonempty V]
private lemma inside (hb:s.Best f score p a m) (hw:p.w=s.weight):
   p.Inside m:=by
 refine ⟨hb.ok,fun i hi=> ?_⟩
 let z:=m+(p.δ- m i)•lot i
 obtain ⟨hz,e⟩:=p.reset hb.ok hi
 have ht:p.w i/ p.δ*(m i- p.δ)^2≤ s.Q (f a+m)- s.Q (f a+z):=by
   linarith [hb.top a _ hz]
 have hd:=smul_nonneg p.small.le (lot_nn i)
 have hsz:=size_nonneg i
 have hsp:=P.spread_pos
 have hp:=p.small
 rw [hw,weight] at ht
 constructor
 · refine lt_of_le_of_ne (hb.ok.lo i) (fun h0=> ?_)
   have hi':m i=0:=h0.symm
   rw [hi'] at ht
   have h1:=(s.Q_inc (add_nonneg (h.nn a) hb.ok.lo) hd).1
   rw [map_smul,bill_lot,smul_eq_mul,
    show f a+m+p.δ•lot i=f a+z by simp [z,hi',add_assoc]] at h1
   field_simp at ht
   rw [zero_sub,neg_sq] at ht
   have bo:=(mul_le_mul_of_nonneg_right (neg_le_abs (s.k*s.high i)) hp.le)
   linarith only [ht,mul_le_mul_of_nonneg_left h1 hp.le,
    mul_le_mul_of_nonneg_right bo hp.le,mul_nonneg (mul_nonneg hsp.le hsz) (sq_nonneg p.δ),
    pow_pos hp 2]
 · refine lt_of_le_of_ne (hb.ok.hi i) (fun hi'=> ?_)
   rw [hi'] at ht
   have h0:0≤f a+z:=add_nonneg (h.nn a) hz.lo
   have h1:=(s.Q_inc h0 hd).2
   rw [show f a+z+p.δ•lot i=f a+m by unfold z; rw [hi']; module] at h1
   simp only [map_smul,bill_lot,smul_eq_mul] at h1
   field_simp at ht
   linarith only [h1,ht,mul_le_mul_of_nonneg_right (le_abs_self (s.k*s.high i)) hp.le,hp]
private lemma near (hb:s.Best f score p a m) (b:A):
  s.Q (f b)+score b≤ s.Q (f a)+score a+2*p.δ*(P.spread* ∑ i∈p.s,size i):=by
 have hsz:bill size m≤2*p.δ* ∑ i∈p.s,size i:=by
  rw [hb.ok.on.cost,Finset.mul_sum]
  exact Finset.sum_le_sum (fun i _=>mul_le_mul_of_nonneg_right (hb.ok.hi i) (size_nonneg _))
 linarith only [(s.Q_inc (h.nn b) hb.ok.lo).1,(s.Q_inc (h.nn a) hb.ok.lo).2,
  hb.top b m hb.ok,mul_le_mul_of_nonneg_left hsz P.spread_pos.le]
variable [CompactSpace A] [Nonempty A] (s)
private lemma exists_best (p:Penalty (Goods S K)): ∃ a m,s.Best f score p a m:=by
 have c:Continuous (fun w:A×p.Dom=>
   s.Q (f w.1+p.stock w.2)+score w.1- p.cost (p.stock w.2)):=by
  apply Continuous.sub _ (p.continuous.comp continuous_snd)
  apply Continuous.add _ (h.cont.comp continuous_fst)
  exact s.cont ((h.offers.comp continuous_fst).add (p.offers.comp continuous_snd))
   (fun w=>add_nonneg (h.nn _) (p.stock_ok _).lo)
 obtain ⟨a,t,ht⟩:=max_two
  (fun a t=>s.Q (f a+p.stock t)+score a- p.cost (p.stock t)) c
 refine ⟨a,p.stock t,p.stock_ok t,fun b n hn=> ?_⟩
 obtain ⟨u,rfl⟩:=p.exists_stock hn
 exact ht b u
theorem tangent: ∃ (p:Goods S K→ℝ) (a:A),s.Stable p∧
   (∀ b,s.Q (f b)+score b≤ s.Q (f a)+score a)∧
   (∀ b,bill p (f b)+score b≤bill p (f a)+score a):=by
 let I:=Finset (Goods S K)×ℕ
 let d (i:I):=P.spread* ∑ j∈i.1,size j
 have hd i:0≤d i:=
   mul_nonneg P.spread_pos.le (Finset.sum_nonneg (fun _ _=>size_nonneg _))
 let ε (i:I):=1/ ((i.2:ℝ)+1)
 have he i:0< ε i:=by unfold ε; positivity
 let p (i:I):Penalty (Goods S K):=
   { s:=i.1
     w:=s.weight
     pos:=fun e=>by unfold weight; have:=P.spread_pos; have he:=size_nonneg e; positivity
     δ:=ε i/ (2*(d i+1))
     small:=by have:=he i; have u:=hd i; positivity }
 choose a m hb using fun i=>exists_best s h (p i)
 have hi i:=inside h (hb i) rfl
 let q i:=(p i).price (m i)
 let l:=(atTop:Filter (Finset (Goods S K)))×ˢ (atTop:Filter ℕ)
 let u:=Ultrafilter.of l
 have le: ↑u≤(atTop:Filter (Finset (Goods S K)))×ˢ (atTop:Filter ℕ):=
   Ultrafilter.of_le l
 have hfst:Tendsto (Prod.fst:I→Finset (Goods S K)) u atTop:=
   tendsto_fst.mono_left le
 have hsnd:Tendsto (Prod.snd:I→ℕ) u atTop:=
   tendsto_snd.mono_left le
 have te:Tendsto ε u (𝓝 0):=
   tendsto_one_div_add_atTop_nhds_zero_nat.comp hsnd
 obtain ⟨a',_,hta⟩:=isCompact_univ.ultrafilter_le_nhds (u.map a) (by simp)
 change Tendsto a u (𝓝 a') at hta
 choose q' tq using fun j=>limit_between (u:=u) tendsto_const_nhds tendsto_const_nhds
   (f:=fun i=>q i j)
   (a:=fun _=> -(2*s.weight j)) (b:=fun _=>2*s.weight j)
   (Eventually.of_forall (fun i=>abs_le.mp ((p i).bound (hb i).ok j)))
 have tc x:Tendsto (fun i=>bill (q i) x) u (𝓝 (bill q' x)):=by
   simp only [(on_support x).cost]
   exact tendsto_finsetSum _ (fun j _=>tendsto_const_nhds.mul (tq j))
 have ts:=(h.cont.tendsto a').comp hta
 refine ⟨q',a',?_,fun b=> ?_,fun b=> ?_⟩
 · intro x y z g ex
   apply le_of_tendsto_of_tendsto ((tc x).add_const g) ((tc y).max (tc z))
   filter_upwards [hfst.eventually (eventually_on x),hfst.eventually (eventually_on y),
     hfst.eventually (eventually_on z)] with i hx hy hz using
      obeys h (hb i) (hi i) hx hy hz ex
 · have ht:=((((s.cont h.offers h.nn).tendsto a').comp hta).add ts).add te
   rw [add_zero] at ht
   apply ge_of_tendsto' ht
   intro i
   refine (near h (hb i) b).trans (add_le_add le_rfl ?_)
   change 2*(ε i/ (2*(d i+1)))*d i≤ε i
   have:=hd i; have u:=he i; field_simp<;> linarith
 · have ta:Tendsto (fun i=>bill (q i) (f (a i))) u (𝓝 (bill q' (f a'))):=by
     obtain ⟨t,ht⟩:=h.offers.fin.exists
     simp only [(ht _).cost]
     exact tendsto_finsetSum _ (fun j _=>(((h.offers.cont j).tendsto a').comp hta).mul (tq j))
   apply le_of_tendsto_of_tendsto ((tc _).add_const _) (ta.add ts)
   exact (hfst.eventually h.offers.fin).mono (fun i hf=>clears h (hb i) (hi i) hf b)
end Session
end OAI.NumberTheory.RankCircuits.PF
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.PF
open OAI.NumberTheory.Transcendence.Tensor
open Real (log exp)
variable {V S A X Y Z K:Type} [Field K] {P:Market V S}
open OAI.NumberTheory.ExtendedRiemannHypothesis Filter Topology
namespace Session
variable {s:Session P K} {p:Goods S K→ℝ}
lemma Stable.one_way {x y g} (hp:s.Stable p)
  (h: ∀ b,0≤b→ ∀ r:ℝ,0< r→
    s.Q (b+r•x)+r*g≤ s.Q (b+r•y)):
  bill p x+g≤bill p y:=by
 rw [← max_self (bill p y)]
 exact hp x y y g (fun b hb r hr=>
  ⟨0,le_rfl,zero_le_one,by simpa using h b hb r hr⟩)
variable [Fintype V] [Nonempty V]
lemma Stable.mul (hp:s.Stable p) (x y:Goods S K):
  p (x*y)=p x+p y:=by
 have he (b) (hb:0≤b) (r:ℝ) (hr:0< r):
   s.Q (b+r•lot (x*y))=s.Q (b+r•(lot x+lot y)):=by
  obtain ⟨a,ha⟩:=P.realize hb
  obtain ⟨k,hk⟩:=P.exists_rate hr.le
  refine tendsto_nhds_unique (s.limit (ha.mul (.pow hk (x*y)))) ?_
  simpa only [smul_add,mul_pow] using s.limit (ha.mul ((Rate.pow hk x).mul (.pow hk y)))
 have h1:=hp.one_way (x:=lot (x*y)) (y:=lot x+lot y) (g:=0)
  (fun b hb r hr=>by simp [he b hb r hr])
 have h2:=hp.one_way (x:=lot x+lot y) (y:=lot (x*y)) (g:=0)
  (fun b hb r hr=>by simp [he b hb r hr])
 simp only [map_add,bill_lot,add_zero] at h1 h2
 exact le_antisymm h1 h2
omit [Fintype V] [Nonempty V] in
private lemma binary_many {x y z:Goods S K} {g:ℝ}
  (h: ∀ a,s.raw (a*x)+g≤ max (s.raw (a*y)) (s.raw (a*z)))
  (a:Goods S K) (k:ℕ):
  ∃ i j:ℕ,i+j=k∧
    s.raw (a*x^k)+k*g≤ s.raw (a*(y^i*z^j)):=by
 induction k generalizing a with
 | zero=>exact ⟨0,0,rfl,by simp⟩
 | succ k ih=>
  obtain ⟨i,j,e,hk⟩:=ih (a*x)
  rw [show a*x*x^k=a*x^(k+1) by rw [pow_succ]; ac_rfl,
     show a*x*(y^i*z^j)=a*(y^i*z^j)*x by ac_rfl] at hk
  rcases le_max_iff.mp (h (a*(y^i*z^j))) with h|h
  · refine ⟨i+1,j,by omega,?_⟩
    rw [pow_succ y,show a*(y^i*y*z^j)=a*(y^i*z^j)*y by ac_rfl]
    push_cast; linarith only [hk,h]
  · refine ⟨i,j+1,by omega,?_⟩
    rw [pow_succ z,← mul_assoc (y^i),← mul_assoc]
    push_cast; linarith only [hk,h]
lemma Stable.binary {x y z:Goods S K} {g:ℝ}
  (hp:s.Stable p)
  (h: ∀ a,s.raw (a*x)+g≤ max (s.raw (a*y)) (s.raw (a*z))):
  p x+g≤ max (p y) (p z):=by
 rw [← bill_lot p x,← bill_lot p y,← bill_lot p z]
 apply hp
 intro b hb r hr
 obtain ⟨a,ha⟩:=P.realize hb
 obtain ⟨k,hk⟩:=P.exists_rate hr.le
 choose i j e hh using fun n=>binary_many h (a n) (k n)
 obtain ⟨u,tu⟩:=limit_between (tendsto_const_nhds (x:=0)) hk
  (f:=fun n=>P.ρ n*i n) (Eventually.of_forall (fun n=>
   by
    constructor
    · exact mul_nonneg (P.ρpos n).le (Nat.cast_nonneg _)
    · rw [← e n,Nat.cast_add]
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (Nat.cast_nonneg _)) (P.ρpos n).le))
 have tv:Tendsto (fun n=>P.ρ n*j n) P.ultra (𝓝 (r-u)):=
  (hk.sub tu).congr (fun n=>by rw [← e n,Nat.cast_add]; ring)
 have hupos:=ge_of_tendsto' tu (show ∀ n,0≤P.ρ n*i n from fun n=>by exact mul_nonneg (P.ρpos n).le (Nat.cast_nonneg _))
 have hvpos:=ge_of_tendsto' tv (show ∀ n,0≤P.ρ n*j n from fun n=>by exact mul_nonneg (P.ρpos n).le (Nat.cast_nonneg _))
 refine ⟨u/r,by exact div_nonneg hupos hr.le,by exact (div_le_one hr).mpr (sub_nonneg.mp hvpos),?_⟩
 rw [smul_add,smul_smul,smul_smul,show r*(u/r)=u by exact mul_div_cancel₀ u hr.ne',show r*(1-u/r)=r-u by rw [mul_sub,mul_one,mul_div_cancel₀ u hr.ne']]
 apply le_of_tendsto_of_tendsto'
  ((s.limit (ha.mul (.pow hk x))).add (hk.mul_const g))
  (s.limit (ha.mul ((Rate.pow tu y).mul (.pow tv z))))
 intro n
 linarith only [mul_le_mul_of_nonneg_left (hh n) (P.ρpos n).le]
lemma Stable.equal {x y:Goods S K} {g:ℝ}
  (hp:s.Stable p)
  (h: ∀ a,s.raw (a*x)=s.raw (a*y)+g):
  p x=p y+g:=by
 have h1:=hp.binary (x:=x) (g:= -g) (y:=y) (z:=y) (fun a=>by rw [max_self]; linarith only [h a])
 have h2:=hp.binary (x:=y) (g:=g) (y:=x) (z:=x) (fun a=>by rw [max_self]; linarith only [h a])
 rw [max_self] at h1 h2; linarith
lemma Stable.smul (hp:s.Stable p) [Finite X] (L:Layout S X)
  {T:X→K} (ht:T≠0) {z:K} (hz:z≠0):
  p (pack L (smul_ne_zero hz ht))=p (pack L ht)+s.k*log (s.v z):=by
 refine hp.equal (fun a=> ?_)
 obtain ⟨Y,_,N,W,hw,rfl⟩:=presentation a
 let:=Fintype.ofFinite X
 rw [pack_mul,pack_mul,raw_pack,raw_pack,
  show tmul W (z•T)=z•tmul W T by ext; simp [mul_left_comm]]
 exact s.q_smul _ (tmul_ne_zero hw ht) hz
lemma Stable.add (hp:s.Stable p) [Finite X] (L:Layout S X)
  {T U:X→K} (ht:T≠0) (hu:U≠0) (ha:T+U≠0):
  p (pack L ha)≤ max (p (pack L ht)) (p (pack L hu))+P.fee:=by
 rw [← sub_le_iff_le_add,sub_eq_add_neg]
 refine hp.binary (fun a=> ?_)
 obtain ⟨Y,_,N,W,hw,rfl⟩:=presentation a
 let:=Fintype.ofFinite X
 have e:tmul W (T+U)=tmul W T+tmul W U:=by ext; simp [mul_add]
 rw [pack_mul,pack_mul,pack_mul,raw_pack,raw_pack,raw_pack,e,← sub_eq_add_neg,
  sub_le_iff_le_add]
 exact s.q_add _ (tmul_ne_zero hw ht) (tmul_ne_zero hw hu)
  (e ▸ tmul_ne_zero hw ha)
omit [Fintype V] [Nonempty V] in
private lemma log_small {k:ℕ→ℕ} {r}
  (hk:Tendsto (fun n=>P.ρ n*k n) P.ultra (𝓝 r)):
  Tendsto (fun n=>P.ρ n*log (k n+1)) P.ultra (𝓝 0):=by
 have h:=(P.ρsmall.mul (hk.add P.ρsmall)).sqrt.const_mul 2
 simp only [zero_mul,Real.sqrt_zero,mul_zero] at h
 refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
  (fun n=>mul_nonneg (P.ρpos n).le (Real.log_nonneg (by simp))) ?_
 intro n
 have l:=Real.log_le_rpow_div (x:=k n+1) (by positivity) (ε:=1/2) (by norm_num)
 rw [← Real.sqrt_eq_rpow] at l
 have hp:=P.ρpos n
 dsimp only
 rw [show P.ρ n*(P.ρ n*k n+P.ρ n)=(P.ρ n)^2*((k n:ℝ)+1) by ring,
  Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq hp.le]
 linarith only [mul_le_mul_of_nonneg_left l hp.le]
lemma Stable.kernel (hp:s.Stable p) [Fintype S] [Nonempty S] [Fintype X] [Fintype Y]
  {L:Layout S X} {N:Layout S Y}
  {T:X→K} {U:Y→K} (ht:T≠0) (hu:U≠0)
  {f:X×Y→K} (hf:(L.prod N).Pure f)
  (h: ∀ x,ColumnBound s.v s.na 1 (fun y=>f (x,y)))
  (hu': ∀ y,U y= ∑ x,T x*f (x,y)):
  p (pack N hu)≤p (pack L ht):=by
 rw [← bill_lot p,← bill_lot p (pack L ht),← add_zero (bill p _)]
 apply hp.one_way
 intro b hb r hr
 obtain ⟨a,ha⟩:=P.realize hb
 obtain ⟨k,hk⟩:=P.exists_rate hr.le
 rw [mul_zero,add_zero]
 let C:=P.spread*(Fintype.card (X×Y)+bits Y*Fintype.card S:ℕ)
 have hlim:=(s.limit (ha.mul (.pow hk (pack L ht)))).add ((log_small hk).const_mul C)
 rw [mul_zero,add_zero] at hlim
 apply le_of_tendsto_of_tendsto' (s.limit (ha.mul (.pow hk (pack N hu)))) hlim
 intro n
 obtain ⟨Z,_,R,W,hw,e⟩:=presentation (a n)
 rw [e,pack_pow,pack_pow,pack_mul,pack_mul,raw_pack,raw_pack]
 rw [mul_left_comm C,← mul_add]
 exact mul_le_mul_of_nonneg_left (s.q_exchange ht hu hf h hu' (k n) R hw) (P.ρpos n).le
end Session
end OAI.NumberTheory.RankCircuits.PF
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.PF
open OAI.NumberTheory.Transcendence.Tensor
open Real (log exp)
variable {V S A X Y Z K:Type} [Field K] {P:Market V S}
open OAI.NumberTheory.ExtendedRiemannHypothesis
section
variable {v:AbsoluteValue K ℝ} {na k} (p:QPrice S v na k)
def value:Goods S K→ℝ:=descend (fun L T=>p.real L T)
lemma value_pack [Finite X] (L:Layout S X) {T:X→K} (ht:T≠0):
  value p (pack L ht)=p.real L T:=by
 let:=Fintype.ofFinite X
 refine descend_pack _ ?_ L ht
 intro X Y _ _ L N T U _ _ e he h
 unfold QPrice.real
 rw [p.val_equiv e he h]
lemma value_mul (a b:Goods S K):
  value p (a*b)=value p a+value p b:=by
 obtain ⟨X,_,L,T,ht,rfl⟩:=presentation a
 obtain ⟨Y,_,N,U,hu,rfl⟩:=presentation b
 rw [pack_mul,value_pack,value_pack,value_pack,p.real_tmul L N ht hu]
lemma value_pow (a:Goods S K) (n:ℕ):
  value p (a^n)=n*value p a:=by
 induction n with
 | zero=>have h:=value_mul p 1 1; rw [one_mul] at h; rw [pow_zero,Nat.cast_zero,zero_mul]; linarith
 | succ n ih=>rw [pow_succ,value_mul]; push_cast; linarith only [ih]
end
namespace Session
abbrev Prices (s:Session P K):=QPrice S s.v s.na s.k
open scoped Classical
private def quoteVal (p:Goods S K→ℝ) [Finite X] (L:Layout S X) (T:X→K):
  WithBot ℝ:=
 if ht:T≠0 then (p (pack L ht):ℝ) else (⊥ :WithBot ℝ)
variable [Fintype V] [Nonempty V] [Fintype S] [Nonempty S]
private def price {s:Session P K} {p} (hp:s.Stable p):s.Prices where
 val:=quoteVal p
 val_eq_bot:=by simp [quoteVal]
 val_tmul:=by
  intro X Y _ _ L N T U
  rcases eq_or_ne T 0 with rfl|ht
  · rw [show tmul 0 U=(0:X×Y→K) by ext; simp]
    simp [quoteVal]
  rcases eq_or_ne U 0 with rfl|hu
  · rw [show tmul T 0=(0:X×Y→K) by ext; simp]
    simp [quoteVal]
  unfold quoteVal
  rw [dite_eq_left ht,dite_eq_left hu,dite_eq_left (tmul_ne_zero ht hu),
    ← pack_mul,hp.mul,WithBot.coe_add]
 val_smul:=by
  intro X _ L z T
  rcases eq_or_ne T 0 with rfl|ht
  · simp [quoteVal]
  rcases eq_or_ne z 0 with rfl|hz
  · simp [quoteVal,logBot,scaleBot]
  unfold quoteVal
  rw [dite_eq_left ht,dite_eq_left (smul_ne_zero hz ht),hp.smul L ht hz]
  simp [logBot,scaleBot,hz,add_comm]
 mono_kernel:=by
  intro X Y _ _ L N T U f hf hi he
  unfold quoteVal
  split
  · next hu=>
     have ht:T≠0:=by rintro rfl; apply hu; ext; simp [he]
     rw [dite_eq_left ht,WithBot.coe_le_coe]
     exact hp.kernel ht hu hf hi he
  · exact bot_le
 binary _ _:=by
  refine ⟨P.fee,?_⟩
  intro X _ L _ T U
  have hfee:(0:WithBot ℝ)≤ ↑P.fee:=WithBot.coe_le_coe.mpr P.fee_pos.le
  rcases eq_or_ne T 0 with rfl|ht
  · rw [zero_add]
    exact (le_max_right ..).trans (le_add_of_nonneg_right hfee)
  rcases eq_or_ne U 0 with rfl|hu
  · rw [add_zero]
    exact (le_max_left ..).trans (le_add_of_nonneg_right hfee)
  unfold quoteVal
  rw [dite_eq_left ht,dite_eq_left hu]
  split
  · next ha=>
     rw [← WithBot.coe_max,← WithBot.coe_add,WithBot.coe_le_coe]
     exact hp.add L ht hu ha
  · exact bot_le
lemma supports (s:Session P K) {B:Type*} [TopologicalSpace B] [CompactSpace B]
  [Nonempty B] {f:B→Stock (Goods S K)} {score:B→ℝ}
  (h:Auction f score):
  ∃ (p:s.Prices) (a:B),
   (∀ b,s.Q (f b)+score b≤ s.Q (f a)+score a)∧
   (∀ b,bill (value p) (f b)+score b≤bill (value p) (f a)+score a):=by
 obtain ⟨p,a,hp,h1,h2⟩:=s.tangent h
 refine ⟨price hp,a,h1,?_⟩
 suffices value (price hp)=p by simpa only [this]
 funext g
 obtain ⟨X,_,L,T,ht,rfl⟩:=presentation g
 rw [value_pack]
 change (quoteVal p L T).unbotD 0=_
 rw [quoteVal,dite_eq_left ht]
 rfl
lemma compare (s:Session P K) {x y:Stock (Goods S K)} (hx:0≤x) (hy:0≤y)
  {c:ℝ} (h: ∀ p:s.Prices,bill (value p) x≤bill (value p) y+c):
  s.Q x≤ s.Q y+c:=by
 by_contra! hh
 obtain ⟨d,hd,hd'⟩:=exists_between (show c< s.Q x- s.Q y from by (first | linarith | positivity | ring_nf<;> linarith))
 let f (t:unitInterval):=t.val•x+(1-t.val)•y
 let cost (t:unitInterval):= -t.val*d
 have ha:Auction f cost:=by
  refine ⟨?_,fun t=> ?_,by unfold cost; fun_prop,?_⟩
  · exact ((Offers.const x).smul continuous_subtype_val).add
      ((Offers.const y).smul (continuous_const.sub continuous_subtype_val))
  · exact add_nonneg (smul_nonneg t.prop.1 hx) (smul_nonneg (sub_nonneg.mpr t.prop.2) hy)
  · intro a b t h0 h1
    have hm:t*a+(1-t)*b∈Set.Icc (0:ℝ) 1:=by
      constructor<;> (first | linarith [a.prop.1,a.prop.2,b.prop.1,b.prop.2] | positivity | nlinarith [a.prop.1,a.prop.2,b.prop.1,b.prop.2])
    refine ⟨⟨_,hm⟩,?_,?_⟩
    · dsimp [f]; module
    · dsimp [cost]; (first | linarith | positivity | ring_nf<;> linarith)
 obtain ⟨p,t,h1,h2⟩:=s.supports ha
 specialize h2 0
 simp [f,cost] at h2
 have ht:t.val=0:=by (first | linarith [t.prop.1,h p] | positivity | nlinarith [t.prop.1,h p])
 specialize h1 1
 simp [f,cost,ht] at h1
 (first | linarith | positivity | ring_nf<;> linarith)
lemma mono (s:Session P K) {x y:Stock (Goods S K)} (hx:0≤x) (hy:0≤y)
  (h: ∀ p:s.Prices,bill (value p) x≤bill (value p) y):
  s.Q x≤ s.Q y:=by
 simpa only [add_zero] using s.compare (c:=0) hx hy (by simpa only [add_zero])
omit [Fintype S] [Nonempty S] in
lemma Q_collapse (s:Session P K) {x:Stock (Goods S K)} (hx:0≤x)
  (f:S→S) (hf:f∘ P.inc=P.inc):
  s.Q x≤ s.Q (ship (name f) x):=by
 obtain ⟨a,ha⟩:=P.realize hx
 apply le_of_tendsto_of_tendsto' (s.limit ha) (s.limit (ha.map (name f)))
 intro n
 refine mul_le_mul_of_nonneg_left ?_ (P.ρpos _).le
 obtain ⟨X,_,L,T,ht,e⟩:=presentation (a n)
 rw [e,name_pack,raw_pack,raw_pack]
 exact s.q_collapse ht f hf
omit [Fintype S] [Nonempty S] in
lemma Q_pattern (s:Session P K) (hk:s.k=0) {r:ℝ} (hr:0≤r):
  s.Q (r•lot (pack (P.L.map P.inc) (P.tensor_ne_zero K)))≤P.m*r:=by
 obtain ⟨k,h⟩:=P.exists_rate hr
 apply le_of_tendsto_of_tendsto' (s.limit (.pow h _)) (h.const_mul _)
 intro n
 rw [pack_pow,raw_pack]
 (first | linarith [s.q_pattern hk (k n),P.ρpos n] | positivity | nlinarith [s.q_pattern hk (k n),P.ρpos n])
end Session
end OAI.NumberTheory.RankCircuits.PF
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.PF
open OAI.NumberTheory.Transcendence.Tensor
open Real (log exp)
variable {V S A X Y Z K:Type} [Field K] {P:Market V S}
open OAI.NumberTheory.ExtendedRiemannHypothesis Filter Topology
def fourier (t:ℝ):ℂ →+ UnitAddCircle:=
 (res.comp (AddMonoidHom.mulLeft t)).comp Complex.reAddGroupHom
lemma circle_le_one (x:UnitAddCircle): ‖x‖ ≤ 1:=by
 (first | linarith [AddCircle.norm_le_half_period (x:=x) 1 one_ne_zero] | positivity | nlinarith [AddCircle.norm_le_half_period (x:=x) 1 one_ne_zero])
lemma admits_trivial (χ:K →+ UnitAddCircle):Admits (trivAV K) χ 0:=by
 intro z
 rcases eq_or_ne z 0 with rfl|h
 · simp
 simpa [trivAV,h] using circle_le_one (χ z)
lemma fourier_test:1/8< ‖fourier (1/3) 1‖ :=by
 change 1/8< ‖((1/3*(1:ℂ).re:ℝ):UnitAddCircle)‖
 rw [AddCircle.norm_eq]
 norm_num
def Market.cold (P:Market V S):Session P ℂ where
 v:=trivAV ℂ
 na:=true
 k:=0
 knn:=le_rfl
 kle:=P.μpos.le
 nat:=by
  intro _ n
  rcases eq_or_ne n 0 with rfl|h<;> simp [trivAV, *]
 arch:=by simp
 test:=⟨_,admits_trivial _,fourier_test⟩
namespace Pattern
def asTensor (D:Pattern V) (K:Type) [Field K]:D.Y→K:=
 fun y=>D.pat y
lemma nz (D:Pattern V) (K:Type) [Field K]:D.asTensor K≠0:=by
 obtain ⟨y,h⟩:=D.hits
 exact Function.ne_iff.mpr ⟨y,by simp [asTensor,h]⟩
def place (D:Pattern V) (K:Type) [Field K] (i:V→S):Goods S K:=
 pack (D.L.map i) (D.nz K)
end Pattern
open Modular
lemma error_dilate {d:ℕ} {x y:ℚ}
  (h: ‖res ((2^d)⁻¹*x)- resQ y‖ ≤ err (2*d)):
  Error d (x- 2^d*y):=by
 let z:=(2^d)⁻¹*(x:ℝ)- y
 have hz: ‖(z:UnitAddCircle)‖ ≤ err (2*d):=by
  change ‖res (_- _)‖ ≤ _
  rw [map_sub]
  exact h
 rw [UnitAddCircle.norm_eq] at hz
 refine ⟨round z,?_⟩
 have hh:=mul_le_mul_of_nonneg_left hz (by positivity:(0:ℝ)≤2^d)
 rw [err,two_mul,pow_add,mul_inv,mul_inv_cancel_left₀ (by positivity)] at hh
 rw [← abs_of_pos (by positivity:(0:ℝ)< 2^d),← abs_mul] at hh
 have e:2^d*(z- round z)=x- 2^d*(y:ℝ)- 2^d*round z:=by unfold z; field_simp<;> ring
 rw [e,abs_of_pos (by positivity:(0:ℝ)< 2^d)] at hh
 apply (Rat.cast_le (K:=ℝ)).mp; push_cast; exact hh
namespace Market
variable [Fintype V] [Nonempty V]
lemma detect (P:Market V S) (D:Pattern V) (n:ℕ)
  (hq:P.cold.raw ((D.place ℂ P.inc)^n)+P.μ*(2*(P.c*n:ℕ))*log 2≤P.m*n):
  Approx (P.c*n) ((3*P.c+P.C)*n) (n/P.c)
   (D.L.pow n) (D.rat n) (P.L.pow n) (P.rat n):=by
 classical
 let T:=tpow (D.asTensor ℂ) n
 let M:=D.L.pow n
 rw [Pattern.place,pack_pow,Session.raw_pack] at hq
 have e:(D.L.map P.inc).pow n=M.map P.inc:=(Layout.map_pi ..).symm
 rw [e] at hq
 let g (a:(Fin n→D.Y)×(Fin n→D.Y)):=if a.1=a.2 then (1:ℕ) else 0
 have hg:Box ((M.map P.inc).prod (M.map P.inc)) g:=
  box_eq (M:=M.map P.inc) (fun _ _ _ h=>h.1) (fun _ _ _ h=>h.2)
 let d:=P.c*n
 let χ:=fourier ((2^d)⁻¹)
 have ht:T≠0:=tpow_ne_zero (D.nz ℂ) n
 have hs:=P.cold.ask ht hg (admits_trivial χ) (2*d)
 obtain ⟨f,hf,he⟩:=hs.answer (n:=n) (by
  unfold T d
  rw [Nat.cast_mul,Nat.cast_ofNat]
  linarith only [hq,P.mpos])
 have hm:Small d ((2:ℚ)^d):=(Whole.two_pow d).small (by rw [abs_of_pos (by positivity:(0:ℚ)< 2^d)])
 refine ⟨_,((Pure.const _ hm).mix.mul hf).mono (by dsimp [d]; simp only [Nat.add_mul,Nat.mul_assoc]; omega) (by omega),fun x=> ?_⟩
 rw [applyK,finsum_eq_sum_of_fintype]
 simp only [mul_assoc,← Finset.mul_sum]
 apply error_dilate
 have hz:(T x).re=D.rat n x:=by
  rw [show T x=((↑(D.rat n x):ℝ):ℂ) by simp [T,Pattern.asTensor,Pattern.rat]]
  rfl
 have hresp:reply g χ T x=χ (T x):=by simp [reply,g,ite_smul]
 rw [← hz]
 specialize he x; rw [hresp] at he; exact he
lemma separate {D Y:Pattern V}
  (h: ¬ Comparison D.L (D.asTensor ℚ) Y.L (Y.asTensor ℚ))
  {m r δ:ℝ} (hm:0< m) (hr:0< r) (hd:0< δ)
  (i:V→S) (hi: ∃ f,f∘ i=id):
  ∃ P:Market V S,P.toPattern=Y∧P.inc=i∧P.m=m∧
    r*m- δ≤P.cold.Q (r•lot (D.place ℂ i)):=by
 unfold Comparison at h
 rw [not_forall] at h
 obtain ⟨c,h⟩:=h
 obtain ⟨hc,h⟩:=Classical.not_imp.mp h
 have hn:=not_exists.mp h (3*c+Y.C)
 rw [eventually_atTop] at hn
 push Not at hn
 choose k hk bad using fun n=>hn (n+1)
 have kp n:0< (k n:ℝ):=by exact_mod_cast Nat.lt_of_lt_of_le (Nat.succ_pos n) (hk n)
 have kt:Tendsto (fun n=>(k n:ℝ)) atTop atTop:=
  tendsto_natCast_atTop_atTop.comp
    (tendsto_atTop_mono (fun n=>show n≤k n from (hk n).trans' (Nat.le_succ _)) tendsto_id)
 let μ:=δ/ (r*(2*c*log 2))
 let P:Market V S:=
  { toPattern:=Y
    m:=m,mpos:=hm
    c:=c,cpos:=hc
    μ:=μ,μpos:=by unfold μ; positivity
    ultra:=Ultrafilter.of atTop
    ρ:=fun n=>r/ k n
    ρpos:=fun n=>by have:=kp n; positivity
    ρsmall:=(tendsto_const_nhds.div_atTop kt).mono_left (Ultrafilter.of_le _)
    inc:=i
    split:=hi }
 have er n:P.ρ n*k n=r:=div_mul_cancel₀ _ (kp n).ne'
 have t:Tendsto (fun n=>P.ρ n*k n) P.ultra (𝓝 r):=by simp [er]
 refine ⟨P,rfl,rfl,rfl,ge_of_tendsto' (P.cold.limit (.pow t _)) (fun n=> ?_)⟩
 have h:m*k n< P.cold.raw ((D.place ℂ i)^(k n))+μ*(2*(c*k n:ℕ))*log 2:=
  lt_of_not_ge (fun h=>bad n (P.detect D (k n) h))
 have hμ:μ*(r*(2*c*log 2))=δ:=div_mul_cancel₀ _ (by positivity)
 push_cast at h
 have v:=mul_lt_mul_of_pos_left h (P.ρpos n)
 linarith only [v,hμ,congrArg (fun y=>(m:ℝ)*y) (er n),congrArg (fun y=>μ*y*(2*c*log 2)) (er n)]
end Market
end OAI.NumberTheory.RankCircuits.PF
end
end
end
section
-- SPDX-License-Identifier: Apache-2.0
-- openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Por
open Growth NSA St MeasureTheory Velo
open Square ScaleSeq Igneous HX
set_option synthInstance.maxSize 2048 in
structure Car.Passes {G:Scale} {κC:HX.Sig G} {C:HX G κC} {X Y:C.Obj} (c:Car X) (d:Car Y)
  (u:(OAI.NumberTheory.RankCircuits.HX.Hom X Y)):Prop where
 epi:u.Surjective
 seen {f A}:c.Seen f A→ d.Seen f (epi.push A)
set_option synthInstance.maxSize 2048 in
def Size (x d:(fixed ℝ)):Prop:=0< x∧ (Grow 2 x d)∧ (Grow 2 d x)
set_option synthInstance.maxSize 2048 in
def Sector (ξ ε:(fixed ℝ)) (s:Slot):Prop:=
 Size s.a 1∧ Size s.ell ξ∧ Size s.t ε
set_option synthInstance.maxSize 2048 in
structure Grove where
 prime:Nat.Primes
 a:(fixed ℝ)
 b:(fixed ℝ)
namespace Grove
variable (r:Grove)
set_option synthInstance.maxSize 2048 in
abbrev p:HPrime:=std r.prime
set_option synthInstance.maxSize 2048 in
abbrev pane (w h:(fixed ℝ)):Aperture:=⟨r.p,r.a,r.b,w,h⟩
set_option synthInstance.maxSize 2048 in
def ell:=hlog (r.b/r.a)
set_option synthInstance.maxSize 2048 in
def Well (ξ:(fixed ℝ)):Prop:=
 Size r.a 1∧ r.a< r.b∧ Size r.ell ξ
set_option synthInstance.maxSize 2048 in
def Tag (ε:(fixed ℝ)) (n:ℤ) (s:Slot):Prop:=
 s.a= r.a* r.p.num^n∧ s.b= r.b* r.p.num^n∧ Size s.t ε
end Grove
variable {z:Archive}
set_option synthInstance.maxSize 2048 in
abbrev Grove.θ (r:Grove) (z:Archive):=z.E.θ r.prime
set_option synthInstance.maxSize 2048 in
abbrev Expose (z:Archive):= ∀ s,(fixed ℝ)→ (z.main.X s).Flag
set_option synthInstance.maxSize 2048 in
def coldLaw:Measure Phase:=Measure.map (fun x=> (x,0)) Window.gauss
set_option synthInstance.maxSize 2048 in
structure Cold (o:VF.Output z) (swing:Expose z) (ξ ε:(fixed ℝ)) (m:z.main.G.Mod ε⁻¹) where
 car {s} (h:Sector ξ ε s):Car (z.main.X s)
 law {s} (h:Sector ξ ε s):(car h).law= coldLaw
 center {s} (h:Sector ξ ε s):(car h).Seen 0 ((o.Y s).scale ε⁻¹ m)
 motion {s} (h:Sector ξ ε s) (w x):
  HasSt (w/ (ε* hsqrt s.a)) x→
  (car h).Seen (fun u=> x*u.1) ((swing s w).scale ε⁻¹ m)
 res {s t} (h:Sector ξ ε s) (k:Sector ξ ε t):
  t.I= s.I→ t≤ s→
  (car h).Passes (car k) (z.main.res s t)
namespace Grove
variable (r:Grove) (z:Station) (s:Slot)
set_option synthInstance.maxSize 2048 in
abbrev tube (h:(fixed ℝ)):=(z.Y s r.p .canon).bar (z.G.res h)
set_option synthInstance.maxSize 2048 in
abbrev into (h:(fixed ℝ)):=(z.Y s r.p .canon).toBar (z.G.res h)
end Grove
variable {o:VF.Output z} {swing:Expose z}
 {ξ ε:(fixed ℝ)} {m:z.main.G.Mod ε⁻¹}
set_option synthInstance.maxSize 2048 in
structure Hot (c:Cold o swing ξ ε m) (r:Grove) where
 vane:Assembly.Vane (r.θ z)
 sector {n s}:r.Tag ε n s→ Sector ξ ε s
 bar {n s h} (hs:r.Tag ε n s) (H:Size h ε):Car (r.tube z.main s h)
 bar_law {n s h} (hs:r.Tag ε n s) (H:Size h ε):
  (bar hs H).law= vane.μ
 specialize {n s h} (hs:r.Tag ε n s) (H:Size h ε) {f A}:
  (c.car (sector hs)).Seen f A→
  (bar hs H).Seen (fun x=> f (Assembly.axis (r.θ z) n x,0))
   (z.main.barDy s r.p .canon (z.main.G.res h) A)
 bar_res {n s t h} (hs:r.Tag ε n s) (ht:r.Tag ε n t) (H:Size h ε):
  t≤ s→
  (bar hs H).Passes (bar ht H) ((z.main.resY s t r.p .canon).bar (z.main.G.res h))
 bar_cut {n s h h'} (hs:r.Tag ε n s) (H:Size h ε) (H' :Size h' ε)
   (le:z.main.G.res h'≤ z.main.G.res h):
  (bar hs H).Passes (bar hs H') ((z.main.Y s r.p .canon).barCut le)
 lens {i j s t} (hs:r.Tag ε i s) (ht:r.Tag ε j t) (ij:i< j):
  Car (z.main.Lens s t r.p)
 lens_law {i j s t} (hs:r.Tag ε i s) (ht:r.Tag ε j t) (ij:i< j):
  (lens hs ht ij).law= vane.μ
 lo {i j s t h} (hs:r.Tag ε i s) (ht:r.Tag ε j t) (ij:i< j) (H:Size h ε)
   (u:(OAI.NumberTheory.RankCircuits.HX.Hom (r.tube z.main s h) (z.main.Lens s t r.p))):
  u.comp (r.into z.main s h)= z.main.lo s t r.p→
  (bar hs H).Passes (lens hs ht ij) u
 hi {i j s t h} (hs:r.Tag ε i s) (ht:r.Tag ε j t) (ij:i< j) (H:Size h ε)
   (u:(OAI.NumberTheory.RankCircuits.HX.Hom (r.tube z.main t h) (z.main.Lens s t r.p))):
  u.comp (r.into z.main t h)= z.main.hi s t r.p→
  (bar ht H).Passes (lens hs ht ij) u
 focus {i j s t s' t'} (hs:r.Tag ε i s) (ht:r.Tag ε j t) (ij:i< j)
   (hs' :r.Tag ε i s') (ht' :r.Tag ε j t'):
  s'≤ s→ t'≤ t→
  (lens hs ht ij).Passes (lens hs' ht' ij) (z.main.focus s t s' t' r.p)
 chamber {w h} (W:Size w ε) (H:Size h ε):
  Car ((r.pane w h).chamber z.main)
 chamber_law {w h} (W:Size w ε) (H:Size h ε):
  (chamber W H).law= vane.μ
 panel {w h} (W:Size w ε) (H:Size h ε):
  (chamber W H).Seen 0
   (((r.pane w h).panel_surj z.main).push
    ((z.main.sec w).dy r.p ((o.K w).scale ε⁻¹ m)))
 shutter {n s w h d} (hs:r.Tag ε n s) (D:Size d ε)
   (W:Size w ε) (H:Size h ε) (fits:(r.pane w h).Fits z.main s)
   (u:(OAI.NumberTheory.RankCircuits.HX.Hom (r.tube z.main s d) ((r.pane w h).chamber z.main))):
  u.comp (r.into z.main s d)= (r.pane w h).shutter z.main s→
  (bar hs D).Passes (chamber W H) u
 trim {w h w' h'} (W:Size w ε) (H:Size h ε) (W' :Size w' ε) (H' :Size h' ε):
  w'≤ w→ h'≤ h→
  (chamber W H).Passes (chamber W' H') ((r.pane w h).trim z.main w' h')
set_option synthInstance.maxSize 2048 in
structure Table (o:VF.Output z) (swing:Expose z) (ξ ε:(fixed ℝ)) (m:z.main.G.Mod ε⁻¹) where
 cold:Cold o swing ξ ε m
 hot (r:Grove):r.prime∉ z.E.bad→ r.Well ξ→ Hot cold r
end OAI.NumberTheory.RankCircuits.Por
end
end
end
