import Conjectures.CenterManuscripts.HilbertRationalRankAlgorithm.P120
import Conjectures.CenterManuscripts.HilbertRationalRankAlgorithm.P122
/- SPDX-License-Identifier: Apache-2.0
Modified for this proof from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2,
CGandGameEngineLearner/goldbach-proofs@e1d01966a06688ad52742408695dc1c57c922722
and cadamcat/tate-shafarevich-finiteness-lean4@7f684fc5d47bc2c0db67b59a84d9485c237994bf.
https://www.apache.org/licenses/LICENSE-2.0 -/
noncomputable section
open OAI.NumberTheory.RankCircuits renaming NSA.Obj.El-> UB,NSA.Obj-> SB,NSA.Pin21.start-> MB,NSA.fixed-> ND,NSA.Legal-> LD,NSA.Plot-> AD,NSA.Scale-> TD,NSA.Testable-> ZF
namespace OAI
namespace NumberTheory
section
open RankCircuits.NSA Pin21
namespace EllipticRank
namespace PlateBuild
open RankCircuits NSA Growth Engine HX Little Scale
variable{D G:TD}{kx:Sig G}{C:HX G kx}{h:D<=G}{X:C.Obj}{p:Plate h X}{A B R T:Wire D}
open scoped Classical
variable(p)
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 450000 in
def motor:Motor (budget p) (Little.sig D) where
 toLayout:=zfB p
 cost:=charge p
 legalCost:=by
  have e:(λg (_:(budget p).Ok g)=>charge p g) =
    (λg hg=>price (p:=p) ⟨g,hg⟩) :=
   funext λ _=>funext λhg=>e8 ⟨_,hg⟩
  rw [e];exact T4 λT _ hx=>A4 λU r _ _ =>
   legal_price.map (plot_subtype_mk (hx.reindex r))
 cost_empty:=(e8 (sV p)).trans zi0
 mono hk i:=IM (g:=⟨_,hk.down i⟩) (k:=⟨_,hk⟩) (price_mono i)
 null hg _ _ s _ md:=by
  obtain ⟨A,rfl⟩:=XV s
  exact free ⟨_,hg⟩ s md (empty p A) (by simp [Hn])
 diff hg b r d x y i j:=by
  obtain ⟨s,md,hx⟩:=((budget p).V7 ..).mp (hg.2 _ i)
  have hy:=(((budget p).V7 ..).mp (hg.2 _ j)).2.2
  obtain ⟨A,rfl⟩:=XV s
  let X':W0 p A:=⟨x,hx⟩
  let Y:W0 p A:=⟨y,hy⟩
  refine free ⟨_,hg⟩ s md (less X' Y) ?_
  intro _ l _ ha
  rw [Kn,Hom.sub_apply]
  have hx':=seen (g:=⟨_,hg⟩) (r:=r) (d:=d) l X' i ha
  have hy':=seen (g:=⟨_,hg⟩) (r:=r) (d:=d) l Y j ha
  exact Obj.Sub.sub_mem (qjk p A r) hx' hy'
 earlier:=by
  intro g hg _ _ _ _ x i me _
  obtain ⟨s,_,hx⟩:=((budget p).V7 ..).mp (hg.2 _ i)
  obtain ⟨A,rfl⟩:=XV s
  let w:W0 p A:=⟨x,hx⟩
  exact free ⟨_,hg⟩ s me w (λl _ ha=>seen (g:=⟨_,hg⟩) l w i ha)
 close:=by
  intro _ _ s _ td _ hx
  obtain ⟨_,rfl⟩:=XV s
  exact close s (by (exact Much.grow td)) ⟨_,hx⟩
 triangle:=by intro _ _ hg hk _ i;exact tri ⟨_,hg⟩ ⟨_,hk⟩ i
 separate:=by intro _ _ hg hk _ i j;exact sep ⟨_,hg⟩ ⟨_,hk⟩ i j
 move:=by intro _ hg f _ md;exact move ⟨_,hg⟩ f md
 shear:=by
  intro g hg f i _ _ md _
  have e:=zCZ (p:=p) f i md
  let k:File p:=⟨g,hg⟩
  have ha:=IM (k:=k) ((Spread.one.add e).price_le k)
  have hb:=IM (k:=k) ((Spread.one.sub e).price_le k)
  exact ⟨ha,hb⟩
 wire:=by
  intro A B f g hg x i
  let w:W0 p A:=⟨x,(((budget p).V7 ..).mp (hg.2 _ i)).2.2⟩
  refine free ⟨_,hg⟩ (zLA p B) (d:=0) (by (exact J2 _ _)) (via f w) ?_
  intro _ l a ha
  have e:((qjk p A (eye A)).contains (scan l w a)):=seen (g:=⟨_,hg⟩) l w i ha
  simp [qjl] at e
  simp[qjl,zug,e]
end EllipticRank.PlateBuild
end
open RankCircuits.NSA Pin21
namespace RankCircuits.XTR.Reef
open NSA Growth Tally
variable{G:TD}{κ:HX.Sig G}{C:HX G κ}{V:C.Obj}
open HX HX.Obj ScaleSeq EllipticRank.SAM Current Kayak
section
variable{A:SB.{0}}[locTier.Small A]{X:Board A V}{f:Menu A}{m:G.R}{T:TD}
lemma NC {T:TD} {x:ND ℝ} (u:T<=G) (m:T.Mod x):
 T.Mod (G.res x).val:=((A1 (m.mono u)).symm.shrink u).bounded m
lemma qLC {T:TD} {x:ND ℝ} (u:T<=G) (m:T.Mod x) (b:¬ T.Tiny x):
  ¬ T.Tiny (G.res x).val:=by
 intro k
 have e:=((A1 (m.mono u)).shrink u).trans (C5 k)
 rw [AlmostEq,sub_zero] at e
 exact b e
lemma Qf {T:TD} {x:ND ℝ} (u:T<=G) (m:T.Mod x) (b:¬ T.Tiny x)
   (p:0<x):0<G.res x:=by
 refine lt_of_le_of_ne ?_ ?_
 · rw [← G.res_zero]
   exact (J3 G.mod_zero (m.mono u)).mpr (.of_le p.le)
 ·exact λe=>qLC u m b (by rw[← e,T1];exact T.tiny_zero)
lemma Small.mulLeft {x m c:G.R} (k:Small T m x) (w:T.Mod c.val):
  Small T m (c*x):=by
 unfold Small
 rw [mul_div_assoc,T2]
 exact ddW k w
lemma Small.weaken {x m:G.R} (k:Small T m x) {L:TD} (l:L<=T):
 Small L m x:=Scale.Tiny.mono k l
variable(g:Bins G)
lemma billLeg (l:LD X) (s u v):
  LD (λx=>g.loss (X u x) (X v x) (X s x)) :=
 T4 λQ _ hx =>
  (((g.legal_loss.map (C4 V Q)).app
   ((l.map (C4 u Q)).app hx)).app ((l.map (C4 v Q)).app hx)).app
   ((l.map (C4 s Q)).app hx)
lemma fT (l:LD X) (u):LD (λx=>(X u x).d₁ 0) :=
 T4 λQ _ hx=>((Flag.legal_d₁.map (C4 V Q)).app
  ((l.map (C4 u Q)).app hx)).app (C4 0 Q)
lemma y5 (l:LD X) (s t):LD (λi=>e (X s i) (X t i)) :=
 legE (l.app (C4 s)) (l.app (C4 t))
def bill (X:Board A V) (s u v:HFinset A) :=
 ravg λx=>g.loss (X u x) (X v x) (X s x)
lemma bill_nn (s u v) (l:LD X:=by exact J1 _):0<=bill g X s u v:=by
 unfold bill;refine Sums.pointwise _ _ false (Display.probability _ _ _ rfl) (Sums.self _ _ (billLeg g l s u v)) True.intro ?_;intro;exact g.loss_nonneg ..
lemma qiL (s u v) (l:LD X:=by exact J1 _):
   bill g X s u v<=gap (X u) (X v) (X (oppSet u)) (X (oppSet v)) +
    bill g X s u (oppSet u)+bill g X s v (oppSet v):=by
 unfold bill Kayak.gap d2;refine Sums.pointwise _ _ false (Sums.self _ _ (billLeg g l s u v)) (Sums.add _ (Sums.add _ (Sums.sub _ (Sums.sub _ (Sums.add _ (Sums.add _ (Sums.add _ (Sums.self _ _ (y5 l u v)) (Sums.self _ _ (y5 l v (oppSet u)))) (Sums.self _ _ (y5 l (oppSet u) (oppSet v)))) (Sums.self _ _ (y5 l (oppSet v) u))) (Sums.self _ _ (y5 l u (oppSet u)))) (Sums.self _ _ (y5 l v (oppSet v)))) (Sums.self _ _ (billLeg g l s u (oppSet u)))) (Sums.self _ _ (billLeg g l s v (oppSet v)))) True.intro ?_;intro;exact g.loss_edge ..
def D6(X:Board A V) (u):=ravg (λx=>(X u x).d₁ 0)
lemma qvP (h:Surf T f X m):
  ∃ c:G.R,0<=c/\ledgerD.Mod c.val /\ ∀ u,0<= D6 X u/\D6 X u<=c:=by
 have lx:LD X:=h.legal
 obtain ⟨b,mb,nb,w⟩:=h.bounded
 refine ⟨G.res' b (mb.mono h.coarse)*V.dim,
  TZ (by
   change 0<=G.res b
   rw [← G.res_zero]
   exact (J3 G.mod_zero (mb.mono h.coarse)).mpr
    (.of_le (zero_le_one.trans nb))) V.dim_nonneg,
  (NC h.coarse mb).mul h.mass,λu=>⟨?_,?_⟩⟩
 · unfold D6;refine Sums.pointwise _ _ false (Display.probability _ _ _ rfl) (Sums.self _ _ (fT lx u)) True.intro ?_;intro x;(suffices q0:∀ (x y:UB (ND ℝ)),Scale.Mod G x->Scale.Mod G y->0 <= |x - 0| from (by let q1:=stageOf (X u x) (X u x);have q2:=Stage.Eval.d₁ (@dbT G κ C V (X u x) (X u x) q1) (@Stage.Eval.zero G κ C V (X u x) (X u x) q1);have q3:=Stage.le (@Stage.zero G κ C V (X u x) (X u x) q1) q2;exact C7 _ q3 q0));intros;positivity
 ·unfold D6;refine Sums.pointwise _ _ false (Sums.self _ _ (fT lx u)) (Display.probability _ _ _ rfl) True.intro ?_;intro x;(suffices q0:∀ (x y:UB (ND ℝ)),Scale.Mod G x->Scale.Mod G y -> -b<=x/\x<=b -> |x - 0| <= b*1 from (by rename_i qi1;let q1:=stageOf (X u x) (X u x);have q2:=Stage.Eval.d₁ (@dbT G κ C V (X u x) (X u x) q1) (@Stage.Eval.zero G κ C V (X u x) (X u x) q1);have q3:=X3 mb (@Surf.coarse _ _ _ _ _ qi1 _ _ _ _ h);have q4:=KX (@Stage.dim G κ C V (X u x) (X u x) q1) (dc5 _ q3);have q5:=EW (@dbT G κ C V (X u x) (X u x) q1) (-b) b;have q6:=Stage.usingHyp _ (Stage.le q2 q4) (Stage.Two.hyp q5) (w u x);exact C7 _ q6 q0));intros;(simp only[ddj,abs_lt] at *; constructor <;> linarith )
def Near (X:Board A V) (s) :=
 ∀ x,(X ∅ x).excess (g.trim (X s x)) 2=0
lemma qiK (s u v) (d:Near g X s) (hg:0<g.ht) (r:G.R) (hr:0<=r)
  (l:LD X:=by exact J1 _):
  bill g X s u v ≤
   16*(r+2+g.ht)*((gap (X u) (X s) (X v) (X (oppSet s))/4 +
    g.err*(D6 X u+D6 X v))/g.ht) +
   4*ex (X u) (X ∅) r+4*ex (X v) (X ∅) r:=by
 have lt:LD (λx=>g.trim (X s x)):=T4 λQ _ hx =>
  (g.legal_trim.map (C4 V Q)).app ((l.map (C4 s Q)).app hx)
 have z:ex (X ∅) (λx=>g.trim (X s x)) 2=0:=by unfold ex;refine Sums.pointwise _ _ false (Sums.self _ _ (D5 (l.app (C4 ∅)) lt 2)) (Display.probability _ _ _ rfl) True.intro ?_;exact d
 have b u:2*ex (X u) (λx=>g.trim (X s x)) (r+2)<=4*ex (X u) (X ∅) r:=by
  linarith only [z,Dd (X u) (X ∅) (λx=>g.trim (X s x)) r 2 (l.app (C4 u)) (l.app (C4 ∅)) lt]
 refine le_trans ?_ (CZ (CZ AY (b u)) (b v))
 unfold bill Kayak.gap d2 D6 ex;refine Sums.pointwise _ _ false (Sums.self _ _ (billLeg g l s u v)) (Sums.add _ (Sums.add _ (Sums.mul_left _ _ (Sums.div _ _ (Sums.add _ (Sums.div _ _ (Sums.sub _ (Sums.sub _ (Sums.add _ (Sums.add _ (Sums.add _ (Sums.self _ _ (y5 l u s)) (Sums.self _ _ (y5 l s v))) (Sums.self _ _ (y5 l v (oppSet s)))) (Sums.self _ _ (y5 l (oppSet s) u))) (Sums.self _ _ (y5 l u v))) (Sums.self _ _ (y5 l s (oppSet s))))) (Sums.mul_left _ _ (Sums.add _ (Sums.self _ _ (fT l u)) (Sums.self _ _ (fT l v))))))) (Sums.mul_left _ _ (Sums.self _ _ (D5 (l.app (C4 u)) lt (r+2))))) (Sums.mul_left _ _ (Sums.self _ _ (D5 (l.app (C4 v)) lt (r+2))))) True.intro ?_;intro
 exact g.loss_center_bound _ _ _ _ hg (by positivity)
structure Ridge (T:TD) (j:ℕ):Prop where
 high:j<=509999990
 le:locTier<=QS j
 room:T.Mod (Q (j+2))
 far:T<ledgerD
lemma card_mod (u:HFinset A):locTier.Mod (HFinset.card u):=by
 have h:HFinite A:=inferInstance
 have v:HFinset.card u<=hcard A:=by
  (revert h;refine (ask (ad (ad MB A) u) _).use ?_;rintro ⟨⟨_,A⟩,u⟩ h);let:=Fintype.ofFinite A
  simpa [Nat.card_eq_fintype_card] using Finset.card_le_univ u
 exact(locTier.small_mod A).of_between (U5 _) (hnatCast_le.mpr v)
lemma qkf (h:Surf T f X m) (flat:Smooth T X m)
  {j} (r:Ridge T j)
  (hg:0<g.ht) (thick:¬ T.Tiny g.ht.val)
  (spare:∀ u,Small T m (g.err*D6 X u)) (s) (d:Near g X s)
  (u v):Small (QS j) m (bill g X s u v):=by
 have lx:LD X:=h.legal
 have tail u:=h.tail u j r.high ((card_mod u).mono r.le)
 have gapj:=Q_gap (show j<j+2 by omega)
 have tg:=r.far.le.trans h.coarse
 have sm:QS j<=T :=
  ((QS_cmp j).1.expand ((M4 (ddu j).le
    (gapj.scale_le (ddu _))).trans r.room))
 have q:=NC tg r.room
 have n:0<=G.res (Q (j+2))/2:=by
  apply HK _ zero_le_two
  rw [← G.res_zero]
  exact (J3 G.mod_zero (r.room.mono tg)).mpr (.of_le (ddu _).le)
 have ca:T.Mod (((16:G.R)*((G.res (Q (j+2))/2+2+g.ht))/g.ht).val):=by
  have inv:=dbj thick
  have z:T.Mod (((16:G.R)).val):=by
    rw [Scale.R.val_ofNat]
    exact (M4 (by norm_num) (show (16:ND ℝ)<=2^4 by norm_num)).trans
      ((Z5 _).powOne 4)
  have a:T.Mod ((G.res (Q (j+2))/2+2).val) :=
    (Scale.Mod.add (Grow.divOne q one_le_two) (Z5 _))
  rw [E3,T2,dbX,JJ,AK,deL,
    mul_inv_cancel₀ (show g.ht.val≠0 from (show 0<g.ht.val from hg).ne')]
  exact z.mul ((a.mul inv).add T.mod_one)
 have mod4:(QS j).Mod (4:ND ℝ) :=
  (M4 (by norm_num) (show (4:ND ℝ)<=2^2 by norm_num)).trans
    ((Z5 _).powOne 2)
 have anti u:Small (QS j) m (bill g X s u (oppSet u)):=by
  have b:=qiK g s u (oppSet u) d hg _ n
  rw [MV g.err] at b
  have p':=flat _ _ _ _ (rect_oppSet u s)
  have z:Small T m (gap (X u) (X s) (X (oppSet u)) (X (oppSet s)) /4):=by
    rw [div_eq_inv_mul]
    exact p'.mulLeft (c:=(4:G.R)⁻¹) (Grow.invBound (H9 (show (1:ND ℝ)<=4 by norm_num)))
  have q:=(z.plus ((spare u).plus (spare (oppSet u)))).mulLeft ca
  have d:=((q.weaken sm).plus ((tail u).mulLeft (c:=4) mod4)).plus
    ((tail (oppSet u)).mulLeft (c:=4) mod4)
  apply d.reduce (bill_nn g _ _ _)
  exact b.trans_eq (by ring)
 exact (((Small.weaken (flat _ _ _ _ (rect_oppSet u v)) sm).plus (anti u)).plus
  (anti v)).reduce (bill_nn g _ _ _) (qiL g s u v)
structure Weir (L:TD) (X:Board A V) (m:G.R):Prop where
 count:ledgerD.Mod g.n
 jL:ledgerD.Mod g.k
 start:ledgerD.Mod g.a
 mesh:ledgerD.Mod g.h
 loss:∀ s,Near g X s -> ∀ u v,Small L m (bill g X s u v)
lemma arch (h:Surf T f X m) (flat:Smooth T X m)
  {j} (r:Ridge T j)
  (n:(ND ℕ)) (a b:(ND ℝ)) (mn:ledgerD.Mod n) (ma:ledgerD.Mod a) (mb:T.Mod b)
  (pos:0<b) (big:¬ T.Tiny b):
  ∃ k:Bins G,k.n=n/\k.a=a/\k.h=b/\Weir k (QS j) X m:=by
 obtain ⟨c,cn,mc,z⟩:=qvP h
 let price:=ledgerD.v*(1+c.val)*(1+m.val⁻¹)
 have cp:0<=c.val:=cn
 have mp:0 < m.val:=h.pos
 have vp:=ledgerD.v_pos
 have vip:1<=ledgerD.v:=one_le_two.trans ledgerD.two_le
 have pn:1<=price:=one_le_mul_of_one_le_of_one_le
  (one_le_mul_of_one_le_of_one_le vip (by linarith only [cp])) (by
    exact YZ (inv_nonneg.mpr mp.le))
 obtain ⟨v,vl,vr⟩:∃ v:(ND ℕ),price<=v/\(v:(ND ℝ))<=price+1:=by
  generalize price=y at pn ⊢
  (revert pn;refine (ask (ad MB y) _).use ?_;rintro ⟨_,y⟩ pn);exact ⟨_,Nat.le_ceil y,(Nat.ceil_lt_add_one (by positivity)).le⟩
 have mv:ledgerD.Mod v:=by
  have d:ledgerD.Mod price:=((show ledgerD.Mod ledgerD.v from dbG _).mul
    (ledgerD.mod_one.add mc)).mul (ledgerD.mod_one.add (dbj h.big))
  exact (d.add ledgerD.mod_one).of_between (U5 _) vr
 have bd:=mb.mono r.far.le
 let k:Bins G:=⟨n,v,a,b,mn.mono h.coarse,mv.mono h.coarse,ma.mono h.coarse,
  bd.mono h.coarse,by
    have e:(0:ND ℝ)<v:=zero_lt_one.trans_le (pn.trans vl)
    exact (hnatCast_lt (α:=ℝ) (x:=0) (y:=v)).mp (by simpa only [hnatCast_zero] using e),pos.le⟩
 refine ⟨k,rfl,rfl,rfl,mn,mv,ma,bd,qkf k h flat r ?_ ?_ ?_⟩
 · exact Qf (r.far.le.trans h.coarse) mb big pos
 · exact qLC (r.far.le.trans h.coarse) mb big
 intro u
 have pv:=zero_lt_one.trans_le (pn.trans vl)
 have nv:¬ledgerD.Tiny (v:ND ℝ) :=
  λe=>e (M4 XZ (pn.trans vl))
 have cu:0<=(D6 X u).val:=(z u).1
 have cv:(D6 X u).val<=c.val:=(z u).2
 have l:ledgerD.v*((D6 X u).val*m.val⁻¹)<=v:=by
  apply le_trans _ vl
  unfold price
  rw [AK ledgerD.v]
  exact dae (mul_le_mul (by linarith only [cv])
    (by linarith only) (inv_nonneg.mpr mp.le) (by linarith only [cp])) vp.le
 have e:T.Tiny (((D6 X u).val/m.val)/(v:ND ℝ)):=by
  apply (Much.invTiny (Scale.lt_def.mp r.far)).of_bound
    (HK (HK cu mp.le) pv.le)
  rw [UK pv,le_inv_mul_iff₀ vp,JJ]
  exact l
 have q:T.Tiny ((b/(v:ND ℝ))*(D6 X u).val/m.val):=by
  convert ddW e mb using 1
  ring
 have ratio:G.Mod ((D6 X u).val/m.val):=by
  rw [JJ]
  exact (D6 X u).mod.mul (dbj (show ¬ G.Tiny m.val from
    λk=>h.big (k.mono h.coarse)))
 have a:=(A1 k.me).symm.mul_right ratio
 have j:=(a.shrink (r.far.le.trans h.coarse)).trans
  (C5 (show T.Tiny (k.error*((D6 X u).val/m.val)) by
    rw [← mul_div_assoc]
    exact q))
 rw [AlmostEq,sub_zero] at j
 unfold Small;rw [mul_div_assoc,T2,E3]
 exact j
end
section
variable{I:SB.{0}}[G.Small I][Nonempty I]
lemma uV:1<=G.res (hcard I):=by
 have n:(1:(ND ℝ))<=hcard I:=by
  have h:HFinite I:=G.small_hFinite I
  have e:Nonempty I:=inferInstance
  (revert h e;refine (ask (ad MB I) _).use ?_;rintro ⟨_,I⟩ h e);exact_mod_cast Nat.card_pos
 rw [← G.res_one]
 exact(J3 G.mod_one (G.small_mod I)).mpr (.of_le n)
lemma AL (f:I->G.R) (lf:LD f:=by exact J1 _):
   Scale.sum f=G.res (hcard I) * @ravg G I (G.small_hFinite I) _ f:=by
 haveI:=E2 G I
 haveI:=G.small_hFinite I
 rw[ravg,rexpect_unif lf,mul_div_cancel₀ _ (zero_lt_one.trans_le (uV (I:=I) (G:=G))).ne']
lemma qyY (X Y:V.Flag) (a ma r):
  (X.shift a ma).excess (Y.shift a ma) r=X.excess Y r:=by
 unfold Flag.excess;(suffices q0:∀ (x y:UB (ND ℝ)),Scale.Mod G x->Scale.Mod G y->max (x+a + -Scale.R.val r - (y+a)) 0^2+max (y+a + -Scale.R.val r - (x+a)) 0^2=max (x + -Scale.R.val r - y) 0^2+max (y + -Scale.R.val r - x) 0^2 from (by have q1:=Stage.Eval.shift (@dbT G κ C V X Y (stageOf X Y)) _ ma;have q2:=Stage.Eval.shift (@Stage.Eval.y G κ C V X Y (stageOf X Y)) _ ma;have q3:=CQ q1 q2 (A9 (@C6 G r));have q4:=CQ q2 q1 (A9 (@C6 G r));have q5:=Stage.eq (W9 q3 q4) (@W9 G κ C V X Y _ _ _ _ _ (@CQ G κ C V X Y _ X Y _ _ (@dbT G κ C V X Y (stageOf X Y)) (@Stage.Eval.y G κ C V X Y (stageOf X Y)) _ _ (A9 (@C6 G r))) (@CQ G κ C V X Y _ Y X _ _ (@Stage.Eval.y G κ C V X Y (stageOf X Y)) (@dbT G κ C V X Y (stageOf X Y)) _ _ (A9 (@C6 G r))));exact C7 _ q5 q0));intros;ring_nf
variable(g:Bins G)(p:V.Flag)
abbrev Box:=(ProdObj g.Shift g.Row)
def I7(i:Box g):=g.part (ifst i) p (isnd i)
lemma LU:LD (I7 g p):=by unfold I7;exact λI=>A4 λJ r x a=>B1 (B1 (B1 (B1 (Bins.legal_part g J) (C4 V J)) (M1 _ _ _ (X1 _ _ (C4 (Transfer.Prog.push ((_:PUnit.{1})×Type) (λρ=>Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (λρ=>Type) (GermKit.U.standard Type) Transfer.Prog.empty (Bins.Shift g)) (Bins.Row g)) J) a))) (C4 p J)) (M1 _ _ _ (X1 _ _ (C4 (Transfer.Prog.push ((_:PUnit.{1})×Type) (λρ=>Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (λρ=>Type) (GermKit.U.standard Type) Transfer.Prog.empty (Bins.Shift g)) (Bins.Row g)) J) a))
abbrev JR:=(HX.Obj.pi (λi=>(I7 g p i).obj))
lemma nK:LD (λi=>(I7 g p i).obj) :=
 T4 λQ _ hi=>(Sector.legal_obj.map (C4 V Q)).app ((LU g p).map hi)
lemma zxc:LD (λX:V.Flag=>λi:Box g =>
  ((I7 g p i).see X).shift _ ((g.center_mod (hval (isnd i))).neg)):=by
 refine T4 λ _ _ hx=>A4 λP u _ hi => ?_
 have s:=(LU g p).map hi
 have x:=((Sector.legal_see.map (C4 V P)).app s).app (hx.reindex u)
 have a:=g.legal_center.map (legal_hval.map (legal_isnd.map hi))
 exact (((Flag.legal_shift.map ((nK g p).map hi)).app x).app
  (U2 (λx:ℝ => -x) a)).app (E5 _)
def RB (X:V.Flag):(JR g p).Flag:=Flag.pi (λi =>
 ((I7 g p i).see X).shift _ ((g.center_mod (hval (isnd i))).neg)) (nK g p) ((zxc g p).app (C4 X))
def L6:=G.res (hcard g.Shift)
lemma qQe:LD (RB g p) :=
 T4 λQ _ hx=>(((((Flag.legal_pi.map (C4 (Box g) Q)).app
  (E5 _)).app (nK g p Q)).app ((zxc g p).map hx)).app
   (E5 _)).app (E5 _)
lemma Hj(j i):I7 g p (ipair j i)=g.part j p i:=by simp[I7]
lemma Ca {f:Box g->G.R} (l:LD f):
  LD (λi:g.Shift=>Scale.sum λj:g.Row=>f (ipair i j)) :=
 g.sumRows (T4 λ _ _ hi=>A4 λ _ u _ hj =>
  l.map ((legal_ipair.map (hi.reindex u)).app hj))
lemma Fl (X Y:V.Flag) (r:G.R):
  LD (λi=>((I7 g p i).see X).excess ((I7 g p i).see Y) r) :=
 T4 λQ _ hi =>
  have a:=(Sector.legal_see.map (C4 V Q)).app ((LU g p).map hi)
  (((Flag.legal_excess.map ((nK g p).map hi)).app (a.app (C4 X Q))).app
   (a.app (C4 Y Q))).app (C4 r Q)
lemma zr6 (X Y:V.Flag) (r:G.R):
  LD (λj=>Scale.sum λi =>
   ((g.part j p i).see X).excess ((g.part j p i).see Y) r):=by
 have b:=Ca g (Fl g p X Y r)
 have e:(λi=>Scale.sum λj =>
   ((I7 g p (ipair i j)).see X).excess ((I7 g p (ipair i j)).see Y) r) =
   (λi=>Scale.sum λj=>((g.part i p j).see X).excess ((g.part i p j).see Y) r):=by
  funext i;apply HY Scale.sum;funext j;rw [Hj]
 rw[← e];exact b
lemma qYV:(JR g p).dim=L6 g*V.dim:=by
 have l:LD (λi=>(I7 g p i).obj.dim):=T4 λ _ _ hi=>HX.Obj.legal_dim.map ((nK g p).map hi)
 have k:=Ca g l
 rw [JR,dim_pi _ (nK g p),Scale.sum_prod l,AL _ k]
 refine HY (_ * ·) ?_
 haveI:=E2 G g.Shift
 refine Sums.pointwise _ _ false (Sums.self _ _ (k)) (Display.probability _ _ _ rfl) True.intro ?_;intro;simp only[Hj];exact Slices.dim ..
lemma qYW (X Y:V.Flag) (r):
  (RB g p X).excess (RB g p Y) r =
   L6 g*ravg (λj=>Scale.sum λi =>
    ((g.part j p i).see X).excess ((g.part j p i).see Y) r):=by
 rw [RB,RB,Flag.excess_pi]
 simp only [qyY]
 rw [Scale.sum_prod (Fl g p X Y r),AL _ (Ca g (Fl g p X Y r))]
 apply HY (L6 g * ·)
 apply HY ravg
 funext i;apply HY Scale.sum;funext j;rw[Hj]
lemma qYU (X Y:V.Flag):
  e (RB g p X) (RB g p Y)=L6 g*(e X Y - g.loss X Y p):=by
 rw [← KT,qYW]
 haveI:=E2 G g.Shift
 congr 1;unfold Bins.loss;refine Sums.pointwise _ _ false (Sums.self _ _ (zr6 g p X Y 0)) (Sums.sub _ (Display.probability _ _ _ rfl) (Sums.self _ _ (g.lossesLegal X Y p))) True.intro ?_;intro
 simp only[KT,Slices.loss,e,Bins.part];ring
lemma qYX (h:g.trim p=p):(RB g p p).Within (-g.h) g.h:=by
 apply Flag.within_pi;intro i
 have d:=g.within (ifst i) p (isnd i)
 unfold Bins.trim at h;rw [Sector.see,Bins.trim,← CutMap.map_clamp,h] at d
 exact(d.shift _ _).mono (by linarith only) (by linarith only)
variable{A:SB.{0}}[locTier.Small A]{X:Board A V}{f:Menu A}{m:G.R}{T:TD}{g}
lemma Weir.stack (w:Weir g T X m) {O} (s:Stack O V):Stack O (JR g p):=by
 have a:ledgerD.Small g.Shift:=W3 w.jL
 have b:ledgerD.Small g.Row:=W3 (by rw [G8,QW];exact w.count.add ledgerD.mod_one)
 exact s.sectors (I7 g p) (LU g p)
lemma Weir.float (w:Weir g T X m):
   Float (RB g p) (L6 g):=by
 refine ⟨qQe g p,?_,uV,(qYV g p).le,?_,?_⟩
 · unfold L6 Bins.Shift;rw [ZW]
   rcases le_total ledgerD G with u|u
   · exact NC u w.jL
   · exact (Scale.R.mod _).mono u
 · intro y z r;rw [qYW]
   apply dae _ (zero_le_one.trans uV)
   haveI:=E2 G g.Shift
   refine Sums.pointwise _ _ false (Sums.self _ _ (zr6 g p y z r)) (Display.probability _ _ _ rfl) True.intro ?_;intro;exact Slices.excess ..
 · intro a ma na
   refine ⟨a+(|g.a|+g.n*g.h),ma.add (w.start.abs.add (w.count.mul w.mesh)),
    na.trans (YZ (NV (deM _) (TZ (U5 _) g.nn))),λy h=>Flag.within_pi ?_⟩
   intro i
   refine (((h.map _).shift _ _)).mono ?_ ?_
   all_goals
    have u:((min (hval (isnd i)) g.n:(ND ℕ)):(ND ℝ))*g.h<=g.n*g.h :=
     GX (by (refine (ask (ad (ad (ad MB g.n) g.k) i) _).use ?_;rintro ⟨⟨⟨_,cap0⟩,cap1⟩,i⟩);gcongr;exact dck ..) g.nn
    unfold Bins.center
    have d:=TZ (U5 (min (hval (isnd i)) g.n)) g.nn
    linarith only[u,d,le_abs_self g.a,neg_le_abs g.a]
end
inductive Side | plus | minus
lemma zJ:grain<1/1000000:=by
 have a:Grow (2:ND ℝ) 1000000 1 :=
   (M4 (by norm_num) (show (1000000:ND ℝ)<=2^20 by norm_num)).trans
     ((Z5 _).powOne 20)
 exact one_div_lt_one_div_of_lt (by norm_num)
   ((Q_large 509999970).2.lt_of_mod a (ddu _).le)
namespace Side
variable(d:Side)
def hit:V.Flag->V.Flag->G.R:=match d with
 | plus=>cF
 | minus=>SD
lemma nn (x y:V.Flag):0<=d.hit x y:=by
 cases d
 · exact zI8 ..
 exact qjC ..
def start:(ND ℝ):=match d with
 | plus=>1/10000
 | minus => -2/10000
def label:(ND ℕ):=match d with
 | plus=>1
 | minus=>0
end Side
structure Pick (d:Side) (g:Bins G) (i:g.Row):Prop where
 n:g.n=1
 a:g.a=d.start
 h:g.h=1/10000
 val:hval i=d.label
namespace Pick
variable{d:Side}{g:Bins G}{i:g.Row}(k:Pick d g i)(q:g.Shift)
include k
lemma line:d.start<=g.line q 0/\g.line q 0<=d.start+1/10000:=by
 unfold Bins.line;rw [hnatCast_zero,zero_mul]
 constructor <;> linarith only[(g.error_range q).1,(g.error_range q).2,k.h,k.a]
lemma lo (y:V.Flag):(g.part q y i).lo =
   (match d with | .plus=>⊥ | .minus=>y.cut (g.line q 0)):=by
 change g.post q y (hval i+1)=_
 rw [g.post_succ,k.val,k.n]
 cases d <;> simp[Side.label]
lemma hi (y:V.Flag):(g.part q y i).hi =
   (match d with | .plus=>y.cut (g.line q 0) | .minus=>⊤):=by
 change g.post q y (hval i)=_
 rw [k.val,Bins.post,k.n]
 cases d <;> simp[Side.label]
lemma hit_le (x y:V.Flag):d.hit x y ≤
   (((g.part q y i).see x).cut strip).dim+(g.part q y i).obj.dim -
     (((g.part q y i).see x).cut (-strip)).dim:=by
 simp only [Sector.cut_see,Sector.dim_down,Sector.dim_obj,k.lo q y,k.hi q y]
 have l:=k.line q
 cases d <;> simp only [Side.start,Side.hit,cF,SD] at * <;>
   (first | (suffices qqq0:∀ (x14:UB (ND ℝ)), ∀ (x15:UB (ND ℝ)),(Scale.Mod G x14)->(Scale.Mod G x15) -> @LE.le (UB (ND ℝ)) _ (@HAdd.hAdd (UB (ND ℝ)) (UB (ND ℝ)) (UB (ND ℝ)) _ (@ite (UB (ND ℝ)) ((strip<=x14/\strip<=x15) /\ ¬False) (@instDecidableAnd (strip<=x14/\strip<=x15) (¬False) (Classical.propDecidable (strip<=x14/\strip<=x15)) (@instDecidableNot False (Classical.propDecidable False))) 1 0) (@ite (UB (ND ℝ)) (strip<=x15 /\ ¬-strip<=x14) (@instDecidableAnd (strip<=x15) (¬-strip<=x14) (Classical.propDecidable (strip<=x15)) (@instDecidableNot (-strip<=x14) (Classical.propDecidable (-strip<=x14)))) 1 0)) (@HSub.hSub (UB (ND ℝ)) (UB (ND ℝ)) (UB (ND ℝ)) _ (@HAdd.hAdd (UB (ND ℝ)) (UB (ND ℝ)) (UB (ND ℝ)) _ (@HSub.hSub (UB (ND ℝ)) (UB (ND ℝ)) (UB (ND ℝ)) _ (@ite (UB (ND ℝ)) (strip<=x14/\Bins.line g q 0<=x15) (Classical.propDecidable (strip<=x14/\Bins.line g q 0<=x15)) 1 0) (@ite (UB (ND ℝ)) (strip<=x14/\False) (Classical.propDecidable (strip<=x14/\False)) 1 0)) (@HSub.hSub (UB (ND ℝ)) (UB (ND ℝ)) (UB (ND ℝ)) _ (@ite (UB (ND ℝ)) (Bins.line g q 0<=x15) (Classical.propDecidable (Bins.line g q 0<=x15)) 1 0) (@ite (UB (ND ℝ)) False (Classical.propDecidable False) 1 0))) (@HSub.hSub (UB (ND ℝ)) (UB (ND ℝ)) (UB (ND ℝ)) _ (@ite (UB (ND ℝ)) (-strip<=x14/\Bins.line g q 0<=x15) (Classical.propDecidable (-strip<=x14/\Bins.line g q 0<=x15)) 1 0) (@ite (UB (ND ℝ)) (-strip<=x14/\False) (Classical.propDecidable (-strip<=x14/\False)) 1 0))) from (by have qq1:=Stage.Eval.cut (@dbT G κ C V x y (stageOf x y)) strip;have qq2:=Stage.Eval.cut (@Stage.Eval.y G κ C V x y (stageOf x y)) strip;have qq3:=Stage.Mark.leak (Stage.Mark.inf qq1 qq2) (@Stage.Mark.bot G κ C V x y (stageOf x y));have qq4:=Stage.Eval.cut (@dbT G κ C V x y (stageOf x y)) (-strip);have qq5:=Stage.Mark.inf qq1 (@Stage.Mark.bot G κ C V x y (stageOf x y));have qq6:=Stage.Eval.cut (@Stage.Eval.y G κ C V x y (stageOf x y)) (Bins.line g q 0);have qq7:=Stage.Val.sub (Stage.Mark.dim (Stage.Mark.inf qq1 qq6)) (Stage.Mark.dim qq5);have qq8:=W9 qq7 (@Stage.Val.sub G κ C V x y _ _ _ _ _ (@Stage.Mark.dim G κ C V x y _ _ _ qq6) (@Stage.Mark.dim G κ C V x y _ _ _ (@Stage.Mark.bot G κ C V x y (stageOf x y))));have qq9:=Stage.Val.sub qq8 (@Stage.Val.sub G κ C V x y _ _ _ _ _ (@Stage.Mark.dim G κ C V x y _ _ _ (@Stage.Mark.inf G κ C V x y _ _ _ _ _ qq4 qq6)) (@Stage.Mark.dim G κ C V x y _ _ _ (@Stage.Mark.inf G κ C V x y _ _ _ _ _ qq4 (@Stage.Mark.bot G κ C V x y (stageOf x y)))));have qq10:=Stage.le (W9 qq3 (Stage.Mark.leak qq2 qq4)) qq9;exact C7 _ qq10 qqq0)) | (suffices qqq0:∀ (x14:UB (ND ℝ)), ∀ (x15:UB (ND ℝ)),(Scale.Mod G x14)->(Scale.Mod G x15) -> @LE.le (UB (ND ℝ)) _ (@HAdd.hAdd (UB (ND ℝ)) (UB (ND ℝ)) (UB (ND ℝ)) _ (@ite (UB (ND ℝ)) (strip<=x14 /\ ¬-strip<=x15) (@instDecidableAnd (strip<=x14) (¬-strip<=x15) (Classical.propDecidable (strip<=x14)) (@instDecidableNot (-strip<=x15) (Classical.propDecidable (-strip<=x15)))) 1 0) (@ite (UB (ND ℝ)) (True /\ ¬(-strip<=x14 \/ -strip<=x15)) (@instDecidableAnd True (¬(-strip<=x14 \/ -strip<=x15)) (Classical.propDecidable True) (@instDecidableNot (-strip<=x14 \/ -strip<=x15) (Classical.propDecidable (-strip<=x14 \/ -strip<=x15)))) 1 0)) (@HSub.hSub (UB (ND ℝ)) (UB (ND ℝ)) (UB (ND ℝ)) _ (@HAdd.hAdd (UB (ND ℝ)) (UB (ND ℝ)) (UB (ND ℝ)) _ (@HSub.hSub (UB (ND ℝ)) (UB (ND ℝ)) (UB (ND ℝ)) _ (@ite (UB (ND ℝ)) (strip<=x14/\True) (Classical.propDecidable (strip<=x14/\True)) 1 0) (@ite (UB (ND ℝ)) (strip<=x14/\Bins.line g q 0<=x15) (Classical.propDecidable (strip<=x14/\Bins.line g q 0<=x15)) 1 0)) (@HSub.hSub (UB (ND ℝ)) (UB (ND ℝ)) (UB (ND ℝ)) _ (@ite (UB (ND ℝ)) True (Classical.propDecidable True) 1 0) (@ite (UB (ND ℝ)) (Bins.line g q 0<=x15) (Classical.propDecidable (Bins.line g q 0<=x15)) 1 0))) (@HSub.hSub (UB (ND ℝ)) (UB (ND ℝ)) (UB (ND ℝ)) _ (@ite (UB (ND ℝ)) (-strip<=x14/\True) (Classical.propDecidable (-strip<=x14/\True)) 1 0) (@ite (UB (ND ℝ)) (-strip<=x14/\Bins.line g q 0<=x15) (Classical.propDecidable (-strip<=x14/\Bins.line g q 0<=x15)) 1 0))) from (by have qq1:=Stage.Eval.cut (@dbT G κ C V x y (stageOf x y)) strip;have qq2:=Stage.Eval.cut (@Stage.Eval.y G κ C V x y (stageOf x y)) (-strip);have qq3:=Stage.Eval.cut (@dbT G κ C V x y (stageOf x y)) (-strip);have qq4:=Stage.Mark.leak (@Stage.Mark.top G κ C V x y (stageOf x y)) (Stage.Mark.sup qq3 qq2);have qq5:=Stage.Mark.inf qq1 (@Stage.Mark.top G κ C V x y (stageOf x y));have qq6:=Stage.Eval.cut (@Stage.Eval.y G κ C V x y (stageOf x y)) (Bins.line g q 0);have qq7:=Stage.Val.sub (Stage.Mark.dim qq5) (Stage.Mark.dim (Stage.Mark.inf qq1 qq6));have qq8:=W9 qq7 (@Stage.Val.sub G κ C V x y _ _ _ _ _ (@Stage.Mark.dim G κ C V x y _ _ _ (@Stage.Mark.top G κ C V x y (stageOf x y))) (@Stage.Mark.dim G κ C V x y _ _ _ qq6));have qq9:=Stage.Val.sub qq8 (@Stage.Val.sub G κ C V x y _ _ _ _ _ (@Stage.Mark.dim G κ C V x y _ _ _ (@Stage.Mark.inf G κ C V x y _ _ _ _ _ qq3 (@Stage.Mark.top G κ C V x y (stageOf x y)))) (@Stage.Mark.dim G κ C V x y _ _ _ (@Stage.Mark.inf G κ C V x y _ _ _ _ _ qq3 qq6)));have qq10:=Stage.le (W9 (Stage.Mark.leak qq1 qq2) qq4) qq9;exact C7 _ qq10 qqq0))) <;> intros <;> simp[strip,ite_and] <;> split_ifs <;> (first | (linarith;done) | (norm_num;done))
omit k in theorem detect (x y:V.Flag) (u:y.Within (-grain) grain):
   (x.cut strip).dim+V.dim - (x.cut (-strip)).dim<=10^8*e x y:=by
 unfold e;(suffices q0:∀ (x8:UB (ND ℝ)), ∀ (x9:UB (ND ℝ)),(Scale.Mod G x8)->(Scale.Mod G x9)->(-grain<=x9/\x9<=grain) -> @LE.le (UB (ND ℝ)) _ (@HSub.hSub (UB (ND ℝ)) (UB (ND ℝ)) (UB (ND ℝ)) _ (@HAdd.hAdd (UB (ND ℝ)) (UB (ND ℝ)) (UB (ND ℝ)) _ (@ite (UB (ND ℝ)) (strip<=x8) (Classical.propDecidable (strip<=x8)) 1 0) 1) (@ite (UB (ND ℝ)) (-strip<=x8) (Classical.propDecidable (-strip<=x8)) 1 0)) (10^8*(x8 - x9)^2) from (by have q1:=Stage.Eval.cut (@S7 G κ C V x y (stageOf x y)) strip;have q2:=W9 (Stage.Mark.dim q1) (@Stage.dim G κ C V x y (stageOf x y));have q3:=Stage.Eval.cut (@S7 G κ C V x y (stageOf x y)) (-strip);have q4:=dem (@S7 G κ C V x y (stageOf x y)) (@Stage.Eval.y G κ C V x y (stageOf x y));have q6:=KX q4 (Stage.Scalar.pow (@C6 G 10) 8);have q7:=Stage.le (Stage.Val.sub q2 (Stage.Mark.dim q3)) q6;have q8:=Stage.usingHyp _ q7 (@Stage.Two.hyp G κ C V x y _ _ _ (@EW G κ C V x y _ y _ (@Stage.Eval.y G κ C V x y (stageOf x y)) _ _)) u;have q9 := @id (∀ (x17:UB (ND ℝ)), ∀ (x18:UB (ND ℝ)),(Scale.Mod G x17)->(Scale.Mod G x18)->(-grain<=x18/\x18<=grain) -> @LE.le (UB (ND ℝ)) _ ((if strip<=x17 then 1 else 0)+1 - if -strip<=x17 then 1 else 0) (@HMul.hMul (UB (ND ℝ)) (UB (ND ℝ)) (UB (ND ℝ)) _ (@HPow.hPow (UB (ND ℝ)) ℕ (UB (ND ℝ)) _ (@Scale.R.val G 10) 8) ((x17 - x18)^2)):) q0;exact C7 _ q8 q9));intro a b _ _ h
 have:=zJ
 simp[strip];split_ifs <;> (first | (nlinarith;done) | (linarith;done))
lemma signal (x y z:V.Flag) (u:z.Within (-grain) grain):
  d.hit x y<=10^8*e ((g.part q y i).see x) ((g.part q y i).see z) :=
 (k.hit_le q x y).trans (detect _ _ (u.map _))
lemma qU3 (x y:V.Flag):d.hit x y<=(g.part q y i).obj.dim :=
 (k.hit_le q x y).trans (by
   (suffices qqq0:∀ (x12:UB (ND ℝ)), ∀ (x13:UB (ND ℝ)),(Scale.Mod G x12)->(Scale.Mod G x13) -> @LE.le (UB (ND ℝ)) _ (@HSub.hSub (UB (ND ℝ)) (UB (ND ℝ)) (UB (ND ℝ)) _ (@HAdd.hAdd (UB (ND ℝ)) (UB (ND ℝ)) (UB (ND ℝ)) _ (@ite (UB (ND ℝ)) (strip<=x12) (Classical.propDecidable (strip<=x12)) 1 0) 1) (@ite (UB (ND ℝ)) (-strip<=x12) (Classical.propDecidable (-strip<=x12)) 1 0)) 1 from (by have qq1 := @dbT G κ C (Sector.obj (Bins.part g q y i)) (Sector.see (Bins.part g q y i) x) (Sector.see (Bins.part g q y i) x) (stageOf (Sector.see (Bins.part g q y i) x) (Sector.see (Bins.part g q y i) x));have qq2 := @Stage.dim G κ C (Sector.obj (Bins.part g q y i)) (Sector.see (Bins.part g q y i) x) (Sector.see (Bins.part g q y i) x) (stageOf (Sector.see (Bins.part g q y i) x) (Sector.see (Bins.part g q y i) x));have qq3:=W9 (Stage.Mark.dim (Stage.Eval.cut qq1 strip)) qq2;have qq4:=Stage.Val.sub qq3 (Stage.Mark.dim (Stage.Eval.cut qq1 (-strip)));exact C7 _ (Stage.le qq4 qq2) qqq0))
   intros;simp[strip];split_ifs <;> (first | (norm_num;done) | (linarith;done)))
lemma qU2 (y z:V.Flag) (u:z.Within (-grain) grain):
   (g.part q y i).obj.dim<=10^10*y.excess z (1/1000000):=by
 rw [Sector.dim_obj,k.lo,k.hi]
 have l:=k.line q
 have:=zJ
 cases d <;> simp only [Side.start] at * <;>
   unfold Flag.excess <;> (first | (suffices qqq0:∀ (x:UB (ND ℝ)), ∀ (x18:UB (ND ℝ)),(Scale.Mod G x)->(Scale.Mod G x18)->(-grain<=x18/\x18<=grain) -> @LE.le (UB (ND ℝ)) _ (@HSub.hSub (UB (ND ℝ)) (UB (ND ℝ)) (UB (ND ℝ)) _ (@ite (UB (ND ℝ)) (Bins.line g q 0<=x) (Classical.propDecidable (Bins.line g q 0<=x)) 1 0) (@ite (UB (ND ℝ)) False (Classical.propDecidable False) 1 0)) (10^10*(max (x + -(1/1000000) - x18) 0^2+max (x18 + -(1/1000000) - x) 0^2)) from (by have qq1:=Stage.Eval.cut (@dbT G κ C V y z (stageOf y z)) (Bins.line g q 0);have qq2:=Stage.Mark.dim (@Stage.Mark.bot G κ C V y z (stageOf y z));have qq4:=A9 (@C6 G (1/1000000));have qq5:=CQ (@dbT G κ C V y z (stageOf y z)) (@Stage.Eval.y G κ C V y z (stageOf y z)) qq4;have qq6:=CQ (@Stage.Eval.y G κ C V y z (stageOf y z)) (@dbT G κ C V y z (stageOf y z)) qq4;have qq8:=KX (W9 qq5 qq6) (Stage.Scalar.pow (@C6 G 10) 10);have qq9:=Stage.le (Stage.Val.sub (Stage.Mark.dim qq1) qq2) qq8;have qq10:=Stage.usingHyp _ qq9 (@Stage.Two.hyp G κ C V y z _ _ _ (@EW G κ C V y z _ z _ (@Stage.Eval.y G κ C V y z (stageOf y z)) _ _)) u;have qq11 := @id (∀ (x:UB (ND ℝ)), ∀ (x29:UB (ND ℝ)),(Scale.Mod G x)->(Scale.Mod G x29)->(-grain<=x29/\x29<=grain) -> @LE.le (UB (ND ℝ)) _ (@HSub.hSub (UB (ND ℝ)) (UB (ND ℝ)) (UB (ND ℝ)) _ (if Bins.line g q 0<=x then 1 else 0) (@ite (UB (ND ℝ)) False (Classical.propDecidable False) 1 0)) (@HMul.hMul (UB (ND ℝ)) (UB (ND ℝ)) (UB (ND ℝ)) _ (@HPow.hPow (UB (ND ℝ)) ℕ (UB (ND ℝ)) _ (@Scale.R.val G 10) 10) (@HAdd.hAdd (UB (ND ℝ)) (UB (ND ℝ)) (UB (ND ℝ)) _ (@HPow.hPow (UB (ND ℝ)) ℕ (UB (ND ℝ)) _ (@max (UB (ND ℝ)) _ (@HSub.hSub (UB (ND ℝ)) (UB (ND ℝ)) (UB (ND ℝ)) _ (@HAdd.hAdd (UB (ND ℝ)) (UB (ND ℝ)) (UB (ND ℝ)) _ x (@Neg.neg (UB (ND ℝ)) _ (@Scale.R.val G (1/1000000)))) x29) 0) 2) (@HPow.hPow (UB (ND ℝ)) ℕ (UB (ND ℝ)) _ (@max (UB (ND ℝ)) _ (@HSub.hSub (UB (ND ℝ)) (UB (ND ℝ)) (UB (ND ℝ)) _ (@HAdd.hAdd (UB (ND ℝ)) (UB (ND ℝ)) (UB (ND ℝ)) _ x29 (@Neg.neg (UB (ND ℝ)) _ (@Scale.R.val G (1/1000000)))) x) 0) 2)))) qqq0;exact C7 _ qq10 qq11)) | (suffices qqq0:∀ (x:UB (ND ℝ)), ∀ (x18:UB (ND ℝ)),(Scale.Mod G x)->(Scale.Mod G x18)->(-grain<=x18/\x18<=grain) -> @LE.le (UB (ND ℝ)) _ (@HSub.hSub (UB (ND ℝ)) (UB (ND ℝ)) (UB (ND ℝ)) _ (@ite (UB (ND ℝ)) True (Classical.propDecidable True) 1 0) (@ite (UB (ND ℝ)) (Bins.line g q 0<=x) (Classical.propDecidable (Bins.line g q 0<=x)) 1 0)) (10^10*(max (x + -(1/1000000) - x18) 0^2+max (x18 + -(1/1000000) - x) 0^2)) from (by have qq1:=Stage.Mark.dim (@Stage.Mark.top G κ C V y z (stageOf y z));have qq2:=Stage.Eval.cut (@dbT G κ C V y z (stageOf y z)) (Bins.line g q 0);have qq4:=A9 (@C6 G (1/1000000));have qq5:=CQ (@dbT G κ C V y z (stageOf y z)) (@Stage.Eval.y G κ C V y z (stageOf y z)) qq4;have qq6:=CQ (@Stage.Eval.y G κ C V y z (stageOf y z)) (@dbT G κ C V y z (stageOf y z)) qq4;have qq8:=KX (W9 qq5 qq6) (Stage.Scalar.pow (@C6 G 10) 10);have qq9:=Stage.le (Stage.Val.sub qq1 (Stage.Mark.dim qq2)) qq8;have qq10:=Stage.usingHyp _ qq9 (@Stage.Two.hyp G κ C V y z _ _ _ (@EW G κ C V y z _ z _ (@Stage.Eval.y G κ C V y z (stageOf y z)) _ _)) u;have qq11 := @id (∀ (x:UB (ND ℝ)), ∀ (x29:UB (ND ℝ)),(Scale.Mod G x)->(Scale.Mod G x29)->(-grain<=x29/\x29<=grain) -> @LE.le (UB (ND ℝ)) _ (@HSub.hSub (UB (ND ℝ)) (UB (ND ℝ)) (UB (ND ℝ)) _ (@ite (UB (ND ℝ)) True (Classical.propDecidable True) 1 0) (if Bins.line g q 0<=x then 1 else 0)) (@HMul.hMul (UB (ND ℝ)) (UB (ND ℝ)) (UB (ND ℝ)) _ (@HPow.hPow (UB (ND ℝ)) ℕ (UB (ND ℝ)) _ (@Scale.R.val G 10) 10) (@HAdd.hAdd (UB (ND ℝ)) (UB (ND ℝ)) (UB (ND ℝ)) _ (@HPow.hPow (UB (ND ℝ)) ℕ (UB (ND ℝ)) _ (@max (UB (ND ℝ)) _ (@HSub.hSub (UB (ND ℝ)) (UB (ND ℝ)) (UB (ND ℝ)) _ (@HAdd.hAdd (UB (ND ℝ)) (UB (ND ℝ)) (UB (ND ℝ)) _ x (@Neg.neg (UB (ND ℝ)) _ (@Scale.R.val G (1/1000000)))) x29) 0) 2) (@HPow.hPow (UB (ND ℝ)) ℕ (UB (ND ℝ)) _ (@max (UB (ND ℝ)) _ (@HSub.hSub (UB (ND ℝ)) (UB (ND ℝ)) (UB (ND ℝ)) _ (@HAdd.hAdd (UB (ND ℝ)) (UB (ND ℝ)) (UB (ND ℝ)) _ x29 (@Neg.neg (UB (ND ℝ)) _ (@Scale.R.val G (1/1000000)))) x) 0) 2)))) qqq0;exact C7 _ qq10 qq11))) <;> intros <;> simp <;> split_ifs <;> (first | ((simp only[max_def,min_def,abs_eq_max_neg] at *; split_ifs at * <;> nlinarith );done) | (bound;done))
lemma near (x y:V.Flag) (u:x.Within (-grain) grain):
  x.excess (g.trim y) 2=0:=by
 have:=zJ
 unfold Bins.trim Flag.excess
 (suffices q0:∀ (x y:UB (ND ℝ)),Scale.Mod G x->Scale.Mod G y -> -grain<=x/\x<=grain->max (x + -2 - min (max y g.a) (Bins.b g)) 0^2+max (min (max y g.a) (Bins.b g) + -2 - x) 0^2=0 from (by have q1:=Stage.Eval.clamp (@Stage.Eval.y G κ C V x y (stageOf x y)) _ _ (@Bins.ma G g) (@Bins.mb G g);have q3:=CQ (@dbT G κ C V x y (stageOf x y)) q1 (A9 (@C6 G 2));have q4:=CQ q1 (@dbT G κ C V x y (stageOf x y)) (A9 (@C6 G 2));have q5:=Stage.eq (W9 q3 q4) (@Stage.zero G κ C V x y (stageOf x y));have q6:=Stage.usingHyp _ q5 (@Stage.Two.hyp G κ C V x y _ _ _ (@EW G κ C V x y _ x _ (@dbT G κ C V x y (stageOf x y)) _ _)) u;have q7 := @id (∀ (x20:UB (ND ℝ)), ∀ (x21:UB (ND ℝ)),(Scale.Mod G x20)->(Scale.Mod G x21)->(-grain<=x20/\x20<=grain) -> @Eq (UB (ND ℝ)) (@HAdd.hAdd (UB (ND ℝ)) (UB (ND ℝ)) (UB (ND ℝ)) _ (@HPow.hPow (UB (ND ℝ)) ℕ (UB (ND ℝ)) _ (@max (UB (ND ℝ)) _ (@HSub.hSub (UB (ND ℝ)) (UB (ND ℝ)) (UB (ND ℝ)) _ (@HAdd.hAdd (UB (ND ℝ)) (UB (ND ℝ)) (UB (ND ℝ)) _ x20 (@Neg.neg (UB (ND ℝ)) _ (@Scale.R.val G 2))) (min (max x21 g.a) (Bins.b g))) 0) 2) (@HPow.hPow (UB (ND ℝ)) ℕ (UB (ND ℝ)) _ (@max (UB (ND ℝ)) _ (@HSub.hSub (UB (ND ℝ)) (UB (ND ℝ)) (UB (ND ℝ)) _ (@HAdd.hAdd (UB (ND ℝ)) (UB (ND ℝ)) (UB (ND ℝ)) _ (min (max x21 g.a) (Bins.b g)) (@Neg.neg (UB (ND ℝ)) _ (@Scale.R.val G 2))) x20) 0) 2)) 0) q0;exact C7 _ q6 q7));intros
 simp[Bins.b,k.n,k.a,k.h];cases d <;> simp[Side.start] <;> grind
end Pick
section
variable{A:SB.{0}}[locTier.Small A]{X:Board A V}{f:Menu A}{m:G.R}{T:TD}
open Pier
structure Silent (p:Pier A) (f:Menu A) (X:Board A V) (m:G.R):Prop where
 surf:Surf wave f X m
 smooth:Smooth wave X m
 ground:HD X
 gate:braid p∈f
 q12:Quiet m (X {fst p}) (X {snd p})
 q21:Quiet m (X {snd p}) (X {fst p})
 q3:Quiet m (X {thd p}) (X (pair p))
namespace Silent
variable{p:Pier A}(h:Silent p f X m)
include h
lemma lx:LD X:=h.surf.legal
lemma boardLeg(S):LD (X S):=h.lx.app (C4 S)
lemma yA (S) (q:HPerm (Sea A)):LD (λx=>X S (q x)) :=
 T4 λQ _ hx=>(h.boardLeg S).map ((permAt.map (C4 q Q)).app hx)
def y7 (S:HFinset A) (q:HPerm (Sea A)) (t:(ND ℝ)):Pool V (Sea A) m :=
 mark m (λx=>X S (q x)) t (h.yA S q)
lemma anti(S q):Antitone (h.y7 S q):=λ _ _=>Jh
lemma light (x):(X ∅ x).Within (-strip) strip :=
 (h.ground x).mono (by unfold strip;linarith only[zJ]) (by unfold strip;linarith only[zJ])
omit h in
lemma qd8 (a b c d:V.Flag):e (a+c) (b+d)<=a.quadGap b c d:=by
 have k:=a.d_mid_quad b c d
 simp only [Flag.mid,Flag.d_def,Flag.finePt_scale,Arena.Pt.d_smul] at k
 unfold e;rw [Flag.d_def]
 rw [show max (G.res (1/2)) 0=1/2 from by
  rw [show (1/2:ND ℝ)=((1/2:G.R)).val from rfl,deh,max_eq_left (by norm_num)]] at k
 linarith only[k]
lemma link (a c) (r:Rect a (pair p) c ∅) (q:HPerm (Sea A)):
  Small G1 m
   (d2 (λx=>X a (q x)+X c (q x)) (λx=>X (pair p) (q x)+X ∅ (q x))):=by
 have l:LD X:=h.lx
 have la:=h.boardLeg a
 have lb:=h.boardLeg (pair p)
 have lc:=h.boardLeg c
 have le:=h.boardLeg ∅
 have u:=fG la lc
 have v:=fG lb le
 rw [compose (λx=>X a x+X c x) (λx=>X (pair p) x+X ∅ x) q u v]
 have k:d2 (λx=>X a x+X c x) (λx=>X (pair p) x+X ∅ x) ≤
   gap (X a) (X (pair p)) (X c) (X ∅):=by
  unfold Kayak.gap d2;refine Sums.pointwise _ _ false (Sums.self _ _ (legE u v)) (Sums.sub _ (Sums.sub _ (Sums.add _ (Sums.add _ (Sums.add _ (Sums.self _ _ (legE la lb)) (Sums.self _ _ (legE lb lc))) (Sums.self _ _ (legE lc le))) (Sums.self _ _ (legE le la))) (Sums.self _ _ (legE la lc))) (Sums.self _ _ (legE lb le))) True.intro ?_;intro;exact qd8 ..
 have n:=d2_nn (x:=λx=>X a x+X c x) (y:=λx=>X (pair p) x+X ∅ x)
 exact((h.smooth _ _ _ _ r).weaken (QS_strictMono.monotone (by decide:5<=509999960))).reduce n k
def JH:(ND ℝ):=3*strip
lemma below (a c) (r:Rect a (pair p) c ∅) (k:Quiet m (X a) (X c)) q t (u:strip<=t):
   h.y7 a q t<=h.y7 (pair p) q (t-JH):=by
 have l:LD X:=h.lx
 exact (qUs (s:=t-strip) (by linarith only) u
     ((k.reindex q).faces (ly:=h.yA c q))).trans
   ((ZU (s:=t-strip-strip) (by linarith only) (h.link a c r q)).trans
     (qUy (by unfold JH;linarith only) (λ _=>h.light _) (h.yA ∅ q)).2)
omit h [locTier.Small A] in
lemma lanes (p:Pier A):
  Rect {fst p} (pair p) {snd p} ∅ /\ Rect {snd p} (pair p) {fst p} ∅ := by
 unfold Rect;(refine(ask (ad (ad MB A) p) _).use ?_;rintro⟨⟨_,A⟩,p⟩);simp;have:=p.ab;grind
lemma first (q t) (u:strip<=t):
  h.y7 {fst p} q t<=h.y7 (pair p) q (t-JH) :=
 h.below _ _ (lanes p).1 h.q12 q t u
lemma second (q t) (u:strip<=t):
  h.y7 {snd p} q t<=h.y7 (pair p) q (t-JH) :=
 h.below _ _ (lanes p).2 h.q21 q t u
lemma zbm (q t s) (u:2*s+2*strip<=t):
   h.y7 (pair p) q t<=h.y7 {fst p} q s⊔h.y7 {snd p} q s:=by
 have l:LD X:=h.lx
 have v:=h.link _ _ (lanes p).1 q
 rw [d2_sym] at v
 exact (qUy (s:=t-strip) (by linarith only)
   (λ _=>h.light _) (h.yA ∅ q)).1.trans
    ((ZU (s:=2*s) (by linarith only[u]) v).trans (qUw AY))
lemma qke (q t):
  h.y7 (pair p) (hetrans q (align (braid p))) t<=h.y7 (pair p) q (t-strip):=by
 apply ZU (by linarith only)
 have l:LD X:=h.lx
 rw [d2_sym]
 simp_rw [hetrans_apply]
 rw [compose _ (λx=>X (pair p) (align (braid p) x)) q (h.boardLeg (pair p)) (h.yA (pair p) (align (braid p)))]
 change Small _ _ (cost _ _)
 exact Small.weaken (h.surf.gate _ _ h.gate (Pier.pure p))
  (QS_strictMono.monotone (by decide:5<=509999960))
end Silent
end
def Tight (t:V.Sector) :=
 ∀ (x y:V.Flag) r,(t.see x).excess (t.see y) r<=x.excess y r
section
variable(g:Bins G)(p:V.Flag)(i:g.Row)
lemma Xn {I:SB.{0}} {t:I->V.Sector}
  (l:LD t) (a b c d:V.Flag):
  LD (λj=>((t j).see a).quadGap ((t j).see b) ((t j).see c) ((t j).see d)):=by
 refine T4 λQ _ hi => ?_
 have u:=(Sector.legal_see.map (C4 V Q)).app (l.map hi)
 have v:=(Sector.legal_obj.map (C4 V Q)).app (l.map hi)
 exact ((((Flag.legal_quadGap.map v).app (u.app (C4 a Q))).app
  (u.app (C4 b Q))).app (u.app (C4 c Q))).app (u.app (C4 d Q))
lemma qBg:LD (λj=>g.part j p i) :=
 T4 λQ _ hj=>(((g.legal_part.map (C4 V Q)).app hj).app
  (C4 p Q)).app (C4 i Q)
private lemma zzK {n:ND ℕ} [G.Small (HFin n)] (s:Slices V n) (j:HFin n):
  Tight (s.slice j):=by
 intro x y r
 have l:LD (λi=>((s.slice i).see x).excess ((s.slice i).see y) r) :=
  T4 λQ _ hi =>
   (((Flag.legal_excess.map (s.objPlot.map hi)).app ((s.seePlot x).map hi)).app
    ((s.seePlot y).map hi)).app (C4 r Q)
 exact(Scale.single_le_sum l (λ _=>Flag.excess_nonneg ..) j).trans (s.excess x y r)
lemma zsm(q):Tight (g.part q p i):=zzK (g.slices q p) i
lemma zsc (a b c d:V.Flag):
   ravg (λq=>((g.part q p i).see a).quadGap ((g.part q p i).see b)
    ((g.part q p i).see c) ((g.part q p i).see d)) ≤
    a.quadGap b c d+g.loss a c p+g.loss b d p:=by
 haveI:=E2 G g.Shift
 unfold Bins.loss;refine Sums.pointwise _ _ false (Sums.self _ _ (Xn (qBg g p i) a b c d)) (Sums.add _ (Sums.add _ (Display.probability _ _ _ rfl) (Sums.self _ _ (g.lossesLegal a c p))) (Sums.self _ _ (g.lossesLegal b d p))) True.intro ?_;intro q
 refine le_trans ?_ (le_trans (Slices.sum_quadGap (g.slices q p) a b c d).le ?_)
 · exact Scale.single_le_sum (f:=λj=>((g.part q p j).see a).quadGap ((g.part q p j).see b)
    ((g.part q p j).see c) ((g.part q p j).see d)) (Xn (g.slices q p).slicePlot a b c d) (λ _=>Flag.quadGap_nonneg ..) i
 · let s:=g.slices q p
   linarith only[s.loss_nonneg a b,s.loss_nonneg b c,s.loss_nonneg c d,s.loss_nonneg d a]
end
lemma zvt (t:V.Sector):t.obj.dim<=V.dim:=by
 rw [Sector.dim_obj]
 exact sub_le_iff_le_add.mpr (le_add_of_le_of_nonneg (Sub.dim_le _) (Sub.dim_nonneg _))
variable{A:SB.{0}}[locTier.Small A]{X:Board A V}{f:Menu A}{m:G.R}{T:TD}
def wt(t:V.Sector):=t.obj.dim
def tick (X:Board A V) (i:A) (t:V.Sector) :=
 ravg (λx=>e (t.see (X {i} x)) (t.see (X ∅ x)))
def E8 (X:Board A V) (a b c d) (t:V.Sector) :=
 ravg (λx=>(t.see (X a x)).quadGap (t.see (X b x)) (t.see (X c x)) (t.see (X d x)))
lemma oQ {J:SB.{0}} {t:J->V.Sector} (l:LD t):
  LD (λi=>(t i).obj) :=
 T4 λQ _ hi=>(Sector.legal_obj.map (C4 V Q)).app (l.map hi)
lemma pQ {J:SB.{0}} {t:J->V.Sector} (l:LD t) (x:V.Flag):
  LD (λi=>(t i).see x) :=
 T4 λQ _ hi=>((Sector.legal_see.map (C4 V Q)).app (l.map hi)).app (C4 x Q)
lemma zvp {J:SB.{0}} {t:J->V.Sector} (l:LD t) (x y:V.Flag):
  LD (λi=>e ((t i).see x) ((t i).see y)) :=
 T4 λQ _ hi=>((legal_e.map ((oQ l).map hi)).app
  ((pQ l x).map hi)).app ((pQ l y).map hi)
private lemma tickPart {J H:SB.{0}} {t:J->V.Sector} {a b:H->V.Flag}
  (l:LD t) (la:LD a) (lb:LD b):
  LD (λj x=>e ((t j).see (a x)) ((t j).see (b x))):=by
 refine T4 λ _ _ hj=>A4 λQ u _ hx => ?_
 have w:=hj.reindex u
 have z:=(Sector.legal_see.map (C4 V Q)).app (l.map w)
 exact((legal_e.map ((oQ l).map w)).app (z.app (la.map hx))).app (z.app (lb.map hx))
lemma zHA {J:SB.{0}} {t:J->V.Sector} (l:LD t) (lx:LD X) (i:A):
  LD (λj x=>e ((t j).see (X {i} x)) ((t j).see (X ∅ x))) :=
 tickPart l (lx.app (C4 {i})) (lx.app (C4 ∅))
lemma zq3 {J:SB.{0}} {t:J->V.Sector} (l:LD t) (lx:LD X) (a b c d:HFinset A):
  LD (λj x=>((t j).see (X a x)).quadGap ((t j).see (X b x))
   ((t j).see (X c x)) ((t j).see (X d x))):=by
 refine T4 λ _ _ hj=>A4 λQ u _ hx => ?_
 have w:=hj.reindex u
 have s:=(Sector.legal_see.map (C4 V Q)).app (l.map w)
 exact ((((Flag.legal_quadGap.map ((oQ l).map w)).app
  (s.app ((lx.map (C4 a Q)).app hx))).app
  (s.app ((lx.map (C4 b Q)).app hx))).app
  (s.app ((lx.map (C4 c Q)).app hx))).app
  (s.app ((lx.map (C4 d Q)).app hx))
lemma zFr {I J:SB.{0}} {f:J->I->G.R} (l:LD f):
  LD (λx j=>f j x) :=
 T4 λ _ _ hx=>A4 λ _ u _ hj=>(l.map hj).app (hx.reindex u)
lemma zq4 (lx:LD X) (a b c d:HFinset A) (t:V.Sector):
  LD (λx=>(t.see (X a x)).quadGap (t.see (X b x))
   (t.see (X c x)) (t.see (X d x))):=by
 refine T4 λQ _ hx => ?_
 have s:=(Sector.legal_see.map (C4 V Q)).app (C4 t Q)
 exact ((((Flag.legal_quadGap.map (C4 t.obj Q)).app
  (s.app ((lx.map (C4 a Q)).app hx))).app
  (s.app ((lx.map (C4 b Q)).app hx))).app
  (s.app ((lx.map (C4 c Q)).app hx))).app
  (s.app ((lx.map (C4 d Q)).app hx))
lemma zq5 (a b c d t) (lx:LD X:=by exact J1 _):0<= E8 X a b c d t:=by
 have l:=zq4 lx a b c d t
 unfold E8;refine Sums.pointwise _ _ false (Display.probability _ _ _ rfl) (Sums.self _ _ l) True.intro ?_;intro;exact Flag.quadGap_nonneg ..
def Away (s a b c d:HFinset A) :=
 Rect a b c d/\Off s a/\Off s b/\Off s c/\Off s d
structure Roll (X:Board A V) (m:G.R) (s:HFinset A) (i:A)
  {J:SB.{0}} [ZF J] [Nonempty J] (t:J->V.Sector):Prop where
 legal:LD t
 tight:∀ j,Tight (t j)
 weight:Mild G1 m (ravg λj=>wt (t j))
 heavy:¬ Small G1 m (ravg λj=>wt (t j))
 signal:¬ Small G1 m (ravg λj=>tick X i (t j))
 flat:∀ a b c d,Away s a b c d->Small b8 m (ravg λj=>E8 X a b c d (t j))
structure Dock (f:Menu A) (X:Board A V) (m:G.R) (s:HFinset A):Prop where
 surf:Surf b8 f X m
 ground:HD X
 weight:Mild G1 m V.dim
 heavy:¬ Small G1 m V.dim
 signal:∃ i:A, ¬ Small G1 m (d2 (X {i}) (X ∅))
 flat:∀ a b c d,Away s a b c d->Small b8 m (gap (X a) (X b) (X c) (X d))
section
variable{s:HFinset A}{i:A}{K:SB.{0}}[ledgerD.Small K][G.Small K][Nonempty K][ZF K]{t:K->V.Sector}
set_option maxHeartbeats 900000 in
lemma Roll.dock {O} (st:Stack O V) (h:Surf wave f X m) (b:HD X)
   (r:Roll X m s i t):
   ∃ (W:C.Obj) (Y:Board A W) (n:G.R),Stack O W/\Dock f Y n s:=by
 have lx:LD X:=h.legal
 have lt:LD t:=r.legal
 let W:=(HX.Obj.pi (λj=>(t j).obj))
 have lo:=oQ lt
 have lw:LD (λj=>wt (t j)):=T4 λ _ _ hj=>HX.Obj.legal_dim.map (lo.map hj)
 let F (x:V.Flag):W.Flag:=Flag.pi (λj=>(t j).see x) lo (pQ lt x)
 have lf:LD F:=by
   refine T4 λQ _ hx=>(((((Flag.legal_pi.map (C4 K Q)).app
     (E5 _)).app (lo Q)).app ?_).app (E5 _)).app (E5 _)
   exact A4 λP u _ hj=>((Sector.legal_see.map (C4 V P)).app
     (lt.map hj)).app (hx.reindex u)
 let Y a x:=F (X a x)
 let p:=G.res (hcard K)
 have dim:W.dim=p*ravg (λj=>wt (t j)) :=
   (dim_pi _ lo).trans (AL _ lw)
 have within {c:(ND ℝ)} {x:V.Flag} (w:x.Within (-c) c):(F x).Within (-c) c :=
   Flag.within_pi (λ _=>w.map _)
 have ge:1<=p:=uV
 have pn:0<p:=by positivity
 have fl:Float F p:=by
   refine ⟨lf,?_,ge,?_,?_,λa ma na=>⟨a,ma,na,λ _=>within⟩⟩
   · exact NC h.coarse (ledgerD.small_mod K)
   · rw [dim];apply dae _ pn.le
     refine Sums.pointwise _ _ false (Sums.self _ _ (lw)) (Display.probability _ _ _ rfl) True.intro ?_;intro;exact zvt _
   intro x y u;unfold F p
   have exL:LD (λj=>((t j).see x).excess ((t j).see y) u) :=
     T4 λQ _ hj=>(((Flag.legal_excess.map (lo.map hj)).app
      ((pQ lt x).map hj)).app ((pQ lt y).map hj)).app (C4 u Q)
   rw [Flag.excess_pi,AL _ exL];apply dae _ pn.le
   refine Sums.pointwise _ _ false (Sums.self _ _ (exL)) (Display.probability _ _ _ rfl) True.intro ?_;intro;exact r.tight ..
 have ly:LD Y:=T4 λ _ _ ha=>A4 λ _ u _ hx =>
   lf.map ((lx.map (ha.reindex u)).app hx)
 refine ⟨W,Y,p*m,st.sectors t,fl.surf h (QS_strictMono.monotone (by decide:509999930<=509999960)),λx=>within (b x),
   ?_,?_,⟨i,?_⟩,?_⟩
 · unfold Mild;rw [dim,mul_div_mul_left _ _ pn.ne'];exact r.weight
 · unfold Small;rw [dim,mul_div_mul_left _ _ pn.ne'];exact r.heavy
 · have eq:d2 (Y {i}) (Y ∅)=p*ravg (λj=>tick X i (t j)):=by
     have lk:=zHA lt lx i
     unfold tick;rw [ravg_swap _ lk];unfold d2
     refine Sums.pointwise _ _ false (Sums.self _ _ (y5 ly {i} ∅)) (Sums.mul_left _ _ (Sums.self _ _ (curAvgLeg (zFr lk)))) True.intro ?_;intro;unfold Y F e
     rw [Flag.d_sq_pi];exact AL _ (zvp lt _ _)
   unfold Small;rw [eq,mul_div_mul_left _ _ pn.ne'];exact r.signal
 intro a b c d away
 have eq:gap (Y a) (Y b) (Y c) (Y d)=p*ravg (λj=>E8 X a b c d (t j)):=by
   have lr:=zq3 lt lx a b c d
   unfold E8;rw [ravg_swap _ lr];unfold Kayak.gap d2
   refine Sums.pointwise _ _ false (Sums.sub _ (Sums.sub _ (Sums.add _ (Sums.add _ (Sums.add _ (Sums.self _ _ (y5 ly a b)) (Sums.self _ _ (y5 ly b c))) (Sums.self _ _ (y5 ly c d))) (Sums.self _ _ (y5 ly d a))) (Sums.self _ _ (y5 ly a c))) (Sums.self _ _ (y5 ly b d))) (Sums.mul_left _ _ (Sums.self _ _ (curAvgLeg (zFr lr)))) True.intro ?_;intro x
   change (Y a x).quadGap _ _ _=_
   unfold Y F;rw [Flag.quadGap_pi];exact AL _ (Xn lt _ _ _ _)
 unfold Small;rw[eq,mul_div_mul_left _ _ pn.ne'];exact r.flat _ _ _ _ away
end
open Pier
namespace Silent
private lemma qeL {U R:SB.{0}} (g:HPerm U) (x:Tape U R) (r:R) (i:U):
  align (sew g) x r (g i)=x r i:=by
 refine (ask (ad (ad (ad (ad (ad (ad MB U) R) g) x) r) i) _).use ?_
 rintro ⟨⟨⟨⟨⟨⟨_,U⟩,R⟩,g⟩,x⟩,r⟩,i⟩
 change x r (g.symm (g i))=x r i
 rw[g.symm_apply_apply]
variable{p:Pier A}(h:Silent p f X m)
include h
def note (w:Form) (t:(ND ℝ)):Pool V (Sea A) m :=
 mark m (λu=>X {fst p} (zI p w u)) t (by have l:LD X:=h.lx;exact λI=>A4 λJ r x a=>B1 (B1 (l J) (C4 {fst p} J)) (B1 (G4 (zI p w) J) ‹AD x›))
variable{w:Form}{q:HPerm (Sea A)}{i:A}
set_option maxHeartbeats 600000 in
lemma tone (k:At p w q i) (t):
  h.y7 {i} q t<=h.note w (t-strip)/\h.note w t<=h.y7 {i} q (t-strip):=by
 obtain ⟨g,e⟩:∃ g:HPerm A,g i=fst p:=by
  (refine (ask (ad (ad (ad MB A) i) p) _).use ?_;rintro ⟨⟨⟨_,A⟩,i⟩,p⟩);classical
  exact ⟨Equiv.swap i p.a,by simp⟩
 have l:LD X:=h.lx
 have d:Small G1 m (d2 (λx=>X {i} (q x)) (λx=>X {fst p} (zI p w x))):=by
  have d:=h.surf.perm {i} g
  have lg:LD (λi:Sea A=>align (sew g) i) :=
   (Current.permAt (I:=Sea A)).app (C4 (align (sew g)))
  rw [show himage g {i} = {fst p} from by (revert e;refine (ask (ad (ad (ad (ad MB A) g) i) p) _).use ?_;rintro ⟨⟨⟨⟨_,A⟩,g⟩,i⟩,p⟩ e);simpa, <- compose (X {i}) (λx=>X {fst p} (align (sew g) x)) q (l.app (C4 _)) (T4 λQ _ hx=>(l.map (C4 {fst p} Q)).app (lg.map hx))] at d
  have v:(λx=>X {fst p} (align (sew g) (q x))) =
    (λx=>X {fst p} (zI p w x)):=by
   funext x;apply h.surf.reads
   intro r j hj
   have y:j=fst p:=HFinset.mem_singleton.mp hj
   rw [y]
   refine Eq.trans ?_ (k x r)
   rw [← e]
   exact qeL g (q x) r i
  rw [v] at d
  exact d.weaken (QS_strictMono.monotone (by decide:5<=509999960))
 constructor <;> apply ZU (by linarith only)
 · exact d
 ·rwa[d2_sym]
lemma hush (two:Two V):h.note Trio.g Trio.high <= ⊥ := by
 have l:LD X:=h.lx
 apply Trio.stop
 · intro x y z w
   exact ⟨Shoal.fano two x.1 y.1 z.1 w.1,Shoal.dual two x.2 y.2 z.2 w.2⟩
 · exact λ _ _ _=>Jh
 · intro w x y z b k t s sl ts
   obtain ⟨q,i,j,_⟩:=beam p _ _ _ b
   refine (h.tone (Pier.xor p i j k) t).2.trans ((h.first _ _ ?_).trans
    ((h.qke q _).trans ((h.zbm q _ (s+strip) ?_).trans ?_)))
   · unfold strip;unfold Trio.low at sl;linarith only [sl,ts]
   · unfold JH strip;linarith only [ts]
   · simpa using sup_le_sup (h.tone i (s+strip)).1 (h.tone j (s+strip)).1
 · intro x y z b
   obtain ⟨q,j,r,i⟩:=beam p y z x (λa c l g e=>b a c e l g)
   have d:strip<=Trio.low - strip:=by norm_num [strip,Trio.low]
   have d':strip<=Trio.low - strip - JH:=by norm_num [strip,Trio.low,JH]
   exact (inf_le_inf ((h.tone i _).2.trans (h.anti _ _ d))
    ((sup_le ((h.tone j _).2.trans (h.first q _ d))
      ((h.tone r _).2.trans (h.second q _ d))).trans
     (h.anti _ _ d'))).trans (h.q3.reindex q).disj
omit h in
lemma qTS (x y:V.Flag) (light:y.Within (-strip) strip)
  (r:G.R):
  x.excess y 1<=2*r^2* ((x.cut (9/10)).leak ⊥ + (⊤ : V.Sub).leak (x.cut (-(9/10)))) +
   2*x.excess y r:=by
 unfold Flag.excess;(suffices q0:∀ (x9:UB (ND ℝ)), ∀ (x10:UB (ND ℝ)),(Scale.Mod G x9)->(Scale.Mod G x10)->(-strip<=x10/\x10 <= strip) -> @LE.le (UB (ND ℝ)) _ (max (x9 + -1 - x10) 0^2+max (x10 + -1 - x9) 0^2) (@HAdd.hAdd (UB (ND ℝ)) (UB (ND ℝ)) (UB (ND ℝ)) _ (@HMul.hMul (UB (ND ℝ)) (UB (ND ℝ)) (UB (ND ℝ)) _ (2*Scale.R.val r^2) (@HAdd.hAdd (UB (ND ℝ)) (UB (ND ℝ)) (UB (ND ℝ)) _ (@ite (UB (ND ℝ)) (9/10<=x9 /\ ¬False) (@instDecidableAnd (9/10<=x9) (¬False) (Classical.propDecidable (9/10<=x9)) (@instDecidableNot False (Classical.propDecidable False))) 1 0) (@ite (UB (ND ℝ)) (True /\ ¬-(9/10)<=x9) (@instDecidableAnd True (¬-(9/10)<=x9) (Classical.propDecidable True) (@instDecidableNot (-(9/10)<=x9) (Classical.propDecidable (-(9/10)<=x9)))) 1 0))) (2*(max (x9 + -Scale.R.val r - x10) 0^2+max (x10 + -Scale.R.val r - x9) 0^2))) from (by have q1:=CQ (@dbT G κ C V x y (stageOf x y)) (@Stage.Eval.y G κ C V x y (stageOf x y)) (A9 (@C6 G 1));have q2:=CQ (@Stage.Eval.y G κ C V x y (stageOf x y)) (@dbT G κ C V x y (stageOf x y)) (A9 (@C6 G 1));have q4:=Stage.Scalar.mul (@C6 G 2) (Stage.Scalar.pow (@C6 G r) 2);have q7:=Stage.Eval.cut (@dbT G κ C V x y (stageOf x y)) (9/10);have q8:=Stage.Mark.leak q7 (@Stage.Mark.bot G κ C V x y (stageOf x y));have q9:=Stage.Eval.cut (@dbT G κ C V x y (stageOf x y)) (-(9/10));have q10:=Stage.Mark.leak (@Stage.Mark.top G κ C V x y (stageOf x y)) q9;have q11:=KX (@W9 G κ C V x y _ _ _ _ _ (@CQ G κ C V x y _ x y _ _ (@dbT G κ C V x y (stageOf x y)) (@Stage.Eval.y G κ C V x y (stageOf x y)) _ _ (@A9 G r _ (@C6 G r))) (@CQ G κ C V x y _ y x _ _ (@Stage.Eval.y G κ C V x y (stageOf x y)) (@dbT G κ C V x y (stageOf x y)) _ _ (@A9 G r _ (@C6 G r)))) (@C6 G 2);have q12:=W9 (KX (W9 q8 q10) q4) q11;have q13:=Stage.usingHyp _ (Stage.le (W9 q1 q2) q12) (@Stage.Two.hyp G κ C V x y _ _ _ (@EW G κ C V x y _ y _ (@Stage.Eval.y G κ C V x y (stageOf x y)) _ _)) light;have q14 := @id (∀ (x23:UB (ND ℝ)), ∀ (x24:UB (ND ℝ)),(Scale.Mod G x23)->(Scale.Mod G x24)->(-strip<=x24/\x24 <= strip) -> @LE.le (UB (ND ℝ)) _ (@HAdd.hAdd (UB (ND ℝ)) (UB (ND ℝ)) (UB (ND ℝ)) _ (@HPow.hPow (UB (ND ℝ)) ℕ (UB (ND ℝ)) _ (@max (UB (ND ℝ)) _ (@HSub.hSub (UB (ND ℝ)) (UB (ND ℝ)) (UB (ND ℝ)) _ (@HAdd.hAdd (UB (ND ℝ)) (UB (ND ℝ)) (UB (ND ℝ)) _ x23 (@Neg.neg (UB (ND ℝ)) _ (@Scale.R.val G 1))) x24) 0) 2) (@HPow.hPow (UB (ND ℝ)) ℕ (UB (ND ℝ)) _ (@max (UB (ND ℝ)) _ (@HSub.hSub (UB (ND ℝ)) (UB (ND ℝ)) (UB (ND ℝ)) _ (@HAdd.hAdd (UB (ND ℝ)) (UB (ND ℝ)) (UB (ND ℝ)) _ x24 (@Neg.neg (UB (ND ℝ)) _ (@Scale.R.val G 1))) x23) 0) 2)) (@HAdd.hAdd (UB (ND ℝ)) (UB (ND ℝ)) (UB (ND ℝ)) _ (@HMul.hMul (UB (ND ℝ)) (UB (ND ℝ)) (UB (ND ℝ)) _ (@HMul.hMul (UB (ND ℝ)) (UB (ND ℝ)) (UB (ND ℝ)) _ (@Scale.R.val G 2) (Scale.R.val r^2)) (@HAdd.hAdd (UB (ND ℝ)) (UB (ND ℝ)) (UB (ND ℝ)) _ (@ite (UB (ND ℝ)) (9/10<=x23 /\ ¬False) (@instDecidableAnd (9/10<=x23) (¬False) _ (@instDecidableNot False (Classical.propDecidable False))) 1 0) (@ite (UB (ND ℝ)) (True /\ ¬-(9/10)<=x23) (@instDecidableAnd True (¬-(9/10)<=x23) (Classical.propDecidable True) _) 1 0))) (@HMul.hMul (UB (ND ℝ)) (UB (ND ℝ)) (UB (ND ℝ)) _ (@Scale.R.val G 2) (max (x23 + -Scale.R.val r - x24) 0^2+max (x24 + -Scale.R.val r - x23) 0^2))):) q0;exact C7 _ q13 q14))
 intro u v _ _ hv
 unfold strip at hv
 have f (x y:(ND ℝ)):
   max (x + -1 - y) 0 ^2<=2*r.val^2+2*max (x + -r.val - y) 0 ^2:=by
  rcases le_total (x + -1 - y) 0 with h|h
  · rw [max_eq_right h];nlinarith
  rw [max_eq_left h]
  linarith only [pow_le_pow_left₀ h
   (show x + -1 - y<=r.val+max (x + -r.val - y) 0 by grind) 2,
   KU (r.val - max (x + -r.val - y) 0)]
 rw [MV,MV,add_add_add_comm]
 apply CZ <;> simp <;> split
 · simpa using f u v
 · (simp only [max_def,min_def,abs_eq_max_neg] at *; split_ifs at * <;> nlinarith )
 · simpa using f v u
 · (simp only[max_def,min_def,abs_eq_max_neg] at *; split_ifs at * <;> nlinarith )
lemma impossible (two:Two V) (loud:eM X m):False:=by
 have l:LD X:=h.lx
 obtain ⟨q,i,_⟩:=beam p Trio.g Trio.b Trio.c (by decide)
 have v:h.y7 {fst p} q (9/10) <= ⊥ :=
  (h.tone i (9/10)).1.trans
    ((show h.note Trio.g (9/10-strip)<=h.note Trio.g Trio.high
     from Jh (by norm_num [Trio.high,strip])).trans (h.hush two))
 obtain ⟨a,b⟩:=mark_bot.mp v
 let r:=G.res (Q 2)/2
 have d:ex (X {fst p}) (X ∅) 1 ≤
    2*r^2*(ravg (λx=>((X {fst p} (q x)).cut (9/10)).leak ⊥)
     + ravg (λx=>(⊤ : V.Sub).leak ((X {fst p} (q x)).cut (-(9/10))))) +
    2*ex (X {fst p}) (X ∅) r:=by
  unfold ex
  conv_lhs=>rw [← ravg_equiv q _ (D5 (h.boardLeg {fst p}) (h.boardLeg ∅) 1)]
  conv_rhs=>rhs;rhs;rw [← ravg_equiv q _ (D5 (h.boardLeg {fst p}) (h.boardLeg ∅) r)]
  refine Sums.pointwise _ _ false (Sums.self _ _ (D5 (h.yA {fst p} q) (h.yA ∅ q) 1)) (Sums.add _ (Sums.mul_left _ _ (Sums.add _ (Sums.self _ _ (kB (A2 (h.yA {fst p} q) (9/10)) (PW ⊥))) (Sums.self _ _ (kB (PW ⊤) (A2 (h.yA {fst p} q) (-(9/10))))))) (Sums.mul_left _ _ (Sums.self _ _ (D5 (h.yA {fst p} q) (h.yA ∅ q) r)))) True.intro ?_;intro;exact qTS _ _ (h.light _) r
 have t:Small (QS 0) m (ex (X {fst p}) (X ∅) r) :=
  h.surf.tail {fst p} 0 (by decide) (by
    rw [show HFinset.card ({fst p}:HFinset A)=1 from by (refine (ask (ad (ad MB A) p) _).use ?_;rintro ⟨⟨_,A⟩,p⟩);simp]
    rw [QW];exact Scale.mod_one _)
 have n:0<=ex (X {fst p}) (X ∅) 1:=YF _ (h.boardLeg {fst p}) (h.boardLeg ∅)
 unfold r at *
 have q:G1.Mod (Q 2):=X3 (QS_cmp 2).2
  (QS_strictMono.monotone (show 2<=5 by decide))
 have k:=NC ((QS_strictMono.monotone (by decide:5<=510000000)).trans h.surf.coarse) q
 have l:G1.Mod (G.res (Q 2)/2).val:=by
  rw [E3,Scale.R.val_ofNat]
  exact Grow.divOne k one_le_two
 have c:G1.Mod (((2:G.R)*(G.res (Q 2)/2)^2).val):=by
  rw [T2,Scale.R.val_pow,Scale.R.val_ofNat]
  exact dc6 (Z5 _) (l.pow 2)
 have z:=((a.plus b).mulLeft c).weaken
  (QS_strictMono.monotone (by decide:0<=5))
 apply loud (fst p)
 exact(z.plus (t.mulLeft (c:=2) (Z5 _))).reduce n d
end Silent
lemma zqK (h:Surf wave f X m) (k:Smooth wave X m)
   (b:HD X) (d:eM X m) (two:Two V) (p:Pier A) (gate:braid p∈f):
   ∃ (i:A) (s:HFinset A),i∉s/\s ⊆ pair p /\ ¬ Quiet m (X {i}) (X s):=by
 by_contra! u
 apply Silent.impossible (p:=p) (f:=f) _ two d
 exact ⟨h,k,b,gate,u _ _ (by (refine (ask (ad (ad MB A) p) _).use ?_;rintro ⟨⟨_,A⟩,p⟩);simp [p.ab]) (by (refine (ask (ad (ad MB A) p) _).use ?_;rintro ⟨⟨_,A⟩,p⟩);simp),
   u _ _ (by (refine (ask (ad (ad MB A) p) _).use ?_;rintro ⟨⟨_,A⟩,p⟩);simp [p.ab.symm]) (by (refine (ask (ad (ad MB A) p) _).use ?_;rintro ⟨⟨_,A⟩,p⟩);simp),
   u _ _ (ne3 p) (λ _=>id)⟩
end RankCircuits.XTR.Reef
section
open RankCircuits.Growth
namespace RankCircuits.XTR.Reef
open NSA Growth Tally
variable{G:TD}{κ:HX.Sig G}{C:HX G κ}{V:C.Obj}
open HX HX.Obj ScaleSeq EllipticRank.SAM Current Kayak
variable{A:SB.{0}}[locTier.Small A]{X:Board A V}{f:Menu A}{m:G.R}{T:TD}
set_option maxHeartbeats 550000 in
lemma qZP (h:Surf T f X m) (i:A) (t:V.Sector):
  ledgerD.Mod (wt t).val/\ledgerD.Mod (tick X i t).val ∧
   ∀ a b c d,ledgerD.Mod (E8 X a b c d t).val:=by
 have l:LD X:=h.legal
 have wtmod:ledgerD.Mod t.obj.dim.val:=by
  (exact dcL h.mass (dim_nonneg t.obj) (zvt t))
 obtain ⟨u,mu,_,wu⟩:=h.bounded
 let p a b:=d2 (λx=>t.see (X a x)) (λx=>t.see (X b x))
 have lp (a):LD (λx=>t.see (X a x)):=T4 λQ _ hx =>
  ((Sector.legal_see.map (C4 V Q)).app (C4 t Q)).app
   ((l.map (C4 a Q)).app hx)
 have le a b:=legE (lp a) (lp b)
 have m₁ a b:ledgerD.Mod (p a b).val:=by
  have n:0<=p a b:=d2_nn (lp a) (lp b)
  have d:p a b<=(2*G.res' u (mu.mono h.coarse))^2*t.obj.dim:=by
   unfold p d2;refine Sums.pointwise _ _ false (Sums.self _ _ (le a b)) (Display.probability _ _ _ rfl) True.intro ?_;intro x
   have w v:(t.see (X v x)).Within (-u) u:=(wu _ _).map _
   unfold e
   (suffices q0:∀ (x y:UB (ND ℝ)),Scale.Mod G x->Scale.Mod G y -> -u<=x/\x<=u -> -u<=y/\y<=u->(x - y)^2<=(2*u)^2*1 from (by rename_i qi1 _;have q2:=X3 mu (@Surf.coarse _ _ _ _ _ qi1 _ _ _ _ h);have q3:=Stage.Scalar.mul (@C6 G 2) (dc5 _ q2);have q4 := @Stage.dim G κ C (Sector.obj t) (Sector.see t (X a x)) (Sector.see t (X b x)) (stageOf (Sector.see t (X a x)) (Sector.see t (X b x)));have q5:=Stage.le (@dem G κ C _ _ _ _ _ _ _ _ (@dbT G κ C _ _ _ _) (@Stage.Eval.y G κ C _ _ _ _)) (KX q4 (Stage.Scalar.pow q3 2));have q6:=Stage.usingHyp _ q5 (@Stage.Two.hyp G κ C _ _ _ _ _ _ (@EW G κ C _ _ _ _ _ _ (@Stage.Eval.y G κ C _ _ _ _) _ u)) (w b);have q7:=Stage.usingHyp _ q6 (@Stage.Two.hyp G κ C _ _ _ _ _ _ (@EW G κ C _ _ _ _ _ _ (@dbT G κ C _ _ _ _) _ u)) (w a);have q8 := @id (∀ (x34:UB (ND ℝ)), ∀ (y:UB (ND ℝ)),(Scale.Mod G x34)->(Scale.Mod G y)->(-u<=x34/\x34<=u)->(-u<=y/\y<=u) -> @LE.le (UB (ND ℝ)) _ ((x34 - y)^2) (@HMul.hMul (UB (ND ℝ)) (UB (ND ℝ)) (UB (ND ℝ)) _ (@HPow.hPow (UB (ND ℝ)) ℕ (UB (ND ℝ)) _ (@HMul.hMul (UB (ND ℝ)) (UB (ND ℝ)) (UB (ND ℝ)) _ (@Scale.R.val G 2) u) 2) 1):) q0;exact C7 _ q7 q8))
   intro x y _ _ hx hy
   rw [XU]
   apply sq_le_sq'
   · linarith only [hx.1,hy.2]
   · linarith only [hx.2,hy.1]
  have bb:ledgerD.Mod (((2*G.res u)^2*t.obj.dim).val):=by
   rw [T2,Scale.R.val_pow,T2,Scale.R.val_ofNat]
   exact (((Z5 _).mulOne (NC h.coarse mu)).powOne 2).mulOne wtmod
  exact dcL bb (show 0<=(p a b).val from n) (Scale.R.val_le.mpr d)
 refine ⟨wtmod,m₁ _ _,λa b c d => ?_⟩
 have e:E8 X a b c d t=p a b+p b c+p c d+p d a-p a c-p b d:=by
  unfold E8 p d2;refine Sums.pointwise _ _ false (Sums.self _ _ (zq4 l a b c d t)) (Sums.sub _ (Sums.sub _ (Sums.add _ (Sums.add _ (Sums.add _ (Sums.self _ _ (le a b)) (Sums.self _ _ (le b c))) (Sums.self _ _ (le c d))) (Sums.self _ _ (le d a))) (Sums.self _ _ (le a c))) (Sums.self _ _ (le b d))) True.intro ?_;intro;rfl
 rw [e]
 simp only [dbX,da7]
 exact(((((m₁ a b).add (m₁ b c)).add (m₁ c d)).add (m₁ d a)).sub (m₁ a c)).sub (m₁ b d)
variable{s:HFinset A}{i:A}{J:SB.{0}}[ZF J][Nonempty J]{t:J->V.Sector}
private lemma qgt (i:A) (lt:LD t) (l:LD X):LD (λj=>tick X i (t j)) :=
 curAvgLeg (G:=G) (A:=Sea A) (B:=J) (zHA lt l i)
private lemma zq2 {Q:Probe} {a b c d:Q->HFinset A} {y:Q->V.Sector}
  (l:LD X) (la:AD a) (lb:AD b) (lc:AD c) (ld:AD d) (ly:AD y):
  AD (λi=>E8 X (a i) (b i) (c i) (d i) (y i)):=by
 refine (((((legal_ravg Q).app (C4 (Sea A) Q)).app
  (E5 λ _=>(inferInstance:ZF (Sea A)))).app (E5 _)).app (E5 _)).app ?_
 refine A4 λP v _ hx => ?_
 have s:=(Sector.legal_see.map (C4 V P)).app (ly.reindex v)
 have z:=(Sector.legal_obj.map (C4 V P)).app (ly.reindex v)
 exact ((((Flag.legal_quadGap.map z).app
  (s.app ((l.map (la.reindex v)).app hx))).app
  (s.app ((l.map (lb.reindex v)).app hx))).app
  (s.app ((l.map (lc.reindex v)).app hx))).app
  (s.app ((l.map (ld.reindex v)).app hx))
set_option maxHeartbeats 1100000 in
lemma Roll.cool (h:Surf T f X m) (r:Roll X m s i t):
   ∃ (K:SB.{0}) (_:ledgerD.Small K) (hK:G.Small K) (nz:Nonempty K)
     (v:K->V.Sector),letI := @E2 G K hK;letI:=nz;Roll X m s i v:=by
 have l:LD X:=h.legal
 have lt:LD t:=r.legal
 classical
 let H:=HFinset A
 let F (p:(ProdObj (((ProdObj H H))) ((ProdObj (((ProdObj H H))) (((ProdObj H H))))))) (j:J) :=
   if ifst (ifst p) = ∅ then wt (t j)
   else if isnd (ifst p) = ∅ then tick X i (t j)
   else E8 X (ifst (ifst (isnd p))) (isnd (ifst (isnd p)))
     (ifst (isnd (isnd p))) (isnd (isnd (isnd p))) (t j)
 have mf p j:ledgerD.Mod (F p j).val:=by
   obtain ⟨a,b,c⟩:=qZP h i (t j);unfold F
   split;exact a
   split;exact b
   exact c ..
 let δ:=m/G.res ledgerD.v
 have vm:ledgerD.Mod ledgerD.v:=dbG _
 have nvg:¬ ledgerD.Tiny ledgerD.v :=
   λe=>e (H9 (one_le_two.trans ledgerD.two_le))
 have vpos:=Qf h.coarse vm nvg ledgerD.v_pos
 have tiny {S:TD} (l:S<ledgerD):S.Tiny ((G.res ledgerD.v).val)⁻¹:=by
   apply Much.invTiny
   intro u
   apply (Scale.lt_def.mp l)
   exact ((A1 (vm.mono h.coarse)).shrink (l.le.trans h.coarse)).bounded u
 have diff {S:TD} (l:S<ledgerD) {a b:G.R} (u: |a-b| <= δ):
     AlmostEq S.v (a/m).val (b/m).val:=by
   rw [AlmostEq,← da7,← sub_div]
   apply Much.of_abs_bound (tiny l)
   rw [← Scale.R.val_abs, <- ddG]
   apply Scale.R.val_le.mpr
   rw [abs_div,abs_of_pos h.pos,UK h.pos,WU]
   exact u.trans_eq (JJ _ _)
 have small_of {S:TD} (l:S<ledgerD) {a b:G.R} (u: |a-b| <= δ):
     Small S m a↔Small S m b:=by
   have c:=diff l u
   constructor
   · intro k
     have e:=c.symm.trans (.ofTiny k);rw [AlmostEq,sub_zero] at e;exact e
   · intro k
     have e:=c.trans (.ofTiny k);rw [AlmostEq,sub_zero] at e;exact e
 have lo:G1<ledgerD:=daV (by decide:5<510000000)
 have lf:LD F:=by
   refine T4 λ _ _ hp=>A4 λQ u _ hj => ?_
   have top:=legal_ifst.map (hp.reindex u)
   have lo:=legal_isnd.map (hp.reindex u)
   have p1:=legal_ifst.map lo
   have p2:=legal_isnd.map lo
   have w:=(legal_internal_eq Q).app (C4 H Q)
   refine plot_ite ((w.app (legal_ifst.map top)).app (C4 ∅ Q))
     (HX.Obj.legal_dim.map ((oQ lt).map hj))
     (plot_ite ((w.app (legal_isnd.map top)).app (C4 ∅ Q))
      ((qgt i lt l).map hj)
      (zq2 l (legal_ifst.map p1) (legal_isnd.map p1)
       (legal_ifst.map p2) (legal_isnd.map p2) (lt.map hj)))
 obtain ⟨K,sm,g,_,n,x,w⟩:=Scale.empirical h.coarse ((Air.log _).mono root_le_ledger)
   (HDist.unif J) F lf mf δ
   (ddK h.pos vpos) (by
     unfold δ
     rw [E3,inv_div,JJ]
     exact (NC h.coarse vm).mul (dbj h.big))
 haveI:=E2 G K
 change ∀ p, |ravg (λk=>F p (x k)) - ravg (λj=>F p j)| <= δ at w
 have ne:({i}:HFinset A) ≠ ∅ := by (refine (ask (ad (ad MB A) i) _).use ?_;rintro ⟨⟨_,A⟩,i⟩);simp
 have u:=w (ipair (ipair ∅ ∅) (ipair (ipair ∅ ∅) (ipair ∅ ∅)))
 have v:=w (ipair (ipair {i} ∅) (ipair (ipair ∅ ∅) (ipair ∅ ∅)))
 simp [δ,F,H,ne] at u v
 refine ⟨K,sm,g,n,λk=>t (x k),T4 λQ _ hk=>lt.map ((AO.map (C4 x Q)).app hk),λk=>r.tight _,?_,?_,?_,?_⟩
 · exact (diff lo u).bounded r.weight
 · exact λe=>r.heavy ((small_of lo u).mp e)
 · exact λe=>r.signal ((small_of lo v).mp e)
 intro a b c d away
 have p:=w (ipair (ipair {i} {i}) (ipair (ipair a b) (ipair c d)))
 simp [δ,F,H,ne] at p
 exact (small_of (daV (by decide:509999930<510000000)) p).mpr
   (r.flat a b c d away)
end RankCircuits.XTR.Reef
end
end OAI.NumberTheory
end
noncomputable section
open OAI.NumberTheory.RankCircuits renaming HX.Hom-> WD,NSA.Scale-> TD
namespace OAI.NumberTheory.RankCircuits.Square
open NSA Growth HX HX.Obj
namespace Boat
open Params
variable [PrismAPI] (z:Boat) [Fair z] {p:HPrime}
 {I:Type} (c:Palette z.H I) (s:Set I) (r:z.Pen p)
def VY:Prop :=
 ∀ {o} {U:z.H.Zone z.w} {x:z.Bit o},
  U<=z.master p->((U).contains x) -> ∃ y,(c.pick s U).contains y ∧
   ((c.pick sᶜ U).contains (x - y))/\Tint z.sea (r.paint (z.dyeHot p x)) (z.dyeHot p y)
variable{z c s r}
lemma VY.paints {X:z.Stage} {K L:z.soil p} {f:(WD X.obj X.obj)}
  (h:z.VY c s r) (g:Paints X X f K r) (t:Fits X K L):
  c.proj s X.obj=f:=by
 apply HX.Hom.ext;intro u
 obtain ⟨x,hx,rfl⟩:=X.rep u
 obtain ⟨y,hy,hxy,e⟩:=h t.master hx
 have ky:=c.pick_le s X.num hy
 erw [(g.iff t _ ky).mpr (e.mono t.low),c.proj_eq]
 unfold Stage.view
 erw [sub_view,Sub.view_mem,Sub.view_mem,Palette.part_zone,Palette.part_zone]
 exact⟨(le_sup_left:c.pick s X.num<=_) hy,(le_sup_left:c.pick sᶜ X.num<=_) hxy⟩
end Boat
private lemma sends_proj {G:TD} {k:Sig G} {H:HX G k} {I}
  (P:Palette H I) {X Y} {r:Trace X Y} (h:Partial r) (s:Set I):
  Sends r r (P.proj s X) (P.proj s Y):=by
 refine ⟨h,h,?_⟩
 intro o x y m
 have e:P.proj s ((HX.Obj.prod X Y)) (x.pair y)=(P.proj s X x).pair (P.proj s Y y):=by
  apply HX.Obj.El.ext
  · simpa using (P.natural_apply s (Hom.fst ..) (x.pair y)).symm
  · simpa using (P.natural_apply s (Hom.snd ..) (x.pair y)).symm
 exact P.part_le s r ((P.image_proj s r).le (Hom.mem_image.mpr ⟨_,m,e⟩))
namespace Span
lemma seated {z:Plates true} [Rooted z] (b:Span z) (h:z.Seated):b.paper.Seated:=by
 intro p hp I _ _ e he
 obtain ⟨P,t⟩:=h p hp I e he
 refine ⟨P,t.red,?_⟩
 intro s m hs hm i
 have f:=b.U4 hs hp hm hm (z.qBP _ _ _ (seatPoint (e (std i))))
 exact(sends_proj P f.source {i}).eq f (t.masks hs (b.valid hm) i)
end RankCircuits.Square.Span
end OAI.NumberTheory
end
noncomputable section
namespace OAI.NumberTheory
section
open RankCircuits.NSA Pin21
namespace RFS
namespace Activation.Scene
open RankCircuits EC Conjectures.Bsd.SeedC03.HeckeWeil.AR
variable[TapeTheory][FlagTheory.{1}]{E:Geo}{u:Param}{d:ActData E u}(c:Scene d)
lemma Jv (x:c.S.State) (g t σ):
  c.P.branch σ (cut (c.P.route g (c.showFlag x)) t) =
  c.P.branch σ (c.S.realize c.slot (cut (c.S.meter.act (g σ) x) t)):=by
 rw [← c.cut_show,c.show_act,c.P.cut_route,c.P.cut_route,
  c.P.branch_act _ (d.script.rat_gates _),c.P.branch_act _ (d.script.rat_gates _)]
 rfl
lemma zCJ (x:c.S.State) (g t):
  c.P.Split (cut (c.P.route g (c.showFlag x)) t):=by
 rw [c.P.cut_route,c.cut_show]
 exact(c.S.tie.split _ (c.S.good _)).map (d.script.rat_gates _)
lemma Sv (x:c.S.State) (g t):
  c.P.Cal (cut (c.P.route g (c.showFlag x)) t):=by
 refine c.full.cal_split (c.zCJ x g t) λσ => ?_
 rw [c.Jv]
 exact c.S.tie.cal_branch _ _ (c.S.good _)
variable(w:FinEmb d.K d.arena.p)
abbrev L:=c.P.base (c.day w).v
abbrev R(x:ℝ):=c.P.shift (c.day w).v x (c.L w)
def cuts (v:VPlace d.K d.arena.p) (i:Fin c.dose.g.n):c.S.tape.Cut :=
 (cut (c.dose.Q v) (c.dose.g i.succ):c.S.states).val
def walk (j:Fin (c.dose.g.n+1)) :=
 c.S.bases (c.dose.g.rush c.cuts j) c.slot (c.day w).v
lemma walk_zero:c.walk w 0=c.L w:=by rw[walk,Levels.rush_zero];rfl
lemma zMG:c.walk w (Fin.last _)=(c.day w).lat:=by
 have e:c.dose.hist=c.dose.g.rounds c.cuts:=c.S.charges_eq ..
 unfold walk
 rw [← Levels.rounds, <- e]
 rfl
namespace Duo
variable{c}(m:c.Duo)
abbrev A(t):=c.P.red (c.day w).v (cut (m.fst w) t)
abbrev B(t:ℝ):=c.P.red (c.day w).v (cut (m.snd w) (-t))
lemma Ea(t):c.P.Cal (cut (m.fst w) t):=c.Sv ..
lemma qk1(t:ℝ):c.P.Cal (cut (m.snd w) (-t)):=c.Sv ..
open Chi (mult pull)
lemma path:
  Chi.Track (c.P.flow (c.day w).v) c.dose.g (c.walk w)
   (λi=>m.A w (pull u c.q (c.dose.g i.succ))):=by
 refine c.S.track c.slot d.arena.unram w c.dose.g c.cuts
  (λ _ _=>c.S.tie.split _ (c.S.good _)) _
  (λ _=>c.zCJ _ _ _) (λ _=>(m.Ea w _).stable) λi σ => ?_
 rw [fst,src,c.Jv,cuts,c.cut_dose,m.send]
 rfl
include m in
lemma shrink:(c.day w).lat<=c.L w:=by
 rw [← c.zMG, <- c.walk_zero]
 exact(m.path w).shrink _
structure Sampler (t x:ℝ):Prop where
 weighted:Chi.Weighted (c.day w).lat (m.A w t) (c.R w x)
 lo:c.cash - t*mult u c.q<=x
 hi:x<=c.cash - t*mult u c.q+scale c.q
 nonneg:0<=x
 bound:x<=3*c.cash
set_option maxRecDepth 4096 in
lemma sample {t} (ht:t∈Set.Icc (-u.P) u.P):
  ∃ x,m.Sampler w t x:=by
 let z:=t*mult u c.q - c.cash
 have hz:c.dose.g.lo<=z/\z<=c.dose.g.hi:=by
  have h:c.dose.g.lo = -(2*c.cash):=by rw [c.cash_eq];exact Chi.lo ..
  rw [h,c.dose.hi]
  (have hm1:=Chi.mult_pos u c.q;have hl:=GX ht.1 hm1.le;have hr:=GX ht.2 hm1.le;have e:c.cash=Chi.mult u c.q*u.P:=(by rw [c.cash_eq];rfl);unfold z;constructor <;> linarith only [hl,hr,e])
 obtain ⟨x,hx,kx,wt⟩:=(m.path w).weighted (c.P.stable_red _ (m.Ea w t).stable) hz.1 hz.2
  (λi h=>c.P.red_mono _ (antitone_cut _ (by
   rw [pull,UK (Chi.mult_pos ..), <- c.cash_eq, <- le_sub_iff_add_le]
   exact h))) (λi h=>c.P.red_mono _ (antitone_cut _ (by
    rw [pull,le_div_iff₀ (Chi.mult_pos ..), <- c.cash_eq, <- sub_le_iff_le_add]
    exact h.le)))
 rw [c.zMG,c.walk_zero] at wt
 rw [c.dose.hi] at hx kx
 have hm:c.dose.g.mesh <= scale c.q/u.P^2:=Chi.mesh ..
 refine⟨x,wt, ?_, ?_, ?_, ?_⟩ <;> (have hm1:=Chi.mult_pos u c.q;have hl:=GX ht.1 hm1.le;have hr:=GX ht.2 hm1.le;have e:c.cash=Chi.mult u c.q*u.P:=(by rw[c.cash_eq];rfl);have sq:=scale_pos c.q;have cp:scale c.q<=c.cash:=(by unfold cash;exact(le_mul_of_one_le_right sq.le (one_le_pow₀ u.P0)).trans (le_mul_of_one_le_right (TZ sq.le (KU _)) u.L0));have h2:=div_le_self sq.le (one_le_pow₀ u.P0 (n:=2));unfold z at hx kx;linarith only[hl,hr,e,hx,kx,hm,cp,h2])
end Activation.Scene.Duo
namespace Plate
open RankCircuits Conjectures.Bsd.SeedC03.HeckeWeil.AR
open RankCircuits.Square (Stamp)
variable{D:Script}{W:WC D.wt}[W.Sound]{s:Stamp}(P:Plate D W s)
lemma zcc {A B} (h:IsCompl A B) (ha:P.Cal A) (hb:P.Cal B) (u) {x:ℝ} (hx:0<=x):
  let L:=P.base u
  let R:=P.shift u x L
  len ((P.red u A).cut L R)+len ((P.red u B).cut L R)=len (⊤ : (L.window R).Cut):=by
 have e:=len_val A B
 rw [h.inf_eq_bot,h.sup_eq_top,len_bot,zero_add] at e
 have k {C} (hc:P.Cal C):=P.idx_shift u hc.stable x (P.base u)
 have r:∀ C (hc:P.Cal C),len ((P.red u C).cut (P.base u) (P.shift u x (P.base u))) =
   s.rate*len C*x:=by
  intro C hc
  simpa only [hc.eq,Tower.Sub.idx_of_le _ (P.shift_pos u hx),W.unit,div_one] using k hc
 dsimp only
 rw [r A ha,r B hb, <- AV, <- MV, <- e, <- r ⊤ P.calibrated,P.red_top]
 simp
end Plate
namespace Activation.Scene
open RankCircuits EC Conjectures.Bsd.SeedC03.HeckeWeil.AR
variable[TapeTheory][FlagTheory.{1}]{E:Geo}{u:Param}{d:ActData E u}(c:Scene d)
def qvp:ℝ:=max 0 (- (actSlot c.q).lo d.arena.p (- (3*c.cash)))
lemma Kc:0<=c.qvp:=KJ ..
section
variable(w:FinEmb d.K d.arena.p)
end
end Scene
end Activation
end RFS
end
end NumberTheory
end OAI
end
noncomputable section
open OAI.NumberTheory.RankCircuits renaming NSA.fixed-> ND,NSA.Scale-> TD
namespace OAI.NumberTheory
namespace EllipticRank.Geo
open RankCircuits.NSA.Pin21 RankCircuits NSA Growth HX HX.Obj Housing NSA.Lift
open scoped Classical
variable{G:TD}{kx:Sig G}{C:HX G kx}
open ScaleSeq
set_option maxHeartbeats 220000 in
set_option maxRecDepth 4096 in
abbrev Live.track {p:(ND Stage)} (l:Live p) (h:EjS 2<=G):Track p G where
 dial:=clock h
 rate:=by
  have e:Nbar p=(((by refine (im (ad start p) _).pick ?_;exact λρ=>ρ.2.n):(ND ℕ)):(ND ℝ)):=by (refine (ask (ad start p) _).use ?_;rintro ⟨_,p⟩);rfl
  have ep:(by refine (im (ad start p) _).pick ?_;exact λρ=>ρ.2.n)=N0:=l.size
  rw [e,ep,N0,hnatCast_pow,q_clock]
 turn:=l.turn
 tolerance:=by
  have e:(clock h).N=(by refine (im (ad start p) _).pick ?_;exact λρ=>2*ρ.2.half):=l.turn.symm
  have m:0<((clock h).M:Hy ℝ) :=
    lt_of_le_of_ne (U5 _) (Ne.symm (clock h).M_trigger.2.nonzero)
  have d:((clock h).M:Hy ℝ)<=(clock h).N :=
    ((clock h).N_trigger.2.lt_of_mod (J6 _) (U5 _)).le
  apply le_trans _ (inv_anti₀ m d)
  rw [e]
  (refine (ask (ad start p) _).use ?_;rintro ⟨_,p⟩)
  have a:p.e.s<=1/p.L^2:=p.s_rule_any 2 (by norm_num)
  have b:p.e.s<=1:=a.trans (div_le_self XZ (one_le_pow₀ p.L1))
  change p.e.s^2<=((↑(2*p.half):ℝ))⁻¹
  rw [sq]
  apply (mul_le_of_le_one_right p.s_rule.1.le b).trans
  apply a.trans
  rw [one_div]
  push_cast
  apply inv_anti₀ (PU zero_lt_two (zero_lt_one.trans_le p.half_pos))
  rw [sq]
  exact mul_le_mul ((by norm_num:(2:ℝ)<=2^40).trans p.Lbig) p.half_le
    (zero_le_one.trans p.half_pos) p.L_pos.le
set_option maxHeartbeats 220000 in
set_option maxRecDepth 4096 in
def Hs:Prop :=
 ∀ {G:TD} {kx:Sig G} {C:HX G kx} (c:SAM.Clock G) (V:C.Obj),
  SAM.Sampling c V
set_option maxHeartbeats 220000 in
set_option maxRecDepth 4096 in
private lemma finish (sam:Hs) (p:(ND Stage)) (l:Live p):
  Can (by refine (im (ad start p) _).pick ?_;exact λρ=>ρ.2.L) (model p):=by
 refine ⟨host p,by (refine (ask (ad start p) _).use ?_;rintro ⟨_,p⟩);exact p.fits, ?_⟩
 intro G kx C h V d odd u active
 let a:Console p V:={
  hostAction:=u
  live:=λg ready=>active _ (by (revert ready;refine (ask (ad (ad start p) g) _).use ?_;rintro ⟨⟨_,p⟩,g⟩ ready);exact ready)
  length:=d
  odd:=odd }
 let:=l.track h
 have:(meter p G).Fast:=inferInstanceAs ((clock h).Fast)
 exact a.block (sam _ _)
set_option maxHeartbeats 220000 in
set_option maxRecDepth 4096 in
lemma zoV (sam:Hs):Goal:=by
 intro L h
 obtain ⟨p,l,eL,ee⟩:=realize h
 rw [← ee,← eL]
 exact finish sam p l
end Geo
end OAI.NumberTheory.EllipticRank
end
noncomputable section
open OAI.NumberTheory.RankCircuits renaming NSA.Obj.El-> UB,NSA.Obj-> SB,NSA.Pin21.start-> MB,NSA.fixed-> ND,NSA.Legal-> LD,NSA.Scale-> TD
namespace OAI.NumberTheory
section
open RankCircuits.NSA Pin21
section
open RankCircuits.Growth
section
open RankCircuits.Tropic RankCircuits.Tropic.Steps
namespace RankCircuits.XTR.Reef
open NSA Growth Tally
variable{G:TD}{κ:HX.Sig G}{C:HX G κ}{V:C.Obj}
open HX HX.Obj ScaleSeq EllipticRank.SAM Current Kayak
variable{A:SB.{0}}[locTier.Small A]{X:Board A V}{f:Menu A}{m:G.R}{T:TD}
lemma Small.minus {x y m:G.R} (h:Small T m x) (k:Small T m y):Small T m (x-y):=by
 unfold Small;rw[sub_div,da7];exact Scale.Tiny.sub h k
lemma Small.twice {x m:G.R} (h:Small T m x):Small T m (2*x):=by
 rw[two_mul];exact h.plus h
lemma Small.zero (T:TD) (m:G.R):Small T m 0:=by
 unfold Small;rw[zero_div,T1];exact T.tiny_zero
lemma Mild.reduce {x y m:G.R} (h:Mild T m y) (n:0<=x) (l:x<=y):Mild T m x:=by
 refine (ddf ?_).trans h
 rw[E3,E3,abs_div,abs_div,
  dd4 (show 0<=x.val from n),dd4 (show 0<=y.val from n.trans l)]
 exact LY (show x.val<=y.val from l) (deM _)
lemma Mild.qZV {x m:G.R} {b:ND ℝ} {L:TD}
  (h:Grow L.v ((x/m).val^2) b) (n:T.Mod b) (l:L<=T):Mild T m x:=by
 have e:T.Mod ((x/m).val^2):=(h.expand l).trans n
 exact (ddf (abs_abs _).ge).trans (Grow.sqrtBound e (deM _)
  (by rw[sq_abs,max_eq_left (KU _)]))
lemma Mild.mulLeft {x m c:G.R} (k:Mild T m x) (w:T.Mod c.val):Mild T m (c*x):=by
 unfold Mild;rw[mul_div_assoc,T2];exact w.mul k
lemma grainPos:0<grain:=one_div_pos.mpr (ddu _)
lemma qFN (L:TD):L.Mod grain:=
 M4 grainPos.le (by linarith only[zJ])
lemma twins (X Y:Sea A->V.Flag) (r)
   (lx:LD X:=by exact J1 _) (ly:LD Y:=by exact J1 _):
   ex X Y r+ex X Y (-r)=2*(d2 X Y+V.dim*r^2):=by
 unfold ex d2;refine Sums.pointwise _ _ false (Sums.add _ (Sums.self _ _ (D5 lx ly r)) (Sums.self _ _ (D5 lx ly (-r)))) (Sums.mul_left _ _ (Sums.add _ (Sums.self _ _ (legE lx ly)) (Display.probability _ _ _ rfl))) True.intro ?_;intro i
 unfold Flag.excess e;(suffices q0:∀ (x y:UB (ND ℝ)),Scale.Mod G x->Scale.Mod G y->max (x + -Scale.R.val r - y) 0^2+max (y + -Scale.R.val r - x) 0^2+(max (x + - -Scale.R.val r - y) 0^2+max (y + - -Scale.R.val r - x) 0^2)=2*((x - y)^2+1*Scale.R.val r^2) from (by have q1:= @dbT G κ C V (X i) (Y i) (stageOf (X i) (Y i));have q2:= @Stage.Eval.y G κ C V (X i) (Y i) (stageOf (X i) (Y i));have q3:=CQ q1 q2 (A9 (@C6 G r));have q4:=CQ q2 q1 (A9 (@C6 G r));have q5:=W9 (W9 q3 q4) (@W9 G κ C V _ _ _ _ _ _ _ (@CQ G κ C V _ _ _ _ _ _ _ q1 q2 _ _ (@A9 G _ _ (A9 (@C6 G r)))) (@CQ G κ C V _ _ _ _ _ _ _ q2 q1 _ _ (@A9 G _ _ (A9 (@C6 G r)))));have q7:= @Stage.dim G κ C V (X i) (Y i) (stageOf (X i) (Y i));have q8:=Stage.Val.mul_r q7 (Stage.Scalar.pow (@C6 G r) 2);have q9:=KX (W9 (dem q1 q2) q8) (@C6 G 2);have q10:= @id (∀ (x:UB (ND ℝ)), ∀ (y:UB (ND ℝ)),(Scale.Mod G x)->(Scale.Mod G y) -> @Eq (UB (ND ℝ)) (max (x + -Scale.R.val r - y) 0^2+max (y + -Scale.R.val r - x) 0^2+(max (x + - -Scale.R.val r - y) 0^2+max (y + - -Scale.R.val r - x) 0^2)) (@HMul.hMul (UB (ND ℝ)) (UB (ND ℝ)) (UB (ND ℝ)) _ (@Scale.R.val G 2) ((x - y)^2+1*Scale.R.val r^2)):) q0;exact C7 _ (Stage.eq q5 q9) q10));intros;(simp only[max_def];split_ifs <;> first | ring1 | nlinarith)
lemma near_self (X:V.Flag):X.excess X 2=0:=by
 have a:=excess_down (by norm_num:(0:G.R)<=2) X X
 rw[KT] at a;exact UJ (by simpa using a) (X.excess_nonneg ..)
lemma drop {O:C.Obj} (s:Stack O V)
   (h:Surf z7 f X m) (flat:Smooth z7 X m) (loud:eM X m):
   ∃ (W:C.Obj) (Y:Board A W) (t:G.R),Stack O W/\Surf wave f Y t ∧
    Smooth wave Y t/\eM Y t/\HD Y:=by
 obtain ⟨b,mb,nb,u⟩:=h.bounded
 have gp:=grainPos
 obtain ⟨n,nl,nr⟩:∃ n:(ND ℕ),2*b/grain<=n/\(n:(ND ℝ))<=2*b/grain+1:=by
   have y:0<=2*b/grain:=by (positivity)
   generalize 2*b/grain=a at y ⊢; (revert y;refine (ask (ad MB a) _).use ?_;rintro ⟨_,a⟩ y)
   exact ⟨_,Nat.le_ceil _,(Nat.ceil_lt_add_one y).le⟩
 have r:Ridge z7 509999960:=⟨by decide,
   daV.monotone (by decide:509999900<=509999960),
   X3 (QS_cmp 509999962).2 (daV.monotone (by decide:509999962<=509999990)),
   daV (by decide:509999990<510000000)⟩
 have mg:z7.Mod (Q 509999970):=
   X3 (QS_cmp _).2 (daV.monotone (by decide:509999970<=509999990))
 have bg:¬ z7.Tiny grain:=by
   intro e;unfold grain at e;rw[one_div] at e
   have z:=Much.mul_bounded e mg
   rw[inv_mul_cancel₀ (ddu _).ne'] at z
   exact z (Q6 _)
 have mn:ledgerD.Mod n:=by
   refine C1 ?_ (U5 _) nr
   rw[JJ]
   exact (((dc6 (Z5 _) mb).mul
    ((dbj bg).mono r.far.le)).add ledgerD.mod_one)
 obtain ⟨g,gn,ga,gh,w⟩:=arch h flat r n (-b) grain mn mb.neg (qFN _) gp bg
 let p:=X ∅ Classical.ofNonempty
 have ne (i:A):i∉(∅ : HFinset A):=by
   (refine (ask (ad (ad MB A) i) _).use ?_;rintro ⟨⟨_,A⟩,i⟩);simp
 have hp x:X ∅ x=p:=h.reads ∅ x _ (λ r i hi=>(ne i hi).elim)
 have d:g.trim p=p:=by
   apply Flag.Within.clamp
   refine (u _ _).mono ga.le ?_
   rw[Bins.b,ga,gn,gh]
   linarith only [(UK gp).mp nl]
 have loss:=w.loss ∅ (by intro;rw[hp,d];exact near_self _)
 let Y S x:=RB g p (X S x)
 have fl:=w.float p
 have lx:LD X:=h.legal
 have ly:LD Y:=T4 λ _ _ hs=>A4 λ _ u _ hx=>
   (qQe g p).map ((lx.map (hs.reindex u)).app hx)
 have dist S T:d2 (Y S) (Y T)=L6 g*(d2 (X S) (X T) - bill g X ∅ S T):=by
   unfold d2 Y bill;refine Sums.pointwise _ _ false (Sums.self _ _ (y5 ly S T)) (Sums.mul_left _ _ (Sums.sub _ (Sums.self _ _ (y5 lx S T)) (Sums.self _ _ (billLeg g lx ∅ S T)))) True.intro ?_;intro;rw[qYU,hp]
 refine ⟨_,Y,L6 g*m,w.stack p s,fl.surf h (daV.monotone (by decide:509999960<=509999990)),?_,?_,?_⟩
 · intro a b c d t
   unfold Kayak.gap;simp only [dist]
   rw[← MV, <- MV, <- MV, <- mul_sub, <- mul_sub]
   suffices Small wave m (gap (X a) (X b) (X c) (X d) -
     bill g X ∅ a b - bill g X ∅ b c - bill g X ∅ c d -
     bill g X ∅ d a+bill g X ∅ a c+bill g X ∅ b d) by
    unfold Small;rw[mul_div_mul_left _ _ (show L6 g≠0 from (daS.trans_le fl.one).ne')]
    unfold Kayak.gap Small at this;ring_nf at this ⊢; exact this
   have l:=(flat _ _ _ _ t).weaken (daV.monotone (by decide:509999960<=509999990))
   exact ((((((l.minus (loss a b)).minus (loss b c)).minus (loss c d)).minus
    (loss d a)).plus (loss a c)).plus (loss b d))
 · intro i
   have z:ex (Y {i}) (Y ∅) (-1)<= L6 g*ex (X {i}) (X ∅) (-1):=by
    unfold ex Y;refine Sums.pointwise _ _ false (Sums.self _ _ (D5 (ly.app (C4 {i})) (ly.app (C4 ∅)) (-1))) (Sums.mul_left _ _ (Sums.self _ _ (D5 (lx.app (C4 {i})) (lx.app (C4 ∅)) (-1)))) True.intro ?_;intro;exact fl.excess ..
   have e:L6 g*(ex (X {i}) (X ∅) 1 - 2*bill g X ∅ {i} ∅)<=ex (Y {i}) (Y ∅) 1:=by
    have v:=twins (Y {i}) (Y ∅) 1
    rw[qYV,dist] at v
    linarith only [z,v,HY (L6 g * ·) (twins (X {i}) (X ∅) 1)]
   have n:0<=ex (X {i}) (X ∅) 1:=YF _ (lx.app (C4 {i})) (lx.app (C4 ∅))
   intro z
   apply loud i
   have hp:0< L6 g:=daS.trans_le fl.one
   have ka:Small (QS 0) m (ex (Y {i}) (Y ∅) 1/L6 g):=by
    unfold Small;rw[show ex (Y {i}) (Y ∅) 1/L6 g/m=ex (Y {i}) (Y ∅) 1/(L6 g*m) by ring];exact z
   have kb:=(loss {i} ∅).weaken (daV.monotone (by decide:0<=509999960))
   apply (ka.plus kb.twice).reduce n
   exact (sub_le_iff_le_add).mp ((le_div_iff₀ hp).mpr (by rw[WU];exact e))
 ·intro x;unfold Y;rw[hp,← gh];exact qYX _ _ d
def rotor (X:Board A V) (s) (g:Bins G) (j:g.Row) (z:(ProdObj g.Shift (Sea A))):=
 g.part (ifst z) (X s (isnd z)) j
omit [locTier.Small A] in
lemma legal_rotor {s} {g:Bins G} {j:g.Row} (l:LD X):
  LD (rotor X s g j):=
 T4 λ Q _ hz=>(((g.legal_part.map (C4 V Q)).app
  (legal_ifst.map hz)).app ((l.map (C4 s Q)).app
   (legal_isnd.map hz))).app (C4 j Q)
lemma qdJ (l:LD X) (σ:Side) (i:A) (s):
  LD (λ x=>σ.hit (X {i} x) (X s x)):=
 by
  have hσ:LD (σ.hit (V:=V)):=by
   cases σ
   · exact qQC.app (C4 V)
   · exact qOd.app (C4 V)
  exact T4 λ Q _ hx=>
   (hσ.map ((l.map (C4 {i} Q)).app hx)).app
    ((l.map (C4 s Q)).app hx)
lemma qdF {I:SB.{0}} {F:I->Sea A->Sea A->G.R} (l:LD F):
  LD (λ q y=>F q y y):=T4 λ _ _ hq=>A4 λ _ u _ hy=>
 ((l.map (hq.reindex u)).app hy).app hy
section
variable(h:Surf wave f X m){g:Bins G}{j:g.Row}{σ:Side}{s:HFinset A}
omit [locTier.Small A] in
lemma Tm(q y):rotor X s g j (ipair q y)=g.part q (X s y) j:=by simp[rotor]
private lemma qeB (F:V.Sector->Sea A->G.R) (l:LD (λ z=>F (rotor X s g j z))):
  LD (λ q y=>F (g.part q (X s y) j)):=by
 have t:(λ q y=>F (g.part q (X s y) j)) =
   (λ q y=>F (rotor X s g j (ipair q y))):=by
  funext q y;rw[Tm]
 rw[t]
 exact T4 λ _ _ hq=>A4 λ _ u _ hy=>
  l.map ((legal_ipair.map (hq.reindex u)).app hy)
private lemma qeF {I J:SB.{0}} {f:ProdObj I J->G.R}
  (l:LD f):LD (λ i j=>f (ipair i j)):=
 T4 λ _ _ hi=>A4 λ _ u _ hj=>
  l.map ((legal_ipair.map (hi.reindex u)).app hj)
include h
lemma zrM (a b c d) (away:Away s a b c d):
  ravg (λ z=>E8 X a b c d (rotor X s g j z)) ≤
    gap (X a) (X b) (X c) (X d)+bill g X s a c+bill g X s b d:=by
 obtain ⟨_,oa,ob,oc,od⟩:=away
 have l:LD X:=h.legal
 haveI:=E2 G g.Shift
 have lr:=zq3 (legal_rotor (s:=s) (g:=g) (j:=j) l) l a b c d
 have lr':=qeB (X:=X) (s:=s) (g:=g) (j:=j)
  (λ t x=>(t.see (X a x)).quadGap (t.see (X b x)) (t.see (X c x)) (t.see (X d x))) lr
 rw[ravg_pair (λ z=>E8 X a b c d (rotor X s g j z)) (curAvgLeg lr)]
 simp only [Tm]
 unfold E8
 conv_lhs=>
  arg 1;ext q
  rw[diagonal s _ (by intros;rw[h.zCt,h.xL oa,h.xL ob,
    h.xL oc,h.xL od]) (lr'.app (C4 q))]
 rw[ravg_swap _ (qdF lr')]
 unfold Kayak.gap d2 bill;refine Sums.pointwise _ _ false (Sums.self _ _ (curAvgLeg (zFr (qdF lr')))) (Sums.add _ (Sums.add _ (Sums.sub _ (Sums.sub _ (Sums.add _ (Sums.add _ (Sums.add _ (Sums.self _ _ (y5 l a b)) (Sums.self _ _ (y5 l b c))) (Sums.self _ _ (y5 l c d))) (Sums.self _ _ (y5 l d a))) (Sums.self _ _ (y5 l a c))) (Sums.self _ _ (y5 l b d))) (Sums.self _ _ (billLeg g l s a c))) (Sums.self _ _ (billLeg g l s b d))) True.intro ?_;intro;exact zsc ..
lemma zrP (k:Pick σ g j) (b:HD X) {i} (off:i∉s):
  ravg (λ x=>σ.hit (X {i} x) (X s x)) ≤
  10^8*ravg (λ z=>tick X i (rotor X s g j z)):=by
 have l:LD X:=h.legal
 haveI:=E2 G g.Shift
 have lr:=zHA (legal_rotor (s:=s) (g:=g) (j:=j) l) l i
 have lr':=qeB (X:=X) (s:=s) (g:=g) (j:=j)
  (λ t x=>e (t.see (X {i} x)) (t.see (X ∅ x))) lr
 have rk:=curAvgLeg lr
 have ll:=qeF rk
 conv_rhs=>rw[ravg_pair (λ z=>tick X i (rotor X s g j z)) rk]
 have oi:Off s {i}:=by unfold Off;(revert off;refine (ask (ad (ad (ad MB A) s) i) _).use ?_;rintro ⟨⟨⟨_,A⟩,s⟩,i⟩ off);simp [off]
 have oe:Off s ∅ := by unfold Off;(refine (ask (ad (ad MB A) s) _).use ?_;rintro ⟨⟨_,A⟩,s⟩);simp
 apply le_trans (le_of_eq (show _=ravg (λ _:g.Shift=>
  ravg (λ x=>σ.hit (X {i} x) (X s x))) by simp))
 refine Sums.pointwise _ _ false (Sums.self _ _ (PW _)) (Sums.mul_left _ _ (Sums.self _ _ (curAvgLeg ll))) True.intro ?_;intro q
 simp only [Tm]
 unfold tick
 rw[diagonal s _ (by intros;rw[h.zCt,h.xL oi,h.xL oe]) (lr'.app (C4 q))]
 refine Sums.pointwise _ _ false (Sums.self _ _ (qdJ l σ i s)) (Sums.mul_left _ _ (Sums.self _ _ ((qdF lr').app (C4 q)))) True.intro ?_;intro;exact k.signal _ _ _ _ (b _)
lemma zrN (k:Pick σ g j) (b:HD X) (s) (i:A):
   ravg (λ x=>σ.hit (X {i} x) (X s x))<=ravg (λ z=>wt (rotor X s g j z)) ∧
   ravg (λ z=>wt (rotor X s g j z))<=10^10*ex (X s) (X ∅) (1/1000000):=by
 have l:LD X:=h.legal
 haveI:=E2 G g.Shift
 have lt:=legal_rotor (s:=s) (g:=g) (j:=j) l
 have lw:LD (λ z=>wt (rotor X s g j z)):=
   T4 λ _ _ hz=>HX.Obj.legal_dim.map ((oQ lt).map hz)
 have lr:=qeF lw
 simp only [Tm] at lr
 rw[ravg_pair (λ z=>wt (rotor X s g j z)) lw]
 have f (x:G.R):x=ravg (λ _:g.Shift=>x):=by simp
 simp only [Tm]
 constructor
 · refine le_trans (f _).le ?_
   refine Sums.pointwise _ _ false (Sums.self _ _ (PW _)) (Sums.self _ _ (curAvgLeg lr)) True.intro ?_;intro q;refine Sums.pointwise _ _ false (Sums.self _ _ (qdJ l σ i s)) (Sums.self _ _ (lr.app (C4 q))) True.intro ?_;intro;exact k.qU3 ..
 · refine le_trans ?_ (f _).ge
   refine Sums.pointwise _ _ false (Sums.self _ _ (curAvgLeg lr)) (Sums.self _ _ (PW _)) True.intro ?_;intro q;unfold ex;refine Sums.pointwise _ _ false (Sums.self _ _ (lr.app (C4 q))) (Sums.mul_left _ _ (Sums.self _ _ (D5 (l.app (C4 s)) (l.app (C4 ∅)) (1/1000000)))) True.intro ?_;intro;exact k.qU2 _ _ _ (b _)
lemma pivot (flat:Smooth wave X m) (ground:HD X)
   {i:A} (off:i∉s) (card:G1.Mod (HFinset.card s)) (no:¬ Quiet m (X {i}) (X s)):
   ∃ (J:SB.{0}) (_:Testable J) (_:Nonempty J) (t:J->V.Sector),
     Roll X m s i t:=by
 have lx:LD X:=h.legal
 obtain ⟨d,nd⟩:∃ d:Side, ¬ Small G1 m (ravg λ x=>d.hit (X {i} x) (X s x)):=by
   by_contra! a;exact no ⟨a .plus,a .minus⟩
 have r:Ridge wave 509999930:=⟨by decide,
   daV.monotone (by decide:509999900<=509999930),
   X3 (QS_cmp 509999932).2 (daV.monotone (by decide:509999932<=509999960)),
   daV (by decide:509999960<510000000)⟩
 have cm:G1.Mod 10:=(M4 (by norm_num)
   (show (10:ND ℝ)<=2^4 by norm_num)).trans ((Z5 _).powOne _)
 have cg:¬ wave.Tiny (1/10000):=by
   intro u
   have mm:wave.Mod 10000:=(M4 (by norm_num)
     (show (10000:ND ℝ)<=2^14 by norm_num)).trans ((Z5 _).powOne _)
   have z:=u.mul_mod mm
   norm_num at z
   exact z (Q6 _)
 obtain ⟨g,n,a,q,w⟩:=arch h flat r 1 d.start (1/10000) (by rw[QW];exact ledgerD.mod_one)
   (by cases d <;> simp only [Side.start] <;> apply ddf <;> norm_num)
   (by apply M4 <;> norm_num) (by norm_num) cg
 have n':d.label<g.n+1:=by cases d <;> simp [Side.label,n]
 obtain ⟨j,v⟩:∃ j:g.Row,hval j=d.label:=by
   generalize d.label=u at n' ⊢
   (revert n';refine (ask (ad (ad MB u) g.n) _).use ?_;rintro ⟨⟨_,u⟩,cap1⟩ n');exact ⟨⟨u,n'⟩,rfl⟩
 have k:Pick d g j:=⟨n,a,q,v⟩
 have nn:0<=ravg (λ x=>d.hit (X {i} x) (X s x)):=by
   refine Sums.pointwise _ _ false (Display.probability _ _ _ rfl) (Sums.self _ _ (qdJ lx d i s)) True.intro ?_;intro;exact d.nn ..
 have b:=zrN h k ground s i
 haveI:=E2 G g.Shift
 refine ⟨_,inferInstance,inferInstance,rotor X s g j,legal_rotor lx,λ _=>zsm _ _ _ _,?_,?_,?_,?_⟩
 · have e:=Mild.qZV (h.escape s) (ddn (card.add G1.mod_one) 3)
     (show G1<= G1 from AY)
   exact (e.mulLeft (c:=10^10) (by rw[Scale.R.val_pow,Scale.R.val_ofNat];exact ddn cm _)).reduce
     (nn.trans b.1) b.2
 · exact λ u=>nd (u.reduce nn b.1)
 · intro u
   apply nd
   exact (u.mulLeft (c:=10^8) (by rw[Scale.R.val_pow,Scale.R.val_ofNat];exact ddn cm _)).reduce
     nn (zrP h k ground off)
 intro u v y z away
 have nb:0<=ravg (λ t=>E8 X u v y z (rotor X s g j t)):=by
   refine Sums.pointwise _ _ false (Display.probability _ _ _ rfl) (Sums.self _ _ (curAvgLeg (zq3 (legal_rotor (s:=s) (g:=g) (j:=j) lx) lx u v y z))) True.intro ?_;intro;exact zq5 _ _ _ _ _ lx
 have loss:=w.loss s (λ _=>k.near _ _ (ground _))
 have e:=(flat _ _ _ _ away.1).weaken (daV.monotone (by decide:509999930<=509999960))
 exact((e.plus (loss u y)).plus (loss v z)).reduce nb (zrM (j:=j) h _ _ _ _ away)
end
lemma Mild.plus {x y:G.R} (h:Mild T m x) (k:Mild T m y):Mild T m (x+y):=by
 unfold Mild;rw[add_div,dbX];exact Scale.Mod.add h k
lemma Small.qmS {x y:G.R} (a:Small T m x) (n:0 < m)
  (b:¬ Small T m y):Small T y x:=by
 unfold Small
 rw[show x/y=(x/m)*(y/m)⁻¹ by rw[inv_div];field_simp [n.ne'],T2,ddG]
 exact Scale.Tiny.mul_mod a (dbj b)
lemma qFP:wave.Tiny grain:=by
 unfold grain;rw[one_div]
 exact(Q_gap (show 509999960<509999970 by decide)).invTiny.shrink (QS_cmp _).1
lemma qLy {L:TD} {x:ND ℝ} (l:L<=G) (u:L.Tiny x):
  L.Tiny (G.res x).val:=by
 have h:=(A1 (u.mod.mono l)).symm.shrink l
 have z:=(show L.Tiny ((G.res x).val - x) from h).add u
 rwa[sub_add_cancel] at z
lemma Ev {x y z b:ND ℝ} (u:0<=x) (v:x<=y+z)
  (a:Grow T.v (y^2) b) (c:T.Mod z) (d:1<=b):
  Grow T.v (x^2) b:=by
 have e:=(M4 (g:=T.v) (KU x)
  ((pow_le_pow_left₀ u v 2).trans (show (y+z)^2<=2*y^2+2*z^2 by
   linarith only [KU (y-z)])))
 exact e.trans (Grow.add (((Z5 _).leftOne _).trans a)
  ((Grow.mulOne (Z5 _) (ddn c 2)).trans (M4 XZ d)))
lemma YM (u:ND ℕ):(1:ND ℝ)<=((u:ND ℝ)+1)^3:=
 one_le_pow₀ (by linarith only[U5 u])
def reset(X:Board A V) (a:HFinset A):=open Classical in if a = ∅ then (λ _=>0) else X a
lemma qP0 (l:LD X):LD (reset X):=by
 classical
 refine T4 λ Q _ ha=> ?_
 exact plot_ite ((((legal_internal_eq Q).app (C4 (HFinset A) Q)).app ha).app
  (C4 ∅ Q)) (A4 λ P _ _ _=>C4 0 P) (l.map ha)
omit [locTier.Small A] in
@[simp] theorem Im:reset X ∅ = λ _=>0:=by simp[reset]
namespace Dock
variable{s:HFinset A}(h:Dock f X m s)
include h
lemma large:¬ ledgerD.Tiny V.dim.val:=by
 intro t;apply h.heavy
 unfold Small;rw[E3,JJ]
 exact (t.mul_mod (dbj h.surf.big)).mono
  (daV.monotone (by decide:5<=510000000))
lemma pos:0<V.dim:=by
 exact lt_of_le_of_ne V.dim_nonneg (λ e=>h.large (by rw[← e,T1];exact ledgerD.tiny_zero))
lemma LW {x:G.R} (a:Small T m x) (u:G1<=T):Small T V.dim x:=
 a.qmS h.surf.pos (λ q=>h.heavy (q.weaken u))
lemma qGb (a):
  (Grow G1.v ((d2 (X a) (X ∅)/V.dim).val^2) (((HFinset.card a:(ND ℝ))+1)^3)):=by
 have l:LD X:=h.surf.legal
 have n:0<=d2 (X a) (X ∅):=d2_nn (l.app (C4 a)) (l.app (C4 ∅))
 have w:=qyN (X a) (X ∅) (1/1000000) (l.app (C4 a)) (l.app (C4 ∅))
 have e:=LY w h.surf.pos.le
 rw[add_div,mul_div_assoc,mul_div_assoc _ V.dim] at e
 have mb:G1.Mod ((2*(1/1000000)^2:G.R)*(V.dim/m)).val:=by
  rw[T2]
  exact dc6 (by apply M4 <;> norm_num) h.weight
 have q:Grow G1.v ((d2 (X a) (X ∅)/m).val^2) (((HFinset.card a:ND ℝ)+1)^3):=by
  have ev:=daJ.mpr e
  rw[dbX] at ev
  refine Ev (show 0<=(d2 (X a) (X ∅)/m).val from HK n h.surf.pos.le)
   ev ?_ mb (YM _)
  rw[T2,Scale.R.val_ofNat,mul_pow]
  exact ((ddn (Z5 _) _).leftOne _).trans (h.surf.escape a)
 rw[show d2 (X a) (X ∅)/V.dim=d2 (X a) (X ∅)/m*(V.dim/m)⁻¹ by
  rw[inv_div];field_simp [h.surf.pos.ne'],T2,ddG,mul_pow]
 exact((ddn (dbj h.heavy) _).rightOne _).trans q
lemma error:Small wave V.dim (d2 (X ∅) (λ _=>0)):=by
 have l:LD X:=h.surf.legal
 have m:G.Mod grain:=qFN G
 have n:0<=d2 (X ∅) (λ _=>0):=d2_nn (l.app (C4 ∅)) (PW 0)
 have b:d2 (X ∅) (λ _=>0)<=(G.res' grain m)^2*V.dim:=by
  unfold d2;refine Sums.pointwise _ _ false (Sums.self _ _ (legE (l.app (C4 ∅)) (PW 0))) (Display.probability _ _ _ rfl) True.intro ?_;intro x;unfold e
  (suffices q0:∀ (x y:UB (ND ℝ)),Scale.Mod G x->Scale.Mod G y -> -grain<=x/\x<=grain->(x - 0)^2<=grain^2*1 from (by rename_i qi1 qi2;have q1:= @dbT G κ C V (X ∅ x) (X ∅ x) (stageOf (X ∅ x) (X ∅ x));have q2:= @Stage.Eval.zero G κ C V (X ∅ x) (X ∅ x) (stageOf (X ∅ x) (X ∅ x));have q3:= @Stage.dim G κ C V (X ∅ x) (X ∅ x) (stageOf (X ∅ x) (X ∅ x));have q4:=KX q3 (Stage.Scalar.pow (dc5 _ m) 2);have q5:=Stage.usingHyp _ (Stage.le (dem q1 q2) q4) (@Stage.Two.hyp G κ C V _ _ _ _ _ (@EW G κ C V _ _ _ _ _ q1 _ _)) (@ground _ _ _ _ _ qi1 _ _ _ _ h x);exact C7 _ q5 q0));intro a b _ _ u;rw[sub_zero,XU];exact sq_le_sq' u.1 u.2
 have u:wave<=G:=(daV.monotone (by decide:509999960<=510000000)).trans h.surf.coarse
 have e:=qLy u qFP
 refine Small.reduce ?_ n b
 unfold Small;rw[mul_div_cancel_right₀ _ h.pos.ne',Scale.R.val_pow,pow_two]
 exact e.mul_mod e.mod
lemma Kw (a):
  Small b8 V.dim (d2 (X a) (X ∅) - d2 (X a) (λ _=>0)):=by
 have l:LD X:=h.surf.legal
 have wg:wave<=G:=
  (daV.monotone (by decide:509999960<=510000000)).trans h.surf.coarse
 have bw:b8<wave:=daV (by decide:509999930<509999960)
 have mw:wave.Mod wave.v:=dbG _
 have k:¬ wave.Tiny wave.v:=λ z=>z (M4 XZ
  (one_le_two.trans wave.two_le))
 have u:=via_soft (Qf wg mw k wave.v_pos)
  (X a) (X ∅) (X a) (λ _=>0)
 rw[d2_self] at u
 have b:Mild b8 V.dim (d2 (X a) (X ∅)):=by
  have c:=(card_mod a).mono (daV.monotone (by decide:509999900<=509999930))
  exact Mild.qZV (h.qGb a) (ddn (c.add b8.mod_one) _)
   (daV.monotone (by decide:5<=509999930))
 have n:0<=d2 (X a) (λ _=>0):=d2_nn (l.app (C4 a)) (PW 0)
 have j:Mild b8 V.dim (d2 (X ∅) (λ _=>0)):=Scale.Tiny.mod (h.error.weaken bw.le)
 have k₂:b8.Mod (2:G.R).val:=Z5 _
 have c:=((b.mulLeft k₂).plus (j.mulLeft k₂)).reduce n (via (X a) (X ∅) (λ _=>0))
 have e:b8.Tiny ((G.res wave.v).val)⁻¹:=by
  apply Much.invTiny
  intro i
  exact (show Much b8.v 1 wave.v from bw)
   (((A1 (mw.mono wg)).shrink (bw.le.trans wg)).bounded i)
 rw[zero_add] at u
 have z:=(h.error.mulLeft (NC wg mw)).weaken bw.le
 have r:Small b8 V.dim ((d2 (X a) (X ∅)+d2 (X a) (λ _=>0))/G.res wave.v):=by
  unfold Small
  rw[div_right_comm,JJ _ (G.res wave.v),T2,ddG]
  exact ddW e (b.plus c)
 refine (ddf ?_).trans_much (r.plus z)
 rw[E3,E3,abs_div,abs_div]
 exact LY ((daJ.mpr u).trans (le_abs_self _)) (deM _)
lemma UD (a b):
  Small b8 V.dim (d2 (X a) (X b) - d2 (reset X a) (reset X b)):=by
 unfold reset
 split_ifs <;> subst_vars
 · rw[d2_self,d2_self,sub_self];exact Small.zero _ _
 · rw[d2_sym,d2_sym (λ _=>0)];exact h.Kw _
 · exact h.Kw _
 ·rw[sub_self];exact Small.zero _ _
lemma smooth (a b c d) (away:Away s a b c d):
  Small locTier V.dim (gap (reset X a) (reset X b) (reset X c) (reset X d)):=by
 have g:=h.flat a b c d away
 rw[show gap (reset X a) (reset X b) (reset X c) (reset X d)=gap (X a) (X b) (X c) (X d)
  - (d2 (X a) (X b) - d2 (reset X a) (reset X b))
  - (d2 (X b) (X c) - d2 (reset X b) (reset X c))
  - (d2 (X c) (X d) - d2 (reset X c) (reset X d))
  - (d2 (X d) (X a) - d2 (reset X d) (reset X a))
  + (d2 (X a) (X c) - d2 (reset X a) (reset X c))
  + (d2 (X b) (X d) - d2 (reset X b) (reset X d)) by unfold Kayak.gap;ring]
 unfold locTier
 have z:=h.LW g (daV.monotone (by decide:5<=509999930))
 exact ((((((z.minus (h.UD a b)).minus (h.UD b c)).minus (h.UD c d)).minus
  (h.UD d a)).plus (h.UD a c)).plus (h.UD b d)).weaken
  (daV.monotone (by decide:509999900<=509999930))
lemma growth (a):
  (Grow locPrice.v ((d2 (reset X a) (reset X ∅)/V.dim).val^2) (((HFinset.card a:(ND ℝ))+1)^3)):=by
 have u:=h.UD a ∅
 have m:locPrice.Mod ((d2 (X a) (X ∅) - d2 (reset X a) (reset X ∅))/V.dim).val:=
  Scale.Tiny.mod (u.weaken (daV.monotone (by decide:100<=509999930)))
 have lr:=qP0 h.surf.legal
 refine Ev (show 0<=(d2 (reset X a) (reset X ∅)/V.dim).val from HK (d2_nn (lr.app (C4 a)) (lr.app (C4 ∅))) h.pos.le)
  ?_ ((h.qGb a).expand (daV.monotone (by decide:5<=100))) m.neg (YM _)
 rw[sub_div,da7];exact le_of_eq (by ring)
lemma tail (a) {b} (step:LocStep T b) (small:T.Mod (HFinset.card a)):
   Small T V.dim (ex (reset X a) (reset X ∅) (G.res b)):=by
 have l:LD X:=h.surf.legal
 obtain ⟨i,lo,hi⟩:=step
 have q:G1<=QS i:=by
   exact daV.monotone (by omega:5 <= i)
 have q':QS i<wave:=by
   exact daV (by omega:i<509999960)
 have n:0<=G.res (Q (i+2)):=by
   have mg:G.Mod (Q (i+2)):=X3 (QS_cmp _).2
    ((daV.monotone (by omega:i+2<=510000000)).trans h.surf.coarse)
   rw[← G.res_zero];exact (J3 G.mod_zero mg).mpr (.of_le (ddu _).le)
 have z:0<=ex (reset X a) (reset X ∅) (G.res (Q (i+2))):=YF _ ((qP0 l).app (C4 a)) ((qP0 l).app (C4 ∅))
 rw[Im] at z ⊢
 unfold reset at z ⊢
 split at z
 · rename_i w;rw[SJ w]
   have d:=FT (X:=λ _:Sea A=>(0:V.Flag)) (Y:=λ _=>0) n
   rw[ex_zero,d2_self] at d
   exact (Small.zero _ _).reduce z d
 rename_i w;rw[BJ w]
 have d:=Dd (X a) (X ∅) (λ _=>0) (G.res (Q (i+2))) 0
 rw[add_zero,ex_zero] at d
 have e:=FT (X:=X a) (Y:=X ∅) (half_le_self n)
 exact (((h.LW (h.surf.tail a i (by omega) small) q).twice).plus
   (h.error.weaken q'.le).twice).reduce z
   (d.trans (CZ (dae e zero_le_two) AY))
lemma gate (a g) (u:g∈f) (w:Pure g a):
   Small locTier V.dim (cost (reset X a) (align g)):=by
 unfold reset;split
 · simp [cost];exact Small.zero _ _
 exact (h.LW (h.surf.gate a g u w) (daV.monotone (by decide:5<=509999930))).weaken
   (daV.monotone (by decide:509999900<=509999930))
lemma perm (a p):
   Small locTier V.dim (d2 (reset X a) (λ x=>reset X (himage p a) (align (sew p) x))):=by
 have e:himage p a = ∅ ↔ a = ∅ := by (refine (ask (ad (ad (ad MB A) p) a) _).use ?_;rintro ⟨⟨⟨_,A⟩,p⟩,a⟩);simp
 unfold reset;by_cases w:a = ∅
 · rw[SJ w,SJ (e.mpr w),d2_self];exact Small.zero _ _
 rw[BJ w,BJ (e.not.mpr w)]
 exact (h.LW (h.surf.perm a p) (daV.monotone (by decide:5<=509999930))).weaken
   (daV.monotone (by decide:509999900<=509999930))
lemma active (i:A):
  ¬ Small locPrice V.dim (d2 (reset X {i}) (reset X ∅)):=by
 have l:LD X:=h.surf.legal
 obtain ⟨j,d⟩:=h.signal
 obtain ⟨p,e⟩:∃ p:HPerm A,himage p {j} = {i}:=by
  (refine (ask (ad (ad (ad MB A) j) i) _).use ?_;rintro ⟨⟨⟨_,A⟩,j⟩,i⟩)
  classical
  exact ⟨Equiv.swap j i,by simp⟩
 have u:=h.perm {j} p
 rw[e] at u
 have lr:=qP0 l
 have ls (j):=lr.app (C4 j)
 have pp:LD (λ x:Sea A=>align (sew p) x):=(Current.permAt (I:=Sea A)).app (C4 (align (sew p)))
 have lp:LD (λ x=>reset X {i} (align (sew p) x)):=
  T4 λ _ _ hx=>(ls {i}).map (pp.map hx)
 have v:=via (reset X {j}) (λ x=>reset X {i} (align (sew p) x)) (reset X ∅) (ls _) lp (ls _)
 have k:=compose (reset X {i}) (reset X ∅) (align (sew p)) (ls _) (ls _)
 simp only [Im] at v k
 rw[k,← Im (X:=X)] at v
 have n:0<=d2 (reset X {j}) (reset X ∅):=d2_nn (ls _) (ls _)
 unfold locTier at u;unfold locPrice
 intro z;apply d
 have a:=u.weaken (daV.monotone (by decide:5<=509999900))
 have b:=z.weaken (daV.monotone (by decide:5<=100))
 have c:=(a.twice.plus b.twice).reduce n v
 have l:=(h.UD {j} ∅).weaken (daV.monotone (by decide:5<=509999930))
 have g:=l.plus c
 rw[sub_add_cancel] at g
 unfold Small
 rw[show d2 (X {j}) (X ∅)/m=(d2 (X {j}) (X ∅)/V.dim)*(V.dim/m)
  by field_simp [h.pos.ne'],T2]
 exact Scale.Tiny.mul_mod g h.weight
end RankCircuits.XTR.Reef.Dock
end
end
end
end OAI.NumberTheory
end
noncomputable section
open OAI.NumberTheory.RankCircuits renaming NSA.Pin21.start-> MB,NSA.Testable-> ZF
open OAI.NumberTheory.RankCircuits renaming NSA.Legal-> lL,NSA.Obj-> oI,NSA.Scale-> sC,NSA.fixed-> nF
namespace OAI.NumberTheory
section
open RankCircuits.NSA.Pin21
namespace RankCircuits.XTR.Player
open NSA Growth ScaleSeq HX Lab HX.Obj Tally
section
open Lookup
variable{I A B:NSA.Obj.{0}}
lemma zxe(k:Seats I)(p:HPerm I):
  echo (place k) (sew p)=sew (raise DK (engage (bankSpin k p))):=by
 rw[qwJ,place,zlD,zlD];rfl
lemma qfh{U W:oI.{0}}(k:U)(r:HFinset W)(a:ProdObj U W):
  a∈ qJK k r ↔ ∃i∈r,ipair k i=a:=by
 refine(ask (ad (ad (ad (ad (ad MB U) W) k) r) a) _).use ?_
 intro;exact Finset.mem_map
lemma zhD(p:HPerm Pairing)(r:Reads):
   himage (raise DK p) (ink r)=ink (himage p r):=by
 apply HFinset.ext;intro a
 rw[qVQ,ink,ink,qfh]
 constructor
 · rintro⟨b,h,rfl⟩
   obtain⟨i,l,rfl⟩:=(qfh _ _ _).mp h
   refine⟨p i,qVQ.mpr ⟨i,l,rfl⟩,?_⟩
   change dot (p i)=raise DK p (dot i)
   rw[<-qfG,<-qfG,raise_hit]
 · rintro⟨i,h,rfl⟩
   obtain⟨x,l,rfl⟩:=qVQ.mp h
   refine⟨dot x,(qfh _ _ _).mpr ⟨x,l,rfl⟩,?_⟩
   change raise DK p (dot x)=dot (p x)
   rw[<-qfG,<-qfG,raise_hit]
@[simp] theorem qJb (p:HPerm Pairing):himage p full=full:=by
 apply HFinset.ext;intro i;rw[qVQ]
 simp only[qVP,true_and,iff_true]
 exact(HEquiv.equiv p).surjective i
lemma image_one(p:HPerm Pairing)(x):himage p {x} = {p x}:=by
 apply HFinset.ext;intro i;rw[qVQ,HFinset.mem_singleton]
 simp only[HFinset.mem_singleton,exists_eq_left];exact eq_comm
lemma qI8(p:HPerm Pairing)(r:Reads):
   himage p (oppSet r)=oppSet (himage p r):=by
 apply HFinset.ext;intro i
 rw[qVQ,mem_oppSet,qVQ]
 constructor
 · rintro⟨a,h,e⟩ ⟨b,k,f⟩
   exact mem_oppSet.mp h ((show b=a from (HEquiv.equiv p).injective (f.trans e.symm)) ▸ k)
 · intro h
   obtain⟨a,e⟩:=(HEquiv.equiv p).surjective i
   exact⟨a,mem_oppSet.mpr (λk=>h ⟨a,k,e⟩),e⟩
abbrev tracks:=QN 504000000
lemma qfN{k n t:nF ℕ}(q:hlog ((k:nF ℝ)+1)+n*hlog 2<=t*hlog 2):k*2^n<=2^t:=by
 revert q
 refine(ask (ad (ad (ad MB k) n) t) _).use ?_
 rintro⟨⟨⟨_,k⟩,n⟩,t⟩ q
 apply le_trans (Nat.mul_le_mul_right _ (Nat.le_succ _))
 rw[<-deB (α:=ℝ)]
 push_cast
 rw[<-Real.log_le_log_iff (by positivity) (by positivity),
   Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow]
 exact q
lemma compile[HFinite I](small:accuracy.Mod (hcard I))(m:Menu I)(fee:accuracy.Mod (hlog (HFinset.card m+1))):
   ∃menu:Menu Dot,Scripts m menu tracks:=by
 apply scripts
 · have q:hlog (HFinset.card m+1)+hcard I*hlog 2<=tracks*hlog 2:=by
     have m₁:=fee.add (small.mul (log2Mod _))
     have e:=(gapQ (by decide:503000000<504000000)).leftDrop
       (dc6 (Z5 _) m₁) (UW _)
     change 2*(hlog (HFinset.card m+1)+hcard I*hlog 2)<=(tracks:nF ℝ) at e
     linarith only [e,MX hlog_two.1 (U5 tracks)]
   exact qfN q
 · apply(dbJ (α:=ℝ)).mp
   rw[G8,UQ,G8,QW,
     dej,ddo,dej,card_bit_cast,ddo]
   have t:(QS 504000000).Mod tracks:=(QS_cmp _).2
   have b:=small.mono (daV.monotone (by decide:503000000<=504000000))
   have u:=(gapQ (by decide:504000000<506000000)).leftDrop
     ((t.mul (t.add (QS 504000000).mod_one)).add b) (UW _)
   exact u.trans (le_trans (le_mul_of_one_le_left (UW _).le (by norm_num))
     (le_mul_of_one_le_left (TZ (by norm_num) (UW _).le) (qOne _)))
lemma cost(small:accuracy.Mod (hcard I)):
  locTier.Mod (hlength tracks (hcard I)):=by
 unfold hlength
 simp only[UQ,hnatCast_ofNat,G8,QW]
 have a:locTier.Mod tracks:=progQ (by decide:504000000<=509999900)
 have b:=small.mono (daV.monotone (by decide:503000000<=509999900))
 have c:locTier.Mod 4:=by
  rw[show (4:nF ℝ)=2^2 by norm_num];exact Scale.Mod.pow (Z5 _) _
 exact(c.mul b).mul ((a.add locTier.mod_one).mul ((a.add locTier.mod_one).add a))
end
variable{G:sC}[Deep G]{κ:HX.Sig G}{C:HX G κ}{E:Lab C}
open Dither
variable{I R:oI.{0}}[HFinite I][HFinite R]
def LV(k:Seats I)(p:HPerm (Packet I)):
  HPerm (Samples (Tape Dot R)):=
 Stock.repeatOn (align (echo (place k) p))
namespace Stock
variable[ZF (Tape Dot R)]{V:C.Obj}{pos:0<V.dim}
 (z:Stock (Tape Dot R) pos)
 {source:Menu I} {menu:Menu Dot} {d:Deck z.tray.lab}
 (base:d.base=z.call) (key:Keyed (Q3 G) menu z.pool)
include key
omit [Deep G] in
lemma mZ(p:HPerm Pairing)(r:Reads):
  (RankCircuits.XTR.Lab.Ray.Near (Q3 G) ((z.X (himage p r)).pull (align (sew (raise DK p)))) (z.X r)):=by
 have t:=key.perm (ink r) (raise DK p)
 rw[zhD] at t;exact t
lemma jz(base:d.base=z.call)(p:HPerm Pairing)(u b):
  z.tray.Follows (peak G) (repeatOn (align (sew (raise DK p))))
   (d.x (p u) b) (d.x u b):=by
 simp only[Deck.x,base,call]
 apply follows
 · simpa only[qJb] using z.mZ key p full
 rcases signs b with rfl|rfl
 · simpa only[Sl,image_one] using z.mZ key p {u}
 ·simpa only[zng,qI8,image_one] using z.mZ key p (oppSet {u})
variable(script:Scripts source menu tracks)
 (small:accuracy.Mod (hcard I)) (k:Seats I)
include script small
omit [HFinite I] in
lemma invariant(p)(req:p∈source)(l)(ok:Preserves p l)(r)(hit:Matches k r l):
  (RankCircuits.XTR.Lab.Ray.Near (Q3 G) ((z.X r).pull (align (echo (place k) p))) (z.X r)):=
 key.qwH script ((cost small).expand (UP G).1) req _ _ _
  (λj i=>by rw[zfR,WO];exact hit j i) ok (by
    apply(dbJ (α:=ℝ)).mp
    rw[G8,UQ,G8,QW]
    have t:(QS 504000000).Mod tracks:=(QS_cmp _).2
    have b:=small.mono (daV.monotone (by decide:503000000<=504000000))
    exact(gapQ (by decide:504000000<505000000)).leftDrop
      ((t.mul (t.add (QS 504000000).mod_one)).add b) (UW _))
    (zqF G (by decide:505000000<=509999900))
lemma qDR(p)(req:p∈source):
  (RankCircuits.XTR.Lab.Ray.Near (Q3 G) ((z.X full).pull (align (echo (place k) p))) (z.X full)):=
 z.invariant key script small k p req _ (ziN p) _ (by
  intro j i
  rw[mem_oppSet]
  simp
  (refine(ask (ad (ad MB I) i) _).use ?_;rintro⟨⟨_,I⟩,i⟩);simp)
include base
lemma marked:Marked k source (LV k) d:=by
 constructor
 · exact λp=>⟨_,z.jz key base p⟩
 · intro p u b;rw[LV,zxe];exact z.jz key base _ _ _
 · intro p w l ok r hit
   rw[base,call,Sl]
   exact z.follows _ _ _ _ (z.qDR key script small k p w)
    (z.invariant key script small k p w _ ok _ hit)
 · intro p w l ok r hit
   rw[base,call,zng]
   exact z.follows _ _ _ _ (z.qDR key script small k p w)
    (z.invariant key script small k p w _ ok _ (λj i=>by
     rw[mem_oppSet,mem_oppSet,hit]))
end RankCircuits.XTR.Player.Stock
end
section
open RankCircuits.NSA Pin21 RankCircuits.Growth
namespace RankCircuits.XTR.Player
open NSA Growth ScaleSeq HX Lab HX.Obj Tally
variable{G:sC}[Deep G]{κ:HX.Sig G}{C:HX G κ}{E:Lab C}
open Dither
variable{I R:oI.{0}}[HFinite I][HFinite R]
section
variable{Ω Z:oI.{0}}[HFinite Ω][ZF Ω][Nonempty Ω]
 [HFinite Z] [Nonempty Z]
lemma qfS{A B:oI.{0}}(e:HEquiv A B):
  lL (λa=>e a):=by
 refine T4 λQ _ ha=> ?_
 let U:=(ρ:(_:(_:Unit)×Type)×Type)×(ρ.1.2 ≃ ρ.2)
 let W:=(ρ:U)×ρ.1.1.2
 exact M1 W (λρ=>ρ.1.1.2) (λρ=>ρ.1.2 ρ.2)
  (X1 U (λρ=>ρ.1.1.2) (C4 _ Q) ha)
lemma ztN(small:accuracy.Mod (hcard I)){act:HPerm (Packet I)->HPerm Ω}(e:HEquiv (Lane I lanes) ((ProdObj Ω Z)))(rule:∀p x,ifst (e (relay p x))=act p (ifst (e x))):
  Nonempty (Sampling act):=by
 have l:=laneTest small
 have o:HFinite Ω:=inferInstance
 have n:Nonempty Ω:=inferInstance
 have q:(hcard Z:(nF ℝ))<=hcard (Lane I lanes):=by
  have ne:Nonempty (HEquiv (Lane I lanes) ((ProdObj Ω Z))):=⟨e⟩
  suffices v:HFinite Ω->Nonempty Ω->Nonempty (HEquiv (Lane I lanes) (ProdObj Ω Z)) →
   (hcard Z:(nF ℝ))<=hcard (Lane I lanes) from v o n ne
  refine(ask (ad (ad (ad MB (Lane I lanes)) Ω) Z) _).use ?_
  rintro⟨⟨⟨_,L⟩,Ω⟩,Z⟩ o n ne
  obtain⟨e⟩:=ne
  change (Nat.card Z:ℝ)<=Nat.card L
  rw[Nat.card_congr e]
  change (Nat.card Z:ℝ)<=Nat.card (Ω×Z)
  rw[Nat.card_prod]
  exact_mod_cast Nat.le_mul_of_pos_left _ Nat.card_pos
 have:ZF Z:=by rw[testable_iff_card] at l ⊢; (exact dcL l (U5 (hcard Z)) q)
 refine⟨⟨(λx=>ifst (e x)),T4 λ _ _ hx=>legal_ifst.map ((qfS e).map hx),?_,rule⟩⟩
 intro H t lt
 have k:lL (λa:ProdObj Ω Z=>t (ifst a)):=
  T4 λ _ _ ha=>lt.map (legal_ifst.map ha)
 rw[ravg_reindex e (qfS e) (HEquiv.equiv e).bijective k,ravg_prod k]
 simp
end
def YG:=Qbits 509600000+(Qbits 509400000+Qbits 509050000)
lemma zlz:hcard aZ=2^YG:=by
 have e:hcard aZ=breadth*((o4+1)*skips):=by
  simp only[aZ,Throw,Level,Jog,hcard_prod,ZW]
 rw[e,count,YG]
 have mul (a b:(nF ℕ)):(2:(nF ℕ))^(a+b)=2^a*2^b:=by (refine(ask (ad (ad MB a) b) _).use ?_;rintro⟨⟨_,a⟩,b⟩);exact pow_add ..
 rw[mul,mul];rfl
lemma zlA:pound.Mod (YG:(nF ℝ)):=by
 have m {i:ℕ} (h:i<=509999999):pound.Mod (Qbits i):=by
   have k:Qbits i<=QN i:=by
    change Qbits i<=(2:nF ℕ)^Qbits i
    (refine(ask (ad MB (Qbits i)) _).use ?_;rintro⟨_,n⟩)
    exact(Nat.lt_two_pow_self).le
   exact(poundQ h).of_between (U5 _) (dbJ.mpr k)
 rw[YG,G8,G8]
 exact(m (by decide:509600000<=509999999)).add
   ((m (by decide:509400000<=509999999)).add (m (by decide:509050000<=509999999)))
lemma Vm(row:(hcard R:nF ℝ)<=rowCap):pound.Mod (hcard R):=
 dcL (KW 692000000).2 (U5 _)
  (row.trans ((Slack_gap (by decide:692000000<695000000)).scale_le (C8 _)))
lemma qMi{x:nF ℝ}(m:pound.Mod x):x<=lanes:=
 (Slack_gap (by decide:690000000<692000000)).leftDrop
   (ddY m (KW _).1) (C8 _)
lemma qWz(row:(hcard R:(nF ℝ))<=rowCap):Fits (Tape Dot R):=
 (fits_bit.arr (by
  rw[dej,ddo,dej,card_bit_cast,ddo]
  exact(poundQ (by decide:509700000<=509999999)).mul
    (dc6 (Z5 _) poundN))).arr (Vm row)
lemma weather(row:(hcard R:(nF ℝ))<=rowCap):Cloudy (Samples (Tape Dot R)):=
 ⟨(qWz row).prod ((Fits.of (A:=Throw) (by
  rw[ddo];exact poundQ (by decide:509600000<=509999999))).prod
  ((Fits.of (A:=Level) (by
   rw[ddo,count];exact poundQ (by decide:509400000<=509999999))).prod
   (Fits.of (A:=Jog) (by rw[ddo];exact poundQ (by decide:509050000<=509999999)))))⟩
open Player.Reel
section
open NSA.ShelfModel NSA.Transfer NSA.Tiny
private abbrev Run(A:Type)(n:ℕ):=Fin n->(A->Bool)×Bool
private abbrev qeM{A:Type}{n:ℕ}(p:qg4 A)(x:Run A n):Run A n:=
 λj=>(p (x j).1,(x j).2)
private def qf4{A X:Type}{n:ℕ}(f:qg4 A->Equiv.Perm X)(Z:Type)(e:Run A n ≃ X×Z):=∀p x,(e (qeM p x)).1=f p (e x).1
lemma qff{I:oI.{0}}{j:ShelfModel.Stage}{A:Sample->Type}(h:Rep j I A):
  Rep j (HPerm (Packet I)) (λt=>qg4 (A t)):=
 rep_equiv (TQ h (zs Bool)) (TQ h (zs Bool))
lemma qfb{I:oI.{0}}{j:ShelfModel.Stage}{A:Sample->Type}(h:Rep j I A){n:nF ℕ}{N:Sample->ℕ}(b:Rep j n N):
  Rep j (Lane I n) (λt=>Run (A t) (N t)):=
 TQ (rep_hfin b) (rep_prod (TQ h (zs Bool)) (zs Bool))
lemma qfT{I X:oI.{0}}{n:nF ℕ}{j:ShelfModel.Stage}
  {A B:Sample->Type} {N:Sample->ℕ} (a:Rep j I A) (b:Rep j X B) (h:Rep j n N)
  (f:HPerm (Packet I)->HPerm X) (F:∀i,qg4 (A i)->Equiv.Perm (B i))
  (r:∀(s:Reidx j) (p:HPerm (Packet I)) (P:∀i,qg4 (A (s i))),Rep s.stage p P →
   Rep s.stage (f p) (λi=>F (s i) (P i))):
  Tr j (∃Z:oI.{0},HFinite Z/\Nonempty Z /\ ∃e:HEquiv (Lane I n) (ProdObj X Z),
   ∀p x,ifst (e (relay p x))=f p (ifst (e x)))
   (λi=>∃Z:Type,Finite Z/\Nonempty Z /\ ∃e:Run (A i) (N i) ≃ B i×Z,
    qf4 (F i) Z e):=by
 refine tr_ex _ _ _ (λi Z=>Finite Z/\Nonempty Z /\ ∃e:Run (A i) (N i) ≃ B i×Z,
  qf4 (F i) Z e) (zs Type) ?_
 intro Z s C c
 refine za (zy (rep_finite c)) (za (zj c) (tr_ex _ _ _
  (λi e=>qf4 (F (s i)) (C i) (n:=N (s i)) e)
  (rep_equiv (qfb (a.reidx s) (h.reidx s)) (rep_prod (b.reidx s) c)) ?_))
 intro e t E d
 let u:=s.comp t
 refine tr_all _ _ _ (λi p=>∀x,(E i (qeM p x)).1=F (u i) p (E i x).1)
  (qff (a.reidx u)) ?_
 intro p v P g
 let w:=u.comp v
 refine tr_all _ _ _ (λi x=>(E (v i) (qeM (P i) x)).1=F (w i) (P i) (E (v i) x).1)
  (qfb (a.reidx w) (h.reidx w)) ?_
 intro x o Y y
 have ia:=a.reidx (w.comp o)
 have ib:=b.reidx (w.comp o)
 have ic:=c.reidx ((t.comp v).comp o)
 have ih:=h.reidx (w.comp o)
 have ip:=g.reidx o
 have mIre:=d.reidx (v.comp o)
 have il:=qfb ia ih
 have iz:=rep_prod ib ic
 exact ze (rep_ifst ib ic (rep_hevalEq il iz mIre (rep_hevalEq il il (rep_relay ia ih ip) y)))
  (rep_hevalEq ib ib (r (w.comp o) p _ ip) (rep_ifst ib ic (rep_hevalEq il iz mIre y)))
lemma qf6{X Y:oI.{0}}{j:ShelfModel.Stage}{A B:Sample->Type}(h:Rep j X A)(g:Rep j Y B){p:HPerm X}{P:∀i,Equiv.Perm (A i)}(q:Rep j p P):
  Rep j (qf5 Y p) (λi=>Equiv.prodCongr (P i) (Equiv.refl (B i))):=
 zr (zm (zm (zm zk h) g) q)
lemma qe6{X Y:oI.{0}}{j:ShelfModel.Stage}{A B:Sample->Type}(h:Rep j X A)(g:Rep j Y B){p:HPerm X}{P:∀i,Equiv.Perm (A i)}(q:Rep j p P):
  Rep j (every Y p) (λi=>Equiv.arrowCongr (Equiv.refl (B i)) (P i)):=
 zr (zm (zm (zm zk g) h) q)
lemma qfH{I U:oI.{0}}{n:nF ℕ}{j:ShelfModel.Stage}{A B:Sample->Type}{N:Sample->ℕ}(h:Rep j I A)(g:Rep j U B)(k:Rep j n N):
  Rep j (FieldPatch n I U) (λi=>Fin (N i)×A i ↪ B i):=
 zt (zm (zm zk (rep_prod (rep_hfin k) h)) g)
lemma qfL{I U D R T:oI.{0}}[HFinite I][HFinite U][HFinite D][HFinite R][HFinite T]{m bits n:nF ℕ}(z:FieldPatch m I U)(a:hcard T=2^bits)(w:hcard D*(hcard D*(hcard R*m))<=n)(b:(hcard U*hcard R+bits)*hcard D*hcard D<=n):
   ∃Z:oI.{0},HFinite Z/\Nonempty Z /\ ∃e:
    HEquiv (Lane I n) (ProdObj (Arr D (Arr D (ProdObj (Tape U R) T))) Z),
    ∀p x,ifst (e (relay p x)) =
     every D (every D (qf5 T (align (echo z p)))) (ifst (e x)):=by
 have i:IsHFinite I:=(inferInstance:HFinite I).out
 have u:IsHFinite U:=(inferInstance:HFinite U).out
 have d:IsHFinite D:=(inferInstance:HFinite D).out
 have r:IsHFinite R:=(inferInstance:HFinite R).out
 have t:IsHFinite T:=(inferInstance:HFinite T).out
 suffices v:IsHFinite I->IsHFinite U->IsHFinite D->IsHFinite R->IsHFinite T →
    hcard T=2^bits->hcard D*(hcard D*(hcard R*m))<=n →
    (hcard U*hcard R+bits)*hcard D*hcard D<=n →
    ∃Z:oI.{0},HFinite Z/\Nonempty Z /\ ∃e:
     HEquiv (Lane I n) (ProdObj (Arr D (Arr D (ProdObj (Tape U R) T))) Z),
     ∀p x,ifst (e (relay p x)) =
      every D (every D (qf5 T (align (echo z p)))) (ifst (e x)) from v i u d r t a w b
 refine zc λ _=>zx I (zs Type) λA ia=>zx U (zs Type) λB ib=>
   zx D (zs Type) λC ic=>zx R (zs Type) λW iw=>zx T (zs Type) λH ih=>
   zx n (zs ℕ) λN hn=>zx m (zs ℕ) λM hm=>zx bits (zs ℕ) λL hl=>
   zd z (qfH ia ib hm) λs Z hz=>zb ?_
 have ha:=ia.reidx s
 have hb:=ib.reidx s
 have hc:=ic.reidx s
 have hw:=iw.reidx s
 have hh:=ih.reidx s
 have hM:=hm.reidx s
 have hL:=hl.reidx s
 have hN:=hn.reidx s
 have hx:=TQ hw (TQ hb (zs Bool))
 have hy:=rep_prod hx hh
 have he:=TQ hc hy
 have c:=rep_hcard hc
 have r:=rep_hcard hw
 refine zf (zh (rep_finite ha) (zh (rep_finite hb) (zh (rep_finite hc) (zh (rep_finite hw)
   (zh (rep_finite hh) (zh (ze (rep_hcard hh) (ppow (zs (2:ℕ)) hL))
    (zh (ple (pm c (pm c (pm r hM))) hN)
     (zh (ple (pm (pm (pa (pm (rep_hcard hb) r) hL) c) c) hN)
      (qfT ha (TQ hc he) hN _
       (λj p=>Equiv.arrowCongr (Equiv.refl (C (s j))) (Equiv.arrowCongr (Equiv.refl (C (s j)))
        (Equiv.prodCongr (Equiv.arrowCongr (Equiv.refl (W (s j))) (Local.echo (Z j) p)) (Equiv.refl (H (s j)))))) ?_))))))))) ?_
 · intro v p P hp
   have l:=hc.reidx v
   exact qe6 (he.reidx v) l (qe6 (hy.reidx v) l (qf6 (hx.reidx v) (hh.reidx v)
    (rep_align (hb.reidx v) (hw.reidx v)
     (qe3 (ha.reidx v) (hb.reidx v) (hM.reidx v) (hz.reidx v) hp))))
 · intro j i u d r t a w b
   apply Display.roll _ _ w b
   apply Display.array;apply Display.array
   exact((display_echo _).array _).noise _ _ a
end
variable[Cloudy (Samples (Tape Dot R))]
lemma sample(G:sC)[Deep G](row:(hcard R:(nF ℝ))<=rowCap)(small:accuracy.Mod (hcard I))(k:Seats I):
  Nonempty (Sampling (λp=>
    every (tilt G).Col (every (tilt G).Col (LV (R:=R) k p)))):=by
 let D:=(tilt G).Col
 have d:pound.Mod (hcard D):=col
 have w:hcard D*(hcard D*(hcard R*J))<=lanes:=by
  apply(dbJ (α:=ℝ)).mp
  rw[UQ,UQ,UQ]
  apply qMi
  exact d.mul (d.mul ((Vm row).mul (poundQ (by decide:505000000<=509999999))))
 have b:(hcard Dot*hcard R+YG)*hcard D*hcard D<=lanes:=by
  apply(dbJ (α:=ℝ)).mp
  rw[UQ,UQ,G8,UQ,dej,ddo,
    dej,card_bit_cast,ddo]
  apply qMi
  have h:=(poundQ (by decide:509700000<=509999999)).mul
    (dc6 (Z5 _) poundN)
  exact(((h.mul (Vm row)).add zlA).mul d).mul d
 let Ω:=(Arr D ((Arr D (Samples (Tape Dot R)))))
 obtain⟨Z,f,n,e,h⟩:=qfL (D:=D) (R:=R) (place k) zlz w b
 exact ztN small e h
end RankCircuits.XTR.Player
end
namespace RankCircuits.XTR
section
open Player NSA HX Growth Dither ScaleSeq
lemma Fields.output{G H:sC}{κ:HX.Sig G}{μ:HX.Sig H}{C:HX G κ}{B:HX H μ}{O:C.Obj}{P:Recipient B}(f:Fields O P):Output P:=by
 have:Deep G:=⟨f.coarse⟩
 have:Deep H:=⟨le_trans f.coarse f.fine⟩
 intro I finite small m fee
 obtain⟨k,oX⟩:=seat small
 obtain⟨menu,script⟩:=compile small m fee
 have size:locTier.Mod (HFinset.card menu):=by
  have h:=(dbJ (α:=ℝ)).mpr script.size
  rw[G8,QW] at h
  exact((cost small).add locTier.mod_one).of_between (U5 _) h
 have dotMod:locTier.Mod (hcard Dot):=by
  rw[dej,ddo,dej,card_bit_cast,ddo]
  exact(progQ (by decide:509700000<=509999900)).mul
    (dc6 (Z5 _) (progQ (by decide:506000000<=509999900)))
 obtain⟨V,R,fr,X,stack,row,X8⟩:=f.produces Dot dotMod menu size
 have pos:0<V.dim:=V.dim_nonneg.lt_of_ne (by
  intro e
  have h:=X8.large
  rw[<-e,T1] at h
  exact h (ddX _))
 have:=(qWz row).test
 have:=weather row
 obtain⟨z,key⟩:=farm (pos:=pos) X8
 obtain⟨d,base,box⟩:=z.seed
 obtain⟨roll⟩:=sample G row small k
 have big:Much (peak G) ((tilt G).B⁻¹) z.tray.share:=by
  rw[z.share,zH4]
  have s:Grow (B3 G) (peak G) 1:=(Stock.KV G).expand
    (N4 G (by decide:509100000<=509400000))
  have gap:=((l9 G (by decide:509400000<509800000)).lower
    (J6 _)).shrink s
  have c:Much (peak G) (B3 G*(G.res (Q 509800000))⁻¹) 1:=by
    have k:=gap.mul_cancel_right (inv_ne_zero gap.nonzero)
    rwa [mul_inv_cancel₀ gap.nonzero] at k
  have h:=c.mul_cancel_right (inv_ne_zero (WA G).ne')
  rwa [mul_right_comm,mul_inv_cancel₀ (WA G).ne',dbr,dbr] at h
 exact qAH f ⟨stack,X8.large⟩ oX z.packed big
  box (z.zi7 base) (z.marked base key script small k) roll
end
end OAI.NumberTheory.RankCircuits.XTR
end
noncomputable section
open OAI.NumberTheory.RankCircuits renaming Growth.AlmostLE-> lE,HX.Hom-> hH,HX.Obj.prod-> hO
namespace OAI.NumberTheory
section
open RankCircuits.NSA Pin21
namespace RankCircuits.Square
open NSA Growth HX HX.Obj SaleRow
namespace Plates
variable(z:Plates true){X Y Z A:z.C.Obj}
def charge(f:(hH X Z))(S:Z.Sub):=
 z.height (f.preimage S).zone-z.height X.num
lemma charge_spell{f:(hH X Z)}{g:(hH Y Z)}{i:(hH X Y)}(p:Spell i)(e:g.comp i=f)(r:f.Surjective)(S:Z.Sub):
  z.charge f S<=z.charge g S:=by
 have h:=z.uH p e (le_top (a:=S)) (r.image_preimage ⊤);rw[Hom.preimage_top,Hom.preimage_top,inf_top_eq] at h;exact h
lemma qm4{f:(hH X Z)}{g:(hH Y Z)}{i:(hH X Y)}(p:Spell i)(e:g.comp i=f)(r:f.Surjective){S L:Z.Sub}(h:S<=L)(U:Z.Sub):
  z.height (g.preimage L).zone-z.height (g.preimage U).zone ≤
   z.height (f.preimage L).zone-z.height (f.preimage U).zone +
   (z.charge g S-z.charge f S):=by
 have a:=z.uH p e h (r.image_preimage L);have b:=z.charge_spell p e r U;rw[inf_eq_left.mpr (f.preimage_mono h)] at a;unfold charge at *;linarith
lemma qRs{f:(hH X Z)}{g:(hH Y Z)}{i:(hH X Y)}(p:Spell i)(e:g.comp i=f)(r:f.Surjective)(a:(hH A Z))(S:Z.Sub):
  z.charge (a.copair g) S-z.charge g S<=z.charge (a.copair f) S-z.charge f S:=by
 let j:=(Hom.fst A X).pair (i.comp (Hom.snd ..));let K:=(a.copair f).preimage S;let L:=(⊥ : A.Sub).prod (g.preimage S)
 have l:K⊓j.preimage L=(⊥ : A.Sub).prod (f.preimage S):=by
  apply HX.Obj.Sub.ext;intro x;simp[j,K,L,<-e]
  by_cases h:x.fst=0 <;> simp[h]
 have k:j.image K⊔L=(a.copair g).preimage S:=by
  refine UJ (sup_le ?_ ?_) ?_
  · rw[C9,<-L9]
    have s:(a.copair g).comp j=a.copair f:=by
     apply HX.Hom.ext;intro q;simp[j,<-e]
    rw[s]
  · intro _ x hx
    simp[L] at hx;simpa[hx.1] using hx.2
  · intro _ x hx
    obtain⟨y,t⟩:=r (g x.snd);have m:((K).contains (x.fst.pair y)):=by simpa[K,t] using hx
    refine Sub.mem_sup.mpr ⟨_,j.mem_image_of_mem m,x-j (x.fst.pair y), ?_,by abel⟩
    have h:g (i y)=g x.snd:=by rwa[<-Hom.comp_apply,e]
    simp[L,j,h]
 have h:=z.zB7 (show Spell j from .pair (.fst ..) (.comp p (.snd ..))) K L
 have ph{w v} (u:z.C.Zone w) (v':z.C.Zone v):
    z.height (u.prod v')=z.height u+z.height v':=z.Q.ht_prod ..
 rw[l,k] at h
 change z.height (((⊥ : A.Sub).zone).prod _)+_ ≤
  z.height ((a.copair f).preimage S).zone+z.height (((⊥ : A.Sub).zone).prod _) at h
 rw[ph,ph] at h;unfold charge
 rw[show((hO A X)).num=A.num.prod X.num from rfl,
  show((hO A Y)).num=A.num.prod Y.num from rfl,ph,ph]
 linarith
variable{f:(hH X Z)}
lemma zJo(r:f.Surjective)(b:(hH Y Z)):
  (b.copair f).Surjective:=by
 intro _ x;obtain⟨y,h⟩:=r x;exact⟨El.pair 0 y,by simp[h]⟩
def increment(f:(hH X Z))(S:Z.Sub)(a:(hH A Z)):=
 z.charge (a.copair f) S-z.charge f S
lemma qJt(r:f.Surjective)(S:Z.Sub)(a:(hH A Z))(b:(hH Y Z)):
  z.increment f S (a.copair b)<=z.increment f S a+z.increment f S b:=by
 have d:=z.qRs (g:=b.copair f)
  (.pair (.zero X Y) (.id _)) (by apply HX.Hom.ext;intro h;simp) r a S
 have i:z.charge ((a.copair b).copair f) S<=z.charge (a.copair (b.copair f)) S:=
  z.charge_spell
   (.pair (.comp (.fst ..) (.fst ..))
    (.pair (.comp (.snd ..) (.fst ..)) (.snd ..)))
   (by apply HX.Hom.ext;intro h;simp[ddv]) (z.zJo r _) S
 unfold increment;linarith
open ScaleSeq
lemma qJv{n}(r:f.Surjective)(S:Z.Sub)(a:Fin (n+1)->((hH A Z)))(h:∀i,(lE (Ej 12) ((z.increment f S (a i)).val) 0)):
   (lE (Ej 12) ((z.increment f S (stripe a)).val) 0):=by
 induction n with
 | zero=>exact h 0
 | succ _ ih=>
   let b:=stripe (λi=>a i.succ);have h':(lE (Ej 12) ((z.increment f S b).val) 0):=ih _ (λi=>h i.succ);change(lE (Ej 12) ((z.increment f S ((a 0).copair b)).val) 0);have k:=(h 0).add h';rw[zero_add] at k;exact(W5 (daJ.mpr (z.qJt r S (a 0) b))).trans k
end RankCircuits.Square.Plates
end
end OAI.NumberTheory
end
noncomputable section
open OAI.NumberTheory.RankCircuits renaming Growth.AlmostLE-> lE,HX.Hom-> hH,NSA.Scale-> sC,NSA.fixed-> nF
namespace OAI.NumberTheory.RankCircuits
open RankCircuits.NSA Pin21
namespace Square
open NSA Growth HX HX.Obj
section
open ScaleSeq
open SaleRow
variable{n:ℕ}
namespace Plates
variable(z:Plates true)
lemma zO2{w}{U:z.C.Zone w}(h:z.height U=0)(n:ℕ):
   z.height (zips U n)=0:=by
 induction n with
 | zero=>exact h
 | succ n ih=>
   calc
     _=z.height U+z.height (zips U n):=z.Q.ht_prod ..
     _=0:=by rw[h,ih,add_zero]
variable[Rooted z][z.G.Small Quota]{c:Quote}{f:z.Cart}
lemma qJu(hs:z.Live c.s)(hy:z.Wide c.y){i:Quota}(e:f i=0)(A):
  z.increment (z.N7 c f) (z.restrict ⊥ c.s.mu) (z.column c.s c.x A) ≤
   z.costCart c (z.replace f i A) ⊥ - z.costCart c f ⊥ := by
 have sur:=z.zJo (z.yT _ f hs hy) (z.column c.s c.x A);let g:=z.replace f i A
 have on:(z.N7 c g).comp
   ((Hom.single _ i).pair 0)=z.column c.s c.x A:=by
  have k:=z.qxg c (z.replace f i A) i;rw[z.zpA] at k;apply HX.Hom.ext;intro x;simpa[g,row,toll,column] using Hom.congr k (x.pair 0)
 have h:=z.qxh hs e A
 have k:=z.charge_spell (g:=z.N7 c g)
  (.add (.comp (.pair (.single _ i (hA:=T4 λJ _ _=>C4 (z.V c.x) J)) (.zero ..)) (.fst ..))
   (.comp (zhb _ _ i) (.snd ..)))
  (by apply HX.Hom.ext;intro x;simp[<-on,<-h,g]) sur (z.restrict ⊥ c.s.mu)
 refine(sub_le_sub k (le_refl (z.charge (z.N7 c f) (z.restrict ⊥ c.s.mu)))).trans ?_;rw[charge,charge,sub_sub_sub_cancel_right];exact AY
def Cf(c:Quote)(f:z.Cart)(A:Fin (n+1)->z.branch):=
 z.increment (z.N7 c f) (z.restrict ⊥ c.s.mu) (stripe (λi=>z.column c.s c.x (A i)))
lemma qJs(hs:z.Live c.s)(hy:z.Wide c.y)(sat:z.Saturated c f){A:Fin (n+1)->z.branch}(a:∀i,z.Buys c (A i)):
  (lE (Ej 12) ((z.Cf c f A).val) 0):=by
 obtain⟨_,j,e,k⟩:=sat;refine z.qJv (z.yT _ _ hs hy) _ _ ?_;intro i;have d:=daJ.mpr (z.qJu hs hy e (A i));rw[da7] at d;exact(k _ (a i)).balance (by rw[sub_zero];exact d)
end Plates
namespace Span
variable{z:Plates true}(b:Span z)
def lO(c:Quote)(A:Fin (n+1)->z.branch):=
 (z.rowN c.s c.x c.y A).preimage (z.restrict b.L c.s.mu) ⊓
  (cut n (z.restrict b.U c.x)).prod (z.restrict b.U c.y)
variable[Rooted z][z.G.Small Quota]{c:Quote}{A:Fin (n+1)->z.branch}
lemma qHt(hs:z.Live c.s)(hx:z.Width c.x)(hy:z.Wide c.y)(f:z.Cart)(a:∀i,z.CheapB (A i)):
  z.height (b.lO c A).zone ≤
   z.costCart c f b.L-z.costCart c f b.U+z.Cf c f A:=by
 let g:=(SaleRow.stripe (λi=>z.column c.s c.x (A i))).copair (z.N7 c f)
 refine le_trans ?_ (z.qm4 (g:=g)
  (.pair (.zero ..) (.id _)) (by apply HX.Hom.ext;intro x;simp[g])
  (z.yT _ _ hs hy) (z.zqe bot_le _) _)
 let B:=(cut n (z.restrict b.U c.x)).prod (z.restrict b.U c.y)
 have h:(z.rowN c.s c.x c.y A).image B=z.restrict b.U c.s.mu:=by
  refine both_inside (qpq _ ?_) (b.syncU.qyu hs hy.width (W5 (hs.lt.le.trans hy.2)));intro i;rw[G6];intro x m;rw[Plates.column,Hom.neg_apply,Hom.comp_apply]
  exact Sub.neg_mem _ (Hom.map_mem (b.syncU.br hs (a i))
   (Hom.map_mem (b.syncU.ev hs hx) m))
 have d:z.height B.zone=0:=
  (z.Q.ht_prod _ _).trans ((congrArg₂ (· + ·) (z.zO2 (b.syncU.iJ _) n)
   (b.syncU.iJ _)).trans (add_zero _))
 have k:=z.uH (g:=g)
  (.pair (.fst ..) (.pair (.zero ..) (.snd ..)))
  (by apply HX.Hom.ext;intro x;simp[g,Plates.rowN,Plates.N7,Plates.emitCols])
  (z.zqe b.le _) h
 rw[d,sub_zero] at k;exact k
lemma qjj(x y m v k:nF ℝ)(hp:0<=k*v)(hq:0<=m*y):
  (x-m)*y+50*(k/100*v)<=x*y+k*v:=by
 rw[sub_mul];linarith only[hp,hq]
lemma qjH{g x y a d v w b:nF ℝ}(p:lE g x y)(q:lE g (a+d) (b+0))(t:v<=x+a+d)(u:b+y<=w):lE g v w:=
 p.absorb q (by linarith only[t,u])
set_option maxHeartbeats 550000 in
lemma qHu(hc:z.Client c)(pos:0<b.amount)(big:(Grow (Ej 12) 1 b.amount.val))(paid:b.Paid c)(a:∀i,z.Buys c (A i)){v:z.G.R}(h:v<=z.height (b.lO c A).zone):
  (lE (Slack 600000000) ((v/b.amount).val) (z.limit c)):=by
 let f:=paid.choose;have l:z.Saturated c f:=paid.choose_spec.1;have p:lE (Slack 600000000) ((b.gain c f/b.amount).val) (50*z.target c):=paid.choose_spec.2;have m:=(Rooted.mesh (z:=z)).law;have x:=(m.width Rooted.roomy hc).1;have y:=(m.width Rooted.roomy hc).2;have g:=h.trans (b.qHt hc.1 x.width y f (λi=>m.cheap Rooted.roomy hc (a i)))
 have u:v/b.amount<=b.gain c f/b.amount+z.G.res c.floor +
   z.Cf c f A/b.amount:=by
  rw[gain,sub_div,mul_div_cancel_right₀ _ pos.ne',sub_add_cancel,<-add_div];exact LY g pos.le
 have r:c.floor+50*z.target c<=z.limit c:=
  qjj _ _ _ _ _ (TZ (daM.trans z.bound_K0.1) c.s.self_pos.le)
   (TZ c.s.mu_pos.le c.s.nu_pos.le)
 have q:=daJ.mpr pos.le;rw[T1] at q
 have k:=AlmostLE.mul_right_nonneg (z:=b.amount.val⁻¹)
  (Plates.qJs (z:=z) (f:=f) (A:=A) hc.1 y l a)
  (inv_nonneg.mpr q) (Grow.invBound big)
 have floor:=(Yl (z:=z) hc).1.symm.le;have j:=(floor.add k).shrink (Zl 600000000);have t:=daJ.mpr u;simp only[dbX,E3] at t ⊢;simp only[JJ] at t p ⊢;rw[zero_mul] at j;exact qjH p j t r
end Span
end
namespace SaleRow
variable{G:sC}{κ:Sig G}{C:HX G κ}{X X' Y Y':C.Obj}
def path(r:Trace X X'):(n:ℕ)->Trace (tuple n X) (tuple n X')
 | 0=>r
 | n+1=>couple r (path r n)
lemma anchored{N D:C.Zone X.wire}{e:D<=N}{r:Trace X (sheetObj X e)}{L U}(h:Anchor r L U)(n):
   Anchor (path r n) (cut n L) (cut n U):=by
 induction n with
 | zero=>exact h
 | succ _ ih=>exact h.prod ih
lemma zEL{r:Trace X X'}{s:Trace Y Y'}{n:ℕ}{f:Fin (n+1)->((hH X Y))}{g:Fin (n+1)->((hH X' Y'))}(h:∀i,Sends r s (f i) (g i)):
   Sends (path r n) s (stripe f) (stripe g):=by
 induction n with
 | zero=>exact h 0
 | succ _ ih=>exact(h 0).copair (ih (λi=>h i.succ))
end SaleRow
namespace Span
open SaleRow
variable{z:Plates true}[Rooted z](b:Span z){n:ℕ}
lemma zLI{c:Quote}(hs:b.paper.Live c.s)(hx:b.paper.Wide c.x)(hy:b.paper.Wide c.y){A:Fin (n+1)->z.branch}(a:∀i,b.paper.CheapB (A i)):
  z.height (b.paper.MMN c.s c.x c.y A)<=z.height (b.lO c A).zone:=by
 have e:Sends (couple (path (b.rx c.x) n) (b.rx c.y)) (b.rx c.s.mu)
   (z.rowN c.s c.x c.y A) (b.paper.rowN c.s c.x c.y A):=by
  unfold Plates.rowN;refine(zEL ?_).copair (b.W7 hs hy.width);exact λi=>((b.O6 hs (a i)).comp (b.W7 hs hx.width)).neg
 erw [Plates.MMN,e.zhQ (b.fx (b.slim hs.mu)),
  ((anchored (b.ax (b.slim hx.width)) n).prod (b.ax (b.slim hy.width))).down_zone,inf_comm]
 let D:=(zips b.L n).prod b.L;change z.height ((b.lO c A).zone⊔D)<=_;have i:=z.Q.ht_whereIn_plain (b.lO c A).zone (Knobs.id _) D
 have d:z.Q.ht D=0:=
  (z.Q.ht_prod _ _).trans ((congrArg₂ (· + ·) (z.zO2 b.syncL.ht n)
   b.syncL.ht).trans (add_zero _))
 erw [Zone.image_knob_id,d,add_zero] at i
 exact le_trans (JU (z.Q.ht_nonneg _)) i
lemma zti[z.G.Small Quota]{q}(m:b.Mint q):MeshSaleN b.paper n q:=by
 intro j c hx hy A a;have d:b.paper.Client c:=m.quoted j
 exact b.qHu (m.quoted j) m.pos m.big (m.paid j) a
  (b.zLI d.1 hx hy (λi=>(a i).cheap d hy))
end RankCircuits.Square.Span
end OAI.NumberTheory
end
