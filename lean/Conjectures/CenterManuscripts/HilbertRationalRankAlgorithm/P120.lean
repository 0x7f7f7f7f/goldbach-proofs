import Conjectures.CenterManuscripts.HilbertRationalRankAlgorithm.P115
import Conjectures.CenterManuscripts.HilbertRationalRankAlgorithm.P116
import Conjectures.CenterManuscripts.HilbertRationalRankAlgorithm.P118
/- SPDX-License-Identifier: Apache-2.0
Modified for this proof from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2,
CGandGameEngineLearner/goldbach-proofs@e1d01966a06688ad52742408695dc1c57c922722
and cadamcat/tate-shafarevich-finiteness-lean4@7f684fc5d47bc2c0db67b59a84d9485c237994bf.
https://www.apache.org/licenses/LICENSE-2.0 -/
noncomputable section
namespace OAI.NumberTheory.RFS
namespace Cross.Run
open Conjectures.Bsd.SeedC03.HeckeWeil.AR OAI.NumberTheory.RankCircuits Stage Stage.Obj Function
variable {D:Script} [TapeTheory] [FlagTheory.{1}]
 {S:FinSum D} {p q:Nat.Primes} {R:S.Dose p} {s:S.menu} {d:ℝ}
 (r:Run R s q d)
variable {M:(S.slot s).obj.Cut}
private lemma split_price (h:r.Ready M) (j k) :
  (r.path.slot j).price (r.slide M k) =
   (R.can s s.val.width).price (r.slide M k) +
   (r.time j - s.val.width)*(s.val.rate*len (r.slide M k)) :=
 (S.slot s).price_width_modify (h.cal k) (h.good k) _ _ _ (S.bases_fin R.hist s)
private lemma split_balance (h:r.Ready M) :
  r.path.balance (r.slide M) =
   ((R.can s s.val.width).price (r.slide M 0) -
    (R.can s s.val.width).price (r.slide M (.last _))) +
   s.val.rate * ∑ i:Fin r.grid.n,(r.time i.castSucc - s.val.width) *
    (len (r.slide M i.castSucc) - len (r.slide M i.succ)):=by
 rw [Sweep.balance, <- sum_steps (λj=>(R.can s s.val.width).price (r.slide M j)),
   Finset.mul_sum, <- Finset.sum_add_distrib]
 refine Finset.sum_congr rfl λi _ => ?_
 rw [r.split_price h,r.split_price h]
 ring
variable [BasicPriceTheory]
lemma balance_le (h:r.Ready M) :
  r.path.balance (r.slide M)<=R.cost s M+s.val.nu*d:=by
 have len_q:len (R.quoteOn s)=s.val.width*len R.price :=
  (S.embed_realize s).toGrade.len_push _
 have rate_slot:rate (F (S.slot s).obj.Cut)=s.val.width :=
  (rate_F _).trans (S.slot_vol _)
 have moment:=r.mask_moment s.val.width_pos r.cap_quote M
 rw [len_q,rate_slot] at moment
 rw [r.split_balance h,r.slide_zero,r.slide_last,
  (R.can s _).price_top,r.facts.top, <- s.val.rate_mul]
 refine (add_le_add le_rfl (mul_le_mul_of_nonneg_left moment s.val.rate_pos.le)).trans_eq ?_
 rw [FinSum.Dose.cost,indic]
 ring
omit [BasicPriceTheory] in
lemma height :
  (∫ t, -(S.V d).price (cut (r.flag M) t))/d = ∑ i, -(S.V d).price (r.output M i):=by
 let f:=λX => -(S.V d).price X
 have fb:f ⊥ = 0:=neg_eq_zero.mpr (S.V d).price_bot
 have ft:f ⊤ = 0:=neg_eq_zero.mpr (S.neutral d).mass
 rw [← spread_eq_integral ft (r.flag M),(r.data M).spread_eq fb ft,
  mul_div_cancel_left₀ _ r.pos.ne']
lemma budget (h:r.Ready M) {P} (hP:0<=P) :
  (∫ t, -(S.V d).price (cut (r.flag M) t))/d +
   (∑ u∈@Finset.univ (FinEmb D.K p) (NumberField.Embeddings.instFintypeRingHom D.K (Cp p)),r.path.charge M (r.slide M) ⟨p,u⟩ hP)/(2*D.g) ≤
   R.cost s M+s.val.nu*d:=by
 have b:=(h.ok.budget (D.fiber p) hP (by
  rintro ⟨l,u⟩ hul j
  have e:l=p:=(D.mem_fiber ..).mp hul
  subst l
  exact r.stable_trace (h.cal j).stable u hP)).trans (r.balance_le h)
 rw [D.sum_fiber] at b
 rw [r.height,Finset.sum_div]
 refine le_trans (add_le_add le_rfl (Finset.sum_le_sum λu _ => ?_)) b
 rw [Script.wt,div_mul_eq_div_div,div_eq_inv_mul _ D.g]
end Run
end OAI.NumberTheory.RFS.Cross
end
noncomputable section
open OAI.NumberTheory.RankCircuits renaming NSA.fixed-> ND
namespace OAI.NumberTheory.EllipticRank
namespace Geo
open RankCircuits.NSA.Pin21 RankCircuits NSA Growth HX HX.Obj Housing NSA.Lift
open scoped Classical
variable{G:Scale}{kx:Sig G}{C:HX G kx}
namespace Console
variable{p:(ND Stage)}{V:C.Obj}(a:Console p V)
section
open FW Hue
set_option maxHeartbeats 220000 in
set_option maxRecDepth 4096 in
private lemma qyb {P Q R:Window p} (e:(pred (ad (ad (ad (ad start p) P) Q) R) (λ(ρ:(ρ:(ρ:(ρ:(_:Unit)×Stage)×Scope ρ.2)×Scope ρ.1.2)×Scope ρ.1.1.2)=>∀ (i:Slot ρ.1.1.1.2),ρ.1.1.2 i -> ¬ρ.1.2 i->ρ.2 i))) :
   a.view P⊓(a.proj Q).ker<=a.view R:=by
 rw [← a.view_not (Q:=(by refine (im (ad (ad start p) Q) _).pick ?_;exact (λρ i=>¬ρ.2 i))) (by (refine (ask (ad (ad start p) Q) _).use ?_;rintro ⟨⟨_,p⟩,Q⟩);intro;rfl),
   <- a.view_inf (R:=(by refine (im (ad (ad (ad start p) P) Q) _).pick ?_;exact (λρ i=>ρ.1.2 i /\ ¬ρ.2 i))) (by (refine (ask (ad (ad (ad start p) P) Q) _).use ?_;rintro ⟨⟨⟨_,p⟩,P⟩,Q⟩);intro;rfl)]
 apply a.view_mono
 (revert e;refine(ask (ad (ad (ad (ad start p) P) Q) R) _).use ?_;rintro⟨⟨⟨⟨_,p⟩,P⟩,Q⟩,R⟩ e);exact λi h=>e i h.1 h.2
set_option maxHeartbeats 220000 in
set_option maxRecDepth 4096 in
def trail(f:Steps p):Window p:=(by refine(im (ad (ad start p) f) _).pick ?_;exact(λρ=>Step.tail ρ.2))
set_option maxHeartbeats 220000 in
set_option maxRecDepth 4096 in
abbrev iZ(p:(ND Stage)):=HFin (by refine(im (ad start p) _).pick ?_;exact λρ=>ρ.2.n^130)
set_option maxHeartbeats 220000 in
set_option maxRecDepth 4096 in
private def No {q:Stage} (s:Board q) (i:Fin q.pack) (k:ℕ):Switch q :=
 if h:Pending s red then Step.toss ⟨s,red,h⟩ (by decide:red≠blue) i k
 else Step.toss (p:=q) ⟨Board.one q red default,red,by simp [Pending,Board.one,q.full_pos]⟩
   (by decide:red≠blue) i k
private lemma qL {q:Stage} {s:Board q} (hr:Pending s red) (i:Fin q.pack) (k:ℕ) :
  No s i k=Step.toss ⟨s,red,hr⟩ (by decide:red≠blue) i k :=
 dite_eq_left hr
def yH {s:Scene p} (_hr:s.Pending (std red)) (i:iZ p) (k:ND ℕ):Ferries p :=
 (by refine (im (ad (ad (ad (ad start p) s) i) k) _).pick ?_;
     exact λρ=>No ρ.1.1.2 ρ.1.2 ρ.2)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 610000 in
private lemma qNR {s:Scene p} (hr:s.Pending (std red)) :
 Legal (λ(i:iZ p) (k:ND ℕ)=>a.liftS (yH hr i k)):=by
 let E:=ad (ad start p) s
 let A:=im E (iZ p)
 let B:=im E (ND ℕ)
 let D:=im E (obj (ad start p) (λρ=>Switch ρ.2))
 have h:=qNK A B D (λt i k=>No t.2 i k)
 exact T4 λ _ _ hi=>A4 λJ e _ hk =>
  a.legal_liftS.map (B1 (h.map (hi.reindex e)) hk)
variable[Track p G]
set_option maxHeartbeats 610000 in
set_option maxRecDepth 4096 in
def supply {r} (h:a.SA r) (s:Scene p) (hr:s.Pending (std red))
  (hb:(pred (ad (ad start p) s) (λ(ρ:(ρ:(_:Unit)×Stage)×Board ρ.2)=>ρ.2.n blue=0))):Pack (a.Tt r) s where
 toss i k:=a.liftS (yH hr i k)
 read i:=a.backS (yH hr i 0)
 clip:=a.proj (trail (move hr))
 legal_toss:=a.qNR hr
 keeps i:=by
  apply le_trans (Hom.image_le_range ..)
  apply a.lift_range
  unfold yH
  (revert hr;refine (ask (ad (ad (ad start p) s) i) _).use ?_;rintro ⟨⟨⟨_,p⟩,s⟩,i⟩ hr)
  dsimp only at hr ⊢
  have hr₀:Pending s red:=hr
  erw [qL hr₀ i 0]
  exact Step.zJh ⟨s,red,hr⟩ (by decide:red≠blue) i
 recover i:=a.back_lift _ (by
  unfold yH move
  (revert hr;refine (ask (ad (ad (ad start p) s) i) _).use ?_;rintro ⟨⟨⟨_,p⟩,s⟩,i⟩ hr)
  dsimp only at hr ⊢
  have hr₀:Pending s red:=hr
  rw [wB hr];erw [qL hr₀ i 0]
  exact Step.zJj ⟨s,red,hr⟩ (by decide:red≠blue) i)
 separates i j ne:=by
  apply a.separates
  unfold yH
  (revert hr ne;refine (ask (ad (ad (ad (ad start p) s) i) j) _).use ?_;rintro ⟨⟨⟨⟨_,p⟩,s⟩,i⟩,j⟩ hr ne)
  dsimp only at hr ⊢
  have hr₀:Pending s red:=hr
  erw [qL hr₀ i 0,qL hr₀ j 0]
  exact λx hx hz=>ne (Step.zJk ⟨s,red,hr⟩ (by decide:red≠blue) _ _ x hx hz)
 miss:=by
  change (a.store s⊓(a.march r s _).ker⊓_).dim<=toll p G
  rw [a.rE r _ _ hr]
  refine le_trans (Sub.dim_mono ?_) (SA.single a h (move hr))
  refine le_inf ?_ (inf_le_left.trans inf_le_right)
  refine le_trans (inf_le_inf_right _ inf_le_left) ?_
  apply a.qyb
  unfold move
  (revert hr;refine (ask (ad (ad start p) s) _).use ?_;rintro ⟨⟨_,p⟩,s⟩ hr)
  dsimp only at hr ⊢; rw [wB hr]
  exact Step.qY8 ⟨s,red,hr⟩
 natural i k hk:=by
  have next:(s.push (std blue) k).Pending (std blue):=by
   (revert hk hb;refine (ask (ad (ad (ad start k) p) s) _).use ?_;rintro ⟨⟨⟨_,k⟩,p⟩,s⟩ hb hk)
   dsimp only at hb ⊢; rw [Board.push_on,hb,zero_add]
   exact (dcB ..).trans_lt hk
  intro f
  have eq:f=a.run r (move next):=a.rE r _ _ next
  rw [eq]
  apply a.swap
  clear eq
  unfold yH move
  (revert hr next;refine (ask (ad (ad (ad (ad (ad start p) s) i) k) r) _).use ?_;rintro ⟨⟨⟨⟨⟨_,p⟩,s⟩,i⟩,k⟩,r⟩ hr next)
  dsimp only at hr ⊢
  dsimp only at next
  have hr₀:Pending s red:=hr
  rw [wB next];erw [qL hr₀ i k,qL hr₀ i (k+1)]
  refine ⟨Recipe.gate ..,Recipe.gate ..,Switch.scalar _,Switch.scalar _,?_⟩
  exact Step.zJi ⟨s,red,hr⟩ (by decide:red≠blue) i k ⟨s.push blue k,blue,next⟩ rfl rfl r
end
variable[track:Track p G]
set_option maxHeartbeats 220000 in
set_option maxRecDepth 4096 in
set_option synthInstance.maxSize 2048 in
def qkx {r} (h:a.SA r):FW.Cube p V where
 toSkeleton:=a.Tt r
 mod_n:=mK p G
 big:=n_large p G
 sep:=a.odd
 signal_pos:=(Track.gap_pos p G 5).trans_le (zp3 p G)
 legal_store:=a.legal_store
 legal_edge:=a.qPu r
 fixed:=a.qUo r
 sends:=a.qUp r
 square:=a.qUq r
 short:=a.short h
 rough:=a.rough
 clear:=a.clear
 fogged:=a.qCo
 pack s hr hb _:=⟨a.supply h s hr hb⟩
include a in
set_option maxHeartbeats 220000 in
set_option maxRecDepth 4096 in
lemma block [(meter p G).Fast] (sam:SAM.Sampling (meter p G) V) :
  ¬ SAM.Port (meter p G) V:=by
 intro h
 obtain ⟨r,g⟩:=a.zFS sam h
 exact(a.qkx g).absurd
end EllipticRank.Geo.Console
end OAI.NumberTheory
end
noncomputable section
open OAI.NumberTheory.RankCircuits renaming NSA.fixed-> ND
namespace OAI.NumberTheory
namespace EllipticRank.Low
section
open RankCircuits.NSA.Pin21 RankCircuits RankCircuits.NSA RankCircuits.Growth RankCircuits.HX RankCircuits.Square
namespace Render
variable{z:Plates false}{ρ:Scope z.toParams}{o:KitParts ρ.drop}(F:Render z ρ o)
private lemma FV{u:ND ℝ}(r:Scope z.toParams)(h:z.d.Mod u):r.L.Mod u:=by
 have dr:z.d<z.r:=by
  by_contra! l
  exact z.gaps_d.2 (X3 z.on_r.2 l)
 exact h.mono (dr.trans (z.on_h.2.trans r.bigger)).le
include F
variable[Pages z]
lemma qFm:FlightPage o.out where
 flies_zero:=by
  intro s p m n
  exact F.flies.mp (@FlightPage.flies_zero false z _ s p m n)
 flies_add:=by
  intro s p m n A B h1 h2
  exact F.flies.mp (@FlightPage.flies_add false z _ s p m n A B (F.flies.mpr h1) (F.flies.mpr h2))
 flies_neg:=by
  intro s p m n A h1
  exact F.flies.mp (@FlightPage.flies_neg false z _ s p m n A (F.flies.mpr h1))
 flies_mul:=by
  intro s p m n o A B h1 h2
  exact F.flies.mp (@FlightPage.flies_mul false z _ s p m n o A B (F.flies.mpr h1) (F.flies.mpr h2))
 flies_res:=by
  intro s t p m n A h1 h2 h3
  exact F.flies.mp (@FlightPage.flies_res false z _ s t p m n A h1 h2 (F.flies.mpr h3))
 flies_ok:=by
  intro s p m n A h1
  exact @FlightPage.flies_ok false z _ s p m n A (F.flies.mpr h1)
 flies_sep:=by
  intro p m n A h1 h2 h3 h4 s
  exact F.flies.mp (@FlightPage.flies_sep false z _ p m n A h1 h2 h3 h4 s)
 flies_coherent:=by
  intro p m n A h1 h2 h3 h4 s
  exact F.flies.mp (@FlightPage.flies_coherent false z _ p m n A h1 h2 h3 h4 s)
 flies_twist:=by
  intro s p m e
  exact F.flies.mp (@FlightPage.flies_twist false z _ s p m e)
 sub_shape:=by
  intro m n h1 h2 s p
  exact F.flies.mp (@FlightPage.sub_shape false z _ m n h1 h2 s p)
 sub_sep:=by
  intro s p
  exact F.flies.mp (@FlightPage.sub_sep false z _ s p)
 sub_ratio:=by
  intro s p
  exact F.flies.mp (@FlightPage.sub_ratio false z _ s p)
lemma qFn(crew:Crew o.out):HotPage o.out where
 free_Y_mass:=by
  intro s p m h1 h2 h3
  refine HH F.tune (@HotPage.free_Y_mass false z _ s p m h1 h2 h3) (Rules.free (F.gentle_Y s p m) (JB _) F.fix_B (F.S6 (F.tune.fix_res ?_)))
  exact FV (z:=z) ρ h1.mu.2
 resY_self:=by
  intro s p m h1 h2 h3
  refine HH F.tune (@HotPage.resY_self false z _ s p m h1 h2 h3) (EH (F.resY s s p m) (Portal.id _))
 resY_comp:=by
  intro s t p m u h1 h2 h3 h4 h5
  refine HH F.tune (@HotPage.resY_comp false z _ s t p m u h1 h2 h3 h4 h5) (EH (Portal.Maps.comp (F.resY t u p m) (F.resY s t p m)) (F.resY s u p m))
 resY_surj_canon:=by
  intro s t p h1 h2 h3
  refine HH F.tune (@HotPage.resY_surj_canon false z _ s t p h1 h2 h3) (Rules.epi (F.resY s t p .canon))
 resY_surj_thick:=by
  intro s t p m h1 h2 h3 h4 h5
  refine HH F.tune (@HotPage.resY_surj_thick false z _ s t p m h1 h2 h3 h4 h5) (Rules.epi (F.resY s t p m))
 resY_ey:=by
  intro s t p x h1 h2 h3 h4
  refine HH F.tune (@HotPage.resY_ey false z _ s t p x h1 h2 h3 h4) (EH (Portal.Maps.comp (F.resY s t p .canon) (F.ey s p x)) (F.ey t p x))
 radY_on:=by
  intro s p m h1 h2 h3
  refine HH F.tune (@HotPage.radY_on false z _ s p m h1 h2 h3) (so (F.Y s p m) (F.radY s p m) (λ I=>B1 (B1 (B1 (o.out.legal_radY I) (C4 s I)) (C4 p I)) (C4 m I)))
 resY_radY:=by
  intro s t p m h1 h2 h3 h4 a
  refine HH F.tune (@HotPage.resY_radY false z _ s t p m h1 h2 h3 h4 a) (EH (Portal.Maps.comp (F.resY s t p m) (F.radY s p m a)) (Portal.Maps.comp (F.radY t p m a) (F.resY s t p m)))
 radY_rank_mass:=by
  intro s p m a b h1 h2 h3 h4
  refine HH F.tune (@HotPage.radY_rank_mass false z _ s p m a b h1 h2 h3 h4) (dds (dc2 (dcA (Portal.Maps.sub (F.radY s p m b) (F.radY s p m a)))) (Tune.Fix.times F.fix_B (F.S6 (F.tune.fix_res ?_))))
  exact FV (z:=z) ρ (Grow.trans (ddf ((s.abs_muOn a b).trans (le_abs_self _))) h1.mu.2)
 ey_surj:=by
  intro s p x h1 h2 h3 h4
  refine HH F.tune (@HotPage.ey_surj false z _ s p x h1 h2 h3 h4) (Rules.epi (F.ey s p x))
 ey_vy:=by
  intro s p x y A h1 h2 h3
  refine HH F.tune (@HotPage.ey_vy false z _ s p x y A h1 h2 (F.pass h3)) (EH (Portal.Maps.comp (F.ey s p y) (F.vy p x y A)) (Portal.Maps.comp (F.fly s p .canon .canon (Params.vertical z.toParams p A)) (F.ey s p x)))
 fly_one:=by
  intro s p m h1 h2 h3
  refine HH F.tune (@HotPage.fly_one false z _ s p m h1 h2 h3) (EH (F.fly s p m m _) (Portal.id _))
 fly_add:=by
  intro s p m n A B h1 h2 h3 h4 h5 h6
  refine HH F.tune (@HotPage.fly_add false z _ s p m n A B h1 h2 h3 h4 (F.flies.mpr h5) (F.flies.mpr h6)) (EH (F.fly s p m n _) (Portal.Maps.add (F.fly s p m n A) (F.fly s p m n B)))
 fly_mul:=by
  intro s p m n o A B h1 h2 h3 h4 h5 h6 h7
  refine HH F.tune (@HotPage.fly_mul false z _ s p m n o A B h1 h2 h3 h4 h5 (F.flies.mpr h6) (F.flies.mpr h7)) (EH (F.fly s p m o _) (Portal.Maps.comp (F.fly s p n o A) (F.fly s p m n B)))
 resY_fly:=by
  intro s t p m n A h1 h2 h3 h4 h5 h6
  refine HH F.tune (@HotPage.resY_fly false z _ s t p m n A h1 h2 h3 h4 h5 (F.flies.mpr h6)) (EH (Portal.Maps.comp (F.resY s t p n) (F.fly s p m n A)) (Portal.Maps.comp (F.fly t p m n A) (F.resY s t p m)))
 radY_fly:=by
  intro s p m n A h1 h2 h3 h4 h5 a
  refine HH F.tune (@HotPage.radY_fly false z _ s p m n A h1 h2 h3 h4 (F.flies.mpr h5) a) (EH (Portal.Maps.comp (F.radY s p n a) (F.fly s p m n A)) (Portal.Maps.comp (F.fly s p m n A) (F.radY s p m a)))
 fly_mask_le:=crew.fly_mask_le
 Y_off:=crew.Y_off
 powY_range_le:=by
  intro s p m e h h1 h2 h3 h4 h5
  refine HH F.tune (@HotPage.powY_range_le false z _ s p m e h h1 h2 h3 (F.mod h4) h5) (dcY (dcA (F.fly s p m m (z.vertical p (z.powMat p e)))) (Portal.Gentle.roll (F.gentle_Y s p m) (JB _) (F.tune.fix_res (a:=h) ?_)))
  all_goals assumption
 le_powY_range:=by
  intro s p m e h h1 h2 h3 h4 h5
  refine HH F.tune (@HotPage.le_powY_range false z _ s p m e h h1 h2 h3 (F.mod h4) h5) (dcY (Portal.Gentle.roll (F.gentle_Y s p m) (JB _) (F.tune.fix_res (a:=h) ?_)) (dcA (F.fly s p m m (z.vertical p (z.powMat p e)))))
  all_goals assumption
 cost_canon:=by
  intro s p h1 h2
  refine HH F.tune (@HotPage.cost_canon false z _ s p h1 h2) (dds (F.cost s p _) F.tune.zero)
 cost_twist_mass:=by
  intro s p m e h1 h2 h3 h4
  refine HH F.tune (@HotPage.cost_twist_mass false z _ s p m e h1 h2 h3 h4) (dds (F.cost s p (Mode.twist m e)) (Tune.Span.sub (F.cost s p m) (F.S6 (F.tune.fix_res ?_))))
  rw[Params.fare_eq]
  exact FV (z:=z) ρ ((h4.mul ((z.log_mod p h2).mono z.gaps_d.1.le)).mul (z.nu29 h1))
 dim_changeY_mass:=by
  intro s p m n h1 h2 h3 h4 h5
  refine HH F.tune (@HotPage.dim_changeY_mass false z _ s p m n h1 h2 h3 h4 (F.flies.mpr h5)) (dds (dc2 (dcA (F.fly s p m n 1))) (Tune.Span.sub (Tune.Fix.times F.fix_B (F.S6 (F.tune.fix_res ?_))) (Tune.Span.sub (F.cost s p n) (F.cost s p m))))
  exact FV (z:=z) ρ h1.mu.2
end Render
end
open RankCircuits RankCircuits.NSA RankCircuits.Growth RankCircuits.HX RankCircuits.Square
namespace Render
variable{z:Plates false}{ρ:Scope z.toParams}{o:KitParts ρ.drop}(F:Render z ρ o)
lemma zdL{u:ND ℝ}(r:Scope z.toParams)(h:z.d.Mod u):r.L.Mod u:=by
 have dr:z.d<z.r:=by
  by_contra! l
  exact z.gaps_d.2 (X3 z.on_r.2 l)
 exact h.mono (dr.trans (z.on_h.2.trans r.bigger)).le
include F
lemma pages [Pages z] (crew:Crew o.out):Pages o.out where
 toSectionPage:=F.qFq crew
 toColdPage:=F.qFj
 toFlightPage:=F.qFm
 toHotPage:=F.qFn crew
 toTrayPage:=F.qFr
 toEdgePage:=F.qFl
 toMaskPage:=F.qFp
 toDigitPage:=F.qFk
 toLensPage:=F.qFo
lemma total(h:Total z):Total o.out where
 ey₂_all s p:=by refine HH F.tune (h.ey₂_all s p) (Rules.epi (F.ey₂ s p (Params.floorWide z.toParams)))
 pour_all {s} hs p m:=by refine HH F.tune (h.pour_all hs p m) (Rules.epi (F.pour s p 0 m))
 lo_all s t p:=by refine HH F.tune (h.lo_all s t p) (Rules.epi (F.lo s t p))
 cost_all s p m:=by
  have H:=h.cost_all s p m
  rw[sq,ddj] at H ⊢
  constructor
  · rw[← zero_sub]
    refine HH F.tune (((zero_sub _).trans_le H.1)) (Rules.span_le (Tune.Span.sub (Tune.zero F.tune) (F.S6 (Tune.Fix.mul F.fix_B F.fix_B))) (F.cost s p m))
  ·refine HH F.tune (H.2) (Rules.span_le (F.cost s p m) (F.S6 (Tune.Fix.mul F.fix_B F.fix_B)))
end Render
end Low
end EllipticRank
end NumberTheory
end OAI
end
noncomputable section
namespace OAI
namespace NumberTheory
namespace EllipticRank
namespace Low
open RankCircuits RankCircuits.NSA RankCircuits.Growth RankCircuits.HX RankCircuits.Square
namespace Render
variable{z:Plates false}{ρ:Scope z.toParams}{o:KitParts ρ.drop}(F:Render z ρ o)
include F
lemma good{g:GridAction z.toSheets}{g':GridAction o.out.toSheets}
  {U u} (h:GoodCut z g U)
  (m:∀ x,(F.V x).Matches (z.restrict U x) (o.out.restrict u x))
  (ht:o.out.height u=0)
  (k:∀ A,u.image (o.out.track A)<=u)
  (l:∀ M,u.image (g'.strut M)<=u):
  GoodCut o.out g' u where
 den_le:=bot_le
 ht:=ht
 track:=k
 strut:=l
 dim_restrict {x} hx:=by
  have H:=h.dim_restrict hx
  rw[WU] at H ⊢
  refine HH F.tune (H) (dds (dc2 (m x)) (Tune.Fix.times (F.tune.fix_res ?_) (dc2 (m 1))))
  exact zdL (z:=z) ρ hx.2
 ev {s x} hs hx:=by refine HH F.tune (h.ev hs hx) (dcY (Portal.Maps.image (F.ev s x) (m x)) (m (Slot.mu s)))
 br {s A} hs hk:=by refine HH F.tune (h.br hs hk) (dcY (Portal.Maps.image (F.br s A) (m (Slot.mu s))) (m (Slot.mu s)))
 ey_image_dim {s p x} hs hp hx:=by
  have H:=h.ey_image_dim hs hp hx
  rw[WU (Sheets.mass _ _)] at H ⊢
  refine HH F.tune (H) (dds (dc2 (Portal.Maps.image (F.ey s p x) (F.middle x p (m x)))) (Tune.Fix.times F.fix_B (Tune.Fix.times (F.tune.fix_res ?_) (dc2 (m 1)))))
  exact zdL (z:=z) ρ hs.mu.2
end EllipticRank.Low.Render
end OAI.NumberTheory
end
noncomputable section
open OAI.NumberTheory.EllipticRank.Forge(qh3 qh4 qh5 qh6)
open OAI.NumberTheory.RankCircuits renaming NSA.IsInternal-> iN,NSA.Legal-> lL,NSA.Obj-> oI,NSA.Scale-> sC,HX.Knobs.prod-> vq
namespace OAI.NumberTheory.EllipticRank
namespace Low
open RankCircuits NSA Pin21 Growth HX
section
local instance nI6:vk (@vg):= @vg
variable{r:Reel}{h:Hall r}{a b c:r.sig.Wire}
open Obj Cable
variable{t:Tune r.G r.L}
section
variable{G L:sC}
namespace Tune
variable(t:Tune G L)
def climb(_t:Tune G L)(x:L.R):G.R:=G.res x
lemma qnX(x y):t.climb (x+y)=t.climb x+t.climb y:=ddt (x:=x.val) (y:=y.val) (by(exact ddY (Scale.R.mod x) t.le)) (by(exact ddY (Scale.R.mod y) t.le))
lemma Yw{x}(h:0<=x):0<=t.climb x:=by unfold climb;rw[<-db7];apply(J3 G.mod_zero<|x.mod.mono t.le).mpr;apply vz;simpa only[qR] using(vr.mpr h)
lemma qnZ{x}(h:x<=0):t.climb x<=0:=by unfold climb;rw[<-db7];apply(J3 (x.mod.mono t.le) G.mod_zero).mpr;apply vz;simpa only[qR] using(vr.mpr h)
lemma CI(x):t.Fix (t.climb x) x:=(A1<|x.mod.mono t.le).symm.shrink t.le
lemma af{P:Probe}{x:P->L.R}(j:lL x):∃X:P->G.R,lL X /\ ∀i,t.Fix (X i) (x i):=by obtain⟨f,h,rfl⟩:=j.liftRes;exact⟨λi=>G.res<|f i,Scale.legal_res_of_mod (vf f) λi=>(h i).mono t.le,λi=>t.fix_res<|h i⟩
variable{t}
lemma Span.nB{A B}(h:t.Span A 0)(p:0<=B)(q:B<=A):t.Span B 0:=by have b:=(h.fits.of_le p q).span;rwa[vt (b.le h q)<|t.zero.le b p] at b
end Tune
end
variable[h.B.Rolls]
class Steady (h:Hall r) (t:Tune r.G r.L) [h.B.Rolls]:Prop where
 free (a:r.sig.Wire):∃D M,(h.box a).Free D M/\t.Fits M/\0<=M
variable[Steady h t]
lemma Qm(U:(h.box a).Sub){X Y x}(e:t.Fix X x)(k:t.Fix Y x):LeAt (t.zoom ⊤) (U.roll X) (U.roll Y):=by
 let d:=max (max Y 0-max X 0) 0;have l:0<=d:=AU _ _
 have s:t.Fix d 0:=by simpa using
   ((k.max t.fix0).sub<|e.max t.fix0).max t.fix0
 have j:(U.roll X).roll d<=U.roll Y:=by
   have w:U.roll X=U.roll (max X 0):=by
    rcases le_total X 0 with g|g
    ·simp[max_eq_right g,U.roll_nonpos g]
    ·rw[max_eq_left g]
   rw[w,Sub.roll_roll _ (AU ..) l];have:max Y 0-max X 0<=d:=q8 _ _
   exact U.roll_anti (by linarith[q8 Y 0])
 obtain⟨D,M,u,m,p⟩:=Steady.free (h:=h) (t:=t) a;refine LeAt.trans ?_ (LeAt.of_le j);rw[Sub.leAt_iff_vanish,Sub.leak,inf_eq_right.mpr (Sub.roll_le_self ..)];have r:t.Span (d*M) 0:=by simpa using s.times m.span
 have b:t.Span ((U.roll X).depth d) 0:=by
   apply r.nB (Sub.depth_nonneg ..);refine(Sub.depth_mono le_top _).trans ?_;rw[Sub.depth_top,u.depth,max_eq_left l];exact GX (dcB ..) p
 exact(b.vanish ⊤).mpr (vanish_top.mpr rfl)
lemma Vt(U:(h.box a).Sub){X Y x}(e:t.Fix X x)(k:t.Fix Y x):LeAt (t.zoom ⊤) (U.back X) (U.back Y):=Sub.roll_leAt.mp<|(Qm (U.back X) k e).trans<|Sub.roll_leAt.mpr<|LeAt.refl _
end
local instance nI7:vk (@vg):= @vg
variable{r:Reel}{h:Hall r}{a b c:r.sig.Wire}
open Obj Cable
variable{t:Tune r.G r.L}
structure wq (h:Hall r) where
 compiler:Compiler h.B
 budget:h.J->qt
 cap:qt
 pos (j):0<=budget j
 capped (j):budget j<=cap
 cap_nonneg:0<=cap
 wall {P:Probe} {A:P->r.sig.Wire}:
  lL A →
   Rush compiler budget (λp=>(⊥ : Film h (A p))) ∧
   Rush compiler budget λp=>(⊤ : Film h (A p))
 Script:∀{x},Film h x->Prop
 bot {x}:Script (⊥ : Film h x)
 top {x}:Script (⊤ : Film h x)
 image {x y} {U:Film h x} (f:r.sig.Arr x y):Script U->Script (U.image f)
 ker {x y} {U:Film h x} (f:r.sig.Arr x y):Script U->Script (U.ker f)
 prod {x y} {U:Film h x} {V:Film h y}:Script U->Script V->Script (U.prod V)
 pi {I:qx} [r.L.Small I] {A:I->r.sig.Wire} {U:∀i,Film h<|A i}:
  lL A->lL U->(∀i,Script<|U i)->Script (Film.pi U)
 lag:∀{x},Film h x->Film h x
 lag_script {x} {U:Film h x}:Script U->Script (lag U)
 lag_rush {I:oI.{3}} {A:I->r.sig.Wire} {U:∀i,Film h<|A i}:
  Rush compiler budget (λi=>(⊥ : Film h (A i))) →
  Rush compiler (λj=>budget j+64) U →
   Rush compiler budget λi=>lag<|U i
namespace wq
structure Stock (s:wq h) {I:oI.{3}} {A:I->r.sig.Wire}
  (U:∀i,Film h<|A i):Prop where
 script (i):s.Script (U i)
 rush:Rush s.compiler s.budget U
def Cheap(s:wq h)(U:Film h a):Prop:=s.Stock λ _:Probe.solo=>U
def x6(s:wq h)(t:Tune r.G r.L)(U:Film h a):Prop:=∃V,s.Cheap V/\V.Same t U
class Ready (s:wq h) (t:Tune r.G r.L):Prop where
 lag {x} {U:Film h x}:s.Script U->(s.lag U).Same t U
 joint {P:Probe} {A:P->r.sig.Wire} {U:∀p,Film h<|A p}:
  lL A->lL U->(∀p,s.x6 t<|U p) →
  ∃V,s.Stock V /\ ∀p,(V p).Same t<|U p
variable{s:wq h}{I J:oI.{3}}
section
variable{A:I->r.sig.Wire}{U:∀i,Film h (A i)}
lemma Stock.pull(hU:s.Stock U)(g:J->I)(hg:iN g):s.Stock (λj=>U<|g j):=⟨λ _=>hU.script _,hU.rush.pull g hg⟩
lemma Stock.split(p h:IPred I)(j:∀i,i∈h↔i∉p)(l:s.Stock (λx:ISub p=>U<|ival x))(k:s.Stock (λx:ISub h=>U<|ival x)):s.Stock U:=⟨λi=>by
 by_cases hi:i∈p
 ·rw[<-ival_isub i hi];exact l.script _
 ·rw[<-ival_isub i ((j i).mpr hi)];exact k.script _,
 Rush.split p h j l.rush k.rush⟩
lemma Stock.legal(hU:s.Stock U)(hA:lL A):lL U:=hU.rush.zlJ hA
lemma Stock.cheap(hU:s.Stock U)(i:I):s.Cheap (U i):=hU.pull _ (q6 ..)
end
lemma Cheap.script{U:Film h a}(hU:s.Cheap U):s.Script U:=Stock.script hU<|std PUnit.unit
lemma Cheap.stock{U:Film h a}(hU:s.Cheap U):s.Stock (λ _:I=>U):=Stock.pull hU (λ _=>std PUnit.unit)<|q6 _ _
lemma Cheap.xy{U:Film h a}(hU:s.Cheap U):s.x6 t U:=⟨_,hU,.refl⟩
lemma x6.yq{U V:Film h a}(hU:s.x6 t U)(e:U.Same t V):s.x6 t V:=let ⟨_,hu,f⟩:=hU
 ⟨_,hu,f.trans e⟩
variable{P:Probe}
lemma zD7(s:wq h){A:P->r.sig.Wire}(hA:lL A):s.Stock (λp=>(⊥ : Film h (A p))):=⟨λ _=>s.bot,(s.wall hA).1⟩
lemma cheap_bot(s:wq h):s.Cheap (⊥ : Film h a):=s.zD7<|vh _
lemma cheap_top(s:wq h):s.Cheap (⊤ : Film h a):=⟨λ _=>s.top,(s.wall (A:=λ _:Probe.solo=>a)<|vh _).2⟩
variable(g:I->P)(A B:P->r.sig.Wire)
lemma DO{U:∀i,Film h<|A<|g i} {d:h.J->qt} (k:Rush s.compiler d U) (l:∀j,d j<=s.budget j+64) (r:∀i,s.Script<|U i) (hg:iN g) (hA:lL A:=by exact vA _):s.Stock (λi=>s.lag<|U i):=⟨λi=>s.lag_script<|r i,s.lag_rush ((s.wall hA).1.pull g hg)<|k.relax l⟩
lemma og{U:∀i,Film h<|A<|g i}{V:∀i,Film h<|B<|g i} (hU:s.Stock U) (hV:s.Stock V) (hg:iN g) (hA:lL A:=by exact vA _) (hB:lL B:=by exact vA _):s.Stock (λi=>s.lag<|(U i).prod<|V i):=DO g (λp=>vq (A p)<|B p) (hU.rush.product g A B hV.rush hg)
  (by intro;linarith) (λi=>s.prod (hU.script i)<|hV.script i) hg
  (vD λT _ i=>((Knobs.Coherent.legal_prod (K:=r.knobs) T).app<|hA.map i).app<|hB.map i)
lemma qL8(f:∀p,r.sig.Arr (A p)<|B p){U:∀i,Film h<|A<|g i} (hU:s.Stock U) (hg:iN g) (hA:lL A:=by exact vA _) (hB:lL B:=by exact vA _)
   (hf:lL f:=by exact vA _):s.Stock (λi=>s.lag<|(U i).image<|f<|g i) /\ s.Stock (λi=>s.lag<|(U i).ker<|f<|g i):=
 let ⟨r₁,r₂⟩:=hU.rush.io g A B f (s.wall hB).1 hg
 ⟨DO g B r₁ (by intro;linarith) (λi=>s.image _<|hU.script i) hg,DO g A r₂ (by intro;linarith) (λi=>s.ker _<|hU.script i) hg⟩
end Low.wq
end OAI.NumberTheory.EllipticRank
end
noncomputable section
open OAI.NumberTheory.RankCircuits renaming NSA.Pin21.start-> MB,NSA.Plot-> AD,NSA.Testable-> ZF
open OAI.NumberTheory.RankCircuits renaming Growth.AlmostEq-> eG,Growth.AlmostLE-> lE,HX.Hom-> hH,NSA.IsInternal-> iN,NSA.Legal-> lL,NSA.Obj-> oI,NSA.Pin21.adB1-> aB,NSA.Pin21.start-> pS,NSA.Scale-> sC,HX.Knobs.id-> q2,HX.Hom.id-> vZ,NSA.Scale.sum-> va,HX.Knobs.prod-> vq
namespace OAI.NumberTheory.EllipticRank.Low
open RankCircuits NSA Pin21 Growth HX Obj Cable
section
local instance nI18:vk (@vg):= @vg
variable{r:Reel}{h:Hall r}{a b c:r.sig.Wire}
open Obj Cable
variable{t:Tune r.G r.L}{s:wq h}[Sized h t]
open Oracle Filter ShelfModel Transfer
lemma zaZ{I:oI}(z:Arr I Read)(q:Arr I qt)(d:Hy ℝ):iN (λi=>d•(z i-iconst Worlds (q i))):=by
 obtain⟨j,_,h⟩:=exists_rep_hy I;obtain⟨u,Z,b⟩:=(TQ h<|rep_read _).exists_rep z;obtain⟨v,Q,c⟩:=(TQ (h.reidx u)<|rep_std _ ℝ).exists_rep q;obtain⟨w,D,g⟩:=(rep_std v.stage ℝ).exists_rep d;have a:=((h.reidx u).reidx v).reidx w
 obtain⟨f,n⟩:=(TQ a<|rep_read _).exists_represented
  (λi t x=>D i*(Z (v.run<|w.run i) t x-Q (w.run i) t))
 refine⟨f,funext λi=> ?_⟩;obtain⟨r,_,l⟩:=a.exists_rep i;have k:=a.reidx r;have s:=P8 k (rep_read _) (((b.reidx v).reidx w).reidx r) l;have p:=P8 k (rep_std _ ℝ) ((c.reidx w).reidx r) l;have e:=rep_std r.stage Oracle.World;have u:=rep_arrLift e (λx y:ℝ=>x-y) s<|rep_iconst e (rep_std _ ℝ) p
 exact(rep_arrLift e (λx y:ℝ=>x•y) (rep_iconst e (rep_std _ ℝ)<|g.reidx r) u).unique
   (P8 k (rep_read _) (n.reidx r) l)
lemma zKQ{L:sC}{I:oI}{f:I->L.R}(j:Low L)(z:I->Read)(k:iN z)(e:∀i,(eG L.v (master.eval<|z i) (f i).val))(l:∀ᶠ w in master.around, ∀i,L.Mod<|w.eval<|z i):TwoWay f:=⟨Reward.of_eval j z e (l.mono λ _ h i=>j.guarded<|h i) k,Reward.of_eval j (λi=> -z i) (λi=>by rw[Observer.eval_neg];exact(e i).neg) (l.mono (λ _ h i=>by rw[Observer.eval_neg];exact j.guarded (by(exact Grow.negLeft<|h i)))) (by
    exact(fixed_internal rep_read rep_read (λa:Read=> -a) (λf x=> -f x) λh=>rep_arrLift (rep_std _ Oracle.World) (λx _:ℝ=> -x) h h).comp k)⟩
lemma Tune.rV{G L:sC}(t:Tune G L){x:qt}{y:G.R}(e:(eG G.v x y.val)):(eG G.v (x/t.unit.val) (y/t.unit).val):=by
 rw[E3]
 suffices G.Tiny (x/t.unit.val-y.val/t.unit.val) by(assumption)
 rw[<-sub_div];rw[JJ];exact Much.mul_bounded e (t.unit⁻¹).mod
lemma qRl{G L:sC}(t:Tune G L){I:oI}{u v w:I->G.R}(y:Low L)(r:Readout v (λi x=>u i<=x/\x<=w i))(base:Global u)(c:∀i,t.Fits (v i-u i))(d:∀i,t.Fits (w i-u i)):TwoWay (λi=>t.score (v i-u i)):=by
 obtain⟨q,k⟩:=base;obtain⟨z,s,a⟩:=r
 refine zKQ y (λi=>t.unit.val⁻¹•(z i-iconst _ (q i)))
   (zaZ z q _) ?_ ?_
 · intro i
   simp only[Observer.eval_smul,Observer.eval_sub,Observer.eval_const];rw[vs,<-JJ];have e:=(c i).span;unfold Tune.Span at e
   have b:=t.rV
    (show(eG G.v (master.eval (z i)-q i) (v i-u i).val) from(s i).sub (k i))
   exact(b.shrink (show G.Mod L.v from t.le)).trans e
 · refine a.mono (λn h i=> ?_)
   simp only[Observer.eval_smul,Observer.eval_sub,Observer.eval_const];rw[vs,<-JJ];obtain⟨m,l,p⟩:=h i;have j:=(d i).of_le (dbt.mpr l) (by gcongr)
   unfold Tune.Fits at j
   have b:=t.rV
    (show(eG G.v (n.eval (z i)-q i) (G.res (n.eval<|z i)-u i).val) from(A1 m).sub (k i))
   exact(b.shrink (show G.Mod L.v from t.le)).symm.grow j
lemma Compiler.twoWay(q:Compiler h.B) {I:oI.{3}} {P:Probe} (g:I->P) (A:P->r.sig.Wire) {U:∀i,Film h<|A<|g i} {d} (j:q.Fast d (λi=>(U i).montage.zone)) (k:Low r.L) (hg:iN g) (hA:lL A:=by exact vA _):TwoWay (λi=>(U i).len t):=
 let x:lL (λp=>(h.box<|A p).wire):=vD λ _ _ i=>Obj.legal_wire.M<|h.legal_box.M<|hA.M i;let l:lL (λp=>(h.box<|A p).den):=vD λ _ _ i=>Obj.legal_den.M<|h.legal_box.M<|hA.M i
 qRl t k
  (q.window g (λp=>(h.box<|A p).den) (λp=>(h.box<|A p).num) hg x j l (vD λ _ _ i=>Obj.legal_num.M<|h.legal_box.M<|hA.M i) (λ _=>(h.box _).le) λi=>⟨(U i).montage.lo,(U i).montage.hi⟩)
  ((show lL (λp=>(h.box<|A p).den.dim) from vD λ _ _ i=>(Zone.legal_dim.M<|x.M i).A<|l.M i).global.pull g hg)
  (λi=>(U i).cu) λi=>Sized.fits<|A<|g i
lemma wq.Stock.twoWay{I:oI.{3}} {P:Probe} (g:I->P) (A:P->r.sig.Wire) {U:∀i,Film h<|A<|g i} (hU:s.Stock U) (j:Low r.L) (hg:iN g) (hA:lL A:=by exact vA _):TwoWay (λi=>(U i).len t):=s.compiler.twoWay g A (hU.rush.montage g A hg s.cap s.cap_nonneg s.capped) j hg hA
end
section
variable{r:Reel}
def X6(q:Compiler r.C)(D:qt){a}(U:r.C.Zone a):Prop:=q.Fast (λ _=>D) λ _:Probe.solo=>U
lemma X6.fast{q:Compiler r.C}{D}{a}{U:r.C.Zone a}(h:X6 q D U){I:oI.{3}}:q.Fast (λ _=>D) (λ _:I=>U):=Compiler.Fast.pull h (λ _=>std PUnit.unit)<|q6 _ _
structure yc (q:Cold r.C) where
 low:Oracle.Low r.L
 thin:Oracle.Thin r.G.v
 n:qw
 npos:0<n
 long:(Much r.L.v 1 (n:qt))
 mod:r.G.Mod n
 short:(Grow 2 ((n:qt)) q.A)
 start:qt
 nonneg:0<=start
 start_ok:(Grow 2 start q.A)
 num:X6 q.toCompiler start r.tape.num
 den:X6 q.toCompiler start r.tape.den
 unit:r.G.R
 pos:0<unit
 width:r.L.Mod (r.tape.dim/unit).val
set_option synthInstance.maxSize 2048 in
abbrev kl(J:qx)(U:r.C.Zone r.tape.wire)(e:U=r.tape.num\/U=r.tape.den):Wall r r.C J where
 get a _:=edge a U
 legal_get:=vD λ _ _ a=>vB λT r _ _=>(legal_edge.M<|a.R r).A<|wR U
 image f _:=dcP.mpr<|baseTakes f U e
 prod a b _:=prod_edge a b U
 pi _ hA:=pi_edge _ hA U
abbrev bay(a:r.sig.Wire):r.C.Obj:=⟨core a,edge a r.tape.num,edge a r.tape.den,edge_mono a r.tape.le⟩
set_option synthInstance.maxSize 2048 in
lemma pk:lL (@bay r):=vD λT _ a=>⟨legal_core.M a,(legal_edge.M a).A<|wR r.tape.num,(legal_edge.M a).A<|wR r.tape.den⟩
namespace yc
variable{q:Cold r.C}(s:yc q)
abbrev J:=HFin s.n
instance small:wc r.G s.J:=W3 s.mod
instance:Nonempty s.J:=by
 unfold J
 generalize hu:s.n=n
 have h:0<n:=hu ▸ s.npos
 (revert h;refine(w5 (ad MB n) _) ?_;rintro _ h)
 exact⟨⟨0,h⟩⟩
def count:r.G.R:=r.G.res s.n
lemma count_pos:0<s.count:=by simpa[count,J] using(Scale.small_card_pos r.G s.J)
abbrev hall:Hall r where
 B:=r.C
 J:=s.J
 n:=kl _ _ (.inl rfl)
 d:=kl _ _ (.inr rfl)
 le a _:=(bay a).le
def meter:Tune r.G r.L where
 le:=r.le
 unit:=s.count*s.unit
 pos:=PU s.count_pos s.pos
 total:=s.count*s.unit
 total_pos:=PU s.count_pos s.pos
 idx:=s.J
abbrev tune:Tune r.G r.L where
 le:=r.le
 unit:=s.unit
 pos:=s.pos
 total:=(s.meter.zoom ⊤).unit
 total_pos:=(s.meter.zoom ⊤).pos
 idx:=s.J
lemma qWk(X:r.G.R)(x:r.L.R):s.meter.Span (s.count*X) x↔s.tune.Span X x:=by change((eG r.L.v ((s.count*X/(s.count*s.unit)).val) x.val))↔_;rw[mul_div_mul_left _ _<|ne_of_gt s.count_pos];rfl
lemma Eu(a:r.sig.Wire):s.tune.Fits (bay a).dim:=by
 let I:=Cable.J a
 have j:s.tune.Fits (r.G.res (hcard I)*r.tape.dim):=by
  unfold Tune.Fits;rw[mul_div_assoc];change r.L.Mod (r.G.res (hcard I)*(r.tape.dim/s.unit)).val;have h:=r.L.small_mod I;have k:=(A1<|h.mono r.le).shrink (show r.G.Mod r.L.v from r.le);exact Grow.mulOne (k.grow h) s.width
 apply j.of_le (bay a).dim_nonneg
 have leak(X:r.C.Obj):X.dim=X.num.leak X.den:=by
  rw[Zone.leak,inf_eq_right.mpr X.le];rfl
 rw[leak,leak r.tape];refine(Zone.leak_image_le _ _<|plug a).trans ?_
 rw[Zone.leak_pi (W:=λ _:I=>r.tape.wire) (λ _=>r.tape.num) (λ _=>r.tape.den) (vh _) (vh _)<|vh _,q5]
lemma sum_const(X:r.G.R):va (λ _:s.hall.J=>X)=s.count*X:=by rw[q5];change r.G.res (hcard<|HFin s.n)*X=r.G.res s.n*X;rw[ZW]
instance:Sized s.hall s.meter where
 fits a:=by
  rw[Hall.box,Obj.dim_pi (s.hall.room a)<|s.hall.legal_room.A<|legal_all a];change s.meter.Fits (va λ _=>(bay a).dim);rw[s.sum_const];exact((s.qWk _ _).mpr (s.Eu a).span).fits
lemma zHv{X:r.G.R}(j:s.tune.Fits X):s.meter.Span X 0:=by
 change(eG r.L.v ((X/(s.count*s.unit)).val) (0:r.L.R).val);rw[vs,<-div_div];change r.L.Mod (X/s.unit).val at j;unfold count;have e:=(A1 s.mod).shrink (show r.G.Mod r.L.v from r.le)
 have h:Much r.L.v 1 (r.G.res (s.n:qt)).val:=λb=>s.long<|e.symm.grow b;rw[qR,E3];exact C5<|h.divTiny j
end yc
end
section
local instance nI19:vk (@vg):= @vg
variable{r:Reel}{h:Hall r}{a b c:r.sig.Wire}
open Obj Cable
variable{t:Tune r.G r.L}{s:wq h}
def jq(s:wq h){I:oI.{3}}{A:I->r.sig.Wire}(U:∀i,Film h<|A i):=∃d,s.compiler.Fast d λi=>(U i).montage.zone
lemma jq.pull{I:oI.{3}}{A:I->r.sig.Wire}{U:∀i,Film h<|A i}(hU:jq s U){K:oI.{3}}(g:K->I)(hg:iN g):jq s (λk=>U<|g k):=let ⟨_,w⟩:=hU
 ⟨_,w.pull g hg⟩
namespace Film
def gap(U V:Film h a)(t:Tune r.G r.L):=(U.len t-(U⊓V).len t)+(V.len t-(V⊓U).len t)
variable[Sized h t]
lemma qMW(U V:Film h a):U.Same t V↔U.gap V t<=0:=by
 have m(U V:Film h a):(U⊓V).len t<=U.len t:=Film.len_mono (.of_le (by rw[montage_inf];exact inf_le_left))
 rw[Same,EqAt,HJ,HJ];unfold gap;constructor
 ·rintro⟨_,_⟩;linarith
 ·intro _;constructor <;> linarith[m U V,m V U]
end Film
section
variable{I:oI.{3}}{P:Probe}(g:I->P)(A:P->r.sig.Wire)
 {U V:∀i,Film h<|A<|g i}
lemma wq.Stock.t7(hU:s.Stock U)(hg:iN g)(hA:lL A):jq s U:=⟨_,hU.rush.montage g A hg _ s.cap_nonneg s.capped⟩
lemma jq.inf(hU:jq s U)(hV:jq s V)(hg:iN g)(hA:lL A):jq s (λi=>U i⊓V i):=by
 obtain⟨d,u⟩:=hU;obtain⟨e,v⟩:=hV;simp only[jq,Film.montage_inf,Sub.zone_inf]
 exact⟨_,(u.relax λi=>q8 _<|e i).inf g (λp=>(h.box<|A p).wire) (v.relax λi=>AU _ _) hg (vD λ _ _ i=>Obj.legal_wire.M<|h.legal_box.M<|hA.M i)⟩
variable[Sized h t]
lemma jq.length(hU:jq s U)(h:Oracle.Low r.L)(hg:iN g)(hA:lL A):TwoWay (λi=>(U i).len t):=let ⟨_,u⟩:=hU
 s.compiler.twoWay g A u h hg hA
lemma jq.penalty(hU:jq s U)(hV:jq s V)(h:Oracle.Low r.L)(hg:iN g)(hA:lL A):Penalty (λi=>(U i).gap (V i) t):=by
 simp only[Penalty,Film.gap,neg_add,dcT,neg_neg]
 exact Reward.add (Reward.add (hU.length g A h hg hA).2 ((hU.inf g A hV hg hA).length g A h hg hA).1)
  (Reward.add (hV.length g A h hg hA).2 ((hV.inf g A hU hg hA).length g A h hg hA).1)
end
namespace wq
structure Shelf (s:wq h) {P:Probe} (A:P->r.sig.Wire) where
 T:oI.{3}
 ne:Nonempty T
 give:∀p,T->Film h (A p)
 stock {I:oI.{3}} (g:I->P) (k:I->T):
  iN g->iN k->s.Stock (λi=>give (g i)<|k i)
 cover {I:oI.{3}} (g:I->P) {U:∀i,Film h<|A<|g i}:
  iN g->s.Stock U →
  ∃k:I->T,iN k /\ ∀i,give (g i) (k i)=s.lag (U i)
namespace Shelf
variable{P:Probe}{A:P->r.sig.Wire}(m:Shelf s A)
lemma cheap(p k):s.Cheap (m.give p k):=m.stock (λ _=>p) (λ _=>k) (q6 _ _)<|q6 _ _
lemma Be(p){V:Film h (A p)}(hV:s.Cheap V):∃k,m.give p k=s.lag V:=let ⟨_,_,e⟩:=m.cover (λ _:Probe.solo=>p) (q6 _ _) hV
 ⟨_,e<|std PUnit.unit⟩
variable[Sized h t]
include m in
lemma fit(q:Oracle.Low r.L)(y:∀{x} {V:Film h x},s.Script V->(s.lag V).Same t V)(hA:lL A){U:∀p,Film h<|A p}(t7:jq s U)(b:∀p,s.x6 t<|U p):∃V:∀p,Film h<|A p,s.Stock V /\ ∀p,(V p).Same t (U p):=by
 have u:=m.stock ifst isnd dd0 second_internal
 obtain⟨j,w⟩:=Reward.which_max (f:=λp k=> -(m.give p k).gap (U p) t)
  m.ne<|(u.t7 ifst A dd0 hA).penalty ifst A (t7.pull ifst dd0) q dd0 hA
 refine⟨_,m.stock (λi=>i) j IsInternal.id<|dcF j,λp=> ?_⟩;obtain⟨V,l,e⟩:=b p;obtain⟨k,v⟩:=m.Be p l;rw[Film.qMW];refine(neg_le_neg_iff.mp<|w p k).trans ?_;rw[<-Film.qMW,v];exact(y l.script).trans e
end wq.Shelf
end
namespace yc
variable{r:Reel}{q:Cold r.C}(s:yc q){a b:r.sig.Wire}
private def us{n:ℕ} (i:Fin n):Fin n:=⟨if i.val=0 then n-1 else i.val-1,by split <;> omega⟩
private def ty{n:ℕ} (i:Fin n):Fin n:=⟨if i.val+1=n then 0 else i.val+1,by split <;> omega⟩
def prev{n:qw}(i:HFin n):HFin n:=(by refine(w9 (ad (ad MB n) i) _) ?_;exact λZ=>us Z.2)
def tick{n:qw} (i:HFin n):qt:=(by refine(im (ad (ad MB n) i) _).pick ?_;exact(λR=>Nat.cast R.2.val))
section
variable{n:qw}
lemma bounds(i:HFin n):0<=tick i/\tick i<=n:=by
 (refine(w5 (ad (ad MB n) i) _) ?_;intro K)
 exact⟨by positivity,by exact_mod_cast K.2.isLt.le⟩
lemma RQ{i:HFin n}(h:tick i≠0):tick (prev i)+1=tick i:=by
 (revert h;refine(w5 (ad (ad MB n) i) _) ?_;rintro⟨_,i⟩ h)
 replace h:i.val≠0:=by exact_mod_cast h
 simp[us,h,Nat.cast_sub (show 1<=i.val by omega)]
lemma ziQ:Function.Bijective (@prev n):=by
 constructor
 · intro i j h
   revert h;refine(w5 (ad (ad (ad MB n) i) j) _) ?_;rintro⟨⟨⟨_,n⟩,i⟩,j⟩;simp only[us,Fin.ext_iff];intro h
   split_ifs at h <;> omega
 · intro j
   refine⟨(by refine(w9 (ad (ad MB n) j) _) ?_;exact λZ=>ty Z.2),?_⟩
   refine(w5 (ad (ad MB n) j) _) ?_;rintro⟨⟨_,n⟩,j⟩
   by_cases h:j.val+1=n
   ·simp[us,ty,h,Fin.ext_iff] <;> omega
   ·simp[us,ty,h,Fin.ext_iff]
lemma tick_zero(h:0<n):∃i:HFin n, ∀j,tick j=0↔i=j:=by
 (revert h;refine(w5 (ad MB n) _) ?_;rintro _ h)
 exact⟨⟨0,h⟩,λj=>by simp[Fin.ext_iff,eq_comm]⟩
lemma pj:lL (@prev n):=vD λT _ i=>vm _ _ _<|vU _ _ (vU _ _ (v2 qQ T)<|v2 n T) i
lemma yd:lL (@tick n):=vD λT _ i=>vm _ _ _<|vU _ _ (vU _ _ (v2 qQ T)<|v2 n T) i
end
def budget(j:s.J):=s.start+16+64*tick j
lemma old{i j:s.J}(h:tick i<=tick j):s.budget i<=s.budget j:=by unfold budget;linarith
lemma YV(j):0<=s.budget j:=by unfold budget;linarith[s.nonneg,(bounds j).1]
lemma qOh:lL s.budget:=vD λT _ i=>G2 (λa b:ℝ=>a+b) (v2 (s.start+16) T)<|G2 (λa b:ℝ=>a*b) (v2 (64:Hy ℝ) T)<|yd.M i
lemma budget_ok(j):(Grow 2 (s.budget j) q.A):=by
 have t:=(bounds j).1.trans (bounds j).2;have k:=s.long.abs_lt;rw[abs_one,dd4 t] at k;have l:Grow 2 (16:Hy ℝ) 1:=⟨4,by norm_num⟩
 have r:Grow 2 (64:Hy ℝ) 1:=⟨6,by norm_num⟩
 have h:=(q4 q3 k.le).trans s.short;unfold budget
 exact(s.start_ok.add<|l.trans h).add
  (by simpa using r.mul ((q4 (bounds j).1 (bounds j).2).trans s.short))
lemma ki{U:r.C.Zone r.tape.wire}(hU:X6 q.toCompiler s.start U){P:Probe}{A:P->r.sig.Wire}(hA:lL A):q.Fast (λ _=>s.start+4+4) (λp=>edge (A p) U):=(q.toCompiler.fast_pi (λp=>p) (λp (_:Cable.J (A p))=>r.tape.wire) (λ _ _=>U) (λ _=>s.nonneg) (λ _ _ _ _=>hU.fast) IsInternal.id (vD λ _ _ i=> Cable.legal_J.M<|hA.M i) (vD λ _ _ _=>vB λT _ _ _=>v2 r.tape.wire T)).image (λp=>p) _ (λp=>core<|A p) (λp=>plug<|A p) IsInternal.id (vD λ _ g i=>((Knobs.Coherent.legal_pi.M<|Cable.legal_J.M<|hA.M i).A (vd λj=>@Sig.arity _ r.K _<|@reelSmall r _<|@Cable.small r<|A<|g j)).A (vB λT _ _ _=>v2 r.tape.wire T)) (vD λ _ _ i=>Cable.legal_w.M<|hA.M i) (vD λ _ _ i=>Cable.legal_plug.M<|hA.M i)
lemma wall{P:Probe}{A:P->r.sig.Wire}(hA:lL A):Rush q.toCompiler s.budget (λp=>(⊥ : Film s.hall (A p))) /\ Rush q.toCompiler s.budget (λp=>(⊤ : Film s.hall (A p))):=by
 have h(j):s.start+4+4<=s.budget j:=by
  unfold budget;linarith[(bounds j).1]
 exact⟨λ _ g k _ _=>((s.ki s.den hA).pull g k).relax λ _=>h _,λ _ g k _ _=>((s.ki s.num hA).pull g k).relax λ _=>h _⟩
open Classical in
lemma qMc{f g:s.hall.J->r.G.R}(hf:lL f)(hg:lL g)(t:∀j,g j=if tick j=0 then 0 else f (prev j)):∃k,va g+f k=va f:=by
 obtain⟨i,e⟩:=tick_zero s.npos;refine⟨prev i,?_⟩
 have l:lL (λj=>if i=j then f (prev i) else 0):=vD λT _ j=>plot_ite ((wb (legal_internal_eq.M<|wR s.J) i).A j)
  (v2 (f<|prev i) T)<|v2 0 T
 rw[<-Scale.sum_spike i (f<|prev i),<-ddQ hg l];refine Scale.sum_bij prev pj ziQ hf λj=> ?_;rw[t]
 by_cases h:tick j=0
 ·rw[q9 h,q9<|(e j).mp h,(e j).mp h,zero_add]
 ·rw[BJ h,BJ<|(e j).not.mp h,add_zero]
end yc
section
local instance nI20:vk (@vg):= @vg
variable{r:Reel}{h:Hall r}{a b c:r.sig.Wire}
open Obj Cable
variable{t:Tune r.G r.L}
namespace wq
variable{s:wq h}
section
open Extend
variable{I:oI.{3}}{D:I->qx}{A:∀i,D i->r.sig.Wire}
def yy(s:wq h)(U:∀i k,Film h<|A i k):=∀ ⦃K:oI.{3}⦄ (u:K->I),iN u -> ∀k:∀x,D<|u x,Boxed k->s.Stock (λx=>U (u x)<|k x)
lemma lP(d:iN D)(R:∀i k,Film h (A i k)->Prop)(H:∃V,s.Stock V /\ ∀i:Extend D,R (index i) (d.slot i)<|V i):∃U,s.yy U /\ ∀i k,R i k (U i k):=by
 obtain⟨V,l,g⟩:=H;let U:∀i k,Film h (A i k):=d.curry V;refine⟨U,?_,?_⟩
 · intro K u v k w
   let j(p:K->Σ i,D i):=s.Stock λx=>U (p x).1 (p x).2;change j (λx=>⟨u x,k x⟩);rw[<-funext (λx=>d.slot_pair (u x)<|k x)];dsimp[j,U];simp only[IsInternal.curry_slot];exact l.pull _<|d.pair_internal v w
 · rw[d.forall_slot]
   simpa only[U,IsInternal.curry_slot] using g
variable{U:∀i k,Film h (A i k)}
lemma yy.legal(hU:s.yy U)(i)(hA:lL (A i)):lL (U i):=by refine vD λK k h=> ?_;exact dbS.mpr<|(hU (λ _=>i) (q6 _ _) k h.asLegal.isBoxed).legal (vD λ _ _ x=>hA.M<|h.asLegal.M x)
lemma yy.Vn(hU:s.yy U)(i)[r.L.Small<|D i](hA:lL (A i)):s.Script (Film.pi<|U i):=s.pi hA (hU.legal i hA) λk=>(hU (λ _:Probe.solo=>i) (q6 _ _) (λ _=>k) (q6 ..).boxed).script<|std PUnit.unit
end
lemma qL9{I:oI.{3}}{P:Probe}(g:I->P)(hg:iN g){D:P->qx}[∀p,r.L.Small<|D p](A:∀p,D p->r.sig.Wire)(j:lL D)(hA:lL A){U:∀i k,Film h<|A (g i) k}(hU:s.yy U):s.Stock (λi=>s.lag<|Film.pi<|U i):=DO g (λp=>Knobs.pi<|A p) (Rush.pi g A U (λu v k w=>(hU u v k w).rush) (λi=>hU.legal i<|hA.A<|legal_all<|g i) s.pos hg) (by intro;linarith) (λi=>hU.Vn i<|hA.A<|legal_all<|g i) hg (vD λT _ i=>((Knobs.Coherent.legal_pi.M<|j.M i).A (vd λ _=>@arLow r _ inferInstance)).A<|hA.M i)
lemma zrT[Ready s t]{P:Probe}{D:P->qx}[∀p,ZF<|D p]{A:∀p,D p->r.sig.Wire}{U:∀p k,Film h<|A p k}(u:lL D)(hA:lL A)(hU:lL U)(q:∀p k,s.x6 t<|U p k):∃V:∀p k,Film h<|A p k,s.yy V /\ ∀p k,(V p k).Same t (U p k):=by
 have d:=u.internal;have l:=d.boxed_slot.legal;have j:=d.index_internal.legal
 exact lP d (λi k v=>v.Same t<|U i k)<|Ready.joint (U:=λp=>U (Extend.index p)<|d.slot p) (P:=⟨_,d.testable_extend⟩) (vD λ _ _ x=>(hA.M<|j.M x).A<|l.M x) (vD λ _ _ x=>(hU.M<|j.M x).A<|l.M x) λp=>q _ _
variable[Sized h t][Ready s t]
lemma Cheap.io{U:Film h a}(hU:s.Cheap U)(f:r.sig.Arr a b):s.Cheap (s.lag<|U.image f)/\s.Cheap (s.lag<|U.ker f):=qL8 (λi:Probe.solo=>i) (λ _=>a) (λ _=>b) (λ _=>f) hU IsInternal.id
lemma x6.io{U:Film h a}(hU:s.x6 t U)(f:r.sig.Arr a b):s.x6 t (U.image f)/\s.x6 t (U.ker f):=let ⟨_,hX,e⟩:=hU
 ⟨⟨_,(hX.io f).1,(Ready.lag<|s.image f hX.script).trans<|e.image f⟩,⟨_,(hX.io f).2,(Ready.lag<|s.ker f hX.script).trans<|e.ker f⟩⟩
def bill(s:wq h)(t:Tune r.G r.L)[Sized h t][Ready s t]:wz h t where
 OK:=s.x6 t
 sat e k:=k.yq e
 bot:=s.cheap_bot.xy
 top:=s.cheap_top.xy
 image f hU:=(hU.io f).1
 ker f hU:=(hU.io f).2
 prod {a b U V} hU hV:=by
  obtain⟨X,v,e⟩:=hU;obtain⟨Y,w,f⟩:=hV
  exact⟨_,og (λi:Probe.solo=>i) (λ _=>a) (λ _=>b) v w IsInternal.id,
   (Ready.lag<|s.prod v.script w.script).trans<|e.prod f⟩
 pi {I} _ {A U} hA hU k:=by
  letI:ZF I:=E2 r.L I
  obtain⟨V,hV,e⟩:=zrT (U:=λ _:Probe.solo=>U)
   (vh _) (vD λT _ _=>hA T) (vD λT _ _=> hU T) λ _=>k
  let j:(Probe.solo:oI):=std PUnit.unit
  exact⟨_,(qL9 (λi:Probe.solo=>i) IsInternal.id
    (λ _=>A) (vh _) (vD λT _ _=>hA T) hV).cheap j,
   (Ready.lag<|hV.Vn j hA).trans<|Film.Same.pi hA (hV.legal j hA) hU<|e j⟩
 Stock:=s.Stock
abbrev low(s:wq h)(t:Tune r.G r.L)[Sized h t][Ready s t]:HX r.L r.sig:=(s.bill t).theater
end wq
end
section
local instance nI21:vk (@vg):= @vg
variable{r:Reel}{h:Hall r}{a b c:r.sig.Wire}
open Obj Cable
variable{t:Tune r.G r.L}{s:wq h}[Sized h t][s.Ready t]
def wj(U:Film h a)(u:(s.low t).Zone a):Prop:=Plays (p:=s.bill t) U u
namespace wj
variable{U V:Film h a}{u v:(s.low t).Zone a}
lemma mem(e:wj U u){o:Obs r.L}(x:(s.low t).Pin o a):((u).contains x)↔((U.montage).contains x):=Plays.watch e x
lemma size(e:wj U u):u.dim=U.len t:=Plays.size e
lemma dim(e:wj U u):t.Span U.montage.dim u.dim:=by rw[e.size];exact U.ZB
lemma le_iff(e:wj U u)(k:wj V v):u<=v↔LeAt (t.zoom ⊤) U.montage V.montage:=dd7.trans<|Plays.incl e k _
lemma eq_iff(e:wj U u)(k:wj V v):u=v↔U.Same t V:=Plays.h5 e k
lemma unique(e:wj U u)(k:wj U v):u=v:=Plays.eq e k
lemma same(e:wj U u)(k:wj V u):U.Same t V:=Plays.same e k
lemma change(e:wj U u)(k:U.Same t V):wj V u:=Plays.yq e k
lemma xy(e:wj U u):s.x6 t U:=Plays.ok e
lemma exists_rep(u:(s.low t).Zone a):∃U,wj U u:=⟨_,wm.play _⟩
lemma of_mem(k:∀x:(s.low t).Pin ⊤ a,((u).contains x)↔((U.montage).contains x)):wj U u:=let ⟨_,e⟩:=exists_rep u
 e.change<|Film.jQ λx=>(e.mem x).symm.trans<|k x
lemma lag(e:wj U u)(k:s.Script U):wj (s.lag U) u:=e.change (wq.Ready.lag k).symm
lemma bot:wj ⊥ (⊥ : (s.low t).Zone a):=wm.u7
lemma prod(e:wj U u){V:Film h b}{v:(s.low t).Zone b}(k:wj V v):wj (U.prod V) (u.prod v):=wm.Xj e k
lemma image(e:wj U u)(f:r.sig.Arr a b):wj (U.image f) (u.image f):=wm.yP e _
lemma ker(e:wj U u)(f:r.sig.Arr a b):wj (U.ker f) (u.ker f):=wm.RV e _
lemma inf(e:wj U u)(k:wj V v):wj (U⊓V) (u⊓v):=of_mem (by simp[e.mem,k.mem];exact λ _=>Iff.symm Obj.Sub.mem_inf)
lemma leak(e:wj U u)(k:wj V v):t.Span (U.montage.leak V.montage) (u.leak v):=by rw[Zone.leak,e.size,(e.inf k).size];exact U.To V
lemma plot{I:Probe}{A:I->r.sig.Wire}{u:∀i,(s.low t).Zone<|A i}:AD u↔∃U,AD U /\ ∀i,wj (U i) (u i):=Plays.plot
lemma zuW{I:oI}[ZF I]{A:I->r.sig.Wire}{u:∀i,(s.low t).Zone<|A i}:lL u↔∃U:∀i,Film h<|A i,lL U /\ ∀i,wj (U i) (u i):=Plays.legal
lemma rplot{I:oI.{3}}{A:I->r.sig.Wire}{u:∀i,(s.low t).Zone<|A i}:(s.low t).rplot u↔∃U,s.Stock U /\ ∀i,wj (U i) (u i):=Iff.rfl
variable{I:qx}[r.L.Small I]{A:I->r.sig.Wire}
 {U:∀i,Film h<|A i} {u:∀i,(s.low t).Zone<|A i}
lemma piZone(e:∀i,wj (U i)<|u i)(hA:lL A)(hU:lL U):wj (Film.pi U) ((s.low t).piZone u):=wm.Wj hA hU e
lemma pi(e:∀i,wj (U i)<|u i)(hA:lL A)(hU:lL U):wj (Film.pi U) (Zone.pi u):=by
 letI:ZF I:=E2 r.L I
 rw[Zone.pi,q9<|And.intro hA<|wj.zuW.mpr ⟨_,hU,e⟩];exact piZone e hA hU
end wj
namespace wq
def project(s:wq h)(t:Tune r.G r.L)[Sized h t][s.Ready t](U:Film h a)(j:s.x6 t U):(s.low t).Zone a:=(s.bill t).cast U j
lemma N2(s:wq h)(t:Tune r.G r.L)[Sized h t][s.Ready t](U:Film h a)(j:s.x6 t U):wj U (s.project t U j):=(s.bill t).plays U j
def roof(s:wq h)(t:Tune r.G r.L)[Sized h t][s.Ready t](a:r.sig.Wire):(s.low t).Zone a:=s.project t ⊤ s.cheap_top.xy
lemma qP6:lL (s.roof t):=vD λ _ _ a=>wj.plot.mpr ⟨_,Film.legal_top.M a,λ _=>s.N2 ..⟩
lemma lM:wj ⊤ (s.roof t a):=s.N2 ..
lemma qV5{o}(x:(s.low t).Pin o a):((s.roof t a).contains x):=by rw[lM.mem,Film.montage_top];exact Sub.mem_top
lemma roof_all(u:(s.low t).Zone a):u<=s.roof t a:=by rw[dd7];exact λx _=>qV5 x
end wq
end
section
local instance nI22:vk (@vg):= @vg
variable{r:Reel}{h:Hall r}{a b c:r.sig.Wire}
open Obj Cable
variable{t:Tune r.G r.L}{s:wq h}[Sized h t][s.Ready t]
instance:Max (Film h a):=⟨λU V=>(U.prod V).image<|Knobs.add _⟩
@[simp] theorem Film.aO(U V:Film h a) (j):(U⊔V).frame j=U.frame j⊔V.frame j:=by change((U.prod V).image<|Knobs.add _).frame j=_;rw[Film.frame_image,dee];change U.frame j⊔V.frame j⊔_=_;exact sup_eq_left.mpr<|(U.lo j).trans le_sup_left
namespace wj
variable{U V:Film h a}{u v:(s.low t).Zone a}
lemma sup(e:wj U u)(d:wj V v):wj (U⊔V) (u⊔v):=(e.prod d).image _
lemma le(e:wj U u)(d:wj V v)(k:∀j,U.frame j<=V.frame j):u<=v:=by
 rw[<-inf_eq_left]
 have h:U⊓V=U:=dc0 λj=>by rw[Film.frame_inf,inf_eq_left.mpr<|k j]
 exact((e.inf d).unique (by rw[h];exact e))
lemma between(e:wj U u)(d:wj V v)(k:∀j,U.frame j<=V.frame j){w}(h:u<=w)(l:w<=v):∃W,wj W w /\ ∀j,U.frame j<=W.frame j/\W.frame j<=V.frame j:=let ⟨Z,g⟩:=exists_rep w
 ⟨U⊔(Z⊓V),by simpa only[inf_eq_left.mpr l,sup_eq_right.mpr h] using e.sup (g.inf d),λj=>by rw[Film.aO,Film.frame_inf];exact⟨le_sup_left,sup_le (k j) inf_le_right⟩⟩
end wj
end
section
local instance nI23:vk (@vg):= @vg
variable{r:Reel}{h:Hall r}{a b c:r.sig.Wire}
open Obj Cable
variable{t:Tune r.G r.L}{s:wq h}[Sized h t][s.Ready t]
open wq
lemma zdT{I:oI}(p:IPred I){α:I->Sort*}(l:∀j:ISub p,α<|ival j)(r:∀j:ISub (otherSide p),α<|ival j):∃x:∀i,α i,(∀j,x (ival j)=l j)/\(∀j,x (ival j)=r j):=by
 classical
 refine⟨λi=>if h:i∈p then ival_isub i h ▸ l (isub i h) else ival_isub i (mem_other.mpr h) ▸ r (isub i<|mem_other.mpr h),?_,?_⟩
 · intro j;dsimp only;rw[dite_eq_left<|ival_mem j]
   apply eq_of_heq;apply(eqRec_heq ..).trans;rw[show isub _ (ival_mem j)=j from ival_inj (ival_isub ..)]
 · intro j;dsimp only;rw[dite_eq_right<|mem_other.mp<|ival_mem j]
   apply eq_of_heq;apply(eqRec_heq ..).trans;rw[show isub _ (ival_mem j)=j from ival_inj (ival_isub ..)]
lemma wq.wealth(s:wq h)(t:Tune r.G r.L)[Sized h t][Ready s t](low:Oracle.Low r.L):(s.low t).Wealth where
 pull g _ h hg:=
  let ⟨_,hU,e⟩:=wj.rplot.mp h
  wj.rplot.mpr ⟨_,hU.pull g hg,λj=>e _⟩
 split {I a u} p _ l r:=by
  obtain⟨L,v,e⟩:=wj.rplot.mp l;obtain⟨R,w,k⟩:=wj.rplot.mp r;obtain⟨U,x,y⟩:=zdT p (α:=λi=>Film h<|a i) L R;refine wj.rplot.mpr ⟨U,?_,?_⟩
  · apply Stock.split p (otherSide p) (λ _=>mem_other)
    ·simpa only[x]
    ·simpa only[y]
  · intro i
    by_cases z:i∈p
    ·rw[<-ival_isub i z,x];exact e _
    ·rw[<-ival_isub i (mem_other.mpr z),y];exact k _
 probe {P a u} ha:=by
  rw[wj.rplot,wj.zuW];constructor
  ·exact λ ⟨_,hU,e⟩=>⟨_,hU.legal ha,e⟩
  · rintro⟨U,hU,e⟩
    obtain⟨_,m,k⟩:=Ready.joint ha hU λi=>(e i).xy;exact⟨_,m,λi=>(e i).change (k i).symm⟩
 length {I P a} g _ hg ha hu:=by
  obtain⟨_,hU,e⟩:=wj.rplot.mp hu;simp only[(e _).size];exact hU.twoWay g a low hg
 prod {I P a b} g _ _ hg ha hb hu hv:=
  let ⟨_,hU,e⟩:=wj.rplot.mp hu;let ⟨_,m,k⟩:=wj.rplot.mp hv
  wj.rplot.mpr ⟨_,og g a b hU m hg,
    λi=>((e i).prod<|k i).lag<|s.prod (hU.script _)<|m.script _⟩
 imageKer {I P a b} g f _ hg ha hb hf hu:=
  let ⟨_,hU,e⟩:=wj.rplot.mp hu;let ⟨img,k⟩:=qL8 g a b f hU hg
  ⟨wj.rplot.mpr ⟨_,img,λi=>((e i).image _).lag<|s.image _<|hU.script _⟩,
   wj.rplot.mpr ⟨_,k,λi=>((e i).ker _).lag<|s.ker _<|hU.script _⟩⟩
 pi {I P D} _ {a} g u hg hD ha hu:=by
  have d:=hD.internal.comp hg
  obtain⟨U,hU,e⟩:=lP d (λi k U=>wj U<|u i k)
    (wj.rplot.mp<|hu _ d.index_internal _ d.boxed_slot)
  have l(i):lL (a<|g i):=ha.A<|legal_all<|g i
  exact wj.rplot.mpr ⟨_,qL9 g hg a hD ha hU,λi=>
    (wj.piZone (e i) (l i)<|hU.legal i<|l i).lag<|hU.Vn i<|l i⟩
end
namespace yc
variable{r:Reel}{q:Cold r.C}(s:yc q){a b:r.sig.Wire}
open Classical
def UH(U:Film s.hall a):=∀ ⦃i j⦄,tick i<=tick j->U.frame i<=U.frame j
def lag(U:Film s.hall a):Film s.hall a:=⟨λj=>if tick j=0 then ⊥ else U.still (prev j),vD λT _ j=>plot_ite (wb ((legal_internal_eq.M<|wR qt).A<|yd.M j) 0) (Sub.legal_bot.M<|(s.hall.legal_room.M<|wR a).A j)<|U.legal_still.M<|pj.M j⟩
lemma mc(U:Film s.hall a)(j):(s.lag U).still j=if tick j=0 then ⊥ else U.still (prev j):=rfl
lemma iE(U:Film s.hall a)(j):(s.lag U).frame j=if tick j=0 then (bay a).den else U.frame (prev j):=by
 rw[Film.frame,mc]
 split <;> rfl
variable{U:Film s.hall a}
lemma zqQ(h:s.UH U):s.UH (s.lag U):=by
 intro i j le;rw[iE,iE]
 split
 · split;exact vF
   exact U.lo _
 · rename_i hi
   have hj:tick j≠0:=ne_of_gt<|(lt_of_le_of_ne (bounds i).1<|Ne.symm hi).trans_le le;rw[BJ hj];apply h;linarith[RQ hi,RQ hj]
lemma delay(h:s.UH U):(s.lag U).Same s.meter U:=by
 have e:LeAt (s.meter.zoom ⊤) (s.lag U).montage U.montage:=by
  apply LeAt.of_le;rw[<-Sub.zone_le,Film.montage_zone,Film.montage_zone];refine Zone.pi_mono ?_ (vh<|core a) ((Film.legal_frame.A<|legal_all a).A<|legal_all U);intro j;rw[iE]
  split
  ·exact U.lo _
  · rename_i w;apply h;linarith[RQ w]
 refine⟨e,(Film.detect e _).mpr ?_⟩;rw[vanish_top,sub_eq_zero]
 obtain⟨k,w⟩:=s.qMc (f:=λj=>(U.still j).dim)
  (g:=λj=>((s.lag U).still j).dim)
  (vD λT _ i=>(Sub.legal_dim.M<|(s.hall.legal_room.M<|wR a).A i).A<|U.legal_still.M i)
  (vD λT _ i=>(Sub.legal_dim.M<|(s.hall.legal_room.M<|wR a).A i).A<|(s.lag U).legal_still.M i)
  (λj=>by rw[mc];split;exact Sub.dim_bot;rfl)
 have sl:=s.zHv<|(s.Eu a).of_le (U.still k).dim_nonneg<|Sub.dim_mono le_top;rw[<-add_zero ((s.lag U).len s.meter)];apply U.ZB.eq<|(s.lag U).ZB.add sl;have d:=s.hall.legal_room.A<|legal_all a;rw[Film.montage,Film.montage,Sub.dim_pi U.still d U.legal_still,Sub.dim_pi (s.lag U).still d (s.lag U).legal_still];exact w.symm
def spool:wq s.hall where
 compiler:=q.toCompiler
 budget:=s.budget
 cap:=s.start+16+64*(s.n:qt)
 pos:=s.YV
 capped j:=by unfold budget;linarith[(bounds j).2]
 cap_nonneg:=by
  have:0<=(s.n:qt):=by generalize s.n=n;(refine(w5 (ad MB n) _) ?_;rintro⟨_,n⟩);positivity
  linarith[s.nonneg]
 wall:=s.wall
 Script:=s.UH
 bot:=by intro _ i j _;exact vF
 top:=by intro _ i j _;exact vF
 image f h _ _ le:=by
  rw[Film.frame_image,Film.frame_image];exact sup_le_sup (Zone.image_mono _<|h le) vF
 ker f h _ _ le:=by
  rw[Film.frame_ker,Film.frame_ker];intro z x;simp only[ddT];exact λk=>⟨h le k.1,k.2⟩
 prod h k _ _ le:=by
  rw[dee,dee];intro z x w;have v:=Zone.mem_prod.mp w;exact Zone.mem_prod.mpr ⟨h le v.1,k le v.2⟩
 pi hA hU h _ j le:=by
  rw[Film.frame_pi hA hU,Film.frame_pi hA hU]
  exact Zone.pi_mono (λi=>h i le) (vD λ _ _ i=>legal_core.M<|hA.M i)
    (vD λT _ i=>((Film.legal_frame.M<|hA.M i).A<|hU.M i).A<|wR j)
 lag:=s.lag
 lag_script:=s.zqQ
 lag_rush b run _ g hg j hj:=by
  obtain⟨j,rfl⟩:=hj
  letI:wc r.G (HFin s.n):=W3 s.mod
  letI:ZF (HFin s.n):=E2 r.G _
  refine q.piece (λk=>tick (j k)=0)
    (internal_equality (yd.internal.comp<|dcF j)<|q6 _ 0) ?_ ?_
    (b g hg _<|dcF j)<|run g hg (λk=>prev<|j k)<|pj.internal.comp<|dcF j
  ·intro k h;rw[iE,q9 h];exact⟨rfl,vF⟩
  · intro k h;rw[iE,BJ h];refine⟨rfl,?_⟩
    unfold budget;linarith[RQ h]
end yc
section
variable{r:Reel}{h:Hall r}{a b c:r.sig.Wire}{t:Tune r.G r.L}[h.B.Rolls](q:Hot h.B)
lemma Hot.every{P:Probe}{A:P->r.sig.Wire}{U:∀p,Film h<|A p}(hA:lL A)(hU:lL U):Rush q.toCompiler (λ _=>0) U:=by
 have:ZF h.J:=E2 r.G h.J
 let K:Probe:=⟨(ProdObj P h.J),inferInstance⟩;intro I g v j w
 have s:=q.supply (a:=λk:K=>core<|A<|ifst k)
  (Z:=λk=>(U<|ifst k).frame<|isnd k)
  (vD λ _ _ i=>legal_core.M<|hA.M<|legal_ifst.M i)
  (vD λ _ _ i=>((Film.legal_frame.M<|hA.M<|legal_ifst.M i).A<|hU.M<|legal_ifst.M i).A<|legal_isnd.M i)
 let l(p:I->P) (j:I->h.J):=q.Fast (λ _=>0) λi=>(U<|p i).frame<|j i
 have t:l (λi=>ifst<|ipair (g i)<|j i) (λi=>isnd<|ipair (g i)<|j i):=s.pull (λi=>ipair (g i)<|j i)
   (by obtain⟨_,rfl⟩:=v;obtain⟨_,rfl⟩:=w;exact pair_internal _ _)
 simpa only[ifst_ipair,isnd_ipair] using t
def Hot.spool:wq h where
 compiler:=q.toCompiler
 budget _:=0
 cap:=0
 pos _:=vF
 capped _:=vF
 cap_nonneg:=vF
 wall hA:=⟨q.every hA (vD λ _ _ i=> Film.legal_bot.M<|hA.M i),
  q.every hA (vD λ _ _ i=>Film.legal_top.M<|hA.M i)⟩
 Script _:=True
 bot:=trivial
 top:=trivial
 image:=by intros;trivial
 ker:=by intros;trivial
 prod:=by intros;trivial
 pi:=by intros;trivial
 lag U:=U
 lag_script:=by intros;trivial
 lag_rush:=by
  intro I A U _ k K g v j w;exact q.reset<|k g v j w
instance:(Hot.spool q).Ready t where
 lag _:= .refl
 joint hA hU _:=⟨_,⟨λ _=>trivial,q.every hA hU⟩,λ _=> .refl⟩
lemma Hot.xy(t:Tune r.G r.L)(U:Film h a):(Hot.spool q).x6 t U:=wq.Cheap.xy ⟨λ _=>trivial,q.every (vh _)<|vh _⟩
end
section
local instance nI24:vk (@vg):= @vg
variable{r:Reel}{h:Hall r}{a b c:r.sig.Wire}
open Obj Cable
variable{t:Tune r.G r.L}[h.B.Rolls]{q:Hot h.B}
namespace Film
def roll(U:Film h a)(X:r.G.R):Film h a:=⟨λj=>(U.still j).roll X,vD λT _ j=>((Sub.legal_roll.M<|(h.legal_room.M<|wR a).A j).A<|U.legal_still.M j).A<|wR X⟩
def back(U:Film h a)(X:r.G.R):Film h a:=⟨λj=>(U.still j).back X,vD λT _ j=>((Sub.legal_back.M<|(h.legal_room.M<|wR a).A j).A<|U.legal_still.M j).A<|wR X⟩
lemma legal_roll:lL (λa=> @roll r h a _):=by
 refine vD λ _ _ a=>vB λ _ p _ U=>vB λ _ l _ X=>?_;refine vB λ _ w _ j=>?_;have c:=((a.R p).R l).R w
 exact((Sub.legal_roll.M<|(h.legal_room.M c).A j).A<|((legal_still_fn.M c).A<|(U.R l).R w).A j).A (X.R w)
lemma legal_back:lL (λa=> @back r h a _):=by
 refine vD λ _ _ a=>vB λ _ p _ U=>vB λ _ l _ X=>?_;refine vB λ _ w _ j=>?_;have c:=((a.R p).R l).R w
 exact((Sub.legal_back.M<|(h.legal_room.M c).A j).A<|((legal_still_fn.M c).A<|(U.R l).R w).A j).A (X.R w)
lemma qC4(U:Film h a)(X j):(U.roll X).frame j=(U.frame j).roll X⊔h.d.get a j:=rfl
lemma qC1(U V:Film h a)(X j):(U⊓V.back X).frame j=(U.frame j).rollPre X (V.frame j):=Sub.zone_inf_back (U.still j) (V.still j) X
@[simp] theorem jK(U:Film h a) (X):(U.roll X).montage=U.montage.roll X:=(Sub.roll_pi (V:=U.still) (t:=X) (h.legal_room.A<|legal_all a) U.legal_still).symm
@[simp] theorem ZO(U:Film h a) (X):(U.back X).montage=U.montage.back X:=(Sub.back_pi (V:=U.still) (t:=X) (h.legal_room.A<|legal_all a) U.legal_still).symm
end Film
abbrev Hot.fire(q:Hot h.B)(t:Tune r.G r.L)[Sized h t]:=(Hot.spool q).low t
variable[Sized h t]
def Hot.oL(q:Hot h.B)(t:Tune r.G r.L)[Sized h t](U:Film h a):(q.fire t).Zone a:=(Hot.spool q).project t U<|q.xy t U
lemma Hot.screen(q:Hot h.B)(t:Tune r.G r.L)[Sized h t](U:Film h a):wj U (q.oL t U):=(Hot.spool q).N2 ..
lemma Hot.qmU:lL (λa=>q.oL (a:=a) t):=vD λ _ _ a=>vB λ _ r _ u=>wj.plot.mpr ⟨_,u,λ _=>Hot.screen ..⟩
def turn(u:(q.fire t).Zone a)(x:r.L.R):=q.oL t<|(wj.exists_rep u).choose.roll<|t.climb x
def returnTo(u:(q.fire t).Zone a)(x:r.L.R):=q.oL t<|(wj.exists_rep u).choose.back<|t.climb x
variable{o:Obs r.L}
abbrev run(p:(q.fire t).Pin o a)(x:r.L.R):(q.fire t).Pin o a:=El.roll p<|t.climb x
lemma qWc(p:(q.fire t).Pin o a)(u:(q.fire t).Zone a)(x):((turn u x).contains p)↔∃y,(u).contains y/\run y x=p:=by rw[turn,(q.screen t _).mem,Film.jK];refine Sub.mem_roll.trans ?_;exact exists_congr λy=>and_congr ((wj.exists_rep u).choose_spec.mem y).symm Iff.rfl
lemma aP(p:(q.fire t).Pin o a)(u:(q.fire t).Zone a)(x):((returnTo u x).contains p)↔((u).contains<|run p x):=by rw[returnTo,(q.screen t _).mem,Film.ZO];refine Sub.mem_back.trans ?_;exact((wj.exists_rep u).choose_spec.mem _).symm
variable[Steady h t]{U:Film h a}{u:(q.fire t).Zone a}{X:r.G.R}{x:r.L.R}
lemma Kq(e:wj U u)(k:t.Fix X x):wj (U.roll X) (turn u x):=by
 refine(wj.of_mem (U:=U.roll<|t.climb x) λp=> ?_).change ?_
 · rw[qWc,Film.jK]
   refine Iff.trans ?_ Sub.mem_roll.symm;exact exists_congr λy=>and_congr (e.mem y) Iff.rfl
 · rw[Film.Same,Film.jK,Film.jK]
   exact⟨Qm _ (t.CI _) k,Qm _ k<|t.CI _⟩
lemma tk(e:wj U u)(k:t.Fix X x):wj (U.back X) (returnTo u x):=by
 refine(wj.of_mem (U:=U.back<|t.climb x) λp=> ?_).change ?_
 · rw[aP,Film.ZO]
   refine Iff.trans ?_ Sub.mem_back.symm;exact e.mem _
 · rw[Film.Same,Film.ZO,Film.ZO]
   exact⟨Vt _ (t.CI _) k,Vt _ k<|t.CI _⟩
lemma legal_turn:lL (λa=>turn (a:=a) (q:=q) (t:=t)):=by
 refine vD λ _ Z W=>vB λ _ X Q T=>vB λP N x v=> ?_;let A:=λj=>Z<|X<|N j;have h:AD A:=(W.R X).R N;let u:=λj=>Q<|N j;have l:AD u:=T.R N;obtain⟨U,s,e⟩:=wj.zuW.mp l.asLegal;obtain⟨Y,r,k⟩:=t.af v.asLegal
 exact wj.plot.mpr ⟨_,((Film.legal_roll.M h).A<|dbS.mpr s).A<|dbS.mpr r,λi=>Kq (e i)<|k i⟩
lemma qmO:lL (λa=>returnTo (a:=a) (q:=q) (t:=t)):=by
 refine vD λ _ Z W=>vB λ _ X Q T=>vB λP N x v=> ?_;let A:=λj=>Z<|X<|N j;have h:AD A:=(W.R X).R N;let u:=λj=>Q<|N j;have l:AD u:=T.R N;obtain⟨U,s,e⟩:=wj.zuW.mp l.asLegal;obtain⟨Y,r,k⟩:=t.af v.asLegal
 exact wj.plot.mpr ⟨_,((Film.legal_back.M h).A<|dbS.mpr s).A<|dbS.mpr r,λi=>tk (e i)<|k i⟩
instance:(q.fire t).Rolls where
 run:=run
 push:=turn
 pull u x v:=u⊓returnTo v x
 run_nonpos x _ l:=El.roll_nonpos x<|t.qnZ l
 run_run x _ _ l k:=by
  unfold run;rw[t.qnX];exact El.roll_roll x (t.Yw l)<|t.Yw k
 run_add _ _ _:=El.add_roll ..
 act_run f _ _:=(h.shift f).apply_roll ..
 run_mem p x u:=by
  obtain⟨_,e⟩:=wj.exists_rep u;rw[e.mem,e.mem];exact Sub.roll_mem _ _
 mem_push p x u:=qWc p u x
 mem_pull p x u v:=by rw[Zone.mem_inf,aP]
 dim_pull x u v:=by
  obtain⟨_,e⟩:=wj.exists_rep u;obtain⟨_,k⟩:=wj.exists_rep v;rw[eq_sub_iff_add_eq,GV,<-eq_sub_iff_add_eq];apply((Kq e<|t.CI x).leak k).eq (e.leak<|tk k<|t.CI x);rw[Film.jK,Film.ZO,Sub.leak_roll]
 legal_run o x:=vD λ _ _ a=>(El.legal_roll (s:=t.zoom o)<|t.climb x).M<|h.legal_box.M a
 legal_push:=legal_turn
 legal_pull:=by
  refine vD λ _ _ a=>vB λ _ r _ u=>vB λ _ s _ x=>vB λ _ w _ v=>?_;have z:=((a.R r).R s).R w
  exact(((Zone.legal_inf (C:=q.fire t)).M z).A<|(u.R s).R w).A
   ((((qmO (q:=q) (t:=t)).M z).A v).A<|x.R w)
end
section
local instance nI25:vk (@vg):= @vg
variable{r:Reel}{h:Hall r}{a b c:r.sig.Wire}
open Obj Cable
variable{t:Tune r.G r.L}[h.B.Rolls]{q:Hot h.B}[Sized h t][Steady h t]
lemma wj.roll{U:Film h a}{u:(q.fire t).Zone a}(e:wj U u){X x}(k:t.Fix X x):wj (U.roll X) (u.roll x):=Kq e k
lemma wj.rollPre{U V:Film h a}{u v:(q.fire t).Zone a}(e:wj U u)(k:wj V v){X x}(d:t.Fix X x):wj (U⊓V.back X) (u.rollPre x v):=e.inf<|tk k d
end
namespace yc
variable{r:Reel}{q:Cold r.C}(s:yc q){a b:r.sig.Wire}
local instance nI26:vk (@vg):= @vg
def mask(Y:s.J->r.C.Zone (core a))(j k:s.J):=if tick k<=tick j then Y k else ⊥
lemma legal_mask:lL (@mask r q s):=by
 refine vD λ _ _ a=>vB λ _ p _ Y=>vB λ _ l _ j=>vB λ _ w _ k=>?_
 exact plot_ite (legal_truth.M<|G2 (λx y:ℝ=>x<=y) (yd.M k)<|yd.M<|j.R w) (((Y.R l).R w).A k)
  (Zone.legal_bot.M<|legal_core.M<|((a.R p).R l).R w)
def plate(Y:s.J->r.C.Zone (core a))(j:s.J):=(Zone.pi<|s.mask Y j).image<|Knobs.codiag _ _
lemma c8:lL (@plate r q s):=by
 refine vD λ _ A a=>vB λ _ p _ Y=>vB λT l _ j=>?_;have d:=(a.R p).R l;have e:=legal_core.M d;have i:=v2 s.J T;have h:=vd λ _:T=>@Sig.arity _ r.K s.J inferInstance;have b: AD (λi:T=>λ _:s.J=>core<|A<|p<|l i):=vB λ _ w _ _=>e.R w;have u:=((Knobs.Coherent.legal_pi.M i).A h).A b
 exact((((Zone.legal_image.M u).A e).A<|(((Zone.legal_pi.M i).A (vd λ _:T=>inferInstanceAs<|wc r.G s.J)).A b).A<|((s.legal_mask.M d).A<|Y.R l).A j).A<|((Knobs.legal_codiag.M i).A h).A e)
def YS(Y:s.J->r.C.Zone (core a))(h:lL Y):Film s.hall a:=Film.showFrames (λj=>(s.plate Y j⊓(bay a).num)⊔(bay a).den) (vD λT _ j=>let x:=v2 (core a) T;((Zone.legal_sup.M x).A<|((Zone.legal_inf.M x).A<|((s.c8.M<|wR a).A<|h T).A j).A<|v2 (bay a).num T).A<|v2 (bay a).den T)
 (λ _=>le_sup_right) λ _=>sup_le inf_le_right (bay a).le
lemma qtV{Y:s.J->r.C.Zone (core a)}(hY:lL Y):s.UH (s.YS Y hY):=by
 intro i j le
 have m(k):s.mask Y i k<=s.mask Y j k:=by
  unfold mask;split
  · rename_i h;rw[q9<|h.trans le]
  ·exact bot_le
 have p:s.plate Y i<=s.plate Y j:=Zone.image_mono _<|Zone.pi_mono m (vh<|core a)<|((s.legal_mask.A<|legal_all a).A hY).A<|legal_all j;exact sup_le_sup (inf_le_inf p vF) vF
lemma qM1{Y:s.J->r.C.Zone (core a)}(h:lL Y)(j):Y j<=s.plate Y j:=by
 refine dd7.mpr λx k=>db6.mpr
   ⟨r.C.act (Knobs.single (λ _=>core a) j) x, ?_, ?_⟩
 · rw[Zone.mem_pi (vh<|core a)<|((s.legal_mask.A<|legal_all a).A h).A<|legal_all j]
   intro i;by_cases e:i=j
   · subst i;rw[Pin.eval_act_single_self<|vh<|core a,mask,q9 vF]
     exact k
   ·rw[Pin.eval_act_single_of_ne e<|vh<|core a];simp
 ·rw[<-HX.act_comp,Knobs.Coherent.codiag_single,HX.act_id]
lemma positive{Y:s.J->r.C.Zone (core a)}(l:lL Y){U:Film s.hall a}(e:Y=U.frame)(h:s.UH U):s.YS Y l=U:=by
 subst Y;apply dc0;intro j
 have e:s.plate U.frame j=U.frame j:=by
  refine vt ?_ (s.qM1 l j);refine le_trans ?_ (Zone.image_codiag_le s.J<|U.frame j);refine Zone.image_mono _<|Zone.pi_mono (λk=> ?_) (vh<|core a)<|vh<|U.frame j;unfold mask;split
  ·exact h ‹_›
  ·exact bot_le
 change(s.plate U.frame j⊓_⊔_)=_;rw[e]
 erw [inf_eq_left.mpr<|U.hi j,sup_eq_left.mpr<|U.lo j]
def TY{I:oI.{3}}{A:I->r.sig.Wire}(Y:∀i,s.J->r.C.Zone (core<|A i)):Prop:=∀ ⦃K:oI.{3}⦄ (u:K->I),iN u -> ∀j:K->s.J,iN j->q.Fast (λk=>s.budget<|j k) (λk=>Y (u k)<|j k)
lemma leg{I:oI.{3}}{A:I->r.sig.Wire}{Y:∀i,s.J->r.C.Zone (core<|A i)}(h:s.TY Y)(i):lL (Y i):=by refine vD λP j k=> ?_;exact dbS.mpr<|(h (λ _=>i) (q6 _ i) j k.internal).legal<|vh _
lemma stock{I:oI.{3}}{P:Probe}(g:I->P)(A:P->r.sig.Wire){Y:∀i,s.J->r.C.Zone (core<|A<|g i)}(f:s.TY Y)(hg:iN g)(hA:lL A):s.spool.Stock (λi=>s.lag<|s.YS (Y i)<|s.leg f i):=by
 refine wq.DO g A ?_ (λ _=>vF) (λ _=>s.qtV _) hg hA;intro K u z j o
 have t:=q.toCompiler.fast_pi _
  (λp (_:s.J)=>core<|A p) (λk=>s.mask (Y<|u k)<|j k)
  (λk=>s.YV<|j k)
  (by
   intro M v Z k E
   refine q.piece (λm=>tick (k m)<=tick (j<|v m)) ?_ ?_ ?_
     (f _ (z.comp Z) k E.internal)
     ((q.bot (a:=λp=>core<|A p) (vD λ _ _ i=> legal_core.M<|hA.M i)).pull _<|hg.comp<|z.comp Z)
   · letI:wc r.G (HFin s.n):=W3 s.mod
     letI:ZF (HFin s.n):=E2 r.G _
     exact RichMeta.predicate_truth<|RichMeta.internal_map₂ (λa b:ℝ=>a<=b) (yd.internal.comp E.internal)<|yd.internal.comp<|o.comp Z
   ·intro m e;exact⟨q9 e,s.old e⟩
   ·intro m e;exact⟨BJ e,s.YV _⟩) (hg.comp z) (vh _)
   (vD λ _ _ i=>vB λ _ p _ _=> legal_core.M<|(hA.M i).R p)
 have x:lL (λp=>core<|A p):=vD λ _ _ i=>legal_core.M<|hA.M i
 have y:=t.image _ _ (λp=>core<|A p) (λ _=>Knobs.codiag _ _) (hg.comp z)
  (vD λT _ i=>((Knobs.Coherent.legal_pi.M<|wR s.J).A (vd λ _:T=>@Sig.arity _ r.K s.J inferInstance)).A (vB λ _ w _ _=>(x.M i).R w)) x
  (vD λT _ i=>((Knobs.legal_codiag.M<|wR s.J).A (vd λ _:T=>@Sig.arity _ r.K s.J inferInstance)).A<|x.M i)
 have c:=(s.wall hA).2 _ (hg.comp z) j o;have d:=(s.wall hA).1 _ (hg.comp z) j o;have h:=y.inf _ (λp=>core<|A p) (c.relax (by intro;linarith)) (hg.comp z) x
 have l:=h.sup _ (λp=>core<|A p) (d.relax (by intro;linarith)) (hg.comp z) x
 exact l.relax (by intro k;change _<=s.budget (j k)+64;linarith)
end yc
namespace Tune
variable{G L:sC}{t:Tune G L}{C:L.R}{X Y:G.R}
open Oracle Filter NSA.Pin21
def clip(t:Tune G L)(C:L.R)(X:G.R):=L.res<|min C.val (X/t.unit).val
lemma NM(h:0<=X):(eG L.v (min C.val (X/t.unit).val) (t.clip C X).val):=A1 (by
 have:0<=X/t.unit:=qd h t.pos.le
 have j:0<=(X/t.unit).val:=by rw[<-qR (G:=G)];exact vr.mpr this
 rcases le_total C.val (X/t.unit).val with e|e
 ·rw[min_eq_left e];exact C.mod
 rw[min_eq_right e];exact C1 C.mod j e)
lemma clip_le(h:0<=X):(lE L.v ((t.clip C X).val) (X/t.unit).val):=by exact(NM (C:=C) (t:=t) h).symm.le.trans (vz (dck ..))
lemma clip_mono(h:0<=X)(e:X<=Y):t.clip C X<=t.clip C Y:=by
 have:X/t.unit<=Y/t.unit:=by gcongr;exact t.pos.le
 apply dbI.mpr
 exact(NM (C:=C) (t:=t) h).symm.le.trans ((vz<|min_le_min vF<|vr.mpr this).trans (NM (C:=C) (t:=t)<|h.trans e).le)
lemma qn9(h:0<=X){x}(w:t.Span X x):t.clip C X<=x:=by unfold Span at w;exact dbI.mpr<|(clip_le (C:=C) (t:=t) h).trans<|AlmostEq.le w
lemma qob(h:0<=X)(k:t.clip C X<C):t.Span X (t.clip C X):=by
 unfold Span;have a:=NM (C:=C) (t:=t) h
 rcases le_total C.val (X/t.unit).val with e|e
 · rw[min_eq_left e] at a
   exact(k.ne (deA.mpr a).symm).elim
 rwa[min_eq_right e] at a
private lemma pair{r s:Read}{S:Site}{x:L.R}(j:Safe S L r)(l:Safe S L s)(h:(eG L.v (max (master.eval r)<|master.eval s) x.val)):Offers S (either (Oracle.single r)<|Oracle.single s) x:=by
 constructor
 ·simp[mem_either,j,l]
 · simp only[mem_either,Oracle.mem_single]
   rintro _ (rfl|rfl)
   ·exact(vz (q8 ..)).trans h.le
   ·exact(vz (AU ..)).trans h.le
 · rcases le_total (master.eval r) (master.eval s) with k|k
   ·exact⟨s,by simp[mem_either],by rwa[max_eq_right k] at h⟩
   ·exact⟨r,by simp[mem_either],by rwa[max_eq_left k] at h⟩
lemma zeX(Z:Low L)(U:Thin G.v){I:oI}{F:I->G.R}{c:I->L.R}(V:Readout F (λ _ x=>0<=x))(P:∀i,0<=F i)(g:Global c):Penalty (λi=>t.clip (c i)<|F i):=by
 obtain⟨r,Q,S⟩:=V;obtain⟨b,s⟩:=g
 have hm:iN (λi=>either (Oracle.single<|iconst _ (-b i))<|Oracle.single (-(t.unit.val⁻¹•(r i)))):=by
   have p:iN (λa:Hy ℝ=>iconst Worlds a):=fixed_internal (λj=>rep_std j ℝ) rep_read _ (λa _=>a)
      (λh=>rep_iconst (rep_std _ Oracle.World) (rep_std _ ℝ) h)
   obtain⟨v,W⟩:∃v:Arr I Read, ∀i w,v i w = -(t.unit.val⁻¹*r i w):=by
     (refine(w7 (aB (aB (aB pS I) r) t.unit.val⁻¹) _) ?_;rintro⟨⟨⟨_,I⟩,r⟩,u⟩)
     dsimp only;exact⟨λi w=> -(u*r i w),λ _ _=>rfl⟩
   have q:iN (λi=> -(t.unit.val⁻¹•(r i))):=by
     refine⟨v,funext λi=>arr_ext λw=> ?_⟩;rw[W,Arr.neg_apply,Arr.smul_apply]
   have f:iN (λi=> -b i):=⟨-b,funext λi=>(Arr.neg_apply b i).symm⟩;obtain⟨a,E⟩:=single_internal.comp<|p.comp f;obtain⟨d,T⟩:=single_internal.comp q
   exact(congrArg₂ (λx y:I->Menu=>iN λi=>either (x i)<|y i) E T).mpr
     (either_internal a d)
 refine Reward.of_menus (hm:=hm) ⟨_,S⟩ (λi=>either (Oracle.single<|iconst _ (-b i))<|Oracle.single (-(t.unit.val⁻¹•(r i)))) λi=> ?_;apply pair
 · exact⟨λ _ _ _=>by rw[Observer.eval_const];exact Z.guarded<|Scale.Mod.neg<|(s i).bounded (c i).mod,
     λn=>(n Z).elim⟩
 · refine⟨λ _ z k=> ?_,λn=>(n Z).elim⟩
   obtain⟨m,h⟩:=k i;rw[Observer.eval_neg,Observer.eval_smul,<-div_eq_inv_mul];have:0<=G.res (z.eval<|r i)/t.unit:=qd h t.pos.le;have e:=t.rV<|A1 m;have o:=e.bounded (G.res (z.eval<|r i)/t.unit).mod;refine⟨λa=>U<|Grow.change a<|Grow.negLeft o,?_⟩
   have l:0<=(G.res (z.eval<|r i)/t.unit).val:=by
     rw[<-qR (G:=G)];exact vr.mpr this
   have b:=(e.shrink (show G.Mod L.v from t.le)).neg.max<|ddw 0;rw[max_eq_right<|neg_nonpos.mpr l] at b;exact λa=>Z<|Grow.change a<|b.bounded L.mod_zero
 · rw[Observer.eval_const,Observer.eval_neg,Observer.eval_smul,<-div_eq_inv_mul]
   have e:=(t.rV<|Q i).shrink (show G.Mod L.v from t.le);rw[Scale.R.val_neg,<-neg_inf];exact(((s i).min e).trans<|NM (t:=t) (C:=c i)<|P i).neg
end Tune
namespace yc
variable{r:Reel}{q:Cold r.C}(s:yc q){a b:r.sig.Wire}
lemma shelf{P:Probe}{A:P->r.sig.Wire}(hA:lL A):Nonempty (s.spool.Shelf A):=by
 have:ZF s.J:=E2 r.G _
 obtain⟨d⟩:=q.zcl (A:=λp=>core<|A p)
  s.qOh (vD λ _ _ i=>Cable.legal_core.M<|hA.M i) λj=>⟨s.YV j,s.budget_ok j⟩
 let Y(p:P) (t:(Arr s.J d.T)) j:=d.zone p j<|t j
 have w{I:oI.{3}} {g:I->P} {k:I->((Arr s.J d.T))}
   (hg:iN g) (hk:iN k):s.TY (λi=>Y (g i)<|k i):=by
  intro K u y j z;refine d.fast _ _ _ (hg.comp y) z ?_;obtain⟨k,rfl⟩:=hk;obtain⟨u,rfl⟩:=y;obtain⟨j,rfl⟩:=z
  suffices h:∃f:Arr K d.T, ∀x,k (u x) (j x)=f x from
   h.elim λf m=>⟨f,funext m⟩
  refine(w8 (ad (ad (ad (ad (ad (ad (ad MB I) K) s.n) d.T) k) u) j) _) ?_;rintro⟨⟨⟨⟨⟨⟨⟨_,I⟩,K⟩,n⟩,T⟩,k⟩,u⟩,j⟩;exact⟨λx=>k (u x)<|j x,λ _=>rfl⟩
 have leg(p t):lL (Y p t):=s.leg (w (g:=λ _:Probe.solo=>p) (k:=λ _=>t) (q6 _ p)<|q6 _ t)<|std PUnit.unit
 refine⟨{T:=_,give:=λp t=>s.lag (s.YS (Y p t)<|leg p t),ne:=d.ne.elim (λx=>(q6 s.J x).elim λf _=>⟨f⟩),stock:=λg _ hg hk=>s.stock g A (w hg hk) hg hA,cover:= ?_}⟩;intro I g U hg o
 obtain⟨t,⟨t,rfl⟩,l⟩:=d.cover (λx:(ProdObj I s.J)=>g<|ifst x) isnd
  (hg.comp dd0) second_internal _
  (o.rush ifst dd0 isnd second_internal)
 obtain⟨k,v⟩:∃k:(Arr I (Arr s.J d.T)), ∀i j,k i j=t (ipair i j):=by
  (refine(w8 (ad (ad (ad (ad MB I) s.n) d.T) t) _) ?_;rintro⟨_,t⟩);exact⟨λi j=>t (i,j),λ _ _=>rfl⟩
 refine⟨k,dcF _,λi=>vW s.lag<|s.positive (leg _ _) (funext λj=> ?_)<|o.script i⟩;unfold Y;rw[v];specialize l<|ipair i j;rw[ifst_ipair,isnd_ipair] at l;exact l
instance:s.spool.Ready s.meter where
 lag:=s.delay
 joint:=by
  intro P A U hA hU h;obtain⟨m⟩:=s.shelf hA
  obtain⟨_,u⟩:=q.supply (Z:=λp=>(U p).montage.zone)
   (vD λ _ _ i=>Obj.legal_wire.M<|s.hall.legal_box.M<|hA.M i)
   (vD λ _ _ i=>(Obj.Sub.legal_zone.M<|s.hall.legal_box.M<|hA.M i).A
    ((Film.legal_montage.M<|hA.M i).A<|hU.M i))
  exact m.fit s.low s.delay hA ⟨_,u⟩ h
end yc
section
variable{G:sC}{K:Sig G}{C:HX G K} [C.Wealth]
 {P:Probe} {A:P->K.Wire}
lemma qi0{I:Obj.{3}}{g:I->P}(hg:iN g)(hA:lL A){U:∀i,C.Zone<|A<|g i}(hU:C.rplot U){V W:∀p,C.Zone<|A p}(hV:lL V)(hW:lL W):C.rplot (λi=>U i⊓V (g i)⊔W (g i)):=by have m:=Wealth.prod g hg hA hA hU<|Wealth.pull g hA.petit ((Wealth.probe hA).mpr hV) hg;have h:lL (λp=>vq (A p)<|A p):=vD λ _ _ i=>(Knobs.Coherent.legal_prod.M<|hA.M i).A<|hA.M i;have k:=(Wealth.imageKer g (λ _=>Knobs.sub _) hg h hA (vD λ _ _ i=>Knobs.legal_sub.M<|hA.M i) m).2;have j:=(Wealth.imageKer g (λ _=>Knobs.fst _ _) hg h hA (vD λ _ _ i=>(Knobs.Coherent.legal_fst.M<|hA.M i).A<|hA.M i) k).1;have n:=Wealth.prod g hg hA hA j<|Wealth.pull g hA.petit ((Wealth.probe hA).mpr hW) hg;exact(Wealth.imageKer g (λ _=>Knobs.add _) hg h hA (vD λ _ _ i=>Knobs.legal_add.M<|hA.M i) n).1
lemma qWs(X:P->C.Obj)(j:lL X)(h:Minted (λp=>C.Zone (X p).wire)):Minted (λp=>(X p).Sub):=by
 obtain⟨m⟩:=h
 let F p t:(X p).Sub:=⟨m.get p t⊓(X p).num⊔(X p).den,le_sup_right,sup_le inf_le_right (X p).le⟩
 have e{p t} {x:(X p).Sub} (h:x.zone=m.get p t):x=F p t:=by
  apply db1;change _=m.get p t⊓_⊔_;rw[<-h,inf_eq_left.mpr x.hi,sup_eq_left.mpr x.lo]
 exact⟨{
  T:=_
  ne:=m.ne
  get:=F
  surj:=λp x=>let ⟨_,k⟩:=m.surj p x.zone;⟨_,(e k.symm).symm⟩
  rich:=λ _ _ v y=>
   let ⟨a,b⟩:=rich_zone_iff.mp<|m.rich _ _ v y
   rich_sub_iff.mpr<|rich_zone_iff.mpr ⟨a,qi0 (A:=λp=>(X p).wire) (V:=λp=>(X p).num) (W:=λp=>(X p).den) v (vD λ _ _ i=>Obj.legal_wire.M<|j.M i) b (vD λ _ _ i=>Obj.legal_num.M<|j.M i) (vD λ _ _ i=>Obj.legal_den.M<|j.M i)⟩
  lift:=λ _ _ v z=>
   let ⟨_,y,w⟩:=m.lift _ _ v<|rich_sub_iff.mp z
   ⟨_,y,funext λi=>e<|congrFun w i⟩
  }⟩
end
section
variable{r:Reel}{h:Hall r}{s:wq h}{a:r.sig.Wire}
 {t:Tune r.G r.L} [Sized h t] [s.Ready t]
lemma wj.cheap(u:(s.low t).Zone a):∃U,s.Cheap U/\wj U u:=let ⟨_,e⟩:=wj.exists_rep u;let ⟨_,hU,w⟩:=e.xy
 ⟨_,hU,e.change w.symm⟩
lemma wq.Shelf.mint[(s.low t).Wealth]{P:Probe}{A:P->r.sig.Wire}(m:s.Shelf A)(hA:lL A):Minted (λp=>(s.low t).Zone<|A p):=⟨{ T:=_,ne:=m.ne,get:=λp k=>s.project t (m.give p k) (m.cheap p k).xy,rich:=λg _ h j=>rich_zone_iff.mpr ⟨hA.petit.pull g h,wj.rplot.mpr ⟨_,m.stock _ _ h j,λ _=>s.N2 ..⟩⟩,surj:=λp u=>let ⟨_,hU,e⟩:=wj.cheap u;let ⟨k,a⟩:=m.Be p hU;⟨k,(s.N2 ..).unique (a.symm ▸ e.lag hU.script)⟩,lift:=λ _ _ h v=>
     let ⟨_,hU,e⟩:=wj.rplot.mp (rich_zone_iff.mp v).2;let ⟨_,j,w⟩:=m.cover _ h hU
     ⟨_,j,funext λi=>((s.N2 ..).unique ((w i).symm ▸ (e i).lag (hU.script i))).symm⟩
   }⟩
variable{q:Cold r.C}(S:yc q)
abbrev yc.ice:=S.spool.low S.meter
instance:S.ice.FullStock:=letI:=S.spool.wealth S.meter S.low;{ minted:=λX hX=>let ⟨m⟩:=S.shelf (A:=λp=>(X p).wire) (vD λ _ _ i=>Obj.legal_wire.M<|hX.M i);qWs _ hX (m.mint (vD λ _ _ i=>Obj.legal_wire.M<|hX.M i)) }
end
structure wl where
 G:sC
 L:sC
 le:L<=G
 K:Sig G
 P:qx
 labels:HFinset P
 [high:G.Light labels]
 [light:L.Light labels]
 D:G.R
 d:L.R
 approx:(eG L.v D.val d.val)
 Q:QGauge G P labels D K
 pair:Pairing Q.C Q.H Q.red Q.ht
 tape:Q.C.Obj
 floor:Q.ht tape.den=0
 discount:L.Mod Q.δ.val
 shoot:yc (r:=⟨G,L,le,K,Q.C,tape⟩) pair.cold
namespace wl
instance rinst9419d7c5:vk (@high):= @high
instance rinst88765be8:vk (@light):= @light
variable(b:wl)
abbrev reel:Reel:=⟨b.G,b.L,b.le,b.K,b.Q.C,b.tape⟩
abbrev s:yc (r:=b.reel) b.pair.cold:=b.shoot
abbrev W:=b.reel.sig.Wire
abbrev J:=b.s.J
abbrev t:=b.s.meter
abbrev cold:=b.s.hall
abbrev C:=b.s.ice
lemma funds:b.t.Fix b.D b.d:=b.approx
abbrev I:=ISub<|HFinset.pred b.labels
section
scoped instance (priority:=low) big {T:oI} [h:b.L.Small T]:wc b.G T:=h.mono b.le
instance:b.L.Small b.I:=Scale.light_small _ _
instance:wc b.G b.J:=b.s.small
lemma Qi{r:Reel}{q:Cold r.C}(s:yc q):Sized s.hall s.meter/\s.spool.Ready s.meter/\s.ice.FullStock:=⟨inferInstance,inferInstance,inferInstance⟩
instance:Sized b.cold b.t:=(Qi b.s).1
instance:b.s.spool.Ready b.t:=(Qi b.s).2.1
instance:b.C.FullStock:=(Qi b.s).2.2
abbrev OY:=ProdObj b.I b.J
def label(k:b.OY):b.P:=ival<|ifst k
lemma legal_label:lL b.label:=vD λ _ _ i=>HMeasure.legal_ival.M<|legal_ifst.M i
lemma active(k):b.label k∈b.labels:=HFinset.mem_pred.mp<|ival_mem _
abbrev RG(p:b.P)(X:b.Q.C.Obj):b.Q.H.Obj:=⟨X.wire,b.Q.red p X.num,b.Q.red p X.den,b.Q.red_mono p X.le⟩
lemma qPD:lL b.RG:=vD λ _ _ p=>vB λ _ r _ X=>let a:=Obj.legal_wire.M X;let d:=(b.Q.legal_red.M<|p.R r).A a
 ⟨a,d.A<|Obj.legal_num.M X,d.A<|Obj.legal_den.M X⟩
abbrev ll(w:Wall b.reel b.Q.C b.J):Wall b.reel b.Q.H b.OY where
 get a k:=b.Q.red (b.label k)<|w.get a<|isnd k
 legal_get:=vD λ _ _ a=>vB λ _ r _ k=>
  ((b.Q.legal_red.M<|b.legal_label.M k).A<|Cable.legal_core.M<|a.R r).A
   ((w.legal_get.M<|a.R r).A<|legal_isnd.M k)
 image f k:=b.Q.red_carries _ _ _ _<|w.image f<|isnd k
 prod a z k:=by rw[w.prod];exact b.Q.red_prod ..
 pi k hA:=by
  rw[w.pi _ hA]
  exact b.Q.red_pi _ _ (vD λ _ _ i=>legal_core.M<|hA.M i)
   (vD λT _ i=>(w.legal_get.M<|hA.M i).A<|wR<|isnd k)
abbrev hot:Hall b.reel where
 B:=b.Q.H
 J:=b.OY
 n:=b.ll b.cold.n
 d:=b.ll b.cold.d
 le a k:=(b.RG (b.label k)<|bay a).le
lemma sf{p}(h:p∈b.labels)(X:b.Q.C.Obj):(b.RG p X).Free b.D X.dim:=let o:=b.RG p X;let V:o.num.obj.Sub:=⟨_,bot_le,o.le⟩;have d:V.obj.Free b.D X.den.dim:=b.Q.free_red h _
 (Sub.free_obj.mp d).quo<|b.Q.free_red h _
def mass(a:b.W):=b.G.res (hcard b.I)*(b.cold.box a).dim
lemma free(a:b.W):(b.hot.box a).Free b.D (b.mass a):=by
 have h(k:b.hot.J):(b.hot.room a k).Free b.D (bay a).dim:=b.sf (b.active k)<|bay a;have u:=Obj.free_pi b.Q.depth_nonneg h (b.hot.legal_room.A<|legal_all a)<|vh _
 have e:va (λ _:b.hot.J=>(bay a).dim)=b.mass a:=by
  rw[Scale.sum_prod<|vh _];unfold mass;rw[Hall.box,Obj.dim_pi (b.cold.room a)<|b.cold.legal_room.A<|legal_all a];exact q5 _
 rwa[e] at u
lemma qA1(a:b.W):b.t.Fits (b.mass a):=((b.t.fix_res<|b.L.small_mod b.I).times (Sized.fits a).span).fits
instance:Sized b.hot b.t where
 fits a:=by
  rw[(b.free a).dim];exact(b.funds.times (b.qA1 a).span).fits
instance:Steady b.hot b.t where
 free a:=⟨_,_,b.free a,b.qA1 a,
  vj (by simpa only[db7] using(J3 b.G.mod_zero<|b.G.small_mod b.I).mpr (vz<|U5 _)) (b.cold.box a).dim_nonneg⟩
abbrev q:Hot b.hot.B:=b.pair.hot
abbrev H:=Hot.fire (h:=b.hot) b.q b.t
instance:b.H.Wealth:=wq.wealth _ _ b.s.low
end
variable{a c:b.W}
abbrev tune:=b.s.tune
abbrev lane(a:b.W)(p):=b.RG p<|bay a
lemma legal_lane:lL b.lane:=vD λ _ _ a=>vB λ _ r _ p=>(b.qPD.M p).A<|pk.M<|a.R r
lemma WS(f:b.reel.sig.Arr a c)(p):Descends (b.lane a p) (b.lane c p) (up f):=let j:b.J:=Classical.ofNonempty
 ⟨b.Q.red_carries _ _ _ _<|b.cold.n.image f j,b.Q.red_carries _ _ _ _<|b.cold.d.image f j⟩
def DY(f:b.reel.sig.Arr a c)(p):=(b.WS f p).hom
open Classical
def flash(a:b.W)(p l):(hH (b.lane a p)<|b.lane a l):=if h:p=l then Hom.ofEq (by rw[h]) else 0
lemma pu:lL b.flash:=by
 refine vD λ _ _ a=>vB λ _ r _ p=>vB λT s _ l=>?_;have f:=b.legal_lane.M<|(a.R r).R s;have x:=f.A<|p.R s;have y:=f.A l
 exact plot_dite (((legal_internal_eq.M<|wR b.P).A<|p.R s).A l)
  (vB λ _ t h _=>((Hom.legal_ofEq.M<|x.R t).A<|y.R t).A (vd λi=>by rw[h i]))
  (vB λ _ t _ _=>(Hom.legal_zero.M<|x.R t).A<|y.R t)
@[simp] theorem qBt(p):b.flash a p p=vZ _:=by rw[flash,dite_eq_left rfl];rfl
lemma qBu(f:b.reel.sig.Arr a c)(p l){o}(x:(b.lane a p).El o):b.DY f l (b.flash a p l x)=b.flash c p l (b.DY f p x):=by
 by_cases e:p=l
 ·subst l;simp
 ·simp[flash,e]
def pad(a:b.W)(p):(hH (b.tune.film<|b.lane a p)<|b.hot.box a):=Hom.pi λk=>(b.flash a p<|b.label k).comp<|Hom.eval _<|isnd k
lemma cU{p o}(x:(b.tune.film<|b.lane a p).El o)(k):(b.pad a p x).eval k=b.flash a p (b.label k) (x.eval<|isnd k):=by
 rw[pad,Hom.eval_pi<|b.hot.legal_room.A<|legal_all a,vS];simp;refine vD λT _ i=>?_;have u:=v2 (b.lane a p) T
 have m:lL (Hom.eval λ _:b.J=>b.lane a p):=λR=>((wb (Hom.legal_eval R) b.J).A (vd λ _:R=>show wc b.G b.J from inferInstance)).A<|(vh<|b.lane a p) R;have d:=m.M<|legal_isnd.M i
 exact((((Hom.legal_comp.M<|v2 (b.tune.film<|b.lane a p) T).A u).A<|(b.hot.legal_room.M<|wR a).A i).A<|(wb (b.pu.M<|wR a) p).A<|b.legal_label.M i).A d
local instance nI27:vk (@vg):= @vg
lemma hQ(f:b.reel.sig.Arr a c)(p):(b.hot.shift f).comp (b.pad a p)=(b.pad c p).comp (b.tune.shot<|b.DY f p):=by apply Hom.ext;intro x;apply El.pi_ext;intro k;rw[vS,vS,Hall.eval_shift,cU,cU,Tune.eval_shot];exact b.qBu f p _ _
lemma dark{p}(h:p∉b.labels){o}(x:(b.lane a p).El o):x=0:=by
 induction x using El.ind with | view x hx=>
 change((b.Q.red p _).contains x) at hx;rw[b.Q.red_off h,Zone.mem_bot] at hx;subst x;rfl
lemma stars{p}(h:p∈b.labels)(j:b.J):∃k,b.label k=p/\isnd k=j:=⟨ipair (isub p<|HFinset.mem_pred.mpr h) j,by simp[label],by simp⟩
lemma mV(a:b.W)(p):(b.pad a p).Injective:=by
 rw[<-Hom.ker_eq_bot_iff];apply bot_unique;rw[Sub.le_iff];intro x v;rw[Hom.mem_ker] at v;rw[Sub.mem_bot];apply El.pi_ext;intro j;rw[El.eval_zero]
 by_cases y:p∈b.labels
 · obtain⟨k,l,w⟩:=b.stars y j
   have h:=b.cU x k;rw[v,El.eval_zero] at h;change(0:(b.lane a<|b.label k).El ⊤)=_ at h;rw[l,w,qBt,ddH] at h;exact h.symm
 ·exact b.dark y _
end wl
lemma Portal.xv{G L:sC}{K:Sig G}{k:Sig L}{C:HX G K}{D:HX L k}{X:C.Obj}{x:D.Obj}{t:Tune G L}{u v:Portal t X x}(h:u.view=v.view):u=v:=by cases u;cases v;congr
namespace wl
variable(b:wl){a c:b.W}
def emit(p)(V:b.J->(b.lane a p).Sub)(hV:lL V):Film b.hot a:=⟨λk=>(b.flash a p<|b.label k).image<|V<|isnd k,vD λT _ k=>let z:=v2 a T;let y:=b.legal_label.M k;(((Hom.legal_image.M<|wR<|b.lane a p).A<|(b.legal_lane.M z).A y).A<|(wb (b.pu.M z) p).A y).A<|hV.M<|legal_isnd.M k⟩
lemma qnE{P:Probe}{A:P->b.W}{p:P->b.P}{V:∀i,b.J->(b.lane (A i)<|p i).Sub}{h:∀i,lL<|V i}(hA:AD A)(j:AD p)(hV:AD V):AD (λi=>b.emit (p i) (V i)<|h i):=by
 change AD (λi k=>(b.flash (A i) (p i)<|b.label k).image<|V i<|isnd k);refine vB λ _ r _ k=>?_;have z:=hA.R r;have x:=j.R r;have y:=b.legal_label.M k;have d:=b.legal_lane.M z
 exact(((Hom.legal_image.M<|d.A x).A<|d.A y).A<|((b.pu.M z).A x).A y).A ((hV.R r).A<|legal_isnd.M k)
variable{p:b.P}{V:b.J->(b.lane a p).Sub}
open Classical
lemma zO9(U:(b.lane a p).Sub)(l):((b.flash a p l).image U).zone = if p=l then U.zone else (b.lane a l).den:=by
 split
 · subst l;rw[qBt]
   have e:(vZ _).image U=U:=by apply Sub.ext;intro x;simp[ql]
   rw[e]
 · rw[flash,dite_eq_right ‹_›]
   have e:(0:(hH _<|b.lane a l)).image U=⊥ := by apply Sub.ext;intro x;simp[ql,eq_comm]
   rw[e];rfl
lemma Wd(hV:lL V)(k):(b.emit p V hV).frame k=if p=b.label k then (V<|isnd k).zone else (b.hot.room a k).den:=b.zO9 ..
local instance nI28:vk (@vg):= @vg
lemma fw(hV:lL V):(b.emit p V hV).montage=(b.pad a p).image (Sub.pi V):=by
 symm;refine Sub.eq_of_le_of_dim_ge ?_ ?_
 · rw[Sub.le_iff]
   intro x w;obtain⟨x,hx,rfl⟩:=ql.mp w;rw[Sub.mem_pi (vh _) hV] at hx;rw[Film.mem_montage];intro k;rw[cU];exact ql.mpr ⟨_,hx _,rfl⟩
 rw[(b.mV ..).dim_image,Film.montage,Sub.dim_pi (b.emit p V hV).still (b.hot.legal_room.A<|legal_all a) (b.emit p V hV).legal_still,Scale.sum_prod (vD λT _ k=>(Sub.legal_dim.M<|(b.hot.legal_room.M<|wR a).A k).A<|(b.emit p V hV).legal_still.M k)];let d:=(Sub.pi V).dim
 have cell(k):((b.emit p V hV).still k).dim = if p=b.label k then (V<|isnd k).dim else 0:=by
   change((b.emit p V hV).frame k).dim-((b.lane a<|b.label k).den).dim=_;rw[Wd]
   split
   · rename_i e;rw[<-e];rfl
   ·exact sub_self _
 simp_rw [cell]
 have rows(i:b.I):va (λj:b.J=>if p=b.label (ipair i j) then (V<|isnd<|ipair i j).dim else 0) = if p=ival i then d else 0:=by
   by_cases h:p=ival i
   · simp only[label,ifst_ipair,isnd_ipair,q9 h]
     exact(Sub.dim_pi V (vh _) hV).symm
   ·simp only[label,ifst_ipair,BJ h,q5,mul_zero]
 simp_rw [rows]
 by_cases k:∃i:b.I,p=ival i
 · obtain⟨i,h⟩:=k
   have e(j:b.I):p=ival j↔i=j:=by rw[h];exact⟨ival_inj,by rintro rfl;rfl⟩
   simp only[e];exact le_of_eq<|Scale.sum_spike i d
 · simp only[BJ λh=>k ⟨_,h⟩,q5,mul_zero]
   exact Sub.dim_nonneg _
end wl
structure wv (b:wl) where
 h:Hall b.reel
 s:wq h
 [size:Sized h b.t]
 [ready:s.Ready b.t]
 room (a:b.W):Band h.B (core a)
 prod_n (a c:b.W):(room<|vq a c).n=(room a).n.prod (room c).n
 prod_d (a c:b.W):(room<|vq a c).d=(room a).d.prod (room c).d
 desc {a c} (f:b.reel.sig.Arr a c):Descends (room a).obj (room c).obj (up f)
 pad (a):(hH (b.tune.film (room a).obj)<|h.box a)
 mono (a):(pad a).Injective
 natural {a c} (f:b.reel.sig.Arr a c):
  (h.shift f).comp (pad a)=(pad c).comp (b.tune.shot (desc f).hom)
 echo {a} (U:h.B.Zone (core a)):Film h a
 montage {a} {U} (k:(room a).Has U):
  (echo U).montage=(pad a).image (b.tune.cell<|Band.box k)
 product {a c} {U V} (k:(room a).Has U) (w:(room c).Has V):
  echo (a:=vq a c) (U.prod V)=(echo U).prod (echo V)
namespace wv
instance rinstf3c5e152:vk (@size):= @size
instance rinstf23a28b7:vk (@ready):= @ready
variable{b:wl}
section
variable{a c:b.W}
abbrev H(j:wv b):=j.h.B
abbrev L(h:wv b):=h.s.low b.t
structure Hit (ℓ:wv b) (U:ℓ.H.Zone (core a)) (u:ℓ.L.Zone a):Prop where
 has:(ℓ.room a).Has U
 N2:wj (ℓ.echo U) u
structure Lit (ℓ:wv b) (X:Band ℓ.H (core a)) (x:Band ℓ.L a):Prop where
 n:ℓ.Hit X.n x.n
 d:ℓ.Hit X.d x.d
variable{ℓ:wv b}{U:ℓ.H.Zone (core a)}{u:ℓ.L.Zone a}{X:Band ℓ.H (core a)}{x:Band ℓ.L a}
lemma Hit.span(e:ℓ.Hit U u):b.tune.Span (U.dim-(ℓ.room a).d.dim) u.dim:=by
 have h:=e.N2.dim
 rw[ℓ.montage e.has,(ℓ.mono _).dim_image,Tune.cell,Sub.dim_pi (λ _=>Band.box e.has) (vh _)<|vh _,b.s.sum_const] at h;exact(b.s.qWk ..).mp h
lemma has_prod{V:ℓ.H.Zone (core c)}(k:(ℓ.room a).Has U)(w:(ℓ.room c).Has V):(ℓ.room<|vq a c).Has (U.prod V):=⟨by rw[ℓ.prod_d];exact Band.prod_mono k.1 w.1,by rw[ℓ.prod_n];exact Band.prod_mono k.2 w.2⟩
lemma Hit.prod{V:ℓ.H.Zone (core c)}{v:ℓ.L.Zone c}(e:ℓ.Hit U u)(d:ℓ.Hit V v):ℓ.Hit (U.prod V) (u.prod v):=⟨has_prod e.has d.has,by rw[ℓ.product e.has d.has];exact e.N2.prod d.N2⟩
lemma Lit.prod{Y:Band ℓ.H (core c)}{y:Band ℓ.L c}(i:ℓ.Lit X x)(j:ℓ.Lit Y y):ℓ.Lit (X.product Y) (x.product y):=⟨i.n.prod j.n,i.d.prod j.d⟩
lemma Lit.has(i:ℓ.Lit X x)(W:X.obj.Sub):(ℓ.room a).Has W.zone:=⟨i.d.has.1.trans W.lo,W.hi.trans i.n.has.2⟩
end
variable{ℓ:wv b}{a c:b.W}{U:ℓ.H.Zone (core a)}{u:ℓ.L.Zone a}{V:ℓ.H.Zone (core c)}{v:ℓ.L.Zone c}{X:Band ℓ.H (core a)}{x:Band ℓ.L a}{Y:Band ℓ.H (core c)}{y:Band ℓ.L c}
abbrev film(h:wv b)(X:Band h.H (core a)):=b.tune.film X.obj
abbrev ambient(h:wv b)(a:b.W):=h.film<|h.room a
abbrev Ray(h:wv b)(a:b.W):=h.H.Pin b.tune.obs (h.ambient a).wire
abbrev DA(h:wv b)(U:h.H.Zone (core a)):=Zone.pi λ _:b.J=>U
lemma num:(ℓ.film X).num=ℓ.DA X.n:=Obj.pi_num<|vh _
lemma Jl{U V:ℓ.H.Zone (core a)}(k:U<=V):ℓ.DA U<=ℓ.DA V:=Zone.pi_mono (λ _=>k) (vh _)<|vh V
lemma cell(W:X.obj.Sub):(b.tune.cell W).zone=ℓ.DA W.zone:=Sub.zone_pi (vh X.obj)<|vh W
open Classical in
def light(j:wv b)(p:j.Ray a):j.L.Pin ⊤ a:=if h:(((j.ambient a).num).contains p) then j.pad a ((j.ambient a).view p h) else 0
section
variable{p q:ℓ.Ray a}
lemma yz(h:(((ℓ.ambient a).num).contains p)):ℓ.light p=ℓ.pad a ((ℓ.ambient a).view p h):=dite_eq_left h
lemma qRR(h:(((ℓ.ambient a).num).contains p))(j:(((ℓ.ambient a).num).contains q)):ℓ.light p-ℓ.light q=ℓ.light (p-q):=by rw[yz h,yz j,yz<|Zone.sub_mem _ h j];exact(Hom.apply_sub _ _ _).symm
lemma qRM(h:(((ℓ.ambient a).num).contains p))(j:(((ℓ.ambient a).num).contains q)):ℓ.light p+ℓ.light q=ℓ.light (p+q):=by rw[yz h,yz j,yz<|Zone.add_mem _ h j];exact(Hom.apply_add _ _ _).symm
lemma uZ(k:(ℓ.room a).Has U)(h:((ℓ.DA U).contains p)):(((ℓ.ambient a).num).contains p):=by rw[num];exact Jl k.2 h
lemma reflect(k:(ℓ.room a).Has U)(h:(((ℓ.ambient a).num).contains p)):(((ℓ.echo U).montage).contains<|ℓ.light p)↔((ℓ.DA U).contains p):=by rw[yz h,ℓ.montage k,ql];simp only[(ℓ.mono a).eq_iff,exists_eq_right,Sub.view_mem,cell]
lemma qRJ(k:(ℓ.room a).Has U){t:ℓ.L.Pin ⊤ a}(ht:(((ℓ.echo U).montage).contains t)):∃p,((ℓ.DA U).contains p)/\ℓ.light p=t:=by
 rw[ℓ.montage k] at ht
 replace ht:=ql.mp ht
 rw[exists_view] at ht;obtain⟨p,h,k,rfl⟩:=ht;rw[Sub.view_mem,cell] at k;exact⟨p,k,yz h⟩
lemma Hit.Rl(e:ℓ.Hit U u)(h:(((ℓ.ambient a).num).contains p)):((u).contains<|ℓ.light p)↔((ℓ.DA U).contains p):=(e.N2.mem _).trans<|reflect e.has h
lemma Hit.Tg(e:ℓ.Hit U u)(h:((ℓ.DA U).contains p)):((u).contains<|ℓ.light p):=(e.Rl<|uZ e.has h).mpr h
lemma Hit.lift(e:ℓ.Hit U u){t:ℓ.L.Pin ⊤ a}(h:((u).contains t)):∃p,((ℓ.DA U).contains p)/\ℓ.light p=t:=qRJ e.has<|(e.N2.mem _).mp h
lemma Hit.le{W:ℓ.H.Zone (core a)}{w:ℓ.L.Zone a}(e:ℓ.Hit U u)(d:ℓ.Hit W w)(h:U<=W):u<=w:=dd7.mpr λ _ j=>let ⟨_,k,r⟩:=e.lift j
 r ▸ d.Tg (Jl h k)
end
namespace Lit
variable(i:ℓ.Lit X x){p q:ℓ.Ray a}
include i
lemma admits(h:(((ℓ.film X).num).contains p)):(((ℓ.ambient a).num).contains p):=uZ i.n.has (by rwa[<-num])
lemma lands(h:(((ℓ.film X).num).contains p)):((x.obj.num).contains<|ℓ.light p):=i.n.Tg (by rwa[<-num])
lemma lift{t:ℓ.L.Pin ⊤ a}(h:((x.obj.num).contains t)):∃p,(((ℓ.film X).num).contains p)/\ℓ.light p=t:=by rw[num];exact i.n.lift h
lemma aligned(h:(((ℓ.film X).num).contains p))(hq:(((ℓ.film X).num).contains q)):x.obj.view _ (i.lands h)=x.obj.view _ (i.lands hq)↔(ℓ.film X).view p h=(ℓ.film X).view q hq:=by rw[view_eq,view_eq,qRR (i.admits h)<|i.admits hq];exact i.d.Rl<|Zone.sub_mem _ (i.admits h)<|i.admits hq
lemma kD:∃e:(ℓ.film X).El b.tune.obs ≃+ x.obj.El ⊤,∀p hp,e ((ℓ.film X).view p hp)=x.obj.view _ (i.lands hp):=by
 have h(z:(ℓ.film X).El b.tune.obs):∃y, ∀p hp,z=(ℓ.film X).view p hp->y=x.obj.view _ (i.lands hp):=by
   induction z using El.ind with | view p hp=>
   exact⟨_,λq hq=>(i.aligned hp hq).mpr⟩
 choose g hg using h
 have k(p hp):g ((ℓ.film X).view p hp)=x.obj.view _ (i.lands hp):=hg _ _ _ rfl
 have inj:Function.Injective g:=by
   intro y z
   induction y using El.ind
   induction z using El.ind
   rw[k,k];exact(i.aligned ..).mp
 have sur:Function.Surjective g:=by
   intro y
   induction y using El.ind with | view t ht=>
   obtain⟨p,hp,rfl⟩:=i.lift ht;exact⟨_,k p hp⟩
 have add(y z):g (y+z)=g y+g z:=by
   induction y using El.ind with | view p hp=>induction z using El.ind with | view q hq=>
   rw[k,k,add_view,add_view,k,view_eq,qRM (i.admits hp)<|i.admits hq,sub_self];exact Zone.zero_mem _
 exact⟨⟨Equiv.ofBijective g ⟨inj,sur⟩,add⟩,k⟩
def equiv:(ℓ.film X).El b.tune.obs ≃+ x.obj.El ⊤ := (kD i).choose
lemma qx4(hp):i.equiv ((ℓ.film X).view p hp)=x.obj.view _ (i.lands hp):=(kD i).choose_spec p hp
lemma Ps(W:X.obj.Sub)(w:x.obj.Sub):(∀z,((b.tune.cell W).contains z)↔((w).contains<|i.equiv z))↔ℓ.Hit W.zone w.zone:=by
 rw[forall_view]
 refine Iff.trans (b:=∀p:ℓ.Ray a,(((ℓ.film X).num).contains p) -> (((ℓ.DA W.zone).contains p)↔((w.zone).contains<|ℓ.light p))) ?_ ?_
 · apply forall_congr';intro p
   apply forall_congr';intro h;rw[i.qx4 h,Sub.view_mem,Sub.view_mem,cell]
 constructor
 · intro k
   refine⟨i.has W,wj.of_mem λt=> ?_⟩;constructor
   · intro j
     obtain⟨p,h,rfl⟩:=i.lift<|w.hi j;exact(reflect (i.has W)<|i.admits h).mpr ((k p h).mpr j)
   · intro j
     obtain⟨p,h,rfl⟩:=qRJ (i.has W) j;exact(k p (by rw[num];exact Jl W.hi h)).mp h
 ·exact λe p h=>(e.Rl<|i.admits h).symm
def gate:Portal b.tune X.obj x.obj where
 view:=i.equiv
 mass W w k:=by
  have h:=((Ps i W w).mp k).span.sub i.d.span;rw[sub_sub_sub_cancel_right] at h;exact h
lemma test{W:X.obj.Sub}{w:x.obj.Sub}:i.gate.Matches W w↔ℓ.Hit W.zone w.zone:=Ps i W w
lemma view(hp):i.gate.view ((ℓ.film X).view p hp)=x.obj.view _ (i.lands hp):=qx4 i hp
end Lit
abbrev beam(h:wv b)(f:b.reel.sig.Arr a c)(p:h.Ray a):h.Ray c:=h.H.act (Knobs.block λ _:b.J=>up f) p
section
variable{f:b.reel.sig.Arr a c}
lemma zyt(d:Descends X.obj Y.obj (up f))(p:ℓ.Ray a)(h:(((ℓ.film X).num).contains p)):b.tune.shot d.hom ((ℓ.film X).view p h)=(ℓ.film Y).view (ℓ.beam f p) ((Descends.block (λ _:b.J=>d) (vh _) (vh _)<|vh _).num h):=by rw[Tune.shot,<-Descends.hom_block (λ _:b.J=>d) (vh _) (vh _) (vh _)];exact Descends.hom_view ..
lemma al(f:b.reel.sig.Arr a c)(p:ℓ.Ray a)(j:(((ℓ.ambient a).num).contains p)):ℓ.L.act f (ℓ.light p)=ℓ.light (ℓ.beam f p):=by
 have h:(((ℓ.ambient c).num).contains<|ℓ.beam f p):=(Descends.block (λ _=>ℓ.desc f) (vh _) (vh _)<|vh _).num j
 rw[yz j,yz h,<-zyt (ℓ.desc f) p j,<-vS,← ℓ.natural,vS]
 try rfl
lemma Hit.carries(e:ℓ.Hit U u)(f:b.reel.sig.Arr a c)(g:ℓ.Hit V v)(k:U.image (up f)<=V):u.image f<=v:=by let X:Band ℓ.H (core a):=⟨U,U,vF⟩;let Y:Band ℓ.H (core c):=⟨V,V,vF⟩;have d:Descends X.obj Y.obj (up f):=⟨k,k⟩;rw[dcP];intro x j;obtain⟨p,h,rfl⟩:=e.lift j;rw[al _ p<|uZ e.has h];exact g.Tg<|(Descends.block (λ _=>d) (vh _) (vh _)<|vh _).den h
namespace Lit
variable(i:ℓ.Lit X x)(j:ℓ.Lit Y y)
include i j in
lemma descend(d:Descends X.obj Y.obj (up f)):Descends x.obj y.obj f:=⟨i.n.carries f j.n d.num_image,i.d.carries f j.d d.den_image⟩
lemma maps(f:b.reel.sig.Arr a c)(d:Descends X.obj Y.obj (up f)):i.gate.Maps j.gate d.hom (i.descend j d).hom:=by
 intro z
 induction z using El.ind with | view p hp=>
 rw[zyt d p hp,j.view,i.view hp,Descends.hom_view,view_eq,al f p<|i.admits hp,sub_self];exact Zone.zero_mem _
lemma xJ:i.gate.prod j.gate=(i.prod j).gate:=by
 have fst:(i.prod j).gate.Maps i.gate (Hom.fst X.obj Y.obj) (Hom.fst x.obj y.obj):=(i.prod j).maps i (Knobs.fst a c)<|Descends.fst X.obj Y.obj
 have snd:(i.prod j).gate.Maps j.gate (Hom.snd X.obj Y.obj) (Hom.snd x.obj y.obj):=(i.prod j).maps j (Knobs.snd a c)<|Descends.snd X.obj Y.obj;apply Portal.xv;apply AddEquiv.ext;intro z;apply El.ext
 ·simpa using! ((i.gate.fst j.gate z).symm.trans<|fst z)
 ·simpa using! ((i.gate.snd j.gate z).symm.trans<|snd z)
variable{W:X.obj.Sub}{w:x.obj.Sub}(e:i.gate.Matches W w)
include e
lemma sub:ℓ.Lit (X.sub W) (x.sub w):=⟨i.test.mp e,i.d⟩
lemma quo:ℓ.Lit (X.quo W) (x.quo w):=⟨i.n,i.test.mp e⟩
lemma xx:(i.sub e).gate=e.obj:=by have h:(i.sub e).gate.Maps i.gate W.inc w.inc:=(i.sub e).maps i (q2 a) W.desc_inc;apply Portal.xv;apply AddEquiv.ext;intro z;exact w.inc_injective<|(h z).symm.trans<|e.inc z
lemma qEU:(i.quo e).gate=e.quo:=by have h:i.gate.Maps (i.quo e).gate W.proj w.proj:=i.maps (i.quo e) (q2 a) W.desc_proj;apply Portal.xv;apply AddEquiv.ext;intro z;obtain⟨_,rfl⟩:=b.tune.shot_epi W.proj_surjective z;exact(h _).trans (e.proj _).symm
end Lit
end
namespace Lit
abbrev unpack(i:ℓ.Lit X x)(W:X.obj.Sub)(w:ℓ.L.Zone a)(e:ℓ.Hit W.zone w):x.obj.Sub:=⟨w,i.d.le e W.lo,e.le i.n W.hi⟩
lemma Mh(i:ℓ.Lit X x)(W:X.obj.Sub)(w:ℓ.L.Zone a)(e:ℓ.Hit W.zone w):i.gate.Matches W (i.unpack W w e):=i.test.mpr e
variable(i:ℓ.Lit X x)(j:ℓ.Lit Y y)(F:(hH X.obj Y.obj))
 (w:ℓ.L.Zone (vq a c)) (e:ℓ.Hit F.graph.zone w)
lemma aI:(i.gate.prod j.gate).Matches F.graph ((i.prod j).unpack F.graph w e):=by rw[i.xJ j];exact(i.prod j).Mh _ _ e
def restore:(hH x.obj y.obj):=⟨(i.prod j).unpack F.graph w e,(i.aI j F w e).is_graph⟩
lemma aQ:i.gate.Maps j.gate F (i.restore j F w e):=Portal.Matches.maps<|i.aI j F w e
end wv.Lit
namespace wl
variable(b:wl)
section
variable{a c:b.reel.sig.Wire}
def paint(p){X:b.Q.C.Obj}(U:X.Sub):(b.RG p X).Sub:=⟨b.Q.red p U.zone,b.Q.red_mono p U.lo,b.Q.red_mono p U.hi⟩
lemma legal_paint:lL (@paint b):=vD λ _ _ p=>vB λ _ r _ X=>vB λ _ s _ U=>((b.Q.legal_red.M<|(p.R r).R s).A<|Obj.legal_wire.M<|X.R s).A<|(Sub.legal_zone.M<|X.R s).A U
lemma paint_free{p}(h:p∈b.labels){X:b.Q.C.Obj}(U:X.Sub):(b.paint p U).Free b.D U.dim:=Sub.free_obj.mp<|b.sf h U.obj
private lemma gm(p)(U:Film b.cold a):lL (λj=>b.paint p<|U.still j):=vD λT _ j=> (wb (b.legal_paint.M<|wR p)<|bay a).A<|U.legal_still.M j
def dye(p:b.P)(U:Film b.cold a):Film b.hot a:=b.emit p _<|gm b p U
lemma qOz:lL (@dye b):=by
 refine vD λ _ _ a=>vB λ _ r _ p=>vB λ _ s _ U=>?_;have z:=(a.R r).R s;have l:=p.R s;unfold dye;refine b.qnE z l (vB λ _ w _ j=>?_);have v:=z.R w
 exact((b.legal_paint.M<|l.R w).A<|pk.M v).A
  (((Film.legal_still_fn.M v).A<|U.R w).A j)
open Classical in
lemma oJ(p)(U:Film b.cold a)(k):(b.dye p U).frame k=if p=b.label k then b.Q.red p (U.frame<|isnd k) else (b.hot.room a k).den:=b.Wd _ k
@[simp] theorem qwq (p):b.dye p (⊥ : Film b.cold a)=⊥ := by
 refine dc0 λk=> ?_;rw[oJ];split
 ·subst p;rfl
 ·rfl
lemma qwu{p}(h:p∉b.labels)(U:Film b.cold a):b.dye p U=⊥ := by
 refine dc0 λk=> ?_;rw[oJ,BJ λ(e:p=b.label k)=>h (e.symm ▸ b.active k)];rfl
def draft(p)(U:Film b.cold a):(b.tune.film<|b.lane a p).Sub:=Sub.pi λj=>b.paint p<|U.still j
lemma qvL(p)(U:Film b.cold a):(b.draft p U).zone=b.Q.red p U.montage.zone:=by rw[draft,Sub.zone_pi (vh _)<|gm b p U,Film.montage_zone,b.Q.red_pi p U.frame (vh _)<|(Film.legal_frame.A<|legal_all a).A<|legal_all U];rfl
lemma Xh(p)(U:Film b.cold a):(b.dye p U).montage=(b.pad a p).image (b.draft p U):=b.fw _
lemma qws{p}(h:p∈b.labels)(U:Film b.cold a):(b.dye p U).montage.Free b.D U.montage.dim:=by
 rw[Xh,Sub.free_image_iff (b.mV ..),Film.montage,Sub.dim_pi U.still (b.cold.legal_room.A<|legal_all a) U.legal_still]
 exact Sub.free_pi b.Q.depth_nonneg (λj=>b.paint_free h<|U.still j) (vh _)
  (gm b p U) (vD λT _ i=>(Sub.legal_dim.M<|wR<|bay a).A<|U.legal_still.M i)
lemma zEa{I:oI.{3}}{P:Probe}(g:I->P)(A:P->b.W)(p:P->b.P){U:∀i,Film b.cold<|A<|g i}(hg:iN g)(hA:lL A)(l:lL p)(hU:b.s.spool.Stock U):(Hot.spool (h:=b.hot) b.q).Stock (λi=>b.dye (p<|g i)<|U i):=by
 refine⟨λ _=>trivial, ?_⟩;intro K u v k x
 have j:=b.pair.reduce (a:=λi=>core<|A i) _ p (hg.comp v)
   (vD λ _ _ i=>legal_core.M<|hA.M i) l
   (hU.rush _ v (λi=>isnd<|k i)<|second_internal.comp x)
 refine b.pair.hot.piece (λi=>p (g<|u i)=b.label (k i)) ?_ ?_ ?_
   j<|((Hot.spool (h:=b.hot) b.q).wall hA).1 _ (hg.comp v) _ x
 · have w:=l.internal.comp (hg.comp v)
   have:ZF b.OY:=E2 b.G _
   have y:=b.legal_label.internal.comp x;exact internal_equality w y
 ·intro i h;exact⟨by rw[oJ,q9 h],vF⟩
 ·intro i h;exact⟨by rw[oJ,BJ h];rfl,vF⟩
end
variable{a c:b.W}
lemma qM9{G:sC}{K:Sig G}{H:HX G K}{X Y:H.Obj}{f:K.Arr X.wire Y.wire}(d:Descends X Y f)(U:X.Sub)(V:Y.Sub):(d.hom.image U).leak V=(U.zone.image f).leak V.zone:=by rw[<-Sub.leak_zone,d.zone_image,Zone.leak_eq,Zone.leak_eq,sup_assoc,sup_eq_right.mpr V.lo]
lemma Tx(U:Film b.cold a)(f:b.reel.sig.Arr a c)(V:Film b.cold c):(U.image f).montage.leak V.montage=(U.montage.zone.image<|b.cold.boost f).leak V.montage.zone:=by rw[Film.montage_image,<-b.cold.packs_hom,qM9]
lemma qIn(p)(U:Film b.cold a)(f:b.reel.sig.Arr a c)(V:Film b.cold c):((b.dye p U).image f).montage.leak (b.dye p V).montage=((b.Q.red p U.montage.zone).image<|b.cold.boost f).leak (b.Q.red p V.montage.zone):=by rw[Film.montage_image,Xh,Xh,<-vc,hQ,vc,(b.mV ..).leak_image,Tune.shot];let h:=Descends.block (λ _:b.J=>b.WS f p) (vh _) (vh _)<|vh _;have e:h.hom=Hom.block (λ _:b.J=>b.DY f p):=Descends.hom_block _ (vh _) (vh _)<|vh _;rw[<-e,qM9,qvL,qvL];rfl
lemma kg(p)(U:Film b.cold a)(f:b.reel.sig.Arr a c)(V:Film b.cold c)(k:LeAt (b.t.zoom ⊤) (U.image f).montage V.montage):LeAt (b.t.zoom ⊤) ((b.dye p U).image f).montage (b.dye p V).montage:=by
 have g:b.t.Span ((U.image f).montage.leak V.montage) 0:=by
  simpa[Film.HJ.mp k] using((U.image f).To (t:=b.t) V)
 rw[Tx] at g
 have:∃d,b.t.Fix (b.Q.active p) d:=by
  unfold QBar.active
  split
  ·exact⟨_,b.funds⟩
  ·exact⟨_,b.t.fix0⟩
 obtain⟨_,w⟩:=this;have h:=w.times g;rw[mul_zero] at h;rw[Sub.leAt_iff_vanish,qIn]
 exact((h.nB (Zone.leak_nonneg ..) (b.Q.leak_image_red_le ..)).vanish ⊤).mpr
  (vanish_top.mpr rfl)
lemma ke(p){U V:Film b.cold a}(k:LeAt (b.t.zoom ⊤) U.montage V.montage):LeAt (b.t.zoom ⊤) (b.dye p U).montage (b.dye p V).montage:=by
 have j{h:Hall b.reel} (Z:(h.box a).Sub):(vZ _).image Z=Z:=by
  apply Sub.ext;intro x;simp[ql]
 simpa[j] using b.kg p U (q2 a) V (by simpa[j])
def red(p:b.P)(u:b.C.Zone a):b.H.Zone a:=b.q.oL b.t<|b.dye p (wj.exists_rep u).choose
lemma oD(p){U:Film b.cold a}{u:b.C.Zone a}(e:wj U u):wj (b.dye p U) (b.red p u):=let k:=(wj.exists_rep u).choose_spec.same e
 (b.q.screen b.t _).change ⟨b.ke p k.1,b.ke p k.2⟩
lemma legal_red:lL (@red b):=by refine vD λ _ Z W=>vB λ _ X Q T=>vB λI U u v=> ?_;let a:=λj=>Z<|X<|U j;have h:AD a:=(W.R X).R U;let p:=λj=>Q<|U j;have k:AD p:=T.R U;obtain⟨_,l,e⟩:=wj.plot.mp v;exact wj.plot.mpr ⟨_,((b.qOz.M h).A k).A l,λi=>b.oD _<|e i⟩
lemma rich_red{I:oI.{3}}{P:Probe}(g:I->P)(A:P->b.W)(p:P->b.P){u:∀i,b.C.Zone<|A<|g i}(hg:iN g)(hA:lL A)(h:lL p)(hu:b.C.rplot u):b.H.rplot (λi=>b.red (p<|g i)<|u i):=let ⟨_,hU,e⟩:=wj.rplot.mp hu
 wj.rplot.mpr ⟨_,b.zEa g A p hg hA h hU,λi=>b.oD _<|e i⟩
lemma d_nonneg:0<=b.d:=b.t.fix0.le b.funds b.Q.depth_nonneg
lemma free_red{p}(k:p∈b.labels)(u:b.C.Zone a):(b.red p u).obj.Free b.d u.dim:=by
 refine⟨b.d_nonneg,λx=> ?_⟩
 have j:((⊤ : (b.red p u).obj.Sub).roll x).dim=((b.red p u).roll x).dim:=by
  rw[Sub.dim,Sub.zone_roll,Sub.zone_top];simp[Zone.obj];exact vW Zone.dim<|sup_eq_left.mpr bot_le
 rw[j];obtain⟨U,e⟩:=wj.exists_rep u;obtain⟨X,w⟩:=b.t.lift_fix x;have h:=(b.funds.sub<|w.max b.t.fix0).max b.t.fix0;apply((b.oD p e).roll w).dim.eq (h.times e.dim)
 erw [Film.jK<|b.dye p U]
 exact(b.qws k U).dim_roll X
abbrev bar:QBar b.L b.P b.labels b.d b.reel.sig where
 C:=b.C
 H:=b.H
 red p {_} u:=b.red p u
 legal_red:=vD λ _ _ p=>vB λ _ r _ a=>(b.legal_red.M a).A<|p.R r
 depth_nonneg:=b.d_nonneg
 free_red h:=b.free_red h
 red_off {p} h {_} u:=by
  obtain⟨_,e⟩:=wj.exists_rep u;have w:=b.oD p e;rw[b.qwu h] at w;exact w.unique wj.bot
 red_carries p {_ _} u f v h:=
  let ⟨_,e⟩:=wj.exists_rep u;let ⟨_,k⟩:=wj.exists_rep v
  (((b.oD p e).image f).le_iff<|b.oD p k).mpr
   (b.kg p _ f _<|((e.image f).le_iff k).mp h)
section
variable(U:Film b.cold a)(f:b.reel.sig.Arr a c)
def total:=b.Q.ht U.montage.zone
lemma total_nonneg:0<=b.total U:=b.Q.ht_nonneg _
lemma eF:b.total U=va (λj=>b.Q.ht<|U.frame j):=by rw[total,Film.montage_zone,b.Q.ht_pi U.frame (vh _)<|(Film.legal_frame.A<|legal_all a).A<|legal_all U]
lemma Cu(a:b.W):b.Q.ht (bay a).den=0:=by apply vt _<|b.Q.ht_nonneg _;apply(b.Q.ht_image_le ..).trans;have:wc b.G (Cable.J a):=(Cable.small (r:=b.reel) (self:=a)).mono b.le;rw[b.Q.ht_pi (λ _:Cable.J a=>b.tape.den) (vh _)<|vh _,q5,b.floor,mul_zero]
@[simp] theorem bl(a:b.W):b.total (⊥ : Film b.cold a)=0:=by rw[eF];change va (λ _=>b.Q.ht (bay a).den)=0;rw[q5,b.Cu,mul_zero]
set_option synthInstance.maxSize 2048 in
private lemma legal_price:lL (λj=>b.Q.ht<|U.frame j):=vD λT _ j=>(b.Q.legal_ht.M<|wR<|core a).A<|(wb (Film.legal_frame.M<|wR a) U).A j
lemma XQ:b.total (b.s.lag U)<=b.total U:=by
 rw[eF,eF]
 obtain⟨k,e⟩:=b.s.qMc
  (f:=λj=>b.Q.ht<|U.frame j) (g:=λj=>b.Q.ht<|(b.s.lag U).frame j)
  (legal_price b U) (legal_price b<|b.s.lag U)
  (λj=>by rw[b.s.iE];split;exact b.Cu a;rfl)
 rw[<-e];exact YZ<|b.Q.ht_nonneg _
set_option synthInstance.maxSize 2048 in
lemma gd(V:Film b.cold c):b.total (U.prod V)=b.total U+b.total V:=by
 rw[eF,eF,eF,<-ddQ]
 · congr 1
   funext j;rw[dee];exact b.Q.ht_prod ..
 all_goals exact legal_price b _
def voucher:=Scale.sumOn b.labels λp=>b.D*(U.image f).montage.dim-((b.dye p U).image f).montage.dim
lemma zJq:b.total (U.ker f)+b.total (U.image f)<=b.total U /\ b.total (U.ker f)+b.total (U.image f)+b.voucher U f<=(1+b.Q.δ)*b.total U:=by
 let Z:Film b.cold c:=⊥
 have l:(U.image f).montage.zone = U.montage.zone.image (b.cold.boost f)⊔Z.montage.zone:=by
  rw[Film.montage_image,<-b.cold.packs_hom,ddd];simp[Z]
 have k:(U.ker f).montage.zone = U.montage.zone.whereIn (b.cold.boost f) Z.montage.zone:=by
  rw[Film.ker,Film.montage_inf,Film.montage_pre,Sub.zone_inf,<-b.cold.packs_hom,Descends.zone_preimage];apply Zone.ext;intro x;simp[Z];exact λv _=>U.montage.hi v
 have w:b.Q.ht Z.montage.zone=0:=b.bl c;have j:=b.Q.ht_whereIn_plain U.montage.zone (b.cold.boost f) Z.montage.zone;have h:=b.Q.ht_whereIn U.montage.zone (b.cold.boost f) Z.montage.zone;rw[w,add_zero,<-k,<-l] at j h;refine⟨j,?_⟩;simp only[<-b.Tx,<-b.qIn] at h;simp only[Z,qwq,Film.montage_bot,Sub.leak_bot] at h;exact h
end
abbrev room(a:b.W):Band b.Q.C (core a):=⟨(bay a).num,(bay a).den,(bay a).le⟩
abbrev Wt(p:b.P){A:b.K.Wire}(X:Band b.Q.C A):Band b.Q.H A:=⟨_,_,b.Q.red_mono p X.le⟩
lemma Gi(a c:b.W):(b.room<|vq a c).n=(b.room a).n.prod (b.room c).n:=prod_edge ..
lemma d_prod(a c:b.W):(b.room<|vq a c).d=(b.room a).d.prod (b.room c).d:=prod_edge ..
section
variable{U:b.Q.C.Zone (core a)}{V:b.Q.C.Zone (core c)}
def white(U:b.Q.C.Zone (core a)):Film b.cold a:=⟨λ _=>(bay a).hull U,vh _⟩
lemma qQ4:lL (@white b):=by refine vD λ _ _ a=>vB λ _ r _ U=>?_;have e:=(Obj.legal_hull.M<|pk.M<|a.R r).A U;exact vB λ _ w _ _=>e.R w
lemma f7(k:(b.room a).Has U)(j):(b.white U).frame j=U:=Band.zone_hull k
lemma qGT(k:(b.room a).Has U)(w:(b.room c).Has V):(b.room<|vq a c).Has (U.prod V):=⟨by rw[d_prod];exact Band.prod_mono k.1 w.1,by rw[Gi];exact Band.prod_mono k.2 w.2⟩
abbrev pale:wv b where
 h:=b.cold
 s:=b.s.spool
 room:=b.room
 prod_n:=b.Gi
 prod_d:=b.d_prod
 desc f:=b.cold.desc f Classical.ofNonempty
 pad _:=vZ _
 mono _:=by intro _ _ _;simp
 natural f:=by rw[Hom.comp_id,Hom.id_comp];rfl
 echo:=b.white
 montage {a U} k:=by
  have v{X:b.Q.C.Obj} (V:X.Sub):(vZ X).image V=V:=by apply Sub.ext;intro x;simp[ql]
  rw[v];unfold Tune.cell Film.montage
  have y:(b.white U).still=λ _=>Band.box k:=funext λj=>
   db1<|b.f7 k j
  rw[y]
 product k w:=dc0 (λj=>by
  rw[b.f7<|b.qGT k w,dee,b.f7 k,b.f7 w])
end
section
variable{p:b.P}{U:b.Q.H.Zone (core a)}{V:b.Q.H.Zone (core c)}
abbrev Y6(p:b.P)(a:b.W):=b.Wt p<|b.room a
lemma Dt(p)(a c:b.W):(b.Y6 p<|vq a c).n=(b.Y6 p a).n.prod (b.Y6 p c).n:=by change b.Q.red p (b.room _).n=_;rw[b.Gi];exact b.Q.red_prod ..
lemma AZ(p)(a c:b.W):(b.Y6 p<|vq a c).d=(b.Y6 p a).d.prod (b.Y6 p c).d:=by change b.Q.red p (b.room _).d=_;rw[b.d_prod];exact b.Q.red_prod ..
def Y3(p:b.P)(U:b.Q.H.Zone (core a)):=b.emit p (λ _=>(b.lane a p).hull U)<|vh _
lemma qO5:lL (@Y3 b):=by refine vD λ _ _ a=>vB λ _ r _ p=>vB λ _ s _ U=>?_;have z:=(a.R r).R s;have l:=p.R s;have h:=(Obj.legal_hull.M<|(b.legal_lane.M z).A l).A U;unfold Y3;exact b.qnE z l (vB λ _ w _ _=>h.R w)
open Classical in
lemma A5(k:(b.Y6 p a).Has U)(j):(b.Y3 p U).frame j=if p=b.label j then U else (b.Y6 (b.label j) a).d:=by
 rw[Y3,Wd]
 split
 ·exact Band.zone_hull k
 ·rfl
lemma qe1(k:(b.Y6 p a).Has U)(w:(b.Y6 p c).Has V):(b.Y6 p<|vq a c).Has (U.prod V):=⟨by rw[AZ];exact Band.prod_mono k.1 w.1,by rw[Dt];exact Band.prod_mono k.2 w.2⟩
abbrev ruby(p:b.P):wv b where
 h:=b.hot
 s:=Hot.spool b.q
 room:=b.Y6 p
 prod_n:=b.Dt p
 prod_d:=b.AZ p
 desc f:=b.WS f p
 pad a:=b.pad a p
 mono a:=b.mV a p
 natural f:=b.hQ f p
 echo:=b.Y3 p
 montage {a U} k:=by
  rw[Y3,fw,show(b.lane a p).hull U=Band.box k from
   db1<|Band.zone_hull k]
  rfl
 product k w:=dc0 (λj=>by
  rw[b.A5<|b.qe1 k w,dee,b.A5 k,b.A5 w]
  by_cases e:p=b.label j
  ·simp only[e,if_true];exact if_pos trivial
  ·simp only[if_neg e];exact(if_neg e).trans (b.AZ ..))
def melt(p:b.P)(U:b.Q.H.Zone (core a)):b.H.Zone a:=b.q.oL b.t<|b.Y3 p U
lemma gU(k:(b.Y6 p a).Has U):(b.ruby p).Hit U (b.melt p U):=⟨k,b.q.screen ..⟩
lemma pe:lL (@melt b):=by
 refine vD λ _ _ a=>vB λ _ r _ p=>vB λ _ s _ U=>?_;have z:=(a.R r).R s
 exact(Hot.qmU (q:=b.q) (t:=b.t) |>.M z).A
  (((b.qO5.M z).A<|p.R s).A U)
lemma jU(p){W:b.Q.C.Zone (core a)}{w:b.C.Zone a}(e:b.pale.Hit W w):(b.ruby p).Hit (b.Q.red p W) (b.red p w):=by
 have k:(b.Y6 p a).Has (b.Q.red p W):=⟨b.Q.red_mono p e.has.1,b.Q.red_mono p e.has.2⟩;refine⟨k,?_⟩
 have h:(b.ruby p).echo (b.Q.red p W)=b.dye p (b.white W):=by
  change b.Y3 _ _=_;apply dc0;intro j;rw[b.A5 k,b.oJ,b.f7 e.has]
 rw[h];exact b.oD p e.N2
end
section
variable{p:b.P}{X:Band b.Q.H (core a)}{Y:Band b.Q.H (core c)}
 {x:Band b.H a} {y:Band b.H c}
variable(i:(b.ruby p).Lit X x)(j:(b.ruby p).Lit Y y)
section
open Classical
variable{W:X.obj.Sub}{w:x.obj.Sub}{T:b.G.R}{t:b.L.R}
lemma YT(e:i.gate.Matches W w)(k:b.t.Fix T t):i.gate.Matches (W.roll T) (w.roll t):=by
 replace e:=i.test.mp e
 apply i.test.mpr;refine⟨i.has _,?_⟩
 have l:b.Y3 p (W.roll T).zone = (b.Y3 p W.zone).roll T⊔b.Y3 p X.d:=by
  refine dc0 λj=> ?_
  rw[b.A5<|i.has _,Film.aO,Film.qC4 (h:=b.hot),b.A5 e.has,b.A5 i.d.has,sup_assoc]
  split
  · subst p
    rw[sup_eq_right.mpr i.d.has.1];exact W.zone_roll T
  · let D:=(b.Y6 (b.label j) a).d
    change D=D.roll T⊔(D⊔D);rw[sup_idem,sup_eq_right.mpr];intro s y h;obtain⟨_,g,rfl⟩:=Zone.mem_roll.mp h;exact D.roll_mem T g
 change wj (b.Y3 _ _) _;rw[l,Sub.zone_roll];exact(e.N2.roll k).sup i.d.N2
lemma qEG(e:i.gate.Matches W w)(k:b.t.Fix T t):i.gate.Matches (W.back T) (w.back t):=by
 replace e:=i.test.mp e
 apply i.test.mpr;refine⟨i.has _,?_⟩
 have l:b.Y3 p (W.back T).zone = b.Y3 p X.n⊓(b.Y3 p W.zone).back T:=by
  refine dc0 λj=> ?_;rw[b.A5<|i.has _,Film.qC1 (h:=b.hot),b.A5 e.has,b.A5 i.n.has]
  split
  ·rfl
  · apply Zone.ext;intro x
    rw[Zone.mem_rollPre];exact(and_iff_left_of_imp<|Zone.roll_mem _ T).symm
 change wj (b.Y3 _ _) _;rw[l];exact i.n.N2.rollPre e.N2 k
end
lemma bR{G:sC}{K:Sig G}{C:HX G K}{X:C.Obj}(F:(hH X X))(U:X.Sub):F.image U<=U ↔ (F.graph.zone⊓U.zone.prod X.num).image (Knobs.snd ..)<=U.zone:=by
 have h:F.image U=(Hom.snd X X).image (F.graph⊓U.prod ⊤):=by
  apply Sub.ext;intro x;simp[ql,El.exists_pair];aesop
 rw[h,<-Sub.zone_le];change((Descends.snd X X).hom.image _).zone<=U.zone↔_;rw[ddd,sup_le_iff,and_iff_left U.lo];rfl
open Classical
lemma stable{F:(hH X.obj X.obj)}{f:(hH x.obj x.obj)}(e:i.gate.Maps i.gate F f)(h:∀U,F.image U<=U)(w:x.obj.Sub):f.image w<=w:=by
 have g:=e.graph;rw[i.xJ] at g
 replace g:=(i.prod i).test.mp g
 have l:wj (b.Y3 p X.d) x.d:=i.d.N2;have t:wj (b.Y3 p X.n) x.n:=i.n.N2
 obtain⟨W,r,k⟩:=l.between t
   (λj=>by
    rw[b.A5 i.d.has,b.A5 i.n.has]
    split;exact X.le;exact vF) w.lo w.hi
 rw[bR];have u:wj (b.Y3 (a:=vq a a) p F.graph.zone) f.graph.zone:=g.N2;apply((u.inf<|r.prod t).image<|Knobs.snd a a).le r;intro j
 rw[Film.frame_image,sup_le_iff,and_iff_left<|W.lo j,Film.frame_inf,dee,b.A5 g.has,b.A5 i.n.has]
 split
 · have s:=k j
   rw[b.A5 i.d.has,b.A5 i.n.has,q9 ‹_›,q9 ‹_›] at s;exact(bR F ⟨_,s.1,s.2⟩).mp (h _)
 · apply le_trans _ (W.lo j)
   exact(Zone.image_mono _ inf_le_left).trans (b.WS (Knobs.snd a a) _).den_image
end
structure wx (p:b.P) (a:b.W) (X:b.Q.H.Obj) where
 high:Band b.Q.H (core a)
 low:Band b.H a
 lit:(b.ruby p).Lit high low
 plate:(HX.Obj.Iso X high.obj)
namespace wx
section
variable{b}{p:b.P}{X Y:b.Q.H.Obj}
def space(b:wl):=((b.Q.H.zoneSpace.prod b.Q.H.zoneSpace).prod<|b.H.zoneSpace.prod b.H.zoneSpace).prod b.Q.H.zoneSpace
instance:Law (b.wx p a X) (space b):=Law.pull (β:=Σ z:Band b.Q.H (core a)×Band b.H a,(HX.Obj.Iso X z.1.obj)) λh=>⟨(h.high,h.low),h.plate⟩
instance:AllLegal (b.wx p a X):=⟨λh I=>⟨⟨legal_all h.high I,legal_all h.low I⟩,legal_all h.plate I⟩⟩
lemma c8:lL (@plate b):=by refine vD λ _ Z A=>vB λ _ W X Q=>vB λ _ T U N=>vB λI V u h=> ?_;exact h.2
variable(h:b.wx p a X)
abbrev obj:=h.low.obj
lemma legal_obj:lL (@obj b):=by refine vD λ _ _ ha=>vB λ _ h _ j=>vB λ _ k _ v=>vB λ _ w _ x=>?_;have ha:=((ha.R h).R k).R w;exact⟨ha,x.1.2⟩
lemma qGS:∃T,Portal.Maps T h.lit.gate h.plate.hom (vZ _):=have j:(vZ h.obj).Bijective:=(Iso.refl _).bijective
 Portal.exists_left h.plate.injective j.1 (by rw[h.plate.range_eq,j.2.range];exact JB _)
def gate:Portal b.tune X h.obj:=h.qGS.choose
lemma EG:h.gate.Maps h.lit.gate h.plate.hom (vZ _):=h.qGS.choose_spec
lemma view(z):h.lit.gate.view (b.tune.shot h.plate.hom z)=h.gate.view z:=by simpa using h.EG z
lemma Ih:h.lit.gate.Maps h.gate h.plate.symm.hom (vZ _):=by
 apply Portal.Maps.cancel_mono _ h.EG h.plate.injective
 have:h.plate.hom.comp h.plate.symm.hom=vZ _:=by apply Hom.ext;intro x;simp
 rw[this,Hom.id_comp];exact Portal.id _
lemma test{U:X.Sub}{u:h.obj.Sub}:h.gate.Matches U u↔h.lit.gate.Matches (h.plate.image U) u:=have e:(vZ _).image u=u:=Iso.image_refl u
 ⟨λg=>by simpa only[e] using h.EG.image g,λg=>by simpa only[Iso.symm_image_image,e] using h.Ih.image g⟩
lemma roll{U:X.Sub}{u:h.obj.Sub}(e:h.gate.Matches U u){T t}(k:b.t.Fix T t):h.gate.Matches (U.roll T) (u.roll t):=by rw[h.test,Hom.image_roll];exact b.YT _ (h.test.mp e) k
lemma back{U:X.Sub}{u:h.obj.Sub}(e:h.gate.Matches U u){T t}(k:b.t.Fix T t):h.gate.Matches (U.back T) (u.back t):=by
 have q(W:X.Sub):h.plate.image W=h.plate.symm.preimage W:=by
  rw[Iso.preimage_eq,Iso.symm_symm]
 rw[h.test,q,Hom.preimage_back,<-q];exact b.qEG _ (h.test.mp e) k
lemma stable{F:(hH X X)}{f:(hH h.obj h.obj)}(e:h.gate.Maps h.gate F f)(k:∀U,F.image U<=U)(w:h.obj.Sub):f.image w<=w:=by have g:=h.EG.comp<|e.comp h.Ih;rw[Hom.id_comp,Hom.comp_id] at g;refine b.stable _ g (λU=> ?_) w;rw[vc,vc,C9,Iso.image_symm];exact k _
variable{R:Band b.Q.H (core a)}{r:Band b.H a}
abbrev blank(i:(b.ruby p).Lit R r):b.wx p a R.obj:=⟨_,_,i,Iso.refl _⟩
lemma we(i:(b.ruby p).Lit R r):(blank i).gate=i.gate:=by apply Portal.xv;apply AddEquiv.ext;intro z;rw[<-view];change i.gate.view (b.tune.shot (vZ _) z)=_;rw[Tune.shot_id,ddH]
def relabel(e:Y=X):b.wx p a Y:=e.symm ▸ h
lemma qmL:lL (@relabel b):=by
 refine vD λ _ A W=>vB λ _ T U N=>vB λ _ V J G=>vB λ _ O P K=>vB λ _ L M F=>vB λI E e v=> ?_;let a:=λj=>A<|T<|V<|O<|L<|E j;have k:AD a:=((((W.R T).R V).R O).R L).R E;let p:=λj=>U<|V<|O<|L<|E j;have l:AD p:=(((N.R V).R O).R L).R E;let X:=λj=>J<|O<|L<|E j;have s:AD X:=((G.R O).R L).R E;let Y:=λj=>P<|L<|E j;have r:AD Y:=(K.R L).R E;let g:=λj=>M<|E j;have h:AD g:=F.R E
 suffices ∀(Y:I->b.Q.H.Obj) (w:∀i,Y i=X i),AD (λi=>(g i).relabel<|w i) from this Y e
 intro Z w;have:Z=X:=funext w;subst Z;exact h
lemma zoU(e:Y=X):(h.relabel e).obj=h.obj:=by cases e;rfl
end
variable{b}{p:b.P}{X Y:b.Q.H.Obj}
 (h:b.wx p a X) (k:b.wx p c Y)
def into(U:X.Sub):h.obj.Sub:=h.lit.unpack (h.plate.image U) _<|b.gU<|h.lit.has _
lemma bV(U:X.Sub):h.gate.Matches U (h.into U):=h.test.mpr<|h.lit.Mh _ _<|b.gU<|h.lit.has _
lemma legal_into:lL (@into b):=by refine vD λ _ _ ha=>vB λ _ h _ hp=>vB λ _ j _ hX=>vB λ _ k _ hh=>vB λ _ v _ w=>?_;have ha:=(((ha.R h).R j).R k).R v;have hp:=((hp.R j).R k).R v;have hX:=(hX.R k).R v;have hh:=hh.R v;have z:=(Band.legal_obj.M<|Cable.legal_core.M ha).A hh.1.1;have f:=((Iso.legal_hom.M hX).A z).A hh.2;have i:=(((Hom.legal_image.M hX).A z).A f).A w;exact((b.pe.M ha).A hp).A ((Sub.legal_zone.M z).A i)
def face(F:(hH X Y)):(hH h.high.obj k.high.obj):=k.plate.hom.comp<|F.comp h.plate.symm.hom
set_option synthInstance.maxSize 2048 in
lemma ym:lL (@face b):=by refine vD λ _ _ ha=>vB λ _ h _ hc=>vB λ _ j _ k=>vB λ _ v _ hX=>vB λ _ w _ hY=>vB λ _ x _ hh=>vB λ _ y _ hk=>vB λ _ r _ l=>?_;have ha:=((((((ha.R h).R j).R v).R w).R x).R y).R r;have hc:=(((((hc.R j).R v).R w).R x).R y).R r;have hX:=(((hX.R w).R x).R y).R r;have hY:=((hY.R x).R y).R r;have hh:=(hh.R y).R r;have hk:=hk.R r;have z:=(Band.legal_obj.M<|Cable.legal_core.M ha).A hh.1.1;have s:=((Iso.legal_symm.M hX).A z).A hh.2;have f:=((((Hom.legal_comp.M z).A hX).A hY).A l).A<|((Iso.legal_hom.M z).A hX).A s;have t:=(Band.legal_obj.M<|Cable.legal_core.M hc).A hk.1.1;exact((((Hom.legal_comp.M z).A hY).A t).A<|((Iso.legal_hom.M hY).A t).A hk.2).A f
def down(F:(hH X Y)):(hH h.obj k.obj):=h.lit.restore k.lit (h.face k F) _<|b.gU<|(h.lit.prod k.lit).has _
lemma H6(F:(hH X Y)):h.gate.Maps k.gate F (h.down k F):=by
 have g:h.lit.gate.Maps k.lit.gate (h.face k F) (h.down k F):=h.lit.aQ k.lit _ _ _
 have j:k.plate.symm.hom.comp ((h.face k F).comp h.plate.hom)=F:=by
  apply Hom.ext;intro x;simp[face]
 have r:=k.Ih.comp<|g.comp h.EG;rwa[j,Hom.id_comp,Hom.comp_id] at r
set_option synthInstance.maxSize 2048 in
lemma legal_down:lL (@down b):=by refine vD λ _ _ ha=>vB λ _ h _ hc=>vB λ _ j _ hp=>vB λ _ k _ hX=>vB λ _ v _ hY=>vB λ _ w _ hh=>vB λ _ x _ hk=>vB λ _ y _ z=>?_;have ha:=((((((ha.R h).R j).R k).R v).R w).R x).R y;have hc:=(((((hc.R j).R k).R v).R w).R x).R y;have hp:=((((hp.R k).R v).R w).R x).R y;have hX:=(((hX.R v).R w).R x).R y;have hY:=((hY.R w).R x).R y;have hh:=(hh.R x).R y;have hk:=hk.R y;have e:=((((((ym.M ha).A hc).A hp).A hX).A hY).A hh).A hk;have d:=(Cable.legal_prod.M ha).A hc;exact((b.pe.M d).A hp).A (e.A z)
end wl.wx
section
variable{G:sC}{K:Sig G}{C:HX G K}{X Y:C.Obj}
def tt(F:(HX.Obj.Iso X Y))(U:X.Sub):(HX.Obj.Iso U.obj (F.image U).obj) where
 hom:=F.hom.subMap _ _ vF
 bijective:=by
  constructor
  · intro s x y h
    apply U.inc_injective;apply F.injective;simpa using vW (λz=>(F.image U).inc z) h
  · intro s y
    obtain⟨x,j,e⟩:=ql.mp<|(F.image U).inc_mem y;obtain⟨x,rfl⟩:=Sub.exists_inc j;exact⟨x,(F.image U).inc_injective (by simpa)⟩
lemma qm0:lL (@tt G K C):=by refine vD λ _ _ hX=>vB λ _ h _ hY=>vB λ _ j _ hF=>vB λ _ k _ v=>?_;have hX:=((hX.R h).R j).R k;have hY:=(hY.R j).R k;have hF:=hF.R k;have f:=((Iso.legal_hom.M hX).A hY).A hF;have i:=(((Hom.legal_image.M hX).A hY).A f).A v;exact(((((Hom.legal_subMap.M hX).A hY).A f).A v).A i).A (vd λ _=>vF)
def ni(F:(hH X Y))(k:F.Surjective):(HX.Obj.Iso F.ker.quo Y) where
 hom:=F.desc _ vF
 bijective:=by
  constructor
  · intro s x y h
    obtain⟨x,rfl⟩:=F.ker.proj_surjective x;obtain⟨y,rfl⟩:=F.ker.proj_surjective y
    simpa[Sub.proj_eq,sub_eq_zero]
     using h
  · intro s y
    obtain⟨x,rfl⟩:=k y;exact⟨_,Hom.desc_proj ..⟩
lemma qmK:lL (@ni G K C):=by refine vD λ _ _ hX=>vB λ _ h _ hY=>vB λ _ j _ hF=>vB λ _ k _ v=>?_;have hX:=((hX.R h).R j).R k;have hY:=(hY.R j).R k;have hF:=hF.R k;have i:=((Hom.legal_ker.M hX).A hY).A hF;exact((((Hom.legal_desc.M hX).A hY).A hF).A i).A (vd λ _=>vF)
end
namespace wl.wx
variable{b:wl}{p:b.P}{a:b.W}{X Y:b.Q.H.Obj}
 (h:b.wx p a X) (U:X.Sub)
lemma dh:h.lit.gate.Matches (h.plate.image U) (h.into U):=h.test.mp<|h.bV U
abbrev sub:b.wx p a U.obj:=⟨_,_,h.lit.sub<|h.dh U,tt h.plate U⟩
lemma legal_sub:lL (@sub b):=by refine vD λ _ _ hp=>vB λ _ h _ ha=>vB λ _ k _ hX=>vB λ _ v _ hh=>vB λ _ w _ x=>?_;have hp:=(((hp.R h).R k).R v).R w;have ha:=((ha.R k).R v).R w;have hX:=(hX.R v).R w;have hh:=hh.R w;have z:=(Band.legal_obj.M<|Cable.legal_core.M ha).A hh.1.1;have f:=((Iso.legal_hom.M hX).A z).A hh.2;have i:=(((Hom.legal_image.M hX).A z).A f).A x;have j:=((((legal_into.M ha).A hp).A hX).A hh).A x;exact⟨⟨⟨i,hh.1.1.2⟩,⟨j,hh.1.2.2⟩⟩,(((qm0.M hX).A z).A hh.2).A x⟩
lemma xx:(h.sub U).gate=(h.bV U).obj:=by
 have j:(h.plate.image U).inc.comp (h.sub U).plate.hom=h.plate.hom.comp U.inc:=by
  apply Hom.ext;intro x
  exact(vS (h.plate.image U).inc (tt h.plate U).hom x).trans
   ((Hom.inc_subMap h.plate.hom U (h.plate.image U) vF x).trans (vS h.plate.hom U.inc x).symm)
 have inc:(h.sub U).lit.gate.Maps h.lit.gate
   (h.plate.image U).inc (h.into U).inc:=by
  change(h.lit.sub<|h.dh U).gate.Maps _ _ _;rw[h.lit.xx];exact(h.dh U).inc
 have m:(h.sub U).gate.Maps h.gate U.inc (h.into U).inc:=by
  apply Portal.Maps.cancel_mono _ h.EG h.plate.injective
  exact(congrArg₂ (λF f=>(h.sub U).gate.Maps h.lit.gate F f) j<|(Hom.comp_id (h.into U).inc).trans (Hom.id_comp (h.into U).inc).symm).mp
    (inc.comp (h.sub U).EG)
 apply Portal.xv;apply AddEquiv.ext;intro z;exact(h.into U).inc_injective ((m z).symm.trans<|(h.bV U).inc z)
def via(F:(hH X Y))(k:F.Surjective):b.wx p a Y:=let f:=F.comp h.plate.symm.hom;let m:=h.lit.Mh f.ker _ (b.gU<|h.lit.has f.ker)
 ⟨_,_,h.lit.quo m,(ni f<|k.comp h.plate.symm.surjective).symm⟩
lemma legal_via:lL (@via b):=by
 refine vD λ _ _ hp=>vB λ _ h _ ha=>vB λ _ j _ hX=>vB λ _ w _ hY=>vB λ _ x H hh=>vB λ _ y _ hF=>vB λ _ r k t=>?_;have hp:=(((((hp.R h).R j).R w).R x).R y).R r;have ha:=((((ha.R j).R w).R x).R y).R r;have hX:=(((hX.R w).R x).R y).R r;have hY:=((hY.R x).R y).R r;have hh:=(hh.R y).R r;have hF:=hF.R r;have z:=(Band.legal_obj.M<|Cable.legal_core.M ha).A hh.1.1;have s:=((Iso.legal_symm.M hX).A z).A hh.2;have f:=((((Hom.legal_comp.M z).A hX).A hY).A hF).A<|((Iso.legal_hom.M z).A hX).A s;have i:=((Hom.legal_ker.M z).A hY).A f;have v:=((b.pe.M ha).A hp).A<|(Sub.legal_zone.M z).A i
 refine⟨⟨⟨hh.1.1.1,i⟩,⟨hh.1.2.1,v⟩⟩,?_⟩;refine((Iso.legal_symm.M<|(Sub.legal_quo.M z).A i).A hY).A ?_;exact(((qmK.M z).A hY).A f).A (vd λi=>(k i).comp (H<|y<|r i).plate.symm.surjective)
end wl.wx
lemma Tune.zBQ{G L:sC}{t:Tune G L}{P:qx}{s:HFinset P}[G.Light s][L.Light s]{F:P->G.R}{f:P->L.R}(j:lL F)(hf:lL f)(e:∀p,t.Span (F p)<|f p):t.Span (Scale.sumOn s F) (Scale.sumOn s f):=by
 have h:∀i,i∈HFinset.pred s↔i∈s:=λ _=>HFinset.mem_pred
 have l:lL (λi:ISub (HFinset.pred s)=>F<|ival i):=vD λ _ _ i=>j.M<|HMeasure.legal_ival.M i;rw[<-Scale.sum_subtype h j,<-Scale.sum_subtype h hf];change t.Fix (va (λi:ISub (HFinset.pred s)=>F<|ival i)/t.unit) (va λi:ISub (HFinset.pred s)=>f<|ival i);rw[div_eq_inv_mul,<-dcy t.unit⁻¹ l]
 refine Tune.qBc (t:=t) (vD λT _ i=>(Scale.legal_mul.M (v2 t.unit⁻¹ T)).A<|l.M i) ?_;intro i;rw[<-div_eq_inv_mul];exact e _
namespace wl
variable(b:wl){a c:b.W}
def Bid(u:b.C.Zone a)(x:b.L.R):=∃U,b.s.spool.Cheap U/\wj U u/\b.t.Span (b.total U) x
def t5:=b.L.res b.Q.δ.val
lemma qBb:b.t.Fix b.Q.δ b.t5:=A1 b.discount
lemma zen:0<=b.t5:=b.t.fix0.le b.qBb b.Q.δ_nonneg
lemma qiz{u:b.C.Zone a}{x}(k:b.Bid u x):0<=x:=let ⟨_,_,_,s⟩:=k
 b.t.zero.le s<|b.total_nonneg _
lemma qiA{u:b.C.Zone a}{v:b.C.Zone c}{x y}(k:b.Bid u x)(h:b.Bid v y):∃z,b.Bid (u.prod v) z/\z<=x+y:=by
 obtain⟨U,j,e,s⟩:=k;obtain⟨V,l,d,r⟩:=h;have le:=b.XQ<|U.prod V;rw[b.gd] at le;have w:=((s.add r).fits.of_le (b.total_nonneg _) le).span
 exact⟨_,⟨_,wq.og (λi:Probe.solo=>i) (λ _=>a) (λ _=>c) j l IsInternal.id,(e.prod d).lag<|b.s.spool.prod j.script l.script,w⟩,w.le (s.add r) le⟩
lemma qiy{u:b.C.Zone a}{x}(f:b.reel.sig.Arr a c)(k:b.Bid u x):∃y z,b.Bid (u.ker f) y/\b.Bid (u.image f) z/\y+z<=x /\ y+z+back b.bar u f<=(1+b.t5)*x:=by
 obtain⟨U,n,e,s⟩:=k;obtain⟨i,j⟩:=n.io f;obtain⟨h,g⟩:=b.zJq U f
 have w:b.t.Span (b.voucher U f) (back b.bar u f):=Tune.zBQ (vD λT _ p=>
   let x:=v2 a T;let y:=v2 c T;let v:=((b.qOz.M x).A p).A<|wR U;let w:=(((Film.legal_image.M x).A y).A v).A<|wR f
   (Scale.legal_sub.M<|v2 (b.D*(U.image f).montage.dim) T).A
    ((Obj.Sub.legal_dim.M<|wR<|b.hot.box c).A<|(Film.legal_montage.M y).A w))
   (vD λT _ p=>
    let x:=v2 a T;let y:=v2 c T;let v:=((b.legal_red.M x).A p).A<|wR u;let w:=(((Zone.legal_image.M x).A y).A v).A<|wR f
    (Scale.legal_sub.M<|v2 (b.d*(u.image f).dim) T).A<|(Zone.legal_dim.M y).A w)
   λp=>(b.funds.times (e.image f).dim).sub ((b.oD p e).image f).dim
 have le:=qa (b.XQ<|U.ker f)<|b.XQ<|U.image f;have l:=le.trans h
 have r:=(s.fits.of_le (b.total_nonneg _)<|(JU<|b.total_nonneg _).trans l).span
 have q:=(s.fits.of_le (b.total_nonneg _)<|(YZ<|b.total_nonneg _).trans l).span
 refine⟨_,_,⟨_,j,(e.ker f).lag<|b.s.spool.ker f n.script,q⟩,⟨_,i,(e.image f).lag<|b.s.spool.image f n.script,r⟩,(q.add r).le s l,?_⟩
 exact((q.add r).add w).le ((b.t.fix1.add b.qBb).times s)
  ((qa le vF).trans g)
def τ:=factor b.bar*b.L.res b.L.v
lemma v_pos:0<b.L.res b.L.v:=by have g:b.L.Mod b.L.v:=dcc.mp vF;apply lt_of_lt_of_le daS;rw[<-dc7];exact Scale.res_compare b.L.mod_one g<|one_le_two.trans b.L.two_le
lemma τ_nonneg:0<=b.τ:=vj (factor_nonneg _) b.v_pos.le
def limit(a:b.W):=b.τ*(b.s.spool.roof b.t a).dim+1
lemma qPo:lL b.limit:=vD λT _ a=>(Scale.legal_add.M<|(Scale.legal_mul.M<|wR b.τ).A<|(Zone.legal_dim.M a).A<|(wq.qP6 (s:=b.s.spool) (t:=b.t)).M a).A<|wR 1
def cost(V:Film b.cold a):=b.t.clip (b.limit a)<|b.total V
def ask(u:b.C.Zone a)(V:Film b.cold a)(v:b.C.Zone a):=b.cost V+b.τ*rink u v
def token{P:Probe}{A:P->b.W}(m:b.s.spool.Shelf A)(p)(u:b.C.Zone (A p))(k:m.T):=b.ask u (m.give p k)<|b.s.spool.project b.t _ (m.cheap p k).xy
lemma bz{P:Probe}{A:P->b.W}(m:b.s.spool.Shelf A)(p)(u:b.C.Zone (A p)){V:Film b.cold (A p)}{v}(hV:b.s.spool.Cheap V)(e:wj V (s:=b.s.spool) (t:=b.t) v):∃k,b.token m p u k<=b.ask u V v:=by obtain⟨k,w⟩:=m.Be p hV;have s:=b.s.spool.N2 b.t _ (m.cheap p k).xy;refine⟨k,?_⟩;rw[token,s.unique (w.symm ▸ e.lag hV.script),w];exact qa (Tune.clip_mono (b.total_nonneg _)<|b.XQ V) vF
lemma zeW{I:oI.{3}}{P:Probe}(g:I->P)(A:P->b.W){u v:∀i,b.C.Zone<|A<|g i}{V:∀i,Film b.cold<|A<|g i}(hu:b.C.rplot u)(hV:b.s.spool.Stock V)(e:∀i,wj (V i)<|v i)(hg:iN g)(hA:lL A):Penalty (λi=>b.ask (u i) (V i)<|v i):=by
 have f:=hV.t7 g A hg hA;refine Penalty.add ?_ (Penalty.mul_left ?_ (.const b.τ) (λ _=>b.τ_nonneg))
 · obtain⟨_,h⟩:=f
   exact Tune.zeX b.s.low b.s.thin
    (b.pair.price (a:=λp=>(b.cold.box<|A p).wire) g hg (vD λ _ _ i=>Obj.legal_wire.M<|b.cold.legal_box.M<|hA.M i) h)
    (λ _=>b.total_nonneg _)
    ((show lL (λp=>b.limit<|A p) from vD λ _ _ i=>b.qPo.M<|hA.M i).global.pull g hg)
 obtain⟨U,j,w⟩:=wj.rplot.mp hu;refine(jq.penalty (t:=b.t) g A (j.t7 g A hg hA) f b.s.low hg hA).congr λi=> ?_;rw[rink,Zone.leak,Zone.leak,(w i).size,(e i).size,((w i).inf<|e i).size,((e i).inf<|w i).size];rfl
lemma s5{I:oI.{3}}{P:Probe}(g:I->P){A:P->b.W}(m:b.s.spool.Shelf A){u:∀i,b.C.Zone<|A<|g i}(k:I->m.T)(hu:b.C.rplot u)(hg:iN g)(hA:lL A)(h:iN k):Penalty (λi=>b.token m (g i) (u i)<|k i):=b.zeW g A hu (m.stock g k hg h) (λ _=>b.s.spool.N2 ..) hg hA
lemma IZ(u:b.C.Zone a):∃x,(∀{V v},b.s.spool.Cheap V->wj V v->x<=b.ask u V v) /\ (∃V v,b.s.spool.Cheap V/\wj V v/\x=b.ask u V v):=by
 obtain⟨m⟩:=b.s.shelf (A:=λ _:Probe.solo=>a)<|vh a;let p:Probe.solo:=std PUnit.unit;have:=m.ne;obtain⟨_,cheap,w⟩:=wj.cheap u
 obtain⟨k,j⟩:=Reward.exists_max<|b.s5 (λ _=>p) m (λk=>k) (wj.rplot.mpr ⟨_,cheap.stock,λ _=>w⟩) (q6 _ p) (vh a) IsInternal.id;refine⟨b.token m p u k,λ{_ _} h e=> ?_,_,_,m.cheap p k,b.s.spool.N2 ..,rfl⟩;obtain⟨_,w⟩:=b.bz m p u h e;exact(neg_le_neg_iff.mp<|j _).trans w
def ht(u:b.C.Zone a):=(b.IZ u).choose
lemma ht_le(u:b.C.Zone a){V v}(hV:b.s.spool.Cheap V)(e:wj V v):b.ht u<=b.ask u V v:=(b.IZ u).choose_spec.1 hV e
lemma k6(u:b.C.Zone a):∃V v,b.s.spool.Cheap V/\wj V v/\b.ht u=b.ask u V v:=(b.IZ u).choose_spec.2
lemma sB{I:oI.{3}}{P:Probe}(g:I->P)(A:P->b.W){u:∀i,b.C.Zone<|A<|g i}(hu:b.C.rplot u)(hg:iN g)(hA:lL A):Penalty (λi=>b.ht<|u i):=by
 obtain⟨m⟩:=b.s.shelf hA
 have h(i k):b.ht (u i)<=b.token m (g i) (u i) k:=b.ht_le _ (m.cheap ..) (b.s.spool.N2 ..);obtain⟨g,rfl⟩:=hg
 refine Reward.is_max (λi k=>neg_le_neg<|h i k) (λi=> ?_)
  (b.s5 (λz=>g<|ifst z) m isnd (Wealth.pull ifst (hA.petit.pull g<|dcF g) hu dd0) ((dcF g).comp dd0) hA second_internal)
 obtain⟨_,_,cheap,e,w⟩:=b.k6<|u i;obtain⟨k,v⟩:=b.bz m (g i) (u i) cheap e;exact⟨k,neg_inj.mpr<|vt (v.trans_eq w.symm)<|h i k⟩
lemma legal_ht:lL (@ht b):=by
 refine vD λJ T j=>vB λP r u k=> ?_;let A:=λi=>T<|ieval r i;have h:AD A:=j.R r
 exact dbS.mpr (b.sB (λi=>i) A ((Wealth.probe<|dbS.mp h).mpr<|dbS.mp k) IsInternal.id<|dbS.mp h).legal
lemma offered(u:b.C.Zone a){v:b.C.Zone a}{x}(h:b.Bid v x):b.ht u<=x+b.τ*rink u v:=let ⟨_,cheap,e,s⟩:=h
 (b.ht_le u cheap e).trans<|qa (Tune.qn9 (b.total_nonneg _) s) vF
lemma below(u:b.C.Zone a):b.ht u<b.limit a:=by
 have bot:b.Bid (⊥ : b.C.Zone a) 0:=⟨_,b.s.spool.cheap_bot,wj.bot,by
  rw[bl];exact b.t.zero⟩
 apply(b.offered u bot).trans_lt;rw[zero_add,rink,Zone.leak_bot,Zone.bot_leak,add_zero]
 exact(MX (Zone.dim_mono<|wq.roof_all u) b.τ_nonneg).trans_lt (lt_add_of_pos_right _ daS)
abbrev pool:Pool b.bar b.τ b.t5 where
 Bid:=b.Bid
 ht:=b.ht
 legal_ht:=b.legal_ht
 lip_nn:=b.τ_nonneg
 pct_nn:=b.zen
 minimum u:=
  let ⟨V,v,cheap,e,w⟩:=b.k6 u
  have h:b.cost V<b.limit _:=
   (YZ<|vj b.τ_nonneg<|rink_nonneg u v).trans_lt
    (w.ge.trans_lt<|b.below u)
  ⟨v,b.cost V,⟨V,cheap,e,Tune.qob (b.total_nonneg _) h⟩,w⟩
 offered:=b.offered
 nonneg:=b.qiz
 prod:=b.qiA
 grade:=b.qiy
abbrev gauge:QGauge b.L b.P b.labels b.d b.reel.sig:=b.pool.gauge (max b.t5 (b.L.res b.L.v)⁻¹) (q8 ..) (by
 apply le_trans _<|GX (AU ..) b.τ_nonneg
 rw[τ,vs<|factor _,<-AK,inv_mul_cancel₀ b.v_pos.ne',FU])
lemma qIJ(U:Film b.cold a)(hU:b.s.spool.Cheap U){u:b.C.Zone a}(e:wj U u):(lE b.L.v ((b.gauge.ht u).val) (b.total U/b.t.unit).val):=by have h:=b.ht_le u hU e;rw[ask,rink_self,mul_zero,add_zero] at h;exact le_trans' h<|Tune.clip_le<|b.total_nonneg _
where
 le_trans' {x y:b.L.R} {z:qt} (h:x<=y)
  (k:(lE b.L.v y.val z)):(lE b.L.v x.val z):=(dbI.mp h).trans k
end wl
section
variable{r:Reel}(q:Cold r.C){a:r.K.Wire}
def Cold.stamp(n:ℕ):=q.A*(n:qt)
lemma Cold.uJ{I:oI}(f:I->r.C.Zone a)(hf:lL f):∀ᶠ n in Filter.atTop, ∀i,X6 (r:=r) q.toCompiler (q.stamp n) (f i):=by
 suffices h:∃n, ∀i,X6 (r:=r) q.toCompiler (q.stamp n) (f i) by
  obtain⟨n,k⟩:=h;refine Filter.eventually_atTop.mpr ⟨n,λm y i=>q.mono (k i) λ _=> ?_⟩;exact MX (by exact_mod_cast y) q.pos.le
 by_contra! bad
 choose v hv using bad
 obtain⟨g,s⟩:=extend_seq v;obtain⟨P,l,u,e⟩:=Testable.exists_retract (A:=HFin horizonN)
 obtain⟨n,w⟩:=q.supply (Z:=λp=>f<|g<|hval<|l p) (vh a)
  (vD λ _ _ i=>hf.M<|(vf g).M<|legal_hval.M<|(vf l).M i)
 obtain⟨j,t⟩:∃j:HFin horizonN,hval j=std n:=by
  have h:=horizonN_gt n
  (revert h;refine(w5 (ad pS horizonN) _) ?_;rintro _ h)
  exact⟨⟨n,h⟩,rfl⟩
 apply hv n;rw[<-s,<-t,<-e j];exact w.pull (λ _=>u j) (q6 ..)
namespace Cold
lemma single(U:r.C.Zone a):∀ᶠ n in Filter.atTop,X6 (r:=r) q.toCompiler (q.stamp n) U:=(q.uJ (λ _:Probe.solo=>U)<|vh U).mono λ _ h=>h<|std PUnit.unit
lemma VT{I J:qx}(f:I->J->r.C.Zone a)(hf:lL f):∀ᶠ n in Filter.atTop, ∀i j,X6 (r:=r) q.toCompiler (q.stamp n) (f i j):=(q.uJ (λx:(ProdObj I J)=>f (ifst x)<|isnd x) hf.uncurryPair).mono λ _ h i j=>by simpa using h (ipair i j)
lemma qD5{I J K:qx}(f:I->J->K->r.C.Zone a)(hf:lL f):∀ᶠ n in Filter.atTop, ∀i j k,X6 (r:=r) q.toCompiler (q.stamp n) (f i j k):=(q.uJ (λx:(ProdObj I (ProdObj J K))=>f (ifst x) (ifst<|isnd x)<|isnd<|isnd x) (vD λ _ _ z=>let t:=legal_isnd.M z;((hf.M<|legal_ifst.M z).A<|legal_ifst.M t).A<|legal_isnd.M t)).mono λ _ h i j k=>by simpa using h (ipair i<|ipair j k)
lemma qD6{I J K L:qx}(f:I->J->K->L->r.C.Zone a)(hf:lL f):∀ᶠ n in Filter.atTop, ∀i j k l,X6 (r:=r) q.toCompiler (q.stamp n) (f i j k l):=(q.uJ (λx:(ProdObj I (ProdObj J (ProdObj K L)))=>f (ifst x) (ifst<|isnd x) (ifst<|isnd<|isnd x)<|isnd<|isnd<|isnd x) (vD λ _ _ z=>let t:=legal_isnd.M z
 let u:=legal_isnd.M t
 (((hf.M<|legal_ifst.M z).A<|legal_ifst.M t).A<|legal_ifst.M u).A<|legal_isnd.M u)).mono λ _ h i j k l=>by simpa using h (ipair i<|ipair j<|ipair k l)
end Cold
end
end OAI.NumberTheory.EllipticRank.Low
end
