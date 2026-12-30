import Conjectures.CenterManuscripts.HilbertRationalRankAlgorithm.P091
import Conjectures.CenterManuscripts.HilbertRationalRankAlgorithm.P093
import Conjectures.CenterManuscripts.HilbertRationalRankAlgorithm.P094
/- SPDX-License-Identifier: Apache-2.0
Modified for this proof from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2,
CGandGameEngineLearner/goldbach-proofs@e1d01966a06688ad52742408695dc1c57c922722
and cadamcat/tate-shafarevich-finiteness-lean4@7f684fc5d47bc2c0db67b59a84d9485c237994bf.
https://www.apache.org/licenses/LICENSE-2.0 -/
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA
open OAI.NumberTheory.RankCircuits.NSA.Pin21
noncomputable section
namespace OAI.NumberTheory.RFS
open RC
open OAI.NumberTheory.RankCircuits NSA Growth HX OAI.NumberTheory.RankCircuits.Square
open Conjectures.Bsd.SeedC03.HeckeWeil.AR Stage Tower WC
variable {G:Scale}
 {κ:HX.Sig G} {C:HX G κ}
 {κH:HX.Sig G} {H:HX G κH}
 {t:Roof G} {R:Curve C H t}
 {K:Type} [Field K] [NumberField K]
 {wt:FinPlace K->ℝ}
namespace RCPortal
variable [H.Rolls] {V:Venue K R} {W:WC wt} {P:RCPortal V W}
variable {X Y:C.Obj} {X' Y':HPrime->H.Obj} {a:R.Bundle X X'} {b:R.Bundle Y Y'}
variable {A B:W.Bundle}
namespace Link
variable [W.Sound] (l:P.Link a A) (m:P.Link b B)
lemma spec (v:FinPlace K) {f g} (h:a.Spec b (std v.1) f g) :
  A.Spec B (l.cold.map m.cold f) v ((l.hot v).map (m.hot v) g) where
 sync:=l.sync m v h
 sends:=by
  rw [← l.base v, <- m.base v]
  exact (l.hot v).sends (m.hot v) g
end RCPortal.Link
namespace RCPortal.Deck
variable [H.Rolls] {V:Venue K R}
 {D:Stage} {hotStage:FinPlace K->Stage}
 {M:∀ v,(hotStage v).Motion}
 {d:Deck V D M}
variable {X Y Z:C.Obj} {X' Y' Z':HPrime->H.Obj}
 {a:R.Bundle X X'} {b:R.Bundle Y Y'}
variable {F J:Contour D M}
namespace Seed
variable (s:d.Seed a F) (z:d.Seed b J)
abbrev stamp:d.Stamp F:=⟨_,_,a,s⟩
lemma qFS [C.Compact] [R.Graded] [D.Strict]
  (f:(HX.Hom X Y)) (w:d.Seed (a.prod b) J)
  {r:ℝ} (h:(AlmostLE 2 (a.pole b f) (G.ofReal r))) :
  s.deg ⊤ <= w.deg (w.cold.cut f.graph) + ↑r:=by
 have k:=s.grade w ((HX.Hom.id X).pair f) (s.cold.cut ⊤) (w.cold.cut ⊥) (r:=r)
  (by
   refine (zeM (G:=G) (x:=a.pole (a.prod b) ((HX.Hom.id X).pair f)) (y:=a.pole a (HX.Hom.id X)+a.pole b f) (a.pole_pair a b (HX.Hom.id X) f)).trans ?_
   simpa only [zero_add] using (zeL (G:=G) (x:=a.pole a (HX.Hom.id X)) (y:=0) a.pole_id).le.add h)
 have e:((HX.Hom.id X).pair f).preimage ⊥ = ⊥ := by
  apply HX.Obj.Sub.ext;intro x;simp +contextual [HX.Obj.El.ext_iff]
 rw [← s.cold.cut_preimage w.cold, <- s.cold.cut_image w.cold,e,
  <- HX.Hom.graphOver_eq_image,HX.Hom.graphOver_top,
  s.cold.cut_bot,w.cold.cut_bot,s.cold.cut_top,
  top_inf_eq,sup_bot_eq,w.deg_bot,s.deg_bot,add_zero,zero_add] at k
 exact k
end Seed
namespace Funds
variable [C.Compact] [R.Graded] [R.IsFree]
 [D.Full] [D.Bounded] [∀ v,(hotStage v).Full] [∀ v,(hotStage v).Bounded]
 (p:d.Funds wt)
 (s:d.Seed a F) (z:d.Seed b J)
lemma fee (f:(HX.Hom X Y)) {r:ℝ} (h:(AlmostLE 2 (a.pole b f) (G.ofReal r))) :
  (p.kit.bundle s.stamp).Fee (p.kit.bundle z.stamp) (s.cold.map z.cold f) r:=by
 rw [Bundle.Fee,Kit.deg_bundle,Kit.deg_prod_bundle]
 rw [← s.cold.cut_graph z.cold f]
 exact s.qFS f (s.stamp.prod z.stamp).label.s h
lemma sync (v:FinPlace K) {f g} (h:a.Spec b (std v.1) f g) :
  (p.kit.bundle s.stamp).Sync (p.kit.bundle z.stamp) (s.cold.map z.cold f) v
   ((s.hot v).map (z.hot v) g):=by
 intro x y
 rw [Kit.red_prod_bundle]
 rw [← s.cold.cut_graph z.cold f]
 have e:(p.kit.prod s.stamp z.stamp).red v ((s.cold.prod z.cold).cut f.graph)
   = ((s.hot v).map (z.hot v) g).graph:=by
  apply Heat.Link.Models.graph
  rw [← h.graph]
  exact (s.stamp.prod z.stamp).label.s.red v f.graph
 rw [e]
 exact Tower.Hom.mem_graph _
def portal:RCPortal V p.kit.build where
 toDeck:=d
 weight:=p.weight
 contourLaw:=d.contourLaw
 coat u:=p.kit.coat u.stamp
 bias₀ u:=Relax.bias u.cap
 lower₀ u U _ h:=(u.lower U h).trans (p.kit.deg_bundle u.stamp _).ge
 attain₀ u _ _ h:=u.relax.attain ((p.kit.deg_bundle u.stamp _).symm.trans h)
 fee₀ u w f _ h:=p.fee u w f h
 sync₀ u w v _ _ h:=p.sync u w v h
end RCPortal.Deck.Funds
instance [StagePortalTheory]:RCPortalTheory where
 create V wt k deep pays any:=by
  obtain ⟨X,Y,_⟩:=id any
  let y:=Y (std (⟨2,Nat.prime_two⟩:Nat.Primes))
  obtain ⟨_,_,_,_,_,_,_,unit,⟨d⟩⟩:=RCPortal.qy5 X y V deep pays
  have p:d.Funds wt:=⟨λ _=>unit,k,any⟩
  exact ⟨p.kit.build,p.kit.sound,⟨p.portal⟩⟩
namespace RC.Heat.Link
variable [H.Rolls] {B:G.R} {D:Stage} {M:D.Motion}
variable {read:∀ X:H.Obj,X.Sub->X.Sub->G.R}
 {P:Heat H B read M}
 {X Y:H.Obj} {y:Tower M}
lemma qy3 [D.Strict] (m:P.Link Y y) (f:(HX.Hom X Y)) (k:Brief f.range)
  (h:Bar B X) (rk:(P.loc X h).rank=y.rank) :
  ∃ l:P.Link X y,l.map m f=y.id:=by
 obtain ⟨e,eq,-⟩:=((P.root X h).zaJ m f k).iso rk
 let l:P.Link X y:=⟨h,e⟩
 refine ⟨l,?_⟩
 apply Tower.Hom.ext;intro u
 obtain ⟨x,rfl⟩:=l.iso.bijective.2 u
 rw [l.map_iso]
 change (P.root X h).map m f x=e.hom x
 rw [eq]
def back [D.Strict] (m:P.Link Y y) (f:(HX.Hom X Y)) (k:Brief f.range)
  (h:Bar B X) (rk:(P.loc X h).rank=y.rank):P.Link X y :=
 (qy3 m f k h rk).choose
lemma qgK [D.Strict] (m:P.Link Y y) (f:(HX.Hom X Y)) k h rk :
  (m.back f k h rk).map m f=y.id :=
 (qy3 m f k h rk).choose_spec
lemma qhx (l:P.Link X y) (m:P.Link Y y) (f:(HX.Hom X Y))
  (k:Brief f.range) (h:l.map m f=y.id) :
  l.base=m.lat f.range:=by
 have t:=l.zaJ m f k
 rw [h] at t
 refine le_antisymm t.sends ?_
 intro _ hu
 obtain ⟨_,h,rfl⟩:=t.lift _ hu
 exact h
end RC.Heat.Link
namespace RCPortal
variable [H.Rolls] {V:Venue K R} {W:WC wt} {P:RCPortal V W}
variable {X:C.Obj} {X' X₀:HPrime->H.Obj}
variable {a:R.Bundle X X'} {a₀:R.Bundle X X₀}
variable {i:∀ p,(HX.Hom (X₀ p) (X' p))} {s:Scale}
variable [W.Sound] {A:W.Bundle}
lemma qS5 [R.Sound] [R.IsFree] (P:RCPortal V W) (a:R.Bundle X X')
  (hf:RC.Fits a) {obj:W.C.Obj} (c:P.cold.Link X obj) (v:FinPlace K) :
  ((P.hot v).loc _ (P.bar a hf v)).rank=obj.vol :=
 (P.coat (P.seed a hf c (λw=>(P.hot w).root _ (P.bar a hf w)))).bundle.rank_loc v
namespace Link
variable [C.Compact] [R.Graded] [R.IsFree]
def zyA (l:P.Link a A) (h:ShortShrink a a₀ i) (v:FinPlace K) :
  (P.hot v).Link (X₀ (std v.1)) (A.loc v) :=
 (l.hot v).back (i (std v.1)) (h.brief v.1) (P.bar a₀ (l.fits.smaller P h) v)
  ((P.qS5 a₀ (l.fits.smaller P h) l.cold v).trans (A.rank_loc v).symm)
lemma zyB (l:P.Link a A) (h:ShortShrink a a₀ i) (v:FinPlace K) :
  (l.zyA h v).map (l.hot v) (i (std v.1))=(A.loc v).id :=
 RC.Heat.Link.qgK ..
end RCPortal.Link
variable [H.Rolls] {V:Venue K R} {W:WC wt} {P:RCPortal V W}
variable {X:C.Obj} {X' X₀:HPrime->H.Obj}
variable {a:R.Bundle X X'} {a₀:R.Bundle X X₀}
variable {i:∀ p,(HX.Hom (X₀ p) (X' p))} {s:Scale}
namespace RCPortal.Link
open Filter
variable {A:W.Bundle} (l:P.Link a A) (h:ShortShrink a a₀ i)
abbrev zyz (l:P.Link a A) (i:∀ p,(HX.Hom (X₀ p) (X' p))):A.Bases :=
 λv=>(l.hot v).lat (i (std v.1)).range
include h
lemma zyI:∀ v∉branches K h.ps,l.zyz i v=A.base v:=by
 intro v hv
 rw [qVM] at hv
 unfold zyz
 rw [h.off (P.pays _) hv,RC.Heat.Link.lat_top,l.base]
lemma zyG:∀ᶠ v in cofinite,l.zyz i v=A.base v :=
 (Finset.eventually_cofinite_notMem _).mono (l.zyI h)
abbrev shrunk (l:P.Link a A) (h:ShortShrink a a₀ i):W.Bundle :=
 A.modify (l.zyz i) (l.zyG h)
variable [W.Sound]
lemma zDa [R.Sound] :
  HasSt (a.fee i ⊤) (A.mass - (l.shrunk h).mass):=by
 rw [Bundle.mass_modify_sum _ _ _ _ (l.zyI h),sub_add_eq_sub_sub,sub_self,
  zero_sub, <- Finset.sum_neg_distrib]
 refine Eq.mp (congrArg (HasSt (a.fee i ⊤)) ?_) (h.zC9 l.hot)
 refine Finset.sum_congr rfl λv _ => ?_
 have le:l.zyz i v<=(l.hot v).base:=(l.hot v).lat_le_base (h.brief v.1)
 rw [gap,inf_eq_right.mpr le,← l.base v,Tower.Lat.idx_eq,← mul_neg,neg_sub]
variable [C.Compact] [R.Graded]
section
variable {d:W.Coat (l.shrunk h).face} (m:P.Link a₀ d.bundle)
lemma qiv (e:m.cold=l.cold) :
  m.bias<=l.bias:=by
 obtain ⟨U,u,k⟩:=m.attain (u:=⊥) (r:=0) (by simp [WC.Sound.deg_bot])
 rw [zero_add] at k
 have q:=l.bound U (r:=0) (by rw [← e,u];simp [WC.Sound.deg_bot])
 rw [zero_add] at q
 exact (k.le (HasSt.ofReal G _)).mpr ((h.d_le U).trans q)
lemma qU0 (e:m.cold=l.cold) :
  (l.shrunk h).mass+l.bias<=d.bundle.mass+m.bias:=by
 obtain ⟨U,u,k⟩:=l.attain A.deg_top
 have q:=m.bound U (r:=d.bundle.mass) (by rw [e,u];exact d.bundle.deg_top.le)
 have t:=((k.sub (l.zDa h)).le (HasSt.ofReal G _)).mpr ((h.qMS U).trans q)
 linarith only [t]
end
variable [R.IsFree]
lemma zyC (v:FinPlace K) (U) :
  (l.zyA h v).Models (a₀.red (std v.1) U) (A.red v (l.cold.cut U)):=by
 let s:=P.seed a₀ (l.fits.smaller P h) l.cold (l.zyA h)
 have k:=(P.link s).sync l v (h.spec (P.pays v.1))
 let B:=(P.coat s).bundle
 change B.Sync A (l.cold.map l.cold _) v ((l.zyA h v).map (l.hot v) _) at k
 rw [l.cold.map_id,l.zyB h] at k
 have k':A.Sync B A.obj.id v (A.loc v).id :=
  k.inverse (λ _=>rfl) (λ _=>rfl) (λ _=>rfl)
 have e (u:A.obj.Cut):A.red v u=B.red v u :=
  le_antisymm (k'.carries (by rw [Stage.Obj.Hom.id_map]))
    (k.carries (by erw [Stage.Obj.Hom.id_map]))
 rw [e]
 exact λ{_ _} hu hv=>s.red v U hu hv
def zyD (l:P.Link a A) (h:ShortShrink a a₀ i) :
  P.Seed a₀ (l.shrunk h).face where
 cold:=l.cold
 hot:=l.zyA h
 fits:=l.fits.smaller P h
 base v:=(l.zyA h v).qhx (l.hot v) _ (h.brief v.1) (l.zyB h v)
 red:=l.zyC h
def shrink (l:P.Link a A) (h:ShortShrink a a₀ i) :
  P.Link a₀ (l.shrunk h) where
 toSeed:=l.zyD h
 matchCoat:=by
  let m:=P.link (l.zyD h)
  refine Coat.Matches.modify_of_ge _ _ _ _ ?_ (λv => ?_) ?_
  · rw [← l.cold.map_id]
    exact m.integral l _ h.pole
  · rw [← l.cold.map_id,← l.zyB h v]
    exact m.sync l v (h.spec (P.pays v.1))
  · exact le_of_add_le_add_right ((l.qU0 h m rfl).trans
     (add_le_add_right (l.qiv h m rfl) _))
lemma zyF (v:FinPlace K) :
  ((l.shrink h).hot v).map (l.hot v) (i (std v.1))=(A.loc v).id :=
 l.zyB h v
end OAI.NumberTheory.RFS.RCPortal.Link
end
end
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA
open Pin21
open OAI.NumberTheory.RankCircuits.Growth
namespace OAI.NumberTheory.RankCircuits.Square
open NSA Growth HX
open ScaleSeq
lemma zob {i j:ℕ} (h:i<j) {x:Hy ℝ} (m:(SlackS j).Mod x):x<=Slack i :=
 (B35.far m ((Slack_gap h).shrink (SlackS_cmp j).1) (Slack_positive i)).le
lemma zn1 {i j:ℕ} (h:i<j):Slack j<=Slack i :=
 zob h (SlackS_cmp j).2
lemma znV {z:Params} (m:MeshParameters z) :
  z.u<=SlackS 600000000:=by
 exact Scale.le_def.mpr (m.low_bar.of_between z.u.v_pos.le
  (B35.far (B35.selfMod _) z.on_u.2 z.gaps.2.2.1).le)
lemma znZ (z:Params):z.floorWide<=z.ledge:=by
 have h:z.u.mid z.basic<z.basic:=z.qNn.2.1
 exact (B35.far (Scale.le_def.mp h.le) z.qNn.2.2.1
  (zero_lt_one.trans z.qNn.1)).le
lemma znX (z:Params):z.d.v<=z.bar :=
 (B35.far (B35.selfMod _) z.gaps_d.2 z.gaps.2.2.1).le
lemma zn4 (z:Params):z.ledge<=z.bar:=by
 have h:z.basic.mid (z.basic.mid z.bigger)<z.basic.mid z.bigger:=z.qNn.2.2.2
 have k:z.basic.mid z.bigger<z.bigger:=z.qTw.2.2
 have c:z.bigger.Mod z.ledge:=Scale.le_def.mp (h.trans k).le
 exact (B35.far c z.gaps_bigger.2 z.gaps.2.2.1).le
lemma znW {z:Params} (m:MeshParameters z):z.d<=SlackS 600000000 :=
 Scale.le_def.mpr (m.low_bar.of_between z.d.v_pos.le (znX z))
lemma zoe (n:ℕ):2<=Slack n:=by
 have g:=(Slack_gap (i:=n) (j:=n+1) (Nat.lt_add_one _)).shrink (SlackS_cmp (n+1)).1
 exact (B35.far (B35.twoMod _) g (Slack_positive n)).le
namespace Quote
def mk (s:Slot) (x y:(fixed ℝ)):Quote:=(by refine (im (adB1 (adB1 (adB1 start s) x) y) _).pick ?_;exact (λρ=>{ s:=ρ.1.1.2,x:=ρ.1.2,y:=ρ.2 }))
@[simp] theorem zs1 (s:Slot) (x y:(fixed ℝ)):(mk s x y).s=s:=by (refine (askSt (adB1 (adB1 (adB1 start s) x) y) _).use ?_;rintro ⟨⟨⟨_,s⟩,x⟩,y⟩);rfl
@[simp] theorem x_mk (s:Slot) (x y:(fixed ℝ)):(mk s x y).x=x:=by (refine (askSt (adB1 (adB1 (adB1 start s) x) y) _).use ?_;rintro ⟨⟨⟨_,s⟩,x⟩,y⟩);rfl
@[simp] theorem y_mk (s:Slot) (x y:(fixed ℝ)):(mk s x y).y=y:=by (refine (askSt (adB1 (adB1 (adB1 start s) x) y) _).use ?_;rintro ⟨⟨⟨_,s⟩,x⟩,y⟩);rfl
end Quote
namespace Params
variable (z:Params)
lemma qnV:∃ c,z.Client c:=by
 let s:Slot:=std default
 have k:s.b=2/\s.a=1/\s.t=1/\s.ell=hlog 2:=by
   unfold s
   (refine (askSt start _).use ?_;intro _)
   refine ⟨rfl,rfl,rfl,?_⟩
   exact show Real.log (2/1)=Real.log 2 by rw [div_one]
 refine ⟨Quote.mk s z.floorWide z.floorWide, ?_⟩
 rw [Client,Quote.zs1,Quote.x_mk,Quote.y_mk]
 have h:2<=z.slotCap:=(z.u.mid (z.u.mid z.basic)).two_le
 refine ⟨?_,?_,le_rfl,znZ z,le_rfl,znZ z⟩
 · unfold Live
   rw [k.1,k.2.1,k.2.2.1,inv_one]
   exact ⟨h,one_le_two.trans h,one_le_two.trans h⟩
 · rw [Slot.mu,k.2.2.1,k.2.2.2,one_mul]
   refine le_trans ?_ hlog_two.1
   rw [one_div]
   exact inv_anti₀ zero_lt_two (zoe _)
abbrev qcu:=HFin ((SlackN 590000000)^2+1)
private def pixel (x:(fixed ℝ)):qcu :=
 (by refine (im (adB1 (adB1 start (SlackN 590000000)) x) _).pick ?_
     exact (λρ=>⟨⌊ρ.2*Nat.cast ρ.1.2⌋₊ % (ρ.1.2^2+1),Nat.mod_lt _ (Nat.succ_pos _)⟩))
private lemma zjZ {n:ℕ} (p:0<(n:ℝ)) {x y:ℝ}
  (hx:0<=x/\x<=n) (hy:0<=y/\y<=n)
  (h : ⌊x*n⌋₊ % (n^2+1) = ⌊y*n⌋₊ % (n^2+1)) :
  |x-y| <= (n:ℝ)⁻¹:=by
 have g (a:ℝ) (e:0<=a/\a<=n) :
   (⌊a*n⌋₊ : ℝ)<=a*n /\ ⌊a*n⌋₊ < n^2+1:=by
  have h:=Nat.floor_le (mul_nonneg e.1 p.le)
  refine ⟨h,Nat.lt_succ_iff.mpr ?_⟩
  have k:=h.trans (mul_le_mul_of_nonneg_right e.2 p.le)
  rw [← sq] at k
  exact_mod_cast k
 obtain ⟨x₀,x₁⟩:=g _ hx
 obtain ⟨y₀,y₁⟩:=g _ hy
 rw [Nat.mod_eq_of_lt x₁,Nat.mod_eq_of_lt y₁] at h
 have x₂:=Nat.lt_floor_add_one (x*n)
 rw [h] at x₀ x₂
 rw [← one_div,le_div_iff₀ p, <- abs_of_pos p, <- abs_mul,abs_le]
 constructor <;> linarith [Nat.lt_floor_add_one (y*n)]
private lemma zjY {x y:(fixed ℝ)}
  (hx:0<=x/\x<=quoteMesh) (hy:0<=y/\y<=quoteMesh)
  (h:pixel x=pixel y) :
  |x-y| <= quoteMesh⁻¹:=by
 have p:0<quoteMesh:=by (exact (Slack_growth 590000000).left)
 unfold quoteMesh Slack at p hx hy ⊢
 (revert p hx hy h;refine (askSt (adB1 (adB1 (adB1 start (SlackN 590000000)) x) y) _).use ?_;rintro ⟨⟨⟨_,cap0⟩,x⟩,y⟩ hx hy h p)
 exact zjZ p hx hy (congrArg Fin.val h)
private abbrev Roster :=
 (ProdObj (fixed Bool) (((ProdObj qcu (((ProdObj qcu (((ProdObj qcu (((ProdObj qcu qcu)))))))))))))
private def zfF (n:ℕ) (x:ℝ):Fin (n^2+1) :=
 ⟨⌊x*Nat.cast n⌋₊ % (n^2+1),Nat.mod_lt _ (Nat.succ_pos _)⟩
open Classical in
private def zu2 (n N:ℕ) (c:QuoteData) :=
 ((if ∃ j:ℕ,c.s.m n=2^j then true else false),zfF N c.s.a,zfF N c.s.b,
  zfF N c.s.t,zfF N c.x,zfF N c.y)
private def zuZ:Arr Quotes Roster:=by
 refine (imB1 (adB1 (adB1 start z.n) (SlackN 590000000)) _).pick ?_
 exact λρ=>zu2 ρ.1.2 ρ.2
private def qnU (a b d e:ℝ) (q:QuoteData) :=
 (q.s.b<=a/\q.s.a⁻¹<=a/\q.s.t<=a)/\b⁻¹<=q.s.t*q.s.toBand.ell ∧
  d<=q.x/\q.x<=e/\d<=q.y/\q.y<=e
private def qnT:Arr Quotes (fixed Prop):=by
 refine (imB1 (adB1 (adB1 (adB1 (adB1 start z.slotCap) quoteMesh) z.floorWide) z.ledge) _).pick ?_
 exact λρ=>qnU ρ.1.1.1.2 ρ.1.1.2 ρ.1.2 ρ.2
set_option maxHeartbeats 380000 in
private lemma qnW (c:Quote):Truth (z.qnT c)↔z.Client c:=by
 refine (askSt (adB1 (adB1 (adB1 (adB1 (adB1 start z.slotCap) quoteMesh) z.floorWide) z.ledge) c) _).use ?_
 rintro ⟨⟨⟨⟨⟨_,cap⟩,mesh⟩,floor⟩,ledge⟩,y⟩
 rfl
open Classical in
private def zu1 (c:Quote):Roster :=
 ipair (if z.Dyad c.s then std true else std false) <|
 ipair (pixel c.s.a) <| ipair (pixel c.s.b) <| ipair (pixel c.s.t) <|
 ipair (pixel c.x) (pixel c.y)
set_option maxHeartbeats 450000 in
private lemma zu8 (c:Quote):z.zuZ c=z.zu1 c:=by
 classical
 unfold zu1
 split
 · rename_i h
   revert h
   refine (askSt (adB1 (adB1 (adB1 start z.n) (SlackN 590000000)) c) _).use ?_
   rintro ⟨⟨⟨_,n⟩,N⟩,y⟩ h
   change ∃ j:ℕ,y.s.m n=2^j at h
   simp only [zu2,if_pos h]
   rfl
 · rename_i h
   revert h
   refine (askSt (adB1 (adB1 (adB1 start z.n) (SlackN 590000000)) c) _).use ?_
   rintro ⟨⟨⟨_,n⟩,N⟩,y⟩ h
   change ¬ (∃ j:ℕ,y.s.m n=2^j) at h
   simp only [zu2,if_neg h]
   rfl
private lemma zrI :
   (hcard Roster:(fixed ℝ))<=Slack 580000000:=by
 have s:(hcard Roster:(fixed ℝ))=2*(quoteMesh^2+1)^5:=by
   unfold quoteMesh Slack
   (refine (askSt (adB1 start (SlackN 590000000)) _).use ?_;rintro ⟨_,cap0⟩)
   simp only [Nat.card_eq_fintype_card,Fintype.card_prod,Fintype.card_bool,Fintype.card_fin]
   push_cast
   ring
 rw [s]
 let D:=SlackS 590000000
 have m:D.Mod quoteMesh:=(SlackS_cmp _).2
 exact zob (j:=590000000) (by decide)
   ((B35.twoMod D).mul (((m.pow 2).add D.mod_one).pow 5))
private lemma zrG {J Q:Type} (C:Q->Prop) (r:Q->J)
  (h:∃ q,C q) :
  ∃ d:J->Q,(∀ j,C (d j)) /\ ∀ c j,C c -> r c=j -> r (d j)=j:=by
 classical
 have e (j:J):∃ x:Q,C x/\((∃ y,C y/\r y=j) -> r x=j):=by
  grind
 choose d s e using e
 exact ⟨d,s,λx _ hx h=>e _ ⟨x,hx,h⟩⟩
private lemma zrH {J:NSA.Obj.{0}} (q:Arr Quotes (fixed Prop)) (r:Arr Quotes J)
  (h:∃ c,Truth (q c)) :
  ∃ d:Arr J Quotes,(∀ j,Truth (q (d j))) /\ ∀ c j,Truth (q c) -> r c=j -> r (d j)=j:=by
 revert h
 refine (askSt (adB1 (adB1 (adB1 start J) q) r) _).use ?_
 rintro ⟨⟨⟨_,J⟩,q⟩,r⟩ h
 exact zrG q r h
private lemma splitPair {I J:NSA.Obj} (a b a' b') :
  ipair (A:=I) (B:=J) a b=ipair a' b'↔a=a'∧b=b':=by
 (refine (askSt (adB1 (adB1 (adB1 (adB1 (adB1 (adB1 start I) J) a) b) a') b') _).use ?_;rintro ⟨⟨⟨⟨⟨⟨_,I⟩,J⟩,a⟩,b⟩,a'⟩,b'⟩);simp
variable {z} (m:MeshParameters z)
include m
private lemma cube {c} (h:z.Client c) :
  (0<=c.s.a/\c.s.a<=quoteMesh) ∧
  (0<=c.s.b/\c.s.b<=quoteMesh) ∧
  (0<=c.s.t/\c.s.t<=quoteMesh) ∧
  (0<=c.x/\c.x<=quoteMesh) ∧
  (0<=c.y/\c.y<=quoteMesh):=by
 have b:=znW m
 have y:=(zero_lt_one.trans z.gaps_floorWide.1).le
 have bound (w) (u:z.d.Mod w):w<=quoteMesh :=
  zob (j:=600000000) (by decide) (u.mono b)
 have lm:=(zn4 z).trans (zob (i:=590000000) (j:=600000000) (by decide) m.low_bar)
 exact ⟨⟨c.s.a_pos.le,bound _ h.1.mod.1⟩,
  ⟨c.s.b_pos.le,c.s.b_le.trans (bound _ ((B35.twoMod z.d).mul h.1.mod.1))⟩,
  ⟨c.s.t_pos.le,bound _ h.1.mod.2.2⟩,
  ⟨y.trans h.2.2.1,h.2.2.2.1.trans lm⟩,
  ⟨y.trans h.2.2.2.2.1,h.2.2.2.2.2.trans lm⟩⟩
set_option maxHeartbeats 520000 in
lemma qYZ:∃ q,z.Net q:=by
 have e:∃ d:(Arr Roster Quotes),(∀ j,z.Client (d j)) ∧
   ∀ c j,z.Client c->z.zu1 c=j->z.zu1 (d j)=j:=by
  obtain ⟨c,hc⟩:=z.qnV
  obtain ⟨d,g,s⟩:=zrH z.qnT z.zuZ ⟨c,(z.qnW c).mpr hc⟩
  refine ⟨d,λj=>(z.qnW _).mp (g j),λc j h e => ?_⟩
  rw [← z.zu8] at e ⊢
  exact s c j ((z.qnW _).mpr h) e
 have:HFinite Roster:=by (refine (askSt (adB1 start (SlackN 590000000)) _).use ?_;rintro ⟨_,a⟩);infer_instance
 have:Nonempty Roster:=⟨z.zu1 z.qnV.choose⟩
 obtain ⟨d,g,s⟩:=e
 refine ⟨{J:=Roster,ask:=d,small:=zrI},g,λc hc=>⟨z.zu1 c, ?_⟩⟩
 let t:Quote:=d (z.zu1 c)
 have h:z.zu1 t=z.zu1 c:=s c _ hc rfl
 simp only [zu1,splitPair] at h
 obtain ⟨h,h₁,h₂,h₃,h₄,h₅⟩:=h
 obtain ⟨x₁,x₂,x₃,x₄,x₅⟩:=cube m (c:=t) (g _)
 obtain ⟨y₁,y₂,y₃,y₄,y₅⟩:=cube m hc
 refine ⟨zjY x₁ y₁ h₁,zjY x₂ y₂ h₂,zjY x₃ y₃ h₃,zjY x₄ y₄ h₄,
  zjY x₅ y₅ h₅,λe => ?_⟩
 change z.Dyad t.s
 by_contra k
 rw [ite_eq_left e,ite_eq_right k] at h
 exact (show std false≠std true by (refine (askSt start _).use ?_;intro _);change false≠true;decide) h
end Params
end OAI.NumberTheory.RankCircuits.Square
end
section
open OAI.NumberTheory.RankCircuits.NSA
open OAI.NumberTheory.RankCircuits.NSA.Pin21
noncomputable section
open OAI.NumberTheory.RankCircuits.Growth
open OAI.NumberTheory.RankCircuits.Tropic
open OAI.NumberTheory.RankCircuits.Tropic.Steps
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square
open NSA Growth HX
open ScaleSeq
open Transfer.Prog in
lemma zg2 (z:Params) {N:Probe} {x:N->z.k.K} (h:Plot x) :
  Plot (λi=>z.scalar (x i)):=by
 change Plot (λi=>NF.matrixSMul (x i) (1:z.mat))
 unfold NF.matrixSMul
 exact plot_read _ _ _ (plot_push _ _ (plot_push _ _ (plot_push _ _ (plot_push _ _
  (plot_push _ _ (legal_auto empty N) (legal_auto z.k N)) (legal_auto z.L N))
  (legal_auto z.L N)) h) (legal_auto (1:z.mat) N))
open Transfer.Prog in
lemma zgZ (z:Params) {N:Probe} {p:N->HPrime} {e:N->(fixed ℕ)}
  (hp:Plot p) (he:Plot e):Plot (λi=>z.powMat (p i) (e i)):=by
 apply zg2
 unfold NF.primePow
 exact plot_read _ _ _ (plot_push _ _ (plot_push _ _ (plot_push _ _ (legal_auto empty N)
  (legal_auto z.k N)) hp) (Lift.plot_map (λx:ℕ=>(x:ℤ)) he))
namespace Plates
variable (z:Plates true) [Rooted z]
abbrev wind₂ (s p) (e:(fixed ℕ)):=z.ver₂ s p (z.powMat p e)
omit [Rooted z] in
lemma legal_wind₂:Legal z.wind₂:=by
 unfold wind₂
 refine λ _ =>
  plot_fun λ _ r0 s gs =>
  plot_fun λ _ r1 p gp =>
  plot_fun λN r2 e ge => ?_
 have hs:=((gs.reindex r1).reindex r2)
 have hp:=(gp.reindex r2)
 have he:=ge
 exact ((z.legal_ver₂.map hs).app hp).app (zgZ z.toParams hp he)
lemma qBL {p} {A:z.localMat p} (a:z.OkLocal A) (s) :
  z.Flies s p .canon .canon (z.vertical p (z.powMat p (z.sepBill s p))*A):=by
 have f:z.Flies s p .canon .sep A:=z.flies_sep a Mode.sep.shape_min le_rfl (by simp) _
 exact z.flies_to_sub (z.sub_sep s p) (z.flies_mul (z.flies_twist ..) f)
variable {s p} (hs:z.Live s) (hp:z.Has p)
include hs hp
lemma qeA {A} (a:z.OK A) :
  z.air.fly₂ s p (z.vertical p A)=z.ver₂ s p A :=
 z.qkn.fly₂_ver hs hp a
lemma qez (e:(fixed ℕ)) :
  z.air.fly₂ s p (z.vertical p (z.powMat p e))=z.wind₂ s p e :=
 z.qeA hs hp (z.ok_powMat p e)
lemma wind₂_zero:z.wind₂ s p 0=Hom.id _:=by
 unfold wind₂
 rw [show ((0:(fixed ℕ)):(fixed ℤ))=0 by (refine (askSt start _).use ?_;intro _);rfl,z.powMat_zero,z.qvI hs hp]
lemma wind₂_add (a b) :
   z.wind₂ s p (a+b)=(z.wind₂ s p a).comp (z.wind₂ s p b):=by
 rw [← z.qez hs hp,show ((a+b:(fixed ℕ)):(fixed ℤ))=a+b by (refine (askSt (adB1 (adB1 start a) b) _).use ?_;rintro ⟨⟨_,a⟩,b⟩);simp,
   z.powMat_add,z.vertical_mul,z.qkn.fly₂_mul hs hp (z.flies_pow ..) (z.flies_pow ..),
   z.qez hs hp,z.qez hs hp]
lemma wind₂_deep {e}
  (h:z.bar^2<=z.fare p (e:(fixed ℕ))):z.wind₂ s p (e+e)=0:=by
 have kill:=z.powY_range_le hs hp z.valid_canon (z.gaps.2.2.2.1.mono z.rG.le)
  (e:=e) (by
   have k:Mode.canon.flag=1:=by simp [Mode.flag];(refine (askSt start _).use ?_;rintro ⟨⟩);decide
   rw [k,mul_one]
   have hb:=((B35.twoMod z.d).mul hs.mod.1).of_between s.b_pos.le s.b_le
   have h₁:=(B35.far (hb.add z.d.mod_one) z.gaps_d.2 z.gaps.2.2.1).le
   have h₂:=(B35.far ((z.t29 hs).mul (z.log29 hp)) z.gaps_d.2 z.gaps.2.2.1).le
   exact AlmostLE.of_le (by linarith only [h,h₂,mul_le_mul_of_nonneg_left h₁ z.gaps.2.2.1.le]))
 rw [show z.G.res z.bar=z.B by rfl,(z.free_Y_mass hs hp z.valid_canon).kill] at kill
 have w:=z.pour_ver hs hp z.zOQ z.valid_canon z.valid_canon
  (z.ok_powMat p e) (z.flies_pow ..)
 have f:=z.free_Y₂_mass hs hp
 have d:=dim_crop w (z.zOx hs hp z.zOQ _) f f
  (half_pos z.B_pos).le (half_lt_self z.B_pos).le
  (z.zJU hs hp) (z.zJU hs hp) f
 rw [bot_unique ((Hom.image_le_range _ _).trans kill),Obj.Sub.dim_bot,Hom.image_top] at d
 have k:(z.wind₂ s p e).range.roll z.B = ⊥ :=
  Obj.Sub.dim_eq_zero.mp d.symm
 have late:(z.wind₂ s p e).range<=(z.Y₂ s p).rollIm z.B:=by
  rw [f.im,show 2*z.B-z.B=z.B by ring,Obj.rollKer,← Obj.Sub.roll_le]
  exact k.le
 have v:(z.wind₂ s p (e+e)).range <= ⊥ := by
  rw [z.wind₂_add hs hp,Hom.range,Hom.image_comp,Hom.image_top]
  apply le_trans (Hom.image_mono _ late)
  rw [Hom.image_rollIm,k]
 apply Hom.ext;intro x
 rw [Hom.zero_apply]
 exact Obj.Sub.mem_bot.mp (v (Hom.apply_mem_range _ x))
lemma qzd :
   ∃ k:(fixed ℕ),z.G.Mod k/\z.wind₂ s p (k*z.n)=0:=by
 obtain ⟨k,l,r⟩:∃ k:(fixed ℕ),z.bar^3<=(k:(fixed ℝ))/\(k:(fixed ℝ))<=z.bar^3+1:=by
   have t:0<=z.bar^3:=pow_nonneg z.gaps.2.2.1.le _
   (revert t;refine (askSt (adB1 start z.bar) _).use ?_;rintro ⟨_,cap0⟩ t)
   exact ⟨_,Nat.le_ceil _,(Nat.ceil_lt_add_one t).le⟩
 refine ⟨k+k,?_,?_⟩
 · rw [show ((k+k:(fixed ℕ)):(fixed ℝ))=k+k by (refine (askSt (adB1 start k) _).use ?_;rintro ⟨_,k⟩);simp]
   have mk:=(((z.gaps.2.2.2.1.mono z.rG.le).pow 3).add z.G.mod_one).of_between (trop_hnatCast k) r
   exact mk.add mk
 rw [show (k+k)*z.n=k*z.n+k*z.n by (refine (askSt (adB1 (adB1 start k) z.n) _).use ?_;rintro ⟨⟨_,k⟩,cap1⟩);ring]
 apply z.wind₂_deep hs hp
 rw [show z.fare p ((k*z.n:(fixed ℕ)):(fixed ℤ))=(k:(fixed ℝ))*p.log by
   have t:=z.n_pos
   (revert t;refine (askSt (adB1 (adB1 (adB1 start z.n) k) p) _).use ?_;rintro ⟨⟨⟨_,cap0⟩,k⟩,p⟩ t)
   push_cast
   rw [div_eq_iff (by positivity)]
   ring]
 have large:=(B35.far (B35.twoMod z.u) z.on_u.2 z.gaps.2.2.1).le
 linarith only [l,mul_le_mul_of_nonneg_left large (sq_nonneg z.bar),
   mul_le_mul_of_nonneg_left p.log_bounds.1 (trop_hnatCast k)]
end Plates
end OAI.NumberTheory.RankCircuits.Square
end
end
end
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA
open Pin21
open OAI.NumberTheory.RankCircuits.Growth
namespace OAI.NumberTheory.RankCircuits.Square
open NSA Growth HX
open ScaleSeq
section
variable {G:Scale} {I J:NSA.Obj} [Testable I] [G.Small J]
variable (w f:I->G.R)
lemma zJ0
  (pos:∀ i,0<w i) (bound:∀ i,w i+1<G.res (hcard J))
  (step:∀ i,f i<=0 \/ ∃ c:(Arr J I),(∀ t,w (c t)=w i+1) ∧
   (G.res (hcard J) - 1)*f i<=Scale.sum (λt=>f (c t)))
  (x:I)
  (lw:Legal w) (lf:Legal f):f x<=0:=by
 by_contra! hx
 have:Nonempty I:=⟨x⟩
 obtain ⟨i,h⟩:=Legal.exists_max (f:=λi=>w i*f i) (legal_fun λ _ _ hj=>(Scale.legal_mul.map (lw.map hj)).app (lf.map hj))
 have ff:=pos_of_mul_pos_right ((mul_pos (pos x) hx).trans_le (h x)) (pos i).le
 obtain ⟨c,e,s⟩:=(step i).resolve_left (not_le.mpr ff)
 have u:(w i+1)*((G.res (hcard J) - 1)*f i) ≤
   G.res (hcard J)*(w i*f i):=by
  apply le_trans (mul_le_mul_of_nonneg_left s (by linarith [pos i]))
  have hfc:Legal (λj:J=>f (c j)) :=
   legal_fun λ _ _ hj=>lf.map ((legal_ieval_const c).map hj)
  rw [← Scale.sum_mul _ hfc, <- Scale.sum_const]
  apply Scale.sum_mono
   (legal_fun λN _ hj=>(Scale.legal_mul.map (legal_auto (w i+1) N)).app (hfc.map hj))
   (legal_fun λN _ _=>legal_auto (w i*f i) N)
  intro t;rw [← e t];exact h (c t)
 linarith [mul_lt_mul_of_pos_right (bound i) ff]
end
namespace Arbor
abbrev depth:=SlackN 4
abbrev degree:=SlackN 3
abbrev qb3:=Leaf depth degree
abbrev Fork:=HFin degree
lemma degree_pos:0<degree:=by
 have p:(0:(fixed ℝ))<SlackN 3:=by (exact (Slack_growth 3).left)
 unfold degree;(revert p;refine (askSt (adB1 start (SlackN 3)) _).use ?_;rintro ⟨_,cap0⟩ p);exact_mod_cast p
instance:Nonempty Fork:=by
 have p:=degree_pos
 (revert p;refine (askSt (adB1 start (SlackN 3)) _).use ?_;rintro ⟨_,cap0⟩ p);exact ⟨⟨0,p⟩⟩
instance:Testable qb3:=by
 have r:((degree^depth:(fixed ℕ)):(fixed ℝ))<=Cloud 2:=by
   have e:((degree^depth:(fixed ℕ)):(fixed ℝ)) =
      hexp ((depth:(fixed ℝ))*hlog degree):=by
    have p:=degree_pos
    (revert p;refine (askSt (adB1 (adB1 start (SlackN 3)) (SlackN 4)) _).use ?_;rintro ⟨⟨_,cap0⟩,cap2⟩ p)
    rw [Real.exp_nat_mul,Real.exp_log (by positivity)]
    push_cast;rfl
   rw [e]
   have h:(SlackN 4:(fixed ℝ))*hlog degree<=Slack 2:=by
    change (SlackN 4:(fixed ℝ))*hlog (Slack 3)<=_
    have pos:=Slack_positive 3
    have p2:=one_le_two.trans (zoe 3)
    have hl:0<=hlog (Slack 3)/\hlog (Slack 3)<=Slack 3:=by
      (revert p2 pos;refine (askSt (adB1 start (Slack 3)) _).use ?_;rintro ⟨_,x⟩ pos p2)
      exact ⟨Real.log_nonneg p2,(Real.log_le_sub_one_of_pos pos).trans (sub_le_self _ zero_le_one)⟩
    have u:(SlackS 3).Mod (Slack 3):=(SlackS_cmp 3).2
    exact zob (j:=3) (by decide)
      ((u.of_between (Slack_positive 4).le (zn1 (i:=3) (j:=4) (by decide))).mul (u.of_between hl.1 hl.2))
   change hexp ((SlackN 4:(fixed ℝ))*hlog degree)<=hexp (Slack 2)
   (revert h;refine (askSt (adB1 (adB1 (adB1 start (SlackN 4)) (SlackN 3)) (Slack 2)) _).use ?_;rintro ⟨⟨⟨_,cap0⟩,cap1⟩,cap2⟩ h)
   exact Real.exp_le_exp.mpr h
 rw [testable_iff_card]
 unfold qb3 depth degree at *
 have c:=zzu (SlackN 4) (show 0<SlackN 3 from degree_pos)
 have m:Slack 2<=Cloud 2:=by
   unfold Cloud
   (refine (askSt (adB1 start (Slack 2)) _).use ?_;rintro ⟨_,x⟩)
   linarith only [Real.add_one_le_exp x]
 have mn:=(zn1 (i:=2) (j:=4) (by decide)).trans m
 have g:=(Grow.of_nonneg_le (Slack_positive 4).le mn).trans (Grow.selfBound (Cloud 2))
 have below:=(Cloud_below (i:=2) (by decide)).lt_of_mod
   ((Grow.add g (Grow.refl 1)).mulOne (Grow.selfBound (Cloud 2))) horizon_inf.1.le
 exact (Grow.of_nonneg_le (trop_hnatCast _) (c.trans ((mul_le_mul_of_nonneg_left r
   (add_nonneg (Slack_positive 4).le zero_le_one)).trans below.le))).trans (Grow.selfBound horizonH)
private lemma qNS:Legal (λi:qb3=>level i):=by
 refine legal_fun λN j hj => ?_
 have base:=legal_auto (adB1 (adB1 start (SlackN 4)) (SlackN 3)).e N
 have u:=Transfer.Prog.plot_push _ (λt=>Card t.1.2 t.2) (A:=λ _=>qb3) base hj
 unfold level Image.pick
 exact Transfer.Prog.plot_read _ _ _ u
variable (z:Plates true) [Rooted z]
include z
lemma room (p):hcard (z.k.fin p)<=2^depth:=by
 have a:hlog z.k.dg<=(depth:(fixed ℝ))*hlog 2:=by
  unfold depth
  have mg:=z.fits.log_dg.mono (znV (Rooted.mesh (z:=z)))
  have u:=zob (i:=4) (j:=600000000) (by decide) ((B35.twoMod _).mul mg)
  change _<=Slack 4*hlog 2
  linarith only [u,mul_le_mul_of_nonneg_left hlog_two.1 (Slack_positive 4).le]
 (revert a;refine (askSt (adB1 (adB1 (adB1 start z.k) (SlackN 4)) p) _).use ?_;rintro ⟨⟨⟨_,fld⟩,d⟩,p⟩ a)
 rw [Nat.card_eq_fintype_card,NumberField.Embeddings.card]
 have w:=Real.exp_le_exp.mpr a
 push_cast at w
 rw [Real.exp_log (by exact_mod_cast Module.finrank_pos),Real.exp_nat_mul,Real.exp_log (by norm_num)] at w
 exact_mod_cast w
lemma qW8:z.G.Mod degree:=by
 have i:z.G<=EjS 17/\EjS 17<=z.G:=by rw [Rooted.mid (z:=z)];exact ⟨le_rfl,le_rfl⟩
 have c:Slack 3<=Ej 17:=by
  have l:=(Slack_growth 3).2.2.1
  rw [Slack_zero,← Ej_zero] at l
  exact l.trans (Ej_trigger 17).1
 exact (((show (EjS 17).Mod (Ej 17) from (EjS_cmp 17).2).of_between
  (Slack_positive 3).le c).mono i.2)
lemma small:z.G.Small Fork:=by
 exact ⟨inferInstance,by rw [hcard_hFin];exact qW8 z⟩
omit z [Rooted z] in
lemma qRw (i:qb3) :
  0<=level i/\level i<=SlackN 4:=by
 change _/\level i<=depth
 (refine (askSt (adB1 (adB1 (adB1 start (SlackN 4)) (SlackN 3)) i) _).use ?_;rintro ⟨⟨⟨_,cap0⟩,cap1⟩,i⟩)
 exact ⟨by positivity,by exact_mod_cast Nat.le_of_lt_succ i.1.isLt⟩
lemma zero [z.G.Small Fork] (f:qb3->z.G.R)
   (step:∀ i,f i<=0 \/ ∃ c:(Arr Fork qb3),(∀ t,level (c t)=level i+1) ∧
    (z.G.res (hcard Fork) - 1)*f i<=Scale.sum (λt=>f (c t)))
   (i) (lf:Legal f):f i<=0:=by
 have h:z.G.Mod (SlackN 3):=qW8 z
 have dep:z.G.Mod (Slack 4) :=
   h.of_between (Slack_positive 4).le (zn1 (i:=3) (j:=4) (by decide))
 have lm (j:qb3):z.G.Mod (level j):=dep.of_between (qRw j).1 (qRw j).2
 refine zJ0 (J:=Fork) (λi=>z.G.res (level i)+1) f ?_ ?_ ?_ i (by
   change Legal (λi:qb3=>z.G.res' (level i) (lm i)+1)
   refine legal_fun λN j hj => ?_
   have hd:=(Scale.legal_res'.map (qNS.map hj)).app (plot_proof (λi=>lm (j i)))
   exact (Scale.legal_add.map hd).app (legal_auto (1:z.G.R) N)) lf
 · intro i;exact add_pos_of_nonneg_of_pos (B35.nonneg (lm i) (qRw i).1) zero_lt_one
 · intro i
   rw [show hcard Fork=SlackN 3 from hcard_hFin degree]
   have b:Slack 4+1+1+1<=Slack 3 :=
    zob (j:=4) (by decide)
      (((show (SlackS 4).Mod (Slack 4) from (SlackS_cmp 4).2).add
       (SlackS 4).mod_one).add (SlackS 4).mod_one |>.add (SlackS 4).mod_one)
   have k:=(Scale.res_le_iff ((((lm i).add z.G.mod_one).add z.G.mod_one).add z.G.mod_one) h).mpr
    (AlmostLE.of_le ((add_le_add (add_le_add (add_le_add (qRw i).2 le_rfl) le_rfl) le_rfl).trans b))
   rw [Scale.res_add (((lm i).add z.G.mod_one).add z.G.mod_one) z.G.mod_one,
    Scale.res_add ((lm i).add z.G.mod_one) z.G.mod_one,Scale.res_add (lm i) z.G.mod_one,Scale.res_one] at k
   linarith only [k]
 intro x
 rcases step x with e|⟨c,e,w⟩
 · exact .inl e
 exact .inr ⟨c,λt=>by rw [e,Scale.res_add (lm x) z.G.mod_one,Scale.res_one],w⟩
end Arbor
end OAI.NumberTheory.RankCircuits.Square
end
section
open OAI.NumberTheory.RankCircuits.NSA
open OAI.NumberTheory.RankCircuits.NSA.Pin21
section
open OAI.NumberTheory.RankCircuits.Growth
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square
open NSA Growth HX
open ScaleSeq
open OAI.NumberTheory.RankCircuits.HX.Obj
section
variable {G:Scale} {kx:Sig G} {C:HX G kx} {X Y:C.Obj}
lemma qNc {V W U:Y.Sub} (h:V<=W⊔U) :
  V.leak U<=W.leak U:=by
 have:=Sub.leak_mono_left h U
 rwa [Sub.sup_leak,sup_idem,Sub.leak_self,add_zero] at this
private lemma qNG {I:NSA.Obj} (U:X.Sub) (V:Y.Sub)
  {f:I->HX.Hom X Y} (hf:Legal f) :
  Legal (λi=>((f i).image U).leak V):=by
 refine legal_fun λN j hj => ?_
 have hv:=(((HX.Hom.legal_image.map (legal_auto X N)).app (legal_auto Y N)).app
  (hf.map hj)).app (legal_auto U N)
 exact ((HX.Obj.Sub.legal_leak.map (legal_auto Y N)).app hv).app (legal_auto V N)
lemma zOj {U:X.Sub} {V:Y.Sub} {n:(fixed ℕ)} (hn:G.Mod n)
  {g:(HX.Hom Y Y)} (gv:g.image V<=V)
  (p:(fixed ℕ)->((HX.Hom Y Y))) (beginning:p 0=Hom.id _)
  (step:∀ i,p (i+1)=(p i).comp g) (stop:p n=0)
  (f:(fixed ℕ)->((HX.Hom X Y)))
  (digit:∀ i, ∃ t:(HX.Hom X Y),t.image U<=V/\f i=t+g.comp (f (i+1)))
  (lp:Legal p) (lf:Legal f) :
  (f 0).image U<=V:=by
 have preserve (i:(fixed ℕ)) (mi:G.Mod i):(p i).image V<=V:=by
  have down:=Legal.descend (f:=λj=>((p j).image V).leak V) (qNG V V lp) mi
   (λj _=>by
    rw [step,Hom.image_comp]
    exact Sub.leak_mono_left (Hom.image_mono _ gv) _)
  rw [beginning,qJc,Sub.leak_self] at down
  exact Sub.leak_eq_zero.mp (le_antisymm down (Sub.leak_nonneg _ _))
 have climb:(((p 0).comp (f 0)).image U).leak V<=(((p n).comp (f n)).image U).leak V:=by
  apply Legal.ascend (f:=λi=>(((p i).comp (f i)).image U).leak V) (qNG U V
   (legal_fun λN j hj =>
    ((((Hom.legal_comp.map (legal_auto X N)).app (legal_auto Y N)).app
     (legal_auto Y N)).app (lp.map hj)).app (lf.map hj))) hn
  intro i hi
  apply qNc
  rw [Hom.image_le]
  intro _ x hx
  obtain ⟨t,h,e⟩:=digit i
  have pv:=preserve i (by
   have:(0:(fixed ℝ)) <= i/\(i:(fixed ℝ))<=n:=by
    (revert hi;refine (askSt (adB1 (adB1 start i) n) _).use ?_;rintro ⟨⟨_,i⟩,n⟩ hi);exact ⟨by positivity,by exact_mod_cast hi.le⟩
   (exact Grow.boundedBy hn (trop_hnatCast i) this.2))
  have v:=pv ((p i).mem_image_of_mem (h (t.mem_image_of_mem hx)))
  rw [Hom.mem_preimage,e]
  exact Sub.mem_sup.mpr ⟨_,Hom.mem_image_of_mem _ hx,_,v,by rw [step];simp [add_comm]⟩
 have nil:((p n).comp (f n)).image U<=V:=by
  rw [stop,Hom.image_le];intro _ _ _;simp
 rw [Sub.leak_eq_zero.mpr nil,beginning,Hom.id_comp] at climb
 exact Sub.leak_eq_zero.mp (le_antisymm climb (Sub.leak_nonneg _ _))
end
namespace Plates
variable (z:Plates true) [Rooted z]
open Transfer.Prog in
private lemma zg0 {N:Probe} {p:N->HPrime} {x:N->z.branch}
  (hp:Plot p) (hx:Plot x):Plot (λi=>z.atPrime (p i) (x i)):=by
 have hf:Plot (λi=>z.k.fin (p i)):=by
  unfold NF.fin
  exact plot_readType _ _ (plot_push _ _ (plot_push _ _ (legal_auto empty N) (legal_auto z.k N)) hp)
 unfold Params.atPrime iconst
 exact plot_read _ _ _ (plot_push _ _ (plot_push _ _ (plot_push _ _ (legal_auto empty N)
  hf) (legal_auto z.branch N)) hx)
open Transfer.Prog in
private lemma zg4 {N:Probe} {p:N->HPrime} {x:N->z.mat}
  (hp:Plot p) (hx:Plot x):Plot (λi=>z.vertical (p i) (x i)):=by
 apply zg0 z hp
 unfold Params.vert iconst
 exact plot_read _ _ _ (plot_push _ _ (plot_push _ _ (plot_push _ _ (legal_auto empty N)
  (legal_auto z.k.Gal N)) (legal_auto z.mat N)) hx)
open Transfer.Prog in
private lemma zgY {N:Probe} {n:N->(fixed ℕ)} (hn:Plot n) :
  Plot (λi=>z.natMat (n i)):=by
 apply zg2
 unfold NF.nn
 exact plot_read _ _ _ (plot_push _ _ (plot_push _ _ (legal_auto empty N) (legal_auto z.k N)) hn)
open Transfer.Prog in
private lemma zg3 {N:Probe} {s:N->Slot} {p:N->HPrime}
   (hs:Plot s) (hp:Plot p):Plot (λi=>z.sepBill (s i) (p i)):=by
 unfold Params.sepBill
 refine Lift.plot_map₂ (λx y:ℕ=>x*y) ?_ ?_
 · exact Lift.plot_map₂ (λx y:ℕ=>x*y) (legal_auto (2:(fixed ℕ)) N)
    (Lift.plot_map₂ Stamp.m hs (legal_auto z.n N))
 · exact plot_read _ _ _ (plot_push _ _ (plot_push _ _ (legal_auto empty N) (legal_auto z.k N)) hp)
open Transfer.Prog in
private lemma zg1 {N:Probe} {p:N->HPrime} {x y:∀ i,z.localMat (p i)}
  (hp:Plot p) (hx:Plot x) (hy:Plot y) :
  Plot (λi=>x i*y i):=by
 have hf:Plot (λi=>z.k.fin (p i)):=by
  unfold NF.fin
  exact plot_readType _ _ (plot_push _ _ (plot_push _ _ (legal_auto empty N) (legal_auto z.k N)) hp)
 change Plot (λi=>NF.locMul z.k (z.k.fin (p i)) z.k.Gal z.L (x i) (y i) z.finite.out)
 unfold NF.locMul
 exact plot_read _ _ _ (plot_assumeProof _ _ (plot_push _ _ (plot_push _ _
  (plot_push _ _ (plot_push _ _ (plot_push _ _ (plot_push _ _ (legal_auto empty N)
   (legal_auto z.k N)) hf) (legal_auto z.k.Gal N)) (legal_auto z.L N)) hx) hy))
def branch₂ (s p A):=z.air.fly₂ s p (z.atPrime p A)
lemma legal_branch₂:Legal z.branch₂:=by
 unfold branch₂
 refine λ _ =>
  plot_fun λ _ r0 s gs =>
  plot_fun λ _ r1 p gp =>
  plot_fun λN r2 a ga => ?_
 have hs:=((gs.reindex r1).reindex r2)
 have hp:=(gp.reindex r2)
 have ha:=ga
 exact ((z.air.legal_fly₂.map hs).app hp).app (zg0 z hp ha)
end Plates
namespace Sync
variable {z:Plates true} [Rooted z] {U} (u:Sync z U)
variable {s p} (hs:z.Live s) (hp:z.Has p)
include u hs hp
lemma branch₂ {A} (a:z.OkB A) (ha:z.FliesB s p .canon .canon A) :
   (z.branch₂ s p A).image (z.knot₂ U s p)<=z.knot₂ U s p:=by
 obtain ⟨k,hk,stop⟩:=z.qzd hs hp
 obtain ⟨f,e,j⟩:=z.peel_chain p (z.sepBill s p) a
 have flies_next (i):z.FliesB s p .canon .canon (f (i+1)):=by
   obtain ⟨F,hF,m⟩:=(j i).1
   rw [m,Params.qRF,Plates.FliesB,z.atPrime_mul]
   exact z.qBL (hF.okLocal p) s
 rw [← e]
 have keep:(z.wind₂ s p z.n).image (z.knot₂ U s p)<=z.knot₂ U s p :=
   u.ver₂_short hs hp (z.ok_powMat p z.n) (by
    have fe:z.fare p z.n=p.log:=by
     have n:=z.n_pos
     (revert n;refine (askSt (adB1 (adB1 start z.n) p) _).use ?_;rintro ⟨⟨_,cap0⟩,p⟩ n);push_cast;field_simp
    exact (z.log29 hp).of_between (z.ht_nonneg _) ((z.ht_powMat p z.n).trans fe.le))
 refine zOj hk keep (λi=>z.wind₂ s p (i*z.n)) ?_ ?_ stop
   (λi=>z.branch₂ s p (f i)) ?_
   (legal_fun λN j hj=>((z.legal_wind₂.map (legal_auto s N)).app (legal_auto p N)).app
    (Lift.plot_map₂ (λx y:ℕ=>x*y) hj (legal_auto z.n N)))
   (legal_fun λN j hj=>((z.legal_branch₂.map (legal_auto s N)).app (legal_auto p N)).app
    ((legal_ieval_const f).map hj))
 · rw [show 0*z.n=0 by (refine (askSt (adB1 start z.n) _).use ?_;rintro ⟨_,cap0⟩);simp,z.wind₂_zero hs hp]
 · intro i
   rw [show (i+1)*z.n=i*z.n+z.n by (refine (askSt (adB1 (adB1 start i) z.n) _).use ?_;rintro ⟨⟨_,i⟩,cap1⟩);exact Nat.succ_mul i cap1,z.wind₂_add hs hp]
 intro i
 obtain ⟨C,o,r,q⟩:=(j i).2
 have fly:z.FliesB s p .canon .canon (f i):=by
   have cases':i=0 \/ ∃ l,i=l+1:=by
    (refine (askSt (adB1 start i) _).use ?_;rintro ⟨_,i⟩)
    cases i <;> simp
   rcases cases' with eq|⟨l,eq⟩
   · rwa [eq,e]
   · rw [eq];exact flies_next l
 have t:=z.fliesB_mul
   (show z.FliesB s p .canon .canon (z.vert (z.powMat p z.n)) from z.flies_pow ..)
   (flies_next i)
 have c:=z.fliesB_add fly (z.fliesB_neg t)
 rw [q,show C+z.qRF p z.n (f (i+1)) + -(z.vert (z.powMat p z.n)*f (i+1))=C by
   let Y:=z.qRF p z.n (f (i+1))
   change C+Y + -Y=C
   (refine (askSt (adB1 (adB1 (adB1 (adB1 start z.k) z.L) C) Y) _).use ?_;rintro ⟨⟨⟨⟨_,k⟩,L⟩,C⟩,Y⟩)
   simp] at c
 refine ⟨z.branch₂ s p C,u.fly₂_branch hs hp (z.qnu hp (z.sep29 hs hp) o r) c, ?_⟩
 unfold Plates.branch₂
 rw [q,Params.qRF,z.atPrime_add,z.qkn.fly₂_add hs hp c t,z.atPrime_mul,
   z.qkn.fly₂_mul hs hp (z.flies_pow ..) (flies_next i), <- z.qez hs hp]
lemma ver₂ {A} (a:z.OK A) :
  (z.ver₂ s p A).image (z.knot₂ U s p)<=z.knot₂ U s p:=by
 rw [← z.qeA hs hp a]
 exact u.branch₂ hs hp ((z.okB_vert _).mpr a) (z.fliesV (a.integralAt p) s .canon)
end Sync
end Square
namespace Square
open NSA Growth HX
open ScaleSeq
namespace Plates
variable (z:Plates true) [Rooted z]
lemma qBP (s p m) (f:IPred (z.k.fin p)):z.Flies s p m m (z.mask f):=by
 apply z.flies_coherent _ _ le_rfl le_rfl s
 · (refine (askSt (adB1 (adB1 (adB1 (adB1 start z.toParams.k) p) z.toParams.L) f) _).use ?_;rintro ⟨⟨⟨⟨_,cap0⟩,p⟩,cap2⟩,f⟩)
   intro v σ i j
   by_cases h:f v <;> simp [h,Matrix.one_apply]
   split <;> simp
 · (refine (askSt (adB1 (adB1 (adB1 (adB1 start z.toParams.k) p) z.toParams.L) f) _).use ?_;rintro ⟨⟨⟨⟨_,cap0⟩,p⟩,cap2⟩,f⟩)
   intro v g σ _
   by_cases h:f v <;> simp [h]
def count₂ (s p) (i:(fixed ℕ)):=z.air.fly₂ s p (z.vertical p (z.natMat i))
lemma legal_count₂:Legal z.count₂:=by
 unfold count₂
 refine λ _ =>
  plot_fun λ _ r0 s gs =>
  plot_fun λ _ r1 p gp =>
  plot_fun λN r2 i gi => ?_
 have hs:=((gs.reindex r1).reindex r2)
 have hp:=(gp.reindex r2)
 have hi:=gi
 exact ((z.air.legal_fly₂.map hs).app hp).app (zg4 z hp (zgY z hi))
lemma qBR (s p) (i:(fixed ℕ)) :
  z.Flies s p .canon .canon (z.vertical p (z.natMat i)) :=
 z.fliesV ((z.ok_natMat i).integralAt p) ..
open NSA.Transfer NSA.ShelfModel NSA.Tiny
private lemma qYy (z:Params) (i j:fixed ℕ) :
  z.natMat (i+j)=z.natMat i+z.natMat j:=by
 classical
 suffices H:∀ {m:NSA.ShelfModel.Stage} {K:Sample->StationField} {L:Sample->Type}
   {A B:Sample->ℕ},NSA.Rep m z.k K->NSA.Rep m z.L L →
   NSA.Rep m i A->NSA.Rep m j B->z.natMat (i+j)=z.natMat i+z.natMat j by
  let C:=adB1 (adB1 (adB1 (adB1 start z.k) z.L) i) j
  obtain ⟨_,_,w⟩:=C.ok
  exact H w.1.1.1.2 w.1.1.2 w.1.2 w.2
 intro m K L A B hk hL ha hb
 have rep {x:fixed ℕ} {X:Sample->ℕ} (hx:NSA.Rep m x X) :
   NSA.Rep m (z.natMat x) (λi=>(X i:(K i).K)•(1:Matrix (L i) (L i) (K i).K)) :=
  NF.rep_matrixSMul hk hL hL (NF.rep_nn hk hx) (NF.rep_matrixOne hk hL)
 have h:=NF.rep_matrixAdd hk hL hL (rep ha) (rep hb)
 exact ((rep (pa ha hb)).eq_iff h).mpr (Filter.Eventually.of_forall λ _=>by rw [Nat.cast_add,add_smul])
variable {s p} (hs:z.Live s) (hp:z.Has p)
include hs hp
lemma count₂_one:z.count₂ s p 1=Hom.id _:=by
 rw [count₂,show z.natMat 1=1 by (refine (askSt (adB1 (adB1 start z.toParams.L) z.toParams.k) _).use ?_;rintro ⟨⟨_,cap0⟩,cap1⟩);simp,
   z.vertical_one,z.qkn.fly₂_one hs hp]
lemma count₂_add (i j) :
  z.count₂ s p (i+j)=z.count₂ s p i+z.count₂ s p j:=by
 unfold count₂
 rw [qYy z.toParams i j,z.vertical_add]
 exact z.qkn.fly₂_add hs hp (z.qBR s p i) (z.qBR s p j)
open OAI.NumberTheory.RankCircuits.HX.Obj
lemma count₂_stable {i:(fixed ℕ)} (mi:z.G.Mod i) (U) :
  (z.count₂ s p i).image U<=U:=by
 have zero:z.count₂ s p 0=0:=add_left_cancel (show z.count₂ s p 1+z.count₂ s p 0=z.count₂ s p 1+0 by
   rw [← z.count₂_add hs hp,show (1:(fixed ℕ))+0=1 by (refine (askSt start _).use ?_;intro _);simp,add_zero])
 have j:=Legal.descend (f:=λk=>((z.count₂ s p k).image U).leak U)
  (qNG U U ((z.legal_count₂.app (legal_auto s)).app (legal_auto p))) mi (λk _=>by
   rw [z.count₂_add hs hp,z.count₂_one hs hp]
   apply qNc
   rw [Hom.image_le]
   intro _ x hx
   rw [Hom.mem_preimage,Hom.add_apply,Hom.id_apply]
   exact Sub.mem_sup.mpr ⟨_,Hom.mem_image_of_mem _ hx,_,hx,rfl⟩)
 rw [Sub.leak_eq_zero.mpr (show (z.count₂ s p 0).image U<=U by
  rw [zero,Hom.image_le];intro _ x hx;simp)] at j
 exact Sub.leak_eq_zero.mp (le_antisymm j (Sub.leak_nonneg _ _))
lemma count₂_inj {i:(fixed ℕ)} (pos:0 < i) (mi:z.G.Mod i) :
  (z.count₂ s p i).Injective:=by
 have le:hlog i <= i:=by
  (revert pos;refine (askSt (adB1 start i) _).use ?_;rintro ⟨_,i⟩ pos)
  exact Real.log_le_self (by positivity)
 have small:(AlmostLE z.sharp.v (z.floorWide+z.logSize i) z.floorWide):=by
  have k:Grow z.sharp.v 1 ((z.T:Hy ℝ)^4):=by simpa using z.bounds.1.grow.pow 4
  have b:Much z.sharp.v (i:Hy ℝ) (z.n:Hy ℝ) :=
   Grow.trans_much (mi.mono z.sharp_ge) (k.trans_much z.on_n.2)
  have t:z.sharp.Tiny ((i:Hy ℝ)/z.n):=by
   intro f
   apply b
   simpa only [one_mul,div_mul_cancel₀ _ z.on_n.1.ne'] using Grow.mul f (Grow.refl (z.n:Hy ℝ))
  apply B35.bound t
  rw [add_sub_cancel_left]
  exact div_le_div_of_nonneg_right le z.on_n.1.le
 have a:z.Pass z.floorWide z.floorWide (z.natMat i) :=
  ⟨z.zNP.width,z.zNP.width,z.ok_natMat i,by (apply AlmostLE.balance small;linarith only [Params.ht_natMat z.toParams i,Params.ht_nonneg z.toParams (z.natMat i)])⟩
 have onto:=(z.ey₂_wide hs hp z.zNP).1.comp
  ((z.vy₂_inj hp a (z.vx_nat_inj a.left a.right pos small)).bijective le_rfl).2
 rw [z.ey₂_vy₂ hs hp a, <- z.qeA hs hp (z.ok_natMat i)] at onto
 have h:(z.count₂ s p i).Surjective:=by
  intro _ y;obtain ⟨x,rfl⟩:=onto y;exact ⟨_,Hom.comp_apply .. |>.symm⟩
 exact (h.bijective le_rfl).1
lemma count₂_sub_inj {i j:(fixed ℕ)} (mi:z.G.Mod i) (mj:z.G.Mod j) (ne:i≠j) :
  (z.count₂ s p i - z.count₂ s p j).Injective:=by
 obtain ⟨k,pos,e,h⟩:∃ k:(fixed ℕ),0<k/\0<=(k:(fixed ℝ)) ∧
   (k:(fixed ℝ)) <= i+j/\(i=k+j\/j=k+i):=by
  (revert ne;refine (askSt (adB1 (adB1 start i) j) _).use ?_;rintro ⟨⟨_,i⟩,j⟩ ne)
  dsimp only at ne ⊢
  rcases lt_or_gt_of_ne ne with w|w
  · exact ⟨j-i,by norm_cast;omega⟩
  · exact ⟨i-j,by norm_cast;omega⟩
 have r:=z.count₂_inj hs hp pos ((mi.add mj).of_between e h.1)
 rcases h.2 with h|h <;> rw [h,z.count₂_add hs hp]
 · rwa [add_sub_cancel_right]
 rw [← neg_sub,add_sub_cancel_right]
 intro _ x y eq
 apply r
 simpa using eq
end Plates
end OAI.NumberTheory.RankCircuits.Square
end
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square
open NSA Growth HX
open ScaleSeq
namespace Params
variable (z:Params) {p}
open Classical
open NSA.Transfer NSA.ShelfModel NSA.Tiny
private abbrev localAt (k:StationField) (L:Type) (p:Nat.Primes) :=
 FinEmb k.K p->(k.K ≃ₐ[ℚ] k.K)->Matrix L L k.K
private lemma qS6 (a b c:z.localMat p) :
  a*b*c=a*(b*c)/\a*(b+c)=a*b+a*c:=by
 suffices H:∀ {j:NSA.ShelfModel.Stage} {K:Sample->StationField} {L:Sample->Type}
    {P:Sample->Nat.Primes} {A B C:∀ i,localAt (K i) (L i) (P i)},
    NSA.Rep j z.k K->NSA.Rep j z.L L->NSA.Rep j p P->NSA.Rep j a A →
    NSA.Rep j b B->NSA.Rep j c C->(∀ i,Finite (L i)) →
    a*b*c=a*(b*c)/\a*(b+c)=a*b+a*c by
  let e:=hold (adB1 (adB1 (adB1 (adB1 (adB1 (adB1 start z.k) z.L) p) a) b) c) z.finite.out
  obtain ⟨j,s,w⟩:=e.ok
  exact H w.1.1.1.1.1.2 w.1.1.1.1.2 w.1.1.1.2 w.1.1.2 w.1.2 w.2 (λi=>(s i).2)
 intro j K L P A B C hk hL hp ha hb hc hF
 letI fi (i:Sample):Finite (L i):=hF i
 letI ft (i:Sample):Fintype (L i):=Fintype.ofFinite (L i)
 have he:=NF.rep_fin hk hp
 have hg:=NF.rep_Gal hk
 have prod {x y:z.localMat p} {X Y:∀ i,localAt (K i) (L i) (P i)}
    (hx:NSA.Rep j x X) (hy:NSA.Rep j y Y) :
    NSA.Rep j (x*y) (λi=>X i*Y i):=by
  refine zr (Γ:={ ρ:((ρ:((ρ:((_:((_:((_:((_:PUnit.{1})×(StationField)))×(Type 0)))×(Type 0)))×(Type 0)))×(ρ.1.1.2->ρ.1.2->Matrix ρ.2 ρ.2 ρ.1.1.1.2.K)))×(ρ.1.1.1.2->ρ.1.1.2->Matrix ρ.1.2 ρ.1.2 ρ.1.1.1.1.2.K)) // Finite ρ.1.1.2 }) (s:=λi=>⟨⟨⟨⟨⟨⟨⟨(),K i⟩,FinEmb (K i).K (P i)⟩,
    (K i).K ≃ₐ[ℚ] (K i).K⟩,L i⟩,X i⟩,Y i⟩,hF i⟩) ?_
  exact zv (zm (zm (zm (zm (zm (zm zk hk) he) hg) hL) hx) hy)
 have plus {x y:z.localMat p} {X Y:∀ i,localAt (K i) (L i) (P i)}
    (hx:NSA.Rep j x X) (hy:NSA.Rep j y Y) :
    NSA.Rep j (x+y) (λi=>X i+Y i) :=
  zr (zm (zm (zm (zm (zm (zm zk hk) he) hg) hL) hx) hy)
 exact ⟨((prod (prod ha hb) hc).eq_iff (prod ha (prod hb hc))).mpr
    (Filter.Eventually.of_forall λ _=>mul_assoc ..),
  ((prod ha (plus hb hc)).eq_iff (plus (prod ha hb) (prod ha hc))).mpr
    (Filter.Eventually.of_forall λ _=>mul_add ..)⟩
lemma qYa (a b c:z.localMat p):a*b*c=a*(b*c) :=
 (z.qS6 a b c).1
lemma qX9 (a b c:z.localMat p):a*(b+c)=a*b+a*c :=
 (z.qS6 a b c).2
end Params
open OAI.NumberTheory.RankCircuits.HX.Obj Arbor
namespace Plates
variable (z:Plates true) [Rooted z]
def cleared (s p) (a:z.localMat p) :=
 z.air.fly₂ s p (z.vertical p (z.powMat p (z.sepBill s p))*a)
lemma qOs:Legal z.cleared:=by
 unfold cleared
 refine λ _ =>
  plot_fun λ _ r0 s gs =>
  plot_fun λ _ r1 p gp =>
  plot_fun λN r2 a ga => ?_
 have hs:=((gs.reindex r1).reindex r2)
 have hp:=(gp.reindex r2)
 have ha:=ga
 exact ((z.air.legal_fly₂.map hs).app hp).app (zg1 z hp
  (zg4 z hp (zgZ z.toParams hp (zg3 z hs hp))) ha)
variable {s p} (hs:z.Live s) (hp:z.Has p)
include hs hp
lemma qnN {a b c} (ha:z.OkLocal a) (hb:z.OkLocal b)
  (hc:z.Flies s p .canon .canon c) :
  z.cleared s p (a+c*b) =
   z.cleared s p a+(z.air.fly₂ s p c).comp (z.cleared s p b):=by
 unfold cleared
 rw [z.qX9, <- z.qYa,z.powComm _ c,z.qYa,
  z.qkn.fly₂_add hs hp (z.qBL ha s) (z.flies_mul hc (z.qBL hb s)),
  z.qkn.fly₂_mul hs hp hc (z.qBL hb s)]
end Plates
namespace Sync
variable {z:Plates true} [Rooted z] {U} (u:Sync z U)
variable {s p} (hs:z.Live s) (hp:z.Has p)
include u hs hp
lemma qnM {a} (h:z.OkB a) :
  (z.cleared s p (z.atPrime p a)).image (z.knot₂ U s p)<=z.knot₂ U s p:=by
 rw [Plates.cleared,Params.vertical,← z.atPrime_mul]
 apply u.branch₂ hs hp
 · exact Params.OkB.mul ((z.okB_vert _).mpr (z.ok_powMat ..)) h
 rw [Plates.FliesB,z.atPrime_mul]
 exact z.qBL (h.okLocal p) s
set_option maxHeartbeats 383000 in
lemma qnO {g} (h:z.OKs g) :
  (z.cleared s p g).image (z.knot₂ U s p)<=z.knot₂ U s p:=by
 have:=small z
 have md (t:Fork):z.G.Mod (hval t):=by
  have:0<=(hval t:(fixed ℝ))/\(hval t:(fixed ℝ))<degree:=by
   (refine (askSt (adB1 (adB1 start (SlackN 3)) t) _).use ?_;rintro ⟨⟨_,cap0⟩,t⟩);exact_mod_cast And.intro (Nat.zero_le _) t.isLt
  exact (qW8 z).of_between this.1 this.2.le
 obtain ⟨f,⟨i,rfl⟩,step⟩:=z.grow depth degree (room z p) h
 let X:=z.knot₂ U s p
 rw [← Sub.leak_eq_zero]
 refine le_antisymm (Arbor.zero z (λj=>((z.cleared s p (f j)).image X).leak X) ?_ i
  (qNG X X (legal_fun λN j hj =>
   ((z.qOs.map (legal_auto s N)).app (legal_auto p N)).app ((legal_ieval_const f).map hj))))
  (Sub.leak_nonneg _ _)
 intro j
 rcases step j with ⟨a,ha,e⟩|⟨a,b,m,ha,hb,e,c,H⟩
 · rw [e];exact .inl (Sub.leak_eq_zero.mpr (u.qnM hs hp ha)).le
 refine .inr ⟨c,λt=>(H t).1,?_⟩
 have line := @Plates.qnN z _ s p hs hp a b
 rw [e,line ha.okLocal hb.okLocal (z.qBP ..)]
 simpa only [sub_zero] using Pencil.eval X X (z.cleared s p a) (z.cleared s p b)
  (λt:Fork=>z.count₂ s p (hval t))
  (λt=>z.count₂_stable hs hp (md t))
  (λi j ne=>z.count₂_sub_inj hs hp (md i) (md j)
   (by (revert ne;refine (askSt (adB1 (adB1 (adB1 start (SlackN 3)) i) j) _).use ?_;rintro ⟨⟨⟨_,cap0⟩,i⟩,j⟩ ne);exact λe=>ne (Fin.ext e)))
  (λt=>z.cleared s p (f (c t))) (λt=>by
   rw [(H t).2];exact line ha.okLocal hb.okLocal (z.qBR ..))
  (z.air.fly₂ s p (z.mask m)) 0
  (λ _ _=>(Sub.leak_eq_zero.mpr (z.qkn.fly₂_mask hs hp _ m)).le)
  (legal_fun λN t ht=>((z.qOs.map (legal_auto s N)).app (legal_auto p N)).app
   ((legal_ieval_const f).map ((legal_ieval_const c).map ht)))
end Sync
end Square
namespace Square
open NSA Growth HX
open ScaleSeq
lemma qft {K:Type} [Field K] [NumberField K] {p:Nat.Primes}
   (v:FinEmb K p) (x:K) (hx : ‖v x‖ <= 1) (e:ℕ) :
   ∃ y z:K,IsIntegral ℤ y /\ ‖v z‖ <= 1/\x=y+(p.val:K)^e*z:=by
 have nz:(p.val:Cp p)^e≠0:=pow_ne_zero _ (by exact_mod_cast p.prop.ne_zero)
 obtain ⟨y,a,-⟩:=weak_single v x hx (λ _ => ‖(p.val:Cp p)^e‖)
   (λ _=>norm_pos_iff.mpr nz)
 refine ⟨y,(x-y)/(p.val:K)^e,y.2, ?_, ?_⟩
 · rw [map_div₀,map_sub,map_pow,map_natCast,norm_div,
    div_le_one (norm_pos_iff.mpr nz),norm_sub_rev]
   exact (a v rfl).le
 · rw [mul_div_cancel₀ _ (pow_ne_zero _ (by exact_mod_cast p.prop.ne_zero))]
   ring
namespace Params
variable (z:Params)
open NSA.Transfer NSA.ShelfModel NSA.Tiny Classical
private lemma zir {p} (e:(fixed ℕ)) (c:z.localMat p) :
  z.vertical p (z.powMat p e)*c=z.k.primePow p e•c:=by
 suffices H:∀ {j:NSA.ShelfModel.Stage} {K:Sample->StationField} {L:Sample->Type}
    {P:Sample->Nat.Primes} {E:Sample->ℕ} {C:∀ i,localAt (K i) (L i) (P i)},
    NSA.Rep j z.k K->NSA.Rep j z.L L->NSA.Rep j p P->NSA.Rep j e E →
    NSA.Rep j c C->(∀ i,Finite (L i)) →
    z.vertical p (z.powMat p e)*c=z.k.primePow p e•c by
  let w:=hold (adB1 (adB1 (adB1 (adB1 (adB1 start z.k) z.L) p) e) c) z.finite.out
  obtain ⟨j,s,g⟩:=w.ok
  exact H g.1.1.1.1.2 g.1.1.1.2 g.1.1.2 g.1.2 g.2 (λi=>(s i).2)
 intro j K L P E C hk hL hp he hc hF
 letI fi (i:Sample):Finite (L i):=hF i
 letI ft (i:Sample):Fintype (L i):=Fintype.ofFinite (L i)
 have hf:=NF.rep_fin hk hp
 have hg:=NF.rep_Gal hk
 let m:=λi=>((P i).val:(K i).K)^(E i:ℤ)
 have hq:NSA.Rep j (z.k.primePow p e) m :=
  zr (zm (zm (zm zk hk) hp) (phnat (α:=ℤ) he))
 let D:∀ i,localAt (K i) (L i) (P i):=λi _ _=>m i•1
 have h0:=NF.rep_matrixSMul hk hL hL hq (NF.rep_matrixOne hk hL)
 have hw:=rep_iconst hg (NF.rep_mat hk hL hL) h0
 have hd:NSA.Rep j (z.vertical p (z.powMat p e)) D :=
  rep_iconst hf (rep_arr hg (NF.rep_mat hk hL hL)) hw
 have h1:NSA.Rep j (z.vertical p (z.powMat p e)*c) (λi=>D i*C i):=by
  refine zr (Γ:={ ρ:((ρ:((ρ:((_:((_:((_:((_:PUnit.{1})×(StationField)))×(Type 0)))×(Type 0)))×(Type 0)))×(ρ.1.1.2->ρ.1.2->Matrix ρ.2 ρ.2 ρ.1.1.1.2.K)))×(ρ.1.1.1.2->ρ.1.1.2->Matrix ρ.1.2 ρ.1.2 ρ.1.1.1.1.2.K)) // Finite ρ.1.1.2 }) (s:=λi=>⟨⟨⟨⟨⟨⟨⟨(),K i⟩,FinEmb (K i).K (P i)⟩,
    (K i).K ≃ₐ[ℚ] (K i).K⟩,L i⟩,D i⟩,C i⟩,hF i⟩) ?_
  exact zv (zm (zm (zm (zm (zm (zm zk hk) hf) hg) hL) hd) hc)
 have h2:NSA.Rep j (z.k.primePow p e•c) (λi=>m i•C i) :=
  zr (zm (zm (zm (zm (zm (zm zk hk) hf) hg) hL) hq) hc)
 apply (h1.eq_iff h2).mpr
 refine Filter.Eventually.of_forall λi => ?_
 funext v σ
 simp [D,Matrix.smul_mul]
private def qS7 (k:StationField) (L:Type) (p:Nat.Primes) (A:localAt k L p) :=
 ∀ (v:FinEmb k.K p) (σ:k.K ≃ₐ[ℚ] k.K) i j, ‖v (σ (A v σ i j))‖ <= 1
private def qS8 (k:StationField) (L:Type) (p:Nat.Primes) (A:localAt k L p) (e:ℕ) :=
 ∃ B C:localAt k L p,(∀ v σ i j,IsIntegral ℤ (B v σ i j))/\qS7 k L p C ∧
  A=B+(p.val:k.K)^(e:ℤ)•C
private lemma qfs (fld:StationField) (L:Type) (p:Nat.Primes)
  (a:localAt fld L p) (e:ℕ) (h:qS7 fld L p a):qS8 fld L p a e:=by
 choose y c g using λ(v:FinEmb fld.K p) (σ:fld.K ≃ₐ[ℚ] fld.K) i j =>
  qft (v.comp σ.toRingEquiv.toRingHom) (a v σ i j) (h v σ i j) e
 refine ⟨λv σ=>Matrix.of (y v σ),λv σ=>Matrix.of (c v σ),
  λv σ i j=>(g v σ i j).1,
  λv σ i j=>(g v σ i j).2.1, ?_⟩
 funext v σ
 ext i j
 simpa using (g v σ i j).2.2
set_option maxHeartbeats 335000 in
lemma approximate {p} {a:z.localMat p} (h:z.OkLocal a) (e:(fixed ℕ)) :
   ∃ b c,z.OKs b/\z.OkLocal c/\a=b+z.vertical p (z.powMat p e)*c:=by
 simp_rw [z.zir]
 suffices H:∀ {j:NSA.ShelfModel.Stage} {K:Sample->StationField} {L:Sample->Type}
    {P:Sample->Nat.Primes} {E:Sample->ℕ} {A:∀ i,localAt (K i) (L i) (P i)},
    NSA.Rep j z.k K->NSA.Rep j z.L L->NSA.Rep j p P->NSA.Rep j e E->NSA.Rep j a A →
    ∃ b c,z.OKs b/\z.OkLocal c/\a=b+z.k.primePow p e•c by
   let w:=adB1 (adB1 (adB1 (adB1 (adB1 start z.k) z.L) p) e) a
   obtain ⟨j,s,g⟩:=w.ok
   exact H g.1.1.1.1.2 g.1.1.1.2 g.1.1.2 g.1.2 g.2
 intro j K L P E A hk hL hp he ha
 have hf:=NF.rep_fin hk hp
 have hg:=NF.rep_Gal hk
 have hm:=NF.rep_mat hk hL hL
 have hb:=rep_arr hg hm
 have hX:=rep_arr hf hb
 let m:=λi=>((P i).val:(K i).K)^(E i:ℤ)
 have hq:NSA.Rep j (z.k.primePow p e) m :=
   zr (zm (zm (zm zk hk) hp) (phnat (α:=ℤ) he))
 have hv:Tr j (z.OkLocal a) (λi=>qS7 (K i) (L i) (P i) (A i)) :=
   zq (zm (zm (zm (zm zk hk) hp) hL) ha)
 suffices tt:Tr j (∃ b c,z.OKs b/\z.OkLocal c/\a=b+z.k.primePow p e•c)
    (λi=>qS8 (K i) (L i) (P i) (A i) (E i)) by
   exact tt.mpr ((hv.mp h).mono λi hi=>qfs _ _ _ _ _ hi)
 unfold qS8
 refine zw hX ?_
 intro b r B hB
 refine zw (hX.reidx r) ?_
 intro c t C hC
 have hk:=(hk.reidx r).reidx t
 have hL:=(hL.reidx r).reidx t
 have hp:=(hp.reidx r).reidx t
 have hf:=(hf.reidx r).reidx t
 have hg:=(hg.reidx r).reidx t
 have hq:=(hq.reidx r).reidx t
 have hb:=(hb.reidx r).reidx t
 have hm:=(hm.reidx r).reidx t
 have hB:=hB.reidx t
 refine za (zl hf ?_) (za (zq (zm (zm (zm (zm zk hk) hp) hL) hC)) ?_)
 · intro v u V hv
   have h:=rep_ieval (hf.reidx u) (hb.reidx u) (hB.reidx u) hv
   exact zl (hg.reidx u) (λ _ r1 _ hσ=>NF.rep_OK ((hk.reidx u).reidx r1)
    ((hL.reidx u).reidx r1) ((hL.reidx u).reidx r1)
    (rep_ieval ((hg.reidx u).reidx r1) ((hm.reidx u).reidx r1) (h.reidx r1) hσ))
 have hs:NSA.Rep t.stage (z.k.primePow p e•c) (λi=>m (r (t i))•C i) :=
   zr (zm (zm (zm (zm (zm (zm zk hk) hf) hg) hL) hq) hC)
 exact ze ((ha.reidx r).reidx t) (zr (zm (zm (zm (zm (zm (zm zk hk) hf) hg) hL) hB) hs))
end Params
namespace Sync
variable {z:Plates true} [Rooted z] {U} (u:Sync z U)
variable {s p} (hs:z.Live s) (hp:z.Has p)
include u hs hp
lemma cleared {g} (h:z.OkLocal g) :
  (z.cleared s p g).image (z.knot₂ U s p)<=z.knot₂ U s p:=by
 obtain ⟨k,-,stop⟩:=z.qzd hs hp
 obtain ⟨a,b,x,y,rfl⟩:=z.approximate h (k*z.n)
 rw [z.qnN hs hp x.okLocal y (z.flies_pow ..),
  z.qez hs hp,stop]
 rw [show (0:(HX.Hom (z.Y₂ s p) _)).comp (z.cleared s p b)=0 by apply Hom.ext;intro t;simp,add_zero]
 exact u.qnO hs hp x
end Sync
private lemma qRD (x y:fixed ℕ):((x+y:fixed ℕ):fixed ℤ)=x+y:=by
 refine (askSt (adB1 (adB1 start x) y) _).use ?_
 rintro ⟨⟨_,a⟩,b⟩
 simp
namespace Params
variable (z:Params)
def qRC (s p m n):=z.sepBill s p+z.gapBill s p n m
lemma zvd {s p m n} (hs:z.Live s) (hp:z.Has p)
  (hm:z.Valid m) (hn:z.Valid n):z.Seat (z.qRC s p m n):=by
 rw [Seat,qRC,qRD,z.load_add]
 exact (z.sep29 hs hp).add (z.mod_gapBill hs hp hn hm)
end Params
namespace Plates
variable (z:Plates true) [Rooted z]
structure Sky (s p a):Prop where
 flies:z.Flies s p .canon .canon a
 keeps {U} (u:Sync z U) :
  (z.air.fly₂ s p a).image (z.knot₂ U s p)<=z.knot₂ U s p
variable {s p} (hs:z.Live s) (hp:z.Has p)
include hs hp
lemma zzC {a} (h:z.OkLocal a) :
  z.Sky s p (z.vertical p (z.powMat p (z.sepBill s p))*a) :=
 ⟨z.qBL h s,λu=>u.cleared hs hp h⟩
lemma zzD (e:(fixed ℕ)):z.Sky s p (z.vertical p (z.powMat p e)) :=
 ⟨z.flies_pow .., λu=>by
  rw [z.qez hs hp]
  exact u.ver₂ hs hp (z.ok_powMat ..)⟩
lemma zzE {a} (h:z.Sky s p a) {t} (ht:t <= s):z.Sky t p a:=by
 refine ⟨z.flies_res hs ht h.flies,λu => ?_⟩
 rw [← u.res₂ hs hp ht,← Hom.image_comp,
  <- z.qkn.fly₂_res hs hp ht h.flies,Hom.image_comp]
 exact Hom.image_mono _ (h.keeps u)
lemma climb {m n a} (h:z.Flies s p m n a) :
  let e:=z.qRC s p m n;z.Sky s p (z.vertical p (z.powMat p e)*a):=by
 let g:=z.gapBill s p n m
 unfold Params.qRC
 dsimp only
 rw [qRD,
  z.powMat_add,z.vertical_mul,z.qYa]
 apply z.zzC hs hp
 have ok:=z.flies_ok (z.flies_to_sub (z.sub_gapBill ..)
  (z.flies_mul (z.flies_twist s p n g) h))
 rwa [sub_self,z.powMat_zero,z.vertical_one,z.one_mulL] at ok
end Plates
open OAI.NumberTheory.RankCircuits.HX.Obj
namespace Sync
variable {z:Plates true} [Rooted z] {U} (u:Sync z U)
variable {s p} (hs:z.Live s) (hp:z.Has p)
include u hs hp
lemma qCe {m n a} (hm:z.Valid m) (hn:z.Valid n) (h:z.Flies s p m n a)
  (k:z.Sky s p a) :
  (z.fly s p m n a).image (z.knot U s p m)<=z.knot U s p n :=
 (z.qkn.pour_fly hs hp z.zOQ hm hn k.flies h).drip_le (k.keeps u)
lemma zKM {m} {e:(fixed ℕ)} (hm:z.Valid m) (hn:z.Valid (m.twist e)) :
  (z.verY s p m (m.twist e) (z.powMat p e)).image (z.knot U s p m) =
   z.knot U s p (m.twist e):=by
 apply Sub.eq_of_le_of_dim_ge (u.qCe hs hp hm hn (z.flies_twist ..) (z.zzD hs hp e))
 rw [(z.verY_twist hs hp hm hn).1.dim_image,
  (u.qDg hs hp _).dim,(u.qDg hs hp _).dim]
lemma fly {m n a} (hm:z.Valid m) (hn:z.Valid n) (h:z.Flies s p m n a) :
  (z.fly s p m n a).image (z.knot U s p m)<=z.knot U s p n:=by
 have k:=z.climb hs hp h
 have hv:=hn.twist (z.zvd hs hp hm hn)
 let e:=z.qRC s p m n
 rw [← (z.verY_twist hs hp hn hv).1.preimage_image (z.knot U s p n),
  u.zKM hs hp hn hv, <- Hom.image_le, <- Hom.image_comp]
 have f:=u.qCe hs hp hm hv (z.flies_mul (z.flies_twist ..) h) k
 rwa [z.fly_mul hs hp hm hn hv (z.flies_twist ..) h] at f
end Sync
end OAI.NumberTheory.RankCircuits.Square
end
end
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA
open Pin21
open OAI.NumberTheory.RankCircuits.Growth
namespace OAI.NumberTheory.RFS.Pod
open OAI.NumberTheory.RankCircuits NSA Growth ScaleSeq XTR
open Conjectures.Bsd.SeedC03.HeckeWeil.AR
private def price (W:Window):ℝ:=W.card+(Nat.card (Perm W):ℝ)
private lemma qiG:∃ T:fixed Window,
   (∀ A:Window,(pred (adB1 start T) (λρ=>A ⊆ ρ.2)))/\(by refine (imB1 (adB1 start T) _).pick ?_;exact (λρ=>price ρ.2))<=Q 0:=by
 let f:(Arr (fixed ℕ) (fixed ℝ)):=(by refine (imB1 start _).pick ?_;exact (λ _ n=>price (Finset.range n)))
 have h (n:ℕ):f (std n)<=Q 0:=by
   have:f (std n)=std (price (Finset.range n)):=by unfold f;(refine (askSt start _).use ?_;rintro _);rfl
   rw [this];(exact (Much.lt_of_mod ((Q_large 0).2) ((trop_std (price (Finset.range n))).1) (((Q_large 0).1).le)).le)
 obtain ⟨n,hn,big⟩:=overspill (p:=λn=>f n<=Q 0)
   (legal_fun λI n hn=>legal_truth.map (Lift.plot_map₂ (λa b:ℝ=>a<=b)
    ((legal_ieval_const f).map hn) (legal_auto (Q 0) I))) h
 refine ⟨(by refine (imB1 (adB1 start n) _).pick ?_;exact (λρ=>Finset.range ρ.2)),λA => ?_, ?_⟩
 · have b:=big (A.sup id+1)
   (revert b;refine (askSt (adB1 start n) _).use ?_;rintro ⟨_,n⟩ b)
   exact λi hi=>Finset.mem_range.mpr
    (lt_of_le_of_lt (Finset.le_sup (f:=id) hi) b)
 · unfold f at hn;(revert hn;refine (askSt (adB1 (adB1 start n) (Q 0)) _).use ?_;rintro ⟨⟨_,n⟩,x⟩ hn);exact hn
def payload:fixed Window:=qiG.choose
lemma covers (A:Window):(pred (adB1 start payload) (λρ=>A ⊆ ρ.2)):=qiG.choose_spec.1 _
def Keys:NSA.Obj.{0}:=obj (adB1 start payload) (λ(ρ:(_:Unit)×Window) => ↥ρ.2)
instance:HFinite Keys:=by (refine (askSt (adB1 start payload) _).use ?_;rintro ⟨_,cap0⟩);infer_instance
instance:Nonempty Keys:=by
 have h:=covers {0};(revert h;refine (askSt (adB1 start payload) _).use ?_;rintro ⟨_,cap0⟩ h)
 exact ⟨⟨_,h (Finset.mem_singleton_self _)⟩⟩
lemma qiD (m:ℕ):std m<=hcard Keys:=by
 have h:=covers (Finset.range m)
 (revert h;refine (askSt (adB1 start payload) _).use ?_;rintro ⟨_,cap0⟩ h)
 simpa using Finset.card_le_card h
abbrev GroupOnly:=HPerm (XTR.Packet Keys)
instance:Nonempty GroupOnly:=⟨1⟩
abbrev qcS:=(ProdObj Keys GroupOnly)
instance:Nonempty qcS:=⟨ipair (Classical.arbitrary _) 1⟩
lemma sizes:(hcard Keys:(fixed ℝ))<=Q 0/\(hcard GroupOnly:(fixed ℝ))<=Q 0:=by
 have p:(by refine (imB1 (adB1 start payload) _).pick ?_;exact (λρ=>price ρ.2))<=Q 0:=qiG.choose_spec.2
 (revert p;refine (askSt (adB1 (adB1 start payload) (Q 0)) _).use ?_;rintro ⟨⟨_,cap0⟩,cap1⟩ p)
 unfold price at p
 exact ⟨by simp;exact (le_add_of_nonneg_right (by positivity)).trans p,
   (le_add_of_nonneg_left (by positivity)).trans p⟩
lemma zz5:(hcard qcS:(fixed ℝ))<=Q 100000000:=by
 have hs:(hcard qcS:(fixed ℝ))=(hcard Keys:(fixed ℝ))*hcard GroupOnly:=by (refine (askSt (adB1 start payload) _).use ?_;rintro ⟨_,cap0⟩);simp
 rw [hs]
 have k:=(Grow.selfBound (Q 0)).boundedBy (trop_hnatCast _) sizes.1
 have j:=(Grow.selfBound (Q 0)).boundedBy (trop_hnatCast _) sizes.2
 exact ((Q_gap (i:=0) (j:=100000000) (by decide)).lt_of_mod
   (k.mulOne j) (Q_pos _).le).le
private lemma qlw {x:fixed ℝ} (hx:0<=x) (k:x<=Q 0) (i:ℕ):(QS i).Mod x :=
 Grow.boundedBy (QS_cmp i).2 hx (k.trans (Q_strictMono.monotone (Nat.zero_le i)))
instance:Testable Keys:=(testable_iff_card Keys).mpr ((Grow.of_not_flip (Q_below 0)).boundedBy (trop_hnatCast _) sizes.1)
instance:Testable GroupOnly:=(testable_iff_card GroupOnly).mpr ((Grow.of_not_flip (Q_below 0)).boundedBy (trop_hnatCast _) sizes.2)
instance:Testable qcS:=(testable_iff_card qcS).mpr ((Grow.of_not_flip (Q_below 100000000)).boundedBy (trop_hnatCast _) zz5)
def qDP:XTR.Menu Keys:=HFinset.univ GroupOnly
lemma qDT (p:GroupOnly):p∈qDP:=HFinset.mem_univ p
lemma qWf:precision.Mod (hlog (HFinset.card qDP+1)):=by
 have c:HFinset.card qDP=hcard GroupOnly:=by rw [qDP,HFinset.card_univ]
 rw [c]
 have h (n:(fixed ℕ)) : |hlog ((n:(fixed ℝ))+1)| <= n:=by
  (refine (askSt (adB1 start n) _).use ?_;rintro ⟨_,n⟩);change |Real.log ((n:ℝ)+1)| <= (n:ℝ);rw [abs_of_nonneg (Real.log_nonneg (by simp))]
  simpa using Real.log_le_sub_one_of_pos (by positivity:(0:ℝ)<n+1)
 exact Grow.boundedAbs (qlw (trop_hnatCast _) sizes.2 502900000) (h _)
abbrev Samples:=(Arr Keys (Lane Keys lanes))
lemma ztP:hcard Samples<=tinyHorizon:=by
 have h:(hcard Samples:(fixed ℝ)) =
    hexp (hcard Keys*(lanes*(((hcard Keys:(fixed ℝ))+1)*hlog 2))):=by
  (refine (askSt (adB1 (adB1 start payload) (SlackN 690000000)) _).use ?_;dsimp only [askSt,imB1];rintro ⟨⟨_,cap0⟩,cap1⟩)
  rw [Real.exp_nat_mul,Real.exp_nat_mul,add_mul,Real.exp_add,one_mul,
    Real.exp_nat_mul,Real.exp_log (by norm_num)]
  simp
 have c:Cloud 2<=(horizonN:(fixed ℝ)):=by
  exact ((Cloud_below (i:=2) (by decide)).lt_of_mod (Grow.selfBound _) horizon_inf.1.le).le
 have d:((idx:(fixed ℝ))+1) *
    (hcard Keys*(lanes*(((hcard Keys:(fixed ℝ))+1)*hlog 2)))<=Slack 2:=by
  have mq:Grow (Slack 690000000) (Q 0) 1 :=
    (Grow.of_not_flip (Q_Slack_gap _)).boundedBy (Q_pos _).le (Q_strictMono.monotone (by decide))
  have k:=mq.boundedBy (trop_hnatCast _) sizes.1
  have j:=(Grow.of_not_flip idx_growth.2.2).change
    ((Grow.of_not_flip (logQ_large 0).2.2).change mq)
  have l:Grow (Slack 690000000) (hlog 2) 1 :=
    Grow.of_nonneg_le ((show (0:fixed ℝ)<=1/2 by norm_num).trans hlog_two.1) hlog_two.2
  exact ((Slack_gap (i:=2) (j:=690000000) (by decide)).lt_of_mod
    ((j.add Grow.rfl).mulOne (k.mulOne ((Grow.selfBound _).mulOne ((k.add Grow.rfl).mulOne l))))
    (Slack_growth _).1.le).le
 apply le_tinyHorizon
 unfold Cloud at c
 (revert c d h;refine (askSt (adB1 (adB1 (adB1 (adB1 (adB1 start (Slack 2)) horizonN) idx) payload) (SlackN 690000000)) _).use ?_;dsimp only [askSt,imB1];rintro ⟨⟨⟨⟨⟨_,cap0⟩,cap1⟩,cap3⟩,cap4⟩,cap5⟩ h c d)
 apply (Nat.cast_le (α:=ℝ)).mp
 rw [Nat.cast_pow,h, <- Real.exp_nat_mul]
 push_cast
 exact (Real.exp_le_exp.mpr d).trans c
instance:Testable Samples:=testable_of_tiny inferInstance ztP
def compress (g:Gate):GroupOnly:=(by refine (imB1 (adB1 start payload) _).pick ?_;exact (λρ=>Window.render ρ.2 g))
lemma zax (g:Gate):(pred (adB1 start payload) (λ(ρ:(_:Unit)×Window)=>Gate.On g (SetLike.coe ρ.2))):=by
 have h:=covers g.bits
 (revert h;refine (askSt (adB1 start payload) _).use ?_;rintro ⟨_,cap0⟩ h)
 exact (g.on_iff).mpr h
def move:(Arr (fixed Gate) (HPerm qcS)) :=
 (by refine (imB1 (adB1 start payload) _).pick ?_;exact (λρ g=>Equiv.prodCongr (Equiv.refl ↥ρ.2) (Equiv.mulLeft (Window.render ρ.2 g))))
abbrev model:Pod where
 p:={
  I:=Keys
  size:=qlw (trop_hnatCast _) sizes.1 502900000
  menu:=qDP
  bound:=qWf
 }
 hall:={
  I:=qcS
  idx:=HIdx.classical _
  bound:=zz5
  move:=move
  move_one:=by (refine (askSt (adB1 start payload) _).use ?_;rintro ⟨_,cap0⟩);simp [Window.zpg];rfl
  move_mul:=by
   intro g h
   have hg:=zax g
   have hh:=zax h
   (revert hg hh;refine (askSt (adB1 start payload) _).use ?_;rintro ⟨_,cap0⟩ hg hh)
   ext
   · rfl
   · simp [Window.zpf _ hg hh,mul_assoc]
 }
abbrev Path:=Lane Keys lanes
instance:Testable Path:=XTR.Player.laneTest (qlw (trop_hnatCast _) sizes.1 503000000)
def vector (a:Vec):Temp Keys:=(by refine (imB1 (adB1 start payload) _).pick ?_;exact (λρ=>Window.readout ρ.2 a))
lemma zLU:vector 0=tempZero Keys:=by (refine (askSt (adB1 start payload) _).use ?_;rintro ⟨_,cap0⟩);rfl
lemma zLS (a b) :
  sigma (vector a) (vector b)=std (Real.sqrt (varianceBits (a-b))):=by
 have h:=covers (a-b).support
 (revert h;refine (askSt (adB1 start payload) _).use ?_;rintro ⟨_,cap0⟩ h)
 rw [Window.zLN _ _ _ h]
lemma zLR (a:Vec) (i):precision.Mod (vector a i):=by
 suffices h : |vector a i| <= std (∑ j∈a.support, |a j|) by exact Grow.boundedAbs (Scale.mod_std _ _) h
 (refine (askSt (adB1 (adB1 start payload) i) _).use ?_;rintro ⟨⟨_,cap0⟩,i⟩)
 by_cases hi : ↑i∈a.support
 · exact Finset.single_le_sum (f:=λj => |a j|) (by intros;positivity) hi
 · simp [Window.readout,Finsupp.notMem_support_iff.mp hi];positivity
def subset (neg:Bool) (A:Window):HFinset Keys :=
 (by refine (imB1 (adB1 start payload) _).pick ?_;exact (λρ=>Window.qLN ρ.2 neg A))
lemma zEZ (A:Window):subset true A=oppSet (subset false A):=by
 apply HFinset.ext
 intro x
 rw [mem_oppSet]
 (refine (askSt (adB1 (adB1 start payload) x) _).use ?_;rintro ⟨⟨_,W⟩,x⟩)
 simp [Window.keys]
open Window (totalVec keys)
lemma zLT (neg) (A:Window):vector (totalVec neg A) =
  indicator (subset false A) (if neg then -1 else 1):=by
 cases neg <;> simp <;> (refine (askSt (adB1 start payload) _).use ?_;rintro ⟨_,payload⟩) <;> ext <;>
  simp [Window.readout,totalVec,ones_apply,keys]
 split <;> simp
private def zhu (neg:Bool) (A:Window) (q:GroupOnly):Prop :=
 pred (adB1 (adB1 start payload) q)
  (λ(ρ:(ρ:(_:Unit)×Window)×Perm ρ.2) =>
   ∀ x y,Window.qep ρ.1.2 (Window.qLN ρ.1.2 neg A) (ρ.2 x) (ρ.2 y) ↔
    Window.qep ρ.1.2 (Window.qLN ρ.1.2 neg A) x y)
private lemma zhu.policy {neg:Bool} {A:Window} {q:GroupOnly}
  (h:zhu neg A q):Preserves q (subset neg A):=by
 intro x y
 revert h
 refine (askSt (adB1 (adB1 (adB1 (adB1 start payload) q) x) y) _).use ?_
 rintro ⟨⟨⟨⟨_,W⟩,q⟩,x⟩,y⟩ h
 exact h x y
lemma zCD {A B:Window} {neg:Bool} {g:Gate}
  (h:∀ x y,Agree (keys neg A) x y↔Agree (keys neg B) (g x) (g y)) :
  ∃ (b:HPerm Keys) (q:GroupOnly),
   compress g=q*sew b/\spin b (vector (totalVec neg A))=vector (totalVec neg B) ∧
   Preserves q (subset neg B):=by
 have hg:=zax g
 suffices H:∃ (b:HPerm Keys) (q:GroupOnly),
   compress g=q*sew b/\spin b (vector (totalVec neg A))=vector (totalVec neg B) ∧
   zhu neg B q by
  obtain ⟨b,q,e,t,k⟩:=H
  exact ⟨b,q,e,t,k.policy⟩
 (revert hg;refine (askSt (adB1 start payload) _).use ?_;rintro ⟨_,cap0⟩ hg)
 exact Window.zCI _ _ _ _ hg h
end OAI.NumberTheory.RFS.Pod
end
noncomputable section
namespace OAI.NumberTheory.RFS.Pod
open OAI.NumberTheory.RankCircuits NSA Growth NSA.Pin21
open Finset Leaf in
open scoped BigOperators in
private lemma ztM (I:Type) [Fintype I] [Nonempty I] [DecidableEq I]
   {P:Type} [Fintype P] [Nonempty P] (u:P->ℝ) (hu:∀ p, |u p| <= 2) :
   (𝔼 z:I->P,((𝔼 i,u (z i)) - 𝔼 p,u p)^2)<=16/Fintype.card I:=by
 let m:=𝔼 p,u p
 let f p:=u p - m
 have mf:(𝔼 p,f p)=0:=by rw [expect_sub_distrib,Fintype.expect_const,sub_self]
 have sub (z:I->P):((𝔼 i,u (z i)) - 𝔼 p,u p)=𝔼 i,f (z i):=by
   rw [expect_sub_distrib,Fintype.expect_const]
 simp_rw [sub]
 simp_rw [pow_two,Fintype.expect_mul_expect]
 rw [expect_comm]
 refine expect_le univ_nonempty λi _ => ?_
 rw [expect_comm,Fintype.expect_eq_sum_div_card,sum_eq_single_of_mem i (mem_univ _)]
 · apply div_le_div_of_nonneg_right _ (by positivity)
   refine expect_le univ_nonempty λz _ => ?_
   have lo : -2 <= m:=le_expect univ_nonempty λp _=>neg_le_of_abs_le (hu p)
   have hi:m<=2:=expect_le univ_nonempty λp _=>le_of_abs_le (hu p)
   unfold f;nlinarith [(abs_le.mp (hu (z i))).1,(abs_le.mp (hu (z i))).2]
 · intro j _ h
   have ij:Indep (λz:I->P=>z i) (λz=>z j) :=
    (Mutual.pi {i}).of
     (λ _ _ e=>congrFun e ⟨i,rfl⟩) (λ _ _ e=>congrFun e ⟨j,h⟩)
   rw [ij.expect_mul,(uniform_coordinate (T:=λ _=>P) i).expect f,mf,zero_mul]
variable {I P:NSA.Obj.{0}} [HFinite I] [Nonempty I] [HFinite P] [Nonempty P]
def mean (u:(Arr I (fixed ℝ))):(fixed ℝ) :=
 HMeasure.eval (HDist.measure (HDist.unif I)) u
def qei (u:(Arr P (fixed ℝ))) (z:(Arr I P)):(Arr I (fixed ℝ)) :=
 (by refine (imB1 (adB1 (adB1 (adB1 (adB1 start I) P) u) z) _).pick ?_;exact (λρ=>ρ.1.2 ∘ ρ.2))
def error (u:(Arr P (fixed ℝ))):(Arr (((Arr I P))) (fixed ℝ)) :=
 opack (λz=>(mean (qei u z) - mean u)^2)
open NSA.Transfer NSA.ShelfModel NSA.Transfer.Prog NSA.Tiny Filter
private def avFin (A:Type) [Finite A] [Nonempty A] (x:A->ℝ) :=
 letI:=Fintype.ofFinite A
 (FProb.uniform Finset.univ Finset.univ_nonempty).eval x
set_option maxHeartbeats 800000 in
private lemma avRep {j:NSA.ShelfModel.Stage} {A:Sample->Type} [∀ i,Finite (A i)]
  [∀ i,Nonempty (A i)] {u:Arr I (fixed ℝ)} {v:∀ i,A i->ℝ}
  (hi:Rep j I A) (hu:Rep j u v) :
  Rep j (mean u) (λi=>avFin (A i) (v i)):=by
 unfold mean HDist.unif
 refine HMeasure.rep_eval hi (HDist.rep_measure hi (HDist.rep_uniform hi
  (HFinset.rep_allS hi (inferInstance:HFinite I).out (λi=>inferInstance)) _ ?_)) hu
set_option maxHeartbeats 800000 in
private lemma qx5 {j:NSA.ShelfModel.Stage} {A B:Sample->Type}
  [∀ i,Finite (A i)] [∀ i,Nonempty (A i)]
  [∀ i,Finite (B i)] [∀ i,Nonempty (B i)]
  {u:Arr P (fixed ℝ)} {v:∀ i,B i->ℝ}
  (hi:Rep j I A) (hp:Rep j P B) (hu:Rep j u v) :
  Rep j (error (I:=I) u) (λi z=>(avFin (A i) (v i ∘ z) - avFin (B i) (v i))^2):=by
 refine opack_rep _ _ _ _ _ _ (rep_arr hi hp) (zs ℝ) ?_
 intro z r w hw
 letI:∀ i,Finite (A (r i)):=λi=>inferInstance
 letI:∀ i,Nonempty (A (r i)):=λi=>inferInstance
 have he:Rep r.stage (qei u z) (λi=>v (r i) ∘ w i) :=
  zr (zm (zm (zm (zm zk (hi.reidx r)) (hp.reidx r)) (hu.reidx r)) hw)
 exact pnp 2 (ps (avRep (hi.reidx r) he) ((avRep hp hu).reidx r))
private lemma zME {p:Prop} (I P:NSA.Obj.{0}) [HFinite I] [HFinite P]
  [Nonempty I] [Nonempty P] (u:Arr P (fixed ℝ))
  (k:∀ {j:NSA.ShelfModel.Stage} (A B:Sample->Type)
   [∀ i,Finite (A i)] [∀ i,Nonempty (A i)]
   [∀ i,Finite (B i)] [∀ i,Nonempty (B i)] (v:∀ i,B i->ℝ),
   Rep j I A->Rep j P B->Rep j u v->p):p:=by
 obtain ⟨j,A,B,ha,hb⟩:=pair_rep_hy I P
 obtain ⟨r,v,hv⟩:=(rep_arr hb (zs ℝ)).exists_rep u
 have a:=ha.reidx r
 have b:=hb.reidx r
 obtain ⟨s,_,hs⟩:=reindex_of_eventually
  ((((rep_finite a).mp (inferInstance:HFinite I).out).and
   ((tr_nonempty _ _ a).mp inferInstance)).and
  (((rep_finite b).mp (inferInstance:HFinite P).out).and
   ((tr_nonempty _ _ b).mp inferInstance)))
 letI:∀ i,Finite (A (r (s i))):=λi=>(hs i).1.1
 letI:∀ i,Nonempty (A (r (s i))):=λi=>(hs i).1.2
 letI:∀ i,Finite (B (r (s i))):=λi=>(hs i).2.1
 letI:∀ i,Nonempty (B (r (s i))):=λi=>(hs i).2.2
 exact k (λi=>A (r (s i))) (λi=>B (r (s i))) (λi=>v (s i))
  (a.reidx s) (b.reidx s) (hv.reidx s)
private lemma qx7 (u:Arr P (fixed ℝ)) (z:Arr I P) :
  error u z=(mean (qei u z) - mean u)^2:=by
 refine zME I P u ?_
 intro j A B fa na fb nb v a b w
 obtain ⟨r,y,t⟩:=(rep_arr a b).exists_rep z
 letI:∀ i,Finite (A (r i)):=λi=>inferInstance
 letI:∀ i,Nonempty (A (r i)):=λi=>inferInstance
 have he:Rep r.stage (qei u z) (λi=>v (r i) ∘ y i) :=
  zr (zm (zm (zm (zm zk (a.reidx r)) (b.reidx r)) (w.reidx r)) t)
 exact (rep_ieval ((rep_arr a b).reidx r) (zs ℝ) ((qx5 a b w).reidx r) t).unique
  (pnp 2 (ps (avRep (a.reidx r) he) ((avRep b w).reidx r)))
private lemma qgp (u:Arr I (fixed ℝ)) (h:∀ i,0<=u i) :
  0 <= mean u:=by
 refine zME I I u ?_
 intro j A B fa na fb nb v a b w
 have l:=tr_all I B (λi=>0<=u i) (λi x=>0<=v i x) b
  (λ _ r _ e=>ple (pz _) (rep_ieval (b.reidx r) (zs ℝ) (w.reidx r) e))
 apply (ple (pz _) (avRep b w)).mpr
 filter_upwards [l.mp h] with i d
 unfold avFin
 rw [FProb.eval_uniform]
 exact div_nonneg (Finset.sum_nonneg λx _=>d x) (Nat.cast_nonneg _)
private lemma qgn (u:Arr I (fixed ℝ)):∃ i,u i <= mean u:=by
 refine zME I I u ?_
 intro j A B fa na fb nb v a b w
 have m:=avRep b w
 apply (tr_ex I B (λx=>u x <= mean u) (λi x=>v i x<=avFin (B i) (v i)) b
  (λ _ r _ e=>ple (rep_ieval (b.reidx r) (zs ℝ) (w.reidx r) e) (m.reidx r))).mpr
 exact Eventually.of_forall λi=>by
  letI:=Fintype.ofFinite (B i)
  simp [avFin,FProb.eval_uniform, <- Fintype.expect_eq_sum_div_card]
  simpa using Finset.exists_le_of_expect_le (f:=v i) Finset.univ_nonempty le_rfl
set_option maxHeartbeats 800000 in
private lemma qgo (u v:Arr I (fixed ℝ)) :
  mean (I:=I) (by refine (imB1 (adB1 (adB1 (adB1 start I) u) v) _).pick ?_;exact (λρ i=>ρ.1.2 i+ρ.2 i)) =
    mean u+mean v:=by
 refine zME I I u ?_
 intro j A B fa na fb nb x a b w
 obtain ⟨r,y,t⟩:=(rep_arr b (zs ℝ)).exists_rep v
 letI:∀ i,Finite (B (r i)):=λi=>inferInstance
 letI:∀ i,Nonempty (B (r i)):=λi=>inferInstance
 have m:=b.reidx r
 refine (Rep.eq_iff (avRep (v:=λi x'=>x (r i) x'+y i x') m
  (by exact zr (zm (zm (zm zk m) (w.reidx r)) t)))
  (pa ((avRep b w).reidx r) (avRep m t))).mpr ?_
 exact Eventually.of_forall λi=>by
  simp [avFin,FProb.eval_uniform,Finset.sum_add_distrib,add_div]
private lemma qVA [Nonempty ((Arr I P))] (u:(Arr P (fixed ℝ))) (h:∀ p, |u p| <= 2) :
  mean (error (I:=I) u)<=16/hcard I:=by
 refine zME I P u ?_
 intro j A B fa na fb nb v a b w
 have bd:∀ᶠ i in base j, ∀ x, |v i x| <= 2:=by
  have l:=tr_all P B (λp => -2<=u p/\u p<=2)
   (λi x => -2<=v i x/\v i x<=2) b
   (λ _ r _ e =>
    let y:=rep_ieval (b.reidx r) (zs ℝ) (w.reidx r) e
    za (ple (pn (zs (2:ℝ))) y) (ple y (zs (2:ℝ))))
  filter_upwards [l.mp (λp=>abs_le.mp (h p))] with i t x
  exact abs_le.mpr (t x)
 classical
 letI:∀ i,Finite (A i->B i):=λi=>inferInstance
 letI:∀ i,Nonempty (A i->B i):=λi=>inferInstance
 have e:=avRep (rep_arr a b) (qx5 a b w)
 apply (ple e (pd (zs (16:ℝ)) (phnat (rep_hcard a)))).mpr
 filter_upwards [bd] with i t
 letI:=Fintype.ofFinite (A i)
 letI:=Fintype.ofFinite (B i)
 have eq:Fintype.ofFinite (A i->B i)=(inferInstance:Fintype (A i->B i)) :=
  Subsingleton.elim _ _
 simp only [avFin,FProb.eval_uniform]
 rw [eq]
 simpa [Fintype.expect_eq_sum_div_card] using ztM (A i) (v i) t
private lemma zdM (hc:hcard I<=tinyHorizon)
    (cost:(ℕ->ℕ)->((Arr I (fixed ℝ)))) (hc0:∀ k i,0<=cost k i)
    {ε:(fixed ℝ)} (he:0<ε) (small:∀ k,(Much 2 (mean (cost k)) ε)) :
    ∃ i:I, ∀ k,cost k i<=ε:=by
  classical
  let q k:IPred I:=(by refine (imB1 (adB1 (adB1 (adB1 start I) (cost k)) ε) _).pick ?_;exact (λρ i=>ρ.1.2 i<=ρ.2))
  have win k i:i∈q k↔cost k i<=ε:=by unfold q;(refine (askSt (adB1 (adB1 (adB1 (adB1 start I) (cost k)) ε) i) _).use ?_;rintro ⟨⟨⟨⟨_,I⟩,cap1⟩,ε⟩,i⟩);rfl
  simp_rw [← win]
  refine strong_sat inferInstance hc q λa => ?_
  obtain ⟨f,pos,b,tiny⟩:∃ f:(Arr I (fixed ℝ)),(∀ i,0<=f i) ∧
      (∀ k∈a, ∀ i,cost k i<=f i)/\(Much 2 (mean f) ε):=by
    induction a using Finset.induction_on with
    | empty=>exact ⟨cost 0,hc0 0,by simp,small 0⟩
    | @insert k a _ ih =>
      obtain ⟨f,pos,b,tiny⟩:=ih
      let g:(Arr I (fixed ℝ)):=(by refine (imB1 (adB1 (adB1 (adB1 start I) f) (cost k)) _).pick ?_;exact (λρ i=>ρ.1.2 i+ρ.2 i))
      have e (i):g i=f i+cost k i:=by unfold g;(refine (askSt (adB1 (adB1 (adB1 (adB1 start I) f) (cost k)) i) _).use ?_;rintro ⟨⟨⟨⟨_,I⟩,f⟩,cap2⟩,i⟩);rfl
      refine ⟨g,λi=>(e i).symm ▸ add_nonneg (pos _) (hc0 _ _), ?_, ?_⟩
      · intro l hl i;rw [e]
        rcases Finset.mem_insert.mp hl with rfl|h
        · exact le_add_of_nonneg_left (pos _)
        · exact (b _ h _).trans (le_add_of_nonneg_right (hc0 _ _))
      · have hg:mean g=mean f+mean (cost k):=qgo _ _
        rw [hg];exact tiny.add (small k)
  obtain ⟨i,hi⟩:=qgn f
  exact ⟨i,λk hk=>(win k i).mpr ((b k hk i).trans
    (hi.trans (tiny.lt_bound he).le))⟩
variable {G:NSA.Scale}
private lemma mean_approx [Testable I] {f:I->G.R} {g:(Arr I (fixed ℝ))}
  (h:∀ i,(AlmostEq G.v (g i) ((f i).val))) :
  (AlmostEq G.v (mean g) ((ravg f).val)):=by
 rw [mean, <-heval_eq_eval _ g (f:=λi=>g i) (by intros;rfl)]
 exact reval_approx _ (isInternal_arr g).legal h
set_option maxHeartbeats 600000 in
private lemma ztL (Keys Path:NSA.Obj.{0}) [HFinite Keys] [HFinite Path]
    [Nonempty Keys] [Nonempty Path] [Testable Keys] [Testable Path]
    [Nonempty (Arr Keys Path)] [Testable (Arr Keys Path)]
    (ztP:hcard (Arr Keys Path)<=tinyHorizon) (qiD:∀ m,std m<=hcard Keys) (f:(ℕ->ℕ)->Path->G.R) (lf:∀ k,Legal (f k))
    (b:∀ k i,0<=f k i/\f k i<=1) :
    ∃ z:(Arr Keys Path), ∀ k,
      sts (ravg λi=>f k (z i))=sts (ravg (f k)):=by
  choose g close using λk=>(lf k).approxRes
  let n:(fixed ℝ):=hcard Keys
  have inf:0<n/\(Much 2 1 n):=by
    have big (m:ℕ):2^m<n:=by
      have:=qiD (2^m+1)
      unfold n;(revert this;refine (askSt (adB1 start (hcard Keys)) _).use ?_;rintro ⟨_,cap0⟩ this)
      exact_mod_cast (Nat.succ_le_iff.mp this)
    refine ⟨by (linarith only [big 0]), ?_⟩
    rintro ⟨m,h⟩
    exact (big m).not_ge ((le_abs_self _).trans (by simpa using h))
  have err (k) (z:(Arr Keys Path)) :
      error (g k) z=(mean (qei (g k) z) - mean (g k))^2:=qx7 _ _
  have e:hsqrt n^2=n:=(trop_hsqrt n).2.trans (max_eq_left inf.1.le)
  have nz:hsqrt n≠0:=λm=>inf.1.ne' (by rw [← e,m];simp)
  have sq:Much 2 1 (hsqrt n):=by
    intro m
    apply inf.2
    simpa only [e] using m.powOne 2
  obtain ⟨z,hz⟩:=zdM ztP (λk=>error (g k))
    (by intro k z;rw [err];positivity)
    (inv_pos.mpr (lt_of_le_of_ne (trop_hsqrt n).1 (Ne.symm nz)))
    (λk=>by
      have hi:=qVA (I:=Keys) (g k) (λi=>by
        have w:=Much.tinyBound (close k i)
        have p:=Scale.R.val_le.mpr (b k i).1
        rw [Scale.R.val_zero] at p
        have q:=Scale.R.val_le.mpr (b k i).2
        rw [Scale.R.val_one] at q
        apply abs_le.mpr
        constructor <;> linarith only [w.1,w.2,p,q])
      have lo:0 <= mean (error (I:=Keys) (g k)) :=
        qgp _ (λz=>by rw [err];positivity)
      have h:=(sq.divTiny (show Grow 2 (16:fixed ℝ) 1 from (trop_std (16:ℝ)).1)).mul_cancel_right
        (inv_ne_zero nz)
      have d:(16:fixed ℝ)/hsqrt n*(hsqrt n)⁻¹=16/n:=by
        have j:hsqrt n*hsqrt n=n:=(pow_two _).symm.trans e
        calc
          _=16/(hsqrt n*hsqrt n):=by simp only [div_eq_mul_inv,mul_inv,mul_assoc,mul_inv_rev]
          _=_:=by rw [j]
      rw [one_mul,d] at h
      exact (Grow.of_nonneg_le lo hi).trans_much h)
  refine ⟨z,λk => ?_⟩
  have c:=mean_approx (close k)
  have d:=mean_approx (f:=λi=>f k (z i)) (g:=qei (g k) z)
    (λi=>by
      have:qei (g k) z i=g k (z i):=by (refine (askSt (adB1 (adB1 (adB1 (adB1 (adB1 start Keys) Path) (g k)) z) i) _).use ?_;rintro ⟨⟨⟨⟨⟨_,cap0⟩,cap1⟩,cap2⟩,z⟩,i⟩);rfl
      rw [this];exact close k _)
  have t:=hz k;rw [err] at t
  have lo:=ravg_mono (f:=λ _=>0) (legalK (0:G.R)) (lf k) (λi=>(b k i).1)
  have hi:=ravg_mono (h:=λ _=>1) (lf k) (legalK (1:G.R)) (λi=>(b k i).2)
  rw [ravg_const] at lo hi
  have p:=Scale.R.val_le.mpr lo
  have q:=Scale.R.val_le.mpr hi
  rw [Scale.R.val_zero] at p
  rw [Scale.R.val_one] at q
  have st:=has_sts (Grow.of_nonneg_le (g:=2) p q)
  change sts (ravg (λi=>f k (z i))).val=sts (ravg (f k)).val
  apply HasSt.sts_eq (K:=(fixed ℝ))
  have a:AlmostEq 2 (mean (qei (g k) z)) (mean (g k)):=by
    intro v
    apply sq.invTiny
    exact (show Grow 2 1 ((mean (qei (g k) z) - mean (g k))^2) by
      simpa only [one_pow] using v.pow 2).trans (Grow.of_nonneg_le (sq_nonneg _) t)
  have b:AlmostEq 2 (mean (qei (g k) z)) (ravg (λi=>f k (z i))).val:=Much.toWeaker d
  exact st.of_approx (b.symm.trans (a.trans (Much.toWeaker c)))
instance:Nonempty Samples:=⟨iconst Keys (Classical.arbitrary Path)⟩
lemma ztK (f:(ℕ->ℕ)->Path->G.R) (lf:∀ k,Legal (f k))
  (b:∀ k i,0<=f k i/\f k i<=1) :
  ∃ z:Samples, ∀ k,
   sts (ravg λi=>f k (z i))=sts (ravg (f k)) :=
 ztL Keys Path ztP qiD f lf b
end OAI.NumberTheory.RFS.Pod
end
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA
open OAI.NumberTheory.RankCircuits.NSA.Pin21
section
open OAI.NumberTheory.RankCircuits.NSA.Pin21
section
open OAI.NumberTheory.RankCircuits.NSA
open OAI.NumberTheory.RankCircuits.NSA.Pin21
noncomputable section
namespace OAI.NumberTheory.RFS.Pod
open OAI.NumberTheory.RankCircuits NSA Growth ScaleSeq XTR
open Conjectures.Bsd.SeedC03.HeckeWeil.AR
def zfj (z:Samples) (i:qcS):Path :=
 relay (isnd i) (z (ifst i))
lemma zfl (z:Samples) (i:Keys) (q:GroupOnly) :
 zfj z (ipair i q)=relay q (z i):=by (refine (askSt (adB1 (adB1 (adB1 (adB1 (adB1 start (SlackN 690000000)) payload) i) q) z) _).use ?_;rintro ⟨⟨⟨⟨⟨_,cap0⟩,cap1⟩,i⟩,q⟩,z⟩);rfl
lemma zfk (z:Samples) (i:qcS) (g:Gate) :
 zfj z (move (std g) i)=relay (compress g) (zfj z i):=by (refine (askSt (adB1 (adB1 (adB1 (adB1 start (SlackN 690000000)) payload) i) z) _).use ?_;rintro ⟨⟨⟨⟨_,cap0⟩,cap1⟩,i⟩,z⟩);rfl
variable {G:Scale} {κ:HX.Sig G} {C:HX G κ} {V:C.Obj}
section RAvg
variable {I:NSA.Obj.{0}} [Testable I] [HFinite I] [Nonempty I]
 {f:I->G.R}
lemma zlX (lf:Legal f) (b:∀ i,0<=f i/\f i<=1) :
   0<=ravg f/\ravg f<=1 :=
 ⟨(ravg_const 0).symm.le.trans (ravg_mono (by exact λI_1=>plot_fun λJ r x a=>legal_auto 0 J) lf (λi=>(b i).1)),
  (ravg_mono lf (h:=λ _=>1) (by exact λI_1=>plot_fun λJ r x a=>legal_auto 1 J) (λi=>(b i).2)).trans (ravg_const 1).le⟩
lemma zlU (x:G.R) (lf:Legal f):ravg f/x=ravg λi=>f i/x:=by
 simp only [div_eq_inv_mul,ravg_mul _ lf]
end RAvg
lemma zoW (q:GroupOnly):Function.Bijective (relay (n:=lanes) q):=by
 let g:=relay (n:=lanes) q
 exact ⟨Function.LeftInverse.injective (show Function.LeftInverse (hsymm g) g from hsymm_apply_apply g),
  λy=>⟨hsymm g y,happly_symm_apply g y⟩⟩
private lemma qNL:Legal (λq:GroupOnly=>λl:Path=>relay q l):=by
 refine legal_fun λJ q hq=>plot_fun λK r l hl => ?_
 exact Transfer.Prog.plot_read _ _ _ (Transfer.Prog.plot_push _ _
  (Transfer.Prog.plot_push _ _ (legal_auto _ K)
   (Transfer.Prog.plot_read _ _ _ (Transfer.Prog.plot_push _ _ (legal_auto (Transfer.Prog.push ((_:PUnit.{1})×Type) (λρ=>ℕ) (fixed ℕ) (Transfer.Prog.push PUnit.{1} (λρ=>Type) (GermKit.U.standard Type) Transfer.Prog.empty Keys) lanes) K) (hq.reindex r)))) hl)
private lemma qNF (z:Samples):Legal (zfj z) :=
 legal_fun λJ _ hi=>(qNL.map (legal_isnd.map hi)).app
  ((legal_ieval_const z).map (legal_ifst.map hi))
lemma zlV {f:Path->G.R} (lf:Legal f) (q:GroupOnly) :
  (ravg λl=>f (relay q l))=ravg f :=
 ravg_reindex _ (by exact λI=>plot_fun λJ r x a=>Transfer.Prog.plot_read _ _ _ (Transfer.Prog.plot_push _ _ (legal_auto (Transfer.Prog.push ((_:(_:PUnit.{1})×Type)×Type) (λρ=>ρ.1.2 ≃ ρ.2) (HEquiv (Lane Keys lanes) (Lane Keys lanes)) (Transfer.Prog.push ((_:PUnit.{1})×Type) (λρ=>Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (λρ=>Type) (GermKit.U.standard Type) Transfer.Prog.empty (Lane Keys lanes)) (Lane Keys lanes)) (relay q)) J) ‹Plot x›)) (zoW q) lf
lemma zlW {f:Path->G.R} (lf:Legal f) :
  (ravg λl=>ravg λq=>f (relay q l))=ravg f:=by
 have e:(ravg λl=>ravg λq=>f (relay q l)) =
   ravg (λq=>ravg λl=>f (relay q l)):=reval_comm _ _ (by exact λI=>plot_fun λJ r x a=>plot_fun λJ_1 r x_1 a=>Plot.app (lf J_1) (Transfer.Prog.plot_read _ _ _ (Transfer.Prog.plot_push _ _ (Transfer.Prog.plot_push _ _ (legal_auto (Transfer.Prog.push ((_:PUnit.{1})×Type) (λρ=>Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (λρ=>Type) (GermKit.U.standard Type) Transfer.Prog.empty (Lane Keys lanes)) (Lane Keys lanes)) J_1) (Transfer.Prog.plot_read _ _ _ (Transfer.Prog.plot_push _ _ (legal_auto (Transfer.Prog.push ((_:PUnit.{1})×Type) (λρ=>ℕ) (fixed ℕ) (Transfer.Prog.push PUnit.{1} (λρ=>Type) (GermKit.U.standard Type) Transfer.Prog.empty Keys) lanes) J_1) ‹Plot x_1›))) (Plot.app (Plot.asLegal ‹Plot x› J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1))))))
 simp_rw [e,zlV lf,ravg_const]
lemma ztJ (f:(ℕ->ℕ)->Path->G.R) (lf:∀ k,Legal (f k))
  (b:∀ k i,0<=f k i/\f k i<=1) :
  ∃ z:Samples, ∀ k,
   sts (ravg λi=>f k (zfj z i))=sts (ravg (f k)):=by
 obtain ⟨z,h⟩:=ztK (λk l=>ravg λq=>f k (relay q l))
  (by intro k;have:=lf k;exact λI=>plot_fun λJ r x a=>Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_ravg J) (legal_auto (HPerm (XTR.Packet Keys)) J)) (plot_proof λi=>instTestableGroupOnly)) (plot_proof λi=>instHFiniteHEquiv)) (plot_proof λi=>instNonemptyElGroupOnly)) (plot_fun λJ_1 r x_1 a=>Plot.app (lf k J_1) (Transfer.Prog.plot_read _ _ _ (Transfer.Prog.plot_push _ _ (Transfer.Prog.plot_push _ _ (legal_auto (Transfer.Prog.push ((_:PUnit.{1})×Type) (λρ=>Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (λρ=>Type) (GermKit.U.standard Type) Transfer.Prog.empty (Lane Keys lanes)) (Lane Keys lanes)) J_1) (Transfer.Prog.plot_read _ _ _ (Transfer.Prog.plot_push _ _ (legal_auto (Transfer.Prog.push ((_:PUnit.{1})×Type) (λρ=>ℕ) (fixed ℕ) (Transfer.Prog.push PUnit.{1} (λρ=>Type) (GermKit.U.standard Type) Transfer.Prog.empty Keys) lanes) J_1) ‹Plot x_1›))) (Plot.app (Plot.asLegal ‹Plot x› J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1)))))))
  (λk l=>zlX (by have:=lf k;exact λI=>plot_fun λJ r x a=>Plot.app (lf k J) (Transfer.Prog.plot_read _ _ _ (Transfer.Prog.plot_push _ _ (Transfer.Prog.plot_push _ _ (legal_auto (Transfer.Prog.push ((_:PUnit.{1})×Type) (λρ=>Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (λρ=>Type) (GermKit.U.standard Type) Transfer.Prog.empty (Lane Keys lanes)) (Lane Keys lanes)) J) (Transfer.Prog.plot_read _ _ _ (Transfer.Prog.plot_push _ _ (legal_auto (Transfer.Prog.push ((_:PUnit.{1})×Type) (λρ=>ℕ) (fixed ℕ) (Transfer.Prog.push PUnit.{1} (λρ=>Type) (GermKit.U.standard Type) Transfer.Prog.empty Keys) lanes) J) ‹Plot x›))) (legal_auto l J)))) (λq=>b k _))
 refine ⟨z,λk => ?_⟩
 have lk:=lf k
 rw [ravg_prod (by exact λI=>plot_fun λJ r x a=>Plot.app (lk J) (Transfer.Prog.plot_read _ _ _ (Transfer.Prog.plot_push _ _ (Transfer.Prog.plot_push _ _ (legal_auto (Transfer.Prog.push ((_:PUnit.{1})×Type) (λρ=>Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (λρ=>Type) (GermKit.U.standard Type) Transfer.Prog.empty (Lane Keys lanes)) (Lane Keys lanes)) J) (Transfer.Prog.plot_read _ _ _ (Transfer.Prog.plot_push _ _ (legal_auto (Transfer.Prog.push ((_:PUnit.{1})×Type) (λρ=>ℕ) (fixed ℕ) (Transfer.Prog.push PUnit.{1} (λρ=>Type) (GermKit.U.standard Type) Transfer.Prog.empty Keys) lanes) J) (Transfer.Prog.plot_read _ _ _ (Transfer.Prog.plot_push _ _ (legal_auto (Transfer.Prog.push ((_:PUnit.{1})×Type) (λρ=>Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (λρ=>Type) (GermKit.U.standard Type) Transfer.Prog.empty Keys) (HPerm (XTR.Packet Keys))) J) ‹Plot x›))))) (Plot.app (legal_ieval_const z J) (Transfer.Prog.plot_read _ _ _ (Transfer.Prog.plot_push _ _ (legal_auto (Transfer.Prog.push ((_:PUnit.{1})×Type) (λρ=>Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (λρ=>Type) (GermKit.U.standard Type) Transfer.Prog.empty Keys) GroupOnly) J) ‹Plot x›))))))]
 simpa only [zfl,zlW lk] using h k
abbrev Probe:=Gate×Vec×ℝ
abbrev Book (V:C.Obj):=Cert V precision certRadius lanes qDP
open Cardinal in
private lemma code:∃ p:(ℕ->ℕ)->Probe×Probe,Function.Surjective p:=by
  have prod {A B:Type} (a : #A<=𝔠) (b : #B<=𝔠) : #(A×B)<=𝔠:=by
    simpa [mk_prod] using mul_le_mul' a b
  have v : #Vec<=𝔠:=calc
    _ <= #(ℕ->ℝ):=mk_le_of_injective DFunLike.coe_injective
    _=_:=by simp [mk_real]
  have r : #Probe<=𝔠:=prod (mk_le_aleph0.trans aleph0_lt_continuum.le)
    (prod v mk_real.le)
  obtain ⟨e⟩ : #(Probe×Probe) <= #(ℕ->ℕ) :=
    (prod r r).trans (by simp)
  exact ⟨_,(Function.leftInverse_invFun e.injective).surjective⟩
variable (c:Book V)
def zoD (p:Probe) (l:Path):V.Sub :=
 (c.flag (vector p.2.1) (relay (compress p.1) l)).cut (std p.2.2)
lemma qPZ (p):Legal (zoD c p):=by unfold zoD;exact λI=>plot_fun λJ r x a=>Plot.app (Plot.app (Plot.app (HX.Obj.Flag.legal_cut J) (legal_auto V J)) (Plot.app (Plot.app (c.legal J) (legal_auto (vector p.2.1) J)) (Transfer.Prog.plot_read _ _ _ (Transfer.Prog.plot_push _ _ (legal_auto (Transfer.Prog.push ((_:(_:PUnit.{1})×Type)×Type) (λρ=>ρ.1.2 ≃ ρ.2) (HEquiv (Lane Keys lanes) (Lane Keys lanes)) (Transfer.Prog.push ((_:PUnit.{1})×Type) (λρ=>Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (λρ=>Type) (GermKit.U.standard Type) Transfer.Prog.empty (Lane Keys lanes)) (Lane Keys lanes)) (relay (compress p.1))) J) ‹Plot x›)))) (legal_auto (std p.2.2) J)
def qJ7 (p q:Probe) (l:Path):G.R :=
 (zoD c p l⊓zoD c q l).dim/V.dim
lemma qPe (p q):Legal (qJ7 c p q):=by
 unfold qJ7;exact λI=>plot_fun λJ r x a=>Plot.app (Scale.legal_div_const (HX.Obj.dim V) J) (Plot.app (Plot.app (HX.Obj.Sub.legal_dim J) (legal_auto V J)) (Plot.app (Plot.app (Plot.app (HX.Obj.Sub.legal_inf J) (legal_auto V J)) (Plot.app (qPZ c p J) ‹Plot x›)) (Plot.app (qPZ c q J) ‹Plot x›)))
lemma qJ9 (pos:0<V.dim) (p q) (l) :
  0 <= qJ7 c p q l/\qJ7 c p q l<=1 :=
 ⟨div_nonneg (HX.Obj.Sub.dim_nonneg _) pos.le,(div_le_one pos).mpr (HX.Obj.Sub.dim_le _)⟩
lemma qpK:compress 1=1:=by (refine (askSt (adB1 start payload) _).use ?_;rintro ⟨_,cap0⟩);exact Window.zpg _
lemma zoZ (l:Path):relay (compress 1) l=l:=by
 rw [qpK];(refine (askSt (adB1 (adB1 (adB1 start (SlackN 690000000)) payload) l) _).use ?_;rintro ⟨⟨⟨_,cap0⟩,cap1⟩,l⟩);rfl
variable {L:Type*} [RankLat L]
structure Panels (action:GateAction L) (cheap:CompleteSublattice L) where
 panel:Probe->L
 dim_pos:0<V.dim
 value (p q):len (panel p⊓panel q)=total L*sts (ravg (qJ7 c p q))
 rotate (g:Gate) (a t):action g (panel (g,a,t))=panel (1,a,t)
 mem (p):panel p∈cheap
abbrev Sensor:=(Arr qcS (((ProdObj (Temp Keys) (((ProdObj Path (fixed ℝ))))))))
def sensor (z:Samples) (p:Probe):Sensor :=
 opack (λi=>ipair (vector p.2.1)
  (ipair (relay (compress p.1) (zfj z i)) (std p.2.2)))
lemma zwX (z:Samples) (p:Probe) (i:qcS) :
  sensor z p i=ipair (vector p.2.1)
   (ipair (relay (compress p.1) (zfj z i)) (std p.2.2)):=by
 unfold sensor
 apply opack_apply
 exact legal_fun λJ _ hi=>(legal_ipair.map (legal_auto (vector p.2.1) J)).app
  ((legal_ipair.map ((qNL.map (legal_auto (compress p.1) J)).app
   ((qNF z).map hi))).app (legal_auto (std p.2.2) J))
lemma zdc (z:Samples) (p:Probe) (i:qcS) :
  model.sub c (sensor z p i)=zoD c p (zfj z i):=by
 rw [zwX,sub]
 simp;rfl
set_option maxHeartbeats 400000 in
lemma panels (s:model.Leaves c L):Nonempty (Panels c s.action s.cheap):=by
 obtain ⟨p,hp⟩:=code
 obtain ⟨z,h⟩:=ztJ (λk=>qJ7 c (p k).1 (p k).2)
   (by intro k;exact λI=>qPe c (p k).1 (p k).2 I) (λk=>qJ9 c s.dim_pos _ _)
 have stat a b:sts (ravg λi=>qJ7 c a b (zfj z i)) =
    sts (ravg (qJ7 c a b)):=by
   obtain ⟨k,hk⟩:=hp (a,b)
   simpa only [hk] using h k
 refine ⟨⟨λa=>s.leaf (sensor z a),s.dim_pos, ?_, ?_,λa=>s.mem _⟩⟩
 · intro a b
   rw [s.length, <- stat]
   simp_rw [zdc]
   have hl:Legal (λi:qcS=>(zoD c a (zfj z i)⊓zoD c b (zfj z i)).dim) :=
    legal_fun λJ _ h=>((HX.Obj.Sub.legal_dim J).app (legal_auto V J)).app
     ((((HX.Obj.Sub.legal_inf J).app (legal_auto V J)).app
      ((qPZ c a).map ((qNF z).map h))).app
       ((qPZ c b).map ((qNF z).map h)))
   rw [zlU V.dim hl]
   rfl
 · intro g a t
   exact s.equivariant g _ _ (λi=>by
    change sensor z _ (move _ i)=sensor z _ i
    rw [zwX,zwX,zoZ,zfk])
end Pod
end RFS
end NumberTheory
end OAI
end
end
end
section
open OAI.NumberTheory.RankCircuits.NSA
open OAI.NumberTheory.RankCircuits.NSA.Pin21
section
open OAI.NumberTheory.RankCircuits.Growth
noncomputable section
namespace OAI.NumberTheory.RFS.Pod
open OAI.NumberTheory.RankCircuits NSA Growth ScaleSeq XTR
open Conjectures.Bsd.SeedC03.HeckeWeil.AR
variable {G:Scale} {κ:HX.Sig G} {C:HX G κ} {V:C.Obj}
 {c:Book V}
variable {L:Type*} [RankLat L] {ρ:GateAction L} {S:CompleteSublattice L}
 (P:Panels c ρ S)
namespace Panels
def Quote (_:Panels c ρ S) (f:Path->G.R) (r:ℝ):Prop :=
 Legal f /\ ∃ x,HasSt (ravg f/V.dim) x/\r=total L*x
variable {P} {f g:Path->G.R} {r s:ℝ}
lemma Quote.add (h:P.Quote f r) (k:P.Quote g s) :
  P.Quote (λi=>f i+g i) (r+s):=by
 obtain ⟨lf,x,h,rfl⟩:=h
 obtain ⟨lg,y,k,rfl⟩:=k
 refine ⟨by exact λI=>plot_fun λJ r x a=>Plot.app (Plot.app (Scale.legal_add J) (Plot.app (lf J) ‹Plot x›)) (Plot.app (lg J) ‹Plot x›),x+y,?_,(mul_add ..).symm⟩
 rw [ravg_add lf lg,add_div];exact h.add k
lemma Quote.sub (h:P.Quote f r) (k:P.Quote g s) :
  P.Quote (λi=>f i - g i) (r-s):=by
 obtain ⟨lf,x,h,rfl⟩:=h
 obtain ⟨lg,y,k,rfl⟩:=k
 refine ⟨by exact λI=>plot_fun λJ r x a=>Plot.app (Plot.app (Scale.legal_sub J) (Plot.app (lf J) ‹Plot x›)) (Plot.app (lg J) ‹Plot x›),x-y,?_,(mul_sub ..).symm⟩
 rw [ravg_sub lf lg,sub_div];exact h.sub k
end Panels
end Pod
end RFS
end NumberTheory
end OAI
end
end
end
end
section
open OAI.NumberTheory.RankCircuits.NSA
open OAI.NumberTheory.RankCircuits.NSA.Pin21
section
open OAI.NumberTheory.RankCircuits.NSA
open OAI.NumberTheory.RankCircuits.NSA.Pin21
section
open OAI.NumberTheory.RankCircuits.Growth
noncomputable section
namespace OAI
namespace NumberTheory
namespace RFS
namespace Pod
open OAI.NumberTheory.RankCircuits NSA Growth ScaleSeq XTR
open Conjectures.Bsd.SeedC03.HeckeWeil.AR
variable {G:Scale} {κ:HX.Sig G} {C:HX G κ} {V:C.Obj}
 {c:Book V}
variable {L:Type*} [RankLat L] {ρ:GateAction L} {S:CompleteSublattice L}
 (P:Panels c ρ S)
namespace Panels
variable {P} {f g:Path->G.R} {r s:ℝ}
lemma Quote.smul (t:ℝ) (h:P.Quote f r) :
  P.Quote (λi=>G.ofReal t*f i) (t*r):=by
 obtain ⟨lf,x,h,rfl⟩:=h
 refine ⟨by exact λI=>plot_fun λJ r x a=>Plot.app (Plot.app (Scale.legal_mul J) (legal_auto (Scale.ofReal G t) J)) (Plot.app (lf J) ‹Plot x›),t*x,?_,mul_left_comm ..⟩
 rw [ravg_mul _ lf,mul_div_assoc];exact (HasSt.ofReal _ _).mul h
lemma Quote.le (h:P.Quote f r) (k:P.Quote g s) (b:∀ i,f i<=g i) :
  r <= s:=by
 obtain ⟨lf,x,h,rfl⟩:=h
 obtain ⟨lg,y,k,rfl⟩:=k
 refine mul_le_mul_of_nonneg_left ((h.le k).mpr ?_) (total_nonneg _)
 have:=div_le_div_of_nonneg_right (ravg_mono lf lg b) P.dim_pos.le
 (apply AlmostLE.of_le;linarith only [this])
lemma Quote.eq (h:P.Quote f r) (k:P.Quote g s) (b:∀ i,f i=g i) :
  r=s :=
 (h.le k λi=>(b i).le).antisymm (k.le h λi=>(b i).ge)
variable (P)
lemma zero:P.Quote (λ _=>0) 0 :=
 ⟨by exact λI=>plot_fun λJ r x a=>legal_auto 0 J,0,by rw [ravg_const,zero_div];exact .zero,by simp⟩
lemma mass:P.Quote (λ _=>V.dim) (total L) :=
 ⟨by exact λI=>plot_fun λJ r x a=>legal_auto (HX.Obj.dim V) J,1,by rw [ravg_const,div_self P.dim_pos.ne'];exact .one,by simp⟩
lemma both (p q) :
  P.Quote (λl=>(zoD c p l⊓zoD c q l).dim)
   (len (P.panel p⊓P.panel q)):=by
 refine ⟨by exact λI=>plot_fun λJ r x a=>Plot.app (Plot.app (HX.Obj.Sub.legal_dim J) (legal_auto V J)) (Plot.app (Plot.app (Plot.app (HX.Obj.Sub.legal_inf J) (legal_auto V J)) (Plot.app (qPZ c p J) ‹Plot x›)) (Plot.app (qPZ c q J) ‹Plot x›)),_,?_,P.value _ _⟩
 rw [zlU _ (by exact λI=>plot_fun λJ r x a=>Plot.app (Plot.app (HX.Obj.Sub.legal_dim J) (legal_auto V J)) (Plot.app (Plot.app (Plot.app (HX.Obj.Sub.legal_inf J) (legal_auto V J)) (Plot.app (qPZ c p J) ‹Plot x›)) (Plot.app (qPZ c q J) ‹Plot x›)))]
 have h:=zlX (by exact λI=>qPe c p q I) (qJ9 c P.dim_pos p q)
 exact has_sts (show (Grow 2 (ravg (qJ7 c p q)) 1) from by (exact Grow.of_nonneg_le h.left h.right))
lemma one (p):P.Quote (λl=>(zoD c p l).dim) (len (P.panel p)):=by
 simpa using P.both p p
end Panels
end OAI.NumberTheory.RFS.Pod
end
end
end
end
noncomputable section
section
open OAI.NumberTheory.RankCircuits.NSA.Pin21
open OAI.NumberTheory.RankCircuits.NSA
open OAI.NumberTheory.RankCircuits.Growth
open OAI.NumberTheory.RankCircuits.Tropic
open OAI.NumberTheory.RankCircuits.Tropic.Steps
namespace OAI.NumberTheory.EllipticRank.Engine
open OAI.NumberTheory.RankCircuits NSA Growth
structure Budget (G:Scale) (s:AlphabetH) where
 source:Tag s->Prop
 sense {a:Target s}:Sensor a->Prop
 pool (k:Tag s) (a:Target s):AddSubgroup (Coef k a)
 closed {k a} {I:NSA.Obj.{0}} [G.Small I] (S:HFinset I) (z:(Arr I (coefs k a))) :
  (∀ i,z i∈pool k a) -> Coef.sum S z∈pool k a
namespace Budget
variable {s:AlphabetH} {a b:Target s}
variable {G:Scale} (B:Budget G s)
def N9 (j:Key s):=B.source j.tag/\G.Mod j.time
lemma qK (f:Socket s) {d} (md:G.Mod d) (j:Key s) :
  B.N9 (j.rename f d)↔B.N9 j:=by
 simp only [N9,Key.tag_rename,Key.time_rename]
 exact and_congr_right λ _ =>
  ⟨λh=>by simpa only [add_sub_cancel_right] using h.sub md,λh=>h.add md⟩
def Fits (t:HFinset (keys s)):=G.Light t /\ ∀ j∈t,B.N9 j
lemma qAT:B.Fits ⊥ := ⟨light_bot,by simp⟩
lemma qBa {t r} (h:B.Fits t) (k:B.Fits r):B.Fits (t⊔r) :=
 ⟨light_sup h.1 k.1,λj m=>(mem_sup.mp m).elim (h.2 j) (k.2 j)⟩
lemma RN {t r} (h:B.Fits t) (l:r<=t):B.Fits r :=
 ⟨light_mono h.1 l,λj m=>h.2 j (l m)⟩
lemma fits_splice {I:NSA.Obj} (t:HFinset I) (f:(Arr I (HFinset (keys s)))) (h:G.Light t)
  (k:∀ i∈t,B.Fits (f i)):B.Fits (splice t f):=by
 refine ⟨light_splice h (λi m=>(k i m).1),λj m => ?_⟩
 obtain ⟨i,mi,mj⟩:=mem_splice.mp m
 exact (k i mi).2 j mj
def Good (x:Expr a) :=
 B.Fits x.support /\ ∀ k t i,x.row k t i∈B.pool _ _
@[simp] theorem good_zero:B.Good (0:Expr a):=by
 simp [Good,B.qAT]
variable {B} {x y:Expr a}
namespace Good
lemma add (hx:B.Good x) (hy:B.Good y):B.Good (x+y) :=
 ⟨B.RN (B.qBa hx.1 hy.1) (x.support_add y),
  λk t i=>by rw [Expr.row_add];exact add_mem (hx.2 ..) (hy.2 ..)⟩
lemma neg (hx:B.Good x):B.Good (-x) :=
 ⟨by rw [Expr.support_neg];exact hx.1,
   λk t i=>by rw [Expr.row_neg];exact neg_mem (hx.2 ..)⟩
lemma sub (hx:B.Good x) (hy:B.Good y):B.Good (x-y):=by
 rw [sub_eq_add_neg];exact hx.add hy.neg
lemma cut (hx:B.Good x) (U):B.Good ((OAI.NumberTheory.EllipticRank.Engine.Op.act (cut U) x)):=by
 refine ⟨B.RN hx.1 (x.support_cut U),λk t i => ?_⟩
 rw [Expr.row_cut]
 split
 · exact hx.2 ..
 · simp
lemma post (hx:B.Good x) (f) {d} (md:G.Mod d):B.Good ((OAI.NumberTheory.EllipticRank.Engine.Op.act (post f d) x)):=by
 refine ⟨⟨light_of_card hx.1.1 (x.card_post _ _),λj m => ?_⟩,λk t i => ?_⟩
 · obtain ⟨u,h,rfl⟩:=(x.mem_post ..).mp m
   exact (B.qK _ md u).mpr (hx.1.2 _ h)
 by_cases h:i∈f.range
 · obtain ⟨_,rfl⟩:=f.mem_range.mp h
   rw [Expr.row_post]
   exact hx.2 ..
 · rw [Expr.row_post_off _ _ _ _ _ _ h]
   exact zero_mem _
lemma peek (hx:B.Good x) (f):B.Good ((OAI.NumberTheory.EllipticRank.Engine.Op.act (peek f) x)):=by
 refine ⟨⟨light_of_card hx.1.1 (x.card_peek _),λj m => ?_⟩,λk t i => ?_⟩
 · exact (B.qK f (d:=0) (by (exact Scale.mod_std _ _)) j).mp (hx.1.2 _ ((x.mem_peek _).mp m))
 · rw [Expr.row_peek]
   exact hx.2 ..
lemma map (hx:B.Good x) (w:WireMap a b)
  (h:∀ k z,z∈B.pool k a->w.mapCoef z∈B.pool k b):B.Good (w.map x) :=
 ⟨B.RN hx.1 (x.support_map w),
  λ _ _ _=>by rw [Expr.row_map];exact h _ _ (hx.2 ..)⟩
end Good
variable (B)
lemma good_sum {I:NSA.Obj.{0}} [G.Small I] (t:HFinset I) (z:(Arr I (exprs a)))
   (h:∀ i,B.Good (z i)):B.Good (Expr.sum t z):=by
 letI:Testable I:=Scale.Small.testable G I
 constructor
 · refine B.RN ?_ (Expr.support_sum t z)
   refine B.fits_splice _ _ inferInstance λi _ => ?_
   rw [opack_apply]
   · exact (h i).1
   · exact λI_1=>plot_fun (α:=λi=>Obj.El I) (β:=λi x=>Obj.El (HFinset (keys s))) λJ r x a_1=>Transfer.Prog.plot_read _ _ _ (Transfer.Prog.plot_push _ _ (legal_auto (Transfer.Prog.push ((_:PUnit.{1})×Alphabet) (λρ=>Alphabet.Target ρ.2) (targets s) (Transfer.Prog.push PUnit.{1} (λρ=>Alphabet) (fixed Alphabet) Transfer.Prog.empty s) a) J) (Plot.app (α:=λi=>Obj.El I) (β:=λi x=>Obj.El (exprs a)) (legal_ieval_const z J) (x:=λi=>x i) ‹Plot (α:=λi=>Obj.El I) (S:=internalSpace Dyn) x›))
 · intro k d j
   rw [Expr.row_sum]
   apply B.closed
   intro i
   rw [opack_apply]
   · exact (h i).2 ..
   · exact λI_1=>plot_fun (α:=λi=>Obj.El I) (β:=λi x=>Coef k a) λJ r x a_1=>Transfer.Prog.plot_read _ _ _ (Transfer.Prog.plot_push _ _ (Transfer.Prog.plot_push _ _ (Transfer.Prog.plot_push _ _ (Transfer.Prog.plot_push _ _ (legal_auto (Transfer.Prog.push ((_:PUnit.{1})×Alphabet) (λρ=>Alphabet.Target ρ.2) (targets s) (Transfer.Prog.push PUnit.{1} (λρ=>Alphabet) (fixed Alphabet) Transfer.Prog.empty s) a) J) (Plot.app (α:=λi=>Obj.El I) (β:=λi x=>Obj.El (exprs a)) (legal_ieval_const z J) (x:=λi=>x i) ‹Plot (α:=λi=>Obj.El I) (S:=internalSpace Dyn) x›)) (legal_auto k J)) (legal_auto d J)) (legal_auto j J))
def Safe (c:Claim s) :=
 B.sense c.sensor/\G.Mod c.offset/\B.Good c.expr
@[simp] theorem V7 (r:Sensor a) (d) (x) :
  B.Safe (see r d x)↔B.sense r/\G.Mod d/\B.Good x :=
 Claim.has_see (P:=λ _ r d x=>B.sense r/\G.Mod d/\B.Good x)
def Ok (g:Guard s) :=
 G.Light g /\ ∀ c∈g,B.Safe c
@[simp] theorem OG:B.Ok ⊥ := ⟨light_bot,by simp⟩
@[simp] theorem zai (c:Claim s):B.Ok {c}↔B.Safe c:=by
 simp [Ok,show G.Light ({c}:Guard s) from inferInstance]
variable {B} {g h:Guard s}
lemma P4 {r:Sensor a} {d} (hr:B.sense r) (md:G.Mod d) (hx:B.Good x) :
  B.Ok {see r d x}:=by
 simpa using And.intro hr (And.intro md hx)
namespace Ok
lemma sup (hg:B.Ok g) (hh:B.Ok h):B.Ok (g⊔h) :=
 ⟨light_sup hg.1 hh.1,λc m=>(mem_sup.mp m).elim (hg.2 c) (hh.2 c)⟩
lemma down (hg:B.Ok g) (l:h<=g):B.Ok h :=
 ⟨light_mono hg.1 l,λc m=>hg.2 c (l m)⟩
lemma load (hg:B.Ok g) (u:Op s)
   (h:∀ a (x:Expr a),B.Good x->B.Good ((OAI.NumberTheory.EllipticRank.Engine.Op.act u x))) :
   B.Ok ((OAI.NumberTheory.EllipticRank.Engine.Op.load u g)):=by
 refine ⟨light_of_card hg.1 ?_,λc m => ?_⟩
 · classical
   (refine (askSt (adB1 (adB1 (adB1 start s) u) g) _).use ?_;rintro ⟨⟨⟨_,s⟩,u⟩,g⟩);exact Finset.card_image_le
 · obtain ⟨c,k,rfl⟩:=u.mem_load.mp m
   obtain ⟨_,_,_,_,rfl⟩:=Claim.form c
   have t:=hg.2 _ k
   rw [V7] at t
   rw [Op.run_see,V7]
   exact ⟨t.1,t.2.1,h _ _ t.2.2⟩
lemma cut (hg:B.Ok g) (U):B.Ok ((OAI.NumberTheory.EllipticRank.Engine.Op.load (cut U) g)) :=
 hg.load _ λ _ _ hx=>hx.cut _
lemma post (hg:B.Ok g) (f) {d} (md:G.Mod d):B.Ok ((OAI.NumberTheory.EllipticRank.Engine.Op.load (post f d) g)) :=
 hg.load _ λ _ _ hx=>hx.post _ md
lemma shift (hg:B.Ok g) {d} (md:G.Mod d):B.Ok (g.shift d):=by
 refine ⟨light_of_card hg.1 ?_,λc m => ?_⟩
 · classical
   (refine (askSt (adB1 (adB1 (adB1 start s) d) g) _).use ?_;rintro ⟨⟨⟨_,s⟩,d⟩,g⟩);exact Finset.card_image_le
 · obtain ⟨c,k,rfl⟩:=(g.mem_shift _).mp m
   obtain ⟨_,_,_,_,rfl⟩:=Claim.form c
   have t:=hg.2 _ k
   rw [V7] at t
   rw [shift_see,V7]
   exact ⟨t.1,t.2.1.add md,t.2.2⟩
lemma move (hg:B.Ok g) (f) {d} (md:G.Mod d):B.Ok (g.move f d) :=
 (hg.post _ md).shift md
end Ok
variable (B)
lemma Oi {I:NSA.Obj} (t:HFinset I) (f:(Arr I (HFinset (claims s))))
  (l:G.Light t) (h:∀ i∈t,B.Ok (f i)):B.Ok (splice t f):=by
 refine ⟨light_splice l (λi m=>(h i m).1),λc m => ?_⟩
 obtain ⟨i,mi,j⟩:=mem_splice.mp m
 exact (h i mi).2 c j
lemma zad {I:NSA.Obj} [G.Small I] (f:(Arr I (HFinset (claims s))))
  (h:∀ i,B.Ok (f i)):B.Ok (gather f):=by
 have:=G.small_hFinite I
 rw [gather_splice]
 exact B.Oi _ _ inferInstance (λi _=>h i)
end Budget
end Engine
end EllipticRank
end NumberTheory
end OAI
end
section
open OAI.NumberTheory.RankCircuits.NSA
open Pin21
namespace OAI.NumberTheory.EllipticRank.Casting.Performance
open OAI.NumberTheory.RankCircuits NSA Growth
open Gate Gems Arrow
open HX Obj
variable (z:Performance) [z.Airy] (m:FQ.Mill z.input)
instance (z:Performance):(no_index z.G).Light z.input.marks:=z.input.marks_light
def MC (x:z.Mark):m.C.Zone z.zcm :=
 m.useOre _ (z.qAL x)
lemma qPc:Legal (z.MC m):=by unfold MC;exact λI=>plot_fun λJ r x a=>Plot.app (Plot.app (Plot.app (FQ.Mill.legal_useOre m J) (legal_auto (zcm z) J)) (Transfer.Prog.plot_read _ _ _ (Transfer.Prog.plot_push _ _ (legal_auto (Transfer.Prog.push PUnit.{1} (λρ=>Production) (fixed Production) Transfer.Prog.empty z.1) J) ‹Plot x›))) (plot_proof λi=>qAL z (x i))
lemma quy (x) :
  (AlmostEq z.G.v (z.rate x) ((z.MC m x).dim.val)):=by
 rw [← z.qZo x];exact m.dim_ingot (z.qAL x)
lemma qID (x) :
  (AlmostLE z.G.v ((m.ht (z.MC m x)).val) (z.cost x)):=by
 rw [← z.qAe x];exact m.ht_ingot (z.qAL x)
abbrev hall:m.C.Obj :=
 ((z.MC m z.full).image (@Knobs.fst z.input.knobs z.padWire z.padWire)).obj
lemma cap (U:m.C.Zone z.padWire) :
  U.dim<=z.G.res z.volume:=by
 rw [← z.zb5];exact m.vol_bound _
set_option maxHeartbeats 365000 in
private lemma qGF :
  (z.hall m).num.dim=z.G.res z.volume:=by
 let U:=z.MC m z.full
 let Y:=U.image (@Knobs.snd z.input.knobs z.padWire z.padWire)
 have vd:U.dim=z.G.res z.volume+z.G.res z.volume:=by
  have:=z.quy m z.full
  rw [zlP] at this
  rw [← Scale.res_add z.quS.2.2.2 z.quS.2.2.2]
  exact (Scale.res_eq this).symm
 refine (z.cap m _).antisymm ?_
 have h:U<=(z.hall m).num.prod Y:=by
  intro t a ha
  exact Zone.mem_prod.mpr ⟨Zone.act_mem_image _ ha,Zone.act_mem_image _ ha⟩
 have h:=Zone.dim_mono h
 erw [vd,Zone.dim_prod] at h
 have l:Y.dim<=z.G.res z.volume:=z.cap m Y
 exact le_of_add_le_add_right (h.trans (add_le_add le_rfl l))
instance:(z.hall m).Whole where
 den:=rfl
 le V:=by
  rw [← sup_eq_left]
  symm
  apply Zone.eq_of_le_of_dim_ge le_sup_left
  rw [qGF];exact z.cap m _
lemma gN :
 (z.hall m).dim=z.G.res z.volume:=(Lucid.dim _).trans (z.qGF m)
lemma qIC :
  m.ht (z.hall m).num=0:=by
 apply (m.ht_isWeight.nonneg _).antisymm'
 apply (m.ht_isWeight.image_le ..).trans
 have:=z.qID m z.full
 rw [cost_full] at this
 apply Scale.R.le_iff.mpr
 rw [Scale.R.val_zero]
 exact this
def line (x:z.Mark):(Du (z.hall m)).Sub :=
 (Du (z.hall m)).subzone (z.MC m x)
lemma legal_line:Legal (z.line m):=by unfold line;exact λI=>plot_fun λJ r x a=>Plot.app (Plot.app (Plot.app (legal_subzone J) (legal_auto (Du (hall z m)) J)) (plot_proof λi=>(λz [Airy z] m=>instWholeProd) z m)) (Plot.app (qPc z m J) ‹Plot x›)
lemma Jr (x) :
 (z.line m x).zone=m.ingot (z.note x):=rfl
lemma Ec (x) :
  (AlmostEq z.G.v (z.rate x) ((z.line m x).dim.val)):=by
 rw [Sub.dim_zone];exact z.quy m x
abbrev booth:m.C.Obj :=
 ((z.hall m).num.image (z.pick 0)).obj
instance:(z.booth m).Whole where
 den:=rfl
 le U:=by
  change U<=(z.hall m).num.image (z.pick 0)
  intro s x hx
  refine Zone.mem_image.mpr ⟨_,Whole.le (z.hall m) _ (Zone.act_mem_image (z.poke 0) hx), ?_⟩
  erw [← act_comp,pick_poke,act_id]
lemma qIA:m.ht (z.booth m).num=0 :=
 le_antisymm ((m.ht_isWeight.image_le ..).trans_eq (z.qIC m)) (m.ht_isWeight.nonneg _)
local instance amod (P:Production) (S:Shape P.frame.g):Module P.frame.g.𝕜 S.Sig:=S.mod
open FQ
private abbrev y8 (P:Production):Shape P.frame.g:=P.Stereo P.shard
private abbrev n9 (P:Production):Shape P.frame.g:=P.Raw P.shard
local instance invPadmod (P:Production):Module P.frame.g.𝕜 (y8 P).Sig:=(y8 P).mod
local instance invRawmod (P:Production):Module P.frame.g.𝕜 (n9 P).Sig:=(n9 P).mod
private def MV (P:Production) (i:P.Pad):GermKit.D :=
 GermKit.D.mk ((y8 P).Hom (n9 P)) (Scenery.pick P.toScenery P.shard i)
private def KJ (P:Production) (W:Shape P.frame.g):(y8 P).Hom W :=
 FQ.Input.want _ (LinearMap.pi λi:P.Pad =>
  FQ.Input.want ((y8 P).Hom (n9 P)) (MV P i).val)
private lemma qKg (P:Production) (W:Shape P.frame.g)
   (h:∃ _:Finite P.Pad,W=Shape.pi (λ _:P.Pad=>n9 P)) :
   ∃ g:W.Hom (y8 P),(KJ P W).comp g=LinearMap.id ∧
    g.comp (KJ P W)=LinearMap.id:=by
 rcases h with ⟨_,rfl⟩
 refine ⟨(P.pack P.shard).symm.toLinearMap,?_⟩
 have pe (i:P.Pad) :
    FQ.Input.want ((y8 P).Hom (n9 P)) (MV P i).val=Scenery.pick P.toScenery P.shard i :=
   FQ.Input.want_self _ _
 simp only [KJ,pe,FQ.Input.want_self]
 constructor
 · apply LinearMap.ext
   exact λx=>(P.pack P.shard).apply_symm_apply x
 · apply LinearMap.ext
   exact λx=>(P.pack P.shard).symm_apply_apply x
open NSA.Tiny NSA.ShelfModel NSA.Transfer in
set_option maxHeartbeats 350000 in
lemma qKr :
  ∃ g,(Knobs.tuple z.pick).comp g=Knobs.id _ ∧
   g.comp (Knobs.tuple z.pick)=Knobs.id _:=by
 let A:=z.padWire
 let B:=z.rawWire
 let U:=z.input.many (λ _:z.Pad=>B)
 let C:=adB1 (adB1 start z.p) U.val
 obtain ⟨j,t,w⟩:=C.ok
 suffices H:∀ {P:Sample->Production} {W:∀ i,Shape (P i).frame.g},
   NSA.Rep j z.p P->NSA.Rep j U.val W →
   ∃ g,(Knobs.tuple z.pick).comp g=Knobs.id _ ∧
    g.comp (Knobs.tuple z.pick)=Knobs.id _ by
  exact H w.1.2 w.2
 intro P W hp hw
 have hf:NSA.Rep j z.input.f (λi=>(P i).frame):=zr (zm zk hp)
 have ha:NSA.Rep j A.val (λi=>y8 (P i)):=zr (zm zk hp)
 have hb:NSA.Rep j B.val (λi=>n9 (P i)):=zr (zm zk hp)
 have hi:NSA.Rep j z.Pad (λi=>(P i).Pad):=zt (zm zk hp)
 have hs:NSA.Rep j z.input.shapes (λi=>Shape (P i).frame.g):=zt (zm zk hf)
 have sk:NSA.Rep j (z.input.skeleton (λ _:z.Pad=>B))
   (λi (_:(P i).Pad)=>n9 (P i)) :=
  opack_rep _ _ _ _ _ _ hi hs (λ _ r _ _=>hb.reidx r)
 have hx:NSA.Rep j (opack (λi=>ibox (z.pick i))) (λi=>MV (P i)):=by
  refine opack_rep _ _ _ _ _ _ hi (rep_std _ GermKit.D) ?_
  intro a r b e
  have hm:NSA.Rep r.stage (z.input.Map A B)
    (λi=>(y8 (P (r i))).Hom (n9 (P (r i)))) :=
   by
    refine zt (Γ:=((ρ:(ρ:(_:Unit)×Frame)×Shape ρ.2.g)×Shape ρ.1.2.g)) (s:=λi=>⟨⟨⟨(),(P (r i)).frame⟩,y8 (P (r i))⟩,n9 (P (r i))⟩) ?_
    exact zm (zm (zm zk (hf.reidx r)) (ha.reidx r)) (hb.reidx r)
  have hg:NSA.Rep r.stage (z.pick a) (λi=>Scenery.pick (P (r i)).toScenery (P (r i)).shard (b i)) :=
   zr (zm (zm zk (hp.reidx r)) e)
  exact rep_ibox hm hg
 have ht:NSA.Rep j (Knobs.tuple z.pick) (λi=>KJ (P i) (W i)) :=
  by
   refine zr (Γ:=((ρ:(ρ:(_:(ρ:(ρ:(_:PUnit.{1})×Frame)×Shape ρ.2.g)×Shape ρ.1.2.g)×Type)×(ρ.2->Shape ρ.1.1.1.2.g))×(ρ.1.2->GermKit.D))) (s:=λi=>⟨⟨⟨⟨⟨⟨(),(P i).frame⟩,y8 (P i)⟩,W i⟩,(P i).Pad⟩,λ _=>n9 (P i)⟩,MV (P i)⟩) ?_
   exact zm (zm (zm (zm (zm (zm zk hf) ha) hw) hi) sk) hx
 have hm:NSA.Rep j (z.input.Map U A) (λi=>(W i).Hom (y8 (P i))) :=
  zt (zm (zm (zm zk hf) hw) ha)
 have he:Tr j (NSA.Transfer.Prog.readProp ((ρ:(ρ:(_:(_:PUnit.{1})×Type)×Frame)×Shape ρ.2.g)×(ρ.1.1.2->Shape ρ.1.2.g)) (λρ=>∃ (x:Finite ρ.1.1.1.2),ρ.1.2=Shape.pi ρ.2) (NSA.Transfer.Prog.push _ (λρ=>ρ.1.1.2->Shape ρ.1.2.g) _ (NSA.Transfer.Prog.push _ (λρ=>Shape ρ.2.g) _ (NSA.Transfer.Prog.push _ (λρ=>Frame) _ (NSA.Transfer.Prog.push _ (λρ=>Type) _ NSA.Transfer.Prog.empty (z.Pad)) (z.input.2)) ((z.input.many (λ _:z.Pad=>B)).1)) (z.input.skeleton (λ _:z.Pad=>B)))) (λi=>∃ _:Finite (P i).Pad,W i=Shape.pi (λ _:(P i).Pad=>n9 (P i))):=by
  exact zq (zm (zm (zm (zm zk hi) hf) hw) sk)
 suffices tr:Tr j (∃ g,(Knobs.tuple z.pick).comp g=Knobs.id _ ∧
   g.comp (Knobs.tuple z.pick)=Knobs.id _)
   (λi=>∃ g:(W i).Hom (y8 (P i)),(KJ (P i) (W i)).comp g=LinearMap.id ∧
    g.comp (KJ (P i) (W i))=LinearMap.id) by
  exact tr.mpr ((he.mp (z.input.packs (λ _:z.Pad=>B))).mono λi u=>qKg _ _ u)
 refine zw hm ?_
 intro g r G hg
 have f:=hf.reidx r
 have a:=ha.reidx r
 have u:=hw.reidx r
 have t':=ht.reidx r
 exact za (ze (zr (zm (zm (zm (zm (zm (zm zk f) u) a) u) t') hg)) (zr (zm (zm zk f) u)))
  (ze (zr (zm (zm (zm (zm (zm (zm zk f) a) u) a) hg) t')) (zr (zm (zm zk f) a)))
abbrev solo (j:z.Pad):(HX.Hom (z.hall m) (z.booth m)):=(z.hall m).byMap _ (z.pick j)
abbrev returnTo (j:z.Pad):(HX.Hom (z.booth m) (z.hall m)):=(z.booth m).byMap _ (z.poke j)
lemma JX (j) {s} (x:(z.booth m).El s) :
  z.solo m j (z.returnTo m j x)=x:=by
 unfold solo returnTo;erw [← Hom.comp_apply, <- byMap_comp,pick_poke]
 exact Hom.id_apply x
lemma qQm:Legal (z.solo m):=by unfold solo;exact λI=>plot_fun λJ r x a=>Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_byMap J) (legal_auto (hall z m) J)) (legal_auto (booth z m) J)) (plot_proof λi=>instWholeHall z m)) (plot_proof λi=>instWholeBooth z m)) (Transfer.Prog.plot_read _ _ _ (Transfer.Prog.plot_push _ _ (legal_auto (Transfer.Prog.push PUnit.{1} (λρ=>Production) (fixed Production) Transfer.Prog.empty z.1) J) ‹Plot x›))
lemma zA9:(Hom.pi (z.solo m)).Bijective:=by
 obtain ⟨g,hg,gh⟩:=z.qKr
 have e:(z.hall m).byMap ((HX.Obj.pi (λ _:z.Pad=>z.booth m))) (Knobs.tuple z.pick) =
   Hom.pi (z.solo m) :=
  Descends.hom_tuple (λi=>(z.hall m).descends (z.booth m) (z.pick i)) (λI=>plot_fun λJ _ _ _=>legal_auto (z.booth m) J) (λI=>plot_fun λJ r x a=>(Transfer.Prog.plot_read  _ _ _ (Transfer.Prog.plot_push _ _ (legal_auto (Transfer.Prog.push PUnit.{1} (λρ=>Production) (fixed Production) Transfer.Prog.empty z.1) J) ‹Plot x›)))
 rw [← e]
 refine Hom.bijective_of_inverse (((HX.Obj.pi (λ _:z.Pad=>z.booth m))).byMap (z.hall m) g) ?_ ?_
 · intro x;erw [← Hom.comp_apply, <- byMap_comp,gh];exact Hom.id_apply x
 · intro x;erw [← Hom.comp_apply, <- byMap_comp,hg];exact Hom.id_apply x
lemma quT:z.G.res z.pad*(z.booth m).dim=(z.hall m).dim:=by
 rw [(z.zA9 m).dim_eq,HX.Obj.dim_pi (λ _:z.Pad=>z.booth m) (λI=>plot_fun λJ _ _ _=>legal_auto (z.booth m) J),Scale.sum_const,card_pad]
lemma zbZ:0<z.G.res z.pad:=z.qW6.posRes z.quS.1
lemma qul:(z.booth m).dim=z.G.res z.width:=by
 apply mul_left_cancel₀ z.zbZ.ne'
 rw [quT,gN,zMv,Scale.res_mul z.qW6 z.qW7]
lemma zA1 (j):(z.solo m j).Surjective:=λ _ _=>⟨_,z.JX m j _⟩
lemma NW (j):(z.returnTo m j).Injective:=by
 intro s x y h
 have:=congrArg (λx=>z.solo m j x) h
 simpa only [JX] using this
end OAI.NumberTheory.EllipticRank.Casting.Performance
end
namespace OAI.NumberTheory.EllipticRank.Engine
open OAI.NumberTheory.RankCircuits NSA Growth
variable {s:AlphabetH} {a b:Target s}
variable {G:Scale} {B:Budget G s}
structure Market (B:Budget G s) where
 cost:Guard s->G.R
 legalCost:Legal (λg (_:B.Ok g)=>cost g)
 cost_empty:cost ⊥ = 0
 mono {g h} (hh:B.Ok h):g<=h->cost g<=cost h
 null {g} (hg:B.Ok g) {a:Target s} {r:Sensor a} (hr:B.sense r)
  {d} (md:G.Mod d):cost (g ⊔ {see r d 0})<=cost g
 diff {g} (hg:B.Ok g) {a:Target s} {r:Sensor a} {d x y}
  (i:see r d x∈g) (j:see r d y∈g):cost (g ⊔ {see r d (x-y)})<=cost g
 earlier {g} (hg:B.Ok g) {a:Target s} {r:Sensor a} {d e x}
  (i:see r d x∈g) (me:G.Mod e) (h:e<=d):cost (g ⊔ {see r e x})<=cost g
 close {a:Target s} {r:Sensor a} (hr:B.sense r) {d} (hd:G.Tiny d)
  {x} (hx:B.Good x):cost {see r 0 x}<=cost {see r d x}
 triangle {g h} (hg:B.Ok g) (hh:B.Ok h) {U} (i:g.On Uᶜ) :
  cost g+cost ((OAI.NumberTheory.EllipticRank.Engine.Op.load (cut U) h))<=cost (g⊔h)
 separate {g h} (hg:B.Ok g) (hh:B.Ok h) {U} (i:g.On U) (j:h.On Uᶜ) :
  cost (g⊔h)=cost g+cost h
 move {g} (hg:B.Ok g) (f) {d} (md:G.Mod d) :
  cost (g.move f d)=cost g
 shear {g} (hg:B.Ok g) {f i:Socket s} (h:f.Apart i)
  {d} (md:G.Mod d) (hd:0<=d) :
  cost ((OAI.NumberTheory.EllipticRank.Engine.Op.load ((1+post i d*peek f)) g))<=cost g ∧
  cost ((OAI.NumberTheory.EllipticRank.Engine.Op.load ((1 - post i d*peek f)) g))<=cost g
open HX
structure Layout (B:Budget G s) (K:Sig G) where
 port:K.Wire->Target s
 eye (A):Sensor (port A)
 sense_eye (A):B.sense (eye A)
 route {A D}:K.Arr A D->WireMap (port A) (port D)
 safe_route {A D} (f:K.Arr A D) {k} (v:Coef k (port A)) :
  v∈B.pool _ _->(route f).mapCoef v∈B.pool _ _
 qPP:Legal port
 qOT:Legal eye
 legal_route:Legal (@route)
 route_id {A k} (v:Coef k (port A)) :
  (route (Knobs.id A)).mapCoef v=v
 route_comp {A D E} (g:K.Arr D E) (f:K.Arr A D) {k} (v:Coef k (port A)) :
  (route (g.comp f)).mapCoef v=(route g).mapCoef ((route f).mapCoef v)
 route_add {A D} (f g:K.Arr A D) {k} (v:Coef k (port A)) :
  (route (f+g)).mapCoef v=(route f).mapCoef v+(route g).mapCoef v
 route_faithful {I:NSA.Obj.{0}} [G.Small I] {W:I->K.Wire}
  (h:Legal W) {k} (v:Coef k (port (Knobs.pi W))) :
  (∀ i,(route (Knobs.eval W i)).mapCoef v=0)->v=0
structure Motor (B:Budget G s) (K:Sig G) extends Market B,Layout B K where
 wire {A D} (f:K.Arr A D) {g} (hg:B.Ok g)
  {x} (i:see (eye A) 0 x∈g) :
  cost (g ⊔ {see (eye D) 0 ((route f).map x)})<=cost g
end Engine
end EllipticRank
end NumberTheory
end OAI
section
open OAI.NumberTheory.RankCircuits.NSA.Pin21
open OAI.NumberTheory.RankCircuits.NSA
namespace OAI.NumberTheory.EllipticRank.Engine
open OAI.NumberTheory.RankCircuits NSA Growth
open HX IPred Classical
variable {I:NSA.Obj} {G:Scale}
def DB {M:Type*} (t:Finset M) (q : ↥t->Prop) :=
 Finset.filter (λj=>∃ h:j∈t,q ⟨j,h⟩) t
private lemma zhS {M:Type*} (t:Finset M) (q : ↥t->Prop) :
 ∀ x∈DB t q,x∈t:=λ _ h=>(Finset.mem_filter.mp h).1
private lemma zhU {M:Type*} (t:Finset M) :
 DB t (λ _=>False) = ∅ := by ext;simp [DB]
private lemma zhT {M:Type*} (t:Finset M) :
 DB t (λ _=>True)=t:=by ext;simp [DB]
def portion (t:HFinset I) (p:IPred (ISub (HFinset.pred t))):HFinset I :=
 (by refine (imB1 (adB1 (adB1 (adB1 start I) t) p) _).pick ?_;exact (λρ=>DB ρ.1.2 ρ.2))
lemma XG (t:HFinset I) (p):portion t p<=t:=by
 (refine (askSt (adB1 (adB1 (adB1 start I) t) p) _).use ?_;rintro ⟨⟨⟨_,I⟩,t⟩,p⟩);exact zhS t p
private lemma zFE {M:Type*} (t:Finset M) (q : ↥t->Prop) (i : ↥t)
  (h:¬q i):i.val∈t/\i.val∉DB t q ∧
   DB t (λk=>k=i\/q k) =
   DB t q ⊔ {i.val}:=by
 unfold DB
 refine ⟨i.2,by simpa [i.2] using h, ?_⟩
 ext j
 by_cases m:j=i.val
 · simp [m,i.2]
 · simp [Subtype.ext_iff,m]
set_option maxHeartbeats 495000 in
lemma Pp (o:Obs G) (t:HFinset I) (ht:o.q.Light t)
   (μ:(r:HFinset I) -> r<=t->G.R)
   (step:∀ r (l:r<=t) i (mi:i∈t) (_:i∉r),
    o.Vanish (μ (r ⊔ {i}) (sup_le l (only_iff.mpr mi)) - μ r l))
   (law:Legal μ:=by assumption):o.Vanish (μ t le_rfl - μ ⊥ bot_le):=by
 let J:=ISub (HFinset.pred t)
 have:G.Small J:=o.small J
 obtain ⟨p,ir,tr,tot⟩:∃ p:(Arr J (IPred J)),(∀ i,i∉p i) ∧
    (∀ i j k,i∈p j->j∈p k->i∈p k) ∧
    (∀ i j,i∉p j->j∉p i->i=j):=by
   unfold J
   (refine (askSt (adB1 (adB1 start I) t) _).use ?_;rintro ⟨⟨_,I⟩,t⟩)
   let J:={i // i∈t}
   let:LinearOrder J:=WellOrderingRel.isWellOrder.linearOrder
   exact ⟨λy x=>x<y,λ _=>lt_irrefl _,λ _ _ _=>lt_trans,
    λ _ _ a b=>le_antisymm (le_of_not_gt b) (le_of_not_gt a)⟩
 have emp:portion t emptyP = ⊥ := by (refine (askSt (adB1 (adB1 start I) t) _).use ?_;rintro ⟨⟨_,I⟩,t⟩);exact zhU t
 have full:portion t fullP=t:=by (refine (askSt (adB1 (adB1 start I) t) _).use ?_;rintro ⟨⟨_,I⟩,t⟩);exact zhT t
 let f (q:IPred J):=μ (portion t q) (XG ..)
 have:Legal f:=by unfold f;exact λI_1=>plot_fun λJ_1 r x a=>Plot.app (Plot.app (law J_1) (Transfer.Prog.plot_read _ _ _ (Transfer.Prog.plot_push _ _ (legal_auto (Transfer.Prog.push ((_:PUnit.{1})×Type _) (λρ=>Finset ρ.2) (HFinset I) (Transfer.Prog.push PUnit.{1} (λρ=>Type _) (GermKit.U.standard (Type _)) Transfer.Prog.empty I) t) J_1) ‹Plot x›))) (plot_proof λi=>XG t (x i))
 have bills (i:J):o.Vanish (f (plus i (p i)) - f (p i)):=by
   let r:=portion t (p i)
   have E:ival i∈t/\ival i∉r ∧
     portion t (plus i (p i))=r ⊔ {ival i}:=by
    unfold r
    unfold J at *
    have hi:=ir i
    generalize p i=q at hi ⊢
    (revert hi;refine (askSt (adB1 (adB1 (adB1 (adB1 start I) t) q) i) _).use ?_;rintro ⟨⟨⟨⟨_,I⟩,t⟩,q⟩,i⟩ hi)
    exact zFE t q i hi
   obtain ⟨mi,n,e⟩:=E
   simpa only [f,e] using step r (XG ..) (ival i) mi n
 have aux (v:IPred J->G.R) (lv:Legal v)
    (h:∀ i:J,(AlmostLE o.q.v ((v (plus i (p i)) - v (p i):G.R)) 0)) :
    (AlmostLE o.q.v ((v fullP - v emptyP:G.R)) 0):=by
   rw [← sum_chain p ir tr tot v (legal_ieval_const p) lv]
   exact Scale.sum_nonpos_thru o.le _ (by exact λI=>plot_fun λJ_1 r x a=>Plot.app (Plot.app (Scale.legal_sub J_1) (Plot.app (lv J_1) (Transfer.Prog.plot_read _ _ _ (Transfer.Prog.plot_push _ _ (Transfer.Prog.plot_push _ _ (legal_auto (Transfer.Prog.push PUnit.{1} (λρ=>Type _) (GermKit.U.standard (Type _)) Transfer.Prog.empty J) J_1) ‹Plot x›) (Plot.app (legal_ieval_const p J_1) ‹Plot x›))))) (Plot.app (lv J_1) (Plot.app (legal_ieval_const p J_1) ‹Plot x›))) h
 have bill_eq (i:J):AlmostEq o.q.v
    (((f (plus i (p i)) - f (p i))/o.unit:G.R).val) 0 :=
   AlmostEq.ofTiny ((o.vanish_iff _).mp (bills i))
 have a:=aux (λj=>f j/o.unit) (by exact λI=>plot_fun λJ_1 r x a=>Plot.app (Scale.legal_div_const o.unit J_1) (Plot.app (this J_1) ‹Plot x›)) (λi=>by rw [← sub_div];exact (bill_eq i).le)
 have b:=aux (λj => - (f j/o.unit)) (by exact λI=>plot_fun λJ_1 r x a=>Plot.app (Scale.legal_neg J_1) (Plot.app (Scale.legal_div_const o.unit J_1) (Plot.app (this J_1) ‹Plot x›)))
   (λi=>by rw [← neg_sub', <- sub_div];simpa only [AlmostLE,Scale.R.val_neg,zero_sub,sub_zero] using (bill_eq i).symm.le)
 rw [← sub_div] at a
 rw [← neg_sub', <- sub_div] at b
 simp only [f,full,emp] at a b
 apply (o.vanish_iff _).mpr
 have q:=AlmostLE.antisymm a (by
   simpa only [AlmostLE,Scale.R.val_neg,sub_zero,zero_sub] using b)
 simpa only [AlmostEq,sub_zero,Scale.Tiny] using q
end Engine
end EllipticRank
end NumberTheory
end OAI
end
section
open OAI.NumberTheory.RankCircuits.NSA.Pin21
namespace OAI.NumberTheory.EllipticRank.Casting
open OAI.NumberTheory.RankCircuits Square NSA Growth ScaleSeq
def pH (p:Hy Production):Hy Scenery:=(by refine (imB1 (adB1 start p) _).pick ?_;exact (λρ=>ρ.2.toScenery))
structure Playhouse where
 p:Hy Production
 size:StageLimits (snapshot (pH p))
 runs (v:View):Runnable (qCW p) v.level logHorizonCore
 width:((by refine (imB1 (adB1 start p) _).pick ?_;exact (λρ=>Gate.Dial.width ρ.2.dial)):Hy ℝ)<=StageSize.rolls
 pad:(by refine (imB1 (adB1 start p) _).pick ?_;exact (λρ=>ρ.2.pad))=EjN 14
 bits:(by refine (imB1 (adB1 start p) _).pick ?_;exact (λρ=>ρ.2.bits))+1=Ejbits 30
 l:(by refine (imB1 (adB1 start p) _).pick ?_;exact (λρ=>ρ.2.dial.I.l))=EjN 15
 L:(by refine (imB1 (adB1 start p) _).pick ?_;exact (λρ=>ρ.2.dial.I.L))=Ej 16
 mill:FQ.Delivery
namespace Playhouse
variable (z:Playhouse) (v:View)
abbrev sound:Soundstage :=
 ⟨snapshot (pH z.p),z.size⟩
abbrev raw:=z.sound.raw v
abbrev finish:=z.sound.finish
abbrev I0:Performance :=
 ⟨z.p,v.level,logHorizonCore,z.runs v⟩
abbrev input:FQ.Input:=(z.I0 v).input
abbrev zoom:FQ.Zoom (z.input .mid) :=
 ⟨View.high.level,(castEj_lt (show 17<50 by decide)).le,(z.input .high).g_large⟩
abbrev fuel:FQ.Yield (z.input v) :=
 z.mill.gives _
abbrev chute :
  FQ.Chute z.zoom (z.fuel .mid).toMill (z.fuel .high).toMill :=
 z.mill.chute _
lemma bounds :
  (z.I0 v).pad=EjN 14/\(z.I0 v).width<=StageSize.rolls :=
 ⟨z.pad,z.width⟩
lemma padMod:v.level.Mod (Ej 14) :=
 Scale.Mod.mono (show (EjS 14).Mod (Ej 14) from (EjS_cmp _).2)
  ((castEj_lt (show 14<17 by decide)).le.trans v.range.1)
instance airy:(z.I0 v).Airy:=by
 constructor
 obtain ⟨a,b⟩:=z.bounds v
 have c:1<=(z.I0 v).width:=by (refine (askSt (adB1 start z.p) _).use ?_;rintro ⟨_,P⟩);exact P.dial.width_ge
 rw [Performance.zMv,a]
 change v.level.Mod _
 have e:(StageSize.rolls:Hy ℝ)<=Ej 17:=by
  have d:=Q_strictMono.monotone (show 500000000<=510000000 by decide)
  rw [← Ej_zero] at d
  exact d.trans (Ej_trigger 17).1
 have d:v.level.Mod (Ej 17) :=
  Scale.Mod.mono (show (EjS 17).Mod (Ej 17) from (EjS_cmp _).2) v.range.1
 exact (padMod v).mul (d.of_between (zero_le_one.trans c) (b.trans e))
lemma coin :
  (z.input v).l=Ej 15/\(z.input v).L=Ej 16:=by
 rw [← EjN_cast 15, <- z.l, <- z.L]
 (refine (askSt (adB1 start z.p) _).use ?_;rintro ⟨_,P⟩);exact ⟨rfl,rfl⟩
end Playhouse
end OAI.NumberTheory.EllipticRank.Casting
end
section
open OAI.NumberTheory.RankCircuits.NSA
open OAI.NumberTheory.RankCircuits.NSA.Pin21
section
open OAI.NumberTheory.RankCircuits.NSA.Pin21
namespace OAI.NumberTheory.RFS.Jets
open OAI.NumberTheory.RankCircuits NSA Pas EC Growth
section
variable (u:Param)
def iB (n:ℕ) (s:ℝ) (i:u.Index):=upDy (n*u.jScale s i)
def nE (n:ℕ) (s:ℝ):=upDy (n*(s*u.L^2))
abbrev Relay (n:ℕ) (s:ℝ) (i:u.Index) :=
 Coord (u.lvl i) (iB u n s i)
abbrev Ks (n:ℕ) (s:ℝ):=∀ i:u.Index,Relay u n s i
variable (n:(fixed ℕ)) (s:ℝ)
abbrev Station (i:u.Index):=HCoord (u.lvl i) (u.j n s i)
abbrev Probe:=HFin (u.k n s)
def Pool:Obj:=(obj (adB1 start n) (λρ=>Ks u ρ.2 s))
open Classical in
instance:HIdx (Pool u n s):=⟨(by refine (imB1 (adB1 start n) _).pick ?_;exact (λρ => @inferInstance (Fintype (Ks u ρ.2 s)) (@Pi.instFintype (Param.Index u) (Relay u ρ.2 s) _ _ (λ(a:Param.Index u) => @instFintypeProd (Grid (Param.lvl u a)) (Fin (iB u ρ.2 s a)) (@Grid.instFintype (Param.lvl u a) (((λhpb0=>(by (exact Param.instNeZeroNatLvl u hpb0))):∀ (a:Param.Index u),NeZero (Param.lvl u a)) a)) _)))),(by refine (imB1 (adB1 start n) _).pick ?_;exact (λρ=>inferInstance))⟩
def Pool.port (i:u.Index):HP (Pool u n s) (Station u n s i) :=
 (by refine (imB1 (adB1 start n) _).pick ?_;exact (λρ=>Port.coord (Relay u ρ.2 s) i))
lemma Pool.zhP {i j:u.Index} (h:i≠j) :
  hpOrth (Pool.port u n s i) (Pool.port u n s j):=by
 (refine (askSt (adB1 start n) _).use ?_;rintro ⟨_,n⟩)
 exact Port.coord_orth _ h
lemma zDG (hn:(Much 2 1 ((n:(fixed ℝ))))) (hs:0<s) (i:u.Index) :
  SmallPort (Station u n s i) n:=by
 exact SmallPort.prod (SmallPort.grid hn (u.lvl_dyadic i)) (u.j_sized hn hs i).small
private def zL (s':Finset u.Index):(fixed ℕ) :=
 (by refine (imB1 (adB1 start n) _).pick ?_;exact (λρ => ∏ i∈s',Nat.card (Relay u ρ.2 s i)))
lemma WV (hn:(Much 2 1 ((n:(fixed ℝ))))) (hs:0<s):SmallPort (Pool u n s) n:=by
  have H (t:Finset u.Index):PowTwo (zL u n s t) ∧
      ∃ k:ℕ,zL u n s t<=n^k:=by
    induction t using Finset.induction with
    | empty =>
      rw [show zL u n s ∅ = 1 by (refine (askSt (adB1 start n) _).use ?_;rintro ⟨_,n⟩);simp]
      exact ⟨PowTwo.std (m:=1) ⟨0,rfl⟩,0,(pow_zero _).ge⟩
    | @insert i t hi ih =>
      rw [show zL u n s (insert i t) =
          hcard (Station u n s i)*zL u n s t by
        (refine (askSt (adB1 start n) _).use ?_;rintro ⟨_,n⟩);exact Finset.prod_insert hi]
      obtain ⟨a,k,hk⟩:=zDG u n s hn hs i
      obtain ⟨b,l,hl⟩:=ih
      refine ⟨a.mul b,k+l, ?_⟩
      (revert hk hl;refine (askSt (adB1 start n) _).use ?_;rintro ⟨_,n⟩ hk hl)
      rw [pow_add]
      exact Nat.mul_le_mul hk hl
  specialize H Finset.univ
  rw [show zL u n s Finset.univ=hcard (Pool u n s) by
    (refine (askSt (adB1 start n) _).use ?_;rintro ⟨_,n⟩);exact (Nat.card_pi ..).symm] at H
  exact ⟨H.1,H.2⟩
instance:Nonempty (Pool u n s):=by
 (refine (askSt (adB1 start n) _).use ?_;rintro ⟨_,n⟩)
 have hj (i:u.Index):NeZero (iB u n s i) :=
  ⟨by
   obtain ⟨⟨k,hk⟩,_⟩:=(upDySpec (n*u.jScale s i)).2
   change iB u n s i=_ at hk
   rw [hk]
   positivity⟩
 infer_instance
end
end OAI.NumberTheory.RFS.Jets
end
end
end
