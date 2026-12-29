import Conjectures.Bsd.ClosureErCabLaunchV1Reserve.D055
section
-- SPDX-License-Identifier: Apache-2.0
-- Selected terms adapted from Yao Xu, cadamcat/tate-shafarevich-finiteness-lean4 at 7f684fc5d47bc2c0db67b59a84d9485c237994bf
-- openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.PF
open OAI.NumberTheory.Transcendence.Tensor
open Real (log exp)
variable {V S A X Y Z K:Type} [Field K] {P:Market V S}
abbrev Toss (I:Type) [Fintype I]:Type:=OAI.finiteSimplex I
variable {I J:Type} [Fintype I] [Fintype J]
namespace Toss
variable (μ:Toss I)
variable {E F:Type*} [AddCommMonoid E] [Module ℝ E] [AddCommMonoid F] [Module ℝ F]
instance:FunLike (Toss I) I ℝ where
 coe μ:=μ.val
 coe_injective:=Subtype.val_injective
theorem total: ∑ i,μ i= 1:=μ.property.2
instance:CompactSpace (Toss I):=
 isCompact_iff_compactSpace.mp (OAI.isCompact_finiteSimplex I)
def avg (f:I→ E):= ∑ i,μ i• f i
lemma avg_congr {f g:I→ E} (h: ∀ i,μ i≠ 0→ f i= g i):
  μ.avg f= μ.avg g:=
 Finset.sum_congr rfl fun i _=> by
  rcases eq_or_ne (μ i) 0 with z|z
  · simp [z]
  rw [h i z]
lemma const (x:E):μ.avg (fun _=> x)= x:=by
 rw [avg,← Finset.sum_smul,μ.total,one_smul]
lemma linear (p:E→ₗ[ℝ] F) (f:I→ E):
 p (μ.avg f)= μ.avg (fun i=> p (f i)):=by simp [avg]
lemma add (f g:I→ E):μ.avg (fun i=> f i+ g i)= μ.avg f+ μ.avg g:=by
 simp [avg,smul_add,Finset.sum_add_distrib]
lemma sub (f g:I→ ℝ):μ.avg (fun i=> f i- g i)= μ.avg f- μ.avg g:=by
 simp [avg,mul_sub,Finset.sum_sub_distrib]
lemma mul (c:ℝ) (f:I→ ℝ):μ.avg (fun i=> c* f i)= c* μ.avg f:=by
 simp only [avg,smul_eq_mul,Finset.mul_sum]
 exact Finset.sum_congr rfl fun _ _=> by (first | linarith | positivity | ring_nf<;> linarith)
lemma nn (i):0≤ μ i:=μ.property.1 i
lemma mono {f g:I→ ℝ} (h: ∀ i,f i≤ g i):μ.avg f≤ μ.avg g:=
 Finset.sum_le_sum fun i _=> mul_le_mul_of_nonneg_left (h i) (μ.nn i)
lemma le {f:I→ ℝ} {c} (h: ∀ i,f i≤ c):μ.avg f≤ c:=
 (μ.mono h).trans_eq (μ.const c)
lemma ge {f:I→ ℝ} {c} (h: ∀ i,c≤ f i):c≤ μ.avg f:=
 (μ.const c).symm.trans_le (μ.mono h)
lemma maximal {f:I→ ℝ} (h: ∀ i,f i≤ μ.avg f) {i} (hi:μ i≠ 0):
  ∀ j,f j≤ f i:=by
 by_contra! bad
 obtain ⟨j,hj⟩:=bad
 have hh:μ.avg f< μ.avg (fun _=> μ.avg f):=
  Finset.sum_lt_sum
   (fun i _=> mul_le_mul_of_nonneg_left (h i) (μ.nn i))
   ⟨i,Finset.mem_univ _,mul_lt_mul_of_pos_left (hj.trans_le (h j)) ((μ.nn i).lt_of_ne hi.symm)⟩
 rw [const] at hh
 exact lt_irrefl _ hh
open scoped Classical
def point (i:I):Toss I:=OAI.finiteSimplex.vertex i
lemma point_avg (i:I) (f:I→ E):(point i).avg f= f i:=by
 classical
 change (∑ j,(Pi.single i (1:ℝ):I→ ℝ) j• f j)= f i
 rw [Finset.sum_eq_single i]
 · simp
 · intro j _ h
   rw [Pi.single_eq_of_ne h,zero_smul]
 · simp
def blend (ν:Toss I) (t:ℝ) (h0:0≤ t) (h1:t≤ 1):Toss I:=
 ⟨fun i=> t* μ i+ (1- t)* ν i,by
   constructor
   · intro i
     exact add_nonneg (mul_nonneg h0 (μ.nn i))
      (mul_nonneg (sub_nonneg.mpr h1) (ν.nn i))
   · rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,μ.total,ν.total]
     ring⟩
lemma blend_avg (ν:Toss I) (t:ℝ) (h0 h1) (f:I→ E):
  (μ.blend ν t h0 h1).avg f= t• μ.avg f+ (1-t)• ν.avg f:=by
 change (∑ i,(t* μ i+ (1-t)* ν i)• f i)= _
 simp only [add_smul,mul_smul,avg,Finset.sum_add_distrib,Finset.smul_sum]
def bind (ν:I→ Toss J):Toss J:=
 ⟨fun j=> μ.avg (fun i=> ν i j),
   fun j=> μ.ge (fun i=> (ν i).nn j),by
    dsimp only [avg]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum,Toss.total,smul_eq_mul,mul_one]⟩
lemma bind_avg (ν:I→ Toss J) (f:J→ E):
  (μ.bind ν).avg f= μ.avg (fun i=> (ν i).avg f):=by
 change (∑ j,(∑ i,μ i* ν i j)• f j)= _
 simp only [avg,Finset.sum_smul,mul_smul,Finset.smul_sum]
 rw [Finset.sum_comm]
def map (g:I→ J):=μ.bind (point∘ g)
lemma map_avg (g:I→ J) (f:J→ E):
  (μ.map g).avg f= μ.avg (fun i=> f (g i)):=by
 simp only [map,bind_avg,Function.comp_apply,point_avg]
end Toss
abbrev Bundle (S K:Type) [Field K]:=Stock (Domestic S K)
structure Game (S K:Type) [Field K] (I:Type) where
 lot:I→ Bundle S K
 nn: ∀ i,0≤ lot i
 score:I→ ℝ
abbrev Ticket (S K:Type) [Field K]:=Bundle S K→ₗ[ℝ] ℝ
def Air.ticket (a:Air K) {k:ℝ} (p:QPrice S a.v a.na k):Ticket S K:=
 (bill (value p)).comp (ship a.embed)
lemma Air.ticket_pack (a:Air K) {k:ℝ} (p:QPrice S a.v a.na k) [Finite X]
  (L:Layout S X) {T:X→ K} (h:T≠ 0) (ht):
  a.ticket p (lot (dpack L h ht))= p.real L (a.σ∘ T):=by
 rw [ticket,LinearMap.comp_apply,ship_lot,bill_lot,embed_pack,value_pack]
namespace Game
def zero (S K:Type) [Field K]:Game S K Unit where
 lot:=fun _=> 0
 nn:=fun _=> le_rfl
 score:=fun _=> 0
variable (G:Game S K I) (H:Game S K J)
def stock (μ:Toss I):=μ.avg G.lot
lemma stock_nn (μ:Toss I):0≤ G.stock μ:=
 Finset.sum_nonneg fun i _=> smul_nonneg (μ.nn i) (G.nn i)
lemma offers:Offers G.stock:=
 Offers.sum (fun i _=> (Offers.const _).smul
  ((continuous_apply i).comp continuous_subtype_val))
lemma score_cont:Continuous fun μ:Toss I=> μ.avg G.score:=
 continuous_finsetSum _ (fun i _=>
  (((continuous_apply i).comp continuous_subtype_val).smul continuous_const))
def reward (p:Ticket S K) (i:I):=p (G.lot i)+ G.score i
lemma reward_avg (p:Ticket S K) (μ:Toss I):
  μ.avg (G.reward p)= p (G.stock μ)+ μ.avg G.score:=by
 rw [stock,Toss.linear,← Toss.add]; rfl
def play (p:Ticket S K):= ⨆ i,G.reward p i
lemma le_play (p:Ticket S K) (i:I):G.reward p i≤ G.play p:=
 le_ciSup (Set.finite_range _).bddAbove i
def winnings (a:Air K) (k:Temp P) (μ:Toss I) (ν:Toss J):ℝ:=
 a.Q k (G.stock μ+ H.stock ν)+ (μ.avg G.score+ ν.avg H.score)
def pot (a:Air K) (k:Temp P):ℝ:=
 ⨆ e:Toss I× Toss J,G.winnings H a k e.1 e.2
def solo (a:Air K) (k:Temp P) (μ:Toss I):=
 a.Q k (G.stock μ)+ μ.avg G.score
lemma winnings_zero (a:Air K) (k:Temp P) (μ:Toss I) (ν:Toss Unit):
  G.winnings (zero S K) a k μ ν= G.solo a k μ:=by
 simp [winnings,solo,stock,zero,Toss.const]
private lemma auction (a:Air K):
   Auction (fun e:Toss I× Toss J=> ship a.embed (G.stock e.1+ H.stock e.2))
    (fun e=> e.1.avg G.score+ e.2.avg H.score):=by
 refine ⟨((G.offers.comp continuous_fst).add (H.offers.comp continuous_snd)).via _,
   fun _=> ship_nn _ (add_nonneg (G.stock_nn _) (H.stock_nn _)),
   (G.score_cont.comp continuous_fst).add (H.score_cont.comp continuous_snd), ?_⟩
 rintro ⟨μ,ν⟩ ⟨u,v⟩ t h0 h1
 refine ⟨(μ.blend u t h0 h1,ν.blend v t h0 h1), ?_, ?_⟩
 · rw [← map_smul,← map_smul,← map_add]
   simp only [stock,Toss.blend_avg,smul_add]
   rw [add_add_add_comm]
 · simp only [Toss.blend_avg,smul_eq_mul]
   (first | linarith | positivity | ring_nf<;> linarith)
section
variable [Nonempty I] [Nonempty J] [Fintype V] [Nonempty V] [Fintype S] [Nonempty S]
variable (a:Air K) (k:Temp P)
lemma winner:
   ∃ (p:QPrice S a.v a.na k) (μ:Toss I) (ν:Toss J),
    (∀ u v,G.winnings H a k u v≤ G.winnings H a k μ ν)∧
    (∀ i,G.reward (a.ticket p) i≤ μ.avg (G.reward (a.ticket p)))∧
    (∀ j,H.reward (a.ticket p) j≤ ν.avg (H.reward (a.ticket p))):=by
 obtain ⟨p,⟨μ,ν⟩,hm,hr⟩:=(a.session k).supports (G.auction H a)
 change QPrice S a.v a.na k at p
 have h (u:Toss I) (v:Toss J):
    u.avg (G.reward (a.ticket p))+ v.avg (H.reward (a.ticket p))≤
     μ.avg (G.reward (a.ticket p))+ ν.avg (H.reward (a.ticket p)):=by
   rw [reward_avg,reward_avg,reward_avg,reward_avg]
   rw [add_add_add_comm]
   conv_rhs=> rw [add_add_add_comm]
   rw [← map_add,← map_add]
   exact hr (u,v)
 refine ⟨p,μ,ν,fun u v=> hm (u,v),fun i=> ?_,fun j=> ?_⟩
 · simpa only [Toss.point_avg,add_le_add_iff_right] using h (.point i) ν
 · simpa only [Toss.point_avg,add_le_add_iff_left] using h μ (.point j)
lemma le_pot (μ:Toss I) (ν:Toss J):
  G.winnings H a k μ ν≤ G.pot H a k:=by
 obtain ⟨_,u,v,h,_⟩:=G.winner H a k
 unfold pot
 apply le_ciSup (f:=fun e:Toss I× Toss J=> G.winnings H a k e.1 e.2) _ (μ,ν)
 exact ⟨_,by rintro _ ⟨_,rfl⟩; exact h ..⟩
lemma pot_attained: ∃ μ ν,G.pot H a k= G.winnings H a k μ ν:=by
 obtain ⟨_,u,v,h,_⟩:=G.winner H a k
 exact ⟨u,v,le_antisymm (ciSup_le fun _=> h ..) (G.le_pot H a k u v)⟩
lemma solo_le (μ:Toss I):G.solo a k μ≤ G.pot (zero S K) a k:=by
 rw [← winnings_zero _ _ _ _ (.point ())]
 exact G.le_pot ..
lemma solo_attained: ∃ μ,G.pot (zero S K) a k= G.solo a k μ:=by
 obtain ⟨μ,ν,h⟩:=G.pot_attained (zero S K) a k
 exact ⟨μ,h.trans (G.winnings_zero ..)⟩
end
def either (b:ℝ):Game S K (I⊕ J) where
 lot:=Sum.elim G.lot H.lot
 nn:=by rintro (i|j); exact G.nn _; exact H.nn _
 score:=Sum.elim (fun i=> G.score i- b) H.score
variable [Nonempty I] [Nonempty J] [Fintype V] [Nonempty V] [Fintype S] [Nonempty S]
lemma difference {J' :Type} [Fintype J'] [Nonempty J'] (H' :Game S K J')
   (a:Air K) (k:Temp P)
   {B:ℝ} (h: ∀ j,bulk (H.lot j)≤ B) (h' : ∀ j,bulk (H'.lot j)≤ B)
   {b:ℝ} (hb:b< G.pot H a k- G.pot H' a k):
   ∃ (p:QPrice S a.v a.na k) (μ:Toss I),
     (∀ u,G.solo a k u≤ G.solo a k μ+ P.spread* B)∧
     (∀ i,G.reward (a.ticket p) i≤ μ.avg (G.reward (a.ticket p)))∧
     b≤ H.play (a.ticket p)- H'.play (a.ticket p):=by
 let M:=H.either H' b
 obtain ⟨p,μ,ν,hm,hr,hν⟩:=G.winner M a k
 refine ⟨p,μ,?_,hr,?_⟩
 · intro u
   have hbnd:bulk (M.stock ν)≤ B:=by
     rw [stock,Toss.linear]
     apply ν.le
     rintro (j|j)
     · exact h j
     · exact h' j
   (simp only [winnings,solo] at*; first | linarith [hm u ν,mul_le_mul_of_nonneg_left hbnd P.spread_pos.le,(a.Q_inc k (G.stock_nn u) (M.stock_nn ν)).1,(a.Q_inc k (G.stock_nn μ) (M.stock_nn ν)).2] | positivity | nlinarith [hm u ν,mul_le_mul_of_nonneg_left hbnd P.spread_pos.le,(a.Q_inc k (G.stock_nn u) (M.stock_nn ν)).1,(a.Q_inc k (G.stock_nn μ) (M.stock_nn ν)).2])
 suffices ∃ j,ν (.inl j)≠ 0 by
   obtain ⟨j,hj⟩:=this
   have hh:H'.play (a.ticket p)≤ M.reward (a.ticket p) (.inl j):=
     ciSup_le (fun i=> ν.maximal hν hj (.inr i))
   dsimp only [M,either,reward,Sum.elim_inl] at hh
   have hj:=H.le_play (a.ticket p) j
   unfold reward at hj
   linarith only [hj,hh]
 by_contra! hz
 let r:=Sum.elim (fun _:J=> Classical.ofNonempty) (id:J'→ J')
 have er:G.winnings H' a k μ (ν.map r)= G.winnings M a k μ ν:=by
   have e1:H'.stock (ν.map r)= M.stock ν:=by
     unfold stock; rw [Toss.map_avg]
     exact ν.avg_congr (by rintro (i|i) hi; exact (hi (hz i)).elim; rfl)
   rw [winnings,winnings,e1,Toss.map_avg]
   congr 2
   exact ν.avg_congr (by rintro (i|i) hi; exact (hi (hz i)).elim; rfl)
 obtain ⟨u,v,eq⟩:=G.pot_attained H a k
 have el:G.winnings M a k u (v.map Sum.inl)= G.winnings H a k u v- b:=by
   simp only [winnings,stock,Toss.map_avg,M,either,Sum.elim_inl,Toss.sub,Toss.const]
   (first | linarith | positivity | ring_nf<;> linarith)
 (first | linarith [G.le_pot H' a k μ (ν.map r),hm u (v.map Sum.inl)] | positivity | nlinarith [G.le_pot H' a k μ (ν.map r),hm u (v.map Sum.inl)])
lemma pot_product [NumberField K] (k:Temp P) (hk:0< k.val)
  (s:Finset (FinPlace K)):
  ∑ _∈ spots s,G.pot H (cold K) P.frozen≤
   ∑ w∈ spots s,G.pot H (warm w) k:=by
 obtain ⟨μ,ν,h⟩:=G.pot_attained H (cold K) P.frozen
 rw [h]
 apply le_trans _ (Finset.sum_le_sum (fun _ _=> G.le_pot H _ k μ ν))
 unfold winnings
 simp only [Finset.sum_add_distrib]
 apply add_le_add _ (le_refl _)
 exact Air.Q_product k hk s (add_nonneg (G.stock_nn _) (H.stock_nn _))
end Game
end OAI.NumberTheory.RankCircuits.PF
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.PF
open OAI.NumberTheory.Transcendence.Tensor
open Real (log exp)
open Filter Topology
variable {S:Scene} {K:Type} [Field K]
open scoped Classical
def line (K:Type) [Field K] {D:Type} (x y:D):Bundle D K:=
 (log 2)⁻¹• lot (dpack (Layout.wire x y Bool) (wire_nz K)
  (by intro i; simp only [wire]; split; exact isIntegral_one; exact isIntegral_zero))
lemma line_nn (K:Type) [Field K] {D:Type} (x y:D):0≤ line K x y:=
 smul_nonneg (by (first | linarith | positivity | ring_nf<;> linarith)) (lot_nn _)
lemma Air.send_line {D:Type} (a:Air K) (x y:D):
  ship a.embed (line K x y)= cable a.L x y:=by
 rw [line,map_smul,ship_lot,embed_pack,cable]
 have h:a.σ∘ wire Bool K= wire Bool a.L:=by
  funext i; simp [wire,apply_ite a.σ]
 congr 3
lemma Air.line {D:Type} (a:Air K) {k:ℝ} (p:QPrice D a.v a.na k) (x y:D):
  a.ticket p (PF.line K x y)= p.dist x y:=by
 rw [ticket,LinearMap.comp_apply,send_line,value_cable]
lemma name_cable {D D' :Type} (f:D→ D') (x y):
  ship (name f) (cable K x y)= cable K (f x) (f y):=by
 rw [cable,map_smul,ship_lot,name_pack,cable]
 simp [Layout.wire]
namespace Chart
variable (C:Chart S)
inductive Node where
 | start | stop | core (x:C.H)
 deriving Fintype
def posn:C.Node→ ℝ
 | .start=> 0
 | .stop=> C.A
 | .core x=> x.val+ C.R
def pin:C.Node→ C.Site
 | .start=> .inl C.L
 | .stop=> .inl C.U
 | .core x=> .inr x
abbrev Edge:=C.V× C.V
inductive Move where
 | stay
 | plus (e:C.Edge)
 | minus (e:C.Edge)
 | path (x y:C.Node)
 deriving Fintype
instance:Nonempty C.Move:=⟨.stay⟩
def reaches (x y:C.Node):ℝ:=
 if (x= .stop↔ y= .stop) then 0 else 1
lemma reaches_bounds (x y):0≤ C.reaches x y∧ C.reaches x y≤ 1:=by
 rw [reaches]
 split<;> constructor<;> (first | linarith | positivity | ring_nf<;> linarith)
def anchor:C.Edge:=(C.L,C.U)
section
variable (K)
def lineV (e:C.Edge):Bundle C.Site K:=line K (.inl e.1) (.inl e.2)
def base:Bundle C.Site K:= ∑ e,C.lineV K e
def wires:C.Move→ Bundle C.Site K
 | .stay=> C.base K
 | .plus e=> C.base K+ C.lineV K e
 | .minus e=> C.base K- C.lineV K e
 | .path x y=>
  C.base K- C.reaches x y• C.lineV K C.anchor+ line K (C.pin x) (C.pin y)
lemma wires_nn (m):0≤ C.wires K m:=by
 have h (e):0≤ C.lineV K e:=line_nn _ _ _
 have one (e):C.lineV K e≤ C.base K:=
  Finset.single_le_sum (fun i _=> h i) (Finset.mem_univ e)
 have base:0≤ C.base K:=Finset.sum_nonneg fun i _=> h i
 cases m with
 | stay=> exact base
 | plus=> exact add_nonneg base (h _)
 | minus=> exact sub_nonneg.mpr (one _)
 | path x y=>
  exact add_nonneg (sub_nonneg.mpr
   ((smul_le_of_le_one_left (h _) (C.reaches_bounds x y).2).trans (one _))) (line_nn _ _ _)
end
def score (η:ℝ):C.Move→ ℝ
 | .stay=> 0
 | .plus e=> -C.d e.1 e.2- C.ε
 | .minus e=> C.d e.1 e.2- C.ε
 | .path x y=> C.A* C.reaches x y- |C.posn x- C.posn y| - η
def reservoir (K:Type) [Field K] (η:ℝ):Game C.Site K C.Move:=
 ⟨C.wires K,C.wires_nn K,C.score η⟩
structure Sound (d:C.Site→ C.Site→ ℝ) (η:ℝ):Prop where
 visible (x y:C.V): |d (.inl x) (.inl y)- C.d x y| ≤ C.ε
 core (x y:C.H): |d (.inr x) (.inr y)- abs (x.val- y.val)| ≤ 2*η
 left (x:C.H):d (.inl C.L) (.inr x)≤ x.val+ C.R+ η
 right (x:C.H):
  d (.inr x) (.inl C.U)≤ d (.inl C.L) (.inl C.U)- (x.val+C.R)+ η
lemma core_range (x:C.H):0< x.val+ C.R∧ x.val+ C.R< C.A:=by
 unfold A; constructor<;> linarith only [C.lo x,C.hi x,C.small]
lemma sound (a:Air K) {k:ℝ} (p:QPrice C.Site a.v a.na k) {η:ℝ} (hη:0≤ η)
   (h: ∀ m,(C.reservoir K η).reward (a.ticket p) m≤
     (C.reservoir K η).reward (a.ticket p) .stay):
   C.Sound p.dist η:=by
 simp only [Game.reward,reservoir] at h
 have path (x y):=h (.path x y)
 simp only [wires,score,map_add,map_sub,map_smul,lineV,Air.line,
   anchor,smul_eq_mul] at path
 have left (x:C.H):p.dist (.inl C.L) (.inr x)≤ x.val+ C.R+ η:=by
   have:=path .start (.core x)
   simp [reaches,pin,posn] at this
   rw [abs_of_nonpos (show-C.R+ -x.val≤ 0 by linarith only [(C.core_range x).1])] at this
   linarith only [this]
 have right (x:C.H):
     p.dist (.inr x) (.inl C.U)≤ p.dist (.inl C.L) (.inl C.U)- (x.val+C.R)+ η:=by
   have:=path (.core x) .stop
   simp [reaches,pin,posn] at this
   rw [abs_of_nonpos (show x.val+ C.R- C.A≤ 0 by linarith only [(C.core_range x).2])] at this
   linarith only [this]
 refine ⟨?_,?_,left,right⟩
 · intro x y
   have lo:=h (.minus (x,y))
   have hi:=h (.plus (x,y))
   simp only [wires,score,map_add,map_sub,lineV,Air.line] at lo hi
   rw [abs_le]; constructor<;> linarith only [lo,hi]
 · have low (x y:C.H):y.val- x.val≤ p.dist (.inr x) (.inr y)+ 2*η:=by
     (first | linarith [p.dist_triangle (.inl C.L) (.inr x) (.inl C.U),p.dist_triangle (.inr x) (.inr y) (.inl C.U),left x,right y] | positivity | nlinarith [p.dist_triangle (.inl C.L) (.inr x) (.inl C.U),p.dist_triangle (.inr x) (.inr y) (.inl C.U),left x,right y])
   intro x y
   have hi:=path (.core x) (.core y)
   simp [reaches,pin,posn] at hi
   rw [abs_le]
   constructor
   · rw [neg_le_sub_iff_le_add']
     rw [abs_le]; constructor<;> linarith only [low x y,low y x,p.dist_comm (.inr x) (.inr y)]
   · linarith only [hi,hη]
def dark:C.Move→ ℝ
 | .path .. => 1
 | _=> 0
lemma dark_nn (m):0≤ C.dark m:=by cases m<;> simp [dark]
def lit:C.Move→ ℝ
 | .plus .. | .minus .. => 1
 | _=> 0
lemma lit_nn (m):0≤ C.lit m:=by cases m<;> simp [lit]
lemma stay_live (μ:Toss C.Move) (h:μ.avg C.dark+ μ.avg C.lit< 1):
  μ .stay≠ 0:=by
 intro hz
 rw [← Toss.add] at h
 have eq:=μ.avg_congr (f:=fun m=> C.dark m+ C.lit m) (g:=fun _=> 1)
  (by intro m hm; cases m; contradiction; all_goals simp [dark,lit])
 rw [eq,Toss.const] at h
 exact lt_irrefl _ h
section light
variable [NumberField K]
def baseline:ℝ:= ∑ e:C.Edge,C.d e.1 e.2
lemma stay_value (η:ℝ):
  C.baseline- C.ε/100≤
   (C.reservoir K η).solo (cold K) C.P.frozen (.point .stay):=by
 simp only [Game.solo,reservoir,Game.stock,Toss.point_avg,score,add_zero,Air.Q,wires,
  base,map_sum,lineV,Air.send_line]
 have h:=C.calibrated.lower
 simp only [net,C.inc,Pi.one_apply,one_smul] at h
 exact h
private def rates:C.Move→ C.Edge→ ℝ
 | .plus i=> fun e=> 1+ (if i= e then 1 else 0)
 | .minus i=> fun e=> 1- (if i= e then 1 else 0)
 | _=> fun _=> 1
lemma light_value (η:ℝ) (μ:Toss C.Move) (h:μ.avg C.dark= 0):
  (C.reservoir K η).solo (cold K) C.P.frozen μ+ C.ε* μ.avg C.lit≤
   C.baseline+ C.ε/100:=by
 have clear (m) (hm:μ m≠ 0):C.dark m= 0:=by
  have z:=(Finset.sum_eq_zero_iff_of_nonneg
   (fun i _=> smul_nonneg (μ.nn i) (C.dark_nn i))).mp h m (Finset.mem_univ _)
  exact (mul_eq_zero.mp z).resolve_left hm
 let y e:=μ.avg (fun m=> C.rates m e)
 have hr m e:0≤ C.rates m e∧ C.rates m e≤ 2:=by
  cases m<;> dsimp [rates]<;> (try split_ifs)<;> constructor<;> (first | linarith | positivity | ring_nf<;> linarith)
 have upper:=C.calibrated.upper y
  (fun e=> μ.ge fun _=> (hr ..).1)
  (fun e=> μ.le fun _=> (hr ..).2)
 have stock:μ.avg (C.wires K)= ∑ e,y e• C.lineV K e:=by
  have:=μ.avg_congr (f:=C.wires K)
   (g:=fun m=> ∑ e,C.rates m e• C.lineV K e)
   (by
    intro m hm
    have hm:=clear m hm
    cases m<;> simp [wires,rates,base,add_smul,sub_smul,ite_smul,
     Finset.sum_add_distrib,Finset.sum_sub_distrib,dark] at hm ⊢)
  rw [this]
  simp only [y,Toss.avg,Finset.sum_smul,Finset.smul_sum,smul_eq_mul,mul_smul]
  rw [Finset.sum_comm]
 have s:=μ.avg_congr (f:=C.score η) (g:=fun m=>
   C.baseline- C.ε* C.lit m- ∑ e,C.rates m e* C.d e.1 e.2)
   (by
    intro m hm
    have hm:=clear m hm
    cases m<;> simp [score,rates,baseline,lit,add_mul,sub_mul,ite_mul,
     Finset.sum_add_distrib,Finset.sum_sub_distrib,dark] at hm ⊢
    (first | linarith | positivity | ring_nf<;> linarith))
 have split:
   μ.avg (fun m=> ∑ e,C.rates m e* C.d e.1 e.2)= ∑ e,y e* C.d e.1 e.2:=by
  simp only [y,Toss.avg,smul_eq_mul,Finset.mul_sum,Finset.sum_mul,mul_assoc]
  rw [Finset.sum_comm]
 rw [Toss.sub,Toss.sub,Toss.const,Toss.mul,split] at s
 simp only [Game.solo,Game.stock,reservoir,Air.Q,s,stock,map_sum,map_smul,lineV,Air.send_line]
 change C.P.cold.Q (net ℂ (@Sum.inl C.V C.H) y)+ _+ _≤ _
 rw [← C.inc]
 (first | linarith | positivity | ring_nf<;> linarith)
end light
def lengthMove:C.Move→ ℝ
 | .path x y=> |C.posn x- C.posn y|
 | _=> 0
def touch:C.Move→ ℝ
 | .path x y=> C.reaches x y
 | _=> 0
def crosses (r:ℝ) (x y:C.Node):ℝ:=
 if (C.posn x< r↔ C.posn y< r) then 0 else 1
def cross (r:ℝ):C.Move→ ℝ
 | .path x y=> C.crosses r x y
 | _=> 0
lemma cross_top:C.cross C.A= C.touch:=by
 have p x:C.posn x< C.A↔ x≠ .stop:=by
  cases x with
  | core x=> simp [posn,(C.core_range x).2]
  | stop=> simp [posn]
  | start=> simp [posn,C.Apos]
 funext m; cases m<;> simp [cross,touch,crosses,reaches,p,not_iff_not]
section
open MeasureTheory Set
lemma crossIntegral (m:C.Move):
  IntegrableOn (fun r=> C.cross r m) (Ioc 0 C.A)∧
  (∫ r in Ioc 0 C.A,C.cross r m)= C.lengthMove m:=by
 cases m<;> try solve | simp [cross,lengthMove]
 case path x y=>
  have bounds (z:C.Node):C.posn z∈ Icc 0 C.A:=by
    cases z with
    | core v=> exact ⟨(C.core_range v).1.le,(C.core_range v).2.le⟩
    | start=> exact ⟨le_rfl,C.Apos.le⟩
    | stop=> exact ⟨C.Apos.le,le_rfl⟩
  let s:=Ioc (min (C.posn x) (C.posn y)) (max (C.posn x) (C.posn y))
  have sub:s⊆ Ioc 0 C.A:=Ioc_subset_Ioc (le_min (bounds x).1 (bounds y).1)
    (max_le (bounds x).2 (bounds y).2)
  have e:(fun r=> C.cross r (.path x y))= s.indicator (fun _=> 1):=by
    funext r
    simp only [cross,crosses,s,indicator,mem_Ioc]
    grind
  rw [e]
  refine ⟨(integrable_const _).indicator measurableSet_Ioc,?_⟩
  rw [setIntegral_indicator measurableSet_Ioc,inter_eq_self_of_subset_right sub,setIntegral_const]
  simp [s,lengthMove]
  rcases le_total (C.posn x) (C.posn y) with h | h
  · rw [max_eq_right h,min_eq_left h,abs_of_nonpos (by linarith)]
    (first | linarith | positivity | ring_nf<;> linarith)
  rw [max_eq_left h,min_eq_right h,abs_of_nonneg (by linarith)]
lemma cut (μ:Toss C.Move):
   ∃ r∈ Ioc 0 C.A,
    C.A* μ.avg (C.cross r)≤ μ.avg C.lengthMove∧
    μ.avg (C.cross r)≤ μ.avg C.touch:=by
 by_cases h:C.A* μ.avg C.touch≤ μ.avg C.lengthMove
 · exact ⟨C.A,⟨C.Apos,le_rfl⟩,by rw [cross_top]; exact h,by rw [cross_top]⟩
 have hi (m):Integrable (fun r=> μ m• C.cross r m) (volume.restrict (Ioc 0 C.A)):=
   (C.crossIntegral m).1.const_mul _
 have ht:IntegrableOn (fun r=> μ.avg (C.cross r)) (Ioc 0 C.A):=
   integrable_finsetSum _ (fun i _=> hi i)
 have he:(∫ r in Ioc 0 C.A,μ.avg (C.cross r))= μ.avg C.lengthMove:=by
   unfold Toss.avg
   rw [integral_finsetSum _ (fun i _=> hi i)]
   exact Finset.sum_congr rfl fun i _=> by rw [integral_smul,(C.crossIntegral i).2]
 obtain ⟨r,hr,b⟩:=exists_le_setAverage (by simp [C.Apos]) (by simp) ht
 rw [setAverage_eq,he] at b
 simp [C.Apos.le] at b
 have u:=(le_inv_mul_iff₀ C.Apos).mp b
 exact ⟨r,hr,u,(le_of_mul_le_mul_left (u.trans (not_le.mp h).le) C.Apos)⟩
end
def foldSite (r:ℝ):C.Site→ C.Site
 | .inl x=> .inl x
 | .inr x=> if C.posn (.core x)< r then .inl C.L else .inl C.U
lemma fold_pin {r} (h:r∈ Set.Ioc 0 C.A) (x:C.Node):
  C.foldSite r (C.pin x)=
   if C.posn x< r then .inl C.L else .inl C.U:=by
 cases x<;> simp [foldSite,pin,posn,h.1,not_lt.mpr h.2]
abbrev ColdPrice:=QPrice C.Site (OAI.NumberTheory.ExtendedRiemannHypothesis.trivAV ℂ) true 0
lemma dist_fold (p:C.ColdPrice) {r} (h:r∈ Set.Ioc 0 C.A) (x y:C.Node):
  p.dist (C.foldSite r (C.pin x)) (C.foldSite r (C.pin y))=
   C.crosses r x y* p.dist (.inl C.L) (.inl C.U):=by
 have hp z:p.dist z z= 0:=by simp [p.dist_eq,p.width_singleton_na]
 rw [fold_pin _ h,fold_pin _ h]
 by_cases hx:C.posn x< r<;> by_cases hy:C.posn y< r<;>
  simp [hx,hy,crosses,hp]
 exact p.dist_comm ..
section
variable (t:unitInterval)
def relay:C.Move→ Toss C.Move
 | .path .. => (Toss.point (.minus C.anchor)).blend (.point .stay) t t.prop.1 t.prop.2
 | m=> .point m
lemma relay_dark (m):(C.relay t m).avg C.dark= 0:=by
 cases m<;> simp [relay,Toss.blend_avg,Toss.point_avg,dark]
lemma relay_lit (m):C.lit m≤ (C.relay t m).avg C.lit:=by
 cases m<;> simp [relay,Toss.blend_avg,Toss.point_avg,lit]
 exact t.prop.1
lemma relay_score (m) (η):
  (C.relay t m).avg (C.score η)=
   C.score η m+ C.lengthMove m+ η* C.dark m- C.A* (C.touch m- t.val* C.dark m):=by
 cases m<;> simp [relay,Toss.blend_avg,Toss.point_avg,lengthMove,score,touch,dark,anchor,length]
 unfold A; ring
variable [NumberField K]
def cool:Bundle C.Site K→ₗ[ℝ] Stock (Goods C.Site ℂ):=ship (cold K).embed
lemma cool_line (x y):C.cool (line K x y)= cable ℂ x y:=
 (cold K).send_line ..
lemma fold_lineV (r e):
  ship (PF.name (C.foldSite r)) (C.cool (C.lineV K e))= C.cool (C.lineV K e):=by
 rw [lineV,cool_line,name_cable]; rfl
lemma fold_base (r):
  ship (PF.name (C.foldSite r)) (C.cool (C.base K))= C.cool (C.base K):=by
 simp only [base,map_sum,fold_lineV]
lemma relay_bill (p:C.ColdPrice) {r} (h:r∈ Set.Ioc 0 C.A) (m):
  bill (value p) (ship (PF.name (C.foldSite r)) (C.cool (C.wires K m)))=
   bill (value p) (C.cool ((C.relay t m).avg (C.wires K)))+
    p.dist (.inl C.L) (.inl C.U)* (C.cross r m- C.touch m+ t.val* C.dark m):=by
 cases m<;> simp only [relay,Toss.blend_avg,Toss.point_avg,wires,map_add,map_smul,map_sub,
  fold_lineV,fold_base,touch,cross,dark,smul_eq_mul,mul_zero,add_zero,sub_zero]
 simp only [lineV,cool_line,name_cable,value_cable,dist_fold _ p h,anchor]
 (first | linarith | positivity | ring_nf<;> linarith)
lemma relay_stock (μ:Toss C.Move) {r} (h:r∈ Set.Ioc 0 C.A)
  (ht:t.val* μ.avg C.dark= μ.avg C.touch- μ.avg (C.cross r)):
  (cold K).Q C.P.frozen (μ.avg (C.wires K))≤
   (cold K).Q C.P.frozen ((μ.bind (C.relay t)).avg (C.wires K)):=by
 have nn (ν:Toss C.Move):0≤ C.cool (ν.avg (C.wires K)):=
  ship_nn _ ((C.reservoir K 0).stock_nn ν)
 have map:C.foldSite r∘ C.P.inc= C.P.inc:=by rw [C.inc]; rfl
 refine (C.P.cold.Q_collapse (nn μ) _ map).trans
  (C.P.cold.mono (ship_nn _ (nn μ)) (nn (μ.bind (C.relay t))) ?_)
 intro p
 change C.ColdPrice at p
 change bill (value p) (ship _ (C.cool (μ.avg _)))≤
  bill (value p) (C.cool ((μ.bind _).avg (C.wires K)))
 rw [Toss.linear,Toss.linear,Toss.linear]
 simp_rw [relay_bill _ t p h]
 rw [Toss.add,Toss.mul,Toss.add,Toss.sub,Toss.mul,ht]
 rw [sub_add_sub_cancel ..,sub_self,mul_zero,add_zero,Toss.bind_avg,← Toss.linear,← Toss.linear]
end
variable [NumberField K]
lemma surface (μ:Toss C.Move) (η:ℝ):
   ∃ ν:Toss C.Move,ν.avg C.dark= 0∧ μ.avg C.lit≤ ν.avg C.lit∧
     (C.reservoir K η).solo (cold K) C.P.frozen μ+ η* μ.avg C.dark≤
       (C.reservoir K η).solo (cold K) C.P.frozen ν:=by
 obtain ⟨r,h,hlo,hhi⟩:=C.cut μ
 have cr:0≤ μ.avg (C.cross r):=by
   apply μ.ge
   intro m; cases m<;> simp [cross,crosses]
   split<;> (first | linarith | positivity | ring_nf<;> linarith)
 have toc:μ.avg C.touch≤ μ.avg C.dark:=by
   apply μ.mono
   intro m; cases m<;> simp [touch,dark]
   exact (C.reaches_bounds ..).2
 obtain ⟨t,ht⟩: ∃ t:unitInterval,
     t.val* μ.avg C.dark= μ.avg C.touch- μ.avg (C.cross r):=by
   rcases le_or_gt (μ.avg C.dark) 0 with e|e
   · exact ⟨0,by change 0* _= _; (first | linarith | positivity | ring_nf<;> linarith)⟩
   exact ⟨⟨(_- _)/ μ.avg C.dark,
     ⟨div_nonneg (sub_nonneg.mpr hhi) e.le,(div_le_one e).mpr (by linarith only [cr,toc])⟩⟩,
     div_mul_cancel₀ _ e.ne'⟩
 refine ⟨μ.bind (C.relay t), ?_,?_,?_⟩
 · simp only [Toss.bind_avg,relay_dark,Toss.const]
 · rw [Toss.bind_avg]
   exact μ.mono (C.relay_lit t)
 · dsimp only [Game.solo,Game.stock,reservoir]
   rw [add_assoc]
   apply add_le_add (C.relay_stock _ _ h ht)
   simp only [Toss.bind_avg,relay_score,Toss.sub,Toss.add,Toss.mul,ht]
   (first | linarith | positivity | ring_nf<;> linarith)
lemma interior (μ:Toss C.Move) {η} (hη:0< η) (hle:η≤ C.ε)
  (h: ∀ ν,(C.reservoir K η).solo (cold K) C.P.frozen ν≤
   (C.reservoir K η).solo (cold K) C.P.frozen μ+ η/10):
  μ .stay≠ 0:=by
 obtain ⟨ν,hd,hl,hs⟩:=C.surface (K:=K) μ η
 have hn:0≤ μ.avg C.dark:=μ.ge C.dark_nn
 have h1:μ.avg C.dark< 1/2:=by (first | linarith [h ν] | positivity | nlinarith [h ν])
 have h2:μ.avg C.lit< 1/2:=by
  (first | linarith [C.light_value (K:=K) η ν hd,h (.point .stay),C.stay_value (K:=K) η] | positivity | nlinarith [C.light_value (K:=K) η ν hd,h (.point .stay),C.stay_value (K:=K) η])
 exact C.stay_live μ (by (first | linarith | positivity | ring_nf<;> linarith))
end Chart
end OAI.NumberTheory.RankCircuits.PF
end
end
end
section
-- SPDX-License-Identifier: Apache-2.0
-- openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2
-- Selected terms adapted from Yao Xu,cadamcat/tate-shafarevich-finiteness-lean4 at 7f684fc5d47bc2c0db67b59a84d9485c237994bf
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA
open ShelfModel Transfer Transfer.Prog
universe u v
variable {j b:Stage} {p:Prop} {G:Type u} {A:G→Type v} {I:Obj.{v}} {e:Prog.Env G}
variable {s:Sample→G} {y: ∀ i,A (s i)} {x:I} {f: ∀ t,A t}
private abbrev zm82:= @models_empty j
private abbrev zp82:= @models_push j G A I e x s y
private abbrev zt82:= @rep_readType j G A e s
private abbrev zf82:= @Prog.fits j G A f e I s
private abbrev zd82 (w:I) (a:Sample→Type v):= @discharge j b p I w a
private abbrev zx82 (w:I) (a:Type v):= @dischargeFixed j b p I w a
private abbrev zb82:=doneBase j p
private abbrev zc82:=doneClose b p
private abbrev zs82 {C:Type u}:= @rep_std j C
private abbrev zi82 {C:Sample→Type v} {w: ∀ i,C i}:= @Rep.reidx j I C x w
private abbrev zu82 (u:Prog.Env G) (F:G→Type v) {J:Obj.{v}} (w:J):=Prog.push G F J u w
private abbrev za82 (u:Prog.Env G) (P:G→Prop) {p:Prop} (h:p):=Prog.assumeProof G P p u h
private abbrev zv82 (u:Prog.Env G) (A:G→Type v) (f: ∀ t,A t) (I:Obj.{v})
 (h:Prog.Fits G A f u I):=Prog.read G A f u I h
end
open OAI_S2Pin.NumberTheory.RankCircuits.Growth renaming AlmostEq → Eq82, Much → Much82
open OAI.NumberTheory.RankCircuits.NSA renaming fixed → F82
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square
open NSA Growth HX Obj Dense
namespace Params
lemma Live.offstage {z:Params} {s} (hs:z.Live s):z.Extra s:=by
 have f:=K36.cap (K36.same z.slotCap) z.gaps_slotCap.2.2 (zero_lt_one.trans z.gaps_floorWide.1)
 have b:=K36.cap (K36.same z.floorWide) z.ledge_gaps.2.1 z.basic.v_pos
 have d:=(f.trans b).le
 have u:=K36.cap (K36.same z.basic.v) z.loft_gaps.2.1 (zero_lt_one.trans z.loft_gaps.1)
 have c:=K36.cap (K36.same z.basic.v) z.gaps_basic.2 z.gaps.2.2.1
 have l:=(one_lt_two.trans_le z.basic.two_le).trans c
 exact ⟨hs.2.2.trans (d.trans u.le),hs.2.1.trans (d.trans (c.le.trans (by nlinarith only[l]))),hs.1⟩
lemma Extra.ports {z:Params} {s} (hs:z.Extra s):s.mu+1≤z.ports:=by
 have h:s.mu≤ z.loft:=(mul_le_of_le_one_right s.t_pos.le s.ell_lt.le).trans hs.1
 exact le_trans (by nlinarith only[h,z.loft_gaps.1]) z.ports_bounds.1
end Params
variable {z:Plates true} {s t:Slot} {x y:(F82 ℝ)} {m:Marquee z} {U:(z.V 1).Sub}
namespace Marquee
include m in
lemma matinee (hs:z.Extra s):z.Width s.mu:=by
 exact ⟨s.mu_pos.le,B35.down m.stage.2 s.mu_pos.le ((le_add_of_nonneg_right zero_le_one).trans hs.ports)⟩
include m in
lemma session (hs:z.Extra s):z.Pass s.mu z.ports 1:=
 (m.matinee hs).pass m.stage (AlmostLE.of_le ((le_add_of_nonneg_right zero_le_one).trans hs.ports))
end Marquee
namespace Plates
variable (z:Plates true)
def jingle (i:z.Ports):=z.vx 1 z.ports (z.parcelNo (hval i))
def voice (s:Slot) (f:(HX.Hom (z.V z.ports) (z.X s))) (i:z.Ports):=
 (z.vx s.mu z.ports 1).comp (f.comp (z.jingle i))
private lemma plotMat82 {W:Probe} {v:W→Hy ℕ} (hn:Plot v):
  Plot (fun i=>z.natMat (v i)):=by
 unfold Params.natMat
 exact (Transfer.Prog.plot_read ((ρ:(ρ:(_:(_:(_:PUnit.{1})×StationField)×Type)×Type)×ρ.1.1.2.K)×Matrix ρ.1.1.2 ρ.1.2 ρ.1.1.1.2.K) (fun ρ=>Matrix ρ.1.1.1.2 ρ.1.1.2 ρ.1.1.1.1.2.K) (fun ρ=>ρ.1.2•ρ.2)
 (Transfer.Prog.plot_push ((ρ:(_:(_:(_:PUnit.{1})×StationField)×Type)×Type)×ρ.1.1.2.K) (fun ρ=>Matrix ρ.1.1.2 ρ.1.2 ρ.1.1.1.2.K) (Transfer.Prog.plot_push ((_:(_:(_:PUnit.{1})×StationField)×Type)×Type)
 (fun ρ=>ρ.1.1.2.K) (legal_auto (Transfer.Prog.push ((_:(_:PUnit.{1})×StationField)×Type) (fun ρ=>Type) (GermKit.U.standard Type) (Transfer.Prog.push ((_:PUnit.{1})×StationField) (fun ρ=>Type) (GermKit.U.standard Type)
 (Transfer.Prog.push PUnit.{1} (fun ρ=>StationField) (fixed StationField) Transfer.Prog.empty z.k) z.L) z.L) W) (Transfer.Prog.plot_read ((_:(_:PUnit.{1})×StationField)×ℕ) (fun ρ=>ρ.1.2.K) (fun ρ=> ↑ρ.2)
 (Transfer.Prog.plot_push ((_:PUnit.{1})×StationField) (fun ρ=>ℕ) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ=>StationField) (fixed StationField) Transfer.Prog.empty z.k) W) hn))) (legal_auto 1 W)))
lemma legal_jingle:Legal z.jingle:=by
 refine legal_fun fun J _ a=>?_
 exact ((z.legal_vx.map (legal_auto 1 J)).app (legal_auto (z.ports:Hy ℝ) J)).app
  (plotMat82 z (Lift.plot_map₂ (fun x y:ℕ=>x^y) (legal_auto (base z.n) J) (NSA.P743Read.indexLeg.map a)))
set_option maxHeartbeats 850000 in
lemma legal_voice:Legal z.voice:=by
 unfold voice
 refine legal_fun fun _ _ h=>plot_fun fun _ r _ f=>plot_fun fun J u _ i=>?_
 have a:=(h.reindex r).reindex u
 have b:=Lift.plot_map Stamp.t a
 have c:=Lift.plot_map Band.ell (Lift.plot_map Stamp.toBand a)
 have m:=Lift.plot_map₂ (fun x y:ℝ=>x*y) b c
 have l:=legal_auto (z.V 1) J
 have v:=legal_auto (z.V z.ports) J
 have x:=(Sheets.legal_X z.toSheets).map a
 have w:=(Sheets.legal_V z.toSheets).map m
 have p:=((((Hom.legal_comp.map l).app v).app x).app (f.reindex u)).app (z.legal_jingle.map i)
 exact ((((Hom.legal_comp.map l).app w).app v).app
  (((z.legal_vx.map m).app (legal_auto (z.ports:Hy ℝ) J)).app (legal_auto 1 J))).app p
end Plates
namespace Marquee
variable [Pages z]
private lemma const82 {I:NSA.Obj.{0}} {α:Type*} {A:Space} [Law α A] [AllLegal α] (x:α):
 Legal (fun _:I=>x):=legal_fun fun W _ _=>legal_auto x W
lemma listen (hs:z.Extra s) (f)
  (cue: ∀ i,m.Cue U (z.voice s f i)):
  f.image (m.reach U z.ports)≤ m.reach U s.mu:=by
 have law:Legal (fun i:HFin z.ports=>z.vx 1 z.ports (z.parcelNo (hval i))):=z.legal_jingle
 rw[←m.parcel_image U m.stage,Plates.parcel,Hom.image_copi_pi (const82 _) law (const82 _),Hom.image_le]
 refine Sub.join_le ?_ (legal_fun fun J _ a=>
  (((Hom.legal_image.map (legal_auto (z.V 1) J)).app (legal_auto (z.V z.ports) J)).app
   (law.map a)).app (legal_auto U J))
 intro i
 rw[←Hom.image_le,←Hom.image_comp,Hom.image_le_iff];intro a ha
 apply (m.enter_reach U (m.session hs) _).mp
 rw[←Hom.comp_apply];exact (cue i).play (Hom.mem_image_of_mem (z.voice ..) ha)
def Hear (m:Marquee z) (U:(z.V 1).Sub) (s:Slot):=
 (z.ev s z.ports).image (m.reach U z.ports)≤ m.reach U s.mu
lemma listen_br (h:m.Full U) (hs:z.Live s) (A)
  (cue: ∀ i,m.Cue U (z.voice s ((z.br s A).comp (z.ev s z.ports)) i)):
  (z.br s A).image (m.reach U s.mu)≤ m.reach U s.mu:=by
 refine le_trans ?_ (listen hs.offstage _ cue)
 have p:=m.session hs.offstage
 apply le_trans _ (Hom.image_mono _ (h.vx p))
 rw[Hom.image_comp,←Hom.image_comp (f:=z.vx ..),z.ev_vx hs p,z.ev_self hs,
  z.ver_one hs]
 rw[Hom.comp_id,←Hom.image_comp,Hom.comp_id]
variable [PlusPage z]
lemma Hear.low (heard:m.Hear U s) (h:m.Full U) (hs:z.Extra s)
  (wx:z.Width x) (e:x≤z.ports):
  (z.ev s x).image (m.reach U x)≤ m.reach U s.mu:=by
 have p:=wx.pass m.stage (AlmostLE.of_le e)
 rw[←z.plus_ev_one hs p,Hom.image_comp]
 exact (Hom.image_mono _ (h.vx p)).trans heard
omit [PlusPage z] in
lemma Hear.shift (heard:m.Hear U s) (h:m.Full U) (hs:z.Live s):
  (z.ver s (z.natMat (z.cursor 1))).image (m.reach U s.mu)≤ m.reach U s.mu:=by
 have p:=z.pass_cursor zero_le_one hs.mu m.stage (AlmostLE.of_le (by rw[add_comm];exact hs.offstage.ports))
 apply le_trans _ heard
 apply le_trans _ (Hom.image_mono _ (h.vx p))
 rw[←Hom.image_comp,z.ev_vx hs p,z.ev_self hs,Hom.comp_id]
def noise (m:Marquee z) (U:(z.V 1).Sub) (s:Slot) (x:(F82 ℝ)):=
 ((z.ev s x).image (m.reach U x)).leak (m.reach U s.mu)
set_option maxHeartbeats 1800000 in
lemma Hear.step (heard:m.Hear U s) (h:m.Full U) (hs:z.Live s) (wx:z.Width x):
   m.noise U s (x+1)≤ m.noise U s x:=by
 have w1:z.Width 1:=⟨zero_le_one,z.d.mod_one⟩
 have ws:z.Width (x+1):=⟨add_nonneg wx.1 zero_le_one,wx.2.add z.d.mod_one⟩
 let f:=z.ver s (z.natMat (z.cursor 1))
 let W:=m.reach U s.mu
 let S:=(z.ev s x).image (m.reach U x)
 change ((z.ev s _).image _).leak W≤S.leak W
 refine le_trans (Sub.leak_mono_left (V:=f.image S⊔ W) ?_ _) ?_
 · rw[←h.splice w1 wx ws (by rw[add_comm];exact AlmostEq.refl _),←Hom.image_comp,Hom.image_le_iff]
   intro a ha
   obtain ⟨hl,hr⟩:=Sub.mem_prod.mp ha
   rw[Plates.linkUp,Hom.comp_apply,Hom.copair_apply,Hom.apply_add,
     ←Hom.comp_apply,z.plus_ev_one hs.offstage (w1.pass ws (AlmostLE.of_le (le_add_of_nonneg_left wx.1))),
     ←Hom.comp_apply,z.ev_vx hs (z.pass_cursor zero_le_one wx ws (AlmostLE.of_le (add_comm 1 x).le)),Hom.comp_apply]
   have L:f.image S≤f.image S⊔ W:=le_sup_left
   have R:W≤f.image S⊔ W:=le_sup_right
   refine Sub.add_mem _ (R ?_) (L ?_)
   ·exact heard.low h hs.offstage w1 ((le_add_of_nonneg_left s.mu_pos.le).trans hs.offstage.ports) (Hom.mem_image_of_mem _ hl)
   ·exact Hom.mem_image_of_mem _ (Hom.mem_image_of_mem _ hr)
 · rw[Sub.sup_leak,sup_idem,Sub.leak_self,add_zero]
   exact (Sub.leak_anti_right _ (heard.shift h hs)).trans (f.leak_image_le S W)
set_option maxHeartbeats 1800000 in
lemma Hear.ev (heard:m.Hear U s) (h:m.Full U) (hs:z.Live s) (wx:z.Width x):
  (z.ev s x).image (m.reach U x)≤ m.reach U s.mu:=by
 obtain ⟨n,lo,hi⟩: ∃ n:(F82 ℕ),x<n∧(n:(F82 ℝ))≤x+1:=by
  obtain ⟨j,f,q⟩:=exists_rep_hy x
  have g:=Lift.rep_map (fun a:ℝ=>⌊a⌋₊) q
  have v:=phnat (α:=ℝ) (pa g (po j))
  refine ⟨_,(plt q v).mpr ?_,(ple v (pa q (po j))).mpr ?_⟩
  ·exact Filter.Eventually.of_forall fun i=>by push_cast;exact Nat.lt_floor_add_one _
  ·exact ((ple (pz _) q).mp wx.1).mono fun i h=>by
     push_cast
     exact add_le_add (Nat.floor_le h) le_rfl
 have p:=wx.pass (y:=n) ⟨wx.1.trans lo.le,B35.down (wx.2.add z.d.mod_one) (wx.1.trans lo.le) hi⟩ (AlmostLE.of_le lo.le)
 rw[←z.plus_ev_one hs.offstage p,Hom.image_comp]
 apply le_trans (Hom.image_mono _ (h.vx p))
 apply Sub.leak_eq_zero.mp
 apply le_antisymm _ (Sub.leak_nonneg _ _)
 change m.noise U s n≤0
 have b:m.noise U s 0=0:=
  Sub.leak_eq_zero.mpr (heard.low h hs.offstage ⟨le_rfl,z.d.mod_zero⟩ m.stage.1)
 have l:Legal fun i:(F82 ℕ)=> -m.noise U s i:=by
  refine legal_fun fun J _ a=>?_
  have t:=Lift.plot_map (fun i:ℕ=>(i:ℝ)) a
  have v:=(Sheets.legal_V z.toSheets).map t
  have w:=legal_auto (z.X s) J
  have d:=(m.legal_reach.map (legal_auto U J)).app t
  have f:=(z.legal_ev.map (legal_auto s J)).app t
  have im:=(((Hom.legal_image.map v).app w).app f).app d
  exact Scale.legal_neg.map (((Sub.legal_leak.map w).app im).app
    (legal_auto (m.reach U s.mu) J))
 have hn:(0:(F82 ℝ))<n:=wx.1.trans_lt lo
 have np:0<n:=(hnatCast_lt (α:=ℝ)).mp (by rw[hnatCast_zero];exact hn)
 have dr:z.d<z.r:=lt_of_not_ge fun u=>z.gaps_d.2 (z.on_r.2.mono u)
 have dg:z.d≤ z.G:=(dr.trans (z.on_h.2.trans z.on_G.2.1)).le
 have mn:z.G.Mod (n:Hy ℝ):=p.right.2.mono dg
 have rn:0≤z.G.res n:=by
  rw[←z.G.res_zero]
  exact (Scale.res_le_iff z.G.mod_zero mn).mpr (AlmostLE.of_le hn.le)
 obtain ⟨i,g,k⟩:=l.nat_step np mn
 have q:(i:Hy ℝ)<n:=(hnatCast_lt (α:=ℝ)).mpr g
 have pos:0≤(i:Hy ℝ):=by
  obtain ⟨j,_,u⟩:=exists_rep_hy i
  exact (ple (pz j) (phnat u)).mpr (.of_forall fun _=>Nat.cast_nonneg _)
 have step:=heard.step h hs (x:=i) ⟨pos,B35.down p.right.2 pos q.le⟩
 rw[hnatCast_add,hnatCast_one,hnatCast_zero,b,neg_zero,sub_zero] at k
 exact neg_nonneg.mp ((mul_nonneg rn (sub_nonneg.mpr (neg_le_neg step))).trans k)
lemma Hear.ver (heard:m.Hear U s) (h:m.Full U) (hs:z.Live s)
  {A} (ok:z.OK A) (cheap:z.d.Mod (z.ht A)):
  (z.ver s A).image (m.reach U s.mu)≤ m.reach U s.mu:=by
 have p:z.Pass s.mu (s.mu+z.ht A) A:=⟨hs.mu,⟨add_nonneg s.mu_pos.le (z.ht_nonneg A),hs.mu.2.add cheap⟩,ok,AlmostLE.of_le le_rfl⟩
 have e:=z.ev_vx hs p
 rw[z.ev_self hs,Hom.comp_id] at e
 rw[←e,Hom.image_comp]
 exact (Hom.image_mono _ (h.vx p)).trans (heard.ev h hs p.right)
end Marquee
end OAI.NumberTheory.RankCircuits.Square
end
end
section
open OAI.NumberTheory.RankCircuits.NSA.Transfer OAI.NumberTheory.RankCircuits.NSA.Transfer.Prog
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square
open NSA Growth HX Obj Dense NSA.Pin25
namespace Params
open Classical
variable (z:Params)
def Calm (x:(F82 ℝ)) (A:z.mat):=z.OK A∧z.ht A≤x
abbrev Ribbon:=((NSA.Arr (z.k.Gal) ((F82 ℕ)))).El
abbrev Reel:=Arr (F82 ℕ) z.mat
namespace Ribbon
variable {z:Params} (f:z.Ribbon) {x y:(F82 ℝ)}
set_option maxHeartbeats 1300000 in
def read (a:z.Reel):z.branch:=(zv82 (zu82 (zu82 (zu82 (zu82 Prog.empty (fun ρ=>StationField) (z.toAmbient.1)) (fun ρ=>Type) (z.toSettings.12)) (fun ρ=>ℕ→Matrix ρ.2 ρ.2 (StationField.K ρ.1.2)) a) (fun ρ=>(AlgEquiv Rat (StationField.K ρ.1.1.2) (StationField.K ρ.1.1.2))→ℕ) f) (fun ρ=>(AlgEquiv Rat (StationField.K ρ.1.1.1.2) (StationField.K ρ.1.1.1.2))→Matrix ρ.1.1.2 ρ.1.1.2 (StationField.K ρ.1.1.1.2)) (fun ρ=>fun σ=>ρ.1.2 (ρ.2 σ)) (Params.branch z) (zc82 (fun _=>zx82 (z.toSettings.12) _ (zs82 Type) (fun _ h5=>zx82 (z.toAmbient.1) _ (zs82 StationField) (fun _ h7=>zd82 a _ (zt82 (zp82 (zp82 zm82 (zs82 ℕ)) (NF.rep_mat h7 h5 h5))) (fun r8 _ h10=>zd82 f _ (zt82 (zp82 (zp82 zm82 (zt82 (zp82 zm82 (zi82 h7 r8)))) (zs82 ℕ))) (fun r11 _ h13=>zb82 (zf82 (zp82 (zp82 (zp82 (zp82 zm82 (zi82 (zi82 h7 r8) r11)) (zi82 (zi82 h5 r8) r11)) (zi82 h10 r11)) h13) (zt82 (zp82 (zp82 zm82 (zt82 (zp82 zm82 (zi82 (zi82 h7 r8) r11)))) (NF.rep_mat (zi82 (zi82 h7 r8) r11) (zi82 (zi82 h5 r8) r11) (zi82 (zi82 h5 r8) r11))))))))))))
set_option maxHeartbeats 1300000 in
def gate (j:(F82 ℕ)):z.branch:=
 (zv82 (zu82 (zu82 (zu82 (zu82 Prog.empty (fun ρ=>StationField) (z.toAmbient.1)) (fun ρ=>Type) (z.toSettings.12)) (fun ρ=>(AlgEquiv Rat (StationField.K ρ.1.2) (StationField.K ρ.1.2))→ℕ) f) (fun ρ=>ℕ) j) (fun ρ=>(AlgEquiv Rat (StationField.K ρ.1.1.1.2) (StationField.K ρ.1.1.1.2))→Matrix ρ.1.1.2 ρ.1.1.2 (StationField.K ρ.1.1.1.2)) (fun ρ=>fun σ=>if ((ρ.1.2 σ) % (2^(ρ.2+1)))<(2^ρ.2) then 0 else 1) (Params.branch z) (zc82 (fun _=>zx82 (z.toAmbient.1) _ (zs82 StationField) (fun _ h5=>zd82 f _ (zt82 (zp82 (zp82 zm82 (zt82 (zp82 zm82 h5))) (zs82 ℕ))) (fun r6 _ h8=>zx82 j _ (zs82 ℕ) (fun _ h10=>zx82 (z.toSettings.12) _ (zs82 Type) (fun _ h12=>zb82 (zf82 (zp82 (zp82 (zp82 (zp82 zm82 (zi82 h5 r6)) h12) h8) h10) (zt82 (zp82 (zp82 zm82 (zt82 (zp82 zm82 (zi82 h5 r6)))) (NF.rep_mat (zi82 h5 r6) h12 h12)))))))))))
def Fit (k:(F82 ℕ)):=Function.Injective f∧ ∀ σ,f σ<2^k
end Ribbon
def CalmReel (x) (a:z.Reel):= ∀ i,z.Calm x (a i)
def Beat (j:(F82 ℕ)) (a:z.Reel):= ∀ i,a (i % (2^j))=a i
set_option maxHeartbeats 1300000 in
def half₀ (j:(F82 ℕ)) (a:z.Reel):z.Reel:=
 (zv82 (zu82 (zu82 (zu82 (zu82 Prog.empty (fun ρ=>Type) (z.toSettings.12)) (fun ρ=>StationField) (z.toAmbient.1)) (fun ρ=>ℕ→Matrix ρ.1.2 ρ.1.2 (StationField.K ρ.2)) a) (fun ρ=>ℕ) j) (fun ρ=>ℕ→Matrix ρ.1.1.1.2 ρ.1.1.1.2 (StationField.K ρ.1.1.2)) (fun ρ=>fun i=>ρ.1.2 (i % (2^ρ.2))) (Params.Reel z) (zc82 (fun _=>zx82 (z.toSettings.12) _ (zs82 Type) (fun _ h5=>zx82 (z.toAmbient.1) _ (zs82 StationField) (fun _ h7=>zd82 a _ (zt82 (zp82 (zp82 zm82 (zs82 ℕ)) (NF.rep_mat h7 h5 h5))) (fun r8 _ h10=>zx82 j _ (zs82 ℕ) (fun _ h12=>zb82 (zf82 (zp82 (zp82 (zp82 (zp82 zm82 (zi82 h5 r8)) (zi82 h7 r8)) h10) h12) (zt82 (zp82 (zp82 zm82 (zs82 ℕ)) (NF.rep_mat (zi82 h7 r8) (zi82 h5 r8) (zi82 h5 r8))))))))))))
set_option maxHeartbeats 1300000 in
def half₁ (j:(F82 ℕ)) (a:z.Reel):z.Reel:=
 (zv82 (zu82 (zu82 (zu82 (zu82 Prog.empty (fun ρ=>Type) (z.toSettings.12)) (fun ρ=>StationField) (z.toAmbient.1)) (fun ρ=>ℕ→Matrix ρ.1.2 ρ.1.2 (StationField.K ρ.2)) a) (fun ρ=>ℕ) j) (fun ρ=>ℕ→Matrix ρ.1.1.1.2 ρ.1.1.1.2 (StationField.K ρ.1.1.2)) (fun ρ=>fun i=>(ρ.1.2 ((i % (2^ρ.2))+(2^ρ.2)))+(-(ρ.1.2 (i % (2^ρ.2))))) (Params.Reel z) (zc82 (fun _=>zx82 (z.toSettings.12) _ (zs82 Type) (fun _ h5=>zx82 (z.toAmbient.1) _ (zs82 StationField) (fun _ h7=>zd82 a _ (zt82 (zp82 (zp82 zm82 (zs82 ℕ)) (NF.rep_mat h7 h5 h5))) (fun r8 _ h10=>zx82 j _ (zs82 ℕ) (fun _ h12=>zb82 (zf82 (zp82 (zp82 (zp82 (zp82 zm82 (zi82 h5 r8)) (zi82 h7 r8)) h10) h12) (zt82 (zp82 (zp82 zm82 (zs82 ℕ)) (NF.rep_mat (zi82 h7 r8) (zi82 h5 r8) (zi82 h5 r8))))))))))))
private abbrev withFin82 {G:Type 1} {j:OAI.NumberTheory.RankCircuits.NSA.ShelfModel.Stage}
 (u:Prog.Env G) (P:G→Prop) {p:Prop} (h:p) {s:OAI.NumberTheory.RankCircuits.NSA.ShelfModel.Sample→G}
 (m:Models j u s) (y:∀i,P (s i)):=models_assumeProof _ P p u h s y m
set_option maxHeartbeats 1300000 in
def wind (j:(F82 ℕ)) (a:z.Reel) (i:(F82 ℕ)):z.Reel:=
 let fin:=z.finite
 let ctx:=(zu82 (zu82 (zu82 (zu82 Prog.empty (fun ρ=>Type) (z.toSettings.12)) (fun ρ=>StationField) (z.toAmbient.1)) (fun ρ=>ℕ→Matrix ρ.1.2 ρ.1.2 (StationField.K ρ.2)) a) (fun ρ=>ℕ) j)
 (zv82 (zu82 (za82 ctx (fun ρ=>Finite ρ.1.1.1.2) fin) (fun ρ=>ℕ) i) (fun ρ=>ℕ→Matrix ρ.1.1.1.1.1.2 ρ.1.1.1.1.1.2 (StationField.K ρ.1.1.1.1.2)) (fun ρ=>letI:=ρ.1.2;letI:=Fintype.ofFinite ρ.1.1.1.1.1.2;fun r=>((fun i₀=>ρ.1.1.1.2 (i₀ % (2^ρ.1.1.2))) r)+(((↑ρ.2:StationField.K ρ.1.1.1.1.2)•1)*((fun i₀=>(ρ.1.1.1.2 ((i₀ % (2^ρ.1.1.2))+(2^ρ.1.1.2)))+(-(ρ.1.1.1.2 (i₀ % (2^ρ.1.1.2))))) r))) (Params.Reel z) (zc82 (fun _=>zx82 (z.toSettings.12) _ (zs82 Type) (fun _ h6=>zx82 (z.toAmbient.1) _ (zs82 StationField) (fun _ h8=>zd82 a _ (zt82 (zp82 (zp82 zm82 (zs82 ℕ)) (NF.rep_mat h8 h6 h6))) (fun r9 _ h11=>zx82 j _ (zs82 ℕ) (fun _ h13=>zx82 i _ (zs82 ℕ) (fun _ h15=>dischargeProof _ _ _ fin _ (tr_fact _ _ (rep_finite (zi82 h6 r9))) (fun r16 h16=>zb82 (zf82 (zp82 (withFin82 ctx (fun ρ=>Finite ρ.1.1.1.2) fin (zp82 (zp82 (zp82 (zp82 zm82 (zi82 (zi82 h6 r9) r16)) (zi82 (zi82 h8 r9) r16)) (zi82 h11 r16)) (zi82 h13 r16)) h16) (zi82 h15 r16)) (zt82 (zp82 (zp82 zm82 (zs82 ℕ)) (NF.rep_mat (zi82 (zi82 h8 r9) r16) (zi82 (zi82 h6 r9) r16) (zi82 (zi82 h6 r9) r16))))))))))))))
open NSA.ShelfModel NSA.Transfer NSA.Transfer.Prog NF FlightRep Filter
namespace Ribbon
variable {z:Params} (f:z.Ribbon) {x y:(F82 ℝ)}
private abbrev Gal82 (k:StationField):=k.K≃ₐ[ℚ] k.K
private abbrev Mat82 (k:StationField) (L:Type):=Matrix L L k.K
private abbrev Reel82 (k:StationField) (L:Type):=ℕ→ Mat82 k L
private abbrev Roll82 (k:StationField):=Gal82 k→ ℕ
private lemma get82 (z:Params) (j i:Hy ℕ) (a:z.Reel):
  ∃ s, ∃ k:Sample→StationField, ∃ L:Sample→Type, ∃ J I:Sample→ℕ,
  ∃ A:∀ u,Reel82 (k u) (L u),Rep s z.k k∧ Rep s z.L L∧
  Rep s j J∧ Rep s i I∧ Rep s a A∧ ∀ u,Finite (L u):=by
 obtain ⟨s,k,L,h,l⟩:=pair_rep_hy z.k z.L
 obtain ⟨r,J,p⟩:=(rep_std s ℕ).exists_rep j
 obtain ⟨v,I,q⟩:=(rep_std r.stage ℕ).exists_rep i
 have m:=rep_arr (rep_std v.stage ℕ) (rep_mat ((h.reidx r).reidx v) ((l.reidx r).reidx v) ((l.reidx r).reidx v))
 obtain ⟨b,A,e⟩:=m.exists_rep a
 obtain ⟨u,_,d⟩:=reindex_of_eventually ((rep_finite (((l.reidx r).reidx v).reidx b)).mp z.finite.out)
 exact ⟨_,_,_,_,_,_,(((h.reidx r).reidx v).reidx b).reidx u,
  (((l.reidx r).reidx v).reidx b).reidx u,((p.reidx v).reidx b).reidx u,
  (q.reidx b).reidx u,e.reidx u,d⟩
section
variable {s:Stage} {k:Sample→StationField} {L:Sample→Type}
 {J I:Sample→ℕ} {A:∀ u,Reel82 (k u) (L u)} {F:∀ u,Roll82 (k u)}
 {j i:Hy ℕ} {a:z.Reel} {f:z.Ribbon}
 (h:Rep s z.k k) (l:Rep s z.L L)
include h l
private lemma read82 (v:Rep s f F) (e:Rep s a A):
  Rep s (f.read a) (fun u σ=>A u (F u σ)):=
 rep_read _ _ _ _ _ _ _ (zp82 (zp82 (zp82 (zp82 zm82 h) l) e) v)
private lemma gate82 (v:Rep s f F) (p:Rep s j J):
  Rep s (f.gate j) (fun u σ=>if F u σ % (2^(J u+1))< 2^J u then
   (0:Mat82 (k u) (L u)) else 1):=
 rep_read _ _ _ _ _ _ _ (zp82 (zp82 (zp82 (zp82 zm82 h) l) v) p)
private lemma left82 (p:Rep s j J) (e:Rep s a A):
  Rep s (z.half₀ j a) (fun u r=>A u (r % (2^J u))):=
 rep_read _ _ _ _ _ _ _ (zp82 (zp82 (zp82 (zp82 zm82 l) h) e) p)
private lemma right82 (p:Rep s j J) (e:Rep s a A):
  Rep s (z.half₁ j a) (fun u r=>A u (r % (2^J u)+2^J u)+ -A u (r % (2^J u))):=
 rep_read _ _ _ _ _ _ _ (zp82 (zp82 (zp82 (zp82 zm82 l) h) e) p)
private lemma nat82 (q:Rep s i I):
  Rep s (z.natMat i) (fun u=>(I u:(k u).K)• (1:Mat82 (k u) (L u))):=by
 have c:Rep s (z.k.nn i) (fun u=>(I u:(k u).K)):=
  rep_read _ _ _ _ _ _ _ (zp82 (zp82 zm82 h) q)
 exact rep_matrixSMul h l l c (rep_matrixOne h l)
private def turn82 {k:StationField} {L:Type} (d:Finite L) (j i:ℕ) (a:Reel82 k L) (r:ℕ):Mat82 k L:=
 letI:=d
 letI:=Fintype.ofFinite L
 a (r % 2^j)+((i:k.K)• (1:Mat82 k L))*(a (r % 2^j+2^j)+ -a (r % 2^j))
set_option maxHeartbeats 1200000 in
private lemma wind82 (p:Rep s j J) (e:Rep s a A) (q:Rep s i I) (d:∀ u,Finite (L u)):
  Rep s (z.wind j a i) (fun u=>turn82 (d u) (J u) (I u) (A u)):=by
 let U:=Σ _:(Σ _:PUnit.{1},Type),StationField
 let W:=Σ _:(Σ t:U,Reel82 t.2 t.1.2),ℕ
 exact rep_read _ _ _ _ _ _ _ (zp82 (models_assumeProof W (fun r=>Finite r.1.1.1.2) _ _ z.finite _ d
  (zp82 (zp82 (zp82 (zp82 zm82 l) h) e) p)) q)
private lemma beat82 (p:Rep s j J) (e:Rep s a A):
  Tr s (z.Beat j a) (fun u=>∀ r,A u (r % (2^J u))=A u r):=by
 have n:=rep_std s ℕ
 have m:=rep_mat h l l
 refine tr_all _ _ _ _ n fun r b R w=>?_
 exact (rep_ieval (n.reidx b) (m.reidx b) (e.reidx b)
  (pmod w (ppow (rep_std _ (2:ℕ)) (p.reidx b)))).eq_iff
  (rep_ieval (n.reidx b) (m.reidx b) (e.reidx b) w)
end
set_option maxHeartbeats 1100000 in
lemma gate_comm (j) (A:z.branch):f.gate j*A=A*f.gate j:=by
 obtain ⟨s,k,L,X,_,h,l,e,_,d⟩:=getB z A A
 obtain ⟨r,F,v⟩:=(rep_arr (rep_Gal h) (rep_std s ℕ)).exists_rep f
 obtain ⟨b,J,p⟩:=(rep_std r.stage ℕ).exists_rep j
 have h:=(h.reidx r).reidx b
 have l:=(l.reidx r).reidx b
 have e:=(e.reidx r).reidx b
 have g:=gate82 h l (v.reidx b) p
 have w:=fun i=>d (r (b i))
 apply ((mulB h l g e z.finite.out w).eq_iff (mulB h l e g z.finite.out w)).mpr
 refine Eventually.of_forall fun i=>?_
 letI:=w i
 letI:=Fintype.ofFinite (L (r (b i)))
 funext σ
 dsimp only [Pi.mul_apply]
 split<;> simp
set_option maxHeartbeats 1100000 in
lemma wind (j a i):
  f.read (z.wind j a i)=
   f.read (z.half₀ j a)+z.vert (z.natMat i)*f.read (z.half₁ j a):=by
 obtain ⟨s,k,L,J,I,A,h,l,p,q,e,d⟩:=get82 z j i a
 obtain ⟨r,F,v⟩:=(rep_arr (rep_Gal h) (rep_std s ℕ)).exists_rep f
 have h:=h.reidx r
 have l:=l.reidx r
 have p:=p.reidx r
 have q:=q.reidx r
 have e:=e.reidx r
 have w:=fun u=>d (r u)
 have c:=rep_iconst (rep_Gal h) (rep_mat h l l) (nat82 h l q)
 have x:=read82 h l v (left82 h l p e)
 have y:=read82 h l v (right82 h l p e)
 have t:=addB h l x (mulB h l c y z.finite.out w)
 exact (read82 h l v (wind82 h l p e q w)).unique t
lemma beat_wind (j a i):z.Beat j (z.wind j a i):=by
 obtain ⟨s,k,L,J,I,A,h,l,p,q,e,d⟩:=get82 z j i a
 refine (beat82 h l p (wind82 h l p e q d)).mpr (.of_forall fun u r=>?_)
 simp only [turn82,Nat.mod_mod]
set_option maxHeartbeats 1200000 in
lemma split (j a) (h:z.Beat (j+1) a):
   f.read a=f.read (z.half₀ j a)+f.gate j*f.read (z.half₁ j a):=by
 obtain ⟨s,k,L,J,_,u,g,l,p,_,e,d⟩:=get82 z j 0 a
 obtain ⟨r,F,v⟩:=(rep_arr (rep_Gal g) (rep_std s ℕ)).exists_rep f
 have g:=g.reidx r
 have l:=l.reidx r
 have p:=p.reidx r
 have e:=e.reidx r
 have w:=fun i=>d (r i)
 have b:=(beat82 g l (pa p (po _)) e).mp h
 refine ((read82 g l v e).eq_iff (addB g l (read82 g l v (left82 g l p e))
   (mulB g l (gate82 g l v p) (read82 g l v (right82 g l p e)) z.finite.out w))).mpr ?_
 filter_upwards [b] with i hi
 letI:=w i
 letI:=Fintype.ofFinite (L (r i))
 funext σ
 let n:=J (r i)
 let x:=F i σ
 let U:=u (r i)
 change U x= U (x % 2^n)+(if x % 2^(n+1)< 2^n then 0 else 1)*(U (x % 2^n+2^n)+ -U (x % 2^n))
 have hx:U (x % 2^(n+1))=U x:=hi x
 rw [←hx]
 set y:=x % 2^(n+1)
 have e:y % 2^n=x % 2^n:=Nat.mod_mod_of_dvd _ (by simp [pow_succ])
 rw [←e]
 have hp:y<2^n*2:=by rw [←pow_succ];exact Nat.mod_lt _ (by positivity)
 split
 · next t=>rw [zero_mul,add_zero,Nat.mod_eq_of_lt t]
 · next t=>
   have E:=Nat.mod_eq_sub_mod (le_of_not_gt t)
   rw [Nat.mod_eq_of_lt (show y-2^n<2^n by omega)] at E
   rw [E,Nat.sub_add_cancel (by omega),one_mul];abel
lemma flat (a) (h:z.Beat 0 a):f.read a=z.vert (a 0):=by
 obtain ⟨s,k,L,_,_,A,g,l,_,_,e,_⟩:=get82 z 0 0 a
 obtain ⟨r,F,v⟩:=(rep_arr (rep_Gal g) (rep_std s ℕ)).exists_rep f
 have g:=g.reidx r
 have l:=l.reidx r
 have e:=e.reidx r
 have b:=(beat82 g l (pz _) e).mp h
 have m:=rep_mat g l l
 refine ((read82 g l v e).eq_iff (rep_iconst (rep_Gal g) m (rep_ieval (rep_std _ ℕ) m e (pz _)))).mpr ?_
 filter_upwards [b] with i hi
 funext σ
 simpa only [pow_zero,Nat.mod_one] using (hi (F i σ)).symm
private lemma readAt82 (a:z.Reel) (σ:z.k.Gal):f.read a σ=a (f σ):=by
 obtain ⟨s,k,L,_,_,A,h,l,_,_,e,_⟩:=get82 z 0 0 a
 obtain ⟨r,F,v⟩:=(rep_arr (rep_Gal h) (rep_std s ℕ)).exists_rep f
 obtain ⟨t,S,b⟩:=(rep_Gal (h.reidx r)).exists_rep σ
 have h:=(h.reidx r).reidx t
 have l:=(l.reidx r).reidx t
 have v:=v.reidx t
 have e:=(e.reidx r).reidx t
 have n:=rep_std t.stage ℕ
 exact (rep_ieval (rep_Gal h) (rep_mat h l l) (read82 h l v e) b).unique
  (rep_ieval n (rep_mat h l l) e (rep_ieval (rep_Gal h) n v b))
private lemma gateAt82 (j) (σ:z.k.Gal):f.gate j σ=0∨f.gate j σ=1:=by
 obtain ⟨s,k,L,h,l⟩:=pair_rep_hy z.k z.L
 obtain ⟨r,F,v⟩:=(rep_arr (rep_Gal h) (rep_std s ℕ)).exists_rep f
 obtain ⟨t,S,b⟩:=(rep_Gal (h.reidx r)).exists_rep σ
 obtain ⟨u,J,p⟩:=(rep_std t.stage ℕ).exists_rep j
 have h:=((h.reidx r).reidx t).reidx u
 have l:=((l.reidx r).reidx t).reidx u
 have g:=gate82 h l ((v.reidx t).reidx u) p
 have x:=rep_ieval (rep_Gal h) (rep_mat h l l) g (b.reidx u)
 refine (tr_or _ _ _ _ (x.eq_iff (rep_matrixZero h l l)) (x.eq_iff (rep_matrixOne h l))).mpr ?_
 refine Eventually.of_forall fun i=>?_
 by_cases hi:F (t (u i)) (S (u i)) % 2^(J i+1)<2^(J i)
 · exact Or.inl (if_pos hi)
 · exact Or.inr (if_neg hi)
end Ribbon
variable {z:Params} {x y:(F82 ℝ)}
set_option maxHeartbeats 1000000 in
lemma calm_iff (a:z.branch):
  (∀ σ,z.Calm x (a σ))↔z.OkB a∧z.htB a≤x:=by
 simp only [Calm,OkB,forall_and,ht,htB,div_le_iff₀ z.on_n.1]
 refine and_congr_right fun _=>?_
 generalize x*(z.n:Hy ℝ)=v
 obtain ⟨j,k,L,X,_,h,l,b,_,_⟩:=getB z a a
 obtain ⟨r,V,u⟩:=(rep_std j ℝ).exists_rep v
 have p:=h.reidx r
 have q:=l.reidx r
 have e:=rep_Gal p
 have w:=b.reidx r
 have c:=tr_all _ _ (fun σ=>NF.ht (a σ)≤v)
  (fun i σ=>rowHt (X (r i) σ)≤V i) e (fun _ t _ ht=>
   ple (rep_ht (p.reidx t) (q.reidx t) (q.reidx t)
    (rep_ieval (e.reidx t) ((rep_mat p q q).reidx t) (w.reidx t) ht)) (u.reidx t))
 have d:=ple (rep_heightAll p q w) u
 refine ⟨fun y=>d.mpr ((c.mp y).mono fun _ z=>ciSup_le z),fun y=>c.mpr ?_⟩
 exact (d.mp y).mono fun i h σ=>(le_ciSup (Set.finite_range (fun j=>rowHt (X (r i) j))).bddAbove σ).trans h
lemma Ribbon.gate_calm (f:z.Ribbon) (j):
   z.OkB (f.gate j)∧z.htB (f.gate j)≤0:=by
 rw [←calm_iff]
 intro σ
 rcases f.gateAt82 j σ with h|h
 · rw [h];exact ⟨z.ok_zero,by rw [z.ht_zero]⟩
 · rw [h];exact ⟨z.ok_one,by rw [z.ht_one]⟩
lemma Ribbon.gate_cheap (f:z.Ribbon) (j):z.CheapB (f.gate j):=by
 obtain ⟨o,h⟩:=f.gate_calm j
 exact B35.down z.d.mod_zero (z.priceB_nonneg _) ((z.priceB_le o).trans h)
open NSA.Pin35 in
set_option maxHeartbeats 1500000 in
private lemma unpack82 {I M:NSA.Obj.{0}} (f:Arr I (fixed ℕ)) (A:Arr I M) (k:Hy ℕ)
   (inh:Nonempty I) (inj:∀ i j,f i=f j→i=j) (r:∀ i,f i<2^k):
   ∃ a:Arr (fixed ℕ) M,(∀ j,∃ i,a j=A i)∧(∀ j,a (j % (2^k))=a j)∧∀ i,a (f i)=A i:=by
 revert inh inj r
 refine (NSA.Pin35.ask (NSA.Pin35.ad (NSA.Pin35.ad (NSA.Pin35.ad (NSA.Pin35.ad
   (NSA.Pin35.ad NSA.Pin35.start I) M) f) A) k) _).use ?_
 rintro ⟨⟨⟨⟨⟨_,I⟩,M⟩,f⟩,A⟩,k⟩ inh inj r
 letI:Nonempty I:=inh
 have hf:Function.Injective f:=fun {_ _} h=>inj _ _ h
 refine ⟨fun i=>A (Function.invFun f (i % 2^k)),fun i=>⟨Function.invFun f (i % 2^k),rfl⟩,fun i=>?_,fun i=>?_⟩
 · change A (Function.invFun f ((i % 2^k) % 2^k))=A (Function.invFun f (i % 2^k))
   simp only [Nat.mod_mod]
 · change A (Function.invFun f (f i % 2^k))=A i
   rw [Nat.mod_eq_of_lt (show f i<2^k from r i),Function.leftInverse_invFun hf i]
lemma Ribbon.unpack {f:z.Ribbon} {k} (h:f.Fit k) (A) (o:z.OkB A):
   ∃ a,z.CalmReel (z.htB A) a∧z.Beat k a∧f.read a=A:=by
 have c:=(calm_iff A).mpr ⟨o,le_refl (z.htB A)⟩
 have n:Nonempty z.k.Gal:=by
   obtain ⟨s,_,g⟩:=exists_rep_hy z.k
   exact (tr_nonempty _ _ (rep_Gal g)).mpr (.of_forall fun _=>⟨1⟩)
 obtain ⟨a,hc,hb,hr⟩:=unpack82 f A k n (fun _ _ e=>h.1 e) h.2
 refine ⟨a,fun i=>?_,hb,?_⟩
 · obtain ⟨σ,e⟩:=hc i
   rw [e];exact c σ
 · apply arr_ext;intro σ;rw [f.readAt82,hr]
lemma CalmReel.cheap (f:z.Ribbon) {a} (h:z.CalmReel x a) (m:z.d.Mod x):
  z.CheapB (f.read a):=by
 obtain ⟨o,r⟩:=(calm_iff (f.read a) (x:=x)).mp (by intro σ;rw [f.readAt82];exact h _)
 exact B35.down m (z.priceB_nonneg _) ((z.priceB_le o).trans r)
open Ribbon
lemma CalmReel.fst {a} (h:z.CalmReel x a) (j):z.CalmReel x (z.half₀ j a):=by
 intro i
 obtain ⟨s,k,L,J,I,A,g,l,p,q,e,_⟩:=get82 z j i a
 have m:=rep_mat g l l
 have n:=rep_std s ℕ
 have he:z.half₀ j a i=a (i % 2^j):=
  (rep_ieval n m (left82 g l p e) q).unique (rep_ieval n m e (pmod q (ppow (rep_std s (2:ℕ)) p)))
 rw [he];exact h _
lemma CalmReel.diff {a} (h:z.CalmReel x a) (j):
  z.CalmReel (x+1/z.n) (z.half₁ j a):=by
 intro i
 obtain ⟨s,k,L,J,I,A,g,l,p,q,e,_⟩:=get82 z j i a
 have m:=rep_mat g l l
 have n:=rep_std s ℕ
 have v:=ppow (rep_std s (2:ℕ)) p
 have t:=pmod q v
 have a₀:=rep_ieval n m e t
 have a₁:=rep_ieval n m e (pa t v)
 have w:=rep_matrixAdd g l l a₁ (rep_matrixNeg g l l a₀)
 have he:z.half₁ j a i=a (i % 2^j+2^j)+ -a (i % 2^j):=(rep_ieval n m (right82 g l p e) q).unique w
 rw [he]
 exact ⟨(h _).1.add (h _).1.neg,(z.ht_add ..).trans (add_le_add (max_le (h _).2 (by rw[z.ht_neg];exact (h _).2)) le_rfl)⟩
lemma CalmReel.wind {a} (h:z.CalmReel x a) (j i)
   (l:x+z.logSize i+1/z.n+1/z.n≤y):
   z.CalmReel y (z.wind j a i):=by
 intro r
 obtain ⟨s,k,L,J,I,A,g,b,p,q,e,d⟩:=get82 z j i a
 obtain ⟨t,R,u⟩:=(rep_std s ℕ).exists_rep r
 have g:=g.reidx t
 have b:=b.reidx t
 have e:=e.reidx t
 have p:=p.reidx t
 have q:=q.reidx t
 have n:=rep_std t.stage ℕ
 have m:=rep_mat g b b
 have w:=fun i=>d (t i)
 have a₀:=rep_ieval n m (left82 g b p e) u
 have a₁:=rep_ieval n m (right82 g b p e) u
 have v:=rep_matrixAdd g b b a₀ (rep_mmul g b b b (nat82 g b q) a₁ z.finite.out w)
 have he:z.wind j a i r=z.half₀ j a r+z.natMat i*z.half₁ j a r:=
   (rep_ieval n m (wind82 g b p e q w) u).unique v
 rw [he]
 refine ⟨(h.fst j r).1.add ((z.ok_natMat i).mul (h.diff j r).1),?_⟩
 have m:0≤z.logSize i:=(z.ht_nonneg _).trans (z.ht_natMat i)
 have n:0≤1/(z.n:Hy ℝ):=div_nonneg zero_le_one z.on_n.1.le
 refine (z.ht_add ..).trans (le_trans ?_ l)
 refine add_le_add (max_le ?_ ?_) le_rfl
 ·exact (h.fst j r).2.trans ((le_add_of_nonneg_right m).trans (le_add_of_nonneg_right n))
 ·exact (z.ht_mul ..).trans ((add_le_add (z.ht_natMat i) (h.diff j r).2).trans_eq (by ring))
end Params
end OAI.NumberTheory.RankCircuits.Square
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square
open NSA Growth HX Obj Dense
open NSA.Pin21 hiding im ad ask
open NSA.Pin25
namespace Marquee
variable {z:Plates true} {s t:Slot} {x y:(F82 ℝ)} {m:Marquee z} {U:(z.V 1).Sub}
variable [Pages z]
omit [Pages z] in
private lemma logSmall82 {i:Hy ℕ} (n:z.G.Mod i):z.sharp.Tiny (z.logSize i):=by
 have h:z.sharp.Tiny (z.logSize i-0):=z.logSize_small n
 rwa [sub_zero] at h
omit [Pages z] in
private lemma invSmall82 (z:Plates true):z.sharp.Tiny (1/(z.n:Hy ℝ)):=by
 have b:Grow z.sharp.v 1 ((z.T:Hy ℝ)^4):=by
  simpa only [one_pow] using (Much.grow z.bounds.1).pow 4
 rw [one_div]
 exact B35.bigInv (Grow.trans_much b z.bounds.2)
omit [Pages z] in
private lemma dSharp82 (z:Plates true):z.d≤ z.sharp:=
 ((B35.gap z.gaps_d.2 z.gaps.2.2.2.1).trans (z.gaps.2.2.2.2.1.trans z.gaps.2.2.2.2.2).le).trans z.sharp_ge
omit [Pages z] in
private lemma natPos82 (k:Hy ℕ):0≤(k:Hy ℝ):=by
 obtain ⟨j,_,u⟩:=exists_rep_hy k
 exact (ple (pz j) (phnat u)).mpr (.of_forall fun _=>Nat.cast_nonneg _)
set_option maxHeartbeats 850000 in
include m in
lemma scansion (hs:z.Live s) (n:(F82 ℕ)) (mn:z.G.Mod n):
  z.br s (z.vert (z.natMat n))=Hom.scalar _ (Runner.num n mn):=by
 have p:=z.pass_nat hs.mu hs.mu (i:=n) (B35.bound (logSmall82 mn) (by rw [add_sub_cancel_left]))
 have e:=z.ev_vx hs p
 rw [z.ev_self hs,Hom.comp_id,Hom.id_comp] at e
 change z.ver .. = _
 rw [← e]
 apply Hom.ext; intro a
 apply m.enter_inj
 rw [m.enter_nat p,← smul_el,Dense.map_smul,← wheel_nat]
 rw [show (n:(F82 ℤ))=(Runner.num n mn:(F82 ℤ)) from rfl,m.paddle.wheel.small,smul_el]
include m in
lemma phrase {k} (mk:z.G.Mod (Polar.samples k)) (f:z.Ribbon)
   (hs:z.Live s) (j a) (beat:z.Beat (j+1) a)
   (gate:(z.br s (f.gate j)).image (m.reach U s.mu)≤ m.reach U s.mu)
   (calm:z.CalmReel x a) (mx:z.d.Mod x):
   Polar.Fork mk (m.reach U s.mu) (z.br s (f.read a))
    (fun i=>z.br s (f.read (z.wind j a (hval i)))):=by
 have g:=f.gate_cheap j
 have l:=(calm.fst j).cheap f mx
 have r:=(calm.diff j).cheap f (mx.add ((invSmall82 z).mono (dSharp82 z)).mod)
 refine ⟨z.br s (f.read (z.half₀ j a)),z.br s (f.read (z.half₁ j a)),_,gate,?_,?_⟩
 · rw [f.split j a beat,z.br_add hs l (g.mul r),z.br_mul hs g r]
 intro i
 dsimp only; rw [f.wind]
 have n:=Runner.mod_val i mk
 have v:z.CheapB (z.vert (z.natMat (hval i))):=
   (z.cheapB_vert _).mpr (B35.down ((logSmall82 n).mono (dSharp82 z)).mod (z.price_nonneg _) (z.price_natMat _))
 constructor
 · rw [z.br_add hs l (v.mul r),z.br_mul hs v r,m.scansion hs _ n]
   rfl
 · rw [← z.br_mul hs g (l.add (v.mul r)),← z.br_mul hs (l.add (v.mul r)) g,f.gate_comm]
def toll (x:(F82 ℝ)) (k j:(F82 ℕ)):=x+((k:(F82 ℝ))- j)*((k:(F82 ℝ))+1)⁻¹
omit [Pages z] in
lemma toll_mod (mx:z.d.Mod x) {k j:(F82 ℕ)} (e:j≤k):z.d.Mod (toll x k j):=by
 have:(j:(F82 ℝ))≤k:=hnatCast_le.mpr e
 apply mx.add
 apply B35.down z.d.mod_one
 · exact mul_nonneg (sub_nonneg.mpr this) (inv_nonneg.mpr (add_nonneg (natPos82 k) zero_le_one))
 · rw [← div_eq_mul_inv,div_le_iff₀ (add_pos_of_nonneg_of_pos (natPos82 k) zero_lt_one),one_mul]
   exact (sub_le_self _ (natPos82 j)).trans (le_add_of_nonneg_right zero_le_one)
omit [Pages z] in
lemma toll_step {i k:(F82 ℕ)} (mi:z.G.Mod i) (mk:z.G.Mod k) (x j):
  toll x k (j+1)+z.logSize i+1/z.n+1/z.n≤toll x k j:=by
 have b:z.logSize i+1/z.n+1/z.n≤((k:(F82 ℝ))+1)⁻¹:=by
  have m:=((logSmall82 mi).add (invSmall82 z)).add (invSmall82 z)
  have u:=Much.abs_lt (m.mul_mod ((mk.mono z.sharp_ge).add z.sharp.mod_one))
  rw [abs_one] at u
  rw [← one_div,le_div_iff₀ (add_pos_of_nonneg_of_pos (natPos82 k) zero_lt_one)]
  exact (le_abs_self _).trans u.le
 unfold toll; rw [hnatCast_add,hnatCast_one]; linarith only [b]
open Params.Ribbon NSA.ShelfModel NSA.Transfer NF Filter
omit [Pages z] in
set_option maxHeartbeats 1350000 in
private lemma next82 (z:Plates true) (N:Hy ℕ):
  ∃ f:Arr (fixed ℕ) (Arr z.Reel (Arr (HFin N) z.Reel)),
   ∀ j b i,f j b i=z.wind j b (hval i):=by
 obtain ⟨s,k,L,h,l⟩:=pair_rep_hy z.k z.L
 obtain ⟨r,I,q⟩:=(rep_std s ℕ).exists_rep N
 obtain ⟨v,_,d⟩:=reindex_of_eventually ((rep_finite (l.reidx r)).mp z.finite.out)
 have h:=(h.reidx r).reidx v
 have l:=(l.reidx r).reidx v
 have p:=q.reidx v
 have n:=rep_std v.stage ℕ
 have a:=rep_arr n (rep_mat h l l)
 have b:=rep_hfin p
 have y:=rep_arr b a
 have t:=rep_arr a y
 obtain ⟨f,g⟩:=(rep_arr n t).exists_represented
  (fun u j A i=>turn82 (d u) j i.val A)
 refine ⟨f,fun j A i=>?_⟩
 obtain ⟨w,J,hj⟩:=n.exists_rep j
 obtain ⟨u,B,hb⟩:=(a.reidx w).exists_rep A
 obtain ⟨m,R,hi⟩:=((b.reidx w).reidx u).exists_rep i
 have e:=rep_ieval (n.reidx w) (t.reidx w) (g.reidx w) hj
 have e:=rep_ieval ((a.reidx w).reidx u) ((y.reidx w).reidx u) (e.reidx u) hb
 have e:=rep_ieval (((b.reidx w).reidx u).reidx m) (((a.reidx w).reidx u).reidx m) (e.reidx m) hi
 have hi:=rep_hval (((p.reidx w).reidx u).reidx m) hi
 exact e.unique (wind82 (((h.reidx w).reidx u).reidx m) (((l.reidx w).reidx u).reidx m)
  ((hj.reidx u).reidx m) (hb.reidx m) hi (fun i=>d (w (u (m i)))))
omit [Pages z] in
set_option maxHeartbeats 1700000 in
private lemma test82 (z:Plates true) (x:Hy ℝ) (k:Hy ℕ):
  ∃ p:Arr (fixed ℕ) (IPred z.Reel),
   ∀ j a,(z.Beat j a∧ z.CalmReel (toll x k j) a)↔ a∈ p j:=by
 obtain ⟨s,K,L,N,X,h,l,hn,hx⟩:=NSA.Pin27.reps₄ z.k z.L z.n x
 obtain ⟨r,Q,hk⟩:=(rep_std s ℕ).exists_rep k
 have h:=h.reidx r
 have l:=l.reidx r
 have hn:=hn.reidx r
 have hx:=hx.reidx r
 have n:=rep_std r.stage ℕ
 have m:=rep_mat h l l
 have a:=rep_arr n m
 have t:=rep_arr a (rep_std r.stage Prop)
 let cost (i) (j:ℕ):=X (r i)+((Q i:ℝ)-j)*((Q i:ℝ)+1)⁻¹
 let law (i) (j:ℕ) (A:Reel82 (K (r i)) (L (r i))):=
  (∀ o,A (o % (2^j))=A o)∧ ∀ o,Integral (A o)∧ rowHt (A o)/N (r i)≤ cost i j
 obtain ⟨p,g⟩:=(rep_arr n t).exists_represented law
 refine ⟨p,fun j b=>?_⟩
 obtain ⟨u,J,v⟩:=n.exists_rep j
 obtain ⟨w,B,e⟩:=(a.reidx u).exists_rep b
 have p1:=rep_ieval (n.reidx u) (t.reidx u) (g.reidx u) v
 have p2:=rep_ieval ((a.reidx u).reidx w) (rep_std w.stage Prop) (p1.reidx w) e
 have h:=(h.reidx u).reidx w
 have l:=(l.reidx u).reidx w
 have v:=v.reidx w
 have c:=phnat (α:=ℝ) ((hk.reidx u).reidx w)
 have bnd:=pa ((hx.reidx u).reidx w) (pm (ps c (phnat v)) (Lift.rep_map Inv.inv (pa c (po _))))
 have dn:=phnat (α:=ℝ) ((hn.reidx u).reidx w)
 have R:=rep_std w.stage ℕ
 have M:=rep_mat h l l
 have f:=tr_all _ _ (fun o=>z.toParams.Calm (toll x k j) (b o))
  (fun i=>fun o=>Integral (B i o)∧ rowHt (B i o)/N (r (u (w i)))≤ cost (u (w i)) (J (w i)))
  R (fun _ y _ ho=>
   let hh:=h.reidx y
   let ll:=l.reidx y
   let T:=rep_ieval (R.reidx y) (M.reidx y) (e.reidx y) ho
   tr_and _ _ _ _ (rep_OK hh ll ll T) (ple (pd (rep_ht hh ll ll T) (dn.reidx y)) (bnd.reidx y)))
 exact (tr_and _ _ _ _ (beat82 h l v e) f).trans (rep_truth p2).symm
variable [PlusPage z]
section
variable {f:z.Ribbon} {k:(F82 ℕ)} (r:Polar.Ready z.G k) (fit:f.Fit k)
 (hs:z.Live s) (h:m.Full U) (heard:m.Hear U s)
 (preserve: ∀ j<k,(z.br s (f.gate j)).image (m.reach U s.mu)≤ m.reach U s.mu)
include r fit hs h heard preserve
set_option maxHeartbeats 3400000 in
lemma stable_ok {A} (o:z.OkB A) (c:z.d.Mod (z.htB A)):
   (z.br s A).image (m.reach U s.mu)≤ m.reach U s.mu:=by
 obtain ⟨a,calm,beat,eq⟩:=Params.Ribbon.unpack fit A o
 let ok j b:=z.Beat j b∧z.CalmReel (toll (z.htB A) k j) b
 obtain ⟨next,en⟩:=next82 z (Polar.samples k)
 have lok:Legal ok:=by
   obtain ⟨p,e⟩:=test82 z (z.htB A) k
   rw [show ok=fun j a=>a∈p j by funext j a; exact propext (e j a)]
   refine legal_fun fun _ _ u=>plot_fun fun J r _ v=>?_
   have b:=(legal_ieval_const p).map (u.reindex r)
   exact legal_truth.map ((((legal_ieval.map (legal_auto z.Reel J)).app (legal_auto (fixed Prop) J)).app b).app v)
 have lop:Legal (fun b=>z.br s (f.read b)):=by
   refine legal_fun fun J _ v=>?_
   apply (z.legal_br.map (legal_auto s J)).app
   unfold Params.Ribbon.read
   exact Transfer.Prog.plot_read _ _ _ (Transfer.Prog.plot_push _ _
     (Transfer.Prog.plot_push _ _ (legal_auto _ J) v) (legal_auto f J))
 have:Flat (z.X s):=m.flat hs.mu
 rw [← eq]
 refine Polar.stable r _ ok (fun b=>z.br s (f.read b)) next ?_ ?_ a
   ⟨beat,by simpa [toll] using calm⟩ lok lop
 · intro b p
   rw [f.flat b p.1]
   exact heard.ver h hs (p.2 0).1
     (B35.down (toll_mod c ((hnatCast_le (α:=ℝ)).mp (by rw [hnatCast_zero]; exact natPos82 k))) (z.ht_nonneg _) (p.2 0).2)
 · intro j b e p
   simp only [en]
   refine ⟨fun i=>⟨Params.Ribbon.beat_wind _ _ _,p.2.wind _ _
     (toll_step (Runner.mod_val i r.samples_mod) r.mod _ _)⟩,
     phrase r.samples_mod f hs j b p.1 (preserve j e) p.2 (toll_mod c (hnat_lt.mp e))⟩
lemma stable_br {A} (cheap:z.CheapB A):
  (z.br s A).image (m.reach U s.mu)≤ m.reach U s.mu:=by
 obtain ⟨b,b0,w,o,g,p⟩:=z.clearB A
 have bb:=z.ok_scalar w
 have u:=Scale.Mod.add (G:=z.d) cheap (((invSmall82 z).mono (dSharp82 z)).mod)
 have t:z.d.Mod (z.ht (z.scalar b)):=B35.down u (z.ht_nonneg _) ((z.ht_scalar b).trans g)
 have c:z.Cheap (z.scalar b):=B35.down t (z.price_nonneg _) (z.price_le bb)
 have inj:=(z.ver_scalar_bijective hs c b0).1
 have carry:(z.ver s (z.scalar b)).image (m.reach U s.mu)=m.reach U s.mu:=by
  apply Sub.eq_of_le_of_dim_ge (heard.ver h hs bb t)
  rw [inj.dim_image]
 rw [← Sub.leak_eq_zero,← inj.leak_image,carry,← Hom.image_comp,
  ← z.br_smul hs c cheap,Sub.leak_eq_zero]
 exact stable_ok r fit hs h heard preserve o (B35.down u (z.htB_nonneg _) p)
end
end Marquee
end OAI.NumberTheory.RankCircuits.Square
end
end
section
open OAI.NumberTheory.RankCircuits.NSA.Transfer OAI.NumberTheory.RankCircuits.NSA.Transfer.Prog
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square
open NSA Growth HX Obj Dense NSA.Pin35
namespace Bench
open Classical
abbrev Axis (n:(F82 ℕ)):=HFin (n^2+1)
abbrev Row (n:(F82 ℕ)):=(NSA.ProdObj (Axis n) ((NSA.ProdObj (Axis n) (Axis n))))
variable {n:(F82 ℕ)}
def step (i:Axis n):=(hval i:(F82 ℝ))/n
set_option maxHeartbeats 2700000 in
lemma round (hp:(0:(F82 ℝ))<n) (x:(F82 ℝ)) (hx:0≤x) (h:x≤n):
   (∃ i:Axis n,step i≤x∧x≤ step i+(n:(F82 ℝ))⁻¹)∧
   ∃ i:Axis n,x≤ step i∧step i≤x+(n:(F82 ℝ))⁻¹:=by
 revert hp hx h; refine (ask (ad (ad start n) x) _).use ?_; rintro ⟨⟨_,n⟩,x⟩ hp hx h
 have hi:x*n≤(n:ℝ)^2:=by rw [sq]; gcongr
 have lo:0≤x*n:=mul_nonneg hx hp.le
 constructor
 · have a:=Nat.floor_le lo
   refine ⟨⟨_,Nat.lt_succ_of_le ?_⟩,(div_le_iff₀ hp).mpr a,?_⟩
   · exact_mod_cast a.trans hi
   rw [← one_div,← add_div]
   exact (le_div_iff₀ hp).mpr (Nat.lt_floor_add_one _).le
 · refine ⟨⟨_,Nat.lt_succ_of_le (Nat.ceil_le.mpr ?_)⟩,
     (le_div_iff₀ hp).mpr (Nat.le_ceil _),(div_le_iff₀ hp).mpr ?_⟩
   · push_cast; exact hi
   rw [add_mul,inv_mul_cancel₀ hp.ne']
   exact (Nat.ceil_lt_add_one lo).le
def shape (a b t:(F82 ℝ)):Slot:=
 (zv82 (zu82 (zu82 (zu82 Prog.empty (fun ρ=>ℝ) a) (fun ρ=>ℝ) b) (fun ρ=>ℝ) t) (fun ρ=>Stamp) (fun ρ=>if h:0<ρ.1.1.2∧ρ.1.1.2<ρ.1.2∧ρ.1.2≤2*ρ.1.1.2∧0<ρ.2 then (⟨⟨ρ.1.1.2,ρ.1.2,h.1,h.2.1⟩,ρ.2,h.2.2.2,h.2.2.1⟩:Stamp) else default) (fixed Stamp) (zc82 (fun _=>zx82 a _ (zs82 ℝ) (fun _ h5=>zx82 b _ (zs82 ℝ) (fun _ h7=>zx82 t _ (zs82 ℝ) (fun _ h9=>zb82 (zf82 (zp82 (zp82 (zp82 zm82 h5) h7) h9) (zs82 Stamp))))))))
def chair (r:Row n):=
 shape (step (ifst r)) (step (ifst (isnd r))) (step (isnd (isnd r)))
set_option maxHeartbeats 2000000 in
lemma shaped {a b t} (h:0<a∧a<b∧b≤2*a∧0<t):
  (shape a b t).a=a∧(shape a b t).b=b∧(shape a b t).t=t:=by
 revert h; refine (ask (ad (ad (ad start a) b) t) _).use ?_; rintro ⟨⟨⟨_,a⟩,b⟩,t⟩ h
 dsimp only; push_cast at h; rw [dite_eq_left h]; exact ⟨rfl,rfl,rfl⟩
lemma log (s:Slot):s.ell=hlog s.b- hlog s.a:=by
 refine (ask (ad start s) _).use ?_;rintro ⟨_,s⟩;exact Real.log_div s.pos'.ne' s.pos.ne'
set_option maxHeartbeats 1600000 in
lemma inside (G:Scale) (g:(Much82 (G.v) (1) ((n:(F82 ℝ))))) {s:Slot} (hs:s.Mod G)
  (w:G.res s.mu≠0):
  ∃ r:Row n,chair r≤ s∧G.res (chair r).mu=G.res s.mu:=by
 have hp:(0:(F82 ℝ))<n:=by
  refine lt_of_le_of_ne ?_ (Ne.symm (Much.nonzero g))
  refine (ask (ad start n) _).use ?_; rintro ⟨_,n⟩; exact Nat.cast_nonneg _
 obtain ⟨i,ia,ib⟩:=(round hp s.a s.a_pos.le (K36.cap hs.1 g hp).le).2
 obtain ⟨j,ja,jb⟩:=(round hp s.b s.b_pos.le (K36.cap (Slot.mb36 hs) g hp).le).1
 obtain ⟨k,ka,kb⟩:=(round hp s.t s.t_pos.le (K36.cap hs.2.2 g hp).le).1
 refine ⟨ipair i (ipair j k),?_⟩
 simp only [chair,ifst_ipair,isnd_ipair]
 let t:=shape (step i) (step j) (step k)
 change t≤ s∧G.res t.mu=_
 have q:s.ell*s.a≤ s.b- s.a:=by
  refine (ask (ad start s) _).use ?_; rintro ⟨_,s⟩
  change s.ell*s.a≤ s.b-s.a
  rw [← le_div_iff₀ s.pos,sub_div,div_self s.pos.ne']
  exact Real.log_le_sub_one_of_pos (div_pos s.pos' s.pos)
 have d:=B35.bigInv (g:=G) g
 have nd: ¬G.Tiny s.mu:=fun h=>w (B35.resTiny h)
 have ti:step i< step j:=by
  apply lt_of_not_ge
  intro ji
  have e:G.Tiny (s.ell*s.a):=
    Grow.trans_much (Grow.of_abs_le (by
     rw [abs_of_pos (mul_pos s.ell_pos s.a_pos)]
     exact q.trans ((by linarith only [ib,jb,ji]:s.b-s.a≤(n:Hy ℝ)⁻¹+(n:Hy ℝ)⁻¹).trans (le_abs_self _)))) (d.add d)
  have f:=e.mul_mod hs.2.1
  rw [mul_inv_cancel_right₀ s.a_pos.ne'] at f
  apply nd
  rw [Slot.mu,mul_comm]
  exact f.mul_mod hs.2.2
 have tk:0<step k:=by
  apply lt_of_not_ge
  intro h
  apply nd
  have m:=mul_le_of_le_one_right s.t_pos.le s.ell_lt.le
  exact Grow.trans_much (Grow.of_abs_le (by
    rw [abs_of_pos s.mu_pos]
    exact m.trans ((kb.trans (add_le_of_nonpos_left h)).trans (le_abs_self _)))) d
 obtain ⟨ta,tb,tt⟩:t.a=step i∧t.b=step j∧t.t=step k:=shaped
  ⟨s.a_pos.trans_le ia,ti,ja.trans (s.b_le.trans (mul_le_mul_of_nonneg_left ia zero_le_two)),tk⟩
 have close {a b:Hy ℝ} (l:a≤b) (u:b≤a+(n:Hy ℝ)⁻¹):Eq82 G.v b a:=by
  refine Grow.trans_much (Grow.of_abs_le ?_) d
  rw [abs_of_nonneg (sub_nonneg.mpr l)]
  exact (sub_le_iff_le_add'.mpr u).trans (le_abs_self _)
 have tsi:Eq82 G.v s.t t.t:=by rw [tt];exact close ka kb
 have ell:Eq82 G.v s.ell t.ell:=by
  rw [log,log]
  exact AlmostEq.sub
    (log_close s.b_pos t.b_pos (Slot.mi36 hs s.lt.le) (by rw [tb];exact close ja jb))
    (log_close s.a_pos t.a_pos hs.2.1 (by rw [ta];exact AlmostEq.symm (close ia ib)))
 have me:Eq82 G.v s.mu t.mu:=AlmostEq.mul tsi ell hs.2.2 (B35.down G.mod_one s.ell_pos.le s.ell_lt.le)
 rw [Slot.le_def,HB.subset]
 exact ⟨⟨⟨ia.trans ta.symm.le,tb.le.trans ja⟩,tt.le.trans ka⟩,
  ((Scale.res_eq_iff (Slot.mu35 hs) (B35.subeq me (Slot.mu35 hs))).mpr me).symm⟩
end Bench
lemma Params.Extra.inner {z:Params} {s t} (hs:z.Extra s) (e:t≤ s):z.Extra t:=by
 rw [Slot.le_def,HB.subset] at e
 exact ⟨e.2.trans hs.1,(inv_anti₀ s.a_pos e.1.1).trans hs.2.1,e.1.2.trans hs.2.2⟩
namespace Marquee
variable {z:Plates true} {s t:Slot} {x y:(F82 ℝ)} {m:Marquee z} {U:(z.V 1).Sub}
variable [Pages z] [PlusPage z]
lemma inner_res (h:m.Full U) (hs:z.Extra s)
   (e:t≤ s) (eq:z.G.res t.mu=z.G.res s.mu) (ht:m.Hear U t):
   (z.res s t).Injective∧(z.res s t).image (m.reach U s.mu)=m.reach U t.mu:=by
 have g:=hs.inner e
 have surj:(z.res s t).Surjective:=by
   have id:=z.plus_res hs e (m.matinee g)
   rw [z.plus_ev_self g] at id
   intro _ y
   refine ⟨z.ev s t.mu y,?_⟩
   rw [← Hom.comp_apply,id,Hom.id_apply]
 have inj:(z.res s t).Injective:=by
   rw [Hom.injective_iff_dim_le_rank,z.dim_V_mass (m.matinee hs),← eq,
    ← z.dim_V_mass (m.matinee g)]
   exact Hom.surjective_iff_dim_le_rank.mp surj
 refine ⟨inj,Sub.eq_of_le_of_dim_ge ?_ ?_⟩
 · have a:=z.plus_res hs e (m.matinee hs)
   rw [z.plus_ev_self hs,Hom.comp_id] at a
   rw [a]; exact ht.low h g (m.matinee hs) ((le_add_of_nonneg_right zero_le_one).trans hs.ports)
 · rw [inj.dim_image,h.length (m.matinee g),h.length (m.matinee hs),eq]
def Tuned (m:Marquee z) (U:(z.V 1).Sub) (s:Slot):=
 m.Hear U s∧(z.Live s→ ∀ A,z.CheapB A→
  (z.br s A).image (m.reach U s.mu)≤ m.reach U s.mu)
lemma tune (h:m.Full U) (hs:z.Extra s)
   {n:(F82 ℕ)} (g:(Much82 (z.G.v) (1) ((n:(F82 ℝ)))))
   (tune: ∀ r:Bench.Row n,z.Extra (Bench.chair r)→m.Tuned U (Bench.chair r)):
   m.Tuned U s:=by
 by_cases w:z.G.res s.mu=0
 · have e:m.reach U s.mu= ⊤ :=by
     apply Sub.eq_of_le_of_dim_ge le_top
     rw [Sub.dim_top,z.dim_V_mass (m.matinee hs),w,mul_zero]
     exact Sub.dim_nonneg _
   constructor
   · unfold Hear; rw [e]; exact le_top
   · intro _ _ _; rw [e]; exact le_top
 have d:z.d≤z.G:=(B35.gap z.gaps_d.2 z.gaps.2.2.2.1).trans
   (z.gaps.2.2.2.2.1.trans z.gaps.2.2.2.2.2).le
 have v:z.G.Mod z.bar:=z.gaps.2.2.2.1.mono (z.gaps.2.2.2.2.1.trans z.gaps.2.2.2.2.2).le
 have f:=K36.cap (K36.same z.slotCap) z.gaps_slotCap.2.2 (zero_lt_one.trans z.gaps_floorWide.1)
 have b:=K36.cap (K36.same z.floorWide) z.ledge_gaps.2.1 z.basic.v_pos
 have u:=K36.cap (K36.same z.basic.v) z.loft_gaps.2.1 (zero_lt_one.trans z.loft_gaps.1)
 have m0:=m.stage.2.mono d
 have lp:z.loft≤z.ports:=le_trans (by nlinarith only[z.loft_gaps.1]) z.ports_bounds.1
 have sm:s.Mod z.G:=⟨B35.down m0 s.a_pos.le
   ((s.lt.le.trans hs.2.2).trans (((f.trans b).trans u).le.trans lp)),
   B35.down (by rw [sq];exact v.mul v:z.G.Mod (z.bar^2)) (inv_pos.mpr s.a_pos).le hs.2.1,
   B35.down m0 s.t_pos.le (hs.1.trans lp)⟩
 obtain ⟨r,e,eq⟩:=Bench.inside z.G g sm w
 have k:=tune r (hs.inner e)
 obtain ⟨inj,im⟩:=inner_res h hs e eq k.1
 constructor
 · unfold Hear
   rw [← Sub.leak_eq_zero,← inj.leak_image,im,← Hom.image_comp,z.plus_res hs e m.stage,
     Sub.leak_eq_zero]
   exact k.1
 · intro l A c
   rw [← Sub.leak_eq_zero,← inj.leak_image,← Hom.image_comp,z.res_br l e c,
     Hom.image_comp,im,Sub.leak_eq_zero]
   exact k.2 (l.mono e) A c
end Marquee
end OAI.NumberTheory.RankCircuits.Square
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square
open NSA Growth HX Obj Dense
open Classical NSA.Pin35
namespace Params
private theorem build82 {n x:fixed ℕ} (h:x<n):∃ i:HFin n,hval i=x:=by
 obtain ⟨j,a,b,f,g⟩:=pair_rep_hy n x
 obtain ⟨r,_,l⟩:=reindex_of_eventually ((plt g f).mp h)
 obtain ⟨i,k⟩:=((rep_hfin f).reidx r).exists_represented (fun t=>⟨b (r t),l t⟩)
 exact ⟨i,(rep_hval (f.reidx r) k).unique (g.reidx r)⟩
variable (z:Params)
abbrev Selector (k n:(F82 ℕ)):=
 (NSA.ProdObj ((fixed (Fin 4))) ((NSA.ProdObj (z.paddles) ((NSA.ProdObj (HFin k) ((NSA.ProdObj (Bench.Row n) (z.Ports))))))))
abbrev Guards (k n):=(NSA.ProdObj (z.Selector k n) (z.Ports))
instance:Nonempty z.Ports:=by
 have hp:0<z.ports:=by
  refine (hnatCast_lt (α:=ℝ)).mp ?_
  rw [hnatCast_zero]
  exact lt_of_lt_of_le (by positivity) z.ports_bounds.1
 exact ⟨(build82 hp).choose⟩
instance:Nonempty z.paddles:=by
 have p:0<z.depth+1:=by
  generalize z.depth=u
  refine (NSA.Pin35.ask (NSA.Pin35.ad NSA.Pin35.start u) _).use ?_
  rintro ⟨_,u⟩;exact Nat.succ_pos _
 exact ⟨ipair (build82 p).choose (std (false,false,false))⟩
instance bench_nonempty (n):Nonempty (Bench.Row n):=by
 have p:0<n^2+1:=by
  refine (NSA.Pin35.ask (NSA.Pin35.ad NSA.Pin35.start n) _).use ?_
  rintro ⟨_,n⟩;exact Nat.succ_pos _
 let q:Bench.Axis n:=(build82 p).choose
 exact ⟨ipair q (ipair q q)⟩
end Params
namespace Marquee
variable {z:Plates true} {s t:Slot} {x y:(F82 ℝ)} {m:Marquee z} {U:(z.V 1).Sub}
variable (m) (f:z.Ribbon) (k n:(F82 ℕ))
structure Rig:Prop where
 pos:0<k
 dial:m.Dial k
 fit:f.Fit k
 big:(Much82 (z.G.v) (1) ((n:(F82 ℝ))))
def branchChoice (s:Slot) (tag:Hy (Fin 4)) (j:(F82 ℕ)):=
 if tag=std 3∧z.Live s then (z.br s (f.gate j)).comp (z.ev s z.ports)
 else z.ev s z.ports
private lemma slotLegal82 {J:Probe} {s:J→Slot} (h:Plot s) (a b c:Hy ℝ):
  Plot (fun i=>(s i).b≤a∧ (s i).a⁻¹≤b∧ (s i).t≤c):=by
 have le {x:J→Hy ℝ} (p:Plot x) (t:Hy ℝ):Plot (fun i=>x i≤t):=
  legal_truth.map (Lift.plot_map₂ (· ≤ ·) p (legal_auto t J))
 have r:=Lift.plot_map Stamp.toBand h
 exact (legal_and.map (le (Lift.plot_map Band.b r) a)).app
  ((legal_and.map (le (Lift.plot_map Inv.inv (Lift.plot_map Band.a r)) b)).app (le (Lift.plot_map Stamp.t h) c))
private lemma tagLegal82 {J:Probe} {x:J→Hy (Fin 4)} (h:Plot x) (a:Fin 4):
  Plot (fun i=>x i=std a):=
 ((legal_internal_eq.map (legal_auto (fixed (Fin 4)) J)).app h).app (legal_auto (std a) J)
set_option maxHeartbeats 1000000 in
lemma legal_branchChoice:Legal (branchChoice f):=by
 refine legal_fun fun _ _ a=>plot_fun fun _ r _ b=>plot_fun fun J u j c=>?_
 have x:=(a.reindex r).reindex u
 have test:=(legal_and.map (tagLegal82 (b.reindex u) 3)).app (slotLegal82 x z.slotCap z.slotCap z.slotCap)
 have g:Plot (fun i=>f.gate (j i)):=by
  unfold Params.Ribbon.gate
  exact Transfer.Prog.plot_read _ _ _ (Transfer.Prog.plot_push _ _ (legal_auto _ J) c)
 have v:=(z.legal_ev.map x).app (legal_auto (z.ports:Hy ℝ) J)
 have w:=z.legal_X.map x
 exact plot_ite test (((((Hom.legal_comp.map (legal_auto (z.V z.ports) J)).app w).app w).app
  ((z.legal_br.map x).app g)).app v) v
def pick (tag:Hy (Fin 4)) (pad:z.paddles) (j:(F82 ℕ)) (s:Slot) (i:z.Ports):=
 if tag=std 0 then m.ad pad
 else if tag≠std 1∧z.Extra s then z.voice s (branchChoice f s tag j) i
 else z.vx 1 z.ports (z.natMat (z.tinyNotch j))
def select (a:z.Selector k n):=
 let b:=isnd a
 let c:=isnd b
 let d:=isnd c
 m.pick f (ifst a) (ifst b) (hval (ifst c)) (Bench.chair (ifst d)) (isnd d)
set_option maxHeartbeats 700000 in
private lemma chairLegal82:Legal (@Bench.chair n):=by
 refine legal_fun fun J _ a=>?_
 have st {x:J→Bench.Axis n} (h:Plot x):Plot (fun i=>Bench.step (x i)):=
  Lift.plot_map₂ (fun i j:ℝ=>i/j) (Lift.plot_map (fun i:ℕ=>(i:ℝ)) (NSA.P743Read.indexLeg.map h)) (legal_auto (n:Hy ℝ) J)
 have l:=st (legal_ifst.map a)
 have d:=legal_isnd.map a
 have u:=st (legal_ifst.map d)
 have v:=st (legal_isnd.map d)
 unfold Bench.chair Bench.shape
 exact Transfer.Prog.plot_read _ _ _ (Transfer.Prog.plot_push _ _
  (Transfer.Prog.plot_push _ _ (Transfer.Prog.plot_push _ _ (legal_auto _ J) l) u) v)
set_option maxHeartbeats 1400000 in
lemma legal_pick:Legal (m.pick f):=by
 refine legal_fun fun _ _ a=>plot_fun fun _ k _ b=>plot_fun fun _ r _ c=>
   plot_fun fun _ t _ d=>plot_fun fun J u _ e=>?_
 have tag:=(((a.reindex k).reindex r).reindex t).reindex u
 have pad:=((b.reindex r).reindex t).reindex u
 have j:=(c.reindex t).reindex u
 have s:=d.reindex u
 have le {x:J→Hy ℝ} (p:Plot x) (v:Hy ℝ):Plot (fun i=>x i≤v):=
   legal_truth.map (Lift.plot_map₂ (· ≤ ·) p (legal_auto v J))
 have band:=Lift.plot_map Stamp.toBand s
 have extra:=(legal_and.map (le (Lift.plot_map Stamp.t s) z.loft)).app
   ((legal_and.map (le (Lift.plot_map Inv.inv (Lift.plot_map Band.a band)) (z.bar^2))).app
    (le (Lift.plot_map Band.b band) z.slotCap))
 have test:=(legal_and.map (legal_not.map (tagLegal82 tag 1))).app extra
 have choice:=(((legal_branchChoice f).map s).app tag).app j
 have v:=legal_auto (2:Hy ℕ) J
 have w:=Lift.plot_map₂ (fun x y:ℕ=>x^y) v
   (Lift.plot_map₂ (fun x y:ℕ=>x % y) (Lift.plot_map₂ (fun x y:ℕ=>x^y) v j) (legal_auto (logUnit z.n) J))
 refine plot_ite (tagLegal82 tag 0) (m.legal_ad.map pad) (plot_ite test ?_ ?_)
 · exact ((z.legal_voice.map s).app choice).app e
 · exact ((z.legal_vx.map (legal_auto 1 J)).app (legal_auto (z.ports:Hy ℝ) J)).app (Plates.plotMat82 z w)
lemma legal_select:Legal (m.select f k n):=by
 refine legal_fun fun _ _ a=>?_
 have b:=legal_isnd.map a
 have c:=legal_isnd.map b
 have d:=legal_isnd.map c
 exact (((((m.legal_pick f).map (legal_ifst.map a)).app (legal_ifst.map b)).app
  (NSA.P743Read.indexLeg.map (legal_ifst.map c))).app ((chairLegal82 n).map (legal_ifst.map d))).app (legal_isnd.map d)
variable [Pages z]
def alarm (a:z.Guards k n):=m.peel (m.select f k n (ifst a)) (isnd a)
lemma legal_alarm:Legal (m.alarm f k n):=by
 exact legal_fun fun _ _ a=>(m.legal_peel.map ((m.legal_select f k n).map (legal_ifst.map a))).app (legal_isnd.map a)
structure Attuned (m:Marquee z) (U:(z.V 1).Sub):Prop where
 full:m.Full U
 level:z.height U.zone=0
 hear: ∀ s,z.Extra s→m.Tuned U s
variable {m f k n}
variable [PlusPage z]
lemma play (rig:m.Rig f k n) (level:z.height U.zone=0)
  (preserve: ∀ a,(m.alarm f k n a).image U≤U):m.Attuned U:=by
 have cue (tag pad) (j:HFin k) (r:Bench.Row n) (i):
    m.Cue U (m.pick f tag pad (hval j) (Bench.chair r) i):=by
  intro out
  simpa only [alarm,select,ifst_ipair,isnd_ipair] using preserve
    (ipair (ipair tag (ipair pad (ipair j (ipair r i)))) out)
 obtain ⟨j₀⟩:Nonempty (HFin k):=by
  exact ⟨(Params.build82 rig.pos).choose⟩
 let p:z.paddles:=Classical.ofNonempty
 let r₀:Bench.Row n:=Classical.ofNonempty
 let i₀:z.Ports:=Classical.ofNonempty
 have inj {i j:Fin 4} (h:i≠j):std i≠std j:=by
  exact (std_injective (α:=Fin 4)).ne h
 have h:m.Full U:=by
  apply m.full U rig.dial
  · intro j
    have c:=cue (std 1) p j r₀ i₀
    rwa [pick,ite_eq_right (inj (by decide)),ite_eq_right (fun h=>h.1 rfl)] at c
  · intro pad
    have c:=cue (std 0) pad j₀ r₀ i₀
    rwa [pick,ite_eq_left rfl] at c
 refine ⟨h,level,fun _ hs=>tune h hs rig.big ?_⟩
 intro r hr
 have listenR:m.Hear U (Bench.chair r):=by
  apply listen hr
  intro i
  have c:=cue (std 2) p j₀ r i
  rwa [pick,ite_eq_right (inj (by decide)),ite_eq_left ⟨inj (by decide),hr⟩,branchChoice,
    ite_eq_right (fun h=>inj (by decide) h.1)] at c
 refine ⟨listenR,?_⟩
 intro l A cheap
 refine stable_br rig.dial.test rig.fit l h listenR ?_ cheap
 intro j hj
 obtain ⟨i,rfl⟩: ∃ i:HFin k,hval i=j:=Params.build82 hj
 apply listen_br h l
 intro out
 have c:=cue (std 3) p i r out
 rwa [pick,ite_eq_right (inj (by decide)),ite_eq_left ⟨inj (by decide),hr⟩,branchChoice,
  ite_eq_left ⟨rfl,l⟩] at c
omit [PlusPage z] in
lemma spread_mass:z.mass (m.spread U).zone=U.dim:=
 congrArg Sub.dim (m.reach_one U)
omit [Pages z] [PlusPage z] in
lemma Full.strut (h:m.Full U) (A):
  (m.spread U).zone.image (m.grid.strut A)≤(m.spread U).zone:=by
 erw [← m.hub.zone_byMap_image m.hub]
 exact Sub.zone_le.mpr (h A)
lemma Attuned.radix (a:m.Attuned U):RadixSync m.grid m.W (m.spread U).zone where
 ht:=m.height_spread U a.level
 track A:=by rw [← m.table]; exact a.full.strut _
 dim_restrict wx:=by rw [spread_mass,mul_comm]; exact a.full.length wx
 ev hs:=(a.hear _ hs.offstage).1.ev a.full hs
 ev_extra hs x0 x1:=by
  have e:=x1.trans ((le_add_of_nonneg_right zero_le_two).trans z.ports_bounds.1)
  exact (a.hear _ hs).1.low a.full hs ⟨x0,B35.down m.stage.2 x0 e⟩ e
 br hs:=(a.hear _ hs.offstage).2 hs _
 dim:=by erw [← Sub.dim_zone,dim_spread,spread_mass]
 strut:=a.full.strut
end Marquee
end OAI.NumberTheory.RankCircuits.Square
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Sharp
open Real Stage
namespace Resolution
variable {r:Resolution} {K:Type} [Field K] {Ω:Type}
abbrev Pair (r:Resolution):=r.out.I×r.out.I
lemma pair_size:Fintype.card r.Pair≤exp (2*10^10*r.p):=by
 rw[Fintype.card_prod];push_cast
 exact (mul_le_mul r.out_size r.out_size (by positivity) (exp_pos _).le).trans
  (by rw[←exp_add];exact exp_le_exp.mpr (le_of_eq (by ring)))
namespace Triangle
structure Compatible (t:r.Triangle) (b:r.Pair) (v:Trio ℝ):Prop extends Interior v where
 left: |v.avg t.left.s- r.out.label b.1| ≤ 4*r.eta
 right: |v.avg t.right.s- r.out.label b.2| ≤ 4*r.eta
variable {t:r.Triangle} {b:r.Pair} {u v:Trio ℝ}
private lemma cramer (s t:Trio ℝ) (e:u.total=v.total):
  (u 0- v 0)*det s t=
   (u.avg s- v.avg s)*(t 1- t 2)- (u.avg t- v.avg t)*(s 1- s 2)
  ∧ (u 1- v 1)*det s t=
   (u.avg t- v.avg t)*(s 0- s 2)- (u.avg s- v.avg s)*(t 0- t 2):=by
 have h:u 2=v.total- u 0- u 1:=by unfold Trio.total at*;linarith only[e]
 simp only[Trio.avg,h,Trio.total,det]
 constructor<;> ring
private lemma det_small {x D a b s t:ℝ}
  (eq:x*D=a*t- b*s) (sep:r.gap^2≤ |D|)
  (ha: |a| ≤ 8*r.eta) (hb: |b| ≤ 8*r.eta)
  (hs: |s| ≤ 6*r.radius) (ht: |t| ≤ 6*r.radius):
  |x| ≤ exp (-r.p)/2:=by
 have small:2*(8*r.eta)*(6*r.radius)≤exp (-r.p)/2*r.gap^2:=by
  unfold eta radius gap
  have h:(192:ℝ)≤exp 192:=by linarith only[add_one_le_exp 192]
  rw[show 2*(8*exp (-(10^9)*r.p))*(6*exp (10^7*r.p))=
   192*(exp (-(10^9)*r.p)*exp (10^7*r.p))/2 by ring,
   div_mul_eq_mul_div,sq]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  apply le_trans (mul_le_mul_of_nonneg_right h (by positivity))
  simp only[←exp_add]
  exact exp_le_exp.mpr (by linarith only[r.big])
 rw[←mul_le_mul_iff_of_pos_right ((pow_pos r.gap_pos 2).trans_le sep:0< |D|),←abs_mul,eq]
 refine (abs_sub ..).trans ?_
 rw[abs_mul,abs_mul]
 refine (add_le_add (mul_le_mul ha ht (abs_nonneg _) (by have:=r.eta_pos;positivity))
  (mul_le_mul hb hs (abs_nonneg _) (by have:=r.eta_pos;positivity))).trans ?_
 refine le_trans ?_ (mul_le_mul_of_nonneg_left sep (by positivity:0≤exp (-r.p)/2))
 linarith only[small]
lemma Compatible.close (hu:t.Compatible b u) (hv:t.Compatible b v):
  ∀ j,|u j- v j| ≤ exp (-r.p):=by
 have e:=hu.total.trans hv.total.symm
 obtain ⟨p,q⟩:=cramer t.left.s t.right.s e
 have hs: |u.avg t.left.s- v.avg t.left.s| ≤ 8*r.eta:=by
  have a:=abs_le.mp hu.left
  have b:=abs_le.mp hv.left
  rw[abs_le];constructor<;> linarith only[a.1,a.2,b.1,b.2]
 have ht: |u.avg t.right.s- v.avg t.right.s| ≤ 8*r.eta:=by
  have a:=abs_le.mp hu.right
  have b:=abs_le.mp hv.right
  rw[abs_le];constructor<;> linarith only[a.1,a.2,b.1,b.2]
 have bd {a} (c:r.Stencil a) i: |c.s i- c.s 2| ≤ 6*r.radius:=by
  exact (abs_sub ..).trans ((add_le_add (c.bound i) (c.bound 2)).trans_eq (by ring))
 have h0:=det_small p t.sep hs ht (bd _ _) (bd _ _)
 have h1:=det_small q t.sep ht hs (bd _ _) (bd _ _)
 unfold Trio.total at e
 rw[abs_le] at h0 h1
 apply three<;> rw[abs_le]<;> constructor<;> linarith only[h0.1,h0.2,h1.1,h1.2,e]
lemma anchor (t:r.Triangle) (b:r.Pair):
   ∃ v,Interior v∧ ∀ u,t.Compatible b u→ ∀ j,|u j- v j| ≤ exp (-r.p):=by
 by_cases h: ∃ v,t.Compatible b v
 · obtain ⟨v,hv⟩:=h
   exact ⟨v,hv.toInterior,fun _ hu=>hu.close hv⟩
 ·exact ⟨fun _=>1/3,⟨fun _=>by norm_num,fun _=>by norm_num,
    by norm_num[Trio.total]⟩,fun _ hu=>(h ⟨_,hu⟩).elim⟩
end Triangle
namespace Stencil
variable {axis:Axis}
lemma avg_bound (c:r.Stencil axis) {v} (hv:Interior v):
  |v.avg c.s| ≤ 3*r.radius:=by
 have b j: |v j*c.s j| ≤ v j*(3*r.radius):=by
  rw[abs_mul,abs_of_nonneg (hv.nonneg _)]
  exact mul_le_mul_of_nonneg_left (c.bound j) (hv.nonneg _)
 unfold Trio.avg
 refine (abs_add_le ..).trans ((add_le_add (b 0)
  ((abs_add_le ..).trans (add_le_add (b 1) (b 2)))).trans_eq ?_)
 rw[←add_mul,←add_mul,←Trio.total,hv.total,one_mul]
variable {w:Watch K Ω} {X:Trio (Ω→K)} {c:r.Stencil axis}
 (n:ℕ) (p:w.R.Point)
lemma Near.mark (h:c.Near (2*r.eta) w X)
   (hl:c.l.axis≠spindle)
   {i:Trio w.R.I} {v} (hv:Interior v)
   (hi:∀ j,w.R.At (i j) (v j*p.r)):
   w.R.Mark c.l ((v.avg c.s- 2*r.eta)*p.r) (tri n p (diced i (w.triple X)))∧
   w.R.Mark (-c.l) ((-v.avg c.s- 2*r.eta)*p.r) (tri n p (diced i (w.triple X))):=by
 have pos j:=mul_nonneg (hv.nonneg j) p.pos.le
 constructor
 · let d:Trio ℝ:=fun j=>(c.s j- 2*r.eta)*(v j*p.r)
   have e:(v.avg c.s- 2*r.eta)*p.r=d.total:=by
     have h:=congrArg (fun z:ℝ=>z*(2*r.eta*p.r)) hv.total
     dsimp [Trio.total] at h
     dsimp [Trio.total,Trio.avg,d]
     linarith only[h]
   rw[e]
   exact tri.mark n p hl (fun j=>(h j).lo.slice (w.root _) (hi j) (pos j))
 · let d:Trio ℝ:=fun j=> -(c.s j+2*r.eta)*(v j*p.r)
   have e:(-v.avg c.s- 2*r.eta)*p.r=d.total:=by
     have h:=congrArg (fun z:ℝ=>z*(2*r.eta*p.r)) hv.total
     dsimp [Trio.total] at h
     dsimp [Trio.total,Trio.avg,d]
     linarith only[h]
   rw[e]
   exact tri.mark n p (l:= -c.l) hl (fun j=>(h j).hi.slice (w.root _) (hi j) (pos j))
def output (c:r.Stencil axis) (k:r.out.I):=
 Cuts.box c.l (r.out.label k) (r.out.right k)
lemma Near.label (h:c.Near (2*r.eta) w X) (hl:c.l.axis≠spindle)
   {i:Trio w.R.I} {v} (hv:Interior v)
   (hi:∀ j,w.R.At (i j) (v j*p.r)) {k}
   (hne:(c.output k).act _ (tri n p (diced i (w.triple X)))≠0):
   |v.avg c.s- r.out.label k| ≤ 4*r.eta:=by
 obtain ⟨lo,up⟩:=h.mark n p hl hv hi
 have rt:=tri.rate n p (diced i (w.triple X))
 have e:r.out.right k=r.out.label k+r.eta:=rfl
 have pr:=p.pos
 have sm:=r.eta_pos
 rw[abs_le]
 constructor<;> by_contra! bad<;> apply hne
 ·rw[output,Cuts.act,box_def,e,rt.high_zero up (by rw[←neg_mul];exact mul_lt_mul_of_pos_right (by linarith only[bad,sm]) pr),
     rt.high_zero up (by rw[←neg_mul];exact mul_lt_mul_of_pos_right (by linarith only[bad,sm]) pr),sub_self]
 ·rw[output,Cuts.act,box_def,e,rt.high_eq lo (mul_lt_mul_of_pos_right (by linarith only[bad,sm]) pr),
     rt.high_eq lo (mul_lt_mul_of_pos_right (by linarith only[bad,sm]) pr),sub_self]
lemma Near.cover (h:c.Near (2*r.eta) w X) (hl:c.l.axis≠spindle):
  ∑ k,(c.output k).act _ (w.tri n p X)=w.tri n p X:=by
 have both i:
    w.R.Mark c.l (-r.out.rad*p.r) (tri n p (diced i (w.triple X)))∧
    w.R.Mark (-c.l) (-r.out.rad*p.r) (tri n p (diced i (w.triple X))):=by
  by_cases zero:tri n p (diced i (w.triple X))=0
  ·rw[zero];exact ⟨Port.zero _,Port.zero _⟩
  obtain ⟨v,hv,hi⟩:=tri.shape n p (X:=w.triple X) (fun j=>w.pos _) zero
  obtain ⟨lo,up⟩:=h.mark n p hl hv hi
  refine ⟨lo.lower ?_,up.lower ?_⟩
  all_goals
    apply mul_le_mul_of_nonneg_right _ p.pos.le
    have b:=abs_le.mp (c.avg_bound hv)
    rw[show r.out.rad=8*r.radius from rfl]
    linarith only[b.1,b.2,r.eta_small,r.gap_le,r.radius_big]
 have t:=tri.triple n p (w.triple X)
 exact Mesh.cover _ p.pos (tri.rate n p (w.triple X))
  (l:=c.l) (t.port fun i=>(both i).1) (t.port fun i=>(both i).2)
end Stencil
namespace Triangle
variable {t:r.Triangle} {w:Watch K Ω} {X:Trio (Ω→K)}
 (n:ℕ) (p:w.R.Point)
def post (t:r.Triangle) (b:r.Pair):=
 (t.left.output b.1).thenDo (t.right.output b.2)
lemma post_length (t:r.Triangle) (b):(t.post b).length=2:=rfl
lemma Fits.sum (h:t.Fits w X):
  ∑ b,(t.post b).act _ (w.tri n p X)=w.tri n p X:=by
 rw[Fintype.sum_prod_type,Finset.sum_comm]
 simp only[post,Cuts.act,LinearMap.comp_apply,←map_sum,
  h.1.cover n p t.left_axis,h.2.cover n p t.right_axis]
lemma Fits.compatible (h:t.Fits w X)
   {b:r.Pair} {i:Trio w.R.I}
   (hne:(t.post b).act _ (tri n p (diced i (w.triple X)))≠0):
   ∃ v,t.Compatible b v∧ ∀ j,w.R.At (i j) (v j*p.r):=by
 obtain ⟨v,hv,hi⟩:=tri.shape n p (X:=w.triple X) (i:=i)
   (fun _=>w.pos _) (fun e=>hne (by rw[e,map_zero]))
 rw[post,Cuts.act,LinearMap.comp_apply] at hne
 refine ⟨v,⟨hv,h.1.label n p t.left_axis hv hi ?_,
   h.2.label n p t.right_axis hv hi ?_⟩,hi⟩
 ·exact fun e=>hne (by rw[e,map_zero])
 · have hOver:(t.right.output b.2).Over t.right.l.axis:=rfl
   have e:Function.Commute ((t.left.output b.1).act w.R) ((t.right.output b.2).act w.R):=
     hOver.comm_box t.diff _ _
   exact fun z=>hne (by rw[←e _,z,map_zero])
end Triangle
end Resolution
end OAI.NumberTheory.RankCircuits.Sharp
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Sharp
open Resolution Stage Real Filter
variable {K:Type} [Field K] {Ω:Type} {r:Resolution}
abbrev Share:={ v // Interior v }
abbrev Children (α:Type*):=Share→Trio α
def Spare (p:ℝ) {α:Type*} (v:α) (x:Children α):=
 ∀ (s:Share) (j),s.val j≤exp (-p)→x s j=v
set_option maxHeartbeats 1600000 in
structure Patch (K Ω:Type) [Field K] (r:Resolution) where
 tile:r.Tile K Ω
 box:r.Pair
 share:Share
 near u:tile.t.Compatible box u→ ∀ j,|u j- share.val j| ≤ exp (-r.p)
namespace Patch
variable (a:Patch K Ω r)
abbrev post:=a.tile.t.post a.box
def value (w:Watch K Ω) (n:ℕ) (p:w.R.Point) (Z:Trio (Ω→K)):=
 a.post.act _ (w.tri n p Z)
structure Replaces (w:Watch K Ω) (x:Children (Ω→K)) (Z:Trio (Ω→K)):Prop where
 read j:w.Reads (a.tile.cut j) (x a.share j) (Z j)
 spare j:a.share.val j≤exp (-r.p)→Z j=a.tile.x j
variable {a:Patch K Ω r} {w:Watch K Ω}
 {x y:Children (Ω→K)} {Z Z':Trio (Ω→K)}
lemma reference {v} (h:a.tile.Sound w v):
   a.Replaces w (fun _ _=>v) a.tile.x:=
 ⟨h.read,fun _ _=>rfl⟩
lemma Replaces.fits (h:a.Replaces w x Z):a.tile.t.Fits w Z:=
 Tile.fits h.read
variable (n:ℕ) (p:w.R.Point)
lemma triple (a:Patch K Ω r) (Z):
  w.R.Triple (fun i=>a.post.act _ (tri n p (diced i (w.triple Z))))
   (a.value w n p Z):=
 (tri.triple ..).map a.post.lin.tot
lemma Replaces.ink (h:a.Replaces w x Z) (h':a.Replaces w y Z') {c:w.R.Hue}
   (like: ∀ s j,c.Like (w.e (x s j)) (w.e (y s j))):
   c.ink (a.value w n p Z- a.value w n p Z'):=by
 refine ((a.triple n p Z).sub (a.triple n p Z')).port (fun i=> ?_)
 by_cases bad: ¬ ∃ u,a.tile.t.Compatible a.box u∧ ∀ j,w.R.At (i j) (u j*p.r)
 · have z:=not_ne_iff.mp (mt (h.fits.compatible n p) bad)
   have z':=not_ne_iff.mp (mt (h'.fits.compatible n p) bad)
   rw [z,z',sub_self]; exact c.ink.zero
 obtain ⟨u,hu,hi⟩:=not_not.mp bad
 rw [← map_sub]
 apply a.post.port c.all
 apply tri.ink
 intro j
 rcases (hu.nonneg j).eq_or_lt with z|pos
 · have e:a.share.val j≤exp (-r.p):=by linarith only [z,(abs_le.mp (a.near u hu j)).1]
   simp only [diced,Watch.triple,h.spare j e,h'.spare j e,sub_self]
   exact c.ink.zero
 · let q:w.R.Point:=⟨i j,_,mul_pos pos p.pos,hi j⟩
   change c.ink (q.e (w.e (Z j))- q.e (w.e (Z' j)))
   rw [h.read j q,h'.read j q,← map_sub]
   exact (a.tile.cut j).port c.all ((like _ _).dif q)
end Patch
def Funded (prec:ℝ) (w:Watch K Ω) (T:w.R.Track) (x:Children (Ω→K))
  (p:w.R.Point) (k:ℕ):=
 ∀ s:Share,∃ m:Trio ℕ,m.total=k∧
  (∀ j,s.val j≤exp (-prec)→m j=0)∧
  ∀ (j) (q:w.R.Point),|q.r/p.r- s.val j| ≤ exp (-prec)→
   T.port (m j) q.r (q.e (w.e (x s j)))
lemma Patch.Replaces.track {a:Patch K Ω r} {w:Watch K Ω}
   {x:Children (Ω→K)} {Z} {T:w.R.Track} {p:w.R.Point} {k} (n:ℕ)
   (h:a.Replaces w x Z) (hx:Funded r.p w T x p k):
   T.port k p.r (a.value w n p Z):=by
 obtain ⟨m,mk,small,paid⟩:=hx a.share
 refine (a.triple n p Z).port (fun i=> ?_)
 by_cases zero:a.post.act _ (tri n p (diced i (w.triple Z)))=0
 · rw [zero]; exact Port.zero _
 obtain ⟨u,hu,hi⟩:=h.fits.compatible n p zero
 apply a.post.port (T.all _ _)
 let d:Trio ℝ:=fun j=>u j*p.r
 have e:d.total=p.r:=by
   have t:=hu.total
   unfold Trio.total at*
   dsimp [d]
   rw [← add_mul,← add_mul,t,one_mul]
 rw [← mk,← e]
 apply tri.track
 intro j
 rcases (hu.nonneg j).eq_or_lt with z|pos
 · rw [small j (by linarith only [z,(abs_le.mp (a.near u hu j)).1]),show d j=0 by simp [d,← z]]
   exact T.free _
 · let q:w.R.Point:=⟨i j,_,mul_pos pos p.pos,hi j⟩
   have g:q.r/p.r=u j:=mul_div_cancel_right₀ _ p.pos.ne'
   change T.port (m j) q.r (q.e (w.e (Z j)))
   rw [h.read j q]
   exact (a.tile.cut j).port (T.all _ _) (paid j q (by rw [g]; exact a.near u hu j))
namespace Resolution
abbrev Pages (r:Resolution):=r.Index×r.Pair
lemma pages_size:Fintype.card r.Pages≤exp (10^12*r.p):=by
 rw [Fintype.card_prod]
 push_cast
 refine (mul_le_mul r.index_size r.pair_size (by positivity) (exp_pos _).le).trans ?_
 rw [← exp_add]
 exact exp_le_exp.mpr (by linarith only [r.big])
abbrev Folio (r:Resolution) (K Ω:Type) [Field K]:=
 r.Pages→Patch K Ω r
namespace Folio
structure Sound (f:r.Folio K Ω) (w:Watch K Ω) (v:Ω→K):Prop where
 sound i:(f i).tile.Sound w v
 decomp n (p:w.R.Point):p.e (w.e v)=((-2:K)⁻¹)•
  ∑ i,(f i).value w n p (f i).tile.x
def Eval (f:r.Folio K Ω) (w:Watch K Ω) (x:Children (Ω→K)) (v:Ω→K):=
 ∃ Z:_→_,(∀ i,(f i).Replaces w x (Z i))∧
  ∀ᶠ n in atTop,∀ p:w.R.Point,p.e (w.e v)=((-2:K)⁻¹)•
   ∑ i,(f i).value w n p (Z i)
variable {f:r.Folio K Ω} {w:Watch K Ω} {x y:Children (Ω→K)} {u v:Ω→K}
lemma Sound.eval (h:f.Sound w v):f.Eval w (fun _ _=>v) v:=
 ⟨_,fun i=>Patch.reference (h.sound i),Eventually.of_forall h.decomp⟩
lemma Eval.like (h:f.Eval w x u) (h':f.Eval w y v) {c:w.R.Hue}
  (g: ∀ s j,c.Like (w.e (x s j)) (w.e (y s j))):
  c.Like (w.e u) (w.e v):=by
 obtain ⟨_,a,e⟩:=h
 obtain ⟨_,b,e'⟩:=h'
 obtain ⟨n,hn,hn'⟩:=(e.and e').exists
 intro p
 rw [map_sub,hn p,hn' p,← smul_sub,← Finset.sum_sub_distrib]
 exact c.ideal.scalar (c.ink.sum fun i _=>(a i).ink n p (b i) g) _
lemma Eval.track (h:f.Eval w x u) {T:w.R.Track} {p:w.R.Point} {k}
  (hx:Funded r.p w T x p k):
  T.port k p.r (p.e (w.e u)):=by
 obtain ⟨_,a,e⟩:=h
 obtain ⟨n,hn⟩:=e.exists
 rw [hn p]
 exact T.scalar _ _ (Port.sum _ (fun i _=>(a i).track n hx)) _
end Folio
end Resolution
def Sign (x:Ω→K):= ∀ i,x i=1∨x i= -1
lemma Sign.int {x:Ω→K} (h:Sign x):Integer 0 x:=by
 intro i
 rcases h i with a|a
 · exact ⟨1,by simp [a],by simp⟩
 · exact ⟨-1,by simp [a],by simp⟩
lemma Sign.sq {x:Ω→K} (h:Sign x):x*x=1:=by
 funext i
 rcases h i with a|a<;> simp [a]
theorem Game.folio [CharZero K] (G:Game K) [G.Live] (r:Resolution)
  {v:G.Signal} (hv:Sign v):
  G.Get (r.p+1) (fun U=> ∃ f:r.Folio K G.Ω,∀ w∈U,f.Sound w v):=by
 refine (decompose G r (hv.int.mono (by linarith only [r.big]))).map ?_
 rintro U ⟨e,total,h⟩
 choose u hu g using fun i b=>(e i).t.anchor b
 let f:r.Folio K G.Ω:=
  fun (i,b)=>⟨e i,b,⟨u i b,hu i b⟩,g i b⟩
 refine ⟨f,fun w hw=>⟨fun _=>h w hw _,fun n p=> ?_⟩⟩
 have sum i: ∑ b,(f (i,b)).value w n p (f (i,b)).tile.x=w.tri n p (e i).x:=
  (h w hw i).fits.sum n p
 have sq:w.e v*w.e v=1:=by rw [← map_mul,hv.sq,map_one]
 have tri:w.tri n p (fun _=>v)=(-2:K)•p.e (w.e v):=
  Stage.tri.sign n p (w.pos v) sq
 rw [Fintype.sum_prod_type]
 simp_rw [sum]
 rw [total w n p,tri,inv_smul_smul₀ (by norm_num:(-2:K)≠0)]
end OAI.NumberTheory.RankCircuits.Sharp
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Sharp
open Resolution Encoder Stage Real Filter
variable {K:Type} [Field K]
namespace Game
variable (G:Game K) [G.Live] {z:Zoom K} {C g:ℝ}
lemma triform (hf:Fuel z C) (hg:32≤g)
   {x y t:G.Signal} {a b c:ℝ}
   (hx:Width z a x) (hy:Width z b y) (ht:Width z c t):
   G.Get g (fun U=> ∃ d:G.Signal,Width z (a+b+c+2*C*g) d∧
     ∀ w∈U,∀ᶠ n in atTop,∀ p:w.R.Point,
      p.e (w.e d)=w.tri n p (tray x y t)):=by
 have hc:=hf.big
 have hcg:32*C≤C*g:=by nlinarith only [hc,hg]
 have h {x y a b}:=G.selector (x:=x) (y:=y) (a:=a) (b:=b) hf (show 32≤g+2 by linarith)
   (d:=corner) (by
     change exp (-(g+2))≤0.01
     rw [exp_neg,inv_eq_one_div,div_le_iff₀ (exp_pos _)]
     have hh:17≤exp ((g+2)/2):=by linarith only [hg,add_one_le_exp ((g+2)/2)]
     have he:exp (g+2)=exp ((g+2)/2)*exp ((g+2)/2):=by
      rw [← exp_add,add_halves]
     rw [he]
     nlinarith only [hh] )
 refine ((h hx (hy.mul ht)).both
   ((h hy (ht.mul hx)).both (h ht (hx.mul hy)) (c:=g+1) (by linarith) (by linarith))
   (by linarith) le_rfl).map ?_
 rintro U ⟨⟨s,hs,cs⟩,⟨u,hu,cu⟩,v,hv,cv⟩
 refine ⟨x*(y*t)- (s+(u+v)),?_,?_⟩
 · have w:=hu.add (hv.mono (by linarith))
   have w':=(hs.mono (by linarith)).add w
   exact (((hx.mul (hy.mul ht)).mono (by linarith)).sub w').mono (by linarith)
 intro w hw
 filter_upwards [cs w hw,cu w hw,cv w hw] with n e f k
 intro p
 simp only [map_sub,map_add,map_mul,e p,f p,k p,Watch.tri_tray,
   tri,tray0,tray1,tray2]
lemma triform_diff (hf:Fuel z C) (hg:32≤g)
  {X Y:Trio G.Signal} {a:Trio ℝ} {s:ℝ}
  (hx: ∀ j,Width z (a j) (X j)) (hy: ∀ j,Width z (a j) (Y j))
  (hs: ∀ j,Width z (a j- s) (X j- Y j)):
  G.Get g (fun U=> ∃ d:G.Signal,Width z (a.total- s+4*C*g) d∧
    ∀ w∈U,∀ᶠ n in atTop,∀ p:w.R.Point,
     p.e (w.e d)=w.tri n p X- w.tri n p Y):=by
 have hc:=hf.big
 have hcg:32*C≤C*g:=by nlinarith only [hc,hg]
 have h:32≤g+2:=by linarith
 refine (((G.triform hf h (hs 0) (hx 1) (hx 2)).both
  (G.triform hf h (hy 0) (hs 1) (hx 2)) (c:=g+1) (by linarith) (by linarith)).both
  (G.triform hf h (hy 0) (hy 1) (hs 2)) le_rfl (by linarith)).map ?_
 rintro U ⟨⟨⟨x,hx',f⟩,y,hy',k⟩,t,ht,c⟩
 refine ⟨x+y+t,
  ((hx'.add (hy'.mono (by linarith))).add (ht.mono (by linarith))).mono (by unfold Trio.total; linarith only [hcg,hc]),
  ?_⟩
 intro w hw
 filter_upwards [f w hw,k w hw,c w hw] with n e d l
 intro p
 simp only [map_add,e p,d p,l p,Watch.tri_tray,map_sub]
 exact (tri.diff n p (w.triple X) (w.triple Y)).symm
lemma read6 (hf:Fuel z C) (hg:32≤g)
   {x:G.Signal} {a:ℝ}
   (hx:Width z a x) {u:Cuts} (hu:u.length=6):
   G.Get g (fun U=>
     ∃ y:G.Signal,Width z (a+10*C*g) y∧(x=0→y=0)∧
      ∀ w∈U,w.Reads u x y):=by
 by_cases e:x=0
 · rw [e]
   refine Get.pure (fun _=>⟨0,.zero,id,?_⟩)
   intro w _ p; rw [map_zero,map_zero,map_zero]
 refine (G.read hf hg hx u).map ?_
 rintro _ ⟨y,hy,h⟩
 exact ⟨y,hy.mono (by rw [hu]; push_cast; nlinarith only [hf.big,hg]),fun z=>(e z).elim,h⟩
end Game
variable {Ω:Type}
section
variable {σ:Arch K}
lemma Width.half {a:ℝ} {d:Ω→K}
  (hd:Width (.focus σ) a d):
  Width (.focus σ) a ((-2:K)⁻¹•d):=by
 have b:(Zoom.focus σ).Bound 0 (-2:K)⁻¹:=
  ⟨by rw [inv_neg]; exact Half.inv_two.neg,fun _ _=>by norm_num [map_ofNat]⟩
 simpa only [zero_add] using hd.smul b
end
structure Allows (z:Zoom K) (C p cost:ℝ) (v:Ω→K)
  (x:Children (Ω→K)):Prop where
 spare:Spare p v x
 paid s: ∃ a:Trio ℝ,∃ b:ℝ,
  (∀ j,0≤a j)∧0≤b∧
  (∀ j,Width z (a j- b) (x s j- v))∧
  a.total- b+10^29*C*p≤ cost
lemma Watch.Reads.fix {w:Watch K Ω} {u} {v y x d}
  (h:w.Reads u v y) (k:w.Reads u (x-v) d):
  w.Reads u x (y+d):=by
 intro p
 rw [map_add,map_add,h p,k p,← map_add,← map_add,← map_add,add_sub_cancel]
namespace Game
variable (G:Game K) [G.Live] {z:Zoom K} {r:Resolution} {C cost:ℝ}
 {v:G.Signal} {x:Children G.Signal}
lemma correct_one (hf:Fuel z C) (hx:Allows z C r.p cost v x)
   (a:Patch K G.Ω r):
   G.Get (10^13*r.p) (fun U=>
    ∃ d:G.Signal,Width z (cost- 10^12*r.p) d∧
     ∀ w∈U,a.tile.Sound w v→
      ∃ Z,a.Replaces w x Z∧
       ∀ᶠ n in atTop,∀ p:w.R.Point,p.e (w.e d)=
        a.value w n p Z- a.value w n p a.tile.x):=by
 obtain ⟨b,s,b0,s0,sm,le⟩:=hx.paid a.share
 have hr:=r.big
 have hc:=hf.big
 have hcp:r.p≤C*r.p:=le_mul_of_one_le_left (by linarith) hc
 have hpc:C≤C*r.p:=le_mul_of_one_le_right (by linarith) (by linarith)
 have hg:32≤10^14*r.p:=by linarith
 refine (Get.batch (fun j=>G.read6 hf hg (sm j) (a.tile.length j)) _
   (by
    rw [Fintype.card_fin]
    push_cast
    linarith only [hr,add_one_le_exp (10^14*r.p- (10^13*r.p+1))])).bind le_rfl ?_
 intro U h
 choose f fw f0 read using h
 let Z:=a.tile.x+f
 let B j:=b j+10^26*C*r.p
 have wy j:Width z (B j- 1) (a.tile.x j):=
   ((a.tile.int j).width z).mono (by unfold B; linarith only [b0 j,hcp,hr])
 have wz j:Width z (B j) (Z j):=
   ((wy j).add ((fw j).mono (by unfold B; linarith only [hcp,hr,s0]))).mono (by linarith)
 have ws j:Width z (B j- s) (Z j- a.tile.x j):=by
   rw [show Z j=_+f j from rfl,add_sub_cancel_left]
   exact (fw j).mono (by unfold B; linarith only [hcp,hr,s0])
 refine (G.triform_diff hf hg wz
   (fun j=>(wy j).mono (by linarith)) ws).bind (by linarith) ?_
 rintro V ⟨d,wd,h⟩
 refine (G.read hf hg wd a.post).use (by linarith) ?_
 rintro W ⟨d',wd',read'⟩ sv su
 refine ⟨d',wd'.mono ?_,?_⟩
 · have l:a.post.length=2:=rfl
   rw [l]
   simp only [Trio.total,B] at le ⊢; push_cast; linarith only [le,hcp,hr,hc,hpc]
 intro w hw sound
 refine ⟨Z,⟨fun j=>(sound.read j).fix (read j w (su hw)),?_⟩,?_⟩
 · intro j e
   simp [Z,f0 j (sub_eq_zero.mpr (hx.spare _ j e))]
 · filter_upwards [h w (sv hw)] with n k
   intro p
   rw [read' w hw p,k p,map_sub]
   rfl
variable {σ:Arch K}
lemma correct_folio (hf:Fuel (.focus σ) C) (hx:Allows (.focus σ) C r.p cost v x)
   (f:r.Folio K G.Ω):
   G.Get (2*r.p) (fun U=>
    ∃ y:G.Signal,Width (.focus σ) cost (y- v)∧
     ∀ w∈U,f.Sound w v→f.Eval w x y):=by
 refine (Get.batch (fun i=>G.correct_one hf hx (f i)) _
   (r.pages_size.trans (exp_le_exp.mpr (by linarith only [r.big])))).map ?_
 intro U h
 choose d wd hd using h
 refine ⟨v+(-2:K)⁻¹• ∑ i,d i,?_,?_⟩
 · rw [add_sub_cancel_left]
   exact (Width.sum (fun i _=>wd i) (by rw [Finset.card_univ]; exact r.pages_size.trans (exp_le_exp.mpr (by linarith)))).half
 intro w hw sound
 choose Z g k using fun i=>hd i w hw (sound.sound i)
 refine ⟨Z,g,?_⟩
 filter_upwards [eventually_all.mpr k] with n hn
 intro p
 simp only [map_add,map_smul,map_sum,fun i=>hn i p]
 rw [sound.decomp n p,Finset.sum_sub_distrib,smul_sub,add_sub_cancel]
end Game
structure Correct (prec:ℝ) (w:Watch K Ω) (v:Ω→K)
  (x:Bool→Children (Ω→K)) (y:Bool→Ω→K):Prop where
 cross {c:w.R.Hue} {a b}:(∀ s j,c.Like (w.e (x a s j)) (w.e (x b s j)))→
  c.Like (w.e (y a)) (w.e (y b))
 base {c:w.R.Hue} {a}:(∀ s j,c.Like (w.e (x a s j)) (w.e v))→
  c.Like (w.e (y a)) (w.e v)
 track {T:w.R.Track} {a} {p:w.R.Point} {k}:Funded prec w T (x a) p k→
  T.port k p.r (p.e (w.e (y a)))
namespace Game
theorem correct [CharZero K] (G:Game K) [G.Live] {σ:Arch K} {C p:ℝ}
  (hf:Fuel (.focus σ) C) (hp:32≤p) {v:G.Signal} (hv:Sign v)
  {x:Bool→Children G.Signal} {cost:Bool→ℝ}
  (hx: ∀ a,Allows (.focus σ) C p (cost a) v (x a)):
  G.Get p (fun U=>
    ∃ y:Bool→G.Signal,(∀ a,Width (.focus σ) (cost a) (y a- v))∧
     ∀ w∈U,Correct p w v x y):=by
 refine (G.folio ⟨p,hp⟩ hv).bind le_rfl ?_
 rintro U ⟨f,sound⟩
 refine (Get.pair (fun a=>G.correct_folio (r:=⟨p,hp⟩) hf (hx a) f)).use
  (by change _≤2*p-1; linarith only [hp]) ?_
 intro V h sub
 choose y wy hy using h
 refine ⟨y,wy,?_⟩
 intro w hw
 have e:=sound w (sub hw)
 have g a:=hy a w hw e
 exact ⟨fun h=>(g _).like (g _) h,
  fun h=>(g _).like e.eval h,
  fun h=>(g _).track h⟩
end Game
end OAI.NumberTheory.RankCircuits.Sharp
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Sharp
open Real
namespace Token
structure Allocation (k:ℕ) (s:Share) where
 n:Trio ℕ
 total:n.total=k
 shrinks j:n j≤0.99*(k:ℝ)
 close j: |(n j:ℝ)- s.val j*k| ≤ 4
 le j:n j≤50*s.val j*(k:ℝ)
private lemma two_large (s:Share):
   ∃ i j,i≠j∧1/50≤ s.val i∧1/50≤ s.val j:=by
 have e:=s.property.total
 unfold Trio.total at e
 by_cases h:s.val 0<1/50
 · exact ⟨1,2,by decide,by linarith [s.property.upper 2],by linarith [s.property.upper 1]⟩
 by_cases g:s.val 1<1/50
 · exact ⟨0,2,by decide,le_of_not_gt h,by linarith [s.property.upper 0]⟩
 exact ⟨0,1,by decide,le_of_not_gt h,le_of_not_gt g⟩
private lemma side {n:Trio ℕ} (i:Fin 3):n i≤n.total:=by
 refine three (P:=fun j=>n j≤n.total) ?_ ?_ ?_ i<;> unfold Trio.total<;> omega
private lemma sum_total (n:Trio ℕ): ∑ i,n i=n.total:=by
 rw [Fin.sum_univ_three,add_assoc]; rfl
private lemma sides {n:Trio ℕ} {i j} (h:i≠j):
  n i+n j≤n.total:=by
 rw [← sum_total,← Finset.sum_pair h]
 exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
lemma allocate {k:ℕ} (hk:2≤k) (s:Share):Nonempty (Allocation k s):=by
 obtain ⟨i,j,hij,hi,hj⟩:=two_large s
 let f:Trio ℕ:=fun l=> ⌊s.val l*(k- 2:ℝ)⌋₊
 have hf l:(f l:ℝ)≤ s.val l*(k- 2:ℝ)∧
     s.val l*(k- 2:ℝ)<f l+1:=by
   have a:(2:ℝ)≤k:=by exact_mod_cast hk
   exact ⟨Nat.floor_le (mul_nonneg (s.property.nonneg l) (sub_nonneg.mpr a)),Nat.lt_floor_add_one _⟩
 let r:=k- 1- f.total
 have hr:1≤ r∧r≤3∧f.total+r+1=k:=by
   have e:f.total+2≤k∧k<f.total+5:=by
     have e:=congrArg (fun x:ℝ=>x*(k- 2:ℝ)) s.property.total
     dsimp [Trio.total] at e
     have a:=hf 0
     have b:=hf 1
     have c:=hf 2
     unfold Trio.total
     constructor
     · apply (Nat.cast_le (α:=ℝ)).mp
       push_cast; linarith only [a.1,b.1,c.1,e]
     · apply (Nat.cast_lt (α:=ℝ)).mp
       push_cast; linarith only [a.2,b.2,c.2,e]
   unfold r; omega
 let n:Trio ℕ:=fun l=>
   f l+(if l=i then r else 0)+(if l=j then 1 else 0)
 have e:n.total=k:=by
   rw [← sum_total]
   simpa [n,Finset.sum_add_distrib,sum_total] using hr.2.2
 have n0 (l):n l≤k:=e ▸ side l
 refine ⟨n,e,?_,?_,?_⟩
 · have ni:k*(0.01:ℝ)≤n i:=by
     simp only [n,if_pos rfl,if_neg hij,add_zero]
     push_cast
     have hc:(2:ℝ)≤k:=by exact_mod_cast hk
     have hr':(1:ℝ)≤ r:=by exact_mod_cast hr.1
     linarith only [(hf i).2,hr',mul_le_mul_of_nonneg_right hi (sub_nonneg.mpr hc),hc]
   have nj:k*(0.01:ℝ)≤n j:=by
     simp only [n,if_pos rfl,if_neg (Ne.symm hij),add_zero]
     push_cast
     have hc:(2:ℝ)≤k:=by exact_mod_cast hk
     have hr':(1:ℝ)≤ r:=by exact_mod_cast hr.1
     linarith only [(hf j).2,hr',mul_le_mul_of_nonneg_right hj (sub_nonneg.mpr hc),hc]
   intro l
   by_cases h:l=i
   · rw [h]
     have a:=sides (n:=n) hij
     rw [e] at a
     have b:(n i:ℝ)+n j≤k:=by exact_mod_cast a
     linarith only [b,nj]
   have a:=sides (n:=n) h
   rw [e] at a
   have b:(n l:ℝ)+n i≤k:=by exact_mod_cast a
   linarith only [b,ni]
 · intro l
   have h:f l≤n l∧n l≤f l+4:=by
     unfold n; split_ifs<;> omega
   have a:(f l:ℝ)≤n l:=by exact_mod_cast h.1
   have b:(n l:ℝ)≤f l+4:=by exact_mod_cast h.2
   rw [abs_le]; constructor<;>
     linarith only [a,b,(hf l).1,(hf l).2,s.property.nonneg l,s.property.upper l]
 · intro l
   by_cases a:l=i
   · rw [a]
     have a':(n i:ℝ)≤k:=by exact_mod_cast n0 i
     exact a'.trans (le_mul_of_one_le_left (by positivity) (by linarith only [hi]))
   by_cases b:l=j
   · rw [b]
     have a':(n j:ℝ)≤k:=by exact_mod_cast n0 j
     exact a'.trans (le_mul_of_one_le_left (by positivity) (by linarith only [hj]))
   simp [n,a,b]
   exact (hf l).1.trans (by
     nlinarith only [s.property.nonneg l,mul_nonneg (s.property.nonneg l) (Nat.cast_nonneg (α:=ℝ) k)])
def precision (t:ℝ) (k:ℕ):=100*(t+log k)
def radius (t:ℝ) (k:ℕ):=exp (-5*t)/k
def Center (k:ℕ) (a:ℝ):= |a- log k| ≤ 2+10^5/k
lemma Center.root {k L:ℕ} (hk:1≤k) (hle:k≤L) (h:L≤2*k):
  Center k (log L):=by
 have a:(1:ℝ)≤k:=by exact_mod_cast hk
 have b:(k:ℝ)≤L:=by exact_mod_cast hle
 have c:(L:ℝ)≤2*k:=by exact_mod_cast h
 have kp:(0:ℝ)<k:=by linarith
 have lp:(0:ℝ)<L:=kp.trans_le b
 have g:=log_le_sub_one_of_pos (div_pos lp kp)
 rw [log_div lp.ne' kp.ne'] at g
 have z:=log_le_log kp b
 have r:=(div_le_iff₀ kp).mpr c
 unfold Center
 rw [abs_of_nonneg (sub_nonneg.mpr z)]
 linarith only [g,r,show (0:ℝ)≤10^5/k by positivity]
lemma radius_pos (t) {k} (hk:0<k):0< radius t k:=by
 unfold radius; positivity
lemma precision_big {t} (ht:32≤t) {k} (hk:0<k):32≤precision t k:=by
 have a:=log_nonneg (show (1:ℝ)≤k by exact_mod_cast hk)
 unfold precision; linarith only [a,ht]
private lemma log_bound {x y d:ℝ} (hx:0<x) (hy:0<y)
  (a:x- y≤d*y) (b:y- x≤d*x):
  |log x- log y| ≤ d:=by
 have h:=log_le_sub_one_of_pos (div_pos hx hy)
 have g:=log_le_sub_one_of_pos (div_pos hy hx)
 rw [log_div hx.ne' hy.ne'] at h
 rw [log_div hy.ne' hx.ne'] at g
 have u:x/y≤d+1:=(div_le_iff₀ hy).mpr (by linarith only [a])
 have v:y/x≤d+1:=(div_le_iff₀ hx).mpr (by linarith only [b])
 rw [abs_le]; constructor<;> linarith only [u,v,h,g]
namespace Allocation
variable {k:ℕ} {s:Share} {j:Fin 3} (m:Allocation k s) {t:ℝ}
lemma lt (hk:0<k) (j):m.n j<k:=by
 apply (Nat.cast_lt (α:=ℝ)).mp
 linarith only [m.shrinks j,Nat.cast_pos (α:=ℝ) |>.mpr hk]
lemma positive (hj:0< m.n j):0<k:=by rw [← m.total]; exact hj.trans_le (side j)
lemma share_pos (hj:0< m.n j):0<s.val j:=by
 by_contra! bad
 exact not_lt_of_ge ((m.le j).trans (mul_nonpos_of_nonpos_of_nonneg
  (mul_nonpos_of_nonneg_of_nonpos (by norm_num) bad) (by positivity))) (Nat.cast_pos.mpr hj)
lemma zero (ht:32≤t) (h:s.val j≤exp (-precision t k)):
  m.n j=0:=by
 by_contra! ne
 have:0< m.n j:=by omega
 have hk:=m.positive this
 have kp:(0:ℝ)<k:=by exact_mod_cast hk
 have g:(1:ℝ)≤ m.n j:=by exact_mod_cast this
 have a:=log_nonneg (show (1:ℝ)≤k by exact_mod_cast hk)
 have b:50*exp (-precision t k)*k<1:=by
  have h50:(50:ℝ)≤exp 50:=by linarith only [add_one_le_exp 50]
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right
   (mul_le_mul_of_nonneg_right h50 (exp_pos _).le) kp.le) ?_
  rw [← exp_add,← exp_log kp,← exp_add,exp_lt_one_iff]
  unfold precision; linarith only [ht,a]
 exact (not_lt_of_ge (g.trans ((m.le j).trans (mul_le_mul_of_nonneg_right
  (mul_le_mul_of_nonneg_left h (by norm_num)) kp.le)))) b
lemma center (hj:0< m.n j) {a} (ha:Center k a):
  Center (m.n j) (a+log (s.val j)):=by
 have hk:=m.positive hj
 have hs:=m.share_pos hj
 have h: |log (s.val j*k)- log (m.n j)| ≤ 200/(m.n j):=
  log_bound (by positivity) (by positivity) (by
   rw [div_mul_cancel₀ _ (by positivity:(m.n j:ℝ)≠0)]
   linarith only [(abs_le.mp (m.close j)).1])
   (by
    rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity:(0:ℝ)< m.n j)]
    have z:=mul_le_mul_of_nonneg_right (abs_le.mp (m.close j)).2
     (Nat.cast_nonneg (α:=ℝ) (m.n j))
    linarith only [z,m.le j])
 rw [log_mul hs.ne' (by positivity)] at h
 have e:10^5/(k:ℝ)+200/(m.n j:ℝ)≤10^5/(m.n j:ℝ):=by
  field_simp
  linarith only [m.shrinks j,Nat.cast_nonneg (α:=ℝ) k]
 unfold Center at*
 rw [abs_le] at ha h ⊢
 constructor<;> linarith only [ha.1,ha.2,h.1,h.2,e]
lemma window (ht:32≤t) (hj:0< m.n j) {a z r q:ℝ}
  (hr:0< r) (h: |log r- (z+a)| ≤ 1.001*radius t k)
  (hq:0<q) (g: |q/r- s.val j| ≤ exp (-precision t k)):
  |log q- (z+(a+log (s.val j)))| ≤ radius t (m.n j):=by
 have hk:=m.positive hj
 have hs:=m.share_pos hj
 have e:exp (-precision t k)≤(radius t k/1000)*(s.val j/2):=by
  have kp:(0:ℝ)<k:=by exact_mod_cast hk
  have g:(1:ℝ)≤ m.n j:=by exact_mod_cast hj
  have a:=log_nonneg (show (1:ℝ)≤k by exact_mod_cast hk)
  have b:(100000:ℝ)≤exp 20:=by
   have z:=pow_le_pow_left₀ (by norm_num:(0:ℝ)≤2) (show (2:ℝ)≤exp 1 by linarith only [add_one_le_exp 1]) 20
   rw [← exp_nat_mul] at z
   norm_num at z ⊢
   linarith only [z]
  have hsmall:100000*exp (-precision t k)*k*k≤exp (-5*t):=by
   refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right b (exp_pos _).le) kp.le) kp.le).trans ?_
   have q:exp (20+ -precision t k+log k+log k)≤exp (-5*t):=
    exp_le_exp.mpr (by unfold precision; linarith only [ht,a])
   rwa [exp_add,exp_add,exp_add,exp_log kp] at q
  have e:=hsmall.trans (le_mul_of_one_le_right (exp_pos _).le (g.trans (m.le j)))
  unfold radius
  field_simp
  apply le_of_mul_le_mul_right _ kp
  rw [neg_mul] at e
  linarith only [e]
 have r0:=radius_pos t hk
 have r1:radius t k≤1:=by
  unfold radius
  apply div_le_one_of_le₀ _ (by positivity)
  exact (exp_le_one_iff.mpr (by linarith only [ht])).trans (by exact_mod_cast hk)
 have hq':s.val j/2≤q/r:=by
  have b:=mul_le_mul_of_nonneg_right (div_le_one_of_le₀
   (show radius t k≤1000 by linarith only [r1]) (by norm_num)) (half_pos hs).le
  linarith only [e,(abs_le.mp g).1,b]
 have b: |log (q/r)- log (s.val j)| ≤ radius t k/1000:=
  log_bound (div_pos hq hr) hs
   ((abs_le.mp g).2.trans (e.trans (mul_le_mul_of_nonneg_left
    (half_le_self hs.le) (by positivity))))
   (by
    have a:=e.trans (mul_le_mul_of_nonneg_left hq' (by positivity))
    linarith only [a,(abs_le.mp g).1])
 rw [log_div hq.ne' hr.ne'] at b
 have e':1.002*radius t k≤ radius t (m.n j):=by
  unfold radius
  field_simp
  linarith only [m.shrinks j,Nat.cast_nonneg (α:=ℝ) k]
 rw [abs_le] at h b ⊢
 constructor<;> linarith only [h.1,h.2,b.1,b.2,e']
end Allocation
end Token
end OAI.NumberTheory.RankCircuits.Sharp
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Sharp
open Real Encoder
namespace Token
variable {k:ℕ}
def shape (k:ℕ):ℝ:=k- 0.5* √(k:ℝ)
lemma shape_nonneg (k):0≤ shape k:=by
 unfold shape
 apply sub_nonneg.mpr
 have: √(k:ℝ)≤ k:=sqrt_le_self_iff.mpr (by exact_mod_cast (show k=0∨ 1≤k by omega))
 linarith [sqrt_nonneg (k:ℝ)]
lemma Allocation.gap {s} (m:Allocation k s) (hk:0<k):
  Trio.total (fun j=>shape (m.n j))+ √(k:ℝ)/1000≤ shape k:=by
 have h j:1.003*(m.n j:ℝ)≤ √(m.n j:ℝ)*√(k:ℝ):=by
  have a:=sq_sqrt (Nat.cast_nonneg (α:=ℝ) (m.n j))
  have b:1.003*√(m.n j:ℝ)≤ √(k:ℝ):=by
   apply le_sqrt_of_sq_le
   rw [mul_pow,a]
   linarith [m.shrinks j,Nat.cast_nonneg (α:=ℝ) k]
  linarith [mul_le_mul_of_nonneg_left b (sqrt_nonneg (m.n j:ℝ))]
 have e:=congrArg Nat.cast (α:=ℕ) (β:=ℝ) m.total
 unfold Trio.total at e
 push_cast at e
 have b:1.003*√(k:ℝ)≤Trio.total (fun j=>√(m.n j:ℝ)):=by
  apply le_of_mul_le_mul_right _ (show 0<√(k:ℝ) by positivity)
  unfold Trio.total
  linarith [h 0,h 1,h 2,sq_sqrt (Nat.cast_nonneg (α:=ℝ) k)]
 unfold Trio.total shape
 unfold Trio.total at b
 linarith [sqrt_nonneg (k:ℝ)]
def reserve (C:ℝ):=max (exp (10^6)) (10^40*C)
lemma reserve_big (C):32≤reserve C:=by
 apply le_max_of_le_left
 linarith [add_one_le_exp (10^6)]
def speed (A t:ℝ) (thin:Bool):=if thin then exp (-t) else A*t
def bonus (A t:ℝ) (thin:Bool) (k:ℕ):=
 if thin then t+(A/100)*t*max 0 (10*t- log k) else 0
def cost (A t:ℝ) (thin:Bool) (k:ℕ):=
 speed A t thin*shape k- bonus A t thin k
variable {A C t:ℝ}
lemma speed_nonneg (hA:32≤A) (ht:A≤t) (thin):0≤ speed A t thin:=by
 have a:0≤A:=by linarith
 unfold speed;split<;> first | positivity | exact mul_nonneg a (a.trans ht)
lemma bonus_nonneg (hA:32≤A) (ht:A≤t) (thin k):
  0≤bonus A t thin k:=by
 have a:0≤A:=by linarith
 have:=a.trans ht
 unfold bonus;split<;> positivity
lemma cost_le (hA:32≤A) (ht:A≤t) (thin k):
  cost A t thin k≤tokError k A t thin:=by
 have v:=speed_nonneg hA ht thin
 have q:=mul_nonneg v (sqrt_nonneg (k:ℝ))
 have a:0≤A:=by linarith
 have u:0≤A/100*t*max 0 (10*t-log k):=by have:=a.trans ht; positivity
 unfold cost shape bonus tokError
 unfold speed at*
 cases thin<;> simp only [Bool.false_eq_true,↓reduceIte] at q ⊢ <;> linarith
lemma one (hA:1000≤A) (ht:A≤t) (thin:Bool):
  (if thin then-A*t^2 else 100*t)+1≤cost A t thin 1:=by
 simp only [cost,speed,shape,bonus,Nat.cast_one,log_one,sqrt_one,sub_zero]
 rw [max_eq_right (by linarith:0≤10*t)]
 split<;> nlinarith [exp_pos (-t),mul_le_mul_of_nonneg_right hA (sq_nonneg t)]
def needed (C A t:ℝ) (thin:Bool) (k:ℕ):=
 max 0 (bonus A t thin k+10^29*C*precision t k-
  speed A t thin*(√(k:ℝ)/1000))
private lemma slow (hk:1≤k):log k≤4* √(√(k:ℝ)):=by
 have h:=log_le_sub_one_of_pos (show 0< √(√(k:ℝ)) by positivity)
 rw [log_sqrt (by positivity),log_sqrt (by positivity)] at h
 linarith
lemma fat (hC:1≤C) (hA:reserve C≤A) (ht:A≤t) (hk:1≤k):
  needed C A t false k=0:=by
 have a:=((reserve_big C).trans hA).trans ht
 have b:1≤√(k:ℝ):=one_le_sqrt.mpr (by exact_mod_cast hk)
 have h:t+log k≤10*t*√(k:ℝ):=by
  nlinarith [slow hk,sqrt_le_self_iff.mpr (.inr b)]
 simp only [needed,speed,bonus,precision,Bool.false_eq_true,↓reduceIte,zero_add]
 apply max_eq_left
 have t0:0≤t:=by linarith
 have p:0≤t*√(k:ℝ):=by positivity
 have c:0≤C:=by linarith
 have g:10^40*C≤A:=(le_max_right ..).trans hA
 linarith [mul_le_mul_of_nonneg_left h c,mul_le_mul_of_nonneg_right g p,mul_nonneg c p]
lemma large_k (hC:1≤C) (hA:reserve C≤A) (ht:A≤t) (hk:1≤k)
  (large:10*t≤log k):
  10^29*C*precision t k≤exp (-t)*(√(k:ℝ)/1000):=by
 have a:=((reserve_big C).trans hA).trans ht
 have h:precision t k≤1000*√(√(k:ℝ)):=by unfold precision;linarith [slow hk]
 have b:exp t*exp t≤√(√(k:ℝ)):=by
  rw [←exp_add,←le_log_iff_exp_le (by positivity),log_sqrt (by positivity),log_sqrt (by positivity)]
  linarith
 have e:=mul_le_mul_of_nonneg_left b (exp_pos (-t)).le
 rw [←mul_assoc,←exp_add,neg_add_cancel,exp_zero,one_mul] at e
 have g:10^40*C≤exp (-t)*√(√(k:ℝ)):=
  ((le_max_right ..).trans hA).trans (ht.trans ((le_trans (by linarith) (add_one_le_exp t)).trans e))
 have u:=mul_le_mul_of_nonneg_right g (sqrt_nonneg (√(k:ℝ)))
 rw [mul_assoc,mul_assoc,mul_self_sqrt (sqrt_nonneg _)] at u
 linarith [mul_le_mul_of_nonneg_left h (show 0≤C by linarith),mul_nonneg (exp_pos (-t)).le (sqrt_nonneg (k:ℝ))]
lemma covered (hC:1≤C) (hA:reserve C≤A) (ht:A≤t)
   (hk:1≤k) {j:ℕ} (hj:1≤j) (shrinks:j≤0.99*(k:ℝ)) (thin):
   needed C A t thin k≤bonus A t thin j:=by
 have ha:=(reserve_big C).trans hA
 have b:=bonus_nonneg ha ht thin j
 cases thin
 · rwa [fat hC hA ht hk]
 refine max_le b ?_
 have t0:0≤t:=by linarith
 have w:0≤A/100*t:=by have:0≤A:=by linarith
                      positivity
 simp only [bonus,speed,↓reduceIte]
 by_cases l:10*t≤log k
 · rw [max_eq_left (sub_nonpos.mpr l)]
   linarith [large_k hC hA ht hk l,mul_nonneg w (le_max_left 0 (10*t-log j))]
 have e:log j≤log k- 0.01:=by
   have p:=log_le_sub_one_of_pos (show 0<(j:ℝ)/k by positivity)
   rw [log_div (by positivity) (by positivity)] at p
   linarith [(div_le_iff₀ (show 0<(k:ℝ) by positivity)).mpr shrinks]
 have g:10^40*C≤A:=(le_max_right ..).trans hA
 have u:=mul_le_mul_of_nonneg_left (show precision t k≤1100*t by unfold precision;linarith)
   (show 0≤C by linarith)
 rw [max_eq_right (by linarith:0≤10*t-log k)]
 linarith [mul_le_mul_of_nonneg_right g t0,mul_nonneg (show 0≤C by linarith) t0,mul_le_mul_of_nonneg_left
   (show 10*t-log k+0.01≤ max 0 (10*t-log j) by linarith [le_max_right 0 (10*t-log j)]) w,
   mul_nonneg (exp_pos (-t)).le (sqrt_nonneg (k:ℝ))]
lemma pay (hC:1≤C) (hA:reserve C≤A) (ht:A≤t)
   (hk:1≤k) {s} (m:Allocation k s) (thin):
   ∃ a:Trio ℝ,∃ b:ℝ,
    (∀ j,0≤a j)∧0≤b∧
    (∀ j,0< m.n j→cost A t thin (m.n j)≤a j- b)∧
    a.total- b+10^29*C*precision t k≤cost A t thin k:=by
 have v:=speed_nonneg ((reserve_big C).trans hA) ht thin
 refine ⟨fun j=>speed A t thin*shape (m.n j),needed C A t thin k,
   fun _=>mul_nonneg v (shape_nonneg _),le_max_left ..,?_,?_⟩
 · intro j hj
   exact sub_le_sub_left (covered hC hA ht hk hj (m.shrinks j) thin) _
 have q:=mul_le_mul_of_nonneg_left (m.gap hk) v
 unfold Trio.total at*
 unfold cost needed
 linarith [le_max_right 0 (bonus A t thin k+10^29*C*precision t k-speed A t thin*(√(k:ℝ)/1000))]
lemma Center.leaf {a} (h:Center 1 a) (hA:reserve C≤A):
  1/A≤exp a∧exp a≤A:=by
 have g:exp (10^6)≤A:=(le_max_left ..).trans hA
 simp only [Center,Nat.cast_one,log_one,sub_zero,div_one,abs_le] at h
 refine ⟨?_,(exp_le_exp.mpr (by linarith)).trans g⟩
 rw [one_div]
 have e:exp (-a)≤A:=(exp_le_exp.mpr (by linarith)).trans g
 simpa [exp_neg] using (inv_le_inv₀ ((exp_pos _).trans_le g) (exp_pos (-a))).mpr e
lemma reserve1000 (C):1000≤reserve C:=by
 apply le_max_of_le_left
 linarith [add_one_le_exp (10^6)]
end Token
end OAI.NumberTheory.RankCircuits.Sharp
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Sharp
open Real
namespace Token
variable {t:ℝ} {k:ℕ}
lemma centers (ht:32≤t) (hk:1≤k):
   ∃ s:Finset ℝ,s.card≤exp (20*(t+log k))∧
    (∀ a∈s,Center k a)∧
    ∀ a,Center k a→ ∃ a'∈s,|a'- a| ≤ 0.001*radius t k:=by
 classical
 let d:=0.001*radius t k
 let h:=(2+10^5/k:ℝ)
 let b (i:ℕ):=log k- h+i*d
 have d0:0<d:=mul_pos (by norm_num) (radius_pos t hk)
 have h0:0<h:=by unfold h; positivity
 refine ⟨(Finset.range (⌊2*h/d⌋₊ + 1)).image b,?_,?_,?_⟩
 · refine (Nat.cast_le.mpr Finset.card_image_le).trans ?_
   rw [Finset.card_range]
   have a:(1:ℝ)≤k:=by exact_mod_cast hk
   have hk0:(0:ℝ)<k:=by linarith only [a]
   have hl:=log_nonneg a
   have hh:h≤10^6:=by
    unfold h
    linarith only [div_le_self (show (0:ℝ)≤10^5 by positivity) a]
   have q:2*h/d≤exp (20*(t+log k))/2:=by
    have large:4000*h≤exp 32:=by
     have p:=pow_le_pow_left₀ (by norm_num:(0:ℝ)≤2)
      (show (2:ℝ)≤exp 1 by linarith only [add_one_le_exp 1]) 32
     rw [← exp_nat_mul] at p
     norm_num at p
     linarith only [hh,p]
    have e:4000*h*k≤exp (20*(t+log k))*exp (-5*t):=by
     refine (mul_le_mul_of_nonneg_right large hk0.le).trans ?_
     rw [← exp_add,← exp_log hk0,← exp_add,exp_log hk0]
     exact exp_le_exp.mpr (by linarith only [ht,hl])
    rw [div_le_div_iff₀ d0 (by norm_num)]
    unfold d radius
    apply le_of_mul_le_mul_right _ hk0
    rw [mul_assoc (exp _),mul_assoc (0.001:ℝ),div_mul_cancel₀ _ hk0.ne']
    linarith only [e]
   have big:2≤exp (20*(t+log k)):=by
    linarith only [add_one_le_exp (20*(t+log k)),ht,hl]
   push_cast
   linarith only [big,q,Nat.floor_le (show 0≤2*h/d by positivity)]
 · intro a ha
   obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp ha
   rw [Finset.mem_range] at hi
   change |_- _| ≤ h
   have r:=(Nat.lt_succ_iff.mp hi)
   have p:(i:ℝ)≤2*h/d:=(Nat.cast_le.mpr r).trans (Nat.floor_le (by positivity))
   unfold b
   rw [abs_le]; constructor<;>
    linarith only [(le_div_iff₀ d0).mp p,mul_nonneg (Nat.cast_nonneg (α:=ℝ) i) d0.le]
 · intro a ha
   change |_- _| ≤ h at ha
   let i:= ⌊(a- log k+h)/d⌋₊
   have e:i≤ ⌊2*h/d⌋₊ :=Nat.floor_mono (div_le_div_of_nonneg_right (by linarith only [(abs_le.mp ha).2]) d0.le)
   refine ⟨b i,Finset.mem_image_of_mem _ (Finset.mem_range.mpr (by omega)),?_⟩
   change _≤d
   have p:(i:ℝ)≤(a- log k+h)/d:=
    Nat.floor_le (div_nonneg (by linarith only [(abs_le.mp ha).1]) d0.le)
   have z:(a-log k+h)/d< i+1:=Nat.lt_floor_add_one _
   unfold b
   rw [abs_le]; constructor<;>
    linarith only [d0,(le_div_iff₀ d0).mp p,(div_lt_iff₀ d0).mp z]
variable {K:Type} [Field K] {G:Game K}
def Through (P:G.Scope→ℕ→ℝ→Prop) (n:ℕ) (U:G.Scope):=
 ∀ k<n,1≤k→ ∀ a,Center k a→P U k a
open Game
theorem share (ht:32≤t)
  (P:G.Scope→ℕ→ℝ→Prop)
  (mono: ∀ U V,V⊆U→ ∀ k a,P U k a→P V k a)
  (step: ∀ k,1≤k→ ∀ a,Center k a→ ∀ U,Through P k U→
    G.Get (precision t k) (fun V=>V⊆U→
     ∀ b,|a-b| ≤ 0.001*radius t k→P V k b))
  (n:ℕ) (hn:1≤n):
  G.Get t (Through P n):=by
 suffices h:G.Win (exp (-t)*(1-1/n)) (Through P n) from
  h.weaken (mul_le_of_le_one_right (exp_pos _).le (sub_le_self _ (by positivity)))
 induction n,hn using Nat.le_induction with
 | base=>exact Win.pure (by simp) (fun _ k h g=>by omega)
 | succ k hk ih=>
  obtain ⟨s,small,c,cover⟩:=centers ht hk
  let g:=10*(t+log k)
  have e:exp (-g)≤exp (-t)/(k*(k+1:ℝ)):=by
    have a:(1:ℝ)≤k:=by exact_mod_cast hk
    have hk0:(0:ℝ)<k:=by linarith only [a]
    have b:(k:ℝ)+1≤2*k:=by linarith only [a]
    have h2:2≤exp 1:=by linarith only [add_one_le_exp 1]
    apply (le_div_iff₀ (by positivity)).mpr
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
     (b.trans (mul_le_mul_of_nonneg_right h2 hk0.le)) hk0.le) (exp_pos _).le).trans ?_
    have q:exp (-g+(log k+(1+log k)))≤exp (-t):=
     exp_le_exp.mpr (by unfold g; linarith only [ht,log_nonneg a])
    rwa [exp_add,exp_add,exp_add,exp_log hk0] at q
  refine ih.bind (b:=exp (-g)) ?_ ?_
  · refine (add_le_add le_rfl e).trans (le_of_eq ?_)
    push_cast
    have hk0:0<(k:ℝ):=by exact_mod_cast hk
    field_simp
    ring
  intro U h
  refine (Get.batchOn (fun a ha=>step k hk a (c a ha) U h)
    g ((small.trans (exp_le_exp.mpr (by
     have a:(1:ℝ)≤k:=by exact_mod_cast hk
     unfold g precision
     linarith only [ht,log_nonneg a]))))).win.map ?_
  intro V f sub j hj pos b hb
  rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with lt|rfl
  · exact mono _ _ sub _ _ (h _ lt pos _ hb)
  · obtain ⟨a,ha,e'⟩:=cover b hb
    exact f a ha sub b e'
end Token
end OAI.NumberTheory.RankCircuits.Sharp
end
end
end
