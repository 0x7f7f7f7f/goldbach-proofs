import Conjectures.Bsd.ClosureErCabLaunchV1Reserve.D068
section
-- SPDX-License-Identifier: Apache-2.0
-- openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Aero
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis ScoreSector Bose Device
open scoped Classical
variable {S K A α:Type} [Field K] {v:AbsoluteValue K ℝ} {W:Finset S→ℝ}
 (p:Price W v)
open Polynomial Chip
variable (lo hi:Pair S)
abbrev scopeDev [CommRing A] (z:A):Device S A:=
 (tap lo.site lo.score (C z+Polynomial.X)).row hi
def scope [CommRing A] [Algebra K A] (z:A):=
 mint (sectorMarket p) (scopeDev lo hi z)
def pulse:=hingeCost (p.d lo.site hi.site) (hi.score-lo.score)
def Low:=lo.score<hi.score∨lo=hi
lemma scope_val [CommRing A] (z:A) (j k:ℕ):
  (scopeDev lo hi z).val (j,k)=j.choose k*z^(j-k):=by
 change ((C z+Polynomial.X)^j).coeff k=_
 rw [add_comm,coeff_X_add_C_pow,mul_comm]
variable [CommRing A] [Algebra K A]
lemma scope_mask (z:A):
  scope p lo hi z=
   mint (sectorMarket p) (mask hi ∅ {lo} z):=
 same ((bundle_singleton ..).symm.trans ((one_prod ..).symm.trans
  ((bundle_empty ..).symm.prod (Same.refl _))) |>.row _)
lemma issue_scope {B:Type} [CommRing B] [Algebra K B] (g:A→ₐ[K] B) (z:A):
  issue g (scope p lo hi z)= scope p lo hi (g z):=by
 rw [scope,issue_mint]
 refine mint_eq (.refl _) (fun _ _ _ h=>h) ?_ (fun _=>rfl)
 rintro ⟨j,k⟩
 change g ((scopeDev _ _ z).val (j,k))=(scopeDev _ _ (g z)).val (j,k)
 rw [scope_val,scope_val,map_mul,map_natCast,map_pow]
variable {lo hi}
lemma via_scalar {D:Device S A} {c:ℝ} (h:Scalar p D c):
  mint (sectorMarket p) D=coin c:=by
 apply asset_ext
 intro R
 rw [←zero_add (coin c),run_coin,←mint_zero,run_mint,run_mint]
 exact h.bill R
lemma model_coin (F:Finset (Pair S)) {c:ℝ} (h:model p hi F=c):
  mint (sectorMarket p) (modelDevice A hi F)=coin c:=
 via_scalar _ (h ▸ model_scalar ..)
lemma model_pulse (h:Low lo hi):
  model p hi (∅ ∪{lo})= pulse p lo hi:=by
 rw [Finset.empty_union];exact model_wire _ _ _ h
lemma scope_zero (h:Low lo hi):
  scope p lo hi (0:A)=coin (pulse p lo hi):=by
 rw [scope_mask,same (mask_zero ..)]
 exact model_coin _ _ (model_pulse _ h)
lemma pulse_le_scope (h:Low lo hi) (z:A):
  coin (pulse p lo hi)≤ scope p lo hi z:=by
 rw [scope_mask, ←model_coin _ _ (model_pulse _ h)]
 exact via (mask_high ..)
lemma scope_supply (h:Low lo hi) (x y:A):
  scope p lo hi (x+y)≤ port p hi x+port p lo y+coin (pulse p lo hi):=by
 rw [scope_mask,←bank_singleton,←bank_singleton _ lo,
  ←Finset.insert_empty (a:=hi),bank,bank,←mint_prod]
 exact via_fee fun R=>model_pulse p h ▸ mask_bill_free ..
lemma scope_pay (h:Low lo hi) (z:A):
  scope p lo hi z≤ port p lo z+coin (pulse p lo hi):=by
 rw [add_comm, ←scope_zero (A:=A) _ h,scope_mask,scope_mask,
  ←bank_singleton,bank, ←mint_prod]
 nth_rw 1 [←zero_add z]
 exact via (mask_add_right ..)
lemma scope_via_stamp [Finite α] (h:Low lo hi) (hl:lo.score≤0)
  {z:α→K} (hb: ∀a,v (z a)≤1):
  scope p lo hi z≤ stamp (sectorMarket p) lo.site z+coin (pulse p lo hi):=
 (scope_pay _ h _).trans (add_le_add (stamp_port fun a _=>
  (add_nonpos) hl (Real.log_nonpos (v.nonneg _) (hb a))) le_rfl)
end Aero
end RankCircuits
end NumberTheory
end OAI
end
end
section
noncomputable section
open OAI.NumberTheory.Transcendence.Tensor WireGeometry OAI.NumberTheory.ExtendedRiemannHypothesis
open scoped Classical
variable {S K:Type} {W:Finset S→ℝ}
 [Field K] {v:AbsoluteValue K ℝ} {P:Price W v}
 {S' :Type} {W' :Finset S'→ℝ} {Q:Price W' v}
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Price
variable {X I:Type}
lemma Extends.sector {f:S→S'} (h:Q.Extends f P)
  {L:Layout S X} (hL:L.supp.Finite) {w:X→ℝ} (hw:L.IsScore w) (T:X→K):
  Q.sector (L.map f) w T=P.sector L w T:=by
 have:=Q.sector_scale P hL f id hw T zero_lt_one
  (fun M _ D=>by rw [one_mul,Layout.map_id];exact congrArg (WithBot.unbotD 0) (h M D))
 simpa using this
lemma sector_between (P:Price W v)
  {L:Layout I X} (hL:L.supp.Finite) {w a b:X→ℝ}
  (ha:L.IsScore a) (hb:L.IsScore b) {T:X→K}
  {t:ℝ} (ht:t∈ Set.Icc 0 1)
  (f g h:I→S) (hm: ∀i,Between P.d (f i) (g i) (h i) t)
  (hw: ∀x,T x≠0→w x≤(1-t)*a x+t*b x):
  P.sector (L.map h) w T≤
    (↑(1-t):EReal)*P.sector (L.map f) a T+t*P.sector (L.map g) b T:=by
 exact P.sector_interp P P hL h f g ha hb (sub_nonneg.mpr ht.2) ht.1
  (fun M _ D=>P.real_between M D f g h ht (fun i _=>hm i)) hw
end OAI.NumberTheory.ExtendedRiemannHypothesis.Price
namespace OAI.NumberTheory.RankCircuits.Bose
open Chip
lemma modelLayout_map {I:Type} (r:S) (p:I→S) (f:S→S'):
  (modelLayout r p).map f= modelLayout (f r) (fun i=>f (p i)):=by
 simp [modelLayout,Layout.map_prod,Layout.map_pi,Layout.map_atom]
def modelScore {I:Type} [Fintype I] (b:ℝ) (a:I→ℝ)
  (x:(I→ℕ)× ℕ):=
 ∑i,a i*x.1 i-b*x.2
lemma model_isScore {I:Type} [Fintype I] (r:S) (p:I→S)
  (b:ℝ) (a:I→ℝ):
  (modelLayout r p).IsScore (modelScore b a):=
 Layout.IsScore.prod
  (.pi (w:=fun i (d:ℕ)=>a i*d) (fun i=>Layout.isScore_atom (p i) _))
  (Layout.isScore_atom r (fun d:ℕ=> -(b*d)))
lemma model_finite_supp {I:Type} [Finite I] (r:S) (p:I→S):
  (modelLayout r p).supp.Finite:=by
 let f:Option I→S:=fun i=>i.elim r p
 change (modelLayout (f none) (fun i=>f (some i))).supp.Finite
 rw [←modelLayout_map,Layout.supp_map]
 exact Set.toFinite _ |>.image f
lemma model_extend {f:S→S'} (h:Q.Extends f P)
  (r:Pair S) (F:Finset (Pair S)):
  model Q (r.map f) (F.image (Pair.map f))= model P r F:=by
 rw [model_index P _ _ (fun i:F=>i.val) (fun _=>by simp),
  model_index Q _ _ (fun i:F=>i.val.map f) (fun _=>by simp)]
 simp only [Pair.map]
 rw [←modelLayout_map]
 exact h.sector (model_finite_supp ..) (model_isScore ..) _
lemma model_convex {I:Type} [Fintype I]
   (r:Pair S)
   (p q m:I→Pair S)
   {t:ℝ} (ht:t∈ Set.Icc 0 1)
   (hm: ∀i,Between P.d (p i).site (q i).site (m i).site t)
   (hb: ∀i,(m i).score≤(1-t)*(p i).score+t*(q i).score):
   model P r (Finset.univ.image m)≤
     (↑(1-t):EReal)*model P r (Finset.univ.image p)+t*model P r (Finset.univ.image q):=by
 rw [model_index P _ (Finset.univ.image p) p (fun _=>by simp),
   model_index P _ (Finset.univ.image q) q (fun _=>by simp),
   model_index P _ _ m (fun _=>by simp)]
 let sites (p:I→Pair S) (i:Option I):=i.elim r.site (fun j=>(p j).site)
 let L:=modelLayout none (@some I)
 have h (p:I→Pair S):
     modelLayout r.site (fun i=>(p i).site)=L.map (sites p):=
   (modelLayout_map none (@some I) (sites p)).symm
 rw [h m,h p,h q]
 refine P.sector_between (Set.toFinite _)
   (model_isScore _ _ _ (fun i=>(p i).score))
   (model_isScore _ _ _ (fun i=>(q i).score)) ht _ _ _ ?_ ?_
 · rintro (_|i)
   · simp [sites,Between]
   · exact hm i
 · rintro ⟨d,e⟩-
   dsimp [modelScore]
   have ha:=Finset.sum_le_sum (s:=Finset.univ) fun i _=>
     mul_le_mul_of_nonneg_right (hb i) (Nat.cast_nonneg (d i))
   simp_rw [add_mul,mul_assoc,Finset.sum_add_distrib, ←Finset.mul_sum] at ha
   linarith
lemma model_approx [Price.Geometry] {I:Type} [Fintype I]
   (P:Price W v) (r:Pair S) (p q m:I→Pair S)
   {t:ℝ} (ht:t∈ Set.Icc 0 1)
   (he: ∀i,(m i).score<(1-t)*(p i).score+t*(q i).score):
   ∃d:I→ℝ,(∀i,0≤d i∧
      d i^2≤(1-t)*P.d (p i).site (m i).site^2+
       t*P.d (q i).site (m i).site^2-
       t*(1-t)*P.d (p i).site (q i).site^2)∧
     model P r (Finset.univ.image m)≤
      (↑(1-t):EReal)*model P r (Finset.univ.image p)+
      t*model P r (Finset.univ.image q)+
      ↑(∑i,hingeCost (d i) ((1-t)*(p i).score+t*(q i).score-(m i).score)):=by
 obtain ⟨_,Q,hQ,hj⟩:=Price.Geometry.insert_many P
   (fun i=>(p i).site) (fun i=>(q i).site) _ (fun _=>ht)
 let f:S→S⊕I:=Sum.inl
 refine ⟨fun i=>Q.d (f (m i).site) (.inr i),fun i=>⟨Q.d_nonneg .., ?_⟩, ?_⟩
 · dsimp only
   rw [Q.d_comm]
   simpa only [f,hQ.d] using Price.Geometry.cat Q ht (hj i) (f (m i).site)
 rw [←model_extend hQ, ←model_extend hQ r (Finset.univ.image p),
   ←model_extend hQ r (Finset.univ.image q),
   Finset.image_image,Finset.image_image,Finset.image_image]
 let z (i:I):Pair (S⊕I):=⟨.inr i,(1-t)*(p i).score+t*(q i).score⟩
 have h:=model_attach_many Q (r.map f) (Finset.univ.image z)
   Finset.univ (Pair.map f∘m) z
     (fun i hi=>Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hi))
 refine (model_mono Q _ Finset.subset_union_right).trans (h.trans
   (add_le_add (model_convex _ _ _ z ht hj (fun _=>le_rfl)) ?_))
 rw [ereal_coe_sum]
 exact Finset.sum_le_sum fun i _=>
   (model_wire Q (z i) ((m i).map f) (.inl (he i))).le
end Bose
end RankCircuits
end NumberTheory
end OAI
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Por
open Growth NSA St MeasureTheory Velo
open Square ScaleSeq Igneous Freeze HX HX.Obj Assembly
open Pas (Deck Across)
private theorem sizeMul96 {x y e:fixed ℝ} (X:Size x e) (Y:Size y 1):
   Size (x*y) e:=by
 refine ⟨mul_pos X.1 Y.1, ?_, ?_⟩
 · simpa only [mul_one] using X.2.1.mul Y.2.1
 · simpa only [mul_one] using X.2.2.mul Y.2.2
private theorem sizeInv96 {y:fixed ℝ} (Y:Size y 1):Size y⁻¹ 1:=by
 refine ⟨inv_pos.mpr Y.1, ?_, ?_⟩
 · simpa only [one_mul,mul_inv_cancel₀ Y.1.ne'] using
    (Y.2.2.mul (Grow.refl (g:=2) y⁻¹))
 · simpa only [one_mul,mul_inv_cancel₀ Y.1.ne'] using
    (Y.2.1.mul (Grow.refl (g:=2) y⁻¹))
private theorem sizeStd96 {y:ℝ} (hy:0<y):Size (std y) 1:=by
 have pos:0< std y:=std_lt.mpr hy
 refine ⟨pos,(HasSt.of_std y).bdd,?_⟩
 have t:=((HasSt.of_std y).inv hy.ne').bdd.mul (Grow.refl (g:=2) (std y))
 simpa only [inv_mul_cancel₀ pos.ne',one_mul] using t
private theorem sizeB96 {x y:fixed ℝ} (X:Size x 1) (l:x<y) (u:y≤2*x):
   Size y 1:=by
 have p:=X.1.trans l
 refine ⟨p,Grow.trans (Grow.of_abs_le ?_) (X.2.1.add X.2.1),
   X.2.2.trans (Grow.of_abs_le ?_)⟩
 · rw [abs_of_pos p,abs_of_pos (add_pos X.1 X.1), ←two_mul]
   exact u
 · rw [abs_of_pos p,abs_of_pos X.1];exact l.le
private theorem sizeSlot96 {x:Slot} (X:Size x.a 1):Size x.b 1:=
 sizeB96 X x.lt x.b_le
private theorem sizeZone96 {r:Grove} (h:r.Zone):Size r.b 1:=
 sizeB96 h.1 h.2.1 h.2.2
private theorem rootBound96 {K:Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  {x:K} (h:Grow 2 (x^2) 1):Grow 2 x 1:=by
 refine Grow.trans (Grow.of_abs_le ?_) ((Grow.refl 1).add h)
 apply le_trans _ (le_abs_self _)
 rw [←sq_abs]
 nlinarith [sq_nonneg (|x|-1)]
private theorem leBound96 {K:Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  {x y:K} (p:0≤x) (l:AlmostLE 2 x y) (m:Grow 2 y 1):Grow 2 x 1:=by
 have t:Grow 2 (max (x-y) 0) 1:=Much.grow l
 refine Grow.trans (Grow.of_abs_le ?_) (t.add m)
 rw [abs_of_nonneg p]
 exact le_trans (sub_le_iff_le_add.mp (le_max_left (x-y) 0)) (le_abs_self _)
private theorem stRes96 {G:Scale} {x:fixed ℝ} (l:Grow 2 x 1):
  HasSt (G.res x) (sts x):=by
 apply HasSt.val.mp
 refine (has_sts l).of_approx (AlmostEq.symm ?_)
 exact fun h=>Scale.res_approx (G:=G) l.weaken (Grow.weaken h)
variable [PlaceAPI]
 {z:Archive} {F:Cab z} {ξ ε:(fixed Real)} {r:Grove}
namespace Stage
variable (S:Stage F ξ ε r)
 {a b:Slot} {i j:ℤ} {w h:(fixed Real)}
set_option synthInstance.maxSize 2048 in
structure Cruise (C:ℝ):Prop where
 nn:0≤C
 pulse:F.Pulse
 cold {i a x}:r.Tag ε i a→OAI.NumberTheory.RankCircuits.Growth.Grow (2) (x) (1)→
  OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE (2) (((S.wave a x).nd (S.cold a))^2) (z.main.G.ofReal ((C*sts x)^2))
namespace Cruise
variable {S} {C:ℝ} (q:S.Cruise C)
 {x:(fixed Real)} (l:OAI.NumberTheory.RankCircuits.Growth.Grow (2) (x) (1))
include q
set_option synthInstance.maxSize 2048 in
lemma bar_raw (ha:r.Tag ε i a) (H:Size h ε):
  OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE (2) ((S.bar ha H).speed (Token.tap i x l)) (z.main.G.ofReal ((C*sts x)^2)):=
 (AlmostLE.of_le (S.bar_speed ha H l)).trans (q.cold ha l)
set_option synthInstance.maxSize 2048 in
lemma bar_fin (ha:r.Tag ε i a) (H:Size h ε):
  (S.bar ha H).Finite (Token.tap i x l):=by
 unfold Body.Finite
 exact leBound96 ((S.bar ha H).speed_nn _) (q.bar_raw l ha H) (HasSt.ofReal _ _).bdd
set_option synthInstance.maxSize 2048 in
lemma bar_pace (ha:r.Tag ε i a) (H:Size h ε):
  (S.bar ha H).pace (Token.tap i x l)≤(C*sts x)^2:=
 ((q.bar_fin l ha H).st.le (HasSt.ofReal _ _)).mpr (q.bar_raw l ha H)
set_option synthInstance.maxSize 2048 in
lemma rect_fin (i:ℤ) (W:Size w ε) (H:Size h ε):
  (S.rect W H).Finite (Token.tap i x l):=by
 obtain ⟨a,ha,f,_⟩:=S.fitting W H i
 obtain ⟨_,u⟩:=S.hatch W H ha f
 exact u.finite (q.bar_fin l ha H)
set_option synthInstance.maxSize 2048 in
def width (q:S.Cruise C) {x:(fixed Real)} (l:OAI.NumberTheory.RankCircuits.Growth.Grow (2) (x) (1)) (i:ℤ) (H:Size h ε):Slope ε where
 pos:=S.e.1
 f W:=(S.rect W H).pace (Token.tap i x l)
 nn W:=(q.rect_fin l i W H).nn
 add X Y:=by
  have k:=(S.vertical (X.plus Y) H X Y rfl).fuel (q.rect_fin l i (X.plus Y) H)
  simp only [Body.fuel,S.rect_mass] at k
  apply le_of_mul_le_mul_right _ (H.span_pos S.e.1)
  linarith
set_option synthInstance.maxSize 2048 in
lemma rect_pace (i:ℤ) (W:Size w ε) (H:Size h ε):
  (S.rect W H).pace (Token.tap i x l)≤(C*sts x)^2:=by
 let v:=h*(r.b*r.p.num^i)
 have V:Size v ε:=sizeMul96 H (sizeMul96 (sizeZone96 S.zone) (r.power i))
 refine (q.width l i H).slope_bound (D:=span ε v*(C*sts x)^2) ?_ W
 intro y Y
 obtain ⟨a,ha,f,e⟩:=S.fitting Y H i
 obtain ⟨_,u⟩:=S.hatch Y H ha f
 have p:=(u.fuel (q.bar_fin l ha H)).trans (mul_le_mul_of_nonneg_left
  (q.bar_pace l ha H) (S.bar ha H).mass_pos.le)
 rw [ha.2.1] at e
 change y+v=_ at e
 change (S.rect Y H).mass*(S.rect Y H).pace (Token.tap i x l)≤(S.bar ha H).mass*(C*sts x)^2 at p
 rw [S.rect_mass,S.bar_mass,←e,Y.span_add V] at p
 change span ε y*(S.rect Y H).pace _≤_
 apply le_of_mul_le_mul_right _ (H.span_pos S.e.1)
 linarith
set_option maxHeartbeats 1400000 in
set_option synthInstance.maxSize 2048 in
lemma beats (W:Size w ε) (H:Size h ε):
  F.Beats (S.rectM W H).deck S.unit (S.rect W H).base C (r.θ z):=by
 refine q.pulse _ S.unit (fun i=>⟨(S.unit_size i).1,
  ((S.unit_size i).2.1.trans S.e.2.1).weaken,S.e.2.2.trans (S.unit_size i).2.2.weaken⟩) S.unit_step _ (S.rooted W H)
  C q.nn ?_
 intro i x l
 let d:=((S.rect W H).run (Token.tap i x l)).nd (S.rect W H).base
 have sq:HasSt (d^2) _:=(q.rect_fin l i W H).st
 have st:=has_sts (rootBound96 sq.bdd)
 have b:sts d≤C* |sts x| :=by
  apply le_of_sq_le_sq _ (mul_nonneg q.nn (abs_nonneg _))
  rw [(st.pow 2).unique sq,mul_pow,sq_abs,←mul_pow]
  exact q.rect_pace l i W H
 have sx:HasSt (z.main.G.res x) (sts x):=stRes96 l
 exact (st.le ((HasSt.ofReal z.main.G C).mul sx.abs)).mp b
end Cruise
end Stage
end OAI.NumberTheory.RankCircuits.Por
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Por
open Growth NSA St MeasureTheory Velo
open Square ScaleSeq Igneous Freeze HX HX.Obj Assembly
open Pas (Deck Across)
variable [PlaceAPI]
 {z:Archive} {F:Cab z} {ξ ε:(fixed Real)} {r:Grove}
omit [PlaceAPI] in
set_option synthInstance.maxSize 2048 in
lemma Grove.Tag.le {i} {a b} (ha:r.Tag ε i a) (hb:r.Tag ε i b)
  (l:a.t≤b.t):a≤b:=by
 rw [Slot.le_def,ha.same hb,HB.subset]
 exact ⟨⟨le_rfl,le_rfl⟩,l⟩
namespace Stage
variable (S:Stage F ξ ε r)
 {a b:Slot} {i j:ℤ} {w h:(fixed Real)}
variable (W:Size w ε) (H:Size h ε)
set_option synthInstance.maxSize 2048 in
lemma overtake (ha:r.Tag ε i a) (hb:r.Tag ε i b)
  (ab:a≤b) (f:(r.pane w h).Fits z.main b)
  (wide:a.t*r.p.log+h*a.b≤w):
  ∃u,Bridge (S.rect W H) (S.bar ha H) u∧
    u.comp ((r.pane w h).shutter z.main b)=
     (r.into z.main a h).comp (z.main.resY b a r.p .canon):=by
 let j:=z.main.resY b a r.p .canon
 let g:=(r.into z.main a h).comp j
 let e:=z.main.step r.p w
 have bill:OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostEq (z.main.sharp.v) (w) (z.main.fare r.p e):=f.ok.step
 have y:OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE (z.main.sharp.v) (h*a.b) (z.main.fare r.p e-a.t*r.p.log*Mode.canon.flag):=by
  have:Mode.canon.flag≤1:=by unfold Mode.flag;split<;>norm_num
  have t:=mul_le_of_le_one_right (mul_pos a.t_pos r.log.1).le this
  have a1:h*a.b≤w-a.t*r.p.log*Mode.canon.flag:=by linarith only [wide,t]
  exact AlmostLE.trans (AlmostLE.of_le a1) (almost_shift (AlmostEq.le bill)
    (AlmostLE.refl (a.t*r.p.log*Mode.canon.flag)) (by ring))
 have d:(z.main.powY a r.p .canon e).range≤
    (r.full z.main a).rollIm (z.main.G.res h):=
  z.main.powY_range_le (S.live ha) S.has z.main.valid_canon (S.mod_size H) y
 have link:(S.root hb).deck.Link (S.root ha).deck j:=
  ((S.land hb).link_res ab (S.land ha)).retag _
 have k:((r.pane w h).shutter z.main b).ker≤ g.ker:=by
  unfold g
  rw [S.shutter_ker hb f bill,←Hom.preimage_bot,Hom.preimage_comp,
     Hom.preimage_bot,toBar_ker,←Hom.image_le,Hom.image_sup]
  refine sup_le ?_ ?_
  · rw [←Hom.image_top, ←Hom.image_comp,link.depth,Hom.image_comp,S.root_depth]
    exact (Hom.image_le_range ..).trans d
  · rw [Hom.image_rollIm];exact Sub.roll_le_rollIm ..
 let u:=Hom.epiDesc _ g f.shutter_surj k
 have eq:u.comp ((r.pane w h).shutter z.main b)= g:=by
  apply Hom.ext;intro;rw [Hom.comp_apply];exact Hom.epiDesc_spec ..
 refine ⟨u,?_,eq⟩
 unfold rect bar
 apply Wire.bridge
 apply (S.shutter W H hb f).cancel
 rw [eq]
 exact S.res_wire hb ha ab H (S.bar_block ha H).free.kill (S.inlet ha h)
include S H in
set_option synthInstance.maxSize 2048 in
lemma chase_fit (ha:r.Tag ε i a) (hb:r.Tag ε i b)
  (f:(r.pane w h).Fits z.main b) (wide:a.t*r.p.log+h*a.b≤w):a≤b:=by
 have l:w+h*b.b≤b.t*r.p.log:=f.2.2.2
 apply ha.le hb
 exact le_of_mul_le_mul_right ((le_add_of_nonneg_right (mul_pos H.1 a.b_pos).le).trans
  (wide.trans ((le_add_of_nonneg_right (mul_pos H.1 b.b_pos).le).trans l))) r.log.1
set_option synthInstance.maxSize 2048 in
lemma over_bar (ha:r.Tag ε i a) (wide:a.t*r.p.log+h*a.b≤w):
  ∃u,Bridge (S.rect W H) (S.bar ha H) u:=by
 obtain ⟨_,hb,f,_⟩:=S.fitting W H i
 obtain ⟨u,v,_⟩:=S.overtake W H ha hb (S.chase_fit H ha hb f wide) f wide
 exact ⟨u,v⟩
set_option synthInstance.maxSize 2048 in
lemma diamond_rect (ha:r.Tag ε i a)
  {d t u v} (D:Size d ε) (T:Size t ε) (U:Size u ε) (V:Size v ε)
  (width:w=u+v) (depth:h=d+t)
  (wide:a.t*r.p.log+h*a.b≤w)
  (wide' :a.t*r.p.log+d*a.b≤u) (k):
  OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE (S.board.prec) ((S.bar ha H).energy k-(S.bar ha T).energy k) (
      (S.rect W H).energy k-(S.rect V H).energy k-(S.rect U T).energy k):=by
 obtain ⟨_,hb,f,_⟩:=S.fitting W H i
 have ab:=S.chase_fit H ha hb f wide
 obtain ⟨q,b,e⟩:=S.overtake W H ha hb ab f wide
 have x:=S.trimmer W H U H (by rw [width];exact le_add_of_nonneg_right V.1.le) le_rfl
 have y:=S.trimmer U H U D le_rfl (by rw [depth];exact le_add_of_nonneg_right T.1.le)
 obtain ⟨q',_,e'⟩:=S.overtake U D ha hb ab (y.crop_fits (x.crop_fits f)) wide'
 have le:z.main.G.res d≤z.main.G.res h:=by
  rw [depth,Scale.res_add (S.mod_size D) (S.mod_size T)]
  exact le_add_of_nonneg_right (S.pos T).le
 refine diamond (S.vertical W H U V width)
  (S.horizontal U H D T depth).rebate b
  (S.bar_split ha H D T le depth).rebate ?_ k
 have eq:((r.full z.main a).barCut le).comp q=
    q'.comp (((r.pane u h).trim z.main u d).comp ((r.pane w h).trim z.main u h)):=by
  apply Pas.right_epi f.shutter_surj
  rw [Hom.comp_assoc,e,Hom.comp_assoc q',Hom.comp_assoc,x.trim_shutter f,
     y.trim_shutter (x.crop_fits f),e']
  apply Hom.ext;intro;rw [Hom.comp_apply,Hom.comp_apply,Hom.comp_apply];exact barCut_toBar ..
 rw [eq]
 intro _ _ m
 rw [Hom.mem_ker,Hom.comp_apply,Hom.mem_ker.mp m,Hom.apply_zero]
end Stage
end OAI.NumberTheory.RankCircuits.Por
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Aero
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis ScoreSector Bose Device
open scoped Classical
open WireGeometry
variable {S T K:Type} [Field K] {v:AbsoluteValue K ℝ} {W:Finset S→ℝ}
 {U:Finset T→ℝ}
structure Window (p:Price W v) (t:ℝ) (T:Type) where
 U:Finset T→ℝ
 q:Price U v
 inc:S→T
 extends_price:q.Extends inc p
 frac:t∈ Set.Icc 0 1
variable {p:Price W v} {t:ℝ} (w:Window p t T)
structure Lane where
 left:S
 right:S
 mid:T
 fits:Between w.q.d (w.inc left) (w.inc right) mid t
variable {A B:Type}
structure Truck (A:Type) where
 X:Type
 lay:Layout (Lane w) X
 few:lay.supp.Finite
 val:X→A
 l:X→ℝ
 r:X→ℝ
 m:X→ℝ
 ls:lay.IsScore l
 rs:lay.IsScore r
 ms:lay.IsScore m
 bound (x):m x≤(1-t)*l x+t*r x
variable {w}
abbrev send (f:S→T) (d:Device S A):Device T A:=
 ⟨d.X,d.loc.map f,d.w,d.isScore.map _,d.val⟩
abbrev Truck.L (d:Truck w A):Device S A:=
 ⟨d.X,d.lay.map Lane.left,d.l,d.ls.map _,d.val⟩
abbrev Truck.R (d:Truck w A):Device S A:=
 ⟨d.X,d.lay.map Lane.right,d.r,d.rs.map _,d.val⟩
abbrev Truck.M (d:Truck w A):Device T A:=
 ⟨d.X,d.lay.map Lane.mid,d.m,d.ms.map _,d.val⟩
abbrev Truck.prod [Mul A] (d e:Truck w A):Truck w A where
 X:=d.X×e.X
 lay:=d.lay.prod e.lay
 few:=(d.few.union e.few).subset (Layout.supp_prod ..)
 val p:=d.val p.1*e.val p.2
 l p:=d.l p.1+e.l p.2
 r p:=d.r p.1+e.r p.2
 m p:=d.m p.1+e.m p.2
 ls:=d.ls.prod e.ls
 rs:=d.rs.prod e.rs
 ms:=d.ms.prod e.ms
 bound x:=by
  rw [mul_add,mul_add,add_add_add_comm]
  exact add_le_add (d.bound _) (e.bound _)
variable [CommRing A] [Algebra K A]
def Convoy (w:Window p t T) (x y z:Asset (sectorMarket p) A) (fee:ℝ):Prop:=
 ∃(d:Truck w A) (b:Device S A),b.loc.supp.Finite∧
  x= mint _ d.L∧y= mint _ d.R∧z= mint _ b∧
  mint (sectorMarket w.q) (send w.inc b)≤ mint _ d.M+coin fee
variable {x y z:Asset (sectorMarket p) A} {c:ℝ}
lemma Convoy.issue [CommRing B] [Algebra K B] (h:Convoy w x y z c) (f:A→ₐ[K] B):
  Convoy w (issue f x) (issue f y) (issue f z) c:=by
 obtain ⟨d,b,g,rfl,rfl,rfl,h⟩:=h
 refine ⟨{d with val:=f∘d.val},b.map f,g,
  issue_mint ..,issue_mint ..,issue_mint ..,?_⟩
 simpa using! (Aero.issue f).monotone' h
omit [CommRing A] [Algebra K A] in
lemma dev_congr {X:Type} {l l' :Layout S X} (he:l=l') {w:X→ℝ} {h h'} {f:X→A}:
 (⟨X,l,w,h,f⟩:Device S A)=⟨X,l',w,h',f⟩:=by cases he;rfl
lemma Convoy.add {x' y' z' :Asset (sectorMarket p) A} {c'}
   (h:Convoy w x y z c) (h' :Convoy w x' y' z' c'):
   Convoy w (x+x') (y+y') (z+z') (c+c'):=by
 obtain ⟨d,b,g,rfl,rfl,rfl,h⟩:=h
 obtain ⟨e,b',g',rfl,rfl,rfl,h'⟩:=h'
 simp only [←mint_prod]
 refine ⟨d.prod e,b.prod b',(g.union g').subset (Layout.supp_prod ..),?_,?_,rfl,?_⟩
 · exact congrArg _ (dev_congr (Layout.map_prod ..).symm)
 · exact congrArg _ (dev_congr (Layout.map_prod ..).symm)
 rw [show (d.prod e).M=d.M.prod e.M from dev_congr (Layout.map_prod ..),
   show send w.inc (b.prod b')=(send w.inc b).prod (send w.inc b') from
    dev_congr (Layout.map_prod ..),mint_prod,mint_prod,map_add,
   (add_add_add_comm) (mint _ d.M)]
 exact add_le_add h h'
lemma Convoy.weaken (h:Convoy w x y z c) {e} (he:c≤e):Convoy w x y z e:=
 let ⟨d,b,g,l,r,m,h⟩:=h
 ⟨d,b,g,l,r,m,h.trans (add_le_add le_rfl (coin_mono he))⟩
lemma Convoy.charge_le (h:Convoy w x y z c) (f:A→ₗ[K] K):
  charge f z≤ ↑(1-t)*charge f x+t*charge f y+c:=by
 obtain ⟨d,b,g,rfl,rfl,rfl,h⟩:=h
 have u:=(Aero.charge f).monotone h
 rw [charge_coin,charge_mint,charge_mint] at u
 rw [charge_mint,charge_mint,charge_mint]
 change w.q.sector (b.loc.map w.inc) b.w _≤_ at u
 rw [Price.Extends.sector w.extends_price g b.isScore] at u
 refine u.trans (add_le_add ?_ le_rfl)
 have e (r:Lane w→S) (s) (hs:d.lay.IsScore s):
   w.q.sector (d.lay.map (w.inc∘r)) s (f∘d.val)=
    p.sector (d.lay.map r) s (f∘d.val):=by
  rw [Layout.map_comp]
  exact Price.Extends.sector w.extends_price (by rw [Layout.supp_map];exact d.few.image _) (hs.map _) _
 have hh:=w.q.sector_between d.few d.ls d.rs (T:=f∘d.val) w.frac
  (w.inc∘ Lane.left) (w.inc∘ Lane.right) Lane.mid (fun i=>i.fits)
  (fun x _=>d.bound x)
 rw [e _ _ d.ls,e _ _ d.rs] at hh
 exact hh
lemma Convoy.le (h:Convoy w x y z c) (f:A→ₗ[K] K)
  {a b:ℝ} (ha:charge f x≤a) (hb:charge f y≤b):
  charge f z≤ ↑((1-t)*a+t*b+c):=by
 apply (h.charge_le f).trans
 rw [EReal.coe_add,EReal.coe_add,EReal.coe_mul,EReal.coe_mul]
 exact add_le_add (add_le_add
  (mul_le_mul_of_nonneg_left ha (EReal.coe_nonneg.mpr (sub_nonneg.mpr w.frac.2)))
  (mul_le_mul_of_nonneg_left hb (EReal.coe_nonneg.mpr w.frac.1))) le_rfl
private lemma layunit {l l' :Layout S Unit}:l=l' :=by
 apply Layout.ext;intros;constructor<;>exact fun _=>Layout.refl ..
lemma convoy_coin (a b c:ℝ):
  Convoy w (coin (A:=A) a) (coin b) (coin c) (c-((1-t)*a+t*b)):=by
 let d:=(1-t)*a+t*b
 let g:Truck w A:=
  ⟨Unit, .subsingle _ _,Layout.finite_supp _,fun _=>1,
    fun _=>0+a,fun _=>0+b,fun _=>0+d,
    .const _ _, .const _ _, .const _ _,by simp [d]⟩
 refine ⟨g,(Device.pure 1).bonus c,Layout.finite_supp _,
  congrArg (mint _) (dev_congr layunit),
  congrArg (mint _) (dev_congr layunit),rfl,?_⟩
 rw [show g.M=(Device.pure 1).bonus d from dev_congr layunit,
  show send w.inc ((Device.pure (1:A)).bonus c)=(Device.pure 1).bonus c from dev_congr layunit]
 change coin c≤coin d+coin (A:=A) (P:=sectorMarket w.q) (c-d)
 rw [←map_add,add_sub_cancel]
lemma convoy_coin_refl (a:ℝ):Convoy w (coin (A:=A) a) (coin a) (coin a) 0:=
 (convoy_coin a a a).weaken (le_of_eq (by ring))
lemma convoy_zero:Convoy w (0:Asset _ A) 0 0 0:=by simpa using convoy_coin_refl (w:=w) (A:=A) 0
lemma Convoy.plus {x' y' z' :Asset (sectorMarket p) A}
 (h:Convoy w x y z 0) (h' :Convoy w x' y' z' 0):
 Convoy w (x+x') (y+y') (z+z') 0:=by simpa using h.add h'
lemma convoy_sum {I:Type*} {s:Finset I} {f g k:I→Asset (sectorMarket p) A}
  (h: ∀i∈ s,Convoy w (f i) (g i) (k i) 0):
  Convoy w (∑i∈ s,f i) (∑i∈ s,g i) (∑i∈ s,k i) 0:=by
 induction s using Finset.induction_on with
 | empty=>simp only [Finset.sum_empty];exact convoy_zero
 | insert i s hi ih=>
  rw [Finset.forall_mem_insert] at h
  simpa [hi] using h.1.plus (ih h.2)
def Window.Paths (w:Window p t T) (l r m:S):=
 Between w.q.d (w.inc l) (w.inc r) (w.inc m) t
lemma Window.paths_refl (w:Window p t T) (s:S):w.Paths s s s:=by
 simp [Paths,Between]
open Chip
lemma convoy_port (z:A) {l r m:Pair S} (hs:w.Paths l.site r.site m.site)
  (h:m.score≤(1-t)*l.score+t*r.score):
  Convoy w (port p l z) (port p r z) (port p m z) 0:=by
 let s:Lane w:=⟨_,_,_,hs⟩
 let g:Truck w A:=
  ⟨ℕ, .atom s _,(Set.finite_singleton _).subset (Layout.supp_atom ..),
    fun i=>z^i,
    fun i=>l.score*i,fun i=>r.score*i,fun i=>m.score*i,
    Layout.isScore_atom ..,Layout.isScore_atom ..,Layout.isScore_atom ..,
    fun i=>by rw [←mul_assoc, ←mul_assoc, ←add_mul]
              exact mul_le_mul_of_nonneg_right h (Nat.cast_nonneg _)⟩
 refine ⟨g,tap m.site m.score z,(Set.finite_singleton _).subset (Layout.supp_atom ..),
  congrArg (mint _) (dev_congr (by rw [Layout.map_atom])),
  congrArg (mint _) (dev_congr (by rw [Layout.map_atom])),
  rfl, ?_⟩
 rw [map_zero,add_zero]
 exact le_of_eq (congrArg (mint _) (dev_congr (by rw [Layout.map_atom,Layout.map_atom])))
lemma convoy_port_refl (z:A) (u:Pair S):
  Convoy w (port p u z) (port p u z) (port p u z) 0:=
 convoy_port z (w.paths_refl _) (le_of_eq (by ring))
lemma convoy_stamp {α B:Type} [Finite α] [Nonempty α]
  (s:Lane w) (f:α→B) (m:S):
  Convoy w (stamp _ s.left f) (stamp _ s.right f) (stamp _ m f)
    (w.q.d s.mid (w.inc m)*Real.log (Nat.card (Set.range f))):=by
 let X:=Set.range f
 let v (x:X) (a:α):K:= @ite K (Set.rangeFactorization f a=x) (Classical.propDecidable _) 1 0
 let g:Truck w (α→K):=
  ⟨X, .atom s _,(Set.finite_singleton _).subset (Layout.supp_atom ..),
    v,fun _=>0,fun _=>0,fun _=>0,.const _ _,.const _ _,.const _ _,by simp⟩
 refine ⟨g,Device.atom m (fun _=>0) v,
  (Set.finite_singleton _).subset (Layout.supp_atom ..),
  congrArg (mint _) (dev_congr (by rw [Layout.map_atom])),
  congrArg (mint _) (dev_congr (by rw [Layout.map_atom])),rfl,?_⟩
 rw [show send w.inc (Device.atom m (fun _=>0) v)=
  Device.atom (w.inc m) (fun _=>0) v from dev_congr (by rw [Layout.map_atom]),
  show g.M=Device.atom s.mid (fun _=>0) v from dev_congr (by rw [Layout.map_atom])]
 have h:=stamp_move (P:=sectorMarket w.q) s.mid (w.inc m) f
 rw [QPrice.dist,sector_width _ (by simp)] at h
 exact h
end Aero
end RankCircuits
end NumberTheory
end OAI
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Aero
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis ScoreSector Bose Device
open scoped Classical
variable {S K A α:Type} [Field K] {v:AbsoluteValue K ℝ} {W:Finset S→ℝ}
 (p:Price W v)
open Polynomial Chip
private lemma tap_shift {A:Type} [CommRing A] [Algebra K A]
   (s:S) {b:ℝ} (hb:b≤0) {x:K} (hv:v x≤1) (z:A):
   Device.Le p (tap s b (z-algebraMap K A x)) (tap s b z):=by
 refine (tap_sub ..).trans ((Device.Le.prod_right ?_ _).trans (prod_one ..).le)
 refine here_le_mul (here_tap ..) (here_pure ..) (fun _=>()) (fun n=>x^n) ?_ ?_
 · simp [Algebra.smul_def]
 · intro n _
   exact add_nonpos (mul_nonpos_of_nonpos_of_nonneg hb (Nat.cast_nonneg _))
    (Real.log_nonpos (v.nonneg _) (by rw [map_pow];exact pow_le_one₀ (v.nonneg _) hv))
variable [Fintype α]
def delta (x:α→K) (i:α):K:=
 (∏j∈ Finset.univ.erase i,(x i-x j))⁻¹
lemma delta_ne {x:α→K} (hx:Function.Injective x) (i:α):
  delta x i≠0:=
 inv_ne_zero <| Finset.prod_ne_zero_iff.mpr fun _ hj=>
  sub_ne_zero.mpr fun h=>(Finset.mem_erase.mp hj).1 (hx h.symm)
private def deg (i:α) (n:ℕ) (j:α):=if j= i then n else n+1
private def code (x:α→K) (i:α) (n:ℕ):(α→K)[X]:=
 delta x i^(n+1)• ∏j,(C x+Polynomial.X-algebraMap K _ (x j))^deg i n j
private lemma code_coeff {x:α→K} (hx:Function.Injective x)
   (i:α) (n k:ℕ) (hk:k≤n) (a:α):
   (code x i n).coeff k a= if k=n∧a=i then 1 else 0:=by
 let f:=Pi.evalRingHom (fun _:α=>K) a
 have hf (z:K):Polynomial.map f (algebraMap K _ z)=C z:=by
   change Polynomial.map f (C _)=_
   rw [Polynomial.map_C];rfl
 change f ((code x i n).coeff k)=_
 rw [←coeff_map,code,Algebra.smul_def,Polynomial.map_mul,hf,
     coeff_C_mul,Polynomial.map_prod]
 simp_rw [Polynomial.map_pow,Polynomial.map_sub,hf,Polynomial.map_add,
   Polynomial.map_C,Polynomial.map_X,show f x=x a from rfl]
 rw [←Finset.mul_prod_erase _ _ (Finset.mem_univ a),add_sub_cancel_left,coeff_X_pow_mul']
 by_cases e:a= i
 · subst a
   rw [show deg i n i=n by simp [deg]]
   split
   · have:k=n:=by omega
     subst k
     rw [Nat.sub_self, ←constantCoeff_apply,map_prod]
     simp only [map_pow,map_sub,map_add]
     simp
     have hx' :=delta_ne hx i
     rw [delta] at hx' ⊢
     rw [Finset.prod_congr rfl (show ∀j∈ Finset.univ.erase i,
      (x i-x j)^deg i n j=(x i-x j)^(n+1) from fun j hj=>by
       rw [deg,ite_eq_right (Finset.mem_erase.mp hj).1])]
     simp only [ne_eq,inv_eq_zero] at hx'
     rw [Finset.prod_pow,←mul_pow,inv_mul_cancel₀ hx',one_pow]
   · simp [show k≠n by omega]
 · simp [deg,e,show ¬n+1≤k by omega]
private abbrev panel (x:α→K) (lo:Pair S) (c:ℝ):=
 atom lo.site (fun i:α× ℕ=> -c*i.2) (fun i=>code x i.1 i.2)
private lemma supply_panel {x:α→K} (hv: ∀i,v (x i)≤1)
  {lo:Pair S} (hl:lo.score≤0) {c}
  (hc: ∀i,Real.log (v (delta x i))-Nat.card α*lo.score≤c):
  Device.Le p (panel x lo c) ((tap lo.site lo.score (C x+Polynomial.X)).bonus c):=by
 refine Device.Le.trans ?_ (((Device.stock_tap ..).pi_le
  (fun j=>tap_shift p lo.site hl (hv j) _)).bonus c)
 refine here_le_mul (here_atom ..) ((here_pi fun j=>here_tap ..).bonus _)
  (fun (i,n) j=>deg i n j) (fun (i,n)=>delta x i^(n+1)) (fun _=>rfl) ?_
 rintro ⟨i,n⟩ _
 change-c*n+Real.log (v (delta x i^(n+1)))≤
  (∑j,lo.score*deg i n j)+c
 have h: ∀j,lo.score* ↑(n+1)≤lo.score*deg i n j:=
  fun j=>mul_le_mul_of_nonpos_left (by norm_cast;unfold deg;split<;>omega) hl
 have sum:=Finset.sum_le_sum (s:=Finset.univ) fun j _=>h j
 have fee:=mul_le_mul_of_nonneg_right (hc i) (Nat.cast_nonneg (n+1))
 rw [map_pow,Real.log_pow]
 simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.card_eq_fintype_card,
  Nat.cast_add,Nat.cast_one] at*
 linarith
def soften (lo:Pair S) (c:ℝ):Pair S:=⟨lo.site,-c⟩
omit [Fintype α] in
private lemma soft_val (lo hi:Pair S) (c) (i k:ℕ):
  (scopeDev (soften lo c) hi (0:α→K)).val (i,k)= if k=i then 1 else 0:=by
 change ((C (0:α→K)+Polynomial.X)^i).coeff k=_
 rw [map_zero,zero_add,coeff_X_pow]
private lemma decodes {x:α→K} (hx:Function.Injective x)
   (lo hi:Pair S) (c:ℝ):
   labels (sectorMarket p) (.atom lo.site α) id+
     scope p (soften lo c) hi (0:α→K)≤
      mint (sectorMarket p) ((panel x lo c).row hi):=by
 rw [labels,post,scope,←mint_prod]
 refine via (le_deg _ _ (Equiv.prodAssoc ..).symm ?_ ?_
   (fun w=>(w.2.2:ℝ)-w.2.1) ?_ ?_ ?_ ?_)
 · exact fun s _ _ h=>⟨fun e=>Prod.ext (h.1 e) (h.2.1 e),h.2.2⟩
 · rintro ⟨i,n,k⟩;exact zero_add _
 · apply Layout.IsScore.sub
   · exact Layout.At.isScore (s:=hi.site) (fun _ _ h=>congrArg _ (h.2.2 rfl))
   · exact Layout.At.isScore (s:=lo.site) (fun _ _ h=>congrArg _ (h.2.1 rfl))
 · rintro ⟨i,n,k⟩ hk
   change _*(scopeDev _ _ _).val (n,k)=_
   rw [soft_val,ite_eq_right,mul_zero]
   rintro rfl;exact hk (sub_self _)
 · rintro ⟨i,n,k⟩ hk
   have h:k<n:=Nat.cast_lt.mp (sub_neg.mp hk)
   ext a
   change (code x i n).coeff k a=0
   rw [code_coeff hx _ _ _ h.le,ite_eq_right (fun e=>h.ne e.1)]
 · rintro ⟨i,n,k⟩ hk
   have h:k=n:=Nat.cast_inj.mp (sub_eq_zero.mp hk)
   subst k
   change _*(scopeDev _ _ _).val (n,n)=(code x i n).coeff n
   rw [soft_val,ite_eq_left rfl,mul_one]
   ext a
   change (if a=i then 1 else 0)=(code x i n).coeff n a
   rw [code_coeff hx _ _ _ le_rfl]
   simp
variable [Nonempty α]
lemma recovery {x:α→K} (hx:Function.Injective x) (hv: ∀i,v (x i)≤1)
  {lo hi:Pair S} (hl:lo.score≤0) {c:ℝ}
  (hc: ∀i,Real.log (v (delta x i))-Nat.card α*lo.score≤c)
  (hs:Low (soften lo c) hi):
  stamp (sectorMarket p) lo.site (@id α)+coin (pulse p (soften lo c) hi)≤
    scope p lo hi x+coin c:=by
 rw [stamp_eq,←scope_zero (A:=α→K) p hs]
 refine (decodes p hx lo hi c).trans (le_trans (via ((supply_panel p hv hl hc).row hi)) ?_)
 rw [same (row_bonus ..),mint_bonus]
 exact le_rfl
omit [Fintype α] [Nonempty α] in
lemma pre_scope {β:Type} (f:β→α) (lo hi:Pair S) (x:α→K):
  pre f (scope p lo hi x)= scope p lo hi (x∘f):=
 issue_scope ..
lemma recover {x:α→K} (hx:Function.Injective x) (hv: ∀i,v (x i)≤1)
  {lo hi:Pair S} (hl:lo.score≤0) {c:ℝ}
  (hc: ∀i,Real.log (v (delta x i))-Nat.card α*lo.score≤c)
  (hs:Low (soften lo c) hi)
  {β:Type} [Finite β] [Nonempty β] (f:β→α):
  stamp (sectorMarket p) lo.site f+coin (pulse p (soften lo c) hi)≤
    scope p lo hi (x∘f)+coin c:=by
 simpa [pre_scope] using pre_le_pre f (recovery p hx hv hl hc hs)
structure UnitCode (v:AbsoluteValue K ℝ) (x:α→K):Prop where
 small (a):v (x a)≤1
 unit {a b}:a≠b→v (x a-x b)=1
omit [Fintype α] [Nonempty α] in
lemma UnitCode.inj {x:α→K} (h:UnitCode v x):Function.Injective x:=by
 intro a b he
 by_contra ne
 simpa [he] using h.unit ne
omit [Nonempty α] in
lemma UnitCode.delta {x:α→K} (h:UnitCode v x) (a):v (delta x a)=1:=by
 rw [Aero.delta,map_inv₀,map_prod,Finset.prod_eq_one,inv_one]
 exact fun _ hm=>h.unit (Ne.symm (Finset.mem_erase.mp hm).1)
lemma stamp_decode {x:α→K} (h:UnitCode v x) (u:Pair S) (hu:u.score≤0):
  stamp (sectorMarket p) u.site (@id α)≤ port p u x+coin (-u.score*Nat.card α):=by
 let r:Pair S:=⟨u.site,1⟩
 have h0:u.score<r.score:=hu.trans_lt zero_lt_one
 have hc (a):Real.log (v (delta x a))-Nat.card α*u.score≤ -u.score*Nat.card α:=by
  rw [h.delta,Real.log_one]
  exact le_of_eq (by ring)
 have hn:=recovery p h.inj h.small hu hc (hi:=r) (Or.inl (by
  exact (neg_nonpos.mpr (mul_nonneg (neg_nonneg.mpr hu) (Nat.cast_nonneg _))).trans_lt zero_lt_one))
 have hg:=scope_pay p (Or.inl h0) x
 simpa [pulse,r,soften,hingeCost] using hn.trans (add_le_add_left hg _)
end Aero
end RankCircuits
end NumberTheory
end OAI
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Bose
open scoped Classical
open OAI.NumberTheory.ExtendedRiemannHypothesis Chip Filter Topology
variable {S K:Type} {W:Finset S→ℝ}
 [Field K] {v:AbsoluteValue K ℝ} (P:Price W v)
variable {E:Type}
def billPair (site:E→S) (t:ℝ) (p:Pair E):Pair S:=
 ⟨site p.site,p.score/t⟩
def thermal (site:E→S) (t:ℝ) (r:Pair E) (F:Finset (Pair E)):=
 (model P (billPair site t r) (F.image (billPair site t))).toReal
def Good (r:Pair E) (F:Finset (Pair E)):Prop:=
 ∀p∈ F,p.score<r.score∨p=r
lemma Good.image {r:Pair E} {F} (h:Good r F) (site:E→S) {t:ℝ} (ht:0< t):
  Good (billPair site t r) (F.image (billPair site t)):=by
 intro q hq
 obtain ⟨p,hp,rfl⟩:=Finset.mem_image.mp hq
 exact (h p hp).imp (fun hl=>div_lt_div_of_pos_right hl ht) (congrArg _)
lemma Good.subset {r:Pair E} {F G} (h:Good r F) (hg:G⊆ F):Good r G:=
 fun _ hp=>h _ (hg hp)
lemma Good.insert {r:Pair E} {F} (h:Good r F):Good r (insert r F):=
 fun _ hp=>(Finset.mem_insert.mp hp).elim Or.inr (h _)
lemma coe_thermal {r:Pair E} {F} (h:Good r F) (site:E→S) {t:ℝ} (ht:0< t):
  (thermal P site t r F:EReal)=
   model P (billPair site t r) (F.image (billPair site t)):=
 model_real _ _ _ (h.image _ ht)
variable {ι:Type*}
lemma hinge_tendsto {u:Ultrafilter ι} {x y:ι→ℝ} {d c:ℝ}
   (hx:Tendsto x u (𝓝 d)) (hy:Tendsto y u (𝓝 c))
   (hx0: ∀ᶠ i in u,0≤x i) (hc:0<c):
   Tendsto (fun i=>hingeCost (x i) (y i)) u (𝓝 (hingeCost d c)):=by
 have hd:0≤d:=ge_of_tendsto hx hx0
 rcases hd.eq_or_lt with rfl | hd
 · have hz:hingeCost 0 c=0:=by simp [hingeCost]
   rw [hz]
   rcases Ultrafilter.eventually_or.mp (hx0.mono (fun i hi=>hi.eq_or_lt)) with h | h
   · apply tendsto_const_nhds.congr'
     filter_upwards [h] with i hi
     simp [hingeCost,←hi]
   have ha:Tendsto (fun i=> -y i/x i) u atBot:=by
     refine tendsto_atBot.2 (fun b=> ?_)
     filter_upwards [h,hy.neg.eventually_lt (hx.const_mul b)
      (by simpa)] with i hi hb
     exact (div_lt_iff₀ hi).mpr hb |>.le
   have hlog:=((Real.tendsto_exp_atBot.comp ha).const_sub 1).log (by norm_num)
   simpa [Function.comp_def,hingeCost] using hx.mul hlog.neg
 exact hx.mul ((((hy.neg.div hx hd.ne').rexp.const_sub 1).log (sub_ne_zero.mpr
   (Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (neg_neg_of_pos hc) hd)).ne')).neg)
structure Air (ι:Type*) (E K S:Type) [PseudoMetricSpace E] [Field K] where
 u:Ultrafilter ι
 site:ι→E→S
 av:ι→AbsoluteValue K ℝ
 width:ι→Finset S→ℝ
 price: ∀i,Price (width i) (av i)
 metric (x y):Tendsto (fun i=>(price i).d (site i x) (site i y)) u (𝓝 (dist x y))
structure Heat (ι:Type*) (E K S:Type) [PseudoMetricSpace E] [Field K]
  extends Air ι E K S where
 t:ι→ℝ
 T:ℝ
 pos:0<T
 tendsto:Tendsto t u (𝓝 T)
namespace Heat
section Metric
variable [PseudoMetricSpace E] (L:Heat ι E K S)
lemma tpos: ∀ᶠ i in L.u,0<L.t i:=L.tendsto.eventually_const_lt L.pos
def pair (i:ι) (p:Pair E):=billPair (L.site i) (L.t i) p
lemma tendsto_score (p:Pair E):
  Tendsto (fun i=>(L.pair i p).score) L.u (𝓝 (p.score/L.T)):=
 tendsto_const_nhds.div L.tendsto L.pos.ne'
def U (r:Pair E) (F:Finset (Pair E)):=
 limUnder L.u fun i=>thermal (L.price i) (L.site i) (L.t i) r F
private def fee (r p:Pair E) (i:ι):=
 hingeCost ((L.price i).d (L.site i p.site) (L.site i r.site))
  ((L.pair i r).score-(L.pair i p).score)
private lemma tendsto_fee (r p:Pair E) (h:p.score<r.score∨p=r):
   Tendsto (L.fee r p) L.u
    (𝓝 (hingeCost (dist p.site r.site) ((r.score-p.score)/L.T))):=by
 rcases h with h|rfl
 · rw [sub_div]
   exact hinge_tendsto (L.metric ..) ((L.tendsto_score _).sub (L.tendsto_score _))
    (.of_forall fun i=>(L.price i).d_nonneg ..)
    (sub_pos.mpr (div_lt_div_of_pos_right h L.pos))
 · unfold fee
   simp [hingeCost]
lemma tendsto_thermal {r F} (h:Good r F):
   Tendsto (fun i=>thermal (L.price i) (L.site i) (L.t i) r F) L.u (𝓝 (L.U r F)):=by
 obtain ⟨b,hb⟩:=(tendsto_finsetSum F (fun p hp=>L.tendsto_fee _ _ (h p hp))).isBoundedUnder_le
 apply tendsto_nhds_limUnder
 refine (isCompact_Icc (a:=0) (b:=b) |>.ultrafilter_le_nhds
   (L.u.map _) (le_principal_iff.mpr ?_)).imp (fun x hx=>hx.2)
 change ∀ᶠ i in L.u,thermal (L.price i) (L.site i) (L.t i) r F∈ Set.Icc 0 b
 filter_upwards [L.tpos,show ∀ᶠ i in L.u, ∑p∈ F,L.fee r p i≤b from hb] with i hi hbi
 constructor
 · exact EReal.toReal_nonneg (model_nonneg ..)
 refine le_trans ?_ hbi
 rw [←EReal.coe_le_coe_iff,coe_thermal _ h _ hi,ereal_coe_sum]
 have hm:=model_attach_many (L.price i) (L.pair i r) ∅ F (L.pair i) (fun _=>L.pair i r)
   (by simp)
 rw [Finset.empty_union,model_empty,zero_add] at hm
 exact hm.trans (Finset.sum_le_sum fun p hp=>
   (model_wire _ (L.pair i r) (L.pair i p)
    ((h p hp).imp (fun hl=>div_lt_div_of_pos_right hl hi) (congrArg _))).le)
lemma U_empty (r:Pair E):L.U r ∅ =0:=
 tendsto_nhds_unique (L.tendsto_thermal (by simp [Good]))
  (by simp [thermal,model_empty])
lemma U_wire {r p:Pair E} (h:p.score<r.score∨p=r):
   L.U r {p}=hingeCost (dist p.site r.site) ((r.score-p.score)/L.T):=by
 refine tendsto_nhds_unique (L.tendsto_thermal (by simpa [Good])) ((L.tendsto_fee _ _ h).congr' ?_)
 filter_upwards [L.tpos] with i hi
 unfold thermal
 rw [Finset.image_singleton,model_wire]
 · rw [EReal.toReal_coe];rfl
 exact h.imp (fun hl=>div_lt_div_of_pos_right hl hi) (congrArg _)
lemma U_mono {F G:Finset (Pair E)} {r} (h:Good r G) (hs:F⊆ G):
  L.U r F≤L.U r G:=by
 refine le_of_tendsto_of_tendsto (L.tendsto_thermal (h.subset hs)) (L.tendsto_thermal h) ?_
 filter_upwards [L.tpos] with i hi
 rw [←EReal.coe_le_coe_iff,coe_thermal _ (h.subset hs) _ hi,coe_thermal _ h _ hi]
 exact model_mono _ _ (Finset.image_subset_image hs)
lemma U_insert (r:Pair E) (F:Finset (Pair E)):
  L.U r (insert r F)=L.U r F:=by
 simp [U,thermal,model_insert]
lemma U_increment (r q:Pair E) (F G H:Finset (Pair E))
  (h:insert q F⊆H)
  (hr:Good r (H∪G)) (hq:Good q (F∪G)):
  L.U r (H∪G)+L.U q F≤L.U r H+L.U q (F∪G):=by
 have hf:=hq.subset Finset.subset_union_left
 have hh:=hr.subset Finset.subset_union_left
 refine le_of_tendsto_of_tendsto ((L.tendsto_thermal hr).add (L.tendsto_thermal hf))
  ((L.tendsto_thermal hh).add (L.tendsto_thermal hq)) ?_
 filter_upwards [L.tpos] with i hi
 rw [←EReal.coe_le_coe_iff,EReal.coe_add,EReal.coe_add,coe_thermal _ hr _ hi,
  coe_thermal _ hf _ hi,coe_thermal _ hh _ hi,coe_thermal _ hq _ hi,
  Finset.image_union,Finset.image_union]
 have hm:=model_increment (L.price i) (L.pair i r) (L.pair i q)
  (F.image (L.pair i)) (G.image (L.pair i)) (H.image (L.pair i))
 rw [←Finset.image_insert,Finset.union_eq_left.mpr (Finset.image_subset_image h)] at hm
 exact hm
lemma U_attach {I:Type} (s:Finset I)
  (r:Pair E) (H:Finset (Pair E)) (p q:I→Pair E)
  (h:Good r (H∪s.image p)) (hq: ∀i∈ s,q i∈ insert r H)
  (hp: ∀i∈ s,(p i).score<(q i).score∨p i=q i):
  L.U r (H∪s.image p)≤L.U r H+
   ∑i∈ s,hingeCost (dist (p i).site (q i).site) (((q i).score-(p i).score)/L.T):=by
 have hh:=h.subset Finset.subset_union_left
 refine le_of_tendsto_of_tendsto (L.tendsto_thermal h)
  ((L.tendsto_thermal hh).add (tendsto_finsetSum s fun i hi=>L.tendsto_fee _ _ (hp i hi))) ?_
 filter_upwards [L.tpos] with i hi
 rw [←EReal.coe_le_coe_iff,EReal.coe_add,coe_thermal _ h _ hi,
  coe_thermal _ hh _ hi,ereal_coe_sum,Finset.image_union,Finset.image_image]
 have hv: ∀j∈ s,L.pair i (q j)∈ insert (L.pair i r) (H.image (L.pair i)):=by
  rw [←Finset.image_insert]
  exact fun j hj=>Finset.mem_image_of_mem _ (hq j hj)
 refine (model_attach_many _ _ _ _ _ _ hv).trans (add_le_add le_rfl ?_)
 exact Finset.sum_le_sum fun j hj=>
  (model_wire _ (L.pair i (q j)) (L.pair i (p j))
   ((hp j hj).imp (fun hl=>div_lt_div_of_pos_right hl hi) (congrArg _))).le
end Metric
end Heat
end Bose
end RankCircuits
end NumberTheory
end OAI
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Por
open Growth NSA St MeasureTheory Velo
lemma straight {ε:(fixed Real)} (p:0< ε) (f: ∀{x},Size x ε→ℝ)
  (nn: ∀{x} (X:Size x ε),0≤ f X)
  (add: ∀{x y} (X:Size x ε) (Y:Size y ε),
    span ε (x+y)*f (X.plus Y)= span ε x*f X+span ε y*f Y)
  {x y} (X:Size x ε) (Y:Size y ε):f X= f Y:=by
 let s:Slope ε:=⟨p,f,nn,fun X Y=>(add X Y).ge⟩
 exact (s.const (fun X=>add X X) X).trans (s.const (fun X=>add X X) Y).symm
lemma span_mul {x y ε} (X:Size x ε) {t:ℝ} (z:HasSt y t):
  span ε (x*y)= span ε x*t:=by
 have k:=X.span.mul z
 rw [div_mul_eq_mul_div] at k
 exact k.sts_eq
open Square ScaleSeq Igneous Freeze HX HX.Obj Assembly
open Pas (Deck Across)
variable [PlaceAPI]
 {z:Archive} {F:Cab z} {ξ ε:(fixed Real)} {r:Grove}
namespace Stage
variable (S:Stage F ξ ε r)
 {a b:Slot} {i j:ℤ} {w h:(fixed Real)}
set_option synthInstance.maxSize 2048 in
def Concert:= ∀{w h} (W:Size w ε) (H:Size h ε),(S.rect W H).Ready
include S in
set_option synthInstance.maxSize 2048 in
lemma radius:Size ε ε:=⟨S.e.1,Grow.rfl,Grow.rfl⟩
set_option synthInstance.maxSize 2048 in
def hall:=S.rect S.radius S.radius
namespace Concert
variable {S} (q:S.Concert)
include q
set_option synthInstance.maxSize 2048 in
lemma hall:S.hall.Ready:=q _ _
set_option synthInstance.maxSize 2048 in
lemma bar (ha:r.Tag ε i a) (H:Size h ε):(S.bar ha H).Ready:=by
 obtain ⟨_,g⟩:=S.over_bar ((S.width ha).plus (sizeMul96 H (sizeSlot96 (S.sector ha).1))) H ha le_rfl
 exact g.ready (q _ _)
set_option synthInstance.maxSize 2048 in
lemma lens (ha:r.Tag ε i a) (hb:r.Tag ε j b) (ij:i<j):(S.lens ha hb ij).Ready:=
 let ⟨_,g⟩:=S.fed ha hb ij
 g.ready (q.bar ha _)
set_option synthInstance.maxSize 2048 in
lemma vertical_law {u} (W:Size w ε) (U:Size u ε) (H:Size h ε):
  (S.rect W H).law=(S.rect U H).law:=by
 refine Body.same_law _ _ (q _ _) (q _ _) (fun f p n=> ?_)
 refine le_of_eq (straight S.e.1 (fun X=>(S.rect X H).mean f)
  (fun X=>Body.mean_nn _ n) ?_ W U)
 intro x y X Y
 have e:=(S.vertical (X.plus Y) H X Y rfl).price (q _ _) p
 simp only [Body.price,S.rect_mass] at e
 apply mul_left_cancel₀ (H.span_pos S.e.1).ne'
 linarith
set_option synthInstance.maxSize 2048 in
lemma horizontal_law {d} (W:Size w ε) (H:Size h ε) (D:Size d ε):
  (S.rect W H).law=(S.rect W D).law:=by
 refine Body.same_law _ _ (q _ _) (q _ _) (fun f p n=> ?_)
 refine le_of_eq (straight S.e.1 (fun X=>(S.rect W X).mean f)
  (fun X=>Body.mean_nn _ n) ?_ H D)
 intro x y X Y
 have e:=(S.horizontal W (X.plus Y) X Y rfl).price (q _ _) p
 simp only [Body.price,S.rect_mass] at e
 apply mul_left_cancel₀ (W.span_pos S.e.1).ne'
 linarith
set_option synthInstance.maxSize 2048 in
lemma rect_law (W:Size w ε) (H:Size h ε):(S.rect W H).law= S.hall.law:=
 (q.vertical_law W S.radius H).trans (q.horizontal_law _ H S.radius)
variable (ha:r.Tag ε i a)
set_option synthInstance.maxSize 2048 in
lemma bar_const {d} (H:Size h ε) (D:Size d ε) {f} (p:PL f) (n:0≤ f):
  (S.bar ha H).mean f=(S.bar ha D).mean f:=by
 refine straight S.e.1 (fun X=>(S.bar ha X).mean f) (fun _=>Body.mean_nn _ n) ?_ H D
 intro x y X Y
 have k:z.main.G.res x≤z.main.G.res (x+y):=by
  rw [Scale.res_add (S.mod_size X) (S.mod_size Y)];linarith [S.pos Y]
 have e:=(S.bar_split ha (X.plus Y) X Y k rfl).price (q.bar ha _) p
 simp only [Body.price,S.bar_mass] at e
 apply mul_left_cancel₀ ((S.width ha).span_pos S.e.1).ne'
 linarith
open Filter
open scoped Topology
set_option synthInstance.maxSize 2048 in
lemma bar_law (H:Size h ε):(S.bar ha H).law= S.hall.law:=by
 refine Body.same_law _ _ (q.bar ha H) q.hall (fun f p n=> ?_)
 let w:=a.t*r.p.log
 have W:Size w ε:=S.width ha
 have U:Size (ε*a.b) ε:=sizeMul96 S.radius (sizeSlot96 (S.sector ha).1)
 have k:Continuous (fun y=>(span ε w+span ε (ε*a.b)*y)*S.hall.mean f):=by fun_prop
 apply le_of_mul_le_mul_left _ (W.span_pos S.e.1)
 rw [show span ε w*S.hall.mean f=
   (span ε w+span ε (ε*a.b)*0)*S.hall.mean f by ring]
 apply ge_of_tendsto (k.continuousWithinAt (s:=Set.Ioi 0))
 filter_upwards [self_mem_nhdsWithin] with y (hy:0<y)
 have hy' :0< std y:=std_lt.mpr hy
 have V:Size (ε*a.b*std y) ε:=sizeMul96 U (sizeStd96 hy)
 have D:Size (ε*std y) ε:=sizeMul96 S.radius (sizeStd96 hy)
 have wide:w+ ε*std y*a.b≤w+ ε*a.b*std y:=by apply le_of_eq;ring
 obtain ⟨_,u⟩:=S.over_bar (W.plus V) D ha wide
 have g:=u.price_le (q _ _) p n
 rw [Body.price,S.bar_mass,Body.price,S.rect_mass,W.span_add V,
  span_mul U (show HasSt (std y) y by exact HasSt.of_std _)] at g
 have m:(S.rect (W.plus V) D).mean f= S.hall.mean f:=by
  rw [Body.mean,q.rect_law];rfl
 rw [m] at g
 rw [q.bar_const ha H D p n]
 apply le_of_mul_le_mul_left _ (D.span_pos S.e.1)
 rw [←mul_assoc,mul_comm _ (span ε w),←mul_assoc,
   mul_comm _ (span ε w+_)]
 exact g
end Concert
end Stage
end OAI.NumberTheory.RankCircuits.Por
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Por
open Growth NSA St MeasureTheory Velo
open Square Filter
open scoped Topology
namespace Grove
variable (r:Grove) {x ε:(fixed Real)}
def ratio (j:ℤ):ℝ:=(r.prime.val:ℝ)^(-j)
def zoom (j:ℤ) (x:(fixed Real)):=x*r.p.num^(-j)
lemma size (X:Size x ε) (j:ℤ):Size (r.zoom j x) ε:=by
 exact sizeMul96 X (r.power (-j))
lemma distill (X:Size x ε) (j:ℤ):span ε (r.zoom j x)= span ε x*r.ratio j:=by
 apply (r.size X j).span.unique
 unfold zoom
 rw [mul_div_right_comm,r.num_eq]
 apply X.span.mul
 unfold ratio
 rw [←std_zpow]
 exact HasSt.of_std _
lemma real:1<(r.prime.val:ℝ):=by exact_mod_cast r.prime.property.one_lt
lemma ratio_pos (j:ℤ):0<r.ratio j:=zpow_pos (zero_lt_one.trans r.real) _
lemma ratio_lim:Tendsto r.ratio atTop (𝓝 0):=by
 have c:Tendsto Int.toNat atTop atTop:=
  tendsto_atTop.mpr (fun n=>(eventually_ge_atTop (n:ℤ)).mono fun i hi=>by omega)
 apply (tendsto_inv_atTop_zero.comp ((tendsto_pow_atTop_atTop_of_one_lt r.real).comp c)).congr'
 filter_upwards [eventually_ge_atTop (0:ℤ)] with j hj
 simp only [Function.comp_apply,ratio,zpow_neg,←zpow_natCast,Int.toNat_of_nonneg hj]
lemma zoom_lim (X:Size x ε):Tendsto (fun j=>span ε (r.zoom j x)) atTop (𝓝 0):=by
 simp only [r.distill X]
 simpa only [mul_zero] using r.ratio_lim.const_mul (span ε x)
end Grove
def AtMost {ι:Type*} (m:Filter ι) (f:ι→ℝ) (b:ℝ):=
 ∃g,(∀j,f j≤ g j)∧Tendsto g m (𝓝 b)
lemma atMost {ι:Type*} {m:Filter ι} {f g:ι→ℝ} {b}
 (l:Tendsto g m (𝓝 b)) (h: ∀j,f j≤ g j):AtMost m f b:=⟨_,h,l⟩
end OAI.NumberTheory.RankCircuits.Por
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Por
open Growth NSA St MeasureTheory Velo
open Square ScaleSeq Igneous Freeze HX HX.Obj Assembly
open Pas (Deck Across)
variable [PlaceAPI]
 {z:Archive} {F:Cab z} {ξ ε:(fixed Real)} {r:Grove}
omit [PlaceAPI] in
set_option synthInstance.maxSize 2048 in
lemma Body.Finite.st_nd {G:Scale} {κC:HX.Sig G} {C:HX G κC} {X:C.Obj} {P:Board G}
  {b:Body P X} {k:P.K} (h:b.Finite k):
  HasSt ((b.run k).nd b.base) (Real.sqrt (b.pace k)):=by
 let d:=(b.run k).nd b.base
 have s:HasSt (d^2) _:=h.st
 have l:=has_sts (rootBound96 s.bdd)
 have nd:0≤ sts d:=(HasSt.zero.le l).mpr (AlmostLE.of_le ((b.run k).nd_nonneg _))
 rwa [←(l.pow 2).unique s,Real.sqrt_sq nd]
open Filter
open scoped Topology
namespace Stage.Cruise
variable {S:Stage F ξ ε r} {C:ℝ} (q:S.Cruise C)
 {x:(fixed Real)} (l:OAI.NumberTheory.RankCircuits.Growth.Grow (2) (x) (1)) (i:ℤ) {h w:(fixed Real)}
include q
set_option synthInstance.maxSize 2048 in
lemma wobble (W:Size w ε) (H:Size h ε) (j:ℤ):
  dist (Real.sqrt ((S.rect W H).pace (Token.tap j x l)))
    (Real.sqrt ((S.rect W H).pace (Token.tap i x l)))≤
   Pas.Roll.wobble (r.θ z) (4*C) (sts x) (-i) (-j):=by
 let b:=S.rect W H
 let v:=Pas.Roll.wobble (r.θ z) (4*C) (sts x) (-i) (-j)
 have m:OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE (2) ((b.run (Token.tap j x l)).nd (b.run (Token.tap i x l))) (
     z.main.G.ofReal v):=
  (q.beats W H).wobble j i (i:=2) (j:=2) (by decide) (by decide) (has_sts l) (has_sts l)
 rw [Real.dist_eq]
 apply ((((q.rect_fin l j W H).st_nd.sub (q.rect_fin l i W H).st_nd).abs).le
  (show HasSt (z.main.G.ofReal v) v by exact HasSt.ofReal _ _)).mpr
 exact (AlmostLE.of_le (Arena.Pt.abs_d_sub ..)).trans m
set_option synthInstance.maxSize 2048 in
lemma wobble_limit (H:Size h ε) {w:ℤ→(fixed Real)} (W: ∀j,Size (w j) ε)
  (lim:Tendsto (fun j=>span ε (w j)) (Pas.Roll.returns (r.θ z) (-i)) (𝓝 0)):
  Tendsto (fun j=>(S.rect (W j) H).pace (Token.tap (-j) x l))
   (Pas.Roll.returns (r.θ z) (-i)) (𝓝 (q.width l i H).floor):=by
 let P:=q.width l i H
 have a:=P.limit_small W lim
 have nn:=ge_of_tendsto a (.of_forall fun j=>P.nn (W j))
 have b:Tendsto (fun j=>Real.sqrt ((S.rect (W j) H).pace (Token.tap (-j) x l)))
   (Pas.Roll.returns (r.θ z) (-i)) (𝓝 (Real.sqrt P.floor)):=by
  apply a.sqrt.congr_dist
  refine squeeze_zero (fun _=>dist_nonneg) ?_ (Pas.Roll.tendsto_wobble _ (4*C) (sts x) _)
  intro j
  rw [dist_comm]
  simpa only [neg_neg] using! q.wobble l i (W j) H (-j)
 have c:=b.pow 2
 rw [Real.sq_sqrt nn] at c
 exact c.congr (fun j=>Real.sq_sqrt (q.rect_fin l (-j) (W j) H).nn)
end Stage.Cruise
end OAI.NumberTheory.RankCircuits.Por
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Aero
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis ScoreSector Bose Device
open scoped Classical
variable {S K A α:Type} [Field K] {v:AbsoluteValue K ℝ} {W:Finset S→ℝ}
 (p:Price W v)
open Polynomial
variable [IsAlgClosed K]
private lemma freshUnit (hv:IsNonarchimedean v) (s:Finset α)
   (x:α→K) (hx: ∀i∈ s,v (x i)≤1):
   ∃y,v y≤1∧ ∀i∈ s,v (y-x i)=1:=by
 rcases s.eq_empty_or_nonempty with rfl|hs
 · exact ⟨0,by simp,by simp⟩
 have hd:0<((∏i∈ s,(Polynomial.X-C (x i)))-C 1).natDegree:=by
   rw [natDegree_sub_C,natDegree_prod_of_monic _ _ (fun _ _=>monic_X_sub_C _)]
   simpa [natDegree_X_sub_C] using hs.card_pos
 obtain ⟨y,h⟩:=IsAlgClosed.exists_root _ (natDegree_pos_iff_degree_pos.mp hd).ne'
 simp only [IsRoot.def,eval_sub,eval_prod,eval_X,eval_C,sub_eq_zero] at h
 have h1: ∏i∈ s,v (y-x i)=1:=by rw [←map_prod,h,map_one]
 have hy:v y≤1:=by
   by_contra! hy
   have e (i) (hi:i∈ s):v (y-x i)=v y:=by
    have lt:v (-x i)<v y:=by simpa using (hx i hi).trans_lt hy
    rw [sub_eq_add_neg,hv.add_eq_max_of_ne v.map_neg lt.ne',max_eq_left lt.le]
   rw [Finset.prod_congr rfl e,Finset.prod_const] at h1
   exact (one_lt_pow₀ hy hs.card_pos.ne').ne' h1
 have hu (i) (hi:i∈ s):v (y-x i)≤1:=by
   rw [sub_eq_add_neg]
   exact (hv ..).trans (max_le hy (by simpa using hx i hi))
 refine ⟨y,hy,fun i hi=>le_antisymm (hu i hi) ?_⟩
 rw [←h1, ←Finset.mul_prod_erase _ _ hi]
 exact mul_le_of_le_one_right (v.nonneg _) (Finset.prod_le_one₀ (fun _ _=>v.nonneg _)
   (fun _ hj=>hu _ (Finset.mem_of_mem_erase hj)))
lemma UnitCode.exists_code (hv:IsNonarchimedean v) (α:Type) [Finite α]:
  ∃x:α→K,UnitCode v x:=by
 let:=Fintype.ofFinite α
 have go (s:Finset α): ∃x:α→K,(∀i∈ s,v (x i)≤1)∧
   ∀i∈ s, ∀j∈ s,i≠j→v (x i-x j)=1:=by
  induction s using Finset.induction_on with
  | empty=>exact ⟨0,by simp,by simp⟩
  | insert i s hi ih=>
   obtain ⟨x,h,g⟩:=ih
   obtain ⟨y,hy,u⟩:=freshUnit hv s x h
   have ne {j} (hj:j∈ s):j≠i:=by rintro rfl;exact hi hj
   refine ⟨Function.update x i y, ?_⟩
   simp only [Finset.forall_mem_insert,Function.update_self]
   refine ⟨⟨hy,fun _ hj=>by simpa [ne hj] using h _ hj⟩,
    ⟨by simp,fun _ hj _=>by simpa [ne hj] using u _ hj⟩,
    fun j hj=> ?_⟩
   rw [Function.update_of_ne (ne hj)]
   refine ⟨fun _=> ?_,fun k hk=>by simpa [ne hk] using g j hj k hk⟩
   rw [←v.map_neg,neg_sub]
   exact u _ hj
 obtain ⟨x,h,g⟩:=go Finset.univ
 exact ⟨x,fun _=>h _ (Finset.mem_univ _),fun {_ _}=>g _ (Finset.mem_univ _) _ (Finset.mem_univ _)⟩
end Aero
end RankCircuits
end NumberTheory
end OAI
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Aero
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis ScoreSector Bose Device
open scoped Classical
open Filter Topology Config NumberField
variable {S:Scene} {K L α β:Type} [Field K] [Field L]
def front (S:Scene) (t:ℝ) (z:Sensor K α):Chip.Pair S.Site:=
 ⟨S.core z.plus, -(z.size*z.band.a/t)⟩
def rear (S:Scene) (t:ℝ) (z:Sensor K α):Chip.Pair S.Site:=
 ⟨S.core z.minus,z.size*z.band.b/t⟩
namespace Inner
variable (d:Inner K L) (i:d.State S)
def signal (z:Sensor K α):α→L:=fun a=>d.σ (z.read a)
def openSensor (z:Sensor K α):=
 scope (d.price i) (front S i.t z) (rear S i.t z) (d.signal z)
def trim (z:Sensor K α):=pulse (d.price i) (front S i.t z) (rear S i.t z)
def lens (z:Sensor K α):Ledger (d.market i) α:=
 d.openSensor i z+coin (-d.trim i z)
def raw:Config S K α →+Ledger (d.market i) α where
 toFun x:=notes _ x+(x.sensors.map (d.lens i)).sum
 map_zero' :=by simp
 map_add' :=by intros;simp;abel
lemma tpos:(0:ℝ)< i.t:=by exact_mod_cast i.pos
@[simp] lemma raw_sensor (z:Sensor K α):
 d.raw i (sensor z)=d.lens i z:=by simp [raw]
variable {z:Sensor K α}
lemma low (hz:0≤z.size):Low (front S i.t z) (rear S i.t z):=by
 rcases hz.eq_or_lt with e|e
 · right;simp [front,rear,Sensor.plus,Sensor.minus,←e]
 exact .inl (lt_trans
   (neg_neg_of_pos (div_pos (mul_pos e z.band.pos) (d.tpos i)))
   (div_pos (mul_pos e z.band.pos') (d.tpos i)))
lemma low_front (hz:0≤z.size):(front S i.t z).score≤0:=
 neg_nonpos.mpr (div_nonneg (mul_nonneg hz z.band.pos.le) (d.tpos i).le)
lemma lens_nn (hz:0≤z.size):0≤d.lens i z:=by
 rw [lens,←coin_move,zero_add]
 exact pulse_le_scope _ (d.low i hz) _
variable [Finite α] [Nonempty α] {x:Config S K α}
lemma lens_le (hz:0≤z.size):
  d.lens i z≤ stamp (d.market i) (S.core z.plus) z.read:=by
 rw [lens,coin_move,neg_neg]
 exact (scope_via_stamp (z:=d.signal z) (d.price i) (d.low i hz) (d.low_front i hz)
  (fun _=>d.integral i _)).trans
  (add_le_add (stamp_mono _ (fun _ _ h=>by simp [signal,h])) le_rfl)
@[simp] lemma raw_record {B:Type} (p:S.Site) (f:α→B):
 d.raw i (record p f)= stamp (d.market i) p f:=by simp [raw]
@[simp] lemma raw_pull [Finite β] [Nonempty β] (g:β→α) (x:Config S K α):
  d.raw i (pull g x)= pre g (d.raw i x):=by
 induction x using Config.induction_on
 case mask=>
  rw [pull_mask,raw_sensor,raw_sensor,lens,lens,map_add,pre_coin]
  rw [openSensor,openSensor,pre_scope]
  rfl
 all_goals simp [*]
lemma notes_le (hx:x.Good):notes (d.market i) x≤d.raw i x:=by
 induction x using Config.induction_on with
 | mask=>rw [notes_sensor,raw_sensor];exact d.lens_nn i (good_mask.mp hx)
 | add x y a b=>
  rw [map_add,map_add]
  exact add_le_add (a (good_add.mp hx).1) (b (good_add.mp hx).2)
 | _=>simp
lemma raw_nn (hx:x.Good):0≤d.raw i x:=
 (stock_notes _).pos.trans (d.notes_le i hx)
lemma raw_cost_nn (hx:x.Valid):0≤cost (d.raw i x):=
 (cost_notes hx.sep).trans (cost_mono (d.notes_le i hx.good))
lemma raw_hand {p:S.Site} {B:Type} {f:α→B} (h:x.Holds p f):
  Hand (d.raw i x) (stamp (d.market i) p f):=
 (stock_notes x).hand.more.free (stock_stamp ..).pos (held h)
lemma raw_held (hz:0≤z.size) (h:x.Holds (S.core z.plus) z.read):
  Hand (d.raw i x) (d.lens i z):=
 (d.raw_hand i h).free (d.lens_nn i hz) (d.lens_le i hz)
end Inner
end Aero
end RankCircuits
end NumberTheory
end OAI
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Aero
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis ScoreSector Bose Device
open scoped Classical
variable {S T K:Type} [Field K] {v:AbsoluteValue K ℝ} {W:Finset S→ℝ}
 {p:Price W v} {t:ℝ} {w:Window p t T}
 {A:Type} [CommRing A] [Algebra K A]
open Chip
private abbrev pairLayout (a b:S):=
 (Layout.atom a ℕ).prod (Layout.atom b ℕ)
private lemma few (a b:S):(pairLayout a b).supp.Finite:=
 (((Set.finite_singleton _).subset (Layout.supp_atom ..)).union
  ((Set.finite_singleton _).subset (Layout.supp_atom ..))).subset (Layout.supp_prod ..)
lemma convoy_scope {l l' r r' m m' :Pair S}
   (h:w.Paths l.site r.site m.site) (h' :w.Paths l'.site r'.site m'.site)
   (hs:m.score=(1-t)*l.score+t*r.score)
   (hs' :m'.score=(1-t)*l'.score+t*r'.score)
   (z:A):
   Convoy w (scope p l l' z) (scope p r r' z) (scope p m m' z) 0:=by
 let s:Lane w:=⟨_,_,_,h⟩
 let s' :Lane w:=⟨_,_,_,h'⟩
 let d (a b:Pair S):=scopeDev ⟨s,a.score⟩ ⟨s',b.score⟩ z
 have bd (j k:ℕ):
     (d m m').w (j,k)≤(1-t)*(d l l').w (j,k)+t*(d r r').w (j,k):=by
   simp [d,hs,hs'];exact le_of_eq (by ring)
 let g:Truck w A:=
   ⟨_,_,few s s',(d l l').val,_,_,_,(d l l').isScore,(d r r').isScore,(d m m').isScore,fun _=>bd ..⟩
 refine ⟨g,scopeDev m m' z,few ..,?_,?_,rfl,?_⟩
 · exact congrArg (mint _) (dev_congr (by rw [Layout.map_prod,Layout.map_atom,Layout.map_atom]))
 · exact congrArg (mint _) (dev_congr (by rw [Layout.map_prod,Layout.map_atom,Layout.map_atom]))
 · rw [map_zero,add_zero]
   exact le_of_eq (congrArg (mint _) (dev_congr (by
     rw [Layout.map_prod,Layout.map_atom,Layout.map_atom,
      Layout.map_prod,Layout.map_atom,Layout.map_atom])))
lemma convoy_scope_refl (l r:Pair S) (z:A):
  Convoy w (scope p l r z) (scope p l r z) (scope p l r z) 0:=
 convoy_scope (w.paths_refl _) (w.paths_refl _) (by ring) (by ring) z
lemma convoy_stamp_refl {α B:Type} [Finite α] [Nonempty α] (l:S) (f:α→B):
  Convoy w (stamp _ l f) (stamp _ l f) (stamp _ l f) 0:=by
 simpa using convoy_stamp (w:=w) ⟨_,_,_,w.paths_refl l⟩ f l
end Aero
end RankCircuits
end NumberTheory
end OAI
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Bose
open Chip OAI.NumberTheory.ExtendedRiemannHypothesis
def Doubles (f:ℝ→ℝ) (w c:ℝ):Prop:=
 ∀t:ℝ,0< t→ |f (2*t)-f t-w*Real.log 2| ≤c/t
variable {f g:ℝ→ℝ} {w v c d:ℝ}
lemma Doubles.sub (hf:Doubles f w c) (hg:Doubles g v d):
  Doubles (f-g) (w-v) (c+d):=by
 intro t ht
 dsimp
 rw [add_div]
 convert! (abs_sub _ _).trans (add_le_add (hf t ht) (hg t ht)) using 2
 ring
lemma Doubles.nonneg (hf:Doubles f w c):0≤c:=by
 simpa only [div_one] using (abs_nonneg _).trans (hf 1 zero_lt_one)
lemma Doubles.iter (hf:Doubles f w c) (n:ℕ) (t:ℝ) (ht:0< t):
  |f (2^n*t)-f t-w*(n*Real.log 2)| ≤2*c/t:=by
 induction n generalizing t with
 | zero=>simpa using div_nonneg (mul_nonneg zero_le_two hf.nonneg) ht.le
 | succ n ih=>
  rw [pow_succ,mul_assoc,Nat.cast_succ]
  convert! (abs_add_le _ _).trans (add_le_add (ih (2*t) (by positivity)) (hf t ht)) using 1
  · congr 1;ring
  · field_simp;ring
open scoped Classical
def sites {X:Type} (r:Pair X) (F:Finset (Pair X)):=
 (insert r F).image Pair.site
def Doubling (S K:Type) [Field K]:Prop:=
 ∀{X:Type} (r:Pair X) (F:Finset (Pair X)),Good r F→
  ∃c, ∀{W:Finset S→ℝ} {v:AbsoluteValue K ℝ} (p:Price W v) (σ:X→S),
   Doubles (fun t=>thermal p σ t r F) (W ((sites r F).image σ)) c
end Bose
end RankCircuits
end NumberTheory
end OAI
end
end
section
noncomputable section
open scoped Classical
open OAI.NumberTheory.ExtendedRiemannHypothesis Filter Topology
namespace OAI.NumberTheory.RankCircuits.Bose
open Chip
variable {ι:Type*} {E S K:Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Field K]
namespace Heat
variable (L:Heat ι E K S) [Price.Geometry]
omit [Price.Geometry] in
private lemma err_tendsto {t:ℝ} (ht:t∈ Set.Icc 0 1)
  (x y z:E) (h:z=(1-t)•x+t•y):
  Tendsto (fun i=>
   (1-t)*(L.price i).d (L.site i x) (L.site i z)^2+
   t*(L.price i).d (L.site i y) (L.site i z)^2-
   t*(1-t)*(L.price i).d (L.site i x) (L.site i y)^2) L.u (𝓝 0):=by
 convert (((L.metric x z).pow 2).const_mul (1-t)).add
   (((L.metric y z).pow 2).const_mul t)
  |>.sub (((L.metric x y).pow 2).const_mul (t*(1-t))) using 2
 rw [dist_eq_norm,dist_eq_norm y,dist_eq_norm x y]
 rw [show x-z= t•(x-y) by rw [h];module,
  show y-z= -((1-t)•(x-y)) by rw [h];module,
  norm_smul,norm_neg,norm_smul,Real.norm_of_nonneg ht.1,
  Real.norm_of_nonneg (sub_nonneg.mpr ht.2)]
 ring
variable {I:Type} [Fintype I]
private lemma mix_strict {r:Pair E} (p q m:I→Pair E)
  (hp:Good r (Finset.univ.image p))
  (hq:Good r (Finset.univ.image q))
  (hm:Good r (Finset.univ.image m))
  {t:ℝ} (ht:t∈ Set.Icc 0 1)
  (hmv: ∀j,(m j).site=(1-t)•(p j).site+t•(q j).site)
  (he: ∀j,(m j).score<(1-t)*(p j).score+t*(q j).score):
  L.U r (Finset.univ.image m)≤
    (1-t)*L.U r (Finset.univ.image p)+t*L.U r (Finset.univ.image q):=by
 choose! d hd hi using fun i (h:0<L.t i)=>
  model_approx (L.price i) (L.pair i r) (L.pair i∘p) (L.pair i∘q)
    (L.pair i∘m) ht (fun j=>by
     simp only [pair,billPair,Function.comp_apply,←mul_div_assoc,←add_div]
     exact div_lt_div_of_pos_right (he j) h)
 have hd0 (j):Tendsto (fun i=>d i j) L.u (𝓝 0):=by
  have h:=L.err_tendsto ht _ _ _ (hmv j)
  have h' :=h.sqrt
  rw [Real.sqrt_zero] at h'
  refine squeeze_zero' (L.tpos.mono fun i hi=>(hd i hi j).1) ?_ h'
  exact L.tpos.mono fun i hi=>Real.le_sqrt_of_sq_le (hd i hi j).2
 have hh (j):Tendsto (fun i=>hingeCost (d i j) ((1-t)*(L.pair i (p j)).score+
    t*(L.pair i (q j)).score-(L.pair i (m j)).score)) L.u (𝓝 0):=by
  convert hinge_tendsto (hd0 j)
    ((((L.tendsto_score (p j)).const_mul (1-t)).add
     ((L.tendsto_score (q j)).const_mul t)).sub (L.tendsto_score (m j)))
    (L.tpos.mono fun i hi=>(hd i hi j).1) ?_ using 2
  · simp [hingeCost]
  · rw [←mul_div_assoc, ←mul_div_assoc,←add_div,←sub_div]
    exact div_pos (sub_pos.mpr (he j)) L.pos
 have htend:=tendsto_finsetSum Finset.univ fun j _=>hh j
 rw [Finset.sum_const_zero] at htend
 conv_rhs=>rw [←add_zero ((1-t)*_+t*_)]
 refine le_of_tendsto_of_tendsto (L.tendsto_thermal hm)
  ((((L.tendsto_thermal hp).const_mul _).add
    ((L.tendsto_thermal hq).const_mul _)).add htend) ?_
 filter_upwards [L.tpos] with i h
 rw [←EReal.coe_le_coe_iff,EReal.coe_add,EReal.coe_add,EReal.coe_mul,EReal.coe_mul,
  coe_thermal _ hp _ h,coe_thermal _ hq _ h,coe_thermal _ hm _ h,
  Finset.image_image,Finset.image_image,Finset.image_image]
 exact hi i h
private lemma mix_eq {r:Pair E} (p q m:I→Pair E)
   (hp:Good r (Finset.univ.image p))
   (hq:Good r (Finset.univ.image q))
   (hm: ∀j,(m j).score<r.score)
   {t:ℝ} (ht:t∈ Set.Icc 0 1)
   (hmv: ∀j,(m j).site=(1-t)•(p j).site+t•(q j).site)
   (he: ∀j,(m j).score≤(1-t)*(p j).score+t*(q j).score):
   L.U r (Finset.univ.image m)≤
     (1-t)*L.U r (Finset.univ.image p)+t*L.U r (Finset.univ.image q):=by
 let gap (j):=(r.score-(m j).score)/2
 have hgap (j):0< gap j:=by unfold gap;linarith [hm j]
 let u (e:ℝ) (j):=adjust (e*gap j) (m j)
 have hu (e) (h:e≤1):Good r (Finset.univ.image (u e)):=by
   rintro x hx
   obtain ⟨j,-,rfl⟩:=Finset.mem_image.mp hx
   left
   change (m j).score+e*gap j<_
   have:=mul_le_mul_of_nonneg_right h (hgap j).le
   unfold gap at*
   linarith [hm j]
 let target:=(1-t)*L.U r (Finset.univ.image p)+t*L.U r (Finset.univ.image q)
 have htend:Tendsto (fun e:ℝ=>(1-e)*target+e*L.U r (Finset.univ.image (u 1)))
     (𝓝[>] 0) (𝓝 target):=by
   have he:Tendsto (fun e:ℝ=>e) (𝓝[>] 0) (𝓝 0):=tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
   simpa using ((he.const_sub 1).mul_const target).add
     (he.mul_const (L.U r (Finset.univ.image (u 1))))
 refine ge_of_tendsto htend ?_
 filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one)]
   with e (he0:0<e) (he1:e<1)
 have hlow:L.U r (Finset.univ.image (u (-e)))≤ target:=
   L.mix_strict p q _ hp hq (hu _ (by linarith)) ht hmv
     (fun j=>lt_of_lt_of_le
      (add_lt_of_neg_right _ (mul_neg_of_neg_of_pos (neg_neg_of_pos he0) (hgap j))) (he j))
 refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_left hlow (by linarith)) le_rfl)
 refine L.mix_strict _ _ _ (hu _ (by linarith)) (hu 1 le_rfl) ?_
   ⟨he0.le,he1.le⟩ ?_ ?_
 · rintro x hx
   obtain ⟨j,-,rfl⟩:=Finset.mem_image.mp hx
   exact .inl (hm j)
 · simp [u,adjust,←add_smul]
 · intro j
   simp only [u,adjust]
   linarith [mul_pos (mul_pos he0 he0) (hgap j)]
lemma U_mix {r:Pair E} (F G H:Finset (Pair E))
  (hf:Good r F) (hg:Good r G) (hh:Good r H)
  {t:ℝ} (ht:t∈ Set.Icc 0 1)
  (hm: ∀m∈H, ∃p∈ insert r F, ∃q∈ insert r G,
    m.site=(1-t)•p.site+t•q.site∧m.score≤(1-t)*p.score+t*q.score):
  L.U r H≤(1-t)*L.U r F+t*L.U r G:=by
 let m:=fun i: ↥(H.erase r)=>i.val
 have hmem (i):m i∈H:=Finset.mem_of_mem_erase i.property
 choose p hp q hq hsite hscore using fun i=>hm _ (hmem i)
 have hp' :Finset.univ.image p⊆ insert r F:=by
  intro x hx
  obtain ⟨i,-,rfl⟩:=Finset.mem_image.mp hx
  exact hp i
 have hq' :Finset.univ.image q⊆ insert r G:=by
  intro x hx
  obtain ⟨i,-,rfl⟩:=Finset.mem_image.mp hx
  exact hq i
 have hum:=L.mix_eq p q m (hf.insert.subset hp') (hg.insert.subset hq')
  (fun i=>(hh _ (hmem i)).resolve_right (Finset.mem_erase.mp i.property).1)
  ht hsite hscore
 rw [←L.U_insert r F, ←L.U_insert r G]
 have e:insert r (Finset.univ.image m)= insert r H:=by
  ext x
  by_cases h:x=r<;> simp [m,h]
 rw [←L.U_insert r (Finset.univ.image m),e,L.U_insert] at hum
 exact hum.trans (add_le_add
  (mul_le_mul_of_nonneg_left (L.U_mono hf.insert hp') (sub_nonneg.mpr ht.2))
  (mul_le_mul_of_nonneg_left (L.U_mono hg.insert hq') ht.1))
end Heat
end Bose
end RankCircuits
end NumberTheory
end OAI
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Por
open Growth NSA St MeasureTheory Velo
open Square ScaleSeq Igneous Freeze HX HX.Obj Assembly
open Pas (Deck Across)
variable [PlaceAPI]
 {z:Archive} {F:Cab z} {ξ ε:(fixed Real)} {r:Grove}
namespace Stage
variable (S:Stage F ξ ε r)
 {a b:Slot} {i j:ℤ} {w h:(fixed Real)}
set_option synthInstance.maxSize 2048 in
def face (_S:Stage F ξ ε r) (c:Slot):=c.t*r.p.log/c.b
set_option synthInstance.maxSize 2048 in
lemma face_size (ha:r.Tag ε i a):Size (S.face a) ε:=by
 unfold face;rw [div_eq_mul_inv];exact sizeMul96 (S.width ha) (sizeInv96 (sizeSlot96 (S.sector ha).1))
set_option synthInstance.maxSize 2048 in
lemma face_gap (ha:r.Tag ε i a):
  S.face a≤ S.thick a∧S.thick a≤ S.face a+r.p.log*a.nu:=by
 have n:S.thick a=a.nu/(a.ell/r.p.log):=by rw [ha.ell];rfl
 have g (y):(a.mu/y)/(a.ell/r.p.log)=a.t*r.p.log/y:=by
  unfold Slot.mu
  field_simp [a.ell_pos.ne',r.log.1.ne']
 have k:=div_pos a.ell_pos r.log.1
 rw [n,face,←g]
 refine ⟨div_le_div_of_nonneg_right a.nu_bounds.1 k.le,
  (div_le_div_of_nonneg_right a.nu_bounds.2 k.le).trans ?_⟩
 rw [g,g]
 apply le_of_eq
 unfold Slot.nu;ring
set_option synthInstance.maxSize 2048 in
lemma face_span (ha:r.Tag ε i a) (narrow:OAI_S2Pin.NumberTheory.RankCircuits.Growth.Much (2) (ξ) (1)):
  span ε (S.face a)= span ε (S.thick a):=by
 have p:=S.e.1
 have d:=S.face_gap ha
 obtain ⟨l,u⟩:=d
 have l:=div_le_div_of_nonneg_right l p.le
 have u:=div_le_div_of_nonneg_right u p.le
 rw [add_div] at u
 apply (S.face_size ha).span.unique
 have t:=(S.thick_size ha).span
 have k:OAI_S2Pin.NumberTheory.RankCircuits.Growth.Much 2 (r.p.log*a.nu/ ε) 1:=by
  have sec:=S.sector ha
  have L:=(sizeInv96 sec.1).2.1
  have T:Grow 2 (a.t/ε) 1:=sec.2.2.span.bdd
  have N:Grow 2 (r.p.log*a.nu/ ε) ξ:=by
   have b:=(r.log.2.1.mul ((T.mul sec.2.1.2.1).mul L))
   rw [one_mul,mul_one,one_mul] at b
   refine (Grow.of_abs_le ?_).trans b
   rw [abs_of_pos (div_pos (mul_pos r.log.1 a.nu_pos) p),abs_of_pos
    (mul_pos r.log.1 (mul_pos (mul_pos (div_pos a.t_pos p) a.ell_pos) (inv_pos.mpr a.a_pos)))]
   apply (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left a.nu_bounds.2 r.log.1.le) p.le).trans_eq
   unfold Slot.mu
   ring
  exact fun h=>narrow (h.trans N)
 apply t.of_approx
 refine Grow.trans_much (Grow.of_abs_le ?_) k
 rw [abs_of_nonpos (sub_nonpos.mpr l),neg_sub]
 exact (sub_le_iff_le_add'.mpr u).trans (le_abs_self _)
namespace Concert
variable {S} (q:S.Concert)
include q
set_option synthInstance.maxSize 2048 in
lemma bar_price (ha:r.Tag ε i a) (H:Size h ε) (f):
  (S.bar ha H).price f= span ε (a.t*r.p.log)*(span ε h*S.hall.mean f):=by
 rw [Body.price,S.bar_mass,mul_assoc,Body.mean,q.bar_law];rfl
set_option synthInstance.maxSize 2048 in
lemma crawl {c} (hc:r.Tag ε j c) (ij:i<j)
  {δ} (E:Size δ ε) (small:δ<c.t)
  (D:Size ((c.t- δ)*r.p.log/c.b) ε)
  {f} (p:PL f) (nn:0≤ f)
  (ha:r.Tag ε i a):
  (span ε (a.t*r.p.log)-span ε (δ*r.p.log))*
    (span ε ((c.t- δ)*r.p.log/c.b)*S.hall.mean f)≤
     (S.lens ha hc ij).price f:=by
 have v:Size (δ*r.p.log) ε:=sizeMul96 E r.log
 obtain ⟨k,l⟩:=exists_nat_gt (span ε (a.t*r.p.log)/span ε (δ*r.p.log))
 rw [div_lt_iff₀ (v.span_pos S.e.1)] at l
 induction k generalizing a with
 | zero=>
  push_cast at l
  exfalso;linarith [(S.width ha).span_pos S.e.1]
 | succ k ih=>
  by_cases le:span ε (a.t*r.p.log)≤ span ε (δ*r.p.log)
  · exact (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr le)
     (mul_nonneg (D.span_pos S.e.1).le (Body.mean_nn _ nn))).trans (Body.price_nn _ nn)
  have g:=(S.width ha).minus v S.e.1 (not_le.mp le)
  rw [←sub_mul] at g
  have G:=sizeMul96 g (sizeInv96 r.log)
  rw [mul_inv_cancel_right₀ r.log.1.ne'] at G
  obtain ⟨b,hb,t⟩:=S.zone.slot i G
  have ba:=hb.le ha (by rw [t];linarith [E.1])
  have e:=(S.width hb).span_add v
  rw [←add_mul,t,sub_add_cancel,←t] at e
  push_cast at l
  have j:=ih hb (by linarith only [l,e])
  have p:=S.stride hb ha hc ij ba (fun _=>q.bar ha _)
    (by linarith) D (by rw [t,sub_sub_cancel]) p nn
  rw [q.bar_price,q.bar_price] at p
  linarith only [p,j]
open Filter
open scoped Topology
set_option synthInstance.maxSize 2048 in
lemma lens_law (narrow:OAI_S2Pin.NumberTheory.RankCircuits.Growth.Much (2) (ξ) (1)) (ha:r.Tag ε i a) (hb:r.Tag ε j b) (ij:i<j):
  (S.lens ha hb ij).law= S.hall.law:=by
 symm
 refine Body.same_law _ _ q.hall (q.lens ha hb ij) (fun f p n=> ?_)
 apply le_of_mul_le_mul_left _ (S.lens ha hb ij).mass_pos
 change _≤(S.lens ha hb ij).price f
 rw [S.lens_mass,←S.face_span hb narrow,mul_assoc]
 let W:=span ε (a.t*r.p.log)
 let V:=span ε (b.t*r.p.log)
 let t:=span ε (S.face b)
 change W*(t*_)≤_
 have k:Continuous (fun y=>(W-V*y)*((t*(1-y))*S.hall.mean f)):=by fun_prop
 rw [show W=W-V*0 by ring,show t= t*(1-0) by ring]
 apply le_of_tendsto (k.continuousWithinAt (s:=Set.Ioi 0))
 filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
  (gt_mem_nhds (show (0:ℝ)<1 from zero_lt_one))] with y (hy:0<y) (hy' :y<1)
 have p₀:0< std y:=std_lt.mpr hy
 have p₁:std y<1:=std_lt.mpr hy'
 have p₂:0< std (1-y):=std_lt.mpr (sub_pos.mpr hy')
 have step:(b.t-b.t*std y)*r.p.log/b.b= S.face b*std (1-y):=by
  rw [show std (1-y)=1-std y by rw [std_sub];rfl]
  unfold face;ring
 have l:=q.crawl hb ij (sizeMul96 hb.2.2 (sizeStd96 hy))
  (by simpa using mul_lt_mul_of_pos_left p₁ b.t_pos)
  (by rw [step];exact sizeMul96 (S.face_size hb) (sizeStd96 (sub_pos.mpr hy'))) p n ha
 rw [step,mul_right_comm b.t,span_mul (S.width hb) (show HasSt (std y) y by exact HasSt.of_std _),
   span_mul (S.face_size hb) (show HasSt (std (1-y)) (1-y) by exact HasSt.of_std _)] at l
 exact l
end Concert
end Stage
end OAI.NumberTheory.RankCircuits.Por
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Por
open Growth NSA St MeasureTheory Velo
open Square ScaleSeq Igneous Freeze HX HX.Obj Assembly
open Pas (Deck Across)
variable [PlaceAPI]
 {z:Archive} {F:Cab z} {ξ ε:(fixed Real)} {r:Grove}
omit [PlaceAPI] in
set_option synthInstance.maxSize 2048 in
lemma Bridge.speed_push {G:Scale} {κC:HX.Sig G} {C:HX G κC} {X Y:C.Obj} {P:Board G}
  {a:Body P X} {b:Body P Y} {u:(HX.Hom (X) (Y))} (h:Bridge a b u)
  {k} (s:b.Finite k):
  HasSt ((h.epi.push (a.run k)).nd (h.epi.push a.base)^2) (b.pace k):=by
 have t:HasSt ((h.epi.push (a.run k)).nd (h.epi.push (a.run P.o)))
    (Real.sqrt (b.pace k)):=by
  apply AlmostEq.trans _ s.st_nd
  unfold Body.base
  have m:=(h.epi.push (a.run k)).unitPt.abs_d_sub_pair (b.run k).unitPt
    (h.epi.push (a.run P.o)).unitPt (b.run P.o).unitPt
  refine Grow.trans_much (Grow.of_abs_le ?_) (Much.add (h.tiny k) (h.tiny P.o))
  exact m.trans (le_abs_self _)
 simpa only [Real.sq_sqrt s.nn] using! t.pow 2
open Filter
open scoped Topology
namespace Stage.Cruise
variable {S:Stage F ξ ε r} {C:ℝ} (q:S.Cruise C)
 {x:(fixed Real)} (l:OAI.NumberTheory.RankCircuits.Growth.Grow (2) (x) (1)) (i:ℤ) {h w:(fixed Real)}
include q in
set_option synthInstance.maxSize 2048 in
lemma glass (W:Size w ε) (H:Size h ε) {a}
  (ha:r.Tag ε i a) (f:(r.pane w h).Fits z.main a):
  HasSt (((r.pane w h).φ z.main a (S.wave a x)).nd
    ((r.pane w h).φ z.main a (S.cold a))^2)
   ((S.rect W H).pace (Token.tap i x l)):=by
 have u:=S.bar_shutter W H ha f H _ (f.shutterBar_toBar f.ok.depth.le)
 have p (A):(r.pane w h).φ z.main a A=u.epi.push ((S.dye a h).map A):=by
  rw [←S.dye_eq]
  exact (f.shutterBar_push f.ok.depth.le _).symm
 rw [p,p,S.dye_wave ha H l,S.dye_base ha H]
 exact u.speed_push (q.rect_fin l i W H)
end Stage.Cruise
end OAI.NumberTheory.RankCircuits.Por
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Por
open Growth NSA St MeasureTheory Velo
open Square ScaleSeq Igneous Freeze HX HX.Obj Assembly
open Pas (Deck Across)
variable [PlaceAPI]
 {z:Archive} {F:Cab z} {ξ ε:(fixed Real)} {r:Grove}
open Filter
open scoped Topology
namespace Stage.Cruise
variable {S:Stage F ξ ε r} {C:ℝ} (q:S.Cruise C)
 {x:(fixed Real)} (l:OAI.NumberTheory.RankCircuits.Growth.Grow (2) (x) (1)) (i:ℤ) {h w:(fixed Real)}
set_option synthInstance.maxSize 2048 in
lemma rect_return (W:Size w ε) (H:Size h ε):
  Tendsto (fun j=>(S.rect (r.size W j) H).fuel (Token.tap (-j) x l)/r.ratio j)
   (Pas.Roll.returns (r.θ z) (-i)) (𝓝 (span ε w*(span ε h*(q.width l i H).floor))):=by
 have m:=q.wobble_limit l i H (r.size W) ((r.zoom_lim W).mono_left (Pas.Roll.returns_atTop ..))
 apply ((m.const_mul (span ε h)).const_mul (span ε w)).congr
 intro j
 dsimp only
 delta Body.fuel
 rw [rect_mass,r.distill W,eq_div_iff (r.ratio_pos _).ne']
 ring
include q in
set_option synthInstance.maxSize 2048 in
lemma diamond_fuel (W:Size w ε) (H:Size h ε)
  {a} (ha:r.Tag ε i a)
  {d t u v} (D:Size d ε) (T:Size t ε) (U:Size u ε) (V:Size v ε)
  (width:w=u+v) (depth:h=d+t)
  (wide:a.t*r.p.log+h*a.b≤w)
  (wide' :a.t*r.p.log+d*a.b≤u):
  (S.bar ha H).fuel (Token.tap i x l)-(S.bar ha T).fuel (Token.tap i x l)≤
    (S.rect W H).fuel (Token.tap i x l)-(S.rect V H).fuel (Token.tap i x l)
     -(S.rect U T).fuel (Token.tap i x l):=by
 apply (((q.bar_fin l ha H).st_energy.sub (q.bar_fin l ha T).st_energy).le
  (((q.rect_fin l i W H).st_energy.sub (q.rect_fin l i V H).st_energy).sub
    (q.rect_fin l i U T).st_energy)).mpr
 have k:=S.diamond_rect W H ha D T U V width depth wide wide' (Token.tap i x l)
 exact fun h=>k (Grow.weaken h)
set_option synthInstance.maxSize 2048 in
lemma march {d u} (D:Size d ε) (U:Size u ε) {a:ℤ→Slot}
  (ha: ∀j,r.Tag ε (-j) (a j))
  (wide: ∀j,(a j).t*r.p.log+d*(a j).b≤r.zoom j u)
  (H:Size h ε) (n:ℕ) (eqn:h=d*(n+1)):
  AtMost (Pas.Roll.returns (r.θ z) (-i))
   (fun j=>(S.bar (ha j) H).fuel (Token.tap (-j) x l)/r.ratio j)
   (span ε u*(span ε h*(q.width l i H).floor)):=by
 induction n generalizing h with
 | zero=>
  simp only [Nat.cast_zero,zero_add,mul_one] at eqn
  subst h
  refine atMost (q.rect_return l i U D) (fun j=> ?_)
  obtain ⟨_,b⟩:=S.over_bar (r.size U j) D (ha j) (wide j)
  exact div_le_div_of_nonneg_right (b.fuel (q.rect_fin l (-j) _ _)) (r.ratio_pos j).le
 | succ n ih=>
  let t:=d*(n+1)
  have T:Size t ε:=by
   have p:0<(n:(fixed Real))+1:=by positivity
   have e:(n:(fixed Real))+1= std ((n:ℝ)+1):=by first | rfl | simp [std_add,std_mul,std_neg]
   unfold t;rw [e];exact sizeMul96 D (sizeStd96 (by positivity))
  have dt:h=d+t:=by rw [eqn];unfold t;push_cast;ring
  obtain ⟨g,hg,L⟩:=ih T rfl
  let v:=t*r.b
  have V:Size v ε:=sizeMul96 T (sizeZone96 S.zone)
  have L' :=((q.rect_return l i (U.plus V) H).sub (q.rect_return l i V H)).sub
   (q.rect_return l i U T)
  have K:=L'.add L
  rw [sub_add_cancel,U.span_add V,add_mul,add_sub_cancel_right] at K
  refine atMost K (fun j=> ?_)
  dsimp only
  refine le_trans ?_ (add_le_add_right (hg j) _)
  rw [←sub_div, ←sub_div, ←add_div,div_le_div_iff_of_pos_right (r.ratio_pos _),
    ←sub_le_iff_le_add]
  have e:r.zoom j (u+v)=r.zoom j u+r.zoom j v:=add_mul ..
  apply q.diamond_fuel l (-j) (r.size (U.plus V) j) H (ha j) D T
   (r.size U j) (r.size V j) e dt _ (wide j)
  rw [dt,e,add_mul,←add_assoc]
  apply add_le_add (wide j)
  rw [(ha j).2.1, ←mul_assoc]
  exact le_rfl
include q in
set_option synthInstance.maxSize 2048 in
theorem escalate (W:Size w ε) (H:Size h ε) {b} (B:Size b ε)
  {a:ℤ→Slot} (ha: ∀j,r.Tag ε (-j) (a j))
  (thick: ∀j,(a j).t*r.p.log=r.zoom j b)
  {c:ℝ} (bound: ∀j,c≤(S.bar (ha j) H).pace (Token.tap (-j) x l)):
  c≤(S.rect W H).pace (Token.tap i x l):=by
 let r₀:=(q.width l i H).floor
 refine le_trans (b:=r₀) ?_ ((q.width l i H).floor_le W)
 have bp:=B.span_pos S.e.1
 have hp:=H.span_pos S.e.1
 have hb:Size (h*r.b) ε:=sizeMul96 H (sizeZone96 S.zone)
 by_contra! k
 obtain ⟨n,p⟩:=exists_nat_gt (span ε (h*r.b)*r₀/(span ε b*(c-r₀)))
 rw [div_lt_iff₀ (mul_pos bp (sub_pos.mpr k))] at p
 have np:0<(n:(fixed Real))+1:=by positivity
 have ne:(n:(fixed Real))+1= std ((n:ℝ)+1):=by first | rfl | simp [std_add,std_mul,std_neg]
 let d:=h/(n+1)
 have D:Size d ε:=by unfold d;rw [ne,div_eq_mul_inv];exact sizeMul96 H (sizeInv96 (sizeStd96 (by positivity)))
 have U:Size (d*r.b) ε:=sizeMul96 D (sizeZone96 S.zone)
 obtain ⟨g,hg,L⟩:=q.march l i D (B.plus U) ha (by
  intro j
  rw [thick,(ha j).2.1]
  unfold Grove.zoom;exact le_of_eq (by ring)) H n (div_mul_cancel₀ _ np.ne').symm
 have k' :span ε b*(span ε h*c)≤
    span ε (b+d*r.b)*(span ε h*r₀):=by
  refine ge_of_tendsto L (.of_forall fun j=>le_trans ?_ (hg j))
  dsimp only
  delta Body.fuel
  rw [le_div_iff₀ (r.ratio_pos _),S.bar_mass,thick,r.distill B]
  exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_left (bound j)
    (mul_nonneg (mul_nonneg bp.le (r.ratio_pos _).le) hp.le))
 rw [mul_left_comm _ (span ε h),mul_left_comm _ (span ε h),mul_le_mul_iff_right₀ hp,
    B.span_add U] at k'
 have e:span ε (d*r.b)*(n+1)= span ε (h*r.b):=by
  have s:=U.span.mul (show HasSt ((n:(fixed Real))+1) ((n:ℝ)+1) by rw [ne];exact HasSt.of_std _)
  have eq:d*r.b/ε*((n:(fixed Real))+1)=h*r.b/ε:=by
    rw [show d*r.b/ε=h*r.b/ε/((n:(fixed Real))+1) by unfold d;ring,
     div_mul_cancel₀ _ np.ne']
  rw [eq] at s
  exact s.unique hb.span
 rw [←e] at p
 linarith only [p,mul_le_mul_of_nonneg_right k' (show 0≤(n:ℝ)+1 by positivity),
  mul_pos bp (sub_pos.mpr k)]
end Stage.Cruise
end OAI.NumberTheory.RankCircuits.Por
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Aero
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis ScoreSector Bose Device
open scoped Classical
open Filter Topology Config NumberField
variable {S:Scene} {K L α β:Type} [Field K] [Field L]
lemma hub_step (p:S.Site):
  ∃b:ℝ, ∀r,Scene.Step (S.core r) (Scene.shift r p) b:=by
 obtain ⟨a,x,rfl⟩:=Scene.exists_site p
 exact ⟨dist 0 x,fun r=>by
  simpa only [a.site_shift,a.site_zero,dist_add_right,show Scene.shift r (0:S.Site)= S.core r by simp [Scene.shift,Scene.core]]
   using Scene.Step.apt a (0+r•Scene.up ℝ) (x+r•Scene.up ℝ)⟩
namespace Inner
variable [Finite α] [Nonempty α] (d:Inner K L)
private def Fed (w:ℝ→(i:d.State S)→Ledger (d.market i) α):Prop:=
 ∃C, ∀r, ∃fee,
  (∀p:d.Rep S,Tendsto fee p.f (𝓝 C))∧
  ∀i,w r i≤ stamp (d.market i) (S.core r) (@id α)+coin (fee i)
private lemma fed_stamp (s:S.Site) {B:Type} (f:α→B):
  d.Fed (fun r i=>stamp (d.market i) (Scene.shift r s) f):=by
 obtain ⟨b,h⟩:=hub_step s
 refine ⟨b*rangeLog f,fun r=>⟨_,fun p=>(p.good.step (h r)).mul_const _,fun i=> ?_⟩⟩
 rw [←d.dist_market]
 exact (stamp_move (P:=d.market i) (S.core r) (Scene.shift r s) f).trans
  (add_le_add (stamp_mono (S.core r) (fun _ _=>congrArg f)) le_rfl)
variable {x:Config S K α}
private lemma fed_shift (h:x.Good):
  d.Fed (fun r i=>d.raw i (shift r x)):=by
 induction x using Config.induction_on with
 | zero=>
  refine ⟨0,fun _=>⟨_,fun _=>tendsto_const_nhds,fun i=> ?_⟩⟩
  simp only [map_zero,add_zero]
  exact (stock_stamp ..).pos
 | add x y a b=>
  obtain ⟨cx,fx⟩:=a (good_add.mp h).1
  obtain ⟨cy,fy⟩:=b (good_add.mp h).2
  refine ⟨cx+cy,fun r=> ?_⟩
  obtain ⟨f,tf,hf⟩:=fx r
  obtain ⟨g,tg,hg⟩:=fy r
  refine ⟨_,fun p=>(tf p).add (tg p),fun i=> ?_⟩
  beta_reduce
  rw [map_add,map_add]
  refine (add_le_add (hf i) (hg i)).trans ?_
  rw [add_add_add_comm,map_add]
  exact add_le_add (stock_stamp ..).clone le_rfl
 | record p f=>simpa using d.fed_stamp p f
 | mask b f c s=>
  obtain ⟨C,g⟩:=d.fed_stamp (S.core (c+s)) f
  refine ⟨C,fun r=> ?_⟩
  obtain ⟨fee,t,h'⟩:=g r
  refine ⟨fee,t,fun i=> ?_⟩
  beta_reduce
  rw [shift_mask,raw_sensor]
  exact (d.lens_le i (good_mask.mp h)).trans
   (by simpa [Sensor.plus,add_right_comm c s r] using h' i)
lemma hub_cost (h:x.Good):
  ∃C, ∀r, ∃fee,(∀p:d.Rep S,Tendsto fee p.f (𝓝 C))∧
   ∀i,cost (d.raw i (shift r x))≤(fee i:ℝ):=by
 obtain ⟨C,g⟩:=d.fed_shift h
 refine ⟨C,fun r=> ?_⟩
 obtain ⟨fee,t,h'⟩:=g r
 refine ⟨fee,t,fun i=>(cost_mono (h' i)).trans ?_⟩
 rw [cost_coin,cost_stamp,d.width i (by simp),i.price.width_singleton_na]
 simp
def spot (x:Config S K α) (i:d.State S):ℝ:=(cost (d.raw i x)).toReal
lemma spot_coe (hx:x.Valid) (i):(d.spot x i:EReal)=cost (d.raw i x):=by
 obtain ⟨_,h⟩:=d.hub_cost hx.good
 obtain ⟨f,-,h⟩:=h 0
 simp only [shift_zero] at h
 exact EReal.coe_toReal ((h i).trans_lt (EReal.coe_lt_top _)).ne
  ((show (⊥ :EReal)<0 by simp).trans_le (d.raw_cost_nn i hx)).ne'
lemma spot_nonneg (hx:x.Valid) (i):0≤d.spot x i:=
 EReal.toReal_nonneg (d.raw_cost_nn i hx)
lemma stable_spot (hx:x.Valid):Stable (d.spot x):=by
 obtain ⟨C,h⟩:=d.hub_cost hx.good
 obtain ⟨f,t,h⟩:=h 0
 simp only [shift_zero,←d.spot_coe hx,EReal.coe_le_coe_iff] at h
 apply stable_of_bounded
 intro p;refine ⟨0,C+1,?_⟩
 filter_upwards [(t p).eventually_le_const (show C<C+1 by simp)] with i hi
 exact ⟨d.spot_nonneg hx i,(h i).trans hi⟩
variable (m:Mean (d.Rep S))
def toll (x:Config S K α):=rate m (d.spot x)
lemma quote_spot (hx:x.Valid):Quote m (d.spot x) (d.toll m x):=
 (d.stable_spot hx).quote m
lemma toll_nonneg (hx:x.Valid):0≤d.toll m x:=
 (quote_const m 0).le (d.quote_spot m hx) (d.spot_nonneg hx)
lemma toll_shift_le (hx:x.Valid): ∃C, ∀r,d.toll m (shift r x)≤C:=by
 obtain ⟨C,h⟩:=d.hub_cost hx.good
 refine ⟨C,fun r=> ?_⟩
 obtain ⟨f,t,h⟩:=h r
 have hx' :=(valid_shift r).mpr hx
 simp only [←d.spot_coe hx',EReal.coe_le_coe_iff] at h
 exact (d.quote_spot m hx').le (quote m t) h
lemma toll_pull [Finite β] [Nonempty β] (e:β≃ α) (x:Config S K α):
 d.toll m (pull e x)=d.toll m x:=by unfold toll spot;simp
lemma toll_prod [Finite β] [Nonempty β] {y:Config S K β} (hx:x.Valid) (hy:y.Valid):
  d.toll m (x.prod y)=d.toll m x+d.toll m y:=by
 apply (d.quote_spot m (hx.prod hy)).eq ((d.quote_spot m hx).add (d.quote_spot m hy))
 intro i
 rw [←EReal.coe_eq_coe_iff,EReal.coe_add,d.spot_coe (hx.prod hy),d.spot_coe hx,d.spot_coe hy,
  Config.prod,map_add,d.raw_pull,d.raw_pull,cost_prod]
variable {y:Config S K α}
lemma toll_mono (hx:x.Valid) (hy:y.Good):
  d.toll m x≤d.toll m (x+y):=by
 apply (d.quote_spot m hx).le (d.quote_spot m (hx.add hy))
 intro
 rw [←EReal.coe_le_coe_iff,d.spot_coe hx,d.spot_coe (hx.add hy),map_add]
 exact cost_mono (le_add_of_nonneg_right (d.raw_nn _ hy))
omit [Nonempty α] in
lemma toll_congr (h: ∀i,d.raw i x=d.raw i y):
 d.toll m x=d.toll m y:=by unfold toll spot;simp [h]
lemma toll_free {p:S.Site} {B:Type} {f:α→B} (h:x.Holds p f):
  d.toll m (x+record p f)=d.toll m x:=
 d.toll_congr m (fun i=>by simpa using (d.raw_hand i h).eq)
lemma toll_held {z:Sensor K α} (hz:0≤z.size) (h:x.Holds (S.core z.plus) z.read):
  d.toll m (x+sensor z)=d.toll m x:=
 d.toll_congr m (fun i=>by simpa using (d.raw_held i hz h).eq)
lemma toll_le_pay (hx:x.Valid) (hy:y.Valid) {fee b} (hb:Quote m fee b)
  (h: ∀i,d.raw i x≤d.raw i y+coin (fee i)):
  d.toll m x≤d.toll m y+b:=by
 apply (d.quote_spot m hx).le ((d.quote_spot m hy).add hb)
 intro
 rw [←EReal.coe_le_coe_iff,EReal.coe_add,d.spot_coe hx,d.spot_coe hy,←cost_coin]
 exact cost_mono (h _)
lemma raw_move (i:d.State S) (x:Config S K α) {B:Type} (f:α→B) (p q:S.Site):
  d.raw i (x+record q f)≤d.raw i (x+record p f)+coin (i.price.dist p q*rangeLog f):=by
 rw [map_add,map_add,raw_record,raw_record,add_assoc,←d.dist_market]
 exact add_le_add le_rfl (stamp_move (P:=d.market i) p q f)
lemma toll_move {B:Type} {f:α→B} {p q:S.Site} {r:ℝ}
  (h:Scene.Step p q r) (hx:(x+record p f).Valid):
  d.toll m (x+record q f)≤d.toll m (x+record p f)+r*rangeLog f:=
 d.toll_le_pay m ((valid_move_record _).mp hx) hx ((step_quote m h).mul_const _)
  (fun i=>d.raw_move i x f p q)
end Inner
end Aero
end RankCircuits
end NumberTheory
end OAI
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Aero
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis ScoreSector Bose Device
open scoped Classical
open Filter Topology Config NumberField
variable {S:Scene} {K L α β:Type} [Field K] [Field L]
lemma space {z:Sensor K α} (h:0≤z.size):
  dist z.plus z.minus=2*z.size:=by
 rw [Real.dist_eq,Sensor.plus,Sensor.minus,show z.center+_-_=2*z.size by ring,
  abs_of_nonneg (by positivity)]
def reach (b:Band):ℝ:=2/(b.a+b.b)
lemma reach_pos (b):0<reach b:=div_pos zero_lt_two (add_pos b.pos b.pos')
def ideal (t:ℝ) (z:Sensor K α):=
 2*z.size*(Real.log t+Real.log (reach z.band))
lemma hinge_limit {ι:Type*} {u:Filter ι} {t D:ι→ℝ} {a c:ℝ}
  (ht:Tendsto t u atTop) (hd:Tendsto D u (𝓝 a)) (ha:0<a) (hc:0<c):
  Tendsto (fun i=>hingeCost (D i) (c/t i)-D i*Real.log (t i)) u
    (𝓝 (a*Real.log (a/c))):=by
 have hz:Tendsto (fun i=> -(c/t i)/D i) u (𝓝[≠] 0):=by
  rw [tendsto_nhdsWithin_iff]
  constructor
  · simpa using! ((tendsto_const_nhds (x:=c)).div_atTop ht).neg.div hd ha.ne'
  · filter_upwards [ht.eventually (eventually_gt_atTop 0),hd.eventually_const_lt ha] with i hi h
    exact ne_of_lt (div_neg_of_neg_of_pos (neg_neg_of_pos (div_pos hc hi)) h)
 have h1:=(Real.hasDerivAt_exp 0).tendsto_slope.comp hz
 rw [Real.exp_zero] at h1
 have h2:=hd.mul (((h1.mul ((tendsto_const_nhds (x:=c)).div hd ha.ne')).log (by positivity)).neg)
 rw [one_mul, ←Real.log_inv,inv_div] at h2
 refine h2.congr' ?_
 filter_upwards [ht.eventually (eventually_gt_atTop 0),hd.eventually_const_lt ha] with i hi h
 rw [Function.comp_apply,slope_def_field,Real.exp_zero,sub_zero,hingeCost]
 have hn:=sub_pos.mpr (Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (neg_neg_of_pos (div_pos hc hi)) h))
 simp only [Pi.div_apply]
 rw [show (_-1)/_*(_/_)=(1-Real.exp (-(c/t i)/D i))*t i by field_simp;ring,
  Real.log_mul hn.ne' hi.ne']
 ring
lemma high {v:AbsoluteValue L ℝ} {na k} (p:PF.Rep S v na k):
 Tendsto (fun i=>(i.t:ℝ)) p.f atTop:=tendsto_natCast_atTop_atTop.comp p.good.temp
lemma hinge_core {v:AbsoluteValue L ℝ} {na k} (p:PF.Rep S v na k) {x y a c:ℝ}
  (h:dist x y=a) (ha:0<a) (hc:0<c):
  Tendsto (fun i=>hingeCost (i.price.dist (S.core x) (S.core y)) (c/i.t)
   -a*Real.log i.t) p.f (𝓝 (a*Real.log (a/c))):=by
 subst a
 have f:=(hinge_limit (high p) (p.good.step (.core x y)) ha hc).add (p.good.core_fast x y)
 rw [add_zero] at f
 exact f.congr (fun _=>by ring)
lemma exact_core {v:AbsoluteValue L ℝ} {k} (p:PF.Rep S v true k) (x y:ℝ):
  ∀ᶠ i in p.f,i.price.dist (S.core x) (S.core y)=dist x y:=by
 filter_upwards [p.good.core rfl (max |x| |y|)] with i h
 exact h x (abs_le.mp (le_max_left ..)) y (abs_le.mp (le_max_right ..))
namespace Inner
variable (d:Inner K L) (p:d.Rep S) {z:Sensor K α}
lemma hinge_sensor (hz:0≤z.size) {c:ℝ} (hc:0<z.size→0<c):
   Tendsto (fun i=>hingeCost ((d.price i).d (S.core z.plus) (S.core z.minus)) (c/i.t)
    -2*z.size*Real.log i.t)
    p.f (𝓝 (2*z.size*Real.log (2*z.size/c))):=by
 rcases hz.eq_or_lt with e|e
 · apply tendsto_const_nhds.congr'
   filter_upwards [exact_core p z.plus z.minus] with i h
   rw [space hz] at h
   rw [show (d.price i).d _ _=_ from h]
   simp [hingeCost,←e]
 exact hinge_core p (space hz) (mul_pos zero_lt_two e) (hc e)
lemma trim_limit (hz:0≤z.size):
  Tendsto (fun i=>d.trim i z-2*z.size*Real.log i.t)
    p.f (𝓝 (2*z.size*Real.log (reach z.band))):=by
 have e:2*z.size*Real.log (reach z.band)=
    2*z.size*Real.log (2*z.size/(z.size*(z.band.a+z.band.b))):=by
  by_cases h:z.size=0
  · simp [h]
  rw [mul_comm z.size,mul_div_mul_right _ _ h];rfl
 rw [e]
 apply (d.hinge_sensor p hz (fun h=>mul_pos h (add_pos z.band.pos z.band.pos'))).congr
 intro i
 simp only [trim,pulse,rear,front,mul_add,sub_neg_eq_add,add_div]
 rw [add_comm]
lemma trim_ideal (hz:0≤z.size):
  Tendsto (fun i=>d.trim i z-ideal i.t z) p.f (𝓝 0):=by
 simpa [ideal,mul_add,←sub_sub] using
  (d.trim_limit p hz).sub_const (2*z.size*Real.log (reach z.band))
end Inner
end Aero
end RankCircuits
end NumberTheory
end OAI
end
end
end
section
-- SPDX-License-Identifier: Apache-2.0
-- Selected terms adapted from Yao Xu, cadamcat/tate-shafarevich-finiteness-lean4 at 7f684fc5d47bc2c0db67b59a84d9485c237994bf
-- openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square
open NSA Growth HX
open ScaleSeq
open HX.Obj
namespace Span
variable {z:Plates true} [Rooted z] (b:Span z)
set_option synthInstance.maxSize 2048 in
theorem dim_slim {x} (hx:z.Slim x):
  (b.paper.V x).dim=b.amount*z.G.res x:=by
 have w:=z.slim_width hx
 exact (b.fx hx).dim.trans (by rw [b.syncU.dim_restrict w,b.syncL.dim_restrict w,amount,sub_mul])
private theorem barMod80 (z:Plates true):z.G.Mod z.bar:=
 z.gaps.2.2.2.1.mono (z.gaps.2.2.2.2.1.trans z.gaps.2.2.2.2.2).le
private theorem depth80 (z:Plates true):z.d≤z.G:=
 le_of_not_gt fun h=>z.gaps_d.2 ((barMod80 z).mono h.le)
private theorem barBound80 (z:Plates true) {t} (h:z.d.Mod t):t≤z.bar:=by
 by_contra! e
 apply z.gaps_d.2
 exact Grow.trans (Grow.of_abs_le (by
  rw [abs_of_pos z.gaps.2.2.1,abs_of_pos (z.gaps.2.2.1.trans e)]
  exact e.le)) h
set_option synthInstance.maxSize 2048 in
instance sections:SectionPage b.paper where
 unit_nonneg:=b.amount_nonneg
 dim_V_mass hx:=b.dim_slim (b.slim hx)
 dim_V_bound_mass x:=by
  let y:=min z.ledge (max 0 x)
  have s:z.Slim y:=⟨le_min (zero_lt_one.trans z.ledge_gaps.1).le (le_max_left ..),min_le_left ..⟩
  have d:b.paper.v x=b.paper.v y:=by
   change b.U⊓z.v y⊔b.L=b.U⊓z.v (min z.ledge (max 0 y))⊔b.L
   rw [max_eq_right s.1,min_eq_right s.2]
  have e:(b.paper.V x).dim=(b.paper.V y).dim:=by
   let dL:b.paper.G.R:=b.L.dim
   change (b.paper.v x).dim-dL=(b.paper.v y).dim-dL
   rw [d]
  rw [e,b.dim_slim s]
  change b.amount*z.G.res y≤b.amount*z.B
  exact mul_le_mul_of_nonneg_left (show z.G.res y≤z.B from
   (Scale.res_le_iff ((z.slim_width s).2.mono (depth80 z)) (barMod80 z)).mpr
    (AlmostLE.of_le (barBound80 z (z.slim_width s).2))) b.amount_nonneg
 ht_v x:=z.Q.ht_zero_sup (z.Q.ht_zero_inf b.syncU.ht (z.ht_v _)) b.syncL.ht
 ht_den:=b.syncL.ht
 vx_desc h:=by
  obtain ⟨d,k⟩:=z.vx_desc (b.pass h)
  have e:=b.sends_vx h
  rw [k] at e
  have r:=b.ax (b.slim h.left)
  have s:=b.ax (b.slim h.right)
  obtain ⟨a,i⟩:=r.sends_wire s d (b.syncL.track _) (e.high r.frames s.frames)
  exact ⟨a,e.eq i rfl⟩
 vy₂_desc hp h:=by
  obtain ⟨d,k⟩:=z.vy₂_desc hp (b.pass h)
  have e:=b.sends_vy₂ hp h
  rw [k] at e
  have r:=b.af₂ (b.slim h.left) hp
  have s:=b.af₂ (b.slim h.right) hp
  obtain ⟨a,i⟩:=r.sends_wire s d (z.Q.red_carries _ _ _ _ (b.syncL.track _))
   (e.high r.frames s.frames)
  exact ⟨a,e.eq i rfl⟩
 slice_vy hp h:=(b.slice (b.slim h.left) hp).2.mount
  (b.slice (b.slim h.right) hp).2 (b.sends_vy₂ hp h) (b.sends_vy hp h) (z.mount_slice hp (b.pass h))
 vx_radix {x y w m} hx hy hw p e l:=by
  have d:=b.near_eq e
  have i:=b.width hx
  have j:=b.width hy
  have k:=b.width hw
  have dim {U} (h:Sync z U):
    ((z.restrict U x).prod (z.restrict U y)).dim=(z.restrict U w).dim:=by
   rw [Sub.dim_prod,h.dim_restrict i,h.dim_restrict j,h.dim_restrict k,←mul_add]
   congr 1
   rw [←Scale.res_add (i.2.mono (depth80 z)) (j.2.mono (depth80 z))]
   apply (Scale.res_eq_iff ((i.2.add j.2).mono (depth80 z)) (k.2.mono (depth80 z))).mpr
   exact Scale.Tiny.mono (G:=z.sharp) d z.sharp_ge
  have hxw:=hx.pass hw (AlmostLE.trans (AlmostLE.of_le (le_add_of_nonneg_right hy.1)) (AlmostEq.le e))
  have hyw:b.paper.Pass y w (b.paper.natMat m):=by
   refine ⟨hy,hw,b.paper.ok_natMat m,?_⟩
   have c:=AlmostLE.trans (AlmostLE.of_le (b.paper.ht_natMat m)) (AlmostEq.le l)
   apply AlmostLE.trans (AlmostLE.add (AlmostLE.refl y) c)
   rw [add_comm y x]
   exact AlmostEq.le e
  exact ((b.sends_vx hxw).copair (b.sends_vx hyw)).bij
   ((b.fx (b.slim hx)).prod (b.fx (b.slim hy))) (b.fx (b.slim hw))
   (z.vx_radix i j k p d (b.near_eq l)).1 (dim b.syncL) (dim b.syncU)
end Span
end OAI.NumberTheory.RankCircuits.Square
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square
open NSA Growth HX
open ScaleSeq
private theorem rebase_nat_of_nonneg {e:fixed ℤ} (h:0≤e):
  ∃a:fixed ℕ,e=(a:fixed ℤ):=by
 obtain ⟨j,x,hx⟩:=exists_rep_hy e
 refine ⟨germ j (fun i=>(x i).toNat), ?_⟩
 apply (hx.eq_iff (phnat (α:=ℤ) (rep_germ j (fun i=>(x i).toNat)))).mpr
 exact ((ple (pz j) hx).mp h).mono fun i hi=>(Int.toNat_of_nonneg hi).symm
private theorem rebase_nat_of_nonpos {e:fixed ℤ} (h:e≤0):
  ∃a:fixed ℕ,e= -(a:fixed ℤ):=by
 obtain ⟨a,ha⟩:=rebase_nat_of_nonneg (neg_nonneg.mpr h)
 exact ⟨a,by rw [←ha,neg_neg]⟩
private theorem rebase_nat_sub {q r:fixed ℕ} (h:q≤r):
  (r:fixed ℤ)-q=((r-q:fixed ℕ):fixed ℤ):=by
 obtain ⟨j,x,y,hx,hy⟩:=pair_rep_hy q r
 apply ((ps (phnat (α:=ℤ) hy) (phnat (α:=ℤ) hx)).eq_iff
  (phnat (α:=ℤ) (ps hy hx))).mpr
 exact ((ple hx hy).mp h).mono fun i hi=>(Nat.cast_sub (R:=ℤ) hi).symm
namespace Params
variable (z:Params)
set_option synthInstance.maxSize 2048 in
theorem mod_load_neg (e):z.d.Mod (z.load (-e))↔z.d.Mod (z.load e):=by
 rw [show z.load (-e)= -(z.load e) by simp [load,hintCast_neg,neg_div]]
 exact ⟨fun h=>by simpa using h.neg,fun h=>h.neg⟩
set_option synthInstance.maxSize 2048 in
theorem neg_fare (p e):z.fare p (-e)= -(z.fare p e):=by
 simp [fare,hintCast_neg,neg_mul,neg_div]
set_option synthInstance.maxSize 2048 in
theorem safe_unwind (p) {q} (hq:z.Seat q):z.Valid (z.unwind p q .canon):=by
 rw [unwind];split
 · exact z.valid_canon.twist ((z.mod_load_neg _).mpr hq)
 · exact z.valid_canon
end Params
private theorem costNeg80 {G:Scale} (x y a:G.R) (h:x-y=a):x=y+a:=
 (sub_eq_iff_eq_add.mp h).trans (add_comm _ _)
private theorem costPos80 {G:Scale} (x y a:G.R) (h:x-y=a):y=x-a:=
 (eq_sub_iff_add_eq).mpr ((add_comm _ _).trans (sub_eq_iff_eq_add.mp h).symm)
private theorem bill80 {G:Scale} {x b c d:G.R} (h:x-b=c-d):x=b+c-d:=by
 rw [sub_eq_iff_eq_add.mp h]
 abel
private theorem roll80 {G:Scale} {a b:G.R} (p:0<b):
  max (2*b-max (b/2) 0) 0*a=3*b/2*a:=by
 rw [max_eq_left (show 0≤b/2 by linarith),max_eq_left (by linarith)]
 ring
open HX.Obj
namespace Span
variable {z:Plates true} [Rooted z] (b:Span z)
variable {s p} (hs:z.Live s) (hp:z.Has p)
include hs hp
set_option synthInstance.maxSize 2048 in
theorem positive {m e} (hm:b.paper.Valid m) (he:b.paper.Seat e):
  b.paper.cost s p m-b.paper.cost s p (m.twist e)=
   b.amount*z.G.res (z.fare p e*s.nu):=by
 have j:=z.sub_twist s p m e
 rw [←b.invoice hs hp (hm.twist he) hm j,b.change_range hs hp (hm.twist he) hm j,
  ←z.range_powY hs hp (b.valid hm) (b.valid (hm.twist he))]
 exact ((b.fy hs hp m).cost _).trans (by
  rw [b.syncU.pow_cost hs hp (b.valid hm) (b.seat he),
   b.syncL.pow_cost hs hp (b.valid hm) (b.seat he), ←sub_mul];rfl)
set_option synthInstance.maxSize 2048 in
theorem negative {m e} (hm:b.paper.Valid m) (he:b.paper.Seat e):
  b.paper.cost s p (m.twist (-(e:(NSA.fixed ℤ))))=
   b.paper.cost s p m+(show b.paper.G.R from b.amount*z.G.res (z.fare p e*s.nu)):=by
 have i:=b.positive hs hp (hm.twist ((b.paper.mod_load_neg _).mpr he)) he
 rw [←Mode.twist_add,neg_add_cancel,Mode.twist_zero] at i
 exact costNeg80 (G:=z.G) _ _ _ i
set_option synthInstance.maxSize 2048 in
theorem twist_rate {m e} (hm:b.paper.Valid m) (he:b.paper.d.Mod (b.paper.load e)):
   b.paper.cost s p (m.twist e)=
    b.paper.cost s p m-(show b.paper.G.R from b.amount*z.G.res (z.fare p e*s.nu)):=by
 rcases le_total 0 e with l | l
 · obtain ⟨a,rfl⟩:=rebase_nat_of_nonneg l
   exact costPos80 (G:=z.G) _ _ _ (b.positive hs hp hm (show b.paper.Seat a from he))
 · obtain ⟨a,rfl⟩:=rebase_nat_of_nonpos l
   have t:b.paper.Seat a:=(b.paper.mod_load_neg _).mp he
   rw [b.negative hs hp hm t,z.neg_fare,neg_mul,Scale.res_neg,mul_neg]
   exact (sub_neg_eq_add (b.paper.cost s p m) (b.amount*z.G.res (z.fare p (a:fixed ℤ)*s.nu))).symm
variable {q} (hq:b.paper.Seat q)
include hq
set_option synthInstance.maxSize 2048 in
theorem loose:
  b.paper.tray s p q (z.unwind p q .canon)=(b.paper.Y₂ s p).rollIm (show b.paper.G.R from (z.B/2:z.G.R)):=by
 refine (b.port hs hp hq (show b.paper.Valid (z.unwind p q .canon) from
  b.paper.safe_unwind p hq)).tray.symm.trans ?_
 rw [z.tray_unwind hs hp (b.seat hq)]
 exact (b.fy₂ hs hp).roll_down
  ((b.syncU.free_knot₂ hs hp).inf_rollIm (z.free_Y₂_mass hs hp) _)
set_option synthInstance.maxSize 2048 in
theorem loose_dim:
  (b.paper.tray s p q (z.unwind p q .canon)).dim=
   (show b.paper.G.R from (3*z.B/2*(b.amount*z.G.res s.mu):z.G.R)):=by
 rw [b.loose hs hp hq]
 have bp:=z.B_pos
 exact ((b.double_free hs hp).dim_rollIm _).trans (roll80 (G:=z.G) (a:=b.amount*z.G.res s.mu) bp)
set_option synthInstance.maxSize 2048 in
omit hq in
theorem cost_zero:b.paper.cost s p .canon=0:=by
 have i:=b.loose_dim hs hp b.paper.zero_seat
 rw [z.unwind_seat_zero] at i
 rw [b.ledger hs hp,i,sub_self]
open Classical in
set_option synthInstance.maxSize 2048 in
theorem basin_dim {m} (hm:b.paper.Valid m):
   (b.paper.tray s p q m).dim=
    (show b.paper.G.R from (3*z.B/2*(b.amount*z.G.res s.mu):z.G.R))+b.paper.cost s p m-
     (if p=z.q then (show b.paper.G.R from b.amount*z.G.res (z.fare z.q q*s.nu)) else 0):=by
 have d:=b.tray_diff hs hp hq
   (show b.paper.Valid (z.unwind p q .canon) from b.paper.safe_unwind p hq) hm
 rw [b.loose_dim hs hp hq,Params.unwind] at d
 by_cases e:p=z.q
 · subst p
   rw [ite_eq_left rfl,b.negative hs hp b.paper.valid_canon hq,b.cost_zero hs hp] at d
   rw [ite_eq_left rfl]
   rw [zero_add] at d
   exact bill80 (G:=z.G) d
 · rw [ite_eq_right e,b.cost_zero hs hp] at d
   rw [ite_eq_right e]
   exact bill80 (G:=z.G) d
end Span
end OAI.NumberTheory.RankCircuits.Square
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square
open NSA Growth HX
section
open HX.Obj
variable {G:Scale} {κ:Sig G} {C:HX G κ} {o:Obs G}
variable {X Y Z X' Y' Z' :C.Obj}
variable {r:Trace X X'} {s:Trace Y Y'} {t:Trace Z Z'}
variable {L U:X.Sub} {K V:Y.Sub}
variable {f:(HX.Hom (X) (Y))} {f' :(HX.Hom (X') (Y'))}
set_option synthInstance.maxSize 2048 in
theorem fan {P:RadialView X} {Q:RadialView X'} {a b}
   (h:P.On a b) (s: ∀x,Sends r r (P x) (Q x))
   (leg:Legal Q:=by solve_by_elim [Legal.app,legal_auto]):
   Q.On a b:=
 ⟨leg,fun x y=>((s x).comp (s y)).eq (s _) (h.comp x y),
   (s a).zero_of h.left,(s b).self h.right⟩
set_option synthInstance.maxSize 2048 in
theorem Frames.shade {P:RadialView X} {Q:RadialView X'} {a b}
  (hr:Frames r L U)
  (h:P.On a b) (s: ∀x,Sends r r (P x) (Q x))
  {x y} (e:x≤y):
  (Q.slice x y).range.dim=
    ((P.slice x y).image U).dim-((P.slice x y).image L).dim:=by
 exact ((s y).sub (s x)).projector_dim hr (h.slice_proj e)
end
open HX.Obj
namespace Span
variable {z:Plates true} [Rooted z] (b:Span z)
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 900000 in
theorem evap
  {I:NSA.Obj.{0}} [b.paper.G.Small I] {x} {s:I→Slot} (hx:b.paper.Width x)
  (leg:Legal s) (live: ∀i,b.paper.Live (s i))
  (apart: ∀i j,i≠j→(s i).Apart (s j))
  (d:b.paper.G.res x= Scale.sum (fun i=>b.paper.G.res (s i).mu)):
  (Hom.pi (fun i=>b.paper.ev (s i) x)).Surjective:=by
 have:z.G.Small I:=show b.paper.G.Small I from inferInstance
 have raw: ∀i,z.Live (s i):=live
 change z.G.res x= Scale.sum (fun i=>z.G.res (s i).mu) at d
 have factor (k:z.G.R):
    k*z.G.res x= Scale.sum (fun i=>k*z.G.res (s i).mu):=by
  rw [d, ←Scale.sum_mul]
  refine Scale.legal_res_of_mod ?_ (fun i=>(raw i).mu.2.mono (depth80 z))
  refine legal_fun fun J t ht=> ?_
  have hst:=leg.plot.app ht
  exact Lift.plot_map₂ _ (Lift.plot_map Stamp.t hst)
    (Lift.plot_map Band.ell (Lift.plot_map Stamp.toBand hst))
 have va:Legal (fun i=>z.V (s i).mu):=
  legal_fun fun _ _ h=>z.legal_X.map (leg.map h)
 have vb:Legal (fun i=>b.paper.X (s i)):=
  legal_fun fun _ _ h=>b.paper.legal_X.map (leg.map h)
 have vk:Legal (fun i=>z.restrict b.L (s i).mu):=by
  refine legal_fun fun _ _ h=>(z.legal_restrict.map (legal_auto b.L).plot).app ?_
  exact Lift.plot_map₂ _ (Lift.plot_map Stamp.t (leg.map h))
    (Lift.plot_map Band.ell (Lift.plot_map Stamp.toBand (leg.map h)))
 have vf:Legal (fun i=>z.ev (s i) x):=
  legal_fun fun _ _ h=>(z.legal_ev.map (leg.map h)).app (legal_auto x).plot
 have vg:Legal (fun i=>b.paper.ev (s i) x):=
  legal_fun fun _ _ h=>(b.paper.legal_ev.map (leg.map h)).app (legal_auto x).plot
 have inj:=(b.fx (b.slim hx)).pi_inj (K:=fun i=>z.restrict b.L (s i).mu) (f' :=fun i=>b.paper.ev (s i) x)
  (y:=va) (y' :=vb) (k:=vk) (g:=vf) (g' :=vg)
  (fun i {_ _} m=>(b.fx (b.slim (live i).mu)).lower_iff ((b.sends_ev (live i) hx).sends m))
  (z.ev_pi_inj (b.width hx) leg raw apart d.le)
  (by
    rw [Sub.dim_pi (fun i=>z.restrict b.L (s i).mu) va vk,b.syncL.dim_restrict (b.width hx),factor]
    exact congrArg Scale.sum <| funext fun i=>b.syncL.dim_restrict (raw i).mu)
 refine (inj.bijective ?_).2
 apply le_of_eq
 exact (dim_pi _ vb).trans ((congrArg Scale.sum <| funext fun i=>
  b.dim_slim (b.slim (live i).mu)).trans
    ((factor _).symm.trans (b.dim_slim (b.slim hx)).symm))
set_option synthInstance.maxSize 2048 in
theorem band {s t x} (hs:b.paper.Live s) (ht:t≤ s) (hx:b.paper.Width x):
  (b.paper.res s t).comp (b.paper.ev s x)=b.paper.ev t x:=
 ((b.sends_res hs ht).comp (b.sends_ev hs hx)).eq (b.sends_ev (hs.mono ht) hx)
  (z.res_ev hs ht (b.width hx))
set_option synthInstance.maxSize 2048 in
theorem swing {s x y} (hs:b.paper.Live s) (hx:b.paper.Width x)
  (hy:b.paper.Width y) (h:x≤y):
  (b.paper.ev s y).comp (b.paper.vx x y 1)=b.paper.ev s x:=by
 have j:=hx.pass hy (AlmostLE.of_le h)
 apply ((b.sends_ev hs hy).comp (b.sends_vx j)).eq (b.sends_ev hs hx)
 exact (z.ev_vx hs (b.pass j)).trans ((congrArg (fun f=>f.comp (z.ev s x)) (z.ver_one hs)).trans (Hom.id_comp _))
set_option synthInstance.maxSize 2048 in
instance cold:ColdPage b.paper where
 ev_self hs:=(b.sends_ev hs hs.mu).self (z.ev_self hs)
 ev_pi_dim_mass hx:=b.paper.cold_balance b.paper.dim_V_mass b.band b.swing b.evap hx
 br_one hs:=(b.sends_br hs (show b.paper.CheapB 1 by unfold Params.CheapB;rw [b.paper.priceB_one];exact b.paper.d.mod_zero)).self (z.br_one hs)
 br_add hs a d:=(b.sends_br hs (a.add d)).eq ((b.sends_br hs a).add (b.sends_br hs d))
  (z.br_add hs (b.cheapB a) (b.cheapB d))
 br_mul hs a d:=(b.sends_br hs (a.mul d)).eq ((b.sends_br hs a).comp (b.sends_br hs d))
  (z.br_mul hs (b.cheapB a) (b.cheapB d))
 br_full hs a f:=(b.sends_br hs a).auto (z.br_full hs (b.cheapB a) f).1
 ev_vx hs j:=((b.sends_ev hs j.right).comp (b.sends_vx j)).eq
  ((b.sends_br hs ((b.paper.cheapB_vert _).mpr j.cheap)).comp (b.sends_ev hs j.left))
  (z.ev_vx hs (b.pass j))
 res_ev:=b.band
 res_br hs ht a:=((b.sends_res hs ht).comp (b.sends_br hs a)).eq
  ((b.sends_br (hs.mono ht) a).comp (b.sends_res hs ht))
  (z.res_br hs ht (b.cheapB a))
 rad_on hs:=fan (z.rad_on hs) (b.sends_rad hs) (b.paper.legal_rad.app (legal_auto _))
 rad_rank_mass hs c:=((b.fx (b.slim hs.mu)).shade (z.rad_on hs) (b.sends_rad hs)
  c.2.1).trans (by rw [(b.syncU.cold hs).tight c,(b.syncL.cold hs).tight c,←sub_mul];rfl)
 res_rad hs ht a:=((b.sends_res hs ht).comp (b.sends_rad hs a)).eq
  ((b.sends_rad (hs.mono ht) a).comp (b.sends_res hs ht)) (z.res_rad hs ht a)
 rad_br hs d a:=((b.sends_rad hs a).comp (b.sends_br hs d)).eq
  ((b.sends_br hs d).comp (b.sends_rad hs a)) (z.rad_br hs (b.cheapB d) a)
end Span
end OAI.NumberTheory.RankCircuits.Square
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square
open NSA Growth HX
open ScaleSeq
open HX.Obj
namespace Span
variable {z:Plates true} [Rooted z] (b:Span z)
variable {s p m} (hs:z.Live s) (hp:z.Has p) (hm:b.paper.Valid m)
include hs hp hm
set_option synthInstance.maxSize 2048 in
theorem rollY (d):
  (b.ry s p m).down ((z.Y s p m).rollIm d)=(b.paper.Y s p m).rollIm d:=
 (b.fy hs hp m).roll_down
  ((b.syncU.free_knot hs hp m).inf_rollIm (z.free_Y_mass hs hp (b.valid hm)) d)
set_option synthInstance.maxSize 2048 in
theorem sends_pow (e):
  Sends (b.ry s p m) (b.ry s p m) (z.powY s p m e) (b.paper.powY s p m e):=
 b.sends_fly hs hp hm hm (z.flies_pow ..)
variable {e:(NSA.fixed ℕ)} {d:z.G.R}
set_option synthInstance.maxSize 2048 in
theorem strict_pow (k:d<z.B) (i:(z.Y s p m).rollIm d≤(z.powY s p m e).range):
  (b.paper.powY s p m e).range=(b.ry s p m).down (z.powY s p m e).range:=by
 have f:=b.sends_pow hs hp hm e
 have r:=b.fy hs hp m
 have a:=z.free_Y_mass hs hp (b.valid hm)
 have u:=b.syncU.free_knot hs hp m
 exact f.range_down r r <| Hom.saturation a a u u k i (f.high r r)
set_option synthInstance.maxSize 2048 in
theorem pow_down (he:z.Seat e):
  (b.paper.powY s p m e).range=(b.ry s p m).down (z.powY s p m e).range:=
 b.strict_pow hs hp hm (half_lt_self z.B_pos) (z.pow_half hs hp (b.valid hm) he)
set_option synthInstance.maxSize 2048 in
theorem into_roll (i:(z.powY s p m e).range≤(z.Y s p m).rollIm d):
  (b.paper.powY s p m e).range≤(b.paper.Y s p m).rollIm d:=by
 erw [(b.sends_pow hs hp hm e).range (b.fy hs hp m),←b.rollY hs hp hm]
 exact down_mono _ ((Hom.image_le_range ..).trans i)
set_option synthInstance.maxSize 2048 in
theorem suffix (i:(z.Y s p m).rollIm d≤(z.powY s p m e).range):
   (b.paper.Y s p m).rollIm d≤(b.paper.powY s p m e).range:=by
 rcases lt_or_ge d z.B with k|k
 · erw [b.strict_pow hs hp hm k i,←b.rollY hs hp hm]
   exact down_mono _ i
 letI:b.paper.H.Rolls:=show z.H.Rolls from inferInstance
 have j:(b.paper.Y s p m).rollIm d≤(b.paper.Y s p m).rollIm z.B:=
   rollIm_anti (b.paper.Y s p m) k
 refine j.trans ?_
 erw [(b.short_free hs hp hm).kill]
 exact bot_le
end Span
end OAI.NumberTheory.RankCircuits.Square
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square
open NSA Growth HX
open ScaleSeq
open HX.Obj
namespace Span
variable {z:Plates true} [Rooted z] (b:Span z)
set_option synthInstance.maxSize 2048 in
instance ember:HotPage b.paper where
 free_Y_mass hs hp hm:=b.short_free hs hp hm
 resY_self hs hp hm:=(b.sends_resY hs hp le_rfl hm).self (z.resY_self hs hp (b.valid hm))
 resY_comp hs ht hp hm hu:=
  ((b.sends_resY (hs.mono ht) hp hu hm).comp (b.sends_resY hs hp ht hm)).eq
   (b.sends_resY hs hp (hu.trans ht) hm) (z.resY_comp hs ht hp (b.valid hm) hu)
 resY_surj_canon hs ht hp:=(b.sends_resY hs hp ht b.paper.valid_canon).surj
  (b.fy hs hp _) (b.fy (hs.mono ht) hp _) (b.syncU.res_canon hs hp ht)
 resY_surj_thick hs ht hp hm thick:=by
  obtain ⟨i,j⟩:=HB.subset.mp ((Slot.le_def ..).mp ht).1
  exact (b.sends_resY hs hp ht hm).surj (b.fy hs hp _) (b.fy (hs.mono ht) hp _)
   ((b.syncU.hot hs hp (b.valid hm)).image ⟨i,j,thick⟩)
 resY_ey hs ht hp hx:=((b.sends_resY hs hp ht b.paper.valid_canon).comp
  (b.sends_ey hs hp hx)).eq (b.sends_ey (hs.mono ht) hp hx) (z.resY_ey hs ht hp (b.width hx))
 radY_on hs hp hm:=fan (z.radY_on hs hp (b.valid hm)) (b.sends_radY hs hp hm)
  (((b.paper.legal_radY.app (legal_auto _)).app (legal_auto _)).app (legal_auto _))
 resY_radY hs ht hp hm a:=((b.sends_resY hs hp ht hm).comp (b.sends_radY hs hp hm a)).eq
  ((b.sends_radY (hs.mono ht) hp hm a).comp (b.sends_resY hs hp ht hm))
  (z.resY_radY hs ht hp (b.valid hm) a)
 radY_rank_mass hs hp hm c:=((b.fy hs hp _).shade (z.radY_on hs hp (b.valid hm))
  (b.sends_radY hs hp hm) c.2.1).trans (by
   rw [(b.syncU.hot hs hp (b.valid hm)).tight c,(b.syncL.hot hs hp (b.valid hm)).tight c,
    ←sub_mul,←mul_sub,mul_assoc]
   rfl)
 ey_surj hs hp hx h:=(b.sends_ey hs hp hx).surj (b.ff (b.slim hx) hp) (b.fy hs hp _)
  (b.syncU.ey_eq hs hp (b.width hx) (b.near_le h))
 ey_vy hs hp j:=((b.sends_ey hs hp j.right).comp (b.sends_vy hp j)).eq
  ((b.sends_fly hs hp b.paper.valid_canon b.paper.valid_canon
   ((b.pass j).ok.flies ..)).comp (b.sends_ey hs hp j.left))
  (z.ey_vy hs hp (b.pass j))
 fly_one hs hp hm:=(b.sends_fly hs hp hm hm (z.sub_refl ..)).self
  (z.fly_one hs hp (b.valid hm))
 fly_add hs hp hm hn a d:=(b.sends_fly hs hp hm hn (z.flies_add a d)).eq
  ((b.sends_fly hs hp hm hn a).add (b.sends_fly hs hp hm hn d))
  (z.fly_add hs hp (b.valid hm) (b.valid hn) a d)
 fly_mul hs hp hm hn ho a d:=(b.sends_fly hs hp hm ho (z.flies_mul a d)).eq
  ((b.sends_fly hs hp hn ho a).comp (b.sends_fly hs hp hm hn d))
  (z.fly_mul hs hp (b.valid hm) (b.valid hn) (b.valid ho) a d)
 resY_fly hs ht hp hm hn a:=((b.sends_resY hs hp ht hn).comp (b.sends_fly hs hp hm hn a)).eq
  ((b.sends_fly (hs.mono ht) hp hm hn (z.flies_res hs ht a)).comp (b.sends_resY hs hp ht hm))
  (z.resY_fly hs ht hp (b.valid hm) (b.valid hn) a)
 radY_fly hs hp hm hn f a:=((b.sends_radY hs hp hn a).comp (b.sends_fly hs hp hm hn f)).eq
  ((b.sends_fly hs hp hm hn f).comp (b.sends_radY hs hp hm a))
  (z.radY_fly hs hp (b.valid hm) (b.valid hn) f a)
 fly_mask_le hs hp hm U f:=(b.sends_fly hs hp hm hm (z.flies_mask _ _ _ f)).central
  (fun D=>z.fly_mask_le hs hp (b.valid hm) D f) U
 Y_off {s} h p m:=by
  change ¬z.Live s at h
  change (b.yTab s p m).1=_
  rw [yTab,ite_eq_right h]
 powY_range_le hs hp hm k i:=b.into_roll hs hp hm
  (z.powY_range_le hs hp (b.valid hm) k (b.near_le i))
 le_powY_range hs hp hm k i:=b.suffix hs hp hm
  (z.le_powY_range hs hp (b.valid hm) k (b.near_le i))
 cost_canon hs hp:=b.cost_zero hs hp
 cost_twist_mass hs hp hm he:=b.twist_rate hs hp hm he
 dim_changeY_mass hs hp hm hn j:=by
  rw [←b.invoice hs hp hm hn j,(b.short_free hs hp hn).dim]
  exact (sub_sub_cancel ..).symm
end Span
end OAI.NumberTheory.RankCircuits.Square
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square
open NSA Growth HX
open ScaleSeq
open HX.Obj
namespace Span
variable {z:Plates true} [Rooted z] (b:Span z)
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 980000 in
theorem scope {s p x} (hs:z.Live s) (hp:z.Has p) (hx:b.paper.Wide x):
  (b.paper.ey₂ s p x).Surjective∧
   (b.paper.ey₂ s p x).ker.zone=z.red₂ p (b.paper.ev s x).ker.zone:=by
 have w:=b.wide hx
 have i:=b.slim hx.width
 have k:=b.af₂ i hp
 have a:=b.ax i
 have f:=b.sends_ey₂ hs hp hx.width
 have v:=b.fy₂ hs hp
 refine ⟨f.surj k.frames v (b.syncU.ey₂_eq hs hp w),?_⟩
 have j:b.paper.Live s:=hs
 erw [f.ker k.frames v (by rw [b.syncL.ey₂_eq hs hp w];exact inf_le_right),
  (b.sends_ev hs hx.width).ker a.frames (b.fx (b.slim j.mu))
   (by rw [b.syncL.ev_eq hs w.width (AlmostLE.of_le (hs.lt.le.trans w.2))];exact inf_le_right)]
 refine (k.down_zone _).trans (Eq.symm ?_)
 refine (congrArg (z.red₂ p) (a.down_zone _)).trans ?_
 have h {U} (u:Sync z U):
   z.red₂ p ((z.restrict U x).zone⊓(z.ev s x).ker.zone)=
    (z.bind₂ U p x).zone⊓(z.ey₂ s p x).ker.zone:=by
  rw [←Sub.zone_inf,←Sub.zone_inf,(u.kernel_eye hs hp w).1,z.zone_onDouble]
 exact red_hem z.Q.toQBar hp a.lo k.lo rfl (h b.syncL) (h b.syncU)
set_option synthInstance.maxSize 2048 in
instance spout:TrayPage b.paper where
 free_Y₂_mass hs hp:=b.double_free hs hp
 ey₂_wide hs hp hx:=b.scope hs hp hx
 roll_le_tray hs hp _ m:=(b.wraps hs hp _ m).swells
 pour_surj hs hp _ m:=(b.wraps hs hp _ m).onto
 pour_ker hs hp _ m:=(b.wraps hs hp _ m).ker
 tray_unwind hs hp hq:=b.loose hs hp hq
 tray_dim_mass hs hp hq hm:=b.basin_dim hs hp hq hm
 pour_sub hs hp hq hm hn j:=b.spills hs hp hq hm hn j
 ey₂_vy₂ hs hp j:=((b.sends_ey₂ hs hp j.right).comp (b.sends_vy₂ hp j)).eq
  ((b.sends_ver₂ hs hp j.ok).comp (b.sends_ey₂ hs hp j.left)) (z.ey₂_vy₂ hs hp (b.pass j))
 res₂_ey₂ hs ht hp hx:=((b.sends_res₂ hs hp ht).comp (b.sends_ey₂ hs hp hx)).eq
  (b.sends_ey₂ (hs.mono ht) hp hx) (z.res₂_ey₂ hs ht hp (b.width hx))
 pour_res hs ht hp hq hm:=(b.port hs hp hq hm).mount (b.port (hs.mono ht) hp hq hm)
  (b.sends_res₂ hs hp ht) (b.sends_resY hs hp ht hm)
  (z.pour_res hs ht hp (b.seat hq) (b.valid hm))
 pour_ver hs hp hq hm hn a f:=(b.port hs hp hq hm).mount (b.port hs hp hq hn)
  (b.sends_ver₂ hs hp a) (b.sends_fly hs hp hm hn f)
  (z.pour_ver hs hp (b.seat hq) (b.valid hm) (b.valid hn) a f)
 pour_ey hs hp hq hx:=(b.slice (b.slim hx) hp).2.mount
  (b.port hs hp hq b.paper.valid_canon)
  ((b.sends_ver₂ hs hp (z.ok_powMat ..)).comp (b.sends_ey₂ hs hp hx))
  (b.sends_ey hs hp hx)
  (z.pour_ey hs hp (b.seat hq) (b.width hx))
 pour_more {s p q r m} hs hp hq hr hm h:=by
  have a:z.OK (z.powMat z.q ((r:(NSA.fixed ℤ))-q)):=by
   rw [rebase_nat_sub h]
   exact z.ok_powMat ..
  exact (b.port hs hp hq hm).mount (b.port hs hp hr hm)
   (b.sends_ver₂ hs hp a) (Sends.id (b.fy hs hp m).toPartial)
   (z.pour_more hs hp (b.seat hq) (b.seat hr) (b.valid hm) h)
end Span
end OAI.NumberTheory.RankCircuits.Square
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square
open NSA Growth HX
open ScaleSeq
open HX.Obj
namespace Span
variable {z:Plates true} [Rooted z] (b:Span z)
variable {p x a} (hp:b.paper.Has p) (hx:b.paper.Width x)
 (ha:b.paper.Width a) (ax:(OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE (b.paper.sharp.v) (a) (x)))
include hp hx ha ax
set_option synthInstance.maxSize 2048 in
theorem cut_vy:(b.paper.cut p x a).comp (b.paper.vy p a x 1)=Hom.id _:=
 ((b.sends_cut hp hx ha ax).comp (b.sends_vy hp (ha.pass hx ax))).self
  (z.cut_vy hp (b.width ha) (b.width hx) (b.near_le ax))
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 390000 in
theorem cut_comp {w} (hw:b.paper.Width w) (xw:(OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE (b.paper.sharp.v) (x) (w))):
  (b.paper.cut p x a).comp (b.paper.cut p w x)=b.paper.cut p w a:=
 by
  have u:=b.sends_cut hp hx ha ax
  have v:=b.sends_cut hp hw hx xw
  have t:=b.sends_cut hp hw ha (AlmostLE.trans ax xw)
  have e:=z.cut_comp hp (b.width ha) (b.width hx) (b.width hw) (b.near_le ax) (b.near_le xw)
  exact (u.comp v).eq t e
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 390000 in
theorem down_read (s:Slot) (d):
  ((b.paper.arc p a s.a s.b).comp (b.paper.cut p x a)).preimage
    ((b.paper.Vy a p).rollIm d)=
   (b.rf x p).down (((z.arc p a s.a s.b).comp (z.cut p x a)).preimage
    ((z.Vy a p).rollIm d)):=by
 have f:=b.ff (b.slim ha) hp
 erw [Hom.preimage_comp,Hom.preimage_comp,
  ←f.roll_down ((b.syncU.free_bind hp (b.width ha)).inf_rollIm (z.free_Vy_dim hp _) _),
  (b.sends_arc hp ha s.a_pos s.b).pre_projector
   ((z.arc_on hp (b.width ha) s.a_pos).proj s.b),
  (b.sends_cut hp hx ha ax).preimage (b.ff (b.slim hx) hp) f
   (b.syncL.cut hp (b.width ha) (b.width hx) (b.near_le ax))]
 erw [Hom.image_rollIm]
 exact Sub.roll_le_rollIm ..
variable {s h} (hs:b.paper.Live s) (hh:b.paper.G.Mod h)
include hs hh
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 390000 in
theorem suffix_rolls (g:(OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE (b.paper.sharp.v) (s.t*p.log+h*s.b) (a))):
  ((b.paper.arc p a s.a s.b).comp (b.paper.cut p x a)).preimage
    ((b.paper.Vy a p).rollIm (b.paper.G.res h))≤
   (b.paper.ey s p x).preimage ((b.paper.Y s p .canon).rollIm (b.paper.G.res h)):=by
 erw [b.down_read hp hx ha ax, ←b.rollY hs hp b.paper.valid_canon]
 exact (down_mono _ (z.prefix_le_ey hs hp (b.width hx) (b.width ha) (b.near_le ax) hh
  (b.near_le g))).trans ((b.sends_ey hs hp hx).down_pre _)
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 850000 in
private theorem atWidth80 {e:(NSA.fixed ℕ)} (he:(OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostEq (b.paper.sharp.v) (a) (b.paper.fare p e)))
  (g:(OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE (b.paper.sharp.v) (a+h*s.b) (s.t*p.log)))
  (w:fixed ℝ) (hw:b.paper.Width w) (aw:OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE b.paper.sharp.v a w)
  (le:s.t*p.log≤w):
  (b.paper.ey s p w).preimage
   ((b.paper.powY s p .canon e).range⊔
    (b.paper.Y s p .canon).rollIm (z.G.res h))=
   ((b.paper.arc p a s.a s.b).comp (b.paper.cut p w a)).preimage
    ((b.paper.Vy a p).rollIm (z.G.res h)):=by
 have seat:b.paper.Seat e:=by
  have m:b.paper.d.Mod (a-b.paper.fare p e):=by
   exact Grow.of_abs_le (Much.abs_lt he).le
  have mf:=ha.2.sub m
  rw [sub_sub_cancel,b.paper.fare_eq] at mf
  have inv:b.paper.d.Mod (p.log⁻¹):=by
   apply Grow.trans _ (b.paper.d.mod_one.add b.paper.d.mod_one)
   apply Grow.of_abs_le
   rw [abs_of_pos (inv_pos.mpr p.log_pos),abs_of_pos (by positivity:(0:(NSA.fixed ℝ))<1+1)]
   rw [inv_le_iff_one_le_mul₀ p.log_pos]
   linarith [p.log_bounds.1]
  have g₀:=mf.mul inv
  rw [mul_assoc,mul_inv_cancel₀ p.log_pos.ne',mul_one] at g₀
  exact g₀
 have k:=b.fy hs hp .canon
 have split:=k.down_sup (b.syncU.prefix_split hs hp (b.width ha) (b.near_eq he) hh (b.near_le g))
 have a₀:=b.pow_down hs hp b.paper.valid_canon (b.seat seat)
 have a₁:=b.rollY hs hp b.paper.valid_canon (z.G.res h)
 have a₂:=(congrArg₂ (· ⊔ ·) a₀ a₁.symm).trans split.symm
 have a₃:=(b.sends_ey hs hp hw).preimage (b.ff (b.slim hw) hp) k
   (b.syncL.ey_eq hs hp (b.width hw) (AlmostLE.of_le le))
   ((z.powY s p .canon e).range⊔(z.Y s p .canon).rollIm (z.G.res h))
 have a₄:=z.ey_prefix_eq hs hp (b.width hw) (b.width ha) (b.near_le aw) (b.near_eq he) hh (b.near_le g)
 have a₅:=b.down_read hp hw ha aw s (z.G.res h)
 exact (congrArg (b.paper.ey s p w).preimage a₂).trans (a₃.trans
  ((congrArg (b.rf w p).down a₄).trans a₅.symm))
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 460000 in
theorem full_read {e:(NSA.fixed ℕ)} (he:(OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostEq (b.paper.sharp.v) (a) (b.paper.fare p e)))
  (g:(OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE (b.paper.sharp.v) (a+h*s.b) (s.t*p.log))):
  (b.paper.ey s p x).preimage
    ((b.paper.powY s p .canon e).range⊔
     (b.paper.Y s p .canon).rollIm (z.G.res h))=
    ((b.paper.arc p a s.a s.b).comp (b.paper.cut p x a)).preimage
     ((b.paper.Vy a p).rollIm (z.G.res h)):=by
 let w:=max x (s.t*p.log)
 have hw:b.paper.Width w:=
  ⟨hx.1.trans (le_max_left ..),hx.2.max (hs.mod.2.2.mul ((b.paper.on_p p hp).mono b.paper.gaps_d.1.le))⟩
 have xw:(OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE (b.paper.sharp.v) (x) (w)):=AlmostLE.of_le (le_max_left ..)
 have aw:=AlmostLE.trans ax xw
 have ex:(b.paper.ey s p w).comp (b.paper.vy p x w 1)=b.paper.ey s p x:=by
  have m:=b.paper.ey_vy hs hp (hx.pass hw xw)
  have n:=b.paper.verY_one hs hp b.paper.valid_canon
  exact m.trans ((congrArg (fun f=>f.comp (b.paper.ey s p x)) n).trans (Hom.id_comp _))
 have cx:(b.paper.cut p w a).comp (b.paper.vy p x w 1)=b.paper.cut p x a:=by
  have c:=b.cut_comp hp hx ha ax hw xw
  have v:=b.cut_vy hp hw hx xw
  rw [←c,Hom.comp_assoc,v,Hom.comp_id]
 rw [←ex, ←cx,←Hom.comp_assoc,Hom.preimage_comp,Hom.preimage_comp]
 congr 1
 exact b.atWidth80 hp hx ha ax hs hh he g w hw aw (le_max_right ..)
end Span
end OAI.NumberTheory.RankCircuits.Square
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square
open NSA Growth HX
open ScaleSeq
open HX.Obj
namespace Span
variable {z:Plates true} [Rooted z] (b:Span z)
variable {s p} (hs:z.Live s) (hp:z.Has p)
include hs hp
set_option synthInstance.maxSize 2048 in
theorem raise {m n a} (hm:b.paper.Valid m) (hn:b.paper.Valid n)
   (h:z.Flies s p m n a):
   ∃e:(NSA.fixed ℕ),b.paper.Seat e∧z.Sky s p (z.vertical p (z.powMat p e)*a):=
 ⟨_,b.paper.seat_liftBill hs hp hm hn,z.climb hs hp h⟩
set_option synthInstance.maxSize 2048 in
theorem sends_air {a} (k:z.Sky s p a):
   ∃f,Sends (b.ry₂ s p) (b.ry₂ s p) (z.air.fly₂ s p a) f:=
 ⟨_,etch_spec (P:=True)
   (h:=fun _=>Preserves.between (b.fy₂ hs hp) (b.fy₂ hs hp) (k.keeps b.syncL) (k.keeps b.syncU))
   trivial⟩
set_option synthInstance.maxSize 2048 in
theorem pour_air {a f} (k:z.Sky s p a)
  (i:Sends (b.ry₂ s p) (b.ry₂ s p) (z.air.fly₂ s p a) f)
  {q m n} (hq:b.paper.Seat q) (hm:b.paper.Valid m) (hn:b.paper.Valid n)
  (g:z.Flies s p m n a):
  Mounts f (b.paper.fly s p m n a) (b.paper.pour s p q m) (b.paper.pour s p q n):=
 (b.port hs hp hq hm).mount (b.port hs hp hq hn)
  i (b.sends_fly hs hp hm hn g)
  (z.breeze.pour_fly hs hp (b.seat hq) (b.valid hm) (b.valid hn) k.flies g)
variable {t} (ht:t≤ s)
include ht
set_option synthInstance.maxSize 2048 in
theorem coast (m):
  (b.paper.edge s t p m).dim=
   z.B*(b.amount*z.G.res s.mu-b.amount*z.G.res t.mu):=by
 have surj:=(b.sends_res₂ hs hp ht).surj (b.fy₂ hs hp) (b.fy₂ (hs.mono ht) hp)
  (b.syncU.res₂ hs hp ht)
 have w:=b.double_free hs hp
 refine ((b.wraps hs hp 0 m).free_drip w (U:=(b.paper.res₂ s t p).ker) ?_).dim
 rw [←top_inf_eq (b.paper.res₂ s t p).ker]
 refine Sub.Free.kernel w _ ?_
 rw [Hom.image_top]
 have e:(b.paper.res₂ s t p).range= ⊤ :=surj.range
 rw [e]
 exact b.double_free (hs.mono ht) hp
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 470000 in
theorem edge_air {m n a} (hm:b.paper.Valid m) (hn:b.paper.Valid n)
  (h:z.Flies s p m n a) (k:z.Sky s p a):
  (b.paper.fly s p m n a).image (b.paper.edge s t p m)≤b.paper.edge s t p n:=by
 obtain ⟨f,i⟩:=b.sends_air hs hp k
 obtain ⟨g,j⟩:=b.sends_air (hs.mono ht) hp (z.sky_res hs hp k ht)
 apply (b.pour_air hs hp k i b.paper.zero_seat hm hn h).drip_le
 have r:=b.sends_res₂ hs hp ht
 refine Hom.image_le.mpr ?_
 intro _ x u
 apply Hom.mem_preimage.mpr
 apply Hom.mem_ker.mpr
 erw [←Hom.comp_apply,
  (r.comp i).eq (j.comp r) (z.breeze.fly₂_res hs hp ht k.flies),
  Hom.comp_apply,Hom.mem_ker.mp u,Hom.apply_zero]
set_option synthInstance.maxSize 2048 in
theorem edge_all {m n a} (hm:b.paper.Valid m) (hn:b.paper.Valid n)
  (h:b.paper.Flies s p m n a):
  (b.paper.fly s p m n a).image (b.paper.edge s t p m)≤b.paper.edge s t p n:=by
 obtain ⟨e,w,k⟩:=b.raise hs hp hm hn h
 have hv:=hn.twist w
 have f:=b.paper.flies_twist s p n e
 have inj:=(b.paper.verY_twist hs hp hn hv).1
 have i:(b.paper.verY s p n (n.twist e) (b.paper.powMat p e)).image (b.paper.edge s t p n)=
   b.paper.edge s t p (n.twist e):=by
  refine Sub.eq_of_le_of_dim_ge (b.edge_air hs hp ht hn hv f (z.sky_pow hs hp e)) ?_
  rw [inj.dim_image,b.coast hs hp ht,b.coast hs hp ht]
  exact le_rfl
 erw [←inj.preimage_image (b.paper.edge s t p n),i,←Hom.image_le,
  ←Hom.image_comp,Plates.verY,←b.paper.fly_mul hs hp hm hn hv f h]
 exact b.edge_air hs hp ht hm hv (b.paper.flies_mul f h) k
set_option synthInstance.maxSize 2048 in
omit hs hp ht in
instance tide:EdgePage b.paper where
 fly_edge_cleared hs ht hp hm hn h _:=b.edge_all hs hp ht hm hn h
end Span
end OAI.NumberTheory.RankCircuits.Square
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square
open NSA Growth HX
open ScaleSeq
open HX.Obj
namespace Span
variable {z:Plates true} [Rooted z] (b:Span z)
private theorem feeIneq80 {G:Scale} (B A D x:G.R) (h:0≤D)
  (j:2*B*A≤x) (k:D≤2*B*A):
  -x≤D-3*B/2*A∧D-3*B/2*A≤x:=by
 constructor<;>linarith only [h,j,k]
set_option synthInstance.maxSize 2048 in
theorem fee_bound (s p m): |b.paper.cost s p m| ≤b.amount*z.B^2:=by
 by_cases h:z.Live s∧z.Has p
 · obtain ⟨hs,hp⟩:=h
   have d:(b.paper.Y₂ s p).dim≤b.amount*z.B^2:=by
    refine (b.double_free hs hp).dim.trans_le ?_
    change (2*z.B)*(b.amount*z.G.res s.mu)≤b.amount*z.B^2
    rw [mul_left_comm _ b.amount]
    have hμ:z.G.Mod s.mu:=hs.mu.2.mono (depth80 z)
    have hbar:z.G.Mod z.bar:=barMod80 z
    have htwo:z.G.Mod (2:(NSA.fixed ℝ)):=by simpa only [one_add_one_eq_two] using z.G.mod_one.add z.G.mod_one
    have small:2*z.G.res s.mu≤z.B:=by
     rw [←Scale.res_ofNat (G:=z.G) 2, ←Scale.res_mul htwo hμ]
     exact (Scale.res_le_iff (htwo.mul hμ) hbar).mpr (by
      apply AlmostLE.of_le
      rw [two_mul]
      exact barBound80 z (hs.mu.2.add hs.mu.2))
    apply mul_le_mul_of_nonneg_left _ b.amount_nonneg
    calc
     (2*z.B)*z.G.res s.mu=z.B*(2*z.G.res s.mu):=by ring
     _≤z.B^2:=by simpa only [pow_two] using mul_le_mul_of_nonneg_left small z.B_pos.le
   have i:=(b.paper.tray s p 0 m).dim_le
   rw [b.ledger hs hp,abs_le]
   have j:(2*z.B)*(b.amount*z.G.res s.mu)≤b.amount*z.B^2:=
    (b.double_free hs hp).dim.symm.trans_le d
   have k:(show z.G.R from (b.paper.tray s p 0 m).dim)≤(2*z.B)*(b.amount*z.G.res s.mu):=
    i.trans_eq (b.double_free hs hp).dim
   exact feeIneq80 z.B (b.amount*z.G.res s.mu) (b.paper.tray s p 0 m).dim
    (b.amount*z.B^2) (b.paper.tray s p 0 m).dim_nonneg j k
 · change |b.flood s p m| ≤_
   rw [flood,ite_eq_right h,abs_zero]
   exact mul_nonneg b.amount_nonneg (sq_nonneg _)
set_option synthInstance.maxSize 2048 in
private theorem onto_zero {G:Scale} {κ:Sig G} {C:HX G κ}
  {X Y:C.Obj} (f:(HX.Hom (X) (Y))) (e:Y.dim=0):f.Surjective:=
 Hom.surjective_iff_dim_le_rank.mpr (e.trans_le f.range.dim_nonneg)
set_option synthInstance.maxSize 2048 in
theorem total:Total b.paper where
 ey₂_all s p:=by
  by_cases h:z.Live s∧z.Has p
  · exact (b.scope h.1 h.2 b.paper.wide_floor).1
  · apply onto_zero
    change (b.hot₂ s p).dim=0
    rw [hot₂,y₂Tab,ite_eq_right h]
    exact dim_empty
 pour_all {s} hs p m:=by
  by_cases h:z.Has p
  · exact (b.wraps hs h 0 m).onto
  · apply onto_zero
    change z.Live s at hs
    change (b.hot s p m).dim=0
    rw [hot,yTab,ite_eq_left hs,ite_eq_right h]
    exact dim_empty
 lo_all s t p:=by
  by_cases h:z.Wraps s t p
  · obtain ⟨k,i⟩:=h
    exact (b.sends_lo ⟨k,i⟩).surj (b.fy i.low i.has _) (b.fl i) rfl
  · apply onto_zero
    change (b.lens s t p).dim=0
    rw [lens,lensTab,ite_eq_right h]
    exact dim_empty
 cost_all:=b.fee_bound
end Span
end OAI.NumberTheory.RankCircuits.Square
end
end
end
