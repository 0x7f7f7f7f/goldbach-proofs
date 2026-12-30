import Conjectures.CenterManuscripts.HilbertRationalRankAlgorithm.P087
import Conjectures.CenterManuscripts.HilbertRationalRankAlgorithm.P088
/- SPDX-License-Identifier: Apache-2.0
Modified for this proof from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2,
CGandGameEngineLearner/goldbach-proofs@e1d01966a06688ad52742408695dc1c57c922722
and cadamcat/tate-shafarevich-finiteness-lean4@7f684fc5d47bc2c0db67b59a84d9485c237994bf.
https://www.apache.org/licenses/LICENSE-2.0 -/
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA.Pin21
open OAI.NumberTheory.RankCircuits.NSA
open OAI.NumberTheory.RankCircuits.Growth
namespace OAI.NumberTheory.RankCircuits.XTR.Lab
open NSA Growth Tally HX HX.Obj
variable {G:Scale} {κ:HX.Sig G} {C:HX G κ} {E:Lab C}
variable {p:G.R} {X X' Y Y' Z W:E.Ray}
namespace Bay
variable {F:Bay E p} {f:Curve G} (t:f.Tame p)
include t
lemma Cal.bendZ (h:X.Whole p) (c:F.Cal X):F.Cal (X.bend f):=by
 obtain ⟨_,_,g,x,_,_⟩:=t.gentle h h;rw [x];exact c.bend g
lemma Beam.bendZ (h:X.Whole p) (k:X'.Whole p) (b:F.Beam X X') :
  F.Beam (X.bend f) (X'.bend f.flip):=by
 obtain ⟨_,_,g,x,_,y⟩:=t.gentle h k;rw [x,y];exact b.bend g
lemma Span.bendZ (h:X.Whole p) (b:F.Span X):F.Span (X.bend f):=by
 obtain ⟨_,_,g,x,_,_⟩:=t.gentle h h;rw [x];exact b.bend g
end Bay
end OAI.NumberTheory.RankCircuits.XTR.Lab
end
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA
open Pin21
open OAI.NumberTheory.RankCircuits.Growth
open OAI.NumberTheory.RankCircuits.Tropic
open OAI.NumberTheory.RankCircuits.Tropic.Steps
namespace OAI.NumberTheory.RankCircuits.XTR.Lab
open NSA Growth Tally HX HX.Obj
variable {G:Scale} {κ:HX.Sig G} {C:HX G κ} {E:Lab C}
variable {p:G.R} {X X' Y Y' Z W:E.Ray}
namespace Ray
def high (p:G.R) (X:E.Ray) (i:(fixed ℤ)):=wall p (X.cut i)
def OppBits (p:G.R) (X X':E.Ray) :=
 ∀ i,IsCompl (X.high p i) (X'.high p (1-i))
def SplitBits (p:G.R) (Z X X':E.Ray) :=
 ∀ j i,Ports (Z.high p j) (X.high p i) (X'.high p (1-i))
lemma Opp.bits (o:Opp p X X') (x:X.Integral) (x':X'.Integral) :
  OppBits p X X':=by
 intro i
 have q :
    (X.cut i⊓X'.cut (1-i:(fixed ℤ))).dim +
     (1 - (X.cut i⊔X'.cut (1-i:(fixed ℤ))).dim) ≤
    (X+X').energy:=by
  (suffices q0:∀ (w:NSA.Obj.El E.Ω),Sub.dim ((X.val w).cut (hintCast i)⊓(X'.val w).cut (hintCast (1 - i)))+(dim (E.V w) - Sub.dim ((X.val w).cut (hintCast i)⊔(X'.val w).cut (hintCast (1 - i))))<=Flag.pair (X.val w+X'.val w) (X.val w+X'.val w) from (by have q1 := @id (∀ (w:NSA.Obj.El E.Ω),Sub.dim ((cut X (hintCast i)⊓cut X' (hintCast (1 - i))).val w)+(dim (E.V w) - Sub.dim ((cut X (hintCast i)⊔cut X' (hintCast (1 - i))).val w))<=Flag.pair ((X+X').val w) ((X+X').val w)) q0;exact Stat.le (@Stat.add G κ C E _ _ _ _ (@Cut.stat_dim G κ C E _) (@Stat.sub G κ C E _ _ _ _ (@stat_one G κ C E) (@Cut.stat_dim G κ C E _))) (@stat_energy G κ C E (X+X')) q1));intro w
  (suffices q0:∀ (x13:NSA.Obj.El (fixed ℝ)), ∀ (y:NSA.Obj.El (fixed ℝ)),(Scale.Mod G x13)->(Scale.Mod G y)->(@Eq (NSA.Obj.El (fixed ℝ)) (hintCast (hfloor x13)) x13)->(@Eq (NSA.Obj.El (fixed ℝ)) (hintCast (hfloor y)) y) -> @LE.le (NSA.Obj.El (fixed ℝ)) _ (@HAdd.hAdd (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@ite (NSA.Obj.El (fixed ℝ)) (@And (@LE.le (NSA.Obj.El (fixed ℝ)) _ (hintCast i) x13) (@LE.le (NSA.Obj.El (fixed ℝ)) _ (hintCast (1 - i)) y)) (@Classical.propDecidable (@And (@LE.le (NSA.Obj.El (fixed ℝ)) _ (hintCast i) x13) (@LE.le (NSA.Obj.El (fixed ℝ)) _ (hintCast (1 - i)) y))) 1 0) (@HSub.hSub (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ 1 (@ite (NSA.Obj.El (fixed ℝ)) (@Or (@LE.le (NSA.Obj.El (fixed ℝ)) _ (hintCast i) x13) (@LE.le (NSA.Obj.El (fixed ℝ)) _ (hintCast (1 - i)) y)) (@Classical.propDecidable (@Or (@LE.le (NSA.Obj.El (fixed ℝ)) _ (hintCast i) x13) (@LE.le (NSA.Obj.El (fixed ℝ)) _ (hintCast (1 - i)) y))) 1 0))) ((x13+y)*(x13+y)) from (by let q1:=stageOf (X.val w) (X'.val w);have q2 := @Stage.Eval.x G κ C (E.V w) (X.val w) (X'.val w) q1;have q3 := @Stage.Eval.y G κ C (E.V w) (X.val w) (X'.val w) q1;have q4:=Stage.Mark.inf (Stage.Eval.cut q2 (hintCast i)) (Stage.Eval.cut q3 (hintCast (1 - i)));have q5:=Stage.Val.add (Stage.Mark.dim q4) (@Stage.Val.sub G κ C _ _ _ q1 _ _ _ _ (@Stage.dim G κ C _ _ _ q1) (@Stage.Mark.dim G κ C _ _ _ q1 _ _ (@Stage.Mark.sup G κ C _ _ _ q1 _ _ _ _ (Stage.Eval.cut q2 (hintCast i)) (Stage.Eval.cut q3 (hintCast (1 - i))))));have q6:=Stage.Eval.pair (Stage.Eval.add q2 q3) (Stage.Eval.add q2 q3);have q7:=Stage.usingHyp _ (Stage.le q5 q6) (Stage.Two.hyp (stage_integral q3)) (x' w);have q8:=Stage.usingHyp _ q7 (Stage.Two.hyp (stage_integral q2)) (x w);exact Stage.finish _ q8 q0))
  intro a b _ _ ha hb
  rw [← ha,← hb]
  have hi:=Reel.zcut i (hfloor a)
  have hj:=Reel.zcut (1-i) (hfloor b)
  generalize ((hfloor a):fixed ℝ)=u,((hfloor b):fixed ℝ)=v at hi hj ⊢
  simp only [hintCast_sub,hintCast_one] at hj ⊢
  split_ifs with r s
  · have l:1<=u+v:=by linarith only [r.1,r.2]
    nlinarith only [l]
  · exact False.elim (s (.inl r.1))
  · linarith only [mul_self_nonneg (u+v)]
  · have l:u+v <= -1:=by rcases hi with a|a <;> rcases hj with b|b <;> grind
    nlinarith only [l]
 rw [high,high,isCompl_iff,disjoint_iff,codisjoint_iff, <- wall_inf, <- wall_sup,
  wall_eq_bot,wall_eq_top]
 have a:=(X.cut i⊓X'.cut (1-i:(fixed ℤ))).dim_nonneg
 have b:=(X.cut i⊔X'.cut (1-i:(fixed ℤ))).unit
 have z:=near_zero.mp o.cancel
 refine ⟨AlmostEq.ofTiny (z.of_bound a (by linarith only [q,b])), ?_⟩
 exact (AlmostEq.ofTiny (z.of_bound (sub_nonneg.mpr b)
  (by linarith only [q,a]))).symm.balance (by ring)
open Reel
lemma spin_iff (o:OppBits p X X') (j i:(fixed ℤ)) :
  Splits p (Z.bend (Reel.spin G j)) (X.bend (Reel.spin G i)) (X'.bend (Reel.spin G (1-i))) ↔
   Ports (Z.high p j) (X.high p i) (X'.high p (1-i)):=by
 have c:=o i
 unfold high at c ⊢
 rw [Splits,spin_pair,spin_pair,ports_iff c.disjoint]
 have a:=(wall_compl_dim c).mul_left (Grow.divBound (Grow.refl 1) (Grow.notSmall one_le_two))
 constructor
 · intro h;exact h.absorb a (by ring)
 · intro h;exact h.absorb a.symm (by ring)
lemma beam_bits {F:Bay E p} (b:F.Beam X X') (c:F.Cal Z)
  (x:X.Whole p) (x':X'.Whole p) (z:Z.Whole p) :
  SplitBits p Z X X':=by
 intro j i;rw [← spin_iff (b.opp.bits x.integral x'.integral),
  <- spin_flip x'.integral]
 exact (b.bendZ (spin_tame i) x x').splits (c.bendZ (spin_tame j) z)
lemma spinPairLeg {B:NSA.Obj.{0}} {f:B->(fixed ℤ)}
  (l:Legal f) (X Y:E.Ray) :
  Legal (λi=>(X.bend (Reel.spin G (f i))).pair Y) :=
 legal_fun λQ _ hi =>
  (Ray.legal_pair.map ((Ray.legal_bend.map (legal_auto X Q)).app
   (Reel.legal_spin.map (l.map hi)))).app (legal_auto Y Q)
lemma split_of_bits (o:OppBits p X X') (s:SplitBits p Z X X')
  (x:X.Whole p) (x':X'.Whole p) (z:Z.Whole p) :
  Splits p Z X X':=by
 obtain ⟨r,n,m,u,v⟩:=x.fits x'
 obtain ⟨a,n',m',b⟩:=z
 let R:Reel p:=⟨r,n,m⟩
 let Q:Reel p:=⟨a,n',m'⟩
 have sh:=R.short
 have sh':=Q.short
 rw [Splits,Q.pair b,Q.pair b]
 refine labEqCombo Q.short (spinPairLeg Q.legal_mark Z X) (spinPairLeg Q.legal_mark Z X') ?_
 intro j
 rw [pair_comm _ X,pair_comm _ X',R.pair u,R.pair v]
 rw [R.sum_back (λt=>(X'.bend (Reel.spin G t)).pair _)
  (spinPairLeg (f:=λt=>t) (legal_fun λ _ _ ht=>ht) X' _)]
 have:=G.small_hFinite R.Edge
 have:=Scale.count_slim G (HFinset.univ R.Edge)
 have l:Legal (λi=>1 - R.mark i) :=
  legal_fun λW _ hi=>Lift.plot_map₂ (λx y:ℤ=>x-y) (legal_auto 1 W)
   (R.legal_mark.map hi)
 refine labEqCombo R.short (spinPairLeg R.legal_mark X _) (spinPairLeg l X' _) ?_
 intro i
 exact ((spin_iff o _ _).mpr (s _ _)).eq
lemma le_high_of_near (x:X.Integral) (y:Y.Integral) (e:(OAI.NumberTheory.RankCircuits.XTR.Lab.Ray.Near p X Y)) (i:(fixed ℤ)) :
  X.high p i<=Y.high p i:=by
 have q:(X.cut i).leak (Y.cut i)<=X.d2 Y:=by
  (suffices q0:∀ (w:NSA.Obj.El E.Ω),Sub.leak ((X.val w).cut (hintCast i)) ((Y.val w).cut (hintCast i))<=Flag.d (X.val w) (Y.val w)^2 from (by have q1 := @Cut.stat_leak G κ C E (cut X (hintCast i)) (cut Y (hintCast i));have q2 := @id (∀ (w:NSA.Obj.El E.Ω),Sub.leak ((cut X (hintCast i)).val w) ((cut Y (hintCast i)).val w)<=Flag.d (X.val w) (Y.val w)^2) q0;exact Stat.le q1 (@stat_d2 G κ C E X Y) q2));intro w
  (suffices q0:∀ (x13:NSA.Obj.El (fixed ℝ)), ∀ (x14:NSA.Obj.El (fixed ℝ)),(Scale.Mod G x13)->(Scale.Mod G x14)->(@Eq (NSA.Obj.El (fixed ℝ)) (hintCast (hfloor x13)) x13)->(@Eq (NSA.Obj.El (fixed ℝ)) (hintCast (hfloor x14)) x14) -> @LE.le (NSA.Obj.El (fixed ℝ)) _ (@ite (NSA.Obj.El (fixed ℝ)) (@And (@LE.le (NSA.Obj.El (fixed ℝ)) _ (hintCast i) x13) (@Not (@LE.le (NSA.Obj.El (fixed ℝ)) _ (hintCast i) x14))) (@instDecidableAnd (@LE.le (NSA.Obj.El (fixed ℝ)) _ (hintCast i) x13) (@Not (@LE.le (NSA.Obj.El (fixed ℝ)) _ (hintCast i) x14)) (@Classical.propDecidable (@LE.le (NSA.Obj.El (fixed ℝ)) _ (hintCast i) x13)) (@instDecidableNot (@LE.le (NSA.Obj.El (fixed ℝ)) _ (hintCast i) x14) (@Classical.propDecidable (@LE.le (NSA.Obj.El (fixed ℝ)) _ (hintCast i) x14)))) 1 0) ((x13 - x14)^2) from (by have q1 := @Stage.Eval.x G κ C (E.V w) (X.val w) (Y.val w) (stageOf (X.val w) (Y.val w));have q2 := @Stage.Eval.y G κ C (E.V w) (X.val w) (Y.val w) (stageOf (X.val w) (Y.val w));have q3:=Stage.Mark.leak (Stage.Eval.cut q1 (hintCast i)) (Stage.Eval.cut q2 (hintCast i));have q4:=Stage.usingHyp _ (Stage.le q3 (Stage.Eval.d q1 q2)) (Stage.Two.hyp (stage_integral q2)) (y w);have q5:=Stage.usingHyp _ q4 (Stage.Two.hyp (stage_integral q1)) (x w);exact Stage.finish _ q5 q0))
  intro a b _ _ ha hb
  rw [← ha,← hb]
  split_ifs with e
  · have l:=(zcut i (hfloor b)).resolve_left e.2
    have h:1<=((hfloor a):fixed ℝ) - hfloor b:=by linarith only [l,e.1]
    nlinarith only [h]
  · exact sq_nonneg _
 rw [high,high,wall_le]
 exact Much.of_bound e (Cut.nonneg ..) q
lemma Near.high (e:(OAI.NumberTheory.RankCircuits.XTR.Lab.Ray.Near p X Y)) (x:X.Integral) (y:Y.Integral) (i) :
  X.high p i=Y.high p i :=
 le_antisymm (le_high_of_near x y e i) (le_high_of_near y x e.symm i)
lemma over_of_le (x:X.Whole p) (y:Y.Whole p)
  (h:∀ i,X.high p i<=Y.high p i):(AlmostEq p (X.overR Y) 0):=by
 obtain ⟨r,n,m,a,b⟩:=x.fits y
 let R:Reel p:=⟨r,n,m⟩
 have sh:=R.short
 rw [R.overSum a b]
 have:=G.small_hFinite R.Edge
 have:=Scale.count_slim G (HFinset.univ R.Edge)
 have ll:Legal (λi=>(X.cut (R.mark i)).leak (Y.cut (R.mark i))) :=
  legal_fun λQ _ hi =>
   have j:=Lift.plot_map (λt:ℤ=>(t:ℝ)) (R.legal_mark.map hi)
   (Cut.legal_leak.map ((Ray.legal_cut.map (legal_auto X Q)).app j)).app
    ((Ray.legal_cut.map (legal_auto Y Q)).app j)
 refine labEqZero R.short ll ?_
 intro i
 exact AlmostEq.ofTiny (wall_le.mp (h (R.mark i)))
lemma near_of_over (x:X.Whole p) (y:Y.Whole p)
  (a:(AlmostEq p (X.overR Y) 0)) (b:(AlmostEq p (Y.overR X) 0)):(OAI.NumberTheory.RankCircuits.XTR.Lab.Ray.Near p X Y):=by
 obtain ⟨r,n,m,x,y⟩:=x.fits y
 let R:Reel p:=⟨r,n,m⟩
 have z:X.d2 Y<=(2*G.res' r R.mod)*(X.overR Y+Y.overR X):=by
  (suffices q0:∀ (w:NSA.Obj.El E.Ω),Flag.d (X.val w) (Y.val w)^2<=2*Scale.res' G (hintCast r) (mod R)*(Flag.over (X.val w) (Y.val w)+Flag.over (Y.val w) (X.val w)) from (by exact Stat.le (@stat_d2 G κ C E X Y) (@Stat.mul G κ C E _ _ (@Stat.add G κ C E _ _ _ _ (@stat_over G κ C E X Y) (@stat_over G κ C E Y X)) _) (id q0)));intro w;(suffices q0:∀ (x y:NSA.Obj.El (fixed ℝ)),Scale.Mod G x->Scale.Mod G y->hintCast (hfloor x)=x/\hintCast (-r)<=x/\x<=hintCast r->hintCast (hfloor y)=y/\hintCast (-r)<=y/\y<=hintCast r->(x - y)^2<=2*hintCast r*(max (x - y) 0+max (y - x) 0) from (by have q1 := @Stage.Eval.x G κ C (E.V w) (X.val w) (Y.val w) (stageOf (X.val w) (Y.val w));have q2 := @Stage.Eval.y G κ C (E.V w) (X.val w) (Y.val w) (stageOf (X.val w) (Y.val w));have q3:=Stage.Val.add (Stage.Eval.over q1 q2) (Stage.Eval.over q2 q1);have q5:=Stage.Scalar.mul (@Stage.scalar_default G 2) (Stage.scalar_rep _ (@mod G p R));have q6:=Stage.le (Stage.Eval.d q1 q2) (Stage.Val.mul_l q3 q5);have q7:=Stage.usingHyp _ q6 (@Stage.Two.hyp G κ C _ _ _ _ _ _ (@stage_ZOn G κ C _ _ _ _ _ _ q2 _ r)) (y w);have q8:=Stage.usingHyp _ q7 (@Stage.Two.hyp G κ C _ _ _ _ _ _ (@stage_ZOn G κ C _ _ _ _ _ _ q1 _ r)) (x w);have q9 := @id (∀ (x28:NSA.Obj.El (fixed ℝ)), ∀ (x29:NSA.Obj.El (fixed ℝ)),(Scale.Mod G x28)->(Scale.Mod G x29)->(hintCast (hfloor x28)=x28/\hintCast (-r)<=x28/\x28<=hintCast r)->(hintCast (hfloor x29)=x29/\hintCast (-r)<=x29/\x29<=hintCast r) -> @LE.le (NSA.Obj.El (fixed ℝ)) _ ((x28 - x29)^2) (@HMul.hMul (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@HMul.hMul (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 2) (hintCast r)) (max (x28 - x29) 0+max (x29 - x28) 0))) q0;exact Stage.finish _ q8 q9))
  simp only [hintCast_neg];intro u v _ _ hu hv
  rcases le_total u v with l|l
  · rw [max_eq_right (sub_nonpos.mpr l),max_eq_left (sub_nonneg.mpr l),zero_add,
     <- neg_sub v u,neg_sq,sq]
    exact mul_le_mul_of_nonneg_right (by linarith only [hu.2.1,hv.2.2]) (sub_nonneg.mpr l)
  · rw [max_eq_left (sub_nonneg.mpr l),max_eq_right (sub_nonpos.mpr l),add_zero,sq]
    exact mul_le_mul_of_nonneg_right (by linarith only [hv.2.1,hu.2.2]) (sub_nonneg.mpr l)
 have t:(Grow p (G.res r) 1):=R.R_tame
 have u:=a.add b
 rw [add_zero,AlmostEq,sub_zero] at u
 exact (u.tiny_by ((Grow.twoBound _).mulOne t)).of_bound (d2_nonneg ..) z
lemma near_of_high (x:X.Whole p) (y:Y.Whole p)
  (e:∀ i,X.high p i=Y.high p i):(OAI.NumberTheory.RankCircuits.XTR.Lab.Ray.Near p X Y) :=
 near_of_over x y (over_of_le x y (λi=>(e i).le)) (over_of_le y x (λi=>(e i).ge))
end Ray
end OAI.NumberTheory.RankCircuits.XTR.Lab
end
noncomputable section
namespace OAI.NumberTheory.RFS.Tape
open Conjectures.Bsd.SeedC03.HeckeWeil.AR Stage.Obj Filter Topology
variable {D:Script} {S:Square D} (t:Tape S)
variable {X Y:t.Cut} {B:t.Hist} {f:D.R} {s w:ℝ}
open scoped Proof
variable [t.Register] [t.Solutions]
lemma len_sec_le' [t.Generation] (B X) {a b} (hab:a<=b) :
  len (t.sec B X b)<=len (t.sec B X a)+(b - a)*len X:=by
 have h:t.span (t.sec B X) b<=X :=
  (t.generic_mono (((t.module_sec B X).gen_le b).trans
   (t.sec_le_sat B X))).trans (t.generic_sat_le X)
 linear_combination t.len_support (t.module_sec B X) (t.prefixClosed_sec B X) b a +
  mul_le_mul_of_nonneg_left (len_mono h) (sub_nonneg.mpr hab)
variable [t.Trend]
lemma deg_grade' (hf:f.Good D.n) (hB:B.On (t.Stable f))
  (hX:t.Small X) (hY:t.Small Y) :
  let K:=X⊓(t.act f).comap Y
  let I:=(t.act f).map X⊔Y
  t.deg B X+t.deg B Y<=t.deg B K+t.deg B I+f.cost D.n*(len I - len Y):=by
 obtain ⟨hk,hi⟩:=t.small_grade hf hX hY
 have ha:Tendsto (λw=>w+f.cost D.n) atTop atTop :=
  tendsto_atTop_add_const_right _ _ tendsto_id
 refine le_of_tendsto_of_tendsto'
  ((Trend.sec_growth B hX).add ((Trend.sec_growth B hY).comp ha))
  (((Trend.sec_growth B hk).add ((Trend.sec_growth B hi).comp ha)).add_const _) (λw => ?_)
 have h:=(le_add_of_nonneg_right (gap_nonneg ..)).trans_eq
  (t.grade_deficit (t.sec B) f X Y w (f.cost D.n)
   (t.sec_kernel hf hB le_rfl X Y)
   (sup_le (t.map_sec_le hf hB le_rfl le_sup_left) (t.sec_mono B le_sup_right _)))
 dsimp only [Function.comp_apply]
 unfold deficit at h
 linear_combination h
variable [t.Generation]
namespace Proof
scoped instance profiles:t.Profiles where
 len_sec_le B X _:=t.len_sec_le' B X
 sec_growth:=Trend.sec_growth
 cheap_top:=t.cheap_top'
 cheap_bot:=t.cheap_bot'
 small_map hf _:=t.small_map' hf
 small_comap hf _:=t.small_comap' hf
 deg_grade h _ hB _ _:=t.deg_grade' h hB
end Proof
lemma le_deg_of_growth {r:ℝ} (h:∀ᶠ w in atTop,r+w*len X<=len (t.sec B X w)) :
  t.Small X/\r<=t.deg B X:=by
 have hx:t.Small X:=t.small_eventually (r := -r) (h.mono λw hw=>by
  unfold defect deficit
  linarith [len_mono (t.sec_le_sat B X w)])
 exact ⟨hx,ge_of_tendsto (t.sec_growth B hx) (h.mono λ _ hw=>le_sub_iff_add_le.mpr hw)⟩
lemma closed_delay (B):IsClosed {z:t.Cut×ℝ | t.Small z.1/\z.2<=t.deg B z.1}:=by
  apply isSeqClosed_iff_isClosed.mp
  intro u z h k
  refine t.le_deg_of_growth (.of_forall λw => ?_)
  rw [← zero_add (len (t.sec ..))]
  exact le_of_tendsto_of_tendsto' (k.snd_nhds.add (k.fst_nhds.len.const_mul w))
    ((t.tendsto_sec_gap B w k.fst_nhds).add_const _)
    (λi=>((add_le_add_left (h i).2 _).trans (t.le_len_sec B (h i).1 w)).trans
      (sub_le_iff_le_add.mp (sub_le_gap ..)))
lemma opt_span' (B s):t.Opt B s (t.span (t.sol B) s):=by
 have h:S.gen (t.sol B) s<=t.sec B (t.span (t.sol B) s) :=
  λw=>le_inf (t.gen_le (t.module_sol B) s w)
   (t.le_sat (S.module_gen _ _) (S.neutral_gen (t.neutral_sol B s)) le_rfl w)
 obtain ⟨hx,hx'⟩:=t.le_deg_of_growth (r:=len (t.sol B s) - s*len (t.span (t.sol B) s))
  ((eventually_ge_atTop s).mono λw hw=>le_trans (by
   rw [t.len_gen (t.module_sol B) (t.prefixClosed_sol B) hw]
   exact le_of_eq (by ring)) (len_mono (h w)))
 exact ⟨hx,(t.le_len_sol B hx s).antisymm (sub_le_iff_le_add.mp hx')⟩
lemma delay_good' (B):(t.delay B).Good where
 sup:=t.small_sup'
 inf:=t.small_inf'
 super h k:=by
  have hb:B.On (t.Stable 1):=λ _ _=>t.stable_one _
  simpa [delay,t.act_one] using t.deg_grade Op.good_one hb h k
 closed:=t.closed_delay B
 bound h:=t.le_len_sol B h
 attain s:=⟨_,t.opt_span' B s⟩
lemma propagate (hf:f.Good D.n) (hB:B.On (t.Stable f)) (hw:f.cost D.n<=w - s) :
  (t.act f).map (t.hn B s)<=t.hn B w:=by
 have hs:t.Opt B s (t.hn B s):=(t.delay_good' B).opt_leader s
 have hu:t.Opt B w (t.hn B w):=(t.delay_good' B).opt_leader w
 obtain ⟨hk,hi⟩:=t.small_grade hf hs.small hu.small
 apply le_sup_left.trans
 apply Opt.le_hn
 refine ⟨hi,(t.le_len_sol _ hi w).antisymm ?_⟩
 have e:=(t.act f).gap_map (t.hn B s) (t.hn B w)
 have g:=mul_le_mul_of_nonneg_right hw
  (gap_nonneg ((t.act f).map (t.hn B s)) (t.hn B w))
 rw [gap_eq_sup] at e g
 rw [gap_eq] at e
 linear_combination t.deg_grade hf hB hs.small hu.small+g +
  t.le_len_sol B hk s - hs.eq - hu.eq - s*e
lemma propagate_pure (hB:B.On t.Sp) (hw:s<w) (hf:f.Good D.n) (hp:f.Pure) :
    (t.act f).map (t.hn B s)<=t.hn B w:=by
  have h:=sub_pos.mpr hw
  obtain ⟨n,hn⟩:∃ n:ℕ,f.cost D.n<=n*(w-s):=by
    obtain ⟨n,hn⟩:=exists_nat_gt (f.cost D.n/(w-s))
    exact ⟨n,(div_le_iff₀ h).mp hn.le⟩
  induction n generalizing f with
  | zero =>
    simp only [Nat.cast_zero,zero_mul] at hn
    exact t.propagate hf (λ _ hm=>hB _ hm hf hp) (hn.trans h.le)
  | succ n ih =>
    let q:Nat.Primes:=⟨2,Nat.prime_two⟩
    rw [Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_comm] at hn
    obtain ⟨a,b,e,ha,hb,hca,hcb,hla,hlb⟩ :=
      hf.radix q h.le (mul_nonneg n.cast_nonneg h.le) hn
    have hr:(Op.qpow D.n q (w-s):D.R).Rat D.n:=(Op.good_qpow D.n q h.le).rat
    rw [e,t.act_add ha.rat (hr.mul hb.rat),t.act_mul hr hb.rat]
    refine Hom.add_map_le (t.propagate ha (λ _ hm=>hB _ hm ha (hla.pure hp)) hca) ?_
    rw [Hom.mul_map]
    have hu:t.Opt B w (t.hn B w):=(t.delay_good' B).opt_leader w
    exact (Hom.map_mono _ (ih hb (hlb.pure hp) hcb)).trans
      (t.stable_scalar hr (Op.scalar_qpow ..) hu.small.adm)
namespace Proof
scoped instance hnTheory:t.HN where
 delay_good:=t.delay_good'
 opt_span:=t.opt_span'
 sp_hn {B} hB s _ hf hp :=
  ge_of_tendsto ((t.delay_good' B).right s)
   (eventually_mem_nhdsWithin.mono λ _ hw=>t.propagate_pure hB hw hf hp)
 stable_hn hf hz _ hB s:=t.propagate hf hB (by simpa)
 close_history:=Trend.close_history
end Proof
end Tape
end OAI.NumberTheory.RFS
end
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA.Pin21
open OAI.NumberTheory.RankCircuits.NSA
open OAI.NumberTheory.RankCircuits.Growth
namespace OAI.NumberTheory.RankCircuits.XTR.Lab
open NSA Growth Tally HX HX.Obj
variable {G:Scale} {κ:HX.Sig G} {C:HX G κ} {E:Lab C}
lemma mean_eval {I:NSA.Obj} (μ:HMeasure I) [G.ModMass μ] [HMeasure.SlimSupport μ]
  (f:I->E.Ω->G.R) (hf:Legal f) :
  reval μ (λi=>E.mean (f i)) =
   E.mean (λw=>reval μ (λi=>f i w)):=by
 unfold mean ravg rexpect
 simp only [div_eq_inv_mul]
 rw [reval_mul _ _ (Legal.innerReval _ hf),reval_comm _ _ hf]
lemma mean_sum {I:NSA.Obj} [G.Small I] (f:I->E.Ω->G.R) (hf:Legal f) :
  Scale.sum (λi=>E.mean (f i)) =
   E.mean (λw=>Scale.sum (λi=>f i w)) :=
 by
  have:=G.small_hFinite I
  have:=Scale.count_slim G (HFinset.univ I)
  exact mean_eval _ _ hf
namespace Ray
variable {p:G.R} {X X' Y Y' Z Z':E.Ray}
def Horn (p:G.R) (X Y Z:E.Ray) :=
 ∀ i j:(fixed ℤ),X.high p i⊓Y.high p j<=Z.high p (i+j)
lemma horn (e:(OAI.NumberTheory.RankCircuits.XTR.Lab.Ray.Near p (X+Y) Z))
  (x:X.Whole p) (y:Y.Whole p) (z:Z.Whole p) :
  Horn p X Y Z:=by
 intro i j
 rw [← e.high (x.add y).integral z.integral,high,high,high,← wall_inf]
 refine wall_mono p (λw => ?_)
 exact Flag.le_cut_add (by rw [hintCast_add])
lemma Horn.high (h:Horn p X Y Z) (x:X.Whole p) (t) :
  (X+Y).high p t<=Z.high p t:=by
 obtain ⟨r,n,m,x⟩:=x
 let I:=ZSeg (-r) r
 have:G.Small I:=ZSeg.small _ _ (by rw [hintCast_neg];exact m.negLeft.expand p.mod) (m.expand p.mod)
 have hb:Grow p (G.res (hcard I)) 1:=by
  unfold I;rw [ZSeg.card];rw [hintCast_neg]
  exact liftGrow (((m.add (.refl _)).subOne m.negLeft).maxLeft (.zero _))
 have l:Legal (λi:I=>X.cut (ZSeg.val i)⊓Y.cut (t-ZSeg.val i:(fixed ℤ))) :=
  legal_fun λQ _ hi =>
   have j:=ZSeg.legal_val.map hi
   have k:=Lift.plot_map₂ (λa b:ℤ=>a-b) (legal_auto t Q) j
   (Cut.legal_inf.map ((Ray.legal_cut.map (legal_auto X Q)).app
    (Lift.plot_map (λz:ℤ=>(z:ℝ)) j))).app
     ((Ray.legal_cut.map (legal_auto Y Q)).app (Lift.plot_map (λz:ℤ=>(z:ℝ)) k))
 have b :
   ((X+Y).cut t).leak (Z.cut t) ≤
   Scale.sum (λi:I =>
    (X.cut (ZSeg.val i)⊓Y.cut (t-ZSeg.val i:(fixed ℤ))).leak (Z.cut t)):=by
  unfold Cut.leak
  have:=G.small_hFinite I
  have:=Scale.count_slim G (HFinset.univ I)
  have lv:Legal (λi:I=>λw =>
    ((X.cut (ZSeg.val i)⊓Y.cut (t-ZSeg.val i:(fixed ℤ))) w).leak (Z.cut t w)):=by
   refine legal_fun λ _ _ hi=>plot_fun λQ u _ hw => ?_
   exact ((Sub.legal_leak.map (E.legal_V.map hw)).app
    ((Cut.legal_val.map (l.map (hi.reindex u))).app hw)).app ((Z.cut t).legal.map hw)
  rw [mean_sum _ lv]
  exact (stat_mean E _ (Cut.stat_leak ((X+Y).cut t) (Z.cut t)).leg).le
   (stat_mean E _ (Legal.innerReval (HMeasure.count (HFinset.univ I)) lv.flipPair)) (by
   intro w
   dsimp only [Ray.cut,Cut.inf_val,Ray.add_val]
   rw [(x w).add_cut ((neg_nonpos.mpr n).trans n)]
   exact Sub.join_leak _ _ (legal_fun λQ _ hi =>
    (Cut.legal_val.map (l.map hi)).app (legal_auto w Q)))
 rw [Ray.high,Ray.high,wall_le]
 suffices z:(AlmostEq p (Scale.sum (λi:I =>
    (X.cut (ZSeg.val i)⊓Y.cut (t-ZSeg.val i:(fixed ℤ))).leak (Z.cut t))) 0) by
  rw [AlmostEq,sub_zero] at z
  exact z.of_bound (Cut.nonneg ..) b
 refine labEqZero hb (legal_fun λQ _ hi=>(Cut.legal_leak.map (l.map hi)).app (legal_auto (Z.cut t) Q)) ?_
 intro i
 have a:=h (ZSeg.val i) (t-ZSeg.val i)
 rw [add_sub_cancel,Ray.high,Ray.high,Ray.high,← wall_inf,wall_le] at a
 exact AlmostEq.ofTiny a
end Ray
variable {p:G.R} {X X' Y Y' Z Z':E.Ray}
namespace Bay
structure Wave (F:Bay E p) (X X':E.Ray):Prop where
 beam:F.Beam X X'
 fst:X.Whole p
 snd:X'.Whole p
namespace Wave
variable {F:Bay E p}
lemma zero:F.Wave 0 0:=⟨.zero,.zero,.zero⟩
lemma symm (x:F.Wave X X'):F.Wave X' X:=⟨x.beam.symm,x.snd,x.fst⟩
lemma add (x:F.Wave X X') (y:F.Wave Y Y'):F.Wave (X+Y) (X'+Y') :=
 ⟨x.beam.add y.beam,x.fst.add y.fst,x.snd.add y.snd⟩
lemma compl (x:F.Wave X X'):Ray.OppBits p X X' :=
 x.beam.opp.bits x.fst.integral x.snd.integral
lemma split (x:F.Wave X X') (y:F.Wave Y Y'):Ray.SplitBits p X Y Y' :=
 Ray.beam_bits y.beam x.beam.fst y.fst y.snd x.fst
lemma eq (x:F.Wave X X') (y:F.Wave Y Y')
  (a:∀ i,X.high p i<=Y.high p i) (b:∀ i,X'.high p i<=Y'.high p i):(OAI.NumberTheory.RankCircuits.XTR.Lab.Ray.Near p X Y):=by
 apply Ray.near_of_high x.fst y.fst
 intro i
 apply wall_eq_of_dim (a i)
 have k:=((wall_compl_dim (x.compl i)).trans (wall_compl_dim (y.compl i)).symm).symm
 exact k.le.absorb (wall_dim_le (b (1-i))) (by linarith only)
lemma add_iff (x:F.Wave X X') (y:F.Wave Y Y') (z:F.Wave Z Z') :
   (OAI.NumberTheory.RankCircuits.XTR.Lab.Ray.Near p (X+Y) Z)↔Ray.Horn p X Y Z/\Ray.Horn p X' Y' Z' :=
 ⟨λe=>⟨Ray.horn e x.fst y.fst z.fst,
   Ray.horn ((x.add y).beam.dual z.beam e) x.snd y.snd z.snd⟩,
  λh=>(x.add y).eq z (h.1.high x.fst) (h.2.high x.snd)⟩
end Wave
end Bay
lemma Curve.Whole.flip {f:Curve G} (h:f.Whole):f.flip.Whole:=by
 intro x;rw [Curve.flip_run,← hintCast_neg,← h,← hintCast_neg]
 (refine (ask (ad start (f.run (hintCast (-x)))) _).use ?_;rintro ⟨_,cap0⟩);push_cast;rw [← Int.cast_neg,Int.floor_intCast]
lemma Bay.Wave.bend {F:Bay E p} {f:Curve G}
  (x:F.Wave X X') (t:f.Tame p) (w:f.Whole) :
  F.Wave (X.bend f) (X'.bend f.flip) :=
 ⟨x.beam.bendZ t x.fst x.snd,x.fst.bend t w,x.snd.bend t.flip w.flip⟩
end OAI.NumberTheory.RankCircuits.XTR.Lab
end
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA
open Pin21
namespace OAI.NumberTheory.RankCircuits.XTR.Vertical
open NSA Growth HX HX.Obj
variable {G H D:Scale} {κ:HX.Sig G} {C:HX G κ} {κ₂:HX.Sig H} {E:HX H κ₂}
variable {V:E.Obj} {O:C.Obj} (v:Vertical D V O)
variable {v} {x a:V.Sector}
def Bound (v:Vertical D V O) (x):=v.south<=x/\x<=v.north
lemma bound_tight (h:v.Tight x):v.Bound x:=⟨h.1,h.2.1⟩
lemma Move.bound {tokens:V.Sector->Prop} {d}
    (m:Move tokens x d a) (bx:v.Bound x) (bt:∀ a,tokens a->v.Bound a) :
    v.Bound a:=by
  induction m with
  | read=>exact bx
  | token h=>exact bt _ h
  | inf _ _ i j=>exact ⟨le_inf i.1 j.1,inf_le_left.trans i.2⟩
  | sup _ _ i j=>exact ⟨i.1.trans le_sup_left,sup_le i.2 j.2⟩
variable (v) {J:NSA.Obj.{0}}
def trim (x):=x⊓v.north⊔v.south
lemma legal_trim:Legal v.trim:=by unfold trim;exact λI=>plot_fun λJ r x a=>Plot.app (Plot.app (Plot.app (Sector.legal_sup J) (legal_auto V J)) (Plot.app (Plot.app (Plot.app (Sector.legal_inf J) (legal_auto V J)) ‹Plot x›) (legal_auto v.north J))) (legal_auto v.south J)
lemma bound_trim (x):v.Bound (v.trim x) :=
 ⟨le_sup_right,sup_le inf_le_right v.ord⟩
lemma trim_of {x} (hx:v.Bound x):v.trim x=x:=by
 rw [trim,inf_eq_left.mpr hx.2,sup_eq_left.mpr hx.1]
structure Forest (tile:J->V.Sector) where
 I:NSA.Obj.{0}
 [test:Testable I]
 time:I->(fixed ℕ)
 ltLeg:Legal time
 ltCap (i):time i <= iterCap
 y:I->V.Sector
 leg:Legal y
 safe (i):v.Bound (y i)
 root (j):∃ i,time i=0/\y i=tile j
 step (i) (h:time i < iterCap) (a)
  (m:Move (· ∈ Set.range tile) (y i) 5 a) :
  ∃ u,time u=time i+1/\y u=a
instance rinst46cc26e5:rankInstanceType (@Forest.test) := @Forest.test
lemma forest (idc:V.IDC iterCap) [shelf.Small J] [Nonempty J]
   {tile:J->V.Sector} (leg:Legal tile) (bt:∀ j,v.Bound (tile j)) :
   Nonempty (v.Forest tile):=by
 obtain ⟨K,m,⟨k⟩,f,enc,br⟩:=move_codes shelf leg 5
 have:=Script.fit (K:=K)
 have:=Scale.Small.testable shelf J
 let W:=(ProdObj J (Script K iterCap))
 let parent (t:(fixed ℕ)) (w:W):=ipair (ifst w) (Script.keep k t (isnd w))
 have lpar:Legal parent:=legal_fun λ _ _ a=>plot_fun λ _ r _ b =>
   (legal_ipair.map (legal_ifst.map b)).app
    (((Script.keepLaw k).map (a.reindex r)).app (legal_isnd.map b))
 obtain ⟨z,lz,z0,zs⟩:=idc.braid (x:=λw:W=>tile (ifst w))
   (legal_fun λ _ _ a=>leg.map (legal_ifst.map a))
   (λt w p=>f (Script.read k t (isnd w)) (v.trim (p (parent t w))))
   (br (legal_fun λ _ _ a=>((Script.readLaw k).map (legal_ifst.map a)).app
    (legal_isnd.map (legal_isnd.map a))) (.sup (.inf (.read (legal_fun λ _ _ a =>
     (lpar.map (legal_ifst.map a)).app (legal_isnd.map a))) (.const (legal_fun λT _ _ =>
      legal_auto v.north T))) (.const (legal_fun λT _ _=>legal_auto v.south T))))
 have small:shelf.Small (HFin (iterCap+1)) :=
   Scale.small_hFin (by
    rw [hnatCast_add,hnatCast_one]
    exact (iter_mod.mono shelfBase).add shelf.mod_one)
 have:=Scale.Small.testable shelf (HFin (iterCap+1))
 let time (i:(ProdObj (HFin (iterCap+1)) W)):=hval (ifst i)
 let y i:=v.trim (z (time i) (parent (time i) (isnd i)))
 have lt:Legal time:=by
   refine legal_fun λT _ a => ?_
   exact Transfer.Prog.plot_read _ _ _ (Transfer.Prog.plot_push _ _ (legal_auto _ T) (legal_ifst.map a))
 have ly:Legal y:=legal_fun λ _ _ a=>v.legal_trim.map
   ((lz.map (lt.map a)).app ((lpar.map (lt.map a)).app (legal_isnd.map a)))
 refine ⟨⟨_,time,lt,λi => ?_,y,ly,λ _=>v.bound_trim _, ?_, ?_⟩⟩
 · unfold time
   suffices ∀ n (j:HFin (n+1)),hval j<=n from this _ _
   intro n j
   refine (ask (ad (ad start n) j) _).use ?_
   rintro ⟨⟨_,n⟩,j⟩
   change Fin (n+1) at j
   exact Nat.le_of_lt_succ j.isLt
 · intro j
   obtain ⟨t,ht⟩:∃ t:HFin (iterCap+1),hval t=0:=by
    generalize iterCap=n
    refine (ask (ad start n) _).use ?_;rintro ⟨_,n⟩;exact ⟨0,rfl⟩
   refine ⟨ipair t (ipair j (Script.constant k)), ?_⟩
   simp [y,parent,time,ht,z0,v.trim_of (bt j)]
 · intro i h a mv
   obtain ⟨c,hc⟩:=enc _ _ mv
   obtain ⟨u,u₁,u₂⟩:=Script.extend k (isnd (isnd i)) h c
   obtain ⟨t,ht⟩:∃ t:HFin (iterCap+1),hval t=time i+1:=by
    revert h;generalize time i=b;generalize iterCap=n
    refine (ask (ad (ad start n) b) _).use ?_
    rintro ⟨⟨_,n⟩,b⟩ g
    change b<n at g
    change ∃ t:Fin (n+1),t.val=b+1
    exact ⟨⟨b+1,Nat.succ_lt_succ g⟩,rfl⟩
   refine ⟨ipair t (ipair (ifst (isnd i)) u), ?_⟩
   simp [y,parent,time,ht,zs _ h,u₁,u₂,← hc]
   have ba:=mv.bound (v.bound_trim _) (by rintro _ ⟨j,rfl⟩;exact bt j)
   rw [← hc] at ba
   exact v.trim_of ba
end Vertical
namespace Vertical
open NSA Growth HX HX.Obj
variable {G H D:Scale} {κ:HX.Sig G} {C:HX G κ} {κ₂:HX.Sig H} {E:HX H κ₂}
variable {V:E.Obj} {O:C.Obj} (v:Vertical D V O)
lemma lowerLeg (h:G<=H) {I:NSA.Obj.{0}} [Testable I] {f:I->H.R}
  (leg:Legal f) (m:∀ i,G.Mod (f i).val) :
  Legal (λi=>G.res (f i).val):=by
 obtain ⟨g,a⟩:=leg.approxRes
 exact legal_of_approx g (legal_ieval_const g)
  (λi=>((a i).shrink h).trans (Scale.res_approx (m i)))
lemma resLow {x y:fixed ℝ} (h:G.Mod x) (k:G.Mod y) (l:x<=y) :
 G.res x<=G.res y:=(Scale.res_le_iff h k).mpr (.of_le l)
lemma resNn {x:fixed ℝ} (h:G.Mod x) (l:0<=x) :
 0<=G.res x:=by simpa using resLow G.mod_zero h l
lemma tiny_res_climb {x:fixed ℝ} (h:G<=H) (k:G.Tiny x) :
  G.Tiny (H.res x).val:=by
 have p:=((Scale.res_approx (k.mod.mono h)).shrink h).symm.trans (AlmostEq.ofTiny k)
 simpa only [AlmostEq,sub_zero,Scale.Tiny] using p
lemma res_tiny_zero {x:fixed ℝ} (h:G.Tiny x):G.res x=0 :=
 Scale.res_eq (show AlmostEq G.v x (0:G.R).val from AlmostEq.ofTiny h)
lemma res_submod {a b c d:fixed ℝ} (la:G.Mod a) (lb:G.Mod b)
  (lc:G.Mod c) (ld:G.Mod d) (e:a+b<=c+d) :
  G.res a+G.res b<=G.res c+G.res d:=by
 rw [← Scale.res_add la lb,←Scale.res_add lc ld]
 exact resLow (la.add lb) (lc.add ld) e
structure Guard {J:NSA.Obj.{0}} {tile:J->V.Sector} (f:v.Forest tile) where
 charge:V.Sector->G.R
 leg:Legal (λi=>charge (f.y i))
 nn {x} (h:x∈Set.range f.y):0<=charge x
 peak (i):charge (f.y i)<=1
 root (j):charge (tile j)=0
 tight {x} (h:x∈Set.range f.y) (small:charge x<1):v.Tight x
 compare {x y} (a:x∈Set.range f.y) (b:y∈Set.range f.y)
  (c:x⊓y∈Set.range f.y) (d:x⊔y∈Set.range f.y)
  (sa:charge x<1) (sb:charge y<1) :
  charge (x⊓y)+charge (x⊔y)<=charge x+charge y
variable {v} {J:NSA.Obj.{0}} {tile:J->V.Sector}
lemma guard [Testable J] [Nonempty J] (f:v.Forest tile)
   (gap:G<H) (leg:Legal tile) (t:∀ j,v.Tight (tile j)) :
   Nonempty (Guard v f):=by
 have:=f.leg
 have:Nonempty f.I:=⟨(f.root Classical.ofNonempty).choose⟩
 obtain ⟨i,hi⟩:=Legal.exists_min (f:=λi=>v.slack (f.y i)) (legal_fun λ _ _ a=>v.legal_slack.map (f.leg.map a))
 obtain ⟨j,hj⟩:=Legal.exists_max (f:=λj=>v.slack (tile j)) (legal_fun λ _ _ a=>v.legal_slack.map (leg.map a))
 let u:=max (H.res H.v⁻¹) (max (v.slack (tile j)) (-min (v.slack (f.y i)) 0))
 let η:=u.sqrt
 have p:0<η/\G.Tiny η.val/\v.slack (tile j)<=η^2 /\ -(η^2)<=v.slack (f.y i):=by
   have h:0<u/\G.Tiny u.val/\v.slack (tile j)<=u /\ -u<=v.slack (f.y i):=by
     unfold u
     have mi:H.Mod H.v:=Grow.selfBound _
     have a:1<=H.res H.v:=by
      simpa using resLow H.mod_one mi ((show (1:Hy ℝ)<=2 by norm_num).trans H.two_le)
     have r:0<H.res H.v⁻¹:=by
      rw [Scale.res_inv mi (not_not.mpr (Grow.of_nonneg_le zero_le_one
       ((show (1:Hy ℝ)<=2 by norm_num).trans H.two_le)))]
      exact inv_pos.mpr (zero_lt_one.trans_le a)
     have l:G.Tiny (max (v.slack (tile j)) (-min (v.slack (f.y i)) 0)).val :=
      ((t j).2.2).max (v.sl_nn (f.y i)).neg
     refine ⟨r.trans_le (le_max_left ..),
      (tiny_res_climb gap.le (Much.invTiny (Scale.lt_def.mp gap))).max l,
      (le_max_left ..).trans (le_max_right ..), ?_⟩
     exact neg_le.mpr ((neg_le_neg (min_le_left ..)).trans
      ((le_max_right ..).trans (le_max_right ..)))
   have s:0<=η/\η^2=max u 0:=u.sqrt_props
   rw [max_eq_left h.1.le] at s
   have r:0<η:=lt_of_le_of_ne s.1 (λe=>by
     have q:=s.2;rw [←e,zero_pow (by decide)] at q;exact h.1.ne q)
   refine ⟨r,?_,s.2.symm ▸ h.2.2⟩
   intro w
   have e:=w.mul w
   rw [one_mul,←sq,←Scale.R.val_pow,s.2] at e
   exact h.2.1 e
 obtain ⟨pos,tiny,u₁,u₂⟩:=p
 let cut x:=min (v.slack x/η) 1
 let c x:=G.res (cut x).val
 have lo {x} (hx:x∈Set.range f.y) : -η<=cut x/\cut x<=1:=by
   obtain ⟨k,rfl⟩:=hx
   refine ⟨le_min ((le_div_iff₀ pos).mpr ?_) (by linarith only [pos]),min_le_right ..⟩
   rw [neg_mul,← sq]
   exact u₂.trans (hi k)
 have spec {x} (hx:x∈Set.range f.y) :
     G.Mod (cut x).val/\(AlmostEq G.v ((cut x).val) ((c x).val))/\0<=c x/\c x<=1:=by
   have m:=mod_of_bounds tiny.neg.mod G.mod_one
     (show -η.val<=(cut x).val from (lo hx).1) (show (cut x).val<=1 from (lo hx).2)
   refine ⟨m,Scale.res_approx m, ?_, ?_⟩
   · have e:=resLow tiny.neg.mod m (show -η.val<=(cut x).val from (lo hx).1)
     rwa [res_tiny_zero tiny.neg] at e
   · simpa only [Scale.res_one] using resLow m G.mod_one
      (show (cut x).val<=1 from (lo hx).2)
 have unclipped {x} (hx:x∈Set.range f.y) (s:c x<1) :
     cut x=v.slack x/η:=by
   have e:cut x<1:=by
     by_contra! w
     have u:=resLow G.mod_one (spec hx).1 (show 1<=(cut x).val from w)
     rw [Scale.res_one] at u
     exact s.not_ge u
   unfold cut at *
   exact min_eq_left (by grind)
 have r (i):=Set.mem_range_self (f:=f.y) i
 refine ⟨⟨c,lowerLeg gap.le (f:=λi=>cut (f.y i)) (legal_fun λT _ a=>(Scale.legal_min.map ((Scale.legal_div_const η).map (v.legal_slack.map (f.leg.map a)))).app (legal_auto 1 T)) (λi=>(spec (r i)).1),
   λhx=>(spec hx).2.2.1,λi=>(spec (r i)).2.2.2, ?_,?_,?_⟩⟩
 · intro k
   obtain ⟨l,_,e⟩:=f.root k
   have a:tile k∈Set.range f.y:=⟨_,e⟩
   have b:cut (tile k)<=η :=
     (min_le_left ..).trans ((div_le_iff₀ pos).mpr (by rw [← sq];exact (hj k).trans u₁))
   apply le_antisymm _ (spec a).2.2.1
   have w:=resLow (spec a).1 tiny.mod (show (cut (tile k)).val<=η.val from b)
   rwa [res_tiny_zero tiny] at w
 · rintro _ ⟨i,rfl⟩ s
   have h:=f.safe i
   refine ⟨h.1,h.2,?_⟩
   have e:v.slack (f.y i)=cut (f.y i)*η :=
     (eq_div_iff pos.ne').mp (unclipped (r i) s) |>.symm
   rw [e,mul_comm,Scale.R.val_mul]
   exact tiny.mul_mod (spec (r i)).1
 · intro x y hx hy hm hp sx sy
   have e:cut (x⊓y)+cut (x⊔y)<=cut x+cut y:=by
     rw [unclipped hx sx,unclipped hy sy,← add_div]
     refine (add_le_add (min_le_left ..) (min_le_left ..)).trans ?_
     rw [← add_div]
     exact div_le_div_of_nonneg_right (v.sl_inf_sup ..) pos.le
   exact res_submod (spec hm).1 (spec hp).1 (spec hx).1 (spec hy).1 e
end Vertical
namespace Lab
open NSA Growth Tally HX HX.Obj
variable {G:Scale} {κ:HX.Sig G} {C:HX G κ} {E:Lab C}
abbrev room (Ω:NSA.Obj.{0}) [HFinite Ω] [Testable Ω] [Nonempty Ω] {V:C.Obj}
  (pos:0<V.dim):Lab C where
 Ω:=Ω
 V _:=V
 legal_V:=legalK _
 pos:=by rwa [ravg_const]
variable {Ω:NSA.Obj.{0}} [HFinite Ω] [Testable Ω] [Nonempty Ω]
variable {V:C.Obj} {pos:0<V.dim}
@[simp] theorem room_mass:(room Ω pos).mass=V.dim:=ravg_const (I:=Ω) V.dim
lemma room_mean (f:Ω->G.R) (l:Legal f) :
  (room Ω pos).mean f=ravg (λw=>f w/V.dim):=by
 rw [mean,room_mass]
 simp only [div_eq_inv_mul];rw [ravg_mul _ l]
variable (g:HPerm Ω) {p:G.R}
lemma room_perm (pos:0<V.dim) (f:Ω->G.R) (l:Legal f:=by exact byPlot _) :
    (room Ω pos).mean (λw=>f (g w))=(room Ω pos).mean f:=by
  unfold mean;rw [ravg_reindex g (legal_fun λQ _ hw=>(Current.permAt.map (legal_auto g Q)).app hw) (HEquiv.equiv g).bijective l]
namespace Cut
variable (X Y:(room Ω pos).Cut)
def pull:(room Ω pos).Cut:=⟨λw=>X (g w),
 legal_fun λQ _ hw=>X.legal.map ((Current.permAt.map (legal_auto g Q)).app hw)⟩
lemma legal_pull:Legal (pull (Ω:=Ω) (pos:=pos)):=by
 refine legal_fun λ _ q hq=>plot_fun λ _ u Z hz => ?_
 change Plot (λi=>(pull (q (u i)) (Z i)).val)
 refine plot_fun λQ r _ hw => ?_
 exact (legal_val.map (hz.reindex r)).app
  ((Current.permAt.map ((hq.reindex u).reindex r)).app hw)
lemma pull_val (w):X.pull g w=X (g w):=rfl
@[simp] theorem pull_self:X.pull 1=X:=by
 (suffices q0:∀ (w:NSA.Obj.El Ω),X.val (HEquiv.eval 1 w)=X.val w from (by rename_i qi1 qi2 qi3;have q1 := @id (∀ (w:NSA.Obj.El (room Ω pos).Ω),(pull 1 X).val w=X.val w) q0;exact pilot_eq _ _ q1));intro w;rw [HPerm.one_apply]
lemma pull_mul (h):X.pull (g*h)=(X.pull g).pull h:=by
 (suffices q0:∀ (w:NSA.Obj.El Ω),X.val (HEquiv.eval (g*h) w)=X.val (HEquiv.eval g (HEquiv.eval h w)) from (by rename_i qi1 qi2 qi3;have q1 := @id (∀ (w:NSA.Obj.El (room Ω pos).Ω),(pull (g*h) X).val w=(pull h (pull g X)).val w) q0;exact pilot_eq _ _ q1));intro w;rw [HPerm.mul_apply]
@[simp] theorem pull_dim:(X.pull g).dim=X.dim :=
 room_perm g pos (λw=>(X w).dim) (Cut.stat_dim X).leg
@[simp] theorem pull_leak:(X.pull g).leak (Y.pull g)=X.leak Y :=
 room_perm g pos (λw=>(X w).leak (Y w)) (Cut.stat_leak X Y).leg
end Cut
namespace Ray
variable (X Y:(room Ω pos).Ray)
def pull:(room Ω pos).Ray:=⟨λw=>X (g w),
 legal_fun λQ _ hw=>X.legal.map ((Current.permAt.map (legal_auto g Q)).app hw)⟩
lemma legal_pull:Legal (pull (Ω:=Ω) (pos:=pos)):=by
 refine legal_fun λ _ q hq=>plot_fun λ _ u Z hz => ?_
 change Plot (λi=>(pull (q (u i)) (Z i)).val)
 refine plot_fun λQ r _ hw => ?_
 exact (legal_val.map (hz.reindex r)).app
  ((Current.permAt.map ((hq.reindex u).reindex r)).app hw)
lemma pull_val (w):X.pull g w=X (g w):=rfl
@[simp] theorem pull_self:X.pull 1=X:=by
 (suffices q0:∀ (w:NSA.Obj.El Ω),X.val (HEquiv.eval 1 w)=X.val w from (by rename_i qi1 qi2 qi3;have q1 := @id (∀ (w:NSA.Obj.El (room Ω pos).Ω),(pull 1 X).val w=X.val w) q0;exact pilot_eq _ _ q1));intro w;rw [HPerm.one_apply]
lemma pull_mul (h):X.pull (g*h)=(X.pull g).pull h:=by
 (suffices q0:∀ (w:NSA.Obj.El Ω),X.val (HEquiv.eval (g*h) w)=X.val (HEquiv.eval g (HEquiv.eval h w)) from (by rename_i qi1 qi2 qi3;have q1 := @id (∀ (w:NSA.Obj.El (room Ω pos).Ω),(pull (g*h) X).val w=(pull h (pull g X)).val w) q0;exact pilot_eq _ _ q1));intro w;rw [HPerm.mul_apply]
@[simp] theorem pull_d2:(X.pull g).d2 (Y.pull g)=X.d2 Y :=
 room_perm g pos (λw=>(X w).d (Y w)^2) (Ray.stat_d2 X Y).leg
@[simp] theorem pull_pair:(X.pull g).pair (Y.pull g)=X.pair Y :=
 room_perm g pos (λw=>(X w).pair (Y w)) (Ray.stat_pair X Y).leg
@[simp] theorem pull_energy:(X.pull g).energy=X.energy :=
 room_perm g pos (λw=>(X w).pair (X w)) (Ray.stat_pair X X).leg
@[simp] theorem pull_tr:(X.pull g).tr=X.tr :=
 room_perm g pos (λw=>(X w).tr) (Ray.stat_tr X).leg
@[simp] theorem cut_pull (t):(X.pull g).cut t=(X.cut t).pull g:=rfl
@[simp] theorem zero_pull:(0:(room Ω pos).Ray).pull g=0:=rfl
@[simp] theorem bend_pull (f):(X.bend f).pull g=(X.pull g).bend f:=rfl
@[simp] theorem add_pull:(X+Y).pull g=X.pull g+Y.pull g:=rfl
variable {X Y}
lemma Whole.pull (h:X.Whole p):(X.pull g).Whole p:=by
 obtain ⟨r,n,m,x⟩:=h
 exact ⟨r,n,m,λw=>x (g w)⟩
lemma Near.pull (h:(OAI.NumberTheory.RankCircuits.XTR.Lab.Ray.Near p X Y)):(OAI.NumberTheory.RankCircuits.XTR.Lab.Ray.Near p (X.pull g) (Y.pull g)):=by rwa [Near,pull_d2]
end Ray
end Lab
namespace Vertical
open NSA Growth HX HX.Obj
variable {G H D:Scale} {κ:HX.Sig G} {C:HX G κ} {κ₂:HX.Sig H} {E:HX H κ₂}
variable {V:E.Obj} {O:C.Obj} (v:Vertical D V O)
variable {h l h' l':V.Sector}
def mass (h:V.Sector):=(v.pass h).dim/O.dim
lemma mass_nn (h):0<=v.mass h :=
 div_nonneg (Sub.dim_nonneg _) O.dim_nonneg
lemma mass_le (h):v.mass h<=1:=by
  unfold mass
  rcases O.dim_nonneg.eq_or_lt with e | e
  · simp [← e]
  exact (div_le_one e).mpr (Sub.dim_le _)
@[simp] theorem mass_south:v.mass v.south=0:=by simp [mass]
lemma mass_north (p:0<O.dim):v.mass v.north=1:=by simp [mass,p.ne']
lemma mass_mono (th:v.Tight h) (tl:v.Tight l) (s:h<=l) :
  v.mass h<=v.mass l :=
 div_le_div_of_nonneg_right (Sub.dim_mono (v.pass_mono th tl s)) O.dim_nonneg
lemma mass_balance (th:v.Tight h) (tl:v.Tight l) :
  v.mass (h⊓l)+v.mass (h⊔l)=v.mass h+v.mass l:=by
 unfold mass
 rw [v.pass_inf th tl,v.pass_sup th tl,←add_div,Sub.dim_inf_add_sup,add_div]
def raw (h l:V.Sector):=h.lo.leak l.hi/v.unit
lemma raw_eq (h l) :
  v.raw h l=((h⊔l).lo.leak l.hi)/v.unit:=by
 rw [raw,Sub.leak_eq,Sub.leak_eq,Sector.lo_sup,sup_assoc,sup_eq_right.mpr l.le]
lemma raw_nn (h l):0<=v.raw h l :=
 div_nonneg (Sub.leak_nonneg ..) v.unit_pos.le
lemma raw_mod (bh:v.Bound h) (bl:v.Bound l) :
  G.Mod (v.raw h l).val :=
 (v.width_mod bl.1 bh.2).mono v.coarse
lemma raw_submod (h l h' l') :
  v.raw (h⊓h') (l⊓l')+v.raw (h⊔h') (l⊔l')<=v.raw h l+v.raw h' l':=by
 unfold raw
 rw [← add_div, <- add_div]
 apply div_le_div_of_nonneg_right _ v.unit_pos.le
 simp only [Sector.lo_inf,Sector.lo_sup,Sector.hi_inf,Sector.hi_sup,Sub.leak_eq]
 rw [sup_sup_sup_comm]
 have b:h.lo⊓h'.lo⊔(l.hi⊓l'.hi)<=(h.lo⊔l.hi)⊓(h'.lo⊔l'.hi) :=
  le_inf (sup_le_sup inf_le_left inf_le_left) (sup_le_sup inf_le_right inf_le_right)
 linarith only [Sub.dim_mono b,l.hi.dim_inf_add_sup l'.hi,
  (h.lo⊔l.hi).dim_inf_add_sup (h'.lo⊔l'.hi)]
def flow (h l):=G.res (v.raw h l).val/O.dim
lemma flow_nn (bh:v.Bound h) (bl:v.Bound l):0<=v.flow h l :=
 div_nonneg (resNn (v.raw_mod bh bl) (v.raw_nn h l)) O.dim_nonneg
@[simp] theorem flow_self (h):v.flow h h=0:=by
 simp [flow,raw,Sub.leak_eq_zero.mpr h.le]
lemma flow_submod (th:v.Tight h) (tl:v.Tight l)
  (th':v.Tight h') (tl':v.Tight l') :
  v.flow (h⊓h') (l⊓l')+v.flow (h⊔h') (l⊔l')<=v.flow h l+v.flow h' l':=by
 have m {x y} (a:v.Tight x) (b:v.Tight y):=v.raw_mod (bound_tight a) (bound_tight b)
 unfold flow
 rw [← add_div, <- add_div]
 apply div_le_div_of_nonneg_right _ O.dim_nonneg
 exact res_submod (m (v.tight_inf th th') (v.tight_inf tl tl'))
  (m (v.tight_sup th th') (v.tight_sup tl tl')) (m th tl) (m th' tl')
  (v.raw_submod h l h' l')
lemma flow_ge (th:v.Tight h) (tl:v.Tight l) :
  v.mass h - v.mass l<=v.flow h l:=by
 have tt:=v.tight_sup th tl
 refine (sub_le_sub_right (v.mass_mono th tt le_sup_left) _).trans ?_
 rw [mass,mass,← sub_div,flow]
 apply div_le_div_of_nonneg_right _ O.dim_nonneg
 have e:=v.width tl tt le_sup_right
 rw [← v.raw_eq] at e
 have m:=v.raw_mod (bound_tight th) (bound_tight tl)
 apply Scale.R.le_iff.mpr
 refine AlmostLE.trans ?_ (Scale.res_approx m).le
 unfold AlmostLE
 rwa [max_comm]
lemma flow_leg {I:NSA.Obj.{0}} [Testable I] {x y:I->V.Sector}
  (a:Legal x) (b:Legal y) (c:∀ i,v.Bound (x i)) (d:∀ i,v.Bound (y i)) :
  Legal (λi=>v.flow (x i) (y i)):=by
 let z i:=G.res (v.raw (x i) (y i)).val
 have lg:Legal z:=lowerLeg v.fine (by unfold raw;exact λI_1=>plot_fun λJ r x_1 a_1=>Plot.app (Scale.legal_div_const v.unit J) (Plot.app (Plot.app (Plot.app (Sub.legal_leak J) (legal_auto V J)) (Plot.app (Plot.app (Sector.legal_lo J) (legal_auto V J)) (Plot.app (a J) ‹Plot x_1›))) (Plot.app (Plot.app (Sector.legal_hi J) (legal_auto V J)) (Plot.app (b J) ‹Plot x_1›)))) (λi=>v.raw_mod (c i) (d i))
 change Legal (λi=>z i/O.dim)
 exact legal_fun λ _ _ i=>(Scale.legal_div_const O.dim).map (lg.map i)
lemma flow_bound (live:¬ D.Tiny O.dim.val) :
  D.Mod (v.flow v.north v.south).val:=by
 have h:=(Scale.res_approx (v.bound.mono v.coarse)).symm.shrink v.coarse
 unfold flow
 rw [Scale.R.val_div,div_eq_mul_inv]
 exact Scale.Mod.mul (show D.Mod (G.res (v.raw v.north v.south).val).val from h.bounded v.bound)
  (Scale.mod_inv_of_nontiny live)
lemma dim_pos (live:¬ D.Tiny O.dim.val):0<O.dim :=
 lt_of_le_of_ne O.dim_nonneg (λe=>live (by rw [←e];exact D.tiny_zero))
end OAI.NumberTheory.RankCircuits.XTR.Vertical
end
namespace PRank
noncomputable section
open scoped Classical
open NumberField WeierstrassCurve FieldSysCommon
open Computable
namespace Build
lemma existsRE {X Y:Type} [Primcodable X] [Primcodable Y] [Inhabited Y]
   {p:X->Y->Bool} (hp:Computable₂ p):REPred (λx=>∃ y,p x y=true):=by
 let f (n:ℕ):=(Encodable.decode (α:=Y) n).getD default
 have hf:Computable f:=option_getD Computable.decode (const default)
 have h:Partrec (λx=>Nat.rfind (λn=>Part.some (p x (f n)))) :=
   Partrec.rfind (hp.comp fst (hf.comp snd)).partrec
 refine h.dom_re.of_eq (λx => ?_)
 refine Nat.rfind_dom.trans ?_
 constructor
 · rintro ⟨n,hn,_⟩
   exact ⟨f n,by exact (Part.mem_some_iff.mp hn).symm⟩
 rintro ⟨y,hy⟩
 exact ⟨Encodable.encode y,by simp [f,hy],λ _=>trivial⟩
lemma encodeEqC {Y:Type} [Primcodable Y] :
  Computable₂ (λa b:Y=>Encodable.encode a == Encodable.encode b) :=
 (Primrec.beq.to_comp.comp (Primrec.encode.to_comp.comp fst)
  (Primrec.encode.to_comp.comp snd)).to₂
lemma graphRE {X Y Z:Type} [Primcodable X] [Primcodable Y] [Primcodable Z] [Inhabited Y]
  {p:X->Y->Bool} (hp:Computable₂ p) {g:Y->Z} (hg:Computable g) :
  REPred λt:X×Z=>∃ y,p t.1 y=true/\g y=t.2:=by
 let c (t:X×Z) (y:Y):=p t.1 y && Encodable.encode (g y) == Encodable.encode t.2
 have hc:Computable₂ c:=(Primrec.and.to_comp.comp
  (hp.comp (fst.comp fst) snd) (encodeEqC.comp (hg.comp snd) (snd.comp fst))).to₂
 exact (existsRE hc).of_eq (λt=>by simp [c])
def test (T:Ops) (p:Input×ℕ) (v:Data×Large) :=
 small T p.1 p.2 v.1 && large T p.2 v.1 v.2
lemma testC (T:Ops):Computable₂ (test T):=by
 have t:Computable (λp:(Input×ℕ)×(Data×Large)=>p.1.1):=fst.comp fst
 have m:Computable (λp:(Input×ℕ)×(Data×Large)=>p.1.2):=snd.comp fst
 exact (Primrec.and.to_comp.comp (smallC T t m (fst.comp snd))
  (largeC T m (fst.comp snd) (snd.comp snd))).to₂
end Build
lemma build:BuildSpec:=by
 obtain ⟨T⟩:=ops
 refine ⟨_,Build.graphRE (Build.testC T) Build.outputC,?_⟩
 intro K _ _ a l ha b c d e f E hE m hm
 constructor
 · obtain ⟨w,hw,M,hM,μ,hμ⟩:=Build.small_exists T ha b c d e f hm
   obtain ⟨u,hu⟩:=Build.large_exists T hμ hm
   refine ⟨Build.output (w,u),(w,u),?_⟩
   exact ⟨(Bool.and_eq_true _ _).mpr ⟨hw,hu⟩,rfl⟩
 rintro t ⟨⟨w,u⟩,h⟩
 simp only [Build.test,Bool.and_eq_true] at h
 obtain ⟨⟨hw,hu⟩,rfl⟩:=h
 exact Build.sound ha hm hw hu
end
end PRank
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA.Pin21
open OAI.NumberTheory.RankCircuits.NSA
open OAI.NumberTheory.RankCircuits.Growth
namespace OAI.NumberTheory.RankCircuits.XTR.Lab
open NSA Growth Tally HX HX.Obj
variable {G:Scale} {κ:HX.Sig G} {C:HX G κ} {E:Lab C}
variable {H:Scale} {κ':HX.Sig H} {C':HX H κ'} {D:Lab C'}
variable {p:G.R} {q:H.R}
structure Green {L:Type*} [Lattice L] [BoundedOrder L] (a a' b b' c:L):Prop where
 left:IsCompl a a'
 right:IsCompl b b'
 ports:Ports a b b'
 horn:a⊓b<=c
lemma green {L:Type*} [Lattice L] [BoundedOrder L] {a a' c:L}
  (h:IsCompl a a') (k:a<=c):Green a a' a a' c :=
 ⟨h,h,by simp [Ports],by simpa⟩
abbrev Go (p:G.R) (a a' b b' c:E.Cut) :=
 Green (wall p a) (wall p a') (wall p b) (wall p b') (wall p c)
structure Cable (E:Lab C) (p:G.R) (D:Lab C') (q:H.R) (L:(fixed ℝ)) where
 aligned:(Grow q.val p.val 1)/\(Grow p.val q.val 1)
 link:E.Cut->D.Cut->Prop
 top:link ⊤ ⊤
 bot:link ⊥ ⊥
 budget:0<=L/\(Grow p.val L 1)
 len {a u}:link a u->(AlmostLE p.val u.dim.val (L*a.dim.val))
 go:∀ {a a' b b' c u u' v v' w},link a u->link a' u'→link b v->link b' v' →
  link c w->Go p a a' b b' c->Go q u u' v v' w
lemma Ray.cut_zero (t:(fixed ℝ)) :
  (0:E.Ray).cut t=if t<=0 then ⊤ else ⊥ := by
 apply Cut.injective;funext w
 split_ifs <;> simp_all only [Ray.cut,Ray.zero_val,Cut.top_val,Cut.bot_val,Flag.cut_zero,↓reduceIte]
namespace Cable
variable {L:(fixed ℝ)} {F:Bay E p} {P:Cable E p D q L}
variable {X X' Y Y' Z Z':E.Ray} {U U' V V' W W':D.Ray}
lemma complementary {a a'} {u u'} (x:P.link a u) (y:P.link a' u')
  (h:IsCompl (wall p a) (wall p a')) :
  IsCompl (wall q u) (wall q u') :=
 (P.go x y x y x (green h le_rfl)).left
lemma mono {a a' c} {u u' w} (x:P.link a u) (y:P.link a' u') (z:P.link c w)
  (h:IsCompl (wall p a) (wall p a')) (le:wall p a<=wall p c) :
  wall q u<=wall q w:=by
 simpa using (P.go x y x y z (green h le)).horn
lemma congr {a a' c} {u u' w} (x:P.link a u) (y:P.link a' u') (z:P.link c w)
  (h:IsCompl (wall p a) (wall p a')) (e:wall p a=wall p c) :
  wall q u=wall q w :=
 le_antisymm (mono x y z h e.le) (mono z y x (e ▸ h) e.ge)
structure Wire (P:Cable E p D q L) (X:E.Ray) (U:D.Ray):Prop where
 src:X.Whole p
 dst:U.Whole q
 cut (i:(fixed ℤ)):P.link (X.cut i) (U.cut i)
structure Twin (P:Cable E p D q L) (F:Bay E p) (X X':E.Ray) (U U':D.Ray):Prop where
 wave:F.Wave X X'
 fst:P.Wire X U
 snd:P.Wire X' U'
namespace Twin
lemma symm (x:P.Twin F X X' U U'):P.Twin F X' X U' U :=
 ⟨x.wave.symm,x.snd,x.fst⟩
lemma eq (x:P.Twin F X X' U U') (y:P.Wire Y V) (e:(OAI.NumberTheory.RankCircuits.XTR.Lab.Ray.Near p X Y)):(OAI.NumberTheory.RankCircuits.XTR.Lab.Ray.Near q U V) :=
 Ray.near_of_high x.fst.dst y.dst (λi =>
  congr (x.fst.cut i) (x.snd.cut _) (y.cut i) (x.wave.compl i)
   (e.high x.fst.src.integral y.src.integral i))
lemma compl (x:P.Twin F X X' U U'):Ray.OppBits q U U' :=
 λi=>complementary (x.fst.cut i) (x.snd.cut _) (x.wave.compl i)
lemma green (x:P.Twin F X X' U U') (y:P.Twin F Y Y' V V')
  {c w} (z:P.link c w) (i j:(fixed ℤ)) (le:X.high p i⊓Y.high p j<=wall p c) :
  Green (U.high q i) (U'.high q (1-i)) (V.high q j) (V'.high q (1-j)) (wall q w) :=
 P.go (x.fst.cut i) (x.snd.cut _) (y.fst.cut j) (y.snd.cut _) z
  ⟨x.wave.compl i,y.wave.compl j,x.wave.split y.wave i j,le⟩
lemma split (x:P.Twin F X X' U U') (y:P.Twin F Y Y' V V') :
  Ray.SplitBits q U V V' :=
 λi j=>(x.green y (x.fst.cut i) i j inf_le_left).ports
lemma horn (x:P.Twin F X X' U U') (y:P.Twin F Y Y' V V') (z:P.Wire Z W)
  (h:Ray.Horn p X Y Z):Ray.Horn q U V W :=
 λi j=>(x.green y (z.cut _) i j (h i j)).horn
end Twin
def bay (P:Cable E p D q L) (F:Bay E p):Bay D q where
 seed U U':=∃ X X',P.Twin F X X' U U'
 symm:=by rintro _ _ ⟨_,_,h⟩;exact ⟨_,_,h.symm⟩
 mild:=by rintro _ _ ⟨_,_,h⟩;exact h.fst.dst.mild
 splits:=by
  rintro _ _ _ _ ⟨_,_,x⟩ ⟨_,_,y⟩
  exact Ray.split_of_bits y.compl (x.split y) y.fst.dst y.snd.dst x.fst.dst
lemma Twin.out (x:P.Twin F X X' U U'):(P.bay F).Wave U U' :=
 ⟨(P.bay F).beam ⟨_,_,x⟩,x.fst.dst,x.snd.dst⟩
lemma Twin.add (x:P.Twin F X X' U U') (y:P.Twin F Y Y' V V')
  (z:P.Twin F Z Z' W W') (e:(OAI.NumberTheory.RankCircuits.XTR.Lab.Ray.Near p (X+Y) Z)) :
  (OAI.NumberTheory.RankCircuits.XTR.Lab.Ray.Near q (U+V) W):=by
 obtain ⟨h,k⟩:=(x.wave.add_iff y.wave z.wave).mp e
 exact (x.out.add_iff y.out z.out).mpr ⟨x.horn y z.fst h,x.symm.horn y.symm z.snd k⟩
lemma Wire.zero:P.Wire 0 0 :=
 ⟨.zero,.zero,λi=>by
  rw [Ray.cut_zero,Ray.cut_zero];split;exact P.top;exact P.bot⟩
lemma Twin.zero:P.Twin F 0 0 0 0:=⟨.zero,.zero,.zero⟩
lemma Wire.box (x:P.Wire X U) :
  ∃ r:(fixed ℤ),0<=r/\(Grow p.val ((r:(fixed ℝ))) 1)/\X.ZBox r/\U.ZBox r:=by
 obtain ⟨r,n,m,a⟩:=x.src
 obtain ⟨s,l,k,b⟩:=x.dst
 rcases le_total r s with h|h
 · exact ⟨s,l,by (exact Grow.expand k P.aligned.right),a.mono h,b⟩
 · exact ⟨r,n,m,a,b.mono h⟩
end Cable
private lemma lab_minInt {I:NSA.Obj.{0}} [HFinite I] [Nonempty I] (u:Arr I (fixed ℤ)) :
    ∃ a, ∀ i,u a<=u i:=by
  have f:HFinite I:=inferInstance
  have n:Nonempty I:=inferInstance
  revert f n
  refine (ask (ad (ad start I) u) _ (by
    constructor
    repeat' first
      | apply here | apply hereD | apply here1 | apply here2
      | (solve | repeat' first | apply here | apply hereD | apply backV | rfl)
      | apply constV | apply emptyV | apply pushV
      | apply typeV | apply dataD | apply mapV | apply mapV₂ | apply propV | apply eqV
      | apply impV | apply factV | apply inhabitedV | apply everyV | apply someV
      | (intro;apply laterV)
      | (dsimp +instances only [im,Sigma.casesOn];rfl) | rfl
    all_goals first | exact prev here | exact prev (prev here) | rfl)).use ?_
  rintro ⟨⟨_,J⟩,v⟩ f n
  exact Finite.exists_min _
lemma Curve.threshold (f:Curve G) {r:(fixed ℤ)} (n:0<=r) (m:G.Mod r) (t:(fixed ℝ)) :
   ∃ j:(fixed ℤ), ∀ i:(fixed ℤ), -r <= i->i<=r->(t<=f i↔j <= i):=by
 let I:=ZSeg (-r) r
 have:G.Small I:=ZSeg.small _ _ (by rw [hintCast_neg];(exact Grow.negLeft m)) m
 have:Testable I:=Scale.Small.testable G I
 have:=G.small_hFinite I
 have:Nonempty I:=⟨ZSeg.mk r ((neg_nonpos.mpr n).trans n) le_rfl⟩
 let g (i:I):=if t<=f (ZSeg.val i) then ZSeg.val i else r+1
 have:∃ a, ∀ i,g a<=g i:=by
   have lg:Legal g:=legal_fun λQ _ hi =>
    have v:=ZSeg.legal_val.map hi
    plot_ite (legal_truth.map (Lift.plot_map₂ (λa b:ℝ=>a<=b) (legal_auto t Q)
     (f.legal.map (Lift.plot_map (λi:ℤ=>(i:ℝ)) v)))) v (legal_auto (r+1) Q)
   obtain ⟨u,e⟩:=lg.internal
   rw [e]
   exact lab_minInt u
 obtain ⟨a,h⟩:=this
 refine ⟨g a,λi l u=>⟨λk => ?_,λk => ?_⟩⟩
 · refine (h (ZSeg.mk i l u)).trans ?_
   unfold g;simp [k]
 · unfold g at k;split at k
   · exact le_trans (by assumption) (f.mono (show (ZSeg.val a:(fixed ℝ)) <= i from hintCast_le.mpr k))
   · (linarith only [u,k])
lemma Ray.bend_cut {f:Curve G} {r:(fixed ℤ)} {X:E.Ray} (x:X.ZBox r) {t:(fixed ℝ)} {j:(fixed ℤ)}
  (e:∀ i:(fixed ℤ), -r <= i->i<=r->(t<=f i↔j <= i)) :
  (X.bend f).cut t=X.cut j:=by
 apply Cut.injective;funext w;dsimp only [Ray.cut,Ray.bend_val]
 (suffices q0:∀ (x13:NSA.Obj.El (fixed ℝ)), ∀ (y:NSA.Obj.El (fixed ℝ)),(Scale.Mod G x13)->(Scale.Mod G y)->(@And (@Eq (NSA.Obj.El (fixed ℝ)) (hintCast (hfloor x13)) x13) (@And (@LE.le (NSA.Obj.El (fixed ℝ)) _ (hintCast (-r)) x13) (x13<=hintCast r))) -> @Iff (t<=f.run x13) (@LE.le (NSA.Obj.El (fixed ℝ)) _ (hintCast j) x13) from (by have q1 := @Stage.Eval.x G κ C (E.V w) (X.val w) (X.val w) (stageOf (X.val w) (X.val w));have q2:=Stage.Mark.eq_iff (@Stage.Eval.cut G κ C _ _ _ _ _ _ (@Stage.Eval.rescore G κ C _ _ _ _ _ _ (@Stage.Eval.x G κ C _ _ _ _) _ (@Curve.mono G f) (@Curve.mod G f) (@Curve.legal G f)) t) (Stage.Eval.cut q1 (hintCast j));have q3:=Stage.usingHyp _ (Stage.Two.goal q2) (@Stage.Two.hyp G κ C _ _ _ _ _ _ (@stage_ZOn G κ C _ _ _ _ _ _ q1 _ r)) (x w);exact Stage.finish _ q3 q0))
 rintro z _ _ _ ⟨h,a,b⟩
 rw [← h,e,hintCast_le]
 · rw [← h] at a;exact hintCast_le.mp a
 · rw [← h] at b;exact hintCast_le.mp b
lemma Ray.bend_cuts {X:E.Ray} (x:X.Whole p) (f:Curve G) (t:(fixed ℝ)) :
  ∃ j:(fixed ℤ),(X.bend f).cut t=X.cut j:=by
 obtain ⟨r,n,m,z⟩:=x
 obtain ⟨j,e⟩:=f.threshold n (by (exact Grow.expand m (Scale.R.mod p))) t
 exact ⟨j,bend_cut z e⟩
namespace Cable
variable {L:(fixed ℝ)} {F:Bay E p} {P:Cable E p D q L}
variable {X X' Y Y' Z Z':E.Ray} {U U' V V' W W':D.Ray}
variable {f:Curve G} {g:Curve H}
lemma Wire.link_bend (x:P.Wire X U) (eq:f.run=g.run) (t:(fixed ℝ)) :
  P.link ((X.bend f).cut t) ((U.bend g).cut t):=by
 obtain ⟨r,n,m,a,b⟩:=x.box
 obtain ⟨j,e⟩:=f.threshold n (by (exact Grow.expand m (Scale.R.mod p))) t
 rw [Ray.bend_cut a e]
 rw [eq] at e
 rw [Ray.bend_cut b e]
 exact x.cut _
lemma match_tame (P:Cable E p D q L) (eq:f.run=g.run) (t:f.Tame p):g.Tame q:=by
 intro x h
 rw [← eq]
 have a:=P.aligned
 exact (t (x:=x) (h.expand a.right)).expand a.left
lemma Wire.bend (x:P.Wire X U) (eq:f.run=g.run) (t:f.Tame p) (w:f.Whole) :
   P.Wire (X.bend f) (U.bend g) :=
 ⟨x.src.bend t w,x.dst.bend (P.match_tame eq t) (by intro;rw [← eq];exact w _),
   λ _=>x.link_bend eq _⟩
lemma Twin.bend (x:P.Twin F X X' U U') (eq:f.run=g.run) (t:f.Tame p) (w:f.Whole) :
  P.Twin F (X.bend f) (X'.bend f.flip) (U.bend g) (U'.bend g.flip) :=
 ⟨x.wave.bend t w,x.fst.bend eq t w,x.snd.bend (by funext;simp only [Curve.flip_run,eq]) t.flip w.flip⟩
end Cable
end OAI.NumberTheory.RankCircuits.XTR.Lab
end
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA
open Pin21
open OAI.NumberTheory.RankCircuits.Growth
namespace OAI.NumberTheory.RankCircuits.XTR.Lab
open NSA Growth Tally HX HX.Obj
variable {G:Scale} {κ:HX.Sig G} {C:HX G κ} {E:Lab C}
structure Tray (E:Lab C) where
 box:∀ w,(E.V w).Sector
 legal:Legal box
 pos:0<ravg (λw=>(box w).obj.dim)
namespace Tray
variable (s:Tray E)
abbrev lab:Lab C where
 Ω:=E.Ω
 V w:=(s.box w).obj
 legal_V:=legal_fun λ _ _ hw =>
  (Sector.legal_obj.map (E.legal_V.map hw)).app (s.legal.map hw)
 pos:=s.pos
def lo:E.Cut:=⟨λw=>(s.box w).lo,
 legal_fun λ _ _ hw=>(Sector.legal_lo.map (E.legal_V.map hw)).app (s.legal.map hw)⟩
def hi:E.Cut:=⟨λw=>(s.box w).hi,
 legal_fun λ _ _ hw=>(Sector.legal_hi.map (E.legal_V.map hw)).app (s.legal.map hw)⟩
def up (a:s.lab.Cut):E.Cut :=
 ⟨λw=>(s.box w).up (a w),
  legal_fun λ _ _ hw=>((Sector.legal_up.map (E.legal_V.map hw)).app (s.legal.map hw)).app (a.legal.map hw)⟩
def down (x:E.Cut):s.lab.Cut :=
 ⟨λw=>(s.box w).down (x w),
  legal_fun λ _ _ hw=>((Sector.legal_down.map (E.legal_V.map hw)).app (s.legal.map hw)).app (x.legal.map hw)⟩
def see (X:E.Ray):s.lab.Ray :=
 ⟨λw=>(s.box w).see (X w),
  legal_fun λ _ _ hw=>((Sector.legal_see.map (E.legal_V.map hw)).app (s.legal.map hw)).app (X.legal.map hw)⟩
lemma legal_up:Legal s.up:=by
 refine legal_fun λ _ z hz => ?_
 change Plot (λi=>(s.up (z i)).val)
 refine plot_fun λQ u _ hw => ?_
 exact ((Sector.legal_up.map (E.legal_V.map hw)).app (s.legal.map hw)).app
  ((Cut.legal_val.map (hz.reindex u)).app hw)
lemma legal_see:Legal s.see:=by
 refine legal_fun λ _ z hz => ?_
 change Plot (λi=>(s.see (z i)).val)
 refine plot_fun λQ u _ hw => ?_
 exact ((Sector.legal_see.map (E.legal_V.map hw)).app (s.legal.map hw)).app
  ((Ray.legal_val.map (hz.reindex u)).app hw)
lemma see_val (X w):s.see X w=(s.box w).see (X w):=rfl
lemma up_inf (a b):s.up (a⊓b)=s.up a⊓s.up b:=rfl
lemma up_sup (a b):s.up (a⊔b)=s.up a⊔s.up b:=rfl
lemma up_down (a):s.up (s.down a)=a⊓s.hi⊔s.lo:=rfl
lemma up_down' (a):s.up (s.down a)=(a⊔s.lo)⊓s.hi:=by
 (suffices q0:∀ (w:NSA.Obj.El E.Ω),Sector.up (s.box w) (Sector.down (s.box w) (a.val w))=(a.val w⊔(s.box w).lo)⊓(s.box w).hi from (by have q1 := @id (∀ (w:NSA.Obj.El E.Ω),(up s (down s a)).val w=((a⊔lo s)⊓hi s).val w) q0;exact Cut.pilot_eq _ _ q1));exact λ _=>Sector.up_down' ..
@[simp] theorem down_top:s.down ⊤ = ⊤ := by (suffices q0:∀ (w:NSA.Obj.El E.Ω),Sector.down (s.box w) ⊤ = ⊤ from (by have q1 := @id (∀ (w:NSA.Obj.El (lab s).Ω),(down s ⊤).val w=Cut.val ⊤ w) q0;exact Cut.pilot_eq _ _ q1));intro;exact Sector.down_top _
@[simp] theorem down_bot:s.down ⊥ = ⊥ := by (suffices q0:∀ (w:NSA.Obj.El E.Ω),Sector.down (s.box w) ⊥ = ⊥ from (by have q1 := @id (∀ (w:NSA.Obj.El (lab s).Ω),(down s ⊥).val w=Cut.val ⊥ w) q0;exact Cut.pilot_eq _ _ q1));intro;exact Sector.down_bot _
@[simp] theorem see_cut (X t):(s.see X).cut t=s.down (X.cut t):=rfl
def share:=s.lab.mass/E.mass
lemma rebase (f):s.share*s.lab.mean f=E.mean f:=by
 unfold share mean
 field_simp [s.lab.mass_pos.ne']
lemma share_eq:s.share=s.hi.dim - s.lo.dim:=by
 have l:Legal (λw=>(s.box w).obj.dim) :=
  legal_fun λ _ _ hw=>HX.Obj.legal_dim.map ((Sector.legal_obj.map (E.legal_V.map hw)).app (s.legal.map hw))
 change E.stat _ l=_
 exact (eval_stat l).same ((Cut.stat_dim s.hi).sub (Cut.stat_dim s.lo))
  (λw=>Sector.dim_obj (s.box w))
lemma share_pos:0<s.share :=
 div_pos s.lab.mass_pos E.mass_pos
lemma small:s.share<=1:=by (linarith only [Cut.dim_nonneg s.lo,share_eq s,Cut.unit s.hi])
lemma leak_up (a b):(s.up a).leak (s.up b)=s.share*a.leak b:=by
 unfold Cut.leak
 rw [rebase]
 congr 1;funext;exact Sector.leak_up ..
lemma dim_down (a):s.share*(s.down a).dim<=a.dim:=by
 unfold Cut.dim;rw [rebase]
 exact (stat_mean E _ (Cut.stat_dim (s.down a)).leg).le (stat_mean E _ (Cut.stat_dim a).leg) (λw=>by
  dsimp only [down];rw [Sector.dim_down]
  exact (sub_le_self _ (Sub.dim_nonneg _)).trans (Sub.dim_mono inf_le_left))
lemma zbox {r} {X:E.Ray} (h:X.ZBox r):(s.see X).ZBox r:=by
 intro w
 rw [see_val]
 refine ⟨λt => ?_,⟨λl => ?_,λl => ?_⟩⟩
 · rw [Sector.cut_see,Sector.cut_see,(h w).integral t]
 · rw [Sector.cut_see,(h w).within.low l,Sector.down_top]
 · rw [Sector.cut_see,(h w).within.high l,Sector.down_bot]
lemma whole {p} {X:E.Ray}:X.Whole p->(s.see X).Whole p :=
 λ⟨r,n,m,x⟩=>⟨r,n,m,s.zbox x⟩
variable {p:G.R}
def Wide (p:G.R):=(Grow p (s.share⁻¹) 1)
variable {s} (h:s.Wide p)
include h
lemma Wide.up_wall {a b}:wall p (s.up a)<=wall p (s.up b) ↔
   wall p a<=wall p b:=by
 rw [wall_le,wall_le,Cut.Below,Cut.Below,s.leak_up a b]
 constructor
 · intro u
   simpa only [← mul_assoc,inv_mul_cancel₀ s.share_pos.ne',one_mul] using u.tiny_by h
 · intro u
   exact u.tiny_by (Grow.of_nonneg_le s.share_pos.le s.small)
lemma Wide.up_eq {a b}:wall p (s.up a)=wall p (s.up b) ↔
 wall p a=wall p b:=by rw [le_antisymm_iff,h.up_wall,h.up_wall,← le_antisymm_iff]
end Tray
end OAI.NumberTheory.RankCircuits.XTR.Lab
end
noncomputable section
open OAI.NumberTheory.RankCircuits.Growth
namespace OAI.NumberTheory.RankCircuits.XTR.Lab
open NSA Growth Tally HX HX.Obj
variable {G:Scale} {κ:HX.Sig G} {C:HX G κ} {E:Lab C}
lemma green_iff {L:Type*} [Lattice L] [BoundedOrder L] [IsModularLattice L]
    (a a' b b' c:L) :
    Green a a' b b' c↔IsCompl a a'∧IsCompl b b' ∧
      a'⊔(a⊓b')⊔(a⊓b⊓c) = ⊤ := by
  rw [sup_assoc]
  constructor
  · rintro ⟨x,y,p,h⟩
    refine ⟨x,y,?_⟩
    rw [inf_eq_left.mpr h,sup_comm (a⊓b')]
    exact top_unique (x.symm.sup_eq_top.ge.trans (sup_le_sup_left p _))
  rintro ⟨x,y,e⟩
  have u:a⊓b'⊔a⊓b⊓c<=a :=
    sup_le inf_le_left (inf_le_left.trans inf_le_left)
  have g:a<=a⊓b'⊔a⊓b⊓c:=by
    calc
      _=(a⊓b'⊔a⊓b⊓c⊔a')⊓a:=by rw [sup_comm,e,top_inf_eq]
      _<=_:=by simpa [x.symm.inf_eq_bot] using sup_inf_le_assoc_of_le a' u
  rw [sup_comm] at g
  refine ⟨x,y,g.trans (sup_le_sup_right inf_le_left _),?_⟩
  refine (inf_le_inf g le_rfl).trans ((sup_inf_le_assoc_of_le _
    (inf_le_left.trans inf_le_right)).trans ?_)
  rw [inf_assoc a b',y.symm.inf_eq_bot,inf_bot_eq,sup_bot_eq]
  exact inf_le_right
lemma legBad (a a' b b' c:E.Cut):Legal (λw=>bad (a w) (a' w) (b w) (b' w) (c w)) :=
 legal_fun λQ _ hw =>
  (((((legal_bad.map (E.legal_V.map hw)).app (a.legal.map hw)).app (a'.legal.map hw)).app
   (b.legal.map hw)).app (b'.legal.map hw)).app (c.legal.map hw)
def stain (a a' b b' c:E.Cut) :=
 E.stat (λw=>bad (a w) (a' w) (b w) (b' w) (c w)) (legBad a a' b b' c)
lemma sumTiny {p a b:G.R} (u:0<=a) (v:0<=b) :
   Much p (a+b) 1↔Much p a 1/\Much p b 1 :=
 ⟨λh=>⟨h.of_bound u (le_add_of_nonneg_right v),h.of_bound v (le_add_of_nonneg_left u)⟩,
  λh=>h.1.add h.2⟩
lemma go_iff (p:G.R) (a a' b b' c:E.Cut) :
  Go p a a' b b' c↔(Much p (stain a a' b b' c) 1):=by
 let z:=a'⊔(a⊓b')⊔(a⊓b⊓c)
 have e:stain a a' b b' c =
   ((a⊓a').dim+(1 - (a⊔a').dim)) +
   ((b⊓b').dim+(1 - (b⊔b').dim))+(1 - z.dim):=by
  unfold stain z;(suffices q0:∀ (w:NSA.Obj.El E.Ω),bad (a.val w) (a'.val w) (b.val w) (b'.val w) (c.val w)=Sub.dim (a.val w⊓a'.val w)+(dim (E.V w) - Sub.dim (a.val w⊔a'.val w))+(Sub.dim (b.val w⊓b'.val w)+(dim (E.V w) - Sub.dim (b.val w⊔b'.val w)))+(dim (E.V w) - Sub.dim (a'.val w⊔a.val w⊓b'.val w⊔a.val w⊓b.val w⊓c.val w)) from (by have q20:=λ(q1:Probe)=>have q18:=(λ(q2:Probe) (q3:NSA.Obj.El (Arr q2.obj q1.obj)) (q4:NSA.Obj.El q2.obj->NSA.Obj.El E.Ω) (q5:Plot q4)=>have q6:=(Plot.app (@legal_bad G κ C q2) (Plot.app (@legal_V G κ C E q2) q5) :);have q7:=(@legal_auto _ _ _ (@Cut.instAllLegal G κ C E) a q2 :);have q8:=(Plot.app (Plot.app (@Cut.legal_val G κ C E q2) q7) q5 :);have q9:=(@legal_auto _ _ _ (@Cut.instAllLegal G κ C E) a' q2 :);have q10:=(Plot.app (Plot.app (@Cut.legal_val G κ C E q2) q9) q5 :);have q11:=(@legal_auto _ _ _ (@Cut.instAllLegal G κ C E) b q2 :);have q12:=(Plot.app (Plot.app (@Cut.legal_val G κ C E q2) q11) q5 :);have q13:=(@legal_auto _ _ _ (@Cut.instAllLegal G κ C E) b' q2 :);have q14:=(Plot.app (Plot.app (@Cut.legal_val G κ C E q2) q13) q5 :);have q15:=(Plot.app (Plot.app (Plot.app (Plot.app q6 q8) q10) q12) q14 :);have q16:=(@legal_auto _ _ _ (@Cut.instAllLegal G κ C E) c q2 :);have q17:=(Plot.app (Plot.app (@Cut.legal_val G κ C E q2) q16) q5 :);(Plot.app q15 q17 :) :);(@plot_fun q1 (λi=>NSA.Obj.El E.Ω) (λi x=>Scale.R G) (internalSpace Dyn) (Space.witness (internalSpace Dyn)) (λi=>instLawElInternalSpaceDyn E.Ω) (λi x=>Scale.instLawRWitnessInternalSpaceDyn G) (λi w=>bad (a.val w) (a'.val w) (b.val w) (b'.val w) (c.val w)) q18 :);have q21:=Stat.sub (@stat_one G κ C E) (@Cut.stat_dim G κ C E (a⊔a'));have q22:=Stat.sub (@stat_one G κ C E) (@Cut.stat_dim G κ C E (b⊔b'));have q23:=Stat.add (Stat.add (@Cut.stat_dim G κ C E (a⊓a')) q21) (Stat.add (@Cut.stat_dim G κ C E (b⊓b')) q22);have q24:=Stat.sub (@stat_one G κ C E) (@Cut.stat_dim G κ C E (a'⊔a⊓b'⊔a⊓b⊓c));exact Stat.same (eval_stat q20) (Stat.add q23 q24) (id q0)));intro;rfl
 simp only [Go,green_iff,isCompl_iff,disjoint_iff,codisjoint_iff,
  <- wall_inf,← wall_sup,wall_eq_bot,wall_eq_top]
 have h:=z.unit;unfold z at e h
 have r:=(a⊓a').dim_nonneg
 have s:=sub_nonneg.mpr (a⊔a').unit
 have t:=(b⊓b').dim_nonneg
 have u:=sub_nonneg.mpr (b⊔b').unit
 have eq (x:G.R):Much p (1-x) 1↔AlmostEq p x 1 :=
  ⟨λh=>(show AlmostEq p 1 x from h).symm,λh=>h.symm⟩
 rw [e,sumTiny (add_nonneg (add_nonneg r s) (add_nonneg t u)) (sub_nonneg.mpr h),
  sumTiny (add_nonneg r s) (add_nonneg t u),sumTiny r s,sumTiny t u]
 simp only [eq,show ∀ x:G.R,AlmostEq p x 0↔Much p x 1 from λx =>
   by rw [AlmostEq,sub_zero],and_assoc]
lemma bad_bounds {V:C.Obj} (a a' b b' c:V.Sub) :
    0<=bad a a' b b' c/\bad a a' b b' c<=5*V.dim:=by
  have bd (u:V.Sub):0<=u.dim/\u.dim<=V.dim :=
    ⟨u.dim_nonneg,by simpa using Sub.dim_mono (le_top (a:=u))⟩
  unfold bad apart
  (constructor <;> first | assumption | positivity | linarith only [(bd (a⊔a')).left,(bd (b⊔b')).left,(bd (a'⊔a⊓b'⊔a⊓b⊓c)).left,(bd (a⊓a')).right,(bd (b⊓b')).right,(bd (a⊓a')).left,(bd (b⊓b')).left,(bd (a⊔a')).right,(bd (b⊔b')).right,(bd (a'⊔a⊓b'⊔a⊓b⊓c)).right])
end OAI.NumberTheory.RankCircuits.XTR.Lab
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XTR.Lab
open NSA Growth Tally HX HX.Obj
variable {G:Scale} {κ:HX.Sig G} {C:HX G κ} {E:Lab C}
variable {H:Scale} {κ':HX.Sig H} {C':HX H κ'} {D:Lab C'}
variable {p:G.R} {q:H.R}
structure Parse (p:G.R) (q:H.R) (rel:E.Cut->D.Cut->Prop):Prop where
 top:rel ⊤ ⊤
 bot:rel ⊥ ⊥
 inf {a b u v}:rel a u -> rel b v -> rel (a⊓b) (u⊓v)
 sup {a b u v}:rel a u -> rel b v -> rel (a⊔b) (u⊔v)
 mono {a b u v}:rel a u -> rel b v->wall p a<=wall p b->wall q u<=wall q v
namespace Parse
variable {rel:E.Cut->D.Cut->Prop} (h:Parse p q rel)
include h
lemma eq {a b u v} (x:rel a u) (y:rel b v)
  (e:wall p a=wall p b):wall q u=wall q v :=
 le_antisymm (h.mono x y e.le) (h.mono y x e.ge)
lemma compl {a b u v} (x:rel a u) (y:rel b v)
  (e:IsCompl (wall p a) (wall p b)):IsCompl (wall q u) (wall q v):=by
 simp only [isCompl_iff,disjoint_iff,codisjoint_iff,← wall_inf,← wall_sup,
  <- wall_bot,← wall_top] at e ⊢
 exact ⟨h.eq (h.inf x y) h.bot e.1,h.eq (h.sup x y) h.top e.2⟩
lemma go {a a' b b' c u u' v v' w} (x:rel a u) (x':rel a' u')
  (y:rel b v) (y':rel b' v') (z:rel c w)
  (g:Go p a a' b b' c):Go q u u' v v' w:=by
 refine ⟨h.compl x x' g.left,h.compl y y' g.right,?_,?_⟩
 · exact h.mono x (h.sup (h.inf x y) (h.inf x y')) g.ports
 · exact h.mono (h.inf x y) z g.horn
end Parse
end OAI.NumberTheory.RankCircuits.XTR.Lab
end
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA.Pin21
open OAI.NumberTheory.RankCircuits.NSA
open OAI.NumberTheory.RankCircuits.Growth
open OAI.NumberTheory.RankCircuits.Tropic
open OAI.NumberTheory.RankCircuits.Tropic.Steps
namespace OAI.NumberTheory.RankCircuits.XTR.Vertical
open NSA Growth HX HX.Obj
variable {G H D:Scale} {κ:HX.Sig G} {C:HX G κ} {κ₂:HX.Sig H} {E:HX H κ₂}
variable {V:E.Obj} {O:C.Obj} (v:Vertical D V O)
def logF (x:(fixed ℝ)):=hlog (1+max x 0)
lemma legal_logF:Legal logF:=by
 exact legal_fun λJ _ h=>Lift.plot_map Real.log
  (Lift.plot_map₂ (λa b:ℝ=>a+b) (legal_auto (1:fixed ℝ) J)
   (Lift.plot_map₂ (λa b:ℝ=>max a b) h (legal_auto (0:fixed ℝ) J)))
lemma logF_bounds (x):0<=logF x/\logF x <= max x 0:=by
 unfold logF
 (refine (ask (ad start x) _).use ?_;rintro ⟨_,x⟩)
 exact ⟨Real.log_nonneg (by simp),(Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)⟩
lemma logF_tangent (x y) :
  (logF y - logF x)*(1+max x 0) <= max y 0 - max x 0:=by
 unfold logF
 (refine (ask (ad (ad start y) x) _).use ?_;rintro ⟨⟨_,y⟩,x⟩)
 change (Real.log (1+max y 0) - Real.log (1+max x 0))*(1+max x 0) <= max y 0 - max x 0
 rw [← Real.log_div (by positivity) (by positivity)]
 rw [← le_div_iff₀ (by positivity)]
 refine (Real.log_le_sub_one_of_pos (by positivity)).trans ?_
 field_simp
 linarith
lemma logF_lip (x y):logF y - logF x <= |y - x| := by
 by_cases e:logF y - logF x<=0
 · exact e.trans (abs_nonneg ..)
 apply (le_mul_of_one_le_right (le_of_not_ge e)
  (show 1<=(1+max x 0) from le_add_of_nonneg_right (le_max_right ..))).trans
 exact (logF_tangent x y).trans (by (grind))
def load (x:G.R):=G.res (logF x.val)
lemma logFMod (x:G.R):G.Mod (logF x.val) :=
 Scale.Mod.of_between (x.mod.max G.mod_zero) (logF_bounds _).1 (logF_bounds _).2
lemma load_nn (x:G.R):0<=load x:=by
 exact resNn (logFMod x) (logF_bounds _).1
lemma load_tangent {x y:G.R} (hx:0<=x) (hy:0<=y) :
   load y - load x<=(y - x)/(1+x):=by
 rw [le_div_iff₀ (by positivity)]
 have e:=logF_tangent x.val y.val
 rw [max_eq_left (show 0<=x.val by exact_mod_cast hx),
   max_eq_left (show 0<=y.val by exact_mod_cast hy)] at e
 have m (x:G.R):=logFMod x
 have a:=(m y).sub (m x)
 have b:=G.mod_one.add x.mod
 have h:=(Scale.res_le_iff (a.mul b) (y.mod.sub x.mod)).mpr (by (apply AlmostLE.of_le;linarith only [e]))
 rw [Scale.res_mul a b,Scale.res_sub (m y) (m x),Scale.res_add G.mod_one x.mod,
   Scale.res_sub y.mod x.mod,Scale.res_one,Scale.res_val,Scale.res_val] at h
 exact h
lemma legal_load:Legal (@load G):=by
 refine legal_fun λI x hx => ?_
 apply plot_iff_legal.mpr
 obtain ⟨f,t⟩:=hx.asLegal.approxRes
 apply legal_of_approx (λi=>logF (f i))
  (legal_fun λ _ _ i=>legal_logF.map ((legal_ieval_const f _).app i))
 intro i
 unfold load
 apply AlmostEq.trans _ (Scale.res_approx (logFMod (x i)))
 have b:=abs_le.mpr (show -|f i - (x i).val| <= logF (f i) - logF (x i).val ∧
   logF (f i) - logF (x i).val <= |f i - (x i).val| from
  ⟨by
   have h:=logF_lip (f i) (x i).val
   rw [abs_sub_comm] at h
   linarith only [h],logF_lip (x i).val (f i)⟩)
 exact (Grow.of_abs_le b).trans_much (t i)
open ScaleSeq
lemma logF_small {x} (m:ledgerD.Mod x):(Much 2 (logF x) (Q 0)):=by
 unfold ledgerD at m
 have h:logF x<=hlog (Q 510000001):=by
  unfold logF
  have u:=(Q_gap (by decide:510000000<510000001)).lt_of_mod
    ((Grow.refl 1).add ((m.max (Scale.mod_zero _)).expand (QS_cmp _).1)) (Q_pos _).le
  suffices ∀ a b:fixed ℝ,0<a->a<=b->hlog a<=hlog b from this _ _ (by positivity) u.le
  intro a b
  refine (ask (ad (ad start a) b) _).use ?_
  rintro ⟨⟨_,a⟩,b⟩;exact Real.log_le_log
 exact (Grow.of_nonneg_le (logF_bounds _).1 h).trans_much
  (logQ_large 510000001).2.2.scaleLess
lemma qTinyMod (c:ledgerD<=G):G.Mod (Q 0) :=
 ((Grow.of_not_flip (Q_gap (by decide:0<510000000))).expand (QS_cmp _).2).expand c
lemma expense {x:fixed ℝ} (mx:G.Mod x) (mq:G.Mod (Q 0)) (h:Much 2 x (Q 0)) :
  1000000*G.res x<=G.res (Q 0):=by
 have b (y:fixed ℝ):Grow y 1000000 1 :=
  (Grow.of_nonneg_le (by norm_num) (show (1000000:Hy ℝ)<=2^20 by norm_num)).trans
    ((Grow.twoBound y).powOne 20)
 have m:G.Mod 1000000:=b _
 have z:=resLow (m.mul mx) mq (h.mul_lt (b _) (Q_pos _)).le
 rwa [Scale.res_mul m mx,Scale.res_ofNat] at z
def fineRate (G:Scale):=G.res (Q 0)/100
lemma costly (coarse:ledgerD<=G):1<=fineRate G:=by
 have h:=expense G.mod_one (qTinyMod coarse) (Q_large _).2
 rw [Scale.res_one,mul_one] at h
 unfold fineRate
 linarith only [h]
lemma load_small (coarse:ledgerD<=G) {x:G.R} (m:ledgerD.Mod x.val) :
  load x<fineRate G/10000:=by
 have h:=logF_small m
 have b:=expense (G.mod_one.add (logFMod x)) (qTinyMod coarse) ((Q_large _).2.add h)
 rw [Scale.res_add G.mod_one (logFMod x),Scale.res_one] at b
 unfold fineRate load
 linarith only [b]
end OAI.NumberTheory.RankCircuits.XTR.Vertical
end
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA.Pin21
open OAI.NumberTheory.RankCircuits.Growth
namespace OAI.NumberTheory.RankCircuits.XTR.Player
open NSA Growth ScaleSeq HX Lab
class Deep (G:Scale):Prop where
 high:ledgerD<=G
lemma tall {G:Scale} [Deep G]:(Grow G.v (Q 510000000) 1):=by
 (exact Grow.expand (QS_cmp 510000000).right Deep.high)
abbrev polish:=QS 509000000
variable (G:Scale)
abbrev peak:=G.res polish.v
abbrev aim:=G.res accuracy.v
abbrev price:=G.res locPrice.v
abbrev catchMax:=Q 502000000
abbrev δ:=Q 503500000
abbrev δz:(fixed ℤ) := ↑(QN 503500000)
abbrev clip:=Q 504000000
abbrev clipZ:(fixed ℤ) := ↑(QN 504000000)
abbrev J:=QN 505000000
abbrev N:=QN 506000000
abbrev K:=Q 507000000
abbrev Kz:(fixed ℤ) := ↑(QN 507000000)
abbrev jGoal:=G.res (Q 505000000)
abbrev nGoal:=G.res (Q 506000000)
abbrev dGoal:=G.res δ
abbrev rawRad:(fixed ℤ) := ↑(QN 507100000)
abbrev atomRad:(fixed ℤ) := ↑(QN 507200000)
abbrev pathRad:(fixed ℤ) := ↑(QN 507300000)
abbrev maxRad:(fixed ℤ) := ↑(QN 507400000)
lemma progQ {i j:ℕ} (h:i<=j):(QS j).Mod (Q i) :=
 Scale.Mod.mono (QS_cmp _).2 (QS_strictMono.monotone h)
lemma gapQ {i j:ℕ} (h:i<j):Much (QS i).v 1 (Q j) :=
 (Q_gap h).shrink (QS_cmp _).1
lemma qOne (i:ℕ):1<=Q i:=(Q_large _).2.le_one (Q_pos _)
lemma qDeep {i:ℕ} [Deep G] (h:i<=510000000):G.Mod (Q i) :=
 (progQ h).mono Deep.high
lemma accuratePolish:accuracy<=polish :=
 QS_strictMono.monotone (by decide:503000000<=509000000)
lemma polishDeep [Deep G]:polish<=G :=
 (QS_strictMono.monotone (by decide:509000000<=510000000)).trans Deep.high
lemma deepAim [Deep G]:accuracy<=G:=accuratePolish.trans (polishDeep G)
lemma qPay {i:ℕ} (h:i<=509000000):polish.Mod (Q i):=progQ h
lemma zabs (x:fixed ℤ):((|x|:fixed ℤ):fixed ℝ) = |(x:fixed ℝ)| := by
 (refine (ask (ad start x) _).use ?_;rintro ⟨_,x⟩);simp
lemma absToMod {T:Scale} {x y:fixed ℤ}
  (h : |x| <= y) (b:T.Mod (y:fixed ℝ)):T.Mod (x:fixed ℝ):=by
 have a:=(hintCast_le (α:=ℝ)).mpr h;rw [zabs] at a
 exact Grow.boundedAbs b a
lemma sgTiny {T:Scale} {x y:fixed ℝ}
  (s:T.Mod x) (b:Much T.v 1 y) (p:0<y) : |x| <= y :=
 (b.lt_of_mod s.abs p.le).le
lemma scaleBridge {G T:Scale} (u:T<=G) :
  Grow (G.res T.v).val T.v 1/\T.Mod (G.res T.v).val:=by
 have h:=Scale.res_approx (show G.Mod T.v from u)
 exact ⟨(h.shrink (G.res T.v).mod).bounded (Grow.selfBound _),
  (h.shrink u).grow (Grow.selfBound _)⟩
lemma peakBridge [Deep G]:Grow (peak G).val polish.v 1/\polish.Mod (peak G).val :=
 scaleBridge (polishDeep G)
lemma peakMod [Deep G] {x:fixed ℝ} (m:polish.Mod x):Grow (peak G).val x 1 :=
 Grow.expand m (peakBridge G).1
lemma peakRes [Deep G] {x:fixed ℝ} (m:polish.Mod x):Grow (peak G) (G.res x) 1 :=
 liftGrow (peakMod G m)
lemma aimBridge [Deep G]:Grow (aim G).val accuracy.v 1/\accuracy.Mod (aim G).val :=
 scaleBridge (deepAim G)
lemma aimMod [Deep G] {x:fixed ℝ} (m:accuracy.Mod x):Grow (aim G).val x 1 :=
 Grow.expand m (aimBridge G).1
lemma aimRes [Deep G] {x:fixed ℝ} (m:accuracy.Mod x):Grow (aim G) (G.res x) 1 :=
 liftGrow (aimMod G m)
lemma zradMod {S:Scale} {i:ℕ} (h:QS i<=S):S.Mod ((↑(QN i):fixed ℤ):fixed ℝ):=by
 rw [hintCast_hnatCast,QN_cast];exact Scale.Mod.mono (QS_cmp _).2 h
lemma zradNN (i:ℕ):(0:fixed ℤ)<=QN i:=by
 simpa using (hnatCast_le (α:=ℤ)).mpr (QN_pos i).le
lemma zradLe {i j:ℕ} (h:i<=j):(QN i:fixed ℤ)<=QN j :=
 hnatCast_le.mpr (QN_strictMono.monotone h)
abbrev Bank:=HFin N
abbrev Pairing:=(ProdObj Bit Bank)
abbrev Reads:=HFinset Pairing
example [Deep G]:(Grow (nGoal G) (G.res N) 1):=by (exact Grow.selfBound _)
scoped instance [Deep G]:G.Small Bank:=Scale.small_hFin (qDeep G (by decide:506000000<=510000000))
scoped instance:Nonempty Bank:=by
 have:0<N:=QN_pos _
 (revert this;refine (ask (ad start (QN 506000000)) _).use ?_;rintro ⟨_,cap0⟩ this)
 exact Fin.pos_iff_nonempty.mp this
def live:Bit:=std false
def spare:Bit:=std true
def plus:Bit:=std false
def minus:Bit:=std true
def rev (s:Bit):Bit:=(by refine (im (ad start s) _).pick ?_;exact (λρ => !ρ.2))
@[simp] theorem rev_rev (s):rev (rev s)=s:=by (refine (ask (ad start s) _).use ?_;rintro ⟨_,s⟩);simp
@[simp] theorem rev_plus:rev plus=minus:=by (refine (ask start _).use ?_;intro);rfl
@[simp] theorem rev_minus:rev minus=plus:=by (refine (ask start _).use ?_;intro);rfl
@[simp] theorem signs_ne:plus≠minus:=by (refine (ask start _).use ?_;intro);exact Bool.false_ne_true
@[simp] theorem minus_ne:minus≠plus:=signs_ne.symm
lemma signs (s:Bit):s=plus\/s=minus:=by (refine (ask (ad start s) _).use ?_;rintro ⟨_,s⟩);cases s <;> simp
end OAI.NumberTheory.RankCircuits.XTR.Player
open OAI.NumberTheory.RankCircuits.Tropic
open OAI.NumberTheory.RankCircuits.Tropic.Steps
namespace OAI.NumberTheory.RankCircuits.XTR.Player
open NSA Growth ScaleSeq HX Lab
abbrev pound:=SlackS 692000000
lemma poundQ {i:ℕ} (h:i<=509999999):pound.Mod (Q i) :=
 Scale.Mod.mono (QS_cmp _).2 (lowSlack h _)
lemma poundN:pound.Mod N:=poundQ (by decide:506000000<=509999999)
variable {A B:NSA.Obj.{0}}
private lemma nn (x:(fixed ℝ)) :
  0<=hlog (max 1 x)/\hlog (max 1 x) <= max 1 x:=by
 (refine (ask (ad start x) _).use ?_;rintro ⟨_,x⟩)
 exact ⟨Real.log_nonneg (le_max_left ..),Real.log_le_self (by positivity)⟩
def Fits (A:NSA.Obj.{0}):=pound.Mod (hlog (max 1 (hcard A:(fixed ℝ))))
lemma Fits.prod (a:Fits A) (b:Fits B):Fits ((ProdObj A B)):=by
 have:hlog (max 1 (hcard ((ProdObj A B)):(fixed ℝ))) ≤
   hlog (max 1 (hcard A:(fixed ℝ)))+hlog (max 1 (hcard B:(fixed ℝ))):=by
  (refine (ask (ad (ad start A) B) _).use ?_;rintro ⟨⟨_,A⟩,B⟩)
  change Real.log (max 1 (Nat.card (A×B):ℝ))<=Real.log (max 1 (Nat.card A:ℝ))+Real.log (max 1 (Nat.card B:ℝ))
  rw [Nat.card_prod,Nat.cast_mul, <- Real.log_mul (by positivity) (by positivity)]
  apply Real.log_le_log (by positivity)
  exact max_le (one_le_mul_of_one_le_of_one_le (le_max_left ..) (le_max_left ..))
   (mul_le_mul (le_max_right ..) (le_max_right ..) (by positivity) (by positivity))
 unfold Fits at *
 exact Scale.Mod.of_between (a.add b) (nn _).1 this
lemma Fits.arr [fin:HFinite A] (b:Fits B) (m:pound.Mod (hcard A)):Fits ((Arr A B)):=by
 have:hlog (max 1 (hcard ((Arr A B)):(fixed ℝ))) ≤
   hcard A*hlog (max 1 (hcard B:(fixed ℝ))):=by
  have h:HFinite A:=fin
  (revert h;refine (ask (ad (ad start A) B) _).use ?_;rintro ⟨⟨_,A⟩,B⟩ fin)
  change Real.log (max 1 (Nat.card (A->B):ℝ))<=(Nat.card A:ℝ)*Real.log (max 1 (Nat.card B:ℝ))
  rw [Nat.card_fun,Nat.cast_pow, <-Real.log_pow]
  apply Real.log_le_log (by positivity)
  exact max_le (one_le_pow₀ (le_max_left ..))
   (pow_le_pow_left₀ (by positivity) (le_max_right ..) _)
 unfold Fits at *
 exact Scale.Mod.of_between (m.mul b) (nn _).1 this
lemma Fits.of (m:pound.Mod (hcard A)):Fits A :=
 (pound.mod_one.max m).of_between (nn _).1 (nn _).2
lemma Fits.cloud (a:Fits A):(hcard A:(fixed ℝ))<=Cloud 685000000:=by
 have:hlog (max 1 (hcard A:(fixed ℝ)))<=Slack 685000000:=by
  exact ((Slack_gap (by decide:685000000<692000000)).lt_of_mod
    (Grow.expand a (SlackS_cmp _).1) (Slack_positive _).le).le
 unfold Cloud
 apply le_trans (le_max_right 1 _)
 (revert this;refine (ask (ad (ad start A) (Slack 685000000)) _).use ?_;rintro ⟨⟨_,A⟩,cap1⟩ this)
 exact (Real.log_le_iff_le_exp (by positivity)).mp this
lemma Fits.test [HFinite A] (a:Fits A):Testable A:=by
 rw [testable_iff_card]
 exact Grow.of_nonneg_le (trop_hnatCast _) (a.cloud.trans
  (Much.scale_le (Cloud_below (by decide:0<685000000)) horizon_inf.1)) |>.trans (Grow.selfBound _)
lemma fits_finset [f:HFinite A] (m:pound.Mod (hcard A)):Fits (HFinset A):=by
 unfold Fits
 have:hlog (max 1 (hcard (HFinset A):(fixed ℝ)))=hcard A*hlog 2:=by
  have hh:HFinite A:=f
  (revert hh;refine (ask (ad start A) _).use ?_;rintro ⟨_,A⟩ f)
  change Real.log (max 1 (Nat.card (Finset A):ℝ))=(Nat.card A:ℝ)*Real.log 2
  let:=Fintype.ofFinite A
  simp only [Nat.card_eq_fintype_card,Fintype.card_finset]
  push_cast
  rw [max_eq_right (one_le_pow₀ (by norm_num)),Real.log_pow]
 rw [this];exact m.mul (log2Mod _)
lemma card_fin_cast (n:(fixed ℕ)) :
 (hcard (HFin n):(fixed ℝ))=n:=by rw [hcard_hFin]
lemma card_prod_cast (A B:NSA.Obj.{0}) :
 (hcard ((ProdObj A B)):(fixed ℝ))=hcard A*(hcard B:(fixed ℝ)):=by (refine (ask (ad (ad start A) B) _).use ?_;rintro ⟨⟨_,A⟩,B⟩);simp
lemma card_bit_cast:(hcard Bit:(fixed ℝ))=2:=by
 (refine (ask start _).use ?_;intro);simp [Nat.card_eq_fintype_card]
lemma fits_bit:Fits Bit := .of (by rw [card_bit_cast];exact Grow.twoBound _)
lemma fits_reads:Fits Reads:=fits_finset (by
 rw [card_prod_cast,card_bit_cast,card_fin_cast];exact Scale.Mod.mul (Grow.twoBound _) poundN)
scoped instance:HFinite Reads:=by (refine (ask (ad start (QN 506000000)) _).use ?_;rintro ⟨_,cap0⟩);infer_instance
scoped instance:Testable Reads:=fits_reads.test
end OAI.NumberTheory.RankCircuits.XTR.Player
end
namespace OAI.NumberTheory.RFS
namespace Tower
variable {H:Stage} {M:H.Motion} (T:Tower M) {a:ℝ}
lemma eq_of_see {x y} (hx:x∈T.suf a) (hy:y∈T.suf a)
  (e:∀ b,T.see a b ⟨x,hx⟩=T.see a b ⟨y,hy⟩):x=y :=
 T.frame.ext_of_mem hx hy e
lemma liftToSuf (X:H.Obj) (f:∀ b,(OAI.NumberTheory.RFS.Stage.Obj.Hom X (T.bar a b)))
  (compat:∀ {b d} (h:d<=b) (x),T.trim le_rfl h (f b x)=f d x) :
  ∃ p:X →+ T.suf a, ∀ b x,T.see a b (p x)=f b x:=by
 have lift (x):∃ y, ∀ b,T.see a b y=f b x :=
  T.frame.reconstruct (λb=>f b x) (λh=>compat h x)
 choose p hp using lift
 have e {x y} (h:∀ b,T.see a b x=T.see a b y):x=y :=
  Subtype.ext (T.eq_of_see x.property y.property h)
 refine ⟨⟨⟨p,e (λb => ?_)⟩,λ _ _=>e (λb => ?_)⟩,λb x=>hp x b⟩
 all_goals simp [hp]
end Tower
end OAI.NumberTheory.RFS
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA.Pin21
namespace OAI.NumberTheory.EllipticRank.Casting
open OAI.NumberTheory.RankCircuits Square NSA
abbrev snapshot (s:Hy Scenery):StageData where
 k:=(by refine (im (ad start s) _).pick ?_;exact (λρ=>ρ.2.toStationField))
 kit:=(by refine (im (ad start s) _).pick ?_;exact (λρ=>ρ.2.kit))
 K0:=(by refine (im (ad start s) _).pick ?_;exact (λρ=>ρ.2.K0))
 n:=(by refine (im (ad start s) _).pick ?_;exact (λρ=>ρ.2.dial.n))
 bar:=(by refine (im (ad start s) _).pick ?_;exact (λρ=>ρ.2.bar))
 L:=(obj (ad start s) (λ(ρ:(_:Unit)×Scenery)=>ρ.2.L))
 primes:=(by refine (im (ad start s) _).pick ?_;exact (λρ=>ρ.2.primes))
 q:=(by refine (im (ad start s) _).pick ?_;exact (λρ=>ρ.2.q))
 fin:=by (refine (ask (ad start s) _).use ?_;rintro ⟨_,s⟩);exact s.finite
 nonempty:=by (refine (ask (ad start s) _).use ?_;rintro ⟨_,s⟩);exact s.nonempty
end OAI.NumberTheory.EllipticRank.Casting
end
section
open OAI.NumberTheory.RankCircuits.NSA
open OAI.NumberTheory.RankCircuits.NSA.Pin21
noncomputable section
namespace OAI.NumberTheory.RFS.Op
open OAI.NumberTheory.RankCircuits NSA Pas
variable {S A B:Obj.{0}} {K G:Type} [Field K] [Group G] {x:HP S A}
variable [HIdx S] [HIdx A] [HIdx B]
open NSA.Tiny NSA.ShelfModel NSA.Transfer in
private lemma zpm {j:NSA.ShelfModel.Stage} {T:Sample->Type}
  {F:∀ i,Fintype (T i)} {m n:Op S K G} {M N:∀ i,Matrix (T i) (T i) (MonoidAlgebra K G)}
  (hs:NSA.Rep j S T) (hf:NSA.Rep j (idxFin (I:=S)) F)
  (hm:NSA.Rep j m M) (hn:NSA.Rep j n N) :
  NSA.Rep j (m*n) (λi=>letI:=F i;M i*N i):=by
 exact zr (zm (zm (zm (zm (zm (zm zk hs) hs) hs) hf) hm) hn)
open NSA.Tiny NSA.ShelfModel NSA.Transfer in
lemma Pure.qpu {M:Op A K G} (hM:M.Pure)
  {y:HP S B} (h:hpOrth x y) (N:Op B K G) :
  Commute (inflate x M) (inflate y N):=by
 suffices H:∀ {j:NSA.ShelfModel.Stage} {T U V:Sample->Type}
   {X:∀ i,Port (T i) (U i)} {Y:∀ i,Port (T i) (V i)}
   {F:∀ i,Fintype (T i)}
   {P:∀ i,Matrix (U i) (U i) (MonoidAlgebra K G)}
   {Q:∀ i,Matrix (V i) (V i) (MonoidAlgebra K G)},
   NSA.Rep j S T->NSA.Rep j A U->NSA.Rep j B V->NSA.Rep j x X->NSA.Rep j y Y →
   NSA.Rep j (idxFin (I:=S)) F->NSA.Rep j M P->NSA.Rep j N Q →
   Commute (inflate x M) (inflate y N) by
  let C:=adB1 (adB1 (adB1 (adB1 (adB1 (adB1 (adB1 (adB1 start S) A) B) x) y) (idxFin (I:=S))) M) N
  obtain ⟨j,m,w⟩:=C.ok
  exact H w.1.1.1.1.1.1.1.2 w.1.1.1.1.1.1.2 w.1.1.1.1.1.2 w.1.1.1.1.2 w.1.1.1.2 w.1.1.2 w.1.2 w.2
 intro j T U V X Y F P Q hs ha hb hx hy hf hp hq
 have hP:Tr j M.Pure (λi=>∀ u v g,(P i u v).coeff g≠0 -> g∈({1}:Set G)):=by
  exact zq (zm (zm zk ha) hp)
 have hXY:Tr j (hpOrth x y) (λi=>(X i).Orth (Y i)):=by
  exact zq (zm (zm (zm (zm (zm zk hs) ha) hb) hx) hy)
 have hm:NSA.Rep j (inflate x M) (λi=>Port.infM (X i) (P i)):=by
  exact zr (zm (zm (zm (zm zk hs) ha) hx) hp)
 have hn:NSA.Rep j (inflate y N) (λi=>Port.infM (Y i) (Q i)):=by
  exact zr (zm (zm (zm (zm zk hs) hb) hy) hq)
 apply ((zpm hs hf hm hn).eq_iff (zpm hs hf hn hm)).mpr
 filter_upwards [hP.mp hM,hXY.mp h,(rep_finite ha).mp (inferInstance:HFinite A).out,
   (rep_finite hb).mp (inferInstance:HFinite B).out] with i hp' h' fa fb
 letI:=F i
 letI:=Fintype.ofFinite (U i)
 letI:=Fintype.ofFinite (V i)
 classical
 have he (a b):P i a b=MonoidAlgebra.single 1 ((P i a b).coeff 1):=by
  ext g
  by_cases hg:g=1
  · simp [hg]
  have hz:(P i a b).coeff g=0:=of_not_not λht=>hg (hp' a b g ht)
  simp [hg,hz]
 refine h'.slide _ _ _ _ ?_
 intro s a b
 rw [he]
 exact MonoidAlgebra.single_one_comm ..
end OAI.NumberTheory.RFS.Op
end
end
section
open OAI.NumberTheory.RankCircuits.NSA
open OAI.NumberTheory.RankCircuits.NSA.Pin21
noncomputable section
open OAI.NumberTheory.RankCircuits.Growth
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square
open NSA Growth HX
open ScaleSeq
def Slot.Carve (s S:Slot) :=
 S.a <= s.a/\s.b<=S.b/\s.t=S.t
namespace Slot
lemma Mod.znT {s:Slot} {G:Scale} (h:s.Mod G):G.Mod s.b :=
 ((B35.twoMod G).mul h.1).of_between s.b_pos.le s.b_le
lemma Mod.zn2 {s:Slot} {G:Scale} (h:s.Mod G):G.Mod s.b⁻¹ :=
 h.2.1.of_between (inv_nonneg.mpr s.b_pos.le) (inv_anti₀ s.a_pos s.lt.le)
lemma Mod.zn7 {s:Slot} {G:Scale} (h:s.Mod G):G.Mod s.mu :=
 h.2.2.mul (G.mod_one.of_between s.ell_pos.le s.ell_lt.le)
lemma Mod.zn8 {s:Slot} {G:Scale} (h:s.Mod G):G.Mod s.nu :=
 h.2.2.mul (h.2.1.sub h.zn2)
lemma Mod.zoa {s:Slot} {G:Scale} (h:s.Mod G) (x y:Hy ℝ):G.Mod (s.muOn x y) :=
 Grow.trans (Grow.of_abs_le ((s.abs_muOn x y).trans (le_abs_self _))) h.zn7
lemma Mod.zn6 {s:Slot} {G H:Scale} (h:s.Mod G) (u:G<=H):s.Mod H :=
 ⟨h.1.mono u,h.2.1.mono u,h.2.2.mono u⟩
namespace Carve
variable {s S:Slot} (h:s.Carve S)
include h
lemma cell:S.Cell s.a s.b:=⟨h.1,s.lt.le,h.2.1⟩
lemma t:s.t=S.t:=h.2.2
lemma le:s<=S:=(le_def ..).mpr ⟨HB.subset.mpr ⟨h.1,h.2.1⟩,h.t.le⟩
lemma muOn:S.muOn s.a s.b=s.mu:=by
 rw [h.cell.muOn,← h.t,← muOn_full,s.full.muOn]
lemma nuOn:S.nuOn s.a s.b=s.nu:=by rw [h.cell.nuOn,← h.t,nu]
lemma mod {g:Scale} (hg:S.Mod g):s.Mod g :=
 ⟨hg.znT.of_between s.a_pos.le (s.lt.le.trans h.2.1),
  hg.2.1.of_between (inv_nonneg.mpr s.a_pos.le) (inv_anti₀ S.a_pos h.1),by rw [h.t];exact hg.2.2⟩
omit h
lemma refl (s:Slot):s.Carve s:=⟨le_rfl,le_rfl,rfl⟩
lemma trim (s:Slot) (l r:(fixed ℝ)):(s.trim l r).Carve s :=
 have h:=HB.subset.mp ((le_def ..).mp (trim_le s l r)).1
 ⟨h.1,h.2,s.trim_t l r⟩
end Carve
variable {s m l r:Slot}
lemma Carve.zHq (h:l.Carve m) (k:m.Carve s):l.Carve s :=
 ⟨k.1.trans h.1,h.2.1.trans k.2.1,h.t.trans k.t⟩
lemma Carve.zJ5 (h:l.Carve s):s.trim l.a l.b=l :=
 (s.trim _ _).ext (HB.ext (h.cell.trim l.lt).1 (h.cell.trim l.lt).2)
  ((s.trim_t ..).trans h.t.symm)
def qcU (m l r:Slot) :=
 l.a=m.a/\l.b=r.a/\r.b=m.b/\l.t=m.t/\r.t=m.t
lemma qcU.left (p:m.qcU l r):l.Carve m :=
 ⟨p.1.ge,by rw [p.2.1, <-p.2.2.1];exact r.lt.le,p.2.2.2.1⟩
lemma qcU.right (p:m.qcU l r):r.Carve m :=
 ⟨by rw [←p.1,←p.2.1];exact l.lt.le,p.2.2.1.le,p.2.2.2.2⟩
lemma qcU.mu (p:m.qcU l r):l.mu+r.mu=m.mu:=by
 rw [←p.left.muOn,←p.right.muOn,p.2.1,p.1,p.2.2.1,muOn_add,muOn_full]
lemma qcU.nu (p:m.qcU l r):l.nu+r.nu=m.nu:=by
 rw [←p.left.nuOn,←p.right.nuOn,p.2.1,p.1,p.2.2.1,nuOn_add,nuOn_full]
end Slot
variable {G:Scale}
lemma zHO {a b:(fixed ℝ)} (ha:G.Mod a) (hb:G.Mod b) (hab:a<b)
    (f:(fixed ℝ)->(fixed ℝ)->G.R) (C:G.R)
    (add:∀ x y,a<x->x<y->y<=b->f a x+f x y<=f a y)
    (step:∀ x y,a<=x->x<y->y<=b -> -(f x y)<=C*G.res ((y-x)^2))
    (legal_start:Legal (f a):=by assumption) :
    0<=f a b:=by
  let u (x y:(fixed ℝ)):=if x<y then -(f x y) else 0
  have e:=telescope_quadratic (f:=u) le_rfl hab.le (by (exact hb.sub ha))
    C.val (by (exact Scale.R.mod _))
    (λx y i j k=>by
      unfold u
      rcases i.eq_or_lt with rfl | i'
      · rw [ite_eq_right (lt_irrefl a)]
        exact AlmostLE.of_le (by simp)
      rcases j.eq_or_lt with rfl | j'
      · rw [ite_eq_right (lt_irrefl x)]
        exact AlmostLE.of_le (by simp)
      rw [ite_eq_left (i'.trans j'),ite_eq_left i',ite_eq_left j']
      apply AlmostLE.of_le
      rw [Scale.R.val_neg,Scale.R.val_neg,Scale.R.val_neg]
      have h:=Scale.R.val_le.mpr (add x y i' j' k)
      rw [Scale.R.val_add] at h
      linarith only [h])
    (λx y i j k=>by
      unfold u
      rcases j.eq_or_lt with rfl | j'
      · rw [ite_eq_right (lt_irrefl _),sub_self]
        exact AlmostLE.of_le (by simp)
      rw [ite_eq_left j']
      have power:=((hb.sub ha).of_between (sub_nonneg.mpr j) (by linarith only [i,k])).pow 2
      rw [← Scale.res_le_iff (Scale.R.mod _) (C.mod.mul power),Scale.res_mul C.mod power,Scale.res_val,Scale.res_val]
      exact step x y i j' k) (lf:=by
        unfold u
        exact legal_fun λJ x hx=>plot_ite
          (legal_truth.map (Lift.plot_map₂ (λl r:ℝ=>l<r) (legal_auto a J) hx))
          ((Scale.legal_neg J).app (legal_start.map hx)) (legal_auto 0 J))
  unfold u at e
  rw [ite_eq_left hab] at e
  exact neg_nonpos.mp (Scale.R.le_iff.mpr e)
namespace Slot
lemma zCN (s:Slot) {x y w:(fixed ℝ)} (h:s.a<=x) (i:x<y) (j:y<w) (k:w <= s.b) :
  (s.trim x w).qcU (s.trim x y) (s.trim y w) :=
 let u:=Cell.trim ⟨h,i.le,j.le.trans k⟩ i
 let v:=Cell.trim ⟨h.trans i.le,j.le,k⟩ j
 let p:=Cell.trim ⟨h,(i.trans j).le,k⟩ (i.trans j)
 ⟨u.1.trans p.1.symm,u.2.trans v.1.symm,v.2.trans p.2.symm,
  by simp [trim_t],by simp [trim_t]⟩
end Slot
end Square
end RankCircuits
end NumberTheory
end OAI
end
end
end
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA
open Pin21
open OAI.NumberTheory.RankCircuits.Growth
open OAI.NumberTheory.RankCircuits.Tropic
open OAI.NumberTheory.RankCircuits.Tropic.Steps
namespace OAI.NumberTheory.RankCircuits.Square
open NSA Growth HX
lemma zn3 {g:Scale} {x y:Hy ℝ} (e:AlmostEq g.v x y)
  (xp:0<x) (i:g.Mod x⁻¹):¬ g.Tiny y:=by
 intro h
 have u:g.Tiny (x-y):=e
 have t:g.Tiny x:=by simpa only [sub_add_cancel] using u.add h
 exact t (Grow.inverse i xp.ne')
lemma qTA {g:Scale} {x y:(fixed ℝ)} (xp:0<x) (yp:0<y)
  (i:g.Mod x⁻¹) (e:(AlmostEq g.v x y)) :
  (AlmostEq g.v (hlog x) (hlog y)):=by
 have h {u v:(fixed ℝ)} (a:0<u) (b:0<v):hlog u - hlog v<=(u-v)*v⁻¹:=by
  (revert a b;refine (askSt (adB1 (adB1 start u) v) _).use ?_;rintro ⟨⟨_,u⟩,v⟩ a b)
  rw [← Real.log_div a.ne' b.ne',sub_mul,mul_inv_cancel₀ b.ne',← div_eq_mul_inv]
  exact Real.log_le_sub_one_of_pos (div_pos a b)
 have j:=Scale.mod_inv_of_nontiny (zn3 e xp i)
 exact AlmostLE.antisymm
  (B35.bound (g:=g) (Scale.Tiny.mul_mod (x:=x-y) e j) (h xp yp))
  (B35.bound (g:=g) (Scale.Tiny.mul_mod (x:=y-x) e.symm i) (h yp xp))
lemma qKk {g:Scale} {x y:(fixed ℝ)} (e:(AlmostEq g.v x y)) (xp:0<x) (i:g.Mod x⁻¹) :
  (AlmostEq g.v (x⁻¹) (y⁻¹)):=by
 have h:=zn3 e xp i
 have py:=Grow.nonzeroNotTiny h
 have q:g.Tiny (y-x):=e.symm
 change g.Tiny (x⁻¹-y⁻¹)
 convert q.mul_mod (i.mul (Scale.mod_inv_of_nontiny h)) using 1
 field_simp
 <;> ring
namespace Params
variable {z:Params} {s t:Slot}
structure Peer (z:Params) (s t:Slot):Prop where
 left:z.Live s
 right:z.Live t
 pos:(Grow z.G.v 1 s.mu)
 near_a:(AlmostEq z.G.v s.a t.a)
 near_b:(AlmostEq z.G.v s.b t.b)
 near_t:(AlmostEq z.G.v s.t t.t)
namespace Peer
variable (h:z.Peer s t)
include h
lemma qw8:z.G.Mod s.ell⁻¹:=by
 have hi:z.G.Mod s.mu⁻¹:=h.pos.invBound
 convert hi.mul ((z.t29 h.left).mono (by letI:PrismAPI:=prismAPI;exact z.dLeG)) using 1
 unfold Slot.mu
 have t:=s.t_pos.ne'
 rw [mul_inv,mul_right_comm,inv_mul_cancel₀ t,one_mul]
lemma ell:(AlmostEq z.G.v s.ell t.ell):=by
 have ms:=h.left.mod.zn6 (by letI:PrismAPI:=prismAPI;exact z.dLeG)
 rcases h with ⟨_,_,_,a,b,_⟩
 have e (s:Slot):s.ell=hlog (s.b/s.a):=by (refine (askSt (adB1 start s) _).use ?_;rintro ⟨_,s⟩);rfl
 rw [e s,e t]
 rw [div_eq_mul_inv,div_eq_mul_inv]
 refine qTA (mul_pos s.b_pos (inv_pos.mpr s.a_pos)) (mul_pos t.b_pos (inv_pos.mpr t.a_pos))
  ?_ (b.mul (qKk a s.a_pos ms.2.1) ms.znT ms.2.1)
 rw [mul_inv,inv_inv]
 exact ms.zn2.mul ms.1
lemma mu:(AlmostEq z.G.v s.mu t.mu):=by
 exact h.near_t.mul h.ell ((z.t29 h.left).mono (by letI:PrismAPI:=prismAPI;exact z.dLeG))
   (z.G.mod_one.of_between s.ell_pos.le s.ell_lt.le)
lemma nu:(AlmostEq z.G.v s.nu t.nu):=by
 have ms:=h.left.mod.zn6 (by letI:PrismAPI:=prismAPI;exact z.dLeG)
 have i:=qKk h.near_a s.a_pos ms.2.1
 have j:=qKk h.near_b s.b_pos ms.zn2
 exact h.near_t.mul (i.sub j) ms.2.2 (ms.2.1.sub ms.zn2)
lemma self:(AlmostEq z.G.v s.self t.self):=by
 have p:=div_pos (show (0:Hy ℝ)<2 by norm_num) s.ell_pos
 have l:AlmostEq z.G.v (hlog (2/s.ell)) (hlog (2/t.ell)):=by
  refine qTA p (div_pos zero_lt_two t.ell_pos) ?_ ?_
  · rw [inv_div]
    exact z.G.mod_one.of_between (div_nonneg s.ell_pos.le zero_le_two)
     ((div_le_self s.ell_pos.le one_le_two).trans s.ell_lt.le)
  · rw [div_eq_mul_inv,div_eq_mul_inv]
    exact (qKk h.ell s.ell_pos h.qw8).mul_left (B35.twoMod _)
 have mod_s:z.G.Mod (hlog (2/s.ell)):=by
  have q:1<=2/s.ell:=(le_div_iff₀ s.ell_pos).mpr
    (by linarith only [show s.ell<1 from s.ell_lt])
  have a:0<=hlog (2/s.ell)/\hlog (2/s.ell)<=2/s.ell:=by
    (revert q p;refine (askSt (adB1 start s) _).use ?_;rintro ⟨_,s⟩ p q)
    exact ⟨Real.log_nonneg q,(Real.log_le_sub_one_of_pos p).trans (sub_le_self _ zero_le_one)⟩
  exact Scale.Mod.of_between (by rw [div_eq_mul_inv];exact (B35.twoMod _).mul h.qw8) a.1 a.2
 have mt:=(z.t29 h.left).mono (by letI:PrismAPI:=prismAPI;exact z.dLeG)
 have mn:=(z.nu29 h.left).mono (by letI:PrismAPI:=prismAPI;exact z.dLeG)
 exact (h.near_t.mul h.nu mt mn).mul l (mt.mul mn) mod_s
lemma meet:∃ u:Slot,u <= s/\u<=t/\z.Peer s u:=by
 have q:s.ell*s.a <= s.b - s.a:=by
   (refine (askSt (adB1 start s) _).use ?_;rintro ⟨_,s⟩)
   change s.ell*s.a <= s.b - s.a
   rw [← le_div_iff₀ s.pos,sub_div,div_self s.pos.ne']
   exact Real.log_le_sub_one_of_pos (div_pos s.pos' s.pos)
 have p:max s.a t.a < min s.b t.b:=by
   have m:=h.qw8.mul (h.left.mod.zn6 (by letI:PrismAPI:=prismAPI;exact z.dLeG)).2.1
   rw [← mul_inv] at m
   have pos:=mul_pos s.ell_pos s.a_pos
   have no:¬ AlmostLE z.G.v (s.ell*s.a) 0:=by
    intro w
    unfold AlmostLE at w
    rw [sub_zero,max_eq_left pos.le] at w
    exact w (Grow.inverse m pos.ne')
   have l:t.a<s.b:=by
    by_contra! g
    exact no (h.near_a.symm.le.balance (by linarith only [q,g]))
   have r:s.a<t.b:=by
    by_contra! g
    exact no (h.near_b.le.balance (by linarith only [q,g]))
   exact max_lt (lt_min s.lt r) (lt_min l t.lt)
 let I:=HB.mk _ _ (lt_max_of_lt_left s.a_pos) p
 have a:I.a=max s.a t.a:=HB.a_mk ..
 have b:I.b=min s.b t.b:=HB.b_mk ..
 let u:=Slot.mk I (min s.t t.t) (lt_min s.t_pos t.t_pos) (by
   rw [a,b]
   exact (min_le_left ..).trans (s.b_le.trans (by gcongr;exact le_max_left ..)))
 have Iu:u.I=I:=Slot.I_mk ..
 have tu:u.t=min s.t t.t:=Slot.t_mk ..
 have us:u <= s:=by
   rw [Slot.le_def,HB.subset,Iu,a,b,tu]
   exact ⟨⟨le_max_left ..,min_le_left ..⟩,min_le_left ..⟩
 have ut:u<=t:=by
   rw [Slot.le_def,HB.subset,Iu,a,b,tu]
   exact ⟨⟨le_max_right ..,min_le_right ..⟩,min_le_right ..⟩
 refine ⟨_,us,ut,h.left,h.left.mono us,h.pos,?_,?_,?_⟩
 · rw [Slot.a,Slot.a,Iu,a]
   simpa only [max_self] using (AlmostEq.refl s.a).congrMax h.near_a
 · rw [Slot.b,Slot.b,Iu,b]
   simpa only [min_self] using (AlmostEq.refl s.b).congrMin h.near_b
 · rw [tu]
   simpa only [min_self] using (AlmostEq.refl s.t).congrMin h.near_t
end Peer
end Params
lemma Plates.qbG {plain} (z:Plates plain) [Pages z] {s t x y A}
  (p:z.Peer s t) (hx:z.Width x) (hy:z.Width y) (c:z.CheapB A) :
  z.MM s x y A=z.MM t x y A:=by
 obtain ⟨u,i,j,q⟩:=p.meet
 rw [z.qbI p.left i hx hy q.mu c,
   z.qbI p.right j hx hy (by (apply AlmostEq.absorb (Params.Peer.mu q) (AlmostEq.symm (Params.Peer.mu p));linarith only [])) c]
end OAI.NumberTheory.RankCircuits.Square
end
namespace PRank
noncomputable section
open Conjectures.CenterManuscripts
open WeierstrassCurve hiding IsIntegral
open scoped Classical
open Geo Adic Filter NumberField
open WeierstrassCurve.Projective
open scoped WeierstrassCurve.Projective
namespace Witness
open FieldSysCommon Computable Build
namespace Code
variable {X:Type} [Primcodable X]
variable {K:Type} [Field K] [NumberField K] {E:WeierstrassCurve K}
variable {H:IntermediateField K (L K)} [NumberField H] {β:H}
variable {s:Input} {q m:ℕ} {gs:List A} {ps:List PtCode}
open Polynomial
def qgl (t:Cert):List A:=listYes t.conj λu=>eqA t.h (subA u t.a0) t.a0
lemma qgm:Computable qgl :=
 filterC (fst.comp (snd.comp snd)) (eqAC.comp ((fst.comp fst).pair
  ((subAC.comp snd (fst.comp (snd.comp fst))).pair (fst.comp (snd.comp fst))))).to₂
lemma qLP [Normal ℚ H] {a:K} {l:A} (ha:valid a l) {t:Cert}
   (h:valid β t.h) (he:val β t.a0=algebraMap K H a)
   (hc:(↑(t.conj.map (readH β)):Multiset (L K))=(pol t.h).aroots (L K)) :
   total (qgl t) (Key β):=by
 have hs (u:A):u∈qgl t↔u∈t.conj/\val (val β u) t.a0=val β t.a0:=by
   simp only [qgl,listYes,List.mem_filter,eqA_iff β h.1,val_subA]
 constructor
 · intro u hu
   obtain ⟨hu,hfix⟩:=(hs u).mp hu
   have hz:readH β u∈(pol t.h).aroots (L K):=by
    rw [← hc,Multiset.mem_coe];exact List.mem_map_of_mem hu
   have hroot:=(mem_aroots.mp hz).2
   rw [← h.1] at hroot
   have ee:aeval (val β u) (minpoly ℚ β)=0:=by
    apply H.val.injective
    rw [h.1,map_zero]
    exact (via H.val.toRingHom _ _).trans (h.1 ▸ hroot)
   obtain ⟨φ,hφ⟩:=IntermediateField.exists_algHom_of_splits_of_aeval
    (λx=>⟨IsIntegral.of_finite ℚ x,Normal.splits (inferInstance:Normal ℚ H) x⟩) ee
   have hv:φ (algebraMap K H a)=algebraMap K H a:=by
    rw [← he]
    exact (val_map φ.toRingHom β t.a0).trans (by change val (φ β) _=_;rw [hφ,hfix])
   have hK (k:K):φ (algebraMap K H k)=algebraMap K H k:=by
    obtain ⟨v,rfl⟩:=(show Function.Surjective (val a) from FieldRect.val_onto a ha.2) k
    rw [val_map]
    exact (val_map φ.toRingHom _ v).trans (congrArg (λy=>val y v) hv)
   let ψ:H →ₐ[K] H:={ φ.toRingHom with commutes':=hK }
   exact ⟨AlgEquiv.ofBijective ψ φ.bijective,hφ.symm⟩
 intro σ
 have hz:H.val (σ β)∈(pol t.h).aroots (L K):=by
   rw [mem_aroots,← h.1]
   refine ⟨minpoly.ne_zero (IsIntegral.of_finite ℚ β),?_⟩
   let f:=(H.val.comp σ.toAlgHom).toRingHom.toRatAlgHom
   change aeval (f β) _=_
   rw [aeval_algHom_apply,minpoly.aeval,map_zero]
 rw [← hc,Multiset.mem_coe,List.mem_map] at hz
 obtain ⟨u,hu,hee⟩:=hz
 have hu':Key β u σ:=H.val.injective hee
 refine ⟨u,(hs u).mpr ⟨hu,?_⟩,hu'⟩
 rw [← val_subA,transform hu',he,σ.commutes]
lemma qzs (p:PtCode) (P:Pts E H) :
    Dec β p P↔decodePt (readH β) p=coords (embed E H.val P):=by
  cases P with
  | zero =>
    change Dec β p 0↔decodePt (readH β) p=coords (embed E H.val 0)
    rw [map_zero]
    cases p <;> simp [Dec,decodePt,show coords (0:Pts E H)=none from rfl,
      show coords (0:B E)=none from rfl]
  | some x y h =>
    cases p <;> simp [Dec,decodePt,coords,readH,embed,Affine.Point.map_some]
lemma zka [E.IsElliptic] {M:IntermediateField K (L K)} [NumberField M]
   (d:SplitData E q M H) (hp:covered E q (readH β) ps) :
   total ps (TDec (E:=E) (q:=q) β):=by
 obtain ⟨ts,_,ht,hp⟩:=hp
 constructor
 · intro p hp'
   have he:decodePt (readH β) p∈ts.map coords:=by rw [← hp];exact List.mem_map_of_mem hp'
   obtain ⟨x,hx,e⟩:=List.mem_map.mp he
   have hz:=(ht x).mp hx
   obtain ⟨y,hy⟩:=d.lift_division x ⟨0,by rw [hz,map_zero]⟩
   have hh:q•y=0:=by
    apply Affine.Point.map_injective (W':=E.toAffine) H.val
    rw [map_nsmul,hy,hz,map_zero]
   exact ⟨⟨y,hh⟩,(qzs p y).mpr (by rw [embed,hy,e])⟩
 intro t
 have hz:embed E H.val t.val∈ts:=by
   rw [ht,← map_nsmul,show q•t.val=0 from t.property,map_zero]
 have he:coords (embed E H.val t.val)∈ps.map (decodePt (readH β)):=by
   rw [hp];exact List.mem_map_of_mem hz
 obtain ⟨p,hp',e⟩:=List.mem_map.mp he
 exact ⟨p,hp',(qzs p t.val).mpr e⟩
end Code
namespace Code
variable {X:Type} [Primcodable X]
variable {K:Type} [Field K] [NumberField K] {E:WeierstrassCurve K}
variable {H:IntermediateField K (L K)} [NumberField H] {β:H}
variable {s:Input} {q m:ℕ} {gs:List A} {ps:List PtCode}
variable (T:Ops)
def qWt (s:Input) (p:PtCode):=p.map λxy=>(xy.1,Ops.negY s xy.1 xy.2)
def zEW (s:Input) (p t:PtCode):=T.plus s p (qWt s t)
def zhA (p:PtCode):Vec A :=
 ![(p.getD ([],[1])).1,(p.getD ([],[1])).2,bif p.isSome then [1] else []]
section
variable {s:X->Input} {gs:X->List A} {w:X->Word} {p t:X->PtCode}
lemma qWu (hs:Computable s) (hp:Computable p) :
  Computable λx=>qWt (s x) (p x) :=
 option_map hp ((fst.comp snd).pair (Ops.negYC (hs.comp fst) (fst.comp snd) (snd.comp snd))).to₂
lemma plusC (hs:Computable s) (hp:Computable p) (ht:Computable t) :
  Computable λx=>T.plus (s x) (p x) (t x) :=
 T.plusC.comp (hs.pair (hp.pair ht))
lemma zEX (hs:Computable s) (hp:Computable p) (ht:Computable t) :
  Computable λx=>zEW T (s x) (p x) (t x) :=
 plusC T hs hp (qWu hs ht)
lemma zhB (hp:Computable p) (i:Idx) :
  Computable λx=>zhA (p x) i:=by
 have h:=option_getD hp (const ([],[1]))
 fin_cases i
 · exact fst.comp h
 · exact snd.comp h
 · exact Computable.cond (Primrec.option_isSome.to_comp.comp hp) (const _) (const _)
lemma qAn {x:X->A} (hs:Computable s) (hg:Computable gs) (hw:Computable w)
  (hx:Computable x):Computable λu=>fetch (s u) (gs u) (w u) (x u) :=
 atIC.comp hw (indexC (fst.comp hs) hg hx)
lemma eqC (hs:Computable s) (hp:Computable p) (ht:Computable t) :
  Computable λx=>eqPt (s x).1 (p x) (t x) :=
 eqPtC.comp ((fst.comp hs).pair (hp.pair ht))
end
section
variable {p t:PtCode} {P Q:Pts E H}
lemma qrN (h:Setup β E q s gs ps) (hp:Dec β p P) (ht:Dec β t Q) :
  eqPt s.1 p t=true↔P=Q:=by
 rw [eqPt_iff β h.pres.1,show decodePt (val β) p=_ from hp,
  show decodePt (val β) t=_ from ht,coords_injective.eq_iff]
lemma qrR (hp:Dec β p P):val β ∘ zhA p=row P:=by
 cases p <;> cases P <;> simp [Dec,coords,decodePt] at hp
 · funext i;fin_cases i <;> simp [zhA,row,val_single,val_nil]
 · obtain ⟨rfl,rfl⟩:=hp
   funext i;fin_cases i <;> simp [zhA,row,val_single,val_nil]
lemma qrM {x:A} {σ:GalH K H} (hx:Key β x σ) (hp:Dec β p P) :
   Dec β (recode x p) (Action E σ P):=by
 cases p <;> cases P <;> simp [Dec,coords,decodePt] at hp
 · exact (congrArg coords (map_zero (Action E σ))).symm
 · obtain ⟨rfl,rfl⟩:=hp
   simp [Dec,recode,decodePt,coords,Action,embed,Affine.Point.map_some,transform hx]
variable (h:Setup β E q s gs ps)
include h
lemma qrP (hp:Dec β p P):Dec β (qWt s p) (-P):=by
 cases p <;> cases P <;> simp [Dec,coords,decodePt] at hp
 · exact (congrArg coords (neg_zero : -(0:Pts E H)=0)).symm
 · obtain ⟨rfl,rfl⟩:=hp
   have he:=(Classical.choice ops).models β h.pres
   simp only [Dec,qWt,decodePt,Option.map_some,Affine.Point.neg_some,coords,
    he.neg,h.curve_eq]
lemma qrQ (hp:Dec β p P) (ht:Dec β t Q):Dec β (T.plus s p t) (P+Q):=by
 have aux {F:Type} [Field F] [NumberField F] [inst:DecidableEq F] {a:F}
   (h:valid a s.1) {W:Affine F} (he:curve (val a) s=W) {X Y:W.Point}
   (hx:decodePt (val a) p=coords X) (hy:decodePt (val a) t=coords Y) :
   decodePt (val a) (T.plus s p t)=coords (X+Y):=by
  have hi:inst=Classical.typeDecidableEq F:=Subsingleton.elim _ _
  subst inst
  exact (T.models a h).plus he hx hy
 exact aux h.pres h.curve_eq hp ht
lemma qrO (hp:Dec β p P) (n:ℕ):Dec β (mult T s p n) (n•P):=by
  induction n with
  | zero=>rw [zero_smul];rfl
  | succ n ih=>rw [succ_nsmul];exact qrQ T h ih hp
lemma qrS (hp:Dec β p P) (ht:Dec β t Q):Dec β (zEW T s p t) (P-Q):=by
 rw [sub_eq_add_neg];exact qrQ T h hp (qrP h ht)
end
end Code
end Witness
end
end PRank
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA
open Pin21
namespace OAI.NumberTheory.RankCircuits.XTR.Vertical
open NSA Growth HX HX.Obj
variable {G H:Scale} {κ:HX.Sig G} {C:HX G κ} {κ₂:HX.Sig H} {E:HX H κ₂}
variable {V:E.Obj} {O:C.Obj} (v:Vertical ledgerD V O)
open ScaleSeq
def high (charge:V.Sector->G.R) (a):=charge a+(1 - v.mass a)
def low (charge:V.Sector->G.R) (a):=charge a+v.mass a
def tariff (x:G.R):=fineRate G*(5*x - x^2)
lemma qQz:Legal (@tariff G):=by unfold tariff;exact λI=>plot_fun λJ r x a=>Plot.app (Plot.app (Scale.legal_mul J) (legal_auto (fineRate G) J)) (Plot.app (Plot.app (Scale.legal_sub J) (Plot.app (Plot.app (Scale.legal_mul J) (legal_auto 5 J)) ‹Plot x›)) (Plot.app (Scale.legal_pow 2 J) ‹Plot x›))
def cost (c) (h l):=load (v.flow h l)+tariff (v.high c h)+tariff (v.low c l)
def rent (G:Scale):=fineRate G/G.res iterCap
structure Plateau (tokens:V.Sector->Prop) where
 live:¬ ledgerD.Tiny O.dim.val
 h:V.Sector
 l:V.Sector
 charge:V.Sector->G.R
 zone:V.Sector->Prop
 moveH {a}:Move tokens h 5 a->zone a
 moveL {a}:Move tokens l 5 a->zone a
 tight {a}:zone a->v.Tight a
 nn {a}:zone a->0<=charge a
 cheapH:v.high charge h<=1/1000
 cheapL:v.low charge l<=1/1000
 free {a}:tokens a->charge a=0
 submod {a b}:zone a->zone b->zone (a⊓b)->zone (a⊔b) →
  charge (a⊓b)+charge (a⊔b)<=charge a+charge b
 stable {a b}:Move tokens h 5 a->Move tokens l 5 b →
  v.cost charge h l<=v.cost charge a b+2*rent G
lemma zGu (coarse:ledgerD<=G) {x:G.R} (p:0<=x) (b:x<=2) :
  fineRate G*x<=tariff x:=by
 unfold tariff
 exact mul_le_mul_of_nonneg_left (by nlinarith) (zero_le_one.trans (costly coarse))
lemma zkG {T:Scale} (u:QS 100<=T):T.Mod (Q 0) :=
 ((Grow.of_not_flip (Q_gap (by decide:0<100))).expand (QS_cmp _).2).expand u
lemma zkI {T:Scale} (u:QS 100<=T) (h:T<=G):T.Mod (G.res (Q 0)).val :=
 (((Scale.res_approx ((zkG u).mono h)).shrink h).symm.bounded (zkG u))
lemma zkH {T:Scale} (u:QS 100<=T) (h:T<=G):T.Mod (fineRate G).val:=by
 unfold fineRate
 rw [Scale.R.val_div,div_eq_mul_inv,Scale.R.val_ofNat]
 exact (zkI u h).mul
  (Scale.mod_inv_of_nontiny (not_not.mpr (Grow.of_nonneg_le zero_le_one (by norm_num))))
lemma qKC (coarse:ledgerD<=G) :
  G.Mod iterCap/\0<G.res iterCap:=by
 have m:=iter_mod.mono coarse
 have b:1<=(iterCap:Hy ℝ) :=
  ((Q_Slack_gap _).lt_of_mod (Grow.refl 1) (Slack_positive _).le).le
 exact ⟨m,zero_lt_one.trans_le (by simpa using resLow G.mod_one m b)⟩
lemma zpj (coarse:ledgerD<=G):0<=rent G :=
 div_nonneg (zero_le_one.trans (costly coarse)) (qKC coarse).2.le
lemma zpi (coarse:ledgerD<=G) :
  (QS 509999900).Tiny (rent G).val:=by
 let T:=QS 509999900
 have b:T<=G:=(QS_strictMono.monotone (by decide:509999900<=510000000)).trans coarse
 have h:Much T.v 1 (iterCap:Hy ℝ) :=
  (Q_Slack_gap 680000000).shrink
   ((Scale.le_def.mp (QS_strictMono.monotone
    (by decide:509999900<=509999999))).expand (QS_cmp 509999999).1)
 have m:=(qKC coarse).1
 have u:Much T.v 1 (G.res iterCap).val :=
  λe=>h (((Scale.res_approx m).shrink b).bounded e)
 exact u.divTiny (zkH (QS_strictMono.monotone (by decide:100<=509999900)) b)
end OAI.NumberTheory.RankCircuits.XTR.Vertical
end
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Casting
open OAI.NumberTheory.RankCircuits
open Spectrum
abbrev Scenery.wf (s:Scenery):=Wind.frame s.chart
def Scenery.ink (s:Scenery):FQ.Book s.theater.clock :=
 λ _ l=>WLabel.F l=s.wf
def Production.qbn (s:Production) :=
 ∀ v l,s.ink v l->s.book v l
end OAI.NumberTheory.EllipticRank.Casting
end
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA
open Pin21
namespace OAI.NumberTheory.RankCircuits.XTR.Vertical
open NSA Growth HX HX.Obj
variable {G H:Scale} {κ:HX.Sig G} {C:HX G κ} {κ₂:HX.Sig H} {E:HX H κ₂}
variable {V:E.Obj} {O:C.Obj} (v:Vertical ledgerD V O)
open ScaleSeq
namespace Forest
variable {v} {J:NSA.Obj.{0}} {tile:J->V.Sector} (f:v.Forest tile)
def bill (i:f.I):=G.res (f.time i)*rent G
lemma speed (i):0<=(f.time i:(fixed ℝ))/\G.Mod (f.time i):=by
 have p:0<=(f.time i:(fixed ℝ)):=trop_hnatCast _
 have e:(f.time i:(fixed ℝ)) <= iterCap:=hnatCast_le.mpr (f.ltCap i)
 exact ⟨p,Scale.Mod.of_between (qKC v.coarse).1 p e⟩
lemma qiM:Legal f.bill:=by
 change Legal (λi=>G.res' _ (f.speed i).2*rent G)
 exact legal_fun λT j a=>(Scale.legal_mul.map ((G.legal_res'.map
  (Lift.plot_map (λx:ℕ=>(x:ℝ)) (f.ltLeg.map a))).app (plot_proof λi =>
   (f.speed (j i)).2))).app (legal_auto (rent G) T)
lemma bill_nn (i):0<=f.bill i :=
 mul_nonneg (resNn (f.speed i).2 (f.speed i).1) (zpj v.coarse)
lemma qiN {i j} (e:f.time j=f.time i+1) :
  f.bill j=f.bill i+rent G:=by
 rw [bill,bill,e]
 rw [hnatCast_add,hnatCast_one]
 simp [Scale.res_add (f.speed i).2 G.mod_one,add_mul]
lemma early {i} (h:f.bill i<fineRate G):f.time i < iterCap:=by
 apply (f.ltCap i).lt_of_ne
 intro e
 rw [bill,e,rent,mul_div_cancel₀ _ (qKC v.coarse).2.ne'] at h
 exact lt_irrefl _ h
end Forest
end OAI.NumberTheory.RankCircuits.XTR.Vertical
end
namespace PRank
noncomputable section
open Conjectures.CenterManuscripts
open WeierstrassCurve hiding IsIntegral
open scoped Classical
open Geo Adic Filter NumberField
open WeierstrassCurve.Projective
open scoped WeierstrassCurve.Projective
namespace Witness
open FieldSysCommon Computable Build
namespace Code
variable {X:Type} [Primcodable X]
variable {K:Type} [Field K] [NumberField K] {E:WeierstrassCurve K}
variable {H:IntermediateField K (L K)} [NumberField H] {β:H}
variable {s:Input} {q m:ℕ} {gs:List A} {ps:List PtCode}
variable (T:Ops)
def cycle (s:Input) (gs:List A) (w:Word) :=
 gs.all λx=>gs.all λy=>eqPt s.1 (fetch s gs w (subA x y))
  (T.plus s (fetch s gs w x) (recode x (fetch s gs w y)))
def same (s:Input) (gs:List A) (ps:List PtCode) (m:ℕ) (v w:Word) :=
 ps.any λp=>eqPt s.1 (mult T s p m) none &&
  gs.all λx=>eqPt s.1
   (zEW T s (mult T s (fetch s gs v x) 2) (mult T s (fetch s gs w x) 2))
   (zEW T s (recode x p) p)
section
variable {s:X->Input} {gs:X->List A} {ps:X->List PtCode} {m:X->ℕ} {v w:X->Word}
lemma qrB (hs:Computable s) (hg:Computable gs) (hw:Computable w) :
  Computable λa=>cycle T (s a) (gs a) (w a):=by
 unfold cycle
 apply allC hg
 unfold Computable₂;dsimp only
 apply allC (hg.comp fst)
 unfold Computable₂;dsimp only
 have f:=fst.comp (fst (α:=X×A) (β:=A))
 have x:=snd.comp (fst (α:=X×A) (β:=A))
 have y:=snd (α:=(X×A)) (β:=A)
 have k {u:(X×A)×A->A} (hu:Computable u):=qAn (hs.comp f) (hg.comp f) (hw.comp f) hu
 exact eqC (hs.comp f) (k (subAC.comp x y)) (plusC T (hs.comp f) (k x) (recodeC.comp x (k y)))
lemma ztz (hs:Computable s) (hg:Computable gs) (hp:Computable ps) (hm:Computable m)
  (hv:Computable v) (hw:Computable w) :
  Computable λa=>same T (s a) (gs a) (ps a) (m a) (v a) (w a):=by
 unfold same
 apply anyC hp
 unfold Computable₂;dsimp only
 refine Primrec.and.to_comp.comp
  (eqC (hs.comp fst) (multC T (hs.comp fst) snd (hm.comp fst)) (const none)) ?_
 apply allC (hg.comp fst)
 unfold Computable₂;dsimp only
 have f:=fst.comp (fst (α:=X×PtCode) (β:=A))
 have p:=snd.comp (fst (α:=X×PtCode) (β:=A))
 have g:=hs.comp f
 exact eqC g (zEX T g
  (multC T g (qAn g (hg.comp f) (hv.comp f) snd) (const 2))
  (multC T g (qAn g (hg.comp f) (hw.comp f) snd) (const 2)))
  (zEX T g (recodeC.comp snd p) p)
end
lemma qrC (h:Setup β E q s gs ps) {w:Word} {c:Cand E H q} (hw:read β s gs w c) :
  cycle T s gs w=true↔coc E c:=by
 unfold cycle coc
 apply h.keys.all;intro x σ hx
 apply h.keys.all;intro y τ hy
 have hk:Key β (subA x y) (σ*τ):=(transform hx y).trans (congrArg σ hy)
 exact qrN h (hw _ _ hk) (qrQ T h (hw x σ hx) (qrM hx (hw y τ hy)))
lemma ztI (h:Setup β E (2*m) s gs ps) {v w:Word} {a b:Cand E H (2*m)}
  (hv:read β s gs v a) (hw:read β s gs w b) :
  same T s gs ps m v w=true↔equiv E m a b:=by
 unfold same equiv
 apply h.pts.any;intro p t ht
 rw [Bool.and_eq_true]
 refine and_congr (qrN h (qrO T h ht m) (show Dec β none (0:Pts E H) from rfl)) ?_
 apply h.keys.all;intro x σ hx
 exact qrN h (qrS T h (qrO T h (hv _ _ hx) 2) (qrO T h (hw _ _ hx) 2))
  (qrS T h (qrM hx ht) ht)
def zG3 (s:Input) (r:ℕ) (l:List A) (U:Rows A) (x:A) (p t:PtCode) :=
 matrices l λZ=>frame T s r Z && (bridge T s r U (zhA t) Z &&
  bridge T s r Z (zhA (zEW T s p t)) (move (subA x) U))
def zGJ (s:Input) (gs:List A) (ps:List PtCode) (r:ℕ) (l:List A) (w:Word) :=
 matrices l λU=>frame T s r U && gs.all λx =>
  ps.all λt=>zG3 T s r l U x (fetch s gs w x) t
section
variable {s:X->Input} {gs l:X->List A} {ps:X->List PtCode} {r:X->ℕ} {w:X->Word}
set_option maxHeartbeats 400000 in
lemma zG4 {u:X->Rows A} {x:X->A} {p t:X->PtCode}
  (hs:Computable s) (hr:Computable r) (hl:Computable l)
  (hu:∀ i j,Computable λa=>u a i j) (hx:Computable x)
  (hp:Computable p) (ht:Computable t) :
  Computable λa=>zG3 T (s a) (r a) (l a) (u a) (x a) (p a) (t a):=by
 refine matricesC (b:=λa Z=>frame T (s a) (r a) Z &&
  (bridge T (s a) (r a) (u a) (zhA (t a)) Z &&
  bridge T (s a) (r a) Z (zhA (zEW T (s a) (p a) (t a))) (move (subA (x a)) (u a)))) hl ?_
 have f:=fst (α:=X) (β:=List A)
 have z:=snd (α:=X) (β:=List A)
 have hf:=hs.comp (g:=Prod.fst) f
 have hg:=hr.comp (g:=Prod.fst) f
 have hz:=matrixC z
 have a:=frameC T hf hg (U:=λa=>matrix a.2) hz
 have b:=bridgeC T hf hg (U:=λa=>u a.1) (w:=λa=>zhA (t a.1))
  (Z:=λa=>matrix a.2) (λi j=>(hu i j).comp (g:=Prod.fst) f) (zhB (ht.comp (g:=Prod.fst) f)) hz
 have c:=bridgeC T hf hg (U:=λa=>matrix a.2)
  (w:=λa=>zhA (zEW T (s a.1) (p a.1) (t a.1)))
  (Z:=λa=>move (subA (x a.1)) (u a.1)) hz
  (zhB (zEX T hf (hp.comp (g:=Prod.fst) f) (ht.comp (g:=Prod.fst) f)))
  (λi j=>subAC.comp (hx.comp (g:=Prod.fst) f) ((hu i j).comp (g:=Prod.fst) f))
 exact Primrec.and.to_comp.comp a (Primrec.and.to_comp.comp b c)
def localTest (s:Input) (gs:List A) (ps:List PtCode) (r:ℕ) (l:List A) (w:Word)
 (U:Rows A):=gs.all λx=>ps.all λt =>
  zG3 T s r l U x (fetch s gs w x) t
lemma qTa {u:X->Rows A} (hs:Computable s) (hg:Computable gs) (hp:Computable ps)
  (hr:Computable r) (hl:Computable l) (hw:Computable w)
  (hu:∀ i j,Computable λa=>u a i j) :
  Computable λa=>localTest T (s a) (gs a) (ps a) (r a) (l a) (w a) (u a):=by
 have g:=fst (α:=X) (β:=A)
 have f:=fst (α:=X×A) (β:=PtCode)
 have root:=g.comp f
 have x:=snd.comp f
 have k:=hs.comp root
 have ht:=snd (α:=X×A) (β:=PtCode)
 have hfetch:=qAn k (hg.comp root) (hw.comp root) x
 have hm:∀ i j,Computable λa:(X×A)×PtCode=>u a.1.1 i j :=
  λi j=>(hu i j).comp (g:=λa:(X×A)×PtCode=>a.1.1) root
 have hb:=zG4 T k (hr.comp root) (hl.comp root) (u:=λa=>u a.1.1)
  hm x hfetch ht
 have hc:=allC (hp.comp g) hb.to₂
 exact allC hg hc.to₂
lemma zGK (hs:Computable s) (hg:Computable gs) (hp:Computable ps)
  (hr:Computable r) (hl:Computable l) (hw:Computable w) :
  Computable λa=>zGJ T (s a) (gs a) (ps a) (r a) (l a) (w a):=by
 have g:=fst (α:=X) (β:=List A)
 have z:=snd (α:=X) (β:=List A)
 have hz:=matrixC z
 have ha:=frameC T (hs.comp g) (hr.comp g) (U:=λa=>matrix a.2) hz
 have hb:=qTa T (hs.comp g) (hg.comp g) (hp.comp g) (hr.comp g)
  (hl.comp g) (hw.comp g) (u:=λa=>matrix a.2) hz
 have hc:=Primrec.and.to_comp.comp ha hb
 exact matricesC (b:=λa U=>frame T (s a) (r a) U &&
   localTest T (s a) (gs a) (ps a) (r a) (l a) (w a) U) hl hc
end
lemma zGL (h:Setup β E q s gs ps) {w:Word} {c:Cand E H q}
  (hw:read β s gs w c) (r:ℕ) (l:List A) :
  zGJ T s gs ps r l w=true↔trial E c r (box β l):=by
 unfold zGJ trial
 apply matrices_spec
 intro U
 rw [Bool.and_eq_true,frame_spec T β h.pres,h.curve_eq]
 apply and_congr_right
 intro _
 apply h.keys.all;intro x σ hx
 apply h.pts.all;intro t P ht
 unfold zG3
 apply matrices_spec
 intro Z
 have he:move (val β) (move (subA x) U)=move σ (move (val β) U) :=
  funext λi=>funext λj=>transform hx _
 rw [Bool.and_eq_true,Bool.and_eq_true,frame_spec T β h.pres,bridge_spec T β h.pres,
  bridge_spec T β h.pres,h.curve_eq,qrR ht,qrR (qrS T h (hw x σ hx) ht),he]
def group (s:Input) (gs:List A) (ps:List PtCode) (m N r:ℕ) (l:List A)
   (ws:List Word) :=
 (List.range N).all (λi=>cycle T s gs (atI ws i) && zGJ T s gs ps r l (atI ws i)) &&
  (List.range N).all λi=>(List.range N).all λj =>
    !decide (i<j) || !(same T s gs ps m (atI ws i) (atI ws j))
def pack (s:Input) (gs:List A) (ps:List PtCode) (m N r:ℕ) (l:List A) :=
 (arrays (arrays ps gs.length) N).any (group T s gs ps m N r l)
section
variable {s:X->Input} {gs l:X->List A} {ps:X->List PtCode} {r m N:X->ℕ}
lemma qF9 {ws:X->List Word} (hs:Computable s) (hg:Computable gs) (hp:Computable ps)
  (hm:Computable m) (hn:Computable N) (hr:Computable r)
  (hl:Computable l) (hw:Computable ws) :
  Computable λx=>group T (s x) (gs x) (ps x) (m x) (N x) (r x) (l x) (ws x):=by
 have f:=fst (α:=X) (β:=ℕ)
 have g:=fst (α:=X×ℕ) (β:=ℕ)
 have c:=f.comp g
 have n:=snd (α:=X) (β:=ℕ)
 have w:=atIC.comp (hw.comp f) n
 have a:=qrB T (hs.comp f) (hg.comp f) w
 have b:=zGK T (hs.comp f) (hg.comp f) (hp.comp f) (hr.comp f) (hl.comp f) w
 have t:=Primrec.list_range.to_comp.comp hn
 have left:=allC t (Primrec.and.to_comp.comp a b).to₂
 have d:=ztz T (hs.comp c) (hg.comp c) (hp.comp c) (hm.comp c)
  (w.comp g) (atIC.comp (hw.comp c) snd)
 have k:=Primrec.nat_lt.decide.to_comp.comp (n.comp g) snd
 have u:=allC (t.comp f) (Primrec.or.to_comp.comp (Primrec.not.to_comp.comp k)
  (Primrec.not.to_comp.comp d)).to₂
 exact Primrec.and.to_comp.comp left (allC t u.to₂)
lemma zbu (hs:Computable s) (hg:Computable gs) (hp:Computable ps)
  (hm:Computable m) (hn:Computable N) (hr:Computable r) (hl:Computable l) :
  Computable λx=>pack T (s x) (gs x) (ps x) (m x) (N x) (r x) (l x):=by
 have f:=fst (α:=X) (β:=List Word)
 have a:=qF9 T (hs.comp f) (hg.comp f) (hp.comp f) (hm.comp f)
  (hn.comp f) (hr.comp f) (hl.comp f) snd
 exact anyC (arraysC.comp (arraysC.comp hp (list_length.comp hg)) hn) a.to₂
end
lemma qeQ (n:ℕ) (b:ℕ->Bool):(List.range n).all b=true ↔ ∀ i:Fin n,b i=true:=by
 simp [List.all_eq_true,Fin.forall_iff]
lemma zbD {N r:ℕ} {l:List A} (h:Setup β E (2*m) s gs ps) :
   pack T s gs ps m N r l=true↔Pack E H m N r (box β l):=by
 unfold pack Pack
 apply ((words h).arrays N).any
 intro ws c hc
 unfold group
 rw [Bool.and_eq_true,qeQ,qeQ]
 apply and_congr
 · apply forall_congr';intro i
   rw [Bool.and_eq_true,qrC T h (hc i),zGL T h (hc i)]
 apply forall_congr';intro i;rw [qeQ]
 apply forall_congr';intro j
 simp only [Bool.or_eq_true,Bool.not_eq_true',Bool.eq_false_iff,ne_eq,
   decide_eq_true_eq,ztI T h (hc i) (hc j),Fin.lt_def,imp_iff_not_or]
end Code
namespace Code
variable {X:Type} [Primcodable X]
abbrev Problem:=Input×ℕ×ℕ
abbrev qcl:=Cert×ℕ×List A
abbrev qa7:=(Input×ℕ)×Cert->Prop
abbrev qbt:=A×ℕ×List A->Prop
def zoS (T:Ops) (x:Problem) (w:qcl) :=
 !pack T (translate w.1.h w.1.a0 x.1) (qgl w.1) w.1.points x.2.1 x.2.2 w.2.1 w.2.2
lemma zoT (T:Ops):Computable₂ (zoS T):=by
 have x:=fst (α:=Problem) (β:=qcl)
 have y:=snd (α:=Problem) (β:=qcl)
 have t:=fst.comp y
 have s:=translateC (fst.comp t) (fst.comp (snd.comp t)) (fst.comp x)
 have p:=snd.comp (snd.comp (snd.comp t))
 exact (Primrec.not.to_comp.comp (zbu T s (qgm.comp t) p (fst.comp (snd.comp x))
  (snd.comp (snd.comp x)) (fst.comp (snd.comp y)) (snd.comp (snd.comp y)))).to₂
def upper (T:Ops) (g:qa7) (l:qbt) (x:Problem):Prop :=
 ∃ w:qcl,g ((x.1,2*x.2.1),w.1)/\l (w.1.h,w.2)/\zoS T x w=true
lemma zLn (T:Ops) {g:qa7} {l:qbt} (hg:REPred g) (hl:REPred l) :
  REPred (upper T g l):=by
 obtain ⟨G,cG,eG⟩:=Upper.robust hg
 obtain ⟨L,cL,eL⟩:=Upper.robust hl
 let b (x:Problem) (t:qcl×ℕ×ℕ) :=
  G (((x.1,2*x.2.1),t.1.1),t.2.1) && L ((t.1.1.h,t.1.2),t.2.2) && zoS T x t.1
 have hb:Computable₂ b:=by
  have x:=fst (α:=Problem) (β:=qcl×ℕ×ℕ)
  have y:=snd (α:=Problem) (β:=qcl×ℕ×ℕ)
  have w:=fst.comp y
  have h:=Primrec.nat_mul.to_comp.comp (const 2) (fst.comp (snd.comp x))
  have a:=cG.to_comp.comp ((((fst.comp x).pair h).pair (fst.comp w)).pair (fst.comp (snd.comp y)))
  have d:=cL.to_comp.comp (((fst.comp (fst.comp w)).pair (snd.comp w)).pair (snd.comp (snd.comp y)))
  exact (Primrec.and.to_comp.comp (Primrec.and.to_comp.comp a d) ((zoT T).comp x w)).to₂
 apply (existsRE hb).of_eq
 intro x
 simp only [upper,b,Bool.and_eq_true,eG,eL]
 constructor
 · rintro ⟨⟨w,i,j⟩,⟨a,b⟩,c⟩;exact ⟨w,⟨i,a⟩,⟨j,b⟩,c⟩
 rintro ⟨w,⟨i,a⟩,⟨j,b⟩,c⟩;exact ⟨(w,i,j),⟨a,b⟩,c⟩
lemma qdN:UpperSpec:=by
 obtain ⟨T⟩:=ops
 obtain ⟨g,hg,gOK⟩:=build
 obtain ⟨R,hR,rOK⟩:=residue
 refine ⟨upper T g R,zLn T hg hR,?_⟩
 intro K _ _ a l ha b c d e f E hE m hm N
 let y:Input:=(l,b,c,d,e,f)
 obtain ⟨hex,hs⟩ := @gOK K _ _ a l ha b c d e f hE (2*m) (by omega)
 have checkH (t:Cert) (ht:g ((y,2*m),t)) :
    ∃ M H:IntermediateField K (L K), ∃ (_:NumberField M) (_:NumberField H)
     (_:Normal K H) (β:H),Nonempty (SplitData E (2*m) M H)/\valid β t.h ∧
      Setup β E (2*m) (translate t.h t.a0 y) (qgl t) t.points:=by
   obtain ⟨M,H,hM,hH,β,⟨data⟩,hn,hn',_,hβ,h0,hc,hp⟩:=hs t ht
   exact ⟨M,H,hM,hH,hn,β,⟨data⟩,hβ,hβ,val_curve h0 _ _ _ _ _ _,
    qLP ha hβ h0 hc,zka data hp⟩
 constructor
 · rintro ⟨⟨t,r,l'⟩,ht,hR',hr⟩
   obtain ⟨M,H,hM,hH,hn,β,⟨data⟩,hβ,h⟩:=checkH t ht
   have cover:=((rOK β hβ r).2 l' hR').2
   by_contra! hle
   have yes:=(zbD T h).mpr (attain E data hm hle cover)
   change (!pack T (translate t.h t.a0 y) (qgl t) t.points m N r l')=true at hr
   rw [yes] at hr;contradiction
 intro hlt
 obtain ⟨t,ht⟩:=hex
 obtain ⟨M,H,hM,hH,hn,β,⟨data⟩,hβ,h⟩:=checkH t ht
 obtain ⟨r,hr⟩:=blocked E data hm hlt
 obtain ⟨⟨l',hl⟩,hsound⟩:=rOK β hβ r
 refine ⟨(t,r,l'),ht,hl,?_⟩
 change (!pack T (translate t.h t.a0 y) (qgl t) t.points m N r l')=true
 rw [Bool.not_eq_true',Bool.eq_false_iff,ne_eq,zbD T h]
 exact λyes=>hr (monotone_pack E (hsound l' hl).1 yes)
lemma done:Target:=upper_search qdN
end Code
end Witness
end
end PRank
noncomputable section
lemma Conjectures.CenterManuscripts.qa1:(by
 classical
 exact let A:=List ℚ;let P:=List (A×ℕ×ℕ);let pol:=λv:A=>(v.zipIdx.map (λt=>Polynomial.C t.1*Polynomial.X^t.2:ℚ×ℕ->Polynomial ℚ)).sum;let valid:=λ{K:Type} [Field K] [NumberField K] (a:K) (l:A)=>minpoly ℚ a=pol l/\Algebra.adjoin ℚ ({a}:Set K) = ⊤; let val:=λ{K:Type} [Field K] [NumberField K] (a:K) (v:A)=>Polynomial.aeval a (pol v); ∃ F:(A×A×A×A×A×A) →. ℕ,Partrec F /\ ∀ (K:Type) [Field K] [NumberField K] (a:K) (l:A),valid a l -> ∀ b c d e f:A,let E:WeierstrassCurve K:=⟨val a b,val a c,val a d,val a e,val a f⟩; ∀ [E.IsElliptic],let L:=AlgebraicClosure K;let G:=L ≃ₐ[K] L;let B:=(E.toAffine.baseChange L).Point;let act:=λσ:G=>WeierstrassCurve.Affine.Point.map (W':=E.toAffine) σ.toAlgHom;let lc:=λ(z:G->B) (V:Type) [Field V] [Algebra K V]=>∀ ι:L →ₐ[K] AlgebraicClosure V, ∃ P:(E.toAffine.baseChange (AlgebraicClosure V)).Point, ∀ (τ:AlgebraicClosure V ≃ₐ[V] AlgebraicClosure V) (σ:G),(∀ x,τ (ι x)=ι (σ x))->WeierstrassCurve.Affine.Point.map (W':=E.toAffine) ι (z σ)=WeierstrassCurve.Affine.Point.map (W':=E.toAffine) τ.toAlgHom P - P;let Z:=λz:G->B=>IsLocallyConstant z/\(∀ σ τ,z (σ*τ)=z σ+act σ (z τ))/\(∀ v:NumberField.InfinitePlace K,lc z v.Completion) /\ ∀ v:IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K),lc z (v.adicCompletion K);let X:=λp:ℕ=>Quot (λz w:{z:G->B // Z z /\ ∃ j:ℕ, ∃ P:B, ∀ σ,(p^j)•z σ=act σ P - P}=>∃ T:B, ∀ σ,z.val σ - w.val σ=act σ T - T);(∃ p:ℕ,Nat.Prime p/\Finite (X p)) -> ∃ r∈F (l,b,c,d,e,f),r=Module.finrank ℤ E.toAffine.Point):=by
 exact PRank.Witness.Code.done
open OAI.NumberTheory.RankCircuits.NSA.Pin21
namespace OAI.NumberTheory.EllipticRank.Casting
open OAI.NumberTheory.RankCircuits NSA Growth
open OAI.NumberTheory.EllipticRank.FQ
structure Runnable (f:Hy Frame) (G:Scale) (A:(fixed ℝ)):Prop where
 ready:Oracle.Ready
 age:1<=A/\(Much 2 A ((by refine (im (ad start f) _).pick ?_;exact (λρ=>Nat.cast ρ.2.s.J))))
 width:Oracle.width<=(by refine (im (ad start f) _).pick ?_;exact (λρ=>Nat.cast ρ.2.s.M))
 L_mod:(Grow G.v ((by refine (im (ad start f) _).pick ?_;exact (λρ=>ρ.2.s.L))) 1)
 g_large:(Much G.v 1 ((by refine (im (ad start f) _).pick ?_;exact (λρ=>Nat.cast ρ.2.s.G))))
 marks_light:G.Light (I:=(obj (ad start f) (λ(ρ:(_:Unit)×Frame)=>ρ.2.Label))) (by refine (im (ad start f) _).pick ?_;exact (λρ=>ρ.2.labels))
 places_test:Testable (obj (ad start f) (λ(ρ:(_:Unit)×Frame)=>ρ.2.K.V))
end Casting
end EllipticRank
end NumberTheory
end OAI
end
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA.Pin21
namespace OAI
namespace NumberTheory
namespace EllipticRank
namespace Casting
open OAI.NumberTheory.RankCircuits NSA Growth
open OAI.NumberTheory.EllipticRank.FQ
lemma runnable (x:Input):Runnable x.f x.G x.A :=
 { ready:=x.ready
   age:=x.age
   width:=x.width
   L_mod:=x.L_mod
   g_large:=x.g_large
   marks_light:=x.marks_light
   places_test:=x.places_test }
def qCW (p:Hy Production):Hy Frame:=(by refine (im (ad start p) _).pick ?_;exact (λρ=>Production.frame ρ.2))
structure Performance where
 p:Hy Production
 G:Scale
 A:(fixed ℝ)
 run:Runnable (qCW p) G A
abbrev Performance.input (z:Performance):FQ.Input :=
 { z.run with f:=qCW z.p,G:=z.G,A:=z.A }
lemma Performance.label (z:Performance) :
  z.input.P=fixed Nat.Primes:=by
 refine (ask (ad start z.p) _).use ?_
 rintro ⟨_,P⟩
 rfl
end OAI.NumberTheory.EllipticRank.Casting
end
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Casting
open OAI.NumberTheory.RankCircuits Spectrum
namespace Scenery
variable (s:Scenery)
abbrev Page :=
 {U:Set s.wf.M // IsCell U/\PosBand U}×ℕ
def label (p:s.Page):WLabel s.scene :=
 ⟨s.wf,p.1.val,p.1.property.1,p.1.property.2,p.2⟩
lemma space:FQ.Space 5 s.wf.M :=
 FQ.Space.inj (Wind.mom _) (.arrow .countable .real) (Wind.mom _).injective
def zCc:FQ.Spines s.ink :=
 λ _ =>
  { Key:=s.Page
    lab:=s.label
    covers:=by
     rintro ⟨f,U,c,p,k⟩ e
     change f=s.wf at e
     subst f
     exact ⟨⟨⟨U,c,p⟩,k⟩,rfl⟩
    space := .prod (.subtype (.set s.space)) .countable
    val:=λ _=>FQ.Space.ainf _ }
end Scenery
lemma booking [WAPI] (gate:Gate.Audience)
  (p:Program) (house:Nonempty p.theater.House) :
  ∃ s:Production,s.toProgram=p/\s.qbn:=by
 obtain ⟨h⟩:=house
 obtain ⟨x⟩:=gate p.script h
 let P:=x.x.palette x.meets
 have key:Countable P.C.Key:=countable_key _
 have aux:FQ.Space 6 P.C.Aux:=by
  change FQ.Space 6 Empty
  exact .countable
 obtain ⟨r⟩:=FQ.Reader.exists_reader aux p.zCc x.contract
 exact ⟨⟨p,x,p.ink,r⟩,rfl,λ _ _=>id⟩
end Casting
namespace Casting
open OAI.NumberTheory.RankCircuits Square
open scoped Classical
namespace Flyer
variable {z:Scenery} (f:Flyer z)
structure Box:Prop where
 width (a) : |f.widths a| <= (z.n:ℝ)^2
 a : |Real.log f.s.a| <= (z.n:ℝ)^2
 b : |Real.log f.s.b| <= (z.n:ℝ)^2
 order:(f.s.m z.n:ℝ)<=(z.n:ℝ)^2
 price (j):commonPrice (f.A j)<(z.n:ℝ)^2
end Flyer
namespace Program
variable (z:Program)
def qcy:Prop :=
 ∀ (f:Flyer z.toScenery),f.Box →
 ∀ i:z.Item,f.Print i.sku 0 →
  |i.e| <= (z.n:ℝ)^2 -> |i.h| <= (z.n:ℝ)^2 →
   ∃ j:z.U,f.Print (z.item j).sku z.tix ∧
    i.e<=(z.item j).e+z.tix/\(z.item j).h <= i.h+z.tix
variable [Nonempty z.U]
def zoR (entropy height:ℝ) (j:z.U):ℝ :=
 max (entropy - (z.item j).e) ((z.item j).h - height)
lemma qy7 (f:Flyer z.toScenery) (e h:ℝ) :
   ∃ i:z.U, ∀ j,f.Print (z.item j).sku z.tix →
    f.Print (z.item i).sku z.tix/\z.zoR e h i<=z.zoR e h j:=by
 let:=Fintype.ofFinite z.U
 let S:Finset z.U:=Finset.univ.filter λj=>f.Print (z.item j).sku z.tix
 have mem j:j∈S↔_:=Finset.mem_filter_univ _
 by_cases hs:S.Nonempty
 · obtain ⟨i,a,b⟩:=S.exists_min_image (z.zoR e h) hs
   exact ⟨i,λj pj=>⟨(mem _).mp a,b j ((mem j).mpr pj)⟩⟩
 · exact ⟨Classical.ofNonempty,λj pj=>(hs ⟨j,(mem _).mpr pj⟩).elim⟩
def index (f:Flyer z.toScenery) (e h:ℝ):z.U :=
 (z.qy7 f e h).choose
abbrev pick (f:Flyer z.toScenery) (e h:ℝ):z.Item :=
 z.item (z.index f e h)
lemma index_spec (r:z.qcy) {f:Flyer z.toScenery} (box:f.Box)
  {i:z.Item} (p:f.Print i.sku 0)
  (ae : |i.e| <= (z.n:ℝ)^2) (ah : |i.h| <= (z.n:ℝ)^2)
  (e h:ℝ) :
  f.Print (z.pick f e h).sku z.tix ∧
   e - (z.pick f e h).e <= max (e - i.e) (i.h - h)+z.tix ∧
   (z.pick f e h).h - h <= max (e - i.e) (i.h - h)+z.tix:=by
 obtain ⟨j,q,a,b⟩:=r f box i p ae ah
 obtain ⟨pr,le⟩:=(z.qy7 f e h).choose_spec j q
 refine ⟨pr,max_le_iff.mp (le.trans ?_)⟩
 rw [← max_add_add_right]
 exact max_le_max (by linarith) (by linarith)
end Program
end OAI.NumberTheory.EllipticRank.Casting
end
