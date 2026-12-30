import Conjectures.CenterManuscripts.HilbertRationalRankAlgorithm.P089
import Conjectures.CenterManuscripts.HilbertRationalRankAlgorithm.P090
/- SPDX-License-Identifier: Apache-2.0
Modified for this proof from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2,
CGandGameEngineLearner/goldbach-proofs@e1d01966a06688ad52742408695dc1c57c922722
and cadamcat/tate-shafarevich-finiteness-lean4@7f684fc5d47bc2c0db67b59a84d9485c237994bf.
https://www.apache.org/licenses/LICENSE-2.0 -/
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA
open Pin21
open OAI.NumberTheory.RankCircuits.Growth
open OAI.NumberTheory.RankCircuits.Tropic
open OAI.NumberTheory.RankCircuits.Tropic.Steps
namespace OAI.NumberTheory.RankCircuits.XTR.Lab
open NSA Growth Tally HX HX.Obj
variable {G:Scale} {κ:HX.Sig G} {C:HX G κ} {E:Lab C}
variable {p:G.R} {D:Lab C}
structure Glass (E D:Lab C) (p:G.R) where
 showCut:E.Cut->D.Cut
 legal:Legal showCut
 mono:Monotone showCut
 leak (a b):(AlmostEq p ((showCut a).leak (showCut b)) (a.leak b))
namespace Glass
variable (g:Glass E D p)
def link (a:E.Cut) (u:D.Cut):=wall p (g.showCut a)=wall p u
lemma bot:g.link ⊥ ⊥ := by
 have e:=g.leak ⊤ ⊥
 rw [Cut.leak_eq,Cut.leak_eq] at e
 rw [link,wall_bot,wall_eq_bot]
 simp only [sup_bot_eq,Cut.dim_top,Cut.dim_bot] at e
 have a:=(g.showCut ⊤ ⊔ g.showCut ⊥).unit
 exact (e.symm.le.balance (by linarith only [a])).antisymm (.of_le (Cut.dim_nonneg _))
lemma dim (a):(AlmostEq p ((g.showCut a).dim) a.dim):=by
 have e:=g.leak a ⊥
 rw [Cut.leak_def,Cut.leak_def,
  inf_eq_right.mpr (g.mono bot_le),inf_bot_eq] at e
 exact e.absorb (wall_dim g.bot) (by rw [Cut.dim_bot,Cut.dim_bot];ring)
lemma top:g.link ⊤ ⊤ := by
 rw [link,wall_top,wall_eq_top, <- Cut.dim_top (E:=E)]
 exact g.dim _
lemma match_dim {a u} (x:g.link a u):(AlmostEq p u.dim a.dim) :=
 (wall_dim x).symm.trans (g.dim _)
lemma show_inf (a b) :
  wall p (g.showCut (a⊓b))=wall p (g.showCut a⊓g.showCut b):=by
 apply wall_eq_of_dim (wall_mono p (le_inf (g.mono inf_le_left) (g.mono inf_le_right)))
 have e:=g.leak a b;rw [Cut.leak_def,Cut.leak_def] at e
 exact (g.dim a).le.absorb (e.symm.add (g.dim (a⊓b)).symm).le (by linarith only)
lemma show_sup (a b) :
  wall p (g.showCut (a⊔b))=wall p (g.showCut a⊔g.showCut b):=by
 symm;apply wall_eq_of_dim (wall_mono p (sup_le (g.mono le_sup_left) (g.mono le_sup_right)))
 have e:=g.leak a b;rw [Cut.leak_eq,Cut.leak_eq] at e
 exact (g.dim (a⊔b)).le.absorb (e.add (g.dim b)).symm.le (by linarith only)
lemma parse:Parse p p g.link where
 top:=g.top
 bot:=g.bot
 inf x y:=(g.show_inf ..).trans (congrArg₂ (· ⊓ ·) x y)
 sup x y:=(g.show_sup ..).trans (congrArg₂ (· ⊔ ·) x y)
 mono {a b _ _} x y h:=by
  unfold link at x y
  rw [← x, <- y,wall_le]
  have v:=(g.leak a b).trans (AlmostEq.ofTiny (wall_le.mp h))
  rw [AlmostEq,sub_zero] at v
  exact v
lemma aleProject {p x y:G.R} (h:AlmostLE p x y):AlmostLE p.val x.val y.val:=by
 rw [AlmostLE] at h ⊢
 have k:Much p.val (max (x-y) 0).val (1:G.R).val:=h
 simpa only [Scale.R.val_max,Scale.R.val_sub,Scale.R.val_zero,Scale.R.val_one] using k
def cable:Cable E p D p 1 where
 aligned:=⟨Grow.selfBound p.val,Grow.selfBound p.val⟩
 link:=g.link
 bot:=g.bot
 top:=g.top
 go:=g.parse.go
 budget:=⟨zero_le_one,Grow.refl _⟩
 len x:=by rw [one_mul];exact aleProject (g.match_dim x).le
variable {X Y:E.Ray} {U V:D.Ray}
lemma pair (x:g.cable.Wire X U) (y:g.cable.Wire Y V) :
  (AlmostEq p (U.pair V) (X.pair Y)):=by
 obtain ⟨r,n,m,a,b⟩:=x.box
 obtain ⟨s,l,k,c,d⟩:=y.box
 let R:Reel p:=⟨r,n,m⟩
 let S:Reel p:=⟨s,l,k⟩
 have sh:=R.short
 have sh':=S.short
 rw [R.pair a,R.pair b]
 refine labEqSum R.short (Ray.spinPairLeg R.legal_mark U V) (Ray.spinPairLeg R.legal_mark X Y) ?_
 intro i
 rw [Ray.pair_comm _ V,Ray.pair_comm _ Y,S.pair c,S.pair d]
 refine labEqSum S.short (Ray.spinPairLeg S.legal_mark V _) (Ray.spinPairLeg S.legal_mark Y _) ?_
 intro j
 rw [Reel.spin_pair,Reel.spin_pair]
 have x:=x.cut (R.mark i)
 have y:=y.cut (S.mark j)
 have t:=((g.match_dim y).add (g.match_dim x)).mul_left
  (Grow.divBound (Grow.refl 1) (Grow.notSmall one_le_two))
 exact (g.match_dim (g.parse.inf y x)).absorb t.symm (by ring)
lemma energy (x:g.cable.Wire X U):(AlmostEq p U.energy X.energy) :=
 g.pair x x
variable (R:Reel p)
def click (X:E.Ray) (i:(fixed ℤ)):D.Cut :=
 if i <= -R.r then ⊤ else if R.r < i then ⊥ else g.showCut (X.cut i)
lemma legal_click:Legal (g.click R):=by
 refine legal_fun λ _ _ hx=>plot_fun λQ u _ hj => ?_
 exact plot_ite (legal_truth.map (Lift.plot_map₂ (λi r:ℤ=>i<=r) hj (legal_auto (-R.r) Q)))
  (legal_auto ⊤ Q) (plot_ite (legal_truth.map
   (Lift.plot_map₂ (λr i:ℤ=>r < i) (legal_auto R.r Q) hj)) (legal_auto ⊥ Q)
   (g.legal.map ((Ray.legal_cut.map (hx.reindex u)).app (Lift.plot_map (λi:ℤ=>(i:ℝ)) hj))))
lemma steps (X:E.Ray) (w) :
    Flag.StepCuts (λi=>g.click R X i w) (-R.r) R.r where
  full:=by simp [click]
  empty i h:=by
    have l:¬i <= -R.r:=by (linarith only [h,R.nn])
    simp [click,l,h]
  anti:=by
    intro i j h
    have m:=g.mono (show X.cut j<=X.cut i from λ _=>Flag.antitone _ (hintCast_le.mpr h))
    dsimp [click]
    split_ifs <;> first | exact bot_le | exact le_top | exact m w | exfalso;(linarith)
lemma legal_emit_aux {I:Probe} {X:I->E.Ray} {w:I->D.Ω}
  (hx:Plot X) (hw:Plot w):Plot (λi j=>g.click R (X i) j (w i)):=by
 refine plot_fun λ _ u _ hj => ?_
 exact (Cut.legal_val.map (((g.legal_click R).map (hx.reindex u)).app hj)).app (hw.reindex u)
def emit (X:E.Ray):D.Ray where
 val w:=(g.steps R X w).flag ((neg_nonpos.mpr R.nn).trans R.nn)
  (by rw [hintCast_neg];exact Grow.negLeft (Reel.mod R)) R.mod
  (legal_fun λQ _ hj =>
   (Cut.legal_val.map (((g.legal_click R).map (legal_auto X Q)).app hj)).app (legal_auto w Q))
 legal:=by
  refine legal_fun λQ _ hw => ?_
  exact ((((((((Flag.StepCuts.legal_flag.map (D.legal_V.map hw)).app (legal_auto (-R.r) Q)).app
   (legal_auto R.r Q)).app (g.legal_emit_aux R (legal_auto X Q) hw)).app (plot_proof _)).app (plot_proof _)).app
   (plot_proof _)).app (plot_proof _)).app (plot_proof _)
lemma legal_emit:Legal (g.emit R):=by
 refine legal_fun λ _ a ha => ?_
 change Plot (λi=>(g.emit R (a i)).val)
 refine plot_fun λQ u _ hw => ?_
 dsimp only [emit]
 exact ((((((((Flag.StepCuts.legal_flag.map (D.legal_V.map hw)).app (legal_auto (-R.r) Q)).app
  (legal_auto R.r Q)).app (g.legal_emit_aux R (ha.reindex u) hw)).app (plot_proof _)).app (plot_proof _)).app
  (plot_proof _)).app (plot_proof _)).app (plot_proof _)
lemma zbox (X):(g.emit R X).ZBox R.r:=by intro;dsimp [emit];exact Flag.StepCuts.zOn _
lemma wire (x:X.ZBox R.r):g.cable.Wire X (g.emit R X):=by
 refine ⟨x.whole R.nn R.tame,(g.zbox R X).whole R.nn R.tame,λi => ?_⟩
 rw [show (g.emit R X).cut ↑i=g.click R X i by
   (suffices q0:∀ (w:NSA.Obj.El D.Ω),((emit g R X).val w).cut (hintCast i)=(click g R X i).val w from (by have q1 := @id (∀ (w:NSA.Obj.El D.Ω),(Ray.cut (emit g R X) (hintCast i)).val w=(click g R X i).val w) q0;exact Cut.pilot_eq _ _ q1));intro;dsimp [emit];rw [Flag.StepCuts.cut_int]]
 unfold click;split
 · rw [show X.cut ↑i = ⊤ by (suffices q0:∀ (w:NSA.Obj.El E.Ω),(X.val w).cut (hintCast i) = ⊤ from (by have q1 := @id (∀ (w:NSA.Obj.El E.Ω),(Ray.cut X (hintCast i)).val w=Cut.val ⊤ w) q0;exact Cut.pilot_eq _ _ q1));exact λw=>(x w).steps.below ‹_›]
   exact g.cable.top
 split
 · rw [show X.cut ↑i = ⊥ by (suffices q0:∀ (w:NSA.Obj.El E.Ω),(X.val w).cut (hintCast i) = ⊥ from (by have q1 := @id (∀ (w:NSA.Obj.El E.Ω),(Ray.cut X (hintCast i)).val w=Cut.val ⊥ w) q0;exact Cut.pilot_eq _ _ q1));exact λw=>(x w).steps.empty i ‹_›]
   exact g.cable.bot
 · rfl
end Glass
end OAI.NumberTheory.RankCircuits.XTR.Lab
end
section
open OAI.NumberTheory.RankCircuits.NSA.Tiny OAI.NumberTheory.RankCircuits.NSA.ShelfModel OAI.NumberTheory.RankCircuits.NSA.Transfer OAI.NumberTheory.RankCircuits.NSA.Transfer.Prog
namespace OAI.NumberTheory.RankCircuits.NSA
open HMeasure Growth
variable {G H:Scale} {I:Obj} (μ:HMeasure I)
variable [SlimSupport μ] [G.ModMass μ] [H.ModMass μ]
variable {f:I->G.R} {g:I->H.R} {s:(fixed ℝ)}
lemma reval_cross {L:(fixed ℝ)} (hf:Legal f) (hg:Legal g)
  (hm:(Grow s (mass μ) 1)) (m:G.Mod s) (n:H.Mod s) (k:(Grow s L 1))
  (h:∀ i,(AlmostLE s ((g i).val) (L*(f i).val))) :
  (AlmostLE s ((reval μ g).val) (L*(reval μ f).val)):=by
 obtain ⟨a,u⟩:=hf.approxRes_on μ
 obtain ⟨b,v⟩:=hg.approxRes_on μ
 have lb:=legal_ieval_const b
 have la:=legal_ieval_const a
 have lk:Legal (λi=>L*a i) :=
  legal_fun λQ _ hi=>Lift.plot_map₂ (λx y:ℝ=>x*y) (legal_auto L Q) (la.map hi)
 have r:=heval_ale μ (f:=b) (g:=λi=>L*a i) hm lb lk
  (λi hi=>(((v i hi).shrink n).le.trans (h i)).trans
   ((((u i hi).shrink m).symm.mul_left k).le))
 rw [heval_mul μ L (by exact (λw0=>(legal_ieval_const a w0)))] at r
 have e:=(reval_approx_on μ (by exact λw=>legal_ieval_const a w) u).shrink m
 have d:=(reval_approx_on μ (by exact λw=>legal_ieval_const b w) v).shrink n
 exact (d.symm.le.trans r).trans (e.mul_left k).le
lemma reval_imp (hf:Legal f) (hg:Legal g)
  (hm:(Grow s (mass μ) 1)) (m:G.Mod s) (n:H.Mod s)
  (p:∀ i,0<=f i) (q:∀ i,0<=g i) (b:∀ i,(Grow s ((g i).val) 1))
  (h:∀ i,(Much s ((f i).val) 1)->(Much s ((g i).val) 1))
  (tiny:(Much s ((reval μ f).val) 1)) :
  (Much s ((reval μ g).val) 1):=by
 obtain ⟨x,u⟩:=hf.approxRes_on μ
 obtain ⟨y,v⟩:=hg.approxRes_on μ
 let a i:=max (x i) 0
 have la:Legal a:=legal_fun λQ _ hi =>
  Lift.plot_map₂ (λx y:ℝ=>max x y) ((legal_ieval_const x).map hi) (legal_auto 0 Q)
 have pos i:0<=a i:=le_max_right ..
 have near i (hi:i∈supp μ):(AlmostEq G.v (a i) ((f i).val)):=by
  have r:=(u i hi).max (.refl 0)
  rw [max_eq_left (show 0<=(f i).val from p i)] at r
  exact r
 have t:(Much s (heval μ a) 1):=by
  have e:=((reval_approx_on μ la near).shrink m).trans (.ofTiny tiny)
  rw [AlmostEq,sub_zero] at e
  exact e
 obtain ⟨ε,ep,et⟩:=G.exists_tiny
 let c:=(hsqrt (ε + |heval μ a|))⁻¹
 have cp:0<=c/\(Much s 1 c)/\(Much s (c*heval μ a) 1):=by
  let z:=hsqrt (ε + |heval μ a|)
  have l:0<ε + |heval μ a| := add_pos_of_pos_of_nonneg ep (abs_nonneg _)
  have u:z^2=ε + |heval μ a| := (trop_hsqrt _).2.trans (max_eq_left l.le)
  have zpos:0<z:=lt_of_le_of_ne (trop_hsqrt _).1
   (λe=>by rw [← e,zero_pow (by decide)] at u;exact l.ne u)
  have k:Much s (z^2) 1:=by rw [u];exact (Much.shrink et m).add t.absLeft
  have d:Much s z 1:=by
   intro v
   apply k
   simpa only [one_mul,←sq,one_pow] using v.mul v
  refine ⟨(inv_pos.mpr zpos).le,d.invLarge zpos.ne',d.of_abs_bound ?_⟩
  change |z⁻¹*heval μ a| <= z
  rw [abs_mul,abs_of_pos (inv_pos.mpr zpos),inv_mul_le_iff₀ zpos,← sq,u]
  exact le_add_of_nonneg_left ep.le
 have lc:Legal (λi=>c*a i) :=
  legal_fun λQ _ hi=>Lift.plot_map₂ (λx y:ℝ=>x*y) (legal_auto c Q) (la.map hi)
 have r:=heval_ale μ (f:=y) (g:=λi=>c*a i) hm (legal_ieval_const y) lc
  (λi hi=>by
   by_cases e:(Much s ((f i).val) 1)
   · exact ((((v i hi).shrink n).trans (.ofTiny (h i e))).le.trans
      (.of_le (mul_nonneg cp.1 (pos i))))
   · have d:Grow s 1 (a i):=by
      by_contra z
      have w:=((near i hi).shrink m).symm.trans (.ofTiny z)
      rw [AlmostEq,sub_zero] at w
      exact e w
     have d':=lt_of_le_of_ne (pos i) (Ne.symm (d.nonzero one_ne_zero))
     have l:=cp.2.1.lt_of_mod ((b i).divBound d) cp.1
     exact ((v i hi).shrink n).le.trans (.of_le ((div_lt_iff₀ d').mp l).le))
 rw [heval_mul μ c la] at r
 have k:=(reval_approx_on μ (by exact λw=>legal_ieval_const y w) v).shrink n
 have u:=(k.symm.le.trans r).trans (AlmostEq.ofTiny cp.2.2).le
 rw [AlmostLE,sub_zero,max_eq_left (show 0<=(reval μ g).val from reval_nonneg μ hg q)] at u
 exact u
end OAI.NumberTheory.RankCircuits.NSA
end
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA
open Pin21
open OAI.NumberTheory.RankCircuits.Growth
namespace OAI.NumberTheory.RankCircuits.XTR.Lab
open NSA Growth Tally HX HX.Obj
variable {G:Scale} {κ:HX.Sig G} {C:HX G κ} {E:Lab C}
variable {H:Scale} {κ':HX.Sig H} {C':HX H κ'} {D:Lab C'}
variable {p:G.R} {q:H.R}
structure Ladder (V:C.Obj) (p:G.R) (W:C'.Obj) (q:H.R) (L:(fixed ℝ)) where
 aligned:(Grow q.val p.val 1)/\(Grow p.val q.val 1)
 budget:0<=L/\(Grow p.val L 1)
 step:V.Sub->W.Sub->Prop
 top:step ⊤ ⊤
 bot:step ⊥ ⊥
 len {a u}:step a u →
  (AlmostLE p.val ((u.dim/W.dim).val) (L*(a.dim/V.dim).val))
 imp:∀ {a a' b b' c u u' v v' w},step a u->step a' u'→step b v->step b' v' →
  step c w->(Much p.val ((bad a a' b b' c/V.dim).val) 1) →
   (Much p.val ((bad u u' v v' w/W.dim).val) 1)
namespace Ladder
variable {Ω:NSA.Obj.{0}} [HFinite Ω] [Testable Ω] [Nonempty Ω]
variable {V:C.Obj} {W:C'.Obj} {L:(fixed ℝ)} (m:Ladder V p W q L)
lemma legDim (a:E.Cut):Legal (λw=>(a w).dim) :=
 legal_fun λ _ _ hw=>(Sub.legal_dim.map (E.legal_V.map hw)).app (a.legal.map hw)
lemma legDiv {f:Ω->G.R} (l:Legal f) (z:G.R):Legal (λi=>f i/z):=by
 simp only [div_eq_mul_inv]
 exact legal_fun λQ _ hi=>(Scale.legal_mul.map (l.map hi)).app (legal_auto z⁻¹ Q)
def cable (Ω:NSA.Obj.{0}) [HFinite Ω] [Testable Ω] [Nonempty Ω]
  (s:0<V.dim) (t:0<W.dim) :
  Cable (room Ω s) p (room Ω t) q L where
 aligned:=m.aligned
 budget:=m.budget
 link a u:=∀ i,m.step (a i) (u i)
 top:=λ _=>m.top
 bot:=λ _=>m.bot
 len:=by
  intro a u x
  unfold Cut.dim
  rw [room_mean _ (legDim u),room_mean _ (legDim a)]
  exact reval_cross _ (legDiv (legDim a) V.dim) (legDiv (legDim u) W.dim)
   (by rw [HDist.mass_eq];(exact Grow.rfl)) (by (exact Scale.R.mod p)) (by (exact Grow.expand m.aligned.1 (Scale.R.mod q))) m.budget.2
   (λi=>m.len (x i))
 go:=by
  intro a a' b b' c u u' v v' w x x' y y' z
  rw [go_iff,go_iff]
  unfold stain stat
  have l:=legBad a a' b b' c
  have k:=legBad u u' v v' w
  rw [room_mean _ l,room_mean _ k]
  intro low
  have k:=reval_imp (HDist.measure (HDist.unif Ω))
   (g:=λi=>bad (u i) (u' i) (v i) (v' i) (w i)/W.dim)
   (legDiv l V.dim) (legDiv k W.dim)
   (by rw [HDist.mass_eq];(exact Grow.rfl))
   (by (exact Scale.R.mod p)) (by (exact Grow.expand m.aligned.1 (Scale.R.mod q)))
   (λ _=>div_nonneg (bad_bounds ..).1 s.le) (λ _=>div_nonneg (bad_bounds ..).1 t.le)
   (λi=>by
    obtain ⟨a,b⟩:=bad_bounds (u i) (u' i) (v i) (v' i) (w i)
    have y:Grow p.val (5:fixed ℝ) 1:=by
     have z:=Grow.twoBound p.val
     exact ((z.add z).add (.refl 1)).boundedBy (by norm_num) (by norm_num)
    apply y.boundedBy (show 0<=(_/W.dim).val from div_nonneg a t.le)
    have e:=(div_le_iff₀ t).mpr b
    exact (show (_/W.dim).val<=(5:H.R).val from e))
   (λi=>m.imp (x i) (x' i) (y i) (y' i) (z i))
   (by (assumption))
  exact k.shrink m.aligned.2
lemma pull {s:0<V.dim} {t:0<W.dim} {X:(room Ω s).Ray} {U:(room Ω t).Ray}
  (x:(m.cable Ω s t).Wire X U) (g:HPerm Ω) :
  (m.cable Ω s t).Wire (X.pull g) (U.pull g) :=
 ⟨x.src.pull g,x.dst.pull g,λi w=>x.cut i (g w)⟩
variable {I:Type} {X:I->V.Flag} {Y:I->W.Flag}
lemma of_transfer {T:Scale}
   (a:(Grow T.v p.val 1)/\(Grow p.val T.v 1))
   (b:(Grow T.v q.val 1)/\(Grow q.val T.v 1))
   (m:0<=L/\T.Mod L) (h:FlagTransfer T L X Y)
   [Nonempty I] :
   ∃ m:Ladder V p W q L, ∀ i t,m.step ((X i).cut t) ((Y i).cut t):=by
 obtain ⟨i⟩ := ‹Nonempty I›
 obtain ⟨j,x⟩:=(X i).grain
 obtain ⟨k,y⟩:=(Y i).grain
 refine ⟨⟨⟨a.1.expand b.2,b.1.expand a.2⟩,⟨m.1,Grow.expand m.2 a.2⟩,
   λx y=>∃ j,lit X j=x/\lit Y j=y,?_,?_,?_,?_⟩,
   λj t=>⟨(j,t),rfl,rfl⟩⟩
 · exact ⟨(i,min j.lo k.lo),x.low (min_le_left ..),y.low (min_le_right ..)⟩
 · let t:=max j.hi k.hi+1
   exact ⟨(i,t),x.high (show j.hi<t by unfold t;(grind)),y.high (show k.hi<t by unfold t;(grind))⟩
 · rintro _ _ ⟨z,rfl,rfl⟩
   have h:=h.len z;unfold litLen at h;(exact AlmostLE.shrink h a.1)
 · rintro _ _ _ _ _ _ _ _ _ _ ⟨d,rfl,rfl⟩ ⟨e,rfl,rfl⟩ ⟨f,rfl,rfl⟩ ⟨g,rfl,rfl⟩ ⟨r,rfl,rfl⟩ s
   have h:=h.good d e f g r (by unfold litBad;(exact Much.shrink s a.2))
   unfold litBad at h;(exact Much.shrink h a.1)
end Ladder
namespace Curve
def sun (f:Curve G):Curve G where
 run x:=max (f x) 0^2
 mono:=λ _ _ h=>pow_le_pow_left₀ (le_max_right ..) (max_le_max (f.mono h) le_rfl) _
 mod:=λ _ m=>((f.mod m).max G.mod_zero).pow 2
 legal:=legal_fun λQ _ hx=>Lift.plot_map (λx:ℝ=>x^2)
  (Lift.plot_map₂ (λx y:ℝ=>max x y) (f.legal.map hx) (legal_auto 0 Q))
lemma Tame.sun {f:Curve G} (t:f.Tame p):f.sun.Tame p:=by
 intro x m
 dsimp [Curve.sun]
 exact ((t m).maxLeft (.zero _)).powOne 2
end Curve
namespace Reel
variable (R:Reel p) (f:Curve G) {X:E.Ray} (x:X.ZBox R.r)
def rise (i:R.Edge):(fixed ℝ) :=
 f (R.mark i) - f (R.mark i - 1)
lemma rise_nn (i):0<=R.rise f i :=
 sub_nonneg.mpr (f.mono (by (simp)))
lemma rise_tame (t:f.Tame p) (i):(Grow p.val (R.rise f i) 1):=by
 have m:Grow p.val (R.mark i:fixed ℝ) 1:=by
  obtain ⟨l,u⟩:=R.bounds i
  apply R.tame.boundedAbs
  exact abs_le.mpr ⟨by simpa only [hintCast_neg] using (hintCast_le (α:=ℝ)).mpr l.le,
    hintCast_le.mpr u⟩
 exact (t m).subOne (t (m.subOne (.refl _)))
variable (t:f.Tame p)
lemma legal_rise:Legal (R.rise f) :=
 legal_fun λQ _ hi =>
  have u:=Lift.plot_map (λi:ℤ=>(i:ℝ)) (R.legal_mark.map hi)
  Lift.plot_map₂ (λx y:ℝ=>x - y) (f.legal.map u)
   (f.legal.map (Lift.plot_map₂ (λx y:ℝ=>x-y) u (legal_auto 1 Q)))
include t
lemma rise_mod (i):G.Mod (R.rise f i):=by (exact Grow.expand (rise_tame R f t i) (Scale.R.mod p))
def start:(fixed ℝ):=f (-R.r)
lemma start_tame:(Grow p.val (R.start f) 1):=t (by (exact Grow.negLeft R.tame))
lemma start_mod:G.Mod (R.start f):=by (exact Grow.expand (start_tame R f t) (Scale.R.mod p))
lemma legRise (X:E.Ray):Legal (λi =>
  G.res' (R.rise f i) (R.rise_mod f t i)*(X.cut (R.mark i)).dim) :=
 legal_fun λQ _ hi=>(Scale.legal_mul.map
  ((Scale.legal_res'.map ((R.legal_rise f).map hi)).app (plot_proof _))).app
  (Cut.legal_dim.map ((Ray.legal_cut.map (legal_auto X Q)).app
   (Lift.plot_map (λz:ℤ=>(z:ℝ)) (R.legal_mark.map hi))))
include x in
lemma trace :
   (X.bend f).tr - G.res' (R.start f) (R.start_mod f t) =
     Scale.sum (λi =>
      G.res' (R.rise f i) (R.rise_mod f t i)*(X.cut (R.mark i)).dim):=by
 refine Eq.trans ?_ ((R.telescope (λj=>((X.bend (R.head j)).bend f).tr) (legal_fun λQ _ hj =>
   Ray.legal_tr.map ((Ray.legal_bend.map ((Ray.legal_bend.map (legal_auto X Q)).app
     (R.legal_head.map hj))).app (legal_auto f Q)))).trans ?_)
 · (suffices q0:∀ (w:NSA.Obj.El E.Ω),Flag.tr (Flag.rescore (X.val w) f.run f.mono f.mod f.legal) - Scale.res' G (start R f) (start_mod R f t)*dim (E.V w)=Flag.tr (Flag.rescore (Flag.rescore (X.val w) (head R R.r).run (head R R.r).mono (head R R.r).mod (head R R.r).legal) f.run f.mono f.mod f.legal) - Flag.tr (Flag.rescore (Flag.rescore (X.val w) (head R (-R.r)).run (head R (-R.r)).mono (head R (-R.r)).mod (head R (-R.r)).legal) f.run f.mono f.mod f.legal) from (by have q1:=start_mod R _ t;have q2 := @id (∀ (w:NSA.Obj.El E.Ω),Flag.tr ((Ray.bend X f).val w) - Scale.res' G (start R f) q1*dim (E.V w)=Flag.tr ((Ray.bend (Ray.bend X (head R R.r)) f).val w) - Flag.tr ((Ray.bend (Ray.bend X (head R (-R.r))) f).val w)) q0;exact Stat.same (@Stat.sub G κ C E _ _ _ _ (@Ray.stat_tr G κ C E _) (@stat_const G κ C E _)) (@Stat.sub G κ C E _ _ _ _ (@Ray.stat_tr G κ C E _) (@Ray.stat_tr G κ C E _)) q2));intro w;(suffices q0:∀ (x12:NSA.Obj.El (fixed ℝ)), ∀ (y:NSA.Obj.El (fixed ℝ)),(Scale.Mod G x12)->(Scale.Mod G y)->(@And (@Eq (NSA.Obj.El (fixed ℝ)) (hintCast (hfloor x12)) x12) (@And (@LE.le (NSA.Obj.El (fixed ℝ)) _ (hintCast (-R.r)) x12) (x12<=hintCast R.r)))->f.run x12 - start R f*1=f.run ((head R R.r).run x12) - f.run ((head R (-R.r)).run x12) from (by have q1 := @Stage.dim G κ C (E.V w) (X.val w) (X.val w) (stageOf (X.val w) (X.val w));have q2:=Stage.Val.mul_l q1 (Stage.scalar_rep _ (start_mod R _ t));have q3:=Stage.Val.sub (@Stage.Eval.tr G κ C _ _ _ _ _ _ (@Stage.Eval.rescore G κ C _ _ _ _ _ _ (@Stage.Eval.x G κ C _ _ _ _) _ (@Curve.mono G f) (@Curve.mod G f) (@Curve.legal G f))) q2;have q4 := @Stage.Eval.x G κ C (E.V w) (X.val w) (X.val w) (stageOf (X.val w) (X.val w));have q5:=Stage.Eval.rescore q4 _ (@Curve.mono G (head R R.r)) (@Curve.mod G (head R R.r)) (@Curve.legal G (head R R.r));have q6:=Stage.Eval.rescore q5 _ (@Curve.mono G f) (@Curve.mod G f) (@Curve.legal G f);have q7:=Stage.Eval.rescore q4 _ (@Curve.mono G (head R (-R.r))) (@Curve.mod G (head R (-R.r))) (@Curve.legal G (head R (-R.r)));have q8:=Stage.Eval.rescore q7 _ (@Curve.mono G f) (@Curve.mod G f) (@Curve.legal G f);have q9:=Stage.Val.sub (Stage.Eval.tr q6) (Stage.Eval.tr q8);have q10:=Stage.usingHyp _ (Stage.eq q3 q9) (@Stage.Two.hyp G κ C _ _ _ _ _ _ (@stage_ZOn G κ C _ _ _ _ _ _ q4 _ _)) (x w);exact Stage.finish _ q10 q0))
   rintro z _ _ _ ⟨_,a,b⟩
   dsimp [head,clip,start];simp only [hintCast_neg] at *
   rw [max_eq_right (a.trans b),min_self,min_eq_left b,max_self,
     min_eq_right (a.trans b),min_eq_right a,mul_one]
 · apply congrArg Scale.sum
   funext i
   (suffices q0:∀ (w:NSA.Obj.El E.Ω),Flag.tr (Flag.rescore (Flag.rescore (X.val w) (head R (mark R i)).run (head R (mark R i)).mono (head R (mark R i)).mod (head R (mark R i)).legal) f.run f.mono f.mod f.legal) - Flag.tr (Flag.rescore (Flag.rescore (X.val w) (head R (mark R i - 1)).run (head R (mark R i - 1)).mono (head R (mark R i - 1)).mod (head R (mark R i - 1)).legal) f.run f.mono f.mod f.legal)=Scale.res' G (rise R f i) (rise_mod R f t i)*Sub.dim ((X.val w).cut (hintCast (mark R i))) from (by have q1:=rise_mod R _ t i;have q2 := @id (∀ (w:NSA.Obj.El E.Ω),Flag.tr ((Ray.bend (Ray.bend X (head R (mark R i))) f).val w) - Flag.tr ((Ray.bend (Ray.bend X (head R (mark R i - 1))) f).val w)=Scale.res' G (rise R f i) q1*Sub.dim ((Ray.cut X (hintCast (mark R i))).val w)) q0;exact Stat.same (@Stat.sub G κ C E _ _ _ _ (@Ray.stat_tr G κ C E _) (@Ray.stat_tr G κ C E _)) (@Stat.mul G κ C E _ _ (@Cut.stat_dim G κ C E _) _) q2));intro w;(suffices q0:∀ (x13:NSA.Obj.El (fixed ℝ)), ∀ (y:NSA.Obj.El (fixed ℝ)),(Scale.Mod G x13)->(Scale.Mod G y)->(@And (@Eq (NSA.Obj.El (fixed ℝ)) (hintCast (hfloor x13)) x13) (@And (@LE.le (NSA.Obj.El (fixed ℝ)) _ (hintCast (-R.r)) x13) (x13<=hintCast R.r))) -> @Eq (NSA.Obj.El (fixed ℝ)) (f.run ((head R (mark R i)).run x13) - f.run ((head R (mark R i - 1)).run x13)) (@HMul.hMul (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (rise R f i) (@ite (NSA.Obj.El (fixed ℝ)) (@LE.le (NSA.Obj.El (fixed ℝ)) _ (hintCast (mark R i)) x13) (@Classical.propDecidable (@LE.le (NSA.Obj.El (fixed ℝ)) _ (hintCast (mark R i)) x13)) 1 0)) from (by have q1 := @Stage.Eval.x G κ C (E.V w) (X.val w) (X.val w) (stageOf (X.val w) (X.val w));have q2:=Stage.Eval.rescore q1 _ (@Curve.mono G (head R (mark R i))) (@Curve.mod G (head R (mark R i))) (@Curve.legal G (head R (mark R i)));have q3:=Stage.Eval.rescore q2 _ (@Curve.mono G f) (@Curve.mod G f) (@Curve.legal G f);have q4:=Stage.Eval.rescore q1 _ (@Curve.mono G (head R (mark R i - 1))) (@Curve.mod G (head R (mark R i - 1))) (@Curve.legal G (head R (mark R i - 1)));have q5:=Stage.Eval.rescore q4 _ (@Curve.mono G f) (@Curve.mod G f) (@Curve.legal G f);have q6:=Stage.Val.sub (Stage.Eval.tr q3) (Stage.Eval.tr q5);have q7:=Stage.Mark.dim (Stage.Eval.cut q1 (hintCast (mark R i)));have q8:=Stage.Val.mul_l q7 (Stage.scalar_rep _ (rise_mod R _ t i));have q9:=Stage.usingHyp _ (Stage.eq q6 q8) (@Stage.Two.hyp G κ C _ _ _ _ _ _ (@stage_ZOn G κ C _ _ _ _ _ _ q1 _ _)) (x w);exact Stage.finish _ q9 q0))
   rintro z _ _ _ ⟨h,_,_⟩
   dsimp [head,rise]
   obtain ⟨a,b⟩:=R.clip_step i
   rw [a,b,← h]
   split
   · rw [min_eq_right (by (assumption)),min_eq_right (by (linarith)),mul_one]
   · have d:=(zcut (R.mark i) (hfloor z)).resolve_left (by assumption)
     rw [min_eq_left (d.trans (sub_le_self _ zero_le_one)),min_eq_left d,sub_self,mul_zero]
end Reel
lemma Bay.Wave.energy {X X':E.Ray} {F:Bay E p} (x:F.Wave X X')
  (f:Curve G) (t:f.Tame p) :
  (AlmostEq p ((X.bend f).energy) ((X.bend f.sun).tr+(X'.bend f.flip.sun).tr)):=by
 have e:=(x.beam.symm.bendZ t.flip.sun x.snd x.fst).opp.cancel.tr
 rw [Ray.tr_add,Ray.tr_zero] at e
 have k:(X.bend f).energy=(X.bend f.sun).tr - (X.bend f.flip.sun.flip).tr:=by
  (suffices q0:∀ (w:NSA.Obj.El E.Ω),Flag.pair (Flag.rescore (X.val w) f.run f.mono f.mod f.legal) (Flag.rescore (X.val w) f.run f.mono f.mod f.legal)=Flag.tr (Flag.rescore (X.val w) (Curve.sun f).run (Curve.sun f).mono (Curve.sun f).mod (Curve.sun f).legal) - Flag.tr (Flag.rescore (X.val w) (Curve.flip (Curve.sun (Curve.flip f))).run (Curve.flip (Curve.sun (Curve.flip f))).mono (Curve.flip (Curve.sun (Curve.flip f))).mod (Curve.flip (Curve.sun (Curve.flip f))).legal) from (by have q1 := @id (∀ (w:NSA.Obj.El E.Ω),Flag.pair ((Ray.bend X f).val w) ((Ray.bend X f).val w)=Flag.tr ((Ray.bend X (Curve.sun f)).val w) - Flag.tr ((Ray.bend X (Curve.flip (Curve.sun (Curve.flip f)))).val w)) q0;exact Stat.same (@Ray.stat_energy G κ C E (Ray.bend X f)) (@Stat.sub G κ C E _ _ _ _ (@Ray.stat_tr G κ C E _) (@Ray.stat_tr G κ C E _)) q1));intro w;(suffices q0:∀ (x y:NSA.Obj.El (fixed ℝ)),Scale.Mod G x->Scale.Mod G y->f.run x*f.run x=(Curve.sun f).run x - (Curve.flip (Curve.sun (Curve.flip f))).run x from (by have q1 := @Stage.Eval.x G κ C (E.V w) (X.val w) (X.val w) (stageOf (X.val w) (X.val w));have q2:=Stage.Eval.rescore q1 _ (@Curve.mono G (Curve.sun f)) (@Curve.mod G (Curve.sun f)) (@Curve.legal G (Curve.sun f));have q3 := @Curve.mono G (Curve.flip (Curve.sun (Curve.flip f)));have q4 := @Curve.mod G (Curve.flip (Curve.sun (Curve.flip f)));have q5 := @Curve.legal G (Curve.flip (Curve.sun (Curve.flip f)));have q6:=Stage.Val.sub (Stage.Eval.tr q2) (Stage.Eval.tr (Stage.Eval.rescore q1 _ q3 q4 q5));have q7:=Stage.eq (@Stage.Eval.pair G κ C _ _ _ _ _ _ _ _ (@Stage.Eval.rescore G κ C _ _ _ _ _ _ (@Stage.Eval.x G κ C _ _ _ _) _ (@Curve.mono G f) (@Curve.mod G f) (@Curve.legal G f)) (@Stage.Eval.rescore G κ C _ _ _ _ _ _ (@Stage.Eval.x G κ C _ _ _ _) _ (@Curve.mono G f) (@Curve.mod G f) (@Curve.legal G f))) q6;exact Stage.finish _ q7 q0))
  intros;dsimp [Curve.sun,Curve.flip];rw [neg_neg];(grind)
 (apply AlmostEq.balance (AlmostEq.symm e);linarith only [k])
namespace Cable
variable {L:(fixed ℝ)} {F:Bay E p} {P:Cable E p D q L}
variable {X X' Y Y' Z Z':E.Ray} {U U' V V' W W':D.Ray}
lemma one (P:Cable E p D q L):(AlmostLE p.val 1 L):=by
 have e:=P.len P.top
 rw [Cut.dim_top,Cut.dim_top,Scale.R.val_one,Scale.R.val_one,mul_one] at e
 exact e
variable {f:Curve G} {g:Curve H}
lemma Wire.cost (x:P.Wire X U) (eq:f.run=g.run) (t:f.Tame p) (pos:∀ a,0<=f a) :
   (AlmostLE p.val ((U.bend g).tr.val) (L*(X.bend f).tr.val)):=by
 obtain ⟨r,n,m,a,b⟩:=x.box
 have align:=P.aligned
 have bud:=P.budget
 have u:=P.match_tame eq t
 let R:Reel p:=⟨r,n,m⟩
 let S:Reel q:=⟨r,n,by (exact Grow.expand m align.1)⟩
 have e:R.start f=S.start g:=by unfold Reel.start;rw [eq]
 have ep:0<=R.start f:=pos _
 suffices (AlmostLE p.val (((U.bend g).tr - H.res' (S.start g) (S.start_mod g u)).val) (L*((X.bend f).tr - G.res' (R.start f) (R.start_mod f t)).val)) by
   have u':=(Scale.res_approx (S.start_mod g u)).symm.shrink (Grow.expand align.1 q.mod)
   have v':=(Scale.res_approx (R.start_mod f t)).shrink p.mod
   rw [← e] at u'
   have b':=(P.one.mul_right_nonneg ep (R.start_tame f t)).trans
    (v'.le.mul_left_nonneg bud.1 bud.2)
   rw [one_mul] at b'
   apply this.absorb (u'.le.trans b')
   simp only [Scale.R.val_sub,Scale.res',← e]
   linarith only
 rw [R.trace f a t,S.trace g b u]
 have:G.Small S.Edge:=inferInstanceAs (G.Small R.Edge)
 have:=G.small_hFinite S.Edge
 have:=Scale.count_slim G (HFinset.univ S.Edge)
 refine reval_cross _ (R.legRise f t X) (S.legRise g u U) ?_ (by (exact Scale.R.mod p)) (by (exact Grow.expand align.1 (Scale.R.mod q))) bud.2 ?_
 · rw [HMeasure.mass_count,HFinset.card_univ]
   change (Grow p.val ((hcard R.Edge:(fixed ℝ))) 1)
   rw [hcard_hFin]
   exact R.boundCount
 intro i
 have e:R.rise f i=S.rise g i:=by unfold Reel.rise;rw [eq];rfl
 rw [show S.mark i=R.mark i by rfl]
 have a:=(Scale.res_approx (S.rise_mod g u i)).symm.shrink (Grow.expand align.1 q.mod)
 have b:=(Scale.res_approx (R.rise_mod f t i)).shrink p.mod
 rw [← e] at a
 have z (E':Lab C) (v:E'.Cut):Grow p.val v.dim.val 1 :=
   Grow.of_nonneg_le v.dim_nonneg v.unit
 have k:Grow p.val (U.cut (R.mark i)).dim.val 1 :=
   Grow.of_nonneg_le (U.cut _).dim_nonneg (U.cut _).unit
 have l:=(P.len (x.cut (R.mark i))).mul_left_nonneg (R.rise_nn f i) (R.rise_tame f t i)
 have r':=(b.mul_right (z E (X.cut (R.mark i)))).le.mul_left_nonneg bud.1 bud.2
 apply ((a.mul_right k).le.trans l).absorb r'
 simp only [Scale.R.val_mul,Scale.res',← e]
 linarith only
lemma Twin.energy (x:P.Twin F X X' U U') (eq:f.run=g.run) (t:f.Tame p) :
  (AlmostLE p.val ((U.bend g).energy.val) (L*(X.bend f).energy.val)):=by
 have u:=P.match_tame eq t
 have e:f.sun.run=g.sun.run:=by dsimp [Curve.sun];rw [eq]
 have e':f.flip.sun.run=g.flip.sun.run:=by dsimp [Curve.sun,Curve.flip];rw [eq]
 have h:=(AlmostEq.shrink
  (show AlmostEq q.val (U.bend g).energy.val
   (((U.bend g.sun).tr+(U'.bend g.flip.sun).tr).val) from x.out.energy g u) P.aligned.1).le
 have b:=(show AlmostEq p.val (X.bend f).energy.val (((X.bend f.sun).tr+(X'.bend f.flip.sun).tr).val) from x.wave.energy f t).symm.le.mul_left_nonneg P.budget.1 P.budget.2
 have d:=(x.fst.cost e t.sun (λ _=>sq_nonneg _)).add
  (x.snd.cost e' t.flip.sun (λ _=>sq_nonneg _))
 exact h.absorb (d.add b) (by simp only [Scale.R.val_add];linarith only)
end Cable
end OAI.NumberTheory.RankCircuits.XTR.Lab
open OAI.NumberTheory.RankCircuits.Tropic
open OAI.NumberTheory.RankCircuits.Tropic.Steps
namespace OAI.NumberTheory.RankCircuits.XTR.Lab
open NSA Growth Tally HX HX.Obj
variable {G:Scale} {κ:HX.Sig G} {C:HX G κ} {E:Lab C}
variable {p:G.R} {F:Bay E p} {R R' X X' Y Y':E.Ray} {i j:(fixed ℤ)}
def width (R:E.Ray) (i j:(fixed ℤ)):=(R.cut i).dim - (R.cut j).dim
structure Slice (F:Bay E p) (R R':E.Ray) (i j:(fixed ℤ)):Prop where
 wave:F.Wave R R'
 le:i<=j
 positive:0<width R i j
 wide:(Grow p ((width R i j)⁻¹) 1)
namespace Slice
variable (s:Slice F R R' i j)
def sector (w):(E.V w).Sector :=
 ⟨R.cut j w,R.cut i w,(R w).antitone (hintCast_le.mpr s.le)⟩
lemma legal_sector:Legal s.sector :=
 legal_fun λ _ _ hw=>⟨(R.cut j).legal.map hw,(R.cut i).legal.map hw⟩
def tray:Tray E where
 box:=s.sector
 legal:=s.legal_sector
 pos:=by
  have l:Legal (λw=>(s.sector w).obj.dim) :=
   legal_fun λ _ _ hw=>HX.Obj.legal_dim.map ((Sector.legal_obj.map (E.legal_V.map hw)).app (s.legal_sector.map hw))
  have e:width R i j=E.stat (λw=>(s.sector w).obj.dim) l:=by
   exact ((Cut.stat_dim (R.cut i)).sub (Cut.stat_dim (R.cut j))).same (eval_stat l)
    (λw=>(s.sector w).dim_obj.symm)
  unfold stat mean at e
  have h:0<width R i j:=s.positive
  rw [e,lt_div_iff₀ E.mass_pos,zero_mul] at h
  exact h
lemma share:s.tray.share=width R i j:=s.tray.share_eq
lemma thick:s.tray.Wide p:=by unfold Tray.Wide;rw [share];exact s.wide
def Exposes (_:Slice F R R' i j) (a:E.Cut) :=
 ∀ k,Ports (wall p a) (R.high p k) (R'.high p (1-k))
def link (a:E.Cut) (u:s.tray.lab.Cut) :=
 s.Exposes a/\wall p (s.tray.down a)=wall p u
lemma inf {a b} (x:s.Exposes a) (y:s.Exposes b) :
  wall p (s.tray.down (a⊓b))=wall p (s.tray.down a⊓s.tray.down b):=by
 apply s.thick.up_eq.mp
 simp only [Tray.up_inf,Tray.up_down',wall_inf,wall_sup]
 rw [show wall p s.tray.lo=R.high p j by rfl]
 rw [Ports.inf_sup (s.wave.compl j) (x j) (y j)]
 rw [inf_inf_inf_comm _ (wall p s.tray.hi),inf_idem]
lemma sup {a b} (x:s.Exposes a) (y:s.Exposes b) :
  wall p (s.tray.down (a⊔b))=wall p (s.tray.down a⊔s.tray.down b):=by
 apply s.thick.up_eq.mp
 simp only [Tray.up_sup,Tray.up_down,wall_inf,wall_sup]
 rw [show wall p s.tray.hi=R.high p i by rfl]
 rw [Ports.sup_inf (s.wave.compl i) (x i) (y i)]
 rw [sup_sup_sup_comm _ (wall p s.tray.lo),sup_idem]
lemma parse:Parse p p s.link where
 top:=⟨λk=>by simp [Ports,(s.wave.compl k).sup_eq_top],by simp⟩
 bot:=⟨λ _=>by simp [Ports],by simp⟩
 inf x y:=⟨λk=>Ports.inf (s.wave.compl k) (x.1 k) (y.1 k),by
  rw [s.inf x.1 y.1,wall_inf,wall_inf,x.2,y.2]⟩
 sup x y:=⟨λk=>Ports.sup (x.1 k) (y.1 k),by
  rw [s.sup x.1 y.1,wall_sup,wall_sup,x.2,y.2]⟩
 mono x y e:=by
  rw [← x.2, <- y.2, <- s.thick.up_wall]
  simp only [Tray.up_down,wall_sup,wall_inf]
  exact sup_le_sup (inf_le_inf e le_rfl) le_rfl
def cable:Cable E p s.tray.lab p s.tray.share⁻¹.val where
 aligned:=⟨Grow.selfBound p.val,Grow.selfBound p.val⟩
 link:=s.link
 top:=s.parse.top
 bot:=s.parse.bot
 go:=s.parse.go
 budget:=⟨show (0:G.R) <= s.tray.share⁻¹ from (inv_pos.mpr s.tray.share_pos).le,
  by simpa only [Scale.R.val_one] using (RTrop.grow ..).mp s.thick⟩
 len:=by
  intro a _ x
  have z:=(wall_dim x.2).symm.le.trans (AlmostLE.of_le
   ((le_inv_mul_iff₀ s.tray.share_pos).mpr (s.tray.dim_down a)))
  simpa only [Scale.R.val_mul] using Glass.aleProject z
lemma linked (x:F.Wave X X'):s.cable.Wire X (s.tray.see X) :=
 ⟨x.fst,s.tray.whole x.fst,λt=>⟨λk=>x.split s.wave t k,rfl⟩⟩
lemma twin (x:F.Wave X X'):s.cable.Twin F X X' (s.tray.see X) (s.tray.see X') :=
 ⟨x,s.linked x,s.linked x.symm⟩
lemma energy (x:F.Wave X X') :
  (AlmostLE p ((s.tray.see X).energy) (s.tray.share⁻¹*X.energy)):=by
 let f:Curve G:=⟨λt=>t,λ _ _ e=>e,λ _ e=>e,legal_fun λ _ _ hx=>hx⟩
 have h:=(s.twin x).energy (f:=f) (g:=f) rfl (λ _ e=>e)
 have eq {D:Lab C} (Z:D.Ray):Z.bend f=Z:=by
  (suffices q0:∀ (w:NSA.Obj.El D.Ω),Flag.rescore (Z.val w) f.run f.mono f.mod f.legal=Z.val w from (by have q1 := @id (∀ (w:NSA.Obj.El D.Ω),(Ray.bend Z f).val w=Z.val w) q0;exact Ray.pilot_eq _ _ q1));intro w;(suffices q0:∀ (x y:NSA.Obj.El (fixed ℝ)),Scale.Mod G x->Scale.Mod G y->f.run x=x from (by have q1 := @Stage.Eval.x G κ C (D.V w) (Z.val w) (Z.val w) (stageOf (Z.val w) (Z.val w));have q2:=Stage.Eval.rescore q1 _ (@Curve.mono G f) (@Curve.mod G f) (@Curve.legal G f);exact Stage.finish _ (Stage.Two.goal (Stage.Eval.eq_iff q2 q1)) q0));intros;rfl
 rw [eq,eq] at h;(assumption)
end Slice
lemma Bay.Beam.d2 {Y Y':E.Ray} (x:F.Cal X) (y:F.Beam Y Y') :
  (AlmostEq p (X.d2 Y) ((X+Y').energy)):=by
 rw [Ray.d2_formula,Ray.energy_add]
 have b:AlmostEq p (X.pair Y+X.pair Y') 0:=y.splits x
 exact y.opp.energy.absorb (b.symm.mul_left (.twoBound _)) (by ring)
namespace Slice
variable (s:Slice F R R' i j)
lemma d2 (x:F.Wave X X') (y:F.Wave Y Y') :
  (AlmostLE p ((s.tray.see X).d2 (s.tray.see Y)) (s.tray.share⁻¹*X.d2 Y)):=by
 have z:=s.twin (x.add y.symm)
 have e:=((s.twin x).add (s.twin y).symm z (.refl _)).symm.energy z.fst.dst.mild
 have l:=((s.twin y).out.beam.d2 (s.twin x).out.beam.fst).le.trans e.symm.le
 exact (l.trans (s.energy (x.add y.symm))).trans
  ((y.beam.d2 x.beam.fst).symm.mul_left s.thick).le
lemma within (w:E.Ω):(s.tray.see R w).Within i j:=by
 rw [Tray.see_val]
 refine ⟨λl => ?_,λl => ?_⟩
 · rw [Sector.cut_see,← (s.tray.box w).up_inj,Sector.up_down,Sector.up_top,
    inf_eq_right.mpr,sup_eq_left.mpr (Sector.le _)]
   exact (R w).antitone l
 · rw [Sector.cut_see,← (s.tray.box w).up_inj,Sector.up_down',Sector.up_bot,
    sup_eq_right.mpr,inf_eq_left.mpr (Sector.le _)]
   exact (R w).antitone l.le
end Slice
end OAI.NumberTheory.RankCircuits.XTR.Lab
end
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA.Pin21
open OAI.NumberTheory.RankCircuits.NSA
open OAI.NumberTheory.RankCircuits.Growth
open OAI.NumberTheory.RankCircuits.Tropic
open OAI.NumberTheory.RankCircuits.Tropic.Steps
namespace OAI.NumberTheory.RankCircuits.XTR.Lab
open NSA Growth Tally HX HX.Obj
variable {G:Scale} {κ:HX.Sig G} {C:HX G κ} {E:Lab C}
open Dither
def every (J:NSA.Obj.{0}) {I:NSA.Obj.{0}} (g:HPerm I) :
  HPerm ((Arr J I)) :=
 (by refine (im (ad (ad (ad start J) I) g) _).pick ?_;exact (λρ=>Equiv.arrowCongr (Equiv.refl ρ.1.1.2) ρ.2))
@[simp] theorem every_apply {J I:NSA.Obj.{0}} (g:HPerm I) (x) (j) :
 every J g x j=g (x j):=by (refine (ask (ad (ad (ad (ad (ad start I) J) g) x) j) _).use ?_;rintro ⟨⟨⟨⟨⟨_,I⟩,J⟩,g⟩,x⟩,j⟩);rfl
variable {Ω:NSA.Obj.{0}} [HFinite Ω] [Testable Ω] [Nonempty Ω]
variable {V:C.Obj} {pos:0<V.dim}
variable {p:G.R} {t:Tilt G} {s:Tray (room Ω pos)}
structure Projector (p:G.R) (s:Tray (room Ω pos)) (t:Tilt G) where
 δ:G.R
 codec:Codec t s.box δ
 tiny:(Much p δ (t.M*s.lab.mass))
namespace Projector
variable (P:Projector p s t)
abbrev screen:=P.codec.out
lemma error :
  (Much p (|P.screen.obj.dim - P.codec.n*s.lab.mass|) (P.codec.n*s.lab.mass)):=by
 have e : |P.screen.obj.dim - P.codec.n*s.lab.mass| <= P.δ:=P.codec.size
 exact ((P.tiny.of_bound (abs_nonneg _) e).trans_grow
  (Grow.of_nonneg_le (mul_nonneg t.M_pos.le s.lab.mass_pos.le)
   (mul_le_mul_of_nonneg_right P.codec.many s.lab.mass_pos.le)))
lemma many_mass:0<P.codec.n*s.lab.mass :=
 mul_pos (t.M_pos.trans_le P.codec.many) s.lab.mass_pos
lemma sparse:Much p P.δ (P.codec.n*s.lab.mass) :=
 P.tiny.trans_grow (Grow.of_nonneg_le (mul_nonneg t.M_pos.le s.lab.mass_pos.le)
  (mul_le_mul_of_nonneg_right P.codec.many s.lab.mass_pos.le))
lemma few_mass:Grow p (P.codec.n*s.lab.mass) P.screen.obj.dim:=by
 have b:=P.error.mul_lt (Grow.twoBound _) P.many_mass
 refine (Grow.of_nonneg_le P.many_mass.le (show _<=2*P.screen.obj.dim from ?_)).trans ?_
 · linarith only [b,neg_le_abs (P.screen.obj.dim - P.codec.n*s.lab.mass)]
 · simpa only [one_mul] using (Grow.twoBound p).mul (Grow.refl P.screen.obj.dim)
lemma positive:0<P.screen.obj.dim:=by
 have h:=P.error.abs_lt
 rw [abs_abs,abs_of_pos P.many_mass] at h
 linarith only [h,neg_le_abs (P.screen.obj.dim - P.codec.n*s.lab.mass)]
private lemma dropScale {x d:G.R} (u:0<d) (h:Much p (d*x) d):Much p x 1:=by
 intro k
 apply h
 simpa only [mul_one] using (Grow.refl d).mul k
variable [Testable (t.Hand Ω)]
abbrev lab:=room (t.Hand Ω) P.positive
def throwCut (a:(room Ω pos).Cut):P.lab.Cut :=
 ⟨P.codec.push a,legal_fun λQ _ hi =>
  (P.codec.legal_push.map (a.legal Q)).app hi⟩
lemma legal_throw:Legal P.throwCut :=
 legal_fun λ _ _ ha=>P.codec.legal_push.map (Cut.legal_val.map ha)
lemma throw_pull (a) (g:HPerm Ω) :
  P.throwCut (a.pull g)=(P.throwCut a).pull (every _ g):=by
 apply Cut.injective
 exact funext λx=>P.codec.natural a g x _ (λi=>(every_apply ..).symm)
private lemma leak_mass (D:Lab C) (a b:D.Cut) :
  D.mass*a.leak b=ravg (λw=>(a w).leak (b w)):=by
 unfold Cut.leak mean;field_simp [D.mass_pos.ne']
lemma upper (a b) :
  P.lab.mass*(P.throwCut a).leak (P.throwCut b) ≤
   P.codec.n*((room Ω pos).mass*a.leak b):=by
 rw [leak_mass,leak_mass];exact P.codec.upper a.legal b.legal
lemma lower (a b:s.lab.Cut) :
  P.codec.n*((room Ω pos).mass*(s.up a).leak (s.up b)) ≤
   P.lab.mass*(P.throwCut (s.up a)).leak (P.throwCut (s.up b))+P.δ:=by
 rw [leak_mass,leak_mass]
 exact P.codec.lower (s.up a).legal (s.up b).legal
  (λw=>⟨(s.box w).lo_le _,(s.box w).le_hi _⟩)
  (λw=>⟨(s.box w).lo_le _,(s.box w).le_hi _⟩)
lemma leak (a b:s.lab.Cut) :
  (AlmostEq p ((P.throwCut (s.up a)).leak (P.throwCut (s.up b))) (a.leak b)):=by
 have k:a.leak b<=1:=by (linarith only [Cut.dim_nonneg (a⊓b),Cut.leak_def a b,Cut.unit a])
 have l:=P.lower a b;have u:=P.upper (s.up a) (s.up b)
 rw [room_mass (pos:=P.positive),s.leak_up] at l u
 unfold Tray.share at l u
 have t':=P.sparse.trans_grow P.few_mass
 have m:=(room Ω pos).mass_pos
 have eq:(room Ω pos).mass*(s.lab.mass/(room Ω pos).mass*a.leak b) =
   s.lab.mass*a.leak b:=by field_simp [m.ne']
 rw [eq,← mul_assoc] at l u
 apply dropScale P.positive
 apply (t'.add t').of_abs_bound
 have y:=a.nonneg b
 have w : |P.screen.obj.dim - P.codec.n*s.lab.mass| <= P.δ:=P.codec.size
 obtain ⟨w₁,w₂⟩:=abs_le.mp w
 have h₀:=(abs_nonneg _).trans w
 rw [abs_le]
 constructor
 · linarith only [l,mul_le_mul_of_nonneg_right w₂ y,mul_le_mul_of_nonneg_left k h₀]
 · linarith only [u,mul_le_mul_of_nonneg_right w₁ y,mul_le_mul_of_nonneg_left k h₀,h₀]
def glass:Glass s.lab P.lab p where
 showCut a:=P.throwCut (s.up a)
 legal:=legal_fun λ _ _ ha=>P.legal_throw.map (s.legal_up.map ha)
 mono:=by
  intro a b e
  exact P.codec.mono (s.up a).legal (s.up b).legal (λw=>(s.box w).up_le_up.mpr (e w))
 leak:=P.leak
lemma throw_mono {a b:(room Ω pos).Cut} (e:(Much p (a.leak b) s.share)) :
  wall p (P.throwCut a)<=wall p (P.throwCut b):=by
 rw [wall_le]
 have u:=P.upper a b;rw [room_mass (pos:=P.positive)] at u
 unfold Tray.share at e
 have m:=(room Ω pos).mass_pos
 have n:=t.M_pos.trans_le P.codec.many
 have l:=(e.mul_cancel_right m.ne').mul_cancel_right n.ne'
 rw [div_mul_cancel₀ _ m.ne',mul_comm s.lab.mass,mul_comm (a.leak b*_),
  mul_comm (a.leak b)] at l
 apply dropScale P.positive
 exact (l.trans_grow P.few_mass).of_bound (mul_nonneg P.positive.le (Cut.nonneg ..)) u
end Projector
namespace Cut
def gap (a b:E.Cut):=a.leak b+b.leak a
lemma gap_nonneg (a b:E.Cut):0<=a.gap b:=by unfold gap;(linarith only [nonneg a b,nonneg b a])
lemma gap_inf (a b c d:E.Cut) :
  (a⊓b).gap (c⊓d)<=a.gap c+b.gap d:=by
 unfold gap;(linarith only [leak_inf a b c d,leak_inf c d a b])
lemma gap_sup (a b c d:E.Cut) :
  (a⊔b).gap (c⊔d)<=a.gap c+b.gap d:=by
 unfold gap;(linarith only [leak_sup a b c d,leak_sup c d a b])
lemma gap_wall {a b:E.Cut}:(Much p (a.gap b) 1)↔wall p a=wall p b:=by
 rw [wall_eq]
 exact sumTiny (Cut.nonneg ..) (Cut.nonneg ..)
end Cut
lemma wall_pull {a b:(room Ω pos).Cut} (e:wall p a=wall p b) (g:HPerm Ω) :
  wall p (a.pull g)=wall p (b.pull g):=by
 rw [← Cut.gap_wall,Cut.gap,Cut.pull_leak,Cut.pull_leak];exact Cut.gap_wall.mpr e
def Tray.Follows (s:Tray (room Ω pos)) (p:G.R) (g:HPerm Ω) (X Y:s.lab.Ray) :=
 ∀ i:(fixed ℤ),(Much p (((s.up (X.cut i)).pull g).gap (s.up (Y.cut i))) s.share)
lemma Projector.follow [Testable (t.Hand Ω)] (P:Projector p s t)
  {X Y} {g} {U W:P.lab.Ray} (x:P.glass.cable.Wire X U) (y:P.glass.cable.Wire Y W)
  (h:s.Follows p g X Y) :
  (OAI.NumberTheory.RankCircuits.XTR.Lab.Ray.Near p (U.pull (every _ g)) W):=by
 apply Ray.near_of_high (x.dst.pull _) y.dst;intro i
 have a:wall p (P.throwCut (s.up (X.cut i)))=wall p (U.cut i):=x.cut _
 have b:wall p (P.throwCut (s.up (Y.cut i)))=wall p (W.cut i):=y.cut _
 rw [Ray.high,Ray.high,Ray.cut_pull,← wall_pull a,← b,← P.throw_pull]
 have e:=h i;unfold Cut.gap at e
 exact le_antisymm
  (P.throw_mono (e.of_bound (Cut.nonneg ..) (le_add_of_nonneg_right (Cut.nonneg ..))))
  (P.throw_mono (e.of_bound (Cut.nonneg ..) (le_add_of_nonneg_left (Cut.nonneg ..))))
lemma Tray.Wide.follows {X Y:(room Ω pos).Ray} {g}
  (wide:s.Wide p) (lo:wall p (s.lo.pull g)=wall p s.lo)
  (hi:wall p (s.hi.pull g)=wall p s.hi)
  (x:X.Whole p) (y:Y.Whole p) (e:(OAI.NumberTheory.RankCircuits.XTR.Lab.Ray.Near p (X.pull g) Y)) :
  s.Follows p g (s.see X) (s.see Y):=by
 intro i
 rw [see_cut,see_cut,up_down,up_down]
 have eq:wall p ((X.cut i⊓s.hi⊔s.lo).pull g) =
   wall p (Y.cut i⊓s.hi⊔s.lo) :=
  congrArg₂ (· ⊔ ·) (congrArg₂ (· ⊓ ·) (e.high (x.pull g).integral y.integral i) hi) lo
 have u:Grow p 1 s.share:=by
  have h:=Grow.mul (show Grow p s.share⁻¹ 1 from wide) (Grow.refl s.share)
  rwa [inv_mul_cancel₀ s.share_pos.ne',one_mul] at h
 exact (Cut.gap_wall.mpr eq).trans_grow u
end OAI.NumberTheory.RankCircuits.XTR.Lab
end
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA
open Pin21
open OAI.NumberTheory.RankCircuits.Growth
namespace OAI.NumberTheory.RankCircuits.XTR.Lab
open NSA Growth Tally HX HX.Obj
variable {G:Scale} {κ:HX.Sig G} {C:HX G κ} {E:Lab C}
open Dither
variable {Ω:NSA.Obj.{0}} [HFinite Ω] [Testable Ω] [Nonempty Ω]
variable {V:C.Obj} {pos:0<V.dim}
namespace Room
def fixedCut (pos:0<V.dim) (z:V.Sub):(room Ω pos).Cut:=⟨λ _=>z,legalK z⟩
structure Half (a b:(room Ω pos).Cut) (ε:G.R):Prop where
 low:1 - ε<=a.dim+b.dim
 high (z):let u:=fixedCut (Ω:=Ω) pos z;(a⊓u).dim+(b⊓u).dim<=u.dim+ε
variable {p:G.R}
variable {a b:(room Ω pos).Cut} {ε:G.R}
lemma Half.stable (h:Half a b ε) :
   Stable (deal a b) (ε*V.dim/2):=by
 apply stable_deal a.legal b.legal
 · have l:=h.low;unfold Cut.dim mean at l;rw [room_mass] at l
   rw [ravg_add (Ladder.legDim a) (Ladder.legDim b)]
   rw [← add_div] at l
   linarith only [(le_div_iff₀ pos).mp l]
 intro Z
 have u:=h.high Z
 dsimp only [Cut.dim,mean,Cut.inf_val,fixedCut] at u
 rw [room_mass,ravg_const,← add_div] at u
 have la:Legal (λw=>(a w⊓Z).dim):=Ladder.legDim (a⊓fixedCut pos Z)
 have lb:Legal (λw=>(b w⊓Z).dim):=Ladder.legDim (b⊓fixedCut pos Z)
 rw [ravg_add la lb]
 field_simp [pos.ne'] at u
 linarith only [u]
lemma Half.mono (h:Half a b ε) {δ} (e:ε<=δ):Half a b δ :=
 ⟨by (linarith only [h.low,e]),λz=>(h.high z).trans (add_le_add le_rfl e)⟩
lemma half_compl (h:IsCompl (wall p a) (wall p b)) :
  ∃ ε,(Much p ε 1)/\Half a b ε:=by
 have x:=h.inf_eq_bot;have y:=h.sup_eq_top
 rw [← wall_inf,wall_eq_bot] at x
 rw [← wall_sup,wall_eq_top] at y
 rw [AlmostEq,sub_zero] at x
 refine ⟨(a⊓b).dim+(1 - (a⊔b).dim),x.add y.symm,
  ⟨by linarith only [Cut.dim_nonneg (a⊓b),Cut.valuation a b],λz => ?_⟩⟩
 intro u
 rw [← Cut.valuation]
 have k:=Cut.dim_mono (show (a⊓u)⊓(b⊓u)<=a⊓b from inf_le_inf inf_le_left inf_le_left)
 have m:=Cut.dim_mono (show (a⊓u)⊔(b⊓u)<=u from sup_le inf_le_right inf_le_right)
 (linarith only [k,m,Cut.unit (a⊔b)])
end Room
variable {p:G.R}
def Tray.Packed (s:Tray (room Ω pos)) (p:G.R) :=
 ∃ (a b:(room Ω pos).Cut) (ε:G.R),(Much p ε s.share)/\a<=b ∧
  Room.Half s.hi a ε/\Room.Half s.lo b ε
lemma Tray.Packed.project {s:Tray (room Ω pos)} (h:s.Packed p) (t:Tilt G)
  [Testable (t.Hand Ω)] [Testable (t.Key Ω)] [Testable (t.Hand (Draw Ω))] [Testable t.Mat]
  (big:(Much p (t.B⁻¹) s.share)):Nonempty (Projector p s t):=by
 obtain ⟨a,b,ε,k,e,x,y⟩:=h
 let pad (w):V.Sector:=⟨a w,b w,e w⟩
 obtain ⟨c⟩:=codec (t:=t) (P:=pad) (legal_fun λ _ _ hw=>⟨a.legal.map hw,b.legal.map hw⟩) s.legal _ x.stable y.stable
 refine ⟨⟨_,c,?_⟩⟩
 unfold share at k big;rw [room_mass] at k big
 have m:=t.M_pos
 have z:=t.B_pos
 have v:=s.lab.mass_pos
 have r:=(k.mul_cancel_right pos.ne').mul_cancel_right m.ne'
 rw [div_mul_cancel₀ _ pos.ne',mul_comm s.lab.mass] at r
 have l:=(big.mul_cancel_right pos.ne').mul_cancel_right (pow_ne_zero 2 z.ne')
 rw [div_mul_cancel₀ _ pos.ne'] at l
 have e:t.B⁻¹*V.dim*t.B^2=t.B*V.dim:=by field_simp [z.ne']
 rw [e,mul_comm s.lab.mass] at l
 have j:=l.trans_grow (Grow.of_nonneg_le (mul_nonneg (sq_nonneg _) v.le)
  (mul_le_mul_of_nonneg_right (show t.B^2<=t.M by rw [t.MB,sq];exact le_add_of_nonneg_left z.le) v.le))
 have d:=Grow.twoBound p
 have four:Grow p 4 1:=(d.add d).boundedBy (by norm_num) (by norm_num)
 have eight:Grow p 8 1:=(four.add four).boundedBy (by norm_num) (by norm_num)
 have five:Grow p 5 1:=(four.add (.refl _)).boundedBy (by norm_num) (by norm_num)
 convert ((j.mul_bounded eight).add (r.mul_bounded five)).mul_bounded four using 1
 ring
namespace Slice
variable {F:Bay (room Ω pos) p} {R R':(room Ω pos).Ray} {i j:(fixed ℤ)}
 (s:Slice F R R' i j)
lemma packed:s.tray.Packed p:=by
 obtain ⟨a,k,x⟩:=Room.half_compl (s.wave.compl i)
 obtain ⟨b,l,y⟩:=Room.half_compl (s.wave.compl j)
 have v:=Grow.mul (show Grow p s.tray.share⁻¹ 1 from s.thick) (Grow.refl s.tray.share)
 rw [inv_mul_cancel₀ s.tray.share_pos.ne',one_mul] at v
 exact ⟨_,_,max a b,(k.maxLeft l).trans_grow v,
  λw=>(R' w).antitone (hintCast_le.mpr (sub_le_sub_left s.le 1)),
  x.mono (le_max_left ..),y.mono (le_max_right ..)⟩
lemma follows {g:HPerm Ω} (k:(OAI.NumberTheory.RankCircuits.XTR.Lab.Ray.Near p (R.pull g) R))
  {X Y} (x:X.Whole p) (y:Y.Whole p) (e:(OAI.NumberTheory.RankCircuits.XTR.Lab.Ray.Near p (X.pull g) Y)) :
  s.tray.Follows p g (s.tray.see X) (s.tray.see Y):=by
 have eq:=k.high (s.wave.fst.pull g).integral s.wave.fst.integral
 exact s.thick.follows (eq j) (eq i) x y e
end Slice
end OAI.NumberTheory.RankCircuits.XTR.Lab
end
noncomputable section
end
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA
open Pin21
namespace OAI.NumberTheory.RankCircuits.HX
open NSA
variable {G:Scale} {kx:Sig G} {C:HX G kx} {s:Obs G} {I J K:NSA.Obj.{0}}
namespace Obj.Sector
variable {X Y:C.Obj} [G.Small I] {A:I->C.Obj}
def image (f:(HX.Hom X Y)) (a:X.Sector):Y.Sector :=
 ⟨_,_,f.image_mono a.le⟩
def preimage (f:(HX.Hom X Y)) (b:Y.Sector):X.Sector :=
 ⟨_,_,f.preimage_mono b.le⟩
private lemma highSO {u:∀ i,(A i).Sector} (hA:Legal A) (hu:Legal u) :
  Legal (λi=>(u i).hi):=legal_fun λP _ h =>
 ((legal_hi P).app (hA.map h)).app (hu.map h)
private lemma lowSO {u:∀ i,(A i).Sector} (hA:Legal A) (hu:Legal u) :
  Legal (λi=>(u i).lo):=legal_fun λP _ h =>
 ((legal_lo P).app (hA.map h)).app (hu.map h)
def pi (u:∀ i,(A i).Sector) (hA:Legal A:=by assumption) (hu:Legal u:=by assumption) :
    ((HX.Obj.pi (λi=>A i))).Sector :=
  ⟨_,_,Sub.pi_mono (λi=>(u i).le) hA (highSO hA hu)⟩
def pow (a:X.Sector) (I:NSA.Obj.{0}) [G.Small I]:(X.pow I).Sector :=
 pi (λ _=>a) (legalK _) (legalK _)
def fragment (a:((HX.Obj.pi (λi=>A i))).Sector) (i:I):(A i).Sector :=
 ⟨_,_,Sub.fragment_mono a.le i⟩
lemma legal_image:Legal (@image G kx C):=by unfold image;exact λI=>plot_fun λJ r x a=>plot_fun λJ_1 r x_1 a_1=>plot_fun λJ_2 r_1 x_2 a_2=>plot_fun λJ_3 r_2 x_3 a_3=>Plot.app (Plot.app (Plot.app (Plot.app (legal_mk J_3) (Plot.app (Plot.asLegal a_1 J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3))))) (Plot.app (Plot.app (Plot.app (Plot.app (Hom.legal_image J_3) (Plot.app (Plot.asLegal a J_3) (Plot.app (legal_ieval_const r J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))))) (Plot.app (Plot.asLegal a_1 J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3))))) (Plot.app (Plot.asLegal a_2 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))) (Plot.app (Plot.app (legal_lo J_3) (Plot.app (Plot.asLegal a J_3) (Plot.app (legal_ieval_const r J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))))) a_3))) (Plot.app (Plot.app (Plot.app (Plot.app (Hom.legal_image J_3) (Plot.app (Plot.asLegal a J_3) (Plot.app (legal_ieval_const r J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))))) (Plot.app (Plot.asLegal a_1 J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3))))) (Plot.app (Plot.asLegal a_2 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))) (Plot.app (Plot.app (legal_hi J_3) (Plot.app (Plot.asLegal a J_3) (Plot.app (legal_ieval_const r J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))))) a_3))) (plot_proof λi=>(λ{G:Scale} {kx:Sig G} {C:HX G kx} {X Y:HX.Obj C} (f:Hom X Y) (a:Sector X)=>Hom.image_mono f a.le) (x_2 (ieval r_2 i)) (x_3 i))
set_option synthInstance.maxSize 2048 in
lemma legal_pi:Legal (@pi G kx C):=by
 refine legal_fun λP I hI=>plot_fun λQ r m hm=>plot_fun λR v A hA =>
  plot_fun λS w u hu=>plot_fun λU x b hb=>plot_fun λT y c hc => ?_
 have i:=((((hI.reindex r).reindex v).reindex w).reindex x).reindex y
 have m':=(((hm.reindex v).reindex w).reindex x).reindex y
 have a:=((hA.reindex w).reindex x).reindex y
 have d:=(hu.reindex x).reindex y
 have p:=(((Obj.legal_pi T).app i).app m').app a
 have z:=(((Sub.legal_pi T).app i).app m').app a
 exact ((((legal_mk T).app p).app
  (z.app (plot_fun λR t _ h=>((legal_lo R).app ((a.reindex t).app h)).app ((d.reindex t).app h)))).app
  (z.app (plot_fun λR t _ h=>((legal_hi R).app ((a.reindex t).app h)).app ((d.reindex t).app h)))).app
  (plot_proof _ )
lemma legal_pow:Legal (@pow G kx C):=by
 refine legal_fun λP X hX=>plot_fun λQ r a ha=>plot_fun λR v I hI =>
  plot_fun λT w m hm => ?_
 exact ((((((legal_pi T).app (hI.reindex w)).app hm).app
  (plot_fun λU u _ _=>(((hX.reindex r).reindex v).reindex w).reindex u)).app
  (plot_fun λU u _ _=>((ha.reindex v).reindex w).reindex u)).app
  (plot_proof λ _=>legalK _)).app (plot_proof λ _=>legalK _)
set_option synthInstance.maxSize 2048 in
lemma legal_fragment:Legal (@fragment G kx C):=by unfold fragment;exact λI=>plot_fun λJ r x a=>plot_fun λJ_1 r x_1 a_1=>plot_fun λJ_2 r_1 x_2 a_2=>plot_fun λJ_3 r_2 x_3 a_3=>plot_fun λJ_4 r_3 x_4 a_4=>Plot.app (Plot.app (Plot.app (Plot.app (legal_mk J_4) (Plot.app (Plot.app (Plot.asLegal a_2 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4)))) a_4)) (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Sub.legal_fragment J_4) (Plot.app (Plot.asLegal a J_4) (Plot.app (legal_ieval_const r J_4) (Plot.app (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4))))))) (plot_proof λi=>x_1 (ieval r_1 (ieval r_2 (ieval r_3 i))))) (Plot.app (Plot.asLegal a_2 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4))))) (Plot.app (Plot.app (legal_lo J_4) (Plot.app (Plot.app (Plot.app (Obj.legal_pi J_4) (Plot.app (Plot.asLegal a J_4) (Plot.app (legal_ieval_const r J_4) (Plot.app (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4))))))) (plot_proof λi=>x_1 (ieval r_1 (ieval r_2 (ieval r_3 i))))) (plot_fun λJ_5 r_4 x_5 a=>Plot.app (Plot.app (Plot.asLegal a_2 J_5) (Plot.app (legal_ieval_const r_2 J_5) (Plot.app (legal_ieval_const r_3 J_5) (Plot.app (legal_ieval_const r_4 J_5) (plot_id J_5))))) a))) (Plot.app (Plot.asLegal a_3 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4))))) a_4)) (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Sub.legal_fragment J_4) (Plot.app (Plot.asLegal a J_4) (Plot.app (legal_ieval_const r J_4) (Plot.app (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4))))))) (plot_proof λi=>x_1 (ieval r_1 (ieval r_2 (ieval r_3 i))))) (Plot.app (Plot.asLegal a_2 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4))))) (Plot.app (Plot.app (legal_hi J_4) (Plot.app (Plot.app (Plot.app (Obj.legal_pi J_4) (Plot.app (Plot.asLegal a J_4) (Plot.app (legal_ieval_const r J_4) (Plot.app (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4))))))) (plot_proof λi=>x_1 (ieval r_1 (ieval r_2 (ieval r_3 i))))) (plot_fun λJ_5 r_4 x_5 a=>Plot.app (Plot.app (Plot.asLegal a_2 J_5) (Plot.app (legal_ieval_const r_2 J_5) (Plot.app (legal_ieval_const r_3 J_5) (Plot.app (legal_ieval_const r_4 J_5) (plot_id J_5))))) a))) (Plot.app (Plot.asLegal a_3 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4))))) a_4)) (plot_proof λi=>(λ{G:Scale} {kx:Sig G} {C:HX G kx} {I:Obj} [Scale.Small G I] {A:NSA.Obj.El I->HX.Obj C} (a:Sector (Obj.pi λi=>A i)) (i:NSA.Obj.El I)=>Sub.fragment_mono a.le i) (x_3 (ieval r_3 i)) (x_4 i))
@[simp] theorem lo_image (f:(HX.Hom X Y)) (a:X.Sector):(image f a).lo=f.image a.lo:=rfl
@[simp] theorem lo_preimage (f:(HX.Hom X Y)) (b:Y.Sector) :
 (preimage f b).lo=f.preimage b.lo:=rfl
@[simp] theorem lo_pi (u:∀ i,(A i).Sector) (hA hu) :
 (pi u hA hu).lo=Sub.pi (λi=>(u i).lo):=rfl
@[simp] theorem lo_pow (a:X.Sector) :
 (a.pow I).lo=a.lo.pow I:=rfl
@[simp] theorem hi_image (f:(HX.Hom X Y)) (a:X.Sector):(image f a).hi=f.image a.hi:=rfl
@[simp] theorem hi_preimage (f:(HX.Hom X Y)) (b:Y.Sector) :
 (preimage f b).hi=f.preimage b.hi:=rfl
@[simp] theorem hi_pi (u:∀ i,(A i).Sector) (hA hu) :
 (pi u hA hu).hi=Sub.pi (λi=>(u i).hi):=rfl
@[simp] theorem hi_pow (a:X.Sector) :
 (a.pow I).hi=a.hi.pow I:=rfl
lemma image_mono (f:(HX.Hom X Y)):Monotone (image f) :=
 λ _ _ h=>⟨f.image_mono h.1,f.image_mono h.2⟩
lemma image_le {f:(HX.Hom X Y)} {a:X.Sector} {b:Y.Sector} :
  image f a<=b↔a<=preimage f b :=
 and_congr Hom.image_le Hom.image_le
lemma pi_mono {u v:∀ i,(A i).Sector} (h:∀ i,u i<=v i)
  (hA:Legal A:=by assumption) (hu:Legal u:=by assumption) (hv:Legal v:=by assumption) :
  pi u hA hu<=pi v hA hv :=
 ⟨Sub.pi_mono (λi=>(h i).1) hA (lowSO hA hv),Sub.pi_mono (λi=>(h i).2) hA (highSO hA hv)⟩
lemma pow_mono {a b:X.Sector} (h:a<=b):a.pow I<=b.pow I :=
 pi_mono (λ _=>h) (legalK _) (legalK _) (legalK _)
def mass (a:X.Sector):G.R:=a.lo.dim+a.hi.dim
def totalLeak (a b:X.Sector):G.R:=a.lo.leak b.lo+a.hi.leak b.hi
lemma legal_mass:Legal (@mass G kx C):=by unfold mass;exact λI=>plot_fun λJ r x a=>plot_fun λJ_1 r x_1 a_1=>Plot.app (Plot.app (Scale.legal_add J_1) (Plot.app (Plot.app (Sub.legal_dim J_1) (Plot.app (Plot.asLegal a J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1)))) (Plot.app (Plot.app (legal_lo J_1) (Plot.app (Plot.asLegal a J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1)))) a_1))) (Plot.app (Plot.app (Sub.legal_dim J_1) (Plot.app (Plot.asLegal a J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1)))) (Plot.app (Plot.app (legal_hi J_1) (Plot.app (Plot.asLegal a J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1)))) a_1))
variable (a b c:X.Sector)
@[simp] theorem mass_bot:(⊥ : X.Sector).mass=0:=by simp [mass]
@[simp] theorem mass_top:(⊤ : X.Sector).mass=2*X.dim:=by simp [mass,two_mul]
lemma mass_nonneg:0<=a.mass:=add_nonneg a.lo.dim_nonneg a.hi.dim_nonneg
lemma mass_mono {a b:X.Sector} (h:a<=b):a.mass<=b.mass:=add_le_add (Sub.dim_mono h.1) (Sub.dim_mono h.2)
lemma mass_le:a.mass<=2*X.dim:=(mass_mono le_top).trans_eq mass_top
lemma totalLeak_nonneg:0<=a.totalLeak b:=add_nonneg (Sub.leak_nonneg ..) (Sub.leak_nonneg ..)
lemma totalLeak_inf:a.totalLeak b=a.mass - (a⊓b).mass:=by
 simp only [totalLeak,mass,Sub.leak,lo_inf,hi_inf]
 ring
lemma totalLeak_sup:a.totalLeak b=(a⊔b).mass - b.mass:=by
 simp only [totalLeak,mass,Sub.leak_eq,lo_sup,hi_sup]
 ring
lemma totalLeak_flip:a.totalLeak b=b.totalLeak a+a.mass - b.mass:=by
 rw [totalLeak_inf,totalLeak_inf,inf_comm];ring
lemma totalLeak_image (f:(HX.Hom X Y)) (d:Y.Sector) :
  (image f a).totalLeak d=a.totalLeak (preimage f d):=by
 simp [totalLeak,Hom.leak_image]
lemma totalLeak_triangle :
  a.totalLeak c<=a.totalLeak b+b.totalLeak c:=by
 unfold totalLeak;rw [add_add_add_comm (a.lo.leak b.lo)]
 exact add_le_add (Sub.leak_triangle ..) (Sub.leak_triangle ..)
lemma through_bound:(a.through b).obj.dim<=b.totalLeak a:=by
 rw [through_dim]
 exact le_trans (Sub.leak_anti_right _ a.le)
  (le_add_of_nonneg_right (Sub.leak_nonneg ..))
end Sector
end Obj
end HX
end RankCircuits
end NumberTheory
end OAI
end
noncomputable section
namespace OAI.NumberTheory.RFS.FinSum.Bin
open Filter OAI.NumberTheory.RankCircuits Conjectures.Bsd.SeedC03.HeckeWeil.AR WC Stage.Obj
open OAI.NumberTheory.RankCircuits.Square (Stamp)
variable {D:Script} [TapeTheory] {S:FinSum D} (b:S.Bin) (s t:S.menu)
abbrev res:(OAI.NumberTheory.RFS.Stage.Obj.Hom (b.spanObj s) (b.spanObj t)):=b.patch s t (S.res s t)
abbrev rhot (u):(OAI.NumberTheory.RFS.Tower.Hom (b.spanLoc s u) (b.spanLoc t u)):=b.patchHot s t u (S.rhot s t u)
variable {s t} (k:t.val.Thin s.val)
include k
lemma res_vLo:(S.res s t).map (b.vLo s)=b.vLo t :=
 b.fine_lo.res_view k
lemma res_vHi:(S.res s t).map (b.vHi s)=b.vHi t :=
 b.fine_hi.res_view k
lemma res_intervalMap:b.res s t =
  (S.res s t).intervalMap _ _ _ _ (b.res_vLo k).le (b.res_vHi k).le :=
 Hom.patch_eq _ _
lemma rsync (w w' u) :
  (b.span s w).Sync (b.span t w') (b.res s t) u (b.rhot s t u) :=
 b.sync_patch s t w w' u (b.res_vLo k).le (b.res_vHi k).le
  (b.valid.spec_res_charged k _ _ _).sync
lemma sends_rhot (u) {L K} (h:(S.rhot s t u).Sends L K) :
  (b.rhot s t u).Sends (b.ind s u L) (b.ind t u K) :=
 h.patch _ _ ((S.rsync k 0 0 u).carries (b.res_vLo k).le)
  ((S.rsync k 0 0 u).carries (b.res_vHi k).le)
variable {b} {e:Gate →* Gate} (h:b.Respects e)
lemma Respects.rhot_base (u) :
  (b.rhot s t u).Sends ((h.slot s).base u) ((h.slot t).base u) :=
 b.sends_rhot k u (b.valid.rhot_bases k u)
lemma Respects.rhot_enf (u) :
  (b.rhot s t u).Sends ((h.slot s).enf u) ((h.slot t).enf u) :=
 b.sends_rhot k u (b.valid.rhot_enfs k u)
lemma Respects.res_act {T:D.Bop} (r:T.Rat) :
  (b.res s t).comp ((h.slot s).act T)=((h.slot t).act T).comp (b.res s t):=by
 have l:=Hom.comp_patch (b.res_vLo k).le (b.res_vHi k).le
  (h.stable_vLo s r) (h.stable_vHi s r)
 rw [S.res_act k (r.rename h.inj)] at l
 exact l.trans (Hom.comp_patch (h.stable_vLo t r) (h.stable_vHi t r)
  (b.res_vLo k).le (b.res_vHi k).le).symm
end Bin
namespace Bin
open Filter OAI.NumberTheory.RankCircuits Conjectures.Bsd.SeedC03.HeckeWeil.AR WC Stage.Obj
open OAI.NumberTheory.RankCircuits.Square (Stamp)
variable {D:Script} [TapeTheory] {S:FinSum D} {b:S.Bin} {e:Gate →* Gate}
 (h:b.Respects e) (s:S.menu)
variable {X Y:S.tape.Cut}
lemma Good.view_inf (hx:b.Good X) (hy:b.Good Y) :
  b.view s (X⊓Y)=b.view s X⊓b.view s Y:=by
 apply Cut.pre_injective
 rw [Cut.pre_inf]
 change b.pre s _=b.pre s _⊓b.pre s _
 rw [(hx.inf hy).pre_view,hx.pre_view,hy.pre_view,S.tie.view_inf s hx.cut hy.cut]
lemma Good.view_sup (hx:b.Good X) (hy:b.Good Y) :
  b.view s (X⊔Y)=b.view s X⊔b.view s Y:=by
 apply Cut.pre_injective
 rw [Cut.pre_sup]
 change b.pre s _=b.pre s _⊔b.pre s _
 rw [(hx.sup hy).pre_view,hx.pre_view,hy.pre_view,S.tie.view_sup s hx.cut hy.cut]
lemma Good.vLo_le_view (hx:b.Good X):b.vLo s<=S.view s X :=
 (S.tie.view_le_view s b.fine_lo.good hx.cut).mpr hx.lo
namespace Respects
lemma view_grade (hx:b.Good X) (hy:b.Good Y) {T:D.R} (k:T.Rat D.n) :
   b.view s (X⊓(S.tape.act (Op.rename e T)).comap Y) =
    b.view s X⊓((h.slot s).vert T).comap (b.view s Y) ∧
   b.view s ((S.tape.act (Op.rename e T)).map X⊔Y) =
    ((h.slot s).vert T).map (b.view s X)⊔b.view s Y:=by
 have r:=k.rename h.inj
 have g:=Hom.pre_grade _ _ _ _ _ (h.stable_vLo_vert s k) (h.stable_vHi_vert s k)
   (b.view s X) (b.view s Y)
 dsimp only at g
 have vx:=hx.pre_view s
 have vy:=hy.pre_view s
 unfold pre at vx vy
 rw [vx,vy] at g
 rw [h.slot_vert_intervalMap s k]
 constructor
 · rw [view,S.tie.view_inf s hx.cut (hy.cut.comap r),S.tie.view_comap s hy.cut r, <- g.1]
   exact Cut.part_pre ..
 · rw [view,S.tie.view_sup s (hx.cut.map r) hy.cut,S.tie.view_map s hx.cut r, <- g.2]
   exact Cut.part_pre ..
end Respects
end Bin
end FinSum
end RFS
end NumberTheory
end OAI
end
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA
open OAI.NumberTheory.RankCircuits.NSA.Pin21
noncomputable section
namespace OAI
namespace NumberTheory
namespace RFS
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
namespace Deck
variable [H.Rolls] {V:Venue K R}
 {D:Stage} {hotStage:FinPlace K->Stage}
 {M:∀ v,(hotStage v).Motion}
 {d:Deck V D M}
variable {X Y Z:C.Obj} {X' Y' Z':HPrime->H.Obj}
 {a:R.Bundle X X'} {b:R.Bundle Y Y'}
variable {F J:Contour D M}
variable [C.Compact] [R.Graded] [R.IsFree]
 [D.Full] [D.Bounded] [∀ v,(hotStage v).Full] [∀ v,(hotStage v).Bounded]
structure Funds (_:Deck V D M) (wt:FinPlace K->ℝ):Prop where
 unit:∀ v,(M v).unit=1
 weight:∀ v,wt v=(Module.finrank ℚ K:ℝ)⁻¹
 any:∃ X X', ∃ a:R.Bundle X X',RC.Fits a
namespace Funds
variable (p:d.Funds wt)
abbrev kit (p:d.Funds wt):Kit wt where
 C:=D
 H:=hotStage
 motion:=M
 pos v:=by
  rw [p.weight,inv_pos]
  exact_mod_cast Module.finrank_pos (R:=ℚ) (M:=K)
 unit:=p.unit
 cFull:=inferInstance
 cBounded:=inferInstance
 hFull _:=inferInstance
 hBounded _:=inferInstance
 Label:=d.Stamp
 d x:=x.s.deg
 prod:=Stamp.prod
 Arrow:=Arrow
instance:p.kit.Law where
 has:=by
  obtain ⟨_,_,a,h⟩:=p.any
  exact ⟨_,⟨(ink a h (d.cold.root _ h.dim)
    (λv=>(d.hot v).root _ ⟨_,a.free (V.has v.1),h.dim⟩)
    (λ _=>rfl)).label⟩⟩
 rank_red x:=x.s.rank_red
 red_top x:=x.s.red_top
 red_bot x:=x.s.red_bot
 d_bot x:=x.s.deg_bot
 good_top x:=x.s.good_top
 bdd x:=x.s.deg_bdd
 usc x:=x.s.usc
 id x:=⟨_,_,x.a.arrow_id,x.s.cold.map_id,funext λv=>(x.s.hot v).map_id⟩
 zero x y:=⟨_,_,x.a.arrow_zero y.a,x.s.cold.map_zero _,funext λv=>(x.s.hot v).map_zero _⟩
 comp:=by
  rintro _ _ _ x y z _ _ _ _ ⟨_,_,h,rfl,rfl⟩ ⟨_,_,k,rfl,rfl⟩
  exact ⟨_,_,h.comp k,x.s.cold.map_comp y.s.cold z.s.cold _ _,
    funext λv=>(x.s.hot v).map_comp (y.s.hot v) (z.s.hot v) _ _⟩
 add:=by
  rintro _ _ x y _ _ _ _ ⟨_,_,h,rfl,rfl⟩ ⟨_,_,k,rfl,rfl⟩
  exact ⟨_,_,h.add k,x.s.cold.map_add y.s.cold _ _,
    funext λv=>(x.s.hot v).map_add (y.s.hot v) _ _⟩
 neg:=by
  rintro _ _ x y _ _ ⟨r,w,h,rfl,rfl⟩
  refine ⟨_,_,h.neg, ?_,funext λv => ?_⟩
  · rw [eq_neg_iff_add_eq_zero, <- Cold.Link.map_add,neg_add_cancel,Cold.Link.map_zero]
  · simp only [Pi.neg_apply]
    rw [eq_neg_iff_add_eq_zero, <- Heat.Link.map_add,neg_add_cancel,Heat.Link.map_zero]
 fst x y:=⟨_,_,x.a.arrow_fst y.a,x.s.cold.map_fst y.s.cold,
  funext λv=>(x.s.hot v).map_fst (y.s.hot v)⟩
 snd x y:=⟨_,_,x.a.arrow_snd y.a,x.s.cold.map_snd y.s.cold,
  funext λv=>(x.s.hot v).map_snd (y.s.hot v)⟩
 inl x y:=⟨_,_,x.a.arrow_inl y.a,x.s.cold.map_inl y.s.cold,
  funext λv=>(x.s.hot v).map_inl (y.s.hot v)⟩
 inr x y:=⟨_,_,x.a.arrow_inr y.a,x.s.cold.map_inr y.s.cold,
  funext λv=>(x.s.hot v).map_inr (y.s.hot v)⟩
 sends h:=Arrow.sends h
 carries:=by
  rintro _ _ x y _ _ ⟨_,_,h,rfl,rfl⟩ v _ _ le
  exact x.s.carries y.s v (h.spec (V.has v.1)) le
 rebate:=by
  rintro _ _ x y _ _ ⟨_,_,h,rfl,rfl⟩
  exact x.s.rebate y.s p.unit p.weight h
end RFS.RCPortal.Deck.Funds
namespace RFS.RC
open OAI.NumberTheory.RankCircuits NSA Growth HX
open Conjectures.Bsd.SeedC03.HeckeWeil.AR Stage Tower
variable {G:Scale} {κ:HX.Sig G} {H:HX G κ} [H.Rolls]
variable {B:G.R} {D:Stage} {M:D.Motion}
namespace Heat
variable {read:∀ X:H.Obj,X.Sub->X.Sub->G.R}
 {P:Heat H B read M}
 {X Y Z:H.Obj} {x y z:Tower M}
namespace Link
variable (l:P.Link X x) (m:P.Link Y y) (n:P.Link Z z)
 {U V:X.Sub}
lemma onto (f:(HX.Hom X Y)) {U} (h:Brief U) (k:Brief (f.image U)) :
  (l.map m f).Onto (l.lat U) (m.lat (f.image U)):=by
 refine (l.sends_lat m f h k le_rfl).onto ?_
 let V:=(f.image U).roll (G.ofReal 1)
 have t:=l.lat_image m f h (show Brief V from k.roll (HasSt.ofReal G 1).bdd)
 rw [sup_eq_left.mpr ((f.image U).roll_le_self _),m.lat_down k zero_le_one] at t
 intro y hy
 rw [← Tower.Lat.mem_sg,t] at hy
 obtain ⟨_,⟨x,hx,rfl⟩,z,hz,rfl⟩:=AddSubgroup.mem_sup.mp hy
 refine ⟨x,hx,?_⟩
 change (l.map m f x+z - l.map m f x)∈_
 rwa [add_sub_cancel_left]
lemma zaJ (f:(HX.Hom X Y)) (k:Brief f.range) :
  (l.map m f).Onto l.base (m.lat f.range):=by
 simpa using l.onto m f brief_top (by simpa)
end RC.Heat.Link
end OAI.NumberTheory.RFS
end
end
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Casting
open OAI.NumberTheory.RankCircuits Square
namespace Scenery
open DeskTheory
open Real
variable (z:Scenery)
set_option maxRecDepth 5800 in
structure fgRings (s:Stamp):Prop where
 lt:2*z.trim<s.ell
set_option maxRecDepth 7400 in
def qAp (s:Stamp) (h:z.fgRings s):=z.core s h.lt
set_option maxRecDepth 7400 in
lemma qAt {s t} (l:s<=t) (h:z.fgRings s):z.fgRings t :=
 ⟨z.rings_mono l h.lt⟩
set_option maxRecDepth 7400 in
lemma qAs {s t hs ht} (l:s<=t):z.qAp s hs<=z.qAp t ht :=
 z.core_mono (hs:=hs.lt) (ht:=ht.lt) l
set_option maxRecDepth 7400 in
lemma qAr {s} (h:z.fgRings s):z.qAp s h <= s:=z.core_le h.lt
set_option maxRecDepth 7400 in
lemma qAq {s} (h:z.fgRings s):(z.qAp s h).ell=s.ell - 2*z.trim:=z.core_ell h.lt
def qAo {α:Type} (d:Desk z.theater.P α) (s:Stamp) (f:α->z.Rod):Prop :=
 ∀ h σ i,d.Tagged (Frost.entry z.n (z.qAp s h) σ) (λa=>f a i)
structure Reach {I:Type} [Fintype I] (s:I->Stamp) (x:ℝ):Prop where
 card:(Nat.card I:ℝ)<=z.N
 thickness i:(s i).t<=z.N
 apart:Pairwise λi j=>(s i).b<=(s j).a\/(s j).b<=(s i).a
 length:x <= ∑ i,(s i).t*(s i).ell
lemma reach_one {s:Stamp} (t:s.t<=z.N) :
  z.Reach (λ _:Unit=>s) (s.t*s.ell):=by
 refine ⟨?_,λ _=>t,λ _ _ h=>(h rfl).elim,by simp⟩
 simpa using (show (1:ℝ)<=z.N from le_trans (by norm_num) z.dial.N_large)
variable {z} {I:Type} [Fintype I] {s:I->Stamp} {x:ℝ}
open scoped Classical
set_option maxRecDepth 3512 in
abbrev qp7 (z:Scenery) (s:I->Stamp):=λi:{i // z.fgRings (s i)}=>z.qAp (s i.val) i.property
end Scenery
end Casting
end EllipticRank
end NumberTheory
end OAI
end
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA.Pin21
open OAI.NumberTheory.RankCircuits.Growth
namespace OAI.NumberTheory.EllipticRank.Casting
open OAI.NumberTheory.RankCircuits Square
namespace Pitch
open NSA Growth ScaleSeq
open Geo (N0)
open StageSize (rolls)
abbrev N:=EjN 75
abbrev n:=QN 1000000000
def k:=logUnit n*rolls
lemma qTC (x:(fixed ℕ)) :
  x - 1<=(logUnit x:(fixed ℝ))*hlog 2/\(logUnit x:(fixed ℝ))*hlog 2<=x:=by
 (refine (ask (ad start x) _).use ?_;rintro ⟨_,x⟩)
 have a:=Nat.floor_le (show (0:ℝ)<=x/Real.log 2 by positivity)
 have b:=Nat.lt_floor_add_one ((x:ℝ)/Real.log 2)
 constructor <;> (push_cast;have h:0<Real.log 2:=(by positivity);linarith [(le_div_iff₀ h).mp a,(div_lt_iff₀ h).mp b,Real.log_le_sub_one_of_pos (by norm_num:(0:ℝ)<2)])
def W:=(k:(fixed ℝ))*hlog 2/n
lemma offset :
    (rolls:(fixed ℝ))/2<=W/\W<=rolls:=by
  have a:2<=(n:(fixed ℝ)):=by (exact Much.le_two (Q_large 1000000000).right (Q_large 1000000000).left)
  unfold W k
  constructor <;> (rw [hnatCast_mul];have p:(0:Hy ℝ)<=rolls:=(by rw [← hnatCast_zero,hnatCast_le];exact zero_le);have h:=qTC n;have h₁:=mul_le_mul_of_nonneg_right h.1 p;have h₂:=mul_le_mul_of_nonneg_right h.2 p;have h₃:=mul_le_mul_of_nonneg_right a p;first | (rw [le_div_iff₀ (show (0:Hy ℝ)<n by linarith)];linarith) | (rw [div_le_iff₀ (show (0:Hy ℝ)<n by linarith)];linarith))
lemma width:1<=W/\W<=Drum.G:=by
 have h:=(Q_large 500000000).2.le_two (Q_pos 500000000)
 have a:Q 510000000<=Ej 55:=by rw [← Ej_zero];exact (Ej_trigger _).1
 exact ⟨(le_div_iff₀ (by norm_num:(0:Hy ℝ)<2)).mpr
   (by rw [one_mul];exact h) |>.trans offset.1,
   offset.2.trans ((Q_strictMono.monotone (show 500000000<=510000000 by decide)).trans a)⟩
abbrev bell:=Ej 20
abbrev env:=Geo.env bell
abbrev d:(fixed ℕ):=(by refine (im (ad (ad start N0) (Ej 20)) _).pick ?_;exact (λρ=>(Geo.envelope ρ.1.2 ρ.2).d))
abbrev s:(fixed ℝ):=(by refine (im (ad (ad start N0) (Ej 20)) _).pick ?_;exact (λρ=>(Geo.envelope ρ.1.2 ρ.2).s))
abbrev z:(fixed ℝ):=(by refine (im (ad (ad start N0) (Ej 20)) _).pick ?_;exact (λρ=>(Geo.envelope ρ.1.2 ρ.2).zmin))
abbrev M:(fixed ℝ):=(by refine (im (ad (ad start N0) (Ej 20)) _).pick ?_;exact (λρ=>(Geo.envelope ρ.1.2 ρ.2).M))
abbrev eps:(fixed ℝ):=(by refine (im (ad (ad start N0) (Ej 20)) _).pick ?_;exact (λρ=>(Geo.envelope ρ.1.2 ρ.2).eps))
lemma dtr:(d:(fixed ℝ))=Geo.ballast:=congrArg hnatCast (Geo.env_ballast bell)
lemma str:0<s/\hlog s = - (N0:(fixed ℝ))^40:=by
  have he:s=hexp (- (N0:(fixed ℝ))^40):=Geo.env_s bell
  rw [he]
  constructor <;> (first | exact (logPair _).1 | exact (logPair _).2)
lemma ztr:0<z/\hlog z=bell:=by
  have he:z=hexp (bell):=Geo.env_zmin bell
  rw [he]
  constructor <;> (first | exact (logPair _).1 | exact (logPair _).2)
lemma Mtr:0<M/\hlog M=bell^20:=by
  have he:M=hexp (bell^20):=Geo.env_M bell
  rw [he]
  constructor <;> (first | exact (logPair _).1 | exact (logPair _).2)
lemma qxU:0<eps/\hlog eps = -bell^30:=by
  have he:eps=hexp (-bell^30):=Geo.env_eps bell
  rw [he]
  constructor <;> (first | exact (logPair _).1 | exact (logPair _).2)
lemma H_s:Drum.H^10000 <= s⁻¹:=by
 have:s⁻¹=hexp ((N0:(fixed ℝ))^40):=by exact logEq (inv_pos.mpr str.1) (logPair _).1 (by rw [logInverse,str.2,(logPair _).2,neg_neg])
 rw [this];exact Drum.gap
lemma s_z:s⁻¹^1000<=z:=by
 have:1000*(N0:(fixed ℝ))^40<=bell:=by
  have c:Grow (Q 510000000) 1000 1:=(grow_std (1000:ℝ)).change (Grow.twoBound _)
  exact ((Drum.nEj (show 0<20 by decide)).lt_of_mod
    (c.mulOne (Drum.nMod.powOne 40)) (castEj_pos _).le).le
 (apply (logOrder (pow_pos (inv_pos.mpr str.1) _) ztr.1).mp;rw [logNatPow,logInverse,str.2,ztr.2,neg_neg];norm_num;exact this)
lemma z_M:z<=M:=by
 have:bell<=bell^20:=le_self_pow₀ (one_le_two.trans (Ej_two_le 20)) (by decide)
 (apply (logOrder ztr.1 Mtr.1).mp;rw [ztr.2,Mtr.2];exact this)
lemma qbN:M^(100000*d)<=eps⁻¹:=by
 have:(100000*(d:(fixed ℝ)))*bell^20<=bell^30:=by
  have c:Grow (Q 510000000) 100000 1:=(grow_std (100000:ℝ)).change (Grow.twoBound _)
  have b:100000*(N0:Hy ℝ)^200<=bell :=
   ((Drum.nEj (show 0<20 by decide)).lt_of_mod
     (c.mulOne (Drum.nMod.powOne 200)) (castEj_pos _).le).le
  rw [dtr,Geo.ballast_trigger]
  have p:1<=bell:=one_le_two.trans (Ej_two_le 20)
  exact (mul_le_mul_of_nonneg_right b (pow_nonneg (zero_le_one.trans p) _)).trans
   (by rw [← pow_succ'];exact pow_le_pow_right₀ p (by decide))
 (have r:=logHyperPow M (100000*d) Mtr.1;apply (logOrder r.1 (inv_pos.mpr qxU.1)).mp;rw [r.2,logInverse,Mtr.2,qxU.2,neg_neg,hnatCast_mul,hnatCast_ofNat];exact this)
lemma eps_N:hlog eps⁻¹^10000<=N:=by
 have:hlog eps⁻¹=bell^30:=by rw [logInverse,qxU.2,neg_neg]
 rw [this, <- pow_mul]
 exact castEj_pow (show 20<75 by decide) _
structure On (x:Hy Gate.Dial):Prop where
 env:(by refine (im (ad start x) _).pick ?_;exact (λρ=>ρ.2.toEnv))=env
 drum:Drum.On (by refine (im (ad start x) _).pick ?_;exact (λρ=>ρ.2.I))
 N:(by refine (im (ad start x) _).pick ?_;exact (λρ=>ρ.2.N))=N
 n:(by refine (im (ad start x) _).pick ?_;exact (λρ=>ρ.2.n))=n
 k:(by refine (im (ad start x) _).pick ?_;exact (λρ=>ρ.2.k))=k
lemma On.width {x} (h:On x):(by refine (im (ad start x) _).pick ?_;exact (λρ=>Gate.Dial.width ρ.2))=W:=by
  unfold W
  rw [←h.n,←h.k]
  (refine (ask (ad start x) _).use ?_;rintro ⟨_,x⟩);rfl
lemma start:∃ x,On x:=by
 obtain ⟨i,hi⟩:=Drum.start
 suffices ∃ x:Hy Gate.Dial,(by refine (im (ad OAI.NumberTheory.RankCircuits.NSA.Pin21.start x) _).pick ?_;exact (λρ=>ρ.2.toEnv))=env/\(by refine (im (ad OAI.NumberTheory.RankCircuits.NSA.Pin21.start x) _).pick ?_;exact (λρ=>ρ.2.I))=i ∧
     (by refine (im (ad OAI.NumberTheory.RankCircuits.NSA.Pin21.start x) _).pick ?_;exact (λρ=>ρ.2.N))=N/\(by refine (im (ad OAI.NumberTheory.RankCircuits.NSA.Pin21.start x) _).pick ?_;exact (λρ=>ρ.2.n))=n/\(by refine (im (ad OAI.NumberTheory.RankCircuits.NSA.Pin21.start x) _).pick ?_;exact (λρ=>ρ.2.k))=k by
   obtain ⟨x,a,b,c,d',e⟩:=this
   exact ⟨x,a,b.symm ▸ hi,c,d',e⟩
 have G:=hi.2.2.1
 have a0:1000000<=(d:(fixed ℝ)):=by
   rw [dtr,Geo.ballast_trigger]
   exact Drum.nMega.trans (le_self_pow₀ Drum.nOne (by decide))
 have a1:=str.1
 have a2:=qxU.1
 have a3:(d:(fixed ℝ))^10000<=N:=by
   rw [dtr,Geo.ballast_trigger,← pow_mul]
   exact ((Drum.nEj (show 0<75 by decide)).lt_of_mod
     (Drum.nMod.powOne _) (castEj_pos _).le).le
 have a4:(((by refine (im (ad OAI.NumberTheory.RankCircuits.NSA.Pin21.start i) _).pick ?_;exact (λρ=>ρ.2.G)):(fixed ℕ)):(fixed ℝ))^10000<=N:=by rw [G];exact castEj_pow (show 55<75 by decide) _
 have a5:=eps_N
 have a6:(N:(fixed ℝ))^10000<=n:=castEj_big (show 510000001<=1000000000 by decide) 75 _
 have a7:(n:(fixed ℝ))<=(by refine (im (ad OAI.NumberTheory.RankCircuits.NSA.Pin21.start i) _).pick ?_;exact (λρ=>Inv.Scale.H ρ.2)):=by
   rw [hi.h]
   exact (Q_strictMono.monotone (show 1000000000<=2000000000 by decide)).trans
     (Drum.large.1.trans Drum.large.2)
 have a8:(by refine (im (ad OAI.NumberTheory.RankCircuits.NSA.Pin21.start i) _).pick ?_;exact (λρ=>Inv.Scale.H ρ.2))^10000 <= s⁻¹:=by rw [hi.h];exact H_s
 have a9:=s_z
 have a10:=z_M
 have a11:=qbN
 have a12:1<=(k:(fixed ℝ))*hlog 2/n:=width.1
 have a13:(k:(fixed ℝ))*hlog 2/n<=((by refine (im (ad OAI.NumberTheory.RankCircuits.NSA.Pin21.start i) _).pick ?_;exact (λρ=>ρ.2.G)):(fixed ℕ)):=by rw [G];exact width.2
 unfold d s z M eps at *
 (revert a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13;refine (ask (ad (ad (ad (ad (ad (ad OAI.NumberTheory.RankCircuits.NSA.Pin21.start N0) (Ej 20)) (EjN 75)) i) (QN 1000000000)) k) _).use ?_;rintro ⟨⟨⟨⟨⟨⟨_,cap0⟩,cap1⟩,cap5⟩,i⟩,cap10⟩,cap17⟩ a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13)
 exact ⟨⟨_,_,_,_,_,a0,a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12,a13⟩,rfl,rfl,rfl,rfl,rfl⟩
end Pitch
end OAI.NumberTheory.EllipticRank.Casting
end
noncomputable section
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA.Pin21
open OAI.NumberTheory.RankCircuits.NSA
namespace OAI.NumberTheory.EllipticRank.Flux
open Gems FQ OAI.NumberTheory.RankCircuits NSA HX Growth
variable {z:FQ.Input}
def Book (z:FQ.Input):NSA.Obj.{0}:=Transfer.Prog.readType ((_:PUnit.{1})×Frame) (λρ=>(ρ.2).C.Key->Prop) (Transfer.Prog.push PUnit.{1} (λρ=>Frame) (fixed Frame) Transfer.Prog.empty (z.2))
structure Pool (z:FQ.Input) where
 book:Book z
 broadRich:(Transfer.Prog.readProp ((ρ:(_:PUnit.{1})×Frame)×((ρ.2).C.Key->Prop)) (λρ=>Inv.Palette.Rich ((ρ.1).2).extra (ρ.2)) (Transfer.Prog.push ((_:PUnit.{1})×Frame) (λρ=>(ρ.2).C.Key->Prop) (Book z) (Transfer.Prog.push PUnit.{1} (λρ=>Frame) (fixed Frame) Transfer.Prog.empty (z.2)) book))
 [small:z.G.Small z.Ω]
structure Dye (F:FQ.Frame) (B:Shape F.g) where
 src:Shape F.g
 batch:Bundle F.C src
 trap:Shape F.g
 out:src.Hom B
 lock:src.Hom trap
def Dye.qag {F:FQ.Frame} {B:Shape F.g} (d:Dye F B) (book:F.C.Key->Prop) :=
 ∀ i,book (d.batch.l.slot i)
def Raw (z:FQ.Input) (B:z.shapes):NSA.Obj.{1} :=
 Transfer.Prog.readType ((ρ:(_:PUnit.{1})×Frame)×Shape (ρ.2).g) (λρ=>Dye ((ρ.1).2) (ρ.2)) (Transfer.Prog.push ((_:PUnit.{1})×Frame) (λρ=>Shape (ρ.2).g) (Input.shapes z) (Transfer.Prog.push PUnit.{1} (λρ=>Frame) (fixed Frame) Transfer.Prog.empty (z.2)) B)
namespace Pool
structure Paint (r:Pool z) (B:z.Reg) where
 src:z.Reg
 batch:z.Ore src
 trap:z.Reg
 out:z.Map src B
 lock:z.Map src trap
 fine:z.Fine batch
 allowed:(Transfer.Prog.readProp ((ρ:(ρ:(ρ:(_:PUnit.{1})×Frame)×Shape (ρ.2).g)×Bundle ((ρ.1).2).C (ρ.2))×((((ρ.1).1).2).C.Key->Prop)) (λρ=>∀ (i:((ρ.1).2).l.I),(ρ.2) (((ρ.1).2).l.slot i)) (Transfer.Prog.push ((ρ:(ρ:(_:PUnit.{1})×Frame)×Shape (ρ.2).g)×Bundle ((ρ.1).2).C (ρ.2)) (λρ=>(((ρ.1).1).2).C.Key->Prop) (Book z) (Transfer.Prog.push ((ρ:(_:PUnit.{1})×Frame)×Shape (ρ.2).g) (λρ=>Bundle ((ρ.1).2).C (ρ.2)) (Input.Ore z src) (Transfer.Prog.push ((_:PUnit.{1})×Frame) (λρ=>Shape (ρ.2).g) (Input.shapes z) (Transfer.Prog.push PUnit.{1} (λρ=>Frame) (fixed Frame) Transfer.Prog.empty (z.2)) (src.1)) batch) (r.1)))
variable {r:Pool z} {B:z.Reg}
namespace Paint
set_option maxHeartbeats 980000 in
def raw (d:r.Paint B):Raw z B.val :=
 (by refine (imB1 (adB1 (adB1 (adB1 (adB1 (adB1 (adB1 (adB1 start z.2) B.1) d.src.1) d.2) d.trap.1) d.4) d.5) _).pick ?_;exact (λρ=>{ src:=ρ.1.1.1.1.2,batch:=ρ.1.1.1.2,trap:=ρ.1.1.2,out:=ρ.1.2,lock:=ρ.2 }))
instance:Law (r.Paint B)
  ((internalSpace Dyn.{1}).prod ((internalSpace Dyn.{1}).prod ((internalSpace Dyn.{1}).prod
   ((internalSpace Dyn.{0}).prod (internalSpace Dyn.{0}))))) :=
 Law.pull (β:=(Σ src:z.Reg,Σ _:z.Ore src,Σ trap:z.Reg,z.Map src B×z.Map src trap))
  (λd=>⟨d.src,d.batch,d.trap,d.out,d.lock⟩)
instance:AllLegal (r.Paint B) :=
 ⟨λd i=>⟨legal_all d.src i,legal_all d.batch i,legal_all d.trap i,
  legal_all d.out i,legal_all d.lock i⟩⟩
lemma legal_src:Legal (@src z r):=by
 refine legal_fun λ _ bX0 bH0=>plot_fun λT bR1 d h => ?_;exact h.1
lemma qN9:Legal (@batch z r):=by
 refine legal_fun λ _ bX0 bH0=>plot_fun λT bR1 d h => ?_;exact h.2.1
lemma qQG:Legal (@trap z r):=by
 refine legal_fun λ _ bX0 bH0=>plot_fun λT bR1 d h => ?_;exact h.2.2.1
lemma legal_out:Legal (@out z r):=by
 refine legal_fun λ _ bX0 bH0=>plot_fun λT bR1 d h => ?_;exact h.2.2.2.1
lemma qPs:Legal (@lock z r):=by
 refine legal_fun λ _ bX0 bH0=>plot_fun λT bR1 d h => ?_;exact h.2.2.2.2
def read (d:r.Paint B) (m:Mill z):m.C.Zone B :=
 ((m.useOre d.batch d.fine).ker d.lock).image d.out
lemma legal_read (m:Mill z):Legal (λB (d:r.Paint B)=>d.read m):=by
 unfold read;exact λI=>plot_fun λJ r_1 x a=>plot_fun λJ_1 r_2 x_1 a_1=>Plot.app (Plot.app (Plot.app (Plot.app (Zone.legal_image J_1) (Plot.app (Plot.app (legal_src J_1) (Plot.app (Plot.asLegal a J_1) (Plot.app (legal_ieval_const r_2 J_1) (plot_id J_1)))) a_1)) (Plot.app (Plot.asLegal a J_1) (Plot.app (legal_ieval_const r_2 J_1) (plot_id J_1)))) (Plot.app (Plot.app (Plot.app (Plot.app (Zone.legal_ker J_1) (Plot.app (Plot.app (legal_src J_1) (Plot.app (Plot.asLegal a J_1) (Plot.app (legal_ieval_const r_2 J_1) (plot_id J_1)))) a_1)) (Plot.app (Plot.app (qQG J_1) (Plot.app (Plot.asLegal a J_1) (Plot.app (legal_ieval_const r_2 J_1) (plot_id J_1)))) a_1)) (Plot.app (Plot.app (Plot.app (Mill.legal_useOre m J_1) (Plot.app (Plot.app (legal_src J_1) (Plot.app (Plot.asLegal a J_1) (Plot.app (legal_ieval_const r_2 J_1) (plot_id J_1)))) a_1)) (Plot.app (Plot.app (qN9 J_1) (Plot.app (Plot.asLegal a J_1) (Plot.app (legal_ieval_const r_2 J_1) (plot_id J_1)))) a_1)) (plot_proof λi=>(x_1 i).fine))) (Plot.app (Plot.app (qPs J_1) (Plot.app (Plot.asLegal a J_1) (Plot.app (legal_ieval_const r_2 J_1) (plot_id J_1)))) a_1))) (Plot.app (Plot.app (legal_out J_1) (Plot.app (Plot.asLegal a J_1) (Plot.app (legal_ieval_const r_2 J_1) (plot_id J_1)))) a_1)
end Paint
def qcj (m:Mill z) (r:Pool z):Prop :=
 ∃ p:(Transfer.Prog.readType ((_:PUnit.{1})×Frame) (λρ=>(B:Shape (ρ.2).g)->Dye (ρ.2) B->ℝ) (Transfer.Prog.push PUnit.{1} (λρ=>Frame) (fixed Frame) Transfer.Prog.empty (z.2))),
  ∀ (B:z.Reg) (d:r.Paint B),
   let a:fixed ℝ:=(by refine (imB1 (adB1 (adB1 (adB1 (adB1 start z.2) p) B.1) d.raw) _).pick ?_;exact (λρ=>ρ.1.1.2 ρ.1.2 ρ.2))
   z.G.Mod a ∧
   m.ht (d.read m)<=z.G.res a/\z.G.res a<=(1+m.δ)*m.ht (d.read m)
end Pool
end OAI.NumberTheory.EllipticRank.Flux
end
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA
open Pin21
namespace OAI.NumberTheory.EllipticRank.Flux
open Gems FQ OAI.NumberTheory.RankCircuits NSA HX Growth
open scoped OAI.NumberTheory.EllipticRank.FQ
variable {z:FQ.Input}
open ScaleSeq
abbrev qpC:=EjS 5
abbrev qd1:=EjS 8
abbrev qz5:=EjS 10
abbrev zef:=EjS 14
abbrev zFR:=EjS 17
abbrev qWe:=SlackS 550000000
abbrev Big:=HFin (EjN 12)
class Regime (z:FQ.Input):Prop where
 high:EjS 50<=z.G
 discount:Ej 15<=z.l
 lip_bound:(EjS 16).Mod z.L
 roll:hcard z.Ω=EjN 30
 age:(Grow 2 ((SlackN 680000000:(fixed ℝ))) z.A)
abbrev qcB:=Ejbits 30
instance big_small [Regime z]:z.G.Small Big :=
 Scale.small_hFin (by
  rw [EjN_cast]
  have h:(EjS 50).Mod (Ej 12) :=
   Grow.change (Grow.of_not_flip (Ej_gap (i:=12) (j:=50) (by decide))) (EjS_cmp 50).2
  exact h.mono (Regime.high (z:=z)))
variable {m:Mill z}
def qas (V:m.C.Obj):Prop :=
 m.ht V.num=0/\m.ht V.den=0
def Clean {X Y:m.C.Obj} (f:(HX.Hom X Y)):Prop :=
 m.ht f.graph.zone=0
def qcf (r:Pool z) {B:z.Reg} (U:m.C.Zone B):Prop :=
 ∃ d:r.Paint B,d.read m=U
def Plain (r:Pool z) (X:m.C.Obj):Prop :=
 qcf r X.num/\qcf r X.den
def charge (m:Mill z) {V:m.C.Obj} (U:V.Sub):z.G.R :=
 m.ht U.zone
lemma legal_charge:Legal (@charge z m):=by unfold charge;exact λI=>plot_fun λJ r x a=>plot_fun λJ_1 r x_1 a=>Plot.app (Plot.app (QGauge.legal_ht m.toQGauge J_1) (Plot.app (Obj.legal_wire J_1) (Plot.app (Plot.asLegal ‹Plot x› J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1))))) (Plot.app (Plot.app (Obj.Sub.legal_zone J_1) (Plot.app (Plot.asLegal ‹Plot x› J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1)))) ‹Plot x_1›)
section
variable {V Z:m.C.Obj} {K I:NSA.Obj.{0}} [z.G.Small K] [z.G.Small I]
def zKe (t:(HX.Hom Z (V.pow K))):(HX.Hom (Z.pow I) ((V.pow I).pow K)) :=
 (V.powSwap K I).hom.comp (t.pow I)
def probe (t:(HX.Hom Z (V.pow K))) (Y:(V.pow I).Sub):(Z.pow I).Sub :=
 (zKe t).preimage (Y.pow K)
set_option synthInstance.maxSize 2048 in
lemma qQH:Legal (@zKe z m):=by unfold zKe;exact λI=>plot_fun λJ r x a=>plot_fun λJ_1 r x_1 a=>plot_fun λJ_2 r_1 x_2 a=>plot_fun λJ_3 r_2 x_3 a=>plot_fun λJ_4 r_3 x_4 a=>plot_fun λJ_5 r_4 x_5 a=>plot_fun λJ_6 r_5 x_6 a=>Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Hom.legal_comp J_6) (Plot.app (Plot.app (Plot.app (Obj.legal_pow J_6) (Plot.app (Plot.asLegal ‹Plot x_1› J_6) (Plot.app (legal_ieval_const r_1 J_6) (Plot.app (legal_ieval_const r_2 J_6) (Plot.app (legal_ieval_const r_3 J_6) (Plot.app (legal_ieval_const r_4 J_6) (Plot.app (legal_ieval_const r_5 J_6) (plot_id J_6)))))))) (Plot.app (Plot.asLegal ‹Plot x_3› J_6) (Plot.app (legal_ieval_const r_3 J_6) (Plot.app (legal_ieval_const r_4 J_6) (Plot.app (legal_ieval_const r_5 J_6) (plot_id J_6)))))) (plot_proof λi=>x_5 (ieval r_5 i)))) (Plot.app (Plot.app (Plot.app (Obj.legal_pow J_6) (Plot.app (Plot.app (Plot.app (Obj.legal_pow J_6) (Plot.app (Plot.asLegal ‹Plot x› J_6) (Plot.app (legal_ieval_const r J_6) (Plot.app (legal_ieval_const r_1 J_6) (Plot.app (legal_ieval_const r_2 J_6) (Plot.app (legal_ieval_const r_3 J_6) (Plot.app (legal_ieval_const r_4 J_6) (Plot.app (legal_ieval_const r_5 J_6) (plot_id J_6))))))))) (Plot.app (Plot.asLegal ‹Plot x_2› J_6) (Plot.app (legal_ieval_const r_2 J_6) (Plot.app (legal_ieval_const r_3 J_6) (Plot.app (legal_ieval_const r_4 J_6) (Plot.app (legal_ieval_const r_5 J_6) (plot_id J_6))))))) (plot_proof λi=>x_4 (ieval r_4 (ieval r_5 i))))) (Plot.app (Plot.asLegal ‹Plot x_3› J_6) (Plot.app (legal_ieval_const r_3 J_6) (Plot.app (legal_ieval_const r_4 J_6) (Plot.app (legal_ieval_const r_5 J_6) (plot_id J_6)))))) (plot_proof λi=>x_5 (ieval r_5 i)))) (Plot.app (Plot.app (Plot.app (Obj.legal_pow J_6) (Plot.app (Plot.app (Plot.app (Obj.legal_pow J_6) (Plot.app (Plot.asLegal ‹Plot x› J_6) (Plot.app (legal_ieval_const r J_6) (Plot.app (legal_ieval_const r_1 J_6) (Plot.app (legal_ieval_const r_2 J_6) (Plot.app (legal_ieval_const r_3 J_6) (Plot.app (legal_ieval_const r_4 J_6) (Plot.app (legal_ieval_const r_5 J_6) (plot_id J_6))))))))) (Plot.app (Plot.asLegal ‹Plot x_3› J_6) (Plot.app (legal_ieval_const r_3 J_6) (Plot.app (legal_ieval_const r_4 J_6) (Plot.app (legal_ieval_const r_5 J_6) (plot_id J_6)))))) (plot_proof λi=>x_5 (ieval r_5 i)))) (Plot.app (Plot.asLegal ‹Plot x_2› J_6) (Plot.app (legal_ieval_const r_2 J_6) (Plot.app (legal_ieval_const r_3 J_6) (Plot.app (legal_ieval_const r_4 J_6) (Plot.app (legal_ieval_const r_5 J_6) (plot_id J_6))))))) (plot_proof λi=>x_4 (ieval r_4 (ieval r_5 i))))) (Plot.app (Plot.app (Plot.app (Obj.Iso.legal_hom J_6) (Plot.app (Plot.app (Plot.app (Obj.legal_pow J_6) (Plot.app (Plot.app (Plot.app (Obj.legal_pow J_6) (Plot.app (Plot.asLegal ‹Plot x› J_6) (Plot.app (legal_ieval_const r J_6) (Plot.app (legal_ieval_const r_1 J_6) (Plot.app (legal_ieval_const r_2 J_6) (Plot.app (legal_ieval_const r_3 J_6) (Plot.app (legal_ieval_const r_4 J_6) (Plot.app (legal_ieval_const r_5 J_6) (plot_id J_6))))))))) (Plot.app (Plot.asLegal ‹Plot x_2› J_6) (Plot.app (legal_ieval_const r_2 J_6) (Plot.app (legal_ieval_const r_3 J_6) (Plot.app (legal_ieval_const r_4 J_6) (Plot.app (legal_ieval_const r_5 J_6) (plot_id J_6))))))) (plot_proof λi=>x_4 (ieval r_4 (ieval r_5 i))))) (Plot.app (Plot.asLegal ‹Plot x_3› J_6) (Plot.app (legal_ieval_const r_3 J_6) (Plot.app (legal_ieval_const r_4 J_6) (Plot.app (legal_ieval_const r_5 J_6) (plot_id J_6)))))) (plot_proof λi=>x_5 (ieval r_5 i)))) (Plot.app (Plot.app (Plot.app (Obj.legal_pow J_6) (Plot.app (Plot.app (Plot.app (Obj.legal_pow J_6) (Plot.app (Plot.asLegal ‹Plot x› J_6) (Plot.app (legal_ieval_const r J_6) (Plot.app (legal_ieval_const r_1 J_6) (Plot.app (legal_ieval_const r_2 J_6) (Plot.app (legal_ieval_const r_3 J_6) (Plot.app (legal_ieval_const r_4 J_6) (Plot.app (legal_ieval_const r_5 J_6) (plot_id J_6))))))))) (Plot.app (Plot.asLegal ‹Plot x_3› J_6) (Plot.app (legal_ieval_const r_3 J_6) (Plot.app (legal_ieval_const r_4 J_6) (Plot.app (legal_ieval_const r_5 J_6) (plot_id J_6)))))) (plot_proof λi=>x_5 (ieval r_5 i)))) (Plot.app (Plot.asLegal ‹Plot x_2› J_6) (Plot.app (legal_ieval_const r_2 J_6) (Plot.app (legal_ieval_const r_3 J_6) (Plot.app (legal_ieval_const r_4 J_6) (Plot.app (legal_ieval_const r_5 J_6) (plot_id J_6))))))) (plot_proof λi=>x_4 (ieval r_4 (ieval r_5 i))))) (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Obj.legal_powSwap J_6) (Plot.app (Plot.asLegal ‹Plot x› J_6) (Plot.app (legal_ieval_const r J_6) (Plot.app (legal_ieval_const r_1 J_6) (Plot.app (legal_ieval_const r_2 J_6) (Plot.app (legal_ieval_const r_3 J_6) (Plot.app (legal_ieval_const r_4 J_6) (Plot.app (legal_ieval_const r_5 J_6) (plot_id J_6))))))))) (Plot.app (Plot.asLegal ‹Plot x_2› J_6) (Plot.app (legal_ieval_const r_2 J_6) (Plot.app (legal_ieval_const r_3 J_6) (Plot.app (legal_ieval_const r_4 J_6) (Plot.app (legal_ieval_const r_5 J_6) (plot_id J_6))))))) (Plot.app (Plot.asLegal ‹Plot x_3› J_6) (Plot.app (legal_ieval_const r_3 J_6) (Plot.app (legal_ieval_const r_4 J_6) (Plot.app (legal_ieval_const r_5 J_6) (plot_id J_6)))))) (plot_proof λi=>x_4 (ieval r_4 (ieval r_5 i)))) (plot_proof λi=>x_5 (ieval r_5 i))))) (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Hom.legal_pow J_6) (Plot.app (Plot.asLegal ‹Plot x_1› J_6) (Plot.app (legal_ieval_const r_1 J_6) (Plot.app (legal_ieval_const r_2 J_6) (Plot.app (legal_ieval_const r_3 J_6) (Plot.app (legal_ieval_const r_4 J_6) (Plot.app (legal_ieval_const r_5 J_6) (plot_id J_6)))))))) (Plot.app (Plot.app (Plot.app (Obj.legal_pow J_6) (Plot.app (Plot.asLegal ‹Plot x› J_6) (Plot.app (legal_ieval_const r J_6) (Plot.app (legal_ieval_const r_1 J_6) (Plot.app (legal_ieval_const r_2 J_6) (Plot.app (legal_ieval_const r_3 J_6) (Plot.app (legal_ieval_const r_4 J_6) (Plot.app (legal_ieval_const r_5 J_6) (plot_id J_6))))))))) (Plot.app (Plot.asLegal ‹Plot x_2› J_6) (Plot.app (legal_ieval_const r_2 J_6) (Plot.app (legal_ieval_const r_3 J_6) (Plot.app (legal_ieval_const r_4 J_6) (Plot.app (legal_ieval_const r_5 J_6) (plot_id J_6))))))) (plot_proof λi=>x_4 (ieval r_4 (ieval r_5 i))))) ‹Plot x_6›) (Plot.app (Plot.asLegal ‹Plot x_3› J_6) (Plot.app (legal_ieval_const r_3 J_6) (Plot.app (legal_ieval_const r_4 J_6) (Plot.app (legal_ieval_const r_5 J_6) (plot_id J_6)))))) (plot_proof λi=>x_5 (ieval r_5 i)))
def fee (t:(HX.Hom Z (V.pow K))) (rate:z.G.R) (Y:(V.pow I).Sub):z.G.R :=
 charge m (probe (I:=I) t ⊥) - charge m (probe t Y) - rate*Y.dim
end
structure Request (m:Mill z) where
 V:m.C.Obj
 guards:NSA.Obj.{0}
 guardMap:guards->((HX.Hom V V))
 K:NSA.Obj.{0}
 [small:z.G.Small K]
 tests:NSA.Obj.{0}
 src:tests->m.C.Obj
 tube:∀ j,(HX.Hom (src j) (V.pow K))
 rate:tests->z.G.R
 target:tests->z.G.R
instance rinst50186780:rankInstanceType (@Request.small) := @Request.small
def spill {V:m.C.Obj} (f:(HX.Hom V V)) (Y:V.Sub):z.G.R:=(f.image Y).leak Y
lemma legal_spill:Legal (@spill z m):=by unfold spill;exact λI=>plot_fun λJ r x a=>plot_fun λJ_1 r x_1 a=>plot_fun λJ_2 r_1 x_2 a=>Plot.app (Plot.app (Plot.app (Obj.Sub.legal_leak J_2) (Plot.app (Plot.asLegal ‹Plot x› J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2))))) (Plot.app (Plot.app (Plot.app (Plot.app (Hom.legal_image J_2) (Plot.app (Plot.asLegal ‹Plot x› J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2))))) (Plot.app (Plot.asLegal ‹Plot x› J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2))))) (Plot.app (Plot.asLegal ‹Plot x_1› J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2)))) ‹Plot x_2›)) ‹Plot x_2›
namespace Request
variable (a:Request m) {I:NSA.Obj.{0}} [z.G.Small I]
abbrev price (j:a.tests) (Y:(a.V.pow I).Sub):z.G.R:=fee (a.tube j) (a.rate j) Y
def Sync (Y:(a.V.pow I).Sub):Prop :=
 zFR.Tiny (charge m Y).val ∧
 ∀ j:a.guards,zFR.Tiny (spill ((a.guardMap j).pow I) Y).val
def Good (f:(HX.Hom a.V a.V)):Prop :=
 Clean f ∧
 (∀ i,f.comp (a.guardMap i)=(a.guardMap i).comp f) ∧
 ∃ g:∀ j,(HX.Hom (a.src j) (a.src j)),Legal g /\ ∀ j,
  Clean (g j)/\(f.pow a.K).comp (a.tube j)=(a.tube j).comp (g j)
variable [Regime z]
abbrev total:=a.V.pow Big
structure Valid (r:Pool z):Prop where
 bareV:qas a.V
 dim_mod:qpC.Mod a.V.dim.val
 dim_visible:¬ qpC.Tiny a.V.dim.val
 guards_small:(EjS 18).Small a.guards
 columns_small:zef.Small a.K
 tests_small:qWe.Small a.tests
 exists_test:Nonempty a.tests
 legal_guard:Legal a.guardMap
 legal_src:Legal a.src
 legal_tube:Legal a.tube
 legal_rate:Legal a.rate
 legal_target:Legal a.target
 target_pos (j):0<a.target j
 target_mod (j):qpC.Mod (a.target j).val
 target_visible (j):¬ qpC.Tiny (a.target j).val
 rate_mod (j):zef.Mod (a.rate j).val
 epi (j):(a.tube j).Surjective
 bare_src (j):qas (a.src j)
 price_top (j) :
  a.price (I:=Big) j ⊤ <= (a.target j/1000)*a.total.dim
 price_mono (j) {Y Y':a.total.Sub} :
  a.Sync Y->a.Sync Y'→Y<=Y' →
  (AlmostLE qz5.v ((a.price j Y).val) ((a.price j Y').val))
 plain_V:Plain r a.V
 plain_den:∃ d:∀ j,r.Paint (a.src j).wire,
  Legal d /\ ∀ j,(d j).read m=(a.src j).den
 plain_guard:∃ d:a.guards -> r.Paint ((HX.Obj.prod a.V a.V)).wire,
  Legal d /\ ∀ i,(d i).read m=(a.guardMap i).graph.zone
 plain_tube:∃ d:∀ j,r.Paint ((HX.Obj.prod (a.src j) (a.V.pow a.K))).wire,
  Legal d /\ ∀ j,(d j).read m=(a.tube j).graph.zone
end Request
end OAI.NumberTheory.EllipticRank.Flux
end
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA.Pin21
namespace OAI.NumberTheory.EllipticRank.Casting.Performance
open OAI.NumberTheory.RankCircuits NSA Growth
open Gate Gems Arrow
variable (z:Performance)
def volume:(fixed ℝ):=(by refine (imB1 (adB1 start z.1) _).pick ?_;exact (λρ=>Shape.vol (Scenery.Stereo ρ.2.toScenery (Production.shard ρ.2))))
def width:(fixed ℝ):=(by refine (imB1 (adB1 start z.1) _).pick ?_;exact (λρ=>Dial.width ρ.2.dial))
def pad:(fixed ℕ):=(by refine (imB1 (adB1 start z.1) _).pick ?_;exact (λρ=>ρ.2.pad))
def N:(fixed ℝ):=(by refine (imB1 (adB1 start z.1) _).pick ?_;exact (λρ=>Nat.cast ρ.2.dial.N))
def s:(fixed ℝ):=(by refine (imB1 (adB1 start z.1) _).pick ?_;exact (λρ=>ρ.2.dial.s))
class Airy:Prop where
 live:z.G.Mod z.volume
lemma zMv:z.volume=z.pad*z.width:=by
 (refine (askSt (adB1 start z.p) _).use ?_;rintro ⟨_,P⟩);exact P.stage.vol _
lemma qbW :
  0<=z.N/\((Much z.G.v 1 z.N)):=by
 have:0<=z.N/\z.input.Gbig^10000<=z.N:=by
  (refine (askSt (adB1 start z.p) _).use ?_;rintro ⟨_,P⟩)
  exact ⟨by positivity,P.dial.G_N⟩
 obtain ⟨h,g,_⟩:=z.input.g_size
 have p:=lt_of_le_of_ne h g.nonzero.symm
 exact ⟨this.1,g.trans_grow (Grow.of_nonneg_le h
  ((le_self_pow₀ (g.le_one p) (show 10000≠0 by decide)).trans this.2))⟩
lemma zs2 :
  0<=z.s/\((Much z.G.v z.s 1)):=by
 have:0<z.s/\z.N<=z.s⁻¹:=by
  (refine (askSt (adB1 start z.p) _).use ?_;rintro ⟨_,P⟩)
  exact ⟨P.dial.s_pos,by (have l:=le_self_pow₀ (by linarith [P.dial.N_large]:(1:ℝ)<=P.dial.N) (by decide:10000≠0);have v:= ((l.trans P.dial.N_n).trans P.dial.n_H);exact v.trans ((le_self_pow₀ (by linarith [P.dial.N_large]) (by decide:10000≠0)).trans P.dial.H_s))⟩
 have p:=z.qbW.2.trans_grow (Grow.of_nonneg_le z.qbW.1 this.2)
 exact ⟨this.1.le,by simpa only [inv_inv] using p.invTiny⟩
def Pad:NSA.Obj.{0}:=(Pin21.obj (adB1 start z.p) (λ(ρ:(_:Unit)×Production)=>Scenery.Pad ρ.2.toScenery))
instance:Zero z.Pad:=⟨(by refine (imB1 (adB1 start z.1) _).pick ?_;exact (λρ => @OfNat.ofNat (Scenery.Pad ρ.2.toScenery) (nat_lit 0) (@Fin.instOfNat ρ.2.pad (((λhpb0=>Scenery.pad_pos hpb0.snd.toScenery):∀ (ρ:(_:PUnit.{1})×Production),NeZero ρ.2.pad) ρ) (nat_lit 0))))⟩
lemma card_pad:hcard z.Pad=z.pad:=by
 (refine (askSt (adB1 start z.p) _).use ?_;rintro ⟨_,cap0⟩);simp [Scenery.Pad]
instance:HFinite z.Pad:=by (refine (askSt (adB1 start z.p) _).use ?_;rintro ⟨_,cap0⟩);exact inferInstance
variable [z.Airy]
lemma quS :
   1<=(z.pad:(fixed ℝ))/\1<=z.width/\z.volume=z.pad*z.width/\z.G.Mod z.volume :=
 ⟨by (refine (askSt (adB1 start z.p) _).use ?_;rintro ⟨_,P⟩);exact P.stage.ratio_ge,
  by (refine (askSt (adB1 start z.p) _).use ?_;rintro ⟨_,P⟩);exact P.dial.width_ge,z.zMv,Airy.live⟩
instance:z.G.Small z.Pad where
 finite:=inferInstance
 mod:=by
  rw [card_pad]
  have a:=z.quS
  exact Scale.Mod.of_between a.2.2.2 (zero_le_one.trans a.1)
   ((le_mul_of_one_le_right (zero_le_one.trans a.1) a.2.1).trans a.2.2.1.ge)
lemma qW6:z.G.Mod (z.pad:Hy ℝ):=by
 rw [← z.card_pad];exact Scale.Small.mod
lemma qW7:z.G.Mod z.width:=by
 have a:=z.quS
 exact Scale.Mod.of_between a.2.2.2 (zero_le_one.trans a.2.1)
  ((le_mul_of_one_le_left (zero_le_one.trans a.2.1) a.1).trans a.2.2.1.ge)
abbrev padWire:z.input.Reg :=
 ⟨(by refine (imB1 (adB1 start z.1) _).pick ?_;exact (λρ=>Scenery.Stereo ρ.2.toScenery (Production.shard ρ.2))),by
   unfold FQ.Input.Active
   convert z.quS.2.2.2 using 1
   (refine (askSt (adB1 start z.p) _).use ?_;rintro ⟨_,cap0⟩);rfl⟩
abbrev rawWire:z.input.Reg :=
 ⟨(by refine (imB1 (adB1 start z.1) _).pick ?_;exact (λρ=>Scenery.Raw ρ.2.toScenery (Production.shard ρ.2))),by
   unfold FQ.Input.Active
   convert z.qW7 using 1
   (refine (askSt (adB1 start z.p) _).use ?_;rintro ⟨_,P⟩);exact P.raw_vol _⟩
lemma zb5:z.input.sz z.padWire=z.volume:=by (refine (askSt (adB1 start z.p) _).use ?_;rintro ⟨_,cap0⟩);rfl
open HX
def Lane:NSA.Obj.{0}:=(Pin21.obj (adB1 start z.p) (λ(ρ:(_:Unit)×Production)=>(Scenery.stage ρ.2.toScenery).D->(Scenery.stage ρ.2.toScenery).D->ℤ))
def Beam:NSA.Obj.{0}:=(Pin21.obj (adB1 start z.p) (λ(ρ:(_:Unit)×Production)=>Scenery.Beam ρ.2.toScenery))
def lane (a:z.Lane):z.input.sig.Arr z.padWire z.padWire :=
 (by refine (imB1 (adB1 (adB1 start z.1) a) _).pick ?_;exact (λρ=>Stage.laneMul (Scenery.stage ρ.1.2.toScenery) (Production.shard ρ.1.2) ρ.2))
def strut (M:z.Beam):z.input.sig.Arr z.rawWire z.rawWire :=
 (by refine (imB1 (adB1 (adB1 start z.1) M) _).pick ?_;exact (λρ=>Scenery.strut ρ.1.2.toScenery (Production.shard ρ.1.2) ρ.2))
def pick (j:z.Pad):z.input.sig.Arr z.padWire z.rawWire :=
 (by refine (imB1 (adB1 (adB1 start z.1) j) _).pick ?_;exact (λρ=>Scenery.pick ρ.1.2.toScenery (Production.shard ρ.1.2) ρ.2))
def poke (j:z.Pad):z.input.sig.Arr z.rawWire z.padWire :=
 (by refine (imB1 (adB1 (adB1 start z.1) j) _).pick ?_;exact (λρ=>Scenery.poke ρ.1.2.toScenery (Production.shard ρ.1.2) ρ.2))
lemma pick_poke (j) :
  (z.pick j).comp (z.poke j)=Knobs.id _:=by
 (refine (askWire (adB1 (adB1 start z.p) j) _).use ?_;rintro ⟨⟨_,P⟩,j⟩);exact P.pick_poke ..
set_option maxHeartbeats 365000 in
lemma qje (j k M) :
  ∃ a,z.lane a=(z.poke j).comp ((z.strut M).comp (z.pick k)):=by
 (refine (askSt (adB1 (adB1 (adB1 (adB1 start z.p) j) k) M) _).use ?_;rintro ⟨⟨⟨⟨_,P⟩,j⟩,k⟩,M⟩);exact ⟨_,P.block_eq ..⟩
set_option maxHeartbeats 365000 in
lemma zjN (j k) :
  ∃ a,z.lane a=(z.poke j).comp (z.pick k):=by
 (refine (askSt (adB1 (adB1 (adB1 start z.p) j) k) _).use ?_;rintro ⟨⟨⟨_,P⟩,j⟩,k⟩);classical
 have h:=P.block_eq P.shard j k 1
 rw [P.strut_one,LinearMap.id_comp] at h
 exact ⟨_,h⟩
end Performance
namespace Production
open OAI.NumberTheory.RankCircuits NSA Growth
open Gate Gems Arrow
variable (P:Production)
abbrev db (w:Oracle.World):=P.script.lyr P.shard (P.reader.table w)
lemma voice {w} (hw:P.frame.Good w) :
  P.script.Voice P.shard (P.reader.table w) :=
 (Cast.unwrap (m:=P.cast.meets) hw).2
lemma zaz (w x) :
  (P.db w).rate x<=P.frame.rate (.key (.mark x))+(P.dial.I.M:ℝ)⁻¹ :=
 sub_le_iff_le_add'.mp <| (abs_le.mp ((P.reader.blanket w).fresh (.key (.mark x)))).2
set_option maxHeartbeats 495000 in
lemma zau (w x y a b c d) (L:Lyric (P.stage.S P.shard)) :
  P.frame.feeMap (P.script.chorus P.shard x y a b c d) L.chord w =
   L.ent (P.db w) (Lyric.Col.tuple x y a b c d) :=
 P.script.chorus_ent P.shard (P.reader.blanket w).toInvariant L x y a b c d
lemma zay (w u s) :
  let n:=P.script.note P.shard (.mask (some u))
  P.frame.feeMap (n.prod n) (P.script.gong P.shard s) w =
   P.script.PlainSum P.shard (P.reader.table w) u s :=
 P.script.gong_ent _ (P.reader.blanket w).toInvariant u s
end OAI.NumberTheory.EllipticRank.Casting.Production
open OAI.NumberTheory.RankCircuits.Growth
namespace OAI.NumberTheory.EllipticRank.Casting.Performance
open OAI.NumberTheory.RankCircuits NSA Growth
open Gate Gems Arrow
variable (z:Performance)
open HX
def env:(fixed Housing.Env):=(by refine (imB1 (adB1 start z.1) _).pick ?_;exact (λρ=>ρ.2.dial.toEnv))
def stock:Housing.Stencil.Stocks z.env:=(by refine (imB1 (adB1 start z.1) _).pick ?_;exact (λρ=>ρ.2.stock))
def Table:=Housing.Stencil.Tables z.env z.stock
def Scalar:=Housing.Stencil.Scalars z.env z.stock
def Valid (a:z.Table):=Housing.Stencil.Valid z.env z.stock a
def Admits (a:z.Scalar):=Housing.Stencil.Admits z.env z.stock a
def Ready (tol:(fixed ℝ)) (a:z.Table) :=
 Housing.Stencil.ReadyAt z.env z.stock tol a
lemma znS {tol a} (h:z.Ready tol a):z.Valid a:=by
 (revert h;refine (askSt (adB1 (adB1 (adB1 start z.p) tol) a) _).use ?_;rintro ⟨⟨⟨_,cap0⟩,tol⟩,a⟩ h);exact h.gate
def U:NSA.Obj.{0}:=(Pin21.obj (adB1 start z.p) (λ(ρ:(_:Unit)×Production)=>ρ.2.U))
def Mark:NSA.Obj.{0}:=(Pin21.obj (adB1 start z.p) (λ(ρ:(_:Unit)×Production)=>Script.Mark (Program.script ρ.2.toProgram)))
def full:z.Mark:=(by refine (imB1 (adB1 start z.1) _).pick ?_;exact (λρ=>Script.Mark.mask none))
def mask (u:z.U):z.Mark:=(by refine (imB1 (adB1 (adB1 start z.1) u) _).pick ?_;exact (λρ=>Script.Mark.mask (some ρ.2)))
def gate (a:z.Table):z.Mark:=(by refine (imB1 (adB1 (adB1 start z.1) a) _).pick ?_;exact (λρ=>Script.Mark.gate ρ.2))
def rate (x:z.Mark):(fixed ℝ):=(by refine (imB1 (adB1 (adB1 start z.1) x) _).pick ?_;exact (λρ=>(Production.frame ρ.1.2).rate (Catalog.Slot.key (Script.Key.mark ρ.2))))
def cost (x:z.Mark):(fixed ℝ):=(by refine (imB1 (adB1 (adB1 start z.1) x) _).pick ?_;exact (λρ=>(Production.frame ρ.1.2).cost (Catalog.Slot.key (Script.Key.mark ρ.2))))
lemma zlQ (a):z.rate (z.gate a)=z.volume:=by
 (refine (askWire (adB1 (adB1 start z.p) a) _).use ?_;rintro ⟨⟨_,P⟩,a⟩);exact P.cast.quality.gate_rate _
lemma cost_gate (a):z.cost (z.gate a)=0:=by (refine (askWire (adB1 (adB1 start z.p) a) _).use ?_;rintro ⟨⟨_,P⟩,a⟩);exact P.cast.quality.gate_cost _
lemma zlP:z.rate z.full=z.volume+z.volume:=by
 (refine (askSt (adB1 start z.p) _).use ?_;rintro ⟨_,P⟩)
 exact P.cast.quality.fresh_rate.trans (Shape.vol_prod ..)
lemma cost_full:z.cost z.full=0:=by (refine (askSt (adB1 start z.p) _).use ?_;rintro ⟨_,P⟩);exact P.cast.quality.fresh_cost
def Limit (u:z.U) (b:(fixed ℝ)) :=
 by refine pred (adB1 (adB1 (adB1 start z.1) u) b) ?_;exact (λρ=>Theater.Limit (Program.script ρ.1.1.2.toProgram).toTheater (Production.shard ρ.1.1.2) ((Program.script ρ.1.1.2.toProgram).item ρ.1.2) ρ.2)
def Sharp (u:z.U) :=
 ∃ b,z.Limit u b/\(AlmostLE z.G.v b (z.rate (z.mask u)))
variable [z.Airy]
def slot (s:z.Scalar):z.input.sig.Arr z.padWire z.padWire :=
 (by refine (imB1 (adB1 (adB1 start z.1) s) _).pick ?_;exact (λρ=>Stage.slotMul (Scenery.stage ρ.1.2.toScenery) (Production.shard ρ.1.2) ρ.2))
abbrev zcm:=z.input.pair z.padWire z.padWire
def note (x:z.Mark):z.input.Ore z.zcm :=
 (by refine (imB1 (adB1 (adB1 start z.1) x) _).pick ?_;exact (λρ=>Script.note (Program.script ρ.1.2.toProgram) (Production.shard ρ.1.2) ρ.2))
lemma qAL (x):z.input.Fine (z.note x):=by
 have:z.input.countOre (z.note x)=1:=by
  (refine (askWire (adB1 (adB1 start z.p) x) _).use ?_;rintro ⟨⟨_,P⟩,x⟩);simp [Script.note,Bundle.single,SlotList.ofFamily,SlotList.single,SlotList.size]
 unfold FQ.Input.Fine
 rw [this]
 exact z.G.mod_one
lemma qZo (x):z.input.normOre (z.note x)=z.rate x:=by
 (refine (askWire (adB1 (adB1 start z.p) x) _).use ?_;rintro ⟨⟨_,P⟩,x⟩);simp [FQ.Frame.normOre,Bundle.single,SlotList.total,SlotList.ofFamily,SlotList.single]
lemma qAe (x):z.input.feeOre (z.note x)=z.cost x:=by
 (refine (askWire (adB1 (adB1 start z.p) x) _).use ?_;rintro ⟨⟨_,P⟩,x⟩);simp [FQ.Frame.feeOre,Bundle.single,SlotList.total,SlotList.ofFamily,SlotList.single]
end OAI.NumberTheory.EllipticRank.Casting.Performance
end
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA.Pin21
namespace OAI.NumberTheory.EllipticRank.FQ.Input
open OAI.NumberTheory.RankCircuits NSA Growth
open Gate Gems Arrow
open HX Obj
variable (z:Input) {C:HX z.G z.sig} {V:C.Obj}
def qba (a:z.Reg):NSA.Obj.{0}:=(obj (adB1 (adB1 start z.2) a.1) (λρ=>Lyric ρ.2))
def tune (L:Chime V):z.qba V.wire :=
 (by refine (imB1 (adB1 (adB1 (adB1 (adB1 (adB1 (adB1 (adB1 (adB1 (adB1 (adB1 (adB1 start z.2) V.wire.1) L.1) L.2) L.3) L.4) L.5) L.6) L.7) L.8) L.9) _).pick ?_;exact (λρ=>{ ua:=ρ.1.1.1.1.1.1.1.1.2,ub:=ρ.1.1.1.1.1.1.1.2,uc:=ρ.1.1.1.1.1.1.2,ac:=ρ.1.1.1.1.1.2,x:=ρ.1.1.1.1.2,a:=ρ.1.1.1.2,b:=ρ.1.1.2,c:=ρ.1.2,d:=ρ.2 }))
abbrev choir (a) :=
 let d:=z.pair a a
 let r:=z.pair d d
 z.pair r (z.pair r r)
abbrev bell (a) :=
 let d:=z.pair a a
 z.pair (z.pair d d) d
def chord {a} (l:z.qba a):z.Map (z.choir a) (z.bell a):=(by refine (imB1 (adB1 (adB1 (adB1 start z.2) a.1) l) _).pick ?_;exact (λρ=>Lyric.chord ρ.2))
open NSA.ShelfModel NSA.Tiny in
set_option maxHeartbeats 785000 in
lemma tune_chord (L:Chime V) :
  L.matrix=z.chord (z.tune L):=by
 let C:=(adB1 (adB1 (adB1 (adB1 (adB1 (adB1 (adB1 (adB1 (adB1 (adB1 (adB1 start z.f) V.wire.val) L.ua) L.ub) L.uc) L.ac) L.x) L.a) L.b) L.c) L.d)
 obtain ⟨j,W,w⟩:=C.ok
 suffices H:∀ {F:Sample->Frame} {S:∀ i,Shape (F i).g}
   {mua:∀ i,((S i).prod (S i)).Hom (S i)} {mub:∀ i,((S i).prod (S i)).Hom (S i)} {muc:∀ i,((S i).prod (S i)).Hom (S i)} {mac:∀ i,(S i).Hom (S i)} {mx:∀ i,((S i).prod (S i)).Hom ((S i).prod (S i))} {ma:∀ i,(S i).Hom ((S i).prod (S i))} {mb:∀ i,(S i).Hom ((S i).prod (S i))} {mc:∀ i,(S i).Hom ((S i).prod (S i))} {md:∀ i,(S i).Hom ((S i).prod (S i))},
   NSA.Rep j z.f F->NSA.Rep j V.wire.val S →
   NSA.Rep j L.ua mua →
   NSA.Rep j L.ub mub →
   NSA.Rep j L.uc muc →
   NSA.Rep j L.ac mac →
   NSA.Rep j L.x mx →
   NSA.Rep j L.a ma →
   NSA.Rep j L.b mb →
   NSA.Rep j L.c mc →
   NSA.Rep j L.d md →
   L.matrix=z.chord (z.tune L) by
  exact H w.1.1.1.1.1.1.1.1.1.1.2 w.1.1.1.1.1.1.1.1.1.2 w.1.1.1.1.1.1.1.1.2 w.1.1.1.1.1.1.1.2 w.1.1.1.1.1.1.2 w.1.1.1.1.1.2 w.1.1.1.1.2 w.1.1.1.2 w.1.1.2 w.1.2 w.2
 intro F S mua mub muc mac mx ma mb mc md hf h0 hua hub huc hac hx ha hb hc hd
 let L0:∀ i,Lyric (S i):=λi=>⟨mua i,mub i,muc i,mac i,mx i,ma i,mb i,mc i,md i⟩
 let V0:=V.wire
 let S0:=S
 let V1:=z.pair V0 V0
 let S1:=λi=>(S0 i).prod (S0 i)
 have h1:NSA.Rep j V1.val S1:=(zr (zm (zm (zm zk hf) h0) h0))
 let V2:=z.pair V1 V1
 let S2:=λi=>(S1 i).prod (S1 i)
 have h2:NSA.Rep j V2.val S2:=(zr (zm (zm (zm zk hf) h1) h1))
 let V3:=z.pair V2 V2
 let S3:=λi=>(S2 i).prod (S2 i)
 have h3:NSA.Rep j V3.val S3:=(zr (zm (zm (zm zk hf) h2) h2))
 let V4:=z.pair V2 V3
 let S4:=λi=>(S2 i).prod (S3 i)
 have h4:NSA.Rep j V4.val S4:=(zr (zm (zm (zm zk hf) h2) h3))
 let V5:=z.pair V2 V1
 let S5:=λi=>(S2 i).prod (S1 i)
 have h5:NSA.Rep j V5.val S5:=(zr (zm (zm (zm zk hf) h2) h1))
 have hL:NSA.Rep j (z.tune L) L0:=(zr (zm (zm (zm (zm (zm (zm (zm (zm (zm (zm (zm zk hf) h0) hua) hub) huc) hac) hx) ha) hb) hc) hd))
 have ht:NSA.Rep j (z.chord (z.tune L)) (λi=>(L0 i).chord):=by
  refine zr (Γ:=((ρ:(ρ:(_:Unit)×Frame)×Shape ρ.2.g)×Lyric ρ.2))
   (s:=λi=>⟨⟨⟨(),F i⟩,S i⟩,L0 i⟩) ?_
  exact zm (zm (zm zk hf) h0) hL
 let vk1:=(@Knobs.fst z.knobs V2 V3)
 let ok1:=λi=>(LinearMap.fst (F i).g.𝕜 (S2 i).Sig (S3 i).Sig)
 have k1:NSA.Rep j vk1 ok1:=(zr (zm (zm (zm zk hf) h2) h3))
 let vk2:=(@Knobs.snd z.knobs V2 V3)
 let ok2:=λi=>(LinearMap.snd (F i).g.𝕜 (S2 i).Sig (S3 i).Sig)
 have k2:NSA.Rep j vk2 ok2:=(zr (zm (zm (zm zk hf) h2) h3))
 let vk3:=(@Knobs.fst z.knobs V1 V1)
 let ok3:=λi=>(LinearMap.fst (F i).g.𝕜 (S1 i).Sig (S1 i).Sig)
 have k3:NSA.Rep j vk3 ok3:=(zr (zm (zm (zm zk hf) h1) h1))
 let vk4:=(@Knobs.snd z.knobs V1 V1)
 let ok4:=λi=>(LinearMap.snd (F i).g.𝕜 (S1 i).Sig (S1 i).Sig)
 have k4:NSA.Rep j vk4 ok4:=(zr (zm (zm (zm zk hf) h1) h1))
 let vk5:=(@Knobs.Arr.comp z.knobs _ _ _ vk3 vk1)
 let ok5:=λi=>((ok3 i).comp (ok1 i))
 have k5:NSA.Rep j vk5 ok5:=by
  refine zr (Γ:=((ρ:(ρ:(ρ:(ρ:(ρ:(_:PUnit.{1})×Frame)×Shape ρ.2.g)×Shape ρ.1.2.g)×Shape ρ.1.1.2.g)×ρ.1.2.Hom ρ.2)×ρ.1.1.1.2.Hom ρ.1.1.2)) (s:=λi=>⟨⟨⟨⟨⟨⟨(),F i⟩,S4 i⟩,S2 i⟩,S1 i⟩,ok3 i⟩,ok1 i⟩) ?_
  exact (zm (zm (zm (zm (zm (zm zk hf) h4) h2) h1) k3) k1)
 let vk6:=(@Knobs.Arr.comp z.knobs _ _ _ vk4 vk1)
 let ok6:=λi=>((ok4 i).comp (ok1 i))
 have k6:NSA.Rep j vk6 ok6:=by
  refine zr (Γ:=((ρ:(ρ:(ρ:(ρ:(ρ:(_:PUnit.{1})×Frame)×Shape ρ.2.g)×Shape ρ.1.2.g)×Shape ρ.1.1.2.g)×ρ.1.2.Hom ρ.2)×ρ.1.1.1.2.Hom ρ.1.1.2)) (s:=λi=>⟨⟨⟨⟨⟨⟨(),F i⟩,S4 i⟩,S2 i⟩,S1 i⟩,ok4 i⟩,ok1 i⟩) ?_
  exact (zm (zm (zm (zm (zm (zm zk hf) h4) h2) h1) k4) k1)
 let vk7:=(@Knobs.fst z.knobs V2 V2)
 let ok7:=λi=>(LinearMap.fst (F i).g.𝕜 (S2 i).Sig (S2 i).Sig)
 have k7:NSA.Rep j vk7 ok7:=(zr (zm (zm (zm zk hf) h2) h2))
 let vk8:=(@Knobs.Arr.comp z.knobs _ _ _ vk7 vk2)
 let ok8:=λi=>((ok7 i).comp (ok2 i))
 have k8:NSA.Rep j vk8 ok8:=by
  refine zr (Γ:=((ρ:(ρ:(ρ:(ρ:(ρ:(_:PUnit.{1})×Frame)×Shape ρ.2.g)×Shape ρ.1.2.g)×Shape ρ.1.1.2.g)×ρ.1.2.Hom ρ.2)×ρ.1.1.1.2.Hom ρ.1.1.2)) (s:=λi=>⟨⟨⟨⟨⟨⟨(),F i⟩,S4 i⟩,S3 i⟩,S2 i⟩,ok7 i⟩,ok2 i⟩) ?_
  exact (zm (zm (zm (zm (zm (zm zk hf) h4) h3) h2) k7) k2)
 let vk9:=(@Knobs.snd z.knobs V2 V2)
 let ok9:=λi=>(LinearMap.snd (F i).g.𝕜 (S2 i).Sig (S2 i).Sig)
 have k9:NSA.Rep j vk9 ok9:=(zr (zm (zm (zm zk hf) h2) h2))
 let vk10:=(@Knobs.Arr.comp z.knobs _ _ _ vk9 vk2)
 let ok10:=λi=>((ok9 i).comp (ok2 i))
 have k10:NSA.Rep j vk10 ok10:=by
  refine zr (Γ:=((ρ:(ρ:(ρ:(ρ:(ρ:(_:PUnit.{1})×Frame)×Shape ρ.2.g)×Shape ρ.1.2.g)×Shape ρ.1.1.2.g)×ρ.1.2.Hom ρ.2)×ρ.1.1.1.2.Hom ρ.1.1.2)) (s:=λi=>⟨⟨⟨⟨⟨⟨(),F i⟩,S4 i⟩,S3 i⟩,S2 i⟩,ok9 i⟩,ok2 i⟩) ?_
  exact (zm (zm (zm (zm (zm (zm zk hf) h4) h3) h2) k9) k2)
 let vk11:=(@Knobs.Arr.comp z.knobs _ _ _ vk3 vk8)
 let ok11:=λi=>((ok3 i).comp (ok8 i))
 have k11:NSA.Rep j vk11 ok11:=by
  refine zr (Γ:=((ρ:(ρ:(ρ:(ρ:(ρ:(_:PUnit.{1})×Frame)×Shape ρ.2.g)×Shape ρ.1.2.g)×Shape ρ.1.1.2.g)×ρ.1.2.Hom ρ.2)×ρ.1.1.1.2.Hom ρ.1.1.2)) (s:=λi=>⟨⟨⟨⟨⟨⟨(),F i⟩,S4 i⟩,S2 i⟩,S1 i⟩,ok3 i⟩,ok8 i⟩) ?_
  exact (zm (zm (zm (zm (zm (zm zk hf) h4) h2) h1) k3) k8)
 let vk12:=(@Knobs.Arr.comp z.knobs _ _ _ vk4 vk8)
 let ok12:=λi=>((ok4 i).comp (ok8 i))
 have k12:NSA.Rep j vk12 ok12:=by
  refine zr (Γ:=((ρ:(ρ:(ρ:(ρ:(ρ:(_:PUnit.{1})×Frame)×Shape ρ.2.g)×Shape ρ.1.2.g)×Shape ρ.1.1.2.g)×ρ.1.2.Hom ρ.2)×ρ.1.1.1.2.Hom ρ.1.1.2)) (s:=λi=>⟨⟨⟨⟨⟨⟨(),F i⟩,S4 i⟩,S2 i⟩,S1 i⟩,ok4 i⟩,ok8 i⟩) ?_
  exact (zm (zm (zm (zm (zm (zm zk hf) h4) h2) h1) k4) k8)
 let vk13:=(@Knobs.Arr.comp z.knobs _ _ _ vk3 vk10)
 let ok13:=λi=>((ok3 i).comp (ok10 i))
 have k13:NSA.Rep j vk13 ok13:=by
  refine zr (Γ:=((ρ:(ρ:(ρ:(ρ:(ρ:(_:PUnit.{1})×Frame)×Shape ρ.2.g)×Shape ρ.1.2.g)×Shape ρ.1.1.2.g)×ρ.1.2.Hom ρ.2)×ρ.1.1.1.2.Hom ρ.1.1.2)) (s:=λi=>⟨⟨⟨⟨⟨⟨(),F i⟩,S4 i⟩,S2 i⟩,S1 i⟩,ok3 i⟩,ok10 i⟩) ?_
  exact (zm (zm (zm (zm (zm (zm zk hf) h4) h2) h1) k3) k10)
 let vk14:=(@Knobs.Arr.comp z.knobs _ _ _ vk4 vk10)
 let ok14:=λi=>((ok4 i).comp (ok10 i))
 have k14:NSA.Rep j vk14 ok14:=by
  refine zr (Γ:=((ρ:(ρ:(ρ:(ρ:(ρ:(_:PUnit.{1})×Frame)×Shape ρ.2.g)×Shape ρ.1.2.g)×Shape ρ.1.1.2.g)×ρ.1.2.Hom ρ.2)×ρ.1.1.1.2.Hom ρ.1.1.2)) (s:=λi=>⟨⟨⟨⟨⟨⟨(),F i⟩,S4 i⟩,S2 i⟩,S1 i⟩,ok4 i⟩,ok10 i⟩) ?_
  exact (zm (zm (zm (zm (zm (zm zk hf) h4) h2) h1) k4) k10)
 let vk15:=(@Knobs.fst z.knobs V0 V0)
 let ok15:=λi=>(LinearMap.fst (F i).g.𝕜 (S0 i).Sig (S0 i).Sig)
 have k15:NSA.Rep j vk15 ok15:=(zr (zm (zm (zm zk hf) h0) h0))
 let vk16:=(@Knobs.snd z.knobs V0 V0)
 let ok16:=λi=>(LinearMap.snd (F i).g.𝕜 (S0 i).Sig (S0 i).Sig)
 have k16:NSA.Rep j vk16 ok16:=(zr (zm (zm (zm zk hf) h0) h0))
 let vk17:=(@Knobs.Arr.comp z.knobs _ _ _ vk15 vk11)
 let ok17:=λi=>((ok15 i).comp (ok11 i))
 have k17:NSA.Rep j vk17 ok17:=by
  refine zr (Γ:=((ρ:(ρ:(ρ:(ρ:(ρ:(_:PUnit.{1})×Frame)×Shape ρ.2.g)×Shape ρ.1.2.g)×Shape ρ.1.1.2.g)×ρ.1.2.Hom ρ.2)×ρ.1.1.1.2.Hom ρ.1.1.2)) (s:=λi=>⟨⟨⟨⟨⟨⟨(),F i⟩,S4 i⟩,S1 i⟩,S0 i⟩,ok15 i⟩,ok11 i⟩) ?_
  exact (zm (zm (zm (zm (zm (zm zk hf) h4) h1) h0) k15) k11)
 let vk18:=(@Knobs.Arr.comp z.knobs _ _ _ vk15 vk12)
 let ok18:=λi=>((ok15 i).comp (ok12 i))
 have k18:NSA.Rep j vk18 ok18:=by
  refine zr (Γ:=((ρ:(ρ:(ρ:(ρ:(ρ:(_:PUnit.{1})×Frame)×Shape ρ.2.g)×Shape ρ.1.2.g)×Shape ρ.1.1.2.g)×ρ.1.2.Hom ρ.2)×ρ.1.1.1.2.Hom ρ.1.1.2)) (s:=λi=>⟨⟨⟨⟨⟨⟨(),F i⟩,S4 i⟩,S1 i⟩,S0 i⟩,ok15 i⟩,ok12 i⟩) ?_
  exact (zm (zm (zm (zm (zm (zm zk hf) h4) h1) h0) k15) k12)
 let vk19:=(@Knobs.Arr.comp z.knobs _ _ _ vk15 vk13)
 let ok19:=λi=>((ok15 i).comp (ok13 i))
 have k19:NSA.Rep j vk19 ok19:=by
  refine zr (Γ:=((ρ:(ρ:(ρ:(ρ:(ρ:(_:PUnit.{1})×Frame)×Shape ρ.2.g)×Shape ρ.1.2.g)×Shape ρ.1.1.2.g)×ρ.1.2.Hom ρ.2)×ρ.1.1.1.2.Hom ρ.1.1.2)) (s:=λi=>⟨⟨⟨⟨⟨⟨(),F i⟩,S4 i⟩,S1 i⟩,S0 i⟩,ok15 i⟩,ok13 i⟩) ?_
  exact (zm (zm (zm (zm (zm (zm zk hf) h4) h1) h0) k15) k13)
 let vk20:=(@Knobs.Arr.comp z.knobs _ _ _ vk15 vk14)
 let ok20:=λi=>((ok15 i).comp (ok14 i))
 have k20:NSA.Rep j vk20 ok20:=by
  refine zr (Γ:=((ρ:(ρ:(ρ:(ρ:(ρ:(_:PUnit.{1})×Frame)×Shape ρ.2.g)×Shape ρ.1.2.g)×Shape ρ.1.1.2.g)×ρ.1.2.Hom ρ.2)×ρ.1.1.1.2.Hom ρ.1.1.2)) (s:=λi=>⟨⟨⟨⟨⟨⟨(),F i⟩,S4 i⟩,S1 i⟩,S0 i⟩,ok15 i⟩,ok14 i⟩) ?_
  exact (zm (zm (zm (zm (zm (zm zk hf) h4) h1) h0) k15) k14)
 let vk21:=(@Knobs.Arr.comp z.knobs _ _ _ vk16 vk11)
 let ok21:=λi=>((ok16 i).comp (ok11 i))
 have k21:NSA.Rep j vk21 ok21:=by
  refine zr (Γ:=((ρ:(ρ:(ρ:(ρ:(ρ:(_:PUnit.{1})×Frame)×Shape ρ.2.g)×Shape ρ.1.2.g)×Shape ρ.1.1.2.g)×ρ.1.2.Hom ρ.2)×ρ.1.1.1.2.Hom ρ.1.1.2)) (s:=λi=>⟨⟨⟨⟨⟨⟨(),F i⟩,S4 i⟩,S1 i⟩,S0 i⟩,ok16 i⟩,ok11 i⟩) ?_
  exact (zm (zm (zm (zm (zm (zm zk hf) h4) h1) h0) k16) k11)
 let vk22:=(@Knobs.Arr.comp z.knobs _ _ _ vk16 vk12)
 let ok22:=λi=>((ok16 i).comp (ok12 i))
 have k22:NSA.Rep j vk22 ok22:=by
  refine zr (Γ:=((ρ:(ρ:(ρ:(ρ:(ρ:(_:PUnit.{1})×Frame)×Shape ρ.2.g)×Shape ρ.1.2.g)×Shape ρ.1.1.2.g)×ρ.1.2.Hom ρ.2)×ρ.1.1.1.2.Hom ρ.1.1.2)) (s:=λi=>⟨⟨⟨⟨⟨⟨(),F i⟩,S4 i⟩,S1 i⟩,S0 i⟩,ok16 i⟩,ok12 i⟩) ?_
  exact (zm (zm (zm (zm (zm (zm zk hf) h4) h1) h0) k16) k12)
 let vk23:=(@Knobs.Arr.comp z.knobs _ _ _ vk16 vk13)
 let ok23:=λi=>((ok16 i).comp (ok13 i))
 have k23:NSA.Rep j vk23 ok23:=by
  refine zr (Γ:=((ρ:(ρ:(ρ:(ρ:(ρ:(_:PUnit.{1})×Frame)×Shape ρ.2.g)×Shape ρ.1.2.g)×Shape ρ.1.1.2.g)×ρ.1.2.Hom ρ.2)×ρ.1.1.1.2.Hom ρ.1.1.2)) (s:=λi=>⟨⟨⟨⟨⟨⟨(),F i⟩,S4 i⟩,S1 i⟩,S0 i⟩,ok16 i⟩,ok13 i⟩) ?_
  exact (zm (zm (zm (zm (zm (zm zk hf) h4) h1) h0) k16) k13)
 let vk24:=(@Knobs.Arr.comp z.knobs _ _ _ vk16 vk14)
 let ok24:=λi=>((ok16 i).comp (ok14 i))
 have k24:NSA.Rep j vk24 ok24:=by
  refine zr (Γ:=((ρ:(ρ:(ρ:(ρ:(ρ:(_:PUnit.{1})×Frame)×Shape ρ.2.g)×Shape ρ.1.2.g)×Shape ρ.1.1.2.g)×ρ.1.2.Hom ρ.2)×ρ.1.1.1.2.Hom ρ.1.1.2)) (s:=λi=>⟨⟨⟨⟨⟨⟨(),F i⟩,S4 i⟩,S1 i⟩,S0 i⟩,ok16 i⟩,ok14 i⟩) ?_
  exact (zm (zm (zm (zm (zm (zm zk hf) h4) h1) h0) k16) k14)
 let vk25:=(@Knobs.Arr.comp z.knobs _ _ _ L.ua vk5)
 let ok25:=λi=>((L0 i).ua.comp (ok5 i))
 have k25:NSA.Rep j vk25 ok25:=by
  refine zr (Γ:=((ρ:(ρ:(ρ:(ρ:(ρ:(_:PUnit.{1})×Frame)×Shape ρ.2.g)×Shape ρ.1.2.g)×Shape ρ.1.1.2.g)×ρ.1.2.Hom ρ.2)×ρ.1.1.1.2.Hom ρ.1.1.2)) (s:=λi=>⟨⟨⟨⟨⟨⟨(),F i⟩,S4 i⟩,S1 i⟩,S0 i⟩,mua i⟩,ok5 i⟩) ?_
  exact (zm (zm (zm (zm (zm (zm zk hf) h4) h1) h0) hua) k5)
 let vk26:=(vk17 - vk25)
 let ok26:=λi=>((ok17 i) - (ok25 i))
 have k26:NSA.Rep j vk26 ok26:=by
  refine zr (Γ:=((ρ:(ρ:(ρ:(ρ:(_:PUnit.{1})×Frame)×Shape ρ.2.g)×Shape ρ.1.2.g)×ρ.1.2.Hom ρ.2)×ρ.1.1.2.Hom ρ.1.2)) (s:=λi=>⟨⟨⟨⟨⟨(),F i⟩,S4 i⟩,S0 i⟩,ok17 i⟩,ok25 i⟩) ?_
  exact (zm (zm (zm (zm (zm zk hf) h4) h0) k17) k25)
 let vk27:=(@Knobs.Arr.comp z.knobs _ _ _ L.ub vk5)
 let ok27:=λi=>((L0 i).ub.comp (ok5 i))
 have k27:NSA.Rep j vk27 ok27:=by
  refine zr (Γ:=((ρ:(ρ:(ρ:(ρ:(ρ:(_:PUnit.{1})×Frame)×Shape ρ.2.g)×Shape ρ.1.2.g)×Shape ρ.1.1.2.g)×ρ.1.2.Hom ρ.2)×ρ.1.1.1.2.Hom ρ.1.1.2)) (s:=λi=>⟨⟨⟨⟨⟨⟨(),F i⟩,S4 i⟩,S1 i⟩,S0 i⟩,mub i⟩,ok5 i⟩) ?_
  exact (zm (zm (zm (zm (zm (zm zk hf) h4) h1) h0) hub) k5)
 let vk28:=(vk18 - vk27)
 let ok28:=λi=>((ok18 i) - (ok27 i))
 have k28:NSA.Rep j vk28 ok28:=by
  refine zr (Γ:=((ρ:(ρ:(ρ:(ρ:(_:PUnit.{1})×Frame)×Shape ρ.2.g)×Shape ρ.1.2.g)×ρ.1.2.Hom ρ.2)×ρ.1.1.2.Hom ρ.1.2)) (s:=λi=>⟨⟨⟨⟨⟨(),F i⟩,S4 i⟩,S0 i⟩,ok18 i⟩,ok27 i⟩) ?_
  exact (zm (zm (zm (zm (zm zk hf) h4) h0) k18) k27)
 let vk29:=(@Knobs.Arr.comp z.knobs _ _ _ L.uc vk5)
 let ok29:=λi=>((L0 i).uc.comp (ok5 i))
 have k29:NSA.Rep j vk29 ok29:=by
  refine zr (Γ:=((ρ:(ρ:(ρ:(ρ:(ρ:(_:PUnit.{1})×Frame)×Shape ρ.2.g)×Shape ρ.1.2.g)×Shape ρ.1.1.2.g)×ρ.1.2.Hom ρ.2)×ρ.1.1.1.2.Hom ρ.1.1.2)) (s:=λi=>⟨⟨⟨⟨⟨⟨(),F i⟩,S4 i⟩,S1 i⟩,S0 i⟩,muc i⟩,ok5 i⟩) ?_
  exact (zm (zm (zm (zm (zm (zm zk hf) h4) h1) h0) huc) k5)
 let vk30:=(@Knobs.Arr.comp z.knobs _ _ _ L.ac vk21)
 let ok30:=λi=>((L0 i).ac.comp (ok21 i))
 have k30:NSA.Rep j vk30 ok30:=by
  refine zr (Γ:=((ρ:(ρ:(ρ:(ρ:(ρ:(_:PUnit.{1})×Frame)×Shape ρ.2.g)×Shape ρ.1.2.g)×Shape ρ.1.1.2.g)×ρ.1.2.Hom ρ.2)×ρ.1.1.1.2.Hom ρ.1.1.2)) (s:=λi=>⟨⟨⟨⟨⟨⟨(),F i⟩,S4 i⟩,S0 i⟩,S0 i⟩,mac i⟩,ok21 i⟩) ?_
  exact (zm (zm (zm (zm (zm (zm zk hf) h4) h0) h0) hac) k21)
 let vk31:=(vk29+vk30)
 let ok31:=λi=>((ok29 i)+(ok30 i))
 have k31:NSA.Rep j vk31 ok31:=by
  refine zr (Γ:=((ρ:(ρ:(ρ:(ρ:(_:PUnit.{1})×Frame)×Shape ρ.2.g)×Shape ρ.1.2.g)×ρ.1.2.Hom ρ.2)×ρ.1.1.2.Hom ρ.1.2)) (s:=λi=>⟨⟨⟨⟨⟨(),F i⟩,S4 i⟩,S0 i⟩,ok29 i⟩,ok30 i⟩) ?_
  exact (zm (zm (zm (zm (zm zk hf) h4) h0) k29) k30)
 let vk32:=(vk19 - vk31)
 let ok32:=λi=>((ok19 i) - (ok31 i))
 have k32:NSA.Rep j vk32 ok32:=by
  refine zr (Γ:=((ρ:(ρ:(ρ:(ρ:(_:PUnit.{1})×Frame)×Shape ρ.2.g)×Shape ρ.1.2.g)×ρ.1.2.Hom ρ.2)×ρ.1.1.2.Hom ρ.1.2)) (s:=λi=>⟨⟨⟨⟨⟨(),F i⟩,S4 i⟩,S0 i⟩,ok19 i⟩,ok31 i⟩) ?_
  exact (zm (zm (zm (zm (zm zk hf) h4) h0) k19) k31)
 let vk33:=(vk20 - vk22)
 let ok33:=λi=>((ok20 i) - (ok22 i))
 have k33:NSA.Rep j vk33 ok33:=by
  refine zr (Γ:=((ρ:(ρ:(ρ:(ρ:(_:PUnit.{1})×Frame)×Shape ρ.2.g)×Shape ρ.1.2.g)×ρ.1.2.Hom ρ.2)×ρ.1.1.2.Hom ρ.1.2)) (s:=λi=>⟨⟨⟨⟨⟨(),F i⟩,S4 i⟩,S0 i⟩,ok20 i⟩,ok22 i⟩) ?_
  exact (zm (zm (zm (zm (zm zk hf) h4) h0) k20) k22)
 let vk34:=(@Knobs.Arr.pair z.knobs _ _ _ vk26 vk28)
 let ok34:=λi=>((ok26 i).prod (ok28 i))
 have k34:NSA.Rep j vk34 ok34:=by
  refine zr (Γ:=((ρ:(ρ:(ρ:(ρ:(ρ:(_:PUnit.{1})×Frame)×Shape ρ.2.g)×Shape ρ.1.2.g)×Shape ρ.1.1.2.g)×ρ.1.1.2.Hom ρ.1.2)×ρ.1.1.1.2.Hom ρ.1.2)) (s:=λi=>⟨⟨⟨⟨⟨⟨(),F i⟩,S4 i⟩,S0 i⟩,S0 i⟩,ok26 i⟩,ok28 i⟩) ?_
  exact (zm (zm (zm (zm (zm (zm zk hf) h4) h0) h0) k26) k28)
 let vk35:=(@Knobs.Arr.pair z.knobs _ _ _ vk32 vk33)
 let ok35:=λi=>((ok32 i).prod (ok33 i))
 have k35:NSA.Rep j vk35 ok35:=by
  refine zr (Γ:=((ρ:(ρ:(ρ:(ρ:(ρ:(_:PUnit.{1})×Frame)×Shape ρ.2.g)×Shape ρ.1.2.g)×Shape ρ.1.1.2.g)×ρ.1.1.2.Hom ρ.1.2)×ρ.1.1.1.2.Hom ρ.1.2)) (s:=λi=>⟨⟨⟨⟨⟨⟨(),F i⟩,S4 i⟩,S0 i⟩,S0 i⟩,ok32 i⟩,ok33 i⟩) ?_
  exact (zm (zm (zm (zm (zm (zm zk hf) h4) h0) h0) k32) k33)
 let vk36:=(@Knobs.Arr.pair z.knobs _ _ _ vk34 vk35)
 let ok36:=λi=>((ok34 i).prod (ok35 i))
 have k36:NSA.Rep j vk36 ok36:=by
  refine zr (Γ:=((ρ:(ρ:(ρ:(ρ:(ρ:(_:PUnit.{1})×Frame)×Shape ρ.2.g)×Shape ρ.1.2.g)×Shape ρ.1.1.2.g)×ρ.1.1.2.Hom ρ.1.2)×ρ.1.1.1.2.Hom ρ.1.2)) (s:=λi=>⟨⟨⟨⟨⟨⟨(),F i⟩,S4 i⟩,S1 i⟩,S1 i⟩,ok34 i⟩,ok35 i⟩) ?_
  exact (zm (zm (zm (zm (zm (zm zk hf) h4) h1) h1) k34) k35)
 let vk37:=(@Knobs.Arr.comp z.knobs _ _ _ L.x vk5)
 let ok37:=λi=>((L0 i).x.comp (ok5 i))
 have k37:NSA.Rep j vk37 ok37:=by
  refine zr (Γ:=((ρ:(ρ:(ρ:(ρ:(ρ:(_:PUnit.{1})×Frame)×Shape ρ.2.g)×Shape ρ.1.2.g)×Shape ρ.1.1.2.g)×ρ.1.2.Hom ρ.2)×ρ.1.1.1.2.Hom ρ.1.1.2)) (s:=λi=>⟨⟨⟨⟨⟨⟨(),F i⟩,S4 i⟩,S1 i⟩,S1 i⟩,mx i⟩,ok5 i⟩) ?_
  exact (zm (zm (zm (zm (zm (zm zk hf) h4) h1) h1) hx) k5)
 let vk38:=(@Knobs.Arr.comp z.knobs _ _ _ L.a vk21)
 let ok38:=λi=>((L0 i).a.comp (ok21 i))
 have k38:NSA.Rep j vk38 ok38:=by
  refine zr (Γ:=((ρ:(ρ:(ρ:(ρ:(ρ:(_:PUnit.{1})×Frame)×Shape ρ.2.g)×Shape ρ.1.2.g)×Shape ρ.1.1.2.g)×ρ.1.2.Hom ρ.2)×ρ.1.1.1.2.Hom ρ.1.1.2)) (s:=λi=>⟨⟨⟨⟨⟨⟨(),F i⟩,S4 i⟩,S0 i⟩,S1 i⟩,ma i⟩,ok21 i⟩) ?_
  exact (zm (zm (zm (zm (zm (zm zk hf) h4) h0) h1) ha) k21)
 let vk39:=(vk37+vk38)
 let ok39:=λi=>((ok37 i)+(ok38 i))
 have k39:NSA.Rep j vk39 ok39:=by
  refine zr (Γ:=((ρ:(ρ:(ρ:(ρ:(_:PUnit.{1})×Frame)×Shape ρ.2.g)×Shape ρ.1.2.g)×ρ.1.2.Hom ρ.2)×ρ.1.1.2.Hom ρ.1.2)) (s:=λi=>⟨⟨⟨⟨⟨(),F i⟩,S4 i⟩,S1 i⟩,ok37 i⟩,ok38 i⟩) ?_
  exact (zm (zm (zm (zm (zm zk hf) h4) h1) k37) k38)
 let vk40:=(@Knobs.Arr.comp z.knobs _ _ _ L.b vk22)
 let ok40:=λi=>((L0 i).b.comp (ok22 i))
 have k40:NSA.Rep j vk40 ok40:=by
  refine zr (Γ:=((ρ:(ρ:(ρ:(ρ:(ρ:(_:PUnit.{1})×Frame)×Shape ρ.2.g)×Shape ρ.1.2.g)×Shape ρ.1.1.2.g)×ρ.1.2.Hom ρ.2)×ρ.1.1.1.2.Hom ρ.1.1.2)) (s:=λi=>⟨⟨⟨⟨⟨⟨(),F i⟩,S4 i⟩,S0 i⟩,S1 i⟩,mb i⟩,ok22 i⟩) ?_
  exact (zm (zm (zm (zm (zm (zm zk hf) h4) h0) h1) hb) k22)
 let vk41:=(vk39+vk40)
 let ok41:=λi=>((ok39 i)+(ok40 i))
 have k41:NSA.Rep j vk41 ok41:=by
  refine zr (Γ:=((ρ:(ρ:(ρ:(ρ:(_:PUnit.{1})×Frame)×Shape ρ.2.g)×Shape ρ.1.2.g)×ρ.1.2.Hom ρ.2)×ρ.1.1.2.Hom ρ.1.2)) (s:=λi=>⟨⟨⟨⟨⟨(),F i⟩,S4 i⟩,S1 i⟩,ok39 i⟩,ok40 i⟩) ?_
  exact (zm (zm (zm (zm (zm zk hf) h4) h1) k39) k40)
 let vk42:=(@Knobs.Arr.comp z.knobs _ _ _ L.c vk23)
 let ok42:=λi=>((L0 i).c.comp (ok23 i))
 have k42:NSA.Rep j vk42 ok42:=by
  refine zr (Γ:=((ρ:(ρ:(ρ:(ρ:(ρ:(_:PUnit.{1})×Frame)×Shape ρ.2.g)×Shape ρ.1.2.g)×Shape ρ.1.1.2.g)×ρ.1.2.Hom ρ.2)×ρ.1.1.1.2.Hom ρ.1.1.2)) (s:=λi=>⟨⟨⟨⟨⟨⟨(),F i⟩,S4 i⟩,S0 i⟩,S1 i⟩,mc i⟩,ok23 i⟩) ?_
  exact (zm (zm (zm (zm (zm (zm zk hf) h4) h0) h1) hc) k23)
 let vk43:=(vk41+vk42)
 let ok43:=λi=>((ok41 i)+(ok42 i))
 have k43:NSA.Rep j vk43 ok43:=by
  refine zr (Γ:=((ρ:(ρ:(ρ:(ρ:(_:PUnit.{1})×Frame)×Shape ρ.2.g)×Shape ρ.1.2.g)×ρ.1.2.Hom ρ.2)×ρ.1.1.2.Hom ρ.1.2)) (s:=λi=>⟨⟨⟨⟨⟨(),F i⟩,S4 i⟩,S1 i⟩,ok41 i⟩,ok42 i⟩) ?_
  exact (zm (zm (zm (zm (zm zk hf) h4) h1) k41) k42)
 let vk44:=(@Knobs.Arr.comp z.knobs _ _ _ L.d vk24)
 let ok44:=λi=>((L0 i).d.comp (ok24 i))
 have k44:NSA.Rep j vk44 ok44:=by
  refine zr (Γ:=((ρ:(ρ:(ρ:(ρ:(ρ:(_:PUnit.{1})×Frame)×Shape ρ.2.g)×Shape ρ.1.2.g)×Shape ρ.1.1.2.g)×ρ.1.2.Hom ρ.2)×ρ.1.1.1.2.Hom ρ.1.1.2)) (s:=λi=>⟨⟨⟨⟨⟨⟨(),F i⟩,S4 i⟩,S0 i⟩,S1 i⟩,md i⟩,ok24 i⟩) ?_
  exact (zm (zm (zm (zm (zm (zm zk hf) h4) h0) h1) hd) k24)
 let vk45:=(vk43+vk44)
 let ok45:=λi=>((ok43 i)+(ok44 i))
 have k45:NSA.Rep j vk45 ok45:=by
  refine zr (Γ:=((ρ:(ρ:(ρ:(ρ:(_:PUnit.{1})×Frame)×Shape ρ.2.g)×Shape ρ.1.2.g)×ρ.1.2.Hom ρ.2)×ρ.1.1.2.Hom ρ.1.2)) (s:=λi=>⟨⟨⟨⟨⟨(),F i⟩,S4 i⟩,S1 i⟩,ok43 i⟩,ok44 i⟩) ?_
  exact (zm (zm (zm (zm (zm zk hf) h4) h1) k43) k44)
 let vk46:=(vk6+(show z.knobs.Arr (Knobs.prod V2 V3) V1 from vk45))
 let ok46:=λi=>((ok6 i)+(ok45 i))
 have k46:NSA.Rep j vk46 ok46:=by
  refine zr (Γ:=((ρ:(ρ:(ρ:(ρ:(_:PUnit.{1})×Frame)×Shape ρ.2.g)×Shape ρ.1.2.g)×ρ.1.2.Hom ρ.2)×ρ.1.1.2.Hom ρ.1.2)) (s:=λi=>⟨⟨⟨⟨⟨(),F i⟩,S4 i⟩,S1 i⟩,ok6 i⟩,ok45 i⟩) ?_
  exact (zm (zm (zm (zm (zm zk hf) h4) h1) k6) k45)
 let vk47:=(@Knobs.Arr.pair z.knobs _ _ _ vk36 vk46)
 let ok47:=λi=>((ok36 i).prod (ok46 i))
 have k47:NSA.Rep j vk47 ok47:=by
  refine zr (Γ:=((ρ:(ρ:(ρ:(ρ:(ρ:(_:PUnit.{1})×Frame)×Shape ρ.2.g)×Shape ρ.1.2.g)×Shape ρ.1.1.2.g)×ρ.1.1.2.Hom ρ.1.2)×ρ.1.1.1.2.Hom ρ.1.2)) (s:=λi=>⟨⟨⟨⟨⟨⟨(),F i⟩,S4 i⟩,S2 i⟩,S1 i⟩,ok36 i⟩,ok46 i⟩) ?_
  exact (zm (zm (zm (zm (zm (zm zk hf) h4) h2) h1) k36) k46)
 exact NSA.Rep.unique k47 ht
end OAI.NumberTheory.EllipticRank.FQ.Input
end
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA
open Pin21
namespace OAI.NumberTheory.EllipticRank.Low
open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.NSA OAI.NumberTheory.RankCircuits.Growth
open OAI.NumberTheory.RankCircuits.HX
variable {G:Scale} {K:Sig G} {C:HX G K}
structure Drawer (q:Compiler C) {P:Probe} (d:P->(fixed ℝ)) (A:P->K.Wire) where
 T:Obj.{3}
 ne:Nonempty T
 zone:∀ p,T->C.Zone (A p)
 fast {I:Obj.{3}} (g:I->P) (k:I->T) :
  IsInternal g->IsInternal k->q.Fast (λi=>d (g i)) (λi=>zone (g i) (k i))
 cover {I:Obj.{3}} (g:I->P) (Z:∀ i,C.Zone (A (g i))) :
  IsInternal g->q.Fast (λi=>d (g i)) Z →
  ∃ k:I->T,IsInternal k /\ ∀ i,zone (g i) (k i)=Z i
section
variable {P I:Obj} {D:P->Obj} (h:IsInternal D)
lemma zaR {g:I->P} (hg:IsInternal g) {t:I->ISections D}
  (ht:IsInternal t) :
  Boxed (λi=>h.sec (t i) (g i)):=by
 unfold Boxed IsInternal.sec
 simp only [ibox_itransport]
 change Boxed (λi=>deval (B:=opack D) (t i) (g i))
 unfold deval
 exact RichMeta.boxed_read _ _ _ (RichMeta.internal_push _ _
  (RichMeta.internal_push _ _ (isInternal_const _ _) ht.boxed) hg.boxed)
private lemma qAA {Q:Type*} (A:Q->Type*) {W:Type*} (u:W->Q)
  (b:∀ i,A (u i)) (a:∀ j,A j) :
  ∃ t:W -> ∀ j,A j, ∀ i,GermKit.D.mk (A (u i)) (t i (u i))=GermKit.D.mk (A (u i)) (b i):=by
 classical
 refine ⟨λi=>Function.update a (u i) (b i),λi => ?_⟩
 exact congrArg (GermKit.D.mk (A (u i))) (Function.update_self _ _ _)
open ShelfModel Transfer
universe ud vd wd
set_option maxHeartbeats 510000 in
private lemma qAz {Q:Obj.{ud}} {W:Obj.{wd}} (A:Arr Q (fixed (Type vd))) (g:Arr W Q)
  (a:DArr A) (b:DArr (icomp A g)) :
  ∃ t:Arr W (DArr A), ∀ i,ibox (deval (B:=A) (t i) (g i))=ibox (deval (B:=icomp A g) b i):=by
 obtain ⟨j₀,P₀,p₀⟩:=exists_rep_hy Q
 obtain ⟨r₁,I₁,i₁⟩:=(rep_std j₀ (Type wd)).exists_rep W
 have p₁:=p₀.reidx r₁
 obtain ⟨r₂,X₂,x₂⟩:=(rep_arr p₁ (rep_std r₁.stage (Type vd))).exists_rep A
 have p₂:=p₁.reidx r₂
 have i₂:=i₁.reidx r₂
 obtain ⟨r₃,u₃,u₃'⟩:=(rep_arr i₂ p₂).exists_rep g
 have p₃:=p₂.reidx r₃
 have i₃:=i₂.reidx r₃
 have x₃:=x₂.reidx r₃
 obtain ⟨r₄,v₄,v₄'⟩:=(rep_darr i₃
  (rep_icomp i₃ p₃ (rep_std r₃.stage (Type vd)) x₃ u₃')).exists_rep b
 obtain ⟨r₅,c,hc⟩:=(rep_darr (p₃.reidx r₄) (x₃.reidx r₄)).exists_rep a
 have hp:=(p₃.reidx r₄).reidx r₅
 have hi:=(i₃.reidx r₄).reidx r₅
 have hX:=(x₃.reidx r₄).reidx r₅
 have hu:=(u₃'.reidx r₄).reidx r₅
 have hv:=v₄'.reidx r₅
 let I l:=I₁ (r₂ (r₃ (r₄ (r₅ l))))
 let X l:=X₂ (r₃ (r₄ (r₅ l)))
 let u l:=u₃ (r₄ (r₅ l))
 let v l:=v₄ (r₅ l)
 refine finish _ (λl=>∃ t:I l -> ∀ i,X l i, ∀ i,
  GermKit.D.mk (X l (u l i)) (t i (u l i))=GermKit.D.mk (X l (u l i)) (v l i)) (j:=r₅.stage) ?_
   (λl=>qAA (X l) (u l) (v l) (c l))
 refine tr_ex _ _ _ _ (rep_arr hi (rep_darr hp hX)) ?_
 intro t r T ht
 refine tr_all _ _ _ _ (hi.reidx r) ?_
 intro i s y hy
 have hi':=(hi.reidx r).reidx s
 have hp':=(hp.reidx r).reidx s
 have hX':=(hX.reidx r).reidx s
 have hu':=(hu.reidx r).reidx s
 have hc':=rep_icomp hi' hp' (rep_std s.stage (Type vd)) hX' hu'
 have hx:=rep_ieval hi' hp' hu' hy
 have hs:=rep_ieval hi' (rep_darr hp' hX') (ht.reidx s) hy
 exact (rep_ibox (rep_ieval hp' (rep_std s.stage (Type vd)) hX' hx)
  (rep_deval hp' hX' hs hx)).eq_iff
   (rep_ibox (rep_ieval hi' (rep_std s.stage (Type vd)) hc' hy)
    (rep_deval hi' hc' ((hv.reidx r).reidx s) hy))
lemma qAB (base:ISections D) {g:I->P} (hg:IsInternal g)
  {x:∀ i,D (g i)} (hx:Boxed x) :
  ∃ t:(Arr I (ISections D)), ∀ i,h.sec (t i) (g i)=x i:=by
 obtain ⟨g,rfl⟩:=hg
 obtain ⟨x,hD,rfl⟩:=hx.sections
 suffices e:∃ t:Arr I (DArr (opack D)), ∀ i,
   ibox (deval (B:=opack D) (t i) (g i)) =
    ibox (deval (B:=opack (λj=>D (g j))) x i) by
  obtain ⟨t,ht⟩:=e
  exact ⟨t,λi=>ibox_inj (by simp only [IsInternal.sec,ibox_itransport];exact ht i)⟩
 have eq:opack (λi=>D (g i))=icomp (opack D) g:=by
  exact arr_ext λi=>(hD.opack_apply i).trans ((icomp_apply ..).trans (h.opack_apply _)).symm
 have lift (A:Arr P (fixed (Type _))) (B:Arr I (fixed (Type _))) (w:B=icomp A g)
   (a:DArr A) (b:DArr B) :
   ∃ t:Arr I (DArr A), ∀ i,ibox (deval (B:=A) (t i) (g i))=ibox (deval (B:=B) b i):=by
  subst B
  exact qAz A g a b
 exact lift _ _ eq base x
end
end OAI.NumberTheory.EllipticRank.Low
end
end
noncomputable section
open OAI.NumberTheory.RankCircuits renaming NSA.Pin21.extend-> GB
namespace OAI.NumberTheory
section
open RankCircuits.NSA.Pin21
namespace EllipticRank.Forge
section
open FQ Gems RankCircuits NSA Growth Flow Press Engine Classical
section
variable {Γ:Type _} {J:Context Γ}
 {A:Obj} {a:A} {fa:Γ->Type _} {ha:Val J A fa}
 {B:Obj} {b:B} {fb:Sigma fa->Type _} {hb:Val (GB J a ha) B fb}
 {C:Obj} {c:C} {fc:Sigma fb->Type _} {hc:Val (GB (GB J a ha) b hb) C fc}
 {D:Obj} {d:D} {fd:Sigma fc->Type _} {hd:Val (GB (GB (GB J a ha) b hb) c hc) D fd}
 {E:Obj} {e:E} {fe:Sigma fd->Type _} {he:Val (GB (GB (GB (GB J a ha) b hb) c hc) d hd) E fe}
 {F:Obj} {f:F} {ff:Sigma fe->Type _} {hf:Val (GB (GB (GB (GB (GB J a ha) b hb) c hc) d hd) e he) F ff}
 {G:Obj} {g:G} {fg:Sigma ff->Type _} {hg:Val (GB (GB (GB (GB (GB (GB J a ha) b hb) c hc) d hd) e he) f hf) G fg}
lemma qh3:Val (GB (GB (GB (GB J a ha) b hb) c hc) d hd) a (a:=λt=>fa t.1.1.1.1) (λt=>t.1.1.1.2):=⟨λh=>h.1.1.1.2⟩
lemma qh4:Val (GB (GB (GB (GB (GB J a ha) b hb) c hc) d hd) e he) a (a:=λt=>fa t.1.1.1.1.1) (λt=>t.1.1.1.1.2):=⟨λh=>h.1.1.1.1.2⟩
lemma qh5:Val (GB (GB (GB (GB (GB (GB J a ha) b hb) c hc) d hd) e he) f hf) a (a:=λt=>fa t.1.1.1.1.1.1) (λt=>t.1.1.1.1.1.2):=⟨λh=>h.1.1.1.1.1.2⟩
lemma qh6:Val (GB (GB (GB (GB (GB (GB (GB J a ha) b hb) c hc) d hd) e he) f hf) g hg) a (a:=λt=>fa t.1.1.1.1.1.1.1) (λt=>t.1.1.1.1.1.1.2):=⟨λh=>h.1.1.1.1.1.1.2⟩
end
end
end EllipticRank.Forge
end
end OAI.NumberTheory
end
