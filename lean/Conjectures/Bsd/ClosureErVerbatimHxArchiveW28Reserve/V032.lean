import Conjectures.Bsd.ClosureErVerbatimHxArchiveW28Reserve.V031
/- SPDX-License-Identifier: Apache-2.0
  Adapted from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2. -/
open OAI_S2Pin.NumberTheory.RankCircuits.Growth renaming AlmostEq->e3,AlmostLE->l3
open OAI.NumberTheory.RankCircuits.NSA renaming Legal->Lg,legal_fun->lF,plot_fun->pF,legal_all->lA,plot_proof->pP
namespace OAI.NumberTheory.RankCircuits.NSA
private alias lp3:=Lift.plot_map
private alias Plot.a:=Plot.app
private alias Legal.a:=Legal.app
private alias Legal.m:=Legal.map
private alias Plot.r:=Plot.reindex
section
variable {A:Sort*}{B:A->Type*}{C:∀ a,B a->Type*}
 {S T U:Space}[Law A S][∀ a,Law (B a) T][∀ a b,Law (C a b) U]
private lemma a3 {f:∀ i x,C i x}{u:∀ i,B i}(hf:Lg f)(hu:Lg u):
  Lg (fun i=>f i (u i)):=
 lF fun _ _ h=>(hf.m h).a (hu.m h)
end
section
variable {A:Sort*}{B:Type*}{C:B->Type*}
 {S T U:Space}[Law A S][Law B T][∀ b,Law (C b) U]
private lemma c3 {f:∀ x,C x}{u:A->B}(hf:Lg f)(hu:Lg u):
  Lg (fun i=>f (u i)):=
 lF fun _ _ h=>hf.m (hu.m h)
end
section
variable {A:Type*}{B:Type*}{C:A->B->Type*}
 {S T U:Space}[Law A S][Law B T][∀ a b,Law (C a b) U]
private lemma f3 {f:∀ i j,C i j}(hf:Lg f):Lg (fun j i=>f i j):=
 lF fun _ _ h=>pF fun _ r _ k=>(hf.m k).a (h.r r)
end
private lemma k3 {α:Sort*}{β:Type*}{S T:Space}
  [Law α S][Law β T]{x:β}(h:Lg x):Lg (fun _:α=>x):=
 lF fun _ _ _=>h.plot
open OAI.NumberTheory.RankCircuits.Growth
open OAI.NumberTheory.RankCircuits.Growth.Grow renaming of_abs_le->gA,trans_much->gT
section
variable {F:Type*}[Field F][LinearOrder F][IsStrictOrderedRing F]
variable {g x y z a b c d m n w v:F}
namespace G31
lemma le31 (h:x<=y):AlmostLE g x y:=by
 unfold AlmostLE
 rw [max_eq_right (sub_nonpos.mpr h)]
 exact fun e=>one_ne_zero e.eq_zero
lemma bound31 (e:Much g z 1)(h:x-y<=z):AlmostLE g x y:=by
 refine gT (gA ?_) e
 rw [abs_of_nonneg (le_max_right ..)]
 exact max_le (h.trans (le_abs_self _)) (abs_nonneg _)
lemma move31 (p:AlmostLE g a b)(h:x-y<=a-b):AlmostLE g x y:=
 bound31 (z:=max (a-b) 0) p (h.trans (le_max_left ..))
lemma join31 (p:AlmostLE g a b)(q:AlmostLE g c d)
  (h:x-y<=a-b+(c-d)):AlmostLE g x y:=
 bound31 (z:=max (a-b) 0+max (c-d) 0) (Much.add p q)
  (h.trans (add_le_add (le_max_left ..) (le_max_left ..)))
lemma chain31 (p:AlmostEq g x y) (q:AlmostEq g y z):AlmostEq g x z:=by
 have h:Much g (x-y+(y-z)) 1:=Much.add p q
 rwa [sub_add_sub_cancel] at h
private lemma v4 (p:AlmostEq g a b)(h: |x-y| <= |a-b|):AlmostEq g x y:=
 gT (gA h) p
lemma mod31 (p:Grow g y 1) (l:0<=x) (u:x<=y):Grow g x 1:=
 Grow.trans (gA ((abs_of_nonneg l).le.trans (u.trans (le_abs_self _)))) p
private lemma v5 (pa:AlmostEq g a (c+v))(pb:AlmostEq g b (d+w))
  (pv:AlmostEq g v w) (le:AlmostLE g a b):AlmostLE g c d:=by
 have u:Much g (-(a-(c+v))) 1:=
  gT (gA (abs_neg _).le) pa
 have k:Much g (-(v-w)) 1:=gT (gA (abs_neg _).le) pv
 apply bound31 ((u.add (show Much g (b-(d+w)) 1 from pb)).add (k.add
  (show Much g (max (a-b) 0) 1 from le)))
 linarith only [le_max_left (a-b) 0]
private lemma v6 (p:AlmostEq g x y)(h:a<=b+(y-x)):AlmostLE g a b:=by
 apply bound31 (z:=y-x)
 ·rw [←neg_sub]
  exact gT (gA (abs_neg _).le) p
 ·linarith only [h]
private lemma v7 (m:Grow g x 1) (p:Much g 1 y)(hy:0<=y):
  -y<=x∧x<=y:=by
 have e:=(gT m p).abs_lt
 rw [abs_of_nonneg hy] at e
 exact abs_le.mp e.le
private lemma v8 (p:AlmostEq g x m) (a:x<=m) (l:b<=x) (u:x<=c):
  AlmostEq g x (max b (min m c)):=by
 apply v4 p
 rw [abs_of_nonpos (sub_nonpos.mpr (le_max_of_le_right (le_min a u))),
  abs_of_nonpos (sub_nonpos.mpr a),neg_sub,neg_sub]
 exact sub_le_sub_right (max_le (l.trans a) (min_le_left _ _)) x
private lemma v9 (m:Grow g x 1) (n:Grow g y 1):Grow g (x*y) 1:=by
 simpa only [one_mul] using m.mul n
lemma tinyMul31 (p:Much g x 1) (m:Grow g y 1):Much g (x*y) 1:=by
 intro h
 apply p
 exact h.trans (by simpa only [mul_one] using (Grow.refl x).mul m)
private lemma v10 (hi:AlmostEq g a 0)(hm:Grow g m 1)
  (u:AlmostLE g x (m*a)) (l:AlmostLE g 0 x):AlmostEq g x 0:=by
 have t:Much g a 1:=by simpa only [AlmostEq,sub_zero] using hi
 have e:=tinyMul31 t hm
 rw [mul_comm] at e
 refine gT (gA ?_) (Much.add
  (show Much g (max (x-m*a) 0) 1 from u) (Much.add
   (show Much g (max (0-x) 0) 1 from l) (show Much g |m*a| 1 from
   gT (gA (abs_abs _).le) e)))
 apply le_trans _ (le_abs_self _)
 apply abs_le.mpr
 constructor <;> linarith only [le_max_left (x-m*a) 0,le_max_right (x-m*a) 0,
  le_max_left (0-x) 0,le_max_right (0-x) 0,abs_nonneg (m*a),le_abs_self (m*a)]
private lemma v11 (p:AlmostEq g a (y-x)):AlmostLE g (x+a) y:=by
 exact bound31 (z:=a-(y-x)) p (by linarith)
lemma seat31 (m:Grow g x 1) (p:AlmostEq g (a*b) x) (q:1/2<=b):
  Grow g a 1:=by
 have d:Much g (a*b-x) 1:=p
 have f:Grow g (a*b) 1:=by simpa only [sub_add_cancel] using d.grow.add m
 refine Grow.trans (gA ?_) (f.add f)
 rw [←two_mul,abs_mul,abs_of_pos (zero_lt_two:(0:F)<2),abs_mul]
 have e:=mul_le_mul_of_nonneg_left (q.trans (le_abs_self b)) (abs_nonneg a)
 linarith
private lemma v12 (m:Much g x 1): |x| < 1:=by simpa only [abs_one] using m.abs_lt
lemma close31 (p:AlmostLE g x y) (q:AlmostLE g y x):AlmostEq g x y:=by
 refine gT (gA ?_)
  (Much.add (show Much g (max (x-y) 0) 1 from p) (show Much g (max (y-x) 0) 1 from q))
 apply le_trans _ (le_abs_self _)
 apply abs_le.mpr
 constructor <;> linarith only [le_max_left (x-y) 0,le_max_right (x-y) 0,
  le_max_left (y-x) 0,le_max_right (y-x) 0]
private lemma v13 (g:F):Grow g g 1:=
 Grow.trans (gA ((le_max_right _ _).trans (le_abs_self _))) (Grow.scale_self g)
private lemma sb3 {f t i p q k j r u:F}
  (hf:0<=f)(ht:0<=t)(hi:0<= i)(hp:0<=p)(hq:0<=q)(hj:0<=j)
  (ta:t<=f) (ia:i<=f) (pa:p<=f) (qa:q<=p*i) (ja:j<=t*(t*2*i))
  (km:Grow f k 1) (l:AlmostLE g (-(p*q)) r) (a:AlmostEq u (k*j) b) (h:r<=b):
  Grow f r 1:=by
 have aux {v:F}(n:0<=v) (e:v<=f):Grow f v 1:=mod31 (v13 f) n e
 have mt:=aux ht ta
 have mi:=aux hi ia
 have mp:=aux hp pa
 have mq:=mod31 (v9 mp mi) hq qa
 have o:=Grow.refl (g:=f) (1:F)
 have m2:Grow f 2 1:=by simpa only [one_add_one_eq_two] using o.add o
 have mj:=mod31 (v9 mt (v9 (v9 mt m2) mi)) hj ja
 have ma:=v12 (x:=k*j-b) a
 have ml:=v12 (x:=max (-(p*q)-r) 0) l
 have low:=(le_max_left (-(p*q)-r) 0).trans ((le_abs_self _).trans ml.le)
 have high:=(abs_lt.mp ma).1
 have ab {x:F}(m:Grow f x 1):Grow f |x| 1:=Grow.trans (gA (abs_abs _).le) m
 apply Grow.trans _ (((ab (v9 mp mq)).add (ab (v9 km mj))).add o)
 apply gA
 apply le_trans _ (le_abs_self _)
 apply abs_le.mpr
 constructor <;> linarith only [low,high,h,abs_nonneg (p*q),abs_nonneg (k*j),
  le_abs_self (p*q),le_abs_self (k*j)]
private lemma v15 {f r p h d k m:F}
  (fg:Much f 1 d) (fd:f<=d) (dp:2<=d)
  (r0:Grow f r 1) (rp:Grow f p 1)
  (a:AlmostEq g (f/d) k) (b:AlmostEq g (x/d) m)
  (l:AlmostLE h (r-k) (p-m)):x+3*f<=d^2:=by
 have pd:=zero_lt_two.trans_le dp
 have aa:=(abs_lt.mp (v12 (x:=f/d-k) a)).1
 have bb:=(abs_lt.mp (v12 (x:=x/d-m) b)).2
 have ll:=v12 (x:=max ((r-k)-(p-m)) 0) l
 have nn:=(le_max_left ((r-k)-(p-m)) 0).trans ((le_abs_self _).trans ll.le)
 have v:x/d <= |p|+|r|+(1+1+1+1):=by
  linarith only [aa,bb,nn,(div_le_one pd).mpr fd,le_abs_self p,neg_abs_le r]
 by_contra! e
 have bm:d<=x/d+(1+1+1):=by
  have s:d-3<=x/d:=(le_div_iff₀ pd).mpr (by linarith only [fd,e])
  linarith only [s]
 have ab {x:F}(m:Grow f x 1):Grow f |x| 1:=Grow.trans (gA (abs_abs _).le) m
 have o:=Grow.refl (g:=f) (1:F)
 have k3:=(o.add o).add o
 exact fg (mod31 ((((ab rp).add (ab r0)).add (k3.add o)).add k3) pd.le
  (bm.trans (add_le_add v le_rfl)))
private lemma v16 {u f d:F}(e:Much u 1 f)(h:Much f 1 d)
  (fp:1 < f) (dp:2<=d) (p:0<=x) (q:x<=3*f):Much u (x/d) 1:=by
 have pd:=zero_lt_two.trans_le dp
 have ul:=(gT (Grow.scale_self u) e).abs_lt
 rw [abs_of_pos (scale_pos u),abs_of_pos (zero_lt_one.trans fp)] at ul
 have m:=mod31 (v13 f) (scale_pos u).le ul.le
 have o:=Grow.refl (g:=f) (1:F)
 have t:Grow f 3 1:=by convert (o.add o).add o using 1 <;> norm_num
 intro k
 apply h
 have b:=(Grow.mono_scale k m).mul (Grow.refl d)
 rw [one_mul,div_mul_cancel₀ _ pd.ne'] at b
 exact b.trans (mod31 (v9 t (v13 f)) p q)
end G31
end
end OAI.NumberTheory.RankCircuits.NSA
open OAI.NumberTheory.RankCircuits.NSA.G31
noncomputable section
namespace OAI.NumberTheory.RankCircuits
open NSA.Scale.R renaming val_add->vA,val_sub->vS,val_le->vL,val_zero->vZ
open NSA.Scale.Tiny renaming mono->tM,mul_mod->tP
open NSA.Scale renaming res_approx->rA
open NSA.Lift renaming plot_map₂->pJ
open HX.Obj renaming pi->pI,legal_prod->oP,legal_pi->oI
open HX.Hom renaming eval->he3,single->hs3,ext->hx3,id->hi3,comp_assoc->ha3,legal_comp->hc3,legal_prod->hp3,legal_single->hl3,legal_eval->hv3
-- Unit OAI.NumberTheory.RankCircuits.Square.WC.Pi
section
namespace Square
open NSA Growth HX HX.Obj
namespace Curve
class HasPi {G:Scale}{κC:HX.Sig G}{C:HX G κC}{κH:HX.Sig G}{H:HX G κH}{t:Roof G}(W:Curve C H t) where
 pi' {I:NSA.Obj.{0}}[G.Small I][t.r.Small I]
   {A:I->C.Obj}{A':I->HPrime->H.Obj}(α:∀ i,W.Bundle (A i) (A' i)):
  Lg A->Lg A'->Lg α->W.Bundle (pI (fun i=>A i)) (fun p=>pI (fun i=>A' i p))
 legal_pi':Lg @pi'
 arrow_eval' {I:NSA.Obj.{0}}[G.Small I][t.r.Small I]
   {A:I->C.Obj}{A':I->HPrime->H.Obj}(α:∀ i,W.Bundle (A i) (A' i))
   (hA:Lg A)(hA':Lg A')(hα:Lg α) (i:I):
  (pi' α hA hA' hα).Arrow (α i) (he3 A i) (fun _=>he3 _ i)
 arrow_single' {I:NSA.Obj.{0}}[G.Small I][t.r.Small I]
   {A:I->C.Obj}{A':I->HPrime->H.Obj}(α:∀ i,W.Bundle (A i) (A' i))
   (hA:Lg A)(hA':Lg A')(hα:Lg α) (i:I):
  (α i).Arrow (pi' α hA hA' hα) (hs3 A i) (fun p=>hs3 (fun j=>A' j p) i)
end Curve
namespace Curve.Bundle
variable {G:Scale}{κC:HX.Sig G}{C:HX G κC}{κH:HX.Sig G}{H:HX G κH}{t:Roof G}{W:Curve C H t}
 {X Y Z R:C.Obj}{X' Y' Z' R':HPrime->H.Obj}{p:HPrime}
 {a:W.Bundle X X'}{b:W.Bundle Y Y'}{c:W.Bundle Z Z'}{e:W.Bundle R R'}
variable [W.HasPi]{I:NSA.Obj.{0}}[G.Small I][t.r.Small I]
 {A B:I->C.Obj}{A' B':I->HPrime->H.Obj}
 {α:∀ i,W.Bundle (A i) (A' i)}{β:∀ i,W.Bundle (B i) (B' i)}
variable (α)
def pi (hA:Lg A:=by solve_by_elim[lA,k3])(hA':Lg A':=by solve_by_elim[lA,k3])
  (hα:Lg α:=by solve_by_elim[lA,k3]):
  W.Bundle (pI (fun i=>A i)) (fun p=>pI (fun i=>A' i p)):=
 HasPi.pi' α hA hA' hα
lemma legal_pi:Lg (@pi G _ C _ H t W _):=
 HasPi.legal_pi'
lemma arrow_eval (i:I)
  (hA:Lg A:=by solve_by_elim[lA,k3])(hA':Lg A':=by solve_by_elim[lA,k3])
  (hα:Lg α:=by solve_by_elim[lA,k3]):
  (pi α hA hA' hα).Arrow (α i) (he3 A i) (fun _=>he3 _ i):=
 HasPi.arrow_eval' α hA hA' hα i
lemma arrow_single (i:I)
  (hA:Lg A:=by solve_by_elim[lA,k3])(hA':Lg A':=by solve_by_elim[lA,k3])
  (hα:Lg α:=by solve_by_elim[lA,k3]):
  (α i).Arrow (pi α hA hA' hα) (hs3 A i)
   (fun p=>hs3 (fun j=>A' j p) i):=
 HasPi.arrow_single' α hA hA' hα i
variable [W.Sound]
lemma spec_eval (hp:p∈t.primes)(i:I)
  (hA:Lg A:=by solve_by_elim[lA,k3])(hA':Lg A':=by solve_by_elim[lA,k3])
  (hα:Lg α:=by solve_by_elim[lA,k3]):
  (pi α hA hA' hα).Spec (α i) p (he3 A i) (he3 _ i):=by
 exact (arrow_eval α i).spec hp
lemma spec_single (hp:p∈t.primes)(i:I)
  (hA:Lg A:=by solve_by_elim[lA,k3])(hA':Lg A':=by solve_by_elim[lA,k3])
  (hα:Lg α:=by solve_by_elim[lA,k3]):
  (α i).Spec (pi α hA hA' hα) p (hs3 A i)
   (hs3 (fun j=>A' j p) i):=by
 exact (arrow_single α i).spec hp
private lemma se31 {s:Obs G}(x:(pI A).El s)(h:Lg A):
 Lg (fun i=>hs3 A i (x.eval i)):=by
 have m:Lg (inferInstance:G.Small I):=lA _
 have e:=((((El.legal_eval (C:=C) (s:=s)).a (lA I)).a m).a h).a (lA x)
 have f:=(((hl3 (C:=C)).a (lA I)).a m).a h
 exact lF fun _ _ j=>((((Hom.legal_apply (C:=C) (s:=s)).m (h.m j)).a (lA (pI A)).plot).a (f.m j)).a (e.m j)
lemma red_pi (hp:p∈t.primes)(U:∀ i,(A i).Sub)
  (hA:Lg A:=by solve_by_elim[lA,k3])(hA':Lg A':=by solve_by_elim[lA,k3])
  (hα:Lg α:=by solve_by_elim[lA,k3])(hU:Lg U:=by solve_by_elim[lA,k3]):
  (pi α hA hA' hα).red p (Sub.pi U) =
   Sub.pi (fun i=>(α i).red p (U i)):=by
 apply Sub.ext; intro x
 have k:=(f3 hA').a (lA p)
 have l:Lg (fun i=>(α i).red p (U i)):=lF fun _ _ j=>
  (((((legal_red (W:=W)).m (hA.m j)).a (hA'.m j)).a (hα.m j)).a (lA p).plot).a (hU.m j)
 rw [Sub.mem_pi k l]
 constructor
 ·intro hx i
  exact Hom.map_mem ((spec_eval α hp i).red_maps (Hom.image_eval_pi hA hU).le) hx
 ·intro hx
  rw [←El.sum_single_eval x k]
  exact Sub.sum_mem _ (fun i=>Hom.map_mem ((spec_single α hp i).red_maps
   (Hom.image_le.mpr (Hom.preimage_single_pi hA hU).ge)) (hx i)) (se31 x k)
lemma spec_of_eval (hp:p∈t.primes)
  {f:Hom X (pI (fun i=>A i))}{f':Hom (X' p) (pI (fun i=>A' i p))}
  (h:∀ i,a.Spec (α i) p ((he3 A i).comp f) ((he3 _ i).comp f'))
  (hA:Lg A:=by solve_by_elim[lA,k3])(hA':Lg A':=by solve_by_elim[lA,k3])
  (hα:Lg α:=by solve_by_elim[lA,k3]):
  a.Spec (pi α hA hA' hα) p f f':=by
 apply Spec.of_le hp
 rw [Sub.le_iff]
 intro x hx
 rw [Hom.mem_graph]
 apply El.pi_ext; intro i
 simpa using (h i).pull (a.arrow_fst (pi α)) ((arrow_eval α i).comp
  (a.arrow_snd (pi α))) (by simp +contextual) x hx
lemma spec_of_single (hp:p∈t.primes)
  {f:Hom (pI (fun i=>A i)) X}{f':Hom (pI (fun i=>A' i p)) (X' p)}
  (h:∀ i,(α i).Spec a p (f.comp (hs3 A i))
   (f'.comp (hs3 (fun j=>A' j p) i)))
  (hA:Lg A:=by solve_by_elim[lA,k3])(hA':Lg A':=by solve_by_elim[lA,k3])
  (hα:Lg α:=by solve_by_elim[lA,k3]):
  (pi α hA hA' hα).Spec a p f f':=by
 apply Spec.of_ge hp
 rw [Sub.le_iff]
 intro x hx
 have k:=(f3 hA').a (lA p)
 have l:=se31 x.fst k
 rw [show x=((hi3 _).pair f') x.fst by simp [Hom.mem_graph.mp hx],
  ←El.sum_single_eval x.fst k,Hom.apply_sum ((hi3 _).pair f') l]
 refine Sub.sum_mem _ (fun i=>?_) (lF fun _ _ j=>((((Hom.legal_apply (C:=H) (s:=⊤)).m (lA (pI (fun i=>A' i p))).plot).a (lA _).plot).a (lA ((hi3 _).pair f')).plot).a (l.m j))
 have h₁:=((spec_single α hp i).pair (h i)).red_maps
  (U:=⊤) (V:=f.graph) (by rw [Hom.image_le_iff]; simp)
 rw [(α i).red_top hp] at h₁
 simpa using Hom.map_mem h₁ (x:=x.fst.eval i) Sub.mem_top
lemma spec_pi (hp:p∈t.primes)
  {f:∀ i,Hom X (A i)}{f':∀ i,Hom (X' p) (A' i p)}
  (h:∀ i,a.Spec (α i) p (f i) (f' i))
  (hA:Lg A:=by solve_by_elim[lA,k3])(hA':Lg A':=by solve_by_elim[lA,k3])
  (hα:Lg α:=by solve_by_elim[lA,k3])
  (hf:Lg f:=by solve_by_elim[lA,k3])(hf':Lg f':=by solve_by_elim[lA,k3]):
  a.Spec (pi α hA hA' hα) p (Hom.pi f) (Hom.pi f'):=by
 refine spec_of_eval α hp (fun i=>?_)
 rw [Hom.eval_comp_pi hA hf,Hom.eval_comp_pi ((f3 hA').a (lA p)) hf']
 exact h i
lemma spec_copi (hp:p∈t.primes)
  {f:∀ i,Hom (A i) X}{f':∀ i,Hom (A' i p) (X' p)}
  (h:∀ i,(α i).Spec a p (f i) (f' i))
  (hA:Lg A:=by solve_by_elim[lA,k3])(hA':Lg A':=by solve_by_elim[lA,k3])
  (hα:Lg α:=by solve_by_elim[lA,k3])
  (hf:Lg f:=by solve_by_elim[lA,k3])(hf':Lg f':=by solve_by_elim[lA,k3]):
  (pi α hA hA' hα).Spec a p (Hom.copi f) (Hom.copi f'):=by
 refine spec_of_single α hp (fun i=>?_)
 rw [Hom.copi_comp_single hA hf,Hom.copi_comp_single ((f3 hA').a (lA p)) hf']
 exact h i
variable (β)
lemma spec_block (hp:p∈t.primes)
  {f:∀ i,Hom (A i) (B i)}{f':∀ i,Hom (A' i p) (B' i p)}
  (h:∀ i,(α i).Spec (β i) p (f i) (f' i))
  (hA:Lg A:=by solve_by_elim[lA,k3])(hA':Lg A':=by solve_by_elim[lA,k3])
  (hα:Lg α:=by solve_by_elim[lA,k3])
  (hB:Lg B:=by solve_by_elim[lA,k3])(hB':Lg B':=by solve_by_elim[lA,k3])
  (hβ:Lg β:=by solve_by_elim[lA,k3])
  (hf:Lg f:=by solve_by_elim[lA,k3])(hf':Lg f':=by solve_by_elim[lA,k3]):
  (pi α hA hA' hα).Spec (pi β hB hB' hβ) p (Hom.block f) (Hom.block f'):=by
 refine spec_pi β hp (fun i=>(h i).comp (spec_eval α hp i)) hB hB' hβ ?_ ?_
 ·exact lF fun _ _ j=>(((((hc3 (C:=C)).m (lA (pI A)).plot).a (hA.m j)).a
   (hB.m j)).a (hf.m j)).a (((((hv3 (C:=C)).a (lA I)).a (lA (inferInstance:G.Small I))).a hA).m j)
 ·have u:=(f3 hA').a (lA p)
  exact lF fun _ _ j=>(((((hc3 (C:=H)).m (lA (pI (fun i=>A' i p))).plot).a (u.m j)).a
   ((hB'.m j).a (lA p).plot)).a (hf'.m j)).a (((((hv3 (C:=H)).a (lA I)).a (lA (inferInstance:G.Small I))).a u).m j)
variable (I)
def copow (a:W.Bundle X X'):
  W.Bundle (pI (fun _:I=>X)) (fun p=>pI (fun _:I=>X' p)):=by
 have:Lg X':=a.legal_hot
 exact pi (fun _=>a)
omit [W.Sound] in
lemma legal_copow :
  Lg (fun I [G.Small I][t.r.Small I] X X' (a:W.Bundle X X')=>a.copow I):=by
 refine lF fun _ _ u=>pF fun _ r1 _ g=>pF fun _ r2 _ m=>
  pF fun _ r3 _ x=>pF fun _ r4 _ y=>pF fun _ r5 _ w=>?_
 have u:=((((u.r r1).r r2).r r3).r r4).r r5
 have g:=(((g.r r2).r r3).r r4).r r5
 have m:=((m.r r3).r r4).r r5
 have x:=(x.r r4).r r5
 have y:=y.r r5
 refine (((((((((legal_pi (W:=W)).m u).a g).a m).a
  (pF fun _ r _ _=>x.r r)).a (pF fun _ r _ _=>y.r r)).a
  (pF fun _ r _ _=>w.r r)).a (pP fun i=>k3 (x.legal i))).a
  (pP fun i=>k3 (y.legal i))).a (pP fun i=>k3 (w.legal i))
lemma spec_diag (a:W.Bundle X X')(hp:p∈t.primes):
  a.Spec (a.copow I) p (Hom.diag I X) (Hom.diag ..):=by
 have:Lg X':=a.legal_hot
 exact spec_of_eval (fun _=>a) hp (fun _=>
  (a.spec_id hp).congr (by apply hx3; intro x; simp) (by apply hx3; intro x; simp))
lemma spec_codiag (a:W.Bundle X X')(hp:p∈t.primes):
  (a.copow I).Spec a p (Hom.codiag I X) (Hom.codiag ..):=by
 have:Lg X':=a.legal_hot
 exact spec_of_single (fun _=>a) hp (fun _=>
  (a.spec_id hp).congr (by apply hx3; intro x; simp) (by apply hx3; intro x; simp))
variable {I}
lemma spec_sum (hp:p∈t.primes)
  {f:I->(Hom X Y)}{f':I->(Hom (X' p) (Y' p))}
  (h:∀ i,a.Spec b p (f i) (f' i))
  (hf:Lg f:=by solve_by_elim[lA,k3])(hf':Lg f':=by solve_by_elim[lA,k3]):
  a.Spec b p (Hom.sum (fun i=>f i)) (Hom.sum (fun i=>f' i)):=by
 have:Lg Y':=b.legal_hot
 exact (b.spec_codiag I hp).comp (spec_pi (fun _=>b) hp h)
end Curve.Bundle
end Square
end
-- Unit OAI.NumberTheory.RankCircuits.Square.Modify.Pi
section
namespace Square
open NSA Growth HX HX.Obj
open scoped HX.Sizes
namespace Curve
open Bundle
variable {G:Scale}{κC:HX.Sig G}{C:HX G κC}{κH:HX.Sig G}{H:HX G κH}[H.Rolls]{t:Roof G}{W:Curve C H t.double}
 {X Y Z:C.Obj}{X' Y' Z':HPrime->H.Obj}{p:HPrime}
variable [W.HasPi]{I:NSA.Obj.{0}}[G.Small I][t.r.Small I]
 {A B:I->C.Obj}{A' B':I->HPrime->H.Obj}
 {α:∀ i,Cover W (A i) (A' i)}{β:∀ i,Cover W (B i) (B' i)}
namespace Cover
private lemma cH(h:Lg α):Lg (fun i=>(α i).hot):=lF fun _ _ k=>(h.m k).1
private lemma cR(h:Lg α):Lg (fun i=>(α i).root):=lF fun _ _ k=>(h.m k).2.1
private lemma cW(h:Lg α):Lg (fun i=>(α i).way):=lF fun _ _ k=>(h.m k).2.2
variable (α)
abbrev pi (hA:Lg A)(hA':Lg A')(hα:Lg α):
  Cover W (pI (fun i=>A i)) (fun p=>pI (fun i=>A' i p)) where
 hot:=fun p=>pI (fun i=>(α i).hot p)
 root:=Bundle.pi (fun i=>(α i).root) hA
  (cH hα) (cR hα)
 way:=fun p=>Portal.pi (fun i=>(α i).way p)
 legal_out:=c3 (((oI (C:=H)).a (lA I)).a
  (lA (inferInstance:G.Small I))) (f3 hA')
 legal_way':=by
  have l:=cH hα
  have w:=cW hα
  have p:=((Portal.legal_pi (H:=H)).a (lA I)).a (lA (inferInstance:G.Small I))
  exact a3 (a3 (c3 p (f3 l)) (f3 hA')) (f3 w)
 valid {p} hp:=Portal.valid_pi _ (fun i=>(α i).valid hp)
  ((f3 (cH hα)).a (lA p)) ((f3 hA').a (lA p)) ((f3 (cW hα)).a (lA p))
lemma legal_pi:Lg (@pi G _ C _ H _ t W _):=by
 refine lF fun _ _ u=>pF fun _ r1 _ g=>pF fun _ r2 _ m=>
  pF fun _ r3 _ x=>pF fun _ r4 _ y=>pF fun _ r5 P w=>
  pF fun _ r6 _ hx=>pF fun _ r7 _ hy=>pF fun _ r8 _ hw=>?_
 have u:=(((((((u.r r1).r r2).r r3).r r4).r r5).r r6).r r7).r r8
 have g:=((((((g.r r2).r r3).r r4).r r5).r r6).r r7).r r8
 have m:=(((((m.r r3).r r4).r r5).r r6).r r7).r r8
 have x:=((((x.r r4).r r5).r r6).r r7).r r8
 have y:=(((y.r r5).r r6).r r7).r r8
 have w:=((w.r r6).r r7).r r8
 have hx:=(hx.r r7).r r8
 have hy:=hy.r r8
 have v:=((oI (C:=H)).m u).a g
 have e:=((Portal.legal_pi (H:=H)).m u).a g
 have l:Plot (fun j i=>(P (r6 (r7 (r8 j))) i).hot):=pF fun _ r _ h=>((w.r r).a h).1
 have b:Plot (fun j i=>(P (r6 (r7 (r8 j))) i).root):=pF fun _ r _ h=>((w.r r).a h).2.1
 have c:Plot (fun j i=>(P (r6 (r7 (r8 j))) i).way):=pF fun _ r _ h=>((w.r r).a h).2.2
 refine ⟨?_,?_,?_⟩
 ·refine pF fun _ r _ j=>(v.r r).a (pF fun _ s _ k=>?_)
  exact (((l.r r).r s).a k).a (j.r s)
 ·exact (((((((((Bundle.legal_pi (W:=W)).m u).a g).a m).a x).a l).a b).a hx).a
   (pP fun i=>l.legal i)).a (pP fun i=>b.legal i)
 ·refine pF fun _ r _ j=>(((e.r r).a (pF fun _ s _ k=>?_)).a
   (pF fun _ s _ k=>?_)).a (pF fun _ s _ k=>?_)
  ·exact (((l.r r).r s).a k).a (j.r s)
  ·exact (((y.r r).r s).a k).a (j.r s)
  ·exact (((c.r r).r s).a k).a (j.r s)
end Cover
instance:W.modified.HasPi where
 pi':=Cover.pi
 legal_pi':=Cover.legal_pi
 arrow_eval' α hA hA' hα i:=by
  exact ⟨_,arrow_eval (fun j=>(α j).root) i hA (Cover.cH hα) (Cover.cR hα),
   fun p _=>Portal.maps_eval (fun j=>(α j).way p) i
    ((f3 (Cover.cH hα)).a (lA p)) ((f3 hA').a (lA p)) ((f3 (Cover.cW hα)).a (lA p))⟩
 arrow_single' α hA hA' hα i:=by
  exact ⟨_,arrow_single (fun j=>(α j).root) i hA (Cover.cH hα) (Cover.cR hα),
   fun p _=>Portal.maps_single (fun j=>(α j).way p) i
    ((f3 (Cover.cH hα)).a (lA p)) ((f3 hA').a (lA p)) ((f3 (Cover.cW hα)).a (lA p))⟩
end Curve
end Square
end
-- Unit OAI.NumberTheory.RankCircuits.Square.WC.Damage
namespace Square
open NSA Growth HX HX.Obj
open scoped HX.Sizes
namespace Curve.Bundle
variable {G:Scale}{κC:HX.Sig G}{C:HX G κC}{κH:HX.Sig G}{H:HX G κH}{t:Roof G}{W:Curve C H t}
 {X Y Z R:C.Obj}{X' Y' Z' R':HPrime->H.Obj}{p:HPrime}
 {a:W.Bundle X X'}{b:W.Bundle Y Y'}{c:W.Bundle Z Z'}{e:W.Bundle R R'}
section
variable {X₀ Y₀:HPrime->H.Obj}
 {a₀:W.Bundle X X₀}{b₀:W.Bundle Y Y₀}
 {i:∀ p,Hom (X₀ p) (X' p)}{j:∀ p,Hom (Y₀ p) (Y' p)}
 {s:Scale}
def damage (a:W.Bundle X X')(b:W.Bundle Y Y')
  (i:∀ p,Hom (X₀ p) (X' p)) (j:∀ p,Hom (Y₀ p) (Y' p))
  (f:Hom X Y) (p:HPrime):G.R:=
 (Curve.Bundle.prod a b).wear (fun p=>(i p).prod (j p)) f.graph p-a.wear i ⊤ p
set_option synthInstance.maxSize 2048 in
lemma legal_damage:Lg (@damage G _ C _ H t W):=by
 refine lF fun _ _ x=>pF fun _ r1 _ y=>pF fun _ r2 _ l=>
  pF fun _ r3 _ r=>pF fun _ r4 _ v=>pF fun _ r5 _ w=>
  pF fun _ r6 _ p=>pF fun _ r7 _ q=>pF fun _ r8 _ n=>
  pF fun _ r9 _ m=>pF fun _ r10 _ t=>pF fun _ r11 _ k=>?_
 have x:=((((((((((x.r r1).r r2).r r3).r r4).r r5).r r6).r r7).r r8).r r9).r r10).r r11
 have y:=(((((((((y.r r2).r r3).r r4).r r5).r r6).r r7).r r8).r r9).r r10).r r11
 have l:=((((((((l.r r3).r r4).r r5).r r6).r r7).r r8).r r9).r r10).r r11
 have r:=(((((((r.r r4).r r5).r r6).r r7).r r8).r r9).r r10).r r11
 have v:=((((((v.r r5).r r6).r r7).r r8).r r9).r r10).r r11
 have w:=(((((w.r r6).r r7).r r8).r r9).r r10).r r11
 have p:=((((p.r r7).r r8).r r9).r r10).r r11
 have q:=(((q.r r8).r r9).r r10).r r11
 have n:=((n.r r9).r r10).r r11
 have m:=(m.r r10).r r11
 have t:=t.r r11
 have j:=((oP (C:=C)).m x).a y
 have b:=oP (C:=H)
 have a:=((((((legal_prod (W:=W)).m x).a y).a l).a r).a p).a q
 have f:=(((((legal_wear (W:=W)).m x).a l).a v).a p).a n
 have h:=((Hom.legal_graph (C:=C)).m x).a y
 refine (Scale.legal_sub.m ?_).a ((f.a ((Sub.legal_top (C:=C)).m x)).a k)
 refine (((((((legal_wear (W:=W)).m j).a
  (pF fun _ s _ u=>(b.m ((l.r s).a u)).a ((r.r s).a u))).a
  (pF fun _ s _ u=>(b.m ((v.r s).a u)).a ((w.r s).a u))).a a).a
  (pF fun _ s _ u=>?_)).a (h.a t)).a k
 exact ((((((hp3 (C:=H)).m ((v.r s).a u)).a ((l.r s).a u)).a
  ((w.r s).a u)).a ((r.r s).a u)).a ((n.r s).a u)).a ((m.r s).a u)
lemma Spec.damage_eq [W.Sound]{f f'}(hf:a.Spec b p f f')
  (i:∀ p,Hom (X₀ p) (X' p)) (j:∀ p,Hom (Y₀ p) (Y' p)):
  a.damage b i j f p=(f'.image (i p).range).leak (j p).range:=by
 rw [damage,a.wear_top i hf.mem,wear,hf.graph,range_prod_eq,Hom.leak_image]
 have e:f'.graph⊓(i p).range.prod (j p).range =
   f'.graphOver ((i p).range⊓f'.preimage (j p).range):=by
  apply Sub.ext; intro x
  by_cases h:f' x.fst=x.snd <;> simp [h]
 rw [Sub.leak,Sub.leak,e,Hom.dim_graphOver,Hom.dim_graph]
 abel
lemma damage_zero (a:W.Bundle X X')(b:W.Bundle Y Y')
  (f:Hom X Y)(hi:(i p).Surjective)(hj:(j p).Surjective):
  a.damage b i j f p=0:=by
 have etop:(⊤: (X' p).Sub).prod (⊤: (Y' p).Sub)=⊤:=by apply Sub.ext; intro x; simp
 simp [damage,wear,range_prod_eq,hi.range,hj.range,etop]
lemma pole_affordable [C.Compact][W.Sound] (a:W.Bundle X X')(b:W.Bundle Y Y')
  (f:Hom X Y):
  t.r.Mod (a.pole b f) ↔ t.r.Mod ((Curve.Bundle.prod a b).d f.graph):=by
 unfold pole
 rw [vS]
 have m:=a.mod_vol t.fast
 constructor
 ·intro h
  simpa only [sub_sub_cancel] using m.sub h
 ·exact fun h=>m.sub h
namespace Shrink
variable (h:a.Shrink a₀ i s)(k:b.Shrink b₀ j s)
include h k
set_option synthInstance.maxSize 2048 in
lemma legal_damage_p (f:Hom X Y):Lg (a.damage b i j f):=by
 have hx:Lg X₀:=a₀.legal_hot
 have hy:Lg Y₀:=b₀.legal_hot
 have ha:Lg X':=a.legal_hot
 have hb:Lg Y':=b.legal_hot
 have hi:Lg i:=h.legal_i
 have hj:Lg j:=k.legal_i
 exact (((((((((((legal_damage (W:=W)).a (lA X)).a (lA Y)).a ha).a hb).a
  hx).a hy).a (lA a)).a (lA b)).a hi).a hj).a (lA f)
variable [C.Compact][W.Graded]
lemma mod_pole (f:Hom X Y):
  t.r.Mod (a₀.pole b₀ f) ↔ t.r.Mod (a.pole b f):=by
 rw [pole_affordable,pole_affordable]
 exact (h.prod k).mod_degree _
lemma pole_change (f:Hom X Y) (pf:t.r.Mod (a.pole b f)):
  e3 (s.v) (a₀.pole b₀ f) (a.pole b f+Scale.sumOn t.pays (a.damage b i j f)):=by
 have d:=(h.prod k).degree ((a.pole_affordable b f).mp pf)
 have e:=h.volume
 have z:Scale.sumOn t.pays (a.damage b i j f) =
   (Curve.Bundle.prod a b).fee (fun p=>(i p).prod (j p)) f.graph-a.fee i ⊤:=
  Scale.sumOn_sub t.pays ((h.prod k).legal_wear_p _) (h.legal_wear_p _)
 rw [z]
 unfold pole
 have v:=Scale.Tiny.sub (G:=s) e d
 unfold e3
 unfold Scale.Tiny at v
 simp only [vS,vA] at v ⊢
 convert v using 1 <;> abel
lemma pole_eq (f:Hom X Y)(pf:t.r.Mod (a.pole b f))
  (hf:∀ p∈t.pays,((∃ g,a.Spec b p f g)∧(∃ g,a₀.Spec b₀ p f g)) ∨
   ((i p).Surjective∧(j p).Surjective)):
  e3 (s.v) (a₀.pole b₀ f) (a.pole b f):=by
 have d:=h.pole_change k f pf
 have e:Scale.sumOn t.pays (a.damage b i j f)=0:=by
  have:=Scale.count_slim G t.pays
  rw [←reval_zero (HMeasure.count t.pays)]
  refine Scale.sumOn_congr t.pays (h.legal_damage_p k f) ?_ ?_
  ·exact lF (fun _ _ _=>(lA _).plot)
  ·intro p hp
   rcases hf p hp with ⟨⟨g,hg⟩,⟨g₀,hg₀⟩⟩ | ⟨e₁,e₂⟩
   ·rw [hg.damage_eq,Sub.leak_eq_zero]
    have u:=hg.comp (h.spec hp)
    have v:=(k.spec hp).comp hg₀
    rw [Hom.comp_id] at u
    rw [Hom.id_comp] at v
    rw [←Hom.image_top,←Hom.image_comp,u.unique v,Hom.image_comp]
    exact Hom.image_le_range ..
   ·exact damage_zero _ _ _ e₁ e₂
 simpa only [e,vZ,add_zero] using d
end Shrink
end
-- Unit OAI.NumberTheory.RankCircuits.Square.WC.DegreePi
section
variable {I:NSA.Obj.{0}}[G.Small I]
 {A B:I->C.Obj}{A' B':I->HPrime->H.Obj}
 {α:∀ i,W.Bundle (A i) (A' i)}{β:∀ i,W.Bundle (B i) (B' i)}
open IPred
open Classical in
private lemma fl {V:Type*}{S:Space}[Law V S][AllLegal V]{v:I->V}(h:Lg v)(a:V):
 Lg (fun s:IPred I=>fun i=>if i∈s then v i else a):=
 lF fun _ _ m=>pF fun _ r _ i=>plot_ite (legal_truth.m ((((legal_ieval.a (lA I)).a (lA (fixed Prop))).m (m.r r)).a i)) (h.m i) (lA a).plot
open Classical in
private lemma s41 (V:I->X.Sub)(s:IPred I)(i:I)
  (hV:Lg V:=by solve_by_elim[lA,k3]):
  (HX.Obj.Sub.join (fun j=>if j∈plus i s then V j else ⊥)) =
   V i⊔(HX.Obj.Sub.join (fun j=>if j∈s then V j else ⊥)):=by
 apply eq_of_forall_ge_iff
 intro T
 have k:=fun s=>(fl hV ⊥).a (lA s)
 rw [Sub.join_le_iff (k _),sup_le_iff,Sub.join_le_iff (k _)]
 simp [apply_ite (· <= T),or_imp,forall_and]
variable [C.Compact][W.Graded]
variable (a α)
lemma d_direct [t.h.Small I] (f:∀ i,Hom (A i) X)
  (hf:∀ i,∃ f' g g',(α i).Arrow a (f i) f'∧a.Arrow (α i) g g' ∧
   g.comp (f i)=hi3 _ ∧∀ j,j ≠ i->g.comp (f j)=0)
  (U:∀ i,(A i).Sub) (k:t.Speed:=t.fast)
  (hA:Lg A:=by solve_by_elim[lA,k3])(hA':Lg A':=by solve_by_elim[lA,k3])
  (hα:Lg α:=by solve_by_elim[lA,k3])
  (lf:Lg f:=by solve_by_elim[lA,k3])(hU:Lg U:=by solve_by_elim[lA,k3]):
  e3 (t.h.v) (a.d (HX.Obj.Sub.join (fun i=>(f i).image (U i))) k) (Scale.sum (fun i=>(α i).d (U i) k)):=by
 classical
 have:Lg X':=a.legal_hot
 let P (s:IPred I):=HX.Obj.Sub.join (fun i=>if i∈s then (f i).image (U i) else ⊥)
 have e:Lg (fun i=>(f i).image (U i)):=lF fun _ _ j=>
  ((((Hom.legal_image (C:=C)).m (hA.m j)).a (lA X).plot).a (lf.m j)).a (hU.m j)
 have m:=fl e ⊥
 have l:Lg P:=c3 ((((Sub.legal_join (C:=C)).a (lA I)).a (lA (inferInstance:G.Small I))).a (lA X)) m
 have step (s) (i)(hi:i ∉ s):
   e3 (t.h.v) (a.d (P (plus i s)) k) (a.d (P s) k+(α i).d (U i) k):=by
  obtain ⟨f',g,g',hf,hg,h₁,h₂⟩:= hf i
  unfold P
  rw [s41 _ s i e,add_comm]
  refine hf.d_split hg h₁ _ _ (Sub.join_le (fun j=>?_) (m.a (lA s))) k
  split
  ·rw [Hom.image_le_iff]
   intro x _
   rw [Hom.mem_ker,←Hom.comp_apply,h₂ j (by rintro rfl; contradiction)]
   simp
  ·exact bot_le
 simpa [P] using! ipred_eq_sum_thru t.gaps.2.2.le (fun s=>a.d (P s) k) _ step
  (a3 (c3 ((((legal_d (W:=W)).a (lA X)).a a.legal_hot).a (lA a)) l) (k3 (lA k)))
  (a3 (a3 (a3 (a3 (c3 (legal_d (W:=W)) hA) hA') hα) hU) (k3 (lA k)))
variable [W.HasPi][t.r.Small I]
lemma d_pi (U:∀ i,(A i).Sub) (k:t.Speed:=t.fast)
  (hA:Lg A:=by solve_by_elim[lA,k3])(hA':Lg A':=by solve_by_elim[lA,k3])
  (hα:Lg α:=by solve_by_elim[lA,k3])(hU:Lg U:=by solve_by_elim[lA,k3]):
  e3 (t.h.v) ((pi α hA hA' hα).d (Sub.pi U) k) (Scale.sum (fun i=>(α i).d (U i) k)):=by
 have:t.h.Small I:=Scale.Small.mono (inferInstance:t.r.Small I) t.gaps.2.1.le
 rw [Sub.pi_eq_join hA hU]
 refine (pi α).d_direct α (hs3 A) (fun i=>⟨_,_,_,
  arrow_single α i,arrow_eval α i,?_,?_⟩) U k hA hA' hα
  ((((hl3 (C:=C)).a (lA I)).a (lA (inferInstance:G.Small I))).a hA) hU
 ·apply hx3; intro x; simp (disch:=solve_by_elim[lA,k3])
 ·intro j hj
  apply hx3; intro x; simp (disch:=first | exact Ne.symm hj | solve_by_elim[lA,k3])
lemma vol_pi (k:t.Speed:=t.fast)
  (hA:Lg A:=by solve_by_elim[lA,k3])(hA':Lg A':=by solve_by_elim[lA,k3])
  (hα:Lg α:=by solve_by_elim[lA,k3]):
  e3 (t.h.v) ((pi α hA hA' hα).vol k) (Scale.sum (fun i=>(α i).vol k)):=by
 simpa (disch:=solve_by_elim[lA,k3]) using d_pi α (fun _=>⊤) k hA hA' hα (c3 Sub.legal_top hA)
omit [C.Compact] in
private lemma s40 (f:∀ i,Hom (A i) (B i))
  (hA:Lg A)(hB:Lg B)(hf:Lg f):
  (Hom.block f).graph =
   HX.Obj.Sub.join (fun i=>((hs3 A i).prod (hs3 B i)).image (f i).graph):=by
 have gr {U V:C.Obj}(g:Hom U V):g.graph=((hi3 _).pair g).image ⊤:=by
  apply Sub.ext; intro z; simp [Hom.mem_range,El.ext_iff]
 have q:=c3 Sub.legal_top hA
 have k:=(((hl3 (C:=C)).a (lA I)).a (lA (inferInstance:G.Small I))).a hA
 have v:Lg (fun i=>(hs3 A i).image ⊤):=
  lF fun _ _ h=>((((Hom.legal_image (C:=C)).m (hA.m h)).a
   (lA (pI A)).plot).a (k.m h)).a (q.m h)
 rw [gr,←Sub.pi_top hA,Sub.pi_eq_join hA q,Hom.image_join _ v]
 congr 1
 funext i
 rw [gr,←Hom.image_comp,←Hom.image_comp]
 congr 1
 apply hx3; intro x; apply El.ext <;> simp [Hom.block_single hA hB hf]
variable (β)
lemma pole_block (f:∀ i,Hom (A i) (B i)) (k:t.Speed:=t.fast)
  (hA:Lg A:=by solve_by_elim[lA,k3])(hA':Lg A':=by solve_by_elim[lA,k3])
  (hα:Lg α:=by solve_by_elim[lA,k3])
  (hB:Lg B:=by solve_by_elim[lA,k3])(hB':Lg B':=by solve_by_elim[lA,k3])
  (hβ:Lg β:=by solve_by_elim[lA,k3])
  (hf:Lg f:=by solve_by_elim[lA,k3]):
  e3 (t.h.v) ((pi α hA hA' hα).pole (pi β hB hB' hβ) (Hom.block f) k) (Scale.sum (fun i=>(α i).pole (β i) (f i) k)):=by
 have:t.h.Small I:=Scale.Small.mono (inferInstance:t.r.Small I) t.gaps.2.1.le
 unfold pole
 rw [s40 f hA hB hf,
  Scale.sum_sub (f:=fun i=>(α i).vol k)
   (lF fun _ _ h=>((((legal_vol (W:=W)).m (hA.m h)).a
    (hA'.m h)).a (hα.m h)).a (lA k).plot)
   (g:=fun i=>((α i).prod (β i)).d (f i).graph k) (by
    refine lF fun _ _ h=>?_
    have x:=hA.m h
    have y:=hB.m h
    have l:=hA'.m h
    have r:=hB'.m h
    have p:=((((((legal_prod (W:=W)).m x).a y).a l).a r).a (hα.m h)).a (hβ.m h)
    have g:=(((Hom.legal_graph (C:=C)).m x).a y).a (hf.m h)
    exact (((((legal_d (W:=W)).m (((oP (C:=C)).m x).a y)).a
     (pF fun _ s _ k=>((oP (C:=H)).m ((l.r s).a k)).a
      ((r.r s).a k))).a p).a g).a (lA k).plot)]
 have l:=((hl3 (C:=C)).a (lA I)).a (lA (inferInstance:G.Small I))
 have h:=(Curve.Bundle.prod (pi α) (pi β)).d_direct (fun i=>Curve.Bundle.prod (α i) (β i))
  (fun i=>(hs3 A i).prod (hs3 B i))
  (fun i=>⟨_,_,_,(arrow_single α i).prod (arrow_single β i),
   (arrow_eval α i).prod (arrow_eval β i),
   by apply hx3; intro x; apply El.ext <;> simp (disch:=solve_by_elim[lA,k3]),fun j hj=>by
    apply hx3; intro x; apply El.ext <;> simp (disch:=first | exact Ne.symm hj | solve_by_elim[lA,k3])⟩)
  (fun i=>(f i).graph) k (a3 (c3 oP hA) hB)
  (lF fun _ _ x=>pF fun _ r _ p=>((oP (C:=H)).m ((hA'.m (x.r r)).a p)).a ((hB'.m (x.r r)).a p))
  (a3 (a3 (a3 (a3 (a3 (c3 (legal_prod (W:=W)) hA) hB) hA') hB') hα) hβ)
  (a3 (a3 (a3 (a3 (a3 (c3 (hp3 (C:=C)) hA) (k3 (lA _))) hB) (k3 (lA _))) (l.a hA)) (l.a hB))
  (a3 (a3 (c3 (Hom.legal_graph (C:=C)) hA) hB) hf)
 have v:=Scale.Tiny.sub (G:=t.h) (vol_pi α k) h
 unfold e3
 unfold Scale.Tiny at v
 simp only [vS]
 convert v using 1 <;> abel
end
-- Unit OAI.NumberTheory.RankCircuits.Square.WC.PolePi
section
variable {I:NSA.Obj.{0}}[G.Small I]
 {A B:I->C.Obj}{A' B':I->HPrime->H.Obj}
 {α:∀ i,W.Bundle (A i) (A' i)}{β:∀ i,W.Bundle (B i) (B' i)}
open IPred
open Classical in
private lemma s42 (f:I->(Hom X Y)) {s:IPred I}{i:I}(hi:i ∉ s)
  (hf:Lg f:=by solve_by_elim[lA,k3]):
  (Hom.sum (fun j=>if j∈plus i s then f j else 0)) =
   (Hom.sum (fun j=>if j∈s then f j else 0))+f i:=by
 have h:=Hom.sum_add
  (f:=fun j=>if j∈s then f j else 0)
  (g:=fun j=>if j=i then f j else 0)
  (lF fun _ _ k=>plot_ite (legal_truth.m ((legal_ieval_const s).m k)) (hf.m k) (lA _).plot)
  (lF fun _ _ k=>plot_ite (((legal_internal_eq.a (lA I)).m k).a (lA i).plot)
   (hf.m k) (lA _).plot)
 rw [Hom.sum_ite_eq] at h
 rw [←h]
 refine Hom.sum_congr (fun j=>?_)
 by_cases e:j=i <;> simp [e,hi]
variable [C.Compact][W.Graded] (a b)
private lemma po (b:W.Bundle Y Y')(k:t.Speed):
 Lg (fun f:Hom X Y=>a.pole b f k):=
 (f3 (((((((legal_pole (W:=W)).a (lA X)).a (lA Y)).a a.legal_hot).a b.legal_hot).a (lA a)).a (lA b))).a (lA k)
set_option maxHeartbeats 600000 in
lemma pole_sum_le {g:Scale}[g.Small I] (hg:g<=t.h)
  (f:I->(Hom X Y)) (cost:I->G.R) {k:t.Speed}
  (h:∀ i,l3 (g.v) (a.pole b (f i) k) (cost i))
  (hf:Lg f:=by solve_by_elim[lA,k3])(hc:Lg cost:=by solve_by_elim[lA,k3]):
  l3 (g.v) (a.pole b (Hom.sum (fun i=>f i)) k) (Scale.sum cost):=by
 classical
 have:Lg X':=a.legal_hot
 have:Lg Y':=b.legal_hot
 let F (s:IPred I):=Hom.sum (fun i=>if i∈s then f i else 0)
 have step (s) (i)(hi:i ∉ s):
   l3 (g.v) (a.pole b (F (plus i s)) k) (a.pole b (F s) k+cost i):=by
  rw [show F (plus i s)=F s+f i from s42 f hi]
  have p:=tM (G:=t.h) (a.pole_add b (F s) (f i) k) hg
  refine join31 (a:=(a.pole b (F s+f i) k).val)
   (b:=(a.pole b (F s) k+a.pole b (f i) k).val) p (h i) ?_
  simp only [vA]
  exact le_of_eq (by abel)
 have t₁:=ipred_le_sum_thru (hg.trans t.gaps.2.2.le)
  (fun s=>a.pole b (F s) k) cost step
  (c3 (u:=F) (po a b k) (c3 (((((Hom.legal_sum (C:=C)).a (lA I)).a (lA (inferInstance:G.Small I))).a (lA X)).a (lA Y)) (fl hf 0))) hc
 simp [F] at t₁
 have v:=tM (G:=t.h) (a.pole_zero b k) hg
 refine join31 t₁ (d:=0) (c:=(a.pole b 0 k).val) ?_ ?_
 ·exact bound31 v le_rfl
 ·exact le_of_eq (by abel)
lemma pole_sum [t.h.Small I] (f:I->(Hom X Y)) (k:t.Speed:=t.fast)
  (hf:Lg f:=by solve_by_elim[lA,k3]):
  l3 (t.h.v) (a.pole b (Hom.sum (fun i=>f i)) k) (Scale.sum (fun i=>a.pole b (f i) k)):=by
 have:Lg X':=a.legal_hot
 have:Lg Y':=b.legal_hot
 exact a.pole_sum_le b le_rfl f _ (fun _=>by
  unfold l3
  rw [sub_self,max_self]
  exact t.h.tiny_zero) hf (c3 (u:=f) (po a b k) hf)
variable [W.HasPi][t.r.Small I] (α)
private lemma cm {U V T:I->C.Obj}{u:∀ i,Hom (V i) (T i)}{v:∀ i,Hom (U i) (V i)}
 (x:Lg U)(y:Lg V)(z:Lg T)(p:Lg u)(q:Lg v):Lg (fun i=>(u i).comp (v i)):=
 a3 (a3 (a3 (a3 (c3 (hc3 (C:=C)) x) y) z) p) q
private lemma ce (h:Lg A):Lg (fun i=>(hs3 A i).comp (he3 A i)):=
 cm (k3 (lA (pI A))) h (k3 (lA _))
  ((((hl3 (C:=C)).a (lA I)).a (lA (inferInstance:G.Small I))).a h)
  ((((hv3 (C:=C)).a (lA I)).a (lA (inferInstance:G.Small I))).a h)
lemma pole_coords (f:Hom X (pI (fun i=>A i))) (k:t.Speed:=t.fast)
  (hA:Lg A:=by solve_by_elim[lA,k3])(hA':Lg A':=by solve_by_elim[lA,k3])
  (hα:Lg α:=by solve_by_elim[lA,k3]):
  l3 (t.h.v) (a.pole (pi α hA hA' hα) f k) (Scale.sum (fun i=>a.pole (α i) ((he3 A i).comp f) k)):=by
 have:t.h.Small I:=Scale.Small.mono (inferInstance:t.r.Small I) t.gaps.2.1.le
 have:Lg X':=a.legal_hot
 have h:=a.pole_sum_le (pi α) le_rfl
  (fun i=>((hs3 A i).comp (he3 A i)).comp f)
  (fun i=>a.pole (α i) ((he3 A i).comp f) k) (k:=k)
  (fun i=>by rw [ha3]; exact a.pole_before_arrow (arrow_single α i) _ k)
  (cm (k3 (lA X)) (k3 (lA (pI A))) (k3 (lA (pI A))) (ce (C:=C) hA) (k3 (lA f))) (lF fun _ _ j=>
   ((((((((legal_pole (W:=W)).m (lA X).plot).a (hA.m j)).a a.legal_hot.plot).a (hA'.m j)).a (lA a).plot).a (hα.m j)).a
    ((((((hc3 (C:=C)).m (lA X).plot).a (lA (pI A)).plot).a (hA.m j)).a (((((hv3 (C:=C)).a (lA I)).a (lA (inferInstance:G.Small I))).a hA).m j)).a (lA f).plot)).a (lA k).plot)
 rw [←Hom.sum_comp f (ce (C:=C) hA),Hom.sum_single_eval A hA,Hom.id_comp] at h
 exact h
lemma pole_cocoords (f:Hom (pI (fun i=>A i)) X) (k:t.Speed:=t.fast)
  (hA:Lg A:=by solve_by_elim[lA,k3])(hA':Lg A':=by solve_by_elim[lA,k3])
  (hα:Lg α:=by solve_by_elim[lA,k3]):
  l3 (t.h.v) ((pi α hA hA' hα).pole a f k) (Scale.sum (fun i=>(α i).pole a (f.comp (hs3 A i)) k)):=by
 have:t.h.Small I:=Scale.Small.mono (inferInstance:t.r.Small I) t.gaps.2.1.le
 have:Lg X':=a.legal_hot
 have h:=(pi α).pole_sum_le a le_rfl
  (fun i=>f.comp ((hs3 A i).comp (he3 A i)))
  (fun i=>(α i).pole a (f.comp (hs3 A i)) k) (k:=k)
  (fun i=>by rw [←ha3]; exact a.pole_after_arrow (arrow_eval α i) _ k)
  (cm (k3 (lA (pI A))) (k3 (lA (pI A))) (k3 (lA X)) (k3 (lA f)) (ce (C:=C) hA)) (lF fun _ _ j=>
   ((((((((legal_pole (W:=W)).m (hA.m j)).a (lA X).plot).a (hA'.m j)).a a.legal_hot.plot).a (hα.m j)).a (lA a).plot).a
    ((((((hc3 (C:=C)).m (hA.m j)).a (lA (pI A)).plot).a (lA X).plot).a (lA f).plot).a (((((hl3 (C:=C)).a (lA I)).a (lA (inferInstance:G.Small I))).a hA).m j))).a (lA k).plot)
 rw [←Hom.comp_sum f (ce (C:=C) hA),Hom.sum_single_eval A hA,Hom.comp_id] at h
 exact h
lemma pole_pi (f:∀ i,Hom X (A i)) (k:t.Speed:=t.fast)
  (hA:Lg A:=by solve_by_elim[lA,k3])(hA':Lg A':=by solve_by_elim[lA,k3])
  (hα:Lg α:=by solve_by_elim[lA,k3])(hf:Lg f:=by solve_by_elim[lA,k3]):
  l3 (t.h.v) (a.pole (pi α hA hA' hα) (Hom.pi f) k) (Scale.sum (fun i=>a.pole (α i) (f i) k)):=by
 simpa (disch:=solve_by_elim[lA,k3]) using a.pole_coords α (Hom.pi f) k
lemma pole_copi (f:∀ i,Hom (A i) X) (k:t.Speed:=t.fast)
  (hA:Lg A:=by solve_by_elim[lA,k3])(hA':Lg A':=by solve_by_elim[lA,k3])
  (hα:Lg α:=by solve_by_elim[lA,k3])(hf:Lg f:=by solve_by_elim[lA,k3]):
  l3 (t.h.v) ((pi α hA hA' hα).pole a (Hom.copi f) k) (Scale.sum (fun i=>(α i).pole a (f i) k)):=by
 simpa (disch:=solve_by_elim[lA,k3]) using a.pole_cocoords α (Hom.copi f) k
variable (I)
lemma pole_diag (k:t.Speed:=t.fast):
  e3 (t.h.v) (a.pole (a.copow I) (Hom.diag I X) k) (0):=by
 have:Lg X':=a.legal_hot
 have:t.h.Small I:=Scale.Small.mono (inferInstance:t.r.Small I) t.gaps.2.1.le
 have hd:Hom.diag I X=Hom.pi (fun _:I=>hi3 X):=by apply Hom.pi_ext; intro i; apply hx3; intro x; simp (disch:=solve_by_elim[lA,k3])
 rw [hd]
 unfold copow
 have h:=a.pole_pi (fun _:I=>a) (fun _=>hi3 X) k
 rw [Scale.sum_const (I:=I) (a.pole a (hi3 X) k)] at h
 have m:=t.h.small_mod I
 have e:=tM (G:=G) (rA (G:=G) (G.small_mod I)) t.gaps.2.2.le
 have n:t.h.Mod (G.res (hcard I)).val:=by
  simpa only [sub_sub_cancel] using m.sub e.mod
 exact v10 (a.pole_id k) n h (a.pole_nonneg _ _ k)
set_option maxHeartbeats 500000 in
lemma pole_codiag (k:t.Speed:=t.fast):
  e3 (t.h.v) ((a.copow I).pole a (Hom.codiag I X) k) (0):=by
 have:Lg X':=a.legal_hot
 have:t.h.Small I:=Scale.Small.mono (inferInstance:t.r.Small I) t.gaps.2.1.le
 have hd:Hom.codiag I X=Hom.copi (fun _:I=>hi3 X):=by
  refine Hom.pi_left_ext (fun i=>?_) (k3 (lA X))
  rw [Hom.copi_comp_single (k3 (lA X)) (k3 (lA (hi3 X)))]
  apply hx3; intro x; rw [Hom.comp_apply,Hom.id_apply,Hom.codiag_single]
 rw [hd]
 unfold copow
 have h:=a.pole_copi (fun _:I=>a) (fun _=>hi3 X) k
 rw [Scale.sum_const (I:=I) (a.pole a (hi3 X) k)] at h
 have m:=t.h.small_mod I
 have e:=tM (G:=G) (rA (G:=G) (G.small_mod I)) t.gaps.2.2.le
 have n:t.h.Mod (G.res (hcard I)).val:=by
  simpa only [sub_sub_cancel] using m.sub e.mod
 exact v10 (a.pole_id k) n h ((a.copow I).pole_nonneg a _ k)
end
-- Unit OAI.NumberTheory.RankCircuits.Square.WC.Reclip
section
variable (a b) [C.Compact]{k l:t.Speed}
def bump (k:t.Speed) (l:t.Speed:=t.fast):G.R:=
 a.clip ⊥ k-a.clip ⊥ l
lemma legal_bump:Lg (@bump G _ C _ H t W):=by
 refine lF fun _ _ hx=>pF fun _ u _ h=>
  pF fun _ v _ ha=>pF fun _ r _ hk=>pF fun _ s _ hl=>?_
 have x:=(((hx.r u).r v).r r).r s
 have f:=((((legal_clip (W:=W)).m x).a (((h.r v).r r).r s)).a
  ((ha.r r).r s)).a ((Sub.legal_bot (C:=C)).m x)
 exact ((Scale.legal_sub (G:=G)).m (f.a (hk.r s))).a (f.a hl)
lemma clip_mono (h:k.rate<=l.rate) (U:X.Sub):
  a.clip U l<=a.clip U k:=by
 obtain ⟨V,hv⟩:= a.best U l
 rw [hv.clip]
 exact (sub_le_sub_left (mul_le_mul_of_nonneg_right h (U.delta_nonneg V)) _).trans
  (a.le_clip U V k)
lemma bump_nonneg (h:k.rate<=l.rate):0<=a.bump k l:=
 sub_nonneg.mpr (a.clip_mono h ⊥)
lemma le_reclip (h:k.rate<=l.rate) (U V:X.Sub):
  a.d V l-k.rate*U.delta V<=a.d U k+a.bump k l:=by
 unfold d bump
 linarith only [a.clip_mono h V,(abs_le.mp (a.clip_lip U V k)).1]
lemma Best.reclip {a:W.Bundle X X'}{U V:X.Sub}(hv:a.Best U V k)
  (h:k.rate<=l.rate):
  a.d U k+a.bump k l=a.d V l-k.rate*U.delta V:=by
 apply le_antisymm _ (a.le_reclip h U V)
 unfold d bump
 linarith only [hv.clip,a.mark_le_clip V l]
variable [W.Graded]
lemma grade_reclip (h:k.rate<=l.rate) (f:Hom X Y) (U:X.Sub) (V:Y.Sub):
  l3 (t.h.v) (a.d U k+b.d V k) (a.d (f.stop U V) k+b.d (f.pass U V) k+a.pole b f l):=by
 obtain ⟨U',hu⟩:= a.best U k
 obtain ⟨V',hv⟩:= b.best V k
 have e:a.d U k+b.d V k-(a.d (f.stop U V) k+b.d (f.pass U V) k) <=
   a.d U' l+b.d V' l-(a.d (f.stop U' V') l+b.d (f.pass U' V') l):=by
  have p:=mul_le_mul_of_nonneg_left (f.delta_stop_pass U U' V V') k.nonneg
  linarith only [p,hu.reclip h,hv.reclip h,
   a.le_reclip h (f.stop U V) (f.stop U' V'),
   b.le_reclip h (f.pass U V) (f.pass U' V')]
 apply move31 (a.grade b f U' V' l)
 have v:=vL.mpr e
 simp only [vA,vS] at v
 linarith only [v]
lemma pole_mono (h:k.rate<=l.rate) (f:Hom X Y):
  l3 (t.h.v) (a.pole b f k) (a.pole b f l):=by
 have e:=a.grade_reclip (Curve.Bundle.prod a b) h ((hi3 X).pair f) ⊤ ⊥
 have ker:((hi3 X).pair f).ker=⊥:=by apply Sub.ext; intro x; simp [El.ext_iff]; simp +contextual
 rw [Hom.pass_bot,←Hom.graphOver_eq_image,Hom.graphOver_top] at e
 simp [ker] at e
 change l3 (t.h.v) (a.vol k-(Curve.Bundle.prod a b).d f.graph k) (_)
 have i:=a.pole_id l
 have u:=a.pole_pair a b (hi3 X) f l
 have v:=join31 (x:=(a.pole (Curve.Bundle.prod a b) ((hi3 X).pair f) l).val)
  (y:=(a.pole b f l).val) u (bound31 (z:=(a.pole a (hi3 X) l).val-0)
   (x:=(a.pole a (hi3 X) l).val) (y:=0) i le_rfl) (by
    exact le_of_eq (by abel))
 apply join31 e v
 exact le_of_eq (by abel)
end
end Curve.Bundle
end Square
-- Unit OAI.NumberTheory.RankCircuits.Square.WC.Tilt
section
namespace Square
open NSA Growth HX HX.Obj
open scoped HX.Sizes
namespace Curve.Bundle
variable {G:Scale}{κC:HX.Sig G}{C:HX G κC}{κH:HX.Sig G}{H:HX G κH}{t t':Roof G}{W:Curve C H t}{W':Curve C H t'}
 {X:C.Obj}{X' X'':HPrime->H.Obj}
structure Tilt (a:W.Bundle X X') (b:W'.Bundle X X''):Prop where
 same_h:t'.h=t.h
 same_r:t'.r=t.r
 mod_gap (U:X.Sub):t.r.Mod (b.mark U-a.mark U)
 cont {U V:X.Sub}:t.r.Tiny (U.delta V)->
  e3 (t.r.v) (b.mark U-a.mark U) (b.mark V-a.mark V)
namespace Tilt
variable {a:W.Bundle X X'}{b:W'.Bundle X X''}(h:a.Tilt b)
include h
lemma symm:b.Tilt a where
 same_h:=h.same_h.symm
 same_r:=h.same_r.symm
 mod_gap U:=by rw [h.same_r]; simpa only [neg_sub] using (h.mod_gap U).neg
 cont:=by
  rw [h.same_r]
  intro U V e
  change t.r.Tiny ((a.mark U-b.mark U).val-(a.mark V-b.mark V).val)
  have p:t.r.Tiny ((b.mark U-a.mark U).val-(b.mark V-a.mark V).val):=h.cont e
  rw [show a.mark U-b.mark U=-(b.mark U-a.mark U) by abel,
   show a.mark V-b.mark V=-(b.mark V-a.mark V) by abel,
   Scale.R.val_neg,Scale.R.val_neg]
  rw [neg_sub_neg,←neg_sub]
  exact p.neg
variable [C.Compact]
variable {U:X.Sub}
private lemma lower {V:X.Sub}(hv:a.Best U V t.fast):
  b.mark V-a.mark V<=b.clip U t'.fast-a.clip U t.fast:=by
 rw [hv.clip]
 have low:=b.le_clip U V t'.fast
 rw [Roof.rate_fast,h.same_h] at low
 rw [Roof.rate_fast]
 linarith only [low]
omit h in
private lemma trap {x a b:G.R}(ha:a<=x)(hb:x<=b): |x| <= |a|+|b|:=by
 apply abs_le.mpr
 constructor
 ·exact (neg_le_neg (le_add_of_nonneg_right (abs_nonneg b))).trans
   ((neg_abs_le a).trans ha)
 ·exact hb.trans ((le_abs_self b).trans (le_add_of_nonneg_left (abs_nonneg a)))
lemma mod_d_gap (U:X.Sub):t.r.Mod (b.d U-a.d U):=by
 have aux (U:X.Sub):t.r.Mod (b.clip U t'.fast-a.clip U t.fast):=by
  obtain ⟨V,hv⟩:= a.best U t.fast
  obtain ⟨Y,hy⟩:= b.best U t'.fast
  have z:=neg_le_neg (h.symm.lower hy)
  rw [neg_sub,neg_sub] at z
  have m:=(h.mod_gap V).abs.add (h.mod_gap Y).abs
  refine Growth.Grow.trans (Growth.Grow.of_abs_le ?_) m
  exact (vL.mpr (trap (h.lower hv) z)).trans (le_abs_self _)
 unfold d
 simp only [vS]
 rw [sub_sub_sub_comm]
 exact (aux U).sub (aux ⊥)
lemma affordable (U:X.Sub):t'.r.Mod (b.d U) ↔ t.r.Mod (a.d U):=by
 rw [h.same_r]
 have m:=h.mod_d_gap U
 constructor
 ·intro v
  simpa only [vS,sub_sub_cancel] using v.sub m
 ·intro v
  simpa only [vS,sub_add_cancel] using m.add v
variable [W.Sound][W'.Sound]
lemma clip_gap (u:t.r.Mod (a.d U)):
  e3 (t.r.v) (b.clip U t'.fast-a.clip U t.fast) (b.mark U-a.mark U):=by
 obtain ⟨V,hv⟩:= a.best U t.fast
 obtain ⟨Y,hy⟩:= b.best U t'.fast
 have ey:=hy.close ((h.affordable U).mpr u)
 rw [h.same_r] at ey
 have z:=neg_le_neg (h.symm.lower hy)
 rw [neg_sub,neg_sub] at z
 have lo:=Scale.Tiny.neg (G:=t.r) (h.cont (hv.close u))
 have hi:=Scale.Tiny.neg (G:=t.r) (h.cont ey)
 rw [neg_sub] at lo hi
 have m:=lo.abs.add hi.abs
 intro v
 apply m
 refine Growth.Grow.trans v (Growth.Grow.of_abs_le ?_)
 exact (vL.mpr (trap (sub_le_sub_right (h.lower hv) (b.mark U-a.mark U))
  (sub_le_sub_right z _))).trans (le_abs_self _)
lemma degree (u:t.r.Mod (a.d U)):
  e3 (t.r.v) (b.d U-a.d U) (b.mark U-a.mark U):=by
 have z:=h.clip_gap (U:= ⊥) (by rw [d_bot,vZ]; exact t.r.mod_zero)
 rw [mark_bot,mark_bot] at z
 unfold d
 have v:=Scale.Tiny.sub (G:=t.r) (h.clip_gap u) z
 unfold e3
 unfold Scale.Tiny at v
 simp only [vS,vZ] at v ⊢
 convert v using 1 <;> abel
lemma volume :
  e3 (t.r.v) (b.vol-a.vol) (b.mark ⊤-a.mark ⊤):=
 h.degree (a.mod_vol)
end Tilt
end Curve.Bundle
end Square
end
-- Unit OAI.NumberTheory.RankCircuits.Square.WC
section
namespace NSA
open HX HX.Obj
variable {G:Scale}{κH:HX.Sig G}{H:HX G κH}{P:NSA.Obj.{3}}
lemma pg [H.Wealth] {X Y:P->H.Obj}{f:∀ i,Hom (X i) (Y i)}
 (x:Petit X)(y:Petit Y)(k:Petit f):Richly (fun i=>(f i).graph):=by
 refine Sub.rich_petit ⟨a3 (c3 (oP (C:=H)) x.legal) y.legal,(x.small.and y.small).mp ?_⟩
  ⟨lF fun _ _ h=>k.legal.m h,(x.small.and (y.small.and k.small)).mp ?_⟩
 ·intro i j e;rw [eq_of_heq e.1,eq_of_heq e.2]
 ·rintro i j ⟨a,b,c⟩
  exact (show ∀ {U V U' V':H.Obj}{u:Hom U V}{v:Hom U' V'},U=U'->V=V'->u≍v->u.graph≍v.graph from
   by rintro _ _ _ _ _ _ rfl rfl e;rw [eq_of_heq e]) (eq_of_heq a) (eq_of_heq b) c
lemma pt3 {A B:Type*}{D:A→B→Type*}{E:∀ x y,D x y→Type*}
 {S T U V:Space}[Law A S][Law B T][∀ x y,Law (D x y) U][∀ x y z,Law (E x y z) V]
 {f:∀ x y z,E x y z}{x:P→A}{y:P→B}{z:∀ i,D (x i) (y i)}
 (h:Lg f)(a:Petit x)(b:Petit y)(c:Petit z):Petit (fun i=>f (x i) (y i) (z i)):=by
 refine ⟨lF fun _ _ j=>((h.m (a.legal.m j)).a (b.legal.m j)).a (c.legal.m j),
  (a.small.and (b.small.and c.small)).mp ?_⟩
 rintro i j ⟨u,v,w⟩
 exact (show ∀ {i j:A}{s t:B}{p:D i s}{q:D j t},i=j→s=t→p≍q→f i s p≍f j t q from
  by rintro _ _ _ _ _ _ rfl rfl e;rw [eq_of_heq e]) (eq_of_heq u) (eq_of_heq v) w
lemma pt2 {A B:Type*}{S T:Space}[Law A S][Law B T]{f:P→A→B}{x:P→A}
 (a:Petit f)(b:Petit x):Petit (fun i=>f i (x i)):=
 ⟨a3 a.legal b.legal,(a.small.and b.small).mp fun i j e=>by rw [eq_of_heq e.1,eq_of_heq e.2]⟩
end NSA
end
-- Unit OAI.NumberTheory.RankCircuits.Square.Yard.Stage
section
namespace Square
open NSA Growth HX HX.Obj
variable {G:Scale}{κC:HX.Sig G}{C:HX G κC}{A B D:κC.Wire}{X Y Z:C.Obj}
namespace Yard
structure Gate {κC:HX.Sig G}(C:HX G κC) (A:κC.Wire) where
 num:C.Zone A
 den:C.Zone A
 le:den<=num
namespace Gate
abbrev obj (s:Gate C A):C.Obj:=⟨A,s.num,s.den,s.le⟩
abbrev ofObj (X:C.Obj):Gate C X.wire:=⟨X.num,X.den,X.le⟩
instance:Law (Gate C A) (lawSpace C.Obj):=Law.pull obj
instance:AllLegal (Gate C A):=⟨fun s=>lA s.obj⟩
lemma legal_obj:Lg (@obj G _ C):=
 lF fun _ _ hA=>
 pF fun _ r1 _ hs=>
  hs
lemma legal_ofObj:Lg (@ofObj G _ C):=
 lF fun _ _ hA=>
  hA
end Gate
structure Stage (A:κC.Wire) (X:C.Obj) where
 gate:Gate C A
 proj:Hom gate.obj X
namespace Stage
variable (s:Stage A X)
abbrev space {κC:HX.Sig G}(C:HX G κC):=(lawSpace C.Obj).prod C.zoneSpace
instance:Law (Stage A X) (space C):=
 Law.pull (β:=Σ g:Gate C A,Hom g.obj X) (fun s=>⟨s.gate,s.proj⟩)
instance:AllLegal (Stage A X):=
 ⟨fun s I=>⟨lA s.gate I,lA s.proj I⟩⟩
lemma legal_mk:Lg (@mk G _ C):=
 lF fun _ _ hA=>
 pF fun _ r1 _ hX=>
 pF fun _ r2 _ hg=>
 pF fun _ r3 _ hp=>
  ⟨(hg.r r3),hp⟩
lemma legal_gate:Lg (@gate G _ C):=
 lF fun _ _ hA=>
 pF fun _ r1 _ hX=>
 pF fun _ r2 _ ht=>
  ht.1
lemma legal_proj:Lg (@proj G _ C):=
 lF fun _ _ hA=>
 pF fun _ r1 _ hX=>
 pF fun _ r2 _ ht=>
  ht.2
abbrev src:C.Obj:=s.gate.obj
abbrev Good:Prop:=s.proj.Surjective
abbrev ofProj (X:C.Obj) {Y:C.Obj}(f:Hom X Y):Stage X.wire Y:=
 ⟨.ofObj X,f⟩
def pull (U:X.Sub):C.Zone A:=(s.proj.preimage U).zone
def send (R:C.Zone A):X.Sub:=s.proj.image (s.src.hull R)
lemma legal_src:Lg (@src G _ C):=
 lF fun _ _ _=>pF fun _ _ _ _=>pF fun _ _ _ h=>h.1
lemma legal_ofProj:Lg (@ofProj G _ C):=
 lF fun _ _ h=>pF fun _ r _ _=>
  pF fun _ s _ p=>⟨(h.r r).r s,p⟩
lemma legal_pull:Lg (@pull G _ C):=by
 refine lF fun _ _ _=>pF fun _ _ _ hx=>
  pF fun _ r q hs=>pF fun _ v _ hu=>?_
 have hg:Plot (fun i=>(q (v i)).src):=(hs.r v).1
 have hf:Plot (fun i=>(q (v i)).proj):=(hs.r v).2
 exact ((((Hom.legal_preimage (C:=C)).m hg).a ((hx.r r).r v)).a
  hf).a (hu)
lemma legal_send:Lg (@send G _ C):=by
 refine lF fun _ _ _=>pF fun _ _ _ hx=>
  pF fun _ r q hs=>pF fun _ v _ hu=>?_
 have hg:Plot (fun i=>(q (v i)).src):=(hs.r v).1
 have hf:Plot (fun i=>(q (v i)).proj):=(hs.r v).2
 exact ((((Hom.legal_image (C:=C)).m hg).a ((hx.r r).r v)).a
  hf).a (((HX.Obj.legal_hull (C:=C)).m hg).a hu)
lemma pull_top:s.pull ⊤=s.src.num:=by simp [pull]
lemma pull_bot:s.pull ⊥=s.proj.ker.zone:=rfl
lemma pull_mono:Monotone s.pull:=fun _ _ h=>Sub.zone_le.mpr (s.proj.preimage_mono h)
lemma pull_send {R:C.Zone A}(hl:s.pull ⊥ <= R)(hu:R<=s.pull ⊤):
  s.pull (s.send R)=R:=by
 rw [s.pull_top] at hu
 rw [s.pull_bot] at hl
 rw [pull,send,Hom.preimage_image,Sub.zone_sup]
 change _⊔(R⊓s.src.num⊔s.src.den)=_
 rw [inf_of_le_left hu,sup_of_le_left (s.proj.ker.lo.trans hl),sup_of_le_right hl]
variable {s}
namespace Good
lemma le (h:s.Good) {U V}(hu:s.pull U<=s.pull V):U<=V:=by
 rw [←h.image_preimage U,←h.image_preimage V]
 exact s.proj.image_mono (Sub.zone_le.mp hu)
lemma inj (h:s.Good):Function.Injective s.pull:=
 fun _ _ e=>le_antisymm (h.le e.le) (h.le e.ge)
lemma dim (h:s.Good) (U:X.Sub):
  (s.pull U).dim-(s.pull ⊥).dim=U.dim:=by
 have e:(s.pull U).leak (s.pull ⊥)=U.leak ⊥:=by
  unfold pull; rw [Sub.leak_zone,h.leak_preimage]
 rwa [Zone.leak,inf_of_le_right (s.pull_mono bot_le),Sub.leak_bot] at e
end Good
structure Maps (s:Stage A X) (t:Stage B Y) (F:κC.Arr A B) (f:Hom X Y):Prop where
 desc:Descends s.src t.src F
 square:t.proj.comp desc.hom=f.comp s.proj
variable {t:Stage B Y}{v:Stage D Z}{F:κC.Arr A B}{f:Hom X Y}
lemma maps_id (s:Stage A X):s.Maps s (Knobs.id A) (hi3 X):=
 ⟨.id _,by rw [←hi3]; apply hx3; intro x; simp⟩
lemma maps_zero (s:Stage A X) (t:Stage B Y):s.Maps t 0 0:=
 ⟨.zero ..,by change t.proj.comp 0=_; apply hx3; intro x; simp⟩
namespace Maps
lemma eval (h:s.Maps t F f) {o}(x:s.src.El o):
  t.proj (h.desc.hom x)=f (s.proj x):=by simpa using Hom.congr h.square x
lemma add (h:s.Maps t F f) {P g}(k:s.Maps t P g):
  s.Maps t (F+P) (f+g):=by
 refine ⟨h.desc.add k.desc,?_⟩
 apply hx3; intro x
 simp [←h.eval x,←k.eval x,←Hom.apply_add]
 congr 1
 induction x using El.ind
 rw [Descends.hom_view,Descends.hom_view,Descends.hom_view,add_view,view_eq,act_add_map]
 simp
lemma neg (h:s.Maps t F f):s.Maps t (-F) (-f):=by
 refine ⟨h.desc.neg,?_⟩
 apply hx3; intro x
 rw [Hom.comp_apply,Hom.comp_apply,Hom.neg_apply,←h.eval x,←Hom.apply_neg]
 congr 1
 induction x using El.ind
 rw [Descends.hom_view,Descends.hom_view,neg_view,view_eq]
 simp
lemma comp {P g}(k:t.Maps v P g)(h:s.Maps t F f):
  s.Maps v (P.comp F) (g.comp f):=by
 refine ⟨k.desc.comp h.desc,?_⟩
 apply hx3; intro x
 rw [Hom.comp_apply,Descends.hom_apply,k.desc.comp_act h.desc,
  ←Descends.hom_apply,←Descends.hom_apply,k.eval,h.eval]
 simp
lemma stop (h:s.Maps t F f) (U:X.Sub) (V:Y.Sub):
  s.pull (f.stop U V)=(s.pull U).whereIn F (t.pull V):=by
 have e:s.proj.preimage (f.stop U V) =
   s.proj.preimage U⊓h.desc.hom.preimage (t.proj.preimage V):=by
  apply Sub.ext; intro x; simp [h.eval]
 unfold pull
 rw [e,Sub.zone_inf,h.desc.zone_preimage]
 apply Zone.ext; intro x
 simp only [Zone.mem_inf,Zone.mem_whereIn]
 exact ⟨fun ⟨u,_,v⟩=>⟨u,v⟩,fun ⟨u,v⟩=>⟨u,(s.proj.preimage U).hi u,v⟩⟩
lemma leak (h:s.Maps t F f)(hs:s.Good) (U:X.Sub) (V:Y.Sub):
  (f.image U).leak V=((s.pull U).image F).leak (t.pull V):=by
 rw [f.leak_image]
 change U.dim-(f.stop U V).dim=_
 rw [←hs.dim,←hs.dim (f.stop U V),h.stop,Zone.dim_whereIn]
 ring
lemma carries (h:s.Maps t F f)(hs:s.Good) (U:X.Sub) (V:Y.Sub):
  (s.pull U).image F<=t.pull V ↔ f.image U<=V:=by
 rw [←Zone.leak_eq_zero,←Sub.leak_eq_zero,h.leak hs]
lemma pass (h:s.Maps t F f)(hs:s.Good)(ht:t.Good) (U:X.Sub) (V:Y.Sub):
  t.pull (f.pass U V)=(s.pull U).image F⊔t.pull V:=by
 symm
 apply Zone.eq_of_le_of_dim_ge
 ·exact sup_le ((h.carries hs ..).mpr le_sup_left) (t.pull_mono le_sup_right)
 ·have e:=h.leak hs U V
  rw [Sub.leak_eq,Zone.leak_eq] at e
  change (f.pass U V).dim-_=_ at e
  linarith only [e,ht.dim V,ht.dim (f.pass U V)]
end Maps
end Stage
end Yard
end Square
end
-- Unit OAI.NumberTheory.RankCircuits.Square.Yard.StageOps
section
namespace Square
open NSA Growth HX HX.Obj
namespace Yard.Stage
variable {G:Scale}{κC:HX.Sig G}{C:HX G κC}{A B:κC.Wire}{X Y:C.Obj}
 (s:Stage A X) (t:Stage B Y)
abbrev prod:Stage (Knobs.prod A B) (HX.Obj.prod X Y):=
 .ofProj (HX.Obj.prod s.src t.src) (s.proj.prod t.proj)
lemma legal_prod:Lg (@prod G _ C):=by
 refine lF fun _ _ _=>pF fun _ _ _ _=>pF fun _ _ _ hx=>
  pF fun _ u _ hy=>pF fun _ v s hs=>pF fun _ w t ht=>?_
 have a:Plot (fun i=>(s (w i)).src):=(hs.r w).1
 have b:Plot (fun i=>(t i).src):=ht.1
 have f:Plot (fun i=>(s (w i)).proj):=(hs.r w).2
 have k:Plot (fun i=>(t i).proj):=ht.2
 have l:=((hx.r u).r v).r w
 have r:=(hy.r v).r w
 exact ⟨((oP (C:=C)).m a).a b,
  (((((hp3 (C:=C)).m a).a l).a b).a r).a f |>.a k⟩
lemma pull_prod (U:X.Sub) (V:Y.Sub):
  (s.prod t).pull (U.prod V)=(s.pull U).prod (t.pull V):=by
 change ((s.proj.prod t.proj).preimage _).zone =
  ((s.proj.preimage U).prod (t.proj.preimage V)).zone
 congr 1
 apply Sub.ext; intro x; simp
lemma prod_bot :
  (s.prod t).pull ⊥=(s.pull ⊥).prod (t.pull ⊥):=by
 rw [←pull_prod]
 congr 1
lemma prod_top :
  (s.prod t).pull ⊤=(s.pull ⊤).prod (t.pull ⊤):=by
 rw [←pull_prod]
 congr 1
lemma Good.prod {s:Stage A X}{t:Stage B Y}(hs:s.Good)(ht:t.Good):
  (s.prod t).Good:=by
 change (s.proj.prod t.proj).Surjective
 intro o y
 obtain ⟨a,ha⟩:= hs y.fst
 obtain ⟨b,hb⟩:= ht y.snd
 exact ⟨a.pair b,by simp [ha,hb]⟩
lemma maps_fst:(s.prod t).Maps s (Knobs.fst A B) (Hom.fst X Y):=
 ⟨.fst s.src t.src,by
  change s.proj.comp (Hom.fst s.src t.src)=(Hom.fst ..).comp (s.proj.prod t.proj)
  apply hx3; intro x; simp⟩
lemma maps_snd:(s.prod t).Maps t (Knobs.snd A B) (Hom.snd X Y):=
 ⟨.snd s.src t.src,by
  change t.proj.comp (Hom.snd s.src t.src)=(Hom.snd ..).comp (s.proj.prod t.proj)
  apply hx3; intro x; simp⟩
lemma maps_inl:s.Maps (s.prod t) (Knobs.inl A B) (Hom.inl X Y):=
 ⟨.inl s.src t.src,by
  change (s.proj.prod t.proj).comp (Hom.inl s.src t.src)=_
  apply hx3; intro x; apply El.ext <;> simp⟩
lemma maps_inr:t.Maps (s.prod t) (Knobs.inr A B) (Hom.inr X Y):=
 ⟨.inr s.src t.src,by
  change (s.proj.prod t.proj).comp (Hom.inr s.src t.src)=_
  apply hx3; intro x; apply El.ext <;> simp⟩
section
variable {I:NSA.Obj.{0}}[G.Small I]{W:I->κC.Wire}{M:I->C.Obj}
 (P:∀ i,Stage (W i) (M i))
abbrev pi:Stage (Knobs.pi W) (pI (fun i=>M i)):=
 .ofProj (pI (fun i=>(P i).src)) (Hom.block fun i=>(P i).proj)
omit [G.Small I] in
lemma legal_pi:Lg (@pi G _ C):=by
 refine lF fun _ _ hi=>pF fun _ r _ hj=>pF fun _ u _ hw=>
  pF fun _ v _ hm=>pF fun _ w p hp=>?_
 have f:=(((hi.r r).r u).r v).r w
 have g:=((hj.r u).r v).r w
 have s:Plot (fun i j=>(p i j).src):=
  pF fun _ a _ b=>((hp.r a).a b).1
 have e:Plot (fun i j=>(p i j).proj):=
  pF fun _ a _ b=>((hp.r a).a b).2
 exact ⟨(((oI (C:=C)).m f).a g).a s,
  (((((Hom.legal_block (C:=C)).m f).a g).a s).a (hm.r w)).a e⟩
private lemma v27 (hw:Lg W)(hm:Lg M)(hp:Lg P):
  Lg (fun i=>(P i).src)∧Lg (fun i=>(P i).proj):=by
 exact ⟨lF fun _ _ h=>(hp.m h).1,lF fun _ _ h=>(hp.m h).2⟩
lemma pull_pi (U:∀ i,(M i).Sub)
  (hw:Lg W:=by solve_by_elim[lA,k3])(hm:Lg M:=by solve_by_elim[lA,k3])(hp:Lg P:=by solve_by_elim[lA,k3])
  (hu:Lg U:=by solve_by_elim[lA,k3]):
  (pi P).pull (Sub.pi U)=Zone.pi fun i=>(P i).pull (U i):=by
 change ((Hom.block fun i=>(P i).proj).preimage _).zone=_
 obtain ⟨a,b⟩:=v27 P hw hm hp
 have c:=lF (f:=fun i=>(P i).proj.preimage (U i)) fun _ _ h=>
  ((((Hom.legal_preimage (C:=C)).m (a.m h)).a (hm.m h)).a (b.m h)).a (hu.m h)
 rw [Hom.preimage_block_pi a hm b hu,Sub.zone_pi a c]
 rfl
lemma pi_bot
  (hw:Lg W:=by solve_by_elim[lA,k3])(hm:Lg M:=by solve_by_elim[lA,k3])(hp:Lg P:=by solve_by_elim[lA,k3]):
  (pi P).pull ⊥=Zone.pi fun i=>(P i).pull ⊥:=by
 simpa using pull_pi P (fun _=>⊥) hw hm hp (c3 Sub.legal_bot hm)
lemma pi_top
  (hw:Lg W:=by solve_by_elim[lA,k3])(hm:Lg M:=by solve_by_elim[lA,k3])(hp:Lg P:=by solve_by_elim[lA,k3]):
  (pi P).pull ⊤=Zone.pi fun i=>(P i).pull ⊤:=by
 simpa (disch:=solve_by_elim[lA,k3]) using pull_pi P (fun _=>⊤) hw hm hp (c3 Sub.legal_top hm)
lemma good_pi (h:∀ i,(P i).Good)
  (hw:Lg W:=by solve_by_elim[lA,k3])(hm:Lg M:=by solve_by_elim[lA,k3])(hp:Lg P:=by solve_by_elim[lA,k3]):
  (pi P).Good:=by
 change (Hom.block fun i=>(P i).proj).Surjective
 obtain ⟨a,b⟩:=v27 P hw hm hp
 rw [←Hom.range_eq_top_iff,Hom.range_block a hm b]
 simp (disch:=solve_by_elim[lA,k3]) only [fun i=>(h i).range,Sub.pi_top]
lemma maps_eval (i:I)
  (hw:Lg W:=by solve_by_elim[lA,k3])(hm:Lg M:=by solve_by_elim[lA,k3])(hp:Lg P:=by solve_by_elim[lA,k3]):
  (pi P).Maps (P i) (Knobs.eval W i) (he3 M i):=
 ⟨.eval (fun j=>(P j).src) i,by
  change (P i).proj.comp (he3 (fun j=>(P j).src) i) =
   (he3 M i).comp (Hom.block fun j=>(P j).proj)
  obtain ⟨a,b⟩:=v27 P hw hm hp
  apply hx3; intro x
  simp only [Hom.comp_apply,Hom.eval_apply,Hom.eval_block a hm b]⟩
lemma maps_single (i:I)
  (hw:Lg W:=by solve_by_elim[lA,k3])(hm:Lg M:=by solve_by_elim[lA,k3])(hp:Lg P:=by solve_by_elim[lA,k3]):
  (P i).Maps (pi P) (Knobs.single W i) (hs3 M i):=by
 obtain ⟨a,b⟩:=v27 P hw hm hp
 have h:=Descends.single (fun j=>(P j).src) i a
 refine ⟨h,?_⟩
 change (Hom.block fun j=>(P j).proj).comp h.hom=_
 have g:h.hom=hs3 (fun j=>(P j).src) i:=
  Descends.hom_single (i:=i) (A:=fun j=>(P j).src) a
 rw [g]
 apply hx3; intro x
 simp only [Hom.comp_apply,Hom.block_single a hm b]
end
lemma Good.dim_roll [C.Rolls]{s:Stage A X}(hs:s.Good)
  (U:X.Sub) (b:G.R):
  (U.roll b).dim=((s.pull U).roll b).leak (s.pull ⊥):=by
 unfold pull
 have e (R S:s.src.Sub):(R.zone.roll b).leak S.zone=(R.roll b).leak S:=by
  rw [←Sub.leak_zone,Sub.zone_roll,Zone.leak_eq,Zone.leak_eq,
   sup_assoc,sup_eq_right.mpr S.lo]
 rw [e,←s.proj.leak_image,
  s.proj.image_roll,hs.image_preimage,Sub.leak_bot]
end Yard.Stage
end Square
end
-- Unit OAI.NumberTheory.RankCircuits.Square.Yard.Base
namespace Square
open NSA Growth HX HX.Obj
variable {z:Station}{X Y Z:z.C.Obj}{X' Y' Z':HPrime->z.H.Obj}
 {p:HPrime}
section
namespace Yard
structure Back (z:Station) (X:z.C.Obj) (X':HPrime->z.H.Obj) where
 wire:z.sigX.Wire
 cold:Stage wire X
 hot:∀ p,Stage wire (X' p)
 legal_out:Lg X'
 legal_hot':Lg hot
 good:cold.Good
 good_hot {p:HPrime}:z.Has p->(hot p).Good
 size:z.r.Mod X.dim
 cost:z.r.Mod (z.height (cold.pull ⊥))
 flat:z.height (cold.pull ⊤)=0
 bot {p:HPrime}:z.Has p->z.red₂ p (cold.pull ⊥)=(hot p).pull ⊥
 top {p:HPrime}:z.Has p->z.red₂ p (cold.pull ⊤)=(hot p).pull ⊤
namespace Back
abbrev space (z:Station):=
 (lawSpace z.sigX.Wire).prod ((Stage.space z.C).prod
  ((lawSpace HPrime).hom (Stage.space z.H)))
instance:Law (Back z X X') (space z):=
 Law.pull (β:=Σ w,Stage w X × (∀ p,Stage w (X' p))) (fun a=>⟨a.wire,a.cold,a.hot⟩)
instance:AllLegal (Back z X X'):=
 ⟨fun a I=>⟨lA a.wire I,lA a.cold I,a.legal_hot' I⟩⟩
set_option synthInstance.maxSize 2048 in
lemma legal_mk:Lg (@mk z):=
 lF fun _ _ hX=>
 pF fun _ r1 _ hX'=>
 pF fun _ r2 _ hw=>
 pF fun _ r3 _ hc=>
 pF fun _ r4 _ ht=>
 pF fun _ r5 _ hl=>
 pF fun _ r6 _ hm=>
 pF fun _ r7 _ hg=>
 pF fun _ r8 _ hk=>
 pF fun _ r9 _ hs=>
 pF fun _ r10 _ hb=>
 pF fun _ r11 _ hf=>
 pF fun _ r12 _ he=>
 pF fun _ r13 _ hd=>
  ⟨(((((((((((hw.r r3).r r4).r r5).r r6).r r7).r r8).r r9).r r10).r r11).r r12).r r13),((((((((((hc.r r4).r r5).r r6).r r7).r r8).r r9).r r10).r r11).r r12).r r13),(((((((((ht.r r5).r r6).r r7).r r8).r r9).r r10).r r11).r r12).r r13)⟩
lemma legal_wire:Lg (@wire z):=
 lF fun _ _ hX=>
 pF fun _ r1 _ hX'=>
 pF fun _ r2 _ ha=>
  ha.1
lemma legal_cold:Lg (@cold z):=
 lF fun _ _ hX=>
 pF fun _ r1 _ hX'=>
 pF fun _ r2 _ ha=>
  ha.2.1
lemma legal_hot:Lg (@hot z):=
 lF fun _ _ hX=>
 pF fun _ r1 _ hX'=>
 pF fun _ r2 _ ha=>
  ha.2.2
variable (a:Back z X X')(b:Back z Y Y')
lemma height_prod {A B}(U:z.C.Zone A) (V:z.C.Zone B):
  z.height (U.prod V)=z.height U+z.height V:=
 z.Q.ht_prod ..
lemma red_prod {A B}(U:z.C.Zone A) (V:z.C.Zone B):
  z.red₂ p (U.prod V)=(z.red₂ p U).prod (z.red₂ p V):=
 z.Q.red_prod ..
abbrev prod:Back z (HX.Obj.prod X Y) (fun p=>HX.Obj.prod (X' p) (Y' p)) where
 wire:=Knobs.prod a.wire b.wire
 cold:=a.cold.prod b.cold
 hot p:=(a.hot p).prod (b.hot p)
 legal_out:=by
  exact a3 (c3 (oP (C:=z.H)) a.legal_out) b.legal_out
 legal_hot':=by
  have f:=((Stage.legal_prod (C:=z.H)).a (lA a.wire)).a (lA b.wire)
  exact a3 (a3 (a3 (c3 f a.legal_out) b.legal_out) a.legal_hot') b.legal_hot'
 good:=a.good.prod b.good
 good_hot hp:=(a.good_hot hp).prod (b.good_hot hp)
 size:=by rw [dim_prod]; exact a.size.add b.size
 cost:=by rw [Stage.prod_bot,height_prod]; exact a.cost.add b.cost
 flat:=by rw [Stage.prod_top,height_prod,a.flat,b.flat,add_zero]
 bot hp:=by rw [Stage.prod_bot,Stage.prod_bot,red_prod,a.bot hp,b.bot hp]
 top hp:=by rw [Stage.prod_top,Stage.prod_top,red_prod,a.top hp,b.top hp]
def mark' (U:X.Sub):=z.height (a.cold.pull ⊥)-z.height (a.cold.pull U)
def red' (p:HPrime) (U:X.Sub):=(a.hot p).send (z.red₂ p (a.cold.pull U))
lemma legal_prod:Lg (@prod z):=by
 refine lF fun _ _ x=>pF fun _ r1 _ y=>pF fun _ r2 _ u=>
  pF fun _ r3 _ v=>pF fun _ r4 _ p=>pF fun _ r5 _ q=>?_
 have x:=((((x.r r1).r r2).r r3).r r4).r r5
 have y:=(((y.r r2).r r3).r r4).r r5
 have u:=((u.r r3).r r4).r r5
 have v:=(v.r r4).r r5
 have p:=p.r r5
 have a:=(((legal_wire (z:=z)).m x).a u).a p
 have b:=(((legal_wire (z:=z)).m y).a v).a q
 refine ⟨((Knobs.Coherent.legal_prod (K:=z.sigX.toKnobs)).m a).a b,?_,?_⟩
 ·exact ((((((Stage.legal_prod (C:=z.C)).m a).a b).a x).a y).a p.2.1).a q.2.1
 ·have l:=(((legal_hot (z:=z)).m x).a u).a p
  have h:=(((legal_hot (z:=z)).m y).a v).a q
  have d:=((Stage.legal_prod (C:=z.H)).m a).a b
  exact pF fun _ s _ j=>((((d.r s).a ((u.r s).a j)).a ((v.r s).a j)).a
   ((l.r s).a j)).a ((h.r s).a j)
lemma legal_mark':Lg (@mark' z):=by
 refine lF fun _ _ x=>pF fun _ r1 _ y=>pF fun _ r2 _ a=>
  pF fun _ r3 _ u=>?_
 have x:=((x.r r1).r r2).r r3
 have y:=(y.r r2).r r3
 have a:=a.r r3
 have w:=(((legal_wire (z:=z)).m x).a y).a a
 have f:=(((Stage.legal_pull (C:=z.C)).m w).a x).a a.2.1
 have b:=z.legal_height.m w
 exact (Scale.legal_sub.m (b.a (f.a ((Sub.legal_bot (C:=z.C)).m x)))).a (b.a (f.a u))
lemma legal_red':Lg (@red' z):=by
 refine lF fun _ _ x=>pF fun _ r1 _ y=>pF fun _ r2 _ a=>
  pF fun _ r3 _ p=>pF fun _ r4 _ u=>?_
 have x:=(((x.r r1).r r2).r r3).r r4
 have y:=((y.r r2).r r3).r r4
 have a:=(a.r r3).r r4
 have p:=p.r r4
 have w:=(((legal_wire (z:=z)).m x).a y).a a
 have f:=((((Stage.legal_pull (C:=z.C)).m w).a x).a a.2.1).a u
 have v:=((((legal_hot (z:=z)).m x).a y).a a).a p
 exact ((((Stage.legal_send (C:=z.H)).m w).a (y.a p)).a v).a (((z.legal_red₂.m p).a w).a f)
structure Lifts (F:z.sigX.Arr a.wire b.wire) (f:Hom X Y)
  (f':∀ p,Hom (X' p) (Y' p)):Prop where
 cold:a.cold.Maps b.cold F f
 hot {p:HPrime}:z.Has p->(a.hot p).Maps (b.hot p) F (f' p)
section
variable {I:NSA.Obj.{3}}{x:I->z.C.Obj}{y:I->HPrime->z.H.Obj}
 {a:∀ i,Back z (x i) (y i)}{U:∀ i,(x i).Sub}
 (hx:Petit x)(hy:Petit y)(ha:Petit a)(hu:Richly U)
include hx hy ha hu
private lemma rp:Richly (fun i=>(a i).cold.pull (U i)):=by
 have w:=pt3 (legal_wire (z:=z)) hx hy ha
 have c:=pt3 (legal_cold (z:=z)) hx hy ha
 have s:=pt3 (Stage.legal_src (C:=z.C)) w hx c
 exact Sub.rich_zone (Hom.rich_preimage s hx hu (pg s hx (pt3 (Stage.legal_proj (C:=z.C)) w hx c)))
private lemma rm:Reward (fun i=>(a i).mark' (U i)):=by
 have b:Petit (fun i=>z.height ((a i).cold.pull ⊥)):=by
  refine ⟨lF fun _ _ h=>?_,(hx.small.and (hy.small.and ha.small)).mp ?_⟩
  ·have m:=hx.legal.m h
   have d:=ha.legal.m h
   have w:=(((legal_wire (z:=z)).m m).a (hy.legal.m h)).a d
   exact (z.legal_height.m w).a (((((Stage.legal_pull (C:=z.C)).m w).a m).a d.2.1).a ((Sub.legal_bot (C:=z.C)).m m))
  ·rintro i j ⟨u,v,w⟩
   exact (show ∀ {X Y:z.C.Obj}{A B:HPrime->z.H.Obj}{c:Back z X A}{d:Back z Y B},
    X=Y->A=B->c≍d->z.height (c.cold.pull ⊥)≍z.height (d.cold.pull ⊥) from
    by rintro _ _ _ _ _ _ rfl rfl e;rw [eq_of_heq e]) (eq_of_heq u) (eq_of_heq v) w
 exact b.global.reward.sub_penalty (z.penalty_height (pt3 (legal_wire (z:=z)) hx hy ha) (rp hx hy ha hu))
private lemma rr {p:I->HPrime}(hp:Petit p):Richly (fun i=>(a i).red' (p i) (U i)):=by
 have w:=pt3 (legal_wire (z:=z)) hx hy ha
 have t:=pt2 hy hp
 have l:Petit (fun i=>(a i).hot (p i)):=by
  refine ⟨a3 (pt3 (legal_hot (z:=z)) hx hy ha).legal hp.legal,
   (hx.small.and (hy.small.and (ha.small.and hp.small))).mp ?_⟩
  rintro i j ⟨u,v,k,e⟩
  rw [eq_of_heq e]
  exact (show ∀ {X Y:z.C.Obj}{A B:HPrime->z.H.Obj}{c:Back z X A}{d:Back z Y B},
   X=Y->A=B->c≍d->∀ p,c.hot p≍d.hot p from
   by rintro _ _ _ _ _ _ rfl rfl h;rw [eq_of_heq h];intros;rfl) (eq_of_heq u) (eq_of_heq v) k _
 have s:=pt3 (Stage.legal_src (C:=z.H)) w t l
 exact Hom.rich_image s t (Sub.rich_hull s (z.rich_red₂ w (rp hx hy ha hu) hp))
  (pg s t (pt3 (Stage.legal_proj (C:=z.H)) w t l))
end
end Back
end Yard
open Yard
def Station.yard (z:Station):Curve z.C z.H z.roof.double where
 Bundle:=Back z
 space:=Back.space z
 mark':=Back.mark'
 red':=Back.red'
 prod':=Back.prod
 Arrow' a b f f':= ∃ F,a.Lifts b F f f'
 legal_hot':=Back.legal_out
 legal_prod':=Back.legal_prod
 legal_mark':=Back.legal_mark'
 legal_red':=Back.legal_red'
 fertile:=inferInstance
 warm:=inferInstance
 reward_mark':=Back.rm
 rich_red':=fun x y a p u=>Back.rr x y a u p
namespace Yard.Back
variable (a:Back z X X')(b:Back z Y Y')
def label:z.yard.Bundle X X':=a
lemma legal_label:Lg (@label z):=
 lF fun _ _ hX=>
 pF fun _ r1 _ hX'=>
 pF fun _ r2 _ ha=>
  ha
lemma prod_label:(Curve.Bundle.prod a.label b.label)=(a.prod b).label:=rfl
lemma mark (U:X.Sub):
  a.label.mark U=z.height (a.cold.pull ⊥)-z.height (a.cold.pull U):=rfl
lemma red (U:X.Sub):
  a.label.red p U=(a.hot p).send (z.red₂ p (a.cold.pull U)):=rfl
variable {a b}
lemma arrow {f f'}:a.label.Arrow b.label f f' ↔ ∃ F,a.Lifts b F f f':=Iff.rfl
lemma Lifts.arrow {F f f'}(h:a.Lifts b F f f'):a.label.Arrow b.label f f':=⟨_,h⟩
lemma ind {motive:z.yard.Bundle X X'->Prop}
  (label:∀ a:Back z X X',motive a.label) (a:z.yard.Bundle X X'):motive a:=label a
end Yard.Back
end
-- Unit OAI.NumberTheory.RankCircuits.Square.Yard.Sound
section
namespace Yard.Back
variable (a:Back z X X')(b:Back z Y Y')
lemma mark_top:a.label.mark ⊤=z.height (a.cold.pull ⊥):=by
 rw [a.mark,a.flat,sub_zero]
lemma mark_le (U:X.Sub):a.label.mark U<=a.label.mark ⊤:=by
 rw [a.mark_top,a.mark]
 exact sub_le_self _ (z.Q.ht_nonneg ..)
lemma mark_mod (U:X.Sub):z.r.Mod (max (a.label.mark U) 0):=by
 have e:=a.mark_le U
 rw [a.mark_top] at e
 exact mod31 (a.cost.max z.r.mod_zero) (le_max_right ..)
  (max_le_max (vL.mpr e) le_rfl)
lemma pull_red (hp:z.Has p) (U:X.Sub):
  (a.hot p).pull (a.label.red p U)=z.red₂ p (a.cold.pull U):=by
 rw [a.red]
 apply Stage.pull_send
 ·rw [←a.bot hp]
  exact z.Q.red_mono _ (a.cold.pull_mono bot_le)
 ·rw [←a.top hp]
  exact z.Q.red_mono _ (a.cold.pull_mono le_top)
lemma red_top (hp:z.Has p):a.label.red p ⊤=⊤:=by
 apply (a.good_hot hp).inj
 rw [a.pull_red hp,a.top hp]
lemma red_mono (hp:z.Has p):Monotone (a.label.red p):=by
 intro U V h
 apply (a.good_hot hp).le
 rw [a.pull_red hp,a.pull_red hp]
 exact z.Q.red_mono _ (a.cold.pull_mono h)
lemma B2_pos (z:Station):(0:z.G.R) < 2*z.B:=by
 unfold Params.B
 have v:=z.gaps.2.2.2.1.mono (z.gaps.2.2.2.2.1.trans z.gaps.2.2.2.2.2).le
 have lt:1<=z.bar:=by
  apply le_of_not_ge
  intro u
  exact z.gaps.2.1 (Growth.Grow.of_abs_le
   ((abs_of_pos z.gaps.2.2.1).le.trans (u.trans (le_abs_self _))))
 apply mul_pos zero_lt_two
 refine zero_lt_one.trans_le ?_
 rw [←Scale.res_one (G:=z.G)]
 apply (Scale.res_le_iff z.G.mod_one v).mpr
 change z.G.Tiny (max (1-z.bar) 0)
 rw [max_eq_right (sub_nonpos.mpr lt)]
 exact z.G.tiny_zero
lemma dim_red (hp:z.Has p) (U:X.Sub):
  (a.label.red p U).dim=z.G.res z.roof.double.bar*U.dim:=by
 rw [←(a.good_hot hp).dim,a.pull_red hp,←a.bot hp]
 unfold Chassis.red₂
 rw [z.Q.dim_red_pos hp,z.Q.dim_red_pos hp,
  ←mul_sub,a.good.dim,z.roof.res_double]
lemma red_carries {f f'}(hf:a.label.Arrow b.label f f')
  (hp:z.Has p) (U:X.Sub):
  (f' p).image (a.label.red p U)<=b.label.red p (f.image U):=by
 obtain ⟨F,h⟩:= arrow.mp hf
 apply ((h.hot hp).carries (a.good_hot hp) ..).mp
 rw [a.pull_red hp,b.pull_red hp]
 exact z.Q.red_carries _ _ _ _ ((h.cold.carries a.good ..).mpr le_rfl)
instance:z.yard.Sound where
 mod_dim a:=size a
 mark_bot a:=sub_self _
 mark_top a:=by induction a using ind; rw [mark_top]; exact cost _
 mark_upper a:=mark_mod a
 red_top a:=red_top a
 dim_red a:=dim_red a
 red_mono a:=red_mono a
 arrow_zero a b:=⟨_,(a.cold.maps_zero b.cold),fun _=>(a.hot _).maps_zero _⟩
 arrow_add:=by
  intro _ _ _ _ a b f g f' g' hf hg
  obtain ⟨F,h⟩:= hf
  obtain ⟨P,k⟩:= hg
  exact ⟨_,h.cold.add k.cold,fun hp=>(h.hot hp).add (k.hot hp)⟩
 arrow_neg:=by
  intro _ _ _ _ a b f f' hf
  obtain ⟨F,h⟩:= hf
  exact ⟨_,h.cold.neg,fun hp=>(h.hot hp).neg⟩
 arrow_id a:=⟨_,a.cold.maps_id,fun _=>(a.hot _).maps_id⟩
 arrow_comp:=by
  intro _ _ _ _ _ _ a b c f g f' g' hg hf
  obtain ⟨P,k⟩:= hg
  obtain ⟨F,h⟩:= hf
  exact ⟨_,k.cold.comp h.cold,fun hp=>(k.hot hp).comp (h.hot hp)⟩
 arrow_inl a b:=⟨_,a.cold.maps_inl b.cold,fun _=>(a.hot _).maps_inl (b.hot _)⟩
 arrow_inr a b:=⟨_,a.cold.maps_inr b.cold,fun _=>(a.hot _).maps_inr (b.hot _)⟩
 arrow_fst a b:=⟨_,a.cold.maps_fst b.cold,fun _=>(a.hot _).maps_fst (b.hot _)⟩
 arrow_snd a b:=⟨_,a.cold.maps_snd b.cold,fun _=>(a.hot _).maps_snd (b.hot _)⟩
 arrow_red:=by intro _ _ _ _ a b _ _ h p; exact red_carries a b h
private lemma s43 {G κ}{C:HX G κ}[C.Rolls]{A}{U V:C.Zone A}{B m n}
  (u:U.obj.Free B m) (v:V.obj.Free B n) (h:U<=V) (t):
  (V.roll t).leak U=max (B-max t 0) 0*(n-m):=by
 let x:V.obj.Sub:=⟨U,bot_le,h⟩
 have a:x.Free B m:=(x.free_obj).mp u
 have e:(V.obj.rollIm t).zone=V.roll t:=sup_bot_eq _
 rw [←e]
 change (V.obj.rollIm t).zone.leak x.zone=_
 rw [Sub.leak_zone,Sub.leak,inf_comm,a.inf_rollIm v,v.dim_rollIm,a.dim_roll]
 ring
lemma free_red (hp:z.Has p) (U:X.Sub):
  (a.label.red p U).Free (2*z.B) U.dim:=by
 refine ⟨(B2_pos z).le,fun t=>?_⟩
 rw [(a.good_hot hp).dim_roll,a.pull_red hp,←a.bot hp]
 unfold Chassis.red₂
 rw [s43 (z.Q.free_red hp _) (z.Q.free_red hp _)
  (z.Q.red_mono p (a.cold.pull_mono bot_le)),a.good.dim]
instance:z.yard.IsFree where
 free_red a _ hp U:=by rw [z.roof.res_double]; exact free_red a hp U
end Yard.Back
end
-- Unit OAI.NumberTheory.RankCircuits.Square.Yard.Graded
section
namespace Yard.Back
variable {a:Back z X X'}{b:Back z Y Y'}{F:z.sigX.Arr a.wire b.wire}
 {f:Hom X Y}{f':∀ p,Hom (X' p) (Y' p)}
lemma Lifts.rebate (h:a.Lifts b F f f') (U:X.Sub) (V:Y.Sub):
  a.label.rebate b.label f U V=Scale.sumOn z.primes (fun p=>
   2*z.B*((a.cold.pull U).image F).leak (b.cold.pull V) -
    ((z.red₂ p (a.cold.pull U)).image F).leak (z.red₂ p (b.cold.pull V))):=by
 unfold Curve.Bundle.rebate
 have:Lg X':=a.legal_out
 have:Lg Y':=b.legal_out
 refine Scale.sumOn_congr z.primes (a.label.legal_refund_p b.label f U V) ?_ ?_
 ·refine lF fun _ _ p=>?_
  have g:=((z.legal_red₂.m p).a (lA a.wire).plot).a (lA (a.cold.pull U)).plot
  have k:=((z.legal_red₂.m p).a (lA b.wire).plot).a (lA (b.cold.pull V)).plot
  have e:=((((Zone.legal_image (C:=z.H)).a (lA a.wire)).a (lA b.wire)).m g).a (lA F).plot
  exact ((Scale.legal_sub (G:=z.G)).m (lA (2*z.B*((a.cold.pull U).image F).leak (b.cold.pull V))).plot).a
   ((((Zone.legal_leak (C:=z.H)).a (lA b.wire)).m e).a k)
 intro p hp
 rw [(h.arrow.spec hp).refund_eq_bar,z.roof.res_double,h.cold.leak a.good,
  (h.hot hp).leak (a.good_hot hp),a.pull_red hp,b.pull_red hp]
lemma affordable (U:X.Sub)(h:z.h.Mod (a.label.mark U)):
  z.h.Mod (z.height (a.cold.pull U)):=by
 rw [a.mark,vS] at h
 simpa only [sub_sub_cancel] using (a.cost.mono z.gaps.2.2.2.2.1.le).sub h
lemma Lifts.grade (h:a.Lifts b F f f')(U:X.Sub)(V:Y.Sub)
  (hu:z.h.Mod (a.label.mark U))(hv:z.h.Mod (b.label.mark V)):
  l3 (z.h.v) (a.label.mark U+b.label.mark V+a.label.rebate b.label f U V) (a.label.mark (f.stop U V)+b.label.mark (f.pass U V)):=by
 rw [a.mark,b.mark,a.mark,b.mark,h.cold.stop,h.cold.pass a.good b.good,h.rebate]
 have:z.h.Light z.primes:=⟨(z.r.light_mod z.primes).mono z.gaps.2.2.2.2.1.le⟩
 have k:=z.Q.ht_whereIn (a.cold.pull U) F (b.cold.pull V)
 rw [add_mul,one_mul] at k
 apply bound31 (tP (G:=z.h) z.discount
  ((affordable U hu).add (affordable V hv)))
 have e:=vL.mpr k
 simp only [vA,Scale.R.val_mul,vS] at e ⊢
 linarith only [e]
instance:z.yard.Graded where
 grade_mark:=by
  intro _ _ _ _ a b f f' hf
  obtain ⟨F,h⟩:= hf
  exact h.grade
end Yard.Back
end
-- Unit OAI.NumberTheory.RankCircuits.Square.Yard.Pi
section
namespace Yard.Back
variable {I:NSA.Obj.{0}}[z.G.Small I]{W:I->z.sigX.Wire}
lemma height_pi (U:∀ i,z.C.Zone (W i))
  (hw:Lg W:=by solve_by_elim[lA,k3])(hu:Lg U:=by solve_by_elim[lA,k3]):
  z.height (Zone.pi U)=Scale.sum fun i=>z.height (U i):=
 z.Q.ht_pi U
lemma red_pi (U:∀ i,z.C.Zone (W i))
  (hw:Lg W:=by solve_by_elim[lA,k3])(hu:Lg U:=by solve_by_elim[lA,k3]):
  z.red₂ p (Zone.pi U)=Zone.pi fun i=>z.red₂ p (U i):=
 z.Q.red_pi _ U
variable [z.r.Small I]
 {A:I->z.C.Obj}{A':I->HPrime->z.H.Obj}
 (α:∀ i,Back z (A i) (A' i))
private lemma wl (h:Lg α):Lg (fun i=>(α i).wire):=lF fun _ _ x=>(h.m x).1
private lemma cl (h:Lg α):Lg (fun i=>(α i).cold):=lF fun _ _ x=>(h.m x).2.1
private lemma hl (h:Lg α):Lg (fun i=>(α i).hot):=lF fun _ _ x=>(h.m x).2.2
private lemma pu {G:Scale}{K:HX.Sig G}{C:HX G K}{J:NSA.Obj.{0}}{w:J->K.Wire}{a:J->C.Obj}
 {s:∀ i,Stage (w i) (a i)}{u:∀ i,(a i).Sub}(l:Lg w)(m:Lg a)(b:Lg s)(d:Lg u):
 Lg (fun i=>(s i).pull (u i)):=a3 (a3 (a3 (c3 (Stage.legal_pull (C:=C)) l) m) b) d
abbrev pi (hA:Lg A)(hA':Lg A')(hα:Lg α):
  Back z (pI (fun i=>A i)) (fun p=>pI (fun i=>A' i p)) where
 wire:=Knobs.pi (fun i=>(α i).wire)
 cold:=Stage.pi (fun i=>(α i).cold)
 hot p:=Stage.pi (fun i=>(α i).hot p)
 legal_out:=c3 (((oI (C:=z.H)).a (lA I)).a
  (lA (inferInstance:z.G.Small I))) (f3 hA')
 legal_hot':=by
  have e:=(((Stage.legal_pi (C:=z.H)).a (lA I)).a (lA (inferInstance:z.G.Small I))).a (wl α hα)
  exact a3 (c3 e (f3 hA')) (f3 (hl α hα))
 good:=Stage.good_pi _ (fun i=>(α i).good) (wl α hα) hA (cl α hα)
 good_hot hp:=Stage.good_pi _ (fun i=>(α i).good_hot hp) (wl α hα) ((f3 hA').a (lA _)) ((f3 (hl α hα)).a (lA _))
 size:=by
  rw [dim_pi A hA]
  exact budget_sum (fun i=>(α i).size) (c3 (HX.Obj.legal_dim (C:=z.C)) hA)
 cost:=by
  have w:=wl α hα
  have b:=cl α hα
  have u:=pu w hA b (c3 (Sub.legal_bot (C:=z.C)) hA)
  rw [Stage.pi_bot _ w hA b,height_pi _ w u]
  exact budget_sum (fun i=>(α i).cost) (a3 (c3 z.legal_height w) u)
 flat:=by
  have w:=wl α hα
  have b:=cl α hα
  rw [Stage.pi_top _ w hA b,height_pi _ w (pu w hA b (c3 (Sub.legal_top (C:=z.C)) hA))]
  simp [flat,Scale.sum_const]
 bot hp:=by
  have w:=wl α hα
  have b:=cl α hα
  rw [Stage.pi_bot _ w hA b,Stage.pi_bot _ w ((f3 hA').a (lA _)) ((f3 (hl α hα)).a (lA _)),
   red_pi _ w (pu w hA b (c3 (Sub.legal_bot (C:=z.C)) hA))]
  exact congrArg Zone.pi (funext fun i=>(α i).bot hp)
 top hp:=by
  have w:=wl α hα
  have b:=cl α hα
  rw [Stage.pi_top _ w hA b,Stage.pi_top _ w ((f3 hA').a (lA _)) ((f3 (hl α hα)).a (lA _)),
   red_pi _ w (pu w hA b (c3 (Sub.legal_top (C:=z.C)) hA))]
  exact congrArg Zone.pi (funext fun i=>(α i).top hp)
lemma legal_pi:Lg (@pi z):=by
 refine lF fun _ I u=>pF fun _ r1 G g=>pF fun _ r2 _ _=>
  pF fun _ r3 _ x=>pF fun _ r4 _ y=>pF fun _ r5 P w=>
  pF fun _ r6 _ _=>pF fun _ r7 _ _=>pF fun _ r8 _ _=>?_
 have u:=(((((((u.r r1).r r2).r r3).r r4).r r5).r r6).r r7).r r8
 have g:=((((((g.r r2).r r3).r r4).r r5).r r6).r r7).r r8
 have x:=((((x.r r4).r r5).r r6).r r7).r r8
 have y:=(((y.r r5).r r6).r r7).r r8
 have w:=((w.r r6).r r7).r r8
 have a:Plot (fun j i=>(P (r6 (r7 (r8 j))) i).wire):=pF fun _ r _ h=>((w.r r).a h).1
 have c:Plot (fun j i=>(P (r6 (r7 (r8 j))) i).cold):=pF fun _ r _ h=>((w.r r).a h).2.1
 have p:=(((Stage.legal_pi (C:=z.H)).m u).a g).a a
 refine ⟨?_,(((((Stage.legal_pi (C:=z.C)).m u).a g).a a).a x).a c,?_⟩
 ·exact (((Knobs.Coherent.legal_pi (K:=z.sigX.toKnobs)).m u).a
   (pP fun j=>@HX.Sig.arity _ z.sigX _ (G (r2 (r3 (r4 (r5 (r6 (r7 (r8 j)))))))))).a a
 ·refine pF fun _ s _ b=>((p.r s).a (pF fun _ r _ h=>?_)).a (pF fun _ r _ h=>?_)
  ·exact (((y.r s).r r).a h).a (b.r r)
  ·have l:=(((legal_hot (z:=z)).m (((x.r s).r r).a h)).a
    (((y.r s).r r).a h)).a (((w.r s).r r).a h)
   exact l.a (b.r r)
instance:z.yard.HasPi where
 pi':=pi
 legal_pi':=legal_pi (z:=z)
 arrow_eval' α hA hA' hα i:=
  ⟨_,Stage.maps_eval (fun j=>(α j).cold) i (wl α hα) hA (cl α hα),
   fun _=>Stage.maps_eval (fun j=>(α j).hot _) i (wl α hα) ((f3 hA').a (lA _)) ((f3 (hl α hα)).a (lA _))⟩
 arrow_single' α hA hA' hα i:=
  ⟨_,Stage.maps_single (fun j=>(α j).cold) i (wl α hα) hA (cl α hα),
   fun _=>Stage.maps_single (fun j=>(α j).hot _) i (wl α hα) ((f3 hA').a (lA _)) ((f3 (hl α hα)).a (lA _))⟩
end Yard.Back
end
end Square
-- Unit OAI.NumberTheory.RankCircuits.Square.Curve
section
namespace Square
open NSA Growth HX HX.Obj
namespace Station
open Params Chassis Sheets Plates Trial Factory
variable (z:Station)
abbrev curve:Curve z.C z.H z.roof:=z.yard.modified
example:z.curve.Graded:=inferInstance
example:z.curve.IsFree:=inferInstance
example:z.curve.HasPi:=inferInstance
end Station
end Square
end
-- Unit OAI.NumberTheory.RankCircuits.Square.STA.Fit
namespace Square
open NSA Growth HX HX.Obj Yard Curve Curve.Bundle
section
section
variable {G:Scale}{κC:HX.Sig G}{C:HX G κC}{X X' Y Y':C.Obj}
namespace Portal
abbrev mount {U:X.Sub}(π:Hom U.obj Y):Portal X Y:=⟨U.obj,U.inc,π⟩
lemma legal_mount:Lg (@mount G _ C):=by
 refine lF fun _ _ hx=>pF fun _ u _ _=>
  pF fun _ v _ h=>pF fun _ w _ k=>?_
 have a:=((hx.r u).r v).r w
 exact ⟨((Sub.legal_obj (C:=C)).m a).a (h.r w),
  ((Sub.legal_inc (C:=C)).m a).a (h.r w),k⟩
lemma lattice_mount {U:X.Sub}(π:Hom U.obj Y):
  (mount π).lattice=U:=U.inc_range
lemma valid_mount [C.Rolls]{U:X.Sub}(π:Hom U.obj Y) {B:G.R}
  (h:X.rollIm B<=U)(hs:π.Surjective)(hk:π.ker=U.obj.rollIm B):
  (mount π).Valid B where
 injective:=U.inc_injective
 suffix_le:=by rwa [lattice_mount]
 surjective:=hs
 ker:=hk
end Portal
lemma Mounts.maps {U:X.Sub}{V:X'.Sub}
  {π:Hom U.obj Y}{π':Hom V.obj Y'}{f g}(h:Mounts f g π π'):
  (Portal.mount π).Maps (.mount π') f g:=by
 obtain ⟨w,e⟩:= h
 rintro _ _ ⟨a,rfl,rfl⟩
 refine ⟨f.subMap U V w a,?_,?_⟩
 ·change V.inc _=f (U.inc a)
  simp
 ·simpa using Hom.congr e a
namespace Yard.Stage
lemma pull_id (U:X.Sub):
  (ofProj X (hi3 _)).pull U=U.zone:=by
 change ((hi3 X).preimage U).zone=_
 congr 1
 apply Sub.ext; intro x; simp
lemma good_id (X:C.Obj):(ofProj X (hi3 _)).Good:=by
 change (hi3 X).Surjective
 intro _ a
 exact ⟨a,by simp⟩
lemma maps_via_id {π:Hom X Y}{π':Hom X Y'}{f:Hom Y Y'}
  (h:π'=f.comp π):
  (ofProj _ π).Maps (ofProj _ π') (Knobs.id _) f:=by
 refine ⟨.id _,?_⟩
 change π'.comp (hi3 X)=f.comp π
 rw [←h]
 apply hx3; intro x; simp
end Yard.Stage
end
namespace Station
open Params Chassis Sheets Plates Trial Factory
variable (z:Station)
 {x y:Hy ℝ}{A:z.mat}
lemma maps_vx {X Y:z.C.Obj}(π:Hom (z.V x) X)(π':Hom (z.V y) Y)
  {f:Hom X Y}(h:z.Pass x y A)
  (e:π'.comp (z.vx x y A)=f.comp π):
  (Stage.ofProj _ π).Maps (.ofProj _ π') (z.track A) f:=by
 obtain ⟨w,t⟩:= z.vx_wire h
 rw [t] at e
 exact ⟨Zone.desc_map _ _ _ w,e⟩
lemma maps_vy {p}{X Y:z.H.Obj}(π:Hom (z.V₂ x p) X)(π':Hom (z.V₂ y p) Y)
  {f:Hom X Y}(h:z.Pass x y A)(hp:z.Has p)
  (e:π'.comp (z.vy₂ p x y A)=f.comp π):
  (Stage.ofProj _ π).Maps (.ofProj _ π') (z.track A) f:=by
 obtain ⟨w,t⟩:= z.vy₂_wire hp h
 rw [t] at e
 exact ⟨Zone.desc_map _ _ _ w,e⟩
end Station
end
-- Unit OAI.NumberTheory.RankCircuits.Square.STA.Straight
section
namespace Curve.Cover
variable {z:Station}{X Y Z:z.C.Obj}{X' Y' Z':HPrime->z.H.Obj}
 {p:HPrime}
variable {a:Cover z.yard X X'}{b:Cover z.yard Y Y'}
abbrev base (a:Cover z.yard X X'):Back z X a.hot:=a.root
def Straight (a:Cover z.yard X X'):Prop:=
 ∀ ⦃p⦄,z.Has p->(a.way p).lattice=(a.hot p).rollIm (z.B/2)
namespace Straight
variable (h:a.Straight)
include h
lemma prod (k:b.Straight):(a.prod b).Straight:=by
 intro p hp
 change ((a.way p).prod (b.way p)).lattice=(HX.Obj.prod (a.hot p) (b.hot p)).rollIm _
 rw [Portal.lattice_prod,h hp,k hp,Portal.rollIm_prod]
lemma gainAt (hp:z.Has p) (U:X.Sub):a.gainAt U p=0:=by
 have hu:=a.free_red_doubled hp U
 rw [Cover.gainAt,Portal.cross,h hp,hu.inf_rollIm (a.free_doubled hp),hu.dim_roll]
 have e:max (2*z.B-max (z.B/2) 0) 0=3*z.B/2:=by
  have h₂:=Back.B2_pos z
  rw [max_eq_left (by linarith:0<=z.B/2),max_eq_left (by linarith)]
  ring
 change max (2*z.B-max (z.B/2) 0) 0*_-3*z.B/2*_=0
 rw [e,sub_self]
lemma gain (U:X.Sub):a.gain U=0:=by
 unfold Cover.gain
 rw [Scale.sumOn_congr _ (a.legal_gains U)
  (g:=fun _=>0) (lF (fun _ _ _=>(lA _).plot)) (fun p hp=>h.gainAt hp U)]
 rw [Scale.sumOn_const,mul_zero]
lemma mark (U:X.Sub):
  a.label.mark U=z.height (a.base.cold.pull ⊥)-z.height (a.base.cold.pull U):=by
 rw [a.mark_label,h.gain,add_zero]
 rfl
lemma mark_top :
  a.label.mark ⊤=z.height (a.base.cold.pull ⊥):=by
 rw [h.mark,a.base.flat,sub_zero]
lemma clip_le (U:X.Sub) (q:z.roof.Speed):
  a.label.clip U q<=z.height (a.base.cold.pull ⊥):=by
 obtain ⟨V,hv⟩:= a.label.best U q
 rw [hv.clip,h.mark]
 exact (sub_le_self _ (mul_nonneg q.nonneg (U.delta_nonneg V))).trans
  (sub_le_self _ (z.Q.ht_nonneg ..))
lemma clip_top (q:z.roof.Speed):
  a.label.clip ⊤ q=z.height (a.base.cold.pull ⊥):=
 le_antisymm (h.clip_le _ q) (h.mark_top ▸ a.label.mark_le_clip _ q)
lemma vol_le (q:z.roof.Speed):a.label.vol q<=z.height (a.base.cold.pull ⊥):=
 (sub_le_self _ (a.label.clip_bot_nonneg q)).trans (h.clip_le ⊤ q)
lemma le_vol (U:X.Sub) (q:z.roof.Speed):a.label.d U q<=a.label.vol q:=by
 rw [vol,d,d,h.clip_top]
 gcongr
 exact h.clip_le U q
lemma vol_nonneg (q:z.roof.Speed):0<=a.label.vol q:=by simpa using h.le_vol ⊥ q
lemma loss (U:X.Sub) (q:z.roof.Speed):
  a.label.vol q-a.label.d U q<=z.height (a.base.cold.pull U):=by
 rw [vol,d,d,h.clip_top,sub_sub_sub_cancel_right]
 have e:=a.label.mark_le_clip U q
 rw [h.mark] at e
 exact sub_le_comm.mp e
lemma pole_le (k:b.Straight) (f:Hom X Y) (q:z.roof.Speed):
  l3 (z.h.v) (a.label.pole b.label f q+b.label.vol q) (z.height ((a.prod b).base.cold.pull f.graph)):=by
 have w:=a.label.vol_prod b.label q
 rw [a.prod_label] at w
 rw [pole,a.prod_label]
 have m:=vL.mpr ((h.prod k).loss f.graph q)
 apply v6 w
 simp only [vA,vS] at m ⊢
 linarith only [m]
end Straight
end Curve.Cover
end
-- Unit OAI.NumberTheory.RankCircuits.Square.STA.Section
section
namespace Station
open Params Chassis Sheets Plates Trial Factory
variable (z:Station)
private lemma m31 {r G:Scale}{x:Hy ℝ}{y:G.R}(l:r<=G)(m:r.Mod x)(u:0<=y)
 (h:y<=G.res x):r.Mod y.val:=by
 have e:=tM (G:=G) (rA (m.mono l)) l
 have f:r.Mod (G.res x).val:=by simpa only [sub_sub_cancel] using m.sub e.mod
 have k:=vL.mpr u
 rw [vZ] at k
 exact mod31 f k (vL.mpr h)
lemma V_small (x:Hy ℝ):z.r.Mod (z.V x).dim:=
 m31 (z.on_h.2.trans z.on_G.2.1).le z.gaps.2.2.2.1 (z.V x).dim_nonneg (z.dim_V_bound x)
lemma height_bot {A}:z.height (⊥: z.C.Zone A)=0:=z.Q.ht_bot
abbrev secBack (x:Hy ℝ):Back z (z.V x) (z.V₂ x) where
 wire:=z.w
 cold:= .ofProj (z.V x) (hi3 _)
 hot p:= .ofProj (z.V₂ x p) (hi3 _)
 legal_out:=z.legal_V₂.a (lA x)
 legal_hot':=by
  have f:=z.legal_V₂.a (lA x)
  exact lF fun _ _ h=>
   ⟨f.m h,(Hom.legal_id (C:=z.H)).m (f.m h)⟩
 good:=Stage.good_id (z.V x)
 good_hot:=fun {p} _=>Stage.good_id (z.V₂ x p)
 size:=z.V_small x
 cost:=by
  rw [Stage.pull_id]
  change z.r.Mod (z.height (⊥: z.C.Zone z.w))
  rw [height_bot]
  exact z.r.mod_zero
 flat:=by rw [Stage.pull_id]; exact z.ht_v _
 bot _:=by rw [Stage.pull_id,Stage.pull_id]; exact z.Q.red_bot _ (A:=z.w)
 top _:=by rw [Stage.pull_id,Stage.pull_id]; rfl
lemma legal_secBack:Lg z.secBack:=by
 refine lF fun _ _ h=>?_
 have v:=z.legal_V.m h
 refine ⟨(lA z.w).plot,⟨v,(Hom.legal_id (C:=z.C)).m v⟩,?_⟩
 refine pF fun _ r _ k=>?_
 have u:=(z.legal_V₂.m (h.r r)).a k
 exact ⟨u,(Hom.legal_id (C:=z.H)).m u⟩
lemma slice_valid (x:Hy ℝ) (p:HPrime):
  (Portal.mount (z.slice x p)).Valid z.B:=by
 apply Portal.valid_mount
 ·exact (z.V₂ x p).rollIm_anti (by linarith [z.B_pos])
 ·exact z.slice_surj _ _
 ·exact ((z.film x p).obj.rollIm z.B).proj_ker
abbrev secCover (x:Hy ℝ):Cover z.yard (z.V x) (z.Vy x) where
 hot:=z.V₂ x
 root:=(z.secBack x).label
 way p:= .mount (z.slice x p)
 legal_out:=z.legal_Vy.a (lA x)
 legal_way':=by
  have f:Lg x:=lA x
  exact a3 (a3 (a3 (c3 (Portal.legal_mount (C:=z.H))
   (z.legal_V₂.a f)) (z.legal_Vy.a f)) (z.legal_film.a f)) (z.legal_slice.a f)
 valid:=fun {p} _=>z.slice_valid x p
lemma legal_secCover:Lg z.secCover:=by
 refine lF fun _ _ h=>⟨z.legal_V₂.m h,z.legal_secBack.m h,?_⟩
 refine pF fun _ r _ k=>?_
 have a:=h.r r
 exact ((((Portal.legal_mount (C:=z.H)).m ((z.legal_V₂.m a).a k)).a
  ((z.legal_Vy.m a).a k)).a ((z.legal_film.m a).a k)).a ((z.legal_slice.m a).a k)
def sec (x:Hy ℝ):z.curve.Bundle (z.V x) (z.Vy x):=
 (z.secCover x).label
lemma legal_sec:Lg z.sec:=z.legal_secCover
lemma sec_straight (x:Hy ℝ):(z.secCover x).Straight:=by
 intro p _
 exact Portal.lattice_mount (z.slice x p)
lemma sec_pull (x:Hy ℝ) (U:(z.V x).Sub):
  (z.secCover x).base.cold.pull U=U.zone:=Stage.pull_id U
lemma sec_vol (x:Hy ℝ) (k:z.roof.Speed:=z.roof.fast):(z.sec x).vol k=0:=by
 have h:=z.sec_straight x
 have u:=h.vol_le k
 rw [z.sec_pull] at u
 exact le_antisymm (u.trans_eq (z.height_bot (A:=z.w))) (h.vol_nonneg k)
lemma sec_upper {x:Hy ℝ}(U:(z.V x).Sub)
  (k:z.roof.Speed:=z.roof.fast):(z.sec x).d U k<=0:=by
 rw [←z.sec_vol x k]
 exact (z.sec_straight x).le_vol U k
lemma sec_lower {x:Hy ℝ}(U:(z.V x).Sub)
  (k:z.roof.Speed:=z.roof.fast):
  -(z.sec x).d U k<=z.height U.zone:=by
 rw [←zero_sub,←z.sec_vol x k,←z.sec_pull]
 exact (z.sec_straight x).loss U k
lemma secBack_arrow {x y:Hy ℝ}{A}(h:z.Pass x y A):
  (z.secBack x).label.Arrow (z.secBack y).label
   (z.vx x y A) (fun p=>z.vy₂ p x y A):=by
 refine ⟨z.track A,?_,?_⟩
 ·exact z.maps_vx (f:=z.vx x y A) (hi3 _) (hi3 _) h (by apply hx3; intro x; simp)
 ·intro p hp
  exact z.maps_vy (f:=z.vy₂ p x y A) (hi3 _) (hi3 _) h hp (by apply hx3; intro x; simp)
lemma sec_arrow {x y:Hy ℝ}{A}(h:z.Pass x y A):
  (z.sec x).Arrow (z.sec y) (z.vx x y A) (fun p=>z.vy p x y A):=
 ⟨fun p=>z.vy₂ p x y A,z.secBack_arrow h,fun p hp=>
  Mounts.maps (f:=z.vy₂ p x y A) (g:=z.vy p x y A)
   (π:=z.slice x p) (π':=z.slice y p) (z.slice_vy hp h)⟩
lemma sec_mark {x:Hy ℝ}(U:(z.V x).Sub):
  (z.sec x).mark U=-z.height U.zone:=by
 rw [sec,(z.sec_straight x).mark,z.sec_pull,z.sec_pull]
 change z.height (⊥: z.C.Zone z.w)-_=_
 rw [height_bot,zero_sub]
 rfl
lemma secBack_red {x:Hy ℝ}{p}(hp:z.Has p) (U:(z.V x).Sub):
  ((z.secBack x).label.red p U).zone=z.red₂ p U.zone:=by
 let D:=(z.secBack x).label.red p U
 have e:=(z.secBack x).pull_red hp U
 exact (Stage.pull_id D).symm.trans (e.trans (congrArg (z.red₂ p) (z.sec_pull x U)))
lemma sec_red {x:Hy ℝ}(p:HPrime) (U:(z.V x).Sub):
  (z.sec x).red p U =
   (z.slice x p).image ((z.film x p).inc.preimage ((z.secBack x).label.red p U)):=
 rfl
end Station
end
-- Unit OAI.NumberTheory.RankCircuits.Square.STA.Ticket
section
namespace CastFees
end CastFees
open scoped CastFees
namespace Settings
lemma q_log (z:Settings):z.u.Mod z.q.log:=
 z.log_mod _ z.q_mem
end Settings
namespace Station
open Params Chassis Sheets Plates Trial Factory
structure Ticket (z:Station) (s:Slot) (x:Hy ℝ) (i:Hy ℕ):Prop where
 live:z.Live s
 wide:z.Wide x
 seat:z.Seat i
private lemma dr31 (z:Station):z.d < z.r:=
 lt_of_not_ge fun e=>z.gaps_d.2 (z.gaps.2.2.2.1.mono e)
private lemma rg31 (z:Station):z.r<=z.G:=(z.on_h.2.trans z.on_G.2.1).le
private lemma dg31 (z:Station):z.d<=z.G:=(dr31 z).le.trans (rg31 z)
private lemma v39 {z:Station}{s:Slot}(hs:z.Live s):z.d.Mod s.nu:=by
 have e:=hs.mu.2.mul hs.mod.2.1
 rw [←div_eq_mul_inv] at e
 exact mod31 e s.nu_pos.le s.nu_bounds.2
private lemma v40 {z:Station}{s:Slot}(hs:z.Live s):z.d.Mod s.self:=by
 have m:=hs.mod
 have e:=m.2.2.mul ((m.2.2.mul (z.d.mod_one.add z.d.mod_one)).mul m.2.1)
 rw [one_add_one_eq_two,←div_eq_mul_inv] at e
 exact mod31 e s.self_pos.le s.self_bounds.2
private lemma v41 (z:Station):z.d.Mod z.K0:=
 Growth.Grow.weaken z.bound_K0.2
private lemma v43 {z:Station}{i:NSA.fixed Nat}(hi:z.Seat i):
  z.d.Mod (z.fare z.q i):=by
 rw [z.fare_eq]
 exact Scale.Mod.mul hi (z.q_log.mono z.gaps_d.1.le)
private lemma v44 (z:Station) {x:NSA.fixed Real}(l:0<=x) (m:z.d.Mod x):
  z.Seat (z.step z.q x):=by
 have e:=tM (G:=z.G) (z.step_approx z.q_mem l) (dg31 z)
 rw [z.fare_eq] at e
 exact seat31 m e z.q.log_bounds.1
variable {z:Station}{s:Slot}{x:Hy ℝ}{i:Hy ℕ}
@[simp] lemma seat_zero (z:Station):z.Seat 0:=by
 unfold Seat
 rw [hnatCast_zero,z.load_zero]
 exact z.d.mod_zero
end Station
section
open Station
open Params Chassis Sheets Plates Trial Factory
variable {z:Station}{s:Slot}{x:Hy ℝ}{i:Hy ℕ}
private lemma s44 {e:Hy ℤ}(h:z.d.Mod (z.load e)):
  z.Cheap (z.powMat z.q e):=by
 refine Growth.Grow.trans (Growth.Grow.of_abs_le ?_) (h.mul (z.q_log.mono z.gaps_d.1.le))
 rw [abs_of_nonneg (z.price_nonneg _),←z.fare_eq]
 exact z.price_powMat _ _
lemma Params.Seat.cheap (hi:z.Seat i):z.Cheap (z.powMat z.q i):=s44 (z:=z) hi
lemma Params.Seat.cheapNeg (hi:z.Seat i):z.Cheap (z.powMat z.q (-i)):=by
 apply s44
 unfold load
 rw [hintCast_neg,neg_div]
 exact Scale.Mod.neg hi
lemma Params.Seat.neg (hi:z.Seat i):z.d.Mod (z.load (-i)):=by
 unfold load
 rw [hintCast_neg,neg_div]
 exact Scale.Mod.neg hi
end
namespace Station
open Params Chassis Sheets Plates Trial Factory
variable {z:Station}{s:Slot}{x:Hy ℝ}{i:Hy ℕ}
@[simp] lemma fare_zero_exp (z:Station) (p:HPrime):z.fare p 0=0:=by
 rw [z.fare_eq,z.load_zero,zero_mul]
lemma fare_neg_exp (z:Station) (p:HPrime) (e:Hy ℤ):z.fare p (-e)=-z.fare p e:=by
 unfold fare; rw [hintCast_neg]; ring
lemma fare_sub_exp (z:Station) (p:HPrime) (e f:Hy ℤ):
  z.fare p (e-f)=z.fare p e-z.fare p f:=by
 unfold fare; rw [hintCast_sub]; ring
open NSA.Transfer
lemma full_turn (z:Station) (p:HPrime) (e:Hy ℤ):z.Full (z.powMat p e):=by
 unfold powMat
 apply z.full_scalar
 obtain ⟨j,u,v,h,g⟩:=pair_rep_hy z.k p
 obtain ⟨r,w,l⟩:=(rep_std j Int).exists_rep e
 have a:=Prog.models_push _ (fun _:Unit=>StationField) _ _ _ _ _ Prog.models_empty (h.reidx r)
 have b:=Prog.models_push _ (fun _=>Nat.Primes) _ _ _ _ _ a (g.reidx r)
 have c:=Prog.models_push _ (fun _=>Int) _ _ _ _ _ b l
 refine (tr_not (j:=r.stage) _ _ (tr_eq _ (fun i=>(u (r i)).K) _ _
   (fun i=>((v (r i)).val:(u (r i)).K)^w i) (fun _=>0) ?_ ?_)).mpr
   (Filter.Eventually.of_forall fun i=>zpow_ne_zero _ (by exact_mod_cast (v (r i)).2.ne_zero))
 ·exact Prog.rep_read _ _ _ _ _ _ _ c
 ·exact Prog.rep_read _ _ _ _ _ _ _ a
def untwist (z:Station) (i:Hy ℕ) (M:Swatch):=M.twist z.q (-i)
lemma legal_untwist (z:Station):Lg z.untwist:=lF fun _ _ h=>pF fun _ r _ m=>
 ((Swatch.legal_twist.m m).a (lA z.q).plot).a
  (lp3 (fun i:Int=>-i) (lp3 (fun i:Nat=>(i:Int)) (h.r r)))
lemma untwist_at (z:Station) (i M p):
  z.untwist i M p=z.unwind p i (M p):=rfl
lemma Worn.untwist {M}(hm:z.Worn M)(hi:z.Seat i):
  z.Worn (z.untwist i M):=hm.twist _ hi.neg
def perron (z:Station) (s:Slot) (x:Hy ℝ) (i:Hy ℕ):Hom (z.V x) (z.X s):=
 (z.ver s (z.powMat z.q (-i))).comp (z.ev s x)
lemma legal_perron (z:Station):Lg z.perron:=by
  have m:Lg (z.powMat z.q):=by
    unfold Params.powMat Params.scalar
    refine lF fun _ _ h=>?_
    refine Prog.plot_read _ _ _ (Prog.plot_push _ _ (Prog.plot_push _ _ (lA _).plot ?_) (lA _).plot)
    exact Prog.plot_read _ _ _ (Prog.plot_push _ _ (lA _).plot h)
  refine lF fun _ _ s=>pF fun _ r1 _ x=>pF fun _ r2 _ i=>?_
  have s:=(s.r r1).r r2
  have x:=x.r r2
  have a:=z.legal_X.m s
  have u:=m.m (lp3 (fun i:Int=>-i) (lp3 (fun i:Nat=>(i:Int)) i))
  exact (((((hc3 (C:=z.C)).m (z.legal_V.m x)).a a).a a).a
    ((z.legal_ver.m s).a u)).a ((z.legal_ev.m s).a x)
lemma index_untwist {M}(hs:z.Live s)(hi:z.Seat i)(hm:z.Worn M):
  z.index s (z.untwist i M)=z.index s M+z.G.res (z.fare z.q i*s.nu):=by
 rw [untwist,z.index_twist hs hm z.q_mem hi.neg,z.fare_neg_exp,neg_mul,
  Scale.res_neg,sub_neg_eq_add]
namespace Ticket
variable (a:z.Ticket s x i)
include a
lemma turnBack:(z.ver s (z.powMat z.q (-i))).Bijective:=
 z.ver_full a.live a.seat.cheapNeg (z.full_turn ..)
lemma perron_ker:(z.perron s x i).ker=(z.ev s x).ker:=by
 apply Sub.ext; intro x
 simp [perron]
 exact ⟨fun h=>a.turnBack.1 (by simpa),fun h=>by rw [h,Hom.apply_zero]⟩
lemma perron_surj:(z.perron s x i).Surjective:=
 a.turnBack.2.comp (z.ev_surj a.live a.wide.width (le31 (a.live.lt.le.trans a.wide.2)))
end Ticket
end Station
end
-- Unit OAI.NumberTheory.RankCircuits.Square.STA.Deck
section
open scoped CastFees
namespace Station.Ticket
variable {z:Station}{s t:Slot}{x y:Hy ℝ}{i j:Hy ℕ}
 (a:z.Ticket s x i) {p:HPrime}{M N:Swatch}
include a
lemma height_bound :
  z.height (z.perron s x i).ker.zone<=z.G.res (x*s.nu+z.K0*s.self):=by
 rw [a.perron_ker]; exact z.ht_ev a.live a.wide
set_option maxHeartbeats 450000 in
def root:Back z (z.X s) (z.Y₂ s) where
 wire:=z.w
 cold:= .ofProj _ (z.perron s x i)
 hot p:= .ofProj _ (z.ey₂ s p x)
 legal_out:=z.legal_Y₂.a (lA s)
 legal_hot':=by
  refine lF fun _ _ h=>?_
  have v:=(z.legal_V₂.a (lA x)).m h
  exact ⟨v,((z.legal_ey₂.a (lA s)).m h).a (lA x).plot⟩
 good:=a.perron_surj
 good_hot hp:=(z.ey₂_wide a.live hp a.wide).1
 size:=z.V_small _
 cost:=by
  change z.r.Mod (z.height (z.perron s x i).ker.zone)
  have h:0<=z.height (z.perron s x i).ker.zone:=z.Q.ht_nonneg ..
  have m:=(a.wide.1.2.mul (v39 (z:=z) a.live)).add
   ((v41 z).mul (v40 (z:=z) a.live))
  exact m31 (rg31 z) (m.mono (dr31 z).le) h a.height_bound
 flat:=by rw [Stage.pull_top]; exact z.ht_v x
 bot hp:=by
  change z.red₂ _ (z.perron s x i).ker.zone=(z.ey₂ s _ x).ker.zone
  rw [a.perron_ker]
  exact (z.ey₂_wide a.live hp a.wide).2.symm
 top hp:=by rw [Stage.pull_top,Stage.pull_top]
lemma pour_valid (m:Mode)(hp:z.Has p):
  (Portal.mount (z.pour s p i m)).Valid z.B:=
 Portal.valid_mount (z.pour s p i m)
  (z.roll_le_tray a.live hp a.seat m)
  (z.pour_surj a.live hp a.seat m) (z.pour_ker a.live hp a.seat m)
abbrev cover (M:Swatch):Cover z.yard (z.X s) (fun p=>z.Y s p (M p)) where
 hot:=z.Y₂ s
 root:=a.root.label
 way p:= .mount (z.pour s p i (M p))
 legal_out:=a3 (z.legal_Y.a (lA s)) (Swatch.legal_atP.a (lA M))
 legal_way':=by
  refine lF fun _ _ h=>?_
  have q:Lg s:=lA s
  have u:=(Swatch.legal_atP.a (lA M)).m h
  exact ((((Portal.legal_mount (C:=z.H)).m ((z.legal_Y₂.a q).m h)).a
   (((z.legal_Y.a q).m h).a u)).a ((((z.legal_tray.a q).m h).a (lA i).plot).a u)).a
   ((((z.legal_pour.a q).m h).a (lA i).plot).a u)
 valid:=fun {p} hp=>a.pour_valid (M p) hp
def deck (M:Swatch):z.curve.Bundle (z.X s) (fun p=>z.Y s p (M p)):=
 (a.cover M).label
omit a in
lemma legal_deck:Lg (@deck z):=by
  refine lF fun _ _ s=>pF fun _ r1 _ x=>pF fun _ r2 _ i=>
    pF fun _ r3 _ h=>pF fun _ r4 _ m=>?_
  have s:=(((s.r r1).r r2).r r3).r r4
  have x:=((x.r r2).r r3).r r4
  have i:=(i.r r3).r r4
  have h:=h.r r4
  refine ⟨z.legal_Y₂.m s,⟨(lA z.w).plot,⟨z.legal_V.m x,
    ((z.legal_perron.m s).a x).a i⟩,?_⟩,?_⟩
  ·exact pF fun _ r _ j=>⟨(z.legal_V₂.m (x.r r)).a j,
    ((z.legal_ey₂.m (s.r r)).a j).a (x.r r)⟩
  ·refine pF fun _ r _ j=>?_
   have q:=s.r r
   have u:=(Swatch.legal_atP.m (m.r r)).a j
   exact ((((Portal.legal_mount (C:=z.H)).m ((z.legal_Y₂.m q).a j)).a
     (((z.legal_Y.m q).a j).a u)).a ((((z.legal_tray.m q).a j).a (i.r r)).a u)).a
     ((((z.legal_pour.m q).a j).a (i.r r)).a u)
lemma straight:(a.cover (z.untwist i .canon)).Straight:=by
 intro p hp
 change (Portal.mount (z.pour s p i _)).lattice=(z.Y₂ s p).rollIm _
 rw [Portal.lattice_mount,z.untwist_at]
 exact z.tray_unwind a.live hp a.seat
lemma arrow (b:z.Ticket t y j)
  {f:Hom (z.X s) (z.X t)}{f':∀ p,Hom (z.Y s p (M p)) (z.Y t p (N p))}
  (g:∀ p,Hom (z.Y₂ s p) (z.Y₂ t p)) (h:a.root.label.Arrow b.root.label f g)
  (hm:∀ p,z.Has p->Mounts (g p) (f' p) (z.pour s p i (M p)) (z.pour t p j (N p))):
  (a.deck M).Arrow (b.deck N) f f':=
 ⟨g,h,fun p hp=>(hm p hp).maps⟩
lemma spec (b:z.Ticket t y j)(hp:z.Has p)
  {f:Hom (z.X s) (z.X t)}{f':Hom (z.Y s p (M p)) (z.Y t p (N p))}
  (g:∀ p,Hom (z.Y₂ s p) (z.Y₂ t p)) (h:a.root.label.Arrow b.root.label f g)
  (hm:Mounts (g p) f' (z.pour s p i (M p)) (z.pour t p j (N p))):
  (a.deck M).Spec (b.deck N) p f f':=
 Cover.spec (a:=a.cover M) (b:=b.cover N) (h.spec hp) hm.maps
lemma shrink (hm:z.Worn M)(hn:z.Worn N)(h:z.Under s M N):
  (a.deck N).Shrink (a.deck M) (fun p=>z.changeY s p (M p) (N p)):=
 (a.cover N).shrink (a.cover M).way (a.cover M).legal_out (a.cover M).legal_way'
  (a.cover M).valid (fun p=>z.changeY s p (M p) (N p))
   (((z.legal_change.a (lA s)).a (lA M)).a (lA N))
  (fun p hp=>(z.pour_sub a.live hp a.seat (hm p hp) (hn p hp) (h p hp)).maps)
lemma spec_sub (hp:z.Has p)(hm:z.Valid (M p))(hn:z.Valid (N p))
  (h:z.Sub s p (M p) (N p)):
  (a.deck M).Spec (a.deck N) p (hi3 _) (z.changeY s p (M p) (N p)):=
 a.spec a hp _ a.root.label.arrow_id (z.pour_sub a.live hp a.seat hm hn h)
end Station.Ticket
end
-- Unit OAI.NumberTheory.RankCircuits.Square.STA.Ascend
section
open scoped CastFees
namespace Station.Ticket
variable {z:Station}{s t:Slot}{x y:Hy ℝ}{i j:Hy ℕ}
 (a:z.Ticket s x i) {p:HPrime}{M N:Swatch}
include a
private lemma s45 (b:z.Ticket s y j) {A}(h:z.Pass x y A)
  (f:Hom (z.X s) (z.X s))
  (sq:(z.ver s (z.powMat z.q (-j))).comp (z.ver s A) =
   f.comp (z.ver s (z.powMat z.q (-i)))):
  a.root.label.Arrow b.root.label f (fun p=>z.ver₂ s p A):=by
 have cold:(z.perron s y j).comp (z.vx x y A)=f.comp (z.perron s x i):=by
  rw [perron,perron,ha3,z.ev_vx a.live h,←ha3,sq,ha3]
 exact ⟨z.track A,
  z.maps_vx (z.perron s x i) (z.perron s y j) (f:=f) h cold,
  fun {p} hp=>z.maps_vy (z.ey₂ s p x) (z.ey₂ s p y)
   (f:=z.ver₂ s p A) h hp (z.ey₂_vy₂ a.live hp h)⟩
lemma arrow_ver (b:z.Ticket s y i)(hm:z.Worn M)(hn:z.Worn N)
  {A}(ha:z.OK A)(hxy:l3 (z.sharp.v) (x+z.ht A) (y))
  (k:∀ p,z.Has p->z.FliesV s p (M p) (N p) A):
  (a.deck M).Arrow (b.deck N) (z.ver s A)
   (fun p=>z.verY s p (M p) (N p) A):=by
 have h:z.Pass x y A:=⟨a.wide.width,b.wide.width,ha,hxy⟩
 exact a.arrow b _ (a.s45 b h _ (z.ver_scalar_comm a.live a.seat.cheapNeg h.cheap).symm)
  (fun p hp=>z.pour_ver a.live hp a.seat (hm p hp) (hn p hp) ha (k p hp))
section
variable (b:z.Ticket s y j)(hij:i<=j)(hxy:l3 (z.sharp.v) (x+(z.fare z.q j-z.fare z.q i)) (y))
include b hij hxy
private lemma s46 :
  a.root.label.Arrow b.root.label (hi3 _)
   (fun p=>z.ver₂ s p (z.powMat z.q (j-i))):=by
 have h:z.Pass x y (z.powMat z.q (j-i)):=by
  have e:((j-i:Hy ℕ):Hy ℤ)=j-i:=by
   apply eq_sub_of_add_eq
   rw [←hnatCast_add,tsub_add_cancel_of_le hij]
  rw [←z.fare_sub_exp,←e] at hxy
  rw [←e]
  refine ⟨a.wide.width,b.wide.width,z.ok_powMat ..,move31 hxy ?_⟩
  exact sub_le_sub_right (add_le_add le_rfl (z.ht_powMat z.q (j-i))) _
 refine a.s45 b h _ ?_
 rw [←z.ver_mul a.live b.seat.cheapNeg h.cheap,
  ←z.powMat_add,←add_sub_assoc,neg_add_cancel,zero_sub,Hom.id_comp]
lemma ascend (hm:z.Worn M):
  (a.deck M).Arrow (b.deck M) (hi3 _) (fun _=>hi3 _):=
 a.arrow b _ (a.s46 b hij hxy)
  (fun p hp=>z.pour_more a.live hp a.seat b.seat (hm p hp) hij)
lemma spec_ascend (hp:z.Has p)(hm:z.Valid (M p)):
  (a.deck M).Spec (b.deck M) p (hi3 _) (hi3 _):=
 a.spec b hp _ (a.s46 b hij hxy) (z.pour_more a.live hp a.seat b.seat hm hij)
end
lemma arrow_ev (hy:z.Width y)(h:l3 (z.sharp.v) (y+z.fare z.q i) (x)):
  (z.sec y).Arrow (a.deck .canon) (z.ev s y) (fun p=>z.ey s p y):=by
 have ha:z.Pass y x (z.powMat z.q i):=
  ⟨hy,a.wide.width,z.ok_powMat ..,move31 h
   (sub_le_sub_right (add_le_add le_rfl (z.ht_powMat z.q i)) _)⟩
 have cold:(z.perron s x i).comp (z.vx y x (z.powMat z.q i)) =
   (z.ev s y).comp (hi3 _):=by
  rw [perron,ha3,z.ev_vx a.live ha,←ha3,
   ←z.ver_mul a.live a.seat.cheapNeg ha.cheap,←z.powMat_add,neg_add_cancel,
   z.powMat_zero,z.ver_one a.live,Hom.id_comp,Hom.comp_id]
 refine ⟨fun p=>(z.ver₂ s p (z.powMat z.q i)).comp (z.ey₂ s p y),?_,?_⟩
 ·refine ⟨z.track (z.powMat z.q i),
   z.maps_vx (hi3 (z.V y)) (z.perron s x i) (f:=z.ev s y) ha cold,?_⟩
  intro p hp
  exact z.maps_vy (hi3 (z.V₂ y p)) (z.ey₂ s p x)
   (f:=(z.ver₂ s p (z.powMat z.q i)).comp (z.ey₂ s p y)) ha hp
   (by rw [Hom.comp_id,z.ey₂_vy₂ a.live hp ha])
 ·intro p hp
  exact (z.pour_ey a.live hp a.seat hy).maps
section
variable (b:z.Ticket t x i)(ht:t<=s)
include b ht
private lemma s47 :
  a.root.label.Arrow b.root.label (z.res s t) (fun p=>z.res₂ s t p):=by
 have cold:z.perron t x i=(z.res s t).comp (z.perron s x i):=by
  rw [perron,perron,←ha3,z.res_ver a.live ht a.seat.cheapNeg,
   ha3,z.res_ev a.live ht a.wide.width]
 exact ⟨Knobs.id z.w,Stage.maps_via_id cold,fun {p} hp=>
  Stage.maps_via_id (z.res₂_ey₂ a.live ht hp a.wide.width).symm⟩
lemma arrow_res (hm:z.Worn M):
  (a.deck M).Arrow (b.deck M) (z.res s t) (fun p=>z.resY s t p (M p)):=
 a.arrow b _ (a.s47 b ht) (fun p hp=>z.pour_res a.live ht hp a.seat (hm p hp))
lemma spec_res' (hp:z.Has p)(hm:z.Valid (M p)):
  (a.deck M).Spec (b.deck M) p (z.res s t) (z.resY s t p (M p)):=
 a.spec b hp _ (a.s47 b ht) (z.pour_res a.live ht hp a.seat hm)
end
lemma spec_id (b:z.Ticket s y j)(hp:z.Has p)(hm:z.Valid (M p)):
  (a.deck M).Spec (b.deck M) p (hi3 _) (hi3 _):=by
 obtain ⟨k,hk,hi,hj⟩: ∃ k,z.Seat k∧i<=k∧j<=k:=by
  rcases le_total i j with h|h
  ·exact ⟨j,b.seat,h,le_rfl⟩
  ·exact ⟨i,a.seat,le_rfl,h⟩
 have u:=z.fare_nonneg z.q k
 have c:z.Ticket s (x+y+z.fare z.q k) k:=⟨a.live,
  ⟨⟨add_nonneg (add_nonneg a.wide.1.1 b.wide.1.1) u,
   (a.wide.1.2.add b.wide.1.2).add (v43 (z:=z) hk)⟩,
   by linarith only [a.wide.2,b.wide.1.1,u]⟩,hk⟩
 apply (b.spec_ascend c hj (le31 (by linarith only [a.wide.1.1,z.fare_nonneg z.q j])) hp hm).via_mono
 ·intro _ _ _; simp
 ·rw [Hom.id_comp,Hom.id_comp]
  exact a.spec_ascend c hi (le31 (by linarith only [b.wide.1.1,z.fare_nonneg z.q i])) hp hm
lemma spec_res (b:z.Ticket t y j)(ht:t<=s)(hp:z.Has p)(hm:z.Valid (M p)):
  (a.deck M).Spec (b.deck M) p (z.res s t) (z.resY s t p (M p)):=by
 have c:z.Ticket t x i:=⟨b.live,a.wide,a.seat⟩
 simpa only [Hom.id_comp] using (c.spec_id b hp hm).comp (a.spec_res' c ht hp hm)
lemma spec_ev (hy:z.Width y)(hp:z.Has p):
  (z.sec y).Spec (a.deck .canon) p (z.ev s y) (z.ey s p y):=by
 have u:=z.fare_nonneg z.q i
 have b:z.Ticket s (x+y+z.fare z.q i) i:=⟨a.live,
  ⟨⟨add_nonneg (add_nonneg a.wide.1.1 hy.1) u,
   (a.wide.1.2.add hy.2).add (v43 (z:=z) a.seat)⟩,
   by linarith only [a.wide.2,hy.1,u]⟩,a.seat⟩
 have h:=(b.arrow_ev hy (le31 (by linarith only [a.wide.1.1]))).spec hp
 have e:=(b.spec_id a hp (z.worn_canon p hp)).comp h
 erw [Hom.id_comp,Hom.id_comp] at e
 exact e
end Station.Ticket
end
-- Unit OAI.NumberTheory.RankCircuits.Square.STA.Rent
section
open scoped CastFees
namespace Station.Ticket
variable {z:Station}{s t:Slot}{x y:Hy ℝ}{i j:Hy ℕ}
 (a:z.Ticket s x i) {p:HPrime}{M N:Swatch}
include a
def base:=(a.deck (z.untwist i .canon)).vol
lemma pull_bot :
  (a.root.cold.pull ⊥: z.C.Zone z.w)=(z.ev s x).ker.zone:=by
 change (z.perron s x i).ker.zone=_
 rw [a.perron_ker]
lemma pull_top :
  (a.root.cold.pull ⊤: z.C.Zone z.w)=z.v x:=by rw [Stage.pull_top]; rfl
lemma base_le (U:(z.X s).Sub):
  a.base<=z.height (a.root.cold.pull U)+z.roof.fast.rate*U.dim:=by
 have h:=a.straight.loss U z.roof.fast
 have d:=le_trans (le_abs_self _) ((a.cover (z.untwist i .canon)).label.abs_d_le U)
 exact (sub_le_iff_le_add.mp h).trans (add_le_add le_rfl d)
lemma base_eq: ∃ U,
  a.base=z.height (a.root.cold.pull U)+z.roof.fast.rate*U.dim:=by
 obtain ⟨U,h⟩:= (a.cover (z.untwist i .canon)).label.best ⊥ z.roof.fast
 refine ⟨U,?_⟩
 rw [base,deck,vol,Bundle.d,a.straight.clip_top,h.clip,a.straight.mark]
 rw [HX.Obj.Sub.bot_delta,←sub_add,sub_sub_cancel]
 rfl
lemma base_le_base_code {t}(b:z.Ticket t x j)
  (ec:(z.ev s x).ker=(z.ev t x).ker):a.base<=b.base:=by
 obtain ⟨U,h⟩:= b.base_eq
 let R:z.C.Zone z.w:=b.root.cold.pull U
 let V:=a.root.cold.send R
 have bot:a.root.cold.pull ⊥=b.root.cold.pull ⊥:=
  by rw [a.pull_bot,b.pull_bot,ec]
 have top:a.root.cold.pull ⊤=b.root.cold.pull ⊤:=
  a.pull_top.trans b.pull_top.symm
 have e:a.root.cold.pull V=R:=by
  apply Stage.pull_send
  ·rw [bot]; exact b.root.cold.pull_mono bot_le
  ·rw [top]; exact b.root.cold.pull_mono le_top
 have d:V.dim=U.dim:=by
  rw [←a.root.good.dim,e,bot,←b.root.good.dim];rfl
 have l:=a.base_le V
 rw [e,d] at l
 exact l.trans_eq h.symm
lemma base_le_base (b:z.Ticket s x j):a.base<=b.base:=
 a.base_le_base_code b rfl
lemma shift_under (hm:z.Worn M)(hn:z.Worn N)(h:z.Under s M N):
  e3 (z.r.v) ((a.deck M).vol-z.index s M) ((a.deck N).vol-z.index s N):=by
 have shr:=a.shrink hm hn h
 have eq:(a.deck N).fee (fun p=>z.changeY s p (M p) (N p)) ⊤ =
   z.index s N-z.index s M:=by
  rw [z.index_change a.live hm hn h]
  have u:=(a.cover M).legal_out
  have v:=(a.cover N).legal_out
  refine Scale.sumOn_congr z.primes (shr.legal_wear_p ⊤) ?_ (fun p hp=>?_)
  ·refine lF fun _ _ k=>?_
   exact (((Sub.legal_leak (C:=z.H)).m (v.m k)).a ((Sub.legal_top (C:=z.H)).m (v.m k))).a
    ((((Hom.legal_range (C:=z.H)).m (u.m k)).a (v.m k)).a (shr.legal_i.m k))
  rw [wear,(a.deck N).red_top hp]
 have e:=shr.volume
 rw [eq] at e
 apply v4 e
 simp only [vS]
 exact le_of_eq (congrArg abs (by abel))
lemma shift (hm:z.Worn M)(hn:z.Worn N):
  e3 (z.r.v) ((a.deck M).vol-z.index s M) ((a.deck N).vol-z.index s N):=by
 obtain ⟨O,ho,h,k⟩:= common_upper s hm hn
 apply chain31 (a.shift_under hm ho h)
 exact v4 (a.shift_under hn ho k) (abs_sub_comm ..).le
def rent:z.G.R:=
 a.base-z.G.res' (x*s.nu) ((a.wide.1.2.mul (v39 (z:=z) a.live)).mono (dg31 z))
omit a in
private lemma nu31:Lg Slot.nu:=lF fun _ _ h=>
  pJ (· * ·) (lp3 Stamp.t h)
    (pJ (·-·) (lp3 (·⁻¹) (lp3 Band.a (lp3 Stamp.toBand h)))
      (lp3 (·⁻¹) (lp3 Band.b (lp3 Stamp.toBand h))))
omit a in
private lemma mu31:Lg Slot.mu:=lF fun _ _ h=>
  pJ (· * ·) (lp3 Stamp.t h) (lp3 Band.ell (lp3 Stamp.toBand h))
omit a in
lemma legal_rent:Lg (@rent z):=by
  refine lF fun _ _ s=>pF fun _ r1 _ x=>pF fun _ r2 _ i=>
    pF fun _ r3 a h=>?_
  have s:=((s.r r1).r r2).r r3
  have x:=(x.r r2).r r3
  have i:=i.r r3
  have m:=(z.legal_untwist.m i).a (lA Swatch.canon).plot
  have b:=((((legal_deck (z:=z)).m s).a x).a i).a h
  unfold rent base
  have d:=(((legal_vol (W:=z.curve)).m (z.legal_X.m s)).a
    (pF fun _ r _ j=>(((z.legal_Y.m (s.r r)).a j).a ((Swatch.legal_atP.m (m.r r)).a j)))).a (b.a m)
  refine (Scale.legal_sub.m (d.a (lA z.roof.fast).plot)).a (((Scale.legal_res' (G:=z.G)).map
    (pJ (·*·) x (nu31.m s))).a ?_)
  exact pP fun j=>((a j).wide.1.2.mul (v39 (z:=z) (a j).live)).mono (dg31 z)
lemma rent_eq (b:z.Ticket s x j):a.rent=b.rent:=by
 unfold rent
 rw [le_antisymm (a.base_le_base b) (b.base_le_base a)]
lemma rent_add:a.rent+z.G.res (x*s.nu)=a.base:=sub_add_cancel ..
lemma rent_upper:a.rent<=z.G.res (z.K0*s.self):=by
 have h:a.base<=z.G.res (x*s.nu+z.K0*s.self):=
  (a.straight.vol_le z.roof.fast).trans a.height_bound
 rw [Scale.res_add ((a.wide.1.2.mul (v39 (z:=z) a.live)).mono (dg31 z))
  (((v41 z).mul (v40 (z:=z) a.live)).mono (dg31 z)),add_comm,←a.rent_add] at h
 exact le_of_add_le_add_right h
lemma vol_canon :
  e3 (z.r.v) ((a.deck .canon).vol) (a.rent+x*s.nu-z.fare z.q i*s.nu):=by
 have e:=a.shift z.worn_canon (z.worn_canon.untwist a.seat)
 rw [index_untwist a.live a.seat z.worn_canon,z.index_canon a.live,
  zero_add,←base,←a.rent_add] at e
 have l:=dg31 z
 have n:=v39 (z:=z) a.live
 have u:=tM (G:=z.G) (rA ((a.wide.1.2.mul n).mono l)) (rg31 z)
 have v:=tM (G:=z.G) (rA (((v43 (z:=z) a.seat).mul n).mono l)) (rg31 z)
 have w:=(Scale.Tiny.sub (G:=z.r) e u).add v
 unfold e3
 unfold Scale.Tiny at w
 simp only [vA,vS,vZ] at w ⊢
 convert w using 1 <;> abel
lemma vol (hm:z.Worn M):
  e3 (z.r.v) ((a.deck M).vol) (a.rent+(x-z.fare z.q i)*s.nu+z.index s M):=by
 have e:=a.shift hm z.worn_canon
 rw [z.index_canon a.live] at e
 rw [sub_mul]
 have w:=Scale.Tiny.add (G:=z.r) e a.vol_canon
 unfold e3
 unfold Scale.Tiny at w
 simp only [vA,vS,vZ] at w ⊢
 convert w using 1 <;> abel
omit a in
private lemma s48 {a b c d v w:Hy ℝ}
  (ec:e3 (z.r.v) (a) (c+v)) (ed:e3 (z.r.v) (b) (d+w))
  (h:e3 (z.G.v) (v) (w)) (le:l3 (z.h.v) (a) (b)):
  l3 (z.r.v) (c) (d):=by
 exact v5 ec ed (tM (G:=z.G) h
  (z.on_h.2.trans z.on_G.2.1).le) (tM (G:=z.h) le z.on_h.2.le)
omit a in
private lemma s49 {x y n k:Hy ℝ}{G:Scale}(h:e3 (G.v) (k) (y-x))(hn:G.Mod n):
  e3 (G.v) (x*n) (y*n-k*n):=by
 unfold e3
 rw [show x*n-(y*n-k*n)=(k-(y-x))*n by ring]
 exact tP (G:=G) h hn
lemma rent_mono (b:z.Ticket s y j)(h:x<=y):
  l3 (z.r.v) (a.rent) (b.rent):=by
 let k:=z.step z.q (y-x)
 have hk:=z.step_approx z.q_mem (sub_nonneg.mpr h)
 have c:z.Ticket s x 0:=⟨a.live,a.wide,z.seat_zero⟩
 have d:z.Ticket s y k:=⟨b.live,b.wide,v44 z (sub_nonneg.mpr h) (b.wide.1.2.sub a.wide.1.2)⟩
 have zero:z.fare z.q (0:Hy ℕ)=0:=by rw [hnatCast_zero,z.fare_zero_exp]
 have ar:=c.ascend d zero_le (by rw [zero,sub_zero]; exact v11 (z.step_sharp z.q_mem (sub_nonneg.mpr h))) z.worn_canon
 have le:=ar.grade ⊤ ⊥
 rw [Hom.id_stop,Hom.id_pass,inf_bot_eq,sup_bot_eq,d_bot,d_bot,vZ,add_zero,zero_add] at le
 rw [a.rent_eq c,b.rent_eq d]
 have he:e3 (z.G.v) (x*s.nu) (y*s.nu-z.fare z.q k*s.nu):=s49 hk ((v39 (z:=z) a.live).mono (dg31 z))
 have ec:=c.vol_canon
 rw [zero,zero_mul,sub_zero] at ec
 have ed:=d.vol_canon
 rw [add_sub_assoc] at ed
 exact s48 (z:=z) ec ed he le
lemma rent_lower:l3 (z.r.v) (-(s.mu*s.nu)) (a.rent):=by
 let k:=z.step z.q (x-s.mu)
 have p:=sub_nonneg.mpr (a.live.lt.le.trans a.wide.2)
 have hk:=z.step_approx z.q_mem p
 have c:z.Ticket s x k:=⟨a.live,a.wide,v44 z p (a.wide.1.2.sub a.live.mu.2)⟩
 have ar:=c.arrow_ev a.live.mu (v11 (z.step_sharp z.q_mem p))
 rw [z.ev_self a.live] at ar
 have le:=ar.grade ⊤ ⊥
 rw [Hom.id_stop,Hom.id_pass,inf_bot_eq,sup_bot_eq,d_bot,d_bot,vZ,add_zero,zero_add,d_top,sec_vol,vZ] at le
 rw [a.rent_eq c]
 have ed:=c.vol_canon
 rw [add_sub_assoc] at ed
 exact s48 (z:=z) (a:=0) (v:=s.mu*s.nu)
  (by rw [neg_add_cancel]; exact close31 (le31 le_rfl) (le31 le_rfl)) ed
  (s49 hk ((v39 (z:=z) a.live).mono (dg31 z))) le
end Station.Ticket
end
-- Unit OAI.NumberTheory.RankCircuits.Square.STA.Plateau
section
namespace Station
open Params Chassis Sheets Plates Trial Factory
namespace Terrace
variable (z:Station)
def Here (x:Hy ℝ):=z.floorWide<=x∧x<=z.d.v^2
def clamp (x:Hy ℝ):=max z.floorWide (min x (z.d.v^2))
lemma legal_clamp:Lg (clamp z):=lF fun _ _ h=>
 pJ max (lA z.floorWide).plot (pJ min h (lA (z.d.v^2)).plot)
lemma here_start:Here z z.floorWide:=by
 have h:z.floorWide<=z.d.v:=by
  by_contra! e
  apply z.gaps_floorWide.2.2
  refine ⟨1,?_⟩
  rw [abs_one,mul_one,pow_one,abs_of_pos (zero_lt_two.trans_le z.d.two_le)]
  exact e.le.trans ((le_abs_self _).trans (le_max_right _ _))
 exact ⟨le_rfl,h.trans (by nlinarith [z.d.two_le])⟩
lemma here_clamp (x:Hy ℝ):Here z (clamp z x):=⟨le_max_left _ _,max_le (here_start z).2 (min_le_right _ _)⟩
private lemma fv31:z.floorWide<=z.d.v:=by
 have h:=Growth.Grow.trans_much
  (v13 z.floorWide) z.gaps_floorWide.2.2
 exact (le_abs_self _).trans (h.abs_lt.le.trans (abs_of_pos (zero_lt_two.trans_le z.d.two_le)).le)
private lemma fm31:z.d.Mod z.floorWide:=
 mod31 (v13 z.d.v) (zero_le_one.trans z.gaps_floorWide.1.le) (fv31 z)
private lemma v55:z.G.Mod z.d.v⁻¹:=by
 have a:=one_le_two.trans z.d.two_le
 exact mod31 z.G.mod_one (inv_nonneg.mpr (zero_le_one.trans a)) (inv_le_one_of_one_le₀ a)
variable {z}
private lemma Here.nonneg31 {x}(h:Here z x):0<=x:=
 zero_le_one.trans (z.gaps_floorWide.1.le.trans h.1)
private lemma Here.dm31 {x}(h:Here z x):z.d.Mod x:=
 Scale.mod_iff.mpr ⟨2,(abs_of_nonneg h.nonneg31).le.trans h.2⟩
private lemma Here.gm31 {x}(h:Here z x):z.G.Mod x:=h.dm31.mono (dg31 z)
private lemma Here.div31 {x}(h:Here z x):z.G.Mod (x/z.d.v):=by
 rw [div_eq_mul_inv]
 exact h.gm31.mul (v55 z)
lemma Here.clamp_eq {x}(h:Here z x):clamp z x=x:=by
 unfold clamp
 rw [min_eq_left h.2,max_eq_right h.1]
lemma Here.ticket {x s}(h:Here z x)(hs:z.Live s):z.Ticket s x 0:=
 have hx:0<=x:=zero_le_one.trans (z.gaps_floorWide.1.le.trans h.1)
 ⟨hs,⟨⟨hx,Scale.mod_iff.mpr ⟨2,(abs_of_nonneg hx).le.trans h.2⟩⟩,h.1⟩,z.seat_zero⟩
def Here.rate {x s}(h:Here z x)(hs:z.Live s):z.G.R:=
 (h.ticket hs).rent-z.G.res' (x/z.d.v) h.div31
lemma legal_rate:Lg (@Here.rate z):=by
 refine lF fun _ _ x=>pF fun _ a _ s=>pF fun _ b h _=>pF fun _ c v _=>?_
 have u:=((x.r a).r b).r c
 have j:=(s.r b).r c
 have w:=((((Ticket.legal_rent (z:=z)).m j).a u).a (lA (0:Hy Nat)).plot).a
  (pP (fun i=>(h (c i)).ticket (v i)))
 have p:=pJ (·/·) u (lA z.d.v).plot
 exact (Scale.legal_sub.m w).a (((Scale.legal_res' (G:=z.G)).m p).a
  (pP (fun i=>(h (c i)).div31)))
lemma Here.code_rate {x s t}(h:Here z x)(hs:z.Live s)(ht:z.Live t)
  (e:z.slotCode s=z.slotCode t):h.rate hs=h.rate ht:=by
 unfold Here.rate Ticket.rent Scale.res'
 have a:=h.ticket hs
 have b:=h.ticket ht
 have ker:=z.ker_same_slot hs ht a.wide.width e
 have nu:=(z.near_slot hs ht e).2.2.2
 rw [le_antisymm (a.base_le_base_code b ker) (b.base_le_base_code a ker.symm)]
 have us:=(v39 (z:=z) hs).mono (dg31 z)
 have ut:=(v39 (z:=z) ht).mono (dg31 z)
 rw [Scale.res_mul h.gm31 us,Scale.res_mul h.gm31 ut,(Scale.res_eq_iff us ut).mpr nu]
lemma Here.below_rounded {x s}(h:Here z x)(hs:z.Live s):
  l3 (z.r.v) (h.rate hs) ((here_clamp z (z.G.upper (z.G.roundCap x))).rate hs):=by
 let m:=z.G.upper (z.G.roundCap x)
 have a:x<=m∧e3 (z.G.v) (x) (m):=z.G.upper_approx h.nonneg31
  (v7 (h.dm31.mono (dr31 z).le) (Scale.lt_def.mp (z.on_h.2.trans z.on_G.2.1))
   (zero_le_two.trans z.G.two_le)).2
 have l:x<=clamp z m:=le_max_of_le_right (le_min a.1 h.2)
 have e:e3 (z.G.v) (x) (clamp z m):=v8 a.2 a.1 h.1 h.2
 have k:=here_clamp z m
 unfold Here.rate Scale.res'
 rw [show z.G.res (x/z.d.v)=z.G.res (clamp z m/z.d.v) by
  rw [div_eq_mul_inv,div_eq_mul_inv,Scale.res_mul h.gm31 (v55 z),
   Scale.res_mul k.gm31 (v55 z),(Scale.res_eq_iff h.gm31 k.gm31).mpr e]]
 apply move31 ((h.ticket hs).rent_mono (k.ticket hs) l)
 simp only [vS,m,sub_sub_sub_cancel_right,le_refl]
variable (z)
open NSA.Transfer
private lemma v60 (c:Hy Real):Lg (fun a:Hy Real=>a ≤ c):=by
  refine lF fun _ _ h=>?_
  exact legal_truth.m (pJ (· ≤ ·) h (lA c).plot)
private lemma lv31 (c:Hy Real):Lg (fun s:Slot=>s.b≤c ∧ s.a⁻¹≤c ∧ s.t≤c):=by
  refine lF fun _ _ h=>?_
  have e:=lp3 Stamp.toBand h
  have d:=v60 c
  exact (legal_and.m (d.m (lp3 Band.b e))).a
    ((legal_and.m (d.m (lp3 (·⁻¹) (lp3 Band.a e)))).a (d.m (lp3 Stamp.t h)))
private lemma ip31 {A B:NSA.Obj.{0}}:Lg (@ipair A B):=by
  refine lF fun _ _ h=>pF fun _ r _ k=>?_
  apply Prog.plot_read
  exact Prog.plot_push _ _ (Prog.plot_push _ _ (lA _).plot (h.r r)) k
private lemma v63:Lg z.slotCode:=by
  refine lF fun _ _ s=>?_
  have u:=legal_ieval_const z.G.roundCap
  have e:=lp3 Stamp.toBand s
  exact (ip31.m (u.m (lp3 Band.a e))).a
    ((ip31.m (u.m (lp3 Band.b e))).a
    ((ip31.m (u.m (Ticket.mu31.m s))).a (u.m (Ticket.nu31.m s))))
open Classical in
lemma exists_peak :
  ∃ w:Slot->(Hy ℝ),Lg w∧∃ h:∀ s,Here z (w s),
   ∀ s (hs:z.Live s) y (hy:Here z y),l3 (z.r.v) (hy.rate hs) ((h s).rate hs):=by
 obtain ⟨f,hf⟩:= z.representatives
 let score (i:SlotCode) (j:MeshIndex):=
  if hs:z.Live (f i) then (here_clamp z (z.G.upper j)).rate hs else 0
 have h:Lg score:=by
  refine lF fun _ _ i=>pF fun _ r j k=>?_
  have w:=(legal_ieval_const f).m (i.r r)
  have v:=(legal_clamp z).m (z.G.legal_upper.m k)
  unfold score
  refine plot_dite ((lv31 z.slotCap).m w) (pF fun _ a g _=>?_) (pF fun _ _ _ _=>(lA _).plot)
  exact ((((legal_rate (z:=z)).m (v.r a)).a (w.r a)).a
    (pP fun i=>here_clamp z (z.G.upper (j (a i))))).a (pP g)
 obtain ⟨u,lu,k⟩:= h.choose_max (k3 (lA MeshIndex))
 refine ⟨fun s=>clamp z (z.G.upper (u (z.slotCode s))),c3 (legal_clamp z) (c3 z.G.legal_upper (c3 lu (v63 z))),fun _=>here_clamp z _,?_⟩
 intro s hs y hy
 obtain ⟨t,e⟩:= hf s hs
 have a:=k (z.slotCode s) (z.G.roundCap y)
 dsimp only [score] at a
 rw [dite_eq_left t,dite_eq_left t] at a
 rw [hy.code_rate hs t e.symm,(here_clamp z _).code_rate hs t e.symm]
 apply move31 (hy.below_rounded t)
 exact sub_le_sub_left (vL.mpr a) _
def peak:=(exists_peak z).choose
lemma legal_peak:Lg (peak z):=(exists_peak z).choose_spec.1
lemma here_peak (s):Here z (peak z s):=(exists_peak z).choose_spec.2.choose s
variable {z}{s:Slot}
lemma maximize (hs:z.Live s) {y}(hy:Here z y):
  l3 (z.r.v) (hy.rate hs) ((here_peak z s).rate hs):=
 (exists_peak z).choose_spec.2.choose_spec s hs y hy
lemma Here.mod {x}(h:Here z x)(hs:z.Live s):
  Growth.Grow (z.floorWide) (((h.ticket hs).rent:Hy ℝ)) (1):=by
 have f:=zero_le_one.trans z.gaps_floorWide.1.le
 have c:=(v7 (v13 z.slotCap) z.gaps_slotCap.2.2 f).2
 have a:=(h.ticket hs).rent_lower
 have b:=(h.ticket hs).rent_upper
 have m:=((v41 z).mul (v40 (z:=z) hs)).mono (dg31 z)
 have n:=s.nu_bounds.2
 have j:=s.self_bounds.2
 rw [div_eq_mul_inv] at n j
 exact sb3 f s.t_pos.le (inv_pos.mpr s.a_pos).le s.mu_pos.le s.nu_pos.le s.self_pos.le
  (hs.2.2.trans c) (hs.2.1.trans c) hs.lt.le n j
  (Growth.Grow.weaken z.bound_K0.2) a
  (rA m) (vL.mpr b)
lemma room (hs:z.Live s):
  peak z s+3*z.floorWide<=z.d.v^2:=by
 have h:=maximize hs (here_start z)
 unfold Here.rate Scale.res' at h
 exact v15 z.gaps_floorWide.2.2 (fv31 z) z.d.two_le ((here_start z).mod hs)
  ((here_peak z s).mod hs) (rA (here_start z).div31)
  (rA (here_peak z s).div31) h
lemma level (hs:z.Live s) {x i}(a:z.Ticket s x i)
  (l:peak z s<=x) (u:x<=peak z s+3*z.floorWide):
  e3 (z.u.v) (a.rent) (((here_peak z s).ticket hs).rent):=by
 have hy:Here z x:=⟨(here_peak z s).1.trans l,u.trans (room hs)⟩
 rw [a.rent_eq (hy.ticket hs)]
 have k:=maximize hs hy
 unfold Here.rate Scale.res' at k
 have m:=here_peak z s
 have rg:=(z.gaps_d.1.trans (dr31 z)).le
 have gu:=rg.trans (rg31 z)
 have t:=v16 z.gaps_floorWide.2.1 z.gaps_floorWide.2.2 z.gaps_floorWide.1 z.d.two_le
  (sub_nonneg.mpr l) (by linarith only [u])
 have em:z.G.Mod ((x-peak z s)/z.d.v):=by
  rw [div_eq_mul_inv]
  exact (hy.gm31.sub m.gm31).mul (v55 z)
 have j:=tM (G:=z.G) (rA em) gu
 have v:=Scale.Tiny.sub (G:=z.u) t j
 rw [sub_sub_cancel] at v
 rw [show x/z.d.v=peak z s/z.d.v+(x-peak z s)/z.d.v by ring,
  Scale.res_add m.div31 em] at k
 refine close31 ?_ (tM (G:=z.r) ((m.ticket hs).rent_mono (hy.ticket hs) l) rg)
 have r:=tM (G:=z.r) k rg
 apply bound31 (r.add v)
 simp only [vS,vA]
 have e:=le_max_left (((hy.ticket hs).rent-(z.G.res (peak z s/z.d.v) +
  z.G.res ((x-peak z s)/z.d.v))).val -
  ((m.ticket hs).rent-z.G.res (peak z s/z.d.v)).val) 0
 simp only [vS,vA] at e
 linarith only [e]
variable (z)
def offset (s:Slot):=z.step z.q (peak z s+z.floorWide)
def center (s:Slot):=z.fare z.q (offset z s)
def widen (s:Slot) (x:Hy ℝ):=center z s+max (-z.floorWide) (min x z.floorWide)
lemma legal_offset:Lg (offset z):=by
  refine lF fun _ _ s=>?_
  have v:=pJ (·+·) ((legal_peak z).m s) (lA z.floorWide).plot
  unfold offset Params.step Pin27.map₃
  apply Prog.plot_read
  exact Prog.plot_push _ _ (lA _).plot v
lemma legal_center:Lg (center z):=lF fun _ _ h=>
 pJ (·/·) (pJ (·*·)
  (lp3 (fun x:Int=>(x:Real)) (lp3 (fun x:Nat=>(x:Int))
   ((legal_offset z).m h))) (lA z.q.log).plot) (lA (z.n:Hy ℝ)).plot
lemma legal_widen:Lg (widen z):=lF fun _ _ h=>pF fun _ r _ k=>
 pJ (·+·) ((legal_center z).m (h.r r)) (pJ max
  (lA (-z.floorWide)).plot (pJ min k (lA z.floorWide).plot))
lemma seat (s:Slot):z.Seat (offset z s):=
 v44 z (add_nonneg (here_peak z s).nonneg31 (here_start z).nonneg31)
  ((here_peak z s).dm31.add (fm31 z))
lemma bounds (s:Slot):
  peak z s+z.floorWide<=center z s∧center z s<=peak z s+2*z.floorWide:=by
 have e:=z.fare_step z.q (peak z s+z.floorWide)
 refine ⟨e.1,?_⟩
 have g:=z.gaps_floorWide.1
 have v:=(here_peak z s).nonneg31
 have m:=v12 (tM (G:=z.G) (z.step_approx z.q_mem
  (add_nonneg v (here_start z).nonneg31)) (dg31 z))
 unfold center offset
 linarith only [(abs_lt.mp m).2,g]
lemma window (s:Slot) (x:Hy ℝ):
  peak z s<=widen z s x∧widen z s x<=peak z s+3*z.floorWide:=by
 unfold widen
 have h:=bounds z s
 have q:=z.gaps_floorWide.1.le
 have l:=le_max_left (-z.floorWide) (min x z.floorWide)
 have r:=max_le (show -z.floorWide<=z.floorWide by linarith only [q])
  (min_le_right x z.floorWide)
 constructor <;> linarith only [h.1,h.2,l,r]
lemma wide (s:Slot) (x:Hy ℝ):z.Wide (widen z s x):=by
 have e:=window z s x
 have l:=(here_peak z s).1.trans e.1
 have n:=(here_start z).nonneg31.trans l
 have d:=fm31 z
 have m:=((here_peak z s).dm31.add ((d.add d).add d))
 exact ⟨⟨n,mod31 m n (by linarith only [e.2])⟩,l⟩
lemma widen_at (s:Slot) {x}(hx:z.u.Mod x):
  widen z s x=z.fare z.q (offset z s)+x:=by
 unfold widen center
 have e:=v7 hx z.gaps_floorWide.2.1 (here_start z).nonneg31
 rw [min_eq_left e.2,max_eq_right e.1]
lemma view (hs:z.Live s) (x:Hy ℝ):
  z.Ticket s (widen z s x) (offset z s):=
 ⟨hs,wide z _ _,seat z _⟩
lemma rent (hs:z.Live s) (x:Hy ℝ):
  e3 (z.u.v) ((view z hs x).rent) (((here_peak z s).ticket hs).rent):=
 level hs _ (window z s x).1 (window z s x).2
end Terrace
end Station
end
-- Unit OAI.NumberTheory.RankCircuits.Square.STA.Slot
section
open scoped CastFees
namespace Station
open Params Chassis Sheets Plates Trial Factory
variable (z:Station)
 {s t:Slot}{x y:Hy ℝ}{p:HPrime}{M N:Swatch}
open Classical Terrace
def slot (s:Slot) (x:Hy ℝ) (M:Swatch):
  z.curve.Bundle (z.X s) (fun p=>z.Y s p (M p)):=
 if hs:z.Live s then (view z hs x).deck M
 else transport (z.curve.Bundle (z.X s))
  (funext fun p=>(z.Y_off hs p (M p)).symm) (z.sec s.mu)
def intercept (s:Slot):z.G.R:=
 if hs:z.Live s then ((here_peak z s).ticket hs).rent else 0
lemma legal_slot:Lg z.slot:=by
  refine lF fun _ _ s=>pF fun _ r _ x=>pF fun _ t m w=>?_
  have a:=(s.r r).r t
  unfold slot
  refine plot_dite ((lv31 z.slotCap).m a) (pF fun _ b h _=>?_) (pF fun _ b _ _=>?_)
  ·have e:=a.r b
   refine (((((Ticket.legal_deck (z:=z)).m e).a
     (((legal_widen z).m e).a ((x.r t).r b))).a ((legal_offset z).m e)).a ?_).a (w.r b)
   exact pP fun i=>view z (h i) _
  ·apply plot_transport
   exact z.legal_sec.m (Ticket.mu31.m (a.r b))
lemma legal_intercept:Lg z.intercept:=by
  refine lF fun _ _ s=>?_
  unfold intercept
  refine plot_dite ((lv31 z.slotCap).m s) (pF fun _ b h _=>?_) (pF fun _ _ _ _=>(lA _).plot)
  have a:=s.r b
  refine ((((Ticket.legal_rent (z:=z)).m a).a ((legal_peak z).m a)).a (lA (0:Hy Nat)).plot).a ?_
  exact pP fun i=>(here_peak z _).ticket (h i)
lemma slot_eq (hs:z.Live s) (x:Hy ℝ) (M:Swatch):
  z.slot s x M=(view z hs x).deck M:=dite_eq_left hs
lemma intercept_lower (hs:z.Live s):
  l3 (z.r.v) (-(s.mu*s.nu)) (z.intercept s):=by
 rw [intercept,dite_eq_left hs]; exact Ticket.rent_lower _
lemma intercept_upper (hs:z.Live s):
  z.intercept s<=z.G.res (z.K0*s.self):=by
 rw [intercept,dite_eq_left hs]; exact Ticket.rent_upper _
lemma slot_vol (hs:z.Live s)(hx:z.u.Mod x)(hm:z.Worn M):
  e3 (z.u.v) ((z.slot s x M).vol) (z.intercept s+x*s.nu+z.index s M):=by
 rw [z.slot_eq hs,intercept,dite_eq_left hs]
 have h:=(view z hs x).vol hm
 have e:widen z s x-z.fare z.q (offset z s)=x:=by
  rw [widen_at z s hx,add_sub_cancel_left]
 rw [e] at h
 have m:=tM (G:=z.r) h (z.gaps_d.1.trans (dr31 z)).le
 apply chain31 m
 apply v4 (rent z hs x)
 simp only [vA,add_sub_add_right_eq_sub,le_refl]
lemma slot_vol_canon (hs:z.Live s)(hx:z.u.Mod x):
  e3 (z.u.v) ((z.slot s x .canon).vol) (z.intercept s+x*s.nu):=by
 simpa [z.index_canon hs] using z.slot_vol hs hx z.worn_canon
lemma slot_arrow_ev (hs:z.Live s)(hx:z.Width x)(hy:z.u.Mod y)
  (h:l3 (z.sharp.v) (x) (y)):
  (z.sec x).Arrow (z.slot s y .canon) (z.ev s x) (fun p=>z.ey s p x):=by
 rw [z.slot_eq hs]
 apply Ticket.arrow_ev _ hx
 rw [widen_at z s hy,add_comm,l3,add_sub_add_left_eq_sub]
 exact h
lemma slot_arrow_ver (hs:z.Live s)(hx:z.u.Mod x)(hy:z.u.Mod y)
  (hm:z.Worn M)(hn:z.Worn N) {A}(ha:z.OK A)
  (h:l3 (z.sharp.v) (x+z.ht A) (y))
  (k:∀ p,z.Has p->z.FliesV s p (M p) (N p) A):
  (z.slot s x M).Arrow (z.slot s y N) (z.ver s A)
   (fun p=>z.verY s p (M p) (N p) A):=by
 rw [z.slot_eq hs,z.slot_eq hs]
 refine Ticket.arrow_ver _ _ hm hn ha ?_ k
 rw [widen_at z s hx,widen_at z s hy,add_assoc]
 exact move31 h (by rw [add_sub_add_left_eq_sub])
lemma slot_shrink (hs:z.Live s)(x:Hy ℝ)
  (hm:z.Worn M)(hn:z.Worn N) (h:z.Under s M N):
  (z.slot s x N).Shrink (z.slot s x M) (fun p=>z.changeY s p (M p) (N p)):=by
 rw [z.slot_eq hs,z.slot_eq hs]
 exact Ticket.shrink _ hm hn h
lemma slot_spec_ev (hs:z.Live s)(hp:z.Has p)
  (hx:z.Width x) (y:Hy ℝ):
  (z.sec x).Spec (z.slot s y .canon) p (z.ev s x) (z.ey s p x):=by
 rw [z.slot_eq hs]
 exact Ticket.spec_ev _ hx hp
lemma slot_spec_res (hs:z.Live s)(ht:t<=s)(hp:z.Has p)
  (x y:Hy ℝ)(hm:z.Valid (M p)):
  (z.slot s x M).Spec (z.slot t y M) p (z.res s t) (z.resY s t p (M p)):=by
 rw [z.slot_eq hs,z.slot_eq (hs.mono ht)]
 exact Ticket.spec_res _ _ ht hp hm
lemma slot_spec_id (hs:z.Live s)(hp:z.Has p)
  (x y:Hy ℝ)(hm:z.Valid (M p)):
  (z.slot s x M).Spec (z.slot s y M) p (hi3 _) (hi3 _):=by
 rw [z.slot_eq hs,z.slot_eq hs]
 exact Ticket.spec_id _ _ hp hm
set_option synthInstance.maxSize 2048 in
lemma slot_spec_change (hs:z.Live s)(hp:z.Has p) (x y:Hy ℝ)
  (hm:z.Valid (M p))(hn:z.Valid (N p)) (h:z.Sub s p (M p) (N p)):
  (z.slot s x M).Spec (z.slot s y N) p (hi3 _) (z.changeY s p (M p) (N p)):=by
 rw [z.slot_eq hs,z.slot_eq hs]
 simpa only [Hom.comp_id] using
  ((view z hs y).spec_sub (M:=M) (N:=N) hp hm hn h).comp
   ((view z hs x).spec_id (view z hs y) hp hm)
end Station
end
end Square
-- Unit OAI.NumberTheory.RankCircuits.NSA.PouchLog
section
namespace NSA
open Growth
open Transfer
private lemma v64 {j:ShelfModel.Stage}{x:Hy Prop}
  {s:ShelfModel.Sample->Prop}(h:Rep j x s):Tr j (Truth x) s:=by
 have e:Truth x ↔ x=std True:=
  ⟨fun u=>truth_ext (iff_of_true u ((truth_std True).mpr trivial)),
   fun t=>t.symm ▸ (truth_std True).mpr trivial⟩
 exact e.trans ((h.eq_iff (rep_std j True)).trans (by simp))
private lemma s50 {j:ShelfModel.Stage}{x:Hy Nat}
  {s:ShelfModel.Sample->Nat}(hx:Rep j x s):
  Rep j (hnatCast x:Hy ℝ) (fun i=>((s i):Real)):=Lift.rep_map (fun u:Nat=>(u:Real)) hx
private lemma s51 {j:ShelfModel.Stage}{x:Hy ℝ}
  {s:ShelfModel.Sample->Real}(hx:Rep j x s):
  Rep j (hlog x) (fun i=>Real.log (s i)):=Lift.rep_map Real.log hx
private lemma s52 {j:ShelfModel.Stage}{x:Hy ℝ}
  {s:ShelfModel.Sample->Real}(hx:Rep j x s):
  Rep j (-x) (fun i=>-(s i)):=Lift.rep_map Neg.neg hx
private lemma s53 {j:ShelfModel.Stage}{x y:Hy ℝ}
  {s t:ShelfModel.Sample->Real}(hx:Rep j x s)(hy:Rep j y t):
  Tr j (x<=y) (fun i=>s i<=t i):=v64 (Lift.rep_map₂ (· <= ·) hx hy)
private lemma s54 (n:Hy Nat):
  -(n:Hy ℝ)<=hlog n∧hlog n<=(n:Hy ℝ):=by
 obtain ⟨r,s,h⟩:= (rep_std ShelfModel.Stage.first Nat).exists_rep n
 have a:=s50 h
 have b:=s51 a
 have e:=tr_and _ _ _ _ (s53 (s52 a) b) (s53 b a)
 refine e.mpr (Filter.Eventually.of_forall ?_)
 intro i
 generalize s i=m
 apply abs_le.mp
 cases m with
 | zero=>simp
 | succ m=>
  rw [abs_of_nonneg (Real.log_nonneg (by exact_mod_cast Nat.succ_pos m))]
  exact Real.log_le_self (by positivity)
lemma hlog_card_mod (G:Scale)(I:NSA.Obj) [G.Small I] :
  G.Mod (hlog (hcard I)):=by
 have h: |hlog (hcard I)| <= (hcard I:Hy ℝ):=by
  exact abs_le.mpr (s54 (hcard I))
 exact Growth.Grow.trans
  (Growth.Grow.of_abs_le (h.trans (le_abs_self _)))
  (Scale.Small.mod (G:=G) (I:=I))
end NSA
end
-- Unit OAI.NumberTheory.RankCircuits.Rectangle.RadSize
section
namespace Square.Station
open NSA Growth
lemma rad_sized (z:Station) {s}(hs:z.Live s):(z.rad s).Sized s:=
 ⟨z.rad_on hs,zero_le_one,⟨0,by simp⟩,fun c=>by rw [z.rad_rank hs c,one_mul]⟩
end Square.Station
end
end OAI.NumberTheory.RankCircuits
end
