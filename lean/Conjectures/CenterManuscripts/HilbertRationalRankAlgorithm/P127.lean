import Conjectures.CenterManuscripts.HilbertRationalRankAlgorithm.P119
import Conjectures.CenterManuscripts.HilbertRationalRankAlgorithm.P124
import Conjectures.CenterManuscripts.HilbertRationalRankAlgorithm.P125
import Conjectures.CenterManuscripts.HilbertRationalRankAlgorithm.P126
/- SPDX-License-Identifier: Apache-2.0
Modified for this proof from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2,
CGandGameEngineLearner/goldbach-proofs@e1d01966a06688ad52742408695dc1c57c922722
and cadamcat/tate-shafarevich-finiteness-lean4@7f684fc5d47bc2c0db67b59a84d9485c237994bf.
https://www.apache.org/licenses/LICENSE-2.0 -/
noncomputable section
open OAI.NumberTheory.RankCircuits renaming Growth.AlmostEq-> eG,Growth.AlmostLE-> lE,NSA.Legal-> lL,NSA.Pin21.start-> pS,NSA.Scale-> sC,NSA.Scale.sum-> va
open OAI.NumberTheory.RankCircuits.NSA.Pin21
namespace OAI.NumberTheory.EllipticRank.Flux
open Gems FQ RankCircuits NSA Pin21 HX Growth ScaleSeq
namespace Job
variable{G:sC}{i j:ℕ}
lemma KB1(h:i<=j):EjS i<=EjS j:=by
 rcases h.eq_or_lt with rfl | h
 ·exact vF
 exact(dcO i).1.change ((daT<|Ej_gap h).change (dcO j).2)
lemma qA(h:i<=j):(EjS j).Mod (Ej i):=dbE (dcO i).2<|KB1 h
lemma rM(h:i<j):Much (EjS i).v 1 (Ej j):=(Ej_gap h).shrink (dcO i).1
lemma HE{D:sC}{x:qt}(e:D<=G)(h:D.Mod x):D.Mod (G.res x).val:=((daG<|h.mono e).symm.shrink e).bounded h
lemma zm7{D:sC}{x:qt}(e:D<=G)(h:Much D.v 1 x)(m:G.Mod x):Much D.v 1 (G.res x).val:=λs=>h<|((daG m).shrink e).bounded s
lemma IE{x y:qt}(m:G.Mod x)(n:G.Mod y)(l:x<=y):G.res x<=G.res y:=(dbD m n).mpr<|vz l
lemma wW{x:qt}(m:G.Mod x)(l:0<=x):0<=G.res x:=by rw[<-G.res_zero];exact IE G.mod_zero m l
lemma znc{x:qt}(m:G.Mod x)(l:1<=x):1<=G.res x:=by rw[<-G.res_one];exact IE G.mod_one m l
lemma KX5(H:EjS 50<=G)(h:i<=50):EjS i<=G:=(KB1 h).trans H
lemma KX3(H:EjS 50<=G)(h:i<=50):G.Mod (Ej i):=(qA h).mono H
lemma KU5(H:EjS 50<=G)(h:i<=j)(k:j<=50):(EjS j).Mod (G.res<|Ej i).val:=HE (KX5 H k)<|qA h
lemma WI(H:EjS 50<=G)(h:i<=50):1<=G.res (Ej i):=znc (KX3 H h)<|one_le_two.trans<|dcC i
lemma ejPos(H:EjS 50<=G)(h:i<=50):0<G.res (Ej i):=daS.trans_le<|WI H h
lemma DC(H:EjS 50<=G)(h:i<j)(k:j<=50):Much (EjS i).v 1 (G.res<|Ej j).val:=zm7 (KX5 H<|h.le.trans k) (rM h)<|KX3 H k
lemma cE(H:EjS 50<=G)(h:i<j)(k:j<=50){x:G.R}(m:(EjS i).Mod x.val):x<G.res (Ej j):=by
  have p:0<=(G.res<|Ej j).val:=by
   change(0:G.R).val<=_;exact vr.mpr (ejPos H k).le
  exact Scale.R.val_lt.mp<|(DC H h k).lt_of_mod m p
lemma I3{D:sC}{x y:G.R}(l:0<=x)(k:x<=y)(h:D.Mod y.val):D.Mod x.val:=(q4 (vr.mpr l)<|vr.mpr k).trans h
lemma KFH{D:sC}{x y:G.R}(l:0<=x)(k:x<=y)(h:D.Tiny y.val):D.Tiny x.val:=(q4 (vr.mpr l)<|vr.mpr k).trans_much h
lemma df(H:EjS 50<=G)(k:i<j)(l:j<=50){x y:G.R}(m:(EjS i).Mod y.val)(n:0<=x)(e:G.res (Ej j)*x<=y):(EjS i).Tiny x.val:=by
 have h:=(DC H k l).divTiny m;exact KFH n ((le_div_iff₀<|ejPos H l).mpr (by rwa[vs])) h
lemma qjM(H:EjS 50<=G){x y l:G.R}(n:0<=x)(p:0<=y)(r:1<=l)(m:(EjS 19).Mod ((G.res (Ej 21)*x+(2*l*G.res (Ej 20))*y)/G.res (Ej 19)).val):(EjS 17).Tiny x.val/\(EjS 17).Tiny y.val:=by
 have w:0<G.res (Ej 19):=ejPos H aZ
 have u:0<=G.res (Ej 20):=(ejPos H aZ).le
 have v:0<=G.res (Ej 21):=(ejPos H aZ).le
 have h:G.res (Ej 20)<=2*l*G.res (Ej 20):=le_mul_of_one_le_left u<|one_le_mul_of_one_le_of_one_le one_le_two r
 have d:=m.mul<|KU5 H (i:=19) vF aZ
 rw[<-dbx,div_mul_cancel₀ _ w.ne']at d
 refine⟨(df H (j:=21) aZ aZ d n ?_).mono<|KB1 aZ,(df H (j:=20) aZ aZ d p ?_).mono<|KB1 aZ⟩
 ·exact daL<|vj (u.trans h) p
 ·exact(dau h p).trans (dbm<|vj v n)
variable{D:sC}{x y a b n:G.R}
lemma gV(u:D.Mod a.val)(v:D.Mod b.val)(ha:a<=x)(h:x<=b):D.Mod x.val:=by
 rcases le_total 0 x with l|l
 ·exact I3 l h v
 have t:=I3 (neg_nonneg.mpr l) (neg_le_neg ha) (show D.Mod (-a).val from u.neg);simpa using t.neg
lemma qW1(u:D.Mod y.val)(e:x<=y):D.Mod (max x 0).val:=I3 (dbO _ _) (max_le_max e vF)<|u.max D.mod_zero
lemma iK(h:D.Mod x.val)(e:¬D.Tiny y.val):D.Mod (x/y).val:=by rw[daU];exact h.mul<|dbj e
lemma qWR(h:D.Mod (a/b).val)(e:¬D.Tiny (a/b).val)(ha:0<a)(j:0<b):D.Mod (x/b).val↔D.Mod (-x/a).val:=by
 constructor
 · intro m
   have t:=iK (x:=x/b) (y:=a/b) m e;rw[div_div_div_cancel_right₀ j.ne']at t;rw[neg_div];exact t.neg
 intro m;rw[neg_div]at m;have f:D.Mod (x/a).val:=by simpa using m.neg
 have u:=f.mul h;rw[<-dbx,div_mul_div_cancel₀ ha.ne']at u;exact u
lemma Ki(j:0<=x)(k:x<=y)(h:¬D.Tiny x.val):¬D.Tiny y.val:=λa=>h<|KFH j k a
lemma Bp(j:0<n)(h:n*a<=x/\x<=n*b):a<=x/n/\x/n<=b:=⟨(le_div_iff₀ j).mpr (by rw[vs];exact h.1),(dbb j).mpr (by rw[vs];exact h.2)⟩
lemma qis(j:0<n)(ha:D.Mod a.val)(k:D.Mod b.val)(h:n*a<=x/\x<=n*b):D.Mod (x/n).val:=gV ha k (Bp j h).1 (Bp j h).2
lemma qjP(h:0<n)(j:D.Mod (x/n).val)(k:¬D.Tiny (y/n).val):D.Mod (x/y).val:=by have e:=iK (x:=x/n) (y:=y/n) j k;rwa[div_div_div_cancel_right₀ h.ne']at e
lemma qW0(h:0<=x)(j:0<=y)(e:x+y<=a+b)(k:D.Mod a.val)(l:D.Mod b.val):D.Mod x.val/\D.Mod y.val:=⟨I3 h ((daL j).trans e)<|k.add l,I3 j ((dbm h).trans e)<|k.add l⟩
lemma Yq(u:lE D.v x.val y.val)(h:a-b<=n*(x-y))(k:D.Mod n.val)(l:0<=n):lE D.v a.val b.val:=by have j:=vr.mpr l;rw[qR]at j;apply(u.mul_left_nonneg j k).balance;rw[<-mul_sub];change a-b<=n*(x-y);exact h
lemma qYD(h:lE D.v x.val y.val):lE D.v (x-y).val 0:=h.balance (by rw[sub_zero,da7])
lemma qYC(h:lE D.v x.val y.val)(k:a+y+n<=b+x)(j:0<=n):lE D.v a.val b.val:=by apply h.balance;change a-b<=x-y;linarith only[k,j]
lemma fj(h:lE D.v x.val y.val)(l:lE D.v a.val b.val)(k:y+b+n<=x+a)(s:0<=n):D.Tiny n.val:=by
 have w:lE D.v n.val 0:=h.absorb l (by
  rw[sub_zero];change n<=(x-y)+(a-b)
  linarith only[k])
 have j:=vr.mpr s;rw[qR]at j;simpa[Scale.Tiny,lE,max_eq_left j]using w
lemma bx{v:G.R}(u:D.Tiny (x*v).val)(h:0<x)(j:¬D.Tiny x.val):D.Tiny v.val:=by have w:=u.mul_mod<|dbj j;rw[<-ddG,<-dbx,vs,<-dbd,inv_mul_cancel₀ h.ne',dbr]at w;exact w
lemma a7{E:sC}(j:E<=D)(h:lE E.v 0 x.val)(m:D.Mod (max x 0).val):D.Mod x.val:=by
 have t:E.Tiny (max (-x.val) 0):=by simpa[Scale.Tiny,lE]using h
 have e:=m.sub<|t.mod.mono j;rw[Scale.R.val_max,qR]at e
 rwa[show max x.val 0-max (-x.val) 0=x.val from by
   rcases le_total 0 x.val with l | l
   ·rw[max_eq_left l,max_eq_right<|neg_nonpos.mpr l,sub_zero]
   ·rw[max_eq_right l,max_eq_left<|neg_nonneg.mpr l,zero_sub,neg_neg]]at e
lemma qZf(j:D.Mod a.val)(k:D.Mod b.val)(h:x-y-a=b)(l:D.Mod x.val):D.Mod y.val:=by
 have w:=l.sub<|j.add k;rw[<-dbX,<-da7,show x-(a+b)=y by linarith only[h]]at w
 exact w
lemma zHJ(H:EjS 50<=G)(l:1<=n)(h:0<=x)(k:0<=y)(q:(EjS 16).Mod ((G.res (Ej 21)*x+(2*n*G.res (Ej 20))*y)/G.res (Ej 19)).val):(EjS 17).Tiny x.val/\(EjS 17).Tiny y.val:=qjM H h k l<|q.mono<|KB1 aZ
lemma qKh(h:¬D.Tiny (a/b).val):D.Mod (b/a).val:=by rw[<-inv_div,ddG];exact dbj h
lemma qWn{E:sC}(j:E<=D)(h:lE E.v 0 x.val):D.Mod (min x 0).val:=by
 have t:E.Tiny (max (-x.val) 0):=by simpa[Scale.Tiny,lE]using h
 rw[Scale.R.val_min,qR]
 rcases le_total 0 x.val with u|u
 · rw[min_eq_right u]
   exact D.mod_zero
 rw[min_eq_left u];rw[max_eq_left<|neg_nonneg.mpr u]at t;simpa using(t.mod.mono j).neg
lemma lJ(j:x<=0)(s:y<=0)(h:n<=x+y+a)(m:D.Mod (max a 0).val)(k:D.Mod (min n 0).val):D.Mod x.val/\D.Mod y.val:=by
 have l:=dcB n 0;have b:=q8 a 0;have e:min n 0-max a 0<=x+y:=by linarith only[l,b,h]
 exact⟨gV (a:=min n 0-max a 0) (b:=0) (k.sub m) D.mod_zero (e.trans<|add_le_of_nonpos_right s) j,gV (a:=min n 0-max a 0) (b:=0) (k.sub m) D.mod_zero (e.trans<|add_le_of_nonpos_left j) s⟩
lemma qgs(a x y:G.R)(n:0<=x)(q:0<=y)(m:D.Mod a.val)(u:D.Mod y.val)(w:x-0-a*y<=y/1000):D.Mod x.val:=by apply I3 n (y:=y+a*y) _<|u.add<|m.mul u;linarith only[w,q]
lemma qWX(h:D.Mod (-x/y).val):D.Mod (x/y).val:=by rw[neg_div]at h;simpa using h.neg
lemma KXZ(H:Much D.v 1 a.val)(m:¬ D.Tiny (x/a).val):Much D.v 1 x.val:=by intro h;apply m;rw[dcu];exact H.divTiny h
lemma zAe{p t u:G.R}(h:a-b<=x)(k:b<=y+n)(e:D.Tiny x.val)(d:D.Tiny n.val)(f:eG D.v a.val (p-u).val)(g:eG D.v y.val (p-t).val):lE D.v t.val u.val:=by
 have w:lE D.v a.val y.val:=by
  have l:a-y<=x+n:=by linarith only[h,k]
  have j:=(daW<|e.add d).le;apply j.balance;rw[sub_zero];change a-y<=x+n;exact l
 have v:=f.symm.le.trans<|w.trans g.le;apply v.balance;simp only[da7];linarith only[]
lemma xB(h:x<=y):lE D.v x.val y.val:=vz<|vr.mpr h
lemma Ii(h:lE D.v x.val y.val)(e:a-b<=x-y):lE D.v a.val b.val:=by apply h.balance;change a-b<=x-y;exact e
lemma qYH(h:lE D.v x.val 0)(e:a-b<=x):lE D.v a.val b.val:=by apply h.balance;rw[sub_zero];change a-b<=x;exact e
lemma qYJ(h:lE D.v x.val y.val)(e:lE D.v 0 a.val)(l:a=x-n)(j:y<=b):lE D.v n.val b.val:=by apply h.absorb e;rw[l,da7];linarith only[vr.mpr j]
lemma qYI(h:lE D.v 0 x.val)(k:lE D.v x.val y.val)(e:a<=0):lE D.v a.val y.val:=(xB e).trans<|h.trans k
lemma tighten{E:sC}(e:E<=D)(h:¬ E.Tiny x.val):¬ D.Tiny x.val:=λk=>h<|k.mono e
lemma zFk(u:D.Mod a.val)(m:D.Mod b.val)(n:D.Mod x.val)(l:0<=y):D.Mod (max (x-y-a*b) 0).val:=by apply qW1 (y:=x-a*b)<|n.sub<|u.mul m;linarith only[l]
end Job
end OAI.NumberTheory.EllipticRank.Flux
end
noncomputable section
open OAI.NumberTheory.RankCircuits renaming Growth.AlmostEq-> eG,Growth.AlmostLE-> lE,NSA.Legal-> lL,NSA.Pin21.start-> pS,NSA.Scale-> sC,NSA.Scale.sum-> va
open OAI.NumberTheory.RankCircuits.NSA.Pin21
namespace OAI.NumberTheory.EllipticRank.Flux
open Gems FQ RankCircuits NSA Pin21 HX Growth ScaleSeq
variable{z:wh}[Regime z]{m:Mill z}
namespace Job
variable{p:Job m}{I J:qx}[wc z.G I][wc z.G J]
namespace Seat
variable(a:p.Seat)
def kA(U:a.X.Sub):=va λi=>a.leak i U
def deficit(U:a.X.Sub):=O0 z 21*charge m U+(2*m.lip*O0 z 20)*a.kA U
def KA4(U:a.X.Sub):=a.deficit U/O0 z 19
lemma Q0N(U:a.X.Sub):lL (λi=>a.leak i U):=vD λT _ i=>((legal_leak.M<|wR a).A i).A<|wR U
@[simp] theorem qr3:a.deficit ⊥ = 0:=by simp only[deficit,kA,a.bare.zS,leak_bot,q5,mul_zero,add_zero]
@[simp] theorem qr5:a.deficit ⊤ = 0:=by simp only[deficit,kA,a.bare.GM,leak_top,q5,mul_zero,add_zero]
@[simp] theorem zvv:a.KA4 ⊥ = 0:=by simp[KA4]
@[simp] theorem zvx:a.KA4 ⊤ = 0:=by simp[KA4]
lemma Cg(U):0<=a.kA U:=Scale.sum_nonneg (a.Q0N U) λi=>a.leak_nonneg i _
lemma leak_le(U)(i):a.leak i U<=a.kA U:=Scale.single_le_sum (a.Q0N U) (λi=>a.leak_nonneg i _) i
lemma yE(m:Mill z):1<=m.lip:=by apply vr.mp;exact one_le_two.trans<|(dcC 14).trans (Zg m).2
lemma Dz(U):0<=a.deficit U:=dco (vj (ejPos (aJ z) (i:=21) aZ).le<|charge_nonneg _)
 (vj (vj (vj zero_le_two<|q3.trans<|Seat.yE m) (ejPos (aJ z) (i:=20) aZ).le)<|a.Cg U)
lemma Yn(U):0<=a.KA4 U:=qd (a.Dz _) (ejPos (aJ z) (i:=19) aZ).le
def Safe(U:a.X.Sub):=zef.Mod (a.KA4 U).val
lemma eQ:a.Safe ⊥:=by rw[Safe,zvv];exact zef.mod_zero
lemma safe_top:a.Safe ⊤:=by rw[Safe,zvx];exact zef.mod_zero
end Seat
lemma m8{U:(p.deck I).X.Sub}(h:(EjS 16).Mod ((p.deck I).KA4 U).val):p.Sync U:=by
 let a:=p.deck I
 have e:=zHJ (aJ z) (Seat.yE m)
  (charge_nonneg (m:=m) U) (a.Cg U) h
 exact⟨e.1,λi=>KFH (a.leak_nonneg i U) (a.leak_le U i) e.2⟩
lemma Seat.Safe.sync{U:(p.deck I).X.Sub}(h:(p.deck I).Safe U):p.Sync U:=m8<|dbE h<|KB1 aZ
lemma l0:Score (p:=p) λa U=> -a.kA U:=by
 convert Score.sum (kf (p:=p))
  (vD λ _ _ i=>vB λ _ r _ a=>vB λ _ v _ u=>Scale.legal_neg.M<|((Seat.legal_leak.M<|a.R v).A<|(i.R r).R v).A u) using 1
 funext a U;have h:=dcy (-1)<|a.Q0N U;simpa only[neg_one_mul,Seat.kA]using h.symm
lemma l3:Score (p:=p) λa U=> -a.deficit U:=by
 simp only[Seat.deficit,neg_add,<-mul_neg];exact(Score.qWv.mul (ejPos (aJ z) (i:=21) aZ).le).add (l0.mul<|vj (vj zero_le_two<|q3.trans<|Seat.yE m) (ejPos (aJ z) (i:=20) aZ).le)
lemma Sn:Score (p:=p) λa U=> -a.KA4 U:=by
 simp only[Seat.KA4,<-neg_div];exact l3.div (ejPos (aJ z) (i:=19) aZ).le
lemma d6{f:Form p}(h:Score λa U=> -f a U):lL f:=by have l:=(show lL (λa U=> - -f a U) from vD λ _ _ a=>vB λ _ r _ u=>Scale.legal_neg.M<|(h.zlJ.M<|a.R r).A u);simpa only[neg_neg]using l
lemma Seat.qmu:lL (@Seat.kA z _ m p):=d6 l0
lemma Seat.ui:lL (@Seat.KA4 z _ m p):=d6 Sn
namespace Seat
structure Rated(a:p.Seat):Prop where
 mass:zef.Mod a.X.dim.val
 cap (j):a.price j ⊤≤ (p.target j/1000)*a.X.dim
 mono (j) {U V}:a.Safe U->a.Safe V->U<=V →
  (lE qz5.v ((a.price j U).val) (a.price j V).val)
lemma fq{a:p.Seat}(e:Embed a (p.deck Big))(j:p.tests){U V}(u:a.Safe U)(v:a.Safe V)(h:U<=V):(lE qz5.v ((a.price j U).val) (a.price j V).val):=by
 rw[<-e.score (qH j) U,<-e.score (qH j) V]
 have s{W} (w:a.Safe W):p.Sync (e.f.image W):=by
  apply Safe.sync;rw[Safe,neg_inj.mp<|e.score Sn W];exact w
 exact p.ok.price_mono j (s u) (s v)<|e.f.image_mono h
lemma sn(a:p.Seat)(j:p.tests):(a.pow I).price j ⊤ = z.G.res (hcard I)*a.price j ⊤:=by
 simpa only[HX.Obj.Sub.pow_top]using(qH j).pow a ⊤ I
end Seat
lemma Seat.eW(a:p.Seat):(a.pow I).X.dim=z.G.res (hcard I)*a.X.dim:=by
 simpa only[dbr,HX.Obj.Sub.pow_top,HX.Obj.Sub.dim_top]using
  (Score.Gc 1).pow a ⊤ I
lemma qC(p:Job m):p.base.Rated where
 mass:=by change zef.Mod p.V.dim.val;exact(p.zD.2.1.mono<|KB1 (i:=5) (j:=14) aZ)
 cap j:=by
  have h:(p.base.pow Big).price j ⊤≤ _*(p.base.pow Big).X.dim:=p.ok.price_top j;rw[Seat.sn,Seat.eW,mul_left_comm]at h;exact le_of_mul_le_mul_left h (by rw[Big,dcS,deD];exact(ejPos (aJ z) (i:=12) aZ))
 mono j {_ _}:=by
  have h:0<EjN 12:=by
   rw[<-hnatCast_lt (α:=ℝ),hnatCast_zero,deD];linarith only[(dd9 12).left,(dd9 0).right.left,(Q_large 510000000).left]
  have ne:Nonempty Big:=by unfold Big;(revert h;refine(w5 (ad pS<|EjN 12) _) ?_;intro _ h);exact⟨⟨0,h⟩⟩
  exact Seat.fq (.single p.base ne.some) j
lemma Az(p:Job m)(hI:hcard I<=hcard Big):(p.deck I).Rated where
 mass:=by
  rw[deck,Seat.eW];rw[Big,dcS]at hI;have hi:(hcard I:qt)<=Ej 12:=by rw[<-deD];exact dbJ.mpr hI
  have mm:zef.Mod (hcard I):=
   (q4 (daK _) hi).trans<|qA (i:=12) (j:=14) aZ
  exact(HE (KX5 (aJ z) (i:=14) aZ) mm).mul p.qC.mass
 cap j:=by
  rw[deck,Seat.sn,Seat.eW,mul_left_comm];exact dae (p.qC.cap j)<|wW (z.G.small_mod I)<|daK _
 mono j:=Seat.fq (Embed.qkU p.base hI).some j
abbrev Menu(p:Job m):=((Arr Page p.tests)).El
namespace Menu
variable(d:Menu p)
def denom:=va λi=>p.target<|d i
def KA9(a:p.Seat)(U:a.X.Sub):=va λi=>charge m<|a.test (d i) U
def rate:=va λi=>p.rate<|d i
def B(a:p.Seat)(U:a.X.Sub):z.G.R:=-a.deficit U/d.denom
def D(a:p.Seat)(U:a.X.Sub):=(va λi=>a.price (d i) U)/d.denom
set_option synthInstance.maxSize 2048 in
lemma uv:lL (λi=>p.target<|d i):=vD λ _ _ i=>p.legal_target.M<|(vf d).M i
lemma dz:lL (λi=>p.rate<|d i):=vD λ _ _ i=>p.legal_rate.M<|(vf d).M i
lemma t9(a:p.Seat)(U:a.X.Sub):lL (λi=>a.price (d i) U):=vD λT _ i=>((Seat.legal_price.M<|wR a).A<|(vf d).M i).A<|wR U
lemma tz(a:p.Seat)(U:a.X.Sub):lL (λi=>charge m<|a.test (d i) U):=vD λT _ i=>let j:=(vf d).M i;let x:=v2 a T
  ((legal_charge (m:=m)).M<|((Seat.legal_src p).M x).A j).A
   (wb ((Seat.legal_test.M x).A j) U)
lemma uj(f:Page->z.G.R)(hf:lL f:=by exact vA _):∃i j:Page,O0 z 19*f i<=va f/\va f≤ O0 z 19*f j:=by
 have:=dby z.G Page
 obtain⟨i,h⟩:=hf.exists_min;obtain⟨j,k⟩:=hf.exists_max;refine⟨i,j,?_,?_⟩
 · rw[<-nl,<-q5]
   exact dbZ (vh _) hf h
 · rw[<-nl,<-q5]
   exact dbZ hf (vh _) k
lemma ZA:0<d.denom/\bZ qpC (d.denom/O0 z 19):=by
 unfold denom;obtain⟨i,j,h⟩:=uj (λi=>p.target<|d i) d.uv;have t:0< O0 z 19:=ejPos (aJ z) (i:=19) aZ
 have a:=p.OQ<|d i;have b:=p.OQ<|d j;have q:=Bp t h
 exact⟨(dcf t a.1).trans_le h.1,a.1.trans_le q.1,gV a.2.1 b.2.1 q.1 q.2,Ki a.1.le q.1 a.2.2⟩
lemma z5:0<d.denom:=d.ZA.1
lemma gD:zef.Mod (d.rate/d.denom).val:=by
 unfold rate;obtain⟨i,j,h⟩:=uj (λi=>p.rate<|d i) d.dz;have t:0< O0 z 19:=ejPos (aJ z) (i:=19) aZ
 exact qjP t (qis t (p.gD<|d i) (p.gD<|d j) h)
  (λe=>d.ZA.2.2.2<|e.mono<|KB1 (i:=5) (j:=14) aZ)
lemma Rn:Score d.B:=l3.div d.z5.le
set_option synthInstance.maxSize 2048 in
lemma pJ:Score d.D:=(Score.sum (λi=>qH<|d i) (vD λ _ _ i=>vB λ _ r _ a=>(Seat.legal_price.M a).A<|(vf d).M<|i.R r)).div d.z5.le
variable(a:p.Seat)
lemma FD(U):d.B a U<=0:=div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr<|a.Dz _) d.z5.le
lemma oH(U):a.Safe U↔ zef.Mod (d.B a U).val:=by
 unfold Seat.Safe Seat.KA4 B;have t:0< O0 z 19:=ejPos (aJ z) (i:=19) aZ
 have v:=d.ZA.2
 exact qWR (v.2.1.mono<|KB1 (i:=5) (j:=14) aZ)
   (λe=>v.2.2<|e.mono<|KB1 (i:=5) (j:=14) aZ) d.z5 t
lemma m4(U):0<=d.KA9 a U:=Scale.sum_nonneg (d.tz a U) λi=>charge_nonneg _
@[simp] theorem Wr:d.D a ⊥ = 0:=d.pJ.bot _
@[simp] theorem qap:d.B a ⊤ = 0:=by simp[B]
@[simp] theorem zGO:d.KA9 a ⊤ = 0:=by
 have h(i):charge m (a.test (d i) ⊤)=0:=by
  rw[Seat.tn,(a.bare_src _).GM]
 simp only[KA9,h,q5,mul_zero]
lemma GR(U):d.D a U=d.KA9 a ⊥ / d.denom-d.KA9 a U/d.denom - (d.rate/d.denom)*U.dim:=by
 unfold D Seat.price KA9 rate
 simp_rw [vs _ U.dim]
 have g:=d.dz;have u:=d.tz a ⊥;have v:=d.tz a U
 rw[ddR (vD λ _ _ i=>(Scale.legal_sub.M<|u.M i).A<|v.M i) (vD λT _ i=>(Scale.legal_mul.M<|wR U.dim).A<|g.M i),ddR u v,dcy _ g];ring
end Menu
namespace Seat.Rated
variable{a:p.Seat}(h:a.Rated)(d:Menu p)
include h
lemma Xr:d.D a ⊤≤ a.X.dim/1000:=by
 unfold Menu.D;rw[dbb d.z5,Menu.denom,<-dcy _ d.uv]
 exact dbZ (d.t9 a ⊤)
  (vD λT _ i=>(Scale.legal_mul.M<|wR (a.X.dim/1000)).A<|d.uv.M i)
  (λi=>(h.cap _).trans_eq (by ring))
lemma aM{U V}(hu:a.Safe U)(hv:a.Safe V)(le:U<=V):(lE qz5.v ((d.D a U).val) (d.D a V).val):=by
 have u:=d.t9 a U;have v:=d.t9 a V
 obtain⟨_,j,_,g⟩:=Menu.uj (λi=>a.price (d i) U-a.price (d i) V)
  (vD λ _ _ i=>(Scale.legal_sub.M<|u.M i).A<|v.M i)
 rw[ddR u v]at g;have l:=daA g d.z5.le;rw[sub_div]at l;unfold Menu.D;have k:=tighten (KB1 (i:=5) (j:=10) aZ) d.ZA.2.2.2
 refine Yq (n:=O0 z 19/d.denom) (h.mono (d j) hu hv le) ?_
  (qKh k)<|qd (ejPos (aJ z) (i:=19) aZ).le d.z5.le
 rw[div_mul_eq_mul_div];exact l
lemma qLI:zef.Mod (d.KA9 a ⊥ / d.denom).val:=by
 have c:=h.Xr d;rw[Menu.GR,Menu.zGO,zero_div,HX.Obj.Sub.dim_top]at c
 exact qgs _ _ _ (qd (d.m4 a _) d.z5.le)
  a.X.dim_nonneg d.gD h.mass c
lemma KLY(U):zef.Mod (max (d.D a U) 0).val:=by
 rw[Menu.GR]
 exact zFk d.gD (I3 U.dim_nonneg U.dim_le h.mass)
  (h.qLI d)<|qd (d.m4 a _) d.z5.le
lemma qaM{U}(hu:a.Safe U):zef.Mod (d.D a U).val:=by
 have c:=h.aM d a.eQ hu bot_le;rw[Menu.Wr]at c;exact a7 (KB1 (i:=10) (j:=14) aZ) c<|h.KLY d U
lemma zG8{U}(hu:a.Safe U):zef.Mod (d.KA9 a U/d.denom).val:=by have c:=h.qaM d hu;rw[Menu.GR]at c;have u:=d.gD.mul<|I3 U.dim_nonneg U.dim_le h.mass;exact qZf (a:=d.rate/d.denom*U.dim) u c rfl (h.qLI d)
lemma qaK:(lE qz5.v ((0:z.G.R).val) (d.D a ⊤).val):=by rw[<-Menu.Wr d a];exact h.aM d a.eQ a.safe_top bot_le
end Rated
namespace Safe
variable{a:p.Seat}{U V:a.X.Sub}
lemma lattice(h:a.Safe U)(k:a.Safe V):a.Safe (U⊓V)/\a.Safe (U⊔V):=by have w:=Sn.supermod U V;simp only[<-neg_add,neg_le_neg_iff]at w;exact qW0 (a.Yn _) (a.Yn _) w h k
lemma sup(h:a.Safe U)(k:a.Safe V):a.Safe (U⊔V):=(h.lattice k).2
end Seat.Safe
open HX.Obj
namespace Menu
variable(d:Menu p)
def left(t:z.G.R)(a:p.Seat)(U:a.X.Sub):z.G.R:=d.B a U+(1-t)*U.dim
def right(t:z.G.R)(a:p.Seat)(U:a.X.Sub):z.G.R:=d.B a U+d.D a U+(-1-t)*U.dim
def pot(t:z.G.R)(a:p.Seat)(x:a.X.Sector):=d.left t a x.lo+d.right t a x.hi
lemma legal_left:lL (d.left):=by
 refine vD λ _ _ e=>vB λ _ v _ k=>vB λP w _ t=>?_;have c:=(e.R v).R w;have a:=k.R w;have x:=(Seat.legal_X p).M a
 exact(Scale.legal_add.M<|(d.Rn.zlJ.M a).A t).A
  ((Scale.legal_mul.M<|(Scale.legal_sub.M<|wR (1:z.G.R)).A c).A<|(Sub.legal_dim.M x).A t)
lemma legal_right:lL (d.right):=by
 refine vD λ _ _ e=>vB λ _ v _ k=>vB λP w _ t=>?_;have c:=(e.R v).R w;have a:=k.R w;have x:=(Seat.legal_X p).M a
 exact(Scale.legal_add.M<|(Scale.legal_add.M<|(d.Rn.zlJ.M a).A t).A<|(d.pJ.zlJ.M a).A t).A
  ((Scale.legal_mul.M<|(Scale.legal_sub.M<|wR (-1:z.G.R)).A c).A<|(Sub.legal_dim.M x).A t)
lemma qPR:lL (d.pot):=by
 refine vD λ _ _ e=>vB λ _ v _ k=>vB λP w _ t=>?_;have c:=(e.R v).R w;have a:=k.R w;have x:=(Seat.legal_X p).M a
 exact(Scale.legal_add.M<|((d.legal_left.M c).A a).A<|(Sector.legal_lo.M x).A t).A
  (((d.legal_right.M c).A a).A<|(Sector.legal_hi.M x).A t)
end Menu
end Job
end OAI.NumberTheory.EllipticRank.Flux
end
noncomputable section
open OAI.NumberTheory.RankCircuits renaming Growth.AlmostEq-> eG,Growth.AlmostLE-> lE,HX.Hom-> hH,HX.Obj.prod-> hO,NSA.Legal-> lL,NSA.Pin21.ask-> aA,NSA.Pin21.prev-> pR,NSA.Pin21.start-> pS,NSA.Scale-> sC,NSA.fixed-> nF,HX.Hom.id-> vZ,NSA.Scale.sum-> va,HX.Obj.pi-> q0
open OAI.NumberTheory.RankCircuits.NSA.Pin21
namespace OAI.NumberTheory.EllipticRank.Flux
open Gems FQ RankCircuits NSA Pin21 HX Growth ScaleSeq
variable{z:wh}[Regime z]{m:Mill z}
namespace Job
variable{p:Job m}{I J:qx}[wc z.G I][wc z.G J]
open HX.Obj
namespace Menu
variable(d:Menu p)
section
variable(t:z.G.R)
lemma PB:Score (d.left t):=d.Rn.add<|Score.Gc _
lemma rH:Score (d.right t):=(d.Rn.add d.pJ).add<|Score.Gc _
variable(a:p.Seat)
@[simp] theorem qNs:d.left t a ⊥ = 0:=(d.PB t).bot a
@[simp] theorem zqH:d.right t a ⊥ = 0:=(d.rH t).bot a
@[simp] theorem pot_bot:d.pot t a ⊥ = 0:=by simp[pot]
@[simp] theorem qNv:d.left t a ⊤ = (1-t)*a.X.dim:=by simp[left]
lemma right_eq(U):d.right t a U=d.left t a U+d.D a U-2*U.dim:=by unfold left right;ring
lemma CE(x)(s):d.pot t a x=d.pot s a x-(t-s)*x.mass:=by unfold pot left right Sector.mass;ring
lemma Bk(x):d.pot 0 a x=d.B a x.lo+d.B a x.hi+d.D a x.hi-(x.hi.dim-x.lo.dim):=by unfold pot left right;ring
lemma zim(x):d.pot 0 a x<=d.D a x.hi:=by rw[Bk];linarith[d.FD a x.lo,d.FD a x.hi,Sub.dim_mono x.le]
lemma ny:d.pot 0 a ⊤ = d.D a ⊤:=by simp[Bk]
lemma pot_supermod(x y):
  d.pot t a x+d.pot t a y<=d.pot t a (x⊓y)+d.pot t a (x⊔y):=by
 unfold pot;rw[add_add_add_comm]
 conv=>rhs;rw[add_add_add_comm]
 exact qa ((d.PB t).supermod ..) ((d.rH t).supermod ..)
lemma zii(x:(a.pow I).X.Sector):d.pot t (a.pow I) x<=va λi=>d.pot t a (x.fragment i):=by
 have j:lL (λi:I=>x.fragment i):=by
   refine vD λP _ h=>?_;have k:Plot (λ(_:P) (_:I)=>a.X):=vB λQ _ _ _=>v2 a.X Q
   exact((((wb (Sector.legal_fragment P) I).A (vd λ _=>(inferInstance:wc z.G I))).A k).A<|wR x).A h
 unfold pot;rw[ddQ]
 ·exact qa ((d.PB t).qCO ..) ((d.rH t).qCO ..)
 · exact vD λP _ h=>((d.PB t).zlJ.M<|wR a).A
    ((wb (Sector.legal_lo P) a.X).A<|j.M h)
 · exact vD λP _ h=>((d.rH t).zlJ.M<|wR a).A
    ((wb (Sector.legal_hi P) a.X).A<|j.M h)
lemma Ak(x:a.X.Sector):d.pot t (a.pow I) (x.pow I)=z.G.res (hcard I)*d.pot t a x:=by rw[pot,Sector.lo_pow,Sector.hi_pow,(d.PB t).pow,(d.rH t).pow,<-dch];rfl
variable{a}{b:p.Seat}{f:(hH a.X b.X)}
lemma zik(h:Moves a b f)(x y):
  d.pot t a x+d.pot t b y ≤
   d.pot t a (x⊓y.preimage f)+d.pot t b (x.image f⊔y):=by
 unfold pot;rw[add_add_add_comm]
 conv=>rhs;rw[add_add_add_comm]
 exact qa ((d.PB t).splice h ..) ((d.rH t).splice h ..)
def yp(d:Menu p)(t:z.G.R)(a:p.Seat)(x:a.X.Sector):Prop:=∀y,(lE qz5.v ((d.pot t a y).val) (d.pot t a x).val)
namespace yp
variable{d t}{x y:a.X.Sector}
lemma transfer(h:d.yp t a x)(k:(lE qz5.v ((d.pot t a x).val) (d.pot t a y).val)):d.yp t a y:=λw=>by(apply AlmostLE.absorb k<|h w;linarith only[])
lemma nonneg(h:d.yp t a x):(lE qz5.v 0 (d.pot t a x).val):=by have g:=h ⊥;rw[pot_bot]at g;exact g
lemma pow[qz5.Small I](h:d.yp t a x):d.yp t (a.pow I) (x.pow I):=by
 intro y;rw[Ak,<-q5]
 have j:lL λi=>d.pot t a (y.fragment i):=vD λP _ h=>((wb (d.qPR P) t).A (v2 a P)).A ((((wb (Sector.legal_fragment P) I).A (vd λ _=>(inferInstance:wc z.G I))).A (show Plot (λ(_:P) (_:I)=>a.X) from vB λQ _ _ _=>v2 a.X Q)).A (wR y) |>.A h)
 have k:lL λ(_:I)=>d.pot t a x:=vD λP _ _=>v2 _ P
 have g:=Scale.sum_nonpos_thru (show qz5<=z.G from(KX5 (aJ z) (i:=10) aZ))
   (λi=>d.pot t a (y.fragment i)-d.pot t a x) (vD λ _ _ h=>(Scale.legal_sub.M<|j.M h).A<|k.M h)
   (λi=>qYD<|h<|y.fragment i)
 rw[ddR j k]at g;exact qYH g (by linarith only[d.zii t a y])
end yp
end
section
variable{a b:p.Seat}
lemma cross(t s:z.G.R){f:(hH a.X b.X)}(h:Moves a b f)(x:a.X.Sector)(y:b.X.Sector):d.pot t a x+d.pot s b y+(t-s)*(x.image f).totalLeak y≤ d.pot t a (x⊓y.preimage f)+d.pot s b (x.image f⊔y):=by rw[deE,d.CE s b y t,d.CE s b _ t];linarith[d.zik t h x y]
lemma My(t s:z.G.R)(x y:a.X.Sector):d.pot t a x+d.pot s a y+(t-s)*x.totalLeak y≤ d.pot t a (x⊓y)+d.pot s a (x⊔y):=by rw[deE,d.CE s a y t,d.CE s a _ t];linarith[d.pot_supermod t a x y]
namespace yp
variable{d}{t s:z.G.R}{x y:a.X.Sector}
lemma adjust(h:d.yp t a x)(j:d.yp s a y)(k:s<=t):d.yp s a (x⊔y):=by
 apply j.transfer
 exact qYC (h (x⊓y)) (n:=(t-s)*x.totalLeak y)
  (by linarith only[d.My t s x y])
  (vj (dbt.mpr k)<|x.totalLeak_nonneg y)
lemma qqH{f:(hH a.X b.X)}{y:b.X.Sector}(j:d.yp t a x)(k:d.yp s b y)(h:Moves a b f)(l:s<t)(r:¬ qz5.Tiny (t-s).val):qz5.Tiny ((x.image f).totalLeak y).val:=bx (x:=t-s) (fj (j (x⊓y.preimage f)) (k (x.image f⊔y)) (d.cross t s h x y)<|vj (dbt.mpr l.le)<|(x.image f).totalLeak_nonneg y) (sub_pos.mpr l) r
lemma drop(h:d.yp t a x)(j:d.yp s a y)(k:s<t)(l:¬ qz5.Tiny (t-s).val):qz5.Tiny (x.totalLeak y).val:=bx (x:=t-s) (fj (h (x⊓y)) (j (x⊔y)) (d.My t s x y)<|vj (dbt.mpr k.le)<|x.totalLeak_nonneg y) (sub_pos.mpr k) l
end yp
lemma KZW{t:z.G.R}{x:a.X.Sector}(ha:a.Rated)(j:0<=t)(h:zef.Mod (min (d.pot t a x) 0).val):a.Safe x.lo/\a.Safe x.hi:=by
 rw[d.oH,d.oH];rw[d.CE t a x 0,Bk]at h;refine lJ (d.FD a x.lo) (d.FD a x.hi) ?_ (ha.KLY d x.hi) h
 exact(dcj _<|vj (dbt.mpr j) x.mass_nonneg).trans
  (dcj _<|dbt.mpr<|Sub.dim_mono x.le)
lemma sF(ha:a.Rated):d.yp 0 a ⊤:=by
 intro x;rw[ny]
 by_cases h:0<=d.pot 0 a x
 · have s:=d.KZW ha vF (x:=x) (t:=0) (by rw[min_eq_right h];exact zef.mod_zero)
   exact(xB<|d.zim a x).trans (ha.aM d s.2 a.safe_top le_top)
 exact(xB (not_le.mp h).le).trans (ha.qaK d)
namespace yp
variable{d}{t:z.G.R}{x y:a.X.Sector}
lemma qU6(j:d.yp t a x)(ha:a.Rated):(lE qz5.v ((t*x.mass).val) (a.X.dim/1000).val):=by
 have h:=d.sF ha x;rw[ny]at h;exact qYJ h j.nonneg (by simpa only[sub_zero]using d.CE t a x 0)<|ha.Xr d
lemma qNu(j:d.yp t a y)(le:x<=y):(lE qz5.v ((d.left t a x.lo).val) (d.left t a y.lo).val):=by have h:=j ⟨_,_,le.1.trans y.le⟩;simp only[pot]at h;apply h.balance;simp only[dbX];linarith only[]
end yp
end
section
variable(t:z.G.R)(a:p.Seat)
def free(U V:a.X.Sub):=d.B a U+d.B a V+d.D a V-U.travel V-t*(U.dim+V.dim)
def sorted(U V:a.X.Sub):a.X.Sector:=⟨U⊓V,U⊔V,inf_le_left.trans le_sup_left⟩
lemma qmZ:lL (@sorted z _ m p):=by
 refine vD λ _ _ h=>vB λ _ v _ e=>vB λP w _ t=>?_;have x:=(Seat.legal_X p).M<|(h.R v).R w;have a:=e.R w
 exact(((Sector.legal_mk.M x).A<|((Sub.legal_inf.M x).A a).A t).A<|((Sub.legal_sup.M x).A a).A t).A (vd λ _=>inf_le_left.trans le_sup_left)
lemma qDk(x:a.X.Sector):d.free t a x.lo x.hi=d.pot t a x:=by rw[free,Sub.travel_of_le x.le,pot,left,right];ring
lemma zBs(U V):d.free t a U V≤ d.pot t a (sorted a U V)+(d.D a V-d.D a (U⊔V)):=by
 rw[free,pot,left,right,Sub.travel_sup];dsimp[sorted];have e:=U.dim_inf_add_sup V
 linarith[vW (t * ·) e,d.Rn.supermod U V]
variable{a t}
lemma zs6(ha:a.Rated)(k:0<=t){U V}(h:(lE qz5.v 0 (d.free t a U V).val)):a.Safe U/\a.Safe V:=by
 rw[d.oH,d.oH];unfold free at h
 refine lJ (d.FD a U) (d.FD a V) ?_ (ha.KLY d V)
  (qWn (KB1 (i:=10) (j:=14) aZ) h)
 exact(dcj _<|vj k<|dco U.dim_nonneg V.dim_nonneg).trans
  (dcj _<|Sub.travel_nonneg U V)
lemma zeC(ha:a.Rated)(j:0<=t){U V}(h:∀x:a.X.Sector,a.Safe x.lo->a.Safe x.hi → (lE qz5.v ((d.pot t a x).val) (d.free t a U V).val)):d.yp t a (sorted a U V):=by
 have g:=h ⊥ a.eQ a.eQ;rw[pot_bot]at g;obtain⟨u,v⟩:=d.zs6 ha j g
 have k:(lE qz5.v ((d.free t a U V).val) (d.pot t a<|sorted a U V).val):=by
   exact Ii (ha.aM d v (u.sup v) le_sup_right)
    (by linarith only[d.zBs t a U V])
 intro x
 by_cases b:0<=d.pot t a x
 · obtain⟨l,r⟩:=d.KZW ha j (x:=x) (by rw[min_eq_right b];exact zef.mod_zero)
   (apply AlmostLE.absorb (h x l r) k;linarith only[])
 exact qYI g k (not_le.mp b).le
end
def tx0(a:p.Seat)(r s t:z.G.R)(U V:a.X.Sub):=2*O0 z 20*(a.kA U+a.kA V)+r*U.travel V+s*U.dim+t*V.dim
def heat(a:p.Seat)(U V:a.X.Sub):=O0 z 21*(charge m U+charge m V)+d.KA9 a V
def invoice(a:p.Seat)(r s t:z.G.R)(U V:a.X.Sub):=d.heat a U V+m.lip*tx0 a r s t U V
lemma qN0:lL (@tx0 z _ m p):=by
 refine vD λ _ _ h=>vB λ _ u _ e=>vB λ _ v _ k=>vB λ _ w _ j=>vB λ _ r _ i=>vB λP s _ t=>?_;have a:=((((h.R u).R v).R w).R r).R s;have b:=(((e.R v).R w).R r).R s;have c:=((k.R w).R r).R s;have f:=(j.R r).R s;have g:=i.R s;have x:=(Seat.legal_X p).M a;have l:=Seat.qmu.M a;have d:=Sub.legal_dim.M x;have q:=(Scale.legal_mul.M<|wR (2*O0 z 20)).A<|(Scale.legal_add.M<|l.A g).A<|l.A t;have y:=(Scale.legal_add.M q).A<|(Scale.legal_mul.M b).A<|((Sub.legal_travel.M x).A g).A t
 exact(Scale.legal_add.M<|(Scale.legal_add.M y).A<|(Scale.legal_mul.M c).A<|d.A g).A
  ((Scale.legal_mul.M f).A<|d.A t)
private lemma costLegal:lL d.KA9:=by
 refine vD λ _ _ e=>vB λP w _ t=>?_
 refine((wb (Scale.legal_sum P) Page).A (vd λ _=>(inferInstance:wc z.G Page))).A (vB λQ r _ i=>?_);have a:=(e.R w).R r;have j:=(vf d).M i
 exact((legal_charge (m:=m)).M<|((Seat.legal_src p).M a).A j).A
  (((Seat.legal_test.M a).A j).A<|t.R r)
lemma jx:lL (d.heat):=by
 refine vD λ _ _ e=>vB λ _ v _ k=>vB λP w _ t=>?_;have a:=(e.R v).R w;have l:=(legal_charge (m:=m)).M<|(Seat.legal_X p).M a
 exact(Scale.legal_add.M<|(Scale.legal_mul.M<|wR<|O0 z 21).A<|(Scale.legal_add.M<|l.A<|k.R w).A<|l.A t).A ((d.costLegal.M a).A t)
lemma j0:lL (d.invoice):=by
 refine vD λ _ _ h=>vB λ _ u _ e=>vB λ _ v _ k=>vB λ _ w _ j=>vB λ _ r _ i=>vB λP s _ t=>?_;have a:=((((h.R u).R v).R w).R r).R s;have b:=(((e.R v).R w).R r).R s;have c:=((k.R w).R r).R s;have f:=(j.R r).R s;have g:=i.R s
 exact(Scale.legal_add.M<|((d.jx.M a).A g).A t).A
  ((Scale.legal_mul.M<|wR m.lip).A<|(((((qN0.M a).A b).A c).A f).A g).A t)
structure jg(τ r s t:z.G.R):Prop where
 edge:(eG zef.v ((m.lip*r/d.denom).val) 1)
 lo:(eG zef.v ((m.lip*s/d.denom).val) τ.val)
 hi:(eG zef.v ((m.lip*t/d.denom).val) (τ+d.rate/d.denom).val)
structure Quoted(a:p.Seat)(r s t v:z.G.R):Prop where
 lower:∃U V,d.invoice a r s t U V<=v
 upper (U V):v<=d.invoice a r s t U V+m.δ*d.heat a U V
lemma normalized(h r s t:z.G.R)(a:p.Seat)(U V:a.X.Sub):d.invoice a r s t U V/d.denom = d.KA9 a ⊥ / d.denom-d.free h a U V + (m.lip*r/d.denom-1)*U.travel V + (m.lip*s/d.denom-h)*U.dim + (m.lip*t/d.denom-(h+d.rate/d.denom))*V.dim:=by rw[free,GR];unfold B Seat.deficit invoice heat tx0;ring
variable{d}{τ r s t v:z.G.R}{a:p.Seat}
lemma f2(n:d.jg τ r s t)(ha:a.Rated)(U V):(eG qz5.v ((d.invoice a r s t U V/d.denom).val) (d.KA9 a ⊥ / d.denom-d.free τ a U V).val):=by
 rw[d.normalized τ]
 have h:zef.Mod (U.travel V).val:=by
  rw[Sub.travel_inf]
  exact(I3 U.dim_nonneg U.dim_le ha.mass |>.add (I3 V.dim_nonneg V.dim_le ha.mass)).sub
   (dc6 (show zef.Mod 2 from qb _)<|I3 (U⊓V).dim_nonneg (U⊓V).dim_le ha.mass)
 have k:=n.edge.mul_right h;have l:=n.lo.mul_right<|I3 U.dim_nonneg U.dim_le ha.mass;have u:=n.hi.mul_right<|I3 V.dim_nonneg V.dim_le ha.mass
 apply(k.add (l.add u) |>.shrink (KB1 (i:=10) (j:=14) aZ)).balance
 simp only[dbX,dbx,da7,dcu,Scale.R.val_one];ring
lemma qHi(d:Menu p)(ha:a.Rated){U V}(u:a.Safe U)(w:a.Safe V):zef.Mod (d.heat a U V/d.denom).val:=by
 have b(W):O0 z 21*charge m W<=a.deficit W:=daL<|vj (vj (vj zero_le_two<|q3.trans<|Seat.yE m) (ejPos (aJ z) (i:=20) aZ).le)<|a.Cg _
 have j:=(d.oH a U).mp u;have k:=(d.oH a V).mp w;rw[heat,add_div,dch,add_div];unfold B at j k
 have c(W) (h:zef.Mod (-a.deficit W/d.denom).val):zef.Mod (O0 z 21*charge m W/d.denom).val:=I3 (qd (vj (ejPos (aJ z) (i:=21) aZ).le<|charge_nonneg _) d.z5.le)
    (daA (b W) d.z5.le)<|qWX h
 exact((c U j).add<|c V k).add (ha.zG8 d w)
lemma Quoted.peak(q:d.Quoted a r s t v)(n:d.jg τ r s t)(ha:a.Rated)(w:0<=τ){U V}(h:d.invoice a r s t U V-v<=1):d.yp τ a (sorted a U V):=by
 apply zeC d ha w;intro x hu hw;rw[<-qDk];have l:=daA h d.z5.le;have k:=daA (q.upper x.lo x.hi) d.z5.le;rw[sub_div]at l;rw[add_div,mul_div_assoc]at k
 have u:Much zef.v 1 d.denom.val:=KXZ (DC (aJ z) (i:=14) (j:=19) aZ aZ)
    (tighten (KB1 (i:=5) (j:=14) aZ) d.ZA.2.2.2)
 have p:zef.Tiny (1/d.denom).val:=by
  rw[one_div,ddG];exact u.invTiny
 have le:qz5≤ zef:=KB1 aZ
 exact zAe l k (p.mono le) (((qu1 m).1.mul_mod<|d.qHi ha hu hw).mono le) (f2 n ha U V)<|f2 n ha x.lo x.hi
end Menu
open Harp
variable{T:qx}{α:Type*}
def canvas(p:Job m):Canvas p.pool p.V:=p.ok.plain_V.canvas.some
abbrev KL9(p:Job m)(u:α->p.V.Sub):Mold m α:=⟨p.V,u⟩
lemma qwU(I:qx)[wc z.G I](u v:α->p.V.Sub):Offer p.pool (((p.KL9 u).pow I).prod<|(p.KL9 v).pow I) (λ(_:T) x=>z.G.res (hcard I)*(u x).travel (v x)):=by
 apply Offer.const ((p.canvas.pow I).graph (p.canvas.pow I) (.id _)) (p.V.pow I).dim;intro x;change(((u x).pow I).prod<|(v x).pow I).travel _=_
 rw[tg (f:=vZ _) (by intro _ y;exact⟨y,by simp⟩),Hom.id_preimage,zJS]
abbrev cZ:=HFin<|EjN 20
instance:wc z.G cZ:=dbz (by rw[deD];exact(KX3 (aJ z) (i:=20) aZ))
abbrev Links(p:Job m):=ProdObj cZ p.guards
abbrev IR(p:Job m):=UnionObj p.Links p.Links
set_option synthInstance.maxSize 2048 in
lemma qGg(u:α->p.V.Sub):Offer p.pool ((p.KL9 u).pow p.IR) (λ(_:T) x=>2*O0 z 20*p.base.kA (u x)):=by
 refine Offer.via ?_ (.split _ _ _) (p.canvas.pow _);let f:p.Links->(hH p.V p.V):=λi=>p.guardMap<|isnd i
 have hf:lL f:=vD λ _ _ k=>p.legal_guard.M<|legal_isnd.M k
 obtain⟨d,hd,w⟩:=p.ok.plain_guard;let h:=p.canvas.pow p.Links
 refine Offer.const (Shade.block (hA:=vD λ _ _ _=>wR p.V) (hB:=vD λ _ _ _=>wR p.V) (hf:=hf) (hd:=vD λJ x k=>plot_subtype_mk (p:=λi d=>Pool.Paint.read d m=(f<|x i).graph.zone) (h:=λi=>w<|isnd<|x i)<|hd.M<|legal_isnd.M k) (f:=f) (λi=>⟨_,w<|isnd i⟩)<|h.prod h)
   (p.V.pow p.Links).dim ?_
 intro x;change(((u x).pow p.Links).prod<|(u x).pow p.Links).travel _=_;rw[zJP,zB8 (hA:=vD λ _ _ _=>wR p.V) (hf:=hf) (hu:=vD λ _ _ _=>wR (u x)) f λ _=>u x]
 unfold f;rw[Scale.sum_prod (vD λJ _ a=>v1 (v1 (legal_spill J) (wR p.V)) (hf.M a)|>.A (wR (u x)))]
 simp only[isnd_ipair];rw[q5,dbd,dcS];rfl
namespace Menu
variable(d:Menu p)
abbrev Bin:=q0 λi=>p.src<|d i
def probe(V:p.V.Sub):d.Bin.Sub:=Sub.pi λi=>p.base.test (d i) V
lemma Qw(V:p.V.Sub):charge m (d.probe V)=d.KA9 p.base V:=Va (hA:=by exact λI=>vB λJ r x a=>v1 (v1 (Seat.legal_src p J) (v2 (base p) J))<|v1 (vf d J) a)
   (hU:=by exact λI=>vB λJ r x a=>v1 (v1 (v1 (Seat.legal_test J) (v2 (base p) J))<|v1 (vf d J) a)<|v2 V J) λi=>p.base.test (d i) V
lemma qhg:qas d.Bin:=qas.pi (hA:=λI=>vB λJ r x a=>v1 (legal_src p J)<|v1 (vf d J) a) λi=>p.ok.bare_src<|d i
lemma qGR:Nonempty (Canvas p.pool d.Bin):=by
 obtain⟨a,h,j⟩:=p.ok.plain_tube;obtain⟨b,s,t⟩:=p.ok.plain_den
 refine⟨Canvas.pi (λi=>Canvas.source (f:=p.tube<|d i) ⟨_,j<|d i⟩ ⟨_,t<|d i⟩) (hA:=vD λ _ _ k=>p.legal_src.M<|(vf d).M k) (hc:=?_)⟩;refine vD λJ _ k=>?_;have i:=(vf d).M k;have x:=p.legal_src.M i;have y:=v2 (p.V.pow p.K) J;have c:=HX.Obj.legal_wire.M x;have u:=HX.Obj.legal_wire.M<|(HX.Obj.legal_prod.M x).A y;have v:=plot_val<|(Spell.legal_fst.M x).A y;have g:=((((Pool.Paint.legal_map (r:=p.pool)).M u).A c).A<|h.M i).A v;have l:=s.M i;exact⟨(((Desk.Dress.qkg (r:=p.pool)).M c).A g).A l,l⟩
abbrev ZL(p:Job m):=ProdObj Page p.K
abbrev jV(z:α->d.Bin.Sub):Mold m α:=⟨_,z⟩
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 580000 in
lemma zKf(v:α->p.V.Sub)(w:α->d.Bin.Sub):Offer p.pool (((p.KL9 v).pow<|ZL p).prod<|d.jV w) (λ(_:T) x=>(w x).travel<|d.probe<|v x):=by
 obtain⟨h⟩:=d.qGR
 refine Offer.via ?_ ((Mold.y1.flip _ _).trans (.prod (.refl _) (.block _ _ _))) ((p.canvas.pow _).prod h)
 obtain⟨a,k,j⟩:=p.ok.plain_tube;let f:∀i,(hH (p.src<|d i)<|p.V.pow p.K):=λi=>p.tube<|d i;have hf:lL f:=vD λ _ _ i=>p.legal_tube.M<|(vf d).M i
 let Y:=(p.V.pow p.K).pow Page
 have c:lL (λi=>p.src (d i)):=vD λ _ _ i=>p.legal_src.M<|(vf d).M i;have b:lL (λ _:Page=>pow p.V p.K):=vD λ _ _ _=>wR _
 refine Offer.const (Shade.block (hA:=c) (hB:=b) (hf:=hf) (hd:=vD λJ x i=>plot_subtype_mk (p:=λi d=>Pool.Paint.read d m=(f<|x i).graph.zone) (h:=λi=>j<|d<|x i)<|k.M<|(vf d).M i) (f:=f) (λi=>⟨_,j<|d i⟩)<|h.prod<|(p.canvas.pow p.K).pow Page) Y.dim ?_
 have epi:(Hom.block f).Surjective:=by
   rw[<-del,Hom.range_block (hA:=c) (hB:=b) (hg:=hf)]
   exact(Eq.trans (vW Sub.pi (funext λi=>(p.ok.epi (d i)).range))<|Sub.pi_top b)
 intro x;change((w x).prod<|((v x).pow p.K).pow Page).travel _=_
 rw[tg epi,Hom.preimage_block_pi (hA:=c) (hB:=b) (hg:=hf) (hV:=vD λ _ _ _=>wR (Sub.pow (v x) p.K))]
 rfl
end EllipticRank.Flux.Job.Menu
namespace RankCircuits.NSA.Pin21
open ShelfModel Transfer Transfer.Prog
universe u
variable{Γ:Type u}{C:Context Γ}
lemma KM3{A B:Obj.{0}}{a b:Γ->Type}(h:Val C A a)(k:Val C B b):Val C (Arr A B) (λt=>a t->b t):=⟨λs=>dcR (h.get s)<|k.get s⟩
lemma e7{x:qw}{f:Γ->ℕ}(h:Val C x (a:=λ _=>ℕ) f):Val C (HFin x) (λt=>Fin<|f t):=⟨λs=>rep_hfin<|h.get s⟩
lemma Ka{A:Obj.{0}}{a:Γ->Type}(h:Val C A a):Val C (hcard A) (a:=λ _=>ℕ) (λt=>Nat.card<|a t):=⟨λs=>rep_hcard<|h.get s⟩
lemma qDM{A:Obj.{0}}{a:Γ->Type}(h:Val C A a):Rel C (IsHFinite A) (λt=>Finite<|a t):=⟨λs=>rep_finite<|h.get s⟩
lemma t6{α:Type}[LE α]{x y:fixed α}{f g:Γ->α}(h:Val C x (a:=λ _=>α) f)(k:Val C y (a:=λ _=>α) g):Rel C (x<=y) (λt=>f t<=g t):=⟨λs=>ple (h.get s)<|k.get s⟩
lemma zE9{I:Obj.{0}}{a:Γ->Type}(h:Val C I a){U:HFinset I}{u:∀t,Finset<|a t}(v:Val C U (a:=λt=>Finset<|a t) u){f:I->qt}{g:(Σ s,a s)->ℝ}(k:∀x,Val (extend C x h) (f x) (a:=λ _=>ℝ) g):Val C (hsumOn U f) (a:=λ _=>ℝ) (λs=>(FMeasure.count<|u s).eval λi=>g ⟨s,i⟩):=by
 constructor;intro j s w
 exact rep_heval (h.get w) (HMeasure.rep_count (h.get w)<|v.get w) f (λi x=>g ⟨s i,x⟩)
  (λx r y e=>(k x).get (s:=λi=>⟨s<|r i,y i⟩) ⟨C.ext w r,e⟩)
lemma qZ{x:qt}{f:Γ->ℝ}(h:Val C x (a:=λ _=>ℝ) f):Val C |x| (a:=λ _=>ℝ) (λt=>|f t|):=⟨λs=>by simpa only[abs_eq_max_neg]using pmax (h.get s) (pn<|h.get s)⟩
lemma wS{x:qw}{f:Γ->ℕ}(h:Val C x (a:=λ _=>ℕ) f):Val C (x:qt) (a:=λ _=>ℝ) (λt=>(f t:ℝ)):=⟨λs=>phnat<|h.get s⟩
lemma nx{x:qt}{f:Γ->ℝ}(h:Val C x (a:=λ _=>ℝ) f):Val C (x^2) (a:=λ _=>ℝ) (λt=>f t^2):=⟨λs=>pnp 2<|h.get s⟩
lemma qVH{I:Obj.{0}}{a:Γ->Type}(h:Val C I a){U:HFinset I}{u:∀t,Finset<|a t}(v:Val C U (a:=λt=>Finset<|a t) u){x:I}{y:∀t,a t}(w:Val C x y):Rel C (x∈U) (λt=>y t∈u t):=⟨λs=>HFinset.rep_mem (h.get s) (v.get s)<|w.get s⟩
abbrev zAa(C:Context Γ)(p:Prop)(d:Claim C p:=by
   constructor
   repeat' first
     |apply here|apply hereD|apply vI|apply vJ
     | (solve | repeat' first|apply here|apply hereD|apply dea|rfl)
     |apply vM|apply v3|apply v0
     |apply vC|apply vL|apply mapV|apply mapV₂|apply dde|apply eqV|apply andV|apply orV
     |apply iffV|apply negV|apply impV|apply factV|apply inhabitedV
     |apply everyV|apply someV
     | (intro;apply laterV)
     | (dsimp +instances only[im,Sigma.casesOn];rfl)
     |rfl
   all_goals try rfl
   all_goals try (simp only[Sigma.casesOn];rfl)
   all_goals try (solve|exact pR here|exact pR vI|exact pR vJ)
   all_goals try rfl):=d
end RankCircuits.NSA.Pin21
namespace EllipticRank.Flux
open Gems FQ RankCircuits NSA Pin21 HX Growth ScaleSeq
namespace Job
variable{G:sC}{i j:ℕ}{D:sC}{x y a b n:G.R}
section
open NSA.Pin21
lemma D9(h:D.Tiny x.val):eG D.v x.val 0:=by change Much D.v (x.val-0) 1;rwa[sub_zero]
lemma VQ(h:lE D.v x.val 0)(k:lE D.v 0 x.val):D.Tiny x.val:=by have a:=h.antisymm k;change Much D.v (x.val-0) 1 at a;rwa[sub_zero]at a
lemma Mf(w:a+b<=x+y)(h:D.Tiny y.val)(t:lE D.v 0 b.val):lE D.v a.val x.val:=by apply(D9 h).le.absorb t;rw[sub_zero,zero_sub,<-Scale.R.val_neg,<-dbX,<-da7,vr];linarith only[w]
lemma n8{r v:qt}(h: |x| < G.res v)(m:eG G.v r x.val)(n:G.Mod v): |r|≤ v:=by
 by_contra! t
 have w:=((daG n).symm.le.trans<|vz t.le).trans m.abs.le;exact h.not_ge<|dbI.mpr w
lemma zE4{r v:qt}(h:eG G.v r x.val)(k: |r-v|≤ 2)(t:eG G.v v y.val): |x-y|≤ 2:=dbI.mpr<|((h.sub t).symm.abs.le).trans<|vz k
lemma qfr(x:qt)(p:0<=x):∃n:qw,(n:qt)<=x/\x<=(n:qt)+1:=by
 (revert p;refine(w5 (ad pS x) _) ?_;intro K p)
 exact⟨⌊K.2⌋₊,Nat.floor_le p,(Nat.lt_floor_add_one K.2).le⟩
lemma zAd(h:D<=G)(p:0<=x)(m:D.Mod x.val):∃n:qw,D.Mod n /\ |G.res n-x|≤ 2:=by
 obtain⟨i,j,k⟩:=qfr x.val (by rw[<-qR (G:=G),vr];exact p)
 have l:D.Mod i:=(q4 (daK i) j).trans m;have a:=IE (l.mono h) x.mod j;have b:=IE x.mod ((l.mono h).add G.mod_one) k;rw[ddt (l.mono h) G.mod_one,G.res_one,deh]at b;rw[deh]at a
 exact⟨i,l,ddj.mpr (by constructor <;> linarith only[a,b])⟩
lemma Uc(H:EjS 50<=G)(h:i<j)(k:j<=50)(u:(EjS i).Mod x.val): |x| < G.res (Ej j)/2:=by
 apply(lt_div_iff₀ zero_lt_two).mpr;apply cE H h k
 exact(show(EjS i).Mod |x.val| from(ddf (abs_abs x.val).le).trans u).mul
  (qb _)
lemma KGX(k:i<j){m:qw}(h:(EjS i).Mod m):m<=EjN j:=by exact(dbJ (α:=ℝ)).mp ((rM k).lt_of_mod h<|zero_le_two.trans<|dcC j).le
lemma zo4(H:EjS 50<=G)(s:i<j)(r:j<=50){m t:qw}(h:(EjS i).Mod m)(w:(t:qt)+m=EjN j):G.Mod t/\G.res (Ej j)/2<=G.res t:=by
 rw[deD]at w;have le:=KX5 H<|s.le.trans r;have l:=h.mono le
 have p:G.Mod t:=by
  rw[eq_sub_of_add_eq w];exact(KX3 H r).sub l
 refine⟨p,?_⟩;have k:=Uc H s r (x:=G.res m)<|HE le h;have v:=ddt p l;rw[w]at v;linarith only[(le_abs_self _).trans k.le,v]
lemma fg(w: |x-y|≤ 2)(m:D.Tiny a.val):eG D.v (b+(x-y)*a).val b.val:=by have u:D.Mod (x-y).val:=(ddf<|le_trans (vr.mpr w)<|le_abs_self 2).trans<|qb _;have t:=m.mul_mod u;rw[<-dbx,vs]at t;apply(D9 t).balance;rw[dbX];ring
lemma kI(p:1<=a):¬ D.Tiny a.val:=λk=>(Much.lt_bound k daS).not_ge (by rw[<-Scale.R.val_one (G:=G),vr];exact p)
lemma qxV(m:D.Mod (x/y).val)(n:D.Mod y.val)(h:0<y):D.Mod x.val:=by have t:=m.mul n;have e:x/y*y=x:=div_mul_cancel₀ x h.ne';rwa[<-dbx,e]at t
lemma k4(H:EjS 50<=G)(h:(EjS 5).Mod (x/G.res (Ej 19)).val):(EjS 20).Mod x.val:=qxV (h.mono<|KB1 aZ) (KU5 H aZ aZ)
   (ejPos H aZ)
lemma tinyPrice(H:EjS 50<=G)(h:¬(EjS 5).Tiny (x/G.res (Ej 19)).val)(m:(EjS 16).Mod y.val):(EjS 14).Tiny (y/x).val:=by
 have e:Much (EjS 16).v 1 x.val:=KXZ (DC H (i:=16) (j:=19) aZ aZ)
    (tighten (KB1 (i:=5) (j:=16) aZ) h)
 exact Scale.Tiny.mono (e.divTiny m)<|KB1 aZ
end
lemma Jp(h:lE D.v x.val y.val)(p:0<=a)(k:¬D.Tiny a.val):x-y<a:=by
 by_contra! c
 apply k
 exact dey h (by rw[<-qR (G:=G),vr];exact p)
   ((le_trans (by rw[<-da7,vr];exact c)<|q8 _ _))
lemma UC(D:sC)(n:ℕ):D.Mod n:=by
 induction n with
 | zero=>simpa using D.mod_zero
 | succ n h=>rw[Nat.cast_succ];exact h.add D.mod_one
lemma TI(v:¬D.Tiny x.val)(m:D.Mod y.val)(p:0<y):¬D.Tiny (x/y).val:=by intro h;have e:=h.mul_mod m;rw[<-dbx,div_mul_cancel₀ x p.ne']at e;exact v e
lemma qqy{u:G.R}(w:0<x)(v:¬ D.Tiny x.val)(l:0<=a)(r:0<=b)(s:b<=a)(k:u<=0)(hu:1/10<=n)(j:n<=1/5)(h:lE D.v (n*a).val (x/1000).val):u+(1-n)*b+2*n*x-a/8<3/4*x:=by
 have p:=Jp h (qd w.le (show(0:G.R)<=1000 by norm_num))
   (TI v (by exact_mod_cast UC D 1000) (by norm_num))
 linarith only[p,w,dau hu l,k,s,l,vj ((show(0:G.R)<=1/10 by norm_num).trans hu) r,dau j w.le]
lemma qgQ{r u t:G.R}(w:0<x)(v:¬ D.Tiny x.val)(j:D.Mod t.val)(k:0<t)(l:lE D.v a.val b.val)(h:(y-n)/8+x/(20*t)<=a-u)(d:D.Tiny (r-y).val):(r-n)/8+x/(40*t)<=b-u:=by
 have e:=TI v (show D.Mod (80*t).val from (show D.Mod 80 by exact_mod_cast UC D 80).mul j)<|dcf (by norm_num) k
 have p:=ddK w<|dcf (show(0:G.R)<80 by norm_num) k
 have f:=Jp l p.le e;have g:=Jp (y:=0) (D9 d).le p.le e;rw[show x/(20*t)=4*(x/(80*t)) by field_simp;ring]at h
 rw[show x/(40*t)=2*(x/(80*t)) by field_simp;ring]
 linarith only[f,g,h,p]
lemma qfg{r u t s z:G.R}(n:0<=t)(a:D.Tiny u.val)(b:D.Tiny s.val)(h:lE D.v y.val x.val)(k:x<=r)(e:z=u+y-r)(w:t<=s+z):D.Tiny t.val:=by
 have q:=h.absorb (D9 (x:=s+u)<|b.add a).le
  (z:=t.val) (w:=0) (by
   rw[sub_zero,sub_zero,<-da7,<-dbX,vr]
   linarith only[k,e,w])
 exact VQ q<|xB (x:=0) n
lemma qWW(u:D.Mod a.val)(w:lE D.v x.val a.val)(l:0<=x):D.Mod x.val:=by
 have t:D.Tiny (max (x.val-a.val) 0):=w
 apply Grow.trans<|q4 (by rw[<-qR (G:=G),vr];exact l) (show x.val<=max (x.val-a.val) 0+a.val from sub_le_iff_le_add.mp (q8 _ _))
 exact t.mod.add u
lemma qWV(u:D.Mod a.val)(w:lE D.v a.val x.val):D.Mod (min x 0).val:=by
 have t:D.Tiny (max (a.val-x.val) 0):=w;rw[Scale.R.val_min,qR]
 rcases le_total 0 x.val with b|b
 ·rw[min_eq_right b];exact D.mod_zero
 rw[min_eq_left b]
 have m:D.Mod (-x.val):=(q4 (neg_nonneg.mpr b) (show -x.val<=max (a.val-x.val) 0-a.val by
   linarith only[q8 (a.val-x.val) 0])).trans (t.mod.sub u)
 simpa using m.neg
lemma a5(w:lE D.v 0 x.val)(m:D.Mod a.val)(u:lE D.v x.val a.val):D.Mod x.val:=by
 refine a7 (E:=D) vF w ?_
 rcases le_total 0 x with l|l
 ·rw[max_eq_left l];exact qWW m u l
 rw[max_eq_right l];exact D.mod_zero
lemma Jc(w:lE D.v x.val y.val)(p:0<n)(m:¬ D.Tiny n.val)(k:a-b<=(x-y)/n):lE D.v a.val b.val:=by rw[div_eq_inv_mul]at k;exact Yq w k (dbj m) (inv_pos.mpr p).le
lemma qB3{E:sC}(j:E<=D)(m:D.Mod a.val)(l:lE E.v 0 x.val)(h:lE E.v (x-y).val a.val):D.Mod (min y 0).val:=by
 have v:lE E.v (-a).val y.val:=by
  apply h.absorb l;simp only[Scale.R.val_neg,da7];linarith only[]
 have t:E.Tiny (max ((-a).val-y.val) 0):=v;have w:D.Mod ((-a)-max ((-a)-y) 0).val:=m.neg.sub<|t.mod.mono j;exact qWV w<|xB (by linarith only[q8 ((-a)-y) 0])
lemma zDO{s r t:G.R}(p:0<x+(1-t)*r-(y+(1-t)*s))(h:0<=t/\t<=1)(m:D.Mod y.val)(k:x<=0)(j:0<=s)(l:0<=r)(u:D.Mod r.val):D.Mod (x+(1-t)*r-(y+(1-t)*s)).val:=I3 p.le (y:=r-y) (by linarith only[k,vj h.1 l,vj (dbt.mpr h.2) j])<|u.sub m
lemma zAh{t:G.R}{E:sC}(j:D<=E)(h:lE E.v x.val (y/t).val)(s:y/8+a/(40*t)<=n)(u:0<=a)(q:0<t)(w:Much D.v 1 t.val)(p:0<n)(m:¬ E.Tiny n.val):lE D.v (x/n).val 0:=by
 have k:y<=8*n:=by
  linarith only[s,qd u<|vj (show(0:G.R)<=40 by norm_num) q.le]
 have l:(y/t)/n<=8/t:=by
  rw[div_right_comm];exact daA ((dbb p).mpr k) q.le
 have r:=Jc h p m (a:=x/n) (b:=(y/t)/n) (by rw[sub_div])
 have d:D.Tiny ((8:G.R)/t).val:=w.divTiny (show D.Mod 8 by exact_mod_cast UC D 8)
 exact(r.shrink j).trans ((xB l).trans (D9 d).le)
lemma qLa{s r t u:G.R}(e:x<=y/\y<=x+((r+s)-(t+u)))(k:D.Tiny r.val)(l:D.Tiny s.val)(p:lE D.v 0 t.val)(c:lE D.v 0 u.val):eG D.v (y-x).val 0/\D.Tiny t.val/\D.Tiny u.val:=by
 have h:=e.1;have j:=e.2
 have w:lE D.v (y-x).val 0:=by
  apply(D9 (x:=r+s)<|k.add l).le.absorb (p.add c);simp only[da7,dbX];have q:=vr.mpr j;simp only[da7,dbX]at q;linarith only[q]
 have q:t+u<=r+s:=by linarith only[h,j]
 exact⟨w.antisymm<|xB (x:=0) (y:=y-x)<|dbt.mpr h,VQ ((Mf (a:=t) (b:=u) (x:=r) (y:=s) q l c).trans (D9 k).le) p,VQ ((Mf (a:=u) (b:=t) (x:=r) (y:=s) (show u+t<=r+s by rwa[dcJ u t]) l p).trans (D9 k).le) c⟩
lemma zNt{E:sC}(j:E<=D)(m:D.Mod a.val)(u:lE E.v 0 x.val)(h:E.Tiny ((x-y)/a).val)(p:0<a):D.Mod (min y 0).val:=by have f:=(h.mod.mono j).mul m;rw[<-dbx,div_mul_cancel₀ (x-y) p.ne']at f;exact qB3 j f u<|AlmostLE.refl _
lemma ztA{u v r s:D.R}{h j:G.R}(k:eG D.v (h+j-(x+y)).val 0)(m:eG D.v u.val x.val)(n:eG D.v v.val y.val)(l:eG D.v r.val h.val)(t:eG D.v s.val j.val):r+s=u+v:=by apply deA.mpr;apply(l.add t).trans;apply AlmostEq.trans _ (m.add n).symm;apply k.balance;simp only[da7,dbX,sub_zero]
lemma zty{u v:D.R}{r s t:G.R}(m:eG D.v u.val x.val)(n:eG D.v v.val y.val)(e:y-x+t<=r-s)(h:D.Tiny r.val)(k:lE D.v 0 s.val):lE D.v (v.val-u.val+t.val) 0:=by have a:=(n.sub m).le;apply a.absorb<|(D9 h).le.add k;have b:=vr.mpr e;simp only[da7,dbX]at b;linarith only[b]
lemma zOK{u v:D.R}(p:0<n)(l:lE D.v (v.val-u.val+(x/n).val) 0)(h:u<v):x<=0:=by
 by_contra! k
 apply h.not_ge;apply dbI.mpr;apply l.balance;have w:=vr.mpr (ddK k p).le;rw[qR]at w;linarith only[w]
lemma qgR{E:sC}{u v:D.R}(p:0<n)(k:¬E.Tiny n.val)(h:D<=E)(m:lE E.v x.val y.val)(l:lE D.v (v.val-u.val+((y-x)/n-a).val) 0):lE D.v (v-u).val a.val:=by
 have w:=Jc m p k (a:=0) (b:=(y-x)/n) (by rw[zero_sub,<-neg_div,neg_sub])
 apply l.absorb<|w.shrink h;simp only[da7,qR];linarith only[]
lemma Xt{u v:D.R}{E:sC}(j:D<=E)(h:E.Tiny x.val)(p:¬E.Tiny n.val)(g:lE D.v (v-u).val (x/(n/2)).val):v<=u:=by
 have w:=(h.mul_mod<|dbj p).mul_mod<|qb _
 have t:E.Tiny (x/(n/2)).val:=by
  rw[show x/(n/2)=x*n⁻¹*2 by rw[div_div_eq_mul_div,daU];ring]
  exact w
 apply dbI.mpr;apply(g.trans (D9<|t.mono j).le).balance;rw[sub_zero,da7]
lemma zru:((Ej 6+1)*(Ej 9+1))<=Cloud 2:=by
 have p:=Q_Cloud_gap 510000001 2
 have h(i):Grow (Q 510000001) (Ej i+1) 1:=(daT (dd9 i).2.2).add<|dbo _
 exact(p.lt_of_mod (by simpa only[dbH]using(h 6).mul (h 9)) (Cloud_pos _).le).le
lemma LM{r:qt}(m:G.Mod r)(p:0<=r)(j:qw):G.Mod (min (j:qt) r):=(q4 (le_min (daK j) p)<|dck _ _).trans m
lemma Zw{r:qt}(m:G.Mod r)(p:0<=r)(j:qw):0<=G.res (min (j:qt) r)/\G.res (min (j:qt) r)<=G.res r:=⟨wW (LM m p j)<|le_min (daK j) p,IE (LM m p j) m<|dck _ _⟩
lemma Bx{r u:qt}(m:G.Mod r)(p:0<=u)(e:u+1<=r):G.res (min (u+1) r)=G.res (min u r)+1:=by have t:=(daL q3).trans e;rw[min_eq_left e,min_eq_left t,ddt ((q4 p t).trans m) G.mod_one,G.res_one]
lemma tickPart(p:0<a)(l:0<=x/\x<=a):0<=x/(2*a)/\x/(2*a)<=1/2:=⟨qd l.1<|vj zero_le_two p.le,(dbb<|dcf zero_lt_two p).mpr (by linarith only[l.2])⟩
lemma zHz(t:1<=b)(p:0<a)(l:0<=x/\x<=b)(k:0<=y/\y<=a):0<=(x+y/(2*a))/(10*b)/\(x+y/(2*a))/(10*b)<=1/5:=by
 have w:=tickPart p k;have u:0<10*b:=by linarith only[t]
 exact⟨qd (dco l.1 w.1) u.le,(dbb u).mpr (by linarith only[t,l.2,w.2])⟩
lemma zHB(t:0<b)(p:0<a)(l:0<=x/\x<=a)(k:0<=y/\y<=a)(v:G.R):1/(20*b)<=(v+1+y/(2*a)-(v+x/(2*a)))/(10*b)∧ (v+1+y/(2*a)-(v+x/(2*a)))/(10*b)<=1/b:=by
 have u:0<10*b:=dcf (by norm_num) t
 rw[show 1/(20*b)=(1/2)/(10*b) by ring,show 1/b=10/(10*b) by field_simp]
 rw[div_le_div_iff_of_pos_right u,div_le_div_iff_of_pos_right u];have h:=tickPart p l;have g:=tickPart p k
 constructor <;> linarith only[h.1,h.2,g.1,g.2]
lemma tickTiny(t:0<b)(p:0<a)(l:D.Mod a.val)(k:D.Mod b.val):0<1/(2*a)/(10*b)/\ ¬D.Tiny (1/(2*a)/(10*b)).val:=by
 have x:=dcf zero_lt_two p;have y:0<10*b:=dcf (by norm_num) t
 exact⟨ddK (one_div_pos.mpr x) y,TI (TI (kI (a:=1) vF) ((show D.Mod 2 from qb _).mul l) x) ((show D.Mod 10 by exact_mod_cast UC D 10).mul k) y⟩
lemma zkX(e:b-a<=n*(y-x))(m:D.Mod a.val)(q:0<=b)(p:0<n)(r:Much D.v 1 n.val):lE D.v x.val y.val:=by
 have u:x-y<=a/n:=(le_div_iff₀ p).mpr (by linarith only[e,q])
 exact(xB u).trans (D9 (x:=a/n) (r.divTiny m)).le |>.balance
  (by rw[sub_zero,da7])
lemma qWo(h:lE D.v 0 x.val):D.Tiny (min x 0).val:=by
 have t:D.Tiny (max (-x.val) 0):=by simpa[Scale.Tiny,lE]using h
 rw[Scale.R.val_min,qR]
 rcases le_total 0 x.val with e|e
 ·rw[min_eq_right e];exact D.tiny_zero
 rw[min_eq_left e];rw[max_eq_left<|neg_nonneg.mpr e]at t;simpa using t.neg
lemma qpB:QS 510000000<=EjS 5:=by
 have h:(EjS 5).Mod (Q 510000000):=by rw[<-Ej_zero];exact qA aZ
 exact(QS_cmp 510000000).1.change h
lemma qAI(H:EjS 50<=G):EjS 5<G:=by
 refine lt_of_le_not_ge (KX5 H aZ) ?_
 intro h;exact rM (i:=5) (j:=6) aZ<|(KX3 H (i:=6) aZ).mono h
lemma qvy{E:sC}{u v:D.R}(j:E<=D)(l:u<=v)(h:¬E.Tiny (v-u).val):u<v:=l.lt_of_ne λe=>h (by rw[e,sub_self,qR];exact E.tiny_zero)
lemma qvz(H:EjS 50<=G){E:sC}{r s:(EjS 5).R}(y:E<=EjS 5)(l:r<s)(h:¬E.Tiny (s-r).val)(k:lE (EjS 5).v (s-r).val (x/(a/2)).val)(p:0<a)(w:¬(EjS 6).Tiny a.val):1/G.res (Ej 7)<=x:=by
 by_contra! b
 have t:lE (EjS 5).v (s-r).val ((1/G.res (Ej 7))/(a/2)).val:=by
  exact k.trans<|xB<|daA b.le<|qd p.le zero_le_two
 have q:=DC H (i:=6) (j:=7) aZ aZ
 have u:(EjS 6).Tiny (1/G.res (Ej 7)).val:=q.divTiny (EjS 6).mod_one;exact l.not_ge<|Xt (KB1 (i:=5) (j:=6) aZ) u w t
lemma zIQ:Ej 10*Ej 6<=Ej 12:=((rM (i:=10) (j:=12) aZ).lt_of_mod ((qA (i:=10) (j:=10) vF).mul<|qA (i:=6) aZ)<|zero_le_two.trans<|dcC _).le
lemma qzS(H:EjS 50<=G)(p:x<=1/G.res (Ej 9))(k:1/G.res (Ej 7)-y<=1/G.res (Ej 9)):x<=y/100/\1/G.res (Ej 8)<=y:=by
 let T:=λi=>G.res<|Ej i
 have e:101*T 7<T 9:=cE H (i:=7) (j:=9) aZ aZ
   ((show(EjS 7).Mod 101 from dax ((show(EjS 7).Mod 2 from qb _).pow 7) (by norm_num) (by norm_num)).mul<|KU5 H (i:=7) vF aZ)
 have d:2*T 7<T 8:=cE H (i:=7) (j:=8) aZ aZ
   ((show(EjS 7).Mod 2 from qb _).mul<|KU5 H (i:=7) vF aZ)
 have h:0<T 7:=ejPos H aZ
 have s:0<T 8:=ejPos H aZ
 have l:0<T 9:=ejPos H aZ
 have a:101/T 9<=1/T 7:=(div_le_div_iff₀ l h).mpr (by linarith only[e])
 have b:2/T 8<=1/T 7:=(div_le_div_iff₀ s h).mpr (by linarith only[d])
 change x<=1/T 9 at p;change 1/T 7-y<=1/T 9 at k;change _/\1/T 8<=_;rw[show 101/T 9=101*(1/T 9) by ring]at a
 rw[show 2/T 8=2*(1/T 8) by ring]at b
 constructor <;> linarith only[p,k,a,b,one_div_pos.mpr l]
lemma qnG(H:EjS 50<=G):G.res (Ej 10)*(2*G.res (Ej 15))<=G.res (Ej 16):=(cE H (x:=G.res (Ej 10)*(2*G.res (Ej 15))) (i:=15) (j:=16) aZ aZ<|(KU5 H (i:=10) (j:=15) aZ aZ).mul<|(show(EjS 15).Mod 2 from qb _).mul<|KU5 H (i:=15) vF aZ).le
lemma Vw(H:EjS 50<=G)(h:G.res (Ej 10)*(1/G.res (Ej 8))<=x):1<=x:=by
 have m:=cE H (i:=8) (j:=10) aZ aZ<|KU5 H vF aZ
 rw[<-mul_div_assoc,dbH]at h
 exact(one_le_div (ejPos H aZ)).mpr m.le |>.trans h
lemma qfk(H:EjS 50<=G)(t:0<a)(m:¬(EjS 5).Tiny a.val)(h:G.res (Ej 10)*(1/G.res (Ej 8))<=x)(w:y-6*a*x<=G.res (Ej 10)/G.res (Ej 9)):y<=10*a*x:=by
 have u:G.res (Ej 8)/G.res (Ej 9)<=a:=by
  by_contra! e
  apply tighten (KB1 (i:=5) (j:=8) aZ) m
  exact KFH t.le e.le<|(DC H (i:=8) (j:=9) aZ aZ).divTiny<|KU5 H (i:=8) vF aZ
 have l:0<G.res (Ej 8):=ejPos H aZ
 have k:0<G.res (Ej 10):=ejPos H aZ
 have r:G.res (Ej 10)/G.res (Ej 9)<=a*x:=by
  refine le_trans ?_ (dae h t.le);rw[show a*(G.res (Ej 10)*(1/G.res (Ej 8)))=a*G.res (Ej 10)/G.res (Ej 8) by ring]
  rw[le_div_iff₀ l,div_mul_eq_mul_div,vs<|G.res<|Ej 10,<-div_mul_eq_mul_div];exact dau u k.le
 linarith only[w,r,dcf t<|daS.trans_le<|Vw H h]
lemma bh(H:EjS 50<=G)(i:ℕ)(k:i<=50):1/G.res (Ej 9)<=G.res (Ej i):=(one_div_le_one_div_of_le daS<|WI H (i:=9) aZ).trans
   (by rw[div_one];exact WI H k)
lemma qmd(H:EjS 50<=G)(h:x+G.res (Ej 11)<=1/G.res (Ej 9)):x≤ -G.res (Ej 11)/2:=by
 have e:2<=G.res (Ej 11):=by
  have u:=IE (show G.Mod 2 from qb _) (KX3 H (i:=11) aZ)<|dcC _
  simpa using u
 have a:=one_div_le_one_div_of_le daS<|WI H (i:=9) aZ
 rw[div_one]at a;linarith only[e,h,a]
lemma qjJ(H:EjS 50<=G){t r s:G.R}(l:lE (EjS 10).v 0 x.val)(k:lE (EjS 10).v y.val a.val)(d:a<=t/1000*r)(z:lE (EjS 10).v x.val y.val)(e:s<=r)(p:0<=s)(m:(EjS 5).Mod r.val)(u:(EjS 5).Mod t.val):|y-x-6*t*s|≤ G.res (Ej 7):=by
 have q:=KB1 (i:=5) (j:=10) aZ
 have w:lE (EjS 5).v 0 (y-x).val:=by
  apply(z.shrink q).balance;rw[da7];linarith only[]
 have h:lE (EjS 5).v (y-x).val (t/1000*r).val:=by
  apply((k.trans<|xB d).shrink q).absorb (l.shrink q);rw[da7];linarith only[]
 have g:(EjS 5).Mod (t/1000*r).val:=by
  have v:¬(EjS 5).Tiny (1000:G.R).val:=kI (by norm_num)
  exact(iK u v).mul m
 have j:(EjS 5).Mod (y-x-6*t*s).val:=(a5 w g h).sub (((show(EjS 5).Mod 6 by
   exact_mod_cast UC (EjS 5) 6).mul u).mul (I3 p e m))
 exact(cE H (i:=5) (j:=7) aZ aZ (x:=|y-x-6*t*s|) j.abs).le
lemma qjK(H:EjS 50<=G)(k:1/G.res (Ej 7)<=x)(e:y<=2*x)(p:0<a)(v:¬ (EjS 5).Tiny (a/G.res (Ej 19)).val):(y-6*x)*a+G.res (Ej 11)<=0:=by
 have u:Much (EjS 11).v 1 a.val:=KXZ (DC H (i:=11) (j:=19) aZ aZ)
    (tighten (KB1 (i:=5) (j:=11) aZ) v)
 have g:G.res (Ej 11)*G.res (Ej 7)<a:=by
  apply Scale.R.val_lt.mp;have n:=vr.mpr p.le;rw[qR]at n
  exact u.lt_of_mod ((KU5 H (i:=11) vF aZ).mul<|KU5 H (i:=7) (j:=11) aZ aZ) n
 have w:G.res (Ej 11)<=x*a:=by
  refine le_trans ?_ (dau k p.le);rw[div_mul_eq_mul_div,dbr];exact(le_div_iff₀<|ejPos H aZ).mpr g.le
 linarith only[w,dau e p.le,ejPos H (i:=11) aZ]
lemma zzF{u:qt}(m:(SlackS 550000000).Mod u):u*(2*hlog (Ej 19))<=Slack 2:=by
 let D:=SlackS 550000000;have q:D.Mod (Q 509999999):=(daT<|Q_Slack_gap 550000000).expand (ddl _).2;have k:D.Mod (Q 0):=(daT<|Q_gap (by decide:0<509999999)).expand q
 have t:D.Mod (hlog<|Q 510000000):=(daT (logQ_large 510000000).2.2).expand k
 have b:D.Mod (Qbits 510000000):=(q4 (daK _) (Qbits_cmp _).2).trans
   ((show D.Mod 2 from qb _).mul t)
 have h:=(Ejbits_trigger 19).2.2.expand b
 have p:0<=hlog (Ej 19):=by
  rw[hlog_Ej];exact vj (daK _)<|(show(0:qt)<=1/2 by norm_num).trans hlog_two.1
 have a:D.Mod (hlog<|Ej 19):=(q4 p (log_Ej_trigger 19).1).trans h
 have j:Much D.v 1 (Slack 2):=(Slack_gap (by decide:2<550000000)).shrink (ddl _).1
 exact(j.lt_of_mod (m.mul<|(show D.Mod 2 from qb _).mul a) (dbW _).le).le
lemma h9{u:qt}(m:(SlackS 550000000).Mod u):(EjS 5).Mod u:=by
 have k:=(Slack_growth 550000000).2.2.1;rw[Slack_zero,<-Ej_zero]at k
 have h:(EjS 5).Mod (Slack 550000000):=(q4 (dbW 550000000).le k).trans<|qA aZ
 exact m.mono<|(ddl _).1.change h
lemma available{u:qt}(H:EjS 50<=G)(a:eG G.v u x.val)(g: |x|≤ 2*G.res (Ej 7)): |u|≤ Ej 8:=by
 have b:2*G.res (Ej 7)<G.res (Ej 8):=cE H (i:=7) (j:=8) aZ aZ
    ((show(EjS 7).Mod 2 from qb _).mul<|KU5 H vF aZ)
 exact n8 (g.trans_lt b) a<|KX3 H aZ
lemma enough{u m:qt}(H:EjS 50<=G)(n:(SlackS 550000000).Mod m)(e:eG G.v u x.val)(k:x≤ -G.res (Ej 11)/2):u≤ -(m*Ej 8):=by
 have w:(EjS 8).Mod (m*Ej 8):=((h9 n).mono<|KB1 aZ).mul<|qA vF
 have v:=KX5 H (i:=8) aZ
 have r:=Uc H (i:=8) (j:=11) aZ aZ<|HE v w
 by_contra! a
 have b:=IE (G:=G) (w.neg.mono v) (e.bounded x.mod) a.le;rw[Scale.res_neg,Scale.res_eq e]at b;linarith only[k,b,(le_abs_self _).trans_lt r]
lemma zrQ{u m:qt}(H:EjS 50<=G)(n:(SlackS 550000000).Mod m)(b:eG G.v u x.val)(e:max u 0^2<=Ej 10*(m*(Ej 8)^2)):x<=G.res (Ej 10)/G.res (Ej 9):=by
 have v:(EjS 9).Mod m:=(h9 n).mono<|KB1 aZ
 have t:=(rM (i:=9) (j:=10) aZ).lt_of_mod
   ((v.mul<|(qA (i:=8) (j:=9) aZ).pow 2).mul<|(qA (i:=9) vF).pow 2)
   (zero_le_two.trans<|dcC _)
 have p:=zero_lt_two.trans_le<|dcC 10;have d:=zero_lt_two.trans_le<|dcC 9
 have h:max u 0*Ej 9<=Ej 10:=by
   apply le_of_sq_le_sq _ p.le;rw[mul_pow,sq<|Ej 10];apply(dau e<|dbq _).trans;rw[dbd];exact dae t.le p.le
 have r:¬ G.Tiny (Ej 9):=λk=>(Much.lt_bound k daS).not_ge<|one_le_two.trans<|dcC _
 have l:=KX3 H (i:=10) aZ
 have s:G.Mod (Ej 10/Ej 9):=by
   rw[daU];exact l.mul<|dbj r
 rw[<-Scale.res_div l (KX3 H (i:=9) aZ) r,<-Scale.res_eq b]
 exact IE (b.bounded x.mod) s<|(q8 _ _).trans<|(le_div_iff₀ d).mpr h
end Job
variable{z:wh}[Regime z]{m:Mill z}
namespace Job
variable{p:Job m}{I J:qx}[wc z.G I][wc z.G J]
section
open HX.Obj
section
open Harp
section
open scoped Finset
open scoped Classical
variable{T:qx}{α:Type*}
lemma Q1k{I:Type}[Fintype I](x:ℝ)(h: |x|≤ Nat.card I):∃p:I->Prop, |(∑ i:I,if p i then (1:ℝ) else -1)-x|≤ 2:=by
 rw[Nat.card_eq_fintype_card,<-dd6]at h;let k:=(x+(#(Finset.univ:Finset I)))/2;have j:0<=k:=by dsimp only[k];linarith[(ddj.mp h).1]
 have l: ⌊k⌋₊≤ #(Finset.univ:Finset I):=by
  apply(deB (α:=ℝ)).mp;exact le_trans (Nat.floor_le j) (by dsimp only[k];linarith[(ddj.mp h).2])
 obtain⟨s,-,c⟩:=Finset.exists_subset_card_eq l;refine⟨λi=>i∈s,?_⟩
 suffices |(∑ i:I,((if i∈s then (2:ℝ) else 0)-1))-x|≤ 2 by
  convert this using 1;congr! 2;apply Finset.sum_congr rfl;intro i _
  by_cases w:i∈s <;> simp[w]
  norm_num
 rw[deb,<-Finset.sum_filter];simp[c];rw[<-dd6,ddj]
 constructor <;> linarith[Nat.floor_le j,Nat.lt_floor_add_one k,
  show k=(x+(#(Finset.univ:Finset I)))/2 from rfl]
open Forge(qh3 qh4 qh5 qh6)
set_option maxHeartbeats 800000 in
lemma zJD{T I:qx}[hi:wg I](g:Arr T qt)(b:∀t, |g t|≤ hcard I):∃u:Arr T (Arr I qt),(∀t i,u t i=1\/u t i = -1)∧ ∀t, |hsum (λi=>u t i)-g t|≤ 2:=by
 unfold hsum;have w:∀i:I,i∈HFinset.univ I:=HFinset.mem_univ
 generalize HFinset.univ I=S at *
 revert w;revert b;have B:wg I:=hi;revert B
 refine(aA (w1 I T g S) _ (by
  constructor;apply impV;apply factV;apply qDM;exact qh3;apply impV;apply everyV
  case h=>
   exact vJ
  intro;apply laterV;apply t6;apply qZ;apply Y5;exact qh3;exact vM (x:=ℝ);exact vJ;exact here;apply wS;apply Ka;exact qh4;rfl;apply impV;apply everyV
  case h=>
   exact qh3
  intro;apply laterV;apply qVH;exact qh4;exact vI;exact here;rfl;apply someV
  case h=>
   apply KM3;exact vJ;apply KM3;exact qh3;exact vM (x:=ℝ)
  intro;apply laterV;apply andV;apply everyV
  case h=>
   exact qh3
  intro;apply laterV;apply everyV
  case h=>
   exact qh5
  intro;apply laterV;apply orV;apply eqV;apply Y5;exact qh6;exact vM (x:=ℝ);apply Y5;exact qh5;apply KM3;exact qh6;exact vM (x:=ℝ);exact vJ;exact vI;exact here;exact vM (x:=(1:ℝ));apply eqV;apply Y5;exact qh6;exact vM (x:=ℝ);apply Y5;exact qh5;apply KM3;exact qh6;exact vM (x:=ℝ);exact vJ;exact vI;exact here;apply(mapV (u:=λx:ℝ=>-x));exact vM (x:=(1:ℝ));rfl;rfl;apply everyV
  case h=>
   exact qh3
  intro;apply laterV;apply t6;apply qZ;apply(mapV₂ (u:=λx y:ℝ=>x-y));apply zE9
  case h=>exact qh5
  case v=>exact vJ
  intro;apply Y5;exact qh6;exact vM (x:=ℝ);apply Y5;exact qh5;apply KM3;exact qh6;exact vM (x:=ℝ);exact vJ;exact vI;exact here;apply Y5;exact qh4;exact vM (x:=ℝ);exact qh3;exact here;exact vM (x:=(2:ℝ));rfl
  rfl)).use ?_
 intro⟨⟨⟨⟨_,I⟩,T⟩,g⟩,S⟩ hi b w;change Finite I at hi;let:=vl I;have e:S=Finset.univ:=Finset.eq_univ_of_forall w;subst S
 choose p hp using λt=>Q1k (g t)<|b t
 refine⟨λt i=>if p t i then 1 else -1,λt i=>?_,λt=>?_⟩
 · dsimp;split <;> simp
 ·simpa[ddO]using hp t
lemma signs[Testable T](x:T->z.G.R)(r:lL x)(h:∀t, |x t| < z.G.res (hcard I)):∃p:(Arr T<|IPred I),∀t, |(va λi=>if i∈p t then (1:z.G.R) else -1)-x t|≤ 2:=by
 have s:=z.G.small_hFinite I;obtain⟨g,j⟩:=r.approxRes
 have b(t): |g t|≤ hcard I:=by
  exact n8 (h t) (j t)<|z.G.small_mod I
 obtain⟨u,v,l⟩:=zJD (I:=I) g b
 obtain⟨p,e⟩:∃p:Arr T (IPred I),∀t i,i∈p t↔u t i=1:=by
  refine(Pin21.zAa (ad (w0 I T) u) _).use ?_;intro⟨_,u⟩;exact⟨λt i=>u t i=1,λ _ _=>Iff.rfl⟩
 refine⟨p,λt=>?_⟩
 have k:=ddV
  (f:=λi=>if i∈p t then (1:z.G.R) else -1)
  (g:=λi=>u t i)
  (vf _) (λi=>by
    split
    · next a=>rw[(e t i).mp a];exact ddw _
    · next a=>rw[(v t i).resolve_left<|mt (e t i).mpr a];exact ddw _)
 exact zE4 k (l t)<|j t
set_option synthInstance.maxSize 2048 in
lemma zKR[Testable T](u:α->p.V.Sub)(x:T->z.G.R)(g:lL x)(h:∀t, |x t| < z.G.res (hcard I)):∃s:T->z.G.R,lL s/\(∀t, |s t-x t|≤ 2)∧ Offer p.pool ((p.KL9 u).pow I) (λt a=>s t*(u a).dim):=by
 obtain⟨q,b⟩:=signs x g h
 let d(t:T) (i:I):Σ U:p.V.Sub,Shade p.pool U:=if i∈q t then ⟨_,p.canvas.2⟩ else ⟨_,p.canvas.1⟩
 have l:lL λt i=>i∈q t:=by
   refine vD λ _ _ h=>vB λP r _ v=>?_
   exact legal_truth.M<|((wb (wb (legal_ieval P) I)<|fixed Prop).A<|(vf q).M<|h.R r).A v
 have k:lL d:=by
   refine vD λ _ _ h=>vB λP r _ v=>?_
   exact plot_ite ((l.M<|h.R r).A v)
     (v2 (Sigma.mk (β:=λU=>Shade p.pool U) ⊥ p.canvas.2) P)
     (v2 (Sigma.mk (β:=λU=>Shade p.pool U) ⊤ p.canvas.1) P)
 have hu(t:T):lL λi=>(d t i).1:=vD λP _ h=>plot_sigma_fst<|(k.M<|wR t).A h
 have y(t:T):lL λi=>(d t i).2:=vD λP _ h=>plot_sigma_snd<|(k.M<|wR t).A h;have w:lL (λ(_:I)=>p.V):=vD λP _ _=>v2 p.V P
 refine⟨_,?_,b,λt=>Sub.pi λi=>(d t i).1,λt=>Shade.pi (λi=>(d t i).2) w (hu t)<|y t,λt=>va λi=>(d t i).1.dim,?_,?_,?_,λt a=>?_⟩
 · refine vD λP _ h=>?_
   exact((wb (Scale.legal_sum P) I).A (vd λ _=>(inferInstance:wc z.G I))).A (vB λJ r _ v=>plot_ite ((l.M<|h.R r).A v) (v2 1 J)<|v2 (-1) J)
 · refine vD λP _ h=>?_
   exact(((wb (Sub.legal_pi P) I).A (vd λ _=>(inferInstance:wc z.G I))).A<|w P).A
     (vB λJ r _ v=>plot_sigma_fst<|(k.M<|h.R r).A v)
 · refine vD λP u h=>?_
   have c:Plot (λ(_:P) (_:I)=>p.V.wire):=vB λJ _ _ _=>v2 p.V.wire J
   have v:Plot (λj:P=>λi:I=>(d (u j) i).2.val):=vB λJ r _ v=>plot_val<|plot_sigma_snd<|(k.M<|h.R r).A v
   exact((((Pool.Paint.legal_pi (r:=p.pool) (I:=I) P).A c).A v).A (vd λj=>c.legal j)).A (vd λj=>v.legal j)
 · refine vD λP _ h=>?_
   exact((wb (Scale.legal_sum P) I).A (vd λ _=>(inferInstance:wc z.G I))).A (vB λJ r _ v=>(wb (Sub.legal_dim J) p.V).A<|plot_sigma_fst<|(k.M<|h.R r).A v)
 change((u a).pow I).travel _=_;dsimp only
 rw[tf (hA:=by exact λI_1=>vB λJ r x a=>v2 p.V J) (hu:=by exact λI_1=>vB λJ r x a_1=>v2 (u a) J) (h:=by exact λI_1=>vB λJ r x a=>plot_sigma_fst<|v1 (wb (k J) t) ‹Plot x›) (λ _=>u a) λi=>(d t i).1,vs,<-dcy _ (by exact λI_1=>vB λJ r x a=>plot_ite (v1 (legal_truth J)<|v1 (vf (ieval q t) J) ‹Plot x›) (v2 1 J)<|v2 (-1) J),<-ddQ (by exact λI_1=>vB λJ r x a_1=>v1 (v1 (Scale.legal_mul J) (v2 (Sub.dim<|u a) J))<|plot_ite (v1 (legal_truth J)<|v1 (vf (ieval q t) J) ‹Plot x›) (v2 1 J)<|v2 (-1) J) (by exact λI_1=>vB λJ r x a=>v1 (v1 (Sub.legal_dim J) (v2 p.V J))<|plot_sigma_fst<|v1 (v1 (k J) (v2 t J)) ‹Plot x›)]
 congr 1;funext i
 unfold d;split <;> simp
 ring
end
include z in
omit [Regime z]in
lemma tS:hcard (UnionObj I J)=hcard I+hcard J:=by
 have i:=z.G.small_hFinite I;have j:=z.G.small_hFinite J
 (revert i j;refine(w5 (w0 I J) _) ?_;intro _ i j)
 simp
lemma qmG(p:Job m):(EjS 20).Mod (hcard<|Menu.ZL p):=by
 have i:(EjS 20).Small Page:=dbz (by rw[deD];exact qA aZ)
 have j:(EjS 20).Small p.K:=p.ok.columns_small.mono<|KB1 (i:=14) (j:=20) aZ
 exact Scale.small_mod _ _
lemma qzF(p:Job m):(EjS 20).Mod (hcard p.IR):=by
 have i:(EjS 20).Small cZ:=dbz (by(exact(dcO 20).right))
 have j:(EjS 20).Small p.guards:=p.ok.guards_small.mono<|KB1 (i:=18) (j:=20) aZ
 exact Scale.small_mod _ _
lemma zo5(n:qw)(s:(EjS 20).Mod n):∃R:qx,wc z.G R ∧ (hcard R+n=EjN 21)/\O0 z 21/2<=z.G.res (hcard R):=by
 have h:n<=EjN 21:=KGX aZ s
 have e:EjN 21-n+n=EjN 21:=by
  (revert h;refine(w5 (w0 n<|EjN 21) _) ?_;intro⟨⟨_,n⟩,l⟩ h)
  exact Nat.sub_add_cancel h
 have g:((EjN 21-n:qw):qt)+n=EjN 21:=by rw[<-dbY,e]
 have k:=zo4 (aJ z) (i:=20) (j:=21) aZ aZ s g
 refine⟨HFin (EjN 21-n),dbz k.1, ?_, ?_⟩
 ·simpa using e
 ·rw[dcS];exact k.2
namespace Menu
variable(d:Menu p)
lemma qwR:∃J:qx,wc z.G J/\(EjS 20).Mod (hcard J)∧ (eG zef.v ((m.lip*z.G.res (hcard J)/d.denom).val) 1):=by
 have l:=Seat.yE m;have h:=k4 (aJ z) d.ZA.2.2.1
 obtain⟨i,j,k⟩:=zAd (KX5 (aJ z) (i:=20) aZ)
   (qd d.z5.le<|q3.trans l)<|iK h<|kI l
 refine⟨HFin i,dbz<|j.mono<|KX5 (aJ z) (i:=20) aZ,?_⟩
 rw[dcS];refine⟨j,?_⟩;let x:=z.G.res (i:qt)
 have e:m.lip*x/d.denom=1+(x-d.denom/m.lip)*(m.lip/d.denom):=by
   have l:m.lip≠0:=(daS.trans_le<|Seat.yE m).ne';field_simp [d.z5.ne'];ring
 rw[e];unfold x;exact fg k<|tinyPrice (aJ z) d.ZA.2.2.2 (Zg m).1
variable{T:qx}[Testable T]
abbrev Trial:=p.V.Sub×p.V.Sub×d.Bin.Sub
abbrev tray(I:qx)[wc z.G I]:Mold m d.Trial:=((p.KL9 Prod.fst).pow I).prod<|((p.KL9 λa=>a.2.1).pow I).prod<|d.jV λa=>a.2.2
def tariff(r s t:z.G.R)(x:d.Trial):=tx0 p.base r s t x.1 x.2.1+x.2.2.travel (d.probe x.2.1)
lemma column(u:d.Trial->p.V.Sub)(y:qw)(g:(EjS 20).Mod y)(v:T->z.G.R)(hv:lL v)(b:∀t,zef.Mod (v t).val):∃(L:qx) (_:wc z.G L),hcard L+y=EjN 21 ∧ ∃s:T->z.G.R,lL s ∧ (∀t,(eG zef.v ((m.lip*s t/d.denom).val) (v t).val))∧ Offer p.pool ((p.KL9 u).pow L) (λt x=>s t*(u x).dim+2*O0 z 20*p.base.kA (u x)):=by
 obtain⟨R,w,c,r⟩:=zo5 (z:=z) (hcard p.IR+y)
  (by rw[dbY];exact p.qzF.add g)
 obtain⟨s,q,e,o⟩:=zKR (I:=R) u
  (λt=>v t*d.denom/m.lip) (vD λJ _ h=>(Scale.legal_div_const m.lip).M<|wb (Scale.legal_mul.M<|hv.M h) d.denom) (λt=>by
   apply lt_of_lt_of_le _ r
   exact Uc (aJ z) (i:=20) (j:=21) aZ aZ
     (iK (((b t).mono<|KB1 (i:=14) (j:=20) aZ).mul<|k4 (aJ z) d.ZA.2.2.1)<|kI<|Seat.yE m))
 refine⟨UnionObj R p.IR,inferInstance, ?_,s,q,λt=>?_,Offer.via (o.prod<|qGg u) (Mold.y1.split ..)<|p.canvas.pow _⟩
 ·rw[tS (z:=z),ddv,c]
 have k:m.lip*s t/d.denom=v t + (s t-v t*d.denom/m.lip)*(m.lip/d.denom):=by
  have l:m.lip≠0:=(daS.trans_le<|Seat.yE m).ne';field_simp [d.z5.ne'];ring
 rw[k];exact fg (e t)<|tinyPrice (aJ z) d.ZA.2.2.2 (Zg m).1
lemma Vv:Nonempty (Canvas p.pool (d.tray I).carrier):=⟨(p.canvas.pow I).prod<|(p.canvas.pow I).prod d.qGR.some⟩
lemma layout(A:hcard I=EjN 21)(F:T->z.G.R)(X:lL F)(N:∀t,0<=F t/\F t<=1):∃(r:z.G.R) (s w:T->z.G.R),lL s/\lL w ∧ (∀t,d.jg (F t) r (s t)<|w t)∧ Offer p.pool (d.tray I) (λt=>d.tariff r (s t)<|w t):=by
 let u(x:d.Trial):=x.1;let v(x:d.Trial):=x.2.1;let k(x:d.Trial):=x.2.2;obtain⟨E,U,q,c⟩:=d.qwR
 obtain⟨L,V,e,s,n,m,i⟩:=d.column u _ q F X λt=>by(exact I3 ((N t).1) ((N t).2) zef.mod_one)
 obtain⟨R,P,o,w,Q,W,Z⟩:=d.column v (hcard E+hcard (ZL p)) (by rw[dbY];exact q.add p.qmG)
    (λt=>F t+d.rate/d.denom) (vD λJ _ h=>(Scale.legal_add.M<|X.M h).A<|wR _) (λt=>by
     (exact(I3 ((N t).1) ((N t).2) zef.mod_one).add (gD d)))
 let l:=p.KL9 u;let j:=p.KL9 v
 have x:(l.pow I).y1 ((l.pow L).prod<|l.pow E):=(Mold.y1.rename l (I:=I) (J:=UnionObj L E) (by rw[A,tS (z:=z),e])).trans
    (.split ..)
 have y:(j.pow I).y1 ((j.pow E).prod<|(j.pow R).prod<|j.pow<|ZL p):=by
  refine(Mold.y1.rename j (J:=UnionObj E<|UnionObj R<|ZL p) ?_).trans
     ((Mold.y1.split ..).trans (.prod (.refl _) (.split ..)))
  rw[A,tS (z:=z),tS (z:=z),add_left_comm,o]
 have b:=(y.prod (.refl (d.jV k))).trans<|(Mold.y1.assoc ..).trans (.prod (.refl _) (.assoc ..))
 have f:=(x.prod b).trans<|(Mold.y1.assoc ..).trans (.prod (.refl _) (.zKS ..))
 have g:=(i.prod<|(qwU E u v).prod<|Z.prod<|d.zKf v k).via
  f d.Vv.some
 refine⟨_,s,w,n,Q,λt=>⟨c,m t,W t⟩,?_⟩;convert g using 1;funext t a;simp only[tariff,tx0,u,v,k];ring
end Menu
end
namespace Menu
variable(d:Menu p)
def Guarded(x:p.V.Sector):=∀{f},Moves p.base p.base f->qd1.Tiny ((x.image f).totalLeak x).val
structure Band(d:Menu p) where
 n:p.V.Sector
 s:p.V.Sector
 tilt:z.G.R
 le:s<=n
 peak:d.yp tilt p.base n
 floor:
  (lE qz5.v ((d.pot tilt p.base n-d.pot tilt p.base s).val) ((n.mass-s.mass)/O0 z 6).val)
 gain:
  (n.mass-s.mass)/8+p.V.dim/(40*O0 z 6)≤
   d.left tilt p.base n.lo-d.left tilt p.base s.lo
 guarded_n:Guarded n
 guarded_s:Guarded s
 tint:0<=tilt/\tilt<=1
structure gb(t:z.G.R)(x:p.V.Sector):Prop where
 peak:d.yp t p.base x
 extend {y}:x<=y->d.yp t p.base y->Guarded y
lemma anchor_zero:d.gb 0 ⊤ where
 peak:=d.sF p.qC
 extend h _:=by
  rw[top_le_iff.mp h];intro f _;simp only[deE,sup_top_eq,sub_self]
  (exact ddX _)
lemma yp.anchor{d:Menu p}{t u:z.G.R}{x y:p.V.Sector}(hx:d.yp t p.base x)(hy:d.yp u p.base y)(ut:u<t)(g:¬ qz5.Tiny (t-u).val)(tiny:(lE qd1.v y.mass.val x.mass.val)):
  d.gb t x where
 peak:=hx
 extend {r} h hr {_} m:=by
  rename_i f;have a:=hr.drop hy ut g;have b:=hr.qqH hy m ut g
  exact qfg ((r.image f).totalLeak_nonneg r)
   (a.mono<|KB1 (i:=8) (j:=10) aZ) (b.mono<|KB1 (i:=8) (j:=10) aZ) tiny
   (Sector.mass_mono h) (y.totalLeak_flip r)<|(r.image f).totalLeak_triangle y r
def credit(t:z.G.R)(x:p.V.Sector):=d.left t p.base x.lo+2*t*p.V.dim-x.mass/8
lemma qOu:lL d.credit:=by
 refine vD λ _ _ k=>vB λJ r _ h=>?_;have t:=k.R r;have x:=v2 p.V J;have w:=(wb (d.legal_left.M t) p.base).A<|(Sector.legal_lo.M x).A h;have m:=(Scale.legal_mul.M<|(Scale.legal_mul.M<|wR 2).A t).A<|wR p.V.dim
 exact(Scale.legal_sub.M<|(Scale.legal_add.M w).A m).A
  ((Scale.legal_div_const 8).M<|(Sector.legal_mass.M x).A h)
lemma qqB:d.credit 0 ⊤ = 3/4*p.V.dim:=by simp only[credit,Sector.lo_top,Sector.mass_top];rw[qNv];change(1-0)*p.V.dim+_-_=_;ring
lemma qqA{u:z.G.R}{s:p.V.Sector}(k:d.yp u p.base s)(lu:1/10<=u)(hu:u<=1/5):d.credit u s<d.credit 0 ⊤:=by
 rw[qqB,credit,left];have h:=k.qU6 p.qC;change(lE qz5.v _ (p.V.dim/1000).val) at h;have l:s.lo.dim<=s.mass:=daL s.hi.dim_nonneg
 exact qqy p.zD.1 (tighten (KB1 (i:=5) (j:=10) aZ) p.zD.2.2)
   s.mass_nonneg s.lo.dim_nonneg l (d.FD p.base _) lu hu h
lemma qNt(t u)(s:p.V.Sub):d.left t p.base s=d.left u p.base s+(u-t)*s.dim:=by unfold left;ring
lemma qB4{t u:z.G.R}{n s:p.V.Sector}(h:d.yp u p.base s)(j:s<=n)(k:u-t<=1/O0 z 6):(lE qz5.v ((d.pot t p.base n-d.pot t p.base s).val) ((n.mass-s.mass)/O0 z 6).val):=by rw[d.CE t p.base n u,d.CE t p.base s u];refine Ii (h n) ?_;have w:=dau k<|dbt.mpr<|Sector.mass_mono j;rw[one_div,inv_mul_eq_div]at w;linarith only[w]
lemma select{t u:z.G.R}{x s:p.V.Sector}(q:d.gb t x)(w:d.gb u s)(y:0<=t/\t<=1)(b:1/(20*O0 z 6)<=u-t/\u-t<=1/O0 z 6)(c:d.credit u s<d.credit t x):Nonempty d.Band:=by
 have h:0<20*O0 z 6:=dcf (by norm_num)<|ejPos (aJ z) (i:=6) aZ
 have k:t<u:=sub_pos.mp<|(one_div_pos.mpr h).trans_le b.1;have r:=w.peak.adjust q.peak k.le
 refine⟨⟨s⊔x,s,t,le_sup_left,r,d.qB4 w.peak le_sup_left b.2,?_,q.extend le_sup_right r,w.extend vF w.peak,y⟩⟩
 have v:=w.peak.drop q.peak k<|Ki (one_div_pos.mpr h).le b.1<|TI (x:=1) (kI vF) ((show qz5.Mod 20 by exact_mod_cast UC qz5 20).mul<|KU5 (aJ z) (i:=6) (j:=10) aZ aZ) h
 rw[deE]at v
 have high:(x.mass-s.mass)/8+p.V.dim/(20*O0 z 6)≤
    d.left t p.base x.lo-d.left t p.base s.lo:=by
   unfold credit at c
   rw[d.qNt t u s.lo,show p.V.dim/(20*O0 z 6)= 1/(20*O0 z 6)*p.V.dim by ring]
   linarith only[c,dau b.1 p.V.dim_nonneg,dae s.lo.dim_le<|dbt.mpr k.le]
 have l:=r.qNu le_sup_right
 exact qgQ p.zD.1 (tighten (KB1 (i:=5) (j:=10) aZ) p.zD.2.2)
   (KU5 (aJ z) (i:=6) (j:=10) aZ aZ) (ejPos (aJ z) (i:=6) aZ) l high v
lemma chain(t:qw->z.G.R)(x:qw->p.V.Sector)(a:∀j≤EjN 6,d.gb (t j)<|x j)(k:t 0=0/\x 0=⊤)(s:∀j≤EjN 6,0<=t j/\t j<=1/5)(u:∀j<EjN 6,1/(20*O0 z 6)<=t (j+1)-t j/\t (j+1)-t j<=1/O0 z 6)(v:1/10<=t (EjN 6))(q:lL t:=by exact vA _)(w:lL x:=by exact vA _):Nonempty d.Band:=by
 by_contra no
 apply(d.qqA (a _ vF).peak v (s _ vF).2).not_ge;rw[<-k.1,<-k.2];apply Legal.ascend (f:=λj=>d.credit (t j)<|x j) (vD λ _ _ h=>(d.qOu.M<|q.M h).A<|w.M h)<|KX3 (aJ z) (i:=6) aZ
 intro j h;obtain⟨l,r⟩:=s j h.le
 exact le_of_not_gt λc=>no<|d.select (a _ h.le) (a (j+1) (by(revert h;refine(w5 (w0 j<|EjN 6) _) ?_;intro K h);exact h)) ⟨l,r.trans (by norm_num)⟩ (u j h) c
namespace Band
variable{d}(b:d.Band)
def step:=d.left b.tilt p.base b.n.lo-d.left b.tilt p.base b.s.lo
lemma ru:(b.n.mass-b.s.mass)/8+p.V.dim/(40*O0 z 6)<=b.step:=b.gain
lemma ztb:p.base.Safe b.s.lo:=by
 have k:zef.Mod (min (d.pot b.tilt p.base b.s) 0).val:=by
  have q:zef.Mod (b.n.mass-b.s.mass).val:=by
   have h(x:p.V.Sector):zef.Mod x.mass.val:=(I3 x.lo.dim_nonneg x.lo.dim_le p.qC.mass).add
     (I3 x.hi.dim_nonneg x.hi.dim_le p.qC.mass)
   exact(h b.n).sub (h b.s)
  exact qB3 (KB1 (i:=10) (j:=14) aZ) (iK q<|kI<|WI (aJ z) (i:=6) aZ) b.peak.nonneg b.floor
 exact(d.KZW (a:=p.base) (x:=b.s) p.qC b.tint.1 k).1
lemma KCH:0<b.step/\zef.Mod b.step.val /\ ¬ (EjS 6).Tiny b.step.val:=by
 have r:p.V.dim/(40*O0 z 6)<=b.step:=by
  linarith only[b.ru,Sector.mass_mono b.le]
 have l:0<40*O0 z 6:=dcf (by norm_num)<|ejPos (aJ z) (i:=6) aZ
 have h:=(ddK p.zD.1 l).trans_le r
 refine⟨h,?_,Ki (qd p.V.dim_nonneg l.le) r<|TI (tighten (KB1 (i:=5) (j:=6) aZ) p.zD.2.2) ((show(EjS 6).Mod 40 by exact_mod_cast UC (EjS 6) 40).mul<|KU5 (aJ z) (i:=6) (j:=6) aZ aZ) l⟩
 have k:=(d.oH p.base b.s.lo).mp b.ztb;unfold step left at h ⊢
 exact zDO h b.tint k (d.FD p.base _) b.s.lo.dim_nonneg b.n.lo.dim_nonneg
  (I3 b.n.lo.dim_nonneg b.n.lo.dim_le p.qC.mass)
lemma step_pos:0<b.step:=b.KCH.1
def slack(x:(p.V.pow I).Sector):=(d.pot b.tilt (p.deck I) (b.n.pow I)-d.pot b.tilt (p.deck I) x)/b.step
def level(x:(p.V.pow I).Sector):=(d.left b.tilt (p.deck I) x.lo-d.left b.tilt (p.deck I) (b.s.pow I).lo)/b.step
def rival(x:(p.V.pow I).Sector):=(d.right b.tilt (p.deck I) x.hi-d.right b.tilt (p.deck I) (b.s.pow I).hi)/b.step
private lemma j3(p:Job m):lL (λ(K:qx) [wc z.G K]=>p.deck K):=by
 refine vD λ _ _ a=>vB λP r i _=>?_;have x:=a.R r;have v:=v2 p.V P;have q:=vd (I:=P) i;refine⟨((HX.Obj.legal_pow.M v).A x).A q,?_,?_,?_⟩
 · refine vB λJ u _ h=>?_
   have c:=v2 p.V J;exact((((Hom.legal_pow.M c).A c).A<|p.legal_guard.M h).A<|x.R u).A (q.R u)
 · exact vB λ _ u _ h=>
    ((HX.Obj.legal_pow.M<|p.legal_src.M h).A<|x.R u).A<|q.R u
 · refine vB λJ u _ h=>?_
   exact((((wb ((qQH.M<|wR p.V).A<|p.legal_src.M h) p.K).A<|x.R u).A (vd λ _=>(inferInstance:wc z.G p.K))).A<|q.R u).A
    (p.legal_tube.M h)
lemma legal_slack:lL (λ(I:qx) [wc z.G I]=>b.slack (I:=I)):=by refine vD λ _ _ h=>vB λ _ t i _=>vB λP u _ w=>?_;have q:=(h.R t).R u;have e:=vd (I:=P) λj=>i<|u j;have a:=((j3 p).M q).A e;have x:=((wb (Sector.legal_pow.M<|wR p.V) b.n).A q).A e;have f:=(d.qPR.M<|wR b.tilt).A a;exact(Scale.legal_div_const b.step).M ((Scale.legal_sub.M<|f.A x).A<|f.A w)
lemma legal_level:lL (λ(I:qx) [wc z.G I]=>b.level (I:=I)):=by refine vD λ _ _ h=>vB λ _ t i _=>vB λP u _ w=>?_;have q:=(h.R t).R u;have e:=vd (I:=P) λj=>i<|u j;have a:=((j3 p).M q).A e;have x:=((wb (Sector.legal_pow.M<|wR p.V) b.s).A q).A e;have f:=(d.legal_left.M<|wR b.tilt).A a;have v:=Sector.legal_lo.M<|(Seat.legal_X p).M a;exact(Scale.legal_div_const b.step).M ((Scale.legal_sub.M<|f.A<|v.A w).A<|f.A<|v.A x)
def KU2(x:(p.V.pow I).Sector):=qpC.Tiny (b.slack x).val
def Tight(x:(p.V.pow I).Sector):=b.s.pow I<=x/\x<=b.n.pow I/\b.KU2 x
lemma GI(x:(p.V.pow I).Sector):b.slack x=b.slack (b.s.pow I)-(b.level x+b.rival x):=by unfold slack pot level rival;ring
@[simp] theorem h8:b.slack (b.n.pow I)=0:=by simp[slack]
@[simp] theorem an:b.level (b.s.pow I)=0:=by simp[level]
@[simp] theorem ak:b.level (b.n.pow I)=z.G.res (hcard I):=by rw[level,Sector.lo_pow,Sector.lo_pow,(d.PB _).pow,(d.PB _).pow,<-mul_sub];exact mul_div_cancel_right₀ _ b.step_pos.ne'
lemma submod(x y:(p.V.pow I).Sector):b.slack (x⊓y)+b.slack (x⊔y)<=b.slack x+b.slack y:=by unfold slack;rw[<-add_div,<-add_div];apply daA _ b.step_pos.le;rw[sub_add_sub_comm,sub_add_sub_comm];exact sub_le_sub vF (d.pot_supermod ..)
lemma AD:b.Tight (b.n.pow I):=⟨Sector.pow_mono b.le,vF,by rw[KU2,h8];(exact ddX _)⟩
section
variable[qpC.Small I]
lemma sK:d.yp b.tilt (p.deck I) (b.n.pow I):=by
 have:qz5.Small I:=(inferInstance:qpC.Small I).mono<|KB1 (i:=5) (j:=10) aZ
 exact b.peak.pow
lemma nn(x:(p.V.pow I).Sector):(lE qpC.v 0 (b.slack x).val):=by
 unfold slack
 exact(Jc (b.sK x) b.step_pos (tighten (KB1 (i:=6) (j:=10) aZ) b.KCH.2.2) (a:=0) (by rw[zero_sub,<-neg_div,neg_sub])).shrink (KB1 (i:=5) (j:=10) aZ)
lemma zAm:(lE qpC.v (((d.pot b.tilt p.base b.n-d.pot b.tilt p.base b.s)/b.step).val) 0):=by
 exact zAh (KB1 (i:=5) (j:=10) aZ) b.floor b.ru p.V.dim_nonneg (ejPos (aJ z) (i:=6) aZ)
   (DC (aJ z) (i:=5) (j:=6) aZ aZ) b.step_pos
   (tighten (KB1 (i:=6) (j:=10) aZ) b.KCH.2.2)
lemma BD:b.Tight (b.s.pow I):=by
 refine⟨vF,Sector.pow_mono b.le,?_⟩
 have e:b.slack (b.s.pow I)=z.G.res (hcard I) * ((d.pot b.tilt p.base b.n-d.pot b.tilt p.base b.s)/b.step):=by
   rw[slack,d.Ak,d.Ak,<-mul_sub,mul_div_assoc]
 unfold KU2;refine VQ ?_ (b.nn _);rw[e];have q:=qpC.small_mod I
 exact Yq (y:=0) (b:=0) b.zAm (by rw[sub_zero,sub_zero])
   (HE (KX5 (aJ z) (i:=5) aZ) q)<|wW (z.G.small_mod I)<|daK _
lemma KU2.qpz{b:d.Band}{x:(p.V.pow I).Sector}(h:b.KU2 x)(y:(p.V.pow I).Sector):(lE qpC.v ((b.level y+b.rival y).val) (b.level x+b.rival x).val):=by unfold KU2 at h;apply(D9 h).le.absorb (b.nn y);rw[sub_zero,zero_sub,<-Scale.R.val_neg,<-dbX,<-da7,vr];linarith only[b.GI y,b.GI x]
lemma KU2.holds{b:d.Band}{x:(p.V.pow I).Sector}(h:b.KU2 x){y:(p.V.pow I).Sector}(j:y.lo<=x.hi):(lE qpC.v ((b.level y).val) (b.level x).val):=by
 have g:=h.qpz ⟨_,_,j⟩;change(lE qpC.v ((b.level y+b.rival x).val) _) at g;exact Ii g (by linarith only[])
end
def Exchange(x h:(p.V.pow I).Sector)(y j:(p.V.pow J).Sector):=d.left b.tilt (p.deck I) x.lo+d.left b.tilt (p.deck J) y.lo≤ d.left b.tilt (p.deck I) h.lo+d.left b.tilt (p.deck J) j.lo ∧ d.right b.tilt (p.deck I) x.hi+d.right b.tilt (p.deck J) y.hi≤ d.right b.tilt (p.deck I) h.hi+d.right b.tilt (p.deck J) j.hi
section
variable{x w x':(p.V.pow I).Sector}{y y':(p.V.pow J).Sector}
lemma lattice:b.Exchange x (x⊓w) w (x⊔w):=⟨(d.PB b.tilt).supermod ..,(d.rH b.tilt).supermod ..⟩
lemma splice{f}(h:Moves (p.deck I) (p.deck J) f):b.Exchange x (x⊓y.preimage f) y (x.image f⊔y):=⟨(d.PB b.tilt).splice h ..,(d.rH b.tilt).splice h ..⟩
def length(x:(p.V.pow I).Sector):=qpC.res (b.level x).val
variable{b}
lemma Exchange.normal(e:b.Exchange x x' y y'):b.level x+b.level y<=b.level x'+b.level y' ∧ b.rival x+b.rival y<=b.rival x'+b.rival y':=by
 unfold level rival;constructor
 all_goals
  rw[<-add_div,<-add_div];apply daA _ b.step_pos.le;rw[sub_add_sub_comm,sub_add_sub_comm]
 ·exact sub_le_sub e.1 vF
 ·exact sub_le_sub e.2 vF
lemma Exchange.balance(e:b.Exchange x x' y y'):b.level x+b.level y<=b.level x'+b.level y' ∧ b.level x'+b.level y'≤b.level x+b.level y + ((b.slack x+b.slack y)-(b.slack x'+b.slack y')):=by
 rw[b.GI x,b.GI y,b.GI x',b.GI y'];exact⟨e.normal.1,by linarith only[e.normal.2]⟩
variable[qpC.Small I][qpC.Small J]
lemma Exchange.OF(e:b.Exchange x x' y y')(h:b.KU2 x)(j:b.KU2 y):b.KU2 x'/\b.KU2 y':=by unfold KU2 at *;exact(qLa e.balance h j (b.nn x')<|b.nn y').2
lemma KU2.inf(h:b.KU2 x)(j:b.KU2 w):b.KU2 (x⊓w):=(b.lattice.OF h j).1
lemma KU2.sup(h:b.KU2 x)(j:b.KU2 w):b.KU2 (x⊔w):=(b.lattice.OF h j).2
lemma Tight.inf(h:b.Tight x)(j:b.Tight w):b.Tight (x⊓w):=⟨le_inf h.1 j.1,inf_le_left.trans h.2.1,h.2.2.inf j.2.2⟩
lemma Tight.sup(h:b.Tight x)(j:b.Tight w):b.Tight (x⊔w):=⟨h.1.trans le_sup_left,sup_le h.2.1 j.2.1,h.2.2.sup j.2.2⟩
lemma Tight.bounded(h:b.Tight x):qpC.Mod (b.level x).val:=by
 have u:=h.2.2.holds (y:=b.s.pow I)<|h.1.1.trans x.le;have v:=b.AD.2.2.holds (y:=x)<|x.le.trans h.2.1.2;rw[an]at u;rw[ak]at v;exact a5 u (HE (KX5 (aJ z) (i:=5) aZ)<|qpC.small_mod I) v
lemma Tight.same(h:b.Tight x):(eG qpC.v ((b.length x).val) (b.level x).val):=by unfold length;(exact dcp<|daG<|bounded h)
lemma Tight.mono(h:b.Tight x)(j:b.Tight w)(le:x<=w):b.length x<=b.length w:=dbI.mpr<|(h.same.congr_le j.same).mpr<|j.2.2.holds (y:=x)<|le.1.trans w.le
lemma Exchange.add(e:b.Exchange x x' y y')(l:b.Tight x)(s:b.Tight y)(r:b.Tight x')(t:b.Tight y'):b.length x'+b.length y'=b.length x+b.length y:=by
 have a:=e.balance
 have k:(eG qpC.v (((b.level x'+b.level y')-(b.level x+b.level y)).val) 0):=by
  have h:=l.2.2;have j:=s.2.2;unfold KU2 at h j;exact(qLa a h j (b.nn x')<|b.nn y').1
 exact ztA k l.same s.same r.same t.same
lemma Tight.modular(h:b.Tight x)(j:b.Tight w):b.length (x⊓w)+b.length (x⊔w)=b.length x+b.length w:=b.lattice.add h j (h.inf j)<|h.sup j
variable(b)
def tA(x:(p.V.pow I).Sector)(h:b.Tight x):=qpC.res' (b.level x).val h.bounded
lemma qmh:lL (λ(I:qx) [wc z.G I] [qpC.Small I]=>b.tA (I:=I)):=by
 suffices h:∀(I:Probe) (x:NSA.Obj.El ↑I->Obj),Plot x->∀(x_1:∀(i:NSA.Obj.El ↑I),Scale.Small z.G<|x i),Plot x_1->∀(x_2:∀(i:NSA.Obj.El ↑I),Scale.Small qpC<|x i),Plot x_2->∀(x_3:(i:NSA.Obj.El ↑I)->Sector (pow p.V<|x i)),Plot x_3->∀(x_4:∀(i:NSA.Obj.El ↑I),Tight b<|x_3 i),Plot x_4->Plot λi=>tA b (x_3 i) (x_4 i) from λI=>vB λJ r x a=>vB
  λJ_1 r x_1 a=>vB λJ_2 r_1 x_2 a=>vB λJ_3 r_2 x_3 a=>vB λJ_4 r_3 x_4 a=>h J_4 (λj=>x<|ieval r<|ieval r_1<|ieval r_2<|ieval r_3 j) (Plot.R (Plot.R (Plot.R (Plot.R ‹Plot x› r) r_1) r_2) r_3) (λj=>x_1<|ieval r_1<|ieval r_2<|ieval r_3 j) (Plot.R (Plot.R (Plot.R ‹Plot x_1› r_1) r_2) r_3) (λj=>x_2<|ieval r_2<|ieval r_3 j) (Plot.R (Plot.R ‹Plot x_2› r_2) r_3) (λj=>x_3<|ieval r_3 j) (Plot.R ‹Plot x_3› r_3) x_4 ‹Plot x_4›
 refine λP K lk i liSuffix j lj x lx h lhSuffix=>(?_:Plot λi_1=>tA b (x i_1)<|h i_1);have l:Plot (λa=>b.level<|x a):=by exact v1 (v1 (v1 (legal_level b P) lk) (vd λi_1=>i i_1)) lx
 obtain⟨g,e⟩:=l.asLegal.approxRes;apply dbS.mpr;change lL (λa=>b.length<|x a)
 exact legal_of_approx (λa=>g a) (vf g) (λa=>by
  exact((e a).shrink<|KX5 (aJ z) (i:=5) aZ).trans (h a).same.symm)
omit [qpC.Small I]in
lemma KPU:b.length (b.s.pow I)=0:=by
 rw[length,an]
 (norm_num)
lemma qRo:b.length (b.n.pow I)=qpC.res (hcard I):=by
 rw[length,ak];exact Scale.res_eq<|((daG<|z.G.small_mod I).symm.shrink<|KX5 (aJ z) (i:=5) aZ).trans<|daG<|qpC.small_mod I
end
def unit:=b.step/2
lemma unit_pos:0<b.unit:=by unfold unit;exact ddK b.step_pos zero_lt_two
lemma aT(x:p.V.Sector):(x.pow I).mass=z.G.res (hcard I)*x.mass:=by simp(disch:=(first|assumption|exact vA _)) [Sector.mass,dch,Sub.pow,Sub.dim_pi,q5]
lemma bound:((b.n.pow I).lo.leak (b.s.pow I).hi)/b.unit<=16*z.G.res (hcard I):=by
 let n:=b.n.pow I;let s:=b.s.pow I
 have m:n.lo.leak s.hi<=n.totalLeak s:=by
  rw[<-Sector.through_dim];exact s.through_bound n
 have h:b.n.mass-b.s.mass<=16*b.unit:=by
  unfold unit;linarith only[b.ru,qd p.V.dim_nonneg<|vj (show(0:z.G.R)<=40 by norm_num) (show(0:z.G.R)≤ O0 z 6 from(ejPos (aJ z) (i:=6) aZ).le)]
 rw[deE,sup_eq_left.mpr<|Sector.pow_mono b.le]at m
 have c:n.mass-s.mass<=16*z.G.res (hcard I)*b.unit:=by
  unfold n s;rw[aT,aT,<-mul_sub,vs 16,dbd];exact dae h<|wW (z.G.small_mod I)<|daK _
 exact(dbb b.unit_pos).mpr (m.trans c)
def excess(_b:d.Band)(x y:(p.V.pow I).Sector):=d.D (p.deck I) (y.lo⊔x.hi)-d.D (p.deck I) x.hi-2*y.lo.leak x.hi
lemma qpA(x y:(p.V.pow I).Sector):∃w:(p.V.pow I).Sector,b.level y-b.level x+b.excess x y/b.step<=b.slack x-b.slack w:=by refine⟨⟨y.lo⊓x.hi,y.lo⊔x.hi,inf_le_right.trans le_sup_right⟩,?_⟩;unfold level slack excess;rw[<-sub_div,<-add_div,<-sub_div];apply daA _ b.step_pos.le;simp only[pot,d.right_eq,Sub.leak_eq];linarith only[(d.PB b.tilt).supermod (a:=p.deck I) y.lo x.hi]
section
variable[qpC.Small I]{b}{x y:(p.V.pow I).Sector}
lemma rated:(p.deck I).Rated:=by
 apply p.Az;rw[Big,dcS];exact KGX (i:=5) (j:=12) aZ<|qpC.small_mod I
lemma KU2.safe(k:b.KU2 x):(p.deck I).Safe x.lo/\(p.deck I).Safe x.hi:=by
 apply d.KZW rated b.tint.1;have h:=b.sK (I:=I);unfold KU2 slack at k;exact zNt (KB1 (i:=5) (j:=14) aZ) b.KCH.2.1 (h.nonneg.shrink<|KB1 (i:=5) (j:=10) aZ) k b.step_pos
lemma Tight.bank(j:b.Tight x)(k:b.Tight y):(lE qpC.v (((b.length y).val-(b.length x).val)+(b.excess x y/b.step).val) 0):=by obtain⟨w,h⟩:=b.qpA x y;have c:=j.2.2;unfold KU2 at c;exact zty j.same k.same h c<|b.nn w
lemma Tight.An(h:b.Tight x):(p.deck I).Safe x.lo:=h.2.2.safe.1
lemma Tight.fQ(h:b.Tight x):(p.deck I).Safe x.hi:=h.2.2.safe.2
lemma Tight.width(h:b.Tight x)(k:b.Tight y):(lE qpC.v ((b.length y-b.length x).val) (y.lo.leak x.hi/b.unit).val):=by
 have m:=rated.aM d h.fQ (k.An.sup h.fQ) le_sup_right;have bank:=h.bank k;rw[excess,sub_div (_-_)]at bank;rw[unit,div_div_eq_mul_div,vs _ (2:z.G.R)]
 exact qgR b.step_pos (tighten (KB1 (i:=6) (j:=10) aZ) b.KCH.2.2)
   (KB1 (i:=5) (j:=10) aZ) m bank
lemma Tight.cash(j:b.Tight x)(k:b.Tight y)(h:b.length x<b.length y):d.D (p.deck I) (y.lo⊔x.hi)-d.D (p.deck I) x.hi<=2*y.lo.leak x.hi:=by rw[<-sub_nonpos];change b.excess x y<=0;exact zOK b.step_pos (j.bank k) h
lemma Tight.absorb(k:b.Tight x)(l:b.Tight y)(h:qd1.Tiny (y.lo.leak x.lo).val):b.length y<=b.length x:=by
 have g:=k.width l;unfold unit at g
 exact Xt (KB1 (i:=5) (j:=8) aZ)
   (KFH (Sub.leak_nonneg ..) (Sub.leak_anti_right y.lo x.le) h)
   (tighten (KB1 (i:=6) (j:=8) aZ) b.KCH.2.2) g
end
def roof:=b.n.envelope
def zQ:b.roof.obj.Sub:=b.roof.inc.preimage b.s.envelope
abbrev tray:m.C.Obj:=b.zQ.quo
def rC(I:qx)[wc z.G I]:(hH (b.roof.obj.pow I) ((hO (p.V.pow I)<|p.V.pow I))):=(p.V.prodPow p.V I).hom.comp<|b.roof.inc.pow I
def AF(I:qx)[wc z.G I]:(hH (b.roof.obj.pow I)<|b.tray.pow I):=b.zQ.proj.pow I
def reveal:=Viewlift.up (b.rC I)<|b.AF I
def close:=Viewlift.down (b.rC I)<|b.AF I
def release(U:(b.tray.pow I).Sub):=Sector.openAt<|b.reveal U
def wrap(x:(p.V.pow I).Sector):=b.close x.envelope
lemma xA:lL b.rC:=by refine vD λ _ _ h=>vB λP r i _=>?_;have x:=h.R r;have q:=vd (I:=P) i;have a:=v2 b.roof.obj P;have V:=((HX.Obj.legal_pow.M<|wR p.V).A x).A q;have Z:=(HX.Obj.legal_prod.M V).A V;have A:=((HX.Obj.legal_pow.M a).A x).A q;have v:=v2 p.V P;have g:=v2 (p.V.prod p.V) P;have G:=((HX.Obj.legal_pow.M g).A x).A q;have H:=(((HX.Obj.legal_prodPow.M v).A v).A x).A q;have F:=((Iso.legal_hom.M G).A Z).A H;have W:=((wb ((Hom.legal_pow.M a).A g) b.roof.inc).A x).A q;exact((((Hom.legal_comp.M A).A G).A Z).A F).A W
lemma qme:lL b.AF:=by refine vD λ _ _ h=>vB λP r i _=>?_;have x:=h.R r;have q:=vd (I:=P) i;have a:=v2 b.roof.obj P;exact((wb (wb (Hom.legal_pow.M a) b.tray) b.zQ.proj).A x).A q
lemma qmQ:lL (λ(I:qx) [wc z.G I]=>b.reveal (I:=I)):=by refine vD λ _ _ h=>vB λP r i _=>?_;have x:=h.R r;have q:=vd (I:=P) i;have a:=v2 b.roof.obj P;have V:=((HX.Obj.legal_pow.M<|wR p.V).A x).A q;have Z:=(HX.Obj.legal_prod.M V).A V;have A:=((HX.Obj.legal_pow.M a).A x).A q;have B:=((HX.Obj.legal_pow.M<|wR b.tray).A x).A q;exact((((Viewlift.legal_up.M Z).A B).A A).A<|(b.xA.M x).A q).A ((b.qme.M x).A q)
lemma qmi:lL (λ(I:qx) [wc z.G I]=>b.close (I:=I)):=by refine vD λ _ _ h=>vB λP r i _=>?_;have x:=h.R r;have q:=vd (I:=P) i;have a:=v2 b.roof.obj P;have V:=((HX.Obj.legal_pow.M<|wR p.V).A x).A q;have Z:=(HX.Obj.legal_prod.M V).A V;have A:=((HX.Obj.legal_pow.M a).A x).A q;have B:=((HX.Obj.legal_pow.M<|wR b.tray).A x).A q;exact((((Viewlift.legal_down.M Z).A B).A A).A<|(b.xA.M x).A q).A ((b.qme.M x).A q)
lemma p4:lL (λ(I:qx) [wc z.G I]=>b.release (I:=I)):=by refine vD λ _ _ h=>vB λ _ r i _=>vB λP t _ k=>?_;have x:=(h.R r).R t;have q:=vd (I:=P) λj=>i<|t j;have V:=((HX.Obj.legal_pow.M<|wR p.V).A x).A q;exact(Sector.legal_openAt.M V).A (((b.qmQ.M x).A q).A k)
lemma qnb:lL (λ(I:qx) [wc z.G I]=>b.wrap (I:=I)):=by refine vD λ _ _ h=>vB λ _ r i _=>vB λP t _ k=>?_;have x:=(h.R r).R t;have q:=vd (I:=P) λj=>i<|t j;have V:=((HX.Obj.legal_pow.M<|wR p.V).A x).A q;exact((b.qmi.M x).A q).A ((Sector.legal_envelope.M V).A k)
lemma pU:(b.rC I).Injective:=by apply(p.V.prodPow p.V I).injective.comp;rw[<-Hom.ker_eq_bot_iff,Hom.pow_ker,b.roof.inc_injective.ker];exact Sub.pi_bot
lemma DT:(b.AF I).Surjective:=by rw[AF,<-del,Hom.pow_range,b.zQ.proj_surjective.range];exact Sub.pi_top (vD λJ _ _=>v2 _ J)
lemma KPW:b.reveal (I:=I) ⊤ = (b.n.pow I).envelope:=by rw[reveal,Viewlift.up_top,rC,Hom.range,vc,Hom.image_top,Hom.pow_range,Sub.inc_range,roof,Sector.envelope_pow]
lemma OW:b.reveal (I:=I) ⊥ = (b.s.pow I).envelope:=by
 have e:b.roof.inc.image b.zQ=b.s.envelope:=by
  rw[zQ,Hom.image_preimage,Sub.inc_range];exact inf_eq_right.mpr<|ddq.mpr b.le
 rw[reveal,Viewlift.up_bot,rC,AF,vc,Hom.pow_ker,Sub.proj_ker,Hom.pow_image,e,Sector.envelope_pow]
lemma Km{U V:(b.tray.pow I).Sub}:b.reveal U<=b.reveal V↔U<=V:=Viewlift.up_reflect b.pU b.DT
def KK1(U:(b.tray.pow I).Sub)(x:(p.V.pow I).Sector):=b.reveal U=x.envelope
def Valid(U:(b.tray.pow I).Sub):=b.KK1 U (b.release U)/\b.Tight (b.release U)
lemma QM:b.KK1 ⊥ (b.s.pow I):=b.OW
lemma KF:b.KK1 ⊤ (b.n.pow I):=b.KPW
section
variable{b}{U V:(b.tray.pow I).Sub}{x y:(p.V.pow I).Sector}
lemma KK1.release(c:b.KK1 U x):b.release U=x:=by rw[Band.release,c,Sector.open_envelope]
lemma KK1.wrap(c:b.KK1 U x):b.wrap x=U:=by rw[Band.wrap,<-c];exact Viewlift.down_up b.pU b.DT _
lemma Tight.yC(h:b.Tight x):b.KK1 (b.wrap x) x:=by
 have g:b.reveal (b.wrap x)=b.reveal ⊥ ⊔ (b.reveal ⊤ ⊓ x.envelope):=Viewlift.up_down ..
 rwa[OW,KPW,inf_eq_right.mpr<|ddq.mpr h.2.1,sup_eq_right.mpr<|ddq.mpr h.1]at g
lemma KK1.le_iff(c:b.KK1 U x)(d:b.KK1 V y):U<=V↔x<=y:=by rw[<-b.Km,c,d,ddq]
lemma KK1.inf(c:b.KK1 U x)(d:b.KK1 V y):b.KK1 (U⊓V) (x⊓y):=by rw[KK1,Sector.envelope_inf,<-c,<-d];exact Viewlift.up_inf b.pU ..
lemma KK1.sup(c:b.KK1 U x)(d:b.KK1 V y):b.KK1 (U⊔V) (x⊔y):=by rw[KK1,Sector.envelope_sup,<-c,<-d];exact Viewlift.up_sup b.DT ..
lemma KK1.valid(c:b.KK1 U x)(h:b.Tight x):b.Valid U:=by rw[Valid,c.release];exact⟨c,h⟩
lemma KK1.NG(c:b.KK1 U x)(h:b.KU2 x):b.Tight x:=⟨(b.QM.le_iff c).mp bot_le,(c.le_iff b.KF).mp le_top,h⟩
lemma Tight.CR(h:b.Tight x):b.Valid (b.wrap x):=h.yC.valid h
variable[qpC.Small I]
lemma Valid.inf(u:b.Valid U)(v:b.Valid V):b.Valid (U⊓V):=(u.1.inf v.1).valid<|u.2.inf v.2
lemma Valid.sup(u:b.Valid U)(v:b.Valid V):b.Valid (U⊔V):=(u.1.sup v.1).valid<|u.2.sup v.2
end
lemma KEW:Monotone (b.release (I:=I)):=λ _ _ h=>Sector.openAt_mono<|b.Km.mpr h
lemma shell(U:(b.tray.pow I).Sub):b.KK1 (b.wrap<|b.release U) (b.release U):=by
 have g:b.reveal (b.wrap<|b.release U)= b.reveal ⊥ ⊔ (b.reveal ⊤ ⊓ (b.release U).envelope):=Viewlift.up_down ..;have h:=b.KEW<|le_top (a:=U);have j:=b.KEW<|bot_le (a:=U);rw[b.KF.release]at h;rw[b.QM.release]at j
 rwa[OW,KPW,inf_eq_right.mpr<|ddq.mpr h,sup_eq_right.mpr<|ddq.mpr j]at g
end Menu.Band
end
end OAI.NumberTheory.EllipticRank.Flux.Job
end
noncomputable section
open OAI.NumberTheory.RankCircuits renaming Growth.AlmostLE-> lE,HX.Hom-> hH,NSA.Legal-> lL,NSA.Pin21.start-> pS,NSA.Scale-> sC,NSA.fixed-> nF,HX.Hom.id-> vZ,HX.Obj.pi-> q0
open OAI.NumberTheory.RankCircuits.NSA.Pin21
namespace OAI.NumberTheory.EllipticRank.Flux
open Gems FQ RankCircuits NSA Pin21 HX Growth ScaleSeq
variable{z:wh}[Regime z]{m:Mill z}
namespace Job
variable{p:Job m}{I J:qx}[wc z.G I][wc z.G J]
section
open HX.Obj
namespace Menu
variable(d:Menu p)
namespace Band
variable{d}(b:d.Band)
lemma Mx{v:J->(b.tray.pow I).Sub}(h:∀i,b.KK1 (v i)<|b.release<|v i)(l:lL v):b.KK1 (Sub.meet v) (b.release<|Sub.meet v):=by
 have k:=b.shell<|Sub.meet v
 have e:b.wrap (b.release<|Sub.meet v)=Sub.meet v:=by
  refine vt (Sub.le_meet (hU:=l) λi=>(k.le_iff<|h i).mpr<|b.KEW<|Sub.meet_le v i) ?_;rw[<-b.Km,k];exact Sector.sub_envelope _
 rwa[e]at k
section
variable[qpC.Small I][qpC.Small J]
lemma zLC{v:J->(b.tray.pow I).Sub}(h:∀i,b.Valid<|v i)(l:lL v):b.Valid (Sub.meet v):=by
 classical
 let cut(p:IPred J):=HX.Obj.Sub.meet λi=>if i∈p then v i else ⊤
 have s (p:IPred J):lL (λi=>if i∈p then v i else ⊤):=vD λP _ k=>plot_ite (legal_truth.M<|(vf p).M k) (l.M k) (v2 ⊤ P)
 have u:lL cut:=by
   refine vD λP _ a=>?_
   refine(((Sub.legal_meet.M<|wR J).A (vd λ _=>(inferInstance:wc z.G J))).A<|v2 (b.tray.pow I) P).A ?_;refine vB λQ r _ k=>?_;have y:=((wb (legal_ieval.M<|wR J)<|fixed Prop).A<|a.R r).A k;exact plot_ite (legal_truth.M y) (l.M k) (v2 ⊤ Q)
 have j(p U):U<=cut p↔∀i∈p,U<=v i:=by
   unfold cut;rw[Sub.le_meet_iff<|s p]
   exact forall_congr' (λi=>by by_cases hi:i∈p <;> simp[hi])
 have w p:b.KK1 (cut p) (b.release<|cut p):=by
   apply b.Mx (l:=s p);intro i
   split
   ·exact(h i).1
   ·rw[b.KF.release];exact b.KF
 have t:=ipred_telescope_thru (show qpC<=z.G from(KX5 (aJ z) (i:=5) aZ))
   (λp=>b.slack<|b.release<|cut p)
   (λp i _=>by
    have e:cut (IPred.plus i p)=cut p⊓v i:=by
     apply eq_of_forall_le_iff;intro;simp[j,or_imp,forall_and];exact and_comm
    rw[e,((w p).inf (h i).1).release];have c:=(h i).2.2.2;unfold KU2 at c
    exact Mf (b.submod _ _) c<|b.nn _)
   (by
    refine vD λP _ k=>?_;have a:=v2 I P;have q:=vd (I:=P) λ _=>(inferInstance:wc z.G I)
    exact((b.legal_slack.M a).A q).A (((b.p4.M a).A q).A<|u.M k))
 rw[show cut IPred.fullP=Sub.meet v by simp[cut],
   show cut IPred.emptyP=⊤ by simp[cut],b.KF.release,h8]at t
 have c:=b.Mx (λi=>(h i).1) l;exact⟨c,c.NG<|VQ t<|b.nn _⟩
end
lemma high(z:Input)[Regime z]:qpC<=z.G:=KX5 (aJ z) (i:=5) aZ
section
variable[qpC.Small I][qpC.Small J](f:qpC.MatZ J I)
lemma fk:(b.AF J).comp ((Hom.actZ<|high z) _ f)=((Hom.actZ<|high z) _ f).comp (b.AF I):=ddS ..
lemma fp:(b.rC J).comp ((Hom.actZ<|high z) _ f)= (((Hom.actZ<|high z) p.V f).prod<|(Hom.actZ<|high z) p.V f).comp (b.rC I):=by
 rw[rC,vX,ddS,rC];apply Hom.ext;intro;simp only[vS,prodPow,Hom.pair_apply,Hom.prod_apply,El.fst_pair,El.snd_pair]
 rw[<-vS ((Hom.fst _ _).pow _),<-vS ((Hom.snd _ _).pow _),ddS,ddS];simp only[vS]
variable{b}{x:(p.V.pow I).Sector}{y:(p.V.pow J).Sector}
 {U:(b.tray.pow I).Sub} {V:(b.tray.pow J).Sub}
lemma KK1.image(c:b.KK1 U x):b.KK1 (((Hom.actZ<|high z) _ f).image U) (x.image ((Hom.actZ<|high z) p.V f)⊔b.s.pow J):=by unfold KK1 at *;rw[Sector.envelope_sup,Sector.envelope_image,<-c,<-b.OW];exact Viewlift.up_image b.DT (b.fp f) (b.fk f) _
lemma KK1.preimage(c:b.KK1 V y):b.KK1 (((Hom.actZ<|high z) _ f).preimage V) (b.n.pow I⊓y.preimage ((Hom.actZ<|high z) p.V f)):=by rw[KK1,Sector.envelope_inf,Sector.envelope_preimage,<-c,<-b.KPW];exact Viewlift.up_preimage b.pU (b.fp f) (b.fk f) _
lemma KK1.ker(c:b.KK1 U x):b.KK1 (U⊓((Hom.actZ<|high z) _ f).ker) (x⊓(b.s.pow J).preimage ((Hom.actZ<|high z) p.V f)):=by have g:=c.inf<|b.QM.preimage f;rwa[<-inf_assoc,inf_eq_left.mpr<|(c.le_iff b.KF).mp le_top]at g
lemma Valid.image(c:b.Valid U):b.Valid (((Hom.actZ<|high z) _ f).image U):=have k:=c.1.image f
 k.valid<|k.NG ((b.splice<|Moves.actZ p.base (high z) f).OF c.2.2.2 b.BD.2.2).2
lemma Valid.preimage(c:b.Valid V):b.Valid (((Hom.actZ<|high z) _ f).preimage V):=have k:=c.1.preimage f
 k.valid<|k.NG ((b.splice<|Moves.actZ p.base (high z) f).OF b.AD.2.2 c.2.2.2).1
lemma Valid.split(c:b.Valid U):b.length (b.release (U⊓((Hom.actZ<|high z) _ f).ker))+b.length (b.release<|((Hom.actZ<|high z) _ f).image U)= b.length (b.release U):=by
 have ker:=c.1.ker f;have h:=c.1.image f;have e:=b.splice (x:=b.release U) (y:=b.s.pow J)<|Moves.actZ p.base (high z) f;obtain⟨a,g⟩:=e.OF c.2.2.2 b.BD.2.2
 rw[ker.release,h.release,e.add c.2 b.BD (ker.NG a)<|h.NG g,KPU,add_zero]
end
section
open Little
abbrev Wire:=Little.Wire qpC
lemma KY4(A:Wire):wc z.G A.ix:=A.small.mono<|high z
local instance nI8:vk (@KY4):= @KY4
abbrev slot:=on (high z) b.tray
lemma zLE[qpC.Small I]{W:I->Wire}(l:lL W){U:∀i,(b.slot<|W i).Sub}(lu:lL U)(h:∀i,b.Valid<|U i):b.Valid ((onPi (high z) b.tray W l).hom.preimage (.pi U)):=by
 have a:lL (λi=>b.slot<|W i):=vD λP _ k=>(wb (legal_on.M (vd λ _=>high z)) b.tray).A<|l.M k
 have e:lL (λi=>(Hom.eval (λi=>b.slot<|W i) i).preimage<|U i):=by
  refine vD λP _ k=>?_;have y:=(((Hom.legal_eval.M<|wR I).A (vd λ _=>(inferInstance:wc z.G I))).A<|a P).A k;exact(((Hom.legal_preimage.M<|v2 (q0 λi=>b.slot<|W i) P).A<|a.M k).A y).A (lu.M k)
 rw[Sub.pi_eq_meet a lu,Hom.preimage_meet (onPi (high z) b.tray W l).hom e]
 apply b.zLC (l:=vD λP _ k=>(((Hom.legal_preimage.M<|v2 (b.slot<|Little.pi W) P).A<|v2 (q0 λi=>b.slot<|W i) P).A<|v2 (onPi (high z) b.tray W l).hom P).A<|e.M k);intro i
 have e:(Hom.eval _ i).comp (onPi (high z) b.tray W l).hom = run (high z) b.tray (Little.eval W i):=by
  apply Hom.ext;intro;rw[vS,Hom.eval_apply,run_eval]
 rw[<-dca,e];exact(h i).preimage _
set_option maxHeartbeats 430000 in
def plate:Plate (high z) b.tray where
 Tight:=b.Valid
 length U:=b.length<|b.release U
 tight_bot _:=b.QM.valid b.BD
 tight_top _:=b.KF.valid b.AD
 tight_inf:=Valid.inf
 tight_sup:=Valid.sup
 tight_image f:=Valid.image f
 tight_preimage f:=Valid.preimage f
 tight_pi:=b.zLE
 legal_length:=by
  change lL (λ(A:Wire) (U:(b.slot A).Sub) (h:b.Valid U)=>
   b.tA (b.release U) h.2)
  refine vD λ _ A a=>vB λ _ r _ k=>vB λP t h _=>?_;have v:=Little.Wire.legal_ix.M<|(a.R r).R t;have q:=vd (I:=P) λi=>KY4 (z:=z)<|A<|r<|t i;have y:=((b.p4.M v).A q).A<|k.R t
  exact((((b.qmh.M v).A q).A (vd λi=>(A<|r<|t i).small)).A y).A
   (vd λi=>(h i).2)
 length_bot _:=by rw[b.QM.release,KPU]
 length_mono t u l:=t.2.mono u.2<|b.KEW l
 length_modular t u:=by
  rw[(t.1.inf u.1).release,(t.1.sup u.1).release];exact t.2.modular u.2
 length_split f _ t:=t.split f
 browse n A i:=(b.slot A).hull<|m.browse n _ i
 legal_browse n:=by
  refine vD λ _ _ a=>vB λP r _ k=>?_;have v:=(wb (legal_on.M (vd λ _=>high z)) b.tray).A<|a.R r;exact(legal_hull.M v).A (((m.legal_browse n).M<|legal_wire.M v).A k)
 enum_all {P A} l {U} lu _:=by
  have a:lL (λi=>b.slot<|A i):=
   vD λP _ k=>(wb (legal_on.M (vd λ _=>high z)) b.tray).A<|l.M k
  obtain⟨N,g⟩:=m.enum_all (P:=P) (a:=λi=>(b.slot<|A i).wire) (U:=λa=>(U a).zone)
   (vD λ _ _ k=>legal_wire.M<|a.M k)
   (vD λ _ _ k=>(Sub.legal_zone.M<|a.M k).A<|lu.M k)
  refine⟨N,λn hn=>?_⟩;obtain⟨i,e⟩:=g n hn
  exact⟨i,λa=>by
   rw[e];apply db1;dsimp only[hull]
   rw[inf_eq_left.mpr (U a).hi,sup_eq_left.mpr (U a).lo]⟩
end
structure Port(b:d.Band) extends Plate.Strict b.plate
namespace Port
variable{b}(w:b.Port){A B:Wire}
local instance nI9:vk (@KY4):= @KY4
def read(A:Wire)(x:(p.V.pow A.ix).Sector):w.K.Zone A:=w.pass (A:=A)<|b.wrap x
lemma legal_read(A:Wire):lL (λx (_:b.Tight x)=>w.read A x):=by let k(A:Wire) (U:(b.slot A).Sub) (_:b.Valid U):=w.pass (A:=A) U;have j:lL k:=w.legal_pass;change lL (λx (h:b.Tight x)=>k A (b.wrap x) h.CR);refine vD λ _ _ a=>vB λP r h _=>?_;have y:=((b.qnb.M<|wR A.ix).A (vd λ _=>KY4 (z:=z) A)).A<|a.R r;exact((j.M<|wR A).A y).A (vd λi=>(h i).CR)
variable(A){x y:(p.V.pow A.ix).Sector}
lemma aE(h:b.Tight x):(w.read A x).dim=b.length x:=by have e:(w.read A x).dim=b.length (b.release<|b.wrap x):=w.dim_pass (A:=A) h.CR;rwa[h.yC.release]at e
lemma read_inf(h:b.Tight x)(j:b.Tight y):w.read A (x⊓y)=w.read A x⊓w.read A y:=by rw[read,(h.yC.inf j.yC).wrap];exact w.pass_inf (A:=A) h.CR j.CR
lemma read_mono(j:b.Tight x)(k:b.Tight y)(h:x<=y):w.read A x<=w.read A y:=inf_eq_left.mp (by rw[<-w.read_inf A j k,inf_eq_left.mpr h])
lemma read_sup(h:b.Tight x)(j:b.Tight y):w.read A (x⊔y)=w.read A x⊔w.read A y:=by
 symm
 apply dbw<|sup_le (w.read_mono A h (h.sup j) le_sup_left)<|w.read_mono A j (h.sup j) le_sup_right;have e:=Zone.dim_inf_add_sup (w.read A x)<|w.read A y
 rw[<-w.read_inf A h j,w.aE A h,w.aE A j,w.aE A<|h.inf j,<-h.modular j]at e;rw[w.aE A<|h.sup j,add_left_cancel e]
lemma ln{T:qx}[Testable T]{U:T->w.K.Zone A}(l:lL U):∃x:T->(p.V.pow A.ix).Sector,lL x/\(∀t,b.Tight<|x t)/\ ∀t,w.read A (x t)=U t:=by
 obtain⟨P,r,s,g⟩:=Testable.exists_retract (A:=T);obtain⟨y,j,v,e⟩:=w.onto (A:=λ _:P=>A) (vD λJ _ _=>v2 A J) (V:=λp=>U<|r p) (vD λ _ _ k=>l.M<|(vf r).M k);have h t:b.Valid (y<|s t):=v<|s t
 exact⟨λt=>b.release<|y<|s t,vD λJ _ k=>((b.p4.M<|wR A.ix).A (vd λ _=>KY4 (z:=z) A)).A<|j.M<|(vf s).M k,λt=>(h t).2,λt=>by rw[read,(h t).1.wrap,e,g]⟩
abbrev room:w.K.Obj:=(w.read A<|b.n.pow _).obj
instance whole:Whole (w.room A) where
 den:=rfl
 le U:=by
  change w.K.Zone A at U;change U<=w.read A (b.n.pow _);obtain⟨x,_,t,e⟩:=w.ln A (U:=λ _:nF Unit=>U) (vD λJ _ _=>v2 U J);exact(e<|std ()).symm.le.trans (w.read_mono A (t _) b.AD (t _).2.1)
lemma nc:(w.room A).dim=qpC.res (hcard A.ix):=by rw[room,Zone.dim_obj,w.aE A b.AD,Band.qRo]
def post(x:(p.V.pow A.ix).Sector):(w.room A).Sub:=(w.room A).subzone<|w.read A x
lemma legal_post:lL (λx (_:b.Tight x)=>w.post A x):=by
 let k(x) (_:b.Tight x):=w.read A x;have j:lL k:=w.legal_read A;change lL (λx h=>(w.room A).subzone<|k x h);refine vD λ _ _ a=>vB λP r h _=>?_
 exact((legal_subzone.M<|wR<|w.room A).A (vd λ _=>w.whole A)).A
  ((j.M<|a.R r).A<|vd h)
lemma zic:w.post A (b.n.pow _)=⊤ := rfl
lemma SI(h:b.Tight x):(w.post A x).dim=b.length x:=by erw [post,dim_subzone,w.aE A h]
lemma lU(j:b.Tight x)(k:b.Tight y)(h:qd1.Tiny (x.lo.leak y.lo).val):w.post A x<=w.post A y:=by rw[<-Sub.zone_le];change w.read A x<=w.read A y;rw[<-inf_eq_left];apply dbw inf_le_left;rw[<-w.read_inf A j k,w.aE A j,w.aE A<|j.inf k];apply(j.inf k).absorb j;simpa only[Sector.lo_inf,Sub.leak,<-inf_assoc,inf_idem]
variable{A}
abbrev run(p:Job m)(f:Little.Arr A B):=Little.run (high z) p.V f
def act(f:Little.Arr A B):(hH (w.room A)<|w.room B):=(w.room A).byMap _ f
lemma nV(f:Little.Arr A B):Moves (p.deck A.ix) (p.deck B.ix) (run p f):=Moves.actZ ..
lemma pZ(f:Little.Arr A B)(h:b.Tight x):(w.act f).image (w.post A x)=w.post B (x.image (run p f)⊔b.s.pow _):=by
 apply db1
 erw [act,zone_byMap_image]
 change(w.read A x).image f=w.read B _;rw[read,read]
 have c:b.KK1 ((Little.run (high z) b.tray f).image<|b.wrap x)
   (x.image (run p f)⊔b.s.pow _):=h.yC.image f
 rw[c.wrap];exact(w.pass_image f h.CR).symm
lemma io(f:Little.Arr A B)(h:b.Tight x):b.Tight (x.image (run p f)⊔b.s.pow _)∧ b.Tight (x⊓(b.s.pow _).preimage (run p f)):=by have e:=b.splice (x:=x) (y:=b.s.pow _)<|nV f;have g:=e.OF h.2.2 b.BD.2.2;exact⟨(h.yC.image f).NG g.2,(h.yC.ker f).NG g.1⟩
lemma quA(f:Little.Arr A B)(j:b.Tight x):((w.post A x)⊓(w.act f).ker).dim=b.length (x⊓(b.s.pow _).preimage (run p f)):=by have e:=b.splice (x:=x) (y:=b.s.pow _)<|nV f;have h:=(w.act f).dim_inf_ker_add_image<|w.post A x;obtain⟨r,s⟩:=io f j;rw[w.pZ f j,w.SI B r,w.SI A j]at h;have t:=e.add j b.BD s r;rw[Band.KPU,add_zero]at t;exact add_right_cancel<|h.trans t.symm
@[simp] theorem act_comp {C:Wire} (g:Little.Arr B C) (f:Little.Arr A B):w.act (g.comp f)=(w.act g).comp (w.act f):=byMap_comp (w.room A) (w.room B) (w.room C) f g
@[simp] theorem act_id:w.act (Little.id A)=vZ (w.room A):=rfl
@[simp] theorem act_zero:w.act (0:Little.Arr A B)=0:=rfl
@[simp] theorem act_add (f g:Little.Arr A B):w.act (f+g)=w.act f+w.act g:=byMap_add (w.room A) (w.room B) f g
end Menu.Band.Port
end
end OAI.NumberTheory.EllipticRank.Flux.Job
end
noncomputable section
open OAI.NumberTheory.RankCircuits renaming NSA.Scale-> sC
open OAI.NumberTheory.RankCircuits.NSA.Pin21
namespace OAI.NumberTheory.EllipticRank
namespace Low
open RankCircuits NSA Pin21 Growth HX Obj Cable
namespace yc
variable{r:Reel}{q:Cold r.C}(s:yc q){a:r.sig.Wire}
def behind(n:ℕ)(U:Film s.hall a):=Rush q.toCompiler (λj=>s.budget j+8*n) λ _:Probe.solo=>U
lemma qmD{U:Film s.hall a}{n:ℕ}(h:s.behind (n+1) U):s.behind n (s.lag U):=by
 letI:Testable (HFin s.n):=Scale.Small.testable r.G s.hall.J
 intro I g hg j hj;obtain⟨j,rfl⟩:=hj
 refine q.piece (λk=>tick (j k)=0) (internal_equality (yd.internal.comp<|dcF j)<|q6 _ 0) ?_ ?_
   ((s.wall (A:=λ _=>a)<|vD λT _ _=>v2 a T).1 g hg _<|dcF j)
   (h g hg (λk=>prev<|j k)<|pj.internal.comp<|dcF j)
 · intro k h;rw[iE,q9 h]
   exact⟨rfl,daL (by positivity)⟩
 · intro k h;rw[iE,da3 h]
   refine⟨rfl,?_⟩;unfold budget
   push_cast
   linarith[RQ h]
end yc
open RankCircuits.HX.Obj
lemma Tune.Span.zIh{G L:sC}{t:Tune G L}{A:G.R}{x:L.R}(h:t.Span A x)(n:ℕ):t.Span (A*n) (x*n):=by
 induction n with
 | zero=>simp only[ddF,mul_zero];exact t.zero
 | succ _ ih=>simpa only[Nat.cast_succ,dch,dbH]using ih.add h
end OAI.NumberTheory.EllipticRank.Low
end
noncomputable section
open OAI.NumberTheory.RankCircuits renaming NSA.Pin21.prev-> pR
open OAI.NumberTheory.RankCircuits.NSA.Pin21
namespace OAI.NumberTheory.EllipticRank.Flux
open Gems FQ RankCircuits NSA Pin21 HX Growth ScaleSeq
open Forge (qh3 qh4 qh5 qh6)
namespace Job.Mix.xb
open NSA.Pin21
variable(k l:qw)
abbrev Page:=HFin k
abbrev yy:=HFin l
variable{p:qx}
abbrev File(p:qx):=Arr p<|HFin (k+1)
abbrev Deck(p:qx):=Arr (File k p) (Arr (Page k) p)
def gs(d:Deck k p):=∀(u:(Arr (File k p) (Arr p qt))) (R:qt),(∀c j, |u c j| ≤ R) → (∀c,hsum (λi=>u c<|d c i)≤ -(hcard p*R)) → ∃c:(Arr (yy l)<|File k p),∀j,(max (hsum λi=>u (c i) j) 0)^2 ≤ (l:qt)*(hcard p*R^2)
lemma qEf(X:Type)(h:Nonempty X)(s:Finite X)(k l:ℕ)(p:0<k):∃d:(X->Fin (k+1))->Fin k->X,∀(u:(X->Fin (k+1))->X->ℝ) (R:ℝ),(∀c j, |u c j| ≤ R) → (∀c,(FMeasure.count<|@Finset.univ (Fin k)<|vl _).eval (λi=>u c<|d c i)≤ -(Nat.card X*R)) → ∃c:Fin l->(X->Fin (k+1)),∀j,max ((FMeasure.count<|@Finset.univ (Fin l)<|vl _).eval λi=>u (c i) j) 0^2 ≤ l*(Nat.card X*R^2):=by obtain⟨d,e⟩:=Game.strategy (X:=X) p;simp only[ddO,<-finsum_eq_sum_of_fintype];exact⟨d,λu R=>e u R _⟩
lemma strategy(p:qx)(ne:Nonempty p)(fi:wg p)(pos:0<k):∃d:Deck k p,gs k l d:=by
 unfold gs;unfold Deck File Page yy
 generalize p=X at *
 (revert pos;revert fi;revert ne;refine w5 (ad (w0 X k) l) _ (by
  constructor;apply impV;apply inhabitedV;exact pR vI;apply impV;apply factV;apply qDM;exact pR vI;apply impV;apply ltV;exact vM (x:=(0:ℕ));exact vI;apply someV
  case h=>
   apply KM3;apply KM3;exact pR vI;apply e7;apply(mapV₂ (u:=λx y:ℕ=>x+y));exact vI;exact vM (x:=(1:ℕ));apply KM3;apply e7;exact vI;exact pR vI
  intro;apply laterV;apply everyV
  case h=>
   apply KM3;apply KM3;exact pR vJ;apply e7;apply(mapV₂ (u:=λx y:ℕ=>x+y));exact pR vI;exact vM (x:=(1:ℕ));apply KM3;exact pR vJ;exact vM (x:=ℝ)
  intro;apply laterV;apply everyV
  case h=>
   exact vM (x:=ℝ)
  intro;apply laterV;apply impV;apply everyV
  case h=>
   apply KM3;exact pR qh4;apply e7;apply(mapV₂ (u:=λx y:ℕ=>x+y));exact pR qh3;exact vM (x:=(1:ℕ))
  intro;apply laterV;apply everyV
  case h=>
   exact pR qh5
  intro;apply laterV;apply t6;apply qZ;apply Y5;exact pR qh6;exact vM (x:=ℝ);apply Y5;apply KM3;exact pR qh6;apply e7;apply(mapV₂ (u:=λx y:ℕ=>x+y));exact pR qh5;exact vM (x:=(1:ℕ));apply KM3;exact pR qh6;exact vM (x:=ℝ);exact pR vJ;exact vI;exact here;exact pR vI;rfl;rfl;apply impV;apply everyV
  case h=>
   apply KM3;exact pR qh4;apply e7;apply(mapV₂ (u:=λx y:ℕ=>x+y));exact pR qh3;exact vM (x:=(1:ℕ))
  intro;apply laterV;apply t6;apply tu
  case h=>
   exact pR qh4
  intro;apply Y5;exact pR qh6;exact vM (x:=ℝ);apply Y5;apply KM3;exact pR qh6;apply e7;apply(mapV₂ (u:=λx y:ℕ=>x+y));exact pR qh5;exact vM (x:=(1:ℕ));apply KM3;exact pR qh6;exact vM (x:=ℝ);exact pR vJ;exact vI;apply Y5;apply e7;exact pR qh5;exact pR qh6;apply Y5;apply KM3;exact pR qh6;apply e7;apply(mapV₂ (u:=λx y:ℕ=>x+y));exact pR qh5;exact vM (x:=(1:ℕ));apply KM3;apply e7;exact pR qh5;exact pR qh6;exact pR qh3;exact vI;exact here;apply(mapV (u:=λx:ℝ=>-x));apply(mapV₂ (u:=λx y:ℝ=>x*y));apply wS;apply Ka;exact pR qh5;exact vI;rfl;apply someV
  case h=>
   apply KM3;apply e7;exact pR vJ;apply KM3;exact pR qh4;apply e7;apply(mapV₂ (u:=λx y:ℕ=>x+y));exact pR qh3;exact vM (x:=(1:ℕ))
  intro;apply laterV;apply everyV
  case h=>
   exact pR qh5
  intro;apply laterV;apply t6;apply nx;apply(mapV₂ (u:=λx y:ℝ=>max x y));apply tu
  case h=>
   exact pR qh4
  intro;apply Y5;exact pR<|pR qh6;exact vM (x:=ℝ);apply Y5;apply KM3;exact pR<|pR qh6;apply e7;apply(mapV₂ (u:=λx y:ℕ=>x+y));exact pR qh6;exact vM (x:=(1:ℕ));apply KM3;exact pR<|pR qh6;exact vM (x:=ℝ);exact pR qh3;apply Y5;apply e7;exact pR qh5;apply KM3;exact pR<|pR qh6;apply e7;apply(mapV₂ (u:=λx y:ℕ=>x+y));exact pR qh6;exact vM (x:=(1:ℕ));exact pR vI;exact here;exact vI;exact vM (x:=(0:ℝ));apply(mapV₂ (u:=λx y:ℝ=>x*y));apply wS;exact pR qh4;apply(mapV₂ (u:=λx y:ℝ=>x*y));apply wS;apply Ka;exact pR qh6;apply nx;exact pR vI;rfl;rfl;rfl;rfl
  rfl) ?_;intro W ne fi pos)
 exact qEf W.1.1.2 ne fi W.1.2 W.2 pos
end Job.Mix.xb
end OAI.NumberTheory.EllipticRank.Flux
end
noncomputable section
open OAI.NumberTheory.RankCircuits renaming Growth.AlmostLE-> lE,HX.Hom-> hH,NSA.Legal-> lL,NSA.Pin21.adB1-> aB,NSA.Pin21.start-> pS,NSA.Scale-> sC,NSA.fixed-> nF,HX.Hom.id-> vZ,HX.Knobs.prod-> vq,PrismAPI-> R1,NSA.Pin21.Context-> R4
open OAI.NumberTheory.RankCircuits.NSA.Pin21
namespace OAI.NumberTheory
namespace EllipticRank.Low
open RankCircuits NSA Growth HX Obj Cable
section
open RankCircuits.HX.Obj
variable{I:Type}
namespace Film
local instance nI29:vk (@vg):= @vg
variable{r:Reel}{h:Hall r}{a:r.sig.Wire}(P:Palette h.B I)(s:Set I)
lemma MN{U V:Film h a}(e:∀j,U.still j=V.still j):U=V:=Film.byFrame λj=>congrArg Sub.zone (e j)
lemma zD5(U V:Film h a)(j):(U⊔V).still j=U.still j⊔V.still j:=db1 (by rw[Sub.zone_sup];exact aO ..)
def yv(U:Film h a):Film h a where
 still j:=P.part s<|U.still j
 legal_still:=by
  let T:=P.part s U.montage
  have e(j):P.part s (U.still j)=(Hom.eval (h.room a) j).image T:=by
   rw[show T=P.part s U.montage from rfl,<-P.Ij,montage,Hom.image_eval_pi (hA:=λJ=>h.legal_room.map (v2 a J)) (hU:=U.legal_still)]
  rw[funext e];refine vD λI _ j=>?_
  have A:=h.legal_room.map (v2 a I)
  have E:=(((Hom.legal_eval.map (v2 h.J I)).app (plot_proof λ _=>h.small)).app A).app j
  exact(((Hom.legal_image.map (v2 (h.box a) I)).app (A.app j)).app E).app (v2 T I)
lemma zD2(U:Film h a)(j):(U.yv P s).still j=P.part s (U.still j):=rfl
lemma qC3(U:Film h a)(j):(U.yv P s).frame j=P.pick s (U.frame j)⊔(h.room a j).den:=rfl
end Film
namespace wl
variable{b:wl}{a:b.W}(P:Palette b.Q.H I)(s:Set I)
def yv(u:b.H.Zone a):b.H.Zone a:=b.q.oL b.t (Film.yv P s ⊤)⊓u
variable{U:Film b.hot a}{u:b.H.Zone a}
lemma sD(e:wj U u):wj (U.yv P s) (yv P s u):=by rw[show U.yv P s=Film.yv P s ⊤ ⊓ U from Film.MN λ _=>(P.qJC s _).symm];exact(b.q.screen ..).inf e
lemma mX{V:Film b.hot a}{v:b.H.Zone a}(f:wj U u)(g:wj V v)(h:U=V):u=v:=f.unique (h ▸ g)
def cool:Palette b.H I where
 pick s:=yv P s
 mono _ _ _ _ h:=inf_le_inf_left _ h
 univ u:=by
  obtain⟨_,e⟩:=wj.exists_rep u;exact mX (sD _ _ e) e (Film.MN λ _=>P.part_univ _)
 union s t _ u:=by
  obtain⟨_,e⟩:=wj.exists_rep u
  exact mX (sD _ _ e)
   ((sD _ _ e).sup (sD _ _ e)) <|
   Film.MN λ _=>by rw[Film.zD5];exact P.part_union ..
 disjoint s _ u:=by
  obtain⟨_,e⟩:=wj.exists_rep u
  exact mX ((sD _ _ e).inf<|sD _ _ e) wj.bot
   (Film.MN λ _=>P.part_disjoint ..)
 sends s _ _ u f:=by
  obtain⟨_,e⟩:=wj.exists_rep u
  exact(mX (sD _ _<|e.image f) ((sD _ _ e).image f)
   (Film.MN λ _=>P.Ij ..)).ge
lemma ho(e:wj U u):wj (U.yv P s) ((cool P).pick s u):=sD P s e
end wl
end
namespace wl
variable(b:wl){w:b.W}
lemma qL6{n}{U:Film b.cold w}{u:b.C.Zone w}(h:b.s.spool.Script U)(k:b.s.behind n U)(e:wj U u):(lE b.L.v ((b.gauge.ht u).val) (b.total U/b.t.unit).val):=by
 induction n generalizing U with
 | zero=>
   refine b.qIJ _ ⟨λ _=>h,?_⟩ e;unfold yc.behind at k;simp only[ddF,mul_zero,add_zero]at k;exact k
 | succ _ ih=>
   have a:=ih (b.s.spool.lag_script h) (b.s.qmD k)<|e.lag h;change(lE b.L.v ((b.gauge.ht u).val) (b.total (b.s.lag U)/b.t.unit).val) at a;have d:=daA (b.XQ U) b.t.pos.le;exact a.trans (.of_le (vr.mpr d))
def XB{h:b.reel.K.Wire}(n:ℕ)(U:b.Q.C.Zone h):=X6 (r:=b.reel) b.pair.cold.toCompiler (b.s.start+8*n) U
lemma qhQ{n}{U:b.Q.C.Zone (core w)}{u:b.C.Zone w}(k:b.XB n U)(e:b.pale.Hit U u):(lE b.L.v ((b.gauge.ht u).val) (b.Q.ht U/b.s.unit).val):=by
 have l:b.s.spool.Script (b.white U):=by intro _ _ _;exact vF
 have r:b.s.behind n (b.white U):=by
  intro _ _ _ j _;simp only[b.f7 e.has];unfold XB at k;refine k.fast.relax λi=>?_;unfold yc.budget;linarith[(yc.bounds<|j i).1]
 have h:=b.qL6 l r e.N2;rw[eF]at h;simp only[b.f7 e.has]at h;rw[b.s.sum_const]at h;rw[<-mul_div_mul_left _ _ b.s.count_pos.ne'];exact h
lemma zBq{x y z:b.reel.K.Wire}{U:b.Q.C.Zone x}{V:b.Q.C.Zone y}{n}(h:b.XB 0 U)(k:b.XB n V)(f:b.reel.K.Arr (vq x y) z):b.XB (n+1) ((U.prod V).image f):=by
 let g:Probe.solo->Probe.solo:=λi=>i;unfold XB X6 at *
 have p:=Compiler.Fast.product g (λ _=>x) (λ _=>y)
  (U:=λ _=>U) (h.relax (by intro;simp)) k (plot_id _).internal (vD λT _ _=>v2 x T) (vD λT _ _=>v2 y T)
 exact(p.image g (λ _=>vq x y) (λ _=>z) (λ _=>f) (plot_id _).internal (vD λT _ _=>v2 (vq x y) T) (vD λT _ _=>v2 z T) (vD λT _ _=>v2 f T)).relax
  (by intro;push_cast;linarith)
end wl
section
open Square Square.SaleRow
namespace Portal
variable{G L:sC}{kx:Sig G}{ky:Sig L}{C:HX G kx}{D:HX L ky}{X Y:C.Obj}{x y:D.Obj}{t:Tune G L}
def bank(a:Portal t X x):∀n,Portal t (tuple n X) (tuple n x) | 0=>a | n+1=>a.prod<|bank a n
lemma qg8{a:Portal t X x}{b:Portal t Y y}{n}{F:Fin (n+1)->((hH X Y))}{f:Fin (n+1)->((hH x y))}(h:∀i,a.Maps b (F i)<|f i):(a.bank n).Maps b (stripe F) (stripe f):=by
 induction n with
 | zero=>exact h 0
 | succ _ ih=>exact(h 0).copair (ih λi=>h i.succ)
end Portal
namespace wl
inductive x5 (b:wl):
   {X:b.Q.C.Obj} → {x:b.C.Obj}->Portal b.tune X x->Prop
 | mk {w:b.W} {X:Band b.Q.C (Cable.core w)} {x:Band b.C w}
     (i:b.pale.Lit X x):x5 b i.gate
variable{b:wl}{X Y:b.Q.C.Obj}{x y:b.C.Obj}
 {p:Portal b.tune X x} {q:Portal b.tune Y y}
lemma x5.prod(h:b.x5 p)(k:b.x5 q):b.x5 (p.prod q):=by obtain⟨i⟩:=h;obtain⟨j⟩:=k;exact(i.xJ j).symm ▸ x5.mk (i.prod j)
lemma x5.bank(h:b.x5 p):(n:ℕ)->b.x5 (p.bank n) | 0=>h | n+1=>h.prod<|h.bank n
lemma x5.beat(h:b.x5 p){S:X.Sub}{s:x.Sub}(j:p.Matches S s){n}(k:b.XB n S.zone):(lE b.L.v ((b.gauge.ht s.zone).val) (b.Q.ht S.zone/b.s.unit).val):=by obtain⟨i⟩:=h;exact b.qhQ k<|i.test.mp j
end wl
namespace Ask
variable{z:Plates false}{r:Scope z.toParams}(a:Ask z r){n:ℕ}
lemma yz(x):a.b.x5 (a.P3.V x):=.mk (a.pale x)
lemma a8(s x y A):a.b.XB 0 (z.MM s x y A):=by rw[wl.XB,ddF,mul_zero,add_zero];exact a.funds.mm s x y A
lemma qWN(s x y)(A:Fin (n+1)->z.branch)(h:(z.ev s y).Surjective):a.b.XB n (z.MMN s x y A):=by
 induction n with
 | zero=>
   rw[z.QY A];exact a.a8 ..
 | succ _ ih=>
   rw[z.PY h A];exact a.b.zBq (a.a8 ..) (ih _) _
lemma qIw(s x y)(A:Fin (n+1)->z.branch)(h:(z.ev s y).Surjective):(lE r.L.v ((a.kit.out.height<|a.kit.out.MMN s x y A).val) (z.height (z.MMN s x y A)/z.unit).val):=by
 have p:(((a.P3.V x).bank n).prod<|a.P3.V y).Maps
   (a.P3.V s.mu) (z.rowN s x y A) (a.kit.out.rowN s x y A):=by
  unfold Plates.rowN;refine(Portal.qg8 ?_).copair (a.P3.ev s y);exact λi=>((a.P3.br s<|A i).comp<|a.P3.ev s x).neg
 exact(((a.yz x).bank n).prod<|a.yz y).beat p.ker (a.qWN _ _ _ _ h)
open ScaleSeq
lemma qWi(q:QuoteSheet)(l:z.Quoted q)(h:MeshSaleN z n q)(e:r.L=SlackS 600000000):MeshSaleN a.win.b.out n q:=by let:=a.pages;intro j c hx hy A hA;rw[a.win.render.one,div_one];change(lE (Slack 600000000) ((a.kit.out.height<|a.kit.out.MMN c.s c.x c.y A).val)<|z.limit c);have H:=h j hx hy A hA;change z.Wide c.y at hy;have k:z.Live c.s:=(l j).1;have K:=a.qIw c.s c.x c.y A<|z.ev_surj k hy.width<|vz<|k.lt.le.trans hy.2;rw[e]at K;subst c;exact(K.shrink (ddl 600000000).2).trans H
end Ask
end
namespace wl
variable{I:Type}{b:wl}{a:b.W}(P:Palette b.Q.H I)(s:Set I){p:b.P}
lemma qpY{n:ℕ}(h:∀{c} (v:b.Q.C.Zone c),(P.pick s<|b.Q.red p v).dim*n=(b.Q.red p v).dim)(u:b.C.Zone a):((cool P).pick s<|b.red p u).dim*n=(b.red p u).dim:=by
 obtain⟨U,e⟩:=wj.exists_rep u;have r:=b.oD p e;apply((ho P s r).dim.zIh n).eq r.dim
 have A:lL (b.hot.room a):=λT=>b.hot.legal_room.map (v2 a T)
 rw[Film.montage,Sub.dim_pi _ A ((b.dye p U).yv P s).legal_still,Film.montage,Sub.dim_pi _ A (b.dye p U).legal_still,vs,<-dcy _ (vD λT _ i=>(Sub.legal_dim.map (A.map i)).app (((b.dye p U).yv P s).legal_still.map i))];congr 1;funext j;rw[Film.zD2,P.part_dim,Sub.dim,vs,<-Film.frame,b.oJ]
 split
 · subst p
   rw[sub_mul,h,h]
 ·simp
lemma qSP{X:Band b.Q.H (core a)}{x:Band b.H a}(i:(b.ruby p).Lit X x):i.gate.Matches (P.part s ⊤) ((cool P).part s ⊤):=by
 rw[i.test];let W:=P.part s (⊤ : X.obj.Sub);refine⟨i.has W, ?_⟩
 have r:b.Y3 p W.zone=(b.Y3 p X.n).yv P s⊔b.Y3 p X.d:=by
  apply dc0;intro j
  rw[b.A5<|i.has W,Film.aO,Film.qC3,b.A5 i.n.has,b.A5 i.d.has]
  split
  · subst p
    rw[sup_assoc,sup_eq_right.mpr i.d.has.1];rfl
  · let d:=(b.hot.room a j).den
    change d=P.pick s d⊔d⊔d;rw[sup_eq_right.mpr (P.pick_le ..),sup_idem]
 change wj (b.Y3 p W.zone) _;rw[r];exact(ho P s i.n.N2).sup i.d.N2
variable{X:b.Q.H.Obj}(f:b.wx p a X)
lemma k8:f.gate.Matches (P.part s ⊤) ((cool P).part s ⊤):=by rw[f.test,<-P.Ij];rw[show f.plate.image ⊤ = ⊤ from f.plate.range_eq];exact qSP P s f.lit
lemma qzJ:f.gate.Maps f.gate (P.proj s X) ((cool P).proj s f.obj):=by
 intro z;symm;rw[Palette.proj_eq,<-map_sub,<-k8 P s f,<-k8 P sᶜ f];constructor
 · have r:(P.proj s X).range=P.part s ⊤ := P.image_proj ..
   rw[<-r,<-Tune.shot_range];exact Hom.mem_range.mpr ⟨z,rfl⟩
 ·
   have r:vZ X-P.proj s X=P.proj sᶜ X:=by
    rw[sub_eq_iff_eq_add,dcJ,<-P.proj_union (disjoint_compl_right),Set.union_compl_self,P.proj_univ]
   have h:=vW b.tune.shot<|sub_eq_iff_eq_add.mp r;rw[Tune.shot_id,Tune.shot_add]at h;have R:=vW (λg:(hH _ _)=>g z) h;simp only[ddH,Hom.add_apply]at R;have e:(P.proj sᶜ X).range=P.part sᶜ ⊤ := P.image_proj ..;rw[<-e,<-Tune.shot_range,sub_eq_iff_eq_add.mpr R];exact Hom.mem_range.mpr ⟨z,rfl⟩
end wl
open Square
namespace Ask
variable{z:Plates false}{r:Scope z.toParams}(a:Ask z r)
lemma seated(h:z.Seated):a.win.b.out.Seated:=by
 intro p hp I _ _ e he;obtain⟨P,j⟩:=h p hp I e he;refine⟨wl.cool (b:=a.b) P,⟨?_,?_⟩⟩
 · intro c u i
   exact wl.qpY (b:=a.b) P {i} (λv=>j.red v i) u
 · intro s m hs hm i
   exact(wl.qzJ (b:=a.b) P {i}<|a.xm s p m).eq
    (a.P3.fly _ _ _ _ _)<|j.masks hs hm i
end EllipticRank.Low.Ask
section
open RankCircuits.NSA
section
open RankCircuits.Growth
namespace RFS.Init.Play
open Filter RankCircuits NSA Growth HX RankCircuits.Square ws Pas
variable(u:Play)(g:Gauge u.d)
def pal:HP u.z.L (HFin g.J):=hpSub hpSnd g.port
def KE5:Line u.z.L:=by refine(imB1 (aB (aB (aB pS u.z.L) g.4)<|pal u g) _).pick ?_;exact λρ i=>(ρ.2.get i).val
def AB:zMat u.z.L:=by refine(imB1 (aB (aB (aB pS u.z.L) g.J)<|pal u g) _).pick ?_;exact λR=>Wear.E R.2
def UG:zMat u.z.L:=by refine(imB1 (aB (aB (aB pS u.z.L) g.J)<|pal u g) _).pick ?_;exact λR=>Wear.F R.2
lemma zcJ:u.AB g*u.UG g=1:=by
 unfold AB UG
 (refine(w7 (aB (aB (aB (aB (aB (aB pS u.h.I) u.d.S) g.J)<|u.pal g)<|idxFin (I:=u.z.L))<|idxDec (I:=u.z.L)) _) ?_;intro K;letI:=K.1.2;letI:=K.2);exact Wear.inverse _
def rP:(Arr u.z.L<|nF Unit):=by refine(imB1 (aB pS u.z.L) _).pick ?_;exact λρ x=>()
def qP:(Arr u.z.L<|nF ℤ):=by refine(imB1 (aB (aB pS u.z.L)<|KE5 u g) _).pick ?_;exact λρ i=>Nat.cast<|ρ.2 i
def sP:(Arr (nF Unit) (Arr u.z.k.Gal u.z.k.K)):=by refine(imB1 pS _).pick ?_;exact λρ x=>Gauge.h g
private lemma lineV{Γ:Type*}{D:R4 Γ}{L:qx}{i:Γ→Type}{k:Line L}{l r:iC}{d:qw}{K:∀t,i t→ℕ}{b c:Γ→ℕ→Bool}{n:Γ→ℕ}
 (u:Val D L (a:=λ _=>Type) i)(v:Val D k (a:=λ t=>i t→ℕ) K)(w:Val D l (a:=λ _=>ℕ→Bool) b)(y:Val D r (a:=λ _=>ℕ→Bool) c)(o:Val D d (a:=λ _=>ℕ) n):
 Pin21.Rel D (∀x y,select k l x=std true→select k r y=std true→d≤k x-k y) (λt=>∀x y,b t (K t x)=true→c t (K t y)=true→n t≤K t x-K t y):=by
 have sel{f:iC}{F:Γ→ℕ→Bool}(a:Val D f (a:=λ _=>ℕ→Bool) F):Val D (select k f) (a:=λ t=>i t→Bool) (λt=>F t ∘ K t):=by
  apply dataD
  ·apply pushV
   ·apply pushV
    ·apply pushV
     ·exact emptyV
     ·exact u
    ·exact a
   ·exact v
  all_goals rfl
 refine everyV (q:=λt=>∀y,b t.1 (K t.1 t.2)=true→c t.1 (K t.1 y)=true→n t.1≤K t.1 t.2-K t.1 y) u ?_
 intro x
 refine everyV (q:=λt=>b t.1.1 (K t.1.1 t.1.2)=true→c t.1.1 (K t.1.1 t.2)=true→n t.1.1≤K t.1.1 t.1.2-K t.1.1 t.2) (prev u) ?_
 intro z
 apply impV
 ·refine eqV ?_ constV
  exact ⟨λg=>rep_ieval (u.get g.1.1) (rep_std _ Bool) ((sel w).get g.1.1) g.1.2⟩
 apply impV
 ·refine eqV ?_ constV
  exact ⟨λg=>rep_ieval (u.get g.1.1) (rep_std _ Bool) ((sel y).get g.1.1) g.2⟩
 apply leAt (prev (prev o))
 apply mapV₂ (u:=λa b:ℕ=>a-b)
 ·exact ⟨λg=>rep_ieval (u.get g.1.1) (rep_std _ ℕ) (v.get g.1.1) g.1.2⟩
 ·exact ⟨λg=>rep_ieval (u.get g.1.1) (rep_std _ ℕ) (v.get g.1.1) g.2⟩
set_option maxHeartbeats 575000 in
lemma zcG(l r:iC)(d:qw)(h:∀i j,select (u.KE5 g) l i=std true->select (u.KE5 g) r j=std true → d<=u.KE5 g i-u.KE5 g j):u.z.HasOrder (u.z.JQ (zMask (select (u.KE5 g) l)*u.UG g)) (u.z.JQ (u.AB g*zMask (select (u.KE5 g) r))) u.rP (u.qP g) d:=by
 unfold AB UG qP rP;unfold KE5 at h ⊢
 letI:R1:=prismAPI
 revert h
 refine(askAt (aB (aB (aB (aB (aB (aB (aB (aB pS u.z.L) g.J)<|u.pal g)<|idxFin (I:=u.z.L))<|idxDec (I:=u.z.L)) l) r) d) _ (d:=?_)).use ?_
 · constructor
   apply impV
   all_goals first|apply lineV|apply u.z.orderVal
   all_goals repeat' first|apply pushV|apply emptyV|apply constV|(solve|repeat' first|apply here|apply backV|rfl)|apply dataD|apply typeV|apply selfModelLand|apply modelStepLand|rfl
   all_goals exact ⟨λt=>@Finite.of_fintype _ t.1.1.1.1.2⟩
 dsimp only[askAt,imB1,im]
 rintro⟨⟨⟨⟨⟨⟨⟨⟨_,L⟩,J⟩,C⟩,f⟩,e⟩,l⟩,r⟩,d⟩ h
 dsimp +instances only[Function.comp_apply] at h ⊢
 exact @Wear.za4 J L C f e (λi=>l (C.get i).val) (λi=>r (C.get i).val) d h
lemma zcI(p:Nat.Primes)(j):u.z.k.TensorUnit (std p) (u.sP g j):=by
 unfold sP
 (refine(w7 (aB pS j) _) ?_;intro _)
 exact⟨λ _ k=>(k g.theta λv=>(g.unit p v).le).2,λσ=>g.h_unit σ p⟩
def deck(s:Stamp)(p:Nat.Primes):Deck u.z.toPlates where
 s:=lip s
 live:=u.Q0 s
 p:=std p
 has:=u.has p
 index:=u.KE5 g
 E:=u.AB g
 F:=u.UG g
 w:=1
 positive:=daS
 charge:=by
  rw[show u.z.fare (std p) (Plates.hdigit (std p) 1)=0 by
   unfold Params.fare;(refine(w7 (ad pS u.d.n) _) ?_;rintro⟨_,cap0⟩);simp[padicValNat]]
  (exact ddX _)
 undo:=by
  unfold AB UG
  (refine(w7 (aB (aB (aB (aB (aB (aB pS u.h.I) u.d.S) g.J)<|u.pal g)<|idxFin (I:=u.z.L))<|idxDec (I:=u.z.L)) _) ?_;intro K;letI:=K.1.2;letI:=K.2);simpa only[Nat.cast_one,one_smul]using Wear.undo K.1.1.2
 U:=1
 N:=u.AB g
 B:=u.UG g
 factor:=dbH _
 inverse:=by
  rw[zcJ]
  (refine(w7 (aB (aB (aB pS u.h.I) u.d.S)<|idxDec (I:=u.z.L)) _) ?_;intro K;letI:=K.2);simp
 upper:=by
  (refine(w7 (aB (aB (aB (aB pS u.h.I) u.d.S)<|idxDec (I:=u.z.L))<|u.KE5 g) _) ?_;intro K;letI:=K.1.2)
  intro i j h
  by_cases e:i=j
  ·exact e ▸ vF
  exact(h (by simp[e])).elim
 lower:=by
  unfold AB KE5
  (refine(w7 (aB (aB (aB (aB pS u.h.I) u.d.S) g.J)<|pal u g) _) ?_;intro _);exact Wear.lower _
 J:=nF Unit
 f:=u.sP g
 label:=u.rP
 k:=u.qP g
 tensor:=u.zcI g p
 order:=u.zcG g
end RFS.Init.Play
end
namespace RFS.Init.Play
open Filter RankCircuits NSA Growth HX RankCircuits.Square ws Pas Classical
variable(u:Play)(g:Gauge u.d)
set_option maxHeartbeats 420000 in
lemma zcK:u.o1 (g.G 0)= u.z.spin (u.sP g) u.rP (u.qP g)*u.z.vert (u.z.front<|u.AB g):=by
 apply u.xM;intro k;rw[u.F8,u.ko<|g.Gpure 0 k,Gauge.G];unfold Gauge.Gmat sP rP qP KE5 AB pal
 (refine(inspectHeld (hold (aB (aB (aB (aB pS u.h.I) u.d.S) g.J) g.port) u.params.finite.out) _ (d:=?_)).use ?_)
 · constructor;apply eqV
   case' k=>apply Y5
   all_goals repeat' first|apply constV|apply emptyV|apply pushV|apply heldModel|(solve|exact ⟨λt=>t.2⟩)|(solve|repeat' first|apply here|apply backV|apply heldPrev|rfl)|apply dataD|apply typeV
 rintro⟨⟨⟨⟨⟨_,I⟩,U⟩,J⟩,C⟩,v⟩
 letI:=v;letI:=vl (I×U)
 dsimp only[inspectHeld,imB1]
 letI:DecidableEq (I×U):=typeDecidableEq _
 refine Eq.trans ?_ (Wear.twist (L:=I×U) (Port.snd.sub C) (g.h k)).symm
 refine Eq.trans ?_ (Port.infM_subport Port.snd C (Gauge.rows (g.h k) J 0)).symm
 apply Matrix.ext;rintro⟨i,x⟩ ⟨j,y⟩
 by_cases h:i=j <;> by_cases e:C.put x (C.get y)=y <;> simp[Port.infM,Port.vary,Port.Fiber,Port.snd,h,e]
end RFS.Init.Play
section

namespace RFS.Init.Play
open Filter RankCircuits NSA Growth HX RankCircuits.Square ws Pas Classical
variable(u:Play)(g:Gauge u.d)
def nP(b:iC):IPred u.d.S:=by refine(im (ad (w0 u.d.5 b)<|Gauge.index g) _).pick ?_;exact λρ x=>ρ.1.2 (ρ.2 x)=true
lemma zcF(b):u.z.front (zMask<|select (u.KE5 g) b)= u.send (Op.mask<|u.nP g b):=by
 rw[u.zwj];unfold nP Gauge.index KE5 pal
 (refine(w7 (w2 u.h.I u.d.S (idxDec (I:=u.z.L)) b g.J g.port) _) ?_;intro K;letI:=K.1.1.1.2)
 simp[Matrix.diagonal_map,Port.sub,Port.snd];congr! <;> split_ifs <;> simp
 · apply if_pos;assumption
 · apply if_neg;assumption
variable(s:Stamp)(p:Nat.Primes)
lemma uz(b):(u.deck g s p).mask b=u.tint s p (u.d.lift<|Op.mask<|u.nP g b):=by change u.z.verY (lip s) (std p) .sep .sep (u.z.front<|zMask<|select (u.KE5 g) b)=_;rw[u.zcF,tint,u.zgi]
lemma qz(i):(u.deck g s p).index i=g.index (isnd i):=by
 change u.KE5 g i=_;unfold KE5 pal Gauge.index
 (refine(w7 (ad (w1 u.h.I u.d.S g.J g.port) i) _) ?_;intro _);rfl
lemma button_lane(b)(x:u.d.S):(by refine pred (ad (w0 u.d.5<|nP u g b) x) ?_;exact λR=>R.1.2 R.2) → ∃i,select (u.deck g s p).index b i=std true/\isnd i=x:=by
 change _->∃i,select (u.KE5 g) b i=std true/\isnd i=x;have h:=u.h.ne;unfold nP Gauge.index KE5 pal
 (revert h;refine(w7 (w2 u.h.I u.d.S b g.J g.port x) _) ?_;rintro⟨_,x⟩ h)
 exact λe=>⟨(Classical.choice h,x),e,rfl⟩
variable{s}{ι:Type}
def zX(A:Layer u.d s ι):Line u.z.L:=by refine(im (ad (w0 u.h.1 u.d.5)<|Layer.level A) _).pick ?_;exact λρ i=>ρ.2 i.2
lemma wQ(A:Layer u.d s ι)(i):u.zX A i=A.level (isnd i):=by unfold zX;(refine(w7 (w1 u.h.I u.d.S (Layer.level A) i) _) ?_;intro _);rfl
variable[Fintype ι]
lemma zzI(lo hi:Layer u.d s ι)(k:Slides g lo hi):
  (u.deck g s p).xR (u.zX lo) (u.zX hi)
   (u.paint s p<|u.shadow lo) (u.paint s p<|u.shadow hi) where
 slope i j:=by
  rw[u.qz,u.qz,wQ,wQ];exact k _ _
 bound i:=by rw[wQ];exact lo.bound _
 high b a h:=by
  rw[u.uz];apply le_trans _<|u.zci s p a;apply u.zcg;apply u.zxf;intro x hx;obtain⟨i,e,rfl⟩:=u.button_lane g s p b x hx;rw[<-u.wQ];exact h i e
 low b a h:=by
  refine⟨_,u.zci s p a,u.paint_free s p a,?_⟩;rw[u.uz];apply u.zcg;apply u.zxj;intro x hx;obtain⟨i,e,rfl⟩:=u.button_lane g s p b x hx;rw[<-u.wQ];exact h i e
end RFS.Init.Play
end
namespace RFS.Init.Play
open Filter RankCircuits NSA Growth HX RankCircuits.Square ws
section
variable{z:Plates true}[Pages z][HIdx z.L](t:Deck z)
omit [Pages z] [HIdx z.L]in
lemma qki(x:z.branch):x*1=1*x:=by(refine(inspectHeld (hold (ad (w0 z.k z.L) x) z.finite.out) _).use ?_;intro K;letI:=K.2;letI:=vl K.1.1.2);funext σ;simp
omit [Pages z] [HIdx z.L]in
lemma aJ(x:z.mat):x*1=1*x:=by(refine(inspectHeld (hold (ad (w0 z.k z.L) x) z.finite.out) _).use ?_;intro K;letI:=K.2;letI:=vl K.1.1.2);simp
private lemma pivot:t.Pivot t.spin 1 where
 flies:=t.fA ..
 integral:=z.ok_one.integralAt _
 cross:=by rw[z.vert_one];exact qki _
 bij:=by
  rw[Deck.vert,z.verY_one t.live t.has z.qp];exact(1:t.xh.Aut).bijective
 encode:=aJ _
 mask _:=aJ _
private abbrev mW:=t.br (t.spin*z.vert (z.front t.E))
lemma nh:mW t=(t.br t.spin).comp t.encode:=z.brY_mul t.live t.has z.qp z.qp z.qp (t.fA ..) (t.flies ..)
lemma zkw:(mW t).Injective:=by rw[nh];exact(t.qGq t.live).1.comp (t.Zr t.live z.qp).1
lemma zkx(h:ws.Wear z){lo hi V W}(k:t.xR lo hi V W):((mW t).image W).leak t.C.range<=V.leak t.C.range:=by rw[nh,vc];exact(h t _ 1 (pivot t) _ _ _ _ k).trans_eq (t.my V)
end
lemma guarded(u:Play):u.Guarded:=by
 intro s p ι _ g lo hi k
 have e:u.tint s p (g.G 0)=mW (u.deck g s p):=by
  rw[tint,F5,u.zcK];rfl
 have i:(u.tint s p<|g.G 0).Injective:=by
  rw[e];exact zkw _
 rw[eJ,eJ,<-u.zce s p (g.Ggood 0) i,e];exact zkx (u.deck g s p) (wear u.history)<|u.zzI g p lo hi k
end Play
open Filter RankCircuits NSA Growth
instance wearTheory:WearTheory where
 opening u S _ room hm b _ hC hb:=
  S.opening hm hC hb λg _ r=>S.qE6 (b.qM5 hm u.guarded) room g r
end RFS.Init
end
end OAI.NumberTheory
end
noncomputable section
open OAI.NumberTheory.RankCircuits renaming NSA.Pin21.start-> pS
open OAI.NumberTheory.RankCircuits.NSA.Pin21
namespace OAI.NumberTheory
section
open RankCircuits.NSA
namespace EllipticRank.Desk
open RankCircuits NSA Growth ScaleSeq HX Casting Square Low RankCircuits.XTR
def eZ(a:Soundstage)(p:Concert):Prop:=∃g:Dock a.finish,g.station.Seated/\(∀n,PriceN g.station.toPlates n)∧ History g.station.toTrial/\Nonempty (Album g.station p)
lemma solvent{z:Plates false}{r:Scope z.toParams}(a:Ask z r):
  a.win.b.out.Solvent where
 stock:=inferInstanceAs a.b.C.FullStock
 warm:=a.b.warm
 height:=a.b.c7
 red₂:=a.b.rich_red'
lemma Roost.Hit.packS{z:Roost}{p:Concert}[Rooted z.M](d:z.Hit p){r:Rolling z.M}{h:r.Sound}(o:Outcome (d.Md h))(w:r.SoundScan)(g:Gauges z.M)(s:o.b.out.Seated)(sale:∀n,PriceN o.b.out n)(j:∀p,Anchorage (o.qzK p)):eZ z.sound p:=
 ⟨d.dock o j,s,sale,d.history o j w g,d.album o j⟩
lemma saleS{P:Plates true}[Rooted P]{a:Rolling P}{b:Span P}{s:Scope b.sheets.toParams}(f:Ask (a.trial b).toPlates s)(hs:s.L=SlackS 600000000)(q:QuoteSheet)(N:P.Net q)(M:∀n,MeshSaleN (a.trial b).toPlates n q)(n:ℕ):PriceN f.win.b.out n:=
 haveI:=f.win.pages
 f.win.b.out.zLl hs rfl rfl f.win.render.one N (f.qWi q N.1 (M n) hs)
lemma Roost.Hit.sent{z:Roost}{p:Concert}[Rooted z.M](d:z.Hit p)(g:Gauges z.M)(s:z.M.Seated):eZ z.sound p:=by
 let a:=d.Md<|zrl z.M
 have h:d.scope.L.Pocket:=inferInstanceAs Igneous.Camp.main.G.Pocket
 exact d.packS a.win (zrm z.M) g (a.seated<|d.b.seated s) (saleS (b:=d.b) (a:=roll z.M) a rfl z.sheet z.net (λ_=>d.b.zti d.mint)) λ_=>⟨solvent a,h⟩
variable(F2:Flux.Theorem)(music:SheetMusic)
include F2 music
lemma Roost.sent(z:Roost)(h:z.piece.Premiere)(g:Gauges z.M)(s:z.M.Seated)(p:Concert):eZ z.sound p:=by have:Rooted z.M:=z.ready.watered.rooted;obtain⟨u⟩:=z.setup h;obtain⟨d⟩:=z.hit music (F2.2 _ _ z.zLy u) p;exact d.sent g s
open RFS.Init
lemma zfY(v:Roster):WY:=by
 obtain⟨r,l,h⟩:=v;refine⟨r,l,?_⟩;intro u e p;subst r
 obtain⟨z,b,m,h,g,s⟩:=h u.stage rfl (by
  (refine(w8 pS _) ?_;rintro _);exact u.invites.complex)
 have sent:eZ u.stage p:=by
  rw[<-m];obtain⟨t,k⟩:=h.souvenirs;exact Roost.sent F2 music ⟨z,b,h.toReady,t,k⟩ h g s p
 obtain⟨d,x,y,j,a⟩:=sent;exact⟨u.book d x j,rfl,y,a⟩
end EllipticRank.Desk
end
end OAI.NumberTheory
end
