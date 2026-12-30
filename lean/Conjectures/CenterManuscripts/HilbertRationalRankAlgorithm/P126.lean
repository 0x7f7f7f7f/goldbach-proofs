import Conjectures.CenterManuscripts.HilbertRationalRankAlgorithm.P121
/- SPDX-License-Identifier: Apache-2.0
Modified for this proof from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2,
CGandGameEngineLearner/goldbach-proofs@e1d01966a06688ad52742408695dc1c57c922722
and cadamcat/tate-shafarevich-finiteness-lean4@7f684fc5d47bc2c0db67b59a84d9485c237994bf.
https://www.apache.org/licenses/LICENSE-2.0 -/
noncomputable section
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA.Pin21
namespace OAI.NumberTheory.EllipticRank
namespace Casting
open OAI.NumberTheory.RankCircuits Square
open NSA Growth ScaleSeq
def zsP:=Ejbits 30 - 1
lemma zsQ:zsP+1=Ejbits 30:=by
 have:1<=Ejbits 30:=by
  apply (hnatCast_le (α:=ℝ)).mp
  rw [hnatCast_one]
  exact (show (1:(fixed ℝ))<=Ejbits 30 from
   ((logQ_large 510000000).2.1.le_one (logQ_large _).1).trans
    ((Qbits_cmp 510000000).1.trans (Ejbits_trigger 30).2.1))
 unfold zsP;(revert this;refine (ask (ad start (Ejbits 30)) _).use ?_;rintro ⟨_,cap0⟩ this)
 exact Nat.sub_add_cancel this
variable [Spectrum.WAPI]
def qaC (P:Hy Program->Prop):Prop :=
 ∀ s:Hy Scenery,Premises s →
  ∃ q:Hy Program,(by refine (im (ad start q) _).pick ?_;exact (λρ=>ρ.2.toScenery))=s/\(by refine (im (ad start q) _).pick ?_;exact (λρ=>ρ.2.bits))=zsP/\P q
end Casting
namespace Casting
open OAI.NumberTheory.RankCircuits Square
namespace Placard
def set (b ε:ℝ):=Set.Icc ⌊-b/ε⌋ ⌊b/ε⌋
instance (b ε:ℝ):Finite (set b ε):=by unfold set;infer_instance
variable {b ε x y:ℝ}
def box (e:0<ε) (h : |x| <= b):set b ε :=
 ⟨⌊x/ε⌋, Int.floor_mono (by gcongr;exact (abs_le.mp h).1),
  Int.floor_mono (by gcongr;exact (abs_le.mp h).2)⟩
lemma approx {bx : |x| <= b} {by_ : |y| <= b} {e:0<ε}
  (h:box e bx=box e by_):x<=y+ε:=by
 rw [← div_le_div_iff_of_pos_right e,add_div,div_self e.ne']
 apply (Int.lt_floor_add_one _).le.trans
 rw [show ⌊x/ε⌋ = ⌊y/ε⌋ from congrArg Subtype.val h]
 gcongr
 exact Int.floor_le _
variable (z:Scenery)
abbrev R:=set ((z.n:ℝ)^2) z.tix
abbrev Lot:={a:z.Col | commonPrice a<(z.n:ℝ)^2}
instance:Finite (Lot z) :=
 (baskets ..).to_subtype
abbrev Code:=(z.Lane->R z)×(R z×R z)×(R z×R z) ×
 (z.Pad->Lot z)×Fin (z.n^2+1)
structure Bid where
 f:Flyer z
 bound:f.Box
 i:z.Item
 print:f.Print i.sku 0
 e : |i.e| <= (z.n:ℝ)^2
 h : |i.h| <= (z.n:ℝ)^2
variable {z}
def code (x:Bid z):Code z :=
 (λa=>box z.tix_pos (x.bound.width a),
  (box z.tix_pos x.bound.a,box z.tix_pos x.bound.b),
  (box z.tix_pos x.e,box z.tix_pos x.h),
  λj=>⟨x.f.A j,x.bound.price j⟩,
  ⟨x.f.s.m z.n,Nat.lt_succ_of_le (by exact_mod_cast x.bound.order)⟩)
lemma cover {x y:Bid z} (h:code y=code x) :
  x.f.Print y.i.sku z.tix/\x.i.e<=y.i.e+z.tix/\y.i.h<=x.i.h+z.tix:=by
 simp only [code,Prod.mk.injEq,Fin.mk.injEq] at h
 obtain ⟨w,⟨a,b⟩,⟨en,ht⟩,cols,m⟩:=h
 refine ⟨⟨λi => ?_,?_⟩,approx en.symm,approx ht⟩
 · exact ((y.print.width i).trans_eq (add_zero _)).trans (approx (congrFun w i))
 obtain ⟨d,s,ok,u,l,stripes⟩:=y.print.tag
 rw [← m, <- show y.f.A=x.f.A from
  funext λj=>congrArg Subtype.val (congrFun cols j)]
 refine ⟨d,s,ok,?_,?_,stripes⟩
 · exact (u.trans_eq (add_zero _)).trans (approx a)
 · linarith [approx b.symm]
def zjG (z:Scenery) (b:ℕ):Program where
 toScenery:=z
 bits:=b
 U:=Set.range (@code z)
 item c:=c.property.choose.i
lemma works (z:Scenery) (b:ℕ):(zjG z b).qcy:=by
 intro f h i pf e t
 let x:Bid z:=⟨f,h,i,pf,e,t⟩
 let c:Set.range (@code z):=⟨code x,x,rfl⟩
 exact ⟨c,cover (x:=x) c.property.choose_spec⟩
end Placard
open NSA
lemma qnF [Spectrum.WAPI] :
  qaC (λz=>(pred (ad start z) (λρ=>Program.qcy ρ.2))):=by
 intro z _
 (refine (ask (ad (ad start z) zsP) _).use ?_;rintro ⟨⟨_,z⟩,b⟩)
 exact ⟨Placard.zjG z b,rfl,rfl,Placard.works z b⟩
end OAI.NumberTheory.EllipticRank.Casting
end
end
noncomputable section
open OAI.NumberTheory.RankCircuits renaming Growth.AlmostEq-> eG,Growth.AlmostLE-> lE,NSA.IsInternal-> iN,NSA.Legal-> lL,NSA.Obj-> oI,NSA.Pin21.adB1-> aB,NSA.Pin21.askWire-> aW,NSA.Pin21.extend-> pT,NSA.Pin21.prev-> pR,NSA.Pin21.start-> pS,NSA.Scale-> sC,NSA.fixed-> nF,HX.Knobs.id-> q2,NSA.Arr-> Z7,NSA.Pin21.Context-> Z8
namespace OAI.NumberTheory.EllipticRank.Forge
open FQ Gems RankCircuits NSA Pin21 Growth Flow Press Engine HX.Knobs
section
variable{z:Input}
section
variable{a b:z.sig.Wire}
open HX
section
variable{I P:qx}{c:z.sig.Wire}
namespace Runs
variable{f:P->(I->(C z).Zone c)->(C z).Zone a}
open NSA.ShelfModel NSA.Transfer
private lemma on{s:Stamp a}{d U}(t:Stamp a)(h:t.Calls d U)(e:s=t):s.Calls d U:=e.symm ▸ h
lemma pair(h:Runs f){g:P->(I->(C z).Zone c)->(C z).Zone b}(j:Runs g):Runs (λp x=>(f p x).prod<|g p x):=by
 obtain⟨m,n,k,r,q,h⟩:=h;obtain⟨u,v,s,w,y,j⟩:=j
 refine⟨max m u,max n v+1,opack λp=>opack λt=>Stamp.pair (k p t)<|s p t,⟨r.1.trans (q8 ..),r.2.maxLeft w.2⟩,⟨dco (q.1.trans (q8 ..)) q3,(q.2.maxLeft y.2).add<|dbo 1⟩,λp t d x l calls=>?_⟩;rw[<-ddv];refine on (Stamp.pair (k p t)<|s p t) ?_ ?_
 · obtain⟨a,b⟩:=max_le_iff.mp l
   exact((h p t d x a calls).mono<|qa vF<|q8 n v).pair
    ((j p t d x b calls).mono<|qa vF<|dbO n v)
 ·exact Q1d k s p t
lemma image(h:Runs f)(r:z.sig.Arr a b):Runs (λp x=>(f p x).image r):=by
 obtain⟨m,n,k,s,j,h⟩:=h
 refine⟨m,n+1,opack λp=>opack λt=>Stamp.map (k p t) r,s,⟨dco j.1 q3,j.2.add<|dbo 1⟩,λp t d x l hc=>?_⟩;rw[<-ddv];refine on (Stamp.map (k p t) r) ?_ ?_
 ·exact(h p t d x l hc).map r
 ·exact (Q0d k r p t).1
lemma ker(h:Runs f)(r:z.sig.Arr a b):Runs (λp x=>(f p x).ker r):=by
 obtain⟨m,n,k,s,j,h⟩:=h
 refine⟨m,n+1,opack λp=>opack λt=>Stamp.ker (k p t) r,s,⟨dco j.1 q3,j.2.add<|dbo 1⟩,λp t d x l hc=>?_⟩;rw[<-ddv];refine on (Stamp.ker (k p t) r) ?_ ?_
 ·exact(h p t d x l hc).ker r
 ·exact (Q0d k r p t).2
lemma sup(h:Runs f){g:P->(I->(C z).Zone c)->(C z).Zone a}(k:Runs g):Runs (λp x=>f p x⊔g p x):=(h.pair k).image<|add a
lemma inf(h:Runs f){g:P->(I->(C z).Zone c)->(C z).Zone a}(k:Runs g):Runs (λp x=>f p x⊓g p x):=((h.pair k).ker<|sub a).image<|fst a a
universe u v
lemma YY1{Γ:Type*}(D:Z8 Γ){X:oI.{u}}{Y:oI.{v}}(f:X->Y)(a:Image D X)(b:Image D Y)
   (p:∃l:∀i:Sigma a.ty,b.ty i.1,∀x,Val (extend D x a.val) (f x) (a:=λi=> b.ty i.1) l):iN f:=by
 obtain⟨l,e⟩:=p;have k:=packWire a.val b.val e;refine⟨opack f,funext λi=>?_⟩
 have t:Val (extend D i a.val) (ieval (opack f) i) (a:=λu=>b.ty u.1) l:=⟨λg=>db2 (a.val.get g.1) (b.val.get g.1) (k.get g.1) g.2⟩;exact Claim.use (C:=extend D i a.val) ⟨_,eqV (e i) t⟩ λ _=>rfl
lemma Q1a(b:z.sig.Wire):iN (λx:qhJ b=>Batch.press (a:=b) x):=by
 let d:=pT (extend pS z.f vM) b.val<|vC<|w3 here;let e:=extend d (Batch.pad b)<|vC<|w4 vI here;let r:=extend e (q2 b)<|vC<|v0 (w4 vJ vI) vI;refine YY1 r _ (a:=⟨_,vC<|w4 qh3 vJ⟩) (b:=⟨_,vC<|w4 qh3 vJ⟩) (p:=?_);refine' ⟨_,_⟩;rotate_left;intro x;apply vL;(iterate 4 apply v0);apply v3;exact qh4;exact qh3;exact qh3;apply vL;(iterate 5 apply v0);apply v3;exact qh4;exact qh3;exact qh3;exact vI;apply vL;(iterate 5 apply v0);apply v3;exact qh4;exact qh3;exact qh3;exact here
 all_goals first|exact vJ|rfl
lemma Q14(b:z.sig.Wire)(I:qx):iN (λv:Z7 I (Batch.iR z)=>Batch.gather v<|Batch.pad b):=by
 let d:=pT (pT (extend pS z.f vM) b.val<|vC<|w3 here) I vM;let e:=extend d (Batch.pad b)<|vC<|w4 vJ vI;refine YY1 e _ (a:=⟨_,vC<|w4 vI<|vC<|w3 qh3⟩) (b:=⟨_,vC<|w4 qh3 vJ⟩) (p:=?_)
 classical
 refine⟨λt=>if h:Finite t.1.1.2 then letI:= @vl t.1.1.2 h;Batch.Ze t.1.2 (Bundle.pi λi=>(t.2 i).2) else t.1.2,?_⟩;intro x;apply vL;(iterate 5 apply v0);apply v3;exact qh4;exact qh3;exact vJ;exact here;exact vI
 all_goals rfl
lemma Q19(b:z.sig.Wire)(I:qx):iN (λv:Z7 I (Batch.iR z)=>(Batch.gather v<|Batch.pad b).press):=(Q1a b).comp<|Q14 b I
lemma Q1b{Γ:Type*}{D:Z8 Γ}{X:oI.{1}}{Y:qx}{A:Γ->Type 1}{B:Γ->Type}(a:Val D X A)(b:Val D Y B){f:Z7 X Y}{x:X}{F:∀i,A i->B i}{u:∀i,A i}(h:Val D f (a:=λi=>A i->B i) F)(k:Val D x (a:=A) u):Val D (ieval f x) (a:=B) (λi=>F i<|u i):=⟨λg=>db2 (a.get g) (b.get g) (h.get g)<|k.get g⟩
lemma Q1O{T J:qx}(k:Z7 (ProdObj P J) (Z7 T<|stamps a))(r:Z7 (Z7 J<|Batch.iR z) (stamps b))(p:P)(t:T):opack (λp=>opack λt=>r (opack λi=>(Stamp.batch (a:=a)<|k (ipair p i) t).wrap)) p t = r (opack λi=>(Stamp.batch (a:=a)<|k (ipair p i) t).wrap):=by
 let u:=pT (pT (pT (Batch.ub a b) P vM) J vM) T vM;let w:=extend u k<|f2 (vC<|w4 vJ vI)<|f2 here<|vC<|w4 qh5 qh4;let e:=extend w r<|vC<|w4 (vC<|w4 vJ<|vC<|w3 qh6)<|vC<|w4 qh6 qh4
 refine' f3 (D:=e) (X:=P) (Y:=T) (Z:=stamps b)
   (f:=λ(p:P) (t:T)=>r (opack λi=>(Stamp.batch (a:=a)<|k (ipair p i) t).wrap)) qh4 vJ (vC<|w4 (pR qh6) qh5) _ p t
 rotate_left
 · intro i j
   let L:=pT (extend e i qh4) j qh3
   refine' Q1b (D:=L) (f:=r) (X:=Z7 J<|Batch.iR z) (Y:=stamps b)
     (x:=opack λy=>(Stamp.batch (a:=a)<|k (ipair i y) j).wrap)
     (vC<|w4 qh5<|vC<|w3<|pR<|pR<|pR qh6) (vC<|w4 (pR<|pR<|pR qh6)<|pR qh6) vJ _
   rotate_left
   · refine' packWire (C:=L) (I:=J) (J:=Batch.iR z) qh5 (vC<|w3<|pR<|pR<|pR qh6) _
     intro y;let R:=extend L y qh5;apply vL;(iterate 3 apply v0);apply v3;exact(pR<|pR<|pR<|pR qh6);exact(pR<|pR<|pR qh6);apply vL;(iterate 3 apply v0);apply v3;exact(pR<|pR<|pR<|pR qh6);exact(pR<|pR<|pR qh6);have M:Val R (stamps a) _:=vC<|w4 (pR<|pR<|pR<|pR qh6)<|pR<|pR<|pR qh6;have V:Val R (ProdObj P J) _:=vC<|w4 (pR qh6) qh6;have U:Val R (ipair i y) (a:=_) _:=wi<|v0 (v0 (w4 (pR qh6) qh6) vJ) here;have K:=f1 (D:=R) (X:=ProdObj P J) (Y:=Z7 T<|stamps a) (f:=k) (x:=ipair i y) V (f2 qh5 M) qh4 U;exact f1 (D:=R) (X:=T) (Y:=stamps a) (f:=k<|ipair i y) (x:=j) qh5 M K vI
     all_goals rfl
set_option maxHeartbeats 290000 in
lemma Q1c{T J:qx}[wc z.G J](k:Z7 (ProdObj P J) (Z7 T<|stamps a))(p:P)(t:T):opack (λp=>opack λt=>Stamp.many (w:=λ _:J=>a) λj=>k (ipair p j) t) p t = Stamp.many (w:=λ _:J=>a) (λj=>k (ipair p j) t):=by let B:=pi λ _:J=>a;let G:=λv:Z7 J (Batch.iR z)=>(Batch.gather v<|Batch.pad B).press;obtain⟨r,h⟩:iN G:=Q19 B J;let f:=λi j=>opack λy=>(Stamp.batch (a:=a)<|k (ipair i y) j).wrap;change opack (λi=>opack λj=>G<|f i j) p t=G (f p t);rw[h];exact Q1O k r p t
lemma many{J:qx}[wc z.G J](g:P->J->(I->(C z).Zone c)->(C z).Zone a)(h:Runs (P:=ProdObj P J) (λp=>g (ifst p)<|isnd p)):Runs (λp x=>Zone.pi λi=>g p i x):=by
 obtain⟨m,n,k,r,j,h⟩:=h
 refine⟨m,n+1,opack λp=>opack λt=>Stamp.many (w:=λ _:J=>a) λi=>k (ipair p i) t,r,⟨dco j.1 q3,j.2.add<|dbo 1⟩,λp t d x l hc=>?_⟩;rw[<-ddv]
 refine on _ (Stamp.Tv (w:=λ _:J=>a) (U:=λi=>g p i x) (s:=λi=>k (ipair p i) t) (by(linarith only[j.left,r.left,l])) (λi=>?_) (vD λQ _ _=>v2 a Q) (vD λQ _ i=>((wb (legal_ieval.M<|v2 (Z7 I<|stamps c) Q)<|stamps a).A<|(vf k).map<|(legal_ipair.M<|wR p).A i).A<|wR t)) ?_
 ·simpa using! h (ipair p i) t d x l hc
 ·exact Q1c k p t
variable[Testable P]
lemma read{r:P->I}(j:lL r):Runs (λp (x:I->(C z).Zone c)=>x<|r p):=by let s:=opack r;refine⟨0,0,opack λp=>opack λt=>t<|s p,⟨vF,Grow.zero _⟩,⟨vF,Grow.zero _⟩,λp t d x _ h=>?_⟩;rw[add_zero];refine on _ (h<|r p) ?_;exact(Q1e s p t).trans (vW (λi=>t i)<|opack_apply j p)
lemma const{u:P->(C z).Zone a}(hu:lL u):Runs (λp (_:I->(C z).Zone c)=>u p):=by
 obtain⟨n,s,j,h⟩:=Stamp.present (z:=z) (P:=P) (a:=λ _=>a) (U:=u) (vD λQ _ _=>v2 a Q) hu;let r:=opack s
 refine⟨_,0,opack λp=>opack λ _=>r p,?_,⟨vF,Grow.zero _⟩,λp t d x l _=>on _ ((h p).mono (by rw[add_zero];exact l)) ?_⟩
 ·exact⟨vj (q3.trans z.age_size.1) (KQ n).1,(KQ n).2.rightOne z.A⟩
 ·exact(u8 r p t).trans (opack_apply j p)
end Runs
end
namespace Runs
variable{I P:qx}{V:(C z).Obj}
set_option maxHeartbeats 510000 in
lemma compile[tp:Testable P]{f:P->(I->V.Sub)->V.Sub}(h:HX.Obj.Schematic f):Runs (λp x=>(f p λi=>V.hull<|x i).zone):=by
 induction h generalizing tp with
 | read h=>
   exact((read h).inf<|const (u:=λ _=>V.num) (vD λQ _ _=>v2 V.num Q)).sup
     (const (u:=λ _=>V.den) (vD λQ _ _=>v2 V.den Q))
 | const h=>exact const (vD λQ _ k=>(HX.Obj.Sub.legal_zone.map<|wR V).A<|h.M k)
 | inf _ _ a b=>exact a.inf b
 | sup _ _ a b=>exact a.sup b
 | @join P J _ f h ih=>
   haveI:Testable J:=dby z.G J
   have lf:=h.legal
   refine output (((many (λp i x=>(f p i λj=>V.hull<|x j).zone) ih).image<|codiag J V.wire).sup<|const (u:=λ _=>V.den) (vD λQ _ _=>v2 V.den Q)) ?_;intro p x hx
   have k:lL (λi=>f p i λj=>V.hull<|x j):=by
     let g:=λy:(ProdObj P J)=>f (ifst y)<|isnd y;have:lL g:=lf
     have:lL (λi=>g (ipair p i) λj=>V.hull<|x j):=vD λQ _ k=>(this.map<|(legal_ipair.M<|wR p).A k).app
         (vB λR _ _ l=>(HX.Obj.legal_hull.map<|wR V).A<|hx.M l)
     simpa[g]using this
   beta_reduce
   rw[HX.Obj.Sub.join_eq k,Hom.codiag,ddd,HX.Obj.Sub.zone_pi]
   ·exact vD λQ _ _=>v2 V Q
   ·exact k
lemma zJB(N:qw){T:oI}(k:(Arr (((ProdObj (HFin (N+1)) I))) ((Arr (((Arr I T))) T))))(s:(Arr I T)):∃t:(Arr qw ((Arr I T))),t 0=s ∧ ∀(n:HFin (N+1)),hval n<N->∀i,t (hval n+1) i=k (ipair n i) (t<|hval n):=by
 (refine(w7 (aB (aB (aB (aB (aB pS I) T) s) N) k) _) ?_;rintro⟨⟨⟨⟨K,T⟩,s⟩,N⟩,k⟩)
 refine⟨Nat.rec s λn t=>if h:n<N+1 then λi=>k (⟨n,h⟩,i) t else t,rfl,?_⟩;intro n _ i
 have l(t:K.2->T):(if h:n.val<N+1 then λj=>k (⟨n,h⟩,j) t else t) i = k (n,i) t:=by rw[dite_eq_left n.isLt]
 exact l<|@Nat.rec (λ _=>K.2->T) s _ n.val
private lemma hull_eq(W:V.Sub):V.hull W.zone=W:=by
 apply HX.Obj.Sub.zone_injective
 exact Eq.trans (vW (· ⊔ V.den)<|inf_eq_left.mpr W.hi)<|sup_eq_left.mpr W.lo
private def cap(N:qw)(c k:qt)(t:qw):qt:=c+(min t N:qw)*k
lemma Q1I(N:qw)(S:IPred qw)(h:(0:qw)∈S)(g:∀n:qw,n<N->n∈S->n+1∈S):∀n:qw,n<=N->n∈S:=by
 revert h g;refine(w7 (aB (aB pS N) S) _) ?_;rintro _ b r n hn
 induction n with
 | zero=>exact b
 | succ n ih=>exact r n hn<|ih<|Nat.le_of_lt hn
def Q0P(N:qw)(s:IPred (HFin (N+1))):IPred qw:=by refine(imB1 (aB (aB pS N) s) _).pick ?_;exact λt n=>∃i:Fin (t.1.2+1),i.val=n/\t.2 i
private lemma tK(N:qw)(s:IPred (HFin (N+1)))(n:qw)(l:n<=N):∃i:HFin (N+1),hval i=n/\(n∈Q0P N s↔i∈s):=by revert l;refine(w7 (aB (aB (aB pS N) s) n) _) ?_;rintro⟨⟨_,s⟩,n⟩ l;refine⟨⟨n,Nat.lt_succ_of_le l⟩,rfl,?_,λh=>⟨_,rfl,h⟩⟩;rintro⟨i,j,h⟩;exact Eq.mp (vW s (show i=⟨n,Nat.lt_succ_of_le l⟩ from Fin.ext j)) h
set_option maxHeartbeats 390000 in
private lemma u6(N:qw)[Testable<|HFin (N+1)]{P:qw->Prop}(t:lL P)(h:P 0)(g:∀n,n<N->P n->P (n+1)):∀n,n<=N->P n:=by
 let s:=ppred λi:HFin (N+1)=>P<|hval i
 have e(i:HFin (N+1)):i∈s↔P (hval i):=mem_ppred (A:=HFin (N+1)) (p:=λj=>P<|hval j) (vD λ _ _ u=>t.M<|legal_hval.M u) i
 have r(n:qw) (l:n<=N):n∈Q0P N s↔P n:=by
  obtain⟨i,k,w⟩:=tK N s n l;exact w.trans<|(e i).trans<|iff_of_eq<|vW P k
 intro n hn;apply(r n hn).mp;apply Q1I N (Q0P N s) _ _ n hn
 ·refine(r 0 ?_).mpr h;refine(w7 (aB pS N) _) ?_;rintro⟨_,N⟩;exact Nat.zero_le _
 intro m hm v;refine(r (m+1) ?_).mpr (g m hm<|(r m hm.le).mp v);revert hm;refine(w7 (aB (aB pS N) m) _) ?_;rintro⟨⟨_,N⟩,m⟩ hm;exact hm
end Runs
open Runs
set_option maxHeartbeats 410000 in
lemma idc(V:(C z).Obj)(N:qw)(lt:(Grow 2 ((N:qt)) z.A)):V.IDC N:=by
 intro I tp x hx f hf;have F:=z.age_size
 have K:z.G.Mod z.A:=z.j_size.2.2.2.2.of_between (q3.trans F.1)
  (((F.2.lt_of_mod (dbo z.A) z.j_size.2.1).le.trans z.j_size.2.2.1).trans z.j_size.2.2.2.1)
 have:wc z.G (HFin (N+1)):=⟨by(refine(w7 (aB pS N) _) ?_;rintro⟨_,N⟩);infer_instance,by rw[show(hcard (HFin (N+1)):qt)=(N:qt)+1 from by(refine(w7 (aB pS N) _) ?_;rintro⟨_,N⟩);simp];exact((lt.change<|qb _).trans K).add z.G.mod_one⟩
 have a:HX.Obj.Schematic (λp:(ProdObj (HFin (N+1)) I)=>f (hval<|ifst p)<|isnd p):=by
  simpa using hf.reindex (a:= λp=>ipair (hval<|ifst p)<|isnd p) (vD λ _ _ k=>(legal_ipair.M<|legal_hval.M<|legal_ifst.M k).A<|legal_isnd.M k)
 have:=dby z.G<|HFin (N+1)
 obtain⟨m,k,r,Y,B,Z⟩:=compile a
 obtain⟨M,s,hs,y⟩:=Stamp.present (P:=I) (a:=λ _=>V.wire) (U:=λi=>(x i).zone) (vD λQ _ _=>v2 V.wire Q)
  (vD λQ _ k=>(HX.Obj.Sub.legal_zone.map<|wR V).A<|hx.M k)
 obtain⟨t,z0,T⟩:=zJB N r<|opack s;let c:=max m (z.A*M);let d:=cap N c k
 have l(n):m<=d n/\(Grow 2 (d n) z.A):=by
  unfold d cap c;have L:0<=(min n N:qw)/\((min n N:qw):qt)<=(N:qt):=by(refine(w7 (aB (aB pS n) N) _) ?_;rintro⟨⟨_,n⟩,N⟩);simp
  have:0<=((min n N:qw):qt):=by(refine(w7 (aB (aB pS n) N) _) ?_;rintro⟨⟨_,n⟩,N⟩);positivity
  exact⟨(q8 _ _).trans<|daL<|vj this B.1,(Y.2.maxLeft<|(KQ M).2.rightOne z.A).add<|((B.2.rightOne _).trans<|q4 this L.2).trans lt⟩
 have init(i):Stamp.Calls (t 0 i) (d 0) (x i).zone:=by
  rw[z0,opack_apply hs,show d 0=c from by unfold d;generalize c=v;(refine(w7 (aB (aB (aB pS v) N) k) _) ?_;rintro⟨⟨⟨_,v⟩,N⟩,k⟩);simp]
  exact(y i).mono (dbO ..)
 have E(n i):=(Stamp.Rq (Y.1.trans (l n).1)<|t n i).ready (l n).2;let U:=λn i=>(Stamp.cB (d n)<|t n i).batch.zone<|E n i;let w:=λn i=>V.hull<|U n i
 have calls{n i} (h:Stamp.Valid (d n) (t n i)):Stamp.Calls (t n i) (d n) (U n i):=⟨h.ready (l n).2,h.2,by simp[U,Stamp.cB,h]⟩
 have qep{n i} {W:V.Sub} (h:Stamp.Calls (t n i) (d n) W.zone):w n i=W:=(vW V.hull<|(calls h.valid).eq.symm.trans h.eq).trans<|hull_eq W
 have R(n) (hn:n<N) (h:∀i,Stamp.Valid (d n)<|t n i) (i):Stamp.Calls (t (n+1) i) (d (n+1)) (f n i<|w n).zone:=by
  have:d (n+1)=d n+k:=by
    unfold d;generalize c=v;(revert hn;refine(w7 (aB (aB (aB (aB pS n) N) v) k) _) ?_;rintro⟨⟨⟨⟨_,n⟩,N⟩,v⟩,k⟩ hn);rw[min_eq_left hn,min_eq_left hn.le,Nat.cast_succ];ring
  rw[this]
  obtain⟨j,rfl⟩:∃j:HFin (N+1),n=hval j:=by
    (revert hn;refine(w7 (aB (aB pS n) N) _) ?_;rintro⟨⟨_,n⟩,N⟩ hn);exact⟨⟨_,Nat.lt_succ_of_lt hn⟩,rfl⟩
  rw[T j hn]
  simpa only[ifst_ipair,isnd_ipair]using!
    Z (ipair j i) (t<|hval j) _ (U<|hval j) (l _).1 λi=>calls<|h i
 have X:lL (λn=>λi=>Stamp.Valid (d n)<|t n i):=by
  refine vD λD n hn=>vB λJ r i u=>?_;have g:=hn.R r;have a:=v2 V.wire J
  have s:=((wb (legal_ieval.M<|wR I)<|stamps V.wire).A<|(vf t).map g).A u;have q:=(Stamp.cD.map a).A s;have e:=(Stamp.gf.map a).A s
  have ld:Plot (λj=>d<|n<|r j):=dbu (· + ·) (v2 c J) (dbu (· * ·)
     (dbk (λi:ℕ=>(i:ℝ))<|dbu min g<|v2 N J)<|v2 k J)
  have v:=legal_truth.M<|dbu (λx y:ℝ=>x<=y) e ld;exact(legal_and.M q).A v
 have valid:=u6 N (P:=λn=>∀i,Stamp.Valid (d n)<|t n i)
  (vD λQ _ h=>plot_internal_forall (v2 I Q)<|X.M h)
  (λi=>(init i).valid) λn hn h i=>(R n hn h i).valid
 have lw:lL w:=by
  classical
  refine vD λ _ n hn=>vB λJ r i u=>?_;have g:=hn.R r;have a:=v2 V.wire J
  have s:=((wb (legal_ieval.M<|wR I)<|stamps V.wire).A<|(vf t).map g).A u;have e:Plot (λj=>Stamp.Valid (d<|n<|r j)<|t (n<|r j)<|i j):=(X.M g).A u
  have b:Plot (λj=>Stamp.cB (d<|n<|r j)<|t (n<|r j)<|i j):=plot_ite e s<|Stamp.legal_pad.map a;have y:=(Stamp.t4.map a).A b
  have o:Plot (λj=>U (n (r j)) (i j)):=((Batch.legal_zone (z:=z) J).A a).A y |>.app
    (vd λj=>E (n<|r j)<|i j)
  exact(HX.Obj.legal_hull.map<|wR V).A o
 exact⟨w,lw,funext λi=>qep<|init i,λn h i=>qep<|R n h (valid _ h.le) i⟩
end
end
end OAI.NumberTheory.EllipticRank.Forge
namespace OAI.NumberTheory.EllipticRank.Forge
open FQ Gems RankCircuits NSA Pin21 Growth Flow Press Engine HX.Knobs
section
open OAI.NumberTheory.RankCircuits.NSA
variable{z:Input}{I:oI}{a b:I->z.sig.Wire}
def KY1(a:I->z.sig.Wire):=iN (λi=>(a i).val)
universe u v
open NSA.Transfer NSA.ShelfModel
lemma Q00{Γ:Type*}{D:Z8 Γ}{X:NSA.Obj.{u}}{A:X->NSA.Obj.{v}}{F:Γ->Type u}{T:Sigma F->Type v}(h:Val D X F)(e:∀x,Val (pT D x h) (A x) (a:=λ _=>Type v) T):Val D (ISections A) (λi=>∀x:F i,T ⟨i,x⟩):=⟨λw=>rep_darr (h.get w)<|(packWire h (show Val D (nF<|Type v) (λ _=>Type v) from vM) e).get w⟩
lemma Q05{Γ:Type*}{D:Z8 Γ}{X:NSA.Obj.{u}}{A:X->NSA.Obj.{v}}{F:Γ->Type u}{T:∀t,F t->Type v}{f: ISections A}{d:iN A}{k:∀t,∀i:F t,T t i}{h:Val D X F}{i:X}(e:∀x,Val (pT D x h) (A x) (a:=λ _=> Type v) (λt=>T t.1 t.2))(r:Val D f (a:=λt=>∀x:F t,T t x) k){b:Sigma F->Type v}{g:∀t,b t}(q:(λt:Sigma F=>T t.1 t.2)=b)(u:HEq (λt:Sigma F=>k t.1 t.2) g):Val (pT D i h) (d.sec f i) g:=by subst b;obtain rfl:=eq_of_heq u;apply ba;have j:=packWire h (show Val D (nF<|Type v) (λ _=>Type v) from vM) e;exact⟨λw=> rep_deval (h.get w.1) (j.get w.1) (r.get w.1) w.2⟩
abbrev wLC{Γ:Type*}(D:Z8 Γ){X:NSA.Obj.{u}}(x:X)(a:Image D X:=by
      constructor
      repeat' first
        |exact here|exact vI|exact vJ|exact qh3|exact qh4|exact qh5|exact qh6
        |apply v3|apply v0|apply vM
        |apply ba|apply Q00 (h:=vJ)|apply Q00 (h:=qh3)|apply Q00 (h:=qh4)|apply Q00 (h:=qh5)|apply packInterD|apply vC|apply vL|apply mapV|apply mapV₂
        | (intro;apply vC)|rfl
      all_goals try solve | repeat' first|apply here|apply hereD|apply dea|rfl
      all_goals try rfl):=pT D x a.val
lemma YY0{Γ:Type*}(D:Z8 Γ){X:NSA.Obj.{u}}{Y:NSA.Obj.{v}}(f:X->Y)(a:Image D X:=by exact qI6 _ _)(b:Image D Y:=by exact qI6 _ _)
    (p:∃l:∀i:Sigma a.ty,b.ty i.1,∀x,Val (pT D x a.val) (f x) (a:=λi=> b.ty i.1) l:=by
      refine' ⟨_,_⟩;rotate_left;intro x
      repeat' first
        |exact here|exact vI|exact vJ|exact qh3|exact qh4|exact qh5|exact qh6
        |apply v3|apply v0|apply vM
        |apply ba|apply Q00 (h:=vJ)|apply Q00 (h:=qh3)|apply Q00 (h:=qh4)|apply Q00 (h:=qh5)|apply packInterD|apply vC|apply vL|apply mapV|apply mapV₂
        | (intro;apply vC)|rfl
      all_goals try solve | repeat' first|apply here|apply hereD|apply dea|rfl
      all_goals try (dsimp +instances only[qI6,wLC,Sigma.casesOn];rfl)
      all_goals try rfl
      all_goals exact vT):iN f:=Runs.YY1 D f a b p
lemma KY1.pack(ha:KY1 a):∃(w:Arr I z.shapes) (h:∀i,z.G.Mod<|z.vol<|w i),a=(λi=>⟨w i,h i⟩):=by
 obtain⟨w,e⟩:=ha
 exact⟨w,λi=>congrFun e i ▸ (a i).property,
  funext λi=>Subtype.ext<|congrFun e i⟩
lemma KG6[Testable I](ha:lL a):KY1 a :=(show lL (λi=>(a i).val) from vD λ _ _ k=>plot_val<|ha.map k).internal
lemma KY1.legal(ha:KY1 a):lL a:=vD λ _ _ h=>(plot_internal _).mpr<|ha.comp h.internal
lemma KY1.pull(ha:KY1 a){J:oI}{g:J->I}(hg:iN g):KY1 (λj=>a<|g j):=IsInternal.comp ha hg
lemma KY1.prod(ha:KY1 a)(hb:KY1 b):KY1 (λi=>prod (a i)<|b i):=by
 obtain⟨h,_,rfl⟩:=ha.pack;obtain⟨j,_,rfl⟩:=hb.pack;unfold KY1
 (exact YY0 (wLC (wLC (wLC (wLC pS I) z.f) h) j) _)
structure Wide(E:∀i,Plan<|a i):Prop where
 g:iN (λi=>(E i).g)
 x:Boxed (λi=>(E i).x)
variable{E:∀i,Plan (a i)}{F:∀i,Plan (b i)}
lemma Bh[Testable I](ha:lL a)(h:lL E):Wide E :=⟨Legal.internal (vD λ _ _ k=>(h.map k).1),Legal.isBoxed (vD λ _ _ k=>(h.map k).2)⟩
namespace Wide
lemma pull(h:Wide E){J:oI}{g:J->I}(hg:iN g):Wide (λj=>E<|g j):=⟨h.g.comp hg,h.x.pull hg⟩
lemma unwrap(h:Wide E):∃(g:Arr I<|HFinset<|claims<|abc z) (x:ISections (λi=>exprs<|socket<|a i)) (d:iN (λi=>exprs<|socket<|a i)) (u:∀i,(stock z).Ok<|g i) (v:∀i,(stock z).Good<|d.sec x i),E=λi=>⟨g i,d.sec x i,u i,v i⟩:=by obtain⟨g,f⟩:=h.g;obtain⟨x,d,r⟩:=h.x.sections;refine⟨g,x,d,λi=>(congrFun f i) ▸ (E i).ok,λi=>(congrFun r i) ▸ (E i).good,?_⟩;exact funext λi=>Card.ext (congrFun f i)<|congrFun r i
lemma qND(ha:lL a)(h:Wide E):lL E:=by obtain⟨g,x,d,u,v,rfl⟩:=h.unwrap;have j:lL (λi=>d.sec x i):=h.x.legal;exact vD λ _ _ k=>⟨(vf g).map k,j.map k⟩
abbrev sends{w v:z.sig.Wire}(f:z.sig.Arr w v)(x:Expr (socket w)):Expr (socket v):=(patch f).map x
lemma Q1h{Γ:Type*}{D:Z8 Γ}{F:Γ->Frame}{a b:z.Reg}{A B:∀t,Shape (F t).g}{W:∀t,(A t).Hom<|B t}{Y:∀t,(letters<|F t).Expr<|port (F t)<|A t}{f:z.Map a b}{x:Expr (socket a)}(hF:Val D z.f F)(ha:Val D a.val A)(hb:Val D b.val B)(hf:Val D f W)(hx:Val D x Y):Val D (ibox<|(patch f).map x) (a:=λ _=>GermKit.D) (λt=>GermKit.D.mk _<|Alphabet.Expr.map (route (F t)<|W t)<|Y t):=by
 apply vL;apply w4
 · apply vC;apply w4;exact u0 z hF
   exact wi<|w4 hF hb
 · apply vL;apply v0;apply v0;apply v0;apply w4;exact u0 z hF
   ·exact wi<|w4 hF ha
   ·exact wi<|w4 hF hb
   ·exact wi<|v0 (v0 (w4 hF ha) hb) hf
   exact hx
   all_goals rfl
 all_goals rfl
lemma Q01{Γ:Type*}{D:Z8 Γ}{Δ:Type*}{A:Δ->Type v}{e:Prog.Env Δ}{s:Γ->Δ}{T:Γ->Type v}(h:Model D e s)(r:(λt=>A<|s t)=T):Val D (Prog.readType Δ A e) (a:=λ _=>Type v) T:=by subst T;exact vC h
lemma Q1g{Γ:Type*}{D:Z8 Γ}{F:Γ->Frame}{L:Γ->Type _}{A B:∀t,L t->Shape (F t).g}{W:∀t,∀i:L t,(A t i).Hom<|B t i}{Y:∀t,∀i:L t,(letters<|F t).Expr<|port (F t)<|A t i}{f:ISections λi=>z.Map (a i)<|b i}{x:ISections λi=>exprs<|socket<|a i}{df:iN λi=>z.Map (a i)<|b i}{dx:iN λi=>exprs<|socket<|a i}(hI:Val D I L)(hF:Val D z.f F)(ha:∀i,Val (pT D i hI) (a i).val (a:=λt=>Shape (F t.1).g) (λt=> A t.1 t.2))(hb:∀i,Val (pT D i hI) (b i).val (a:=λt=>Shape (F t.1).g) (λt=> B t.1 t.2))(hf:Val D f W)(hx:Val D x Y):Boxed (λi=>sends (df.sec f i)<|dx.sec x i):=by
 unfold Boxed sends;refine YY0 D _ (a:=⟨_,hI⟩) (b:=⟨_,vM⟩) (p:=?_);refine⟨λt=>GermKit.D.mk _<|Alphabet.Expr.map (route (F t.1)<|W t.1 t.2)<|Y t.1 t.2,?_⟩;intro i;apply Q1h (a:=a i) (b:=b i) (pR hF) (ha i)<|hb i
 · refine Q05 (h:=hI) (r:=hf) ?_ rfl vT
   intro j;exact Q01 (v0 (w4 (pR hF)<|ha j)<|hb j) rfl
 · refine Q05 (h:=hI) (r:=hx) ?_ rfl vT
   intro j;apply Q01;apply w4;exact u0 z<|pR hF;exact vL (w4 (pR hF)<|ha j) rfl vT;rfl
lemma Q06{Γ:Type*}{D:Z8 Γ}{F:Γ->Frame}{L:Γ->Type _}{A:∀t,L t->Shape (F t).g}{w:Z7 I z.shapes}(hI:Val D I L)(hf:Val D z.f F)(hw:Val D w A)(i:I):Val (pT D i hI) (w i) (a:=λt=>Shape (F t.1).g) (λt=>A t.1 t.2):=by apply vL;apply v0;apply v0;apply w4;exact pR hI;exact vC<|w3<|pR hf;exact pR hw;exact here;rfl;rfl
lemma Q1f{Γ:Type*}{D:Z8 Γ}{F:Γ->Frame}{L:Γ->Type _}{A B:∀t,L t->Shape (F t).g}{wa wb:Z7 I z.shapes}{pa:∀i,z.G.Mod<|z.vol<|wa i}{pb:∀i,z.G.Mod<|z.vol<|wb i}{f:ISections λi=>z.Map ⟨wa i,pa i⟩ ⟨wb i,pb i⟩}{x:ISections λi=>exprs<|socket (z:=z) ⟨wa i,pa i⟩}{df:iN λi=>z.Map ⟨wa i,pa i⟩ ⟨wb i,pb i⟩}{dx:iN λi=>exprs<|socket (z:=z) ⟨wa i,pa i⟩}(hI:Val D I L)(hF:Val D z.f F)(ha:Val D wa A)(hb:Val D wb B):Boxed (λi=>sends (z:=z) (w:=⟨wa i,pa i⟩) (v:=⟨wb i,pb i⟩) (df.sec f i)<|dx.sec x i):=by
 let N:=pT D x (Q00 (T:=λt=>(letters<|F t.1).Expr<|port (F t.1)<|A t.1 t.2) hI (by
  intro i;apply Q01;apply w4;exact u0 z<|pR hF;exact vL (w4 (pR hF)<|Q06 hI hF ha i) rfl vT
  rfl))
 let M:=pT N f (Q00 (T:=λt=>(A t.1.1 t.2).Hom<|B t.1.1 t.2) (pR hI) (by
  intro i;apply Q01;apply v0;apply w4;exact pR<|pR hF;exact Q06 (pR hI) (pR hF) (pR ha) i;exact Q06 (pR hI) (pR hF) (pR hb) i
  rfl))
 refine Q1g (z:=z) (I:=I) (a:=λi=>⟨wa i,pa i⟩) (b:=λi=>⟨wb i,pb i⟩)
  (df:=df) (dx:=dx) (D:=M) (f:=f) (x:=x)
  (L:=λt=>L t.1.1) (F:=λt=>F t.1.1)
  (A:=λt=>A t.1.1) (B:=λt=>B t.1.1)
  (W:=λt=>t.2) (Y:=λt=>t.1.2) (pR<|pR hI) (pR<|pR hF) ?_ ?_ here vI
 ·exact Q06 (pR<|pR hI) (pR<|pR hF)<|pR<|pR ha
 ·exact Q06 (pR<|pR hI) (pR<|pR hF)<|pR<|pR hb
lemma send(ha:KY1 a)(hb:KY1 b){f:∀i,z.sig.Arr (a i)<|b i}{x:∀i,Expr<|socket<|a i}(hx:Boxed x)(hf:Boxed f):Boxed (λi=>sends (f i)<|x i):=by
 obtain⟨wa,pa,rfl⟩:=ha.pack;obtain⟨wb,pb,rfl⟩:=hb.pack;obtain⟨h,dx,rfl⟩:=hx.sections;obtain⟨j,df,rfl⟩:=hf.sections;let D:=wLC (wLC (wLC (wLC pS I) z.f) wa) wb
 exact Q1f (z:=z) (I:=I) (wa:=wa) (wb:=wb) (pa:=pa) (pb:=pb)
  (df:=df) (dx:=dx) (D:=D) (f:=j) (x:=h)
  (L:=λt=>t.1.1.1.2) (F:=λt=>t.1.1.2)
  (A:=λt=>t.1.2) (B:=λt=>t.2) qh3 vJ vI here
lemma map(ha:KY1 a)(hb:KY1 b)(h:Wide E){f:∀i,z.sig.Arr (a i)<|b i}(hf:Boxed f):Wide (λi=>(E i).map<|f i):=⟨h.g,send ha hb h.x hf⟩
set_option maxHeartbeats 280000 in
lemma Wc{g:I->Guard (abc z)}(hg:iN g){k:I->Socket (abc z)}(hk:iN k):iN (λi=>OAI.NumberTheory.EllipticRank.Engine.Op.load (plug<|k i)<|g i):=by
 obtain⟨h,rfl⟩:=hg;obtain⟨j,rfl⟩:=hk
 (exact YY0 (wLC (wLC (wLC (wLC pS I) z.f) h) j) _)
private lemma eS{g k:I->Guard (abc z)}(hg:iN g)(hk:iN k):iN (λi=>g i⊔k i):=by
 obtain⟨j,rfl⟩:=hg;obtain⟨l,rfl⟩:=hk
 suffices h:∀(A:NSA.Obj.{1}) (u v:Z7 I (HFinset A)),iN (λi=>u i ∪ v i) from
  h (claims<|abc z) j l
 intro A u v;exact YY0 (aB (aB (aB (aB pS I) A) u) v) _
lemma Q1q{Γ:Type*}{D:Z8 Γ}{Δ:Type*}{p:Δ->Prop}{e:Prog.Env Δ}{s:Γ->Δ}{T:Γ->Prop}(h:Model D e s)(r:(λt=>p<|s t)=T):Pin21.Rel D (Prog.readProp Δ p e) T:=by subst T;exact dde h
lemma Q1n{Γ:Type*}{D:Z8 Γ}{F:Γ->Frame}{a:z.Reg}{A:∀t,Shape (F t).g}{S:∀t,Coin (F t)<|A t}{B:Γ->ℝ}{s:Stamp a}{b:nF ℝ}(hF:Val D z.f F)(ha:Val D a.val A)(hs:Val D s S)(hb:Val D b B):Val D (std<|s.Valid b) (a:=λ _=>Prop) (λt=>(S t).batch.l.All (Catalog.Tok.Fits (F t).s.M)/\bE (F t) (S t).batch.l<=B t):=by
 suffices e:Pin21.Rel D (s.Valid b)
     (λt=>(S t).batch.l.All (Catalog.Tok.Fits (F t).s.M)/\bE (F t) (S t).batch.l<=B t) from
   ⟨λg=>rep_truthData _ _<|e.get g⟩
 apply andV
 · apply Q1q;apply v0;exact w4 hF ha
   exact wi<|v0 (w4 hF ha) hs;rfl
 · apply leAt
   · apply vL;apply v0;exact w4 hF ha
     ·exact wi<|v0 (w4 hF ha) hs
     all_goals rfl
   exact hb
lemma Q1p{Γ:Type*}{D:Z8 Γ}{F:Γ->Frame}{L:Γ->Type _}{A:∀t,L t->Shape (F t).g}{W:∀t,∀i:L t,Coin (F t)<|A t i}{B:∀t,L t->ℝ}{w:Z7 I z.shapes}{pa:∀i,z.G.Mod<|z.vol<|w i}{ss:ISections λi=>stamps (z:=z) ⟨w i,pa i⟩}{ds:iN λi=>stamps (z:=z) ⟨w i,pa i⟩}{dd:Z7 I (nF ℝ)}(hI:Val D I L)(hF:Val D z.f F)(ha:Val D w A)(hs:Val D ss W)(hd:Val D dd B):IsPredicate (λi=>Stamp.Valid (a:=show z.Reg from⟨w i,pa i⟩) (dd i)<|ds.sec ss i):=by
 apply(predicate_iff _).mpr;refine YY0 D _ (a:=⟨_,hI⟩) (b:=⟨_,vM⟩) (p:=?_);refine⟨λt=>(W t.1 t.2).batch.l.All (Catalog.Tok.Fits (F t.1).s.M)/\bE (F t.1) (W t.1 t.2).batch.l<=B t.1 t.2,?_⟩;intro i;apply Q1n (S:=λt:Sigma L=>W t.1 t.2) (B:=λt:Sigma L=>B t.1 t.2) (a:=show z.Reg from⟨w i,pa i⟩) (pR hF)<|Q06 hI hF ha i
 · refine Q05 (h:=hI) (r:=hs) ?_ rfl vT
   intro j;exact Q01 (w4 (pR hF)<|Q06 hI hF ha j) rfl
 ·exact⟨λg=>db2 (hI.get g.1) (rep_std _ ℝ) (hd.get g.1) g.2⟩
lemma Q1o{Γ:Type*}{D:Z8 Γ}{F:Γ->Frame}{L:Γ->Type _}{A:∀t,L t->Shape (F t).g}{B:∀t,L t->ℝ}{w:Z7 I z.shapes}{pa:∀i,z.G.Mod<|z.vol<|w i}{ss:ISections λi=>stamps (z:=z) ⟨w i,pa i⟩}{ds:iN λi=>stamps (z:=z) ⟨w i,pa i⟩}{dd:Z7 I (nF ℝ)}(hI:Val D I L)(hF:Val D z.f F)(ha:Val D w A)(hd:Val D dd B):IsPredicate (λi=>Stamp.Valid (a:=show z.Reg from⟨w i,pa i⟩) (dd i)<|ds.sec ss i):=by
 let N:=pT D ss (Q00 (T:=λt=>Coin (F t.1)<|A t.1 t.2) hI (by
  intro j
  exact Q01 (w4 (pR hF)<|Q06 hI hF ha j) rfl))
 exact Q1p (D:=N) (w:=w) (pa:=pa) (ss:=ss) (ds:=ds) (dd:=dd)
  (W:=λt=>t.2) (pR hI) (pR hF) (pR ha) here<|pR hd
lemma Q0j{Γ:Type*}{C:Z8 Γ}{x y:Oracle.Read}{X Y:Γ->Oracle.Reader}(hx:Val C x (a:=λ _=>Oracle.Reader) X)(hy:Val C y (a:=λ _=>Oracle.Reader) Y):Val C (x-y) (a:=λ _=>Oracle.Reader) (λt w=>X t w-Y t w):=⟨λh=>rep_arrLift (rep_std _ Oracle.World) (λu v:ℝ=>u-v) (hx.get h)<|hy.get h⟩
section
open FiniteEnum Classical
section
variable{Γ:Type*}{C:Z8 Γ}{F:Γ->Frame}{v:Mode z}{g:Guard (abc z)}
 {G:∀t,(letters<|F t).Guard} {U:∀t,V<|F t}
 (hf:Val C z.f F) (hv:Val C v U) (hg:Val C g G)
include hf hv hg
lemma Q0R :Val C (room v<|root g) (a:=λt=>Material<|F t) (λt=>stockroom (U t)<|roots<|G t):=by
 have e:Val C (root g) (a:=λt=>Finset (letters<|F t).Key) (λt=>roots<|G t):=by
   exact wi<|w4 hf hg
 apply vL;apply v0;apply w4
 · apply vC;apply w4
   exact vC<|w3<|u0 z hf;exact e
 exact hf
 ·exact wi<|v0 (w4 hf hv) e
 all_goals rfl
lemma Q0r :Val C (Firing.back v g) (a:=λt=>Assign<|stockroom (U t)<|roots<|G t) (λt=>racked (U t)<|roots<|G t):=by
 apply vL;apply v0;exact w4 hf hv
 ·exact wi<|w4 hf hg
 all_goals rfl
omit hg in
lemma Q0q{x:Bed z}{X:∀t,Material<|F t}(h:Val C x X):Val C (0:Song x v).play.reader (a:=λ _=>Oracle.Reader) (λt w=>Db.fare ((F t).reader.table w) (U t)<|Slab.play (X t) 0):=by
 apply vL;apply v0;apply v0;apply w4;exact hf
 ·exact wi<|w4 hf h
 exact hv
 · apply vL;apply v0;exact v0 (w4 hf hv) h
   ·exact wi<|v0 (w4 hf hv) h
   all_goals rfl
 all_goals rfl
end
variable{v:Mode z}
lemma Q0p{x:Bed z}{p:Firing x}{g:Guard (abc z)}{Γ:Type*}{C:Z8 Γ}{F:Γ->Frame}{V0:∀t,V<|F t}{X:∀t,Material<|F t}{P:∀t,Assign<|X t}{G:∀t,(letters<|F t).Guard}(hF:Val C z.f F)(hv:Val C v V0)(hx:Val C x X)(hp:Val C p P)(hg:Val C g G):Val C (p.panel v g).play.reader (a:=λ _=>Oracle.Reader) (λt w=>Db.fare ((F t).reader.table w) (V0 t)<|Slab.play (X t)<|(P t).panel (V0 t)<|G t):=by (apply vL;apply v0;apply v0;apply w4;exact hF;(exact wi<|w4 hF hx);exact hv;(apply vL;apply v0;exact v0 (w4 hF hv) hx;(exact wi<|v0 (v0 (v0 (w4 hF hx) hp) hv) hg);rfl;rfl);rfl;rfl)
def Q0J(F:Frame)(g:(letters F).Guard)(v:V F):Oracle.Reader :=let x:=stockroom v (roots g)
 λw=>Db.fare (F.reader.table w) v (Slab.play x<|(racked v<|roots g).panel v g) -
  Db.fare (F.reader.table w) v (Slab.play x 0)
lemma Q0l{Γ:Type*}{C:Z8 Γ}{F:Γ->Frame}{g:Guard (abc z)}{G:∀t,(letters<|F t).Guard}{U:∀t,V<|F t}(hf:Val C z.f F)(hv:Val C v U)(hg:Val C g G):Val C (Firing.invoice v g) (a:=λ _=>Oracle.Reader) (λt=>Q0J (F t) (G t)<|U t):=Q0j (Q0p hf hv (Q0R hf hv hg) (Q0r hf hv hg) hg)<|Q0q hf hv<|Q0R hf hv hg
lemma Q0o{Γ:Type*}{C:Z8 Γ}{F:Γ->Frame}{g:Guard (abc z)}{G:∀t,(letters<|F t).Guard}(hf:Val C z.f F)(hg:Val C g G):Val C (opack λv=>Firing.invoice v g) (a:=λt=>V (F t)->Oracle.Reader) (λt=>Q0J (F t)<|G t):=by
 have b:Val C (modes z) (a:=λ _=>Type _) (λt=>V<|F t):=vC<|w3 hf;have e:Val C Oracle.Read (a:=λ _=>Type _) (λ _=>Oracle.Reader):=⟨λ _=>Oracle.rep_read _⟩
 exact packWire (f:=λv=>Firing.invoice v g) b e (k:=λt=>Q0J (F t.1) (G t.1) t.2)
  (λv=>Q0l (z:=z) (g:=g) (v:=v) (C:=pT C v b) (F:=λt=>F t.1) (G:=λt=>G t.1) (U:=λt=>t.2) (pR hf) here<|pR hg)
lemma Q0n{Γ:Type*}{C:Z8 Γ}{F:Γ->Frame}(hf:Val C z.f F):iN (λg:Guard (abc z)=> opack λv=>Firing.invoice v g):=by
 have a:Val C (HFinset<|claims<|abc z) (a:=λ _=>Type _) (λt=>(letters<|F t).Guard):=vC<|w3<|vC<|w3<|u0 z hf;have b:Val C (modes z) (a:=λ _=>Type _) (λt=>V<|F t):=vC<|w3 hf;have e:Val C Oracle.Read (a:=λ _=>Type _) (λ _=>Oracle.Reader):=⟨λ _=>Oracle.rep_read _⟩
 have u:Val C (Arr (modes z) Oracle.Read) (a:=λ _=>Type _) (λt=>V (F t)->Oracle.Reader):=vC<|w4 b e
 exact YY0 C (λg:Guard (abc z)=>opack λv=>Firing.invoice v g)
  (a:=⟨_,a⟩) (b:=⟨_,u⟩) (p:=⟨λt=>Q0J (F t.1) t.2,λg=>Q0o (z:=z) (g:=g) (C:=pT C g a) (F:=λt=>F t.1) (G:=λt=>t.2) (pR hf) here⟩)
lemma Q0m(z:Input):iN (λg:Guard (abc z)=> opack λv=>Firing.invoice v g):=Q0n (z:=z) (C:=pT pS z.f vM) (F:=λt=>t.2) here
lemma Q0S(τ:Method z):iN τ.bill :=IsInternal.comp (f:=λx=>τ.source x) ⟨τ.source,rfl⟩<|Q0m z
lemma Q16(τ:Method z)(g k:I->Guard (abc z))(hg:iN g)(hk:iN k):iN (λi=>τ.bill (g i)-τ.bill (k i)):=by
  suffices t:∀a b:I->Oracle.Read,iN a->iN b →
      iN (λi=>a i-b i) from
    t _ _ ((Q0S τ).comp hg)<|(Q0S τ).comp hk
  rintro _ _ ⟨h,rfl⟩ ⟨j,rfl⟩;let D:=wLC (wLC (wLC pS I) h) j;have e:Val D Oracle.Read (a:=λ _=>Type _) (λ _=>Oracle.Reader):=⟨λ _=>Oracle.rep_read _⟩;refine YY0 D _ (a:=⟨_,vJ⟩) (b:=⟨_,e⟩) (p:=?_);refine⟨λt w=>t.1.1.2 t.2 w-t.1.2 t.2 w,?_⟩;intro i;refine Q0j (C:=pT D i vJ) (X:=λt=>t.1.1.2 t.2) (Y:=λt=>t.1.2 t.2) ?_ ?_
  all_goals apply vL;apply v0;apply v0;apply w4;exact qh3;exact pR e
  ·exact vJ
  all_goals first|exact here|exact vI|rfl|exact vT
lemma Q1T{f:I->nF ℝ}(h:iN f):iN (λi=>-f i):=by obtain⟨b,rfl⟩:=h;exact⟨-b,funext λi=>(Arr.neg_apply b i).symm⟩
end
lemma Q0I{Γ:Type*}(D:Z8 Γ){X:NSA.Obj.{u}}{Y:NSA.Obj.{v}}(f:X->Y)(a:Image D X:=by exact qI6 _ _)(b:Image D Y:=by exact qI6 _ _)
    (p:∃l:∀i:Sigma a.ty,b.ty i.1,∀x,Val (pT D x a.val) (f x) (a:=λi=> b.ty i.1) l:=by
      refine' ⟨_,_⟩;rotate_left;intro x
      repeat' first
        |apply v3|apply v0
        | (with_reducible exact here) | (with_reducible exact vI) | (with_reducible exact vJ)
        | (with_reducible exact qh3) | (with_reducible exact qh4) | (with_reducible exact qh5) | (with_reducible exact qh6)
        |apply Q05|apply ba|apply vC|apply vL
        | (apply packInterD;case hi=>first|exact qh3|exact qh4|exact qh5|exact qh6)
        | (intro;apply vC)|apply vM
        |exact here|exact vI|exact vJ|exact qh3|exact qh4|exact qh5|exact qh6|exact pR qh6
        |apply mapV|apply mapV₂|rfl
      all_goals try rfl
      all_goals try solve|exact here|exact vI|exact vJ|exact qh3|exact qh4|exact qh5|exact qh6
      all_goals try (dsimp +instances only[qI6,wLC,Sigma.casesOn];rfl)
      all_goals try rfl
      all_goals exact vT):iN f:=by
  exact YY0 D f (a:=a) (b:=b) (p:=p)
lemma Q1S{g:I->Guard (abc z)}(hg:iN g){d:I->nF ℝ}(hd:iN d):iN (λi=>(g i).move (Socket.id<|abc z)<|d i):=by obtain⟨h,rfl⟩:=hg;obtain⟨j,rfl⟩:=hd;exact Q0I (wLC (wLC (wLC (wLC pS I) z.f) h) j) _
section
variable{Γ:Type*}{D:Z8 Γ}{F:Γ->Frame}{L:Γ->Type _}
 {A:∀t,L t->Shape (F t).g} {w:Z7 I z.shapes}
 {pa:∀i,z.G.Mod<|z.vol<|w i}
 {xx yy:ISections λi=>exprs<|socket (z:=z) ⟨w i,pa i⟩}
 {dx dy:iN λi=>exprs<|socket (z:=z) ⟨w i,pa i⟩}
 {kk:Z7 I (sockets<|abc z)} {dd:Z7 I (nF ℝ)}
 {X Y:∀t,∀i:L t,(letters<|F t).Expr<|port (F t)<|A t i}
 {K:∀t,L t->(letters<|F t).Socket} {B:∀t,L t->ℝ}
 (hI:Val D I L) (hF:Val D z.f F) (hw:Val D w A)
 (hx:Val D xx X) (hy:Val D yy Y) (hk:Val D kk K) (hd:Val D dd B)
include hI hF hw
lemma Q09(j:I):Val (pT D j hI) (exprs<|socket (z:=z) ⟨w j,pa j⟩) (a:=λ _=>Type _) (λt=>(letters<|F t.1).Expr<|port (F t.1)<|A t.1 t.2):=by apply Q01;apply w4;exact u0 z<|pR hF;exact vL (w4 (pR hF)<|Q06 hI hF hw j) rfl vT;rfl
include hx in
lemma Q0F(i:I):Val (pT D i hI) (dx.sec xx i) (a:=λt=>(letters<|F t.1).Expr<|port (F t.1)<|A t.1 t.2) (λt=>X t.1 t.2):=Q05 (h:=hI) (r:=hx) (Q09 hI hF hw) rfl vT
include hx hy hk hd in
lemma Q18 :Boxed (λi=>Engine.Op.act (post (kk i)<|dd i)<|dx.sec xx i)/\ Boxed (λi=>dx.sec xx i+dy.sec yy i)/\ iN (λi=>({see (seeAll (z:=z) ⟨w i,pa i⟩) (dd i)<|dx.sec xx i}:Guard (abc z))):=by
 have h(i:I):Val (pT D i hI) (socket (z:=z) ⟨w i,pa i⟩)
     (a:=λt=>(letters<|F t.1).Target) (λt=>port (F t.1)<|A t.1 t.2):=by
   exact vL (w4 (pR hF)<|Q06 hI hF hw i) rfl vT
 have k(i:I):Val (pT D i hI) (dd i) (a:=λ _=>ℝ) (λt=>B t.1 t.2):=⟨λg=>db2 (hI.get g.1) (rep_std _ ℝ) (hd.get g.1) g.2⟩;have j:Val D (sockets<|abc z) (a:=λ _=>Type _) (λt=>(letters<|F t).Socket):=vC<|w3<|u0 z hF
 have s (i:I):Val (pT D i hI) (kk i) (a:=λt=>(letters<|F t.1).Socket) (λt=>K t.1 t.2):=⟨λg=>db2 (hI.get g.1) (j.get g.1) (hk.get g.1) g.2⟩;refine⟨?_,?_,?_⟩
 · unfold Boxed
   refine YY0 D _ (a:=⟨_,hI⟩) (b:=⟨_,vM⟩) (p:=?_);refine⟨λt=>GermKit.D.mk _<|Alphabet.post (K t.1 t.2) (B t.1 t.2) (port (F t.1)<|A t.1 t.2)<|X t.1 t.2,?_⟩;intro i;apply vL;apply w4;exact Q09 hI hF hw i
   · apply vL;apply v0;apply v0;apply w4;exact u0 z<|pR hF;exact h i
     ·exact wi<|v0 (w4 (u0 z<|pR hF)<|s i)<|k i
     exact Q0F hI hF hw hx i
     all_goals rfl
   all_goals rfl
 · unfold Boxed
   refine YY0 D _ (a:=⟨_,hI⟩) (b:=⟨_,vM⟩) (p:=?_);refine⟨λt=>GermKit.D.mk _ (X t.1 t.2+Y t.1 t.2),?_⟩;intro i;apply vL;apply w4;exact Q09 hI hF hw i
   · apply vL;apply v0;apply v0;apply w4;exact u0 z<|pR hF;exact h i
     exact Q0F hI hF hw hx i;exact Q0F hI hF hw hy i
     all_goals rfl
   all_goals rfl
 · have l:Val D (claims<|abc z) (a:=λ _=>Type _) (λt=>(letters<|F t).Claim):=vC (w3<|u0 z hF)
   have r:Val D (HFinset<|claims<|abc z) (a:=λ _=>Type _) (λt=>(letters<|F t).Guard):=vC<|w3 l;refine YY0 D _ (a:=⟨_,hI⟩) (b:=⟨_,r⟩) (p:=?_);refine⟨λt=>{⟨port (F t.1)<|A t.1 t.2,Forge.eye (F t.1)<|A t.1 t.2,B t.1 t.2,X t.1 t.2⟩},?_⟩;intro i;apply vL;apply w4;exact pR l
   · apply vL;apply v0;apply v0;apply v0;apply w4;exact u0 z<|pR hF;exact h i
     ·exact vL (w4 (pR hF)<|Q06 hI hF hw i) rfl vT
     exact k i;exact Q0F hI hF hw hx i
     all_goals rfl
   all_goals rfl
include hk hd in
lemma Q17 :Boxed (λi=>Engine.Op.act (post (kk i)<|dd i)<|dx.sec xx i)/\ Boxed (λi=>dx.sec xx i+dy.sec yy i)/\ iN (λi=>({see (seeAll (z:=z) ⟨w i,pa i⟩) (dd i)<|dx.sec xx i}:Guard (abc z))):=by
 let N:=pT D xx<|Q00 (T:=λt=>(letters<|F t.1).Expr<|port (F t.1)<|A t.1 t.2) hI<|Q09 hI hF hw
 let M:=pT N yy<|Q00 (T:=λt=>(letters<|F t.1.1).Expr<|port (F t.1.1)<|A t.1.1 t.2) (pR hI)<|Q09 (pR hI) (pR hF)<|pR hw
 exact Q18 (D:=M) (z:=z) (I:=I) (w:=w) (pa:=pa) (xx:=xx) (yy:=yy) (dx:=dx) (dy:=dy) (kk:=kk) (dd:=dd)
  (X:=λt=>t.1.2) (Y:=λt=>t.2) (pR<|pR hI) (pR<|pR hF) (pR<|pR hw) vI here
  (pR<|pR hk)<|pR<|pR hd
end
variable(ha:KY1 a)
include ha
lemma Q0G{x y:∀i,Expr<|socket<|a i}(hx:Boxed x)(hy:Boxed y){k:I->Socket (abc z)}(hk:iN k){d:I->nF ℝ}(hd:iN d):Boxed (λi=>Engine.Op.act (post (k i)<|d i)<|x i)/\ Boxed (λi=>x i+y i)/\ iN (λi=>({see (seeAll _) (d i)<|x i}:Guard (abc z))):=by
 obtain⟨w,pa,rfl⟩:=ha.pack;obtain⟨xx,dx,rfl⟩:=hx.sections;obtain⟨yy,dy,rfl⟩:=hy.sections;obtain⟨kk,rfl⟩:=hk;obtain⟨dd,rfl⟩:=hd;let D:=wLC (wLC (wLC (wLC (wLC pS I) z.f) w) kk) dd
 exact Q17 (D:=D) (z:=z) (I:=I) (w:=w) (pa:=pa) (xx:=xx) (yy:=yy) (dx:=dx) (dy:=dy) (kk:=kk) (dd:=dd)
  (L:=λt=>t.1.1.1.1.2) (F:=λt=>t.1.1.1.2) (A:=λt=>t.1.1.2)
  (K:=λt=>t.1.2) (B:=λt=>t.2) qh4 qh3 vJ vI here
lemma enter{x:∀i,Expr<|socket<|a i}(hx:Boxed x){k:I->Socket (abc z)}(hk:iN k):Boxed (λi=>OAI.NumberTheory.EllipticRank.Engine.Op.act (plug<|k i)<|x i):=by exact(Q0G ha hx hx hk (d:=λ _=>0)<|q6 _ _).1
private lemma qd7{x y:∀i,Expr<|socket<|a i}(hx:Boxed x)(hy:Boxed y):Boxed (λi=>x i+y i):=(Q0G ha hx hy (k:=λ _=>Socket.id _) (q6 _ _) (d:=λ _=>0)<|q6 _ _).2.1
private lemma eye{x:∀i,Expr<|socket<|a i}(hx:Boxed x){d:I->(nF ℝ)}(hd:iN d):iN (λi=>({see (seeAll _) (d i)<|x i}:Guard (abc z))):=by exact(Q0G ha hx hx (k:=λ _=>Socket.id _) (q6 _ _) hd).2.2
set_option maxHeartbeats 560000 in
lemma pair(hb:KY1 b)(h:Wide E)(k:Wide F):Wide (λi=>(E i).pair<|F i):=by
 have l:iN (λ _:I=>L<|abc z):=by exact q6 _ _
 have r:iN (λ _:I=>R<|abc z):=by exact q6 _ _
 refine⟨eS (Wc h.g l)<|Wc k.g r,?_⟩;have c:=ha.prod hb
 refine qd7 c (send ha c (enter ha h.x l) (f:=λ _=>inl _ _) ?_)
  (send hb c (enter hb k.x r) (f:=λ _=>inr _ _) ?_)
 all_goals
  obtain⟨j,_,rfl⟩:=ha.pack;obtain⟨s,_,rfl⟩:=hb.pack;unfold Boxed
  (exact Q0I (wLC (wLC (wLC (wLC pS I) z.f) j) s) _)
lemma ker(hb:KY1 b)(h:Wide E){f:∀i,z.sig.Arr (a i)<|b i}(hf:Boxed f):Wide (λi=>(E i).ker<|f i):=⟨eS h.g<|eye hb (send ha hb h.x hf) (d:=λ _=>0) (by exact q6 _ _),h.x⟩
lemma lockup(h:Wide E):iN (λi=>(E i).lockup):=eS h.g<|eye ha h.x (d:=λ _=>0) (by exact q6 _ _)
lemma lost(h:Wide E){d:I->Tick z.G}(hd:iN (λi => -(d i).val)):Wide (λi=>(E i).lost<|d i):=⟨eS h.g<|eye ha h.x hd,h.x⟩
end Wide
end
section
open OAI.NumberTheory.RankCircuits.NSA.Pin21
variable{z:Input}{I:oI}{a b:I->z.sig.Wire}
namespace Wide
variable{E F:∀i,Plan (a i)}(ha:KY1 a)
include ha
lemma either(h:Wide E)(k:Wide F):Wide (λi=>(E i).either<|F i):=by apply(pair ha ha h k).map (ha.prod ha) ha;obtain⟨j,_,rfl⟩:=ha.pack;unfold Boxed;(exact Q0I (wLC (wLC (wLC pS I) z.f) j) _)
set_option maxHeartbeats 560000 in
lemma both(h:Wide E)(k:Wide F):Wide (λi=>(E i).both<|F i):=by
 have c:=ha.prod ha;refine map c ha (ker c ha (pair ha ha h k) (f:=λ _=>sub _) ?_) (f:=λ _=>fst _ _) ?_
 all_goals
  obtain⟨j,_,rfl⟩:=ha.pack;unfold Boxed;(exact Q0I (wLC (wLC (wLC pS I) z.f) j) _)
lemma move(h:Wide E){d:I->(nF ℝ)}(hd:iN d)(m:∀i,z.G.Mod<|d i):Wide (λi=>(E i).move<|m i):=by exact⟨Q1S h.g hd,(Q0G ha h.x h.x (k:=λ _=>Socket.id _) (q6 _ _) hd).1⟩
lemma run(h:Wide E){d:I->Tick z.G}(hd:iN (λi=>(d i).val)):Wide (λi=>(E i).run<|d i):=move ha h hd _
lemma pre(h:Wide E)(k:Wide F){d:I->Tick z.G}(hd:iN (λi=>(d i).val)):Wide (λi=>(E i).pre (d i)<|F i):=let l:iN (λi => -(d i).val):=Q1T hd;let s:=move ha k l (λi=>(d i).e9)
 both ha h<|either ha s<|lost ha (either ha h s) l
lemma qWl(τ:Method z)(h:Wide E):iN (λi=>τ.Rg<|E i):=Q16 τ _ _ (lockup ha h) h.g
end Wide
section
open NSA.Transfer NSA.ShelfModel
variable{Γ:Type*}{D:Z8 Γ}{F:Γ->Frame}{L:Γ->Type _}
 {A B:∀t,L t->Shape (F t).g} (hI:Val D I L) (hF:Val D z.f F)
include hF in
lemma Q07{W:Arr I z.shapes}(hW:Val D W A)(i:I):Val (pT D i hI) (W i) (a:=λt=>Shape (F t.1).g) (λt=> A t.1 t.2):=by have k:Val D z.shapes (a:=λ _=>Type _) (λt=>Shape (F t).g):=vC<|w3 hF;exact⟨λg=> db2 (hI.get g.1) (k.get g.1) (hW.get g.1) g.2⟩
variable(ha:∀i,Val (pT D i hI) (a i).val (a:=λt=>Shape (F t.1).g) (λt=> A t.1 t.2))
 (hb:∀i,Val (pT D i hI) (b i).val (a:=λt=>Shape (F t.1).g) (λt=> B t.1 t.2))
 {X:∀t,∀i:L t,Bundle (F t).C.tokens<|A t i}
 {Y:∀t,∀i:L t,Bundle (F t).C.tokens<|B t i}
 {S:∀t,∀i:L t,Coin (F t)<|A t i}
 {x:ISections λi=>qhJ<|a i} {y:ISections λi=>qhJ<|b i}
 {s:ISections λi=>stamps<|a i}
 {dx:iN λi=>qhJ<|a i} {dy:iN λi=>qhJ<|b i}
 {ds:iN λi=>stamps<|a i}
 (hx:Val D x X) (hy:Val D y Y) (hs:Val D s S)
include hF ha
include hx in
lemma Q0A(i:I):Val (pT D i hI) (dx.sec x i) (a:=λt=> Bundle (F t.1).C.tokens<|A t.1 t.2) (λt=>X t.1 t.2):=by refine Q05 (h:=hI) (r:=hx) ?_ rfl vT;intro j;exact Wide.Q01 (w4 (pR hF)<|ha j) rfl
include hs in
lemma Q1m(i:I):Val (pT D i hI) (ds.sec s i) (a:=λt=> Coin (F t.1)<|A t.1 t.2) (λt=>S t.1 t.2):=by refine Q05 (h:=hI) (r:=hs) ?_ rfl vT;intro j;exact Wide.Q01 (w4 (pR hF)<|ha j) rfl
include hs in
lemma Q0k:Boxed (λi=>Stamp.batch<|ds.sec s i):=by
 unfold Boxed;refine YY0 D _ (a:=⟨_,hI⟩) (b:=⟨_,vM⟩) (p:=?_);refine⟨λt=>GermKit.D.mk _<|Coin.batch<|S t.1 t.2,?_⟩;intro i;apply vL;apply w4
 ·exact vC<|w4 (pR hF)<|ha i
 · apply vL;apply v0;apply w4;exact pR hF;exact ha i
   exact Q1m (ds:=ds) hI hF ha hs i
   all_goals rfl
 all_goals rfl
include hx hb hy in
lemma Q1V:Boxed (λi=>Batch.pair (dx.sec x i)<|dy.sec y i):=by
 unfold Boxed;refine YY0 D _ (a:=⟨_,hI⟩) (b:=⟨_,vM⟩) (p:=?_);refine⟨λt=>GermKit.D.mk _<|Bundle.prod (X t.1 t.2)<|Y t.1 t.2,?_⟩;intro i;apply vL;apply w4
 · apply vC;apply w4;exact pR hF
   exact vL (v0 (w4 (pR hF)<|ha i)<|hb i) rfl vT
 · apply vL;apply v0;apply v0;exact v0 (w4 (pR hF)<|ha i) (hb i)
   exact Q0A (dx:=dx) hI hF ha hx i;exact Q0A (dx:=dy) hI hF hb hy i
   all_goals rfl
 all_goals rfl
universe u₁
lemma Q02{J:NSA.Obj.{u₁}}{T:Γ->Type u₁}{x:J}{k:Val D J T}(i:I):Val (pT (pT D x k) i<|pR hI) (a i).val (a:=λt=>Shape (F t.1.1).g) (λt=>A t.1.1 t.2):=⟨fun {j s} g=>(ha i).get (s:=λt=>⟨(s t).1.1,(s t).2⟩) ⟨g.1.1,g.2⟩⟩
lemma Q0B :Val D (ISections λi=>qhJ<|a i) (a:=λ _=>Type _) (λt=>∀i:L t,Bundle (F t).C.tokens<|A t i):=by refine Q00 (T:=λt=>Bundle (F t.1).C.tokens<|A t.1 t.2) hI ?_;intro i;exact Wide.Q01 (w4 (pR hF)<|ha i) rfl
private lemma batchOn:Boxed (λi=>Stamp.batch<|ds.sec s i):=by
 let M:=pT D s (Q00 (T:=λt=>Coin (F t.1)<|A t.1 t.2) hI (by
  intro i;exact Wide.Q01 (w4 (pR hF)<|ha i) rfl))
 refine Q0k (a:=a) (ds:=ds) (s:=s) (D:=M) (L:=λt=>L t.1)
  (F:=λt=>F t.1) (A:=λt=>A t.1) (S:=λt=>t.2) (pR hI) (pR hF) ?_ here
 exact Q02 hI hF ha
private def qlR(x:∀i,Batch<|a i):=iN (λi=>(x i).D4)/\Boxed (λi=>(x i).wrap)/\ Boxed (λi=>(x i).rod<|plain<|a i)
include hx in
lemma Q0t:qlR (λi=>dx.sec x i):=by
 have h:=Q0A (dx:=dx) hI hF ha hx;refine⟨?_,?_,?_⟩
 · refine YY0 D _ (a:=⟨_,hI⟩) (b:=⟨_,vC<|w4 vM vM⟩) (p:=?_)
   refine⟨λt w=>SlotList.total (X t.1 t.2).l<|(F t.1).reader.fee w,?_⟩;intro i;exact vL (v0 (w4 (pR hF)<|ha i)<|h i) rfl vT
 · unfold Boxed
   refine YY0 D _ (a:=⟨_,hI⟩) (b:=⟨_,vM⟩) (p:=?_);refine⟨λt=>GermKit.D.mk ((a:Shape (F t.1).g)×Bundle (F t.1).C.tokens a) ⟨A t.1 t.2,X t.1 t.2⟩,?_⟩;intro i;apply vL;apply w4
   ·exact vC<|w3<|pR hF
   ·exact vL (v0 (w4 (pR hF)<|ha i)<|h i) rfl vT
   all_goals rfl
 · unfold Boxed
   refine YY0 D _ (a:=⟨_,hI⟩) (b:=⟨_,vM⟩) (p:=?_);refine⟨λt=>GermKit.D.mk _<|Kiln.rod (X t.1 t.2)<|Voice.std<|A t.1 t.2,?_⟩;intro i;apply vL;apply w4
   · apply vC;apply w4;exact u0 z (pR hF)
     exact vL (w4 (pR hF)<|ha i) rfl vT
   · apply vL;apply v0;exact v0 (w4 (pR hF)<|ha i) (h i)
     apply vL;exact w4 (pR hF)<|ha i
     all_goals rfl
   all_goals rfl
lemma Q0s:qlR (λi=>dx.sec x i):=by
 let M:=pT D x<|Q0B hI hF ha
 refine Q0t (a:=a) (dx:=dx) (x:=x) (D:=M) (L:=λt=>L t.1)
  (F:=λt=>F t.1) (A:=λt=>A t.1) (X:=λt=>t.2) (pR hI) (pR hF) ?_ here
 exact Q02 hI hF ha
variable{p:Arr I z.P}{P:∀t,L t->(F t).Label}
include hx in
lemma Q1X(hp:Val D p P):iN (λi=>(show Batch (a i) from dx.sec x i).line<|z.blind (plain<|a i)<|outside<|p i):=by
 classical
 refine YY0 D _ (a:=⟨_,hI⟩) (b:=⟨_,vC<|w3<|vC<|w3<|u0 z hF⟩) (p:=?_)
 refine⟨λt=>Kiln.line (X t.1 t.2) (Voice.std<|A t.1 t.2) ((F t.1).blind (Voice.std<|A t.1 t.2) (λj=>¬(P t.1 t.2∈(F t.1).labels/\j∈(F t.1).group (P t.1 t.2)))) 0,?_⟩;intro i;have v:Val D z.P (a:=λ _=>Type _) (λt=>(F t).Label):=vC<|w3 hF
 have h:Val (pT D i hI) (p i) (a:=λt=>(F t.1).Label) (λt=>P t.1 t.2):=⟨λg=> db2 (hI.get g.1) (v.get g.1) (hp.get g.1) g.2⟩
 have r:Val (pT D i hI) (plain<|a i) (a:=λt=>Voice<|A t.1 t.2) (λt=>Voice.std<|A t.1 t.2):=by
   exact vL (w4 (pR hF)<|ha i) rfl vT
 apply vL;apply w4
 ·exact vC<|w3<|u0 z<|pR hF
 · apply vL;apply v0;apply v0;apply v0;apply w4
   ·exact u0 z<|pR hF
   ·exact vL (v0 (w4 (pR hF)<|ha i) r) rfl vT
   · apply vL;apply v0;exact v0 (w4 (pR hF)<|ha i) r
     apply vL;apply v0;exact v0 (w4 (pR hF)<|ha i) r;apply vL;exact w4 (pR hF) h
     all_goals rfl
   ·exact vM (x:=(0:ℝ))
   · apply vL;apply v0;apply v0;apply w4;exact pR hF;exact ha i
     exact Q0A (dx:=dx) hI hF ha hx i;exact r
     all_goals rfl
   all_goals rfl
 all_goals rfl
lemma Q1W :iN (λi=>(show Batch (a i) from dx.sec x i).line<|z.blind (plain<|a i)<|outside<|p i):=by
 let N:=pT D x<|Q0B hI hF ha;let M:=pT N p<|vC<|w4 (pR hI)<|vC<|w3<|pR hF
 refine Q1X (a:=a) (dx:=dx) (x:=x) (D:=M) (L:=λt=>L t.1.1)
  (F:=λt=>F t.1.1) (A:=λt=>A t.1.1) (X:=λt=>t.1.2) (P:=λt=>t.2)
  (pR<|pR hI) (pR<|pR hF) ?_ vI here
 exact Q02 (a:=a) (D:=N) (A:=λt=>A t.1) (pR hI) (pR hF)<|Q02 hI hF ha
include hb
lemma Q1U:Boxed (λi=>Batch.pair (dx.sec x i)<|dy.sec y i):=by
 let N:=pT D x<|Q0B hI hF ha
 let M:=pT N y<|Q0B (D:=N) (L:=λt=>L t.1) (F:=λt=>F t.1) (A:=λt=>B t.1) (pR hI) (pR hF)<|Q02 hI hF hb
 refine Q1V (a:=a) (b:=b) (dx:=dx) (dy:=dy) (x:=x) (y:=y) (D:=M) (L:=λt=>L t.1.1)
  (F:=λt=>F t.1.1) (A:=λt=>A t.1.1) (B:=λt=>B t.1.1)
  (X:=λt=>t.1.2) (Y:=λt=>t.2) (pR<|pR hI) (pR<|pR hF) ?_ ?_ vI here
 ·exact Q02 (a:=a) (D:=N) (A:=λt=>A t.1) (pR hI) (pR hF)<|Q02 hI hF ha
 ·exact Q02 (a:=b) (D:=N) (A:=λt=>B t.1) (pR hI) (pR hF)<|Q02 hI hF hb
lemma Q0D(j:I):Val (pT D j hI) (prod (a j)<|b j).val (a:=λt=> Shape (F t.1).g) (λt=>(A t.1 t.2).prod<|B t.1 t.2):=vL (v0 (w4 (pR hF)<|ha j)<|hb j) rfl vT
variable{Y':∀t,∀i:L t,Bundle (F t).C.tokens ((A t i).prod (B t i))}
 {y':ISections λi=>qhJ<|prod (a i)<|b i}
 {dy':iN λi=>qhJ<|prod (a i)<|b i}
 (hy':Val D y' Y')
include hy'
set_option maxHeartbeats 560000 in
lemma Q1j:Boxed (λi=>Batch.high (a:=a i) (b:=b i)<|dy'.sec y' i)/\ Boxed (λi=>Batch.low (a:=a i) (b:=b i)<|dy'.sec y' i):=by
 have v:=Q0A (dx:=dy') (a:=λi=>prod (a i)<|b i) hI hF (Q0D hI hF ha hb) hy';unfold Boxed;constructor
 · refine YY0 D _ (a:=⟨_,hI⟩) (b:=⟨_,vM⟩) (p:=?_)
   refine⟨λt=>GermKit.D.mk _<|Pick.i (F t.1)<|Y' t.1 t.2,?_⟩;intro i;apply vL;apply w4
   ·exact vC<|w4 (pR hF)<|hb i
   ·exact vL (v0 (v0 (w4 (pR hF)<|ha i)<|hb i)<|v i) rfl vT
   all_goals rfl
 · refine YY0 D _ (a:=⟨_,hI⟩) (b:=⟨_,vM⟩) (p:=?_)
   refine⟨λt=>GermKit.D.mk _<|Pick.k (F t.1)<|Y' t.1 t.2,?_⟩;intro i;apply vL;apply w4
   ·exact vC<|w4 (pR hF)<|ha i
   ·exact vL (v0 (v0 (w4 (pR hF)<|ha i)<|hb i)<|v i) rfl vT
   all_goals rfl
lemma Q13{x:∀i,Batch<|a i}{f:ISections λi=>z.Map (a i)<|b i}{df:iN λi=>z.Map (a i)<|b i}{R:∀t,∀i:L t,(A t i).Hom<|B t i}(hr:Val D f R)(e:∀i,(x i).pair (Batch.pad<|b i)=dy'.sec y' i):Boxed (λi=>(x i).chart<|df.sec f i):=by
 unfold Boxed;refine YY0 D _ (a:=⟨_,hI⟩) (b:=⟨_,vM⟩) (p:=?_);refine⟨λt=>GermKit.D.mk _<|(Y' t.1 t.2).turn<|reflect<|R t.1 t.2,?_⟩;intro i;simp only[Batch.chart,e i];apply vL;apply w4
 ·exact vC<|w4 (pR hF)<|Q0D hI hF ha hb i
 · apply vL;apply v0;apply v0;exact v0 (w4 (pR hF)<|ha i) (hb i)
   · refine Q05 (h:=hI) (r:=hr) ?_ rfl vT
     intro j;exact Wide.Q01 (v0 (w4 (pR hF)<|ha j)<|hb j) rfl
   exact Q0A (dx:=dy') (a:=λi=>prod (a i)<|b i) hI hF (Q0D hI hF ha hb) hy' i
   all_goals rfl
 all_goals rfl
omit hy' in
lemma Q1i:Boxed (λi=>Batch.high (a:=a i) (b:=b i)<|dy'.sec y' i)/\ Boxed (λi=>Batch.low (a:=a i) (b:=b i)<|dy'.sec y' i):=by
 let N:=pT D y'<|Q0B (a:=λi=>prod (a i)<|b i) (A:=λt i=>(A t i).prod<|B t i) hI hF<|Q0D hI hF ha hb
 refine Q1j (a:=a) (b:=b) (dy':=dy') (y':=y') (D:=N) (L:=λt=>L t.1)
  (F:=λt=>F t.1) (A:=λt=>A t.1) (B:=λt=>B t.1) (Y':=λt=>t.2)
  (pR hI) (pR hF) ?_ ?_ here
 ·exact Q02 hI hF ha
 ·exact Q02 hI hF hb
omit hy' in
set_option maxHeartbeats 560000 in
lemma Q12{x:∀i,Batch<|a i}{f:ISections λi=>z.Map (a i)<|b i}{df:iN λi=>z.Map (a i)<|b i}(e:∀i,(x i).pair (Batch.pad<|b i)=dy'.sec y' i):Boxed (λi=>(x i).chart<|df.sec f i):=by
 let N:=pT D y'<|Q0B (a:=λi=>prod (a i)<|b i) (A:=λt i=>(A t i).prod<|B t i) hI hF<|Q0D hI hF ha hb
 let M:=pT N f (Q00 (T:=λt=>(A t.1.1 t.2).Hom<|B t.1.1 t.2) (pR hI) (by
  intro i;apply Wide.Q01;apply v0;apply w4;exact pR<|pR hF;exact Q02 hI hF ha i;exact Q02 hI hF hb i
  rfl))
 refine Q13 (x:=x) (a:=a) (b:=b) (dy':=dy') (y':=y') (df:=df) (f:=f) (D:=M) (L:=λt=>L t.1.1)
  (F:=λt=>F t.1.1) (A:=λt=>A t.1.1) (B:=λt=>B t.1.1)
  (Y':=λt=>t.1.2) (R:=λt=>t.2) (pR<|pR hI) (pR<|pR hF) ?_ ?_ vI here e
 ·exact Q02 (a:=a) (D:=N) (A:=λt=>A t.1) (pR hI) (pR hF)<|Q02 hI hF ha
 ·exact Q02 (a:=b) (D:=N) (A:=λt=>B t.1) (pR hI) (pR hF)<|Q02 hI hF hb
end
namespace Stamp
set_option maxHeartbeats 310000 in
lemma Ba{z:Input}{I:oI}{a:I->z.sig.Wire}(ha:KY1 a):Boxed (λi=>pad<|a i):=by
  obtain⟨W,h,rfl⟩:=ha.pack;have l:∀i,z.sz (show z.Reg from⟨W i,h i⟩)<=z.M:=λi=>Press.pressBound (z.sz_mod _).2;let D:=aB (aB (aB pS I) z.f) W
  let d:=askSt D (∀i,z.sz (show z.Reg from⟨W i,h i⟩)<=z.M) (d:=by
    constructor;apply everyV (h:=vJ);intro i;apply leAt
    all_goals repeat' first|apply vL|apply v0|apply v3|exact here|exact vI|exact vJ|exact qh3|apply vC|apply vM|rfl
    all_goals try rfl)
  let C:=hold D l d;have hI:Val C I (a:=λ _=>Type _) (λt=>t.1.1.1.2):=⟨λg=>g.1.1.2⟩;have hF:Val C z.f (a:=λ _=>Frame) (λt=>t.1.1.2):=⟨λg=>g.1.2⟩;have hw:Val C W (a:=λt=>t.1.1.1.2->Shape t.1.1.2.g) (λt=>t.1.2):=⟨λg=>g.2⟩;unfold Boxed;refine YY0 C _ (a:=⟨_,hI⟩) (b:=⟨_,vM⟩) (p:=?_);refine⟨λt=>GermKit.D.mk (Coin t.1.1.1.2<|t.1.1.2 t.2)<|Coin.pad _ _<|t.1.2 t.2,?_⟩;intro i
  have hw':Val (pT C i hI) (W i) (a:=λt=>Shape t.1.1.1.2.g) (λt=>t.1.1.2 t.2):=by
    apply vL;apply v0;apply v0;apply w4;exact pR hI;exact vC<|w3<|pR hF;exact pR hw;exact here;rfl;rfl
  apply vL;apply v0;apply v0;apply v3
  ·exact vC<|w4 (pR hF) hw'
  · apply vL
    apply heldModel (x:=l i)
    case he=>apply v0;apply v0;apply v3;exact pR hF;exact hw'
    case k=>exact⟨λt=>t.1.2 t.2⟩
    all_goals try rfl
  all_goals try rfl
variable(ha:KY1 a){s:∀i,Stamp (a i)}(hs:Boxed s)
include ha hs
set_option maxHeartbeats 370000 in
lemma BF:Boxed (λi=>(s i).batch):=by obtain⟨h,j,rfl⟩:=ha.pack;obtain⟨k,ds,rfl⟩:=hs.sections;let D:=wLC (wLC (wLC pS I) z.f) h;refine batchOn (z:=z) (I:=I) (a:=λi=>⟨h i,j i⟩) (ds:=ds) (s:=k) (D:=D) (L:=λt=>t.1.1.2) (F:=λt=>t.1.2) (A:=λt=>t.2) vJ vI ?_;exact Q07 (D:=D) (z:=z) (W:=h) vJ vI here
end Stamp
namespace Batch
variable(ha:KY1 a){x:∀i,Batch (a i)}(hx:Boxed x)
include ha hx
lemma box_pair(hb:KY1 b){y:∀i,Batch<|b i}(hy:Boxed y):Boxed (λi=>(x i).pair<|y i):=by
 obtain⟨h,k,rfl⟩:=ha.pack;obtain⟨j,l,rfl⟩:=hb.pack;obtain⟨s,dx,rfl⟩:=hx.sections;obtain⟨r,dy,rfl⟩:=hy.sections;let D:=wLC (wLC (wLC (wLC pS I) z.f) h) j;refine Q1U (z:=z) (I:=I) (a:=λi=>⟨h i,k i⟩) (b:=λi=>⟨j i,l i⟩) (D:=D) (L:=λt=>t.1.1.1.2) (F:=λt=>t.1.1.2) (A:=λt=>t.1.2) (B:=λt=>t.2) (x:=s) (y:=r) (dx:=dx) (dy:=dy) qh3 vJ ?_ ?_
 ·exact Q07 (D:=D) (z:=z) (W:=h) qh3 vJ vI
 ·exact Q07 (D:=D) (z:=z) (W:=j) qh3 vJ here
lemma Fv(hb:KY1 b){f:∀i,z.sig.Arr (a i)<|b i}(hf:Boxed f):Boxed (λi=>(x i).chart<|f i):=by
 have p:=box_pair ha hx hb<|Stamp.BF hb<|Stamp.Ba hb;obtain⟨h,k,rfl⟩:=ha.pack;obtain⟨j,l,rfl⟩:=hb.pack;obtain⟨s,r,u⟩:=p.sections;obtain⟨v,df,rfl⟩:=hf.sections;let D:=wLC (wLC (wLC (wLC pS I) z.f) h) j;refine Q12 (z:=z) (I:=I) (a:=λi=>⟨h i,k i⟩) (b:=λi=>⟨j i,l i⟩) (D:=D) (L:=λt=>t.1.1.1.2) (F:=λt=>t.1.1.2) (A:=λt=>t.1.2) (B:=λt=>t.2) (y':=s) (dy':=r) (df:=df) (f:=v) (x:=x) qh3 vJ ?_ ?_ (congrFun u)
 ·exact Q07 (D:=D) (z:=z) (W:=h) qh3 vJ vI
 ·exact Q07 (D:=D) (z:=z) (W:=j) qh3 vJ here
omit hx in
set_option maxHeartbeats 560000 in
lemma Hv(hb:KY1 b){y:∀i,Batch<|prod (a i)<|b i}(hy:Boxed y):Boxed (λi=>(y i).high)/\Boxed (λi=>(y i).low):=by
 obtain⟨h,k,rfl⟩:=ha.pack;obtain⟨j,l,rfl⟩:=hb.pack;obtain⟨s,r,rfl⟩:=hy.sections;let D:=wLC (wLC (wLC (wLC pS I) z.f) h) j;refine Q1i (z:=z) (I:=I) (a:=λi=>⟨h i,k i⟩) (b:=λi=>⟨j i,l i⟩) (D:=D) (L:=λt=>t.1.1.1.2) (F:=λt=>t.1.1.2) (A:=λt=>t.1.2) (B:=λt=>t.2) (y':=s) (dy':=r) qh3 vJ ?_ ?_
 ·exact Q07 (D:=D) (z:=z) (W:=h) qh3 vJ vI
 ·exact Q07 (D:=D) (z:=z) (W:=j) qh3 vJ here
lemma Gv:Boxed (λi=>(x i).press):=by refine(Hv ha ha (Fv ha hx ha (f:=λ _=>HX.Knobs.id _) ?_)).1;obtain⟨h,_,rfl⟩:=ha.pack;unfold Boxed;(exact YY0 (wLC (wLC (wLC pS I) z.f) h) _)
lemma Q0K:qlR x:=by obtain⟨h,j,rfl⟩:=ha.pack;obtain⟨k,dx,rfl⟩:=hx.sections;let D:=wLC (wLC (wLC pS I) z.f) h;refine Q0s (z:=z) (I:=I) (a:=λi=>⟨h i,j i⟩) (dx:=dx) (x:=k) (D:=D) (L:=λt=>t.1.1.2) (F:=λt=>t.1.2) (A:=λt=>t.2) vJ vI ?_;exact Q07 (D:=D) (z:=z) (W:=h) vJ vI here
lemma zNR(h:∀i,(x i).Ready):Wide (λi=>(x i).plan<|h i):=by exact⟨q6 _ _,(Q0K ha hx).2.2⟩
lemma zNQ(h:∀i,(x i).Ready){p:I->z.P}(hp:iN p):Wide (λi=>(x i).ri (p i)<|h i):=by refine⟨?_,(zNR ha hx h).x⟩;simp only[ri,AQ,qFz];obtain⟨j,k,rfl⟩:=ha.pack;obtain⟨l,dx,rfl⟩:=hx.sections;obtain⟨s,rfl⟩:=hp;let D:=wLC (wLC (wLC pS I) z.f) j;refine Q1W (z:=z) (I:=I) (a:=λi=>⟨j i,k i⟩) (dx:=dx) (x:=l) (D:=D) (L:=λt=>t.1.1.2) (F:=λt=>t.1.2) (A:=λt=>t.2) vJ vI ?_;exact Q07 (D:=D) (z:=z) (W:=j) vJ vI here
lemma qj7:iN (λi=>(x i).D4):=(Q0K ha hx).1
lemma qj8:Boxed (λi=>(x i).wrap):=(Q0K ha hx).2.1
end Batch
namespace Stamp
variable(ha:KY1 a)(hb:KY1 b){s:∀i,Stamp (a i)}(hs:Boxed s)
include ha hb hs
set_option maxHeartbeats 560000 in
lemma box_pair{t:∀i,Stamp<|b i}(ht:Boxed t):Boxed (λi=>(s i).pair<|t i):=Batch.Gv (ha.prod hb)<|Batch.box_pair ha (BF ha hs) hb<|BF hb ht
lemma qj4{f:∀i,z.sig.Arr (a i)<|b i}(hf:Boxed f):Boxed (λi=>(s i).map<|f i)/\Boxed (λi=>(s i).ker<|f i):=Batch.Hv ha hb<|Batch.Fv ha (BF ha hs) hb hf
end Stamp
end
section
open OAI.NumberTheory.RankCircuits.NSA
section
open Filter
variable{z:Input}{I:oI}
set_option maxHeartbeats 440000 in
lemma readout{q:q7->I->z.G.R}{r:I->Oracle.Read}{W:I->z.G.R->Prop}(hr:iN r)(rq:∀t i,Reads z t (r i)<|q t i)(win:∀ᶠ t in ve.around,∀i,W i<|q t i):Low.Readout (q ve) W:=by
 obtain⟨r,rfl⟩:=hr;refine⟨r,λi=>(rq _ i).approx, ?_⟩
 filter_upwards [win]with t h i
 exact⟨(rq t i).mod,(vW (W i) (rq t i).score_eq).mpr<|h i⟩
namespace Lab
abbrev lab(τ:Method z)(t:q7):Lab z:=⟨t,τ⟩
variable(τ:Method z){P:Probe}{a:P->z.sig.Wire}
lemma stable(ha:lL a){E:∀p,Plan<|a p}(h:lL E):∀ᶠ t in ve.around,∀p,((lab τ ve).zone<|E p).dim=((lab τ t).zone<|E p).dim:=by
 have j:lL (λp=>τ.Rg<|E p):=(Wide.qWl (KG6 ha) τ (Bh ha h)).legal;let r:=opack λp=>τ.Rg<|E p
 filter_upwards [ve.agreeAll r]with t ht p
 have e:=(ht p).symm;rw[opack_apply j p]at e
 exact((lab τ ve).Sg<|E p).score_eq.symm.trans
  ((vW z.G.res e).trans ((lab τ t).Sg<|E p).score_eq)
lemma window{g:I->P}(hg:iN g)(ha:lL a){U:∀i,(lab τ ve).model.Zone<|a<|g i}{V W:∀p,(lab τ ve).model.Zone<|a p}{E:∀i,Plan<|a<|g i}(h:Wide E)(e:∀i,(lab τ ve).zone (E i)=U i)(v:lL V)(w:lL W)(vw:∀p,V p<=W p)(u:∀i,V (g i)<=U i/\U i<=W (g i)):Low.Readout (λi=>(U i).dim) (λi x=>(V<|g i).dim<=x/\x<=(W<|g i).dim):=by
 obtain⟨S,s,rfl⟩:=(lab τ ve).present v;obtain⟨T,l,rfl⟩:=(lab τ ve).present w;let B:=λi=>((S<|g i).either<|E i).both<|T<|g i
 have b(i):(lab τ ve).zone (B i)=U i:=by
  simp[B,e,sup_eq_right.mpr (u i).1,(u i).2]
 have k:=(KG6 ha).pull hg
 have y:Wide B :=Wide.both k (Wide.either k ((Bh ha s).pull hg) h)<|(Bh ha l).pull hg;rw[← funext b]
 apply readout (q:=λt i=>((lab τ t).zone<|B i).dim)
  (Wide.qWl k τ y) (λt i=>(lab τ t).Sg<|B i)
 filter_upwards [stable τ ha (E:=λp=>(S p).both<|T p) (vD λ _ _ k=>((Plan.legal_both.map<|ha.map k).app<|s.map k).app<|l.map k),stable τ ha l]with t g₁ g₂ i
 specialize g₁<|g i;rw[U6,U6,inf_eq_left.mpr<|vw _]at g₁;unfold B;rw[g₁,g₂,U6,VL];exact⟨HX.Zone.dim_mono<|inf_le_inf le_sup_left vF,HX.Zone.dim_mono inf_le_right⟩
end Lab
end
open Extend
open scoped OAI.NumberTheory.EllipticRank.FQ
variable{z:Input}
structure x2{I:oI}{D:I->Obj.{0}}[∀i,wc z.G<|D i]
  (a:∀i,D i->z.sig.Wire):Prop where
 d:iN D
 legalCell (i):lL (a i)
 cells:KY1 (λp=>a (index p)<|d.slot p)
 roof:KY1 (λi=>pi<|a i)
 arrows:Boxed (λp=>single (a<|index p)<|d.slot p)
lemma qCX{I:oI}{P:Probe}{D:P->Obj.{0}}[∀p,wc z.G<|D p]{a:∀p,D p->z.sig.Wire}{g:I->P}(hg:iN g)(hD:lL D)(ha:lL a):x2 (λi=>a<|g i):=by
 have k:=hD.internal;have l:=k.comp hg;have u:∀p,Testable (D p):=λp=>dby z.G<|D p
 have:=k.testable_extend;have v:=k.boxed_slot.legal;have q:=k.index_internal.legal
 have w:lL (λp:Extend D=>a (index p)<|k.slot p):=vD λ _ _ h=>v1 (ha.map<|q.map h)<|v.map h
 have t:lL (λp=>z.many<|a p):=by
  refine vD λQ p m =>?_;have s:Plot (λj=>(inferInstance:wc z.G (D<|p j))):=by exact vd _
  exact v1 (v1 (v1 z.legal_many.plot (hD.map m)) s)<|ha.map m
 have r:lL (λp => @Input.single z (D p)<|a p):=by
  refine vD λQ p m =>?_;have s:Plot (λj=>(inferInstance:wc z.G (D<|p j))):=by exact vd _
  exact v1 (v1 (v1 z.legal_single.plot (hD.map m)) s)<|ha.map m
 have x:lL (λp:Extend D=>single (a<|index p)<|k.slot p):=vD λ _ _ h=>v1 (r.map<|q.map h)<|v.map h
 exact⟨l,λi=>ha.app<|v2<|g i,k.internal_slot_pull (F:=λp j=>(a p j).val) (KG6 w) (hg.comp l.index_internal) l.boxed_slot,(KG6 (a:=λp=>pi<|a p) t).pull hg,k.boxed_slot_pull (y:=λp=>single<|a p) x.isBoxed (hg.comp l.index_internal) l.boxed_slot⟩
section
open NSA.Transfer NSA.ShelfModel
section
variable{I:oI}{Γ:Type*}{C:Z8 Γ}{F:Γ->Frame}{L:Γ->Type _}
 {A:∀t,L t->Shape (F t).g} {R:∀t,L t->Type} (hI:Val C I L) (hF:Val C z.f F)
 {u:Arr I (nF Type)} (hu:Val C u R)
include hu in
lemma Q04(i:I):Val (pT C i hI) (u i) (a:=λ _=>Type) (λt=>R t.1 t.2):=⟨λg=> db2 (hI.get g.1) (rep_std _ Type) (hu.get g.1) g.2⟩
variable{w:I->z.sig.Wire}
 (ha:∀i,Val (pT C i hI) (w i).val (a:=λt=>Shape (F t.1).g) (λt=> A t.1 t.2))
 {X:∀t,∀i:L t,Bundle (F t).C.tokens<|A t i}
 {x:ISections λi=>qhJ<|w i} {dx:iN λi=>qhJ<|w i}
 (hx:Val C x X)
 {v:ISections λi=>Arr (u i)<|Batch.iR z} {dv:iN λi=>Arr (u i)<|Batch.iR z}
 {V:∀t,∀i:L t,R t i->((a:Shape (F t).g)×Bundle (F t).C.tokens a)} (hv:Val C v V)
include hF hu ha
include hx hv in
lemma Q1B :Boxed (λi=>Batch.gather (dv.sec v i)<|dx.sec x i):=by
 classical
 unfold Boxed;refine YY0 C _ (a:=⟨_,hI⟩) (b:=⟨_,vM⟩) (p:=?_)
 refine⟨λt=>GermKit.D.mk _ (if h:Finite (R t.1 t.2) then
     letI := @vl (R t.1 t.2) h
     Batch.Ze (X t.1 t.2) (Bundle.pi λi=>(V t.1 t.2 i).2)
   else X t.1 t.2),?_⟩
 intro i;apply vL;apply w4
 ·exact vC<|w4 (pR hF)<|ha i
 · apply vL;apply v0;apply v0;exact v0 (w4 (pR hF)<|ha i) (Q04 hI hu i)
   · refine Q05 (h:=hI) (r:=hv) ?_ rfl vT
     intro j;apply Wide.Q01;apply w4;exact Q04 hI hu j;exact vC<|w3<|pR hF;rfl
   exact Q0A (dx:=dx) hI hF ha hx i
   all_goals rfl
 all_goals rfl
lemma Q1A :Boxed (λi=>Batch.gather (dv.sec v i)<|dx.sec x i):=by
 let N:=pT C x<|Q0B hI hF ha
 let M:=pT N v (Q00 (T:=λt=>R t.1.1 t.2->((a:Shape (F t.1.1).g)×Bundle (F t.1.1).C.tokens a)) (pR hI) (by
  intro j;apply Wide.Q01;apply w4;exact Q04 (pR hI) (pR hu) j;exact vC<|w3<|pR<|pR hF
  rfl))
 refine Q1B (z:=z) (I:=I) (C:=M) (L:=λt=>L t.1.1) (F:=λt=>F t.1.1)
  (A:=λt=>A t.1.1) (R:=λt=>R t.1.1) (u:=u) (w:=w)
  (x:=x) (dx:=dx) (v:=v) (dv:=dv) (X:=λt=>t.1.2) (V:=λt=>t.2)
  (pR<|pR hI) (pR<|pR hF) (pR<|pR hu) ?_ vI here
 exact Q02 (a:=w) (D:=N) (A:=λt=>A t.1) (pR hI) (pR hF)<|Q02 hI hF ha
end
variable{I:oI}{Γ:Type*}{C:Z8 Γ}{L:Γ->Type _}{R:∀t,L t->Type}
 {u:Arr I (nF Type)} (hI:Val C I L) (hu:Val C u R)
variable{q:ISections (λi=>HFinset (u i))}
 {dq:iN λi=>HFinset<|u i} {Q:∀t,∀i:L t,Finset<|R t i}
include hI hu in
lemma Q0a :Val C (ISections (λi=>HFinset<|u i)) (a:=λ _=>Type _) (λt=>∀i,Finset<|R t i):=by refine Q00 (T:=λt=>Finset<|R t.1 t.2) hI ?_;intro i;exact Wide.Q01 (w3<|Q04 hI hu i) rfl
include hu in
lemma Q0Z(hq:Val C q Q)(i:I):Val (pT C i hI) (dq.sec q i) (a:=λt=>Finset<|R t.1 t.2) (λt=>Q t.1 t.2):=by refine Q05 (h:=hI) (r:=hq) ?_ rfl vT;intro j;exact Wide.Q01 (w3<|Q04 hI hu j) rfl
section
variable{J:Obj.{1}}{B:Γ->Type 1}(hj:Val C J B)
 {g:ISections (λi=>Arr (u i)<|HFinset J)}
 {dg:iN λi=>Arr (u i)<|HFinset J}
 {G:∀t,∀i:L t,R t i->Finset (B t)}
include hI hu hj
lemma Q1E(hq:Val C q Q)(hg:Val C g G):iN (λi=>Engine.splice (dq.sec q i)<|dg.sec g i):=by
 classical
 refine YY0 C _ (a:=⟨_,hI⟩) (b:=⟨_,vC<|w3 hj⟩) (p:=?_);refine⟨λt=>(Q t.1 t.2).biUnion<|G t.1 t.2,?_⟩;intro i;apply vL;apply v0;apply v0;apply w4
 ·exact Q04 hI hu i
 ·exact pR hj
 ·exact Q0Z (dq:=dq) hI hu hq i
 · refine Q05 (h:=hI) (r:=hg) ?_ rfl vT
   intro j;apply Wide.Q01;apply w4;exact Q04 hI hu j;exact vC<|w3<|pR hj;rfl
 all_goals rfl
lemma Q1D :iN (λi=>Engine.splice (dq.sec q i)<|dg.sec g i):=by
 let N:=pT C q<|Q0a hI hu
 let M:=pT N g (Q00 (T:=λt=>R t.1.1 t.2->Finset (B t.1.1)) (pR hI) (by
  intro j;apply Wide.Q01;apply w4;exact Q04 (pR hI) (pR hu) j;exact vC<|w3<|pR<|pR hj
  rfl))
 exact Q1E (I:=I) (J:=J) (C:=M) (L:=λt=>L t.1.1) (B:=λt=>B t.1.1)
  (R:=λt=>R t.1.1) (u:=u) (q:=q) (dq:=dq) (g:=g) (dg:=dg) (Q:=λt=>t.1.2) (G:=λt=>t.2)
  (pR<|pR hI) (pR<|pR hu) (pR<|pR hj) vI here
end
lemma Q1C{J:Obj.{1}}{d:I->Obj.{0}}(hd:iN d)[∀i,wg<|d i]{g:∀i,Arr (d i)<|HFinset J}(hg:Boxed g):iN (λi=>Engine.gather<|g i):=by
 have j:=RichRules.univ_boxed hd;obtain⟨h,rfl⟩:=hd;obtain⟨k,dg,rfl⟩:=hg.sections;obtain⟨l,dq,e⟩:=j.sections;simp only[Engine.gather_splice,λi=>congrFun e i];let C:=wLC (wLC (wLC pS I) J) h
 exact Q1D (I:=I) (C:=C) (u:=h) (L:=λt=>t.1.1.2) (B:=λt=>t.1.2) (R:=λt=>t.2)
  (q:=l) (dq:=dq) (g:=k) (dg:=dg) vJ here vI
section
variable{F:Γ->Frame}(hf:Val C z.f F){s:ISections λi=>u i}{ds:iN λi=>u i}
include hI hu hf
lemma Q0x{S:∀t,∀i:L t,R t i}(hs:Val C s S):iN (λi=>channel (abc z)<|ds.sec s i):=by
 refine YY0 C _ (a:=⟨_,hI⟩) (b:=⟨_,vC<|w3<|u0 z hf⟩) (p:=?_);refine⟨λt=>Alphabet.channel (letters<|F t.1) (R t.1 t.2)<|S t.1 t.2,?_⟩;intro i;apply vL;apply v0;apply w4;exact u0 z<|pR hf;exact Q04 hI hu i;exact Q05 (h:=hI) (r:=hs) (Q04 hI hu) rfl vT
 all_goals rfl
lemma Q0w :iN (λi=>channel (abc z)<|ds.sec s i):=by
 let N:= pT C s<|Q00 (T:=λt=>R t.1 t.2) hI<|Q04 hI hu
 exact Q0x (C:=N) (I:=I) (z:=z) (u:=u) (s:=s) (ds:=ds)
  (L:=λt=>L t.1) (R:=λt=>R t.1) (F:=λt=>F t.1) (S:=λt=>t.2)
  (pR hI) (pR hu) (pR hf) here
end
lemma Q0v{d:I->Obj.{0}}(hd:iN d){s:∀i,d i}(hs:Boxed s):iN (λi=>channel (abc z)<|s i):=by
 obtain⟨u,rfl⟩:=hd;obtain⟨h,ds,rfl⟩:=hs.sections;let C:=wLC (wLC (wLC pS I) z.f) u
 exact Q0w (I:=I) (C:=C) (u:=u) (L:=λt=>t.1.1.2) (F:=λt=>t.1.2) (R:=λt=>t.2)
  (s:=h) (ds:=ds) vJ here vI
variable{F:Γ->Frame}{A:∀t,L t->Shape (F t).g}{w:Z7 I z.shapes}
 {pa:∀i,z.G.Mod<|z.vol<|w i}
 {xx:ISections λi=>Arr (u i)<|exprs<|socket (z:=z) ⟨w i,pa i⟩}
 {dx:iN λi=>Arr (u i)<|exprs<|socket (z:=z) ⟨w i,pa i⟩}
 {X:∀t,∀i:L t,R t i->(letters<|F t).Expr (port (F t)<|A t i)}
 (hf:Val C z.f F) (hw:Val C w A)
include hI hu hf hw
lemma Q0T(i:I):Val (pT C i hI) (Arr (u i)<|exprs<|socket (z:=z) ⟨w i,pa i⟩) (a:=λ _=>Type _) (λt=>R t.1 t.2->(letters<|F t.1).Expr (port (F t.1)<|A t.1 t.2)):=by apply Wide.Q01;apply w4;exact Q04 hI hu i;exact Wide.Q09 hI hf hw i;rfl
lemma Q1L(hq:Val C q Q)(hx:Val C xx X):Boxed (λi=>Expr.sum (dq.sec q i)<|dx.sec xx i):=by
 unfold Boxed;refine YY0 C _ (a:=⟨_,hI⟩) (b:=⟨_,vM⟩) (p:=?_);refine⟨λt=>GermKit.D.mk _ (∑ j∈Q t.1 t.2,X t.1 t.2 j),?_⟩;intro i;apply vL;apply w4
 ·exact Wide.Q09 hI hf hw i
 · apply vL;apply v0;apply v0;apply v0;apply w4;exact Q04 hI hu i;exact u0 z (pR hf)
   ·exact vL (w4 (pR hf)<|Wide.Q06 hI hf hw i) rfl vT
   exact Q0Z (dq:=dq) hI hu hq i;exact Q05 (h:=hI) (r:=hx) (Q0T hI hu hf hw) rfl vT
   all_goals rfl
 all_goals rfl
lemma Q1K :Boxed (λi=>Expr.sum (dq.sec q i)<|dx.sec xx i):=by
 let N:=pT C q<|Q0a hI hu
 let M:=pT N xx<|Q00 (T:=λt=>R t.1.1 t.2->(letters<|F t.1.1).Expr (port (F t.1.1)<|A t.1.1 t.2)) (pR hI)<|Q0T (pR hI) (pR hu) (pR hf)<|pR hw
 exact Q1L (C:=M) (I:=I) (z:=z) (w:=w) (pa:=pa) (u:=u) (xx:=xx) (dx:=dx) (q:=q) (dq:=dq)
  (Q:=λt=>t.1.2) (X:=λt=>t.2) (pR<|pR hI) (pR<|pR hu) (pR<|pR hf) (pR<|pR hw) vI here
end
namespace x2
variable{I:oI}{D:I->Obj.{0}}[∀i,wc z.G (D i)]
 {a:∀i,D i->z.sig.Wire}
variable(h:x2 a)
omit [∀i,wc z.G<|D i]in
private lemma gather{a:I->z.sig.Wire}(ha:KY1 a)(hd:iN D){v:∀i,(Arr (D i)<|Batch.iR z)}(hv:Boxed v):Boxed (λi=>Batch.gather (v i)<|Batch.pad<|a i):=by
 have k:=Stamp.BF ha<|Stamp.Ba ha;obtain⟨h,l,rfl⟩:=ha.pack;obtain⟨j,rfl⟩:=hd;obtain⟨s,dv,rfl⟩:=hv.sections;obtain⟨r,dx,p⟩:=k.sections;unfold Batch.pad;simp only[λi=>congrFun p i];let C:=wLC (wLC (wLC (wLC pS I) z.f) h) j
 refine Q1A (z:=z) (I:=I) (C:=C) (u:=j) (w:=λi=>⟨h i,l i⟩)
  (L:=λt=>t.1.1.1.2) (F:=λt=>t.1.1.2) (A:=λt=>t.1.2) (R:=λt=>t.2)
  (x:=r) (dx:=dx) (v:=s) (dv:=dv) qh3 vJ here ?_
 exact Q07 (D:=C) (z:=z) (W:=h) qh3 vJ vI
lemma stamps{s:∀i j,Stamp<|a i j}(hs:Boxed (λp=>s (index p)<|h.d.slot p)):Boxed (λi=>Stamp.many<|s i):=Batch.Gv h.roof<|gather h.roof h.d<|Boxed.pack h.d (q6 _ _)<|Batch.qj8 h.cells<|Stamp.BF h.cells hs
private lemma launch{a:I->z.sig.Wire}(ha:KY1 a)(hd:iN D){x:∀i,(Arr (D i)<|exprs<|socket<|a i)}(hx:Boxed x):Boxed (λi =>haveI:=z.G.small_hFinite (D i);Expr.sum (HFinset.univ<|D i)<|x i):=by
 have j:∀i,wg (D i):=λi=>z.G.small_hFinite<|D i;have h:=RichRules.univ_boxed hd;obtain⟨w,pa,rfl⟩:=ha.pack;obtain⟨u,rfl⟩:=hd;obtain⟨xx,dx,rfl⟩:=hx.sections;obtain⟨q,dq,e⟩:=h.sections;simp only[λi=>congrFun e i];let C:=wLC (wLC (wLC (wLC pS I) z.f) w) u
 exact Q1K (C:=C) (I:=I) (z:=z) (w:=w) (pa:=pa) (u:=u) (xx:=xx) (dx:=dx) (q:=q) (dq:=dq)
  (L:=λt=>t.1.1.1.2) (F:=λt=>t.1.1.2) (A:=λt=>t.1.2) (R:=λt=>t.2) qh3 here vJ vI
private lemma qFw(hd:iN D){g:∀i,(Arr (D i)<|HFinset<|claims<|abc z)}(hg:Boxed g):iN (λi=>Engine.gather<|g i):=by letI:∀i,wg (D i):=λi=>z.G.small_hFinite<|D i;exact Q1C hd hg
lemma plan{E:∀i j,Plan<|a i j}(L:∀i,lL<|E i)(he:Wide (λp=>E (index p)<|h.d.slot p)):Wide (λi=>QV (E i) (h.legalCell i)<|L i):=by
 have k:iN (λp=>channel (abc z)<|h.d.slot p):=Q0v (h.d.comp h.d.index_internal) h.d.boxed_slot
 refine⟨qFw h.d<|Boxed.pack h.d (q6 _ _) (Wide.Wc he.g k).boxed,launch h.roof h.d (Boxed.pack h.d ?_ (Wide.send h.cells (h.roof.pull h.d.index_internal) (Wide.enter h.cells he.x k) h.arrows))⟩
 suffices v:∀b:I->z.sig.Wire,KY1 b->iN (λi=>exprs<|socket<|b i) from
  v _ h.roof
 intro b y;obtain⟨w,pa,rfl⟩:=y.pack;let C:=wLC (wLC (wLC pS I) z.f) w;refine YY0 C _ (a:=⟨_,vJ⟩) (b:=⟨_,vM⟩) (p:=?_)
 exact⟨_,Wide.Q09 (z:=z) (I:=I) (D:=C) (w:=w) (pa:=pa) (L:=λt=>t.1.1.2) (F:=λt=>t.1.2) (A:=λt=>t.2) vJ vI here⟩
lemma qQt{s:∀i j,Stamp<|a i j}(hs:Boxed (λp=>s (index p)<|h.d.slot p))(i):lL (s i):=(h.d.boxed_slot_pull hs (u:=λ _=>i) (q6 _ i) (k:=λj=>j) (show iN (λj:D i=>j) from⟨iid _,funext λ _=>by simp⟩).boxed).legal
lemma gY{E:∀i j,Plan<|a i j}(he:Wide (λp=>E (index p)<|h.d.slot p))(i):lL (E i):=Wide.qND (h.legalCell i) ⟨h.d.internal_slot_pull (F:=λi j=>(E i j).g) he.g (u:=λ _=>i) (q6 _ i) (k:=λj=>j) (show iN (λj:D i=>j) from⟨iid _,funext λ _=>by simp⟩).boxed,h.d.boxed_slot_pull (y:=λi j=>(E i j).x) he.x (u:=λ _=>i) (q6 _ i) (k:=λj=>j) (show iN (λj:D i=>j) from⟨iid _,funext λ _=>by simp⟩).boxed⟩
end x2
end
section
open OAI.NumberTheory.RankCircuits.NSA.Pin21
variable{z:Input}{I:oI}
section
variable{a b:I->z.sig.Wire}
def gX{z:Input}{I:oI}(d:I->(nF ℝ)){a:I->z.sig.Wire}(U:∀i,(C z).Zone<|a i):=∃s:∀i,Stamp<|a i,Boxed s/\∀i,(s i).Calls (d i)<|U i
def Flash{z:Input}{I:oI}{a:I->z.sig.Wire}(U:∀i,(H z).Zone<|a i):=∃E:∀i,Plan<|a i,Wide E/\∀i,(ambient z).zone (E i)=U i
namespace gX
variable{d:I->(nF ℝ)}{U:∀i,(C z).Zone (a i)}
lemma mono(h:gX d U){e:I->(nF ℝ)}(l:∀i,d i<=e i):gX e U :=let ⟨s,k,u⟩:=h;⟨s,k,λi=>(u i).mono<|l i⟩
lemma pull(h:gX d U){J:oI}{g:J->I}(hg:iN g):gX (λj=>d<|g j) (λj=>U<|g j):=let ⟨_,k,u⟩:=h;⟨_,k.pull hg,λ _=>u _⟩
lemma split(p q:IPred I)(pq:∀i,i∈q↔i∉p)(l:gX (λj:ISub p=>d<|ival j) (λj=>U<|ival j))(r:gX (λj:ISub q=>d<|ival j) (λj=>U<|ival j)):gX d U:=by have:q=otherSide p:=ipred_ext (λi=>(pq i).trans mem_other.symm);subst q;obtain⟨s,h,u⟩:=l;obtain⟨t,b,v⟩:=r;obtain⟨x,rfl,rfl⟩:=reunite (λi=>Stamp<|a i) p s t;exact⟨x,Boxed.split p h b,ival_cover p u v⟩
open Classical in
lemma piece{dV dW:I->(nF ℝ)}{V W:∀i,(C z).Zone<|a i}(p:I->Prop)(hp:IsPredicate p)(e:∀i,p i->U i=V i/\dV i<=d i)(f:∀i, ¬p i->U i=W i/\dW i<=d i)(l:gX dV V)(r:gX dW W):gX d U:=by
 obtain⟨s,a,u⟩:=l;obtain⟨t,b,v⟩:=r;refine⟨_,Boxed.ifRule p _ _ hp a b,λi =>?_⟩
 split_ifs with h
 ·rw[(e i h).1];exact(u i).mono (e i h).2
 ·rw[(f i h).1];exact(v i).mono (f i h).2
end gX
namespace Flash
variable{U:∀i,(H z).Zone (a i)}
lemma pull(h:Flash U){J:oI}{g:J->I}(hg:iN g):Flash (λj=>U<|g j):=let ⟨_,k,u⟩:=h;⟨_,k.pull hg,λ _=>u _⟩
end Flash
end
end
end OAI.NumberTheory.EllipticRank.Forge
end
noncomputable section
open OAI.NumberTheory.RankCircuits renaming Growth.AlmostEq-> eG,Growth.AlmostLE-> lE,NSA.IsInternal-> iN,NSA.Legal-> lL,NSA.Obj-> oI,NSA.Pin21.askWire-> aW,NSA.Pin21.extend-> pT,NSA.Pin21.prev-> pR,NSA.Pin21.start-> pS,NSA.Scale-> sC,NSA.fixed-> nF
namespace OAI.NumberTheory.EllipticRank.Forge
open FQ Gems RankCircuits NSA Pin21 Growth Flow Press Engine HX.Knobs
section
open OAI.NumberTheory.RankCircuits.NSA.Pin21
variable{z:Input}{I:oI}
section
variable{a b:I->z.sig.Wire}
namespace Flash
variable{U:∀i,(H z).Zone (a i)}
lemma split(p q:IPred I)(pq:∀i,i∈q↔i∉p)(l:Flash (λj:ISub p=>U<|ival j))(r:Flash (λj:ISub q=>U<|ival j)):Flash U:=by have:q=otherSide p:=ipred_ext (λi=>(pq i).trans mem_other.symm);subst q;obtain⟨s,h,u⟩:=l;obtain⟨t,k,v⟩:=r;obtain⟨E,rfl,rfl⟩:=reunite (λi=>Plan<|a i) p s t;exact⟨E,⟨IsInternal.split p h.g k.g,Boxed.split p h.x k.x⟩,ival_cover p u v⟩
lemma piece{V W:∀i,(H z).Zone<|a i}{p:I->Prop}(hp:IsPredicate p)(e:∀i,p i->U i=V i)(f:∀i, ¬p i->U i=W i)(l:Flash V)(r:Flash W):Flash U:=by
 obtain⟨q,h⟩:=hp;apply split q (otherSide q) (λ _=>mem_other)
 · simp_rw [λi=>e _<|(h _).mpr<|ival_mem i]
   exact l.pull sub_val_internal
 · simp_rw [λi=>f _<|mt (h _).mp<|mem_other.mp<|ival_mem i]
   exact r.pull sub_val_internal
end Flash
end
variable{D:I->Obj.{0}}[∀i,wc z.G (D i)]{a:∀i,D i->z.sig.Wire}
open Extend
lemma gX.pi(h:x2 a){d:I->(nF ℝ)}(hd:∀i,0<=d i){U:∀i j,(C z).Zone<|a i j}(l:gX (λp=>d<|index p) (λp=>U (index p)<|h.d.slot p)):gX (λi=>d i+4) (λi=>(C z).piZone<|U i):=by
 obtain⟨t,k,m⟩:=l;let s:∀i j,Stamp (a i j):=h.d.curry t;have b:Boxed (λp=>s (index p)<|h.d.slot p):=by simpa only[s,h.d.curry_slot]
 have e:∀i j,(s i j).Calls (d i) (U i j):=by
  rw[h.d.forall_slot];simpa only[s,h.d.curry_slot]
 refine⟨_,h.stamps b,λi =>?_⟩;have l:=h.qQt b i;have v:=Stamp.Gg (h.legalCell i) l (d:=λ _=>d i)<|e i;have c:=Stamp.Tv (hd i) (e i) (h.legalCell i) l;rw[HX.Zone.pi,q9 ⟨h.legalCell i,v⟩]at c;exact c.mono (by linarith)
lemma Flash.pi(h:x2 a){U:∀i j,(H z).Zone<|a i j}(l:Flash (λp=>U (index p)<|h.d.slot p)):Flash (λi=>(H z).piZone<|U i):=by
 obtain⟨F,k,m⟩:=l;let E:∀i j,Plan (a i j):=h.d.curry F;have b:Wide (λp=>E (index p)<|h.d.slot p):=by simpa only[E,h.d.curry_slot]
 have e:∀i j,(ambient z).zone (E i j)=U i j:=by
  rw[h.d.forall_slot];simpa only[E,h.d.curry_slot]
 exact⟨_,h.plan (h.gY b) b,λi=>by simp only[Lab.zPk,e]⟩
end
section
open OAI.NumberTheory.RankCircuits.NSA
section
variable{z:Input}
lemma Flash.supply{I:oI}[Testable I]{a:I->z.sig.Wire}{U:∀i,(H z).Zone<|a i}(ha:lL a)(h:lL U):Flash U:=let ⟨E,l,e⟩:=(ambient z).present h
 ⟨E,Bh ha l,congrFun e.symm⟩
abbrev qIj(z:Input):Low.Hot (H z) where
 Fast _ _ U:=Flash U
 mono h _:=h
 pull _ hg h:=Flash.pull h hg
 piece _ hp e f:=Flash.piece hp (λi h=>(e i h).1) (λi h=>(f i h).1)
 split:=Flash.split
 sparse ha:=by
  rintro⟨_,s,k⟩
  have:=s.qND ha
  rw[← funext k];apply dbS.mp
  exact v1 (v1 ((ambient z).legal_zone _)<|dbS.mpr ha)
    (dbS.mpr this)
 bot ha:=Flash.supply ha (vD λ _ _ k=>HX.Zone.legal_bot.map<|ha.map k)
 prod _ _ _ hg ha hb:=by
  rintro⟨_,s,k⟩ ⟨_,t,l⟩
  exact⟨_,Wide.pair ((KG6 ha).pull hg) ((KG6 hb).pull hg) s t,
    λi=>by rw[Lab.zone_pair,k,l]⟩
 imageKer _ _ _ hg ha hb hf:=by
  rintro⟨_,s,k⟩;have a:=(KG6 ha).pull hg;have b:=(KG6 hb).pull hg;have l:=hf.isBoxed.pull hg
  exact⟨⟨_,Wide.map a b s l,λi=>by rw[Lab.J9,k]⟩,
    ⟨_,Wide.ker a b s l,λi=>by rw[Lab.ER,k]⟩⟩
 pi _ _ hg hD ha _ h:=
  let l:=qCX hg hD ha
  Flash.pi l<|h _ l.d.index_internal _ l.d.boxed_slot
 window _ _ _ _ hg ha hu:=
  let ⟨_,s,k⟩:=hu
  Lab.window _ hg ha s k
 supply:=Flash.supply
 reset h:=h
 roll g _ _ _ hg ha ht:=by
  obtain⟨d,j,e⟩:=Motor.Ya ht
  have l:iN (λi=>(d<|g i).val):=
    (Legal.internal (f:=λp=>(d p).val) (vD λ _ _ k=>plot_val<|j.map k)).comp hg
  rintro⟨_,s,k⟩ ⟨_,u,v⟩;have a:=(KG6 ha).pull hg
  refine⟨⟨_,Wide.run a s l,λi =>?_⟩,
    ⟨_,Wide.pre a s u l,λi =>?_⟩⟩
  · rw[Lab.Nr,k,Motor.SW]
    exact Tick.Sk _ _ _ (e _).symm
  · rw[Lab.Mr,k,v,Motor.ziz]
    exact Tick.Pk _ _ _ _ (e _).symm
end
open OAI.NumberTheory.RankCircuits.Growth NSA.Transfer NSA.Transfer.Prog NSA.Tiny
abbrev zz6(z:Input):Low.Compiler (C z) where
 Fast:=gX
 mono h:=gX.mono h
 pull _ hg h:=gX.pull h hg
 piece:=gX.piece
 split:=gX.split
 sparse ha:=by
  rintro⟨_,s,k⟩;exact Stamp.Gg ha s.legal k
 bot ha:=⟨_,Stamp.Ba<|KG6 ha,λ _=>Stamp.zbS⟩
 prod g _ _ hg ha hb:=by
  rintro⟨_,s,k⟩ ⟨_,t,l⟩
  exact⟨_,Stamp.box_pair ((KG6 ha).pull hg) ((KG6 hb).pull hg) s t,
    λi=>((k i).pair<|l i).mono (by linarith)⟩
 imageKer g f _ hg ha hb hf:=by
  rintro⟨_,s,k⟩
  obtain⟨u,v⟩:=Stamp.qj4 ((KG6 ha).pull hg)
    ((KG6 hb).pull hg) s<|hf.isBoxed.pull hg
  exact⟨⟨_,u,λi=>((k i).map _).mono (by linarith)⟩,
    ⟨_,v,λi=>((k i).ker _).mono (by linarith)⟩⟩
 pi _ _ hg hD ha hd h:=
  let l:=qCX hg hD ha
  gX.pi l hd<|h _ l.d.index_internal _ l.d.boxed_slot
 window _ _ _ _ hg ha hu hv hw vw u:=by
  obtain⟨s,b,k⟩:=hu;have f:=(KG6 ha).pull hg
  exact Lab.window _ hg ha (Batch.zNR f (Stamp.BF f b) (λi=>(k i).ready))
    (λi=>(k i).eq) hv hw vw u
variable{z:Input}
open Wide
private lemma qj2{I:oI}{a:I->z.sig.Wire}(ha:KY1 a){s:∀i,Stamp<|a i}(hs:Boxed s){d:I->(nF ℝ)}(hd:iN d):Boxed (λi=>(s i).cB<|d i):=by
 classical
 unfold Stamp.cB;refine Boxed.ifRule (D:=λi=>stamps<|a i) (λi=> Stamp.Valid (d i)<|s i) s (λi=>Stamp.pad<|a i) ?_ hs (Stamp.Ba ha);obtain⟨w,pa,rfl⟩:=ha.pack;obtain⟨ss,ds,rfl⟩:=hs.sections;obtain⟨dd,rfl⟩:=hd;let D:=wLC (wLC (wLC (wLC pS I) z.f) w) dd
 exact Q1o (D:=D) (z:=z) (I:=I) (w:=w) (pa:=pa) (ss:=ss) (ds:=ds) (dd:=dd)
  (L:=λt=>t.1.1.1.2) (F:=λt=>t.1.1.2) (A:=λt=>t.1.2) (B:=λt=>t.2) qh3 vJ vI here
abbrev qpe(z:Input):Low.Cold (C z) where
 toCompiler:=zz6 z
 A:=z.A
 pos:=by(linarith only[(Input.age_size z).left])
 supply ha h:=
  let ⟨n,s,hs,k⟩:=Stamp.present ha h
  ⟨n,s,hs.isBoxed,k⟩
 catalog {P d a} hd ha hr:=by
  have e(p) (s:Stamp (a p)):=
   Stamp.Rq (hr p).1 s
  refine⟨{
   code:=λp=>stamps<|a p
   intern:=Legal.internal (vD λ _ _ k =>
    Transfer.Prog.plot_readType ((ρ:(_:Unit)×Frame)×Shape ρ.2.g) (λρ=>Coin ρ.1.2 ρ.2)
     (vU ((_:Unit)×Frame) (λρ=>Shape ρ.2.g)
      (e:=λ _=>(pT pS z.f vM).e)
      constPlot<|plot_val<|ha.map k))
   zone:=λp s=>(Stamp.cB (d p) s).batch.zone<|(e p s).ready (hr p).2
   fast:=λ _ _ j v=>⟨_,qj2 ((KG6 ha).pull j) v<|hd.comp j,
    λi=>⟨(e _ _).ready (hr _).2,(e _ _).2,rfl⟩⟩
   cover:= ?_ }⟩
  rintro I g Z j ⟨s,hs,k⟩;exact⟨s,hs,λi=>by simpa[Stamp.cB,(k i).valid]using! (k i).eq⟩
end
section
open OAI.NumberTheory.RankCircuits.NSA.Pin21 OAI.NumberTheory.RankCircuits.NSA OAI.NumberTheory.RankCircuits.Growth
private lemma qkD{g:Grid}{C:Catalog g}{a:Shape g}{ι:Type}[Fintype ι](s t:ι->C.Key)(e:a.Iso ((SlotList.ofFamily s).bundle C))(f:a.Iso ((SlotList.ofFamily t).bundle C))(st:∀i,s i=t i)(h:∀u i,HEq (e u i)<|f u i):(⟨_,e⟩:Bundle C a)=⟨_,f⟩:=by obtain rfl:=funext st;have:e=f:=LinearEquiv.ext (λu=>funext λi=>eq_of_heq<|h u i);rw[this]
section
variable(F:Frame){a b:Shape F.g}
abbrev j9(x:Bundle F.C a):Bundle F.C.tokens a:=⟨x.l.map Catalog.Tok.seed,x.coords⟩
lemma zi5(x:Bundle F.C a)(y:Bundle F.C b):j9 F (x.prod y)=(j9 F x).prod (j9 F y):=by
 refine qkD _ _ (j9 F<|x.prod y).coords ((j9 F x).prod<|j9 F y).coords ?_ ?_
 ·rintro(_|_) <;> rfl
 ·rintro _ (_|_) <;> rfl
def qZ6(x:Bundle F.C a):Ctx.Reindex ((j9 F x).ctx.prod (j9 F x).ctx) (F.C.offer.ctx<|x.ctx.prod x.ctx):=⟨.refl _,.refl _,by rintro(_|_) <;> rfl,by rintro(_|_) _ <;> rfl⟩
lemma zi6{x:Bundle F.C a}{y:Bundle F.C b}{f:a.Hom b}(h:Projects x y f):(j9 F x).ctx.Project (j9 F y).ctx (liftHom f):=by
 obtain⟨i,s,e⟩:=h;let t(k:F.C.Key):F.C.tokens.Slot:= .key (.seed k);refine⟨i,λj=>vW t (s j).symm,?_⟩
 have v{k l} (h:k=l) (p:(F.C.shape k).Label) (q:(F.C.shape l).Label)
   (g:∀r,cast (vW (λk=>(F.C.shape k).Sig) h) (p r)=q r):(⟨t k,p⟩:Sigma F.C.tokens.Sym)=⟨t l,q⟩:=by
  subst k;rw[show p=q from funext g]
 exact λu j=>(v (s j) (λr=>x.coords (u r)<|i j) (λr=>y.coords (f<|u r) j) (λr=>e (u r) j)).symm
end
variable{z:Input}{a b:z.sig.Wire}
abbrev Q0C(x:z.Ore a):=pT (pT (pT pS z.f vM) a.val<|vC<|w3 here) x<|vC<|w4 vI here
abbrev Q0X(x:z.Ore a)(b:z.Reg):=pT (pT (pT (pT pS z.f vM) a.val<|vC<|w3 here) b.val<|vC<|w3 vI) x<|vC<|w4 vJ vI
abbrev Q0W(x:z.Ore a)(y:z.Ore b):=pT (Q0X x b) y<|vC<|w4 qh3 vI
def x3(x:z.Ore a):Batch a:=(by refine(imB1 (Q0C x) _).pick ?_;exact(λh=>j9 h.1.1.2 h.2))
lemma Gp(x:z.Ore a)(y:z.Ore b):x3 (z.prodOre x y)=(x3 x).pair (x3 y):=by (refine(w6 (Q0W x y) _) ?_;intro K);exact zi5 ..
section
variable{x:z.Ore a}
lemma mY:(x3 x).count=z.countOre x:=by(refine(w6 (Q0C x) _) ?_;intro K);rfl
lemma wD(h:z.Fine x):(x3 x).Ready:=by
 refine Batch.ready _ (mY.symm ▸ h) ?_ ?_
 · have:(x3 x).depth<=0:=by
    (refine(aW (Q0C x) _ (d:=?_)).use ?_;(constructor;(apply leAt;(exact wi<|v0 (w4 vJ vI)<|wi<|v0 (w4 vJ vI) here);apply vM));rintro⟨⟨⟨_,F⟩,a⟩,x⟩)
    exact(bB ..).mpr ⟨vF,λ _=>le_of_eq ddF⟩
   rw[vt this<|Batch.depth_nn _];exact Grow.zero _
 · (refine(aW (Q0C x) _ (d:=?_)).use ?_;(constructor;(exact dde<|v0 (w4 vJ vI)<|wi<|v0 (w4 vJ vI) here));rintro⟨⟨⟨_,F⟩,a⟩,x⟩);exact λ _=>F.vol_le _
lemma zEb(h:(x3 x).Ready):z.Fine x:=by rw[Input.Fine, <- mY];exact h.count
lemma zEf(ω:q7)(h:z.Fine x):Reads z ω (iconst _<|z.normOre x) ((x3 x).rate ω):=by
 refine((wD h).rate_reads ω).pull (Oracle.bounded_const _) on_true ?_;intro w _
 have : |(x3 x).stage.rateRead w-z.normOre x| <= z.countOre x*z.M⁻¹:=by
  rw[internal_abs];refine(aW (pT (Q0C x) w vM) _ (d:=?_)).use ?_
  · constructor;(apply leAt;(apply mapV;(apply mapV₂;(apply vL;(iterate 4 apply v0);apply v3;apply vM;apply vM;(apply vL;apply w4;exact qh3;(apply vL;apply v0;apply w4;exact qh3;exact vJ;(apply vL;apply v0;apply w4;exact qh3;exact vJ;exact vI;rfl;rfl);rfl;rfl);rfl;rfl);exact here;rfl;rfl);(apply vL;apply v0;apply w4;exact qh3;exact vJ;exact vI;rfl;rfl)));(apply mapV₂;(apply vL;apply v0;apply w4;exact qh3;exact vJ;exact vI;rfl;rfl);(apply mapV;(apply vL;apply w3;exact qh3;rfl;rfl))))
  rintro⟨⟨⟨⟨_,F⟩,a⟩,x⟩,w⟩
  change |(∑ i,(F.reader.table w).rate (F.C.offer.slot (.key (x.l.slot i)))) -
    ∑ i,F.rate (.key (x.l.slot i))| <= _
  rw[← deb]
  refine(Finset.abs_sum_le_sum_abs ..).trans
   ((dci λ _ _=>(F.reader.blanket w).fresh _).trans_eq ?_)
  simp[SlotList.size]
 rw[iconst_apply];apply dcp;rw[vs<|z.countOre x]at this;exact((Press.maxPress z).invTiny.mul_bounded h).of_abs_bound this
lemma Hp(ω:q7)(h:z.Fine x):eG z.G.v (z.normOre x) ((x3 x).rate ω).val:=by simpa using(zEf ω h).approx
lemma mS(ω:q7)(h:z.Fine x)(r:z.Voices a):Reads z ω (z.joint x r) (((x3 x).duet r).h ω):=by
 rw[show z.joint x r=((x3 x).duet r).one.reader from ?_]
 ·exact(Scan.recOne ω _<|deJ (wD h)<|wD h).reads
 · (refine(w6 (pT (Q0C x) r<|vC<|w4 vJ vI) _) ?_;rintro⟨⟨⟨⟨_,F⟩,a⟩,x⟩,r⟩);funext w
   exact((Block.Same.tap (qZ6 F x) 1 (λu=>r.code u.1-r.code u.2) (λu=>r.code u.1-r.code u.2) (λ _ _=>Iff.rfl)).cost (v:=none) (F.reader.blanket w).toInvariant).symm
lemma WE{r:z.Voices a}:z.Clear x r↔(x3 x).Clear r:=by
 constructor
 · rintro⟨h,k⟩
   exact⟨wD h,λj=>dbI.mpr<|((mS j h r).approx.moveLe<|Hp j h).mpr<|k j⟩
 · rintro⟨s,k⟩
   have h:=zEb s;exact⟨h,λj=>((mS j h r).approx.moveLe<|Hp j h).mp<|dbI.mp<|k j⟩
lemma clear_prod{y:z.Ore b}{r s}(hr:z.Clear x r)(hs:z.Clear y s):z.Clear (z.prodOre x y) (z.prodVoice r s):=by rw[WE,Gp];exact(WE.mp hr).pair (WE.mp hs)
open Classical
def lot(x:Batch a):(C z).Zone a:=if h:x.Ready then x.zone h else ⊥
lemma Fh{x:Batch a}(h:x.Ready):lot x=x.zone h:=dite_eq_left h
def ingot(x:z.Ore a):=lot<|x3 x
lemma b6(h:z.Fine x):ingot x=(x3 x).zone (wD h):=Fh _
open Transfer.Prog in
lemma Q0U:lL (@x3 z):=vD λ _ _ a=>vB λ _ r _ x =>YY3 ((Z:(Z:(_:PUnit.{1})×Frame)×Shape Z.2.g)×Bundle Z.1.2.C Z.2) (λZ=>Bundle (Catalog.tokens Z.1.1.2.C) Z.1.2) (λZ=>j9 Z.1.1.2 Z.2)<|YY2 _ _ (YY2 _ _ constPlot<|plot_val<|a.reindex r) x
lemma legal_ingot(z:Input):lL (λ(a:z.Reg) (x:z.Ore a) (_:z.Fine x)=>ingot x):=by
 simp +contextual only[b6];refine vD λ _ _ a=>vB λ _ r _ x=>vB λI s k _ =>?_;have u:=(a.reindex r).reindex s
 exact(((Batch.legal_zone (z:=z) I).app u).app<|((Q0U (z:=z) I).app u).app<|x.reindex s).app
  (vd λi=>wD<|k i)
lemma prod_ingot{y:z.Ore b}(hx:z.Fine x)(hy:z.Fine y):ingot (z.prodOre x y)=(ingot x).prod (ingot y):=by
 rw[ingot,Gp];exact(Fh<|(wD hx).pair<|wD hy).trans (by rw[b6 hx,b6 hy];exact Batch.zone_pair ..)
lemma proj_ingot{y:z.Ore b}(hx:z.Fine x)(f:z.Map a b)(h:z.oreProjects x y f):(ingot x).image f=ingot y:=by
 have p:(x3 x).Project (x3 y) f:=by
  (revert h;refine(w6 (pT (Q0W x y) f<|vC<|v0 (w4 qh4 qh3) vJ) _) ?_;rintro⟨⟨⟨⟨⟨⟨_,j⟩,k⟩,l⟩,x⟩,y⟩,f⟩ h);exact zi6 _ h
 rw[b6 hx,ingot,Fh<|p.ready<|wD hx];exact p.image _ _
lemma dim_ingot(h:z.Fine x):eG z.G.v (z.normOre x) (ingot x).dim.val:=by erw[b6 h,Batch.zone,Batch.QE];exact Hp _ h
lemma n5{ω:q7}{r:Oracle.Read}{y:z.G.R}{p:Oracle.Worlds->Prop}{b:nF ℝ}(h:Reads z ω r y)(hp:On z p)(g:∀w,p w->(lE z.G.v (r w) b)):lE z.G.v y.val b:=by
 have k:=hp.eval_ale ω h.bounded (Oracle.bounded_const b)
  λw t=>by rw[iconst_apply];exact g w t
 rw[Oracle.Observer.eval_const]at k;exact h.approx.symm.le.trans k
open ShelfModel Transfer Lift in
lemma Q0E{Γ:Type*}{C:Context Γ}{f:Oracle.Read}{F:Γ->Oracle.Reader}{w:Oracle.Worlds}{W:Γ->Oracle.World}(u:Val C f (a:=λ _=>Oracle.Reader) F)(v:Val C w (a:=λ _=>Oracle.World) W):Val C (ieval f w) (a:=λ _=>ℝ) (λi=>F i<|W i):=⟨λt=>db2 (rep_std _ Oracle.World) (rep_std _ ℝ) (u.get t)<|v.get t⟩
lemma ht_ingot(h:z.Fine x):lE z.G.v ((ht<|ingot x).val)<|z.feeOre x:=by
 rw[b6 h];apply n5 (Batch.W8 ..) on_true;intro w _
 have:(x3 x).D4 w<=z.feeOre x:=by
  (refine(aW (pT (Q0C x) w vM) _ (d:=?_)).use ?_;(constructor;(apply leAt;(apply Q0E;(exact wi<|v0 (w4 qh3 vJ)<|wi<|v0 (w4 qh3 vJ) vI);exact here);(exact wi<|v0 (w4 qh3 vJ) vI)));rintro⟨⟨⟨⟨_,F⟩,a⟩,x⟩,w⟩);exact dci λ _ _=>(F.reader.cap w).offer _
 exact vz this
lemma fee_ingot(h:z.Fine x)(f:z.Map a b):eG z.G.v (ve.eval<|z.feeMap x f) ((ingot x).image f).dim.val:=by rw[b6 h,show z.feeMap x f=((x3 x).scan f).one.reader from by(refine(w6 (pT (Q0X x b) f<|vC<|v0 (w4 qh3 vJ) vI) _) ?_;intro K);rfl];exact(Batch.dX ..).reads.approx
end
variable{c:z.sig.Wire}(x:Batch a)(y:z.Ore b)(test:(Arr z.Ω (z.Map (prod a b) c)))(S:(nF ℝ))
abbrev slip(F:Frame){a b c:Shape F.g}(y:Bundle F.C b)(test:F.roll.Ω->(a.prod b).Hom c)(S:ℝ):Inv.Coupon F.C F.roll:=⟨_,_,y,λ _=>_,test,S⟩
abbrev Q0L:=let w:=pT (pT (pT (pT pS z.f vM) a.val<|vC<|w3 here) b.val<|vC<|w3 vI) c.val (vC<|w3 vJ)
 let v:=pT w y<|vC<|w4 qh3 vI
 let q:=pT v test<|vC<|v0 (w3<|vC<|w3 qh4)<|vC<|v0 (w4 qh4<|wi<|v0 (w4 qh4 qh3) vJ) vI
 pT (pT q S vM) x<|vC<|w4 qh6 qh5
def charge:Oracle.Read:=(by refine(imB1 (Q0L x y test S) _).pick ?_;exact(λh w=>Inv.Coupon.ask (slip h.1.1.1.1.1.1.1.2 h.1.1.1.2 h.1.1.2 h.1.2) (Catalog.offer h.1.1.1.1.1.1.1.2.C) (h.1.1.1.1.1.1.1.2.reader.table w) h.2))
open ShelfModel Transfer in
lemma Q0u{Γ:Type*}{C:Context Γ}{d:nF ℝ}{D:Γ->ℝ}{u:Oracle.Read}{U:Γ->Oracle.Reader}(hd:Val C d D)(hu:Val C u U):Val C (d•u) (a:=λ _=>Oracle.Reader) (λt w=>D t*U t w):=⟨λg=>rep_arrLift (rep_std _ Oracle.World) (λa b:ℝ=>a*b) (rep_iconst (rep_std _ Oracle.World) (rep_std _ ℝ)<|hd.get g)<|hu.get g⟩
lemma Q0y(z:Input):1<=(hcard z.Ω:nF ℝ):=by
 refine(aW (pT pS z.f vM) _ (d:=?_)).use ?_
 · constructor;apply leAt;apply vM;apply mapV;apply vL;apply w3;exact vC<|w3 here;rfl;rfl
 rintro⟨_,F⟩;exact_mod_cast Nat.card_pos (α:=F.roll.Ω)
open Transfer.Prog in
lemma Q0z(u:Batch a)(test:Arr z.Ω (z.Map a c)):lL (λi=>(u.scan<|test i).one.reader):=by
 refine vD λT w h =>?_
 have q:Plot (λj=>u.scan<|test<|w j):=by
  exact YY3 ((Z:(Z:(Z:(Z:(_:PUnit.{1})×Frame)×Shape Z.2.g)×Bundle (Catalog.tokens Z.1.2.C) Z.2)×Shape Z.1.1.2.g)×Shape.Hom Z.1.1.2 Z.2) (λZ=>Shot (Bundle.ctx Z.1.1.2).Ω) (λZ=>{ Dest:=Shape.Label Z.1.2,fn:= ⇑(liftHom Z.2) })<|YY2 _ _ (YY2 _ _ (YY2 _ _ (YY2 _ _ constPlot<|v2 a.val T)<|v2 u T)<|v2 c.val T)<|(vf test).map h
 have m:=v2 u.stage T;have v:=v2 (cold z) T
 exact YY3 ((Z:(Z:(Z:(_:PUnit.{1})×Frame)×Ctx (Catalog.Sym<|Catalog.tokens Z.2.C))×Option Z.1.2.K.V)×Tape Z.1.2 (Clock.ports Z.1.1.2.K Z.2)) (λZ=>Oracle.World->ℝ) (λZ w=>Db.fare (Z.1.1.1.2.reader.table w) Z.1.2 Z.2)<|YY2 _ _ (YY2 _ _ (YY2 _ _ constPlot m) v)<|YY3 ((Z:(_:(Z:(Z:(_:PUnit.{1})×Frame)×Option Z.2.K.V)×Ctx (Catalog.Sym<|Catalog.tokens Z.1.2.C))×ℝ)×Shot Z.1.2.Ω) (λZ=>Tape Z.1.1.2<|Clock.ports Z.1.1.1.1.2.K Z.1.1.1.2) (λZ=>Tape.tap Z.1.1.2 Z.1.2 Z.2.fn)<|YY2 _ _ (YY2 _ _ (YY2 _ _ (YY2 _ _ constPlot v) m)<|v2 (1:nF ℝ) T) q
lemma Q11{Γ:Type*}{E:Context Γ}{u:Batch a}{test:Arr z.Ω (z.Map a c)}{F:Γ->Frame}{A D:∀i,Shape (F i).g}{X:∀i,Bundle (F i).C.tokens<|A i}{T:∀i,(F i).roll.Ω->(A i).Hom (D i)}(hf:Val E z.f F)(ha:Val E a.val (a:=λi=>Shape (F i).g) A)(hc:Val E c.val (a:=λi=>Shape (F i).g) D)(hu:Val E u (a:=λi=>Bundle (F i).C.tokens<|A i) X)(hw:Val E test (a:=λi=>(F i).roll.Ω->(A i).Hom (D i)) T):Val E (opack λi=>(u.scan<|test i).one.reader) (a:=λi=>(F i).roll.Ω->Oracle.Reader) (λi k v=>Db.fare ((F i).reader.table v) none<|Tape.tap (X i).ctx 1<|liftHom<|T i k):=by
 apply packInterD
 case hi=>exact vC<|w3 hf
 case hj=>exact vC<|w4 vM vM
 case hf=>intro q;(apply vL;(iterate 4 apply v0);apply v3;exact pR hf;(apply vL;apply v0;apply w4;exact pR hf;exact pR ha;exact pR hu;rfl;rfl);(apply vL;apply w3;exact pR hf;rfl;rfl);(apply vL;(iterate 5 apply v0);apply v3;exact pR hf;(apply vL;apply w3;exact pR hf;rfl;rfl);(apply vL;apply v0;apply w4;exact pR hf;exact pR ha;exact pR hu;rfl;rfl);apply vM;(apply vL;(iterate 5 apply v0);apply v3;exact pR hf;exact pR ha;exact pR hu;exact pR hc;(apply vL;(iterate 4 apply v0);apply v3;(apply vC;apply w3;exact pR hf);(apply vC;apply v0;apply w4;exact pR hf;exact pR ha;exact pR hc);exact pR hw;exact here;rfl;rfl);rfl;rfl);rfl;rfl);rfl;rfl)
 all_goals rfl
lemma Q10(F:Frame){a b c:Shape F.g}(y:Bundle F.C b)(test:F.roll.Ω->(a.prod b).Hom c)(S:ℝ)(x:Bundle F.C.tokens a):(λw=>Inv.Coupon.ask (slip F y test S) (Catalog.offer F.C) (F.reader.table w) x)= λw=>(Nat.card F.roll.Ω:ℝ)⁻¹*totalRead (λi v=>Db.fare (F.reader.table v) none<|Tape.tap (x.prod<|j9 F y).ctx 1<|liftHom<|test i) w:=by
 simp only[totalRead,dite_eq_left (inferInstance:Finite F.roll.Ω)]
 try rw[Subsingleton.elim (Fintype.ofFinite F.roll.Ω) (inferInstance:Fintype F.roll.Ω)]
 funext w;simp[Inv.Coupon.ask];rw[Finset.expect_eq_sum_div_card,div_eq_inv_mul,Finset.card_univ];congr 1;congr 1;funext i
 exact((Block.Same.tap (x.prodView<|j9 F y) 1 (liftHom<|test i) (λu j=>test i (u.1 j,u.2 j)) (λ _ _=>Iff.rfl)).cost (v:=none) (F.reader.blanket w).toInvariant).symm
private lemma IF[wg z.Ω]:charge x y test S=(hcard z.Ω:nF ℝ)⁻¹•sumRead (opack λi=>((x.pair<|x3 y).scan<|test i).one.reader):=by
 refine(aW (Q0L x y test S) _ (d:=?_)).use ?_
 · constructor;apply eqV
   ·apply vL;apply selfModelB1;rfl;rfl
   · apply Q0u
     · (apply mapV;(apply mapV;(apply vL;apply w3;(apply vC;apply w3;exact(pR qh6));rfl;rfl)))
     · apply totalReadV
       · (apply vC;apply w3;exact(pR qh6))
       · apply Q11
         ·exact pR qh6
         · (apply vL;apply v0;apply w4;exact(pR qh6);exact qh6;exact qh5;rfl;rfl)
         ·exact qh4
         · (apply vL;(iterate 5 apply v0);apply v3;exact(pR qh6);exact qh6;exact qh5;exact here;(apply vL;apply v0;apply w4;exact(pR qh6);exact qh5;exact qh3;rfl;rfl);rfl;rfl)
         ·exact vJ
 rintro⟨⟨⟨⟨⟨⟨⟨⟨_,F⟩,a⟩,b⟩,c⟩,y⟩,test⟩,S⟩,x⟩;exact Q10 F y test S x
lemma qnh[sm:wc z.G z.Ω](h:x.Ready)(k:z.Fine y):Reads z ve (charge x y test S) (z.meanRoll λi=>(((x.zone h).prod<|ingot y).image<|test i).dim):=by
 have:=sm.finite;rw[b6 k, <- Batch.zone_pair];let d:nF ℝ:=hcard z.Ω;have l:1<=d:=Q0y z;have s:z.G.Mod d:=sm.mod;rw[IF];have j:¬ z.G.Tiny d:=λq=>q<|q4 q3 l;rw[Input.meanRoll,div_eq_inv_mul,← Scale.res_inv s j];refine Reads.mul (reads_sum _ (λi =>?_))<|dbj j
 letI:Testable z.Ω:=dby z.G z.Ω
 rw[opack_apply<|Q0z (x.pair<|x3 y) test];exact(Batch.dX ..).reads
def qKL:=z.L•x.stage.rateRead-(2*z.L)•charge x y test S-(1+z.d)•x.D4
open Inv.Palette.Trade

lemma qmg(h:x.Ready)(accept:z.Accept y test S):On z λw=>qKL x y test S w<=S+(1+z.d)*slack a:=by
 unfold On;simp only[qKL,NSA.Arr.sub_apply,NSA.Arr.smul_apply];have pos:0<1+z.d:=add_pos_of_pos_of_nonneg daS<|f0 z;have g:=h.good
 (revert pos;revert accept;revert g;refine(aW (Q0L x y test S) _ (d:=?_)).use ?_;(
  constructor;apply impV;(apply dde;apply v0;apply w4;exact(pR qh6);exact qh6;exact here);apply impV;(apply dde;(iterate 7 apply v0);apply v3;exact(pR qh6);exact qh6;exact qh5;exact qh3;exact qh4;exact vJ;exact vI);apply impV;(apply ltAt;apply vM;(apply mapV₂;apply vM;(apply vL;apply w3;exact(pR qh6);rfl;rfl)));apply someV
  case h=>(apply vC;apply w3;exact(pR qh6))
  case k =>
   intro;apply laterV;apply andV
   · (apply dde;apply w4;exact(pR<|pR qh6);exact here)
   · apply everyV
     case h=>apply vM
     case k =>
      intro;apply laterV;apply impV
      · (apply dde;apply v0;apply w4;exact(pR<|pR<|pR qh6);exact here;exact vI)
      · (apply leAt;(apply mapV₂;(apply mapV₂;(apply mapV₂;(apply vL;apply w3;exact(pR<|pR<|pR qh6);rfl;rfl);(apply Q0E;(apply vL;apply w4;exact(pR<|pR<|pR qh6);(apply vL;apply v0;apply w4;exact(pR<|pR<|pR qh6);exact(pR<|pR qh6);exact vJ;rfl;rfl);rfl;rfl);exact here));(apply mapV₂;(apply mapV₂;apply vM;(apply vL;apply w3;exact(pR<|pR<|pR qh6);rfl;rfl));(apply Q0E;(apply vL;(iterate 8 apply v0);apply v3;exact(pR<|pR<|pR qh6);exact(pR<|pR qh6);exact(pR qh6);exact qh6;exact qh5;exact qh4;exact qh3;exact vJ;rfl;rfl);exact here)));(apply mapV₂;(apply mapV₂;apply vM;(apply vL;apply w3;exact(pR<|pR<|pR qh6);rfl;rfl));(apply Q0E;(apply vL;apply v0;apply w4;exact(pR<|pR<|pR qh6);exact(pR<|pR qh6);exact vJ;rfl;rfl);exact here)));(apply mapV₂;exact qh3;(apply mapV₂;(apply mapV₂;apply vM;(apply vL;apply w3;exact(pR<|pR<|pR qh6);rfl;rfl));(apply mapV₂;(apply mapV;(apply vL;apply w3;exact(pR<|pR<|pR qh6);rfl;rfl));(apply mapV₂;(apply vL;apply w4;exact(pR<|pR<|pR qh6);exact(pR<|pR qh6);rfl;rfl);(apply vL;apply w3;exact(pR<|pR<|pR qh6);rfl;rfl))))))
      all_goals try rfl
   all_goals try rfl
 );rintro⟨⟨⟨⟨⟨⟨⟨⟨_,F⟩,a⟩,b⟩,d0⟩,y⟩,test⟩,S⟩,x⟩ g accept pos)
 dsimp only at g accept pos ⊢;let c:=slip F y test S;refine⟨.trade (.cash c accept x g),trivial,?_⟩;intro w t;change Honest _ _ _ at t;rw[Honest,show vol (.cash c accept x g)=a.vol from x.vol.symm]at t;simp only[payoff,input,output,SlotList.total_nil,mul_zero,zero_add]at t
 replace t:=(dbb pos).mp t
 let p:=F.reader.table w;change _-S<=_ at t
 change F.s.L*x.l.total p.rkey-2*F.s.L*c.ask F.C.offer p x -
  (1+F.s.disc)*x.l.total (F.reader.fee w)<=S+(1+F.s.disc)*F.s.slack a.vol
 unfold p;linarith
variable{y test S}
lemma qmc[wc z.G z.Ω](k:z.Fine y)(accept:z.Accept y test S)(U:(C z).Zone a):lE z.G.v ((lip z*U.dim-2*lip z * (z.meanRoll λi=>((U.prod<|ingot y).image<|test i).dim) - (1+disc z)*ht U).val) S:=by
 obtain⟨x,h,rfl⟩:=rep U
 have e:z.G.res (2*z.L)=2*lip z:=by
  rw[dcn (by(exact dbf _ _)) (by(exact(qm z).right.right.right.right))];simp[lip]
 have j:z.G.Mod (1+z.d):=z.G.mod_one.add<|d_small z
 have d:z.G.res (1+z.d)=1+disc z:=by
  rw[ddt z.G.mod_one<|d_small z];simp[disc]
 rw[← e, <- d]
 refine n5 (r:=qKL x y test S)
  ((((Batch.xo ..).mul (by(exact(qm z).right.right.right.right))).sub<|(qnh _ _ _ _ h k).mul (by(exact dc6 (dbf z.G ↑2) (qm z).right.right.right.right))).sub<|(x.W8 h).mul j) (qmg _ _ _ _ h accept) ?_
 intro w g
 have l:eG z.G.v (slack a) 0:=by
  simpa only[Oracle.Observer.eval_const,qR]using
    (znL ve a).approx
 refine(vz g).trans ?_;simpa only[mul_zero,add_zero]using((ddw S).add<|l.mul_left j).le
end
section
open OAI.NumberTheory.RankCircuits.NSA
section
open OAI.NumberTheory.RankCircuits.Growth
namespace cw
variable{z:Input}(r:Zoom z)
section
variable{a b:z.Reg}
abbrev Q0f(f:nF Frame):=obj (pT pS f vM) (λh=>Shape h.2.g)
abbrev Q0Q(f:nF Frame)(w:Q0f f):=obj (pT (pT pS f vM) w<|vC<|w3 here) (λh=>Bundle (Catalog.tokens h.1.2.C) h.2)
abbrev Q0g(f:nF Frame)(w:Q0f f):=obj (pT (pT pS f vM) w<|vC<|w3 here) (λh=>Coin h.1.2 h.2)
abbrev Q0H{α:Sort _}(x:α):=x
abbrev rise(x:Batch a):Batch (r.up a):= @Q0H (Q0Q z.f a.val).El x
abbrev sink(s:Stamp (r.up a)):Stamp a:= @Q0H (Q0g z.f a.val).El s
lemma Q1Z{I:Probe}{a:I->z.Reg}{x:∀i,Batch<|a i}(hx:Plot x):Plot (λi=>rise r<|x i):=@Q0H (Plot (α:=λi=>(Q0Q z.f (a i).val).El) (λi=>x i)) hx
lemma Q1Y{I:Probe}{a:I->z.Reg}{s:∀i,Stamp<|r.up<|a i}(hs:Plot s):Plot (λi=>sink r<|s i):=@Q0H (Plot (α:=λi=>(Q0g z.f (a i).val).El) (λi=>s i)) hs

private abbrev CP(f:nF Frame)(w:Q0f f)(x:Q0Q f w):=pT (pT (pT pS f vM) w<|vC<|w3 here) x<|vC<|w4 vI here
private def CR(f:nF Frame)(w:Q0f f)(x:Q0Q f w)(G:sC)(A:qt):Prop:=
 G.Mod ((imB1 (CP f w x) _).pick λR=>(Nat.cast (SlotList.size R.2.l):ℝ)) ∧
 Grow 2 ((imB1 (CP f w x) _).pick λR=>bE R.1.1.2 R.2.l) A ∧
 pred (CP f w x) λR=>SlotList.All R.2.l<|Catalog.Tok.Fits R.1.1.2.s.M
private lemma rr{x:Batch a}(h:x.Ready){G:sC}(l:z.G<=G):CR z.f a.val x G z.A:=⟨ddY h.count l,h.depth,h.fits⟩
private lemma ll{x:Batch a}(h:CR z.f a.val x z.G z.A):x.Ready:=x.ready h.1 h.2.1 h.2.2
lemma lr{x:Batch a}(h:x.Ready):(rise r x).Ready:=ll (x:=rise r x) (rr h r.le)
abbrev top(x:Batch a)(h:x.Ready):=(rise r x).zone<|lr r h

private def CB(f:nF Frame)(w:Q0f f)(s:Q0g f w):Q0Q f w:=(by refine(imB1 (pT (pT (pT pS f vM) w<|vC<|w3 here) s<|vC<|w4 vI here) _ (d:=?_)).pick ?_;(constructor;exact(vC (v0 (v0 v3 vJ) vI)));exact(λR=>Coin.batch R.2))
private lemma cb(s:Stamp a):s.batch=CB z.f a.val s:=rfl
private lemma ls{s:Stamp a}{G:sC}(h:CR z.f a.val s.batch G z.A):s.Ready:=s.ready h.2.2 h.2.1
lemma s2{s:Stamp (r.up a)}(h:s.Ready):(sink r s).Ready:=by
 have t:=rr (x:=s.batch) h (G:=r.scale) (by exact le_rfl)
 apply ls (G:=r.scale)
 rw[cb] at t ⊢
 exact t
lemma legal_top:lL (@top z r):=vD λ _ b a=>vB λ _ j _ x=>vB λI k h _ =>(((Batch.legal_zone (z:=r.high) I).app<|r.legal_up.map<|(a.reindex j).reindex k).app<|Q1Z r (a:=λt=>b<|j<|k t)<|x.reindex k).app (vd λi=>lr r<|h i)
private lemma zz08{x y:Batch a}(h:x.Ready)(k:y.Ready)(e:x=y):x.zone h=y.zone k:=by subst y;rfl
lemma Q0h{s:Stamp (r.up a)}(h:s.Ready):s.batch.zone h=top r (sink r s).batch (s2 r h):=zz08 h (lr r (s2 r h)) ((cb s).trans<|(cb (sink r s)).symm)
lemma present{P:oI}[Testable P]{a:P->z.sig.Wire}(ha:lL a){U:∀i,(C r.high).Zone<|r.up<|a i}(hu:lL U):∃(x:∀i,Batch<|a i) (h:∀i,(x i).Ready),lL x/\U=λi=>top r (x i) (h i):=by
 obtain⟨s,h,k,rfl⟩:=fW (z:=r.high) (a:=λj=>r.up<|a j) (U:=U)
  (vD λ _ _ i=>r.legal_up.map<|ha.map i) hu
 exact⟨λi=>(sink r<|s i).batch,λi=>s2 r<|h i,vD λI j i =>((Stamp.t4 (z:=z) I).app<|ha.map i).app<|Q1Y r (a:=λu=>a<|j u)<|k.map i,
  funext λi=>Q0h r<|h i⟩
lemma IC(U:(C r.high).Zone (r.up a)):∃(x:Batch a) (h:x.Ready),U=top r x h:=by obtain⟨s,h,rfl⟩:=IW U;exact⟨(sink r s).batch,s2 r h,Q0h r h⟩
private lemma sync{x:z.G.R}{y:r.high.G.R}{w:Oracle.Read}(h:Reads r.high ve w y)(k:Reads z ve w x):eG z.G.v y.val x.val:=by have le:z.G<=r.high.G:=r.le;exact(h.approx.symm.shrink<|dcc.mp le).trans k.approx
variable{x y:Batch a}
lemma dim_top(h:x.Ready):(eG z.G.v ((top r x h).dim.val) (x.zone h).dim.val):=sync r (Batch.xo ..) (Batch.xo ..)
lemma dm(h:x.Ready)(k:y.Ready):eG z.G.v ((top r x h⊔top r y k).dim.val) (x.zone h⊔y.zone k).dim.val:=sync r (Batch.bT ..) (Batch.bT ..)
lemma le_top(h:x.Ready)(k:y.Ready)(le:top r x h<=top r y k):x.zone h<=y.zone k:=by
 rw[← LQ]
 have d:=dm r k h;rw[sup_eq_left.mpr le]at d;exact dbI.mpr (d.symm.trans<|dim_top r k).le
def drop(U:(C r.high).Zone (r.up a)):(C z).Zone a:=(IC r U).choose.zone (IC r U).choose_spec.choose
@[simp] theorem b7 (h:x.Ready):drop r (top r x h)=x.zone h:=by have e:=(IC r<|top r x h).choose_spec.choose_spec;exact vt (le_top r _ _ e.ge)<|le_top r _ _ e.le
lemma legal_drop:lL (@drop z r):=by refine vD λQ a ha =>?_;refine vB λP j U v =>?_;have ha:=ha.reindex j;obtain⟨x,h,k,rfl⟩:=present r (a:=λp=>a<|j p) (U:=U) (dbS.mp ha)<|dbS.mp v;simp only[b7];exact(((Batch.legal_zone (z:=z) P).app ha).app<|dbS.mpr k).app (vd h)
lemma onto{P:Probe}{a:P->z.Reg}(ha:lL a){V:∀i,(C z).Zone<|a i}(h:lL V):∃U:∀i,(C r.high).Zone<|r.up<|a i,lL U/\∀i,drop r (U i)=V i:=by
 obtain⟨x,k,l,rfl⟩:=Dk (z:=z) (a:=a) (U:=V) ha h
 exact⟨_,vD λI j i =>(((legal_top r I).app<|ha.map i).app<|l.map i).app (vd λt=> k<|j t),λ _=>b7 ..⟩
variable(U:(C r.high).Zone (r.up a))
lemma dim_drop:eG z.G.v U.dim.val (drop r U).dim.val:=by obtain⟨x,h,rfl⟩:=IC r U;rw[b7];exact dim_top r h
lemma ht_drop:eG z.G.v ((ht U).val) (ht<|drop r U).val:=by obtain⟨x,h,rfl⟩:=IC r U;rw[b7];exact sync r (Batch.W8 ..) (Batch.W8 ..)
end
variable{a b:z.sig.Wire}(U:(C r.high).Zone (r.up a))
lemma drop_ingot{x:z.Ore a}(hx:z.Fine x):drop r (ingot (a:=r.up a) x)=ingot x:=by rw[b6<|r.fine_up hx,b6 hx];exact b7 r<|wD hx
lemma drop_bot:drop r (a:=a) ⊥ = ⊥:=by
 symm;refine dbw bot_le (dbI.mpr ?_);simpa only[HX.Zone.dim_bot,qR]using(dim_drop r (a:=a) ⊥).symm.le
set_option maxHeartbeats 900000 in
lemma Q0i(x:Batch a)(h:x.Ready)(f:z.sig.Arr a b):(top r x h).image (r.upMap f)=top r (x.Q03 f).batch (h.Q03 f):=((rise r x).EY (r.upMap f)<|lr r h).symm
lemma drop_image(f:z.sig.Arr a b):drop r (U.image<|r.upMap f)=(drop r U).image f:=by obtain⟨x,h,rfl⟩:=IC r U;erw[Q0i r x h f,b7,b7,x.EY f h];rfl
private lemma mo7:Monotone (drop r (a:=a)):=by
 intro A B h
 obtain⟨x,l,rfl⟩:=IC r A
 obtain⟨y,k,rfl⟩:=IC r B
 rw[b7,b7];exact le_top r l k h
open HX.Zone in
lemma drop_ker(f:z.sig.Arr a b):drop r (U.ker<|r.upMap f)=(drop r U).ker f:=by
 refine eq_of_le_of_dim_ge (le_iff.mpr ?_) ?_
 · intro x h
   have j:U.ker (r.upMap f)≤U:=le_iff.mpr λ _ t=>(mem_ker.mp t).1
   refine mem_ker.mpr ⟨le_iff.mp (mo7 r j) h,mem_bot.mp<|image_le_iff.mp ?_ h⟩
   rw[←drop_image,←drop_bot r]
   exact mo7 r (image_le_iff.mpr λ _ t=>mem_bot.mpr (mem_ker.mp t).2)
 have e:=(dim_drop r (U.ker (r.upMap f))).add (dim_drop r (U.image (r.upMap f)))
 rw[← Scale.R.val_add,dim_ker_add_image,drop_image]at e
 exact (add_right_cancel ((dim_ker_add_image ..).trans (deA.mpr ((dim_drop r U).symm.trans e)))).le
set_option maxHeartbeats 430000 in
private abbrev place(V:(C r.high).Zone (r.up b)):(C r.high).Zone (r.up<|prod a b):=by have v:=U.prod V;exact v
set_option maxHeartbeats 490000 in
lemma drop_prod(V:(C r.high).Zone (r.up b)):drop r (a:=prod a b) (place r U V)=(drop r U).prod (drop r V):=by
 obtain⟨x,h,rfl⟩:=IC r U;obtain⟨y,k,rfl⟩:=IC r V
 have j:place r (top r x h) (top r y k)=top r (x.pair y) (h.pair k):=(Batch.zone_pair (lr r h)<|lr r k).symm;rw[j,b7,b7,b7];exact Batch.zone_pair h k
variable(V:(C r.high).Zone (r.up a))
lemma drop_sup:drop r (U⊔V)=drop r U⊔drop r V:=by
 symm; refine HX.Zone.eq_of_le_of_dim_ge (sup_le (mo7 r le_sup_left) (mo7 r le_sup_right)) ?_
 obtain⟨x,l,rfl⟩:=IC r U
 obtain⟨y,k,rfl⟩:=IC r V
 rw[b7,b7]
 exact (deA.mpr ((dim_drop r _).symm.trans (dm r l k))).le
lemma drop_inf:drop r (U⊓V)=drop r U⊓drop r V:=by
 refine HX.Zone.eq_of_le_of_dim_ge (le_inf (mo7 r inf_le_left) (mo7 r inf_le_right)) ?_
 have e:=(dim_drop r (U⊓V)).add (dim_drop r (U⊔V))
 rw[← Scale.R.val_add,HX.Zone.dim_inf_add_sup,drop_sup]at e
 exact (add_right_cancel ((HX.Zone.dim_inf_add_sup ..).trans (Scale.R.eq_iff.mpr (((dim_drop r U).add (dim_drop r V)).symm.trans e)))).le
set_option maxHeartbeats 460000 in
lemma drop_pi{I:NSA.Obj.{0}}[wc z.G I]{a:I->z.sig.Wire}(ha:lL a){U:∀i,(C r.high).Zone<|r.up<|a i}(hU:lL U):drop r ((HX.Zone.pi U).image<|r.fold a)=HX.Zone.pi (λi=>drop r<|U i):=by
 letI:Testable I:=dby z.G I
 letI:=z.G.small_hFinite I;have j:lL (r.upFamily a):=vD λ _ _ h=>r.legal_up.map<|ha.map h
 have s:lL (λi=>drop r<|U i):=vD λJ _ h =>((legal_drop r J).app<|ha.map h).app<|hU.map h;let T:=(HX.Zone.pi U).image<|r.fold a;apply dbw
 · apply HX.Zone.le_iff.mpr;intro p x
   apply(HX.Zone.mem_pi ha s).mpr;intro i
   have k:T.image (r.upMap<|z.eval a i)<=U i:=by
    unfold T
    erw [← HX.Zone.image_comp,r.eval_fold i ha]
    exact HX.Zone.image_eval_pi_le U i
   have l:=drop_sup r (T.image<|r.upMap<|z.eval a i)<|U i;rw[sup_eq_right.mpr k]at l;have h:=sup_eq_right.mp l.symm
   erw [drop_image]at h
   exact HX.Zone.le_iff.mp h<|HX.Zone.act_mem_image _ x
 have d:=dim_drop r T
 have e:T.dim=(HX.Zone.pi U).dim:=HX.dim_isWeight.image_retract _ _ _<|r.spread_fold ha;rw[e,HX.Zone.dim_pi U j hU]at d;refine le_of_eq ((HX.Zone.dim_pi _ ha s).trans ?_)
 have v:lL (λi=>(U i).dim):=vD λJ _ h =>((HX.Zone.legal_dim J).app<|j.map h).app<|hU.map h;obtain⟨g,u⟩:=v.approxRes;have q:=vf g;have t:=ddV (G:=r.high.G) (f:=λi=>(U i).dim) q u;have w:=dcc.mp (show z.G<=r.high.G from r.le)
 exact deA.mpr ((ddV (G:=z.G) (f:=λi=>(drop r<|U i).dim) q (λi=>((u i).shrink w).trans<|dim_drop r<|U i)).symm.trans<|(t.shrink w).trans d)
end cw
end
variable{z:Input}
open Classical
def veil(p:z.P){a}(x:Batch a){r:z.Voices a}(t:z.Cmd r):(H z).Zone a:=if h:x.Clear r/\z.Valid t then x.hush p h.1 t h.2 else ⊥
lemma veil_eq(p:z.P){a}{x:Batch a}{r}(h:x.Clear r){t:z.Cmd r}(ht:z.Valid t):veil p x t=x.hush p h t ht:=dite_eq_left ⟨h,ht⟩
def mute(p:z.P){a}(x:z.Ore a){r:z.Voices a}(t:z.Cmd r):(H z).Zone a:=veil p (x3 x) t
lemma j7(p:z.P){a}{x:z.Ore a}{r}(h:z.Clear x r){t:z.Cmd r}(ht:z.Valid t):mute p x t=(x3 x).hush p (WE.mp h) t ht:=veil_eq p _ ht
lemma legal_mute :lL (λp a x r t (_:z.Clear x r) (_:z.Valid t)=> @mute z p a x r t):=by
 simp +contextual only[j7]
 refine vD λ _ _ p=>vB λ _ j _ a=>vB λ _ k _ x=>vB λ _ l _ r=>vB λ _ m _ t=>vB λ _ n h _=>vB λI o u _=>?_;have v:=((((a.reindex k).reindex l).reindex m).reindex n).reindex o;have y:=(((x.reindex l).reindex m).reindex n).reindex o;have s:=((Q0U (z:=z) I).app v).app y
 have P:=(((((p.reindex j).reindex k).reindex l).reindex m).reindex n).reindex o
 have R:=((r.reindex m).reindex n).reindex o
 have W:=(((Batch.qPF.map v).app s).app P).app (vd λi=>(WE.mp<|h<|o i).1)
 have X:=(((Batch.qmX.map v).app s).app R).app (vd λi=>(WE.mp<|h<|o i).wy)
 exact((ambient z).legal_zone.map v).app<|((Plan.legal_both.map v).app W).app<|(X.app<|(t.reindex n).reindex o).app (vd u)


abbrev Q0O(p:z.P){a:z.Reg}(x:z.Ore a){r:z.Voices a}(t:z.Cmd r):=let d:=pT (pT (pT pS z.f vM) a.val<|vC<|w3 here) p<|vC<|w3 vI;let e:=pT d x<|vC<|w4 vJ vI;let u:=pT e r (vC<|w4 qh3 vJ)
 pT u t<|vC<|v0 (w4 qh4 qh3) here
def Q0V(p:z.P){a:z.Reg}(x:z.Ore a){r:z.Voices a}(t:z.Cmd r):Arr z.loc Oracle.Read:=by
 refine(imB1 (Q0O p x t) _ (d:=?_)).pick ?_
 · constructor;(apply vC;apply w4;(apply vC;apply w3;exact qh5);(apply vC;apply w4;apply vM;apply vM))
 exact λh i=>if h.1.1.1.2∈h.1.1.1.1.1.2.labels/\i∈h.1.1.1.1.1.2.group h.1.1.1.2
  then h.1.1.1.1.1.2.reader.fresh (h.1.1.1.1.1.2.beam h.1.1.2 h.2 i) else λ _=>0
lemma Q1P{Γ:Type*}{E:Context Γ}{I:Obj.{0}}{J:Γ->Type}{μ:HMeasure I}{m:∀i,FMeasure<|J i}{q:Arr I Oracle.Read}{Q:∀i,J i->Oracle.Reader}(hi:Val E I J)(hm:Val E μ (a:=λi=>FMeasure<|J i) m)(hq:Val E q (a:=λi=>J i->Oracle.Reader) Q):Val E (Oracle.blend μ q) (a:=λ _=>Oracle.Reader) (λi=>Oracle.blendStd (m i)<|Q i):=⟨λg=>Oracle.blend_rep (hi.get g) (hm.get g)<|hq.get g⟩
lemma Q1R{p:z.P}(hp:p∈z.marks){a:z.Reg}(x:z.Ore a){r:z.Voices a}(t:z.Cmd r):z.meter p x t=Oracle.blend (cloud z) (Q0V p x t):=by
 revert hp;refine(aW (Q0O p x t) _ (d:=?_)).use ?_
 · constructor;apply impV;(apply dde;apply v0;apply w4;(apply vC;apply w3;exact qh5);(apply vL;apply w3;exact qh5;rfl;rfl);exact qh3);apply eqV
   ·apply vL;apply selfModelB1;rfl;rfl
   · apply Q1P
     · (apply vC;apply w3;exact qh5)
     · (apply vL;apply w3;exact qh5;rfl;rfl)
     ·apply vL;apply selfModelB1;rfl;rfl
 rintro⟨⟨⟨⟨⟨⟨_,F⟩,a⟩,p⟩,x⟩,r⟩,t⟩ hp;funext w;simp[Frame.meter,Oracle.blendStd,hp,ite_apply,mul_ite]
lemma Q1Q(p:z.P){a:z.Reg}(x:z.Ore a){r:z.Voices a}(t:z.Cmd r)(i:z.loc):Q0V p x t i=if Inside p i then ((x3 x).Cq i t).reader else iconst _ 0:=by
 let j:=pT (Q0O p x t) i<|vC<|w3 qh5
 split_ifs with h
 · revert h;refine(aW j _ (d:=?_)).use ?_
   · constructor;apply impV;(apply dde;apply v0;apply w4;exact qh6;exact qh4;exact here);apply eqV
     · (apply vL;(iterate 4 apply v0);apply v3;(apply vC;apply w3;exact qh6);(apply vC;apply w4;apply vM;apply vM);exact(vL (v0 (v0 (v0 (v0 (w4 qh6 qh5) qh4) qh3) vJ) vI) rfl vT);exact here;rfl;rfl)
     · (apply vL;(iterate 4 apply v0);apply v3;exact qh6;(apply vL;apply v0;apply w4;exact qh6;exact qh5;(apply vL;apply v0;apply w4;exact qh6;exact qh5;exact qh3;rfl;rfl);rfl;rfl);(apply vL;apply w4;exact qh6;exact here;rfl;rfl);(apply vL;(iterate 6 apply v0);apply v3;exact qh6;exact qh5;(apply vL;apply v0;apply w4;exact qh6;exact qh5;exact qh3;rfl;rfl);exact here;exact vJ;exact vI;rfl;rfl);rfl;rfl)
   rintro⟨⟨⟨⟨⟨⟨⟨_,F⟩,a⟩,p⟩,x⟩,r⟩,t⟩,i⟩ h;funext w;simp[h,Kiln.i7];rfl
 · revert h;refine(aW j _ (d:=?_)).use ?_
   · constructor;apply impV;apply negV;(apply dde;apply v0;apply w4;exact qh6;exact qh4;exact here);apply eqV
     · (apply vL;(iterate 4 apply v0);apply v3;(apply vC;apply w3;exact qh6);(apply vC;apply w4;apply vM;apply vM);exact(vL (v0 (v0 (v0 (v0 (w4 qh6 qh5) qh4) qh3) vJ) vI) rfl vT);exact here;rfl;rfl)
     · (apply vL;apply v0;apply w4;apply vM;apply vM;apply vM;rfl;rfl)
   rintro⟨⟨⟨⟨⟨⟨⟨_,F⟩,a⟩,p⟩,x⟩,r⟩,t⟩,i⟩ h;simp[h]
lemma mute_price{p}(hp:p∈z.marks){a}{r:z.Voices a}{x}(h:z.Clear x r){t:z.Cmd r}(ht:z.Valid t):eG z.G.v (ve.eval<|z.meter p x t) ((red p<|ingot x).dim-(mute p x t).dim).val:=by
 have q(E:Plan a):lL (λi=>Lab.length ve (hot z i) E):=by
  open Transfer.Prog in
   exact vD λJ _ v=>(((Lab.legal_length ve).map<|YY3 ((Z:(_:PUnit.{1})×Frame)×Z.2.K.V) (λZ=>Option Z.1.2.K.V) (λZ=>some Z.2)<|YY2 _ _ constPlot v).app<|wR a).app<|wR E
 erw[Q1R hp,j7 p h ht,b6 h.1,Batch.red_eq,Batch.hush,fI,fI, <- reval_sub _ (q _) (q _)];apply Reads.approx;apply reads_blend;intro i;rw[Q1Q];change Reads _ _ _ (((localAt i).zone _).dim-((localAt i).zone _).dim);rw[Batch.T7,Batch.VA]
 split_ifs
 ·exact(x3 x).qXl _ _ (WE.mp h) ht
 ·rw[sub_self];exact reads_zero
lemma mute_le(p){a}{r:z.Voices a}{x}(h:z.Clear x r){t:z.Cmd r}(ht:z.Valid t):mute p x t<=red p (ingot x):=by rw[j7 p h ht,b6 h.1];exact Batch.qIT ..
lemma mute_zero(p){a}{r:z.Voices a}{x}(h:z.Clear x r):mute p x (0:z.Cmd r)=red p (ingot x):=by rw[j7 p h Input.valid_zero,b6 h.1,Batch.qIY]
lemma mute_add(p){a}{r:z.Voices a}{x}(h:z.Clear x r){t u:z.Cmd r}(ht:z.Valid t)(hu:z.Valid u):mute p x (t+u)=mute p x t⊓mute p x u:=by rw[j7 p h<|ht.add hu,j7 p h ht,j7 p h hu,Batch.qIS]
lemma mute_stereo(p){a b}{r:z.Voices a}{s:z.Voices b}{x y}(hr:z.Clear x r)(hs:z.Clear y s){t:z.Cmd r}{u:z.Cmd s}(ht:z.Valid t)(hu:z.Valid u):mute p (z.prodOre x y) (z.stereo t u)=(mute p x t).prod (mute p y u):=by
 rw[j7 p hr ht,j7 p hs hu,mute,Gp]
 exact(veil_eq p ((WE.mp hr).pair<|WE.mp hs)<|ht.stereo hu).trans
  (Batch.qIV (x3 x) p (WE.mp hr) (WE.mp hs) ht hu)
lemma mute_wait(p){a}{r:z.Voices a}{x}(h:z.Clear x r){t:z.Cmd r}(ht:z.Valid t){d}(hd:0<=d)(md:z.G.Mod d):mute p x (z.waitCmd t d)=(red p<|ingot x).rollPre (z.G.res d) (mute p x t):=by rw[j7 p h<|ht.waitCmd hd,j7 p h ht,b6 h.1];exact(x3 x).qIX p _ ht ⟨_,hd,md⟩
lemma mute_tap(p){a}{r:z.Voices a}{x}(h:z.Clear x r){b}(f:z.Map a b):mute p x (z.tap r f)=(red p<|ingot x).ker f:=by rw[j7 p h<|Input.valid_tap _,b6 h.1,Batch.qIW]
lemma mute_split(p){a}{r:z.Voices a}{x}(h:z.Clear x r)(mask:IPred z.loc)(W:(H z).Zone a)(hw:W<=red p (ingot x)):(W⊓mute p x (z.blind r mask))⊔(W⊓mute p x (z.blind r<|z.flip mask))=W:=by rw[j7 p h<|ddD _,j7 p h<|ddD _];rw[b6 h.1]at hw;exact Batch.qIU _ _ _ _ _ hw
end
open OAI.NumberTheory.RankCircuits.NSA.Pin21
abbrev mill(z:Input):Mill z where
 toQGauge:=gauge z
 δ_eq:=rfl
 lip_eq:=rfl
 idc:=idc
 browse:=browse z
 legal_browse:=legal_browse z
 enum_all:=enum_all
 vol_bound:=vol_bound
 ingot:=ingot
 legal_ingot:=legal_ingot z
 proj_ingot h:=proj_ingot h
 prod_ingot h k:=prod_ingot h k
 dim_ingot:=dim_ingot
 ht_ingot:=ht_ingot
 fee_ingot h _ f:=fee_ingot h f
 cash h _ _ a U:=qmc h a U
abbrev plant(z:Input):Plant z where
 toMill:=mill z
 clear_prod h k:=clear_prod h k
 mute:=mute
 legal_mute:=legal_mute
 mute_le:=mute_le
 mute_price:=mute_price
 mute_zero:=mute_zero
 mute_add:=mute_add
 mute_stereo:=mute_stereo
 mute_wait:=mute_wait
 mute_tap:=mute_tap
 mute_split:=mute_split
open cw in
def chute{z:Input}(r:Zoom z):Chute r (mill z) (mill r.high) where
 drop:=drop r
 legal_drop:=legal_drop r
 dim_drop:=dim_drop r
 ht_drop:=ht_drop r
 onto:=onto r
 drop_image:=drop_image r
 drop_ker:=drop_ker r
 drop_prod:=drop_prod r
 drop_ingot:=drop_ingot r
 drop_bot:=drop_bot r
 drop_sup:=drop_sup r
 drop_inf:=drop_inf r
 drop_pi:=drop_pi r
open OAI.NumberTheory.RankCircuits
abbrev compiler(z:Input):Low.Pairing (C z) (H z) (@red z) (@ht z) where
 cold:=qpe z
 hot:=qIj z
 reduce _ _ _ hg ha hl:=by
  rintro⟨_,b,k⟩;have a:=(KG6 ha).pull hg
  exact⟨_,Batch.zNQ a (Stamp.BF a b) (λi=>(k i).ready)
   (hl.internal.comp hg),λi=>(Batch.red_eq ..).symm.trans<|vW _ (k i).eq⟩
 price _ _ hg ha:=by
  rintro⟨s,b,k⟩;have a:=(KG6 ha).pull hg
  simp_rw [← λi=>(k i).eq,Batch.mU]
  exact readout (q:=λt i=>(s i).batch.amount t)
   (Batch.qj7 a<|Stamp.BF a b)
   (λ _ i=>Batch.nR _ (k i).ready)
   (Filter.Eventually.of_forall λ _ i=>Batch.Et _ (k i).ready)
end OAI.NumberTheory.EllipticRank.Forge
open OAI.NumberTheory.RankCircuits.NSA.Pin21
namespace OAI.NumberTheory.EllipticRank
open FQ OAI.NumberTheory.RankCircuits NSA Growth
def FQ.delivery:Delivery where
 gives z:={
  toPlant:=Forge.plant z
  compiler:=Forge.compiler z
  budget:=rfl }
 chute:=Forge.chute
end OAI.NumberTheory.EllipticRank
end
noncomputable section
open OAI.NumberTheory.RankCircuits renaming NSA.Pin21.adB1-> aB,NSA.Pin21.askWire-> aW,NSA.Pin21.extend-> pT,NSA.Pin21.prev-> pR,NSA.Pin21.start-> pS,NSA.Obj-> oI,HPrime-> R3,NSA.Pin21.Context-> R4
open OAI.NumberTheory.RankCircuits.NSA.Pin21
namespace OAI.NumberTheory.EllipticRank.Forge
open FQ Gems RankCircuits NSA Growth Flow Press Engine HX.Knobs Classical
variable{z:Input}{a b:z.sig.Wire}
def kP(F:Frame)(a:Shape F.g)(s:F.K.V->Prop):(letters F).Sensor (port F a):=λi=>if s i then 0 else eye F a i
lemma zbd{F:Frame}{a:Shape F.g}{s}:SensorOk (kP F a s):=by
 intro i;unfold kP;split
 ·exact Frame.Valid.zero (r:=Voice.std a) i
 ·exact ok_eye i
def kj(a:z.Reg)(s:IPred z.loc):Sensor (socket a):=(imB1 (aB (aB (aB pS z.2) a.1) s) _).pick λR=>kP R.1.1.2 R.1.2 R.2
namespace Plan
variable(E:Plan a)(s:IPred z.loc)
def filter:Plan a:=E.plus<|Budget.P4 (r:=kj a s) ⟨((layout z).sense_eye a).1,by(refine(w6 (aB (aB (aB pS z.f) a.val) s) _) ?_;intro _);exact zbd⟩ z.G.mod_zero E.good
lemma Ek{Γ:Type*}{C:R4 Γ}{I:oI}{a:Γ->Type _}{x:I}{h:Val C I a}{θ:Prop}{j:Γ->Prop}(v:Pin21.Rel C θ j):Pin21.Rel (pT C x h) θ (λt=>j t.1):=⟨λg=>v.get g.1⟩
lemma ES{v:Mode z}{g:Guard (abc z)}{c:Claim (abc z)}{θ:Prop}{Γ:Type*}{C:R4 Γ}{F:Γ->Frame}{G:∀i,(letters<|F i).Guard}{Y:∀i,(letters<|F i).Claim}{j:Γ->Prop}{W:∀i,V<|F i}(hv:Val C v W)(k:Val C z.f F)(hg:Val C g G)(hc:Val C c Y)(l:Pin21.Rel C θ j)(h:θ)(e:∀i,j i->∀(u:Material (F i)) (p:Assign u),p.probe (W i) (Y i)<=p.panel (W i) (G i)):∀(u:Bed z) (p:Firing u),p.panel v (g ⊔ {c})<=p.panel v g:=by
 intro u p;let D:=pT (pT C u<|vC<|w3 k) p<|vC<|w4 (prev k) here
 (revert h;refine(aW D _ (d:=?_)).use ?_;(constructor;(apply impV;exact Ek<|Ek l;(apply dde;(iterate 5 apply v0);apply v3;exact pR<|prev k;exact pR<|prev hv;exact vI;(apply vL;(iterate 5 apply v0);apply v3;exact pR<|prev k;exact vI;exact here;exact pR<|prev hv;(apply vL;(iterate 3 apply v0);apply v3;(apply vC;apply v0;apply v3;exact u0 z<|pR<|prev k);exact pR<|prev hg;(apply vL;apply v0;apply v0;apply v3;(apply vC;apply v0;apply v3;exact u0 z<|pR<|prev k);exact pR<|prev hc;rfl;rfl);rfl;rfl);rfl;rfl);(apply vL;(iterate 5 apply v0);apply v3;exact pR<|prev k;exact vI;exact here;exact pR<|prev hv;exact pR<|prev hg;rfl;rfl))));intro i h)
 exact Assign.tZ _ _ _ _<|e i.1.1 h i.1.2 i.2
set_option maxHeartbeats 460000 in
lemma I9(i:z.loc):(localAt i).zone (E.filter s)= if i∈s then (localAt i).zone E else ⊥ := by
 split_ifs with h
 · apply dbw ((localAt i).motor.UV E _)
   change Lab.length _ _ _<=Lab.length _ _ _;rw[Lab.GO,Lab.GO];refine sub_le_sub (Firing.mono _ _ (E.filter s).QG<|sup_le_sup le_sup_left vF) ?_;apply Firing.compare _ _ (E.filter s).ok E.ok
   change ∀x p,Firing.panel (x:=x) p _
     (E.g ⊔ {see (kj a s) 0 E.x})<=_
   let C:=pT (pT (aB (pT (fgG z (pT pS z.f vM) E.g here) a.val<|vC<|w3 vI) E.x (by constructor;(apply vC;apply v0;apply v0;apply v3;(exact u0 z vJ);exact(wi<|w4 vJ here)))) s<|vC<|w4 (vC<|w3 qh3) vM) i<|vC<|w3 qh4
   refine ES (v:=hot z i) (c:=see (kj a s) 0 E.x) (C:=C) (θ:=i∈s) (by apply vL;apply v0;apply v0;apply v3;exact qh5;exact here;rfl;rfl) qh5 qh4 (by
     apply vL
     iterate 5 apply v0
     apply v3;exact u0 z qh5
     all_goals repeat' first|apply v0|apply v3|exact qh5|exact vI|exact qh3|exact vJ|apply vM|apply vC|apply vL|rfl
     all_goals try rfl) (by
     apply truthAt;apply vL
     repeat' first|apply v0|apply v3|exact here|exact vI|exact qh5|apply vC|apply vM|apply vL|rfl
     all_goals try rfl) h ?_
   · rintro⟨⟨⟨⟨⟨⟨_,F⟩,g⟩,a⟩,x⟩,s⟩,i⟩ h u p
     dsimp only at h ⊢;simp only[Assign.probe,ping_some,kP];rw[if_pos h];simp
 · symm;apply dbw bot_le
   rw[HX.Zone.dim_bot];change Lab.length _ _ _<=_;rw[Lab.GO,sub_nonpos];apply Firing.compare _ _ (E.filter s).QG (E.filter s).ok;let g:Guard (abc z):=E.g ⊔ {see (kj a s) 0 E.x}
   change ∀x p,Firing.panel (x:=x) p _
     (g ⊔ {see (seeAll a) 0 E.x})<=Firing.panel _ _ g
   unfold g;let C:=pT (pT (aB (pT (fgG z (pT pS z.f vM) E.g here) a.val<|vC<|w3 vI) E.x (by constructor;(apply vC;apply v0;apply v0;apply v3;(exact u0 z vJ);exact(wi<|w4 vJ here)))) s<|vC<|w4 (vC<|w3 qh3) vM) i<|vC<|w3 qh4
   refine ES (v:=hot z i) (c:=see (seeAll a) 0 E.x) (C:=C) (θ:=i∉s) (by apply vL;apply v0;apply v0;apply v3;exact qh5;exact here;rfl;rfl) qh5 (by apply vL;(iterate 3 apply v0);apply v3;(apply vC;apply v0;apply v3;exact u0 z qh5);exact qh4;(apply vL;apply v0;apply v0;apply v3;(apply vC;apply v0;apply v3;exact u0 z qh5);(apply vL;(iterate 5 apply v0);apply v3;exact u0 z qh5;(all_goals repeat' first|apply v0|apply v3|exact qh5|exact vI|exact qh3|exact vJ|apply vM|apply vC|apply vL|rfl);all_goals try rfl))) (by
     apply vL
     iterate 5 apply v0
     apply v3;exact u0 z qh5
     all_goals repeat' first|apply v0|apply v3|exact qh5|exact vI|exact qh3|exact vJ|apply vM|apply vC|apply vL|rfl
     all_goals try rfl) (by
     apply negV;apply truthAt;apply vL
     repeat' first|apply v0|apply v3|exact here|exact vI|exact qh5|apply vC|apply vM|apply vL|rfl
     all_goals try rfl) h ?_
   · rintro⟨⟨⟨⟨⟨⟨_,F⟩,g⟩,a⟩,x⟩,s⟩,i⟩ h u p
     dsimp only at h ⊢
     refine le_trans ?_ (p.zjy _ _<|Finset.mem_union_right _<|Finset.mem_singleton_self _);simp only[Assign.probe,ping_some,kP,if_neg h,le_refl]
lemma filter_mono{E F:Plan a}(h:(ambient z).zone E<=(ambient z).zone F):(ambient z).zone (E.filter s)<=(ambient z).zone (F.filter s):=by
 have j:(ambient z).zone (E.filter s)⊓(ambient z).zone F ≤
   (ambient z).zone (F.filter s):=by
  rw[<-Lab.U6];apply nM;intro i
  rw[Lab.U6,I9,I9];split <;> simp
 apply le_trans _ j;exact le_inf vF<|le_trans ((ambient z).motor.UV E _) h
end Forge.Plan
namespace Casting
open RankCircuits Square Gate Gems FQ NSA Growth HX ScaleSeq
section
open scoped Performance
open NumberField
open scoped Classical
lemma Scenery.qU5{I:Type}[Fintype I][Nonempty I](s:Scenery){p}(t:p∈s.primes)(e:I->FinEmb s.K p)(u:Function.Bijective e)(i):(∑ _v∈(s.group p).filter (λv=>Function.invFun (s.emb t ∘ e) v=i),DeskTheory.wt s.K)*Fintype.card I=1:=by
 letI:Fintype (FinEmb s.K p):=Embeddings.instFintypeRingHom s.K (Cp p)
 have h:=Function.leftInverse_invFun<|(s.emb t).injective.comp u.1;have l(i):Function.invFun (s.emb t ∘ e) (s.emb t<|e i)=i:=h i
 have k:(s.group p).filter
    (λv=>Function.invFun (s.emb t ∘ e) v=i)= {s.emb t<|e i}:=by
  ext v;simp only[s.group_eq t,Finset.mem_filter,Finset.mem_map,Finset.mem_singleton];constructor
  · rintro⟨⟨w,_,rfl⟩,r⟩
    obtain⟨j,rfl⟩:=u.2 w;rw[l]at r;rw[r]
  · rintro rfl
    exact⟨⟨_,dcK _,rfl⟩,l _⟩
 rw[k,Finset.sum_singleton,Fintype.card_of_bijective u];simp[DeskTheory.wt,FinEmb,Embeddings.card,Module.finrank_pos.ne']
namespace Run
variable(z:Run){p:R3}(hp:z.cfg.Has p)
 {I:Type} [Nonempty I] (e:(Arr (fixed I)<|z.cfg.k.fin p))
def tH:(Arr z.feed.loc<|fixed I):=(by
  refine(imageHeld (hold (ad (w0 z.p p) e) hp) _).pick ?_
  exact λξ=>Function.invFun (ξ.1.1.1.2.emb ξ.2 ∘ ξ.1.2))
set_option maxHeartbeats 320000 in
lemma zu4[Fintype I](h:(pred (ad (w0 z.qr.1 p) e) λR=>Function.Bijective R.2)):Plant.Admits (z.label z.v p) (z.tH hp e):=by
 revert h;refine(inspectHeld (hold (ad (w0 z.p p) e) hp) _ (d:=?_)).use ?_
 · constructor
   apply impV
   · apply dde
     iterate 3 apply v0
     apply v3
     ·apply heldPrev;exact vJ;rfl;rfl
     ·apply heldPrev;exact vI;rfl;rfl
     ·apply heldPrev;exact here;rfl;rfl
   · apply dde
     iterate 3 apply v0
     apply v3
     ·apply vL;apply v0;apply v3;(apply heldPrev;exact vJ;rfl;rfl);rfl;rfl
     ·apply vL;exact selfModelB1;rfl;rfl
     · apply vL;apply v0;apply v0;apply v3
       ·apply heldPrev;exact vJ;rfl;rfl
       ·apply heldPrev;exact vI;rfl;rfl
       all_goals rfl
 rintro⟨⟨⟨⟨_,P⟩,p⟩,e⟩,hp⟩ h;exact P.qU5 hp e h
end Run
end
def Roster:Prop:=∃K0:ℝ,10^12<=K0 /\ ∀s:Soundstage,s.K0=(std K0)->(pred (extend pS s.k vM) λR=>∃i:R.2.K,i^2 = -1) → ∃(z:Playhouse) (b:Showpiece z),z.sound=s/\b.Premiere/\Gauges (b.plates .mid .big)/\(b.plates .mid .big).Seated
end Casting
namespace Forge
open FQ Gems RankCircuits NSA Growth Flow Press Engine HX.Knobs Classical
variable{z:Input}{a b:z.sig.Wire}{I:Type}(τ:(Arr z.loc (fixed I)))
def KNV(s:IPred z.loc)(U:(H z).Zone a):=(ambient z).zone<|((ambient z).rep U).choose.filter s
lemma i9(s:IPred z.loc)(E:Plan a):KNV s ((ambient z).zone E)=(ambient z).zone (E.filter s):=let h:=((ambient z).rep<|(ambient z).zone E).choose_spec
 vt (Plan.filter_mono s h.ge)<|Plan.filter_mono s h.le
def part(s:Set I):IPred z.loc:=by refine(imB1 (aB (aB pS z.2) τ) _).pick ?_;exact λρ v=>ρ.2 v∈s
abbrev Q0M{Γ:Type*}(C:R4 Γ)(p:Prop)(d:Pin21.Claim C p:=by
 constructor
 repeat' first|apply iffV|apply orV|apply negV|apply truthAt|apply v0|apply v3|exact here|exact vI|exact vJ|apply vC|apply vM|apply vL|rfl
 all_goals try rfl):=d
abbrev colors:HX.Palette (H z) I where
 pick s _:=KNV<|part τ s
 union s t _ U:=by
  obtain⟨E,rfl⟩:=(ambient z).rep U;rw[i9,i9,i9,<-Lab.VL];apply O8;intro v;have f:v∈part τ (s ∪ t)↔v∈part τ s\/v∈part τ t:=by(refine(Q0M (aB (aB (aB pS z.f) τ) v) _).use ?_;rintro⟨⟨⟨_,cap0⟩,τ⟩,v⟩);rfl
  rw[Lab.VL,Plan.I9,Plan.I9,Plan.I9,f]
  by_cases h:v∈part τ s <;> by_cases k:v∈part τ t <;> simp[h,k]
 univ U:=by
  obtain⟨E,rfl⟩:=(ambient z).rep U;rw[i9];apply O8;intro v;rw[Plan.I9,q9 (by(refine(Q0M (aB (aB (aB pS z.f) τ) v) _).use ?_;rintro⟨⟨⟨_,cap0⟩,τ⟩,v⟩);trivial)]
 disjoint s _ U:=by
  obtain⟨E,rfl⟩:=(ambient z).rep U;rw[i9,i9,<-Lab.U6,<-Lab.Kr];apply O8;intro v;have f:v∈part τ sᶜ ↔ ¬ v∈part τ s:=by(refine(Q0M (aB (aB (aB pS z.f) τ) v) _).use ?_;rintro⟨_,v⟩);rfl
  rw[Lab.Kr,Lab.U6,Plan.I9,Plan.I9,f];split <;> simp_all
 mono s _ U V h:=by
  obtain⟨E,rfl⟩:=(ambient z).rep U;obtain⟨F,rfl⟩:=(ambient z).rep V;rw[i9,i9];exact Plan.filter_mono _ h
 sends s _ _ U f:=by
  obtain⟨E,rfl⟩:=(ambient z).rep U;rw[i9,<-Lab.J9,<-Lab.J9,i9];apply nM;intro v;rw[Lab.J9,Plan.I9,Plan.I9,Lab.J9]
  split <;> simp
lemma gate(s:IPred z.loc){p:z.P}(j:p∈z.marks)(n:ℕ)(l:(pred (pT (pT (extend pS z.f vM) s<|vC<|w4 (vC<|w3 here) vM) p<|vC<|w3 vI) λQ=> @Eq ℝ (@HMul.hMul ℝ ℝ ℝ _ (@Finset.sum Q.1.1.2.K.V ℝ _ (Finset.filter Q.1.2<|Q.1.1.2.group Q.2) λv=>Q.1.1.2.K.wt v)<|Nat.cast n) 1))(x:z.G.R):reval (cloud z) (λi=>if Inside p i/\i∈s then x else 0)*n=x:=by
 let f:Arr z.loc qt:=by
   refine(imB1 (pT (pT (pT (extend pS z.f vM) p<|vC<|w3 here) s<|vC<|w4 (vC<|w3 vI) vM) x.val vM) _).pick ?_
   exact λρ i=>if (ρ.1.1.2∈ρ.1.1.1.2.labels/\i∈ρ.1.1.1.2.group ρ.1.1.2)/\ρ.1.2 i
     then ρ.2 else 0
 have k:=reval_approx (cloud z) (g:=f) (vf f)
   (f:=λi=>if Inside p i/\i∈s then x else 0) (λi=>by
     rw[show f i=if Inside p i/\i∈s then x.val else 0 from by
       split_ifs with h <;> unfold f <;> (revert h;refine(w7 (aB (aB (aB (aB (aB pS z.2) p) s) x.val) i) _) ?_;rintro⟨⟨⟨⟨⟨_,F⟩,p⟩,s⟩,x⟩,i⟩ h) <;> dsimp only at h ⊢ <;> first|exact if_pos h|exact if_neg h]
     split_ifs <;> (first | solve_by_elim (maxDepth:=4) only[dek,AlmostEq.shrink,dcp,ddw,Eq.refl]|exact dek (Eq.refl 0)))
 have e:heval (cloud z) f*(n:z.G.R).val=x.val:=by
   rw[Scale.R.val_natCast];rw[heval_eq_eval _ f (by intros;rfl)]
   unfold f
   (revert j l;refine(w7 (aB (aB (aB (aB pS z.2) p) s) x.val) _) ?_;rintro⟨⟨⟨⟨_,F⟩,p⟩,s⟩,x⟩ j l)
   simp[j,mul_ite]
   rw[<-Finset.sum_filter,<-deu,
     show Finset.univ.filter (λx=>x∈F.group p/\s x)=(F.group p).filter s from
       by ext;simp,mul_right_comm,l,dbr]
 apply deA.mpr;rw[dbx,<-e];exact k.symm.mul (by(solve_by_elim (maxDepth:=4) only[k,dek,AlmostEq.shrink,dcp,ddw,Eq.refl])) (by(exact Scale.R.mod (reval (cloud z) λi=>if Inside p i/\i∈s then x else 0))) (by(exact Scale.R.mod ↑n))
lemma qEL(s:IPred z.loc){p:z.P}(l:p∈z.marks)(n:ℕ)(r:(pred (pT (pT (extend pS z.f vM) s<|vC<|w4 (vC<|w3 here) vM) p<|vC<|w3 vI) λR=> @Eq ℝ (@HMul.hMul ℝ ℝ ℝ _ (@Finset.sum R.1.1.2.K.V ℝ _ (Finset.filter R.1.2<|R.1.1.2.group R.2) λv=>R.1.1.2.K.wt v)<|Nat.cast n) 1))(U:(C z).Zone a):(KNV s<|red p U).dim*n=(red p U).dim:=by
 obtain⟨x,h,rfl⟩:=rep U;rw[Batch.red_eq,i9,fI,fI];let d:=z.G.res z.D*x.rate Oracle.master
 have j(i:z.loc):((localAt i).zone<|x.ri p h).dim = if Inside p i then d else 0:=by
  rw[Batch.T7];split <;> simp[Batch.BV,d]
 have k(i:z.loc):((localAt i).zone<|(x.ri p h).filter s).dim = if Inside p i/\i∈s then d else 0:=by
  rw[Plan.I9];split <;> simp_all
 unfold Lab.length;change reval _ (λi=>((localAt i).zone _).dim)*_ = reval _ (λi=>((localAt i).zone _).dim)
 simp_rw [k,j,Df l,gate s l n r]
lemma zfo(s:IPred z.loc)(p:z.P){x:z.Ore a}{r:z.Voices a}(h:z.Clear x r){m:IPred z.loc}(e:∀i,Inside p i->(i∈m ↔ ¬ i∈s)):KNV s (red p<|ingot x)=mute p x (z.blind r m):=by
 rw[j7 p h<|ddD _,b6 h.1,Batch.red_eq,i9];apply O8;intro i
 rw[Plan.I9,Batch.T7,Batch.VA,Batch.Vh _ _ _<|WE.mp h]
 by_cases hi:Inside p i
 ·rw[e i hi];split <;> simp_all
 ·simp[hi]
end EllipticRank.Forge
section
open RankCircuits.NSA
section

namespace EllipticRank.FQ
open RankCircuits NSA Growth HX Forge
lemma colored(z:Input):(delivery.gives z).toPlant.B7:=by
 intro p hp I _ τ h;refine⟨colors τ, ?_, ?_⟩
 · intro a U i
   exact qEL (part τ {i}) hp _ (by
     revert h;refine(w7 (aB (aB (aB pS z.f) τ) p) _) ?_;rintro⟨⟨⟨_,F⟩,τ⟩,p⟩ h
     exact h i) U
 · intro s a x r hx m e
   exact zfo (part τ s) p hx (by
     intro i hi;revert e hi;refine(askSt (aB (aB (aB (aB (aB pS z.f) p) m) τ) i) _ (d:=?_)).use ?_
     · constructor
       repeat' first|apply iffV|apply negV|apply impV|apply truthAt|apply dde|apply v3|apply v0|exact here|exact vI|exact vJ|exact qh3|exact qh4|apply vM|apply vC|apply vL|rfl
       all_goals try rfl
     · rintro⟨⟨⟨⟨⟨_,F⟩,p⟩,m⟩,τ⟩,i⟩ e hi
       exact e i hi.2)
end EllipticRank.FQ
end
end
end OAI.NumberTheory
end
