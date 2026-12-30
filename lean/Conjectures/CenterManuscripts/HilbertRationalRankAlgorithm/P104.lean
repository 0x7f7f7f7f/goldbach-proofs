import Conjectures.Bsd.ClosureOaiPort02.OAI_NumberTheory_EllipticRank_Flux_Rotor
import Conjectures.CenterManuscripts.HilbertRationalRankAlgorithm.P099
import Conjectures.CenterManuscripts.HilbertRationalRankAlgorithm.P101
/- SPDX-License-Identifier: Apache-2.0
Modified for this proof from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2,
CGandGameEngineLearner/goldbach-proofs@e1d01966a06688ad52742408695dc1c57c922722
and cadamcat/tate-shafarevich-finiteness-lean4@7f684fc5d47bc2c0db67b59a84d9485c237994bf.
https://www.apache.org/licenses/LICENSE-2.0 -/
noncomputable section
namespace OAI.NumberTheory.RFS.Model
open Conjectures.Bsd.SeedC03.HeckeWeil.AR OAI.NumberTheory.RankCircuits Ops
variable {D:Script} [TapeTheory] [FlagTheory.{1}]
 (S:Model D) (e:ℕ ↪ ℕ) (p q:Nat.Primes)
structure Turn where
 active:Unram D.K q
 Q:VPlace D.K q->S.State
 silent:∀ v,SimpleOn (S.silent e) (Q v)
 cheap:p=q -> ∀ v,SimpleOn S.cheapLattice (Q v)
 g:Levels
 supports:∀ v,g.Supports (Q v)
 P:Paving (S.price Q)
 ends:P.grid.hi=g.hi
lemma exists_turn [PriceTheory] (hq:Unram D.K q) {Q:VPlace D.K q->S.State}
  (hs:∀ v:VPlace D.K q,SimpleOn (S.silent e) (Q v))
  (hc:p=q -> ∀ v,SimpleOn S.cheapLattice (Q v))
  {ε:ℝ} (hε:0<ε) :
  ∃ T:S.Turn e p q,T.Q=Q/\T.P.mesh<=ε:=by
 obtain ⟨f,hf⟩:=exists_common_levels (λv=>(hs v).simple)
 obtain ⟨g,h⟩:=Levels.exists_range ((Set.finite_range f).insert (f.hi+1))
  (Set.insert_nonempty ..)
 have hg v:=(hf v).mono (g':=g) (by rw [h];exact Set.subset_insert ..)
 obtain ⟨i,hi⟩:f.hi+1∈Set.range g:=by rw [h];exact Set.mem_insert ..
 have lt:f.hi<g.hi:=(lt_add_one _).trans_le (hi ▸ g.le_hi i)
 have a:cut (S.price Q) g.lo = ⊤ :=
  Subtype.ext ((S.cut_price' hq hg _).trans (S.tape.hn_top (S.cost_charges g Q).le))
 have b:cut (S.price Q) g.hi = ⊥ :=
  Subtype.ext ((S.cut_price' hq hf _).trans (S.tape.hn_bot _ (sub_neg.mpr lt)))
 obtain ⟨P,-,ends,hP⟩:=Paving.exists_fine g.lo_le_hi a b hε
 exact ⟨⟨hq,Q,hs,hc,g,hg,P,ends⟩,rfl,hP⟩
namespace Turn
variable {S e p q} (T:S.Turn e p q)
abbrev hist:=S.charges T.g T.Q
def delay (i:T.P.Index):=T.g.hi - T.P.right i
lemma delay_nonneg (i):0<=T.delay i :=
 sub_nonneg.mpr ((T.P.grid.le_hi _).trans_eq T.ends)
abbrev chain (j:T.P.Edge):S.states:=T.P.chain j
abbrev lo (i:T.P.Index):S.states:=T.P.lo i
abbrev hi (i:T.P.Index):S.states:=T.P.hi i
abbrev gr (i:T.P.Index) (W:S.states):S.states:=T.P.gr i W
def score (i:T.P.Index) (H:S.tape.Hist) (X:S.states):ℝ :=
 S.tape.deg (H ++ T.hist) X - S.tape.deg (H ++ T.hist) (T.lo i) +
  T.delay i*(len X - len (T.lo i))
lemma score_lo (i H):T.score i H (T.lo i)=0:=by simp[score]
lemma score_le (i H) {X} (h:T.lo i<=X) :
 T.score i H X<=T.score i [] X:=add_le_add (S.tape.rel_deg_append_le (S.adm _) (S.adm _) h H T.hist) le_rfl
lemma simple (v):Simple (T.Q v):=(T.silent v).simple
variable [PriceTheory]
lemma silent_chain (j):S.Silent e (T.chain j) :=
 S.silent_cut_price e T.active T.silent _
lemma silent_lo (i):S.Silent e (T.lo i):=T.silent_chain _
lemma silent_hi (i):S.Silent e (T.hi i):=T.silent_chain _
lemma nice_gr {W:S.states} (hW:S.Nice W) (i):S.Nice (T.gr i W) :=
 (hW.inf (T.silent_hi i).nice).sup (T.silent_lo i).nice
lemma opt_chain (j) :
  S.tape.Opt T.hist (T.g.hi - T.P.grid j) (T.chain j):=by
 rw [show (T.chain j).val=_ from S.cut_price' T.active T.supports _]
 exact (S.tape.delay_good _).opt_leader _
lemma opt_lo (i):S.tape.Opt T.hist (T.delay i) (T.lo i):=T.opt_chain _
lemma opt_hi (i):S.tape.Opt T.hist (T.delay i+T.P.mesh) (T.hi i):=by
 rw [delay,T.P.right_eq, <- sub_sub,sub_add_cancel]
 exact T.opt_chain _
lemma score_nonpos (i) {X:S.states} (hX:S.Nice X):T.score i [] X<=0:=by
 rw [score,List.nil_append]
 have h:S.tape.deg T.hist X+T.delay i*len X<=len (S.tape.sol T.hist (T.delay i)) :=
  (S.tape.delay_good T.hist).bound hX.small _
 linear_combination h - (T.opt_lo i).2
private lemma bin_high (i) : -T.P.mesh*T.P.mass i ⊤ <= T.score i [] (T.hi i):=by
 rw [Paving.mass,T.P.gr_top]
 rw [score,List.nil_append]
 have h:S.tape.deg T.hist (T.lo i)+(T.delay i+T.P.mesh)*len (T.lo i) ≤
   len (S.tape.sol T.hist (T.delay i+T.P.mesh)) :=
  (S.tape.delay_good T.hist).bound (T.opt_lo i).1 _
 linear_combination h - (T.opt_hi i).2
lemma mask_le_score (i X) (h:X=T.lo i\/X=T.hi i) :
   -T.P.mesh*T.P.mass i ⊤ <= T.score i [] X:=by
 rcases h with rfl|rfl
 · exact (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr T.P.grid.mesh_nonneg)
    (T.P.mass_nonneg _ _)).trans_eq (T.score_lo ..).symm
 · exact T.bin_high i
private lemma improves (B) {W:S.states} (hW:S.Nice W) :
  S.tape.deg B W ≤
    ∑ i,(S.tape.deg B (T.gr i W) - S.tape.deg B (T.lo i)):=by
 let P:Paving (S.rawFlag (S.price T.Q)) :=
  ⟨T.P.grid,by rw [S.cut_rawFlag,T.P.top];rfl,
    by rw [S.cut_rawFlag,T.P.bot];rfl,T.P.regular⟩
 have c j:P.chain j=(T.chain j).val:=S.cut_rawFlag _ _
 have c' j:S.tape.Small (P.chain j):=c j ▸ (T.opt_chain j).1
 refine ((S.tape.delay_good B).le_sum_gr (S.tape.deg_bot B) P c' hW.small).trans_eq ?_
 refine Finset.sum_congr rfl λi _ => ?_
 rw [Paving.gr,Paving.lo,Paving.hi,c,c]
 rfl
lemma le_sum_score (H) {W:S.states} (hW:S.Nice W) :
  S.tape.deg (H ++ T.hist) W+T.g.hi*len W - pair T.P.upper (indic W) ≤
   ∑ i,T.score i H (T.gr i W):=by
 rw [indic,T.P.pair_upper,add_sub_assoc]
 unfold score
 rw [Finset.sum_add_distrib]
 refine add_le_add (T.improves _ hW) (le_of_eq ?_)
 change T.g.hi*len (W:Obj S.State) - _=_
 rw [← T.P.sum_mass W,Finset.mul_sum, <- Finset.sum_sub_distrib]
 exact Finset.sum_congr rfl λi _=>(sub_mul _ _ _).symm
lemma le_test {W:S.states} (hW:S.Nice W) :
  S.pay T.Q (indic W) - S.tape.ht W - pair T.P.upper (indic W) ≤
   ∑ i,T.score i [] (T.gr i W) :=
 (sub_le_sub (S.le_deg_charges T.active T.supports W) le_rfl).trans (T.le_sum_score [] hW)
lemma mass_level (i) {u} (hu:S.meter.Level (Set.range e) u) :
  T.P.mass i u=T.P.mass i ⊤ * len u:=by
 rw [T.P.mass_eq,Paving.mass,T.P.gr_top,inf_comm,inf_comm u,
  (T.silent_hi i).prod hu,(T.silent_lo i).prod hu,sub_mul]
lemma silent_upper (s):S.Silent e (cut T.P.upper s):=by
 obtain ⟨j,h⟩:=T.P.cut_upper s
 rw [← h]
 exact T.silent_chain j
lemma score_level {u} (hu:S.meter.Level (Set.range e) u) :
  (len (S.price T.Q) - len T.P.upper)*len u ≤
   ∑ i,T.score i [] (T.gr i u):=by
 have h:=T.le_test (W:=u) (S.cheap_level hu).nice
 rw [(S.cheap_level hu).raw.ht,sub_zero,S.pair_silent_level e T.silent_upper hu] at h
 rw [sub_mul,S.len_price T.active,Finset.sum_mul]
 refine le_trans (sub_le_sub (Finset.sum_le_sum ?_) le_rfl) h
 intro v _
 rw[S.pair_silent_level e (T.silent v).mem hu,mul_assoc]
end Turn
end RFS.Model
end OAI.NumberTheory
end
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Forge
open FQ Gems OAI.NumberTheory.RankCircuits NSA Growth OAI.NumberTheory.RankCircuits.Flow Press Engine
open Classical
variable {F:Frame}
def roots (g:(letters F).Guard):=g.biUnion λc=>c.expr.support
namespace Assign
variable {X Y:Material F} (p q:Assign X) (v:V F)
variable (g h:(letters F).Guard)
def probe (c:(letters F).Claim):Test (F.K.ports v) X.A :=
 (ping c.sensor c.offset v).pull (p.render c.expr)
def panel:Test (F.K.ports v) X.A := ∑ c∈g,p.probe v c
@[simp] theorem zcZ:p.panel v ∅ = 0:=by simp [panel]
@[simp] theorem zda (c):p.panel v {c}=p.probe v c:=by simp [panel]
lemma zc2 {t}:p.panel v g<=t ↔ ∀ c∈g,p.probe v c<=t:=Test.sum_le
lemma zjy {c} (m:c∈g):p.probe v c<=p.panel v g :=
 (p.zc2 v g).mp le_rfl c m
lemma zc5 (l:g ⊆ h):p.panel v g<=p.panel v h :=
 (p.zc2 v g).mpr λ _ m=>p.zjy v h (l m)
lemma zdd:Ties (p.panel v (g ∪ h)) (p.panel v g+p.panel v h):=by
 intro;simp [zc2,or_imp,forall_and]
@[simp] theorem panel_pre (f:Y.Hom X) :
 (p.pre f).panel v g=(p.panel v g).pull f:=by simp [panel,probe]
lemma panel_agree (r:∀ j∈roots g,p j=q j) :
  p.panel v g=q.panel v g:=by
 apply Finset.sum_congr rfl
 intro c m
 rw [probe,probe,p.render_agree q]
 exact λj k=>r j (Finset.mem_biUnion.mpr ⟨c,m,k⟩)
lemma zc4 (u:(letters F).Op)
  (r:∀ a (x:(letters F).Expr a),p.render (u _ x)=q.render x) :
  Ties (p.panel v (u.load g)) (q.panel v g):=by
 intro;simp [zc2,Alphabet.Op.load,probe,Alphabet.Op.claim,r]
lemma zcY (U) :
  Ties (p.panel v ((Alphabet.cut U).load g)) ((p.cut U).panel v g) :=
 zc4 _ _ _ _ _ (λ _ _=>render_cut ..)
lemma zc8 (i d) :
  Ties (p.panel v ((Alphabet.post i d).load g)) ((p.inner i d).panel v g) :=
 zc4 _ _ _ _ _ (λ _ _=>render_post ..)
lemma zc9 (d) :
  Ties (p.panel v (g.shift d)) ((p.panel v g).shift (δ v d)):=by
 intro
 simp [panel,Alphabet.Guard.shift,Alphabet.Claim.shift,probe,ping_shift]
lemma zc6 (i d) :
  Ties (p.panel v (g.move i d)) (((p.inner i d).panel v g).shift (δ v d)) :=
 (zc9 _ _ _ _).trans ((zc8 p v g i d).shift _)
end Assign
end Forge
namespace Forge
open FQ Gems OAI.NumberTheory.RankCircuits NSA Growth OAI.NumberTheory.RankCircuits.Flow Press Engine
structure Mold (F:Frame) (v:V F) (a:Shape F.g) where
 block:Block F.C.tokens.Sym (F.K.ports v)
 out:block.c.Ω->a.Label
variable {F:Frame} {v:V F} {a b:Shape F.g}
namespace Mold
variable (x:Mold F v a)
abbrev map (f:a.Hom b):Mold F v b :=
 ⟨x.block,liftHom f ∘ x.out⟩
abbrev pair (y:Mold F v b):Mold F v (a.prod b) :=
 ⟨x.block.prod y.block,λs i=>(x.out s.1 i,y.out s.2 i)⟩
abbrev stamp (t:Test (F.K.ports v) a.Label):Mold F v a :=
 ⟨{ x.block with t:=x.block.t+t.pull x.out },x.out⟩
abbrev ker (f:a.Hom b) :=
 x.stamp (.exact (hurdle F v) (liftHom f))
abbrev lock :=
 (x.stamp (.exact (hurdle F v) id)).block
def Same (y:Mold F v a) :=
 ∃ r:Ctx.Reindex x.block.c y.block.c,
  (∀ i,x.block.s i=y.block.s (r.a i)) ∧
  Ties x.block.t (y.block.t.pull r.b) ∧
  ∀ s,x.out s=y.out (r.b s)
lemma Same.refl:Same x x :=
 ⟨.refl _,λ _=>rfl,by simpa [Ctx.Reindex.refl] using Ties.refl x.block.t,λ _=>rfl⟩
namespace Same
variable {x y z:Mold F v a}
lemma block (h:x.Same y):x.block.Same y.block :=
 let ⟨r,s,t,_⟩:=h;⟨r,s,t.le,t.ge⟩
lemma trans (h:x.Same y) (k:y.Same z):x.Same z:=by
 obtain ⟨r,s,t,u⟩:=h;obtain ⟨r',s',t',u'⟩:=k
 refine ⟨r.trans r',λi=>(s i).trans (s' _),?_,λi=>(u i).trans (u' _)⟩
 have g:=t.trans (t'.pull _);rw [Test.pull_pull] at g;exact g
lemma map (h:x.Same y) (f:a.Hom b):(x.map f).Same (y.map f) :=
 let ⟨r,s,t,u⟩:=h;⟨r,s,t,λi=>congrArg (liftHom f) (u i)⟩
lemma stamp (h:x.Same y) (p):(x.stamp p).Same (y.stamp p):=by
 obtain ⟨r,s,t,u⟩:=h
 refine ⟨r,s,?_,u⟩
 simp only [Mold.stamp,Test.add_pull,Test.pull_pull,show y.out ∘ r.b=x.out from (funext u).symm]
 exact t.add (.refl _)
lemma ker (h:x.Same y) (f:a.Hom b):(x.ker f).Same (y.ker f):=h.stamp _
lemma lock (h:x.Same y):x.lock.Same y.lock:=(h.stamp _).block
lemma pair {x' y':Mold F v b} (h:x.Same y) (k:x'.Same y') :
   (x.pair x').Same (y.pair y'):=by
 obtain ⟨r,s,t,u⟩:=h;obtain ⟨r',s',t',u'⟩:=k
 refine ⟨r.prod r',by rintro (_|_);exact s _;exact s' _,?_,
   λp=>funext λi=>Prod.ext (congrFun (u _) i) (congrFun (u' _) i)⟩
 simp only [Mold.pair,Block.prod,Test.add_pull,Test.pull_pull]
 apply Ties.add
 · have g:=t.pull (Prod.fst (β:=x'.block.c.Ω));rw [Test.pull_pull] at g;exact g
 · have g:=t'.pull (Prod.snd (α:=x.block.c.Ω));rw [Test.pull_pull] at g;exact g
end Same
end Mold
def zjf (F:Frame) {a:Shape F.g}:V F->Amp (port F a)->a.Label
  | none=>Prod.fst
  | some _=>Prod.snd
lemma zjg (v:V F) (f:a.Hom b) (u:Amp (port F a)) :
 zjf F v (wire F f u)=liftHom f (zjf F v u):=by cases v <;> rfl
lemma zfA (a:Shape F.g) (v:V F) :
  ping (eye F a) 0 v=Test.exact (hurdle F v) (zjf F v):=by
 cases v
 · rfl
 · rw [ping_eye_some,add_zero];rfl
namespace Assign
open Classical
variable {X:Material F} (p:Assign X) (v:V F)
 (g:(letters F).Guard) (x:(letters F).Expr (port F a))
abbrev mold:Mold F v a :=
 ⟨⟨X.c,X.s,(p.panel v g).pull X.code⟩,zjf F v ∘ p.render x ∘ X.code⟩
lemma qXc (f:a.Hom b) :
  p.mold v g (Alphabet.Expr.map (route F f) x)=(p.mold v g x).map f:=by
 simp [mold,Mold.map,Function.comp_def,zjg]
lemma qXa (f:a.Hom b) :
  (p.mold v (g ∪ {⟨_,eye F b,0,Alphabet.Expr.map (route F f) x⟩}) x).Same
   ((p.mold v g x).ker f):=by
 refine ⟨.refl _,λ _=>rfl,?_,λ _=>rfl⟩
 simp only [mold,Mold.ker,Mold.stamp,Ctx.Reindex.refl,Equiv.coe_refl,Test.pull_id]
 refine ((p.zdd v g _).pull X.code).trans ?_
 simp [probe,zfA,Function.comp_def,zjg]
 exact .refl _
lemma qXb :
  (p.mold v (g ∪ {⟨_,eye F a,0,x⟩}) x).block.Same (p.mold v g x).lock:=by
 refine ⟨.refl _,λ _=>rfl,?_⟩
 have e:=(p.zdd v g {⟨_,eye F a,0,x⟩}).pull X.code
 simp only [zda,probe,zfA,Test.add_pull,Test.exact_pull] at e
 simp only [mold,Mold.lock,Mold.stamp,Ctx.Reindex.refl,Equiv.coe_refl,Test.pull_id]
 exact ⟨e.le,e.ge⟩
end Assign
end Forge
end EllipticRank
end NumberTheory
end OAI
end
noncomputable section
open OAI.NumberTheory.RankCircuits renaming NSA.Rep-> XB,NSA.Obj-> SB,NSA.fixed-> ND
namespace OAI.NumberTheory
section
open RankCircuits.NSA Pin21
namespace RFS.Arch
open RankCircuits.NSA.Pin21 Param
private lemma Pq {x:ℝ} (h:1<=x):
  x<=upDy x/\(upDy x:ℝ)<=2*x:=by
 simpa[upDy,max_eq_right h] using(upDySpec x).2.2
variable(u:Param)
def fog:=1/u.L^(1/10:ℝ)
def width(s:ℝ):=s*u.L^100
def blur:=1/u.P^(44*A)
def rows:ℕ:=upDy (u.P^(45*A))
lemma QK:
  u.P^(45*A)<=rows u/\(rows u:ℝ)<=2*u.P^(45*A):=by
 exact Pq (by exact one_le_pow₀ u.P0)
instance:NeZero (rows u):=⟨by (obtain⟨k,hk⟩:∃ k:ℕ,rows u=2^k:=(upDySpec _).2.1;rw[hk];positivity)⟩
def cells:ℕ:=upDy (rows u*u.L^70)
lemma BI:
  rows u*u.L^70<=cells u/\(cells u:ℝ)<=2*(rows u*u.L^70):=by
 exact Pq (by exact one_le_mul_of_one_le_of_one_le (by exact_mod_cast (NeZero.one_le:1<=rows u)) (one_le_pow₀ u.L0))
lemma cQ:rows u<=cells u:=by (apply deB (α:=ℝ) |>.mp;exact(le_mul_of_one_le_right (db5 _) (one_le_pow₀ u.L0)).trans (BI u).1)
instance:NeZero (cells u):=⟨by exact(lt_of_lt_of_le (NeZero.pos (rows u)) (cQ u)).ne'⟩
def j5:ℕ:=upDy (u.r*u.L^1000)
lemma WK:
  u.r*u.L^1000 <= j5 u/\(j5 u:ℝ)<=2*(u.r*u.L^1000):=by
 exact Pq (by exact one_le_mul_of_one_le_of_one_le u.X0 (one_le_pow₀ u.L0))
lemma pX:∃ k:ℕ,j5 u=2^k:=(upDySpec _).2.1
instance:NeZero (j5 u):=⟨by (obtain⟨k,hk⟩:=pX u;rw[hk];positivity)⟩
private lemma qwn {m n:ℕ} (hm:∃ k:ℕ,m=2^k) (hn:∃ k:ℕ,n=2^k)
  (h:m<=n):m ∣ n:=by
 obtain ⟨_,rfl⟩:=hm;obtain ⟨_,rfl⟩:=hn
 exact pow_dvd_pow _ ((pow_le_pow_iff_right₀ (by decide:1<(2:ℕ))).mp h)
lemma Q4:j5 u ∣ u.D :=
 qwn (pX u) ⟨_,u.D_dyadic⟩ (by (apply deB (α:=ℝ) |>.mp;rw[u.D_real];refine(WK u).2.trans ?_;change 2*(u.X*_)<=_;refine(MX (MX (u.LpowX (n:=1000) (by norm_num)) u.X_pos.le) zero_le_two).trans ?_;rw[←pow_two];exact u.coefX (by norm_num[B]) (by norm_num)))
lemma rT:u.r ∣ j5 u :=
 qwn ⟨_,u.r_eq⟩ (pX u) (by (apply deB (α:=ℝ) |>.mp;exact(le_mul_of_one_le_right (db5 _) (one_le_pow₀ u.L0)).trans (WK u).1))
lemma T9:u.r ∣ u.D:=(rT u).trans (Q4 u)
def EA(s:ℝ):=s/u.L^5
def Z1:=1/u.L^(1/3:ℝ)
def VK:ℕ:=(100*B)*u.t
lemma zvB:u.D<=2^VK u:=u.D_dyadic.le
lemma zLO:
   2*(Real.log (j5 u) - Real.log u.r)/u.h <= Z1 u^2:=by
 rw [← Real.log_div (by exact NeZero.ne _) (by (have:=(show (0:ℝ)<u.r by exact_mod_cast u.r_pos);positivity))]
 (have hl:=u.L_pos;have hx:=u.X_pos;have hh:=u.h_pos
  have hs:(0:ℝ)< j5 u:=by exact_mod_cast NeZero.pos _
  have b:(j5 u:ℝ)/u.r<=u.L^1001:=by
    change _/u.X<=_
    refine (UK hx).mpr ((WK u).2.trans ?_)
    change 2*(u.X*_)<=_
    linarith only [GX (u.coefLN (a:=1000) (b:=1001) (c:=2) (by decide) (by norm_num)) hx.le]
  have z:=Real.log_le_log (show (0:ℝ)<(j5 u:ℝ)/u.r from ddK hs hx) b
  rw [Real.log_pow] at z
  have a:=Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hl (1/10:ℝ))
  rw [Real.log_rpow hl] at a
  have t:=u.slackL XZ (1/10) (1/3) 1e8 (by norm_num) (by norm_num)
  simp only [FU] at t
  have k:2*Real.log ((j5 u:ℝ)/u.r)<=u.L^(1/3:ℝ)/100:=by
    push_cast at z
    linarith only [z,a,t,Real.rpow_pos_of_pos hl (1/10:ℝ)]
  refine (LY k hh.le).trans_eq ?_
  rw [Z1,div_pow,one_pow]
  field_simp
  rw [← Real.rpow_natCast (u.L^(1/3:ℝ)) 3, <- Real.rpow_mul hl.le,show (1/3:ℝ)*(3:ℕ)=1 by norm_num,Real.rpow_one]
  unfold L
  ring)
def MA:=1/u.L^30
def E9(b:ℝ):=1/(u.X*b*u.L^400)
def F2:=1/u.P^(160*A)
def radius:=1/u.P^(2000*A)
def Y7 (w:ℝ) (d:ℕ) (a ε R:ℝ):Prop :=
 0<ε/\ε<1/\0<R/\a<=w ∧
  20*u.L^2*w<=ε^3*R^2*a*d^2
variable{s:ℝ}
set_option maxRecDepth 4096 in
lemma zvJ (hs:0<s):
   Y7 u (width u s) (j5 u) (EA u s) (MA u) (E9 u 1):=by
 unfold Y7
 (have hl:=u.L_pos;have hx:=u.X_pos;have hp:=u.P_pos
  refine ⟨by unfold MA;positivity,(div_lt_one (pow_pos hl _)).mpr (one_lt_pow₀ u.L1 (by decide)),by unfold E9;positivity, ?_, ?_⟩
  · rw [EA,width,UK (by positivity),AK,←pow_add]
    exact le_mul_of_one_le_right hs.le (one_le_pow₀ u.L0)
  · have e:(u.X*u.L^1000)^2<=(j5 u:ℝ)^2:=by
     apply pow_le_pow_left₀ _ (WK u).1
     change 0<=u.X*u.L^1000
     positivity
    rw [width,EA,MA,E9]
    refine le_trans ?_ (MX e (by positivity))
    field_simp
    ring_nf
    simpa only[pow_zero,XU] using u.coefLN (a:=0) (b:=1003) (c:=20) (by decide) (by norm_num))
set_option maxRecDepth 4096 in
lemma qAl (hs:0<s):
   Y7 u (width u s) (u.lvl none) (u.jScale s none) (MA u) (E9 u u.X):=by
 simp only [Y7,lvl,jScale]
 (have hl:=u.L_pos;have hx:=u.X_pos;have hp:=u.P_pos
  refine ⟨by unfold MA;positivity,(div_lt_one (pow_pos hl _)).mpr (one_lt_pow₀ u.L1 (by decide)),by unfold E9;positivity, ?_, ?_⟩
  · exact MX (pow_le_pow_right₀ u.L0 (show 5<=100 by decide)) hs.le
  · have k:(u.dF:ℝ)=u.X^5:=by rw [dF,Nat.cast_pow];rfl
    rw [k,width,MA,E9]
    field_simp
    ring_nf
    rw [WU _ 20]
    refine (MX (u.LpowX (by norm_num)) (by norm_num)).trans ?_
    simpa only[pow_one] using u.coefX (a:=1) (b:=6) (c:=20) (by decide) (by norm_num))
set_option maxRecDepth 4096 in
lemma qCI (hs:0<s) (i:Fin u.cap):
   Y7 u (width u s) (u.lvl (some i)) (u.jScale s (some i)) (F2 u) (radius u):=by
 simp only [Y7,lvl,jScale]
 (have hl:=u.L_pos;have hx:=u.X_pos;have hp:=u.P_pos
  have hd:(u.D:ℝ)=u.P^B:=by rw [u.D_real,Param.P,←pow_mul]
  refine ⟨by unfold F2;positivity, ?_,by unfold radius;positivity, ?_, ?_⟩
  · unfold F2
    rw [div_lt_one (by positivity)]
    have hne:160*A≠0:=by norm_num [A]
    generalize 160*A=n at hne ⊢
    exact one_lt_pow₀ u.P1 hne
  · rw [hd,width,UK (by positivity),←pow_mul,AK]
    apply MX _ hs.le
    exact (pow_le_pow_right₀ u.P0 (show C<=B*2 by norm_num [C,B])).trans (le_mul_of_one_le_left (by positivity) (one_le_pow₀ u.L0))
  · rw [hd,width,F2,radius]
    field_simp
    ring_nf
    rw [WU _ 20,WU (u.L^102)]
    refine (MX (MX (u.LpowP (n:=102) (by norm_num)) (by positivity)) (by norm_num)).trans ?_
    rw [←pow_succ]
    exact u.coefP (by norm_num[A,C]) (by norm_num))
open RankCircuits NSA
variable{u}
def qTi (u:Param) (n:(ND ℕ)) (w:ℝ) (d:ℕ)
  (j k:(ND ℕ)) (ε R:ℝ):Prop :=
 (by refine Pin21.pred (adB1 (adB1 (adB1 start j) k) n) ?_;exact(λρ => @Jets.LocParams u d ρ.1.1.2 ρ.1.2 ε (@HMul.hMul ℝ ℝ ℝ _ (Nat.cast ρ.2) (@HMul.hMul ℝ ℝ ℝ _ (@OfNat.ofNat ℝ (nat_lit 10) (@instOfNatAtLeastTwo ℝ (nat_lit 10) _ (by (exact @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8))))) w)) R))
open RankCircuits.NSA.Pin21
lemma wP (p:Prop):p=pred start (λ _=>p):=by
 have h:Rel start p (λ _=>p):=⟨λ _=>Transfer.Tr.use⟩
 have k:Rel start (pred start (λ _=>p)) (λ _=>p) :=
  W4 (p:=λ _:Unit=>p) W1
 exact propext (Claim.use (C:=start) ⟨_,iffV h k⟩ (λ _=>Iff.rfl))
lemma Ft {n:ND ℕ} (hn:Growth.Much 2 1 (n:ND ℝ))
  {w:ℝ} (hw:0<w):1<=(n:ND ℝ)*std w:=by
 have hp:(0:ND ℝ)<std w:=std_strictMono hw
 have h:=hn.mul_cancel_right hp.ne'
 rw [FU] at h
 exact (((trop_std w).2.resolve_left hp.ne').trans_much h).le_one
  (PU (Op.cast_pos hn) hp)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 510000 in
lemma Y7.loc {d:ℕ} {a w ε R:ℝ} (h:Y7 u w d a ε R)
   {n j k:(ND ℕ)} (hj:Sized n j a)
   (hk:(k:(ND ℝ))<=2*((n:(ND ℝ))*std w)):
   qTi u n w d j k ε R:=by
 obtain ⟨hε,hε',hR,ha,hm⟩:=h
 have hw:=hj.pos.trans_le ha
 have hn:0<(n:(ND ℝ)):=Op.cast_pos hj.precision
 have hlo:=hj.lower
 have hhi:=hj.upper
 (revert hk hn hlo hhi;refine (askSt (adB1 (adB1 (adB1 start k) n) j) _).use ?_;rintro ⟨⟨⟨_,k⟩,n⟩,j⟩ hk hn hlo hhi)
 refine ⟨hε,hε',by positivity,hR, ?_⟩
 norm_num at hk hhi
 have hj:(j:ℝ)<=2*((n:ℝ)*w):=hhi.trans (by gcongr)
 have hL:1<=u.L:=by exact u.L0
 calc
   _<=u.L*(n*(10*w)*u.L+(2*(n*w)+2*(n*w))*u.L):=by
     gcongr ?_*(?_+(?_ + ?_)*?_)
     exact le_mul_of_one_le_right (by positivity) hL
   _=n*(14*u.L^2*w):=by ring
   _<=n*(20*u.L^2*w):=by gcongr;norm_num
   _<=n*(ε^3*R^2*a*d^2):=by gcongr
   _=ε^3*R^2*(n*a)*d^2:=by ring
   _<=_:=by gcongr
lemma Y7.qS4 {d:ℕ} {a w ε R:ℝ} (h:Y7 u w d a ε R)
  {n j:(ND ℕ)} (hj:Sized n j a):
  qTi u n w d j 1 ε R:=by
 have ha:=h.2.2.2.1
 apply h.loc hj
 have hw:(0:(ND ℝ))<std w:=std_strictMono (hj.pos.trans_le ha)
 rw [show ((1:(ND ℕ)):(ND ℝ))=1 by simp]
 exact one_le_mul_of_one_le_of_one_le one_le_two (Ft hj.precision (hj.pos.trans_le ha))
end RFS.Arch
section
open RankCircuits.NSA.Pin21 RankCircuits EC NSA Pas
section
open RFS NSA.Tiny NSA.Transfer NSA.Transfer.Prog NSA.ShelfModel
private lemma Jt {j:ShelfModel.Stage} {A B C:SB.{0}} {x:HP A B} {y:HP A C}
  {U V W:Sample->Type} {X:∀ i,Port (U i) (V i)} {Y:∀ i,Port (U i) (W i)}
  (a:XB j A U) (b:XB j B V) (c:XB j C W)
  (hx:XB j x X) (hy:XB j y Y) (h:hpOrth x y) (v:∀ i,(X i).Orth (Y i)):
  XB j (hpPair x y h) (λi=>(X i).pair (Y i) (v i)) :=
 zr (zv (Γ:=((ρ:(ρ:(_:(_:(_:PUnit.{1})×Type)×Type)×Type)×Port ρ.1.1.2 ρ.1.2)×Port ρ.1.1.1.2 ρ.1.2))
  (P:=λρ=>ρ.1.2.Orth ρ.2) (y:=v) (zm (zm (zm (zm (zm zk a) b) c) hx) hy))
private lemma EZ {j:ShelfModel.Stage} {V F W:Obj.{0}} {a:HP V F} {b:HP F W}
  {I J K:Sample->Type} {u:∀ i,Port (I i) (J i)} {v:∀ i,Port (J i) (K i)}
  (s:Rep j V I) (w:Rep j F J) (z:Rep j W K) (p:Rep j a u) (q:Rep j b v):
  Rep j (hpSub a b) (λi=>(u i).sub (v i)) :=
 zr (zm (zm (zm (zm (zm zk s) w) z) p) q)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 510000 in
lemma RankCircuits.Pas.qIq {S A B C:Obj.{0}} (x:HP S A)
  (y:HP A B) (z:HP A C) (h:hpOrth y z):
  hpSub x (hpPair y z h)=hpPair (hpSub x y) (hpSub x z) (h.inside x):=by
 let Γ:=adB1 (adB1 (adB1 (adB1 (adB1 (adB1 (adB1 start S) A) B) C) x) y) z
 obtain ⟨j,d,q⟩:=Γ.ok
 have s:=q.1.1.1.1.1.1.2
 have a:=q.1.1.1.1.1.2
 have b:=q.1.1.1.1.2
 have c:=q.1.1.1.2
 have X:=q.1.1.2
 have Y:=q.1.2
 have Z:=q.2
 have hz:Tr j (hpOrth y z) (λi=>(d i).1.2.Orth (d i).2) :=
  zq (zm (zm (zm (zm (zm zk a) b) c) Y) Z)
 obtain ⟨r,_,h'⟩:=reindex_of_eventually (hz.mp h)
 have xy:=EZ (s.reidx r) (a.reidx r) (b.reidx r) (X.reidx r) (Y.reidx r)
 have xz:=EZ (s.reidx r) (a.reidx r) (c.reidx r) (X.reidx r) (Z.reidx r)
 have yz:=Jt (a.reidx r) (b.reidx r) (c.reidx r) (Y.reidx r) (Z.reidx r) h h'
 apply ((EZ (s.reidx r) (a.reidx r) (rep_prod (b.reidx r) (c.reidx r)) (X.reidx r) yz).eq_iff
  (Jt (s.reidx r) (b.reidx r) (c.reidx r) xy xz (h.inside x)
   (λi=>(h' i).inside _))).mpr
 refine Filter.Eventually.of_forall λi => ?_
 refine Port.ext (λ _=>rfl) ?_
 intro w p
 simp[Port.sub_put,Port.pair_put]
end
namespace RFS
open Arch Jets
section
variable{E:Geo}{u:Param}{D:ActData E u}
namespace Arch.Frame
variable{d:ℕ}(J:ArchKit D.arena){j k:(ND ℕ)}
private def ztR {A:Obj.{0}} [HIdx A] {K:Type} [Field K]
   (M:HMatrix A A K) (x:(ND ℝ)):Prop :=
 (by refine Pin21.pred (adB1 (adB1 (adB1 start A) M) x) ?_
     exact λρ=>(∀ f:Fintype ρ.1.1.2, @Matrix.rank _ _ K f _ ρ.1.2 = @Fintype.card _ f) ∧
      (∀ i j,IsIntegral ℤ (ρ.1.2 i j)) /\ ∀ i j (v:Arch K), ‖v (ρ.1.2 i j)‖ <= Real.exp ρ.2)
private lemma Ct {I K:Type} [Field K] [f:Fintype I] {M:Matrix I I K}
  (h:M.rank=Fintype.card I):∀ g:Fintype I, @Matrix.rank _ _ K g _ M = @Fintype.card I g :=
 λg=>by rw[HV g f];exact h
private lemma zLD {F:Frame D d} {A:Obj.{0}} [HIdx A]
   (p:HP D.S A) (M:HMatrix A A D.K)
   (e:F.raw=Op.inflate p (Op.ofMatrix M)) {c:ℝ} (hc:0<=c)
   (h:ztR M (D.n*std c)):
   F.Valid c:=by
 constructor
 · exact hc
 · rw [e]
   apply Op.inflate_isUnit
   rw [Op.isUnit_ofMatrix,isUnit_iff_exists]
   (revert h;refine (askSt (adB1 (adB1 (adB1 (adB1 (adB1 start A) M) D.n) (idxFin (I:=A))) (idxDec (I:=A))) _).use ?_;rintro ⟨⟨⟨⟨⟨_,A⟩,M⟩,cap3⟩,cap1⟩,cap5⟩ h;letI:=cap1;letI:=cap5)
   rw [← isUnit_iff_exists,Matrix.isUnit_iff_rank_card,Nat.card_eq_fintype_card]
   exact h.1 cap1
 · simp [e]
 · rw [e,Op.inflate_integral]
   (revert h;refine (askSt (adB1 (adB1 (adB1 start A) M) D.n) _).use ?_;rintro ⟨⟨⟨_,A⟩,M⟩,cap3⟩ h)
   intro i j g
   simp only [Matrix.map_apply,MonoidAlgebra.coeff_single]
   classical
   rw [Finsupp.single_apply]
   split
   · exact h.2.1 ..
   · exact isIntegral_zero
 · rw [e,Op.inflate_bdd]
   (revert h;refine (askSt (adB1 (adB1 (adB1 start A) M) D.n) _).use ?_;rintro ⟨⟨⟨_,A⟩,M⟩,cap3⟩ h)
   intro i j g v
   classical
   simp only [Matrix.map_apply,MonoidAlgebra.coeff_single,Finsupp.single_apply]
   split
   · exact h.2.2 ..
   ·simpa using(Real.exp_nonneg _)
variable[NeZero d]{a b:ℝ}
set_option maxRecDepth 4096 in
set_option maxHeartbeats 510000 in
lemma Bq (p:HP D.S (HCoord d j)) (hd:d ∣ u.D) (hj:Sized D.n j a) (t:u.Γ):
  (tor J p t).Valid (2*a*u.L^2):=by
 have ha:=hj.pos
 refine zLD (F:=(tor J p t)) p (by refine (im (ad start j) _).pick ?_;exact (λρ=>J.tor d ρ.2 t)) ?_ ?_ ?_
 · rfl
 · positivity
 have h:=hj.dyadic
 have hb:=hj.upper
 (revert h hb;refine (askSt (adB1 (adB1 start j) D.n) _).use ?_;rintro ⟨⟨_,j⟩,cap2⟩ h hb)
 have hg:=J.tor_good d j hd h t
 refine ⟨Ct hg.rank,hg.integral,λi j v=>(hg.bound i j v).trans ?_⟩
 apply Real.exp_le_exp.mpr
 exact(GX hb (KU _)).trans (by apply le_of_eq;ring)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 510000 in
lemma qCK (p:HP D.S ((ProdObj (HCoord d j) (HFin k)))) (hd:d ∣ u.D)
   (hj:Sized D.n j a) (hk:Sized D.n k b):
   (formal J p).Valid (2*(a+b)*u.L^2):=by
 have ha:=hj.pos
 have hb:=hk.pos
 refine zLD (F:=(formal J p)) p (by refine (im (ad (ad start j) k) _).pick ?_;exact (λρ=>J.formal d ρ.1.2 ρ.2)) ?_ ?_ ?_
 · rfl
 · positivity
 have h:=hj.dyadic
 have h₁:=hj.upper
 have h₂:=hk.upper
 (revert h h₁ h₂;refine (askSt (adB1 (adB1 (adB1 start j) D.n) k) _).use ?_;rintro ⟨⟨⟨_,j⟩,cap2⟩,k⟩ h h₁ h₂)
 have hg:=J.formal_good d j hd h k
 refine ⟨Ct hg.rank,hg.integral,λx y v=>(hg.bound x y v).trans (Real.exp_le_exp.mpr ?_)⟩
 refine (GX ((dcj _ (by positivity)).trans
   (CZ h₁ (le_trans (by exact_mod_cast y.2.isLt.le) h₂))) (KU _)).trans ?_
 apply le_of_eq;ring
set_option maxHeartbeats 380000 in
lemma qCG (p:HP D.S ((ProdObj (HCoord d j) (HFin k)))) (hd:d ∣ u.D)
  (hj:PowTwo j) (x y:D.S) (g:Hy Gate)
  (h:(formal J p).raw.coeff x y g≠0):
  let f:=hpSub p hpSnd
  hval (f x)<=hval (f y) ∧
  Op.archBdd ((formal J p).raw.coeff x y g)
   (((j:(ND ℝ))+hval (f y) - hval (f x))*std (u.L^2)):=by
 dsimp only [formal] at h ⊢
 rw [Op.coeff_inflate,ArchKit.formalOp,Op.coeff_ofMatrix] at h ⊢
 split_ifs at h ⊢ <;> try exact (h rfl).elim
 simp only [hpSub_apply]
 revert h
 try dsimp only
 generalize ieval (hpGet p) x=X
 generalize ieval (hpGet p) y=Y
 revert hj
 refine (askSt (adB1 (adB1 (adB1 (adB1 start j) k) X) Y) _).use ?_
 rintro ⟨⟨⟨⟨_,j⟩,k⟩,X⟩,Y⟩ hj h
 have hg:=J.formal_good d j hd hj k
 refine ⟨le_of_not_gt ?_,hg.bound X Y⟩
 exact λhlt=>h (hg.tri _ _ hlt)
end Arch.Frame
namespace Jets.Workshop
variable{s:ℝ}(W:Workshop D s)(J:ArchKit D.arena)
def RT(t:u.Γ):Frame D (u.lvl none):=Frame.tor J (W.station none) t
def P7(i:Fin u.cap):Frame D (u.lvl (some i)):=Frame.formal J (W.both (some i))
lemma qCQ (t:u.Γ):
  (W.RT J t).Valid (2*(s*u.L^5)*u.L^2) :=
 Frame.Bq J _ (u.lvl_dvd _) (u.j_sized D.large W.pos none) _
lemma mJ (i:Fin u.cap):
  (W.P7 J i).Valid (2*(u.jScale s (some i)+s*u.L^2)*u.L^2) :=
 Frame.qCK J _ (u.lvl_dvd _) (u.j_sized D.large W.pos _) (u.k_sized D.large W.pos)
lemma qCT (i:Fin u.cap) (x y:D.S) (g:Hy Gate)
  (h:(W.P7 J i).raw.coeff x y g≠0):
  hval (W.probe x)<=hval (W.probe y) ∧
  Op.archBdd ((W.P7 J i).raw.coeff x y g)
   (((u.j D.n s (some i):(ND ℝ))+hval (W.probe y) - hval (W.probe x))*std (u.L^2)):=by
 have:=Frame.qCG J (W.both (some i)) (u.lvl_dvd _)
  (u.j_sized D.large W.pos _).dyadic x y g h
 rw [show hpSub (W.both (some i)) hpSnd=W.probe from hpPair_snd _] at this
 exact this
variable{M:Type}(l:Layout u M)
section
variable(β:M->ℤ)(t:u.Γ)
lemma zGR:
  W.B9 J l β t=(W.RT J t).test (gates D.arena l (u.lvl_dvd _) β) :=
 Frame.zJd ..
lemma zGQ:Eligible D.n l.safe (W.B9 J l β t):=by
 rw [zGR]
 exact(W.qCQ J t).eligible (λ _=>l.mark_shift _)
end
variable(i:Fin u.cap)(β:M->ℤ)
lemma DL:
  W.B4 J l i β=(W.P7 J i).test (gates D.arena l (u.lvl_dvd _) β) :=
 Frame.qCH ..
lemma PQ:(W.B4 J l i β).Good D.n:=by
 rw[DL];exact(W.mJ J i).Vp _
lemma Tp:Eligible D.n l.safe (W.B4 J l i β):=by
 rw [DL]
 exact(W.mJ J i).eligible (λ _=>l.mark_shift _)
lemma zGW (x y:D.S) (g:Hy Gate)
  (h:(W.B4 J l i β).coeff x y g≠0):W.fl x=W.fl y :=
 Op.diag_inflate (W.za9 i) h
lemma zG2:Tri W (W.B4 J l i β):=by
 intro x y g h
 rw [DL,Frame.Px] at h
 exact(W.qCT J i x y _ h).1
lemma both_inside (i:u.Index):∃ p,W.both i=hpSub W.port p:=by
 refine ⟨hpPair (hpSub hpFst (Pool.port _ _ _ i)) hpSnd (hpFst_orth_snd.sub_left _), ?_⟩
 simp only [qIq, <- hpSub_assoc]
 rfl
lemma zG1:OnPort W.port (W.B4 J l i β):=by
 obtain ⟨p,hp⟩:=W.both_inside (some i)
 rw [B4,hp,Op.inflate_subport]
 exact⟨_,rfl⟩
end Jets.Workshop
end
open Op
namespace Arch
variable{D:Script}{ι:Type}[LinearOrder ι]
structure Flow (b:(Arr D.S (ND ι))) (a:ι->ℝ) (δ:ℝ) (A:D.R):Prop where
 good:A.Good D.n
 zero {i j}:j < i->block b i*A*block b j=0
 cost {i j}:i<=j->(block b i*A*block b j).cost D.n<=a i - a j+δ
private lemma qCb {b:(Arr D.S (ND ι))} {a:ι->ℝ} {δ:ℝ} {A:D.R}
  (ha:Antitone a) (hδ:0<=δ) (hA:A.Good D.n)
  (h:∀ i j x y g,b x=std i->b y=std j->A.coeff x y g≠0 →
     i<=j/\Op.archBdd (A.coeff x y g) (D.n*std (a i - a j+δ))):
  Flow b a δ A where
 good:=hA
 zero hij:=block_zero _ _ _ _ λx y g hx hy =>
  of_not_not λhe=>hij.not_ge (h _ _ x y g hx hy he).1
 cost {i j} hij:=by
  have hg:(block b i*A*block b j).Good D.n :=
   ((good_block ..).mul hA).mul (good_block ..)
  have hb:(block b i*A*block b j).Bdd (D.n*std (a i - a j+δ)):=by
   have hz (r:(ND ℝ)):Op.archBdd (0:Hy D.K) r:=by
     (refine (askSt (adB1 start r) _).use ?_;rintro ⟨_,r⟩);simp [Real.exp_nonneg]
   rw [Op.bdd_iff]
   intro x y g
   rw [coeff_mul_block,coeff_block_mul]
   split_ifs with hy hx
   · by_cases he:A.coeff x y g=0
     · rw [he];exact hz _
     exact (h _ _ x y g hx hy he).2
   · exact hz _
   · exact hz _
  refine (hb.good hg.supp hg.integral ?_ (NV (sub_nonneg.mpr (ha hij)) hδ)).2
  rw [WU,mul_div_cancel_right₀ _ (cast_pos D.fits.large).ne']
  exact M3 _
def fund(u:Param) (s:ℝ):=s*u.L^4
def depth(u:Param) (s:ℝ) (i:Fin (rows u)):=fund u s*tilt _ i
variable{u:Param}{s:ℝ}
lemma jE(u:Param) (hs:0<s):0<fund u s:=by exact PU hs (pow_pos u.L_pos _)
lemma Rz (hs:0<s):Antitone (depth u s) :=
 λ _ _ h=>MX (tilt_strictAnti.antitone h) (jE _ hs).le
open Param
set_option maxRecDepth 8192 in
private lemma ziV(u:Param):r0/rows u<=blur u/2:=by (have hp:=u.P_pos;have hr:=(QK u).1;have hrr:(0:ℝ)<rows u:=lt_of_lt_of_le (pow_pos hp _) hr;rw[blur];field_simp;linarith only[hr,u.coefP (a:=44*A) (b:=45*A) (c:=2*r0) (by norm_num[A]) (by norm_num[r0,C0])])
set_option maxRecDepth 8192 in
private lemma priceJ {i:Fin u.cap} (hs:0<s) {n j:ℕ} (hn:0<(n:ℝ))
   (hj:(j:ℝ)<=2*(n*u.jScale s (some i))):
   (j:ℝ)*u.L^2<=n*fund u s*blur u/2:=by
 simp only [jScale] at hj
 (have hl:=u.L_pos;have hp:=u.P_pos;have hx:=u.X_pos
  have hd:(u.D:ℝ)=u.P^B:=by rw [u.D_real,Param.P,←pow_mul]
  refine (GX hj (by positivity)).trans ?_
  rw [hd,fund,blur]
  field_simp
  ring_nf
  rw[←pow_add,WU _ 4];exact(u.coefP (b:=B*2) (by norm_num[C,A,B]) (by norm_num)).trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ u.L0)))
private lemma ziS {j k n L B D R Y:ℝ}
   (hs:0<s) (hk':0<k) (hn:0<n) (hb:0<B) (hr:0<=D)
   (hj':j*L^2<=n*(s*L^4)*B/2)
   (hk:k<=2*(n*(s*L^2))) (hsmall:R<=B/2)
   (hdiff:r0*Y/k<=D+R):(j+Y)*L^2<=n*((s*L^4)*D+(s*L^4)*B):=by
 have hr0:0<r0:=by norm_num [r0,C0]
 have hb':Y<=(D+B/2)*(n*(s*L^2)):=by
   calc
     _<=((D+R)*k)/r0:=by
       rw [le_div_iff₀ hr0,WU Y]
       exact (UK hk').mp hdiff
     _<=_:=by
       rw [mul_div_assoc]
       refine mul_le_mul (add_le_add_right hsmall _) ?_ (by positivity) (NV hr (by positivity))
       rw [UK hr0,WU _ r0]
       exact hk.trans (GX (by norm_num [r0,C0]) (by positivity))
 rw [AV]
 refine (CZ hj' (GX hb' (KU _))).trans ?_
 exact le_of_eq (by ring)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 550000 in
private lemma price {i:Fin u.cap} (hs:0<s) {n j k:ℕ} (hn:0<(n:ℝ))
   (hj:(j:ℝ)<=2*(n*u.jScale s (some i)))
   (hk:(k:ℝ)<=2*(n*(s*u.L^2)))
   {x y:Fin k} (h:x<=y):
   (j+(y.val:ℝ) - x.val)*u.L^2 ≤
    n*(depth u s (bucketStd (rows u) k x) - depth u s (bucketStd (rows u) k y) +
     fund u s*blur u):=by
 let R (z:Fin k):=tilt _ (bucketStd (rows u) k z)
 have hk':(0:ℝ)<k:=by exact_mod_cast Fin.pos x
 have hdiff:r0*((y.val:ℝ) - x.val)/k<=R x - R y+r0/rows u:=by
   rw [mul_sub,sub_div]
   linear_combination
     (bucketStd_tilt_bounds (rows u) x).1+(bucketStd_tilt_bounds (rows u) y).2
 have hr:0<=R x - R y :=
   sub_nonneg.mpr (tilt_strictAnti.antitone (bucketStd_mono h))
 rw [depth,depth,← mul_sub]
 change _<=(n:ℝ)*(fund u s*(R x - R y)+_)
 rw [add_sub_assoc]
 exact ziS hs hk' hn (by have hp:=u.P_pos;unfold blur;positivity) hr
   (priceJ hs hn hj) hk (ziV u) hdiff
end Arch
namespace Jets.Workshop
variable {E:Geo} {u:Param} {D:ActData E u} {s:ℝ}
 (W:Workshop D s) (J:ArchKit D.arena) (i:Fin u.cap)
def K7:(Arr D.S (ND (Fin (rows u)))) :=
 icomp (bucket (rows u) _) (hpGet W.probe)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 430000 in
private lemma zkj {m:ℕ} [NeZero m] (N Q K:ND ℕ) (X Y:HFin K)
  (Z:Hy D.K) (a b:Fin m) (r e L:ℝ) (F:Fin m->Fin m->ℝ)
  (pr:∀ {n j k:ℕ},0<(n:ℝ)->(j:ℝ)<=2*(n*r) →
   (k:ℝ)<=2*(n*e) -> ∀ {x y:Fin k},x<=y →
   (j+(y.val:ℝ) - x.val)*L<=n*F (bucketStd m k x) (bucketStd m k y))
  (ht:hval X<=hval Y)
  (hb:Op.archBdd Z (((Q:ND ℝ)+hval Y - hval X)*std L))
  (hx:bucket m K X=std a) (hy:bucket m K Y=std b)
  (hj:(Q:ND ℝ)<=2*(N*std r))
  (hk:(K:ND ℝ)<=2*(N*std e))
  (hn:0<(N:ND ℝ)):
  a<=b/\Op.archBdd Z (N*std (F a b)):=by
 rw [wP (a<=b)]
 revert ht hb hx hy hj hk hn
 refine (askSt (adB1 (adB1 (adB1 (adB1 (adB1 (adB1 start N) K) Q) X) Y) Z) _).use ?_
 rintro ⟨⟨⟨⟨⟨⟨_,n⟩,k⟩,j⟩,X⟩,Y⟩,Z⟩ ht hb hx hy hj hk hn
 rw [← hx, <- hy]
 refine ⟨bucketStd_mono ht,λv=>(hb v).trans (Real.exp_le_exp.mpr ?_)⟩
 norm_num at hj hk
 exact pr hn hj hk ht
set_option maxRecDepth 8192 in
set_option maxHeartbeats 510000 in
private lemma zmf (a b:Fin (rows u)) (x y:D.S) (g:Hy Gate)
  (hx:W.K7 x=std a) (hy:W.K7 y=std b)
  (h:(W.P7 J i).raw.coeff x y g≠0):
  a<=b/\Op.archBdd ((W.P7 J i).raw.coeff x y g)
   (D.n*std (Arch.depth u s a - Arch.depth u s b+fund u s*blur u)):=by
 obtain ⟨ht,hb⟩:=W.qCT J i x y g h
 clear h
 have hj:=(u.j_sized D.large W.pos (some i)).upper
 have hk:=(u.k_sized D.large W.pos).upper
 have hn:=Op.cast_pos D.large
 unfold K7 at hx hy
 rw [icomp_apply] at hx hy
 exact zkj (D:=D) D.n (u.j D.n s (some i)) (u.k D.n s)
  (W.probe x) (W.probe y) ((W.P7 J i).raw.coeff x y g)
  a b (u.jScale s (some i)) (s*u.L^2) (u.L^2)
  (λa b=>Arch.depth u s a - Arch.depth u s b+fund u s*blur u)
  (λ{_ _ _} hn hj hk {_ _} ht=>price (i:=i) W.pos hn hj hk ht)
  ht hb hx hy hj hk hn
set_option maxRecDepth 4096 in
set_option maxHeartbeats 510000 in
lemma qCU:
   Arch.Flow (D:=D.script) W.K7 (Arch.depth u s) (fund u s*blur u) (W.P7 J i).raw :=
 Arch.qCb (Arch.Rz W.pos) (by (have:=W.pos;have:=u.L_pos;have:=u.P_pos;unfold fund blur;positivity)) (W.mJ J i).good
   (W.zmf J i)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 510000 in
lemma zGZ {M:Type} (l:Layout u M) (β:M->ℤ):
  Arch.Flow (D:=D.script) W.K7 (Arch.depth u s) (fund u s*blur u) (W.B4 J l i β):=by
 refine Arch.qCb (Arch.Rz W.pos) (by (have:=W.pos;have:=u.L_pos;have:=u.P_pos;unfold fund blur;positivity)) (W.PQ ..) ?_
 intro a b x y g hx hy
 rw [DL,Frame.Px]
 exact W.zmf J i _ _ _ _ _ hx hy
end RFS.Jets.Workshop
end
namespace RFS.Arch
section
open RankCircuits EC NSA NumberField Conjectures.Bsd.SeedC03.HeckeWeil.AR Stage Obj Paint
variable{u:Param}{E:Geo}{D:ActData E u}{d:ℕ}
namespace Frame
variable(F:Frame D d)(g:Grid d->Gate)
lemma qh9 (i):
  F.bend g*Op.block F.point i=Op.gate (g i)*Op.block F.point i:=by
 classical
 rw [bend, <- Op.LF,gates]
 obtain ⟨p,_⟩:=F
 dsimp only
 (refine (askSt (adB1 (adB1 (adB1 (adB1 start D.S) (idxFin (I:=D.S))) (idxDec (I:=D.S))) p) _).use ?_;rintro ⟨⟨⟨⟨_,A⟩,fin⟩,dec⟩,p⟩;letI:=fin;letI:=dec)
 simp only [Matrix.diagonal_mul_diagonal]
 congr 1
 funext x
 by_cases h:p x=i <;> simp[h]
variable[NeZero d]{S:Square D.script}(t:Tape S)[t.Register]
lemma bend_inv:
  t.act (F.bend g)*t.act (F.bend g⁻¹)=1:=by
 rw [← t.act_mul (F.bend_good _).rat (F.bend_good _).rat, <- nI,
  Ring.mul_inverse_cancel _ (F.bend_unit _),t.act_one]
lemma Ku:Function.Bijective (t.act (F.bend g)):=by
 refine Hom.bijective_of_comp ?_ (F.bend_inv g t)
 have e:=F.bend_inv g⁻¹ t
 rw [inv_inv] at e
 exact e
def twist(a:D.script.R):=F.bend g⁻¹*a*F.bend g
omit [NeZero d] in
lemma zKL {ι:Type} (b:(Arr D.S (ND ι))) (i j):
  F.twist g (Op.block b i*F.raw*Op.block b j)=Op.block b i*F.test g*Op.block b j:=by
 have hi:Commute (F.bend g⁻¹) (Op.block b i):=F.Lu g⁻¹ _
 have hj:Commute (F.bend g) (Op.block b j):=F.Lu g _
 simp only[twist,test,dbd,hi.left_comm,hj.eq]
lemma qEC {a:D.script.R} (ha:a.Rat D.n) (X Y:t.Cut):
  gap ((t.act (F.twist g a)).map X) Y =
   gap ((t.act a).map ((t.act (F.bend g)).map X)) ((t.act (F.bend g)).map Y):=by
 rw [← Hom.gap_map_eq (F.Ku g t).1,twist,
  t.act_mul ((F.bend_good _).rat.mul ha) (F.bend_good _).rat,
  t.act_mul (F.bend_good _).rat ha,
  <- Hom.mul_map, <- dbd, <- dbd,bend_inv,FU,Hom.mul_map]
end Frame
namespace Canvas
variable [NeZero d] {S:Square D.script} {t:Tape S} [t.Register]
 [IsTotallyComplex D.script.K] {n:ℕ} {w:ℝ} (c:Canvas t n w)
 (F:Frame D d) (g:Grid d->Gate)
lemma qij (z):
  t.act (F.bend g)*(c.mesh F.point).e z =
   (c.mesh F.point).e z*t.act (Op.gate (g z.2)):=by
 rw [← (c.gate_commute_mesh ..).eq]
 have e:(c.mesh F.point).e z=t.act (Op.block F.point z.2)*c.prism.e z.1 :=
  (c.prism_commute_block F.point z.1 z.2).eq
 rw [e, <- dbd, <- dbd,
  <- t.act_mul (F.bend_good _).rat (Op.rat_block ..),
  F.qh9,t.act_mul (Op.rat_gate _) (Op.rat_block ..)]
lemma qid {X} (hx:∀ v,t.Cheap (X v)) (hs:∀ v,t.Sp (X v)):
   (t.act (F.bend g)).map (c.prism.blocks.glue X) =
    (c.mesh F.point).blocks.glue (λz=>t.motion (g z.2) (X z.1)):=by
 have h:(c.mesh F.point).blocks.glue (λz=>X z.1)=c.prism.blocks.glue X :=
   c.prism.joint_glue _ _ (λv=>c.stable_prism (hx v) (hs v) _)
    (λv _=>hs v (Op.good_block ..) (Op.pure_block ..))
 have he z:=c.stable_mesh F.point (hx _) (hs _) z (X:=X z.1)
 rw [← h,(c.mesh F.point).glue_map he,Hom.map_iSup,(c.mesh F.point).glue_map ?_]
 · refine iSup_congr λz => ?_
   rw [← Hom.mul_map,c.qij,Hom.mul_map,t.motion_apply]
 · intro z
   rw [t.motion_apply]
   exact(he z).map (c.gate_commute_mesh ..).symm.eq
end Canvas
end
namespace Canvas
open RankCircuits EC NSA NumberField Conjectures.Bsd.SeedC03.HeckeWeil.AR Stage Obj Paint
variable {u:Param} {E:Geo} {D:ActData E u} {d:ℕ} [NeZero d]
 {S:Square D.script} {t:Tape S} [t.Register] [IsTotallyComplex D.script.K]
 {n:ℕ} {w:ℝ} (c:Canvas t n w)
 (F:Frame D d) (g:Grid d->Gate)
 (r:InfinitePlace D.script.K->Grid d->Grid d->Prop)
def Match (X Y:t.Cut) (δ:ℝ):Prop :=
 ∃ U V,(∀ z,t.Cheap (U z))/\(∀ z,t.Sp (U z)) ∧
  (∀ v i j,r v i j->U (v,j)<=V (v,i)) ∧
  dist ((t.act (F.bend g)).map X) ((c.mesh F.point).blocks.glue U)<=δ ∧
  dist ((t.act (F.bend g)).map Y) ((c.mesh F.point).blocks.glue V)<=δ
variable{c F g r}{δ ε:ℝ}{X Y:t.Cut}{f:D.script.R}{m p q:ℕ}
set_option maxRecDepth 4096 in
set_option maxHeartbeats 510000 in
lemma Match.gap_taper (h:c.Match F g r X Y δ)
  (hm:m<=n) (hp:p<=q) (hq:q <= m)
  (hf:f.Good D.n) (hu:f.Pure) (hc:f.cost D.n<=c.span (q-p))
  (hs:Sharp (D:=D.script) (ι:=Grid d) F.point r (wet D.script f) w ε):
  gap ((t.act (F.twist g f)).map (c.taper m p X)) (c.taper m q Y)<=ε+δ+δ:=by
 have eqn (k:ℕ) (hk:k<=n) (Z) :=
  c.map_taper (m:=m) (F.bend_good g) (F.YR g).le (F.Ku g t) hk Z
 rw [F.qEC g t hf.rat,eqn _ ((hp.trans hq).trans hm),eqn _ (hq.trans hm)]
 obtain ⟨U,V,hU,hU',hUV,hX,hY⟩:=h
 refine (c.gap_taper hm hp hq hf hu hc ..).trans
  ((Hom.gap_map_dist ..).trans (CZ (CZ ?_ hX) hY))
 refine c.gap_sharp (c.rate_scaled hf hu hc) ?_ hU hU' hUV
 rw [wet_mul D.script (c.retreat_pure _) hu]
 exact hs.shrink c.q (c.span_nonneg _)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 510000 in
lemma Match.qEu (h:c.Match F g r X Y δ)
   (hm:m<=n) (hy:(c.back m).Stable Y)
   (hf:f.Good D.n) (hu:f.Pure) (hc:f.cost D.n<=c.span m)
   (hs:Sharp (D:=D.script) (ι:=Grid d) F.point r (wet D.script f) w ε):
   gap ((t.act (F.twist g f)).map X) Y<=ε+δ+δ+m/n+m/n:=by
 refine (Hom.gap_map_dist ..).trans (CZ (CZ
   (h.gap_taper hm (Nat.zero_le m) AY hf hu hc hs) ?_) ?_)
 · rw [dist_comm]
   exact c.dist_taper hm (Nat.zero_le m) (by rw [back_zero];exact .one)
 · rw [dist_comm]
   exact c.dist_taper hm AY hy
end Arch.Canvas
section
open RankCircuits EC NSA Pas Jets Conjectures.Bsd.SeedC03.HeckeWeil.AR Function
namespace Tape
variable{D:Script}{S:Square D}(t:Tape S)
def Fresh {A:SB.{0}} (p:HP D.S A) (X:t.Cut):Prop :=
 ∀ ⦃f:D.R⦄, f.Rat D.n->f.Pure->OnPort p f->t.Stable f X
structure Auto (I:Set ℕ) (f:D.R):Prop where
 good:f.Good D.n
 supp:f.Supported {g | g.On I}
 bij:Bijective (t.act f)
variable[FlagTheory.{1}](m:Meter (F t.Cut))
inductive Recipe (I:Set ℕ):t.Cut->Prop
 | top:Recipe I ⊤
 | bot:Recipe I ⊥
 | ray {z:Chamber} (hz:z.On I) (r:ℝ):Recipe I (cut (m.eval z) r)
 | proj {f:D.R} (h:f.Good D.n) (hp:f.Pure) (hi:f*f=f):Recipe I (t.act f).range
 | map {f} (h:t.Auto I f) {X}:Recipe I X->Recipe I ((t.act f).map X)
 | inf {X Y}:Recipe I X->Recipe I Y->Recipe I (X⊓Y)
 | sup {X Y}:Recipe I X->Recipe I Y->Recipe I (X⊔Y)
structure Calibrated [t.Register]:Prop where
 action:m.action=t.motion
 tensor:m.Tensor
 cheap (a r):t.Cheap (cut (m.dial a) r)
 inv (a r):t.Sp (cut (m.dial a) r)
end Tape
open Param
namespace Jets.Workshop
variable{E:Geo}{u:Param}{D:ActData E u}{s:ℝ}(W:Workshop D s)
def label (N:ℕ) [NeZero N]:(Arr D.S (ND (Fin N))) :=
 icomp (bucket N _) (hpGet W.probe)
variable{S:Square D.script}[FlagTheory.{1}](t:Tape S)[t.Register]
def offset (N:ℕ) [NeZero N]:=t.offset (W.label N) (tilt N)
end Jets.Workshop
namespace Arch
variable [FlagTheory.{1}] {E:Geo} {u:Param} {D:ActData E u} {S:Square D.script}
 (t:Tape S) [t.Register] (m:Meter (F t.Cut)) (J:ArchKit D.arena)
 {s:ℝ} (W:Workshop D s) {M:Type} (l:Layout u M)
structure Seed (Y:F t.Cut):Prop where
 source:∃ (z:Chamber) (f:D.script.R),z.On l.y.bits/\t.Auto l.y.bits f ∧
  Y=warp (t.act f) (m.eval z)
 recipe_Y (r):t.Recipe m l.y.bits (cut Y r)
 fresh_Y (r):t.Fresh W.port (cut Y r)
 size_Y:size Y<=2
 correlation:1<=Conjectures.Bsd.SeedC03.HeckeWeil.AR.pair (clip Y (-C0) C0) (m.f u l.y)
 absorb {α:Type} (q:M->α) (hq:Balanced (q ∘ l.mark)) (a:α->u.Γ):
  let H:=cadd Y (m.f u (q ∘ l.mark))
  dist (m.act (l.shift (a ∘ q)) H) H<=fog u
 B9 (β:M->ℤ) (hβ:∀ x, |β x| <= u.r) (x:u.Γ):
  dist (warp (t.act (W.B9 J l β x)) Y)
   (m.act (l.shift (λi=>β i•x)) Y)<=fog u
variable(N:ℕ)[NeZero N]
structure Prepared (Y Z:F t.Cut):Prop extends Seed t m J W l Y where
 recipe_Z:∃ I:Finset ℕ,Disjoint I l.mark.bits /\ ∀ r,t.Recipe m I (cut Z r)
 fresh_Z (r):t.Fresh W.port (cut Z r)
 simple:Simple Z
 cap:InCap (-C0) C0 Z
 close:dist Z (clip Y (-C0) C0)<=fog u
 height:spread t.ht Z <= s*u.L^4
 B4 (i:Fin u.cap) (β:M->ℤ) (hβ:∀ x, |β x| <= u.r):
  let H:=cadd Z (W.offset t N)
  dist (warp (t.act (W.B4 J l i β)) H) H<=1/u.P^(8*A)
end Arch
class ArchTheory [FlagTheory.{1}]:Prop where
 prepare {E:Geo} {u:Param} {D:ActData E u} {S:Square D.script}
  (t:Tape S) [t.Valid] (m:Meter (F t.Cut)) (J:ArchKit D.arena)
  {s:ℝ} (W:Workshop D s) {M:Type} (l:Layout u M)
  (N:ℕ) [NeZero N]:
  t.Calibrated m->u.P^(100*A)<=N →
   ∃ Y Z,Arch.Prepared t m J W l N Y Z
end
section
open RankCircuits.NSA.Pin21 RankCircuits EC NSA Pas Op Stage Obj Conjectures.Bsd.SeedC03.HeckeWeil.AR Param
variable[FlagTheory.{1}]
namespace Tape
variable{D:Script}{S:Square D}(t:Tape S)[t.Register]
lemma B8:rate (F t.Cut)=1 :=
 (rate_F t.Cut).trans t.total_cut
lemma Ic {ι κ:Type} [Fintype ι] [Fintype κ]
   {b:(Arr D.S (ND ι))} {b':(Arr D.S (ND κ))} {a:ι->ℝ} {a':κ->ℝ}
   {c:ℝ} (hc:0<=c) (hp:∀ x:D.S,(by refine Pin21.pred (adB1 (adB1 (adB1 (adB1 start D.5) b) x) b') ?_;exact (λρ => |a (ρ.1.1.2 ρ.1.2) - a' (ρ.2 ρ.1.2)| <= c))):
   dist (t.offset b a) (t.offset b' a')<=c:=by
 refine (dist_le_of_shift hc ?_ ?_).trans_eq ?_
 · apply t.specAction.flag_le_shift
   (revert hp;refine (askSt (adB1 (adB1 (adB1 start D.S) b) b') _).use ?_;rintro ⟨⟨⟨_,cap0⟩,b⟩,b'⟩ hp)
   intro x;linarith [(abs_le.mp (hp x)).2]
 · apply t.specAction.flag_le_shift
   (revert hp;refine (askSt (adB1 (adB1 (adB1 start D.S) b) b') _).use ?_;rintro ⟨⟨⟨_,cap0⟩,b⟩,b'⟩ hp)
   intro x;linarith [(abs_le.mp (hp x)).1]
 ·simp[t.B8]
end Tape
namespace Jets
variable {E:Geo} {u:Param} {D:ActData E u} {s:ℝ}
 {S:Square D.script} (W:Workshop D s)
lemma Workshop.qvc (t:Tape S) [t.Register] (m n:ℕ) [NeZero m] [NeZero n]:
   dist (W.offset t m) (W.offset t n)<=r0/m+r0/n:=by
 have hm:0<=r0/m:=by unfold r0 C0;positivity
 have hn:0<=r0/n:=by unfold r0 C0;positivity
 apply t.Ic (NV hm hn)
 unfold Workshop.label
 generalize W.probe=p
 (refine (askSt (adB1 (adB1 (adB1 start D.S) D.n) p) _).use ?_;rintro ⟨⟨⟨_,cap0⟩,cap1⟩,p⟩)
 intro x
 simp only [db9]
 exact abs_le.mpr (by constructor <;>
   linarith[bucketStd_tilt_bounds m (p.get x),bucketStd_tilt_bounds n (p.get x)])
variable{W}{f:D.script.R}
omit [FlagTheory.{1}] in
lemma Tri.tilt (h:Tri W f) (n:ℕ) [NeZero n] {x y g} (hf:f.coeff x y g≠0):
  let b:=W.label n
  (by refine Pin21.pred (adB1 (adB1 (adB1 (adB1 start D.S) b) y) x) ?_;exact (λρ=>RFS.tilt n (ρ.1.1.2 ρ.1.2)<=RFS.tilt n (ρ.1.1.2 ρ.2))):=by
 have hp:=h x y g hf
 unfold Workshop.label
 generalize W.probe=p at hp ⊢
 dsimp only
 (revert hp;refine (askSt (adB1 (adB1 (adB1 (adB1 (adB1 start D.n) D.S) p) x) y) _).use ?_;rintro ⟨⟨⟨⟨⟨_,cap0⟩,cap1⟩,p⟩,x⟩,y⟩ hp)
 exact tilt_strictAnti.antitone (bucketStd_mono hp)
lemma Tri.offset (h:Tri W f) (hf:f.Rat D.n) (t:Tape S) [t.Register]
  (n:ℕ) [NeZero n]:
  warp (t.act f) (W.offset t n)=W.offset t n :=
 warp_eq (t.specAction.stable_flag hf λ _ _ _=>h.tilt n)
end Jets
end
namespace Tape
open RankCircuits NSA Pas
section
open Op Stage Obj Conjectures.Bsd.SeedC03.HeckeWeil.AR Function
variable {D:Script} {S:Square D} {t:Tape S}
 {f f':D.R} {I I':Set ℕ} {X Y:t.Cut}
namespace Auto
lemma rat(h:t.Auto I f):f.Rat D.n:=h.good.rat
lemma mono (h:t.Auto I f) (k:I ⊆ I'):t.Auto I' f :=
 ⟨h.good,h.supp.mono (λ _ hg=>Gate.On.mono hg k),h.bij⟩
lemma pure (hf:f.Good D.n) (hp:f.Pure) (hb:Bijective (t.act f)):
  t.Auto I f :=
 ⟨hf,Supported.mono hp (Set.singleton_subset_iff.mpr (Gate.on_one _)),hb⟩
variable[t.Register]
lemma qZU (hf:f.Good D.n) (hp:f.Pure) (hu:IsUnit f):
  t.Auto I f :=
 pure hf hp (t.specRank.bijective hf.rat hp hu)
lemma one:t.Auto I 1:=qZU good_one pure_one isUnit_one
lemma gate {g:Gate} (hg:g.On I):t.Auto I (Op.gate g) :=
 ⟨good_gate _,(supported_gate _).mono (Set.singleton_subset_iff.mpr hg),
  t.act_gate_bijective _⟩
lemma mul (h:t.Auto I f) (k:t.Auto I f'):t.Auto I (f*f'):=by
 refine ⟨h.good.mul k.good,(h.supp.mul k.supp).mono ?_, ?_⟩
 · rintro _ ⟨_,hg,_,hg',rfl⟩
   exact Gate.On.mul hg hg'
 · rw [t.act_mul h.rat k.rat]
   exact h.bij.comp k.bij
end Auto
variable[FlagTheory.{1}]{m:Meter (F t.Cut)}{x:F t.Cut}
lemma qhG (m:Meter (F t.Cut)) (I:Set ℕ):
   IsBasisLattice {X | t.Recipe m I X} where
 bot_mem:=Recipe.bot
 top_mem:=Recipe.top
 supClosed _ h _ k:=Recipe.sup h k
 infClosed _ h _ k:=Recipe.inf h k
lemma Recipe.mono (h:t.Recipe m I X) (k:I ⊆ I'):t.Recipe m I' X:=by
 induction h with
 | bot=>exact .bot
 | top=>exact .top
 | ray hz r=>exact .ray (hz.mono k) r
 | proj hf hp hi=>exact .proj hf hp hi
 | map hf _ ih=>exact .map (hf.mono k) ih
 | sup _ _ h₁ h₂=>exact .sup h₁ h₂
 | inf _ _ h₁ h₂=>exact .inf h₁ h₂
lemma Recipe.ch (h:m.Ch I x) (r:ℝ):t.Recipe m I (cut x r):=by
 obtain ⟨z,hz,rfl⟩:=h
 exact .ray hz r
variable[t.Valid](hm:t.Calibrated m)
include hm
namespace Calibrated
lemma act (g:Gate) (x:F t.Cut):m.act g x=warp (t.act (gate g)) x:=by
 apply cut_ext;intro r
 rw [cut_warp (t.act_gate_bijective _),Meter.act,cut_gateAct,hm.action]
 rfl
lemma NS (g:Gate) (x:F t.Cut) (r:ℝ):
  cut (m.act g x) r=(t.act (gate g)).map (cut x r):=by
 rw[hm.act,cut_warp (t.act_gate_bijective _)]
lemma zDk {g:Gate} (h:m.act g x=x) (r):
  t.Stable (gate g) (cut x r):=by
 rw[Stable, <- hm.NS,h]
lemma cheap_eval (z:Chamber) (r):t.Cheap (cut (m.eval z) r):=by
 rw [Meter.eval,hm.NS]
 exact(hm.cheap ..).motion _
lemma Ef (z:Chamber) (r):t.Sp (cut (m.eval z) r):=by
 rw [Meter.eval,hm.NS]
 exact(hm.inv ..).motion _
lemma qns (hx:m.Ch I x) (r):t.Cheap (cut x r):=by
 obtain ⟨z,_,rfl⟩:=hx
 exact hm.cheap_eval ..
lemma qKj (hx:m.Ch I x) (r):t.Sp (cut x r):=by
 obtain ⟨z,_,rfl⟩:=hx
 exact hm.Ef ..
end Calibrated
lemma Recipe.small (h:t.Recipe m I X):t.Small X:=by
 induction h with
 | bot=>exact t.small_bot
 | top=>exact t.small_top
 | ray=>exact (hm.cheap_eval ..).small
 | proj hf _ _=>rw [← Hom.map_top];exact t.small_top.map hf
 | map hf _ ih=>exact ih.map hf.good
 | sup _ _ h₁ h₂=>exact h₁.sup h₂
 | inf _ _ h₁ h₂=>exact h₁.inf h₂
lemma Recipe.zDj (h:t.Recipe m I X) {g:Gate}
   (hg:g.On I') (d:Disjoint I I'):t.Stable (gate g) X:=by
 induction h with
 | bot=>exact t.stable_bot _
 | top=>exact t.stable_top _
 | ray hz r =>
   exact hm.zDk (m.act_eval_disjoint hg hz d.symm) r
 | proj hf hp _ =>
   rw [← Hom.map_top]
   exact Hom.Stable.top.map (t.act_commute hf.rat (rat_gate _) (hp.commute g)).symm.eq
 | map hf _ ih =>
   exact ih.hom.map (t.act_commute hf.rat (rat_gate _)
     (hf.supp.commute_gate hf.rat.supp (λ _ h=>Gate.On.commute h hg d))).symm.eq
 | sup _ _ h₁ h₂=>exact h₁.sup h₂
 | inf _ _ h₁ h₂=>exact h₁.inf h₂
end
open Jets Op Stage Obj Conjectures.Bsd.SeedC03.HeckeWeil.AR
variable {D:Script} {S:Square D} {t:Tape S}
 {A B:SB.{0}} {p:HP D.S A} {q:HP D.S B}
 {X Y:t.Cut}
namespace Fresh
lemma top:t.Fresh p ⊤ := λ _ _ _ _=>t.stable_top _
lemma bot:t.Fresh p ⊥ := λ _ _ _ _=>t.stable_bot _
lemma inf (h:t.Fresh p X) (k:t.Fresh p Y):t.Fresh p (X⊓Y) :=
 λ _ a b c=>(h a b c).inf (k a b c)
lemma sup (h:t.Fresh p X) (k:t.Fresh p Y):t.Fresh p (X⊔Y) :=
 λ _ a b c=>(h a b c).sup (k a b c)
lemma sub (h:t.Fresh p X) (q':HP A B):t.Fresh (hpSub p q') X :=
 λ _ a b c=>h a b c.larger
variable[t.Register]
lemma motion (h:t.Fresh p X) (g:Gate):t.Fresh p (t.motion g X) :=
 λ _ a b c=>(h a b c).hom.map (t.act_commute a (rat_gate _) (b.commute _)).eq
variable[HIdx A]
lemma map [HIdx B] (h:t.Fresh p X) {f:D.R} (hf:f.Rat D.n)
  (hb:OnPort q f) (ho:hpOrth p q):
  t.Fresh p ((t.act f).map X) :=
 λ _ a b c=>(h a b c).hom.map (t.act_commute a hf (c.commute b hb ho)).eq
lemma split {ι:Type} [Fintype ι] (h:t.Fresh p X) (b:(Arr A (ND ι))):
  (t.blocks (icomp b (hpGet p))).Split X :=
 (t.blocks_split ..).mpr λ _=>h (rat_block ..) (pure_block ..) (.block ..)
end Fresh
lemma basis_fresh (t:Tape S) (p:HP D.S A):
   IsBasisLattice {X | t.Fresh p X} where
 top_mem:=Fresh.top
 bot_mem:=Fresh.bot
 infClosed _ h _ k:=Fresh.inf h k
 supClosed _ h _ k:=Fresh.sup h k
lemma Sp.fresh [t.Register] (h:t.Sp X) (p:HP D.S A):t.Fresh p X :=
 λ _ a b _=>h.stable a b
end Tape
section
open Conjectures.Bsd.SeedC03.HeckeWeil.AR Stage.Obj
variable{D:Script}[TapeTheory][FlagTheory.{1}]
lemma Model.calibrated (S:Model D) (h:S.meter.Tensor):
  S.tape.Calibrated S.raw where
 action:=S.action_raw
 tensor:=S.tensor_raw h
 cheap a r:=by
  rw [S.dial_raw,S.cut_rawFlag]
  exact S.cheap_dial a r
 inv a r:=by
  rw [S.dial_raw,S.cut_rawFlag]
  exact S.inv _
lemma Tape.Recipe.fine {S:Model D} {I} {X}
   (h:S.tape.Recipe S.raw I X):S.Fine X:=by
 induction h with
 | bot=>exact S.fine_bot
 | top=>exact S.fine_top
 | ray hz r =>
   rw [S.eval_raw,S.cut_rawFlag]
   exact ⟨S.good _,(S.cheap_eval _ r).1⟩
 | proj hf _ _ =>
   rw [← Hom.map_top]
   exact S.fine_top.map hf.rat
 | map hf _ ih=>exact ih.map hf.rat
 | inf _ _ h₁ h₂=>exact h₁.inf h₂
 | sup _ _ h₁ h₂=>exact h₁.sup h₂
end
section
open RankCircuits NSA Pas Op Stage Obj Conjectures.Bsd.SeedC03.HeckeWeil.AR
lemma Gate.avoid (I B:Finset ℕ) {J:Finset ℕ} (d:Disjoint J B):
   ∃ (g:Gate) (p:Equiv.Perm ℕ),g.On (J:Set ℕ)ᶜ/\g.Addr p ∧
     Disjoint (I.map p.toEmbedding) B:=by
 let k:=(I ∪ J).sup id+1
 let e:ℕ ↪ ℕ:=⟨λi=>k+i,λ _ _=>Nat.add_left_cancel⟩
 have he (i:ℕ):e i∉I ∪ J:=by
   intro h
   have:e i<=(I ∪ J).sup id:=Finset.le_sup (f:=id) h
   change k+i<=_ at this
   omega
 obtain ⟨g,hg,p,hp,h⟩:=Gate.exists_addr_between e (.refl ℕ) B.finite_toSet
 refine ⟨g,p,hg.mono ?_,hp,Finset.disjoint_left.mpr ?_⟩
 · rintro _ (⟨i, -, rfl⟩ | ⟨i,hi,rfl⟩) hJ
   · exact he i (Finset.mem_union_right _ hJ)
   · exact Finset.disjoint_left.mp d hJ hi
 intro j hj hb
 obtain ⟨i,hi,hij⟩:=Finset.mem_map.mp hj
 have:e j=i:=p.injective ((h j hb).trans hij.symm)
 subst i
 exact he j (Finset.mem_union_left _ hi)
namespace Tape
variable {D:Script} {S:Square D} {t:Tape S} [t.Register]
 {I:Set ℕ} {g:Gate} {p:Equiv.Perm ℕ}
lemma Auto.rename {f:D.R} (hf:t.Auto I f) (a:g.Addr p):
  t.Auto (p '' I) (Op.gate g*f*Op.gate g⁻¹) where
 good:=((good_gate _).mul hf.good).mul (good_gate _)
 bij:=by
  rw [t.act_mul ((rat_gate _).mul hf.rat) (rat_gate _),t.act_mul (rat_gate _) hf.rat]
  exact ((t.act_gate_bijective g).comp hf.bij).comp (t.act_gate_bijective _)
 supp:=by
  refine (((supported_gate _).mul hf.supp).mul (supported_gate _)).mono ?_
  rintro _ ⟨_,⟨y,(hy:_=g),x,hx,rfl⟩,_,(rfl:_=g⁻¹),rfl⟩
  subst y
  change (g*x*g⁻¹).On _
  rw [a.mul_eq x,mul_inv_cancel_right]
  exact Gate.On.rename p.toEmbedding hx
variable[FlagTheory.{1}]{m:Meter (F t.Cut)}
lemma Recipe.rename {X:t.Cut} (h:t.Recipe m I X) (hm:t.Calibrated m) (a:g.Addr p):
   t.Recipe m (p '' I) (t.motion g X):=by
 induction h with
 | bot =>
   rw [(t.motion g).toOrderIso.map_bot]
   exact .bot
 | top =>
   rw [(t.motion g).toOrderIso.map_top]
   exact .top
 | ray hz r =>
   rw [← hm.action, <- cut_gateAct]
   rw [← Meter.act,m.act_eval_addr a]
   exact Recipe.ray (hz.rename p.toEmbedding) r
 | proj hf hp hi =>
   have he:=(t.act_commute hf.rat (rat_gate g) (hp.commute _)).symm.eq
   rw [motion_apply, <- Hom.map_top, <- Hom.mul_map,he,Hom.mul_map,
     Hom.map_top,Hom.range_eq_top.mpr (t.act_gate_bijective g).2,Hom.map_top]
   exact .proj hf hp hi
 | map hf _ ih =>
   refine Eq.mp ?_ (Recipe.map (hf.rename a) ih)
   rw [motion_apply,motion_apply, <- Hom.mul_map, <- Hom.mul_map,
     <- t.act_mul (rat_gate _) hf.rat, <- t.act_mul (hf.rename a).rat (rat_gate _),
     dbd, <- gate_mul,inv_mul_cancel,gate_one,XU]
 | inf _ _ h₁ h₂ =>
   rw [(t.motion g).toOrderIso.map_inf]
   exact .inf h₁ h₂
 | sup _ _ h₁ h₂ =>
   rw [(t.motion g).toOrderIso.map_sup]
   exact .sup h₁ h₂
end Tape
end
section
open RankCircuits.NSA.Pin21 RankCircuits NSA Pas Op Stage Obj Conjectures.Bsd.SeedC03.HeckeWeil.AR Function
variable{A:SB.{0}}
namespace Op
def GH (A:SB.{0}):HPerm ((ProdObj A A)) :=
 (by refine(imB1 (adB1 start A) _).pick ?_;exact(λρ=>Equiv.prodComm ρ.2 ρ.2))
private lemma zJM:GH A*GH A=1:=by (refine(askSt (adB1 start A) _).use ?_;rintro⟨_,A⟩);ext;all_goals rfl
private lemma zJK:(GH A)⁻¹=GH A:=inv_eq_of_mul_eq_one_right zJM
variable[HIdx A]{K G:Type}[Field K][Group G]
private lemma zJL (f:Op A K G):
   inflate hpFst f*perm (GH A)=perm (GH A)*inflate hpSnd f:=by
 apply ext;intro i j g
 rw [coeff_mul_perm,coeff_perm_mul,zJK,coeff_inflate,coeff_inflate]
 split_ifs with h k k
 · (refine (askSt (adB1 (adB1 (adB1 (adB1 (adB1 start A) f) i) j) g) _).use ?_;rintro ⟨⟨⟨⟨⟨_,A⟩,f⟩,i⟩,j⟩,g⟩);rfl
 · exfalso;(revert h k;refine (askSt (adB1 (adB1 (adB1 start A) i) j) _).use ?_;rintro ⟨⟨⟨_,A⟩,i⟩,j⟩ h k)
   exact k (Prod.ext (HY Prod.snd h) rfl)
 · exfalso;(revert h k;refine (askSt (adB1 (adB1 (adB1 start A) i) j) _).use ?_;rintro ⟨⟨⟨_,A⟩,i⟩,j⟩ h k)
   exact h (Prod.ext rfl (HY Prod.fst k))
 ·rfl
variable {S:SB.{0}} [HIdx S] {p q:HP S A}
 (ho:hpOrth p q)
def swap:Op S K G :=
 inflate (hpPair p q ho) (perm (GH A))
omit [HIdx S] in
lemma zFA:Jets.OnPort (hpPair p q ho) (swap ho:Op S K Gate) :=
 ⟨_,rfl⟩
lemma zFz (f:Op A K G):inflate p f*swap ho=swap ho*inflate q f:=by
 have:=HY (inflate (hpPair p q ho)) (zJL f)
 rw [inflate_mul,inflate_mul, <- inflate_subport,hpPair_fst,
  <- inflate_subport,hpPair_snd] at this
 exact this
lemma zFB:swap ho*swap ho=(1:Op S K G):=by
 rw[swap, <- inflate_mul, <- perm_mul,zJM,perm_one,inflate_one]
lemma zFC:IsUnit (swap ho:Op S K G) :=
 isUnit_iff_exists.mpr ⟨_,zFB ho,zFB ho⟩
omit [HIdx S]
variable[Nonempty S]
@[simp] lemma zkm:(swap ho:Op S K G).Pure:=by simp[swap]
variable[NumberField K](n:(ND ℕ))
@[simp] lemma qFK:(swap ho:Op S K G).Good n:=by simp[swap]
@[simp] lemma qqk:(swap ho:Op S K G).cost n=0:=by simp[swap]
end Op
end
end RFS
end
end OAI.NumberTheory
end
noncomputable section
open OAI.NumberTheory.RankCircuits renaming NSA.Obj-> SB,HX.Hom-> WD,NSA.fixed-> ND,NSA.Legal-> LD,NSA.Scale-> TD,NSA.Testable-> ZF
namespace OAI
namespace NumberTheory
namespace RankCircuits
namespace HX
namespace Dense
namespace Polar
open RankCircuits.NSA Pin21 NSA Growth Obj Runner
variable{G:TD}{κ:Sig G}{C:HX G κ}{s:Obs G}{X Y Z:C.Obj}{I J:SB.{0}}[G.Small I][G.Small J]
def samples(k:(ND ℕ)):=4*k+4
structure Ready (G:TD) (k:(ND ℕ)):Prop where
 mod:G.Mod k
 cost:ZF ((Arr (HFin k) (HFin (samples k))))
lemma Ready.eX {k} (r:Ready G k):G.Mod (samples k):=by
 unfold samples;simp only [G8,UQ,QW,hnatCast_ofNat]
 have four:G.Mod 4:=G.mod_std 4
 exact(four.mul r.mod).add four
set_option maxHeartbeats 410000 in
lemma stable [Flat X] {k} (r:Ready G k) (U:X.Sub) {S:SB.{0}}
   (ok:(ND ℕ)->S->Prop) (op:S->((WD X X)))
   (next:Arr (ND ℕ) (Arr S (Arr (HFin (samples k)) S)))
   (base:∀ x,ok 0 x->(op x).image U<=U)
   (step:∀ j x,j<k -> ok (j+1) x →
     (∀ i,ok j (next j x i)) ∧
     Fork r.eX U (op x) (λi=>op (next j x i)))
   (x) (hx:ok k x) (lok:LD ok:=by exact J1 _) (lop:LD op:=by exact J1 _):
   (op x).image U<=U:=by
 have smp:0<samples k:=by (refine (ask (ad start k) _).use ?_;rintro ⟨_,k⟩);push_cast;omega
 have:=W3 (G:=G) (n:=k+1) (by simp only [G8,UQ,QW,hnatCast_ofNat];(exact Grow.add r.mod Grow.rfl))
 have:ZF (HFin (k+1)):=E2 G _
 have:Nonempty (HFin (samples k)):=by (revert smp;refine (ask (ad start k) _).use ?_;rintro ⟨_,k⟩ smp);exact ⟨⟨0,smp⟩⟩
 have:=r.cost
 let pull:Arr ((ProdObj (ND ℕ) S)) (Arr (HFin (samples k)) ((ProdObj (ND ℕ) S))) :=
   (by refine (im (ad (ad (ad start S) k) next) _).pick ?_;exact (λρ (y:ℕ×ρ.1.1.2) (i:Fin (Nat.cast (nat_lit 4)*ρ.1.2+Nat.cast (nat_lit 4)))=>((y.1) - OfNat.ofNat (nat_lit 1),ρ.2 ((y.1) - OfNat.ofNat (nat_lit 1)) (y.2) i)))
 let live (y:(ProdObj (ND ℕ) S)):=ifst y<=k/\ok (ifst y) (isnd y)
 let M:=G.res k+1
 have mg {j:(ND ℕ)} (h:j<=k):G.Mod j:=by
   have:(j:(ND ℝ))<=k:=hnatCast_le.mpr h
   (exact dcL r.mod (U5 j) this)
 let merit (y:(ProdObj (ND ℕ) S)) (_:live y) :=
   (M - G.res (ifst y:(ND ℕ)))*loss U (op (isnd y))
 suffices h:merit (ipair k x) (by simpa [live])<=0 by
   apply Sub.leak_eq_zero.mp
   have:loss U (op x)<=0:=by simpa [merit,M] using h
   exact UJ this (Sub.leak_nonneg _ _)
 refine NSA.Dense.descend k pull ifst live merit ?_ (ipair k x) (by simpa [live]) (by simp)
   legal_ifst (by
     refine T4 λJ y h => ?_
     exact (legal_and.map (legal_truth.map (G2 (λx y:ℕ=>x<=y) (legal_ifst.map h) (C4 k J)))).app ((lok.map (legal_ifst.map h)).app (legal_isnd.map h))) ?_
 · intro y
   obtain ⟨j,z,rfl⟩:∃ j z,y=ipair j z:=by
     refine ⟨ifst y,isnd y, ?_⟩
     (refine (ask (ad (ad start S) y) _).use ?_;rintro ⟨⟨_,S⟩,y⟩);rfl
   intro hy pos
   obtain ⟨jk,oz⟩:j<=k/\ok j z:=by simpa [live] using hy
   simp only [merit,ifst_ipair,isnd_ipair] at pos
   rcases (show j=0 \/ ∃ l,j=l+1 from by
     (refine (ask (ad start j) _).use ?_;rintro ⟨_,j⟩);exact Nat.eq_zero_or_pos j |>.imp_right λh=>⟨j-1,(Nat.sub_add_cancel h).symm⟩) with
     rfl | ⟨l,rfl⟩
   · rw [loss,Sub.leak_eq_zero.mpr (base z oz),mul_zero] at pos
     exact False.elim (lt_irrefl _ pos)
   have lk:=hnat_lt.mpr jk
   obtain ⟨kids,fp⟩:=step l z lk oz
   obtain ⟨i,hi⟩:=pick smp fp (T4 λ _ _ h=>lop.map ((G4 (next l z)).map h))
   refine ⟨i, ?_⟩
   have:pull (ipair (l+1) z) i=ipair l (next l z i):=by (refine (ask (ad (ad (ad (ad (ad (ad start S) k) next) l) z) i) _).use ?_;rintro ⟨⟨⟨⟨⟨⟨_,S⟩,k⟩,next⟩,l⟩,z⟩,i⟩);simp
   rw [this]
   refine ⟨by simpa [live,lk.le] using kids i,by simp, ?_⟩
   simp only [merit,ifst_ipair,isnd_ipair]
   refine faster (Scale.res_pos_or_zero (mg lk.le) (U5 _))
     (by simp only [G8,UQ,QW,hnatCast_ofNat];rw [ddt (mg lk.le) G.mod_one,dc7]) ?_ ?_ pos hi
   · have:G.res (↑(l+1:(ND ℕ)))<=G.res k:=by
       have:((l+1:(ND ℕ)):(ND ℝ))<=k:=hnatCast_le.mpr jk
       exact Scale.res_compare (mg jk) r.mod this
     exact this.trans_lt (lt_add_one _)
   · have:G.res (samples k)=4*G.res k+4:=by
       have four:G.Mod 4:=G.mod_std 4
       unfold samples;simp only [G8,UQ,QW,hnatCast_ofNat]
       rw [ddt (four.mul r.mod) four,L3 four r.mod,Scale.res_ofNat]
     have:0<=G.res k:=Scale.res_pos_or_zero r.mod (U5 _)
     unfold M
     linarith
 · change LD (λy (h:live y) =>
     (M - G.res' (ifst y:(ND ℕ)) (mg h.1))*loss U (op (isnd y)))
   refine T4 λI y a=>A4 λJ r h b => ?_
   have l:=legal_ifst.map (a.reindex r)
   have u:=(legal_loss.map (C4 X J)).app (C4 U J)
   exact (Scale.legal_mul.map ((Scale.legal_sub.map (C4 M J)).app
     ((Scale.legal_res'.map (U2 (Nat.cast:ℕ->ℝ) l)).app (E5 λi=>mg (h i).1)))).app
       (u.app (lop.map (legal_isnd.map (a.reindex r))))
end Polar
open RankCircuits.NSA Pin21 NSA Growth Obj Runner
variable{G:TD}{κ:Sig G}{C:HX G κ}{s:Obs G}{X Y Z:C.Obj}{I J:SB.{0}}[G.Small I][G.Small J]
structure Turnstile (X:C.Obj) where
 act:(ND ℤ)->((WD X X))
 legal:LD act
 one:act 1=Hom.id _
 add (a b):act (a+b)=act a+act b
 mul (a b):act (a*b)=(act a).comp (act b)
lemma ztW (f:G.Integer->((WD X X))) (zero:f 0=0)
  (step:∀ a,f (a+1)=f a+Hom.id X) (a:G.Integer)
  (lf:LD f:=by exact J1 _):
  f a=Hom.scalar X a:=by
 apply sub_eq_zero.mp
 rw [Hom.integer_constant (λz=>f z - Hom.scalar X z)
   (λz=>by rw [step,Hom.scalar_step,add_sub_add_right_eq_sub]) a
   (T4 λJ _ h=>(((Hom.legal_sub.map (C4 X J)).app (C4 X J)).app (lf.map h)).app
    ((Hom.legal_scalar.map (C4 X J)).app h)),
  zero,Hom.scalar_zero,sub_self]
namespace Turnstile
variable(r:Turnstile X)
lemma zero:r.act 0=0:=by simpa using(r.add 0 0).symm
lemma small (a:G.Integer):r.act a=Hom.scalar X a :=
 ztW (λa=>r.act a) r.zero
  (λ _=>by rw [Subring.coe_add,Subring.coe_one,r.add,r.one]) a
  (T4 λ _ _ h=>r.legal.map (plot_val h))
lemma scale (a:G.Integer) (x:(ND ℤ)):r.act (a*x)=a•r.act x:=by
 rw[r.mul,r.small];rfl
lemma zAk (a:G.Integer) (U:X.Sub):(r.act a).image U<=U:=by
 rw [r.small]
 exact Hom.image_le_iff.mpr λ _=>smul_mem _
open Polar
def tower(j:(ND ℕ)):(ND ℕ):=2^(2^j:(ND ℕ))
private lemma zCC {x e m i:ℕ} (h:x<4*m*e^2) (hi:i < m) (he:0<e):
  x % (2*m*e)+i*(x/(2*m*e))<4*m*e:=by
 have:0 < m:=by omega
 have b:0<2*m*e:=by positivity
 have d:x/(2*m*e)<2*e:=by
  rw [Nat.div_lt_iff_lt_mul b]
  exact h.trans_le (by apply le_of_eq;ring)
 exact lt_of_lt_of_eq
  (add_lt_add_of_lt_of_le (Nat.mod_lt _ b) (Nat.mul_le_mul hi.le d.le)) (by ring)
variable[Flat X]{k:(ND ℕ)}
set_option maxHeartbeats 410000 in
lemma qYz (ready:Ready G k) (U:X.Sub)
   (gate:∀ j,j<k->(r.act (tower j)).image U<=U)
   (x:(ND ℕ)) (bound:x<tower k):
   (r.act x).image U<=U:=by
 let m:=samples k
 let next:Arr (ND ℕ) (Arr (ND ℕ) (Arr (HFin (samples k)) (ND ℕ))) :=
   (by refine (im (ad start k) _).pick ?_;exact (λρ (j x:ℕ) (i:Fin (Nat.cast (nat_lit 4)*ρ.2+Nat.cast (nat_lit 4)))=>let b:ℕ:=OfNat.ofNat (nat_lit 2)*(Nat.cast (nat_lit 4)*ρ.2+Nat.cast (nat_lit 4))*OfNat.ofNat (nat_lit 2)^OfNat.ofNat (nat_lit 2)^j;x % b+i.val*(x/b)))
 have mm:G.Mod m:=ready.eX
 refine Polar.stable (S:=(ND ℕ)) ready U (λj x=>x<4*m*tower j)
   (λx=>r.act x) next ?_ ?_ x ?_ (T4 λ _ _ h=>A4 λJ t _ u =>
     legal_truth.map (G2 (λa b:ℕ=>a<b) u
      (G2 (· * ·) (C4 (4*m) J)
       (dbu (λa b:ℕ=>a^b) (daf (2:fixed ℕ) J)
        (G2 (λa b:ℕ=>a^b) (C4 (2:ND ℕ) J) (h.reindex t)))))) (T4 λ _ _ h=>r.legal.map (U2 (Nat.cast:ℕ->ℤ) h))
 · intro a ha
   have:(a:(ND ℝ))<8*m:=by
     (revert ha;refine (ask (ad (ad start a) k) _).use ?_;rintro ⟨⟨_,a⟩,k⟩ ha);push_cast at *
     exact_mod_cast (show a<8*_ from lt_of_lt_of_eq ha (by ring))
   have eight:G.Mod 8:=G.mod_std 8
   exact r.zAk (num a ((eight.mul mm).boundedBy (U5 _) this.le)) U
 · intro j a hj ha
   let b:=2*m*tower j
   constructor
   · intro i
     (revert ha;refine (ask (ad (ad (ad (ad start a) k) j) i) _).use ?_;rintro ⟨⟨⟨⟨_,a⟩,k⟩,j⟩,i⟩ ha)
     push_cast at *
     exact zCC (ha.trans_le (by rw [pow_succ,pow_mul])) i.isLt (by positivity)
   refine ⟨r.act (↑(a % b:(ND ℕ))),r.act (↑(a/b:(ND ℕ))),r.act b, ?_, ?_,λi=>⟨?_,?_⟩⟩
   · unfold b
     rw [UQ,r.mul,J5]
     exact ((r.act _).image_mono (gate _ hj)).trans
      (r.zAk (num (2*m) (by simp only [G8,UQ,QW,hnatCast_ofNat];(exact dc6 (J2 G 2) mm))) U)
   · rw [← r.mul,← r.add,← UQ,← G8]
     congr 2
     (refine (ask (ad (ad start a) b) _).use ?_;rintro ⟨⟨_,a⟩,b⟩)
     exact (Nat.mod_add_div ..).symm
   · rw [← r.scale,← r.add]
     apply HY r.act
     change _=_+(hval i:(ND ℤ))*_
     (refine (ask (ad (ad (ad (ad start k) j) a) i) _).use ?_;rintro ⟨⟨⟨⟨_,k⟩,j⟩,a⟩,i⟩);push_cast;rfl
   · rw [← r.mul,← r.mul,WU]
 · (revert bound;refine (ask (ad (ad start x) k) _).use ?_;rintro ⟨⟨_,x⟩,k⟩ bound)
   push_cast at *
   exact bound.trans_le (Nat.le_mul_of_pos_left _ (by positivity))
lemma stable (ready:Ready G k) (U:X.Sub)
  (gate:∀ j,j<k->(r.act (tower j)).image U<=U)
  {N:(ND ℕ)} (pos:0<N) (bound:N<=tower k) (kills:r.act N=0)
  (x:(ND ℤ)):
  (r.act x).image U<=U:=by
 obtain ⟨a,b,h,rfl⟩:∃ (a:(ND ℕ)) (b:(ND ℤ)),a<N/\x=a+N*b:=by
  let a:ND ℕ:=(by refine (im (ad (ad start N) x) _).pick ?_;exact λρ=>Int.toNat (ρ.2 % (ρ.1.2:ℤ)))
  let b:ND ℤ:=(by refine (im (ad (ad start N) x) _).pick ?_;exact λρ=>ρ.2/(ρ.1.2:ℤ))
  refine ⟨a,b,?_⟩
  (revert pos;refine (ask (ad (ad start N) x) _).use ?_;rintro ⟨⟨_,N⟩,x⟩ pos)
  have p:(0:ℤ)<N:=by exact_mod_cast pos
  have nn:=Int.emod_nonneg x p.ne'
  constructor
  · exact_mod_cast (Int.toNat_lt nn).mpr (Int.emod_lt_of_pos _ p)
  · rw [Int.toNat_of_nonneg nn,Int.emod_add_mul_ediv]
 rw [r.add,r.mul,kills,show (0:(WD X X)).comp (r.act b)=0 by apply HX.Hom.ext;intro x;simp,add_zero]
 exact r.qYz ready U gate a (h.trans_le bound)
end Dense.Turnstile
open RankCircuits.NSA Pin21 RankCircuits.Growth NSA Obj
variable{G:TD}{κ:Sig G}{C:HX G κ}{s:Obs G}{X Y Z:C.Obj}{I J:SB.{0}}[G.Small I][G.Small J]
namespace Dense.Runner
open NSA.Dense Growth
section
variable{K:Type*}[Field K][LinearOrder K][IsStrictOrderedRing K]
def den(b n d:K):=(n-2)*(n-3)*(b+20*d)
private lemma faster {u v s t p q:K} (hs:0<s) (ht:0<t) (hp:0<p)
  (pos:0<u/s) (scale:t*p<s*q) (speed:q*u<=p*v):
  u/s<v/t:=by
 rw [div_lt_div_iff₀ hs ht]
 rw [div_pos_iff_of_pos_right hs] at pos
 rw [← mul_lt_mul_iff_right₀ hp]
 linarith only[mul_lt_mul_of_pos_right scale pos,MX speed hs.le]
private lemma cost_pos {b n d:K} (hb:100<=b) (hn:100<=n) (hd:0<=d):
  0<den b n d:=by
 unfold den
 have:0<n-2:=by linarith
 have:0<n-3:=by linarith
 have:0<b:=by linarith
 positivity
private lemma zeP {b d u v:K} (hb:100<=b) (hd:0<=d) (db:100*d<=b)
   (pos:0<u/den b b (d+1)) (speed:4*u<=v):
   u/den b b (d+1)<v/den b (b*2) d:=by
 refine faster (cost_pos hb hb (by linarith)) (cost_pos hb (by linarith) hd) one_pos
   pos ?_ (q:=4) (by simpa)
 unfold den
 have:0<=(b-100)*b:=TZ (by linarith) (by linarith)
 linarith[MX db (show 0<=b by linarith)]
private lemma zyH {b n d u v l:K} (hb:100<=b) (hd:0<=d)
   (bn:b<=n) (nl:n*n<=l)
   (pos:0<u/den b (n+1) d)
   (speed:(l-1)*((n-2)*u)<=l*n*v):
   u/den b (n+1) d<v/den b n d:=by
 have ln:0<l*n:=PU (lt_of_lt_of_le (PU (by linarith) (by linarith)) nl)
   (by linarith)
 refine faster (cost_pos hb (by linarith) hd) (cost_pos hb (by linarith) hd) ln pos ?_
   (show ((l-1)*(n-2))*u<=_ by rw [AK];exact speed)
 unfold den
 have p:0<2*l-n*n+3*n-2:=by linarith [KU n]
 rw [← sub_pos]
 convert! (PU (PU (show 0<n-2 by linarith)
   (show 0<b+20*d by linarith)) p) using 1
 ring
end
variable{R:Runner X Y}{k:(ND ℕ)}
def base(k:(ND ℕ)):(ND ℕ):=100*(k+1)
def width(k:(ND ℕ)):=base k*2
def TB(k:(ND ℕ)):=width k*width k
abbrev Coins(k:(ND ℕ)):=qF (width k) (TB k)
abbrev State:=(ProdObj (ND ℕ) (((ProdObj (ND ℕ) ((ND Stack))))))
def Good (k:(ND ℕ)) (x:State) :=
 ifst x<=k/\base k<=ifst (isnd x)/\ifst (isnd x)<=width k
def budget(k d n:(ND ℕ)):(ND ℕ):=d*width k+n
def steps(k:(ND ℕ)):(ND ℕ):=budget k k (base k)
structure Ready (G:TD) (k:(ND ℕ)):Prop where
 mod:G.Mod k
 cost:ZF ((Arr (HFin (steps k)) (Coins k)))
lemma size (h:Ready G k):
  (100:(ND ℝ))<=base k/\G.Mod (base k)/\G.Mod (width k)/\G.Mod (TB k) ∧
   G.Mod (steps k):=by
 unfold TB steps budget width base
 simp only [G8,UQ,QW,hnatCast_ofNat]
 have km:=h.mod
 refine ⟨by linarith [show (0:(ND ℝ))<=k by (exact U5 k)], ?_⟩
 have hundred:G.Mod 100:=G.mod_std 100
 have mb:=hundred.mul (km.add G.mod_one)
 have mw:=mb.mul (Z5 _)
 exact⟨mb,mw,mw.mul mw,(km.mul mw).add mb⟩
private lemma XR (h:Ready G k):(100:G.R)<=G.res (base k):=by
 have hundred:G.Mod 100:=G.mod_std 100
 simpa using Scale.res_compare hundred (size h).2.1 (size h).1
lemma Sx (k):Nonempty (Coins k):=by
 (refine (ask (ad start k) _).use ?_;rintro ⟨_,k⟩)
 push_cast
 exact⟨λ _=>(⟨0,by positivity⟩,⟨0,by positivity⟩)⟩
lemma bounded (h:Ready G k) {x} (hx:Good k x):
  G.Mod ((ifst x:(ND ℕ)))/\G.Mod ((ifst (isnd x):(ND ℕ))):=by
 have:((ifst x:(ND ℕ)):(ND ℝ))<=k:=hnatCast_le.mpr hx.1
 have:((ifst (isnd x):(ND ℕ)):(ND ℝ))<=width k:=hnatCast_le.mpr hx.2.2
 exact ⟨h.mod.boundedBy (U5 _) (hnatCast_le.mpr hx.1),
  (size h).2.2.1.boundedBy (U5 _) this⟩
lemma den_pos (h:Ready G k) {x} (hx:Good k x):
  0<den (G.res (base k)) (G.res ((ifst (isnd x):(ND ℕ)))) (G.res ((ifst x:(ND ℕ)))):=by
 have:(base k:(ND ℝ))<=(ifst (isnd x):(ND ℕ)):=hnatCast_le.mpr hx.2.1
 exact cost_pos (XR h) ((XR h).trans (Scale.res_compare (size h).2.1 (bounded h hx).2 this))
  (Scale.res_pos_or_zero (bounded h hx).1 (U5 _))
def merit (R:Runner X Y) (h:Ready G k) (x:State) (hx:Good k x) :=
 R.total ((ifst x:(ND ℕ))) ((ifst (isnd x):(ND ℕ))) (bounded h hx).2 (isnd (isnd x)) /
  den (G.res (base k)) (G.res ((ifst (isnd x):(ND ℕ)))) (G.res ((ifst x:(ND ℕ))))
lemma qPx (R:Runner X Y) (h:Ready G k):LD (R.merit h):=by
 unfold merit;simp only [JJ]
 change LD (λx hx =>
  R.total (ifst x) (ifst (isnd x)) (bounded h hx).2 (isnd (isnd x)) *
  Scale.invNZ (den (G.res (base k)) (G.res' _ (bounded h hx).2)
   (G.res' _ (bounded h hx).1)) (den_pos h hx).ne')
 unfold den
 refine T4 λI x a=>A4 λJ t y b => ?_
 have u:=a.reindex t
 have d:=legal_ifst.map u
 have n:=legal_ifst.map (legal_isnd.map u)
 have r:=legal_isnd.map (legal_isnd.map u)
 have pd:=E5 λi=>(bounded h (y i)).1
 have pn:=E5 λi=>(bounded h (y i)).2
 have rd:=(Scale.legal_res'.map (U2 (Nat.cast:ℕ->ℝ) d)).app pd
 have rn:=(Scale.legal_res'.map (U2 (Nat.cast:ℕ->ℝ) n)).app pn
 have v:=((((qQD R).map d).app n).app pn).app r
 have p:=(Scale.legal_mul.map ((Scale.legal_sub.map rn).app (C4 (2:G.R) J))).app
  ((Scale.legal_sub.map rn).app (C4 (3:G.R) J))
 have q:=(Scale.legal_add.map (C4 (G.res (base k)) J)).app
  ((Scale.legal_mul.map (C4 (20:G.R) J)).app rd)
 exact (Scale.legal_mul.map v).app ((Scale.legal_invNZ.map ((Scale.legal_mul.map p).app q)).app
  (E5 λi=>(den_pos h (y i)).ne'))
open Classical in
def next (k:(ND ℕ)) (x:State) (s:Coins k):State :=
 if ifst (isnd x)=base k then
  ipair (ifst x - 1) (ipair (width k) (twice (isnd (isnd x))))
 else
  ipair (ifst x) (ipair (ifst (isnd x)-1) (down (ifst (isnd x)-1) (isnd (isnd x)) s))
private def Mz (b w l:ND ℕ):Arr State (Arr (qF w l) State):=by
 refine (im (ad (ad (ad start b) w) l) _).pick ?_
 exact λρ (x:ℕ×ℕ×Stack) (s:Fin ρ.1.2->Fin ρ.2×Fin ρ.1.2) =>
  if x.2.1=ρ.1.1.2 then
   (x.1-1,ρ.1.2,λi=>zKX (x.2.2 (i/2)))
  else (x.1,x.2.1-1,λi=>if h:i<ρ.1.2 then
   zbt i (x.2.1 - 1 - 1 - i) (s ⟨i,h⟩).1.val (s ⟨i,h⟩).2.val (x.2.2 (i+1)) (x.2.2 i)
   else 0)
open Classical in
set_option maxHeartbeats 440000 in
private lemma qsH (b w l:ND ℕ) (x:State) (s:qF w l):
   Mz b w l x s=if ifst (isnd x)=b then
    ipair (ifst x - 1) (ipair w (twice (isnd (isnd x)))) else
    ipair (ifst x) (ipair (ifst (isnd x)-1) (down (ifst (isnd x)-1) (isnd (isnd x)) s)):=by
 split
 · next e =>
   (revert e;refine (ask (ad (ad (ad (ad (ad start b) w) l) x) s) _).use ?_;rintro ⟨⟨⟨⟨⟨_,b⟩,w⟩,l⟩,x⟩,s⟩ e)
   change x.2.1=b at e
   exact if_pos e
 · next e =>
   (revert e;refine (ask (ad (ad (ad (ad (ad start b) w) l) x) s) _).use ?_;rintro ⟨⟨⟨⟨⟨_,b⟩,w⟩,l⟩,x⟩,s⟩ e)
   change x.2.1≠b at e
   exact if_neg e
abbrev node(d n:(ND ℕ)) (F:Hy Stack):State:=ipair d (ipair n F)
variable{d n:(ND ℕ)}{F:Hy Stack}
@[simp] lemma yJ:
 Good k (node d n F)↔d<=k/\base k<=n/\n<=width k:=by simp[Good,node]
lemma Th (h:Ready G k) (hx:Good k (node d n F)):G.Mod d/\G.Mod n:=by
 simpa[node] using bounded h hx
lemma tE (h:Ready G k) (hx:Good k (node d n F)):
  R.merit h (node d n F) hx =
   R.total d n (Th h hx).2 F/den (G.res (base k)) (G.res n) (G.res d):=by
 simp[merit,node]
def VM(k:(ND ℕ)) (x:State):=budget k (ifst x) (ifst (isnd x))
@[simp] lemma WM:
 VM k (node d n F)=budget k d n:=by simp[VM,node]
def IY (R:Runner X Y) (h:Ready G k) (x:State) (hx:Good k x):Prop :=
 ∃ s:Coins k, ∃ hy,
  VM k (next k x s)< VM k x/\R.merit h x hx<R.merit h (next k x s) hy
set_option maxHeartbeats 360000 in
lemma qeg (rule:R.Rules k) (h:Ready G k)
   (hx:Good k (node (d+1) (base k) F)) (pos:0<R.merit h _ hx):
   R.IY h _ hx:=by
 obtain ⟨hd,_,bw⟩:=yJ.mp hx
 have dk:d<k:=hnat_lt.mpr hd
 obtain ⟨s⟩:=Sx k
 refine ⟨s,?_⟩
 have next_eq:next k (node (d+1) (base k) F) s =
    node d (width k) (twice F):=by
   simp [next,node,show d+1-1=d by (refine (ask (ad start d) _).use ?_;rintro ⟨_,d⟩);omega]
 rw [next_eq]
 have hy:=(yJ (F:=twice F)).mpr ⟨dk.le,bw,AY⟩
 refine ⟨hy,?_,?_⟩
 · rw [WM,WM]
   unfold budget
   rw [AV,FU]
   (refine (ask (ad (ad start d) k) _).use ?_;rintro ⟨⟨_,d⟩,k⟩);push_cast;omega
 · rw [tE,tE]
   rw [tE] at pos
   have dm:=(Th h hy).1
   have rd:G.res (↑(d+1:(ND ℕ)))=G.res d+1:=by simp only [G8,UQ,QW,hnatCast_ofNat];rw [ddt dm G.mod_one,dc7]
   have rw':G.res (width k)=G.res (base k)*2:=by
    unfold width;simp only [G8,UQ,QW,hnatCast_ofNat];rw [L3 (size h).2.1 (Z5 _),Scale.res_ofNat]
   rw [rd] at pos
   rw [rd,rw']
   have db:(100:(ND ℝ))*d<=base k:=by
    unfold base
    rw [UQ,G8,QW,hnatCast_ofNat]
    exact MX (le_trans (hnatCast_le.mpr dk.le) (YZ XZ)) (by norm_num)
   have hundred:G.Mod 100:=G.mod_std 100
   exact zeP (XR h) (Scale.res_pos_or_zero dm (U5 _))
    (by simpa [L3 hundred dm] using Scale.res_compare (hundred.mul dm) (size h).2.1 db) pos
    (zJv rule dk (size h).2.1 _)
set_option maxHeartbeats 360000 in
lemma qeh [Flat Y] (rule:R.Rules k) (h:Ready G k) (bn:base k<=n)
   (hx:Good k (node d (n+1) F)) (pos:0<R.merit h _ hx):
   R.IY h _ hx:=by
 obtain ⟨hd,_,nw⟩:=yJ.mp hx
 have nw':n<width k:=hnat_lt.mpr nw
 have ne:n+1≠base k:=by (revert bn;refine (ask (ad (ad start k) n) _).use ?_;rintro ⟨⟨_,k⟩,n⟩ bn);omega
 have hy (F):Good k (node d n F):=yJ.mpr ⟨hd,bn,nw'.le⟩
 obtain ⟨dm,nm⟩:=Th h (hy F)
 obtain ⟨s,speed⟩:=zJp rule hd nm
   (size h).2.2.1 nw' (size h).2.2.2.1 (by (refine (ask (ad start k) _).use ?_;rintro ⟨_,k⟩);push_cast;positivity) F
 refine ⟨s,?_⟩
 have eqn:next k (node d (n+1) F) s=node d n (down n F s):=by
   simp [next,node,ne,show n+1-1=n by (refine (ask (ad start n) _).use ?_;rintro ⟨_,n⟩);omega]
 rw [eqn]
 refine ⟨hy _,?_,?_⟩
 · rw [WM,WM]
   (refine (ask (ad (ad (ad start d) k) n) _).use ?_;rintro ⟨⟨⟨_,d⟩,k⟩,n⟩);omega
 · rw [tE,tE]
   rw [tE] at pos
   have rn:G.res (↑(n+1:(ND ℕ)))=G.res n+1:=by simp only [G8,UQ,QW,hnatCast_ofNat];rw [ddt nm G.mod_one,dc7]
   rw [rn] at pos ⊢
   have b:(base k:(ND ℝ))<=n:=hnatCast_le.mpr bn
   have l:(n:(ND ℝ))*n <= TB k:=by
    unfold TB
    rw [UQ]
    exact mul_self_le_mul_self (U5 _) (hnatCast_le.mpr nw'.le)
   refine zyH (XR h) (Scale.res_pos_or_zero dm (U5 _))
    (Scale.res_compare (size h).2.1 nm b) ?_ pos speed
   rw [← L3 nm nm]
   exact Scale.res_compare (nm.mul nm) (size h).2.2.2.1 l
set_option maxHeartbeats 360000 in
lemma advance [Flat Y] (rule:R.Rules k) (h:Ready G k)
   (x) (hx:Good k x) (pos:0<R.merit h _ hx):R.IY h x hx:=by
 obtain ⟨d,n,F,rfl⟩:∃ d n F,x=node d n F:=by
   refine ⟨ifst x,ifst (isnd x),isnd (isnd x), ?_⟩
   (refine (ask (ad start x) _).use ?_;rintro ⟨_,x⟩);rfl
 rcases (yJ.mp hx).2.1.eq_or_lt with rfl | lt
 · obtain rfl | ⟨d,rfl⟩:d=0 \/ ∃ m,d=m+1:=by
     (refine (ask (ad start d) _).use ?_;rintro ⟨_,d⟩);cases d with
     | zero=>exact .inl rfl
     | succ m=>exact .inr ⟨_,rfl⟩
   · rw [tE,total_zero rule,zero_div] at pos;exact (lt_irrefl _ pos).elim
   exact qeg rule h hx pos
 · obtain ⟨m,bm,rfl⟩:∃ m,base k <= m/\n=m+1:=by
     refine ⟨n-1, ?_⟩
     (revert lt;refine (ask (ad (ad start (base k)) n) _).use ?_;rintro ⟨⟨_,b⟩,n⟩ lt)
     exact (show ∀ c d:ℕ,c<d->c<=d - 1/\d=d - 1+1 from by
       intro c d hcd
       omega) b n lt
   exact qeh rule h bm hx pos
set_option maxHeartbeats 360000 in
lemma vanish [Flat Y] (rule:R.Rules k) (h:Ready G k) (A:Hy Letter):
  R.read k A=0:=by
 let N:=Mz (base k) (width k) (TB k)
 have hN:∀ x s,N x s=next k x s:=qsH (base k) (width k) (TB k)
 have:=h.cost
 have:=Sx k
 have:=W3 (YE (size h).2.2.2.2)
 have:ZF (HFin (steps k+1)):=E2 G _
 have hx:Good k (node k (base k) (kV A)) :=
  yJ.mpr ⟨AY,AY,by (refine (ask (ad start k) _).use ?_;rintro ⟨_,k⟩);push_cast;omega⟩
 have npos:=descend (steps k) N (VM k) (Good k) (R.merit h)
  (λx hx pos=>by
   obtain ⟨s,hs⟩:=advance rule h x hx pos
   exact ⟨s,by rw [hN];exact hs⟩)
  _ hx (by rw [WM];exact AY)
  (T4 λJ _ a=>G2 (· + ·)
   (G2 (· * ·) (legal_ifst.map a) (C4 (width k) J)) (legal_ifst.map (legal_isnd.map a)))
  (T4 λJ _ a =>
   let n:=legal_ifst.map (legal_isnd.map a)
   (legal_and.map (legal_truth.map (G2 (λx y:ℕ=>x<=y) (legal_ifst.map a) (C4 k J)))).app
    ((legal_and.map (legal_truth.map (G2 (λx y:ℕ=>x<=y) (C4 (base k) J) n))).app
     (legal_truth.map (G2 (λx y:ℕ=>x<=y) n (C4 (width k) J)))))
  (qPx _ _)
 have p:=den_pos h hx
 simp only [node,ifst_ipair,isnd_ipair] at p
 rw [tE,UK p,zero_mul] at npos
 have rk:=(zJr A _ (by (refine (ask (ad start k) _).use ?_;rintro ⟨_,k⟩);push_cast;omega)).trans npos
 unfold Hom.rank at rk
 have eqn:=Sub.dim_eq_zero.mp (UJ rk (Sub.dim_nonneg _))
 apply Hom.ext
 intro x
 have hx:(((R.read k A).range).contains (R.read k A x)):=Hom.mem_range.mpr ⟨x,rfl⟩
 simpa[eqn] using hx
end HX.Dense.Runner
end OAI.NumberTheory.RankCircuits
end
noncomputable section
open OAI.NumberTheory.RankCircuits renaming NSA.fixed-> ND,NSA.Legal-> LD
namespace OAI.NumberTheory
namespace EllipticRank.Flux
open RankCircuits.NSA.Pin21 Gems FQ RankCircuits NSA HX Growth
variable{z:FQ.Input}
namespace Request
open Housing ScaleSeq
variable{m:Mill z}(a:Request m)
open Transfer Transfer.Prog in
structure Setup where
 e:(ND Env)
 S:(readType ((_:PUnit.{1})×Housing.Env) (λρ=>Stock ρ.2.d) (push _ (λρ=>Housing.Env) _ Prog.empty (e)))
 tolInv:(ND ℝ)
 veto:Geo.Veto tolInv e S
 action:Action e S a.V
 good_scalar:∀ s:(readType ((ρ:(_:PUnit.{1})×Housing.Env)×Stock ρ.2.d) (λρ=>ρ.2.Scalar) (push _ (λρ=>Stock ρ.2.d) _ (push _ (λρ=>Housing.Env) _ Prog.empty (e)) (S))),(readProp ((ρ:(ρ:(_:PUnit.{1})×Housing.Env)×Stock ρ.2.d)×ρ.2.Scalar) (λρ=>Scalar ρ.1.2 ρ.2) (push _ (λρ=>ρ.2.Scalar) _ (push _ (λρ=>Stock ρ.2.d) _ (push _ (λρ=>Housing.Env) _ Prog.empty (e)) (S)) (s)))->a.Good (action.scalar s)
 good_gate:∀ g:(readType ((ρ:(_:PUnit.{1})×Housing.Env)×Stock ρ.2.d) (λρ=>ρ.2.Table) (push _ (λρ=>Stock ρ.2.d) _ (push _ (λρ=>Housing.Env) _ Prog.empty (e)) (S))),(readProp ((ρ:(ρ:(_:PUnit.{1})×Housing.Env)×Stock ρ.2.d)×ρ.2.Table) (λρ=>Gate ρ.1.2 ρ.2) (push _ (λρ=>ρ.2.Table) _ (push _ (λρ=>Stock ρ.2.d) _ (push _ (λρ=>Housing.Env) _ Prog.empty (e)) (S)) (g)))->a.Good (action.gate g)
 activate:∀ g:(readType ((ρ:(_:PUnit.{1})×Housing.Env)×Stock ρ.2.d) (λρ=>ρ.2.Table) (push _ (λρ=>Stock ρ.2.d) _ (push _ (λρ=>Housing.Env) _ Prog.empty (e)) (S))),(readProp ((ρ:(ρ:(_:PUnit.{1})×Housing.Env)×Stock ρ.2.d)×ρ.2.Table) (λρ=>Gate ρ.1.2 ρ.2) (push _ (λρ=>ρ.2.Table) _ (push _ (λρ=>Stock ρ.2.d) _ (push _ (λρ=>Housing.Env) _ Prog.empty (e)) (S)) (g)))->(readProp ((ρ:(_:(ρ:(_:PUnit.{1})×Housing.Env)×Stock ρ.2.d)×ℝ)×ρ.1.2.Table) (λρ=>Ready ρ.1.1.1.2 ρ.1.1.2 ρ.1.2⁻¹ ρ.2) (push _ (λρ=>ρ.1.2.Table) _ (push _ (λρ=>ℝ) _ (push _ (λρ=>Stock ρ.2.d) _ (push _ (λρ=>Housing.Env) _ Prog.empty (e)) (S)) (tolInv)) (g))) →
  qd1.Tiny (action.gate g).ker.dim.val
 double:(Hom.id a.V+Hom.id a.V).Injective
variable[Regime z]
def Answer (t:Template m.C):Prop :=
 ∃ (s:a.total.Sector) (u:t.N->s.obj.Sub),
  a.Sync s.lo/\a.Sync s.hi ∧
  (∀ j,a.price j s.hi - a.price j s.lo ≤
   10*a.target j*s.obj.dim) ∧
  1 <= s.obj.dim ∧
  LD u ∧
  (∀ i,a.Sync (s.up (t.emit u i))) ∧
  t.penalty u<=s.obj.dim/100
end Request
def Theorem:Prop :=
 (∀ {z:FQ.Input} (m:Mill z) (r:Pool z),r.qcj m) ∧
 ∀ {z:FQ.Input} [Regime z] {m:Mill z} (r:Pool z)
  (a:Request m),a.Valid r->a.Setup -> ∀ t:Template m.C,a.Answer t
end EllipticRank.Flux
section
open RankCircuits.NSA Pin21
namespace RFS.Jets
open RankCircuits.NSA.Pin21 RankCircuits NSA Growth Pas Op EC Param
variable{E:Geo}{u:Param}{D:ActData E u}{s:ℝ}
set_option maxRecDepth 4096 in
lemma Yt (u:Param) {n:(ND ℕ)} (hn:(Much 2 1 ((n:(ND ℝ))))) (hs:0<s):
   (band n s:(ND ℝ)) <= std (21/u.L^2)*(u.k n s:(ND ℝ)):=by
 have hm:1<=(n:(ND ℝ))*std s:=Arch.Ft hn hs
 have h:=(u.k_sized hn hs).lower
 (revert h hm;refine (askSt (adB1 start n) _).use ?_;rintro ⟨_,n⟩ h hm)
 have hl:=u.L_pos
 calc
   _<=20*s*n+1:=(Nat.ceil_lt_add_one (by positivity)).le
   _<=21*s*n:=by linarith
   _=(21/u.L^2)*((n:ℝ)*(s*u.L^2)):=by field_simp
   _<=_:=MX hm (by positivity)
section
variable {S:Obj.{0}} [HIdx S] {k:(ND ℕ)}
 (p:HP S (HFin k)) (h:(ND ℕ))
 {K G:Type} [Field K] [Group G]
def V8:IPred S:=icomp ((by refine(imB1 (adB1 (adB1 start k) h) _).pick ?_;exact(λρ x=>x.val<ρ.2)):IPred (HFin k)) (hpGet p)
lemma high_low:
   mask (V8 p h)+mask (Y8 p h)=(1:Op S K G):=by
 apply Op.ext
 intro i j g
 rw [coeff_add,coeff_mask,coeff_mask,coeff_one]
 have e:i∈ V8 p h ↔ ¬i∈ Y8 p h:=by
   unfold V8 Y8
   refine (askSt (adB1 (adB1 (adB1 (adB1 (adB1 start S) k) h) p) i) _).use ?_
   rintro ⟨⟨⟨⟨⟨_,S⟩,k⟩,h⟩,p⟩,i⟩
   exact not_le.symm
 split_ifs <;> first | (solve | simp) | tauto
private lemma high_rank [Nonempty S] {r:ℝ} (hr:0<=r)
  (hk:(h:(ND ℝ)) <= std r*k):
  (mask (V8 p h):Op S K G).rank<=r:=by
 rw [V8, <- inflate_mask,rank_inflate]
 refine ((rank_hasSt _).le (M3 _)).mpr (.of_le ?_)
 rw [rawRank_mask,ZW]
 (revert hk;refine (askSt (adB1 (adB1 start h) k) _).use ?_;rintro ⟨⟨_,h⟩,k⟩ hk)
 refine div_le_of_le_mul₀ (by positivity) hr (le_trans ?_ hk)
 exact_mod_cast show (Nat.card {x:Fin k // x.val<h})<=h by
  simpa using Nat.card_le_card_of_injective
   (λx:{x:Fin k // x.val<h}=>(⟨x.val.val,x.property⟩:Fin h))
   (λ _ _ e=>Subtype.ext (Fin.ext (HY (@Fin.val h) e)))
end
variable(W:Workshop D s)
lemma Workshop.high_rank:
  (mask (V8 W.probe (band D.n s)):D.script.R).rank<=21/u.L^2 :=
 Jets.high_rank _ _ (by positivity) (Yt u (Fits.large D.S) W.pos)
variable{N:ℕ}[NeZero N]
private lemma bucket_bound {k:ℕ} (x y:Fin k) (d:ℝ)
  (h:(x.val:ℝ)<=y.val+d*k):
  tilt N (bucketStd N k y)<=tilt N (bucketStd N k x)+(r0*d+r0/N):=by
 have hk:=Fin.pos x
 have hr:0<r0:=by norm_num [r0,C0]
 have: -(r0*y.val/k) <= -(r0*x.val/k)+r0*d:=by field_simp;linarith
 linarith[(bucketStd_tilt_bounds N x).1,(bucketStd_tilt_bounds N y).2]
set_option maxRecDepth 4096 in
lemma Workshop.qgZ (fine:u.P^(100*A)<=N) {x y:D.S}
  (h:hval (W.probe x)<=hval (W.probe y)+band D.n s):
  let b:=W.label N
  (by refine Pin21.pred (adB1 (adB1 (adB1 (adB1 start D.S) (label W N)) y) x) ?_;exact (λρ=>tilt N (ρ.1.1.2 ρ.1.2)<=tilt N (ρ.1.1.2 ρ.2)+1/L u)):=by
 have bh:=Yt u (Fits.large D.S (n:=D.n)) W.pos
 have c:r0*(21/u.L^2)+r0/N<=1/u.L:=by (have hl:=u.L_pos;have hp:=u.P_pos;have k:u.L^2<=N:=((u.LpowP (by norm_num)).trans ((by simpa only [pow_one] using pow_le_pow_right₀ u.P0 (show 1<=100*A by norm_num [A])):u.P<=u.P^(100*A))).trans fine;refine (CZ AY (ddU (by norm_num [C0,r0]) (by positivity) k)).trans ?_;field_simp;norm_num [C0,r0];linarith only [u.ubL])
 unfold label
 generalize W.probe=p at h ⊢
 dsimp only
 (revert bh h;refine (askSt (adB1 (adB1 (adB1 (adB1 (adB1 start D.n) D.S) p) x) y) _).use ?_;rintro ⟨⟨⟨⟨⟨_,cap0⟩,cap2⟩,p⟩,x⟩,y⟩ bh h)
 refine (bucket_bound _ _ (21/u.L^2) ?_).trans (CZ AY c)
 exact le_trans (by exact_mod_cast h) (CZ AY bh)
end Jets
namespace Activation.Scene
open RankCircuits EC
section
open Jets Param Stage Conjectures.Bsd.SeedC03.HeckeWeil.AR
variable[TapeTheory][FlagTheory.{1}]{E:Geo}{u:Param}{d:ActData E u}(c:Scene d)(w:Workshop d (scale c.q))(N:ℕ)[NeZero N]
def BA:Blocks c.Cut (Fin N) :=
 c.P.specAction.blocks (w.label N)
def offset:c.Flag :=
 (c.BA w N).flag (tilt N)
lemma cut_offset (t:ℝ):
   cut (c.offset w N) t =
     (c.P.vert (Op.blocks (w.label N) {i | t<=tilt N i})).range :=
 c.P.specAction.cut_blocks_flag ..
lemma zzf:Simple (c.offset w N) :=
 (c.BA w N).simple_flag ..
lemma Ja:InCap (-r0) 0 (c.offset w N) :=
 (c.BA w N).mix_cap λi =>
  ⟨anchor_mono (tilt_large i).le,anchor_mono (tilt_nonpos i)⟩
lemma bG {x:c.Flag}
  (hx:∀ t,c.P.Fresh w.probe (cut x t)):(c.BA w N).Fits x :=
 λt=>(hx t).split _
end
section
open Param Stage Conjectures.Bsd.SeedC03.HeckeWeil.AR
variable[TapeTheory][FlagTheory.{1}]{E:Geo}{u:Param}{d:ActData E u}(c:Scene d)
open Budget Filter Topology
variable(N:ℕ)[NeZero N]
def ledge(i:Fin (N+1)):c.Cut:=c.S.suffix c.slot (thinner c.q N i)
lemma qNp:c.ledge N 0 = ⊤ :=by simp[ledge,thinner]
private lemma last:thinner c.q N (Fin.last N)=some (actSlot c.q):=by
 rw [thinner,dite_eq_left (by simpa using NeZero.pos N)]
 congr 1
 refine RankCircuits.Square.Stamp.ext rfl rfl ?_
 simp[thinSlot]
lemma qNo:c.ledge N (Fin.last N) = ⊥ := by
 rw [ledge,last]
 exact c.S.suffix_self c.slot
lemma qNl:Antitone (c.ledge N):=by
 intro i j h
 unfold ledge
 cases hi:thinner c.q N i with
 | none=>simp
 | some t =>
   let ti:c.S.menu:=⟨t,c.menu (thinner_spec _ _ _ _ hi).1⟩
   cases hj:thinner c.q N j with
   | none =>
     rw [thinner] at hi hj
     split at hi
     · rw [dite_eq_left ((by assumption:0 < i.val).trans_le h)] at hj;cases hj
     · cases hi
   | some v =>
     let tj:c.S.menu:=⟨v,c.menu (thinner_spec _ _ _ _ hj).1⟩
     refine c.S.suffix_anti (show ti.val.Thin tj.val from ?_)
       (show tj.val.Thin c.slot.val from (thinner_spec _ _ _ _ hj).2)
     change t.Thin v
     unfold thinner at hi hj
     split at hi <;> cases hi
     split at hj <;> cases hj
     refine ⟨rfl, ?_⟩
     simp only [thinSlot]
     gcongr
     · exact (scale_pos _).le
     ·exact h
def depth:c.Flag :=
 assemble _ (c.ledge N ∘ mark u N)
omit [TapeTheory] [FlagTheory] [NeZero N] in
set_option maxRecDepth 4096 in
private lemma qUx (u:Param) (t:ℝ):
  ∀ᶠ r in 𝓝[≤] t,mark u N r=mark u N t:=by
 have h:Tendsto (λr=>N*u.L*r) (𝓝[≤] t) (𝓝[≤] (N*u.L*t)) :=
  (continuousWithinAt_id.const_mul _).tendsto_nhdsWithin
   (λ _ h=>MX (show _<=t from h) (show 0<=N*u.L by have:=u.L_pos;positivity))
 filter_upwards [tendsto_pure.mp ((tendsto_ceil_left_pure_ceil _).comp h)] with r hr
 exact Fin.ext (HY (λi:ℤ=>min N i.toNat) hr)
set_option maxRecDepth 4096 in
private lemma qwT (t:ℝ) (ht:t<=0):
  c.ledge N (mark u N t) = ⊤ := by
 rw [show mark u N t=0 by
  apply Fin.ext
  change min N ⌈_⌉₊ = 0
  rw [Nat.ceil_eq_zero.mpr (mul_nonpos_of_nonneg_of_nonpos
   (by have:=u.L_pos;positivity) ht),Nat.min_zero],qNp]
set_option maxRecDepth 4096 in
private lemma qwV (t:ℝ) (ht:1/u.L<t):
  c.ledge N (mark u N t) = ⊥ := by
 rw [show mark u N t=Fin.last N by
  apply Fin.ext
  exact min_eq_left (Nat.le_ceil _ |>.trans' (by
   rw [dbd]
   exact le_mul_of_one_le_right (by positivity)
     ((div_lt_iff₀' u.L_pos).mp ht).le) |> Nat.cast_le.mp),qNo]
lemma PF (t:ℝ):cut (c.depth N) t=c.ledge N (mark u N t):=by
 refine congrFun (cut_assemble (isFil_bounded _ (λ _ _ h =>
  c.qNl N (monotone_mark u N h)) ?_ _ _ (c.qwT N) (c.qwV N))) t
 intro t
 exact (tendsto_pure.mpr ((qUx N u t).mono λ _=>HY (c.ledge N))).mono_right
  (pure_le_nhds _)
lemma Ko:Simple (c.depth N) :=
 (Set.finite_range (c.ledge N)).subset (by
  rintro _ ⟨_,rfl⟩;rw[PF];apply Set.mem_range_self)
lemma Ha:InCap 0 (1/u.L) (c.depth N) :=
 ⟨anchor_le_iff.mpr ((c.PF N _).trans (c.qwT _ _ AY)),
  le_anchor_iff.mpr λ _ h=>(c.PF N _).trans (c.qwV _ _ h)⟩
lemma zDh {T:d.script.Bop} (h:T.Rat) (t):
  (c.P.act T).Stable (cut (c.depth N) t):=by
 rw [PF]
 exact c.S.act_suffix _ _ h
lemma zLf {T:d.script.Bop} (h:T.Rat):
  unwarp (c.P.act T) (c.depth N)=c.depth N :=
 unwarp_eq (c.zDh N h)
lemma Yd (w:Jets.Workshop d (scale c.q)) (t):
  c.P.Fresh w.probe (cut (c.depth N) t) :=
 λ _ h _ _=>c.zDh N h t
end
open Jets Param Stage Conjectures.Bsd.SeedC03.HeckeWeil.AR
variable[TapeTheory][FlagTheory.{1}]{E:Geo}{u:Param}{d:ActData E u}(c:Scene d)(w:Workshop d (scale c.q))(N:ℕ)[NeZero N]
section
open Stage.Obj RankCircuits.NSA
lemma qE9 (ok:w.gauge.OK) {X:c.Cut} (h:c.P.Fresh w.probe X):
  (c.P.act (w.gauge.G 0)).Stable X :=
 h (ok.Ggood 0).rat (ok.Gpure 0) λ _=>⟨_,rfl⟩
lemma qE5 (ok:w.gauge.OK) {x:c.Flag} (h:∀ t,c.P.Fresh w.probe (cut x t)):
  warp (c.P.act (w.gauge.G 0)) x=x :=
 warp_eq λt=>c.qE9 w ok (h t)
lemma zw3:(c.BA w N).Separates c.critical.stock c.critical.debt :=
 (c.P.block_ortho _).separates (c.S.integral_block c.slot _ _) (c.P.sum_block _)
lemma Bl {X:c.Cut} (h:c.P.Fresh w.probe X) (i):
  (c.BA w N).block i⊓X=(c.P.block (w.label N) i).map X :=
 (inf_comm ..).trans
  (Hom.map_eq_inf ((c.P.block_ortho _).sq i)
   (h.vert (Op.rat_block ..) (Op.pure_block ..) (.block ..))).symm
lemma qx0 (dvd:std N ∣ u.k d.n (scale c.q))
  {X:c.Cut} (h:c.P.Fresh w.probe X) (i j):
  c.critical.debt ((c.BA w N).block i⊓X) =
  c.critical.debt ((c.BA w N).block j⊓X):=by
 obtain ⟨π,e,hp⟩:=Op.perm_bucket (K:=d.K) (G:=Gate) w.probe dvd i j
 rw [c.Bl w N h,c.Bl w N h]
 exact HY Neg.neg (c.S.price_block_eq c.slot (w.label N) e
  (h.vert (Op.rat_perm ..) (Op.pure_perm ..) hp) _)
lemma qE8 (ok:w.gauge.OK) (i):
  (c.P.act (w.gauge.G 0)).map ((c.BA w N).block i) ≤
   (c.BA w N).mask (Set.Ici i):=by
 rw [← Blocks.mask_singleton]
 refine c.P.map_blocks_mask (ok.Ggood 0).rat λσ x y g hn => ?_
 have h:=w.gauge.triangular σ hn
 change hval (w.probe y)<=hval (w.probe x) at h
 unfold Workshop.label
 (revert h;refine (askSt (adB1 (adB1 (adB1 (adB1 (adB1 start d.n) d.S) w.probe) x) y) _).use ?_;rintro ⟨⟨⟨⟨⟨_,n⟩,A⟩,p⟩,x⟩,y⟩ h)
 exact λhe=>le_trans (Set.mem_singleton_iff.mp he).ge (bucketStd_mono h)
omit [TapeTheory] [FlagTheory] in
private lemma qUc (dvd:64 ∣ N):
   ∃ I:Finset (Fin N),Fintype.card (Fin N)<=64*I.card ∧
    ∀ i∈I, -3*C0 <= -(2*C0)+tilt N i/\2*C0+tilt N i<=2*C0:=by
 let j:Fin N:=⟨N/64,Nat.div_lt_self (NeZero.pos N) (by decide)⟩
 refine ⟨Finset.Iio j, ?_, ?_⟩
 · rw [Fintype.card_fin,Fin.card_Iio]
   exact (Nat.mul_div_cancel' dvd).ge
 intro i hi
 refine ⟨?_,add_le_of_nonpos_right (tilt_nonpos _)⟩
 have h:64*i.val<=N:=(Nat.mul_le_mul_left 64
   ((Finset.mem_Iio.mp hi).le:i.val<=N/64)).trans (Nat.mul_div_le _ _)
 have:0<(N:ℝ):=by exact_mod_cast NeZero.pos N
 unfold tilt r0 C0
 field_simp
 linarith[show 64*(i.val:ℝ)<=N by exact_mod_cast h]
lemma exhibit (ok:w.gauge.OK) (dvd:std N ∣ u.k d.n (scale c.q)) (many:64 ∣ N)
  {x:c.Flag} (hx:SimpleOn c.critical.stock x) (h:∀ t,c.P.Fresh w.probe (cut x t)):
  tally c.critical.balance x (-(2*C0)) (2*C0) ≤
   64*tally c.critical.balance
    (warp (c.P.act (w.gauge.G 0)) (cadd x (c.offset w N))) (-3*C0) (2*C0):=by
 have k:=c.bG w N h
 rw [offset, <- k.add_eq_cadd,c.critical.balance_eq]
 obtain ⟨I,hi,ht⟩:=qUc N many
 have b:=ok.bijective c.P.toBAction
 unfold warp warpIso
 rw [dite_eq_left b]
 let:LinearOrder (Fin N):=inferInstanceAs (LinearOrder (Fin N)ᵒᵈ)
 refine tally_extract c.goodCost (c.zw3 w N) hx k
  (λt i j=>(c.qx0 w N dvd (h t) i j).le)
  (Hom.rIso _ b).embed ?_ (c.qE8 w N ok)
  (λt=>(c.qE9 w ok (h t)).map_eq b.1) (tilt N) _ _ _ _ I hi ht
 intro X
 exact(c.full.rational (ok.Ggood 0).rat _ _).map
end
set_option maxHeartbeats 460000 in
structure Operator (T:d.script.Bop):Prop where
 eligible (σ):Eligible d.n c.l.safe (T σ)
 onPool:Script.Bop.On (D:=d.script) (A:=Jets.Pool u d.n (scale c.q)) w.pool T
namespace Operator
variable{c w}{T:d.script.Bop}(h:c.Operator w T)
include h
lemma rat:T.Rat:=λσ=>(h.eligible σ).rat
lemma bijective:Function.Bijective (c.P.act T) :=
 c.full.uT h.eligible
set_option maxHeartbeats 460000 in
lemma commute {R:d.script.Bop} (p:R.Pure) (q:Script.Bop.On (D:=d.script) (A:=Jets.Probe u d.n (scale c.q)) w.probe R):Commute T R :=
 (q.commute h.onPool p w.orth.symm).symm
lemma zDm (t):(c.P.act T).Stable (cut (c.offset w N) t):=by
 rw [cut_offset, <- Obj.Hom.map_top]
 exact Obj.Hom.Stable.top.map (c.P.act_commute h.rat (d.script.rat_lift (Op.rat_blocks ..))
  (h.commute (λ _=>Op.pure_blocks ..) (λ _=>OnPort.blocks ..))).eq
lemma zLh:unwarp (c.P.act T) (c.offset w N)=c.offset w N :=
 unwarp_eq (h.zDm N)
lemma fresh {x:c.Flag} (k:∀ t,c.P.Fresh w.probe (cut x t)) (t):
  c.P.Fresh w.probe (cut (unwarp (c.P.act T) x) t):=by
 rw [cut_unwarp h.bijective]
 exact(k t).comap h.rat h.onPool w.orth.symm
end Operator
lemma jP {w:Workshop d (scale c.q)} {J:ArchKit d.arena}
  {s} {T} (h:Specs w J c.l s T):c.Operator w T :=
 ⟨h.eligible,h.onPool⟩
end Activation.Scene
namespace Jets
section
open RankCircuits.NSA.Pin21 RankCircuits NSA EC Param Stage Conjectures.Bsd.SeedC03.HeckeWeil.AR
section
variable(N:ℕ)
def ledge:Option (Fin N)->ℝ
 | none => -C0
 | some i=>max (-C0) (C0+tilt N i)
lemma HU (a): -C0<=ledge N a/\ledge N a<=C0:=by
 cases a with
 | none=>exact ⟨AY,by rw [ledge];norm_num [C0]⟩
 | some i=>exact⟨KJ .., deG (by norm_num[C0]) (by linarith[tilt_nonpos i])⟩
def I8:=2*(r0/N)
variable[NeZero N]{j k:ℕ}
omit [NeZero N] in
lemma Mo:0 <= I8 N:=by
 unfold I8 r0 C0;positivity
def mB (k:ℕ) (i:Fin j):Option (Fin N) :=
 if h:j - i.val<k then some (bucketStd N k ⟨_,h⟩) else none
private lemma De (i:Fin j) (p:Fin k):
   let a:=C0 - r0*(↑(j - i.val+p.val:ℕ)/k)
   let b:=tilt N (bucketStd N k p)
   a<=ledge N (mB N k i)+b ∧
    ledge N (mB N k i)+b <= max (-C0+b) (a+I8 N):=by
 have hb:=bucketStd_tilt_bounds N p
 rw [mul_div_assoc] at hb
 dsimp only
 rw [Nat.cast_add,mB,add_div]
 split
 · rename_i h
   rw [ledge, <- max_add_add_right]
   have hi:=bucketStd_tilt_bounds N (⟨_,h⟩:Fin k)
   dsimp at hi
   rw [mul_div_assoc] at hi
   refine ⟨le_max_of_le_right ?_,max_le_max_left _ ?_⟩
   · linarith
   · unfold I8;linarith
 · rename_i h
   have hi:r0<=r0*(↑(j - i.val:ℕ)/k) :=
    le_mul_of_one_le_right (by norm_num [r0,C0])
      ((one_le_div (by exact_mod_cast Fin.pos p:0<(k:ℝ))).mpr (by
        exact_mod_cast le_of_not_gt h))
   rw [ledge]
   exact⟨by linarith only[hb.1,hi,show 2*C0<=r0 from by norm_num[C0,r0]],KJ ..⟩
private lemma zJn (i i':Fin j) (p p':Fin k) (hp:p'.val<=p.val)
   (h:i.val+p'.val <= i'.val+p.val):
   ledge N (mB N k i)+tilt N (bucketStd N k p) ≤
    ledge N (mB N k i')+tilt N (bucketStd N k p')+I8 N:=by
 refine (De N i p).2.trans (deG ?_ (ddI ?_ _))
 · exact (CZ (HU N _).1
    (tilt_strictAnti.antitone (bucketStd_mono hp))).trans (YZ (Mo N))
 · refine le_trans ?_ (De N i' p').1
   have:0<=r0:=by norm_num [r0,C0]
   gcongr C0 - r0*(?_/_)
   exact_mod_cast show j - i'.val+p'.val<=j - i.val+p.val by omega
private lemma zbo (i':Fin j) (p p':Fin k)
  (h:j+p'.val <= i'.val+p.val):
  tilt N (bucketStd N k p)+C0 ≤
   ledge N (mB N k i')+tilt N (bucketStd N k p')+I8 N:=by
 have e:=(bucketStd_tilt_bounds N p).2
 rw [mul_div_assoc] at e
 refine le_trans ?_ (ddI (De N i' p').1 _)
 have:0<=r0:=by norm_num [r0,C0]
 have:r0*(↑(j - i'.val+p'.val:ℕ)/k)<=r0*(p.val/k):=by gcongr;omega
 unfold I8;linarith[show 0<=r0/(N:ℝ) by positivity]
variable [FlagTheory.{1}] {D:Script} {S:Square D}
 (t:Tape S) [t.Register] {α β:Type} [Fintype α] [Fintype β]
private lemma qZ8 {b:(Arr D.S (ND α))} {c:(Arr D.S (ND β))}
  {s:α->ℝ} {r:β->ℝ} (h:∀ x:D.S,(by refine Pin21.pred (adB1 (adB1 (adB1 (adB1 start D.5) b) x) c) ?_;exact (λρ=>s (ρ.1.1.2 ρ.1.2)=r (ρ.2 ρ.1.2)))):
  t.offset b s=t.offset c r:=by
 refine dist_le_zero.mp (t.Ic AY ?_)
 (revert h;refine (askSt (adB1 (adB1 (adB1 start D.S) b) c) _).use ?_;rintro ⟨⟨⟨_,cap0⟩,b⟩,c⟩ h)
 intro x
 rw[h,sub_self,abs_zero]
private lemma qZ7 (b:(Arr D.S (ND α))) (s r:α->ℝ):
  cadd (t.offset b s) (t.offset b r)=t.offset b (λi=>s i+r i):=by
 let B:=t.blocks b
 refine ((B.fits_flag s).cadd (B.fits_flag r)).ext_restr (B.fits_flag _) (λi => ?_)
 erw [(B.fits_flag s).restr_cadd (B.fits_flag r),B.restr_flag,B.restr_flag,B.restr_flag]
 rw[cadd_anchor,anchor,shift_shift];rfl
end
open Pas
def qNh (N:ℕ) [NeZero N] (j k:(ND ℕ)):
  (Arr (HFin j) (ND (Option (Fin N)))) :=
 (by refine(imB1 (adB1 (adB1 start j) k) _).pick ?_;exact(λρ=>mB N ρ.2))
def zck {S:NSA.Obj.{0}} {α β:Type}
  (b:(Arr S (ND α))) (c:(Arr S (ND β))):(Arr S (ND (α×β))) :=
 (by refine(imB1 (adB1 (adB1 (adB1 start S) b) c) _).pick ?_;exact(λρ x=>(ρ.1.2 x,ρ.2 x)))
variable{E:Geo}{u:Param}{D:ActData E u}{s:ℝ}
namespace Workshop
variable [FlagTheory.{1}] (W:Workshop D s)
 {S:Square D.script} (t:Tape S) [t.Register] (N:ℕ) [NeZero N]
def bins:(Arr D.S (ND (Option (Fin N)))) :=
 icomp (qNh N _ (u.k D.n s)) (hpGet W.fl)
def shelf:F t.Cut:=t.offset (W.bins N) (ledge N)
lemma zxK:InCap (-C0) C0 (W.shelf t N) :=
 (t.blocks (W.bins N)).mix_cap λi =>
  ⟨anchor_mono (HU N i).1,anchor_mono (HU N i).2⟩
def IB:=cadd (W.shelf t N) (W.offset t N)
lemma zlw:W.IB t N =
  t.offset (zck (W.bins N) (W.label N)) (λi=>ledge N i.1+tilt N i.2):=by
 rw [IB,shelf,offset, <- qZ7 t (zck (W.bins N) (W.label N))
   (λi=>ledge N i.1) (λi=>tilt N i.2)]
 congr 1 <;> apply qZ8
 all_goals
  generalize W.bins N=b
  generalize W.label N=c
  refine (askSt (adB1 (adB1 (adB1 start D.S) b) c) _).use ?_
  rintro ⟨⟨⟨_,A⟩,b⟩,c⟩
  intro;trivial
variable{W}{f:D.script.R}
lemma zws (hf:f.Rat D.n) (ht:Tri W f) (hh:Total W f) (a:ℝ):
  (t.act f).map (cut (W.IB t N) a)<=cut (W.IB t N) (a - I8 N):=by
 rw [zlw]
 unfold Tape.offset
 rw [Blocks.cut_flag,Blocks.cut_flag]
 refine t.specAction.map_blocks_mask hf λx y g he => ?_
 have h:=hh x y g he
 have k:=ht x y g he
 unfold bins label
 generalize W.fl=p at h ⊢
 generalize W.probe=q at h k ⊢
 revert h k
 (refine (askSt (adB1 (adB1 (adB1 (adB1 (adB1 (adB1 start D.n) D.S) p) y) q) x) _).use ?_;rintro ⟨⟨⟨⟨⟨⟨_,cap0⟩,cap1⟩,p⟩,y⟩,q⟩,x⟩)
 intro h k hy
 exact sub_le_iff_le_add.mpr (le_trans hy (zJn N _ _ _ _ k h))
lemma zwm (hf:f.Rat D.n) (hh:O9 W f) (a:ℝ):
  (t.act f).map (cut (shift (W.offset t N) C0) a)<=cut (W.IB t N) (a - I8 N):=by
 rw [zlw,cut_shift]
 unfold offset Tape.offset
 rw [Blocks.cut_flag,Blocks.cut_flag]
 refine t.specAction.map_blocks_mask hf λx y g he => ?_
 have h:=hh x y g he
 unfold bins label
 generalize W.fl=p at h ⊢
 generalize W.probe=q at h ⊢
 revert h
 (refine (askSt (adB1 (adB1 (adB1 (adB1 (adB1 (adB1 start D.n) D.S) q) x) p) y) _).use ?_;rintro ⟨⟨⟨⟨⟨⟨_,cap0⟩,cap1⟩,q⟩,x⟩,p⟩,y⟩)
 intro h hy
 exact sub_le_iff_le_add.mpr ((sub_le_iff_le_add.mp hy).trans (zbo N _ _ _ h))
set_option maxHeartbeats 660000 in
lemma zDp (hf:f.Rat D.n)
  (hd:∀ x y g,f.coeff x y g≠0->W.fl x=W.fl y) (a:ℝ):
  t.Stable f (cut (W.shelf t N) a):=by
 refine t.specAction.stable_flag hf (λx y g he => ?_) a
 have h:=hd x y g he
 unfold bins
 generalize W.fl=p at h ⊢
 (revert h;refine (askSt (adB1 (adB1 (adB1 (adB1 (adB1 start D.n) D.S) p) x) y) _).use ?_;rintro ⟨⟨⟨⟨⟨_,cap0⟩,cap1⟩,p⟩,x⟩,y⟩ h)
 change p.get x=p.get y at h
 simp[h]
lemma zM3 (hf:f.Rat D.n) (ht:Tri W f)
  (hd:∀ x y g,f.coeff x y g≠0->W.fl x=W.fl y):
  warp (t.act f) (W.IB t N)=W.IB t N:=by
 rw[IB,warp_cadd,ht.offset hf,warp_eq (zDp t N hf hd)]
end Workshop
end
namespace Workshop
open RankCircuits EC NSA Param Conjectures.Bsd.SeedC03.HeckeWeil.AR Op
variable{E:Geo}{u:Param}{D:ActData E u}{s:ℝ}(W:Workshop D s)
private lemma qqp (j k N:ℕ) [NeZero N]:
  Nat.card {i:Fin j // mB N k i≠none}<=k:=by
 have h (i:{i:Fin j // mB N k i≠none}):j - i.val.val<k:=by
  by_contra e
  exact i.property (by rw [mB,dite_eq_right e])
 refine le_trans (Nat.card_le_card_of_injective (λi=>(⟨_,h i⟩:Fin k))
  (λi i' e=>Subtype.ext (Fin.ext ?_))) (Nat.card_fin k).le
 have:j - i.val.val=j - i'.val.val:=Fin.mk.inj e
 omega
set_option maxRecDepth 4096 in
private lemma zFZ (N:ℕ) [NeZero N]:
   (blocks (W.bins N) {i | i≠none}:D.script.R).rank<=2/u.L^3:=by
 rw [bins, <- inflate_blocks,rank_inflate]
 refine ((rank_hasSt _).le (M3 _)).mpr (.of_le ?_)
 have hj:=(u.j_sized D.large W.pos none).lower
 have hk:=(u.k_sized D.large W.pos).upper
 unfold blocks
 rw [rawRank_mask]
 (revert hj hk;refine (askSt (adB1 start D.n) _).use ?_;rintro ⟨_,capture⟩ hj hk)
 rw [Nat.card_fin]
 refine (LY (Nat.cast_le.mpr (qqp _ _ N)) (by positivity)).trans ?_
 rw [Param.jScale] at hj ⊢
 (have hl:=u.L_pos;have hs:=W.pos;push_cast at hk;have hx:(0:ℝ)<upDy ((capture:ℝ)*(s*u.L^5)):=(by obtain⟨i,hi⟩:∃ i:ℕ,upDy ((capture:ℝ)*(s*u.L^5))=2^i:=(upDySpec _).2.1;rw[hi];positivity);rw[div_le_div_iff₀ hx (by positivity)];linarith only[GX hk (pow_pos hl 3).le,hj])
variable[FlagTheory.{1}]{S:Square D.script}(t:Tape S)[t.Register]
set_option maxRecDepth 4096 in
lemma qvf (N:ℕ) [NeZero N]:
   dist (W.shelf t N) (anchor (-C0))<=1/u.L:=by
 classical
 let b:=t.blocks (W.bins N)
 let I:={i:Option (Fin N) | i≠none}
 have tail:len (b.mask I)<=2/u.L^3:=by
   unfold b
   rw [ t.blocks_mask,t.len_act_range (rat_blocks ..) (pure_blocks ..)]
   exact W.zFZ N
 apply le_of_sq_le_sq _ (by (have:=u.L_pos;positivity))
 change dist (b.flag _) _^2<=_
 rw [(b.fits_flag _).dist_sq (b.fits_anchor _)]
 refine le_trans (b:=len (b.mask I)*(2*C0)^2) ?_ (by (have hl:=u.L_pos;refine (GX tail (KU _)).trans ?_;field_simp;norm_num [C0];linarith only [u.ubL]))
 rw [b.len_mask,deu]
 refine dci λi _ => ?_
 rw [b.restr_flag,restr_anchor,dist_anchor,mul_pow,Real.sq_sqrt rate_nonneg,
   rate_F,total_Iic]
 have he:=HU N i
 split
 · refine MX ?_ (len_nonneg _)
   exact pow_le_pow_left₀ (deM _) (abs_le.mpr (by constructor <;> linarith)) _
 · rename_i hi
   rw [not_not.mp hi,ledge]
   simp
end Jets.Workshop
open RankCircuits EC Pas Param Stage Conjectures.Bsd.SeedC03.HeckeWeil.AR Jets
lemma Blocks.Fits.qec {L:Type*} [RankLat L] [FlagTheory]
  {ι:Type} [Fintype ι] {b:Blocks L ι} {x y:F L}
  (hx:b.Fits x) (hy:b.Fits y) (s:ι->ℝ):
  b.add (x⊔y) s=b.add x s⊔b.add y s:=by
 refine (b.fits_add _ _).ext_restr ((b.fits_add _ _).sup (b.fits_add _ _)) (λi => ?_)
 rw [(b.fits_add _ _).restr_sup (b.fits_add _ _)]
 simp[hx.restr_sup hy,shift_sup]
namespace Arch.Prepared
variable [FlagTheory.{1}] {E:Geo} {u:Param} {D:ActData E u} {s:ℝ}
 {S:Square D.script} {t:Tape S} [t.Valid] {m:Meter (F t.Cut)} {J:ArchKit D.arena}
 {W:Workshop D s} {M:Type} {l:Layout u M}
 {N:ℕ} [NeZero N] {y z:F t.Cut}
variable(p:Prepared t m J W l N y z)
def g9(_p:Prepared t m J W l N y z):F t.Cut:=z⊔W.shelf t N
lemma DX:Simple p.g9 :=
 p.simple.sup ((t.blocks (W.bins N)).simple_flag _)
lemma AM:InCap (-C0) C0 p.g9 :=
 ⟨p.cap.1.trans le_sup_left,sup_le p.cap.2 (W.zxK t N).2⟩
lemma zov:∃ I:Finset ℕ,Disjoint I l.mark.bits ∧
  ∀ r,t.Recipe m I (cut p.g9 r):=by
 obtain ⟨I,hI,hz⟩:=p.recipe_Z
 refine ⟨I,hI,λr => ?_⟩
 rw [g9,cut_sup,Workshop.shelf,t.cut_offset]
 exact(hz r).sup (.proj (Op.good_blocks ..) (Op.pure_blocks ..) (Op.mask_idem _))
private lemma qDu (r):t.Fresh W.probe (cut (W.shelf t N) r):=by
 rw [Workshop.shelf,t.cut_offset, <- Obj.Hom.map_top]
 exact Tape.Fresh.top.map (Op.rat_blocks ..) (.blocks ..) W.za8.symm
lemma qDt (r):t.Fresh W.probe (cut p.g9 r):=by
 rw [g9,cut_sup]
 exact((p.fresh_Z _).sub _).sup (qDu _)
lemma qor:dist p.g9 (clip y (-C0) C0)<=1/u.L+fog u:=by
 have h:=dist_sup_left_le z (W.shelf t N) (anchor (-C0))
 rw [sup_eq_left.mpr p.cap.1] at h
 exact(dist_triangle ..).trans (CZ (h.trans (W.qvf t N)) p.close)
lemma qHn (hm:t.Calibrated m):
  spread t.ht p.g9 <= s*u.L^4:=by
 refine le_trans ?_ p.height
 rw [p.DX.spread_eq t.ht_bot p.AM,p.simple.spread_eq t.ht_bot p.cap]
 apply CZ (le_refl _)
 refine MeasureTheory.integral_mono (p.DX.integrableOn _)
  (p.simple.integrableOn _) (λr => ?_)
 change t.ht (cut p.g9 r)<=_
 rw [g9,cut_sup]
 have hz:=(p.recipe_Z.choose_spec.2 r).small hm
 have hs:t.Cheap (cut (W.shelf t N) r):=by
  rw [Workshop.shelf,t.cut_offset, <- Obj.Hom.map_top]
  exact t.cheap_top.map (Op.good_blocks ..) (Op.cost_blocks ..).le
 refine (JU (hz.inf hs.small).ht_nonneg).trans ?_
 exact(t.ht_submodular hz hs.small).trans_eq (by rw[hs.ht,add_zero])
def Z3:=cadd p.g9 (W.offset t N)
lemma zV:
  p.Z3=cadd z (W.offset t N)⊔W.IB t N:=by
 let b:=t.blocks (W.label N)
 have hz:b.Fits z:=λr=>((p.fresh_Z r).sub hpSnd).split _
 have hs:b.Fits (W.shelf t N):=λr=>(qDu r).split _
 unfold Z3 g9 Workshop.IB
 change cadd _ (b.flag _)=cadd _ (b.flag _)⊔cadd _ (b.flag _)
 rw[← (hz.sup hs).add_eq_cadd,hz.qec hs,hz.add_eq_cadd,hs.add_eq_cadd]
lemma zbP:p.Z3 <= shift (W.offset t N) C0 :=
 (cadd_mono p.AM.2 AY).trans_eq (anchor_cadd ..)
lemma zbN:InCap (-C0 + -r0) C0 p.Z3:=by
 have hr:InCap (-r0) 0 (W.offset t N) :=
  (t.blocks (W.label N)).mix_cap λi =>
   ⟨anchor_mono (tilt_large i).le,anchor_mono (tilt_nonpos i)⟩
 simpa only[Z3,add_zero] using Activation.cap_cadd p.AM hr
end RFS.Arch.Prepared
section
open RFS RFS.Stage RFS.Stage.Obj Conjectures.Bsd.SeedC03.HeckeWeil.AR
variable[FlagTheory.{1}]
lemma RFS.zM5 {C:Stage} [C.Full] {V:C.Obj} (f:(RFS.Stage.Obj.Hom V V)) (x y:F V.Cut):
  warp f (x⊔y)=warp f x⊔warp f y :=
 (warpIso f).embed.push_sup ..
end
namespace RFS.Arch.Prepared
open RankCircuits EC Pas Param Stage Obj Conjectures.Bsd.SeedC03.HeckeWeil.AR Jets
variable [FlagTheory.{1}] {E:Geo} {u:Param} {D:ActData E u} {s:ℝ}
 {S:Square D.script} {t:Tape S} [t.Valid] {m:Meter (F t.Cut)} {J:ArchKit D.arena}
 {W:Workshop D s} {M:Type} {l:Layout u M}
 {N:ℕ} [NeZero N] {y z:F t.Cut}
variable(p:Prepared t m J W l N y z){Q:D.script.R}
include p
lemma zDg (hq:OnPort W.port Q) (hp:Q.Pure) (hr:Q.Rat D.n) (ht:Tri W Q)
   (a:ℝ):t.Stable Q (cut (cadd z (W.offset t N)) a):=by
 have b:IsSublattice {X | t.Stable Q X} :=
   { supClosed:=λ _ h _ k=>Tape.Stable.sup h k
     infClosed:=λ _ h _ k=>Tape.Stable.inf h k }
 exact (SimpleOn.cadd ⟨p.simple,λa=>p.fresh_Z a hr hp hq⟩
   ⟨(t.blocks (W.label N)).simple_flag _,
     t.specAction.stable_flag hr λ _ _ _=>ht.tilt N⟩ b).mem a
lemma zM4 (h:Side W Q):
  warp (t.act Q) p.Z3=p.Z3:=by
 rw [p.zV,zM5,warp_eq (p.zDg h.onPort h.pure h.rat h.tri),
  Workshop.zM3 t N h.rat h.tri h.diag]
lemma zHd (i:Fin u.cap) (β:M->ℤ) (hβ:∀ x, |β x| <= u.r):
  dist (warp (t.act (W.B4 J l i β)) p.Z3) p.Z3<=1/u.P^(8*A):=by
 rw [p.zV,zM5,Workshop.zM3 t N
  (W.Tp ..).rat (W.zG2 J l i β) (W.zGW J l i β)]
 exact(dist_sup_right_le ..).trans (p.B4 i β hβ)
lemma zww (hq:OnPort W.port Q) (hp:Q.Pure) (hr:Q.Rat D.n) (ht:Tri W Q)
  (hh:Total W Q) (a:ℝ):
  (t.act Q).map (cut p.Z3 a)<=cut p.Z3 (a - I8 N):=by
 rw [p.zV,cut_sup,cut_sup,Hom.map_sup]
 refine sup_le_sup ?_ (Workshop.zws t N hr ht hh a)
 exact le_trans (p.zDg hq hp hr ht a) ((isFil_cut _).anti (dcj _ (Mo _)))
variable{X X':D.script.R}
lemma zDY (h:Eligible D.n l.safe X) (h':Eligible D.n l.safe X')
   (tx:Tri W X) (hq:OnPort W.port Q) (hp:Q.Pure) (hr:Q.Rat D.n) (ht:Tri W Q)
   (hh:Total W Q) (he:O9 W (X'-Q*X)):
   gap (unwarp (t.act X) p.Z3) (unwarp (t.act X') p.Z3) <= I8 N:=by
 let x:=unwarp (t.act X) p.Z3
 have le:x <= shift (W.offset t N) C0:=by
   have h0:=unwarp_mono (t.act X) p.zbP
   rw [← tx.offset h.rat, <- warp_shift,unwarp_warp] at h0
   exact h0
 suffices g:warp (t.act X') x <= shift p.Z3 (I8 N) by
   rw [← gap_warp (t.act X'),warp_unwarp,gap_eq_sup,sub_le_iff_le_add]
   exact (len_mono (sup_le g (le_shift _ (Mo _)))).trans
    (by rw [len_shift,t.B8];simp [GV])
 refine le_iff_cut.mpr (λa => ?_)
 have e:=h'.rat.sub (hr.mul h.rat)
 rw [cut_warp (h'.act t),cut_shift, <- sub_add_cancel X' (Q*X),t.act_add e (hr.mul h.rat)]
 apply Hom.add_map_le
 · refine ((Hom.map_mono _ (cut_mono le a)).trans (Workshop.zwm t N e he a)).trans
    (cut_mono ?_ _)
   rw [p.zV];exact le_sup_right
 · rw [t.act_mul hr h.rat,Hom.mul_map, <- cut_warp (h.act t)]
   rw [show warp (t.act X) x=p.Z3 from warp_unwarp ..]
   exact p.zww hq hp hr ht hh a
end Arch.Prepared
section
open RankCircuits EC Pas Param Stage Obj Conjectures.Bsd.SeedC03.HeckeWeil.AR Jets
namespace Tape
variable{D:Script}{S:Square D}(t:Tape S)
structure Turn (f:D.R):Prop where
 rat:f.Rat D.n
 bij:Function.Bijective (t.act f)
variable[t.Register]{f g:D.R}
lemma eR{safe} (h:Eligible D.n safe f):t.Turn f:=⟨h.rat,h.act t⟩
lemma kY(a):t.Turn (Op.gate a):=⟨Op.rat_gate _,t.act_gate_bijective _⟩
lemma oY {A:NSA.Obj.{0}} {p:HP D.S A} (h:Plain D.n p f):t.Turn f :=
 ⟨h.rat,t.specRank.bijective h.rat h.pure h.unit⟩
lemma low {ε} (h:Jets.Low D.n ε f):len (t.act f).range<=ε:=by
 obtain ⟨L,F,R,a,b,c,d,k,rfl⟩:=h
 rw [t.act_mul (a.mul b) c,t.act_mul a b, <- Hom.map_top,Hom.mul_map,Hom.mul_map]
 refine (Hom.len_map_le ..).trans ((len_mono (Hom.map_le_range ..)).trans ?_)
 rwa[t.len_act_range b d]
variable{t}
lemma Turn.mul (h:t.Turn f) (k:t.Turn g):t.Turn (f*g) :=
 ⟨h.rat.mul k.rat,by rw[t.act_mul h.rat k.rat];exact h.bij.comp k.bij⟩
variable[FlagTheory.{1}]
lemma Turn.warp_mul (h:t.Turn f) (k:t.Turn g) (x:F t.Cut):
  warp (t.act (f*g)) x=warp (t.act f) (warp (t.act g) x):=by
 rw[t.act_mul h.rat k.rat,RFS.warp_mul h.bij k.bij]
set_option maxRecDepth 4096 in
lemma Turn.near (h:t.Turn f) (k:t.Turn g) {u:Param}
  (e:Jets.Low D.n (tiny u) (f-g)) {x:F t.Cut} (c:InCap (-C0 + -r0) C0 x):
  dist (warp (t.act f) x) (warp (t.act g) x)<=1/u.P^(8*A):=by
 apply le_of_sq_le_sq _ (by (have:=u.P_pos;positivity))
 refine (dist_sq_warp_le_rank (by norm_num [C0,r0]) c h.bij k.bij).trans ?_
 rw [← t.act_sub h.rat k.rat]
 exact(MX (t.low e) (by positivity)).trans (by (rw[tiny,mul_one_div,div_pow,one_pow,←pow_mul];exact u.divP (by norm_num[A]) (by norm_num[r0,C0])))
end Tape
namespace Arch.Prepared
variable [FlagTheory.{1}] {E:Geo} {u:Param} {D:ActData E u} {s:ℝ}
 {S:Square D.script} {t:Tape S} [t.Valid] {m:Meter (F t.Cut)} {J:ArchKit D.arena}
 {W:Workshop D s} {M:Type} {l:Layout u M}
 {N:ℕ} [NeZero N] {y z:F t.Cut}
variable(p:Prepared t m J W l N y z){R R':D.script.R}(fine:u.P^(100*A)<=N){swt:Switch D.arena M}
include fine
set_option maxRecDepth 4096 in
lemma step (h:Eligible D.n l.safe R) (h':Eligible D.n l.safe R')
   (tx:Tri W R) (k:Step W J l swt R R'):
   gap (unwarp (t.act R) p.Z3) (unwarp (t.act R') p.Z3) ≤
     1/u.P^(7*A):=by
 rcases k with ⟨i,P,Q,a,b,e⟩ | ⟨Q,a,b,c,d,e,f⟩
 · rw [← gap_warp (t.act R'),warp_unwarp]
   refine (gap_le_d1 ..).trans ((d1_le ..).trans ?_)
   rw [t.B8,Real.sqrt_one,FU]
   have s:=t.oY a.toPlain
   have q:=t.oY b.toPlain
   have j:=t.eR (W.Tp J l i (swt.β (some i)))
   have r:=t.eR h
   have near:=(t.eR h').near (((s.mul j).mul q).mul r)
     e (p.zbN.unwarp (t.act R))
   rw [((s.mul j).mul q).warp_mul r,warp_unwarp,(s.mul j).warp_mul q,p.zM4 b,
     s.warp_mul j] at near
   have le:=(dist_warp (t.act P) _ _).trans_le
     (p.zHd i _ (swt.β_bound (some i)))
   rw [p.zM4 a] at le
   exact (dist_triangle ..).trans ((CZ near le).trans (by (rw [←add_div];exact u.divP (by norm_num [A]) (by norm_num))))
 ·exact(p.zDY h h' tx a b c d e f).trans (by (have hp:=u.P_pos;rw[I8,←mul_div_assoc];exact(ddU (by norm_num[r0,C0]) (by positivity) fine).trans (u.divP (by norm_num[A]) (by norm_num[r0,C0]))))
set_option maxRecDepth 4096 in
lemma path (h:Close W J l swt R R'):
   gap (unwarp (t.act R) p.Z3) (unwarp (t.act R') p.Z3) ≤
     1/u.P^(2*A):=by
 obtain ⟨X,rfl,rfl,a,b⟩:=h.via
 let g (i):=unwarp (t.act (X i)) p.Z3
 have k i (hi:i<=u.cap+1):gap (g 0) (g i) <= i*(1/u.P^(7*A)):=by
   induction i with
   | zero=>simp
   | succ i ih =>
     rw [Nat.cast_succ,AV,FU]
     exact (gap_triangle ..).trans (CZ (ih (by omega))
       (p.step fine (a _).1 (a _).1 (a _).2 (b _ (by omega))))
 exact (k _ le_rfl).trans (by (have hp:=u.P_pos
                               push_cast
                               have h:(u.cap:ℝ)=u.P^A:=by rw [u.cap_real,Param.P,←pow_mul]
                               rw [h,mul_one_div,div_le_div_iff₀ (by positivity) (by positivity),one_mul,add_mul,one_mul,←pow_add]
                               linarith only[pow_le_pow_right₀ u.P0 (show 2*A<=A+2*A by omega),u.coefP (a:=A+2*A) (b:=7*A) (c:=2) (by norm_num[A]) (by norm_num)]))
end Arch.Prepared
end
section
open Conjectures.Bsd.SeedC03.HeckeWeil.AR Stage.Obj Function
variable[TapeTheory]{D:Script}
namespace FinSum
lemma zMg (S:FinSum D) (s:S.menu) {f:D.R} (h:f.Rat D.n)
   (hb:Bijective (S.tape.act f)):Bijective ((S.slot s).vert f):=by
 constructor
 · have he:=S.tie.view_comap s S.good_bot h
   have k:=Hom.ker_eq_bot.mpr hb.1
   rw [Hom.comap_bot,k,S.view_bot] at he
   exact Hom.ker_eq_bot.mp he.symm
 · have he:=S.tie.view_map s S.good_top h
   have k:=Hom.range_eq_top.mpr hb.2
   rw [Hom.map_top,k,S.view_top] at he
   exact Hom.range_eq_top.mp he.symm
end FinSum
namespace Activation.Scene
open RankCircuits EC
variable[FlagTheory.{1}]{E:Geo}{u:Param}{d:ActData E u}{c:Scene d}{I:Finset ℕ}{X:c.Cut}
lemma zB1 (Z:c.S.states):
  SpecAction.Stable d.n c.P.vert (c.S.realize c.slot Z):=by
 intro f hf hp
 exact(c.S.tie.stable_view_iff _ (c.S.good Z) hf).mpr ((c.S.inv Z).stable hf hp)
lemma zD3 {f:d.script.R} (hf:f.Rat d.n) (hp:f.Pure):
  c.Still I (c.P.vert f).range:=by
 intro g _
 rw [← Hom.map_top]
 have h:c.P.vert (Op.gate g)*c.P.vert f=c.P.vert f*c.P.vert (Op.gate g):=by
  rw [← c.P.vert_mul (Op.rat_gate _) hf, <- c.P.vert_mul hf (Op.rat_gate _),
   (hp.commute g).eq]
 exact Hom.Stable.top.map h
variable[PriceTheory]
lemma zKU {f:d.script.R} (hf:f.Rat d.n) (hp:f.Pure):
  c.Uncolored I (c.P.vert f).range :=
 .factor (zD3 hf hp) f.rank λZ =>
  (c.full.specRank.len_map (zB1 Z) hf hp).2
variable(T:c.Tensor)(dI:Disjoint I c.l.mark.bits)
include T in
lemma zD4 {Z} (hz:c.S.tape.Recipe c.S.raw I Z):
  c.Still I (c.S.view c.slot Z) :=
 λ _ hg=>(c.S.tie.stable_view_iff _ hz.fine.good (Op.rat_gate _)).mpr
  (hz.zDj (c.S.calibrated T.tensor) hg disjoint_compl_right)
include T dI in
lemma zKV {Z} (hz:c.S.tape.Recipe c.S.raw I Z):
   c.Uncolored I (c.S.view c.slot Z):=by
 induction hz with
 | bot=>rw [c.S.view_bot];exact .bot
 | top=>rw [c.S.view_top];exact .top
 | ray hz r =>
   refine ⟨zD4 T (.ray hz r),λ{x} hx => ?_⟩
   rw [c.S.eval_raw,c.S.cut_rawFlag]
   have hb:=T.ch_on (c.site.meter.ch_eval hz)
   have he:=T.block.pair_eq (Finset.disjoint_coe.mpr dI.symm)
     (hx.on T) (T.block.on_indic.mpr (hb r))
   rw [hx.len_zero,zero_mul] at he
   change Conjectures.Bsd.SeedC03.HeckeWeil.AR.pair _ (indic (c.S.realize _ _))=_
   rw [indic, <- c.embed.toPush.push_ind,c.embed.pair_push]
   exact mul_eq_zero_of_right _ he
 | proj hf hp _ =>
   rw [← Hom.map_top,c.S.tie.view_map _ c.S.good_top hf.rat,c.S.view_top]
   exact zKU hf.rat hp
 | @map f hf Z hz ih =>
   refine ⟨zD4 T (.map hf hz),λ{x} hx => ?_⟩
   rw [c.S.tie.view_map _ hz.fine.good hf.rat]
   have he:warp (c.P.vert f) (c.showFlag x)=c.showFlag x :=
     c.warp_show (d.script.rat_lift hf.rat) (λ _=>hf.supp)
       (λ _ hg=>hx.fixed hg (Finset.disjoint_coe.mpr dI))
   rw [← he, <- warp_indic (c.S.zMg _ hf.rat hf.bij),pair_warp]
   exact ih.zero hx
 | inf h k ih ik =>
   rw [c.S.tie.view_inf _ h.fine.good k.fine.good]
   exact (ih.inf_sup T dI ik).1
 | sup h k ih ik =>
   rw [c.S.tie.view_sup _ h.fine.good k.fine.good]
   exact(ih.inf_sup T dI ik).2
end Activation.Scene
end
section
open RankCircuits EC Jets Param Stage Conjectures.Bsd.SeedC03.HeckeWeil.AR
namespace Activation.Scene
variable[TapeTheory][FlagTheory.{1}]{E:Geo}{u:Param}{d:ActData E u}(c:Scene d)(w:Workshop d (scale c.q))(J:ArchKit d.arena)
def JY (Y:c.Flag):Prop :=
 ∀ (s:Switch d.arena c.M) (X:d.script.Bop) (G:d.script.Br->Gate)
  (F:Finset d.script.Br),
  (1 - 1/u.X)*(Nat.card d.script.Br:ℝ)<=F.card →
  (∀ σ,Eligible d.n c.l.safe (X σ)) →
  (∀ σ∈F, ∃ t,Endpoint w J c.l s σ t (X σ) ∧
   G σ=perm d c.l σ*c.l.shift (λm => -(∑ i,s.β i m•t i))) →
  dist (unwarp (c.P.act X) Y) (c.P.route G Y)^2<=scale c.q/u.L^(0.1:ℝ)
def KY (x:c.Flag):Prop :=
 ∀ (s:Switch d.arena c.M) (X X':d.script.Bop),
  (∀ σ,Close w J c.l s (X σ) (X' σ)) →
  gap (unwarp (c.P.act X) x) (unwarp (c.P.act X') x)<=scale c.q/u.P^(2*A)
variable[PriceTheory]
structure Primer (N:ℕ) [NeZero N] (Y Z:c.Flag):Prop where
 pulse:c.Pulse Y
 correlation:(actSlot c.q).width<=Conjectures.Bsd.SeedC03.HeckeWeil.AR.pair (clip Y (-C0) C0) (c.showFlag (c.S.meter.f u c.l.y))
 ends:c.JY w J (clip Y (-C0) C0)
 close:dist Z (clip Y (-C0) C0)^2 <= scale c.q/u.L^(0.1:ℝ)
 simple:Simple Z
 cap:InCap (-C0) C0 Z
 mask (t):c.S.Mask c.slot (cut Z t)
 fresh (t):c.P.Fresh w.probe (cut Z t)
 clean:∃ I:Finset ℕ,Disjoint I c.l.mark.bits /\ ∀ t,c.Uncolored I (cut Z t)
 cost:tally c.critical.balance Z (-C0) C0 <= scale c.q*u.X
 paths:c.KY w J (cadd Z (c.offset w N))
end Activation.Scene
class PrimerTheory [TapeTheory] [FlagTheory.{1}] [PriceTheory]:Prop where
 primer {E:Geo} {u:Param} {d:ActData E u} (c:Activation.Scene d)
  (w:Workshop d (scale c.q)) (J:ArchKit d.arena)
  (N:ℕ) [NeZero N] (fine:u.P^(100*A)<=N)
  (T:c.Tensor) (low:c.critical.mass <= scale c.q*u.L^4):
   ∃ Y Z,c.Primer w J N Y Z
end
namespace Arch.Seed
open RankCircuits EC Pas Param Conjectures.Bsd.SeedC03.HeckeWeil.AR Jets
variable [FlagTheory.{1}] {E:Geo} {u:Param} {D:ActData E u} {s:ℝ}
 {S:Square D.script} {t:Tape S} [t.Valid] {m:Meter (F t.Cut)} {J:ArchKit D.arena}
 {W:Workshop D s} {M:Type} {l:Layout u M} {y:F t.Cut}
variable(p:Seed t m J W l y)
include p
omit [t.Valid] in
lemma zM2 {P:D.script.R} (h:Plain D.n W.pool P):warp (t.act P) y=y :=
 warp_eq λr=>((p.fresh_Y r).sub hpFst) h.rat h.pure h.onPort
lemma endpoint (hm:t.Calibrated m) {swt:Switch D.arena M}
  {σ w} {X:D.script.R} (h:Endpoint W J l swt σ w X)
  {G} (hG:G=perm D l σ*l.shift (λm => -(∑ i,swt.β i m•w i))):
  dist (unwarp (t.act X) (clip y (-C0) C0)) (warp (t.act (Op.gate G)) (clip y (-C0) C0))
   <= fog u+1/u.P^(8*A):=by
 let T:=W.B9 J l (swt.β none) (w none)
 let g:=l.shift (λm=>swt.β none m•w none)
 have tg:=t.kY g⁻¹
 have tt:t.Turn T:=t.eR (W.zGQ ..)
 obtain ⟨P,Q,a,b,e⟩:=h.approx
 have gi:l.shift (λm => -(swt.β none m•w none))=g⁻¹ :=
  l.shift_neg (λm=>swt.β none m•w none)
 rw [gi,AK X, <- Op.gate_mul, <- hG] at e
 have tp:=t.oY a
 have tq:=t.oY b
 have tx:=t.eR h.eligible
 have tk:=tp.mul (tg.mul tt)
 rw [← dist_warp (t.act X),warp_unwarp, <- tx.warp_mul (t.kY G)]
 have c:InCap (-C0 + -r0) C0 (clip y (-C0) C0) :=
  (inCap_clip y (by norm_num [C0]: -C0<=C0)).mono (by norm_num [C0,r0]) AY
 refine (dist_triangle ..).trans (CZ ?_ ((dist_comm ..).trans_le
  ((tx.mul (t.kY G)).near (tk.mul tq) e c)))
 rw [warp_clip,dist_comm]
 refine (dist_clip_le ..).trans ?_
 rw [tk.warp_mul tq,p.zM2 b,tp.warp_mul (tg.mul tt)]
 have le:dist (warp (t.act T) y) (warp (t.act (Op.gate g)) y)<=fog u:=by
  rw [← hm.act]
  exact p.B9 _ (swt.β_bound none) _
 rw [← dist_warp (t.act (Op.gate g⁻¹)), <- tg.warp_mul (t.kY g),
  <- tg.warp_mul tt, <- Op.gate_mul,inv_mul_cancel,Op.gate_one,t.act_one,warp_one,
  <- dist_warp (t.act P),p.zM2 a] at le
 exact le
end Arch.Seed
namespace Activation.Scene
open RankCircuits EC Jets Param Stage Conjectures.Bsd.SeedC03.HeckeWeil.AR
variable[TapeTheory][FlagTheory.{1}]{E:Geo}{u:Param}{d:ActData E u}(c:Scene d)
lemma qzp (x:c.S.State):
  c.S.Exposes c.slot (c.S.rawFlag x) (c.showFlag x):=by
 refine FinSum.exposes_of (λt => ?_) (λt => ?_)
 · rw [c.S.cut_rawFlag];exact c.S.good _
 ·rw[c.S.cut_rawFlag];exact c.cut_show ..
lemma qzn {α:Type} (r:TapeBits->α):
  c.S.Exposes c.slot (c.S.raw.f u r) (c.showFlag (c.S.meter.f u r)):=by
 have e:c.S.raw.f u r=c.S.rawFlag (c.S.meter.f u r):=by
  rw [Meter.f,c.S.read_raw]
  exact (c.S.states.embed.toPush.push_dil _ _).symm
 rw[e];exact c.qzp _
lemma Fq {x:d.script.Br->F c.S.tape.Cut} {X:c.Flag}
  (h:c.S.Transport c.slot x X) (g:d.script.Br->Gate):
  c.S.Transport c.slot (λσ=>warp (c.S.tape.act (Op.gate (g σ))) (x σ))
   (c.P.route g X) :=
 h.warped (d.script.rat_gates g) (λ _=>c.S.tape.act_gate_bijective _)
  (c.P.gates_bijective g)
lemma Oo {f:d.script.Br->ℝ} {C:ℝ} (h:∀ σ,f σ<=C):
  c.slot.val.width/d.script.g * ∑ σ,f σ <= scale c.q*0.1*C:=by
 refine (MX (dci (λσ _=>h σ))
  (HK c.slot.val.width_pos.le d.script.g_pos.le)).trans ?_
 rw [Finset.sum_const,dd6,nsmul_eq_mul,d.script.card_br,
  <- dbd,div_mul_cancel₀ _ d.script.g_pos.ne']
 change (actSlot c.q).width*_<=_
 rw[actSlot_width]
variable{c}{w:Workshop d (scale c.q)}{J:ArchKit d.arena}{y:F c.S.tape.Cut}{Y:c.Flag}(p:Arch.Seed c.S.tape c.S.raw J w c.l y)(h:c.S.Exposes c.slot y Y)
include p h
lemma correlation:
  (actSlot c.q).width<=Conjectures.Bsd.SeedC03.HeckeWeil.AR.pair (clip Y (-C0) C0) (c.showFlag (c.S.meter.f u c.l.y)):=by
 rw [(h.clip ..).pairwise (c.qzn _)]
 exact le_mul_of_one_le_right (actSlot c.q).width_pos.le p.correlation
set_option maxRecDepth 4096 in
lemma pulse [PriceTheory] (T:c.Tensor):c.Pulse Y where
 size_sq:=by
  rw [← pair_self,h.pairwise h,pair_self]
  change (actSlot c.q).width*_<=_
  rw [actSlot_width]
  have:=size_nonneg y
  have:=p.size_Y
  (have sq:=scale_pos c.q;have h:size y^2<=4:=(by nlinarith only [size_nonneg y,p.size_Y]);linarith only [MX h sq.le,sq])
 fixed g hg:=by
  have e (σ):warp (c.S.tape.act (Op.gate (g σ))) y=y :=
   warp_eq λt=>(p.recipe_Y t).zDj (c.S.calibrated T.tensor)
    (hg σ) (Finset.disjoint_coe.mpr c.l.disj)
  have hh:=c.Fq h g
  simp only [e] at hh
  exact hh.unique h
 ortho hx:=by
  refine Uncolored.flag (I:=c.l.y.bits) (λt => ?_) (.ch hx)
  rw [h.shows]
  exact zKV T c.l.disj (p.recipe_Y t)
 absorb v a:=by
  have k:=h.cadd (c.qzn (c.tag v ∘ c.l.mark))
  let g (σ):=c.l.shift (a σ ∘ c.tag v)
  refine ((c.Fq k g).dist_sq_eq k).trans_le ?_
  refine (c.Oo (C:=(Arch.fog u)^2) (λσ => ?_)).trans (by (have sq:=scale_pos c.q;have hl:=u.L_pos;rw [Arch.fog,div_pow,one_pow,pow_two (u.L^(1/10:ℝ)), <- Real.rpow_add hl,show (1/10:ℝ)+1/10=0.2 by norm_num];field_simp;norm_num))
  rw [← (c.S.calibrated T.tensor).act]
  exact pow_le_pow_left₀ dist_nonneg
   (p.absorb (c.tag v) (c.balanced v) (a σ)) _
end Activation.Scene
section
open RankCircuits EC Jets Param Stage Conjectures.Bsd.SeedC03.HeckeWeil.AR MeasureTheory
variable[TapeTheory][FlagTheory.{1}]
namespace FinSum.Exposes
variable {D:Script} {S:FinSum D} {s:S.menu}
 {x:F S.tape.Cut} {X:F (S.slot s).obj.Cut}
lemma simple (h:S.Exposes s x X) (k:Simple x):Simple X:=by
 unfold Simple
 rw [show cut X=_ from funext h.shows]
 exact(k.image (S.view s)).subset (by rintro _ ⟨r,rfl⟩;exact⟨_,⟨r,rfl⟩,rfl⟩)
lemma cap (h:S.Exposes s x X) {a b:ℝ} (hab:a<=b) (k:InCap a b x):InCap a b X:=by
 have e:X=Conjectures.Bsd.SeedC03.HeckeWeil.AR.clip X a b :=
  h.unique (by have g:=h.clip a b;rw [k.clip_eq] at g;exact g)
 rw [e]
 exact inCap_clip X hab
end FinSum.Exposes
namespace Activation.Scene
variable{E:Geo}{u:Param}{d:ActData E u}{c:Scene d}
lemma qgO {x} (hx:c.S.Fine x):
  c.critical.balance (c.S.view c.slot x)<=c.critical.mass+c.S.tape.ht x:=by
 have h:=c.S.valid_nil.price hx c.slot
 rw [c.S.tape.deg_nil,mul_neg] at h
 change -((actSlot c.q).nu*_)<=c.critical.price _ at h
 rw [WC.Bundle.balance,dcT]
 exact CZ AY ((neg_le.mp h).trans
  (mul_le_of_le_one_left hx.small.ht_nonneg ((actSlot_nu_bounds c.q).2.trans (by norm_num))))
lemma zF2 {x:F c.S.tape.Cut} {X:c.Flag}
  (h:c.S.Exposes c.slot x X)
  (k:Simple x) (b:InCap (-C0) C0 x) (hx:∀ r,c.S.Fine (cut x r)):
  tally c.critical.balance X (-C0) C0<=(C0 - -C0)*c.critical.mass +
   spread c.S.tape.ht x:=by
 rw [k.spread_eq c.S.tape.ht_bot b,c.S.tape.ht_top,mul_zero,zero_add,
  <- tally_const x _ (by norm_num [C0])]
 unfold tally
 rw [← integral_add (k.integrableOn λ _=>c.critical.mass) (k.integrableOn _)]
 refine integral_mono ((h.simple k).integrableOn _) (k.integrableOn λx=>c.critical.mass+c.S.tape.ht x) ?_
 intro r
 dsimp only
 rw [h.shows]
 exact qgO (hx r)
lemma qzo (c:Scene d) (w:Workshop d (scale c.q)) (N:ℕ) [NeZero N]:
   c.S.Exposes c.slot (w.offset c.S.tape N) (c.offset w N):=by
 refine FinSum.exposes_of (λt => ?_) (λt => ?_)
 · rw [Workshop.offset,Tape.cut_offset, <- Obj.Hom.map_top]
   exact c.S.good_top.map (Op.rat_blocks ..)
 · rw [c.cut_offset,Workshop.offset,Tape.cut_offset, <- Obj.Hom.map_top,
    <- Obj.Hom.map_top,c.S.tie.view_map _ c.S.good_top (Op.rat_blocks ..),c.S.view_top]
set_option maxRecDepth 4096 in
lemma mount [PriceTheory] {w:Workshop d (scale c.q)} {J:ArchKit d.arena}
   {N:ℕ} [NeZero N] {y z:F c.S.tape.Cut}
   (p:Arch.Prepared c.S.tape c.S.raw J w c.l N y z)
   (T:c.Tensor) (low:c.critical.mass <= scale c.q*u.L^4)
   (ends:∀ Y,c.S.Exposes c.slot (clip y (-C0) C0) Y->c.JY w J Y)
   (path:∀ X,c.S.Exposes c.slot p.Z3 X->c.KY w J X):
   ∃ Y Z,c.Primer w J N Y Z:=by
 obtain ⟨Y,h⟩:=FinSum.exists_exposes c.slot (λr=>(p.recipe_Y r).fine.good)
 obtain ⟨I,dI,g⟩:=p.zov
 obtain ⟨Z,k⟩:=FinSum.exists_exposes c.slot (λr=>(g r).fine.good)
 refine ⟨Y,Z,pulse p.toSeed h T,correlation p.toSeed h,ends _ (h.clip ..), ?_,
   k.simple p.DX,k.cap (by norm_num [C0]) p.AM, ?_, ?_,⟨I,dI,?_⟩, ?_,
   path _ (k.cadd (c.qzo w N))⟩
 · rw [k.dist_sq_eq (h.clip ..)]
   exact (c.Oo (λ _=>pow_le_pow_left₀ dist_nonneg p.qor 2)).trans
    (by (have hl:=u.L_pos;have sq:=scale_pos c.q;have e:1/u.L<=Arch.fog u:=one_div_le_one_div_of_le (by positivity) ((Real.rpow_le_rpow_of_exponent_le u.L0 (show (1/10:ℝ)<=1 by norm_num)).trans_eq (Real.rpow_one _));have b:Arch.fog u<=1:=(by unfold Arch.fog;exact (div_le_one (by positivity)).mpr (Real.one_le_rpow u.L0 (by norm_num)));have a:(1/u.L+Arch.fog u)^2<=4*Arch.fog u:=(by have h:0<=1/u.L:=(by positivity);nlinarith only [h,e,b]);rw [←mul_one_div (scale c.q), <-show Arch.fog u=1/u.L^(0.1:ℝ) by rw [Arch.fog,show (1/10:ℝ)=0.1 by norm_num]];linarith only [MX a sq.le,TZ sq.le ((by positivity:0<=1/u.L).trans e)]))
 · intro r
   rw [k.shows]
   exact .view (g r).fine
 · intro r
   rw [k.shows]
   intro _ a b e
   exact c.S.tie.stable_view_bop _ (k.good 1 r) a λσ =>
    p.qDt _ (a σ) (b σ) (e σ)
 · intro r
   rw [k.shows]
   exact zKV T dI (g r)
 · exact (zF2 k p.DX p.AM (λr=>(g r).fine)).trans
    (by (have sq:=scale_pos c.q;have a:=(u.coefLN (a:=4) (b:=5) (c:=2*C0+1) (by decide) (by norm_num[C0])).trans (u.LpowX (by norm_num));linarith only[MX low (by norm_num[C0]:0<=C0 - -C0),MX a sq.le,p.qHn (c.S.calibrated T.tensor)]))
end Activation.Scene
end
end RFS
end
end OAI.NumberTheory
end
noncomputable section
open OAI.NumberTheory.EllipticRank.Forge(qh3 qh4 qh5 qh6)
open OAI.NumberTheory.RankCircuits renaming NSA.Pin21.prev-> pR
namespace OAI.NumberTheory
namespace RankCircuits.NSA.Pin21
open ShelfModel Transfer Transfer.Prog
universe u w
variable{Γ:Type u}{C:Context Γ}
lemma qkI{j:Type w}{P:j->Prop}{p:Prop}{h:p}{e:Env j}{s:Γ->j}(r:Model C e s)(u:∀t,P<|s t):Model C (assumeProof j P p e h) (λt=>⟨s t,u t⟩):=⟨λg=>models_assumeProof _ _ _ _ _ _ _<|r.get g⟩
abbrev cG(C:Context Γ)(p:Prop) (d:Claim C p:=by
   constructor
   repeat' first
     | apply here | apply hereD | apply vI | apply vJ
     | (solve | repeat' first | apply here | apply hereD | apply F4 | rfl)
     | apply v3 | apply vM | apply v0 | apply qkI
     | (intro t;letI:=t.2;infer_instance)
     | apply vC | apply vL | apply mapV | apply mapV₂ | apply finiteAt | apply truthAt
     | apply W4 | apply eqV | apply andV | apply orV
     | apply iffV | apply negV | apply impV | apply factV | apply inhabitedV
     | apply everyV | apply someV
     | (intro;apply laterV)
     | (dsimp +instances only[im,Sigma.casesOn];rfl) | rfl
   all_goals try (solve | exact vI | exact vJ | exact pR here | exact pR vI | exact pR vJ | exact pR qh3 | exact pR qh4 | exact pR qh5)
   all_goals try rfl):=d
end RankCircuits.NSA.Pin21
end OAI.NumberTheory
end
