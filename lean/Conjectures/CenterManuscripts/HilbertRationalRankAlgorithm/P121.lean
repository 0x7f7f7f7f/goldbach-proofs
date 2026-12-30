import Conjectures.CenterManuscripts.HilbertRationalRankAlgorithm.P117
import Conjectures.CenterManuscripts.HilbertRationalRankAlgorithm.P120
/- SPDX-License-Identifier: Apache-2.0
Modified for this proof from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2,
CGandGameEngineLearner/goldbach-proofs@e1d01966a06688ad52742408695dc1c57c922722
and cadamcat/tate-shafarevich-finiteness-lean4@7f684fc5d47bc2c0db67b59a84d9485c237994bf.
https://www.apache.org/licenses/LICENSE-2.0 -/
noncomputable section
open OAI.NumberTheory.RankCircuits renaming NSA.Rep-> XB,NSA.fixed-> ND
namespace OAI.NumberTheory
section
open RankCircuits.NSA Pin21
namespace RFS.Jets
open RankCircuits.NSA.Pin21 RankCircuits EC NSA Pas Growth Classical
section
variable {A B:Obj.{0}} [HIdx A] [HIdx B] {p:HP A B} {K:Type} [Field K]
 [NumberField K] {n:(ND ℕ)}
lemma Plain.one:Plain n p (1:Op A K Gate):=
 ⟨OnPort.one,Op.pure_one,Op.rat_one,isUnit_one⟩
lemma Plain.mul [Fits A n] {X Y:Op A K Gate} (h:Plain n p X) (k:Plain n p Y):
  Plain n p (X*Y):=
 ⟨h.onPort.mul k.onPort,h.pure.mul k.pure,h.rat.mul k.rat,h.unit.mul k.unit⟩
end
namespace Workshop
variable {E:Geo}{u:Param}{M:Type}{D:ActData E u}{s:ℝ}
 (W:Workshop D s) (J:ArchKit D.arena)
 (l:Layout u M) (S:Switch D.arena M) (c:Caliber E u)
def drag(i:u.Index)(t:u.Γ):D.script.R:=
 W.term l S i (D.arena.iso t) none*Op.gate (l.shift (λ m=> -(S.β i m•t)))
lemma zx1(i P a f):Commute (Op.gate (l.shift f)) (W.term l S i P a):=
 let h:=W.zxR l S i f
 ((LJ h).mul_right ((W.bH ..).commute _).symm).mul_right h
private lemma qbO(i:Fin u.cap)(t:u.Γ){n:ℕ}(hj:Dyad n)
  (x y:Coord (u.lvl (some i)) n)
  (he:(S.Q1 (some i)).stem (D.arena.iso t) n x y≠0):
  S.gates l (some i) y.1=S.gates l (some i) x.1*l.shift (λ m=>S.β (some i) m•t):=by
 have hc:=(S.xH (some i) t).stem_copy hj
 have grid:=Packet.center_grid (H:=(S.Q1 (some i)).packet hj) (D.arena.iso t) x y
 split at grid
 next hok=>
  rw[← hok,Switch.gates,gates,gates, <- l.shift_add]
  refine HY _ (funext λ m=> ?_)
  let w:Grid u.D:=x.1
  let k:=S.β (some i) m
  change k•D.arena.iso.symm (w+D.arena.iso t) =
   k•D.arena.iso.symm w+k•t
  rw[map_add,AddEquiv.symm_apply_apply,smul_add]
 exact(he (Subtype.ext ((hc x y).trans grid))).elim
lemma qvU(i:Fin u.cap)(t:u.Γ):
  W.drag l S (some i) t=W.raw S (some i) (D.arena.iso t) none:=by
 let f:=λ m=>S.β (some i) m•t
 rw[drag, <- JL,W.zKz l S (some i) (W.bH ..) (l.shift f),
  AK, <- Op.gate_mul, <- l.shift_add,show (λ m=> -_) = -f from rfl,add_neg_cancel,l.shift_zero,Op.gate_one,XU]
 intro x y g he
 rw[W.OP S (some i) (S.xH _ _),IG he] at he
 revert he
 refine (askSt (adB1 (adB1 (adB1 (adB1 (adB1 start D.n) D.S) (station W (some i))) x) y) _).use ?_
 intro w he
 exact qbO l S i t (upDySpec ((w.1.1.1.1.2:ℝ)*u.jScale s (some i))).2.1
  (w.1.1.2.get w.1.2) (w.1.1.2.get w.2) he
private lemma zx0(f:u.Index->M->u.Γ):
   (Op.gate (l.shift (λ m=> -(∑ i,f i m))):D.script.R) =
     run (wheel u) (λ i=>Op.gate (l.shift (λ m=> -(f i m)))):=by
 have h:(wheel u).toFinset=Finset.univ:=by ext i;cases i <;> simp [wheel]
 rw[← h]
 clear h
 have nd:=yR u
 generalize wheel u=L at nd ⊢
 induction L with
 | nil=>simp;change Op.gate (l.shift 0)=_;simp
 | cons i L ih=>
   rw[List.nodup_cons] at nd
   rw[List.toFinset_cons,pD,← ih nd.2, <- Op.gate_mul, <- l.shift_add]
   refine HY (Op.gate ∘ l.shift) (funext λ m=> ?_)
   rw[Finset.sum_insert (by simpa using nd.1),neg_add];rfl
lemma qAG(σ)(t:u.Index->u.Γ):
  W.ride l S σ (λ i=>D.arena.iso (t i)) (λ _=>none) *
   Op.gate (perm D l σ) *
   Op.gate (l.shift (λ m=> -(∑ i,S.β i m•t i))) =
    run (wheel u) (λ i=>W.drag l S i (t i)):=by
 unfold ride drag
 rw[AK _ (Op.gate ((perm D l σ)⁻¹)), <- Op.gate_mul,inv_mul_cancel,Op.gate_one,XU,
  zx0 (f:=λ i m=>S.β i m•t i),Zm (yR u)]
 · rfl
 exact λ _ _ _=>W.zx1 ..
private abbrev FOp(D:ActData E u)(s:ℝ):=
 HMatrix (Station u D.n s none) (Station u D.n s none) D.K
private def FM(c:ℝ)(B:FOp D s):Prop:=
 (by refine Pin21.pred (adB1 (adB1 start D.toSpectator.2) B) ?_;exact(λ ρ=>Margin (λ x y=>x.1=y.1) (Nat.cast (upDy (Nat.cast ρ.1.2*Param.jScale u s none))*c) ρ.2))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 480000 in
private lemma qCf{c B}(hb:FM (D:=D) (s:=s) c B):
  Plain D.n W.pool (mount D.script (W.station none) B) ∧
   W.turn l S none (mount D.script (W.station none) B) =
    mount D.script (W.station none) B:=by
 have hc:(Grow 2 (((u.j D.n s none:(ND ℝ))*std c)) ((D.n:(ND ℝ)))):=by simpa only [XU] using (W.js none).bdd.mul (trop_std c).1
 have hp:Plain D.n (W.station none) (mount D.script (W.station none) B):=by
  refine qXM (D:=D) (p:=W.station none) (B:=B) ?_ ?_ hc
  · (revert hb;refine (askSt (adB1 (adB1 start D.n) B) _).use ?_;rintro ⟨⟨_,cap0⟩,B⟩ hb);exact hb.tag
  · (revert hb;refine (askSt (adB1 (adB1 start D.n) B) _).use ?_;rintro ⟨⟨_,cap0⟩,B⟩ hb);exact qGj B hb.unit
 refine ⟨⟨hp.onPort.larger,hp.pure,hp.rat,hp.unit⟩,
  W.zKt l S none c9 (λ x y _ h=> ?_)⟩
 rw[IG h] at h
 (revert h;revert hb;refine (askSt (adB1 (adB1 (adB1 (adB1 (adB1 (adB1 start D.n) B) D.S) (W.station none)) x) y) _).use ?_;rintro ⟨⟨⟨⟨⟨⟨_,n⟩,B⟩,U⟩,st⟩,x⟩,y⟩ hb h)
 obtain ⟨_,_,e⟩:=hb;exact e _ _ h
private def os(t:u.Γ):FOp D s:=
 (by refine(imB1 (adB1 start D.toSpectator.2) _).pick ?_;exact(λ ρ=>J.tor (Param.lvl u none) (upDy (Nat.cast ρ.2*Param.jScale u s none)) t))
private lemma qci{d j k:ℕ} [NeZero d] {K:Type} [Field K]
  {M L Y R:Block d j K} (hd:k ∣ j)
  (hk:(M - L*Y*R).rank<=j/k*d^2):
  ∀ ft:Fintype (Coord d j),letI:=ft;(M - L*Y*R).rank*k<=Fintype.card (Coord d j):=by
 have h:(M - L*Y*R).rank*k<=Fintype.card (Coord d j):=by
  refine (Nat.mul_le_mul_right k hk).trans ?_
  rw[mul_right_comm,Nat.div_mul_cancel hd,card_coord]
 let orig:Fintype (Coord d j):=inferInstance
 let P (e:Fintype (Coord d j)):Prop:=
  letI:=e
  (M - L*Y*R).rank*k<=Fintype.card (Coord d j)
 intro ft
 exact Eq.mp (HY P (HV orig ft)) h
open NSA.ShelfModel NSA.Transfer NSA.Tiny
open NSA.Transfer.Prog in
private lemma qdX{Γ:Type*}{F:Γ->Prop}{e:Env Γ}
 {j:ShelfModel.Stage} {s:Sample->Γ} (hs:Models j e s) (h:∀ i,F (s i)):
 readProp Γ F e:=(tr_readProp _ _ _ _ hs).mpr (.of_forall h)
set_option maxHeartbeats 420000 in
private lemma qdV{A:Obj.{0}} [HIdx A] {K:Type} [Field K]
  {r:ShelfModel.Stage} {U:Sample->Type} {ft:∀ i,Fintype (U i)}
  {M L Y R:HMatrix A A K} {m l y q:∀ i,Matrix (U i) (U i) K}
  (hu:XB r A U) (hf:XB r (idxFin (I:=A)) ft)
  (hm:XB r M m) (hl:XB r L l) (hy:XB r Y y) (hq:XB r R q)
  (h:∀ i,letI:=ft i;(m i - l i*y i*q i).rank*wA u<=Fintype.card (U i)):
  short u (M-L*Y*R):=by
 have a:XB r (L*Y) (λ i=>letI:=ft i;l i*y i):=by exact zr (zm (zm (zm (zm (zm (zm zk hu) hu) hu) hf) hl) hy)
 have b:XB r (L*Y*R) (λ i=>letI:=ft i;l i*y i*q i):=by exact zr (zm (zm (zm (zm (zm (zm zk hu) hu) hu) hf) a) hq)
 have g:XB r (M-L*Y*R) (λ i=>letI:=ft i;m i - l i*y i*q i):=by exact zr (zm (zm (zm (zm zk hu) hu) hm) b)
 unfold short Pin21.pred
 refine qdX (j:=r) (s:=λ i=>⟨⟨⟨(),U i⟩,ft i⟩,(by letI:=ft i;exact m i - l i*y i*q i)⟩) ?_ ?_
 · exact zm (zm (zm zk hu) hf) g
 ·exact h
include W in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 480000 in
private lemma qzH(t:u.Γ):
  ∃ cost, ∃ L R:FOp D s,FM cost L/\FM cost R ∧
   short u (vQ (S.Q1 none) (D.arena.iso t) (u.j D.n s none) -
    L*os (c.arch D.arena) t*R):=by
 obtain ⟨cost,h⟩:=(S.Q1 none).endpoint c t (wA u)
 refine ⟨cost,?_⟩
 have hd:=zd3 (W.js none) u
 let d:=u.lvl none
 obtain ⟨j,x,hx⟩:=(adB1 (adB1 start D.n) (idxFin (I:=Station u D.n s none))).ok
 let J:=λ i:Sample=>upDy (((x i).1.2:ℝ)*u.jScale s none)
 have hj:XB j (u.j D.n s none) J:=by exact zr (zm zk hx.1.2)
 rw[internal_dvd] at hd
 obtain ⟨r,_,hr⟩:=reindex_of_eventually
  ((rep_truth (Lift.rep_map₂ (· ∣ ·) (rep_std j (wA u)) hj)).mp hd)
 have hs:XB r.stage (Station u D.n s none) (λ i=>Coord d (J (r i))):=
  rep_prod (rep_std _ (Grid d)) (rep_hfin (hj.reidx r))
 have hb:=repMatrix D.K hs hs
 choose l q hl hq e using λ i=>h (J (r i)) (upDySpec _).2.1 (hr i)
 obtain ⟨L,hL⟩:=hb.exists_represented l
 obtain ⟨R,hR⟩:=hb.exists_represented q
 have hn:=hx.1.2.reidx r
 have h₁:FM (D:=D) (s:=s) cost L:=by
  unfold FM Pin21.pred
  refine qdX (j:=r.stage) (s:=λ i=>⟨⟨(),(x (r i)).1.2⟩,l i⟩) ?_ ?_
  · exact zm (zm zk hn) hL
  · exact hl
 have h₂:FM (D:=D) (s:=s) cost R:=by
  unfold FM Pin21.pred
  refine qdX (j:=r.stage) (s:=λ i=>⟨⟨(),(x (r i)).1.2⟩,q i⟩) ?_ ?_
  · exact zm (zm zk hn) hR
  · exact hq
 have hm:XB r.stage (vQ (S.Q1 none) (D.arena.iso t) (u.j D.n s none))
   (λ i=>(S.Q1 none).stem (D.arena.iso t) (J (r i))):=by exact zr (zm zk (hj.reidx r))
 have hy:XB r.stage (os (s:=s) (c.arch D.arena) t)
   (λ i=>(c.arch D.arena).tor d (J (r i)) t):=by unfold os Image.pick;exact zr (zm zk hn)
 refine ⟨L,R,h₁,h₂,?_⟩
 exact qdV (u:=u) hs (hx.2.reidx r) hm hL hy hR
  (λ i=>qci (hr i) (e i) ((x (r i)).2))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 480000 in
lemma qxz(t:u.Γ):
  ∃ P Q,Plain D.n W.pool P/\Plain D.n W.pool Q ∧
   Low D.n (tiny u)
    (W.term l S none (D.arena.iso t) none -
     P*W.B9 (c.arch D.arena) l (S.β none) t*Q):=by
 obtain ⟨cost,L,R,hL,hR,h⟩:=qzH W S c t
 obtain ⟨sl,tl⟩:=qCf W l S hL
 obtain ⟨sr,tr⟩:=qCf W l S hR
 refine ⟨_,_,sl,sr,?_⟩
 rw[← tl, <- tr, <- W.zKA _ l S t, <- JL, <- map_mul, <- map_mul, <- map_sub]
 have rf:=(W.qCQ (c.arch D.arena) t).good.rat
 have hp:=S.xH none t
 have r:=(W.IK S none hp none).sub ((sl.rat.mul rf).mul sr.rat)
 rw[show (W.RT (c.arch D.arena) t).raw =
  mount D.script (W.station none) (os (c.arch D.arena) t) by
   rw[I6];change Op.inflate _ (ArchKit.torOp ..)=_
   refine HY (Op.inflate _) ?_
   (refine (askSt (adB1 start D.n) _).use ?_;rintro ⟨_,cap0⟩);rfl,
  W.OP S none hp,← map_mul,← map_mul,← map_sub] at r ⊢
 exact W.zKv l S none h r
lemma endpoint(σ:D.script.Br)(t:u.Index->u.Γ):
  Endpoint W (c.arch D.arena) l S σ t
   (W.ride l S σ (λ i=>D.arena.iso (t i)) (λ _=>none)):=by
 have hp x:=S.xH x (t x)
 refine ⟨W.eligible l S hp _ _,W.onPool l S hp _, ?_⟩
 obtain ⟨P,Q,pl,pr,h⟩:=W.qxz l S c (t none)
 let f i:=W.drag l S i (t i)
 let R:=run ((List.finRange u.cap).map some) f
 have r:Plain D.n W.pool R:=by
  unfold R run
  rw[List.map_map]
  apply s9 Plain.one Plain.mul
  intro i
  rw[db9]
  unfold f
  rw[qvU]
  have hi:=hp (some i)
  exact ⟨(W.Il S _ hi).larger,W.bH ..,
   W.IK S _ hi _,W.zmq S _ _ hi⟩
 refine ⟨P,Q*R,pl,pr.mul r,?_⟩
 rw[qAG,wheel,pD,drag, <- (W.zx1 ..).eq,
  (pl.pure.commute _).left_comm, <- AK _ Q,AK _ _ Q, <- sub_mul, <- mul_sub]
 exact(h.mul_left (Op.rat_gate _)).mul_right r.rat
end RFS.Jets.Workshop
end
end OAI.NumberTheory
end
noncomputable section
open OAI.NumberTheory.RankCircuits renaming NSA.Pin21.adB1-> aB,NSA.Pin21.start-> pS,NSA.Rep-> rR,NSA.fixed-> nF
namespace OAI.NumberTheory
section
open RankCircuits.NSA Pin21
namespace RFS
namespace Jets.Workshop
open RankCircuits
section
open NSA Pas Growth
section
variable{E:EC.Geo}{u:Param}{D:ActData E u}{s:ℝ}
 (W:Workshop D s)
def zxN(D:ActData E u)(s:ℝ):
  HMatrix (Probe u D.n s) (Probe u D.n s) D.K:=
 (by refine(imB1 (aB pS D.n) _).pick ?_;exact(λR=>translate (D.arena.p.val:D.K) (nE u R.2 s)))
def shift:D.script.R:=
 mount D.script W.probe (zxN D s)
include W in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 420000 in
lemma decay(t:(nF ℕ))(ht:band D.n s<=t):
   (by refine Pin21.pred (aB (aB pS (qLog D.n D.arena.p (10*s*u.P))) t) ?_;exact λρ=>((D.arena.p.val:ℝ)⁻¹)^ρ.2<=Real.exp (-ρ.1.2)):=by
 have l:=W.pos;have r:0<(D.n:(nF ℝ)):=Op.cast_pos D.large
 have j:qLog D.n D.arena.p (10*s*u.P)/D.n<std (20*s*u.P):=by
   have h:=((qLog_hasSt D.large D.arena.p (10*s*u.P)).lt (M3 (20*s*u.P))).mp
    (by nlinarith[PU l u.P_pos])
   exact lt_of_not_ge (λhe=>h (.of_le he))
 rw[deC r] at j
 (revert j ht;refine(askSt (aB (aB (aB pS (qLog D.n D.arena.p (10*s*u.P))) D.n) t) _).use ?_;rintro⟨⟨_,n⟩,t⟩ ht j)
 dsimp only at ht j ⊢;have k:20*s*(n:ℝ)<=(t:ℝ):=by simpa using(Nat.ceil_le.mp ht)
 have v:=D.arena.p.property.pos
 rw[Real.exp_neg,inv_pow,<-Real.exp_log (show 0<(D.arena.p.val:ℝ)^t by positivity),
   Real.log_pow]
 apply inv_anti₀ (Real.exp_pos _);rw[Real.exp_le_exp]
 refine le_trans j.le (le_trans (le_of_eq ?_) (mul_le_mul k D.arena.p_large u.P_pos.le
   (db5 _)))
 ring
set_option maxRecDepth 8192 in
set_option maxHeartbeats 380000 in
lemma zxU:W.shift.Good D.n:=by
 let c:=Real.log (D.arena.p.val*2)
 have h:1<=D.arena.p.val*(2:ℝ):=by
   have:1<(D.arena.p.val:ℝ):=by exact_mod_cast D.arena.p.property.one_lt
   linarith
 refine(W.gauge.good_of W.shift (c:=c) (Real.log_nonneg h) ?_ ?_ c9).1
 · change Op.Bdd (mount D.script W.probe _) (std c*u.k D.n s)
   rw[I6,Op.inflate_bdd]
   (refine(askSt (aB pS D.n) _).use ?_;rintro⟨_,n⟩)
   intro i j g v
   classical
   dsimp only
   erw [Matrix.map_apply,MonoidAlgebra.coeff_single,Finsupp.single_apply]
   split
   · refine(translate_arch v _ i j).trans (le_of_eq ?_)
     rw[WU c,Real.exp_nat_mul];unfold c;rw[Real.exp_log (one_pos.trans_le h)]
   ·simp[Real.exp_nonneg]
 · rw[shift,I6,Op.inflate_integral]
   (refine(askSt (aB pS D.n) _).use ?_;intro _)
   intro i j g
   classical
   dsimp only
   erw [Matrix.map_apply,MonoidAlgebra.coeff_single,Finsupp.single_apply]
   split
   ·exact translate_integral (isIntegral_natCast _) i j
   ·exact isIntegral_zero
variable(v:FinEmb D.K D.arena.p)
lemma qfU{S K:Type}[Field K]{p:Nat.Primes}(w:FinEmb K p)[f:Fintype S][d:DecidableEq S](M:Matrix S S K)(h:IsUnit M/\LocalBoth w M):
  ∀f':Fintype S, ∀d':DecidableEq S,letI:=f';letI:=d';IsUnit M/\LocalBoth w M:=by
 intro f' d';cases HV f f';cases HV d d';exact h
lemma zxZ:o5 v W.shift:=by
 apply qXO
 (refine(askSt (aB pS D.n) _).use ?_;rintro⟨_,n⟩)
 refine qfU v (translate (D.arena.p.val:D.K) (nE u n s)) ?_
 refine⟨translate_unit ..,λi j=>finEmb_norm_le_one v
  ⟨_,translate_integral (isIntegral_natCast _) i j⟩, ?_⟩
 intro i j
 have e(x:D.K) (k):Ring.inverse (translate x k)=translate (-x) k:=by
  apply(translate_unit x k).mul_left_cancel;rw[Ring.mul_inverse_cancel _ (translate_unit ..),translate_inverse]
 rw[e];exact finEmb_norm_le_one v ⟨_,translate_integral (isIntegral_natCast _).neg i j⟩
include W in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 380000 in
lemma qvj{X:D.script.R}
   (h:∀i j g,X.coeff i j g≠0->∃t:(nF ℕ),band D.n s<=t ∧
    Op.vn v (X.coeff i j g)<=(by refine(imB1 (aB pS t) _).pick ?_;exact(λR=>((D.arena.p.val:ℝ)⁻¹)^R.2))):
   X.DivAt D.n v (10*s*u.P):=by
 refine Op.divAt_iff.mpr (λi j g=> ?_)
 by_cases hz:X.coeff i j g=0
 · rw[hz]
   (refine(askSt (aB pS (qLog D.n D.arena.p (10*s*u.P))) _).use ?_;rintro⟨_,n⟩)
   simp[Real.exp_nonneg]
 obtain⟨t,r,k⟩:=h i j g hz;have l:=W.decay t r
 (revert k l;refine(askSt (aB (aB (aB (aB (aB (aB (aB pS (qLog D.n D.arena.p (10*s*u.P))) t) D.S) X) i) j) g) _).use ?_;rintro _ k l)
 exact k.trans l
private def qYv(D:ActData E u)(s:ℝ):
  HMatrix (Probe u D.n s) (Probe u D.n s) D.K:=
 (by refine(imB1 (aB pS D.n) _).pick ?_;exact(λR=>Matrix.of λi j=>if i.val<=j.val + ⌈20*s*R.2⌉₊ then translate (D.arena.p.val:D.K) (nE u R.2 s) i j else 0))
lemma qgr{k:ℕ}(b:ℕ)(i j:Fin k)
   (h:(translate (D.arena.p.val:D.K) k-Matrix.of λx y=>
    if x.val<=y.val+b then translate (D.arena.p.val:D.K) k x y else 0) i j≠0):
   ∃t,b<=t /\ ‖v ((translate (D.arena.p.val:D.K) k-Matrix.of λx y=>
    if x.val<=y.val+b then translate (D.arena.p.val:D.K) k x y else 0) i j)‖ ≤
    ((D.arena.p.val:ℝ)⁻¹)^t:=by
 simp only[Matrix.sub_apply,Matrix.of_apply] at h ⊢
 split_ifs at h ⊢
 ·exact(h (sub_self _)).elim
 · rw[sub_zero]
   exact⟨i.val-j.val,by omega,translate_small v i j⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 380000 in
lemma zxX:
  (W.shift-mount D.script W.probe (qYv D s)).DivAt D.n v (10*s*u.P):=by
 rw[shift,<-map_sub];refine W.qvj v (λi j g h=> ?_);have k:=IG h;rw[k] at h ⊢
 generalize W.probe i=a,W.probe j=b at *
 (revert h;refine(askSt (aB (aB (aB pS D.n) a) b) _).use ?_;rintro⟨⟨⟨_,n⟩,a⟩,b⟩ h)
 dsimp only at h ⊢;norm_num only[Nat.cast_ofNat] at h ⊢;exact qgr (D:=D) v ⌈20*s*(n:ℝ)⌉₊ a b h
set_option maxRecDepth 8192 in
set_option maxHeartbeats 380000 in
lemma zx2:Translate W v W.shift:=by
 have j:W.shift.Pure:=c9;obtain⟨s,k⟩:=W.zxZ v
 refine⟨⟨⟨_,rfl⟩,j,W.zxU.rat,s⟩,j.inverse,k,_,?_,c9,
   W.zxX v,λx y g h=> ?_⟩
 · have l:=(W.zxX v).integralAt (TZ
    (TZ (by norm_num) W.pos.le) u.P_pos.le)
   exact⟨c9.supp,by simpa using k.1.integral.sub l⟩
 · rw[IG h] at h
   generalize W.probe x=a,W.probe y=b at h ⊢
   (revert h;refine(askSt (aB (aB (aB pS D.n) a) b) _).use ?_;rintro _ h)
   exact of_not_not (λe=>h (by dsimp only;erw [Matrix.of_apply,BJ e]))
end
section
open EC
variable{E:EC.Geo}{u:Param}{M:Type}{D:ActData E u}{s:ℝ}
 (W:Workshop D s) (l:Layout u M) (S:Switch D.arena M) (i:u.Index)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 420000 in
lemma qT1(x:D.S):
  x∈ Y8 W.probe (band D.n s)↔band D.n s<=hval (W.probe x):=by
 (refine(askSt (aB (aB (aB (aB pS D.n) D.S) W.probe) x) _).use ?_;intro _);rfl
private abbrev bottom:D.script.R:=Op.mask (Y8 W.probe (band D.n s))
lemma qjD{X}(h:Tri W X):
  W.bottom*X*W.bottom=W.bottom*X:=by
 apply Op.ext;intro x y g;rw[bottom,Op.coeff_mul_mask,Op.coeff_mask_mul];simp only[qT1]
 split
 ·rfl
 next hy=>
  split
  next hx=>exact(of_not_not (λh'=>hy (hx.trans (h _ _ _ h')))).symm
  rfl
variable(v:FinEmb D.K D.arena.p)
private structure Aligned (Y Z:D.script.R):Prop where
 left:o5 v Y
 right:o5 v Z
 tri:Tri W Z
 error:(W.bottom*(W.shift*Y-Z*W.shift)).DivAt D.n v (10*s*u.P)
lemma yZ{X}(h:o5 v X)(t:Tri W X)(c:Commute W.shift X):W.Aligned v X X:=
 ⟨h,h,t,by rw[c.eq,sub_self,mul_zero];exact Op.divAt_zero⟩
private lemma expand{R:Type}[Ring R](b V Y Y' Z Z':R)(h:b*Z*b=b*Z):
  b*(V*(Y*Y')-Z*Z'*V) =
   b*(V*Y-Z*V)*Y'+b*Z*(b*(V*Y'-Z'*V)):=by
 rw[<-AK (b*Z),h];simp only[mul_sub,sub_mul,AK]
 abel
lemma Aligned.qj5{W:Workshop D s}{v:FinEmb D.K D.arena.p}{Y Z Y' Z'}(h:W.Aligned v Y Z)(k:W.Aligned v Y' Z'):
  W.Aligned v (Y*Y') (Z*Z'):=by
 refine⟨h.left.mul k.left,h.right.mul k.right,h.tri.mul k.tri, ?_⟩;rw[expand W.bottom W.shift Y Y' Z Z' (W.qjD h.tri)]
 exact(h.error.mul_right k.left.2.1.integral).add (k.error.mul_left
  (((Op.integral_mask _).integralAt v).mul h.right.2.1.integral))
lemma qkb{A B K:Type}[Fintype A][Fintype B][DecidableEq A][DecidableEq B][Field K](T:Matrix B B K)(X Y:Matrix (A×B) (A×B) K)(r q:A×B)(test:K->Prop)(h:let V:=separate (λ _:A=>T);test ((V*X-Y*V) r q)):
  ∀ft:Fintype (A×B),letI:=ft
  let V:Matrix (A×B) (A×B) K:=Port.snd.infM T
  test ((V*X-Y*V) r q):=by
 let j:Fintype (A×B):=inferInstance;intro ft;cases HV j ft;dsimp only;rw[zAx];exact h
set_option maxHeartbeats 480000 in
lemma qeO{e:ℂ ≃+* Cp D.arena.p}(he:∀x:D.K,e x=v x){P Q:Pt}(hp:(S.Q1 i).Site P)(hq:(S.Q1 i).Site Q)(h:E.delta (.fin e) (P-Q)<1):
  ∃a b,W.Aligned v (W.raw S i P a) (W.raw S i Q b):=by
 obtain⟨a,b,ha,hb,h⟩:=(S.Q1 i).p_path he hp hq h;refine⟨a,b,W.Hl hp ha,W.Hl hq hb,W.zmp _ _ _ hq, ?_⟩;rw[shift,W.zjw i,CA,CA,<-map_mul,<-map_mul,<-map_sub];refine W.qvj v (λx y g hne=> ?_);rw[bottom,Op.coeff_mask_mul] at hne ⊢
 split at hne
 case isFalse=>exact(hne rfl).elim
 next hx=>
  rw[SJ hx,IG hne,sI,sI];refine⟨_,(W.qT1 x).mp hx, ?_⟩
  generalize W.station i x=sx
  generalize W.station i y=sy
  generalize W.probe x=px
  generalize W.probe y=py
  refine(askSt (aB (aB (aB (aB (aB (aB pS D.n) (idxFin (I:=MD D s i))) sx) sy) px) py) _).use ?_;rintro⟨⟨⟨⟨⟨⟨_,n⟩,ft⟩,sx⟩,sy⟩,px⟩,py⟩;have hj:Dyad (iB u n s i):=(upDySpec _).2.1;dsimp only
  exact qkb (translate (D.arena.p.val:D.K) (nE u n s))
   ((S.Q1 i).forward P a (iB u n s i) (nE u n s))
   ((S.Q1 i).forward Q b (iB u n s i) (nE u n s)) (sx,px) (sy,py)
   (λt=> ‖v t‖ <= (D.arena.p.val:ℝ)⁻¹^px.val)
   (h _ hj _ _ _) ft
lemma qeP(σ:D.script.Br){P Q:u.Index->Pt}{a b:u.Index->Option (Arc E D.K)}(h:∀i,W.Aligned v (W.raw S i (P i) (a i)) (W.raw S i (Q i) (b i))):
   W.Aligned v (W.ride l S σ P a) (W.ride l S σ Q b):=by
 unfold ride
 induction wheel u with
 | nil=>
   simp only[List.map_nil,List.prod_nil,FU];exact W.yZ v (Pm ..) (Tri.gate _) (qXI _)
 | cons i _ ih=>
   rw[List.map_cons,List.map_cons,List.prod_cons,List.prod_cons,AK,
     AK (W.term l S i (Q i) _)]
   refine Aligned.qj5 ?_ ih;unfold term;refine Aligned.qj5 (Aligned.qj5 ?_ (h i)) ?_
   · exact W.yZ v (W.qI l S i v).inverse (W.Nu l S i)
       (W.zjv ..)
   ·exact W.yZ v (W.qI l S i v) (W.Pu l S i) (W.zju ..)
variable{W l S}{J:ArchKit D.arena}
lemma Routes.bridge(h:W.Routes J l S)(σ:D.script.Br)(t)(ht:S.Hit v σ t):
  Js W J l S (W.hub l S σ) (D.script.emb v σ) σ t:=by
 obtain⟨e,j,k⟩:=ht
 choose a b hab using λi=>W.qeO S i (D.script.emb v σ) j
  (S.uD i σ) (S.xH i (t i)) (k i)
 have r:=W.qeP l S (D.script.emb v σ) σ hab
 exact⟨_,_,_,_,h.endpoint σ t,W.Iw l σ _ (λi=>S.xH i (t i)) _,
  h.close σ _ a (λi=>S.uD i σ),r.left.2,
  h.close σ _ b (λi=>S.xH i (t i)),r.right.2,W.zx2 _,r.error⟩
end
open NSA.ShelfModel NSA.Transfer NSA.Transfer.Prog NSA.Tiny Filter
lemma qhL{A:Obj.{0}}[HIdx A]{K ι:Type}[Field K]{r:ShelfModel.Stage}{U:Sample->Type}{ft:∀i,Fintype (U i)}{C B:Arr (fixed ι) (HMatrix A A K)}{c b:∀i,ι->Matrix (U i) (U i) K}(hu:rR r A U)(hf:rR r (idxFin (I:=A)) ft)(hc:rR r C c)(hb:rR r B b)(s:Finset ι):
   rR r (∑ i∈s,C (std i)*B (std i))
     (λj=>letI:=ft j; ∑ i∈s,c j i*b j i):=by
 classical
 induction s using Finset.induction_on with
 | empty=>
   simp only[Finset.sum_empty];exact zr (zm (zm zk hu) hu)
 | @insert i s hi ih=>
   simp only[Finset.sum_insert hi];have u:=P8 (rep_std r ι) (repMatrix K hu hu) hc (rep_std r i);have v:=P8 (rep_std r ι) (repMatrix K hu hu) hb (rep_std r i)
   have a:rR r (C (std i)*B (std i)) (λj=>letI:=ft j;c j i*b j i):=
     by exact zr (zm (zm (zm (zm (zm (zm zk hu) hu) hu) hf) u) v)
   exact zr (zm (zm (zm (zm zk hu) hu) a) ih)
lemma qiV{A:Obj.{0}}[HIdx A]{K ι:Type}[Field K][Fintype ι]{r:ShelfModel.Stage}{U:Sample->Type}{ft:∀i,Fintype (U i)}{C B:Arr (fixed ι) (HMatrix A A K)}{X Y:HMatrix A A K}{c b:∀i,ι->Matrix (U i) (U i) K}{x y:∀i,Matrix (U i) (U i) K}(hu:rR r A U)(hf:rR r (idxFin (I:=A)) ft)(hc:rR r C c)(hb:rR r B b)(hx:rR r X x)(hy:rR r Y y)(h:∀ᶠ j in base r,letI:=ft j;(∑ i:ι,c j i*b j i)*x j=y j):
  (∑ i:ι,C (std i)*B (std i))*X=Y:=by
 have q:=qhL hu hf hc hb Finset.univ
 have z:rR r ((∑ i:ι,C (std i)*B (std i))*X)
   (λj=>letI:=ft j;(∑ i:ι,c j i*b j i)*x j):=by
  exact zr (zm (zm (zm (zm (zm (zm zk hu) hu) hu) hf) q) hx)
 exact(z.eq_iff hy).mpr h
lemma qh8{U ι K:Type}[f:Fintype U][Fintype ι][Field K](c b:ι->Matrix U U K)(x y:Matrix U U K)(h:(∑ i,c i*b i)*x=y)(g:Fintype U):
  letI:=g;(∑ i,c i*b i)*x=y:=by
 cases HV f g;exact h
open EC
variable{E:EC.Geo}{u:Param}{M:Type}{D:ActData E u}{s:ℝ}
 (W:Workshop D s) (l:Layout u M) (S:Switch D.arena M) (i:u.Index)
private def qE1(σ:D.script.Br)(r:ℕ):
  HMatrix (Probe u D.n s) (Probe u D.n s) D.K:=
 (by refine(imB1 (aB pS D.n) _).pick ?_;exact(λR=>Gauge.rows (D.arena.h σ) (nE u R.2 s) r))
lemma qE7(σ:D.script.Br)(r:ℕ):
  W.gauge.G r σ=mount D.script W.probe (qE1 σ r):=by
 rw[I6];change Op.inflate W.probe (Gauge.Gmat _ (std (D.arena.h σ)) (std r))=_;rw[Gauge.Gmat];congr 2
 (refine(askSt (aB pS D.n) _).use ?_;intro _);rfl
private def bands(σ:D.script.Br):
  (Arr (fixed (Gauge.Band D.script)) (HMatrix (MD D s i) (MD D s i) D.K)):=
 (by refine(imB1 (aB pS D.n) _).pick ?_;exact(λR=>λr:Gauge.Band D.script=>separate (λ _:Coord (u.lvl i) (iB u R.2 s i)=>Gauge.rows (D.arena.h σ) (nE u R.2 s) r.val)))
lemma qE3(σ:D.script.Br)(r:Gauge.Band D.script):
  W.gauge.G r.val σ=mount D.script (W.both i) (bands i σ (std r)):=by
 rw[qE7,W.zjw i];congr 1
 (refine(askSt (aB pS D.n) _).use ?_;intro _)
 exact zAx _
variable{q:Nat.Primes}(w:FinEmb D.K q)(τ:D.script.Br)
set_option maxHeartbeats 440000 in
lemma qiJ{a:Circle w τ->Option (Arc E D.K)}(r:Gauge.Band D.script)
  (C:Arr (fixed (Gauge.Band D.script)) (HMatrix (MD D s i) (MD D s i) D.K))
  (hc:(by refine Pin21.pred (aB (aB pS D.n) C) ?_;exact(λρ=>∀σ:Circle w τ,
      let U:=Leaf (u.lvl i) (iB u ρ.1.2 s i) (nE u ρ.1.2 s);let cc:Gauge.Band D.script->Matrix U U D.K:=ρ.2
      let G:=λt=>separate (λ _:Coord (u.lvl i) (iB u ρ.1.2 s i)=>
       Gauge.rows (D.arena.h σ.val) (nE u ρ.1.2 s) t)
      (∀t,LocalMat (w.comp σ.val) (ρ.2 t)) ∧
      (∑ t,cc t*G t.val)*(S.Q1 i).forward (S.z i σ.val) (a σ) (iB u ρ.1.2 s i) (nE u ρ.1.2 s)=G r.val))) (σ:Circle w τ):
  (∑ t:Gauge.Band D.script,C (std t)*bands i σ.val (std t)) *
     GK S i (S.z i σ.val) (a σ)=bands i σ.val (std r):=by
 obtain⟨j,y,b⟩:=(aB (aB (aB pS D.n) C) (idxFin (I:=MD D s i))).ok;let n:=λk=>(y k).1.1.2;let J:=λk=>iB u (n k) s i;let H:=λk=>nE u (n k) s;let L:=λk=>Leaf (u.lvl i) (J k) (H k)
 let G:=λk (t:Gauge.Band D.script)=>
  separate (λ _:Coord (u.lvl i) (J k)=>Gauge.rows (D.arena.h σ.val) (H k) t.val)
 have l:rR j D.n n:=b.1.1.2;have d:rR j (u.j D.n s i) J:=by exact zr (zm zk l)
 have g:rR j (u.k D.n s) H:=by exact zr (zm zk l)
 have p:rR j (MD D s i) L:=
  rep_prod (rep_prod (rep_std _ (Grid (u.lvl i))) (rep_hfin d)) (rep_hfin g)
 have q:rR j (bands (s:=s) i σ.val) G:=by exact zr (zm zk l)
 have f:rR j (GK (s:=s) S i (S.z i σ.val) (a σ))
    (λk=>(S.Q1 i).forward (S.z i σ.val) (a σ) (J k) (H k)):=by exact zr (zm zk l)
 have e:=P8 (rep_std j (Gauge.Band D.script)) (repMatrix D.K p p) q (rep_std j r);have m:=(tr_readProp _ _ _ _ (zm (zm zk l) b.1.2)).mp hc;let X:=λk=>(S.Q1 i).forward (S.z i σ.val) (a σ) (J k) (H k);let Q:∀k,Gauge.Band D.script->Matrix (L k) (L k) D.K:=λk=>(y k).1.2;have v:=m.mono (λk h=>qh8 (U:=L k) (K:=D.K) (Q k) (G k) (X k) (G k r) (h σ).2 (y k).2)
 exact qiV (K:=D.K) (ι:=Gauge.Band D.script) (A:=MD D s i) (r:=j)
  (C:=C) (B:=bands i σ.val) (X:=GK S i (S.z i σ.val) (a σ)) (Y:=bands i σ.val (std r))
  (U:=L) (ft:=λk=>(y k).2) (c:=Q) (b:=G) (x:=X) (y:=λk=>G k r)
  p b.2 b.1.2 q f e v
set_option maxRecDepth 8192 in
set_option maxHeartbeats 420000 in
lemma zmn(hot:D.arena.Hot q):
   ∃a:Circle w τ->Option (Arc E D.K),
    (¬ S.ID w->∀σ,a σ=none) ∧
    (∀σ,(S.Q1 i).LocalPath (w.comp σ.val) (S.z i σ.val) (a σ)) ∧
    W.gauge.RowCert w τ (λσ=>W.raw S i (S.z i σ.val) (a σ)):=by
 obtain⟨a,b,j,h⟩:=(S.Q1 i).ram_path (Or.inr hot)
   (S.uD i) (S.follows _ hot w τ i)
 refine⟨a,λhn=>b (λσ he=> ?_),j,λr=> ?_⟩
 · by_contra hne;exact hn ⟨i,σ,τ,he,hne⟩
 obtain⟨C,v⟩:∃C:(Arr (fixed (Gauge.Band D.script)) (HMatrix (MD D s i) (MD D s i) D.K)),
    (by refine Pin21.pred (aB (aB pS D.n) C) ?_;exact(λρ=>∀σ:Circle w τ,
      let U:=Leaf (u.lvl i) (iB u ρ.1.2 s i) (nE u ρ.1.2 s);let x:Gauge.Band D.script->Matrix U U D.K:=ρ.2
      let G:=λt=>separate (λ _:Coord (u.lvl i) (iB u ρ.1.2 s i)=>
       Gauge.rows (D.arena.h σ.val) (nE u ρ.1.2 s) t)
      (∀t,LocalMat (w.comp σ.val) (ρ.2 t)) ∧
      (∑ t,x t*G t.val)*(S.Q1 i).forward (S.z i σ.val) (a σ) (iB u ρ.1.2 s i) (nE u ρ.1.2 s)=G r.val)):=by
   (refine(askSt (aB pS D.n) _).use ?_;rintro⟨_,n⟩)
   have p:Dyad (iB u n s i):=(upDySpec _).2.1;obtain⟨C,k,l⟩:=h _ p _ r.val
   exact⟨C,λσ=>⟨λt=>k t σ,
    (Ring.eq_mul_inverse_iff_mul_eq _ _ _ ((S.uD i _).forward_unit _ p _)).mp
      (l σ).symm⟩⟩
 refine⟨λt=>mount D.script (W.both i) (C (std t)),λσ=>⟨λt=> ?_, ?_⟩⟩
 · apply Yh
   (revert v;refine(askSt (aB (aB pS D.n) C) _).use ?_;rintro⟨_,C⟩ v)
   exact(v σ).1 t
 · dsimp only
   simp_rw [CA,W.qE3 i]
   have y:=qiJ S i w τ (a:=a) r C v σ;have e:=HY (mount D.script (W.both i)) y;rw[map_mul,map_sum] at e;simp only[map_mul] at e;exact e
lemma Xm(A:D.script.R){X:Gauge.Cell D.script w τ->D.script.R}(e:∀σ,X σ=A)(h:∀v:FinEmb D.K q,o5 v A)(hc:∀B,Commute (mount D.script W.probe B) A):
  W.gauge.RowCert w τ X:=
 Gauge.RowCert.fixed A e (h w).1 (λ _=>(h _).2.2) (by
  intro r σ;rw[qE7];exact hc _)
lemma zsu(hot:D.arena.Hot q){P:Gauge.Cell D.script w τ->u.Index->Pt}{a:Gauge.Cell D.script w τ->u.Index->Option (Arc E D.K)}(h:∀i,W.gauge.RowCert w τ (λσ=>W.raw S i (P σ i) (a σ i))):
   W.gauge.RowCert w τ (λσ=>W.ride l S σ.val (P σ) (a σ)):=by
 unfold ride
 induction wheel u with
 | nil=>
   simp only[List.map_nil,List.prod_nil,FU]
   refine Xm W w τ (Op.gate ((perm D l τ)⁻¹)) (λσ=> ?_)
     (λv=>Pm D.script v _) (λ _=>qXI _)
   rw[perm,perm,D.arena.action_inertia _ hot.1 _ _ _ σ.property]
 | cons i _ ih=>
   simp only[List.map_cons,List.prod_cons,AK];refine Gauge.RowCert.mul ?_ ih;unfold term;refine Gauge.RowCert.mul (Gauge.RowCert.mul ?_ (h i)) ?_
   · exact Xm W w τ _ (λ _=>rfl) (λ _=>(W.qI ..).inverse)
       (W.zjv l S i)
   ·exact Xm W w τ _ (λ _=>rfl) (W.qI l S i) (W.zju l S i)
variable{W l S}{J:ArchKit D.arena}
set_option maxRecDepth 8192 in
set_option maxHeartbeats 420000 in
lemma Routes.ram(h:W.Routes J l S)(hot:D.arena.Hot q):
  Cs W J l S (W.hub l S) w:=by
 let P(σ:D.script.Br) (X:D.script.R):=
  Close W J l S (W.hub l S σ) X/\At (D.script.emb w σ) X ∧
  (¬ S.ID w->X=W.hub l S σ)
 have k(τ:D.script.Br):
   ∃X,(∀σ,P σ.val (X σ))/\W.gauge.RowCert w τ X:=by
  choose a ha hm hb using λi=>W.zmn S i w τ hot
  refine⟨λσ=>W.ride l S σ.val (λi=>S.z i σ.val) (λi=>a i σ),
   λσ=> ?_,W.zsu l S w τ hot hb⟩
  have j:=λi=>S.uD i σ.val
  exact⟨h.close _ _ _ j,W.zqG l _ _ _ j (λi=>hm i σ),λhn=>
   HY _ (funext λi=>ha i hn σ)⟩
 obtain⟨X,s,c⟩:=Gauge.of_cells k
 exact⟨X,λσ=>(s σ).1,λσ=>(s σ).2.1,
  λhn=>funext λσ=>(s σ).2.2 hn,c⟩
end
lemma Routes.zB5{E:EC.Geo}{u:Param}{M:Type}{D:ActData E u}{s:ℝ}{W:Workshop D s}{J:ArchKit D.arena}{l:Layout u M}{S:Switch D.arena M}(h:W.Routes J l S):
  Specs W J l S (W.hub l S) where
 eligible:=h.eligible
 onPool:=h.onPool
 clears:=h.clears
 idle:=h.idle
 ram _ hot w:=h.ram w hot
 atP σ:=W.Iw l σ _ (λi=>S.uD i σ)
 bridge w:=h.bridge w
open EC NSA Pas Growth Classical
variable{E:Geo}{u:Param}{M:Type}{D:ActData E u}{s:ℝ}
 (W:Workshop D s) (J:ArchKit D.arena)
 (l:Layout u M) (S:Switch D.arena M) {P:Pt}
private def qbg(B:lC D s none):Prop:=
 (by refine Pin21.pred (aB (aB pS D.n) B) ?_;exact(λR=>∀x y,R.2 x y≠0->y.1.2.val+x.2.val<=x.1.2.val+y.2.val))
private def spill(B:lC D s none):Prop:=
 (by refine Pin21.pred (aB (aB pS D.n) B) ?_;exact(λR=>∀x y,R.2 x y≠0->iB u R.1.2 s none+x.2.val<=x.1.2.val+y.2.val))
lemma Pd(x:D.S):W.fl x=isnd (W.station none x):=by
 unfold fl
 (refine(askSt (aB (aB (aB (aB pS D.n) D.S) (W.station none)) x) _).use ?_;intro _);rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 385000 in
lemma qiW{Y:lC D s none}(b₄:spill Y):
 O9 W (mount D.script (W.both none) Y):=by
 intro x y g k;have h:=W.fS none k;rw[Pd]
 (revert b₄ h;refine(askSt (aB (aB (aB (aB (aB (aB (aB pS D.n) Y) D.S) (W.station none)) x) W.probe) y) _).use ?_;rintro _ b₄ h)
 exact b₄ _ _ h
set_option maxRecDepth 8192 in
set_option maxHeartbeats 640000 in
lemma zDV(hp:(S.Q1 none).Site P)(a:Option (Arc E D.K)):
   Step W J l S (W.term l S none P none) (W.term l S none P a):=by
 obtain⟨c,h⟩:=Fixture.substitution _ hp a
 obtain⟨B,v,t,r,p⟩ :
    ∃B:lC D s none,D7 B ((↑(u.j D.n s none+u.k D.n s):(nF ℝ))*std c) ∧
     AX B/\qbg B/\spill (GK S none P a-B*GK S none P none):=by
   (refine(askSt (aB (aB pS D.n) (idxFin (I:=MD D s none))) _).use ?_;rintro⟨⟨_,n⟩,b⟩)
   have w:b=(inferInstance:Fintype (Leaf (u.lvl none) (iB u n s none) (nE u n s))):=HV _ _;cases w;have q:=h (iB u n s none) (upDySpec _).2.1 (nE u n s);have z:=q.choose_spec;exact⟨q.choose,z.1,λx y k=>(z.2.1 x y k).1,λx y k=>(z.2.1 x y k).2,z.2.2⟩
 right
 refine⟨mount D.script (W.both none) B,W.Av ..,c9,
   v.rat (W.coarse none c) _,W.zyN none t, ?_, ?_⟩
 · intro x y g h
   have k:=W.fS none h;rw[Pd,Pd]
   (revert r k;refine(askSt (aB (aB (aB (aB (aB (aB (aB pS D.n) B) D.S) (W.station none)) x) W.probe) y) _).use ?_;rintro _ r k)
   exact r _ _ k
 · rw[<-JL,<-JL,<-W.zyO l S none t,<-map_mul,<-map_sub]
   apply zKw;rw[CA,CA,<-map_mul,<-map_sub];exact W.qiW p
variable(i:Fin u.cap)
def OM(c:ℝ)(B:lC D s (some i)):Prop:=
 (by refine Pin21.pred (aB (aB pS D.n) B) ?_;exact(λR=>Margin edge (((iB u R.1.2 s (some i)+nE u R.1.2 s:ℕ):ℝ)*c) R.2))
lemma qeS{K:Amb}{d j k:ℕ}[NeZero d]{M:LeafMat K d j k}{c:ℝ}(h:Margin edge c M):
  ∀ft:Fintype (Leaf d j k), ∀dc:DecidableEq (Leaf d j k),
   letI:=ft;letI:=dc; ∃N,M*N=1/\N*M=1:=by
 have l:=isUnit_iff_exists.mp h.unit;intro ft dc;have e:ft=instFintypeProd (Coord d j) (Fin k):=HV _ _;cases e;let p:=λt:DecidableEq (Leaf d j k)=>letI:=t; ∃N,M*N=1/\N*M=1;exact Eq.mp (HY p (HV (λa b=>instDecidableEqProd a b) dc)) l
set_option maxRecDepth 8192 in
set_option maxHeartbeats 420000 in
lemma zam{c B}(hb:OM (D:=D) (s:=s) i c B):
  Side W (mount D.script (W.both (some i)) B) ∧
   W.turn l S (some i) (mount D.script (W.both (some i)) B) =
    mount D.script (W.both (some i)) B:=by
 have t:AX B:=by
  (revert hb;refine(askSt (aB (aB pS D.n) B) _).use ?_;rintro⟨⟨_,n⟩,B⟩ hb);exact hb.shape
 have r:Plain D.n (W.both (some i)) (mount D.script (W.both (some i)) B):=by
  have v:D7 B (((↑(u.j D.n s (some i)+u.k D.n s):nF ℝ))*std c):=by
   (revert hb;refine(askSt (aB (aB pS D.n) B) _).use ?_;rintro⟨⟨_,n⟩,B⟩ hb);exact hb.tag
  have q:IsUnit B:=by
   rw[isUnit_iff_exists];revert hb
   refine(askSt (aB (aB (aB (aB pS D.n) B)
    (idxFin (I:=MD D s (some i)))) (idxDec (I:=MD D s (some i)))) _).use ?_
   rintro⟨⟨⟨⟨_,n⟩,B⟩,w⟩,x⟩ hb
   exact qeS (K:=D.K) (d:=u.lvl (some i)) (j:=iB u n s (some i)) (k:=nE u n s)
    (M:=B) hb w x
  refine⟨qXL (D:=D.script) (p:=W.both (some i)) (X:=B),
   c9 (D:=D.script) (p:=W.both (some i)) (X:=B),?_,q.map (mount D.script (W.both (some i)))⟩
  rw[I6];exact v.rat (W.coarse (some i) c) _
 exact⟨⟨⟨W.Av ..,r.pure,r.rat,r.unit⟩,W.zyN (some i) t,
  λ _ _ _ h=>Op.diag_inflate (W.za9 i) h⟩,W.zyO l S (some i) t⟩
private def Is:lC D s (some i):=
 (by refine(imB1 (aB pS D.n) _).pick ?_;exact(λR=>J.formal (u.lvl (some i)) (iB u R.2 s (some i)) (nE u R.2 s)))
variable(c:Caliber E u)
lemma qit{d j h0 k:ℕ}[NeZero d]{K:Type}[Field K]{M L Y R X:LeafMat K d j h0}(hd:k ∣ j)(hk:(M-L*Y*R*X).rank<=j/k*d^2*h0):
  ∀ft:Fintype (Leaf d j h0),letI:=ft;(M-L*Y*R*X).rank*k<=Fintype.card (Leaf d j h0):=by
 have h:(M-L*Y*R*X).rank*k<=Fintype.card (Leaf d j h0):=by
  refine(Nat.mul_le_mul_right k hk).trans ?_;rw[mul_right_comm,mul_right_comm (_/_),Nat.div_mul_cancel hd,card_leaf]
 let l:Fintype (Leaf d j h0):=inferInstance
 let P(e:Fintype (Leaf d j h0)):Prop:=
  letI:=e
  (M-L*Y*R*X).rank*k<=Fintype.card (Leaf d j h0)
 intro ft;exact Eq.mp (HY P (HV l ft)) h
open NSA.ShelfModel NSA.Transfer NSA.Tiny
open NSA.Transfer.Prog in
lemma qix{Γ:Type*}{F:Γ->Prop}{e:Env Γ}{j:ShelfModel.Stage}{s:Sample->Γ}(hs:Models j e s)(h:∀i,F (s i)):
 readProp Γ F e:=(tr_readProp _ _ _ _ hs).mpr (.of_forall h)
set_option maxHeartbeats 420000 in
lemma qiu{A:Obj.{0}}[HIdx A]{K:Type}[Field K]{r:ShelfModel.Stage}{U:Sample->Type}{ft:∀i,Fintype (U i)}{M L Y R X:HMatrix A A K}{m l y q x:∀i,Matrix (U i) (U i) K}(hu:rR r A U)(hf:rR r (idxFin (I:=A)) ft)(hm:rR r M m)(hl:rR r L l)(hy:rR r Y y)(hq:rR r R q)(hx:rR r X x)(h:∀i,letI:=ft i;(m i-l i*y i*q i*x i).rank*wA u<=Fintype.card (U i)):
  short u (M-L*Y*R*X):=by
 have a:rR r (L*Y) (λi=>letI:=ft i;l i*y i):=by exact zr (zm (zm (zm (zm (zm (zm zk hu) hu) hu) hf) hl) hy)
 have b:rR r (L*Y*R) (λi=>letI:=ft i;l i*y i*q i):=by exact zr (zm (zm (zm (zm (zm (zm zk hu) hu) hu) hf) a) hq)
 have d:rR r (L*Y*R*X) (λi=>letI:=ft i;l i*y i*q i*x i):=by exact zr (zm (zm (zm (zm (zm (zm zk hu) hu) hu) hf) b) hx)
 have g:rR r (M-L*Y*R*X) (λi=>letI:=ft i;m i-l i*y i*q i*x i):=by exact zr (zm (zm (zm (zm zk hu) hu) hm) d)
 unfold short Pin21.pred;refine qix (j:=r) (s:=λi=>⟨⟨⟨(),U i⟩,ft i⟩,(by letI:=ft i;exact m i-l i*y i*q i*x i)⟩) ?_ ?_
 ·exact zm (zm (zm zk hu) hf) g
 ·exact h
include W in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 420000 in
lemma qZL(hp:(S.Q1 (some i)).Site P)(a:Arc E D.K):
  ∃cost, ∃L R:lC D s (some i),OM i cost L/\OM i cost R ∧
   short u (GK S (some i) P (some a) -
    L*Is (c.arch D.arena) i*R*GK S (some i) P none):=by
 obtain⟨cost,h⟩:=Fixture.ordinary _ c hp (wA u) a;refine⟨cost,?_⟩;have f:=zd3 (W.js (some i)) u;let d:=u.lvl (some i);obtain⟨j,x,y⟩:=(aB (aB pS D.n) (idxFin (I:=MD D s (some i)))).ok;let N:=λt:Sample=>(x t).1.2;let A:=λt=>iB u (N t) s (some i);let H:=λt=>nE u (N t) s;have m:rR j (u.j D.n s (some i)) A:=by exact zr (zm zk y.1.2)
 have V:rR j (u.k D.n s) H:=by exact zr (zm zk y.1.2)
 rw[internal_dvd] at f
 obtain⟨r,_,T⟩:=reindex_of_eventually
  ((rep_truth (Lift.rep_map₂ (· ∣ ·) (rep_std j (wA u)) m)).mp f)
 have g:rR r.stage (MD D s (some i)) (λt=>Leaf d (A (r t)) (H (r t))):=
  rep_prod (rep_prod (rep_std _ (Grid d)) (rep_hfin (m.reidx r))) (rep_hfin (V.reidx r))
 have o:=repMatrix D.K g g
 choose l q hl hq e using λt=>h (A (r t)) (upDySpec _).2.1 (T t) (H (r t))
 obtain⟨L,Z⟩:=o.exists_represented l;obtain⟨R,U⟩:=o.exists_represented q;have w:=y.1.2.reidx r
 have v:OM (D:=D) (s:=s) i cost L:=by
  unfold OM Pin21.pred;refine qix (j:=r.stage) (s:=λt=>⟨⟨(),N (r t)⟩,l t⟩) ?_ ?_
  ·exact zm (zm zk w) Z
  ·exact hl
 have p:OM (D:=D) (s:=s) i cost R:=by
  unfold OM Pin21.pred;refine qix (j:=r.stage) (s:=λt=>⟨⟨(),N (r t)⟩,q t⟩) ?_ ?_
  ·exact zm (zm zk w) U
  ·exact hq
 have Q(b):rR r.stage (GK (s:=s) S (some i) P b)
   (λt=>(S.Q1 (some i)).forward P b (A (r t)) (H (r t))):=by exact zr (zm zk w)
 have F:rR r.stage (Is (s:=s) (c.arch D.arena) i)
   (λt=>(c.arch D.arena).formal d (A (r t)) (H (r t))):=by exact zr (zm zk w)
 refine⟨L,R,v,p,?_⟩
 exact qiu (u:=u) g (y.2.reidx r) (Q (some a)) Z F U (Q none)
  (λt=>qit (T t) (e t) ((x (r t)).2))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 420000 in
lemma zDX(hp:(S.Q1 (some i)).Site P)(a:Arc E D.K):
  Step W (c.arch D.arena) l S
   (W.term l S (some i) P none) (W.term l S (some i) P (some a)):=by
 obtain⟨j,L,R,u,v,h⟩:=qZL W S i c hp a;obtain⟨k,p⟩:=zam W l S i u;obtain⟨s,q⟩:=zam W l S i v
 left
 refine⟨i,_,_,k,s,?_⟩
 rw[<-p,<-q,<-W.zKB _ l S i,<-JL,<-JL,<-map_mul,
  <-map_mul,<-map_mul,<-map_sub]
 have t:=(W.mJ (c.arch D.arena) i).good.rat
 have r:=(W.IK S (some i) hp (some a)).sub
  (((k.rat.mul t).mul s.rat).mul (W.IK S (some i) hp none))
 rw[show(W.P7 (c.arch D.arena) i).raw =
  mount D.script (W.both (some i)) (Is (c.arch D.arena) i) by
   rw[I6];change Op.inflate _ (ArchKit.formalOp ..)=_;refine HY (Op.inflate _) ?_
   (refine(askSt (aB pS D.n) _).use ?_;intro _);rfl,
  CA,CA,<-map_mul,<-map_mul,<-map_mul,<-map_sub] at r ⊢
 exact W.zKv l S (some i) h r
lemma step(i)(hp:(S.Q1 i).Site P)(a):
   Step W (c.arch D.arena) l S (W.term l S i P none) (W.term l S i P a):=by
 cases i with
 | none=>exact W.zDV _ l S hp a
 | some j=>
   cases a with
   | none=>exact Step.refl
   | some a=>exact W.zDX l S j c hp a
end Workshop
end RFS.Jets
end
end OAI.NumberTheory
end
noncomputable section
open OAI.NumberTheory.RankCircuits renaming NSA.Plot-> AD
open OAI.NumberTheory.RankCircuits renaming Growth.AlmostEq-> eG,Growth.AlmostLE-> lE,HX.Hom-> hH,HX.Obj.prod-> hO,NSA.Legal-> lL,NSA.Scale-> sC,HX.Knobs.prod-> vq
namespace OAI.NumberTheory.EllipticRank.Low
open RankCircuits NSA Pin21 Growth HX Obj Cable
section
variable{r:Reel}(q:Cold r.C){a:r.K.Wire}
namespace wl
variable(b:wl){w:b.W}{U:b.Q.C.Zone (core w)}
structure Fresh (b:wl) {w:b.W} (U:b.Q.C.Zone (core w)):Prop where
 has:(b.room w).Has U
 quick:X6 (r:=b.reel) b.pair.cold.toCompiler b.s.start U
lemma qDp(k:b.Fresh U):b.s.spool.Cheap (b.white U):=by
 constructor
 · intro _ i j _
   exact vF
 · intro _ _ _ j _
   simp only[b.f7 k.has];refine k.quick.fast.relax λi=> ?_;change b.s.start<=b.s.budget (j i);unfold yc.budget;linarith[(yc.bounds<|j i).1]
def ice(U:b.Q.C.Zone (core w))(k:b.Fresh U):b.C.Zone w:=b.s.spool.project b.t (b.white U) (b.qDp k).xy
lemma Re(k:b.Fresh U):b.pale.Hit U (b.ice U k):=⟨k.has,b.s.spool.N2 ..⟩
lemma pf:lL (@ice b):=vD λ _ _ a=>vB λ _ r _ U=>vB λ _ s _ k=>wj.plot.mpr ⟨_,(b.qQ4.M<|(a.R r).R s).A<|U.R s,λ _=>b.s.spool.N2 ..⟩
lemma beat(k:b.Fresh U){u:b.C.Zone w}(e:b.pale.Hit U u):(lE b.L.v ((b.gauge.ht u).val) (b.Q.ht U/b.s.unit).val):=by have h:=b.qIJ _ (b.qDp k) e.N2;rw[eF] at h;simp only[b.f7 k.has] at h;rw[b.s.sum_const] at h;rw[<-mul_div_mul_left _ _ b.s.count_pos.ne'];exact h
lemma VZ(k:b.Fresh U){u:b.C.Zone w}(e:b.pale.Hit U u)(h:b.Q.ht U=0):b.gauge.ht u=0:=by apply vt _<|b.gauge.ht_nonneg u;apply dbI.mpr;rw[qR];exact via_zero h<|b.beat k e
where
 via_zero {G:sC} {x y:G.R} {a b:qt} (p:x=0)
  (q:lE a b (x/y).val):lE a b 0:=by
  rw[p,zero_div,qR] at q;exact q
end wl
end
section
open RankCircuits.Tropic RankCircuits.Square
private lemma pl(z:Params):z.G.Light z.primes:=inferInstance
instance Scope.light {z:Params} (r:Scope z):r.L.Light z.primes:=pl r.drop
namespace Ask
variable{z:Plates false}{r:Scope z.toParams}(a:Ask z r)
lemma den_le:z.den<=a.top:=(z.den_le 0).trans<|a.bounded.v_le 0
abbrev reel:Reel:=⟨z.G,r.L,r.le,z.sigX,z.C,⟨z.w,a.top,z.den,a.den_le⟩⟩
def swift(n:ℕ){w}(U:z.C.Zone w):=X6 (r:=a.reel) a.compiler.cold.toCompiler (a.compiler.cold.stamp (r:=a.reel) n) U
structure Funded (n:ℕ):Prop where
 den:a.swift n z.den
 top:a.swift n a.top
 v (x):a.swift n (z.v x)
 menu (i):a.swift n (a.menu i)
 vx (x y A):a.swift n (z.vx x y A).graph.zone
 ev (s x):a.swift n (z.ev s x).graph.zone
 br (s A):a.swift n (z.br s A).graph.zone
 res (s t):a.swift n (z.res s t).graph.zone
 rad (s t):a.swift n (z.rad s t).graph.zone
 mm (s x y A):a.swift n (z.MM s x y A)
lemma qDY:∃n,a.Funded n:=by
 suffices ∀ᶠ n in Filter.atTop,a.Funded n from this.exists
 let c:Cold a.reel.C:=a.compiler.cold
 filter_upwards [c.single z.den,c.single a.top,c.uJ z.v z.legal_v,c.uJ a.menu a.legal_menu,c.qD5 (a:=vq z.w z.w) (λx y A=>(z.vx x y A).graph.zone) z.legal_vx,c.VT (a:=vq z.w z.w) (λs x=>(z.ev s x).graph.zone) z.legal_ev,c.VT (a:=vq z.w z.w) (λs A=>(z.br s A).graph.zone) z.legal_br,c.VT (a:=vq z.w z.w) (λs t=>(z.res s t).graph.zone) z.legal_res,c.VT (a:=vq z.w z.w) (λs t=>(z.rad s t).graph.zone) z.legal_rad,c.qD6 z.MM z.legal_MM] with n
 exact Funded.mk
def AJ:ℕ:=a.qDY.choose
lemma funds:a.Funded a.AJ:=a.qDY.choose_spec
lemma width:r.L.Mod (a.reel.tape.dim/z.unit).val:=by
 have h:a.reel.tape.dim/z.unit=z.G.res a.W:=by
  rw[show a.reel.tape.dim=_ from a.bounded.dimension,mul_div_cancel_left₀ _ a.pos.ne']
 rw[h];exact a.mod.all_res z.G
open Filter NSA.ShelfModel NSA.Lift NSA.Transfer NSA.Transfer.Prog in
lemma kN:∃n:qw,0<n/\(Much r.L.v 1 (n:qt))/\z.G.Mod n /\ (Grow 2 ((n:qt)) a.compiler.cold.A):=by
 refine⟨hnceil<|min z.G.v a.compiler.cold.A,?_⟩
 generalize hx:min z.G.v a.compiler.cold.A=x
 have s:0<x:=hx ▸ lt_min z.G.v_pos a.compiler.cold.pos;have p:0<=x:=s.le
 have b:x<=(hnceil x:qt)/\(hnceil x:qt)<=x+1:=by
   obtain⟨j,f,h⟩:=exists_rep_hy x
   have k:Rep j (hnceil x) (λi=> ⌈f i⌉₊):=rep_read _ (λ _:(_:PUnit.{1})×ℝ=>ℕ) (λR=> ⌈R.2⌉₊) _
       qw _ _<|models_push _ (λ _=>ℝ) qt _ x _ _ models_empty h
   have t:=phnat (α:=ℝ) k
   exact⟨(ple h t).mpr (Eventually.of_forall λ _=>Nat.le_ceil _),(ple t<|pa h<|po j).mpr (((plt (pz j) h).mp s).mono λi o=>(Nat.ceil_lt_add_one o.le).le)⟩
 have y:(Much r.L.v 1 z.G.v):=by(exact a.strict)
 have u:Much r.L.v 1 x:=by
   rw[<-hx]
   rcases le_total z.G.v a.compiler.cold.A with l | l
   · rwa[min_eq_left l]
   ·rw[min_eq_right l];exact a.room
 have w:0<(hnceil x:qt):=s.trans_le b.1;have q:0<hnceil x:=(hnatCast_lt (α:=ℝ)).mp (by rw[hnatCast_zero];exact w)
 have c:z.G.Mod z.G.v:=dcc.mp vF;refine⟨q,u.trans_grow<|q4 p b.1, ?_, ?_⟩
 · refine(c.add z.G.mod_one).by_upper w.le (b.2.trans ?_)
   rw[<-hx];exact ddI (dcB _ _) _
 · have m:Grow (2:qt) x a.compiler.cold.A:=q4 p (by rw[<-hx];exact dck ..)
   exact(q4 w.le b.2).trans (m.add<|H9<|a.room.le_one a.compiler.cold.pos)
abbrev shoot:yc (r:=a.reel) a.compiler.cold where
 low:=a.low
 thin:=a.thin
 n:=a.kN.choose
 npos:=a.kN.choose_spec.1
 long:=a.kN.choose_spec.2.1
 mod:=a.kN.choose_spec.2.2.1
 short:=a.kN.choose_spec.2.2.2
 start:=a.compiler.cold.stamp (r:=a.reel) a.AJ
 nonneg:=vj a.compiler.cold.pos.le<|db5 _
 start_ok:=by unfold Cold.stamp;rw[<-std_natCast];(exact Grow.rightOne (trop_std ↑a.AJ).left a.compiler.cold.A)
 num:=a.funds.top
 den:=a.funds.den
 unit:=z.unit
 pos:=a.pos
 width:=a.width
lemma fix_B:a.shoot.tune.Fix z.B r.drop.B:=a.shoot.tune.fix_res<|z.gaps.2.2.2.1.mono<|z.gaps.2.2.2.2.1.le.trans r.bigger.le
include a in theorem moderate:r.L.Mod z.Q.δ.val:=by
 have h:(Much z.h.v z.Q.δ.val 1):=a.discount;exact X3 (G:=z.h) h.grow r.bigger.le
abbrev b:wl where
 G:=z.G
 L:=r.L
 le:=r.le
 K:=z.sigX
 P:=hPrimes
 labels:=z.primes
 light:=inferInstanceAs<|r.drop.G.Light r.drop.primes
 D:=2*z.B
 d:=2*r.drop.B
 approx:=a.shoot.tune.fix2.mul a.fix_B
 Q:=z.Q
 pair:=a.compiler
 tape:=a.reel.tape
 floor:=letI:=a.pages;z.ht_den
 discount:=a.moderate
 shoot:=a.shoot
lemma qu0:(Much z.h.v a.b.gauge.δ.val 1):=by
 have h:(Much z.h.v z.Q.δ.val 1):=a.discount;change(Much z.h.v ((max (r.L.res z.Q.δ.val) (r.L.res r.L.v)⁻¹).val) 1)
 have j(x:qt) (m:r.L.Mod x) (q:Much z.h.v x 1):Much z.h.v (r.L.res x).val 1:=by
  have t:=((A1 m).symm.shrink<|dcc.mp r.bigger.le).trans<|C5 q;unfold eG at t;rwa[sub_zero] at t
 have v:r.L.Mod r.L.v:=dcc.mp vF;have b:Grow r.L.v 1 r.L.v:=H9<|one_le_two.trans r.L.two_le;rw[Scale.R.val_max,<-Scale.res_inv v (λh=>h b)];exact(j _ a.moderate h).maxLeft (j _ b.invBound (Scale.lt_def.mp r.bigger).invTiny)
end Ask
end
open RankCircuits.Square
namespace Ask
variable{z:Plates false}{r:Scope z.toParams}(a:Ask z r)
abbrev wp:a.b.W:={ tin a.reel with w:=z.w }
abbrev sS:a.b.W:=vq a.wp a.wp
lemma mM{f:z.sigX.Arr z.w z.w}(n:a.top.image f<=a.top)(d:z.den.image f<=z.den):Takes a.wp a.wp f:=by
 intro U k;have e:edge a.wp U=U:=tin_edge _;rw[e]
 rcases k with rfl|rfl
 ·exact dcP.mp n
 ·exact dcP.mp d
abbrev engine:Motor r.drop where
 sigX:=a.b.reel.sig
 Q:=a.b.gauge
 w:=a.wp
 track A:=clasp _ _ (z.track A)<|a.mM (a.bounded.top_track A)<|a.bounded.den_track A
 legal_track:=z.legal_track
 track_one:=byUp z.track_one
 track_mul h k:=byUp<|z.track_mul h k
 track_add h k:=byUp<|z.track_add h k
 unit:=1
abbrev chassis:Chassis:=⟨_,a.engine⟩
abbrev motor:GridMotor a.chassis where
 strut M:=clasp _ _ (a.grid.strut M)
  (a.mM (a.bounded.top_strut M)<|a.grid.den_img M)
 legal_strut:=a.grid.legal_strut
 strut_one:=byUp a.grid.strut_one
 strut_add M N:=byUp<|a.grid.strut_add M N
 strut_mul M N:=byUp<|a.grid.strut_mul M N
 strut_track k:=byUp<|a.grid.strut_track k
abbrev qDJ(U:z.C.Zone z.w):=a.b.Fresh (w:=a.wp) U
lemma fc:(a.b.room a.wp).n=a.top:=tin_edge _
lemma d_eq:(a.b.room a.wp).d=z.den:=tin_edge _
lemma IS{U:z.C.Zone z.w}(d:z.den<=U)(n:U<=a.top):(a.b.room a.wp).Has U:=⟨by rw[d_eq];exact d,by rw[fc];exact n⟩
lemma Gb(x):a.qDJ (z.v x):=⟨a.IS (z.den_le x)<|a.bounded.v_le x,a.funds.v x⟩
abbrev paper:Liner true a.chassis where
 v x:=a.b.ice _<|a.Gb x
 legal_v:=vD λT h x=>((a.b.pf.M<|wR a.wp).A<|z.legal_v.M x).A (vd λi=>a.Gb<|h i)
 le _:=bot_le
abbrev sheets:Sheets true:=⟨a.chassis,a.paper⟩
lemma EJ(x):a.b.pale.Hit (z.v x) (a.sheets.v x):=a.b.Re<|a.Gb x
abbrev XJ:GridAction a.sheets where
 toGridMotor:=a.motor
 den_img M:=by simp only[show a.sheets.den=⊥ from rfl,Zone.image_bot,le_refl]
 image_strut h k w d:=(a.EJ _).carries _ (a.EJ _)<|a.grid.image_strut h k w d
section
scoped instance:Sized a.b.cold a.b.t:=a.b.pale.size
scoped instance:a.b.s.spool.Ready a.b.t:=a.b.pale.ready
lemma nO:a.b.pale.Hit z.den (⊥ : a.sheets.C.Zone a.wp):=by
 have c:=a.IS vF a.den_le
 have e:a.b.pale.echo z.den (a:=a.wp)=⊥ :=dc0 λ _=>(a.b.f7 c _).trans a.d_eq.symm
 exact⟨c,by rw[e];exact wj.bot⟩
abbrev high(x:qt):Band a.b.pale.H (core a.wp):=⟨z.v x,z.den,z.den_le x⟩
abbrev qTW(x:qt):Band a.b.pale.L a.wp:=⟨a.sheets.v x,⊥,bot_le⟩
lemma pale(x):a.b.pale.Lit (a.high x) (a.qTW x):=⟨a.EJ x,a.nO⟩
abbrev gate(x):Portal a.b.tune (z.V x) (a.sheets.V x):=(a.pale x).gate
section
variable{x y:qt}(F:(hH (z.V x) (z.V y)))
lemma h4(k:a.swift a.AJ F.graph.zone):a.b.Fresh (w:=a.sS) F.graph.zone:=⟨((a.pale x).prod<|a.pale y).has F.graph,k⟩
def carry(k:a.swift a.AJ F.graph.zone):(hH (a.sheets.V x)<|a.sheets.V y):=(a.pale x).restore (a.pale y) F _<|a.b.Re<|a.h4 F k
lemma RO(k:a.swift a.AJ F.graph.zone):(a.gate x).Maps (a.gate y) F (a.carry F k):=(a.pale x).aQ (a.pale y) F _ _
end
lemma legal_carry:lL (@carry z r a):=by refine vD λ _ Z W=>vB λ _ X Q T=>vB λ _ U N V=>vB λI H k v=> ?_;let x:=λj=>Z<|X<|U<|H j;have l:AD x:=((W.R X).R U).R H;let y:=λj=>Q<|U<|H j;have s:AD y:=(T.R U).R H;let F:=λj=>N<|H j;have h:AD F:=V.R H;change AD (λi=>a.b.ice _<|a.h4 (F i)<|k i);exact((a.b.pf.M<|wR a.sS).A h).A (vd λi=>a.h4 (F i)<|k i)
end
abbrev double(x:qt)(p:HPrime):=a.b.Wt p<|a.high x
abbrev qvG(x:qt)(p:HPrime):Band a.b.H a.wp:=⟨a.sheets.red₂ p<|a.sheets.v x, ⊥,bot_le⟩
lemma ruby(x p):(a.b.ruby p).Lit (a.double x p) (a.qvG x p):=⟨a.b.jU p<|a.EJ x,by
 have e:=a.b.jU p a.nO;have k:a.b.red p (⊥ : a.b.C.Zone a.wp)=⊥ := a.sheets.Q.red_bot p;rw[k] at e
 exact e⟩
abbrev Chart(p)(X:z.H.Obj):=a.b.wx p a.wp X
abbrev glaze(x:qt)(p:HPrime):a.Chart p (z.V₂ x p):=wl.wx.blank<|a.ruby x p
abbrev mE(x p):Portal a.b.tune (z.V₂ x p) (a.sheets.V₂ x p):=(a.glaze x p).gate
lemma NT(x p):(a.ruby x p).gate.Matches (z.film x p) (a.sheets.film x p):=a.b.YT _ (JB _) a.fix_B.half
lemma wJ(x p):a.mE x p=(a.ruby x p).gate:=wl.wx.we _
lemma film(x p):(a.mE x p).Matches (z.film x p) (a.sheets.film x p):=by rw[wJ];exact a.NT x p
abbrev middle(x p):a.Chart p (z.Vy x p):=let i:=(a.ruby x p).sub (a.NT x p)
 wl.wx.blank<|i.quo<|a.b.YT i (JB _) a.fix_B
lemma slice(x p):(a.film x p).obj.Maps (a.middle x p).gate (z.slice x p) (a.sheets.slice x p):=by
 have h:(a.film x p).obj=(a.NT x p).obj:=by
  congr 2;exact wl.wx.we _
 let i:=(a.ruby x p).sub<|a.NT x p;rw[h,<-(a.ruby x p).xx];have e:=a.b.YT i (JB _) a.fix_B;change i.gate.Maps (wl.wx.blank<|i.quo e).gate _ _;rw[wl.wx.we,i.qEU];exact e.proj
section
variable{A:Type _}{S:Space} [Law A S] {B:A->Type _} {T:Space} [∀x,Law (B x) T]
 {C:∀x,B x->Type _} {U:Space} [∀x y,Law (C x y) U]
private lemma jm{f:∀x y,C x y}(h:∀(I:Probe) (x:I->A) (y:∀i,B<|x i),AD x->AD y->AD (λi=>f (x i)<|y i)):lL f:=vD λ _ _ x=>vB λ _ r _ y=>h _ _ _ (x.R r) y
variable{D:∀x y,C x y->Type _}{V:Space}[∀x y z,Law (D x y z) V]
private lemma c6{f:∀x y z,D x y z} (h:∀(I:Probe) (x:I->A) (y:∀i,B<|x i) (z:∀i,C (x i)<|y i),AD x->AD y->AD z->AD (λi=>f (x i) (y i)<|z i)):lL f:=jm λ _ _ _ x y=>vB λ _ r _ z=>h _ _ _ _ (x.R r) (y.R r) z
variable{E:∀x y z,D x y z->Type _}{W:Space}[∀x y z u,Law (E x y z u) W]
private lemma j2{f:∀x y z u,E x y z u} (h:∀(I:Probe) (x:I->A) (y:∀i,B<|x i) (z:∀i,C (x i)<|y i) (u:∀i,D (x i) (y i)<|z i),AD x->AD y->AD z->AD u->AD (λi=>f (x i) (y i) (z i)<|u i)):lL f:=c6 λ _ _ _ _ x y z=>vB λ _ r _ u=>h _ _ _ _ _ (x.R r) (y.R r) (z.R r) u
end
lemma qO3:lL a.glaze:=by refine jm λT x p j v=>?_;have h:=(z.legal_V₂.M j).A v;have k:=(a.sheets.legal_V₂.M j).A v;exact⟨⟨h.2,k.2⟩,Iso.legal_refl.M h⟩
lemma ud:lL a.middle:=by refine vD λ _ Z W=>vB λP X p v=> ?_;let x:=λj=>Z<|X j;have l:AD x:=W.R X;have h:=(z.legal_Vy.M l).A v;have k:=(a.sheets.legal_Vy.M l).A v;exact⟨⟨h.2,k.2⟩,Iso.legal_refl.M h⟩
def first(s p):a.Chart p (z.Y₂ s p):=(a.glaze _ p).via _<|a.total.ey₂_all s p
lemma jn{I:Probe}{p:I->HPrime}{X Y:I->z.H.Obj}{h:∀i,a.Chart (p i)<|X i}{k:∀i,a.Chart (p i)<|Y i}{F:∀i,hH (X i)<|Y i}(r:AD p)(x:AD X)(y:AD Y)(u:AD h)(v:AD k)(f:AD F):AD (λi=>(h i).down (k i)<|F i):=let w:=v2 a.wp I
 (((((((wl.wx.legal_down.M w).A w).A r).A x).A y).A u).A v).A f
private lemma cq{I:Probe}{p:I->HPrime}{X Y:I->z.H.Obj}{h:∀i,a.Chart (p i)<|X i}{F:∀i,hH (X i)<|Y i}(r:AD p)(x:AD X)(y:AD Y)(u:AD h)(f:AD F)(k:∀i,(F i).Surjective):AD (λi=>(h i).via (F i)<|k i):=(((((wb ((wl.wx.legal_via (b:=a.b)).M r) a.wp).A x).A y).A u).A f).A<|vd k
private lemma ua{I:Probe}{s:I->Slot}(h:AD s): AD (λi=>(s i).mu):=G2 (λl r:ℝ=>l*r) (U2 Stamp.t h)<|U2 Band.ell<|U2 Stamp.toBand h
lemma qnj(z:Params): lL z.Live:=by
 refine vD λI _ h=>?_;have p:=v2 z.slotCap I;have b:=U2 Stamp.toBand h;have a:=U2 (λy:ℝ=>y⁻¹)<|U2 Band.a b
 exact(legal_and.M<|legal_truth.M<|G2 (λx y:ℝ=>x<=y) (U2 Band.b b) p).A
  ((legal_and.M<|legal_truth.M<|G2 (λx y:ℝ=>x<=y) a p).A<|legal_truth.M<|G2 (λx y:ℝ=>x<=y) (U2 Stamp.t h) p)
lemma uY:lL a.first:=jm λI s p h j=>let x:=v2 z.floorWide I
 a.cq j ((z.legal_V₂.M x).A j) ((z.legal_Y₂.M h).A j)
  ((a.qO3.M x).A j) (((z.legal_ey₂.M h).A j).A x) λi=>a.total.ey₂_all (s i)<|p i
open Classical in
def xm(s p m):a.Chart p (z.Y s p m):=if h:z.Live s then ((a.first s p).sub<|z.tray s p 0 m).via _ (a.total.pour_all h p m) else (a.middle s.mu p).relabel (letI:=a.pages;z.Y_off h p m)
lemma qFa{s}(h:¬ z.Live s)(p m):(a.xm s p m).obj=a.sheets.Vy s.mu p:=by rw[xm,dite_eq_right h,wl.wx.zoU];rfl
lemma rh:lL a.xm:=by
 classical
 refine c6 λ _ s p m j v t=>?_;unfold xm;refine plot_dite ((qnj z.toParams).M j) ?_ ?_
 · refine vB λT r k _=>?_
   have x:=j.R r;have y:=v.R r;have w:=t.R r;have e:=v2 (0:qw) T;have q:=(z.legal_Y₂.M x).A y;have d:=(((z.legal_tray.M x).A y).A e).A w;have h:=(((wb ((wl.wx.legal_sub (b:=a.b)).M y) a.wp).A q).A<|(a.uY.M x).A y).A d
   exact a.cq y ((Sub.legal_obj.M q).A d) (((z.legal_Y.M x).A y).A w) h
    ((((z.legal_pour.M x).A y).A e).A w) λi=>a.total.pour_all (k i) _ _
 · refine vB λT r k _=>?_
   have x:=ua<|j.R r;have y:=v.R r;have h:=((z.legal_Y.M<|j.R r).A y).A<|t.R r;letI:=a.pages
   exact(((((wl.wx.qmL.M<|wR a.wp).A y).A<|(z.legal_Vy.M x).A y).A h).A<|(a.ud.M x).A y).A (vd λi=> z.Y_off (k i) _ _)
def face(s t p):a.Chart p (z.Lens s t p):=(a.xm s p .canon).via _<|a.total.lo_all s t p
lemma ym:lL a.face:=c6 λI s t p h j k=>let c:=v2 Mode.canon I
 a.cq k (((z.legal_Y.M h).A k).A c) (((z.legal_Lens.M h).A j).A k)
  (((a.rh.M h).A k).A c) (((z.legal_lo.M h).A j).A k)
  (λi=>a.total.lo_all (s i) (t i)<|p i)
def tab(s p m):=a.b.tune.score<|z.cost s p m
lemma qAV(s p m):a.b.tune.Fits (z.cost s p m):=by
 have h: |z.cost s p m/z.unit| <= z.B^2:=by
  rw[abs_div,abs_of_pos a.pos,UK a.pos,vs];exact a.total.cost_all s p m
 rw[sq] at h;change r.L.Mod (z.cost s p m/z.unit).val;have m:r.L.Mod z.bar:=z.gaps.2.2.2.1.mono<|z.gaps.2.2.2.2.1.le.trans r.bigger.le;have b:r.L.Mod z.B.val:=m.all_res z.G;have l:=vr.mpr h;rw[Scale.R.val_abs,T2] at l;exact Grow.boundedAbs (b.mul b) l
lemma zBF(s p m):a.b.tune.Span (z.cost s p m) (a.tab s p m):=(a.qAV s p m).span
lemma rN:lL a.tab:=by refine vD λ _ Z W=>vB λ _ X Q T=>vB λP U m v=> ?_;let s:=λj=>Z<|X<|U j;have h:AD s:=(W.R X).R U;let p:=λj=>Q<|U j;have k:AD p:=T.R U;exact dbS.mpr<|Tune.legal_score ((((z.legal_cost.M h).A k).A v).asLegal) λ _=>a.qAV ..
set_option maxHeartbeats 1000000 in
abbrev ink:Printing a.sheets where
 permit:=z.permit
 Y s p m:=(a.xm s p m).obj
 Y₂ s p:=(a.first s p).obj
 Lens s t p:=(a.face s t p).obj
 tray s p q m:=(a.first s p).into<|z.tray s p q m
 cost:=a.tab
 vx x y A:=a.carry (z.vx x y A)<|a.funds.vx x y A
 ev s x:=a.carry (z.ev s x)<|a.funds.ev s x
 br s A:=a.carry (z.br s A)<|a.funds.br s A
 res s t:=a.carry (z.res s t)<|a.funds.res s t
 rad s u:=a.carry (z.rad s u)<|a.funds.rad s u
 vy p x y A:=(a.middle x p).down (a.middle y p)<|z.vy p x y A
 vy₂ p x y A:=(a.glaze x p).down (a.glaze y p)<|z.vy₂ p x y A
 ey s p x:=(a.middle x p).down (a.xm s p .canon)<|z.ey s p x
 resY s t p m:=(a.xm s p m).down (a.xm t p m)<|z.resY s t p m
 radY s p m u:=(a.xm s p m).down (a.xm s p m)<|z.radY s p m u
 fly s p m n A:=(a.xm s p m).down (a.xm s p n)<|z.fly s p m n A
 ey₂ s p x:=(a.glaze x p).down (a.first s p)<|z.ey₂ s p x
 ver₂ s p A:=(a.first s p).down (a.first s p)<|z.ver₂ s p A
 res₂ s t p:=(a.first s p).down (a.first t p)<|z.res₂ s t p
 pour s p q m:=((a.first s p).sub<|z.tray s p q m).down (a.xm s p m)<|z.pour s p q m
 lo s t p:=(a.xm s p .canon).down (a.face s t p)<|z.lo s t p
 hi s t p:=(a.xm t p .canon).down (a.face s t p)<|z.hi s t p
 focus s t u v p:=(a.face s t p).down (a.face u v p)<|z.focus s t u v p
 beam s t p A B:=(a.face s t p).down (a.face s t p)<|z.beam s t p A B
 cut p x y:=(a.middle x p).down (a.middle y p)<|z.cut p x y
 arc p x u v:=(a.middle x p).down (a.middle x p)<|z.arc p x u v
 legal_Y:=c6 λT _ _ _ s p m=>⟨v2 a.wp T,(((a.rh.M s).A p).A m).1.2⟩
 legal_Y₂:=jm λT _ _ s p=>⟨v2 a.wp T,((a.uY.M s).A p).1.2⟩
 legal_Lens:=c6 λT _ _ _ s t p=>⟨v2 a.wp T,(((a.ym.M s).A t).A p).1.2⟩
 legal_tray:=j2 λT _ _ _ _ s p q m=>
  ((((wl.wx.legal_into.M<|wR a.wp).A p).A<|(z.legal_Y₂.M s).A p).A<|(a.uY.M s).A p).A<|(((z.legal_tray.M s).A p).A q).A m
 legal_cost:=a.rN
 legal_vx:=c6 λT h j k x y A=>
  (((a.legal_carry.M x).A y).A<|((z.legal_vx.M x).A y).A A).A (vd λi=>a.funds.vx (h i) (j i)<|k i)
 legal_ev:=jm λT l h s x=>
  (((a.legal_carry.M x).A<|ua s).A<|(z.legal_ev.M s).A x).A (vd λi=>a.funds.ev (l i)<|h i)
 legal_br:=jm λT l k s A=>
  (((a.legal_carry.M<|ua s).A<|ua s).A<|(z.legal_br.M s).A A).A (vd λi=>a.funds.br (l i)<|k i)
 legal_res:=jm λT l o s t=>
  (((a.legal_carry.M<|ua s).A<|ua t).A<|(z.legal_res.M s).A t).A (vd λi=>a.funds.res (l i)<|o i)
 legal_rad:=jm λT l u₀ s u=>
  (((a.legal_carry.M<|ua s).A<|ua s).A<|(z.legal_rad.M s).A u).A (vd λi=>a.funds.rad (l i)<|u₀ i)
 legal_vy:=j2 λT _ _ _ _ p x y A=>
  a.jn p ((z.legal_Vy.M x).A p) ((z.legal_Vy.M y).A p) ((a.ud.M x).A p) ((a.ud.M y).A p)<|(((z.legal_vy.M p).A x).A y).A A
 legal_vy₂:=j2 λT _ _ _ _ p x y A=>
  a.jn p ((z.legal_V₂.M x).A p) ((z.legal_V₂.M y).A p) ((a.qO3.M x).A p) ((a.qO3.M y).A p)<|(((z.legal_vy₂.M p).A x).A y).A A
 legal_ey:=c6 λT _ _ _ s p x=>
  a.jn p ((z.legal_Vy.M x).A p) (wb ((z.legal_Y.M s).A p) Mode.canon) ((a.ud.M x).A p) (wb ((a.rh.M s).A p) Mode.canon)<|((z.legal_ey.M s).A p).A x
 legal_resY:=j2 λT _ _ _ _ s t p m=>
  a.jn p (((z.legal_Y.M s).A p).A m) (((z.legal_Y.M t).A p).A m) (((a.rh.M s).A p).A m) (((a.rh.M t).A p).A m)<|(((z.legal_resY.M s).A t).A p).A m
 legal_radY:=j2 λT _ _ _ _ s p m u=>
  let u₀:=((z.legal_Y.M s).A p).A m;let w:=((a.rh.M s).A p).A m
  a.jn p u₀ u₀ w w<|(((z.legal_radY.M s).A p).A m).A u
 legal_fly:=j2 λT _ _ _ _ s p m n=>vB λT r _ A=>
  let s:=s.R r;let p:=p.R r;let m:=m.R r;let n:=n.R r
  a.jn p (((z.legal_Y.M s).A p).A m) (((z.legal_Y.M s).A p).A n) (((a.rh.M s).A p).A m) (((a.rh.M s).A p).A n)<|((((z.legal_fly.M s).A p).A m).A n).A A
 legal_ey₂:=c6 λT _ _ _ s p x=>
  a.jn p ((z.legal_V₂.M x).A p) ((z.legal_Y₂.M s).A p) ((a.qO3.M x).A p) ((a.uY.M s).A p)<|((z.legal_ey₂.M s).A p).A x
 legal_ver₂:=c6 λT _ _ _ s p A=>
  let u₀:=(z.legal_Y₂.M s).A p;let w:=(a.uY.M s).A p
  a.jn p u₀ u₀ w w<|((z.legal_ver₂.M s).A p).A A
 legal_res₂:=c6 λT _ _ _ s t p=>
  a.jn p ((z.legal_Y₂.M s).A p) ((z.legal_Y₂.M t).A p) ((a.uY.M s).A p) ((a.uY.M t).A p)<|((z.legal_res₂.M s).A t).A p
 legal_pour:=j2 λT _ _ _ _ s p q m=>
  let g:=(((z.legal_tray.M s).A p).A q).A m;let d:=(z.legal_Y₂.M s).A p
  a.jn p ((Obj.Sub.legal_obj.M d).A g) (((z.legal_Y.M s).A p).A m) ((((wb ((wl.wx.legal_sub (b:=a.b)).M p) a.wp).A d).A<|(a.uY.M s).A p).A g) (((a.rh.M s).A p).A m)<|(((z.legal_pour.M s).A p).A q).A m
 legal_lo:=c6 λT _ _ _ s t p=>
  a.jn p (wb ((z.legal_Y.M s).A p) Mode.canon) (((z.legal_Lens.M s).A t).A p) (wb ((a.rh.M s).A p) Mode.canon) (((a.ym.M s).A t).A p)<|((z.legal_lo.M s).A t).A p
 legal_hi:=c6 λT _ _ _ s t p=>
  a.jn p (wb ((z.legal_Y.M t).A p) Mode.canon) (((z.legal_Lens.M s).A t).A p) (wb ((a.rh.M t).A p) Mode.canon) (((a.ym.M s).A t).A p)<|((z.legal_hi.M s).A t).A p
 legal_focus:=j2 λT _ _ _ _ s t u v=>vB λT r _ p=>
  let s:=s.R r;let t:=t.R r;let u:=u.R r;let v:=v.R r
  a.jn p (((z.legal_Lens.M s).A t).A p) (((z.legal_Lens.M u).A v).A p) (((a.ym.M s).A t).A p) (((a.ym.M u).A v).A p)<|((((z.legal_focus.M s).A t).A u).A v).A p
 legal_beam:=j2 λT _ _ _ _ s t p A=>vB λT r _ B=>
  let s:=s.R r;let t:=t.R r;let p:=p.R r;let A:=A.R r;let u₀:=((z.legal_Lens.M s).A t).A p;let w:=((a.ym.M s).A t).A p
  a.jn p u₀ u₀ w w<|((((z.legal_beam.M s).A t).A p).A A).A B
 legal_cut:=c6 λT _ _ _ p x y=>
  a.jn p ((z.legal_Vy.M x).A p) ((z.legal_Vy.M y).A p) ((a.ud.M x).A p) ((a.ud.M y).A p)<|((z.legal_cut.M p).A x).A y
 legal_arc:=j2 λT _ _ _ _ p x u v=>
  let u₀:=(z.legal_Vy.M x).A p;let w:=(a.ud.M x).A p
  a.jn p u₀ u₀ w w<|(((z.legal_arc.M p).A x).A u).A v
abbrev kit:KitParts r.drop:=⟨a.engine,a.paper,a.ink⟩
end Ask
lemma sv{plain}(z:Plates plain){x y}(p)(U:((hO (z.V x)<|z.V y)).Sub):(((hO (z.V₂ x p)<|z.V₂ y p)).hull<|z.red₂ p U.zone).zone=z.red₂ p U.zone:=by
 change _⊓((z.red₂ p<|z.v x).prod<|z.red₂ p<|z.v y)⊔(z.den₂ p).prod (z.den₂ p)=_;rw[<-z.red_den];unfold Chassis.red₂
 rw[<-z.Q.red_prod,<-z.Q.red_prod,inf_eq_left.mpr<|z.Q.red_mono p U.hi,sup_eq_left.mpr<|z.Q.red_mono p U.lo]
lemma wl.wx.gentle{b:wl}{p w}{X:b.Q.H.Obj}(h:b.wx p w X):h.gate.Gentle:=⟨λe k=>h.roll e k,λe k=>h.back e k⟩
namespace Ask
variable{z:Plates false}{r:Scope z.toParams}(a:Ask z r)
lemma qVh(x p){U u}(e:(a.gate x).Matches U u):(a.mE x p).Matches (z.onDouble p U) (a.kit.out.onDouble p u):=by
 rw[wJ];apply(a.ruby x p).test.mpr;rw[Hr,Hr];exact a.b.jU p<|(a.pale x).test.mp e
end Ask
end Low
end EllipticRank
end NumberTheory
end OAI
end
noncomputable section
open OAI.NumberTheory.RankCircuits renaming HX.Obj.prod-> hO
namespace OAI
namespace NumberTheory
namespace EllipticRank
namespace Low
open RankCircuits NSA Pin21 Growth HX Obj Cable
open RankCircuits.Square
namespace Ask
variable{z:Plates false}{r:Scope z.toParams}(a:Ask z r)
lemma qVm(x y p){U u}(e:((a.gate x).prod<|a.gate y).Matches U u):((a.mE x p).prod<|a.mE y p).Matches (((hO (z.V₂ x p)<|z.V₂ y p)).hull<|z.red₂ p U.zone) (((hO (a.kit.out.V₂ x p)<|a.kit.out.V₂ y p)).hull<|a.kit.out.red₂ p u.zone):=by
 rw[wJ,wJ,wv.Lit.xJ];rw[show(a.gate x).prod (a.gate y)=_ from(a.pale x).xJ (a.pale y)] at e
 apply wv.Lit.test _ |>.mpr
 rw[sv z,sv a.kit.out];exact a.b.jU p<|(wv.Lit.test _).mp e
end OAI.NumberTheory.EllipticRank.Low.Ask
end
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA.Pin21
namespace OAI.NumberTheory
namespace RankCircuits.NSA.Pin21
open ShelfModel Transfer Transfer.Prog
universe u
variable{Γ:Type u}{C:Context Γ}
lemma tu{n:qw}{m:Γ->ℕ}(h:Val C n (a:=λ _=>ℕ) m){f:HFin n->qt}{g:(Σ s,Fin<|m s)->ℝ}(k:∀x,Val (extend C x (a:=λs=>Fin<|m s) (show Val C (HFin n) (λs=>Fin<|m s) from by
    exact vC<|w3 h)) (f x) (a:=λ _=>ℝ) g):Val C (hsum f) (a:=λ _=>ℝ)
   (λs=>(FMeasure.count<|@Finset.univ (Fin<|m s)<|vl _).eval λi=>g ⟨s,i⟩):=by
 constructor;intro j s w;have a:Val C (HFin n) (λt=>Fin<|m t):=by exact vC<|w3 h
 have b:=a.get w
 have l:=HMeasure.rep_count b<|HFinset.rep_allS b (inferInstance:wg (HFin n)).out λ _=>inferInstance
 exact rep_heval b l f (λi x=>g ⟨s i,x⟩)
  (λx r y e=>(k x).get (s:=λi=>⟨s<|r i,y i⟩) ⟨C.ext w r,e⟩)
lemma Y5{I J:Obj.{0}}{a b:Γ->Type}(v:Val C I a)(w:Val C J b){f:Arr I J}{u:∀i,a i->b i}{x:I}{y:∀i,a i}(l:Val C f (a:=λi=>a i->b i) u)(k:Val C x (a:=a) y):Val C (ieval f x) (a:=b) (λi=>u i<|y i):=⟨λt=>db2 (v.get t) (w.get t) (l.get t)<|k.get t⟩
lemma ltV{α:Type}[LT α]{x y:fixed α}{f g:Γ->α}(h:Val C x (a:=λ _=>α) f)(k:Val C y (a:=λ _=>α) g):Rel C (x<y) (λt=>f t<g t):=⟨λs=>plt (h.get s)<|k.get s⟩
end RankCircuits.NSA.Pin21
end OAI.NumberTheory
end
noncomputable section
open OAI.NumberTheory.RankCircuits renaming Growth.AlmostEq-> eG,Growth.AlmostLE-> lE,NSA.Legal-> lL,NSA.Pin21.adB1-> aB,NSA.Pin21.askWire-> aW,NSA.Pin21.extend-> pT,NSA.Pin21.prev-> pR,NSA.Pin21.start-> pS,NSA.Rep-> rR,NSA.Scale-> sC,NSA.fixed-> nF,HX.Knobs.prod-> vq,HX.Knobs.id-> q2,NSA.Transfer.Prog.plot_push-> YY2,NSA.Transfer.Prog.plot_read-> YY3
open OAI.NumberTheory.RankCircuits.NSA.Pin21
namespace OAI.NumberTheory.EllipticRank.Casting
open RankCircuits Square Gate Gems FQ NSA Pin21 Growth HX ScaleSeq
open scoped Performance
open OAI.NumberTheory.RankCircuits.NSA.Pin21 OAI.NumberTheory.RankCircuits
namespace Run
variable(z:Run)
namespace Bench
variable{z}(b:z.Bench){S T:z.feed.sig.Wire}
def listen(d:b.GD)(g:z.Via b.R S):(nF ℝ) :=by refine(imB1 (let c1:=Pin21.extend pS z.qr.1 vM;let c2:=Pin21.extend c1 ((b.1).1)<|vC<|v0 (v3)<|wi<|v0 (v3) here;let c3:=Pin21.extend c2 S.1<|vC<|v0 (v3)<|wi<|v0 (v3) vI;let c4:=Pin21.extend c3 b.2<|vC<|v0 (v0 (v3)<|wi<|v0 (v3) vJ) vI;let c5:=Pin21.extend c4 d<|vC<|v0 (v0 (v0 (v3)<|pR vJ) vJ) here;let c6:=Pin21.extend c5 g<|vC<|v0 (v0 (v0 (v3)<|wi<|v0 (v3)<|pR<|pR vJ)<|pR vJ) vJ;c6) _).pick ?_;exact(λρ=>Production.tOh ρ.1.1.1.1.1.2 ρ.1.1.2 ρ.1.2 ρ.2)
private abbrev crowdCtx :=let m:=Pin21.extend pS z.p vM;let n:=Pin21.extend m b.R.val (vC<|w3<|wi<|w3 here)
 Pin21.extend n b.x<|vC<|w4 (wi<|w3 vI) here
lemma qY4 :(eG z.G.v (z.heard b.x<|q2 _) (by refine(imB1 (crowdCtx b) _).pick ?_;exact(λρ=>Production.XM ρ.1.1.2 ρ.2))):=by
 have e:z.heard (z.combine b.x b.x) (Knobs.add b.R) = (by refine(imB1 (crowdCtx b) _).pick ?_;exact(λρ=>Production.XM ρ.1.1.2 ρ.2)):=by
  (refine(w6 (crowdCtx b) _) ?_;rintro⟨⟨⟨_,P⟩,h⟩,k⟩)
  exact vW (· / _)<|P.zjB _ _ (λa b=>a+b)
 have i:=z.size_image b.play<|q2 _;have j:=z.size_image (b.play.combine b.play)<|Knobs.add b.R;rw[dcx] at i;rw[z.cH b.play b.play] at j;change(eG _ ((z.rc b.x⊔z.rc b.x).dim.val) _) at j;rw[sup_idem,e] at j;exact i.symm.trans j
variable[z.qr.OffBook]
open NSA.Transfer NSA.Transfer.Prog NSA.Tiny Filter
set_option maxHeartbeats 390000 in
lemma reflect{d}(l:b.Late d)(g:z.Via b.R S)(low:(lE z.G.v (b.listen d g) 0)):b.Q9 g:=by
 obtain⟨T,f,n,p⟩:=l;let k:=f.pair g
 have le:z.heard b.x (q2 _)+z.heard b.x k ≤
    z.heard b.x f+(by refine(imB1 (crowdCtx b) _).pick ?_;exact(λρ=>Production.XM ρ.1.1.2 ρ.2))+b.listen d g:=by
  have t:=z.score
  let D:=(let o:=Pin21.extend pS z.p vM;
    let Q:=Pin21.extend o b.R.val<|vC<|v0 (v3)<|wi<|v0 (v3) here;let E:=Pin21.extend Q T.val<|vC<|v0 (v3)<|wi<|v0 (v3) vI;let Z:=Pin21.extend E b.x<|vC<|v0 (v0 (v3)<|wi<|v0 (v3) vJ) vI;let V:=Pin21.extend Z f<|vC<|v0 (v0 (v0 (v3)<|wi<|v0 (v3)<|pR vJ) vJ) vI;let J:=Pin21.extend V d<|vC<|v0 (v0 (v0 (v3)<|pR<|pR vJ)<|pR vJ) vI;
    let N:=Pin21.extend J S.val<|vC<|v0 (v3)<|wi<|v0 (v3)<|pR<|pR<|pR vJ;let Y:=Pin21.extend N g<|vC<|v0 (v0 (v0 (v3)<|wi<|v0 (v3)<|pR<|pR<|pR<|pR vJ)<|pR<|pR<|pR vJ) here;
    Y)
  obtain⟨j,q,r⟩:=D.ok;have P:=r.1.1.1.1.1.1.1.2;have R:=r.1.1.1.1.1.1.2;have B:=r.1.1.1.1.1.2;have X:=r.1.1.1.1.2;have F:=r.1.1.1.2;have W:=r.1.1.2;have A:=r.1.2;have G:=r.2;have U:=(show NSA.Rep j z.feed.f _ from zr (zm zk P));have L:=(show NSA.Rep j (q2 (K:=z.feed.knobs) b.R) _ from zr (zm (zm zk U) R));have rt:=(show NSA.Rep j (vq (K:=z.feed.knobs) T S).val _ from zr (zm (zm (zm zk U) B) A));have kt:=(show NSA.Rep j k _ from zr (zm (zm (zm (zm (zm (zm zk U) R) B) A) F) G));have a:=(show NSA.Rep j (z.heard b.x<|q2 b.R) _ from zr (zm (zm (zm (zm (zm zk P) R) R) X) L));have m:=(show NSA.Rep j (z.heard b.x k) _ from zr (zm (zm (zm (zm (zm zk P) R) rt) X) kt));have h:=(show NSA.Rep j (z.heard b.x f) _ from zr (zm (zm (zm (zm (zm zk P) R) B) X) F))
  have c:=(show NSA.Rep j ((imB1 (crowdCtx b)<|nF ℝ).pick (λρ=>Production.XM ρ.1.1.2 ρ.2)) _ from zr (zm (zm (zm zk P) R) X));have e:=(show NSA.Rep j (b.listen d g) _ from zr (zm (zm (zm (zm (zm (zm zk P) R) A) X) W) G));have w:=(tr_readProp _ _ _ _<|zm (zm (zm (zm (zm (zm zk P) R) B) X) F) W).mp p;have v:=(tr_readProp _ _ _ _<|zm zk P).mp t;refine(ple (pa a m)<|pa (pa h c) e).mpr ?_
  filter_upwards [w,v] with i x y
  have:=y.laws;exact Production.StepsTo.bounds x _
 have dim:((z.rc b.x).image k).dim<=((z.rc b.x).image f).dim:=by
  apply dbI.mpr;refine(z.size_image b.play k).le.trans (dd3 ?_ (z.size_image b.play f).symm.le);apply b.qY4.symm.le.absorb low;linarith only[le]
 have e:(z.rc b.x).ker k=(z.rc b.x).ker f:=by
  apply dbw
  · rw[dd7]
    intro x hx;obtain⟨hx,s⟩:=Zone.mem_ker.mp hx;rw[show z.C.act k x=(z.C.act f x).pair (z.C.act g x) from des ..] at s;have hz:=vW Pin.fst s;exact Zone.mem_ker.mpr ⟨hx,by simpa only[dc9,Pin.fst_zero] using hz⟩
  ·linarith only[dim,(z.rc b.x).dim_ker_add_image f,(z.rc b.x).dim_ker_add_image k]
 have m:((z.rc b.x).ker k).contains b.a :=e.symm ▸ Zone.mem_ker.mpr ⟨b.mem,n⟩;have u:=(Zone.mem_ker.mp m).2;rw[show z.C.act k b.a=(z.C.act f b.a).pair (z.C.act g b.a) from des ..] at u;have hz:=vW Pin.snd u;change z.C.act g b.a=0;simpa only[ddr,Pin.snd_zero] using hz
end OAI.NumberTheory.EllipticRank.Casting.Run.Bench
end
noncomputable section
open OAI.NumberTheory.RankCircuits renaming Growth.AlmostEq-> eG,Growth.AlmostLE-> lE,NSA.Legal-> lL,NSA.Obj-> oI,NSA.Pin21.adB1-> aB,NSA.Pin21.askWire-> aW,NSA.Pin21.extend-> pT,NSA.Pin21.prev-> pR,NSA.Pin21.start-> pS,NSA.Rep-> rR,NSA.Scale-> sC,NSA.fixed-> nF,HX.Knobs.id-> q2,NSA.Arr-> Z7,NSA.Pin21.Context-> Z8
alias YY3:=OAI.NumberTheory.RankCircuits.NSA.Transfer.Prog.plot_read
alias YY2:=OAI.NumberTheory.RankCircuits.NSA.Transfer.Prog.plot_push
namespace OAI
namespace NumberTheory
namespace EllipticRank
namespace Low
open RankCircuits NSA Pin21 Growth HX Obj Cable
section
open RankCircuits.Square
namespace Ask
variable{z:Plates false}{r:Scope z.toParams}(a:Ask z r)
set_option maxHeartbeats 500000 in
abbrev P3:Render z r a.kit where
 tune:=a.b.tune
 unit:=rfl
 one:=rfl
 V:=a.gate
 V₂:=a.mE
 gentle_V₂ x p:=(a.glaze x p).gentle
 Vy x p:=(a.middle x p).gate
 gentle_Vy x p:=(a.middle x p).gentle
 Y s p m:=(a.xm s p m).gate
 gentle_Y s p m:=(a.xm s p m).gentle
 Y₂ s p:=(a.first s p).gate
 gentle_Y₂ s p:=(a.first s p).gentle
 Lens s t p:=(a.face s t p).gate
 gentle_Lens s t p:=(a.face s t p).gentle
 film:=a.film
 tray s p q m:=(a.first s p).bV<|z.tray s p q m
 cost:=a.zBF
 permit:=rfl
 vx x y A:=a.RO (z.vx x y A)<|a.funds.vx x y A
 ev s x:=a.RO (z.ev s x)<|a.funds.ev s x
 br s A:=a.RO (z.br s A)<|a.funds.br s A
 res s t:=a.RO (z.res s t)<|a.funds.res s t
 rad s u:=a.RO (z.rad s u)<|a.funds.rad s u
 vy p x y A:=(a.middle x p).H6 (a.middle y p)<|z.vy p x y A
 vy₂ p x y A:=(a.glaze x p).H6 (a.glaze y p)<|z.vy₂ p x y A
 ey s p x:=(a.middle x p).H6 (a.xm s p .canon)<|z.ey s p x
 resY s t p m:=(a.xm s p m).H6 (a.xm t p m)<|z.resY s t p m
 radY s p m u:=(a.xm s p m).H6 (a.xm s p m)<|z.radY s p m u
 fly s p m n A:=(a.xm s p m).H6 (a.xm s p n)<|z.fly s p m n A
 ey₂ s p x:=(a.glaze x p).H6 (a.first s p)<|z.ey₂ s p x
 ver₂ s p A:=(a.first s p).H6 (a.first s p)<|z.ver₂ s p A
 res₂ s t p:=(a.first s p).H6 (a.first t p)<|z.res₂ s t p
 lo s t p:=(a.xm s p .canon).H6 (a.face s t p)<|z.lo s t p
 hi s t p:=(a.xm t p .canon).H6 (a.face s t p)<|z.hi s t p
 focus s t u v p:=(a.face s t p).H6 (a.face u v p)<|z.focus s t u v p
 beam s t p A B:=(a.face s t p).H6 (a.face s t p)<|z.beam s t p A B
 cut p x y:=(a.middle x p).H6 (a.middle y p)<|z.cut p x y
 arc p x u v:=(a.middle x p).H6 (a.middle x p)<|z.arc p x u v
 pour s p q m:=by
  have h:=((a.first s p).sub<|z.tray s p q m).H6 (a.xm s p m)<|z.pour s p q m;rw[wl.wx.xx]at h;exact h
 slice:=a.slice
 double:=a.qVh
 red_pair:=a.qVm
lemma qUl(x y M)(k:Descends (z.V x) (z.V y) (a.grid.strut M)):∃h:Descends (a.sheets.V x) (a.sheets.V y) (a.XJ.strut M),(a.gate x).Maps (a.gate y) k.hom h.hom:=⟨_,(a.pale x).maps (a.pale y) (a.XJ.strut M) k⟩
lemma crew:Crew a.kit.out:=by
 let:=a.pages
 exact {
  fly_mask_le:=fun {s p m} hs hp hm U f=>(a.xm s p m).stable (a.P3.fly s p m m _) (λW=>z.fly_mask_le hs hp hm W f) U
  Y_off:=λh p m=>a.qFa h p m
  ht_v:=λx=>a.b.VZ (a.Gb x) (a.EJ x) (z.ht_v x)
  vx_desc:=fun {x y A} h=>
   let ⟨k,e⟩:=z.vx_desc<|a.P3.pass h
   ⟨_,(a.P3.vx x y A).eq ((a.pale x).maps (a.pale y) (a.engine.track A) k) e⟩
  vy₂_desc:=fun {p x y A} hp h=>by
   obtain⟨k,e⟩:=z.vy₂_desc hp<|a.P3.pass h
   have m:(a.mE x p).Maps (a.mE y p) (z.vy₂ p x y A) (a.kit.out.vy₂ p x y A):=a.P3.vy₂ p x y A
   rw[wJ,wJ]at m;exact⟨_,m.eq ((a.ruby x p).maps (a.ruby y p) (a.engine.track A) k) e⟩
 }
lemma zdP:Pages a.kit.out:=letI:=a.pages;a.P3.pages a.crew
lemma ht_MM(s x y A):(lE r.L.v ((a.kit.out.height<|a.kit.out.MM s x y A).val) (z.height (z.MM s x y A)/z.unit).val):=by
 have m:=((a.P3.ev s x).prod<|a.P3.ev s y).preimage
  (a.P3.br s A).graph
 have h:(a.P3.V x).prod (a.P3.V y)=_:=(a.pale x).xJ<|a.pale y;rw[h]at m;have k:=(wv.Lit.test _).mp m;exact a.b.beat ⟨k.has,a.funds.mm s x y A⟩ k
lemma h3(i):a.qDJ (a.menu i):=⟨a.IS (a.range i).1 (a.range i).2,a.funds.menu i⟩
def card(i:a.S):a.kit.out.C.Zone a.wp:=a.b.ice _<|a.h3 i
lemma qOm:lL a.card:=by
 exact vD λT i x=>((a.b.pf.M<|wR a.wp).A<|a.legal_menu.M x).A
  (vd λj=>a.h3<|i j)
lemma qHT(i):a.b.pale.Hit (a.menu i) (a.card i):=a.b.Re _
lemma observe(i x):(a.gate x).Matches (z.restrict (a.menu i) x) (a.kit.out.restrict (a.card i) x):=by
 let c:=a.qHT i;let v:=a.EJ x;let d:=a.nO;let w:=z.restrict (a.menu i) x;have e:=(a.pale x).has w;apply(a.pale x).test.mpr;refine⟨e,?_⟩
 have h:a.b.white (a:=a.wp) w.zone = a.b.white (a.menu i)⊓a.b.white (z.v x)⊔a.b.white z.den:=dc0 λj=>by
   rw[a.b.f7 e,Film.aO,Film.frame_inf,a.b.f7 c.has,a.b.f7 v.has,a.b.f7 d.has];rfl
 change wj (a.b.white (a:=a.wp) w.zone) _;rw[h];exact(c.N2.inf v.N2).sup d.N2
lemma good(i)(h:GoodCut z a.grid (a.menu i)):GoodCut a.kit.out a.XJ (a.card i):=let e:=a.qHT i
 a.P3.good h (a.observe i) (a.b.VZ (a.h3 i) e h.ht)
  (λA=>e.carries (a.engine.track A) e<|h.track A)
  (λM=>e.carries (a.XJ.strut M) e<|h.strut M)
def roof:=a.b.s.spool.roof a.b.t a.wp
lemma qjT:Bounded a.kit.out a.XJ a.W a.roof:=by
 have k:=a.IS a.den_le vF
 have h:a.b.pale.Hit a.top a.roof:=by
  refine⟨k,?_⟩
  have e:a.b.pale.echo (a:=a.wp) a.top=⊤ :=dc0 λ _=>(a.b.f7 k _).trans a.fc.symm;rw[e];exact wq.lM
 refine⟨λ _=>wq.roof_all _,a.b.VZ ⟨k,a.funds.top⟩ h a.bounded.zero,λA=>a.nO.carries (a.engine.track A) a.nO<|a.bounded.den_track A,λ _=>wq.roof_all _,λ _=>wq.roof_all _,?_⟩;have span:=h.span;rw[show(a.b.pale.room a.wp).d=z.den from a.d_eq]at span;rw[show a.kit.out.den=⊥ from rfl,Zone.dim_bot,sub_zero];exact span.eq (a.P3.S6<|a.P3.tune.fix_res a.mod) a.bounded.dimension
abbrev win:Outcome a where
 b:=a.kit
 pages:=a.zdP
 render:=a.P3
 discount:=a.qu0
 grid:=a.XJ
 menu:=a.card
 legal_menu:=a.qOm
 menu_matches:=a.observe
 good:=a.good
 top:=a.roof
 top_all:=wq.roof_all
 bounded:=a.qjT
 total:=a.P3.total a.total
 strut:=a.qUl
 ht_MM:=a.ht_MM
end Ask
end
namespace wl
variable(b:wl){a c:b.W}
lemma warm:b.H.Wealth:=inferInstance
variable{I:oI.{3}}{A:I->b.W}{u:∀i,b.C.Zone (A i)}
lemma c7(h:Petit A)(k:Richly u):Penalty (λi=>b.ht<|u i):=by obtain⟨_,g,l,j,rfl⟩:=h.factor;exact b.sB _ _ (rich_zone_iff.mp k).2 (dcF g) j
lemma rich_red'{p:I->b.P}(h:Petit A)(k:Richly u)(s:Petit p):Richly (λi=>b.red (p i)<|u i):=by
 refine rich_zone_iff.mpr ⟨h,?_⟩
 have:∃P:Probe,∃g:(Arr I P),∃v:P->b.W,∃w:P->b.P,lL v/\lL w/\(A=λi=>v<|g i)/\p=λi=>w (g i):=
  let ⟨_,f,g,e⟩:=(h.small.and s.small).factor
  ⟨_,g,_,_,(h.pull f<|dcF f).legal,(s.pull f<|dcF f).legal,
   funext λi=>(eq_of_heq (e i).1).symm,funext λi=>(eq_of_heq (e i).2).symm⟩
 obtain⟨_,g,_,_,j,l,rfl,rfl⟩:=this;exact b.rich_red _ _ _ (dcF g) j l (rich_zone_iff.mp k).2
end wl
open RankCircuits.Square
lemma solve{z:Plates false}{r:Scope z.toParams}(a:Ask z r):∃o:Outcome a,o.b.out.Solvent:=⟨a.win, {stock:=inferInstanceAs a.b.C.FullStock,warm:=a.b.warm,height:=a.b.c7,red₂:=a.b.rich_red'}⟩
end OAI.NumberTheory.EllipticRank.Low
namespace OAI.NumberTheory.EllipticRank.Forge
open FQ Gems RankCircuits NSA Pin21 Growth Flow Press Engine HX.Knobs
section
variable{z:Input}{a b:z.sig.Wire}
namespace Batch
open NSA.Transfer NSA.Transfer.Prog NSA.Tiny NSA.ShelfModel Filter
variable{x:Batch (prod a b)}(ω:q7)
section
variable{j:NSA.ShelfModel.Stage}{F:Sample->Frame}{A B:∀i,Shape (F i).g}{X:∀i,Bundle (F i).C.tokens (A i)}{U:∀i,(A i).Hom (B i)}{d:Batch a}
set_option maxHeartbeats 310000 in
private lemma rB{f:z.sig.Arr b a}{y:Batch b}{Y:∀i,Bundle (F i).C.tokens<|B i}{M:∀i,(B i).Hom<|A i}(hf:rR j z.f F)(ha:rR j a.val A)(u:rR j b.val B)(hd:rR j d X)(v:rR j y Y)(hm:rR j f M):rR j (d.fringe y f).one.reader (λi w=>((F i).reader.table w).fare none (.tap ((X i).prod<|Y i).ctx 1 (liftHom (a:=(A i).prod<|B i) (b:=A i) (LinearMap.fst (F i).g.𝕜 (A i).Sig (B i).Sig-(M i).comp (LinearMap.snd (F i).g.𝕜 (A i).Sig (B i).Sig))))):=by
 have h:rR j (prod a b).val (λi=>(A i).prod<|B i):=zr<|zm (zm (zm zk hf) ha) u
 have k:rR j (d.pair y) (λi=>(X i).prod<|Y i):=zr<|zm (zm (zm (zm (zm zk hf) ha) u) hd) v;have l:rR j (fst a b) (λi=>LinearMap.fst (F i).g.𝕜 (A i).Sig (B i).Sig):=zr<|zm (zm (zm zk hf) ha) u;have s:rR j (snd a b) (λi=>LinearMap.snd (F i).g.𝕜 (A i).Sig (B i).Sig):=zr<|zm (zm (zm zk hf) ha) u;have r:=(show rR j (f.comp<|snd a b) _ from zr (zm (zm (zm (zm (zm (zm zk hf) h) u) ha) hm) s));have t:=(show rR j (delta f) _ from zr (zm (zm (zm (zm (zm zk hf) h) ha) l) r));exact qPw hf h ha k t
end
private structure j4(x:Batch (prod a b))(w:Oracle.Worlds):Prop where
 rate: |x.stage.rateRead w-(x.low.batch.stage.rateRead w+x.high.batch.stage.rateRead w)| ≤ z.M⁻¹
 proj: |(x.scan<|snd a b).one.reader w-x.high.batch.stage.rateRead w| ≤ z.M⁻¹
 absImg:(x.high.batch.fringe x<|snd a b).one.reader w<=x.high.batch.stage.rateRead w+slack (prod a b)
 absKer:(x.fringe x.low.batch<|inl a b).one.reader w<=x.stage.rateRead w+slack (prod a b)
set_option maxHeartbeats 320000 in
lemma qlb{j:NSA.ShelfModel.Stage}{F:Sample->Frame}{A B:∀i,Shape (F i).g}{w:Oracle.Worlds}{W:Sample->Oracle.World}{X:∀i,Bundle (F i).C.tokens<|(A i).prod<|B i}(hf:rR j z.f F)(ha:rR j a.val A)(o:rR j b.val B)(Q:rR j x X)(E:rR j w W)(R:rR j x.low (λi=>Pick.k (F i)<|X i))(T:rR j x.high (λi=>Pick.i (F i)<|X i))(Z:∀ᶠ i in base j,Pick.Cut (F i) (X i)<|(F i).reader.table<|W i):j4 x w:=by
 have r:rR j (prod a b).val (λi=>(A i).prod<|B i):=zr<|zm (zm (zm zk hf) ha) o;have p:rR j x.low.batch (λi=>(Pick.k (F i)<|X i).batch):=dU hf ha R;have d:rR j x.high.batch (λi=>(Pick.i (F i)<|X i).batch):=dU hf o T;have l:rR j (snd a b) (λi=>LinearMap.snd (F i).g.𝕜 (A i).Sig (B i).Sig):=zr<|zm (zm (zm zk hf) ha) o;have t:rR j (inl a b) (λi=>LinearMap.inl (F i).g.𝕜 (A i).Sig (B i).Sig):=zr<|zm (zm (zm zk hf) ha) o;have u:=db2 (rep_std j Oracle.World) (rep_std j ℝ) (tb hf r Q) E;have v:=db2 (rep_std j Oracle.World) (rep_std j ℝ) (tb hf ha p) E;have y:=db2 (rep_std j Oracle.World) (rep_std j ℝ) (tb hf o d) E;have i:=db2 (rep_std j Oracle.World) (rep_std j ℝ) (rB hf o r d Q l) E;have k:=db2 (rep_std j Oracle.World) (rep_std j ℝ) (rB hf r ha Q p t) E;have e:=db2 (rep_std j Oracle.World) (rep_std j ℝ) (qPw hf r o Q l) E
 have m:rR j z.M (λi=>((F i).s.M:ℝ)):=zr<|zm zk hf;have q:=Lift.rep_map (λx:ℝ=>x⁻¹) m;have vol:rR j (z.sz<|prod a b) (λi=>((A i).prod<|B i).vol):=zr<|zm (zm zk hf) r;have n:rR j z.Gbig (λi=>((F i).s.G:ℝ)):=zr<|zm zk hf;have h:=Lift.rep_map₂ (λx y:ℝ=>x+y) q<|Lift.rep_map₂ (λx y:ℝ=>x/y) vol n;constructor
 · exact(ple (kt (Lift.rep_map₂ (λx y:ℝ=>x-y) u
    (Lift.rep_map₂ (λx y:ℝ=>x+y) v y))) q).mpr (Z.mono λ _ c=>c.rate)
 · exact(ple (kt<|Lift.rep_map₂ (λx y:ℝ=>x-y) e y) q).mpr
    (Z.mono λ _ c=>c.proj)
 ·exact(ple i<|Lift.rep_map₂ (λx y:ℝ=>x+y) y h).mpr (Z.mono λ _ c=>c.abs_img)
 ·exact(ple k<|Lift.rep_map₂ (λx y:ℝ=>x+y) u h).mpr (Z.mono λ _ c=>c.abs_ker)
set_option maxHeartbeats 175000 in
private lemma x1{w}(h:x.cutting w):j4 x w:=by let D:=gj x;let l:=extend D w vM;obtain⟨j,t,r⟩:=l.ok;let F:=λi=>(t i).1.1.1.1.2;let A:=λi=>(t i).1.1.1.2;let B:=λi=>(t i).1.1.2;let X:=λi=>(t i).1.2;let W:=λi=>(t i).2;have s:rR j z.f F:=r.1.1.1.1.2;have u:rR j a.val A:=r.1.1.1.2;have v:rR j b.val B:=r.1.1.2;have p:rR j x X:=r.1.2;have q:rR j w W:=r.2;have y:rR j x.low (λi=>Pick.k (F i)<|X i):=zr<|D.sound r.1;have c:rR j x.high (λi=>Pick.i (F i)<|X i):=zr<|D.sound r.1;have d:=(tr_readProp _ _ _ _<|l.sound r).mp h;exact qlb s u v p q y c d
set_option maxHeartbeats 300000 in
lemma quL(h:x.Ready):(x.sale ω h).dim = (x.low.batch.sale ω h.low).dim+(x.high.batch.sale ω h.high).dim:=by refine lK (xo ..) ((xo ..).add (xo ..)) (PS h) ?_;intro w k;rw[Arr.add_apply];exact(x1 k).rate
set_option maxHeartbeats 300000 in
lemma high_eq(h:x.Ready):x.high.batch.sale ω h.high=(x.sale ω h).image (snd a b):=by
 symm;apply dbw
 · rw[<-LQ]
   refine yW (qJ ..).reads (xo ..) (PS h) (prod a b) ?_;exact λ _ k=>(x1 k).absImg
 · refine ge_of_eq (lK (dX ..).reads (xo ..) (PS h) ?_)
   exact λ _ k=>(x1 k).proj
set_option maxHeartbeats 300000 in
lemma low_eq(h:x.Ready):(x.low.batch.sale ω h.low).image (inl a b)=(x.sale ω h).ker (snd a b):=by
 apply dbw
 · have j:(x.low.batch.sale ω h.low).image (inl a b)<=x.sale ω h:=by
    rw[<-LQ];refine yW (qJ ..).reads (xo ..) (PS h) (prod a b) ?_;exact λ _ k=>(x1 k).absKer
   rw[HX.Zone.image_le_iff]at *
   intro p hp;exact HX.Zone.mem_ker.mpr ⟨j hp,by simp⟩
 · rw[HX.dim_isWeight.image_retract _ _ (fst a b) (by(refine(w6 (ub a b) _) ?_;intro _);rfl)]
   apply le_of_eq;apply add_right_cancel (b:=((x.sale ω h).image<|snd a b).dim);rw[HX.Zone.dim_ker_add_image,<-high_eq,quL]
end Batch
end
section
open HX
section
variable{G:sC}{S:Sig G}{M:HX G S}{a b:S.Wire}
lemma zxF(U:M.Zone a)(f:S.Arr a b):(U.prod ⊥).image ((fst a b).pair (f.comp (fst a b)-snd a b))= U.image ((q2 _).pair f):=by apply Zone.ext;intro p;simp only[db6,Pin.exists_pair,Zone.mem_prod,Zone.mem_bot,dc9,ddr];simp[act_comp]
private lemma ker_proj(U:M.Zone a)(f:S.Arr a b):((U.image<|(q2 _).pair f).ker<|snd a b).image (fst a b)=U.ker f:=by apply Zone.ext;intro p;simp only[db6,Zone.mem_ker];simp
end
def reflect{g:Grid}{a b:Shape g}(f:a.Hom b):(a.prod b).Iso (a.prod b):=let r:=(LinearMap.fst ..).prod (f.comp (LinearMap.fst ..)-LinearMap.snd ..);have inv(x):r (r x)=x:=Prod.ext rfl (sub_sub_cancel ..)
 { __:=r,invFun:=r,left_inv:=inv,right_inv:=inv }
variable{z:Input}{a b:z.sig.Wire}
namespace Batch
open HX Transfer.Prog
variable(x:Batch a)(f:z.sig.Arr a b)
abbrev cR(f:z.sig.Arr a b)(y:Batch (prod a b)):=let d:=pT (ub a b) f (vC<|v0 (w4 vJ vI) here)
 extend d y<|vC<|v0 (w3 qh3)<|vL (v0 (w4 qh3 vJ) vI) rfl vT
set_option maxHeartbeats 245000 in
def gh(f:z.sig.Arr a b)(y:Batch (prod a b)):Batch (prod a b):=(by
  refine(imB1 (cR f y) _ (d:=?_)).pick ?_
  · constructor;apply vC;apply v0;apply v0;apply v3;exact qh4
    apply vL
    iterate 3 apply v0
    apply v3;exact qh4;exact qh3;exact vJ
    all_goals rfl
  exact λρ=>ρ.2.turn<|reflect ρ.1.2)
set_option maxHeartbeats 245000 in
private lemma r9(f:z.sig.Arr a b)(y:Batch (prod a b)):(gh f y).depth=y.depth:=by refine(w6 (cR f y) _) ?_;intro _;rfl
set_option maxHeartbeats 245000 in
lemma p8(f:z.sig.Arr a b)(y:Batch (prod a b))(h:y.Ready):(gh f y).Ready:=by apply h.project;refine(w6 (cR f y) _) ?_;intro _;exact⟨_,.of_reindex (Bundle.turnView ..).symm⟩
def chart:Batch (prod a b):=gh f<|x.pair<|pad b
lemma qOq:lL (@chart z):=by
 refine vD λ _ A ha=>vB λ _ j B hb=>vB λ _ k y hy=>vB λI m f hf=>?_;have u:=((ha.R j).R k).R m;have v:=(hb.R k).R m;have b:=(legal_pad (z:=z) I).A v
 exact YY3 _ _ _<|YY2 _ _ (YY2 _ _ (YY2 _ _ (YY2 _ _ constPlot u) v) hf)<|YY3 _ _ _<|YY2 _ _ (YY2 _ _ (YY2 _ _ (YY2 _ _ constPlot u) v)<|hy.R m) b
@[simp] theorem qtr:(x.chart f).depth=x.depth:=by unfold chart;rw[r9,Tz,yj,max_eq_left x.depth_nn]
lemma Ready.chart{x:Batch a}(h:x.Ready)(f:z.sig.Arr a b):(x.chart f).Ready:=p8 f _<|h.pair<|wu b
variable(ω:q7)(v:Mode z)
set_option maxHeartbeats 420000 in
private lemma ra(f:z.sig.Arr a b)(y:Batch (prod a b))(h:y.Ready):(gh f y).pane ω v (p8 f y h)= (y.pane ω v h).image ((fst a b).pair (f.comp (fst a b)-snd a b)):=by
 refine Shows.eq ((shows ω v _<|p8 f y h).same ?_)<|(y.shows ω v h).image _;refine(w7 (pT (cR f y) v<|vC<|w3 qh4) _) ?_;intro K;dsimp only;refine⟨Bundle.turnView _ _,λ _=>rfl,by simp[Kiln.glass,Mold.map];exact .refl _,?_⟩
 exact λu=>funext λj=>((reflect K.1.1.2).apply_symm_apply _).symm
set_option maxHeartbeats 240000 in
lemma se(h:x.Ready):(x.chart f).pane ω v (h.chart f)=(x.pane ω v h).image ((q2 _).pair f):=by refine(ra ω v f _<|h.pair<|wu b).trans ?_;rw[Cj ω v h<|wu b,uf];exact zxF ..
lemma Bn(h:x.Ready):(x.chart f).sale ω (h.chart f)=(x.sale ω h).image ((q2 _).pair f):=se ..
def gL:=(x.chart f).low
def Q03:=(x.chart f).high
lemma qQp:lL (@gL z):=by
 refine vD λ _ A ha=>vB λ _ j B hb=>vB λ _ k y hy=>vB λI m f hf=>?_;have u:=((ha.R j).R k).R m;have v:=(hb.R k).R m
 exact YY3 _ _ _<|YY2 _ _ (YY2 _ _ (YY2 _ _ constPlot u) v)<|((((qOq (z:=z) I).A u).A v).A<|hy.R m).A hf
lemma qQo:lL (@Q03 z):=by
 refine vD λ _ A ha=>vB λ _ j B hb=>vB λ _ k y hy=>vB λI m f hf=>?_;have u:=((ha.R j).R k).R m;have v:=(hb.R k).R m
 exact YY3 _ _ _<|YY2 _ _ (YY2 _ _ (YY2 _ _ constPlot u) v)<|((((qOq (z:=z) I).A u).A v).A<|hy.R m).A hf
@[simp] theorem Vz:(x.Q03 f).depth=x.depth+1:=by simp[Q03]
@[simp] theorem qtB:(x.gL f).depth=x.depth+1:=by simp[gL]
lemma Ready.Q03{x:Batch a}(h:x.Ready)(f:z.sig.Arr a b):(x.Q03 f).Ready:=(h.chart f).high
lemma Ready.gL{x:Batch a}(h:x.Ready)(f:z.sig.Arr a b):(x.gL f).Ready:=(h.chart f).low
lemma Dn(h:x.Ready):(x.Q03 f).batch.sale ω (h.Q03 f)=(x.sale ω h).image f:=by
 unfold Q03;rw[high_eq ω<|h.chart f,x.Bn f ω h,<-dbv];congr 1
 (refine(w6 (aB (ub a b) f) _) ?_;intro _);rfl
lemma lA(h:x.Ready):(x.gL f).batch.sale ω (h.gL f)=(x.sale ω h).ker f:=by rw[<-ker_proj,<-x.Bn f ω h,<-low_eq,<-dbv];rw[show(fst a b).comp (inl a b)=q2 _ from by(refine(w6 (ub a b) _) ?_;intro _);rfl,dcx];rfl
lemma EY(h:x.Ready):(x.Q03 f).batch.zone (h.Q03 f)=(x.zone h).image f:=Dn ..
lemma FY(h:x.Ready):(x.gL f).batch.zone (h.gL f)=(x.zone h).ker f:=lA ..
def press:=x.Q03<|q2 _
@[simp] theorem Uz:x.press.depth=x.depth+1:=Vz ..
lemma Ready.press{x:Batch a}(h:x.Ready):x.press.Ready:=h.Q03 _
lemma zts(h:x.Ready):x.press.batch.sale ω h.press=x.sale ω h:=(Dn ..).trans (dcx ..)
lemma bj(h:x.Ready):x.press.batch.zone h.press=x.zone h:=zts ..
end Batch
end
section
variable{z:Input}
section
variable{a b:z.sig.Wire}
section
open Transfer.Prog
lemma p1{P:Probe}{Γ:Type _}{C:P->Z8 Γ}{I:P->Obj}{A:Γ->Type _}{v:∀i,Val (C i) (I i) A}{f:∀t,A t}(h:Plot (λi=>(C i).e)):Plot (λi=>Image.pick (C:=C i) (I:=I i) ⟨A,v i⟩ f):=by unfold Image.pick;exact vm Γ A f h
namespace Plan
variable(E:Plan a)
def mint:Stamp a:=(E.load.gL E.probe).batch.Q03 E.read
open FiniteEnum
lemma qmI:lL (@probe z):=by
 refine vD λ _ a ha=>vB λI j E h=>?_;have u:=ha.R j;have f:=((qOZ (z:=z) I).A u).A h;unfold probe;let l:=λi:I=>fgG z (fgS z (extend pS z.2 vM) (E i).i8 here) (E i).g vI;let p:=λi:I=>im (l i) (z.Map (E i).input (E i).query) (d:=by constructor;apply vC;(iterate 3 apply v0);apply v3;exact vJ;exact(wi<|w4 vJ vI);exact(wi<|w4 vJ here))
 have s:Plot (λi=>(l i).e):=vU _ _ (vU _ _ (v2 _ I) f) h.1;have k:=p1 (P:=I) (Γ:=(r:(t:(_:Unit)×Frame)×Finset (letters t.2).Key)×(letters r.1.2).Guard) (C:=l) (I:=λi=>z.Map (E i).input (E i).query) (v:=λi=>(p i).val) (f:=λρ=>Parcel.ZX ρ.1.2 ρ.2) s;exact k
private lemma xq:lL (@input z):=by refine vD λ _ a ha=>vB λI j E h=>?_;have u:=ha.R j;have f:=((qOZ (z:=z) I).A u).A h;exact vm _ _ _<|vU _ _ (v2 _ I) f
lemma qmJ:lL (@query z):=by refine vD λ _ a ha=>vB λI j E h=>?_;have u:=ha.R j;exact vm _ _ _<|vU _ _ (v2 _ I) h.1
lemma legal_mint:lL (@mint z):=by
 refine vD λ _ A ha=>vB λI r E h=>?_;have u:=ha.R r;have b:=((xq (z:=z) I).A u).A h;have q:=((qmJ (z:=z) I).A u).A h;have f:=((legal_load (z:=z) I).A u).A h;have g:=((qmI (z:=z) I).A u).A h;have y:=((((Batch.qQp (z:=z) I).A b).A q).A f).A g
 have x:Plot (λi=>((E i).load.gL (E i).probe).batch):=YY3 _ _ _<|YY2 _ _ (YY2 _ _ constPlot b) y
 exact((((Batch.qQo (z:=z) I).A b).A u).A x).app
  (((legal_read (z:=z) I).A u).A h)
lemma BW:E.mint.Ready:=Batch.Ready.Q03 (E.zW.gL _) _
lemma zto(ω:q7):E.mint.batch.sale ω E.BW=(Slice ω<|cold z).zone E:=by unfold mint;rw[Batch.Dn _ _ _<|E.zW.gL _,E.load.lA _ _ E.zW];exact(((E.load.shows _ _ E.zW).ker E.probe).image E.read).eq (E.qth ω).shows
lemma su:E.mint.batch.zone E.BW=(Lab.cold z).zone E:=zto ..
end Plan
lemma fW{P:Obj}[Testable P]{a:P->z.sig.Wire}{U:∀p,(C z).Zone<|a p}(ha:lL a)(hu:lL U):∃(s:∀p,Stamp<|a p) (h:∀p,(s p).Ready),lL s ∧ U=λp=>(s p).batch.zone (h p):=by
 obtain⟨E,e,rfl⟩:=(Lab.cold z).present hu
 exact⟨_,λp=>(E p).BW,vD λI _ k=>((Plan.legal_mint (z:=z) I).A<|ha.M k).A<|e.M k,
  funext λp=>(E p).su.symm⟩
lemma Dk{P:Obj}[Testable P]{a:P->z.sig.Wire}{U:∀p,(C z).Zone<|a p}(ha:lL a)(hu:lL U):∃(x:∀p,Batch<|a p) (h:∀p,(x p).Ready),lL x ∧ U=λp=>(x p).zone (h p):=by
 obtain⟨s,h,j,rfl⟩:=fW ha hu
 exact⟨_,h,vD λI _ k=>YY3 _ _ _<|YY2 _ _ (YY2 _ _ constPlot<|ha.M k)<|j.M k,rfl⟩
lemma IW(U:(C z).Zone a):∃(s:Stamp a) (h:s.Ready),U=s.batch.zone h:=let ⟨E,e⟩:=(Lab.cold z).rep U
 ⟨_,E.BW,e.trans E.su.symm⟩
def wT(U:(C z).Zone a):=(IW U).choose
lemma xT(U:(C z).Zone a):(wT U).Ready:=(IW U).choose_spec.choose
@[simp] theorem Ir (U:(C z).Zone a):(wT U).batch.zone (xT U)=U:=(IW U).choose_spec.choose_spec.symm
lemma rep(U:(C z).Zone a):∃(x:Batch a) (h:x.Ready),U=x.zone h:=⟨_,_,(Ir U).symm⟩
lemma vol_bound(U:(C z).Zone a):U.dim<=z.G.res (z.sz a):=by obtain⟨x,h,rfl⟩:=rep U;erw[Batch.zone,Batch.QE];exact x.rate_le h _
end
section
open Classical
section
open Transfer.Prog
namespace Stamp
def Valid(d:qt)(s:Stamp a):=s.Fits/\s.depth<=d
def cB(d:qt)(s:Stamp a):Stamp a:=if s.Valid d then s else pad a
lemma Valid.ready{s:Stamp a}{d}(h:s.Valid d)(hd:(Grow 2 d z.A)):s.Ready:=s.ready h.1<|(q4 s.depth_nn h.2).trans hd
lemma valid{s:Stamp a}(h:s.Ready){d}(hd:s.depth<=d):s.Valid d:=⟨Batch.Ready.fits h,hd⟩
lemma Rq{d}(hd:0<=d)(s:Stamp a):(s.cB d).Valid d:=by
 unfold cB
 split;assumption
 exact⟨uk,by simpa⟩
def encode(F:Frame)(a:Shape F.g):Coin F a ↪ ℕ:=by have:=F.key_small;have(t:F.C.Tok):Finite (t.shape.Iso a):=Shape.finite_iso _ _;have e:=Countable.exists_injective_nat<|Coin F a;exact⟨e.choose,e.choose_spec⟩
def number(s:Stamp a):qw:=by refine(imB1 (aB (aB (aB pS z.2) a.1) s) _).pick ?_;exact λR=>DFunLike.coe (encode R.1.1.2 R.1.2) R.2
def tR(a:z.sig.Wire)(n:qw):Stamp a:=by refine(imB1 (aB (aB (aB (aB pS z.f) a.val)<|pad a) n) _).pick ?_;exact λR=>letI:=Nonempty.intro R.1.2;Function.invFun (encode R.1.1.1.2 R.1.1.2) R.2
@[simp] theorem qZT (s:Stamp a):tR a s.number=s:=by
 (refine(w6 (aB (aB (aB (aB pS z.f) a.val)<|pad a) s) _) ?_;rintro⟨K,s⟩)
 have:=Nonempty.intro s;exact Function.leftInverse_invFun (encode K.1.1.2 K.1.2).injective s
open NSA.ShelfModel NSA.Transfer Filter
private lemma rb{P:Obj}[tp:Testable P](e:Nonempty P)(g:Arr P qt):∃p,∀q,g q<=g p:=by
 obtain⟨j,Y,h⟩:=exists_rep_hy P;obtain⟨r,G,k⟩:=(dcR h<|rep_std j ℝ).exists_rep g;have l:=h.reidx r;have f:=(rep_finite l).mp tp.finite.out;have v:=(tr_nonempty _ _ l).mp e;refine(tr_ex _ _ _ (λi p=>∀q,G i q<=G i p) l ?_).mpr ?_
 · intro p s u m
   refine tr_all _ _ _ _ (l.reidx s) ?_;intro q t a n
   exact ple (db2 ((l.reidx s).reidx t) (rep_std t.stage ℝ) ((k.reidx s).reidx t) n)
    (db2 ((l.reidx s).reidx t) (rep_std t.stage ℝ) ((k.reidx s).reidx t)<|m.reidx t)
 filter_upwards [f,v]with i a b
 exact Finite.exists_max<|G i
lemma t4:lL (@batch z):=by refine vD λ _ _ h=>vB λ _ j _ u=>?_;exact YY3 _ _ _<|YY2 _ _ (YY2 _ _ constPlot<|h.R j) u
set_option maxHeartbeats 580000 in
lemma qmA:lL (@tR z):=by
 refine vD λ _ A ha=>vB λI j n hn=>?_;have u:=ha.R j;have p:=(legal_pad (z:=z) I).A u
 exact YY3 ((ρ:(ρ:(ρ:(_:Unit)×Frame)×Shape ρ.2.g)×Coin ρ.1.2 ρ.2)×ℕ)
  (λR=>Coin R.1.1.1.2 R.1.1.2)
  (λR=>letI:=Nonempty.intro R.1.2;Function.invFun (encode R.1.1.1.2 R.1.1.2) R.2)
  (YY2 _ _ (YY2 _ _ (YY2 _ _ constPlot<|plot_val u) p) hn)
lemma gf:lL (@depth z):=by
 refine vD λ _ _ h=>vB λI j _ u=>?_;have v:=h.R j
 exact YY3 _ _ _<|YY2 _ _ (YY2 _ _ constPlot v)<|((t4 (z:=z) I).A v).A u
lemma cD:lL (@Fits z):=by
 refine vD λ _ _ h=>vB λI j _ u=>?_;have v:=h.R j
 exact plot_readProp _ _<|YY2 _ _ (YY2 _ _ constPlot v)<|((t4 (z:=z) I).A v).A u
lemma bound{P:Obj}[tp:Testable P]{a:P->z.sig.Wire}{s:∀p,Stamp<|a p}(ha:lL a)(j:lL s)(h:∀p,(s p).Ready):∃N:ℕ,∀p,(s p).depth<=z.A*(N:qt):=by
 rcases isEmpty_or_nonempty P with e|e
 ·exact⟨0,isEmptyElim⟩
 have v:lL (λp=>(s p).depth):=vD λI _ k=>((gf (z:=z) I).A<|ha.M k).A<|j.M k;obtain⟨p,u⟩:=rb e (opack λp=>(s p).depth);simp only[opack_apply v]at u;obtain⟨n,t⟩:(Grow 2 ((s p).depth) z.A):=Batch.Ready.depth<|h p;refine⟨2^n,λq=>?_⟩;refine(u q).trans ?_;simpa[dd4 (show 0<=z.A by(linarith only[(Input.age_size z).left])),vs]using(le_abs_self _).trans t
end Stamp
lemma KQ(n:ℕ):0<=(n:qt)/\(Grow 2 ((n:qt)) 1):=by
 induction n with
 | zero=>rw[ddF];exact⟨le_refl _,Grow.zero _⟩
 | succ n ih=>rw[Nat.cast_succ];exact⟨dco ih.1 q3,ih.2.add<|dbo _⟩
def browse(z:Input)(n:ℕ)(a:z.sig.Wire)(i:qw):(C z).Zone a:=let d:=z.A*n
 ((Stamp.tR a i).cB d).batch.zone
  ((Stamp.Rq (show 0<=d by unfold d;(nlinarith only[(KQ n).left,(Input.age_size z).left])) _).ready (by unfold d;(exact Grow.rightOne (KQ n).right z.A)))
lemma legal_browse(z:Input)(n):lL (browse z n):=by
 refine vD λ _ a ha=>vB λI r k hk=>?_;have p:=ha.R r;let d:=z.A*n;let s:=λi=>Stamp.tR (a<|r i)<|k i;have y:=(Stamp.legal_pad (z:=z) I).A p;have t:=((Stamp.qmA (z:=z) I).A p).A hk;have f:=((Stamp.cD (z:=z) I).A p).A t;have u:=((Stamp.gf (z:=z) I).A p).A t
 have q:Plot (λi=>(s i).depth<=d):=legal_truth.M<|dbu (λx y:ℝ=>x<=y) u<|v2 d I
 have h:Plot (λi=>(s i).cB d):=plot_ite (((legal_and I).A f).A q) t y
 have x:=((Stamp.t4 (z:=z) I).A p).A h;have j:0<=d:=by unfold d;nlinarith only[(KQ n).left,(Input.age_size z).left]
 exact(((Batch.legal_zone (z:=z) I).A p).A x).app
  (vd λi=>(Stamp.Rq j<|s i).ready<|Grow.rightOne (KQ n).right z.A)
lemma enum_all{P:Probe}{a:P->z.sig.Wire}(ha:lL a){U:∀p,(C z).Zone<|a p}(hu:lL U):∃N:ℕ,∀n≥N,∃i:(Arr P qw),∀p,browse z n (a p) (i p)=U p:=by
 obtain⟨s,h,j,rfl⟩:=fW ha hu;obtain⟨N,k⟩:=Stamp.bound ha j h;refine⟨N,λn hn=>⟨opack λp=>(s p).number,λp=>?_⟩⟩
 have v:=Stamp.valid (h p)<|(k p).trans<|dae (deB.mpr hn) (by(linarith only[(Input.age_size z).left]))
 have y:lL (λp=>(s p).number):=by
  refine vD λI _ k=>?_
  exact YY3 ((ρ:(ρ:(_:Unit)×Frame)×Shape ρ.2.g)×Coin ρ.1.2 ρ.2)
   (λ _=>ℕ) (λR=>Stamp.encode R.1.1.2 R.1.2 R.2)
   (YY2 _ _ (YY2 _ _ constPlot<|plot_val<|ha.M k)<|j.M k)
 rw[opack_apply y];simp[browse,Stamp.cB,v]<;>rfl
end
open HX
abbrev cg(p:z.P):=pT (extend pS z.f vM) p<|vC<|w3 here
abbrev cj(p:z.P)(i:z.loc):=pT (cg p) i<|vC<|w3 vI
def Inside(p:z.P)(i:z.loc):Prop:=pred (cj p i) λR=>R.1.2∈R.1.1.2.labels/\R.2∈R.1.1.2.group R.1.2
def outside(p:z.P):IPred z.loc:=(imB1 (cg p) _).pick λρ i=>¬(ρ.2∈ρ.1.2.labels/\i∈ρ.1.2.group ρ.2)
namespace Batch
open Transfer.Prog
variable(x:Batch a)(p:z.P)
set_option synthInstance.maxSize 2048 in
def ri(h:x.Ready):Plan a:=x.AQ h.wy _<|ddD<|outside p
lemma qnt{I:Probe}{a:I->z.sig.Wire}{x:∀i,Batch<|a i}{r:∀i,z.Voices<|a i}{t:∀i,z.Cmd<|r i}(p:Plot a)(q:Plot x)(s:Plot r)(h:Plot t):Plot (λi=>(x i).line<|t i):=by
 have w:Plot (λi=>medium<|r i):=by
  apply vm;(iterate 2 apply vU);exact v2 _ I;exact p;exact s
 have b:Plot (λi=>heat<|t i):=by
  unfold heat;let ctx:=λi:I=>pT (pT (pT (extend pS z.2 vM) (a i).1<|vC<|w3 here) (r i)<|vC<|w4 vI here) (t i) (a:=λρ=>ρ.1.1.2.Cmd ρ.2)<|vC<|v0 (w4 vJ vI) here;let img:=λi:I=>im (ctx i) (sensors<|medium<|r i) (d:=by constructor;apply vC;apply v0;apply v0;apply v3;exact(vL (w3 qh3) rfl vT);exact(vL (v0 (w4 qh3 vJ) vI) rfl vT))
  have pinned:=p1 (P:=I) (C:=ctx) (I:=λi=>sensors<|medium<|r i) (v:=λi=>(img i).val) (f:=λρ=>ρ.2) (by(iterate 3 apply vU);exact v2 _ I;exact p;exact s;exact h);exact pinned
 have c:Plot (λi=>(x i).cord<|r i):=by
  unfold cord;let ctx:=λi:I=>pT (pT (pT (extend pS z.2 vM) (a i).1<|vC<|w3 here) (x i)<|vC<|w4 vI here) (r i)<|vC<|w4 vJ vI;let img:=λi:I=>im (ctx i) (exprs<|medium<|r i) (d:=by constructor;apply vC;apply v0;apply v0;apply v3;exact(vL (w3 qh3) rfl vT);exact(vL (v0 (w4 qh3 vJ) here) rfl vT))
  have pinned:=p1 (P:=I) (C:=ctx) (I:=λi=>exprs<|medium<|r i) (v:=λi=>(img i).val) (f:=λρ=>Kiln.cord ρ.1.2 ρ.2) (by(iterate 3 apply vU);exact v2 _ I;exact p;exact q;exact s);exact pinned
 exact Market.AP<|Market.BP w b (v2 0 I) c
lemma qmX:lL (@AQ z):=by refine vD λ _ a ha=>vB λ _ j x hx=>vB λ _ k r hr=>vB λ _ l h hh=>vB λ _ m g hg=>vB λI n _ _=>?_;have p:=((((ha.R j).R k).R l).R m).R n;have q:=(((hx.R k).R l).R m).R n;have s:=((hr.R l).R m).R n;have e:=((((qPX (z:=z) I).A p).A q).A s).A<|(hh.R m).R n;exact⟨Market.BE e.1<|qnt (z:=z) p q s<|hg.R n,e.2⟩
lemma qmB:lL (outside (z:=z)):=by refine vD λI _ h=>?_;exact YY3 _ _ _<|YY2 _ _ constPlot h
lemma ql7:lL (@Input.blind z):=by
 refine vD λ _ A h=>vB λ _ j R k=>vB λI i x u=>?_
 exact YY3 ((ρ:(ρ:(ρ:(_:Unit)×Frame)×Shape ρ.2.g)×Voice ρ.2)×(ρ.1.1.2.K.V->Prop))
  (λρ=>ρ.1.1.1.2.Cmd ρ.1.2) (λρ=>Frame.blind ρ.1.1.1.2 ρ.1.2 ρ.2)
  (YY2 _ _ (YY2 _ _ (YY2 _ _ constPlot<|plot_val<|(h.R j).R i)<|k.R i) u)
set_option maxHeartbeats 290000 in
lemma qPF:lL (@ri z):=by
 refine vD λ _ A ha=>vB λ _ j y hy=>vB λ _ k p hp=>vB λI m h _=>?_;have u:=((ha.R j).R k).R m;have t:=(hy.R k).R m
 have v:Plot (λi=>plain<|A<|j<|k<|m i):=YY3 _ _ _<|YY2 _ _ constPlot u;have a:=(qmB (z:=z) I).A<|hp.R m;have c:=(((ql7 (z:=z) I).A u).A v).A a
 exact((((((qmX (z:=z) I).A u).A t).A v).A (vd λi=>(h i).wy)).A c).app
  (vd λi=>ddD<|outside<|p<|m i)
open NSA.Transfer NSA.Tiny
private lemma rS(p:z.P)(i:z.loc):i∈outside p ↔ ¬Inside p i:=by
 let D:=cj p i;obtain⟨j,t,k⟩:=D.ok;have h:rR j z.loc (λu=>(t u).1.1.2.K.V):=zt<|zm zk k.1.1.2;have l:=(show rR j (outside p) _ from zr ((cg p).sound k.1))
 refine(tr_iff _ _ _ _ (rep_truth<|db2 h (rep_std j Prop) l k.2)<|tr_not _ _<|zq<|D.sound k).mpr ?_;exact Filter.Eventually.of_forall λ _=>Iff.rfl
@[simp] theorem T7 (h:x.Ready) (i:z.loc):(localAt i).zone (x.ri p h)= if Inside p i then x.pane Oracle.master (hot z i) h else ⊥ := by
 change x.L5 _ _ _ _ _=_;rw[Vh _ _ _ h.clear];have e:=rS p i;simp only[e,ite_not]
end Batch
def red(p:z.P){a:z.sig.Wire}(U:(C z).Zone a):(H z).Zone a:=(ambient z).zone<|(wT U).batch.ri p<|xT U
lemma Batch.red_eq(x:Batch a)(p:z.P)(h:x.Ready):red p (x.zone h)=(ambient z).zone (x.ri p h):=by apply O8;intro i;erw[T7,T7,as _ _ _<|Ir _];rfl
lemma legal_red:lL (@red z):=by
 refine vD λI p hp=>?_;refine vB λJ s a ha=>?_;refine vB λP t U hu=>?_;have hp:=(hp.R s).R t;have ha:=ha.R t;obtain⟨x,h,j,rfl⟩:=Dk (U:=U) (dbS.mp ha)<|dbS.mp hu;simp only[Batch.red_eq]
 exact(((ambient z).legal_zone P).A ha).app
  (((((Batch.qPF (z:=z) P).A ha).A<|dbS.mpr j).A hp).A<|vd h)
lemma red_off{p:z.P}(h:p∉z.marks)(U:(C z).Zone a):red p U=⊥ := by
 rw[<-(ambient z).Kr];apply O8;intro i;have:¬ Inside p i:=by(revert h;refine(w6 (cj p i) _) ?_;rintro _ h);simp[h]
 simp[this]
lemma red_carries(p:z.P)(U:(C z).Zone a)(f:z.sig.Arr a b)(V:(C z).Zone b)(l:U.image f<=V):(red p U).image f<=red p V:=by
 obtain⟨x,h,rfl⟩:=rep U;obtain⟨y,k,rfl⟩:=rep V;rw[Batch.red_eq,Batch.red_eq,<-Lab.J9];apply nM;intro i;rw[Lab.J9,Batch.T7,Batch.T7]
 split_ifs
 ·exact Batch.ta _ h k f l _
 ·erw[Zone.image_bot]
end
abbrev lip(z:Input):=z.G.res z.L
abbrev disc(z:Input):=z.G.res z.d
lemma Si(z:Input):1<=z.l:=(z.j_size.1.lt_of_mod (dbo 1) z.j_size.2.1).le.trans z.j_size.2.2.1
lemma d_small(z:Input):z.G.Mod z.d:=by rw[z.d_eq];exact(dcg<|Si z).invBound
lemma f0(z:Input):0<=z.d:=by rw[z.d_eq];exact inv_nonneg.mpr<|q3.trans<|Si z
lemma lip_nonneg:0<=lip z:=by
 simpa only[db7]using z.G.mod_zero.resLe z.j_size.2.2.2.2
  (q3.trans<|(Si z).trans z.j_size.2.2.2.1)
lemma dn:0<=disc z:=by simpa only[db7]using z.G.mod_zero.resLe (d_small z) (f0 z)
lemma znL(ω:q7)(a:z.Reg):Reads z ω (iconst _<|slack a) 0:=⟨Oracle.bounded_const _,by
   rw[Oracle.Observer.eval_const];unfold slack
   simpa only[add_zero,qR]using
    (daW (Press.maxPress z).invTiny).add
     (daW<|z.g_size.2.1.divTiny (z.sz_mod a).2)⟩
namespace Batch
variable(ω:q7)(x y:Batch a)
abbrev qlN(a:z.Reg):=pT (extend pS z.f vM) a.val<|vC<|w3 here
abbrev ga(x:Batch a):=pT (qlN a) x<|vC<|w4 vI here
def D4:Oracle.Read:=(imB1 (ga x) _).pick λρ w=>SlotList.total ρ.2.l<|ρ.1.1.2.reader.fee w
def amount:=score z ω x.D4
lemma bounded:Oracle.Bounded x.D4:=by
 refine(aW (ga x) _ (d:=?_)).use ?_
 · constructor;apply boundedWire;apply vL;iterate 3 apply v0
   apply v3;exact vJ;exact vI;exact here;rfl;rfl
 rintro⟨⟨⟨_,F⟩,a⟩,x⟩;exact Capped.sum (λi=>F.reader.spend_capped<|x.l.slot i) _
open ShelfModel Transfer Lift in
private lemma rn{Γ:Type*}{C:Z8 Γ}{f:Oracle.Read}{F:Γ->Oracle.Reader}{w:Oracle.Worlds}{W:Γ->Oracle.World}(u:Val C f (a:=λ _=>Oracle.Reader) F)(v:Val C w (a:=λ _=>Oracle.World) W):Val C (ieval f w) (a:=λ _=>ℝ) (λi=>F i<|W i):=⟨λt=>db2 (rep_std _ Oracle.World) (rep_std _ ℝ) (u.get t)<|v.get t⟩
lemma bX(w):0<=x.D4 w:=by
 refine(aW (pT (ga x) w vM) _ (d:=?_)).use ?_
 · constructor;apply leAt;apply vM
   apply rn;apply vL;(iterate 3 apply v0);apply v3;exact qh3;exact vJ;exact vI;rfl;rfl;exact here
 rintro⟨⟨⟨⟨_,F⟩,a⟩,x⟩,w⟩;exact dd2 λ _ _=>(F.reader.cap w).nn _
@[simp] theorem bU:(pad a).D4=iconst _ 0:=by
 have hp:=Stamp.SG a
 (revert hp;refine(w7 (pT (qlN a) (Stamp.pad a)<|vC<|w4 vI here) _) ?_;rintro⟨⟨⟨_,F⟩,a⟩,u⟩ hp)
 dsimp only at hp;obtain⟨h,rfl⟩:=hp;funext w;rw[Coin.total];exact Coin.qAf F a h w
open ShelfModel Transfer Lift in
lemma Q1F{Γ:Type*}{C:Z8 Γ}{f g:Oracle.Read}{F G:Γ->Oracle.Reader}(u:Val C f (a:=λ _=>Oracle.Reader) F)(v:Val C g (a:=λ _=>Oracle.Reader) G):Val C (f+g) (a:=λ _=>Oracle.Reader) (λi=>F i+G i):=⟨λt=>rep_arrLift (rep_std _ Oracle.World) (λa b:ℝ=>a+b) (u.get t)<|v.get t⟩
abbrev Q0Y{Γ:Type*}(C:Z8 Γ)(p:Prop)(d:Claim C p:=by
 constructor;refine' eqV (a:=λ _=>Oracle.Reader) _ (Batch.Q1F _ _)
 all_goals repeat' first
   |apply v3|apply v0
   |exact here|exact vI|exact vJ|exact qh3|exact qh4|exact qh5|exact qh6
   |apply vL|rfl
 all_goals try rfl):=d
@[simp] theorem bY (f:z.sig.Arr a b):(x.chart f).D4=x.D4:=by
 have e:(x.chart f).D4=x.D4+(pad b).D4:=by
  (refine(Q0Y (pT (pT (pT (pT (qlN a) b.val<|vC<|w3 vI) x<|vC<|w4 vJ vI) f<|vC<|v0 (w4 qh3 vJ) vI) (pad b)<|vC<|w4 qh4 vJ) _).use ?_;rintro⟨⟨⟨⟨⟨⟨_,F⟩,a⟩,b⟩,x⟩,f⟩,q⟩);funext w;exact SlotList.total_prod x.l q.l<|F.reader.fee w
 rw[e,bU];apply arr_ext;intro w;rw[NSA.Arr.add_apply,iconst_apply,add_zero]
def reset:Oracle.Read:=z.L•(x.ZS y-x.stage.rateRead+(x.ZS y-y.stage.rateRead))+ iconst _ (slack a)
variable{x y}
lemma lS(h:x.Ready)(k:y.Ready):Reads z ω (x.reset y) (lip z*((y.sale ω k).leak (x.sale ω h)+(x.sale ω h).leak (y.sale ω k))):=by
 rw[<-add_zero (lip z*_),HX.Zone.leak_eq,HX.Zone.leak_eq,sup_comm]
 exact((((bT ω h k).sub (xo ..)).add<|(bT ω h k).sub (xo ..)).mul (by(exact(qm z).right.right.right.right))).add (znL ..)
open Inv.Palette.Trade
set_option maxHeartbeats 180000 in
lemma zaB(h:x.Ready)(k:y.Ready):On z λw=>y.D4 w<=(x.D4+x.reset y) w:=by
 unfold On;simp only[reset,NSA.Arr.add_apply,NSA.Arr.sub_apply,NSA.Arr.smul_apply,iconst_apply];have g:=h.good;have k':=k.good
 (revert g k';refine(aW (pT (ga x) y<|vC<|w4 vJ vI) _ (d:=?_)).use ?_;(
   constructor;apply impV;(apply dde;(iterate 3 apply v0);apply v3;exact qh3;exact vJ;exact vI);apply impV;(apply dde;(iterate 3 apply v0);apply v3;exact qh3;exact vJ;exact here);apply someV
   case h=>apply vC;apply v0;apply v3;exact qh3
   case k=>
     intro;apply laterV;apply andV
     ·apply dde;apply v0;apply v0;apply v3;exact qh4;exact here
     · apply everyV
       case h=>apply vM
       case k=>
         intro;apply laterV;apply impV
         ·apply dde;(iterate 3 apply v0);apply v3;exact qh5;exact here;exact vI
         · apply leAt
           all_goals repeat' first
             |exact here|exact vJ|exact qh3|exact qh4|exact qh5
             |apply v3|apply v0|apply rn|apply mapV₂|apply mapV
             |apply vL|apply vM|rfl
         all_goals try rfl
     all_goals try rfl
 );rintro⟨⟨⟨⟨_,F⟩,a⟩,x⟩,y⟩ g k')
 dsimp only at g k' ⊢;refine⟨.trade (.reset x y g k'),trivial,?_⟩;intro w t;change Honest _ _ _ at t;simp only[Honest,payout,input,output,payoff,dbr]at t;rw[show vol (.reset x y g k')=a.vol from x.vol.symm]at t
 change y.l.total (F.reader.fee w)<=x.l.total (F.reader.fee w)+ (F.s.L*((F.reader.table w).diff x y-x.l.total (F.reader.table w).rkey + ((F.reader.table w).diff x y-y.l.total (F.reader.table w).rkey))+ F.s.slack a.vol);linarith only[t]
lemma nR(h:x.Ready):Reads z ω x.D4 (x.amount ω):=by
 have j:Reads z ω (pad a).D4 0:=by rw[bU];exact reads_zero
 exact reads_between reads_zero (j.add<|lS ω (wu _) h) x.bounded
  (zaB (wu _) h) λw t=>⟨by rw[iconst_apply];exact x.bX w,t⟩
lemma Et(h:x.Ready):0<=x.amount ω:=reads_zero.le (nR ω h) on_true λw _=>by
  rw[iconst_apply];exact x.bX w
lemma Ua(h:x.Ready)(k:y.Ready):x.amount ω<=y.amount ω + lip z*((x.sale ω h).leak (y.sale ω k)+(y.sale ω k).leak (x.sale ω h)):=(nR ω h).le ((nR ω k).add<|lS ω k h) (zaB k h) λ _ t=>t
lemma qe7(h:x.Ready)(k:y.Ready)(e:x.sale ω h=y.sale ω k):x.amount ω=y.amount ω:=by
 have zero:(y.sale ω k).leak (y.sale ω k)=0:=HX.Zone.leak_eq_zero.mpr vF
 exact vt (by simpa[e,zero]using Ua ω h k)
   (by simpa[e,zero]using Ua ω k h)
end Batch
def ht(U:(C z).Zone a):=(wT U).batch.amount Oracle.master
lemma Batch.mU(x:Batch a)(h:x.Ready):ht (x.zone h)=x.amount Oracle.master:=qe7 _ (xT _) h<|Ir _
lemma Batch.W8(x:Batch a)(h:x.Ready):Reads z Oracle.master x.D4 (ht<|x.zone h):=by rw[mU];exact nR _ h
lemma legal_ht:lL (@ht z):=by
 refine vD λQ a ha=>?_;refine vB λP r U hu=>?_;have ha:=ha.R r;obtain⟨x,h,k,rfl⟩:=Dk (dbS.mp ha)<|dbS.mp hu
 exact plot_reads (r:=λp=>(x p).D4) (by
  open Transfer.Prog in
   exact YY3 _ _ _<|YY2 _ _ (YY2 _ _ constPlot<|plot_val ha)<|dbS.mpr k) λp=>(x p).W8<|h p
lemma ht_change(U V:(C z).Zone a):ht U<=ht V+lip z*(U.leak V+V.leak U):=by obtain⟨x,h,rfl⟩:=rep U;obtain⟨y,k,rfl⟩:=rep V;rw[Batch.mU,Batch.mU];exact Batch.Ua _ h k
lemma ht_prod(U:(C z).Zone a)(V:(C z).Zone b):ht (U.prod V)=ht U+ht V:=by
 obtain⟨x,h,rfl⟩:=rep U;obtain⟨y,k,rfl⟩:=rep V;erw[<-Batch.zone_pair];refine(Batch.W8 ..).eq ((x.W8 h).add<|y.W8 k) on_true ?_;intro w _
 suffices e:(x.pair y).D4=x.D4+y.D4 from vW (λt:Oracle.Read=>t w) e
 (refine(Batch.Q0Y (pT (pT (pT (Batch.qlN a) b.val<|vC<|w3 vI) x<|vC<|w4 vJ vI) y<|vC<|w4 qh3 vI) _).use ?_;intro K);funext j;exact SlotList.total_prod K.1.2.l K.2.l<|K.1.1.1.1.2.reader.fee j
section
open HX
namespace Stamp
structure Calls(s:Stamp a)(d:qt)(U:(C z).Zone a):Prop where
 ready:s.Ready
 depth:s.depth<=d
 eq:s.batch.zone ready=U
variable{d:qt}{s:Stamp a}{U:(C z).Zone a}
lemma Calls.mono(h:s.Calls d U){e}(l:d<=e):s.Calls e U:=⟨h.ready,h.depth.trans l,h.eq⟩
lemma Calls.valid(h:s.Calls d U):s.Valid d:=Stamp.valid h.ready h.depth
def map(s:Stamp a)(f:z.sig.Arr a b):=s.batch.Q03 f
def ker(s:Stamp a)(f:z.sig.Arr a b):=s.batch.gL f
def pair(s:Stamp a)(t:Stamp b):=(s.batch.pair t.batch).press
lemma Calls.map(h:s.Calls d U)(f:z.sig.Arr a b):(s.map f).Calls (d+1) (U.image f):=by rw[Stamp.map,<-h.eq];refine⟨Batch.Ready.Q03 h.ready _,?_,Batch.EY ..⟩;rw[Batch.Vz];exact qa h.depth vF
lemma Calls.ker(h:s.Calls d U)(f:z.sig.Arr a b):(s.ker f).Calls (d+1) (U.ker f):=by rw[Stamp.ker,<-h.eq];refine⟨Batch.Ready.gL h.ready _,?_,Batch.FY ..⟩;rw[Batch.qtB];exact qa h.depth vF
lemma Calls.pair(h:s.Calls d U){t:Stamp b}{V}(k:t.Calls d V):(s.pair t).Calls (d+1) (U.prod V):=by erw[Stamp.pair,<-h.eq,<-k.eq,<-Batch.zone_pair];refine⟨(Batch.Ready.pair h.ready k.ready).press,?_,Batch.bj ..⟩;erw[Batch.Uz,Batch.Tz];exact qa (deG h.depth k.depth) vF
variable{I:qx}[wc z.G I]{w:I->z.sig.Wire}
def many(s:∀i,Stamp<|w i):Stamp (pi w):=(Batch.many λi=>(s i).batch).press
lemma p9{P:oI}{w:P->z.sig.Wire}{s:∀i,Stamp<|w i}(h:lL w)(j:lL s):lL (λi=>(s i).batch):=vD λ _ _ k=>(t4.map<|h.M k).A<|j.M k
lemma Tv{s:∀i,Stamp<|w i}{U:∀i,(C z).Zone<|w i}(hd:0<=d)(h:∀i,(s i).Calls d<|U i)(j:lL w)(k:lL s):(many s).Calls (d+1) (Zone.pi U):=by erw[many,<-show(λi=>(s i).batch.zone (h i).ready)=U from funext λi=>(h i).eq,<-Batch.zPe j (p9 j k)];refine⟨(Batch.QO j (p9 j k) λi=>(h i).ready).press,?_,Batch.bj ..⟩;erw[Batch.Uz];exact qa (Batch.qtw j (p9 j k) hd λi=>(h i).depth) vF
lemma zbS:(pad a).Calls 0 ⊥ :=⟨wu _,yj.le,Batch.Lr⟩
lemma present{P:oI}[Testable P]{a:P->z.sig.Wire}{U:∀p,(C z).Zone<|a p}(ha:lL a)(hu:lL U):∃(N:ℕ) (s:∀p,Stamp<|a p),lL s ∧ ∀p,(s p).Calls (z.A*(N:qt)) (U p):=by obtain⟨s,h,j,rfl⟩:=fW ha hu;obtain⟨N,k⟩:=Stamp.bound ha j h;exact⟨N,s,j,λp=>⟨h p,k p,rfl⟩⟩
lemma Gg{P:oI}{a:P->z.sig.Wire}{U:∀p,(C z).Zone<|a p}{s:∀p,Stamp<|a p}{d:P->qt}(ha:lL a)(l:lL s)(h:∀p,(s p).Calls (d p)<|U p):lL U:=by
 rw[<-show(λp=>(s p).batch.zone (h p).ready)=U from funext λp=>(h p).eq]
 exact vD λ _ i k=>((Batch.legal_zone.map<|ha.M k).A<|(p9 ha l).map k).A (vd λj=>(h<|i j).ready)
end Stamp
end
section
open Classical
lemma Df{p:z.P}(hp:p∈z.marks)(x:z.G.R):reval (cloud z) (λi=>if Inside p i then x else 0)=x:=by
 let R:=pT (extend pS z.f vM) p<|vC<|w3 here;let T:=extend R x.val vM
 let f:Z7 z.loc qt:=by
   refine(imB1 T _).pick ?_;exact λt i=>if t.1.2∈t.1.1.2.labels/\i∈t.1.1.2.group t.1.2 then t.2 else 0
 have h(i):(eG z.G.v (f i) (if Inside p i then x else 0).val):=by
   rw[show f i=if Inside p i then x.val else 0 from by
     split <;> rename_i e <;> (revert e;refine(w6 (extend T i<|vC<|w3 vJ) _) ?_;rintro⟨⟨⟨⟨_,F⟩,p⟩,u⟩,i⟩ e)
     ·exact if_pos e
     ·exact if_neg e]
   split_ifs <;> (first | solve_by_elim (maxDepth:=4) only[dek,AlmostEq.shrink,dcp,ddw,Eq.refl]|exact dek (Eq.refl 0))
 have k:=reval_approx (cloud z) (vf f)
   (f:=λi=>if Inside p i then x else 0) h
 have e:heval (cloud z) f=x.val:=by
   rw[heval_arr]
   (revert hp;refine(w6 T _) ?_;rintro⟨⟨⟨_,F⟩,p⟩,u⟩ hp)
   simp[hp,mul_ite,<-deu,F.grouped _ hp]
 rw[e]at k;exact(Scale.res_eq k).symm.trans (deh x)
set_option maxHeartbeats 580000 in
lemma combine{f:z.P->z.loc->z.G.R}{g:z.loc->z.G.R}(hf:lL f)(hg:lL g)(s:∀i,0<=g i)(t:∀p i, ¬Inside p i->f p i=0)(u:∀p i,Inside p i->f p i<=g i):Scale.sumOn z.marks (λp=>reval (cloud z)<|f p)<=reval (cloud z) g:=by
 letI:=Scale.count_slim z.G z.marks;rw[Scale.sumOn,reval_comm _ _ hf]
 refine reval_mono _ (vD λJ _ k=>((wb ((Scale.legal_sumOn (G:=z.G)).map<|wR z.P) z.marks).A<|vd λ _=>z.marks_light).A (vB λ _ r _ l=>(hf.M l).A<|k.R r)) hg λi=>?_;change Scale.sumOn z.marks _<=_
 by_cases e:∃p,Inside p i
 · obtain⟨p,h⟩:=e
   have j:p∈z.marks:=by(revert h;refine(w6 (aB (aB (aB pS z.f) p) i) _) ?_;rintro⟨⟨⟨_,F⟩,p⟩,i⟩ h);exact h.1
   rw[<-Scale.sumOn_spike _ j (g i)]
   refine Scale.sumOn_mono _ (vD λJ _ k=>(hf.M k).A<|wR i)
     (vD λJ _ k=>plot_ite ((wb (legal_internal_eq.M<|wR z.P) p).A k) (v2 (g i) J)<|v2 0 J) λq _=>?_
   split_ifs with l
   ·subst q;exact u _ _ h
   · rw[t];(revert h l;refine(w6 (aB (aB (aB (aB pS z.f) p) i) q) _) ?_;rintro⟨⟨⟨⟨_,F⟩,p⟩,i⟩,q⟩ h l)
     exact λk=>Finset.disjoint_left.mp (F.disjoint _ _ h.1 k.1 l) h.2 k.2
 · push Not at e
   simpa[t _ i<|e _,Scale.sumOn_const]using s i
open HX
lemma Yr(z:Input):0<=z.G.res z.D:=by
 obtain⟨_,d,u,b⟩:=z.d_size
 simpa only[db7]using z.G.mod_zero.resLe
  (z.j_size.2.2.2.2.of_between d<|(u.trans b).trans z.j_size.2.2.2.1) d
lemma zoI{p:z.P}(j:p∈z.marks)(U:(C z).Zone a)(d:Tick z.G):((red p U).roll<|z.G.res d.val).dim=max (z.G.res z.D-z.G.res d.val) 0*U.dim:=by
 obtain⟨x,h,rfl⟩:=rep U;erw[Batch.red_eq,<-Lab.Nr,fI,Batch.zone,Batch.QE];refine(vW (reval<|cloud z) ?_).trans (Df j _);funext i;change((localAt i).zone _).dim=_;erw[Lab.Nr,Batch.T7]
 split_ifs
 ·exact x.ar ..
 ·exact ddp.mpr<|bot_unique (Zone.roll_le_self ..)
lemma free_red{p:z.P}(h:p∈z.marks)(U:(C z).Zone a):(red p U).obj.Free (z.G.res z.D) U.dim:=by refine⟨Yr z,λt=>?_⟩;have e:=zoI h U<|Motor.clock t;rw[Motor.SW,show z.G.res (Motor.clock t).val=max t 0 from deh _]at e;change(((red p U).roll t ⊔ ⊥).dim-(⊥ : (H z).Zone a).dim)=_;rw[sup_bot_eq,Zone.dim_bot,sub_zero];exact e
namespace Batch
variable(x:Batch a)(p:z.P){r:z.Voices a}
def DI(h:x.Clear r)(t:z.Cmd r)(j:z.Valid t):Plan a:=(x.ri p h.1).both<|x.AQ h.wy t j
@[simp] theorem VA (h:x.Clear r) {t:z.Cmd r} (j:z.Valid t) (i:z.loc):(localAt i).zone (x.DI p h t j)= if Inside p i then x.L5 Oracle.master i h.wy t j else ⊥ := by
 rw[DI,Lab.U6,T7]
 split_ifs
 ·exact inf_eq_right.mpr<|x.qXn _ _ h j
 ·exact bot_inf_eq _
def hush(h:x.Clear r)(t:z.Cmd r)(j:z.Valid t):(H z).Zone a:=(ambient z).zone<|x.DI p h t j
variable(h:x.Clear r){t:z.Cmd r}
lemma qIT(j:z.Valid t):x.hush p h t j<=red p (x.zone h.1):=by rw[hush,DI,Lab.U6,red_eq];exact inf_le_left
lemma qIY:x.hush p h 0 Input.valid_zero=red p (x.zone h.1):=by rw[red_eq];apply O8;intro i;rw[VA,T7,na _ _ _ h _ (by(refine(w7 (aB (aB (aB (aB pS z.f) i) a.val) r) _) ?_;intro _);rfl)]
lemma qIS{u:z.Cmd r}(j:z.Valid t)(hu:z.Valid u):x.hush p h (t+u) (j.add hu)=x.hush p h t j⊓x.hush p h u hu:=by
 unfold hush;rw[<-Lab.U6];apply O8;intro i
 by_cases e:Inside p i
 ·simpa[e]using! x.qXf Oracle.master i h.wy j hu
 ·simp[e]
lemma qIV{s:z.Voices b}{y:Batch b}(k:y.Clear s){u:z.Cmd s}(j:z.Valid t)(hu:z.Valid u):(x.pair y).hush p (h.pair k) _ (j.stereo hu)= (x.hush p h t j).prod (y.hush p k u hu):=by
 unfold hush;rw[<-Lab.zone_pair];apply O8;intro i;refine((x.pair y).VA p (h.pair k) (j.stereo hu) i).trans ?_;rw[Lab.zone_pair,x.VA p h j i,y.VA p k hu i]
 split_ifs
 ·exact x.qXm _ _ h k j hu
 · symm;apply ddp.mp;erw[Zone.dim_prod,Zone.dim_bot,Zone.dim_bot,add_zero]
lemma qIX(j:z.Valid t)(d:Tick z.G):x.hush p h _ (j.waitCmd d.nonneg)= (red p<|x.zone h.1).rollPre (z.G.res d.val) (x.hush p h t j):=by
 unfold hush;rw[red_eq,<-Lab.Mr];apply O8;intro i;rw[Lab.Mr,T7,VA,VA]
 split_ifs
 ·exact x.qXo _ _ h j d
 · symm;apply bot_unique;intro _ _ m;exact(Zone.mem_rollPre.mp m).1
lemma qIW(f:z.sig.Arr a b):x.hush p h _ (Input.valid_tap f)=(red p<|x.zone h.1).ker f:=by
 rw[red_eq,<-Lab.ER];apply O8;intro i;rw[Lab.ER,T7,VA]
 split_ifs
 ·exact x.nY _ _ h _ f (by(refine(w7 (aB (aB (aB (aB (aB (aB pS z.f) i) a.val) r) b.val) f) _) ?_;intro _);rfl)
 ·erw[Zone.ker_bot]
lemma qIU(mask:IPred z.loc)(W:(H z).Zone a)(j:W<=red p (x.zone h.1)):(W⊓x.hush p h _ (ddD mask)) ⊔ (W⊓x.hush p h _ (ddD<|z.flip mask))=W:=by
 refine Eq.trans ?_ (inf_eq_left.mpr j);obtain⟨E,rfl⟩:=(ambient z).rep W;unfold hush;rw[red_eq,<-Lab.U6,<-Lab.U6,<-Lab.VL,<-Lab.U6];apply O8;intro i;have e:i∈z.flip mask ↔ ¬ i∈mask:=by(refine(w7 (aB (aB (aB pS z.f) mask) i) _) ?_;intro _);rfl
 simp only[Lab.VL,Lab.U6,VA,T7,x.Vh _ _ h,e]
 split_ifs <;> simp
end Batch
end
section
open Inv.Palette.Trade
namespace Batch
variable{x:Batch (prod a b)}
abbrev c2(x:Batch (prod a b)):=pT (ub a b) x<|vC<|v0 (w3 vJ)<|vL (v0 (w4 vJ vI) here) rfl vT
abbrev Q0e{Γ:Type*}(C:Z8 Γ)(p:Prop)(d:Claim C p:=by
 constructor;apply impV;(apply dde;(iterate 4 apply v0);apply v3;exact qh3;exact vJ;exact vI;exact here);apply someV
 case h=>apply vC;apply v0;apply v3;exact qh3
 case k=>
   intro;apply laterV;apply andV
   ·apply dde;apply v0;apply v0;apply v3;exact qh4;exact here
   · apply everyV
     case h=>apply vM
     case k=>
       intro;apply laterV;apply impV
       ·apply dde;(iterate 3 apply v0);apply v3;exact qh5;exact here;exact vI
       · apply leAt
         all_goals repeat' first
           |exact here|exact vJ|exact qh3|exact qh4|exact qh5
           |apply v3|apply v0|apply Batch.rn|apply mapV₂|apply mapV
           |apply vL|apply vM|rfl
       all_goals try rfl
   all_goals try rfl):=d
def rebate(x:Batch (prod a b)):Oracle.Read:=by refine(imB1 (aB (aB (aB (aB pS z.2) a.1) b.1) x) _).pick ?_;exact λρ w=>Db.rebate (ρ.1.1.1.2.reader.table w) ρ.1.1.1.2.s.B ρ.2
def ZZ(x:Batch (prod a b)):Oracle.Read:=x.low.batch.D4+x.high.batch.D4
def zem(x:Batch (prod a b)):=(1-z.d)•x.ZZ+x.rebate
open Pick
lemma mf{F:Frame}{a b:Shape F.g}{x:Bundle F.C.tokens (a.prod b)}(w:Oracle.World){g:F.toPalette.GoodFork (fork F x)}{earn:Bool}(h:Honest (F.reader.table w) (F.reader.fee w) (.split _ g earn)):let cost:=(k F x).batch.l.total (F.reader.fee w)+(i F x).batch.l.total (F.reader.fee w)
  (if earn then (1-F.s.disc)*cost+(F.reader.table w).rebate F.s.B x else cost)≤
   x.l.total (F.reader.fee w)+F.s.slack (a.prod b).vol:=by
 simp only[Honest,input,output]at h
 have v:Inv.Palette.Trade.vol (.split _ g earn)=(a.prod b).vol:=by
  change(fork F x).src.total _=_;rw[total];exact x.vol.symm
 simp only[total,v,SlotList.total_prod,SlotList.total_single,SlotList.total_nil]at h;dsimp only;simp only[SlotList.total_single];rw[Pick.rebate _ _ (F.reader.blanket w).toInvariant];cases earn
 ·simpa[payout,payoff]using! h
 ·exact h
lemma zat(h:x.Ready):On z λw=>x.ZZ w<=x.D4 w+slack (prod a b):=by
 unfold On;simp only[ZZ,NSA.Arr.add_apply];have g:=h.fO
 (revert g;refine(Q0e (c2 x) _).use ?_;rintro⟨⟨⟨⟨_,F⟩,a⟩,b⟩,x⟩ g)
 dsimp only at g ⊢;exact⟨.trade (.split _ g false),trivial,λ _=>mf _ (g:=g) (earn:=false)⟩
lemma zaA(h:x.Ready):On z λw=>x.zem w<=x.D4 w+slack (prod a b):=by
 unfold On;simp only[zem,NSA.Arr.smul_apply,ZZ,NSA.Arr.add_apply];have g:=h.fO
 (revert g;refine(Q0e (c2 x) _).use ?_;rintro⟨⟨⟨⟨_,F⟩,a⟩,b⟩,x⟩ g)
 dsimp only at g ⊢;exact⟨.trade (.split _ g true),trivial,λ _=>mf _ (g:=g) (earn:=true)⟩
variable{y:Batch a}
lemma Uw(h:y.Ready)(f:z.sig.Arr a b):Reads z Oracle.master (y.chart f).ZZ (ht ((y.zone h).ker f)+ht ((y.zone h).image f)):=by rw[<-FY,<-EY];exact(W8 ..).add (W8 ..)
lemma Tw(h:y.Ready)(f:z.sig.Arr a b):ht ((y.zone h).ker f)+ht ((y.zone h).image f)<=ht (y.zone h):=by have j:=zat<|h.chart f;rw[bY]at j;exact yW (Uw ..) (W8 y h) j _ λ _ u=>u
lemma qnn(h:y.Ready)(f:z.sig.Arr a b){r}(l:Reads z Oracle.master (y.chart f).rebate r):ht ((y.zone h).ker f)+ht ((y.zone h).image f)+r<=(1+disc z)*ht (y.zone h):=by
 have k:=zaA<|h.chart f;rw[bY]at k
 have j:=yW (((Uw h f).mul<|z.G.mod_one.sub<|d_small z).add l)
  (W8 y h) k _ λ _ u=>u
 rw[show z.G.res (1-z.d)=1-disc z from by
  unfold disc;rw[Scale.res_sub z.G.mod_one<|d_small z,dc7]]at j
 linarith[dae (Tw h f) dn]
end Batch
lemma qIK:HX.IsWeight (@ht z) where
 isLegal:=legal_ht
 nonneg U:=Batch.Et _<|xT U
 grade U f:=by obtain⟨x,h,rfl⟩:=rep U;exact Batch.Tw h f
 prod_le _ _:=(ht_prod ..).le
end
end
end
end OAI.NumberTheory.EllipticRank.Forge
end
noncomputable section
open OAI.NumberTheory.RankCircuits renaming Growth.AlmostEq-> eG,Growth.AlmostLE-> lE,NSA.Legal-> lL,NSA.Obj-> oI,NSA.Pin21.adB1-> aB,NSA.Pin21.askWire-> aW,NSA.Pin21.extend-> pT,NSA.Pin21.prev-> pR,NSA.Pin21.start-> pS,NSA.Rep-> rR,NSA.Scale-> sC,NSA.fixed-> nF,HX.Knobs.id-> q2,NSA.Arr-> Z7,NSA.Pin21.Context-> Z8
namespace OAI.NumberTheory.EllipticRank.Forge
open FQ Gems RankCircuits NSA Pin21 Growth Flow Press Engine HX.Knobs
section
variable{z:Input}
section
variable{a b:z.sig.Wire}
open HX
section
open Classical
namespace Batch
variable(x:Batch (prod a b))
lemma Q1H{Γ:Type*}{C:Z8 Γ}{f g:Oracle.Read}{F G:Γ->Oracle.Reader}(u:Val C f (a:=λ _=>Oracle.Reader) F)(v:Val C g (a:=λ _=>Oracle.Reader) G):Val C (f-g) (a:=λ _=>Oracle.Reader) (λi=>F i-G i):=⟨λt=>rep_arrLift (rep_std _ Oracle.World) (λa b:ℝ=>a-b) (u.get t)<|v.get t⟩
private abbrev tJ{Γ:Type*}(C:Z8 Γ)(p:Prop)(d:Claim C p:=by
 constructor;refine' eqV (a:=λ _=>Oracle.Reader) _ (Batch.Q1H _ _)
 all_goals repeat' first
   |apply v3|apply v0
   |exact here|exact vI|exact vJ|exact qh3|exact qh4|exact qh5|exact qh6
   |apply vL|rfl
 ·apply vC;apply v0;apply v3;exact qh4
 ·apply vC;apply v0;apply v0;apply v3;exact vM;exact vM
 all_goals try rfl):=d
def gap(i:z.loc):=let f:=x.scan (snd a b)
 z.G.res z.B*f.h Oracle.master-(f.tap (hot z i) z.B).fare Oracle.master
def WT:(Arr z.loc Oracle.Read):=(by refine(imB1 (c2 x) _).pick ?_;exact λt i w=>
   let F:=t.1.1.1.2;let p:=F.reader.table w;p.cost none (t.2.proj 0 F.s.B)-p.cost (some i) (t.2.proj 0 F.s.B))
set_option maxHeartbeats 440000 in
lemma Q1G(i:z.loc):x.WT i=((x.scan<|snd a b).tap (cold z) z.B).reader-((x.scan<|snd a b).tap (hot z i) z.B).reader:=by refine(tJ (pT (c2 x) i<|vC<|w3 qh3) _).use ?_;intro K;rfl
lemma qEv(h:x.Ready)(i:z.loc):Reads z Oracle.master (x.WT i) (x.gap i):=by
 let f:=x.scan<|snd a b;rw[Q1G]
 have m:z.G.Mod z.B:=by(apply dcL ((qm z).2.2.2.2) <;> first | positivity | linarith only[(qm z).2.2.1,(qm z).2.2.2.1,(qm z).2.1,(dcW z).2.2.2,(dcW z).1])
 have n:0<=z.B:=by linarith only[z.d_size.1]
 exact(f.scaled Oracle.master h m n).reads.sub ((f.good h (hot z i) m).reads Oracle.master)
lemma legal_gap(h:x.Ready):lL x.gap:=by refine vD λP i hi=>?_;exact plot_reads (r:=λp=>x.WT<|i p) ((vf x.WT).map hi) λp=>x.qEv h _
lemma zoq(h:x.Ready):Reads z Oracle.master x.rebate (reval (cloud z) x.gap):=by
 have e:x.rebate=Oracle.blend (cloud z) x.WT:=by
  refine(w6 (c2 x) _) ?_;rintro⟨⟨⟨⟨_,F⟩,A⟩,B⟩,X⟩;funext w;rfl
 rw[e];exact reads_blend _ _<|x.qEv h
lemma gap_nn(h:x.Ready)(i:z.loc):0<=x.gap i:=dbt.mpr<|Scan.cool _ _ h _ (by(apply dcL ((qm z).2.2.2.2) <;> first | positivity | linarith only[(qm z).2.2.1,(qm z).2.2.2.1,(qm z).2.1,(dcW z).2.2.2,(dcW z).1])) (by(linarith only[(dcW z).left]))
lemma qEp(h:x.Ready)(i:z.loc):z.G.res z.D*((x.sale Oracle.master h).image<|snd a b).dim - ((x.pane Oracle.master (hot z i) h).image<|snd a b).dim<=x.gap i:=by
 rw[<-x.Jn,<-(x.sO _ _ h _).fare,pN]
 exact Scan.gap _ _ h _ (by(apply dcL ((qm z).2.2.2.2) <;> first | positivity | linarith only[(dcW z).2.2.1,(dcW z).2.2.2,(qm z).2.2.2.1,(dcW z).2.1])) (by(apply dcL ((qm z).2.2.2.2) <;> first | positivity | linarith only[(qm z).2.2.1,(qm z).2.2.2.1,(qm z).2.1,(dcW z).2.2.2,(dcW z).1])) z.d_size.2.2.1
variable(y:Batch a)(f:z.sig.Arr a b)
lemma qEm(h:y.Ready)(i:z.loc):z.G.res z.D*((y.zone h).image f).dim - ((y.pane Oracle.master (hot z i) h).image f).dim<=(y.chart f).gap i:=by
 have k:=qEp _ (h.chart f) i
 rw[y.Bn f Oracle.master h,y.se f _ _ h,<-dbv,<-dbv,show(snd a b).comp ((q2 _).pair f)=f from by
   (refine(w7 (aB (aB (aB (aB pS z.f) a.val) b.val) f) _) ?_;intro _);rfl]at k
 exact k
lemma qEA(h:y.Ready):Scale.sumOn z.marks (λp=>z.G.res z.D*((y.zone h).image f).dim-((red p<|y.zone h).image f).dim)≤ reval (cloud z) (y.chart f).gap:=by
 let c:=z.G.res z.D*((y.zone h).image f).dim
 let l:=λ(p:z.P) (i:z.loc)=>(if Inside p i then c else 0) -
   Lab.length Oracle.master (hot z i) ((y.ri p h).map f)
 have j:Legal (λ(p:z.P) (i:z.loc)=>if Inside p i then c else 0):=by
   open Transfer.Prog in
     exact vD λ _ _ u=>vB λJ r _ v=>plot_ite (plot_readProp _ _<|YY2 _ _ (YY2 _ _ constPlot<|u.R r) v)
       (v2 c J)<|v2 0 J
 have s:lL (λp i=>Lab.length Oracle.master (hot z i)<|(y.ri p h).map f):=by
   refine vD λ _ _ u=>vB λJ r _ v=>?_;have x:=v2 a J;have d:=v2 b J;have g:=((wb (qPF.map x) y).A<|u.R r).A (vd λ _=>h);have e:=(((Plan.legal_map.map x).A d).A g).A<|wR f
   open Transfer.Prog in
     exact(((Lab.legal_length Oracle.master).map<|YY3 _ _ _<|YY2 _ _ constPlot v).A d).A e
 have t:lL l:=vD λ _ _ u=>vB λ _ r _ v=>(Scale.legal_sub.map<|(j.M<|u.R r).A v).A<|(s.M<|u.R r).A v;apply le_trans _<|combine t (legal_gap _<|h.chart f) (gap_nn _<|h.chart f) _ _
 · refine Scale.sumOn_mono _ ?_ (vD λJ _ k=>plot_reval (v2 z.loc J)
     (v2 (cloud z) J)<|t.M k) (λp hp=>?_)
   · refine vD λJ _ k=>?_
     have u:=v2 a J;have v:=v2 b J;have g:=((legal_red.M k).A u).A<|wR<|y.zone h;have e:=(((Zone.legal_image.map u).A v).A g).A<|wR f;exact(Scale.legal_sub.map<|wR c).A ((Zone.legal_dim.map v).A e)
   unfold l
   rw[red_eq,<-Lab.J9,fI,reval_sub _ (λJ=>j.M<|wR p) λJ=>s.M<|wR p,Df hp]
 · intro p i e
   simp[l,Lab.length,e]
 · intro p i e
   unfold l;change _-((localAt i).zone _).dim<=_;rw[q9 e,Lab.J9,T7,q9 e];exact qEm ..
end Batch
lemma ht_grade(U:(C z).Zone a)(f:z.sig.Arr a b):ht (U.ker f)+ht (U.image f)+ Scale.sumOn z.marks (λp=>z.G.res z.D*(U.image f).dim-((red p U).image f).dim)≤ (1+disc z)*ht U:=by
 obtain⟨y,h,rfl⟩:=rep U
 exact(qa vF<|y.qEA f h).trans
  (Batch.qnn h f<|Batch.zoq _<|h.chart f)
abbrev gauge(z:Input):
  QGauge z.G z.P z.marks (z.G.res z.D) z.sig where
 C:=C z
 H:=H z
 red:=red
 legal_red:=legal_red
 depth_nonneg:=Yr z
 free_red hp:=free_red hp
 red_off hp:=red_off hp
 red_carries p:=red_carries p
 δ:=disc z
 δ_nonneg:=dn
 lip:=lip z
 lip_nonneg:=lip_nonneg
 ht:=ht
 ht_isWeight:=qIK
 ht_change:=ht_change
 ht_grade:=ht_grade
end
section
variable{I P:qx}{c:z.sig.Wire}
def Runs(f:P->(I->(C z).Zone c)->(C z).Zone a):Prop:=∃(m n:qt) (k:(Arr P ((Arr (((Arr I<|stamps c)))<|stamps a)))),(0<=m/\(Grow 2 m z.A))/\(0<=n/\(Grow 2 n 1))∧ ∀p (t:(Arr I<|stamps c)) d (x:I->(C z).Zone c),m<=d->(∀i,Stamp.Calls (t i) d<|x i) → Stamp.Calls (k p t) (d+n) (f p x)
namespace Runs
variable{f:P->(I->(C z).Zone c)->(C z).Zone a}
open NSA.ShelfModel NSA.Transfer
lemma f2{Γ:Type*}{D:Z8 Γ}{X Y:qx}{A B:Γ->Type}(a:Val D X A)(b:Val D Y B):Val D (Z7 X Y) (λi=>A i->B i):=⟨λg=>dcR (a.get g)<|b.get g⟩
lemma f1{Γ:Type*}{D:Z8 Γ}{X Y:qx}{A B:Γ->Type}(a:Val D X A)(b:Val D Y B){f:Z7 X Y}{x:X}{F:∀i,A i->B i}{u:∀i,A i}(h:Val D f (a:=λi=>A i->B i) F)(k:Val D x (a:=A) u):Val D (ieval f x) (a:=B) (λi=>F i<|u i):=⟨λg=>db2 (a.get g) (b.get g) (h.get g)<|k.get g⟩
lemma f3{Γ:Type*}{D:Z8 Γ}{X Y Z:qx}{A B E:Γ->Type}(a:Val D X A)(b:Val D Y B)(e:Val D Z E){f:X->Y->Z}{u:∀i:Sigma (λt:Sigma A=>B t.1),E i.1.1}(h:∀(x:X) (y:Y),Val (pT (extend D x a) y<|prev b) (f x y) (a:=λi=>E i.1.1) u)(x:X)(y:Y):opack (λx=>opack<|f x) x y=f x y:=by
 have l:=packWire a (f2 b e) λp=>packWire (prev b) (prev e)<|h p
 refine Claim.use (C:=pT (extend D x a) y<|prev b) ⟨_,eqV (f1 (pR<|prev b) (pR<|prev e) (prev<|f1 (prev a) (prev<|f2 b e) (prev l) here) here)<|h x y⟩ ?_;intro i;rfl
lemma Q1e{T:qx}(r:Z7 P I)(p:P)(t:Z7 I T):opack (λp=>opack λt:Z7 I T=>t<|r p) p t=t (r p):=by
 let d:=pT (pT (extend pS P vM) I vM) T vM;let e:=extend d r<|f2 vJ vI;refine' f3 (D:=e) (f:=λp (t:Z7 I T)=>t<|r p) qh3 (f2 vJ vI) vI _ p t
 rotate_left
 intro i j;let L:=pT (extend e i qh3) j<|prev<|f2 vJ vI
 exact f1 (D:=L) (X:=I) (Y:=T) (f:=j) (x:=r i) qh4 qh3 here
  (f1 (f:=r) (x:=i) (X:=P) (Y:=I) qh5 qh4 vJ vI)
lemma u8{T Z:qx}(r:Z7 P Z)(p:P)(t:T):opack (λp=>opack λ _:T=>r p) p t=r p:=by
 let d:=pT (pT (extend pS P vM) T vM) Z vM;let e:=extend d r<|f2 vJ here;refine' f3 (D:=e) (f:=λp (_:T)=>r p) qh3 vJ vI _ p t
 rotate_left
 intro i j;let L:=pT (extend e i qh3) j qh3;exact f1 (D:=L) (f:=r) (x:=i) (X:=P) (Y:=Z) qh5 qh3 vJ vI
lemma Q0d{T:qx}(k:Z7 P (Z7 T<|stamps a))(r:z.sig.Arr a b)(p:P)(t:T):opack (λp=>opack λt=>Stamp.map (k p t) r) p t=Stamp.map (k p t) r/\opack (λp=>opack λt=>Stamp.ker (k p t) r) p t=Stamp.ker (k p t) r:=by
 let d:=pT (Batch.ub a b) (Batch.pad b)<|vC<|w4 vJ here;let g:=extend d r<|vC<|v0 (w4 qh3 vJ) vI;let u:=pT (extend g P vM) T vM;let e:=extend u k<|f2 vI<|f2 here<|vC<|w4 qh6 qh5
 constructor
 all_goals
  first|refine' f3 (D:=e) (f:=λp t=>Stamp.map (k p t) r) vJ vI (vC<|w4 (pR qh6) qh5) _ p t|refine' f3 (D:=e) (f:=λp t=>Stamp.ker (k p t) r) vJ vI (vC<|w4 (pR qh6) qh6) _ p t
  rotate_left
  intro i j;apply vL;(iterate 4 apply v0);apply v3;exact pR<|pR<|pR qh6;exact pR<|pR qh6;exact pR qh6;apply vL;(iterate 5 apply v0);apply v3;exact pR<|pR<|pR qh6;exact pR<|pR qh6;exact pR qh6;exact qh5;apply vL;(iterate 5 apply v0);apply v3;exact pR<|pR<|pR qh6;exact pR<|pR qh6;exact pR qh6;apply vL;(iterate 3 apply v0);apply v3;exact pR<|pR<|pR qh6;exact pR<|pR qh6;let L:=pT (extend e i vJ) j<|pR vI;have A:Val L (stamps a) _:=vC<|w4 (pR<|pR<|pR qh6)<|pR<|pR qh6;have K:=f1 (D:=L) (X:=P) (Y:=Z7 T<|stamps a) (f:=k) (x:=i) qh4 (f2 qh3 A) vJ vI;exact f1 (D:=L) (X:=T) (Y:=stamps a) (f:=k i) (x:=j) qh3 A K here
 all_goals first|rfl|exact qh6
set_option maxHeartbeats 470000 in
lemma Q1d{T:qx}(k:Z7 P (Z7 T<|stamps a))(s:Z7 P (Z7 T<|stamps b))(p:P)(t:T):opack (λp=>opack λt=>Stamp.pair (k p t)<|s p t) p t=Stamp.pair (k p t) (s p t):=by
 let d:=pT (Batch.ub a b) (Batch.pad<|prod a b)<|vC<|w4 vJ<|wi<|v0 (w4 vJ vI) here;let g:=extend d (q2<|prod a b)<|vC<|v0 (w4 qh3<|wi<|v0 (w4 qh3 vJ) vI)<|wi<|v0 (w4 qh3 vJ) vI;let u:=pT (extend g P vM) T vM;let w:=extend u k<|f2 vI<|f2 here<|vC<|w4 qh6 qh5;let e:=extend w s<|f2 vJ<|f2 vI<|vC<|w4 (pR qh6) qh5;refine' f3 (D:=e) (X:=P) (Y:=T) (Z:=stamps<|prod a b) (f:=λ(p:P) (t:T)=>Stamp.pair (a:=a) (b:=b) (k p t)<|s p t) qh3 vJ (vC<|w4 (pR<|pR qh6)<|wi<|v0 (w4 (pR<|pR qh6)<|pR qh6) qh6) _ p t
 rotate_left
 intro i j;let L:=pT (extend e i qh3) j qh3;apply vL;(iterate 4 apply v0);apply v3;exact(pR<|pR<|pR<|pR qh6);exact(wi<|v0 (w4 (pR<|pR<|pR<|pR qh6)<|pR<|pR<|pR qh6)<|pR<|pR qh6);exact(wi<|v0 (w4 (pR<|pR<|pR<|pR qh6)<|pR<|pR<|pR qh6)<|pR<|pR qh6);apply vL;(iterate 5 apply v0);apply v3;exact(pR<|pR<|pR<|pR qh6);exact(wi<|v0 (w4 (pR<|pR<|pR<|pR qh6)<|pR<|pR<|pR qh6)<|pR<|pR qh6);exact(wi<|v0 (w4 (pR<|pR<|pR<|pR qh6)<|pR<|pR<|pR qh6)<|pR<|pR qh6);exact qh6;apply vL;(iterate 5 apply v0);apply v3;exact(pR<|pR<|pR<|pR qh6);exact(wi<|v0 (w4 (pR<|pR<|pR<|pR qh6)<|pR<|pR<|pR qh6)<|pR<|pR qh6);exact(wi<|v0 (w4 (pR<|pR<|pR<|pR qh6)<|pR<|pR<|pR qh6)<|pR<|pR qh6)
 apply vL;(iterate 5 apply v0);apply v3;exact(pR<|pR<|pR<|pR qh6);exact(pR<|pR<|pR qh6);exact(pR<|pR qh6);apply vL;(iterate 3 apply v0);apply v3;exact(pR<|pR<|pR<|pR qh6);exact(pR<|pR<|pR qh6);have h:Val L (stamps a) _:=vC<|w4 (pR<|pR<|pR<|pR qh6)<|pR<|pR<|pR qh6;have l:=f1 (D:=L) (X:=P) (Y:=Z7 T<|stamps a) (f:=k) (x:=i) qh5 (f2 qh4 h) qh3 vI;exact f1 (D:=L) (X:=T) (Y:=stamps a) (f:=k i) (x:=j) qh4 h l here
 ·rfl
 ·rfl
 apply vL;(iterate 3 apply v0);apply v3;exact(pR<|pR<|pR<|pR qh6);exact(pR<|pR qh6);have r:Val L (stamps b) _:=vC<|w4 (pR<|pR<|pR<|pR qh6)<|pR<|pR qh6;have v:=f1 (D:=L) (X:=P) (Y:=Z7 T<|stamps b) (f:=s) (x:=i) qh5 (f2 qh4 r) vJ vI;exact f1 (D:=L) (X:=T) (Y:=stamps b) (f:=s i) (x:=j) qh4 r v here
 ·rfl
 ·rfl
 all_goals first|rfl|exact pR qh6
lemma output{g:P->(I->(C z).Zone c)->(C z).Zone a}(h:Runs f)(r:∀p x,lL x->f p x=g p x):Runs g:=by obtain⟨m,n,k,j,s,h⟩:=h;refine⟨m,n,k,j,s,λp t d x l calls=>?_⟩;rw[<-r p x (Stamp.Gg (vD λQ _ _=>v2 c Q) (vf t) (d:=λ _=>d) calls)];exact h _ _ _ _ l calls
end Runs
end
end
end
end OAI.NumberTheory.EllipticRank.Forge
end
