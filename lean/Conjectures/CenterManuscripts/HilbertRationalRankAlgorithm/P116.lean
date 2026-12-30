import Conjectures.CenterManuscripts.HilbertRationalRankAlgorithm.P113
import Conjectures.CenterManuscripts.HilbertRationalRankAlgorithm.P114
/- SPDX-License-Identifier: Apache-2.0
Modified for this proof from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2,
CGandGameEngineLearner/goldbach-proofs@e1d01966a06688ad52742408695dc1c57c922722
and cadamcat/tate-shafarevich-finiteness-lean4@7f684fc5d47bc2c0db67b59a84d9485c237994bf.
https://www.apache.org/licenses/LICENSE-2.0 -/
noncomputable section
namespace OAI.NumberTheory
namespace RFS.FinSum.Bin.Rack
open Filter OAI.NumberTheory.RankCircuits Conjectures.Bsd.SeedC03.HeckeWeil.AR WC Stage.Obj
open OAI.NumberTheory.RankCircuits.Square (Stamp)
variable {D:Script} [TapeTheory] {S:FinSum D} {b:S.Bin} {e:Gate →* Gate}
 {h:b.Respects e} (r:Rack h) (s:S.menu) (p:Fee.Probe D)
lemma qJx (u) :
  b.ind s u (S.clips b.H s p u)<=r.qkX.shrink s p u:=by
 have sub:b.ind s u (S.clips b.H s p u)<=(r.qkX.slot s).base u :=
  Tower.Sub.intervalLat_mono _ _ (b.rLe s u) (b.valid.clips_le s p u)
 by_cases hu:Unram D.K u.1
 · rwa [r.qkX.shrink_eq s p ((r.qkX.slot s).enf_eq hu)]
 intro x hx
 refine (r.qkX.mem_shrink s p).mpr ⟨sub hx,λT k => ?_⟩
 have ok:=p.okExtra T k
 apply h.sends_patch s ok.rat u _ hx
 change ((S.slot s).hot u (D.rename e T)).Sends _ (S.basesWith S.view b.H s u)
 rw [D.rename_pure e ok.pure,S.clips_ram b.H s p hu,b.valid.current.bases_ram s hu]
 exact λ _ hy=>((S.mem_shrink s p).mp hy).2 T k
variable (b) in
lemma qJw :
  ∀ᶠ u in cofinite,b.ind s u (S.clips b.H s p u)=(b.spanFace s).base u:=by
 filter_upwards [S.clips_fin b.H s p,S.bases_fin b.H s] with u hu ku
 exact congrArg (b.ind s u) (hu.trans ku.symm)
lemma qr9 (w X) :
  (S.clipped b.H s p (b.a+w)).deg (b.pre s X) +
   ↑(-(S.clipped b.H s p (b.a+w)).price (b.vLo s)) ≤
   (r.qkX.shrunk s p w).deg X:=by
 unfold pre
 erw [← Bundle.deg_interval _ _ _ (b.vLe s)
  ((S.good_clipped b.H s p (b.a+w)).mpr (b.fine_lo.good_view s))
  ((S.good_clipped b.H s p (b.a+w)).mpr (b.fine_hi.good_view s))]
 have k:=((r.qkX.shrunk s p w).integral_shrink
  (λu=>b.ind s u (S.clips b.H s p u))
  (((qJw b s p).and (r.qkX.shrink_fin s p)).mono
   (λ _ h=>h.1.trans h.2.symm))
  (r.qJx s p)).map_inj (λ _ _ h=>h) X
 erw [Hom.id_map] at k
 exact k
lemma ziX (w) :
  (S.clipped b.H s p (b.a+w)).price (S.probe s p⊓b.vHi s) -
   (S.clipped b.H s p (b.a+w)).price (S.probe s p⊓b.vLo s) ≤
   (r.qkX.shrunk s p w).price (r.qkX.probe s p):=by
 let A:=S.clipped b.H s p (b.a+w)
 have xl:A.Good (b.vLo s):=(S.good_clipped ..).mpr (b.fine_lo.good_view s)
 have xh:A.Good (b.vHi s):=(S.good_clipped ..).mpr (b.fine_hi.good_view s)
 have xp:A.Good (S.probe s p):=(S.good_clipped ..).mpr (S.good_probe s p)
 have j:=A.supermod (b.vLo s) (S.probe s p⊓b.vHi s)
 rw [inf_left_comm,inf_eq_left.mpr (b.vLe s),xl.price,(xp.inf xh).price,(xp.inf xl).price,
  (xl.sup (xp.inf xh)).price,← WithBot.coe_add,← WithBot.coe_add,WithBot.coe_le_coe] at j
 have k:=r.qr9 s p w (r.qkX.probe s p)
 rw [r.ziC,(r.qkX.good_shrunk_probe s p w).price] at k
 dsimp only [A] at *
 rw [(xl.sup (xp.inf xh)).price,← WithBot.coe_add,WithBot.coe_le_coe] at k
 linarith only [j,k]
lemma extra_le :
  r.qkX.extra s p<=S.pot b.H s p b.hi - S.pot b.H s p b.lo:=by
 have hw:=mul_le_mul_of_nonneg_left (b.opt_lo.bound b.fine_hi.small)
  (mul_nonneg (sub_nonneg.mpr (p.keep_le_one S.menu s.val)) s.val.nu_pos.le)
 rw [S.pot_shift b.H s p b.fine_hi b.sp_hi b.a,
  S.pot_shift b.H s p b.fine_lo b.sp_lo b.a,
  prong,prong,Cabinet.extra]
 have P:r.qkX.ordinary s=_:=b.span_mass s s.val.width
 rw [P]
 have hl:=r.ziX s p s.val.width
 unfold vLo vHi at *
 linarith only [hw,hl]
end FinSum.Bin.Rack
namespace Model.Spin
open Conjectures.Bsd.SeedC03.HeckeWeil.AR Ops OAI.NumberTheory.RankCircuits Filter Topology Pack
variable {D:Script} [TapeTheory] [FlagTheory.{1}]
 {S:Model D} {e:ℕ ↪ ℕ} {p q:Nat.Primes}
variable [PriceTheory]
 {Q:VPlace D.K q->S.State} {H:S.states}
 (s:S.Spin e p Q H)
def seq (x:ℕ->S.states):s.Family:=λn j=>(s.t n).gr j (x n)
abbrev flat (a:S.states):=s.seq (λ _=>a)
omit [PriceTheory] in
lemma inside (x):s.Inside (s.seq x) :=
 ⟨λn _=>(s.t n).P.lo_le_gr .., λn _=>(s.t n).P.gr_le_hi ..⟩
omit [PriceTheory] in
lemma zGy (x) :
  Tendsto (λn=>S.pay (s.t n).Q x) atTop (𝓝 (S.pay Q x)) :=
 tendsto_finsetSum _ (λv _ =>
  ((tendsto_pi_nhds.mp s.approx v).pair tendsto_const_nhds).const_mul _)
lemma qT7 {a:S.states} (h:S.Nice a) :
  s.Lower (s.flat a)
   (S.pay Q (indic a) - S.tape.ht a - pair (S.price Q) (indic a)) where
 toInside:=s.inside _
 nice n _:=(s.t n).nice_gr h _
 bound:=⟨_,((s.zGy _).sub tendsto_const_nhds).sub (s.upper.pair tendsto_const_nhds),
  λn=>(s.t n).le_test h⟩
lemma qT6 {a} (h:S.meter.Level (Set.range e) a) :
  s.Lower (s.flat a) 0 where
 toInside:=s.inside _
 nice n _:=(s.t n).nice_gr (S.cheap_level h).nice _
 bound:=by
  have t:=(s.tends_price.len.sub s.upper.len).mul_const (len a)
  rw [sub_self,zero_mul] at t
  exact ⟨_,t,λn=>(s.t n).score_level h⟩
omit [PriceTheory] in
private lemma zCH {a b X} (ha:S.meter.Level (Set.range e) a)
  (hb:S.meter.Level (Set.range e) b) (c:IsCompl a b) (h:S.Silent e X) :
  (a⊓X)⊔(b⊓X)=X:=by
 refine eq_of_len_eq (sup_le inf_le_right inf_le_right) ?_
 have k:=len_val (a⊓X) (b⊓X)
 rw [(c.disjoint.mono inf_le_left inf_le_left).eq_bot,len_bot,zero_add] at k
 rw [k,inf_comm,inf_comm b,h.prod ha,h.prod hb, <- mul_add, <- len_val,
  c.inf_eq_bot,c.sup_eq_top,len_bot,zero_add,len_top,total_obj,S.rate_state,mul_one]
lemma cover {a b} (ha:S.meter.Level (Set.range e) a)
  (hb:S.meter.Level (Set.range e) b) (c:IsCompl a b) :
  s.flat a⊔s.flat b=λn=>(s.t n).hi:=by
 funext n j
 change (_⊔_)⊔(_⊔_)=_
 rw [sup_sup_sup_comm,zCH ha hb c ((s.t n).silent_hi j),sup_idem,
  sup_eq_left.mpr ((s.t n).P.lo_le_hi j)]
lemma motion (g a) :
  s.flat (S.motion (Gate.rename e g) a) =
   λn j=>S.motion (Gate.rename e g) (s.flat a n j):=by
 funext n j
 change _=S.motion _ ((_⊓_)⊔_)
 rw [OrderIso.map_sup,OrderIso.map_inf,((s.t n).silent_hi j).motion,((s.t n).silent_lo j).motion]
 rfl
namespace Duo
variable {s} {M:Menu} (d:s.Duo M) (i:Bool)
lemma qEx {x y:ℕ->S.states} {a b} (hx:Tendsto x atTop (𝓝 a))
  (hy:Tendsto y atTop (𝓝 b)) :
  gap (d.lift i (s.seq x)) (d.lift i (s.seq y))<=(s.m i)⁻¹*gap a b :=
 (le_inv_mul_iff₀ (s.pos i)).mpr (le_of_tendsto_of_tendsto' (d.qEr i
  (s.inside x) (s.inside y)) ((hx.gap hy).mono_left ultra_le)
  λn=>(s.t n).P.sum_gap_gr ..)
lemma push:Push (s.m i)⁻¹ (λa=>d.lift i (s.flat a)) where
 nonneg:=(inv_pos.mpr (s.pos i)).le
 bot:=(congrArg _ (funext λn=>funext λj=>(s.t n).P.gr_bot j)).trans (d.lift_lo i)
 top:=(congrArg _ (funext λn=>funext λj=>(s.t n).P.gr_top j)).trans (d.lift_hi i)
 gap_le _ _:=d.qEx i tendsto_const_nhds tendsto_const_nhds
lemma mem_states (a):d.lift i (s.flat a)∈(d.out i).states :=
 closure_induction a (S.dense_fin a)
  ((d.out i).states.rankIsClosed.preimage (d.push i).continuous)
  (λ _ h=>(d.nice_lift i (s.qT7 h)).mem_states)
def g (a:S.states):(d.out i).states:=⟨_,d.mem_states i a⟩
lemma qRL {x:ℕ->S.states} {a} (hx:Tendsto x atTop (𝓝 a)) :
  d.lift i (s.seq x)=(d.g i a).val:=by
 have p:=d.qEx i hx (tendsto_const_nhds (x:=a))
 have q':=d.qEx i (tendsto_const_nhds (x:=a)) hx
 rw [gap_self,mul_zero] at p q'
 exact le_antisymm (gap_eq_zero.mp (le_antisymm p (gap_nonneg ..)))
  (gap_eq_zero.mp (le_antisymm q' (gap_nonneg ..)))
lemma rank (a) :
  Tendsto (λn => ∑ j∈s.sel i n,(s.t n).P.mass j a)
   ultra (𝓝 (s.m i*len (d.g i a))) :=
 d.len_lift i (s.inside (λ _=>a))
lemma len_level {a} (ha:S.meter.Level (Set.range e) a) :
  len (d.g i a)=len a:=by
 apply mul_left_cancel₀ (s.pos i).ne'
 refine tendsto_nhds_unique (d.rank i a) ?_
 simp_rw [Turn.mass_level _ _ ha, <- Finset.sum_mul]
 exact ((s.mass i).mono_left ultra_le).mul_const _
lemma split (a):len (H⊓a)=len H*len (d.g true a):=by
 apply mul_left_cancel₀ (s.pos true).ne'
 rw [mul_left_comm _ (len H)]
 exact tendsto_nhds_unique ((s.split a).mono_left ultra_le)
  ((d.rank true a).const_mul (len H))
def grading:S.Grading e where
 out:=d.out
 wt:=s.wt
 pos:=s.wt_pos
 sum_one:=s.sum_one
 g:=d.g
 mono i:=(d.push i).mono
 top i:=Subtype.ext (d.push i).top
 len_eq a:=by
  refine tendsto_nhds_unique
   (s.combine (f:=λn j=>(s.t n).P.mass j a) (λi=>d.rank i a)) ?_
  simp_rw [Paving.sum_mass]
  exact tendsto_const_nhds
 gate i k a:=Subtype.ext ((congrArg _ (s.motion k a)).trans
  (d.lift_motion i (s.inside (λ _=>a)) k))
 cheap i _ ha:=d.cheap_lift i (s.qT6 ha)
 len_level i:=d.len_level i
 cover i a b ha hb c:=Subtype.ext (by
  change d.lift i (s.flat a)⊔d.lift i (s.flat b) = ⊤
  rw [← d.lift_sup i (s.inside _) (s.inside _),s.cover ha hb c,d.lift_hi])
end Duo
end Model.Spin
end OAI.NumberTheory.RFS
end
noncomputable section
open OAI.NumberTheory.RankCircuits renaming NSA.fixed-> ND,NSA.Plot-> AD,NSA.Pin21.extend-> GB,NSA.Pin21.here-> UF
namespace OAI.NumberTheory
section
open RankCircuits.NSA.Pin21
namespace EllipticRank.Forge
open FQ Gems RankCircuits NSA Growth Flow Press Engine Classical
def spark{F:Frame}(v:V F)(j:(letters F).Key):Assign (temper v j):=
 Pi.single j (.id _)
@[simp] theorem NX {F:Frame} (v:V F) (j:(letters F).Key):
 spark v j j = .id _:=by simp[spark]
variable{z:Input}{ω:Oracle.Eye}
def X9(v:Mode z) (j:Key (abc z)):Firing (fuel v j):=(by refine(im (fgK z (GB (GB start z.2 C2) v (Q2 (Y1 W1 UF))) j L2) _ (d:=?_)).pick ?_;(constructor;exact(Q2 (Y1 (Y1 W1 C3) (K1 (Y1 (Y1 (Y1 W1 C3) L2) UF) rfl vT))));exact(λ ρ=>spark ρ.1.2 ρ.2))
private lemma qoN(v:Mode z)(j:Key (abc z)):
  (X9 v j).send v j=Link.refl _:=by
 (refine(askWire (fgK z (GB (GB start z.f C2) v (Q2 (Y1 W1 UF))) j L2) _ (d:=?_)).use ?_;(constructor;(apply eqV;exact(K1 (Y1 (Y1 (Y1 (Y1 (Y1 W1 C3) (K1 (Y1 (Y1 (Y1 W1 C3) L2) UF) rfl vT)) (K1 (Y1 (Y1 (Y1 W1 C3) L2) UF) rfl vT)) L2) UF) rfl vT);exact(K1 (Y1 (Y1 W1 C3) (K1 (Y1 (Y1 (Y1 W1 C3) L2) UF) rfl vT)) rfl vT)));rintro⟨⟨⟨_,cap0⟩,v⟩,j⟩);exact NX v j
private lemma qoM(v:Mode z){i j:Key (abc z)}(e:i≠j):
  (X9 v j).send v i=0:=by
 (revert e;refine(askWire (GB (fgK z (fgK z (GB start z.f C2) i UF) j L2) v (Q2 (Y1 W1 C3))) _ (d:=?_)).use ?_;(constructor;(apply impV;(apply negV;(apply eqV;exact C3;exact L2));(apply eqV;exact(K1 (Y1 (Y1 (Y1 (Y1 (Y1 W1 qh3) (K1 (Y1 (Y1 (Y1 W1 qh3) UF) L2) rfl vT)) (K1 (Y1 (Y1 (Y1 W1 qh3) UF) L2) rfl vT)) UF) C3) rfl vT);exact(K1 (Y1 (Y1 (Y1 W1 qh3) (K1 (Y1 (Y1 (Y1 W1 qh3) UF) L2) rfl vT)) (K1 (Y1 (Y1 (Y1 W1 qh3) UF) C3) rfl vT)) rfl vT))));rintro⟨⟨⟨⟨_,cap0⟩,i⟩,j⟩,v⟩ e);exact Pi.single_eq_of_ne e _
private lemma qen{F:Frame}{X:Material F}(v:V F)(j:(letters F).Key)(q:Assign X):
  ∀ k∈({j}:Finset _),((spark v j).pre (Y:=X) (q j)) k=q k:=by
 intro k m;have e:=Finset.mem_singleton.mp m;subst k
 unfold Assign.pre;rw[NX];exact AddMonoidHom.id_comp _
private lemma qoL(v:Mode z)(j:Key (abc z)){qqi1:Bed z}(q:Firing qqi1):
  Firing.Agree {j} ((X9 v j).pre (q.send v j)) q:=by
 (refine (askWire (GB (GB (GB (fgK z (GB start z.f C2) j UF) qqi1 (Q2 (Y1 W1 L2))) v (Q2 (Y1 W1 C3))) q (Q2 (Y1 (Y1 W1 qh3) L2))) _ (d:=?_)).use ?_;(constructor;exact(W4 (Y1 (Y1 (Y1 (Y1 (Y1 W1 qh4) (K1 (Y1 (Y1 W1 (Q2 (Y1 W1 (K1 (Y1 W1 qh4) rfl vT)))) qh3) rfl vT)) C3) (K1 (Y1 (Y1 (Y1 (Y1 (Y1 W1 qh4) (K1 (Y1 (Y1 (Y1 W1 qh4) L2) qh3) rfl vT)) C3) (K1 (Y1 (Y1 (Y1 W1 qh4) L2) qh3) rfl vT)) (K1 (Y1 (Y1 (Y1 (Y1 (Y1 W1 qh4) C3) UF) L2) qh3) rfl vT)) rfl vT)) UF)));rintro ⟨⟨⟨⟨⟨_,cap0⟩,j⟩,X⟩,v⟩,q⟩)
 dsimp only
 exact qen (X:=X) v j q
lemma qDe(ω:Oracle.Eye)(v:Mode z){j}(h:(stock z).N9 j):
   (X9 v j).Free ω v {j}:=by
 have a:=uB ω v h
 refine ⟨a,⟨a.ready,λ i k=> ?_⟩,λ{qqi1} q b=> ?_⟩
 · by_cases e:i=j
   · subst i
     rw[qoN]
     exact a
   · rw[qoM v e]
     exact Link.sink_zero a.ready (uB ω v k).ready
 ·exact⟨q.send v j,b.2 j h,qoL v j q⟩
private lemma zzk{F:Frame}{a:(letters F).Target}{j i:(letters F).Key}{x:(letters F).Expr a}:
  (∃ c,x=DFinsupp.single j c)->x i≠0->i=j:=by
 rintro ⟨_,rfl⟩ n
 by_contra e;simpa[e,Ne.symm e] using n
lemma zzl{a:Target (abc z)}{j:Key (abc z)}{x:Expr a}
  (h:(pred (GB (fgA z (fgK z (GB start z.2 C2) j UF) a L2) x (Q2 (Y1 (Y1 W1 (u0 z C3)) UF))) (λ ρ=>∃ c,ρ.2=DFinsupp.single ρ.1.1.2 c))):
  x.support <= {j}:=by
 intro i n
 (revert h n;refine (askWire (fgK z (GB (fgA z (fgK z (GB start z.f C2) j UF) a L2) x (Q2 (Y1 (Y1 W1 (u0 z C3)) UF))) i qh3) _ (d:=?_)).use ?_;(constructor;(apply impV;exact(W4 (Y1 (Y1 (Y1 (Y1 W1 qh4) qh3) C3) L2));(apply impV;exact(W4 (Y1 (Y1 (Y1 W1 (Q2 (Y1 W1 (K1 (Y1 W1 qh4) rfl vT)))) (K1 (Y1 (Y1 (Y1 W1 (K1 (Y1 W1 qh4) rfl vT)) C3) L2) rfl vT)) UF));exact(W4 (Y1 (Y1 (Y1 W1 (Q2 (Y1 W1 (K1 (Y1 W1 qh4) rfl vT)))) (K1 (Y1 (Y1 W1 (Q2 (Y1 W1 (K1 (Y1 W1 qh4) rfl vT)))) qh3) rfl vT)) UF)))));rintro ⟨⟨⟨⟨⟨_,cap0⟩,j⟩,a⟩,x⟩,i⟩ h n)
 dsimp only at n ⊢;simp only [DFinsupp.mem_support_toFun] at n
 apply Finset.mem_singleton.mpr;exact zzk (F:=cap0) (a:=a) (x:=x) (j:=j) (i:=i) h n
lemma qFJ{a:Target (abc z)}{j}(h:(stock z).N9 j){x:Expr a}
  (l:x.support <= {j}):(stock z).Good x:=
 ⟨(stock z).RN ⟨inferInstance,by simpa⟩ l,λ _ _ _=>trivial⟩
def EQ(v:Mode z)(j:Key (abc z))(g k:Guard (abc z)):=
 (pred (fgG z (fgG z (fgK z (GB (GB start z.2 C2) v (Q2 (Y1 W1 UF))) j L2) k C3) g qh3) (λ ρ=>Test.pull (Assign.panel (spark ρ.1.1.1.2 ρ.1.1.2) ρ.1.1.1.2 ρ.1.2) ρ.1.1.2.tag.r.code<=Test.pull (Assign.panel (spark ρ.1.1.1.2 ρ.1.1.2) ρ.1.1.1.2 ρ.2) ρ.1.1.2.tag.r.code))
lemma SV{P:Probe}{Γ:Type _}{C:P -> Context Γ}{I:P->Obj}{A:Γ->Type _}
  {v:∀ i,Val (C i) (I i) A} {f:∀ t,A t} (h:AD (λ i=>(C i).e)):
  AD (λ i=>Image.pick (C:=C i) (I:=I i) ⟨A,v i⟩ f):=by
 unfold Image.pick;exact M1 Γ A f h
private lemma zBW{F:Frame}{X:Material F}(p:Assign X)(v:V F)(g k:(letters F).Guard)
  (l:(p.panel v k).pull X.code<=(p.panel v g).pull X.code):
  (X.play (p.panel v (g ∪ k))).scene<=(X.play (p.panel v g)).scene:=by
 rw[Slab.scene_play,Slab.scene_play]
 refine CZ AY ((Test.pull_mono (p.zdd v g k).le _).trans ?_)
 rw[Test.add_pull];exact Test.add_le.mpr ⟨AY,l⟩
private lemma zQr{v:Mode z}{j:Key (abc z)}{g k:Guard (abc z)}
  {Γ:Type*} {C:Context Γ} {F:Γ->Frame} {V0:∀ t,V (F t)} {J:∀ t,(letters (F t)).Key} {G K:∀ t,(letters (F t)).Guard}
  (hF:Val C z.f F) (hv:Val C v V0) (hj:Val C j J) (hk:Val C k K) (hg:Val C g G)
  (a:((X9 v j).panel v (g⊔k)).Good) (b:((X9 v j).panel v g).Good) (l:EQ v j g k):
  ((X9 v j).panel v (g⊔k)).gross ω<=((X9 v j).panel v g).gross ω:=by
 refine (a.record ω).mono (b.record ω) ?_
 (revert l;refine (askWire C _ (d:=?_)).use ?_;(constructor;(apply impV;exact(W4 (Y1 (Y1 (Y1 (Y1 (Y1 W1 hF) hv) hj) hk) hg));exact(W4 (Y1 (Y1 (Y1 (Y1 (Y1 W1 hF) hv) (K1 (Y1 (Y1 W1 hF) (K1 (Y1 (Y1 (Y1 W1 hF) hv) hj) rfl vT)) rfl vT)) (K1 (Y1 (Y1 (Y1 (Y1 W1 hF) hv) (K1 (Y1 (Y1 (Y1 W1 hF) hv) hj) rfl vT)) (K1 (Y1 (Y1 (Y1 (Y1 (Y1 W1 hF) (K1 (Y1 (Y1 (Y1 W1 hF) hv) hj) rfl vT)) (K1 (Y1 (Y1 (Y1 W1 hF) hv) hj) rfl vT)) hv) (K1 (Y1 (Y1 (Y1 W1 (Q2 (Y1 W1 (K1 (Y1 W1 hF) rfl vT)))) hg) hk) rfl vT)) rfl vT)) rfl vT)) (K1 (Y1 (Y1 (Y1 (Y1 W1 hF) hv) (K1 (Y1 (Y1 (Y1 W1 hF) hv) hj) rfl vT)) (K1 (Y1 (Y1 (Y1 (Y1 (Y1 W1 hF) (K1 (Y1 (Y1 (Y1 W1 hF) hv) hj) rfl vT)) (K1 (Y1 (Y1 (Y1 W1 hF) hv) hj) rfl vT)) hv) hg) rfl vT)) rfl vT)))));intro t n)
 dsimp only at n ⊢
 exact zBW (spark (V0 t) (J t)) (V0 t) (G t) (K t) n
private lemma zBU{j}(h:(stock z).N9 j){v:Mode z}{g k}
  (hg:(stock z).Ok g) (sg:root g <= {j})
  (hk:(stock z).Ok k) (sk:root k <= {j}) (l:EQ v j g k):
  Firing.charge ω v (g⊔k)<=Firing.charge ω v g:=by
 have a:=qDe ω v h
 have b:=a.ok.1
 rw[a.IF (hg.sup hk) (by rw[TW];exact sup_le sg sk),a.IF hg sg]
 refine sub_le_sub ?_ AY
 let Z:=(fgG z (fgG z (fgK z (GB (GB start z.f C2) v (Q2 (Y1 W1 UF))) j L2) k C3) g qh3)
 exact zQr (v:=v) (j:=j) (g:=g) (k:=k) (C:=Z) qh4 qh3 C3 L2 UF ((X9 v j).n3 _ b (hg.sup hk)) ((X9 v j).n3 _ b hg) l
lemma zBZ{j}(h:(stock z).N9 j){v:Mode z}{g k}
  (hg:(stock z).Ok g) (sg:root g <= {j})
  (hk:(stock z).Ok k) (sk:root k <= {j}) (l:EQ v j g k) {o}:
  (Slice ω v).motor.Knows o g k:=
 Market.Knows.free hg hk (zBU (ω:=ω) h hg sg hk sk l)
end EllipticRank.Forge
end
section
open RankCircuits.NSA Pin21
namespace EllipticRank.Forge
open FQ Gems RankCircuits NSA Growth Flow Press Engine Classical
namespace Kiln
variable{F:Frame}{a:Shape F.g}(x:Bundle F.C.tokens a)
abbrev glass(v:V F)(t:Test (F.K.ports v) a.Label):
  Mold F v a:=
 ⟨⟨x.ctx,0,t⟩,id⟩
variable(r:Voice a)
abbrev slot:(letters F).Key:=
 let h:(letters F).Fund:= .inl 0
 ⟨⟨_,x,r⟩,0,⟨⟨0,0,0,h⟩,h⟩⟩
def rod:(letters F).Expr (port F a):=
 DFinsupp.single (slot x r) (.id,r.cast)
def cord:(letters F).Expr ⟨a,r⟩:=
 DFinsupp.single (slot x r) (.id, .id _)
def line(t:F.Cmd r)(d:ℝ):(letters F).Guard:=
 {⟨⟨a,r⟩,t,d,cord x r⟩}
variable(v:V F)
@[simp] theorem zph (u):
  zjf F v ((spark v (slot x r)).render (rod x r) (r.code u))=u:=by
 rw[rod,Assign.render_single,NX,AddMonoidHom.comp_id,amp_apply]
 change zjf F (a:=a) v (liftHom LinearMap.id (r.cast _),r.cast _)=_
 rw[Voice.cast_code]
 cases v <;> rfl
def hear(g:(letters F).Guard):Test (F.K.ports v) a.Label:=
 ((spark v (slot x r)).panel v g).pull r.code
@[simp] theorem qG4:hear x r v ∅ = 0:=by simp[hear]
lemma qG9(g h):
  Ties (hear x r v (g ∪ h)) (hear x r v g+hear x r v h):=by
 unfold hear;rw[← Test.add_pull]
 exact(Assign.zdd _ _ _ _).pull _
@[simp] theorem qG5 (d):
  hear x r v {⟨_,eye F a,d,rod x r⟩} =
   Test.exact (hurdle F v+δ v d) id:=by
 have e:=ping_shift (eye F a) v 0 d
 rw[zero_add,zfA,Test.exact_shift] at e
 simp [hear,Assign.probe,e,Function.comp_def]
 congr 1;funext u;exact zph x r v u
def i7(t:F.Cmd r)(u:F.K.V)(d:ℝ):Test (F.K.hot u) a.Label:=
 ((t u).shift (F.depth+d)).pull r.code
@[simp] theorem jO (t:F.Cmd r) (u:F.K.V) (d:ℝ):
  hear x r (some u) (line x r t d)=i7 r t u d:=by
 simp [hear,line,Assign.probe,i7,Function.comp_def]
 congr 1;funext z
 rw[cord,Assign.render_single,NX,AddMonoidHom.comp_id,amp_apply];rfl
lemma qG7(g t)(e:Ties (hear x r v g) t):
  ((spark v (slot x r)).mold v g (rod x r)).Same (glass x v t):=by
 refine ⟨.refl _,λ _=>map_zero (δ v),?_,λ u=>zph ..⟩
 simpa only[Assign.mold,glass,Ctx.Reindex.refl,Equiv.coe_refl,Test.pull_id] using! e
end Kiln
open HX.Knobs
variable{z:Input}{a b:z.sig.Wire}
def qhJ(a:z.Reg):Obj.{1}:=
 (obj (GB (GB start z.2 C2) a.1 (Q2 (Y1 W1 UF))) (λ ρ=>Bundle (Catalog.tokens ρ.1.2.C) ρ.2))
abbrev Batch(a:z.Reg):Type 1:=qhJ a
namespace Batch
variable(x:Batch a)(r:z.Voices a)
def scene(v:Mode z):Scene v a:=(by refine(im (GB (GB (GB (GB start z.2 C2) a.1 (Q2 (Y1 W1 UF))) x (Q2 (Y1 (Y1 W1 L2) UF))) v (Q2 (Y1 W1 C3))) _ (d:=?_)).pick ?_;(constructor;exact(Q2 (Y1 (Y1 (Y1 W1 qh3) UF) C3)));exact(λ ρ=>Kiln.glass ρ.1.2 ρ.2 0))
def slot:Key (abc z):=(by refine(im (GB (GB (GB (GB start z.2 C2) a.1 (Q2 (Y1 W1 UF))) x (Q2 (Y1 (Y1 W1 L2) UF))) r (Q2 (Y1 (Y1 W1 C3) L2))) _ (d:=?_)).pick ?_;(constructor;exact(Q2 (Y1 W1 (K1 (Y1 W1 qh3) rfl vT))));exact(λ ρ=>Kiln.slot ρ.1.2 ρ.2))
def rod:Expr (socket a):=(by refine(im (GB (GB (GB (GB start z.2 C2) a.1 (Q2 (Y1 W1 UF))) x (Q2 (Y1 (Y1 W1 L2) UF))) r (Q2 (Y1 (Y1 W1 C3) L2))) _ (d:=?_)).pick ?_;(constructor;exact(Q2 (Y1 (Y1 W1 (K1 (Y1 W1 qh3) rfl vT)) (K1 (Y1 (Y1 W1 qh3) C3) rfl vT))));exact(λ ρ=>Kiln.rod ρ.1.2 ρ.2))
lemma footprint:(x.rod r).support <= {x.slot r}:=
 zzl (by (refine(askWire (GB (GB (GB (GB start z.f C2) a.val (Q2 (Y1 W1 UF))) x (Q2 (Y1 (Y1 W1 L2) UF))) r (Q2 (Y1 (Y1 W1 C3) L2))) _ (d:=?_)).use ?_;(constructor;exact(W4 (Y1 (Y1 (Y1 (Y1 W1 qh3) (K1 (Y1 (Y1 (Y1 (Y1 W1 qh3) C3) L2) UF) rfl vT)) (K1 (Y1 (Y1 W1 qh3) C3) rfl vT)) (K1 (Y1 (Y1 (Y1 (Y1 W1 qh3) C3) L2) UF) rfl vT))));rintro⟨⟨⟨⟨_,cap0⟩,cap1⟩,x⟩,r⟩);exact⟨_,rfl⟩)
def P5:=(stock z).N9 (x.slot r)
def D8(h:x.P5 r):Plan a:=
 ⟨⊥,x.rod r,(stock z).OG,qFJ h (x.footprint r)⟩
lemma qPX:Legal (@D8 z):=by
 refine T4 λ _ a ha=>A4 λ _ j x hx=>A4 λ _ k r hr=>
  A4 λ I l h _=> ?_
 have p:=((ha.reindex j).reindex k).reindex l
 have q:=(hx.reindex k).reindex l
 have s:=hr.reindex l
 exact⟨C4 _ I,M1 _ _ _ (X1 _ _ (X1 _ _ (X1 _ _ (C4 _ I) p) q) s)⟩
variable{r}
def Ce(h:x.P5 r){g:Guard (abc z)}(hg:(stock z).Ok g):Plan a:=
 (x.D8 r h).plus hg
lemma qFz(h:x.P5 r){g:Guard (abc z)}(hg:(stock z).Ok g):
 (x.Ce h hg).g=g:=bot_sup_eq _
variable{x}
def film(x:Batch a)(r:z.Voices a)(v:Mode z)(g:Guard (abc z))(m:Scene v a):=
 (pred (GB (fgG z (GB (GB (GB (GB (GB start z.2 C2) v (Q2 (Y1 W1 UF))) a.1 (Q2 (Y1 W1 L2))) x (Q2 (Y1 (Y1 W1 C3) UF))) r (Q2 (Y1 (Y1 W1 qh3) L2))) g qh4) m (Q2 (Y1 (Y1 (Y1 W1 qh5) qh4) qh3))) (λ ρ=>∃ u,Ties (Kiln.hear ρ.1.1.1.2 ρ.1.1.2 ρ.1.1.1.1.1.2 ρ.1.2) u/\ρ.2=Kiln.glass ρ.1.1.1.2 ρ.1.1.1.1.1.2 u))
private lemma zfa{F:Frame}{a:Shape F.g}(x:Bundle F.C.tokens a)
  (r:Voice a) (v:V F) (g:(letters F).Guard) (m:Mold F v a)
  (h:∃ u,Ties (Kiln.hear x r v g) u/\m=Kiln.glass x v u):
  ((spark v (Kiln.slot x r)).mold v g (Kiln.rod x r)).Same m:=by
 exact h.elim λ u w=>Eq.mpr (HY (Mold.Same _) w.2) (Kiln.qG7 x r v g u w.1)
private lemma qtg{v:Mode z}{m:Scene v a}{g:Guard (abc z)}
  {Γ:Type*} {C:Context Γ} {F:Γ->Frame} {V0:∀ t,V (F t)} {A:∀ t,Shape (F t).g} {X:∀ t,Bundle (F t).C.tokens (A t)}
  {R:∀ t,Voice (A t)} {G:∀ t,(letters (F t)).Guard} {M:∀ t,Mold (F t) (V0 t) (A t)}
  (hF:Val C z.f F) (hv:Val C v V0) (ha:Val C a.val A) (hx:Val C x X) (hr:Val C r R) (hg:Val C g G) (hm:Val C m M):
  (pred (GB (fgG z (GB (GB (GB (GB (GB start z.2 C2) v (Q2 (Y1 W1 UF))) a.1 (Q2 (Y1 W1 L2))) x (Q2 (Y1 (Y1 W1 C3) UF))) r (Q2 (Y1 (Y1 W1 qh3) L2))) g qh4) m (Q2 (Y1 (Y1 (Y1 W1 qh5) qh4) qh3))) (λ ρ=>∃ u,Ties (Kiln.hear ρ.1.1.1.2 ρ.1.1.2 ρ.1.1.1.1.1.2 ρ.1.2) u/\ρ.2=Kiln.glass ρ.1.1.1.2 ρ.1.1.1.1.1.2 u))->(Y2 (X9 v (x.slot r)) v g (x.rod r)).Same m:=by
 (refine (askWire C _ (d:=?_)).use ?_;(constructor;(apply impV;exact(W4 (Y1 (Y1 (Y1 (Y1 (Y1 (Y1 (Y1 W1 hF) hv) ha) hx) hr) hg) hm));exact(W4 (Y1 (Y1 (Y1 (Y1 (Y1 W1 hF) hv) ha) (K1 (Y1 (Y1 (Y1 (Y1 (Y1 (Y1 (Y1 W1 hF) ha) (K1 (Y1 (Y1 (Y1 W1 hF) hv) (K1 (Y1 (Y1 (Y1 (Y1 W1 hF) ha) hx) hr) rfl vT)) rfl vT)) (K1 (Y1 (Y1 (Y1 W1 hF) hv) (K1 (Y1 (Y1 (Y1 (Y1 W1 hF) ha) hx) hr) rfl vT)) rfl vT)) hv) hg) (K1 (Y1 (Y1 (Y1 (Y1 W1 hF) ha) hx) hr) rfl vT)) rfl vT)) hm))));intro t n)
 dsimp only at n ⊢
 exact zfa (X t) (R t) (V0 t) (G t) (M t) n
lemma eN(ω:Oracle.Eye){v:Mode z}{m:Scene v a}(h:x.P5 r)
   (E:Plan a) (g) (eg:E.g=g) (ex:E.x=x.rod r) (s:root g <= {x.slot r})
   (t:(pred (GB (fgG z (GB (GB (GB (GB (GB start z.2 C2) v (Q2 (Y1 W1 UF))) a.1 (Q2 (Y1 W1 L2))) x (Q2 (Y1 (Y1 W1 C3) UF))) r (Q2 (Y1 (Y1 W1 qh3) L2))) g qh4) m (Q2 (Y1 (Y1 (Y1 W1 qh5) qh4) qh3))) (λ ρ=>∃ u,Ties (Kiln.hear ρ.1.1.1.2 ρ.1.1.2 ρ.1.1.1.1.1.2 ρ.1.2) u/\ρ.2=Kiln.glass ρ.1.1.1.2 ρ.1.1.1.1.1.2 u))):
   Depicts ω m E:=by
 refine ⟨_,_,(qDe ω v h).down ?_,?_⟩
 · rw[Plan.i8,ex,eg];exact sup_le s (x.footprint r)
 · rw[Plan.shoot,ex,eg]
   let Z:=(GB (fgG z (GB (GB (GB (GB (GB start z.f C2) v (Q2 (Y1 W1 UF))) a.val (Q2 (Y1 W1 L2))) x (Q2 (Y1 (Y1 W1 C3) UF))) r (Q2 (Y1 (Y1 W1 qh3) L2))) g qh4) m (Q2 (Y1 (Y1 (Y1 W1 qh5) qh4) qh3)))
   exact qtg (x:=x) (r:=r) (m:=m) (v:=v) (g:=g) (C:=Z) qh6 qh5 qh4 qh3 C3 L2 UF t
private lemma stem{F:Frame}{a:Shape F.g}(x:Bundle F.C.tokens a)(r:Voice a)(v:V F)
 (g:(letters F).Guard) (u:Test (F.K.ports v) a.Label) (h:Ties (Kiln.hear x r v g) u):
 ∃ q,Ties (Kiln.hear x r v g) q/\Kiln.glass x v u=Kiln.glass x v q:=⟨u,h,rfl⟩
private lemma zQx{F:Frame}{a:Shape F.g}(x:Bundle F.C.tokens a)(r:Voice a)(v:V F):
  ∃ q,Ties (Kiln.hear x r v ∅) q/\Kiln.glass x v 0=Kiln.glass x v q:=
 stem x r v ∅ 0 (by rw[Kiln.qG4];exact .refl _)
private lemma zQt{F:Frame}{a:Shape F.g}(x:Bundle F.C.tokens a)(r:Voice a)(v:V F)(d:ℝ):
  ∃ q,Ties (Kiln.hear x r v {⟨_,eye F a,-d,Kiln.rod x r⟩}) q ∧
   Kiln.glass x v (Test.exact (hurdle F v - δ v d) id)=Kiln.glass x v q:=
 stem x r v _ _ (by rw[Kiln.qG5,map_neg,dcT];exact .refl _)
lemma Qz(ω:Oracle.Eye)(v:Mode z)(h:x.P5 r):
   Depicts ω (x.scene v) (x.D8 r h):=by
 refine eN ω h _ ⊥ rfl rfl ?_ ?_
 · exact (Firing.Sm (bot_le:⊥ <= ({see (seeAll a) 0 (x.rod r)}:Guard (abc z)))).trans (by rw[NE];exact x.footprint r)
 · (refine (askWire (GB (GB (GB (GB (GB start z.f C2) v (Q2 (Y1 W1 UF))) a.val (Q2 (Y1 W1 L2))) x (Q2 (Y1 (Y1 W1 C3) UF))) r (Q2 (Y1 (Y1 W1 qh3) L2))) _ (d:=?_)).use ?_;(constructor;exact(W4 (Y1 (Y1 (Y1 (Y1 (Y1 (Y1 (Y1 W1 qh4) qh3) C3) L2) UF) (K1 (Y1 W1 (Q2 (Y1 W1 (K1 (Y1 W1 qh4) rfl vT)))) rfl vT)) (K1 (Y1 (Y1 (Y1 (Y1 W1 qh4) C3) L2) qh3) rfl vT))));intro t)
   exact zQx t.1.2 t.2 t.1.1.1.2
def after(x:Batch a)(v:Mode z)(d:(ND ℝ)):Scene v a:=
 (by refine(im (GB (GB (GB (GB (GB start z.2 C2) a.1 (Q2 (Y1 W1 UF))) x (Q2 (Y1 (Y1 W1 L2) UF))) v (Q2 (Y1 W1 C3))) d C2) _ (d:=?_)).pick ?_;(constructor;exact(Q2 (Y1 (Y1 (Y1 W1 qh4) L2) qh3)));exact(λ ρ=>Kiln.glass ρ.1.1.2 ρ.1.2 (Test.exact (hurdle ρ.1.1.1.1.2 ρ.1.2 - DFunLike.coe (δ ρ.1.2) ρ.2) (λ w=>w))))
lemma qti(ω:Oracle.Eye)(v:Mode z)(h:x.P5 r)(d:Tick z.G):
  Depicts ω (x.after v d.val) ((x.D8 r h).lost d):=by
 refine eN ω h _ {see (seeAll a) (-d.val) (x.rod r)} (bot_sup_eq _) rfl
  (by simpa only [NE] using x.footprint r) ?_
 (refine (askWire (GB (GB (GB (GB (GB (GB start z.f C2) v (Q2 (Y1 W1 UF))) a.val (Q2 (Y1 W1 L2))) x (Q2 (Y1 (Y1 W1 C3) UF))) r (Q2 (Y1 (Y1 W1 qh3) L2))) d.val C2) _ (d:=?_)).use ?_;(constructor;(apply W4;(iterate 7 apply Y1);apply W1;exact qh5;exact qh4;exact qh3;exact C3;exact L2;(apply K1;apply Y1;apply Y1;apply W1;exact(Q2 (Y1 W1 (K1 (Y1 W1 qh5) rfl vT)));(apply K1;(iterate 5 apply Y1);apply W1;exact(K1 (Y1 W1 qh5) rfl vT);exact(K1 (Y1 (Y1 W1 qh5) qh3) rfl vT);exact(K1 (Y1 (Y1 W1 qh5) qh3) rfl vT);(apply mapV;exact UF);exact(K1 (Y1 (Y1 (Y1 (Y1 W1 qh5) qh3) C3) L2) rfl vT);rfl;rfl);rfl;rfl);exact(K1 (Y1 (Y1 (Y1 (Y1 (Y1 W1 qh5) qh3) C3) qh4) UF) rfl vT)));intro t)
 dsimp only
 exact zQt t.1.1.2 t.1.2 t.1.1.1.1.2 t.2
end EllipticRank.Forge.Batch
end
section
open RankCircuits.NSA.Pin21
namespace EllipticRank.Forge
open FQ Gems RankCircuits NSA Growth Flow Press Engine Classical FiniteEnum
namespace Parcel
variable{F:Frame}
section
variable(v:V F)(s:Finset (letters F).Key)
abbrev stockroom:=letI:=Fintype.ofFinite (Seq s);Slab.pi (tray v s)
def racked:Assign (stockroom v s):=
 scatter (emb s) λ i=>
  Pi.evalAddMonoidHom (λ k=>(tray v s k).A) i
@[simp] theorem racked_at (i):
  racked v s (emb s i)=Pi.evalAddMonoidHom _ i:=
 Nn _ _ _
lemma racked_off{j}(h:j∉s):racked v s j=0:=
 Mn _ _ _ (by rintro⟨i,rfl⟩;exact h (emb_mem ..))
end
variable(s:Finset (letters F).Key)
abbrev src:=Shape.pi λ i=>(emb s i).tag.a
abbrev load:Bundle F.C.tokens (src s):=
 letI:=Fintype.ofFinite (Seq s)
 .pi λ i=>(emb s i).tag.lot
abbrev view:(stockroom none s).c.Reindex (load s).ctx:=
 letI:=Fintype.ofFinite (Seq s)
 (Bundle.piView λ i=>(emb s i).tag.lot).symm
def select:(j:(letters F).Key)->(src s).Hom j.tag.a:=
 scatter (emb s) λ i=>LinearMap.proj i
def BC{t:(letters F).Target}:(letters F).Expr t →+ (src s).Hom t.a:=
 DFinsupp.sumAddHom λ j=>{
  toFun c:=c.1.comp (select s j)
  map_zero':=rfl
  map_add' _ _:=rfl }
variable{t:(letters F).Target}(x:(letters F).Expr t)
lemma take(j:(letters F).Key)(u:(stockroom none s).c.Ω)(r):
   j.tag.r.cast (racked none s j ((stockroom none s).code u)) r =
    select s j ((view s).b u r):=by
 by_cases m:j∈s
 · obtain ⟨i,rfl⟩:=hits s m
   rw[racked_at,select,Nn]
   exact congrFun ((emb s i).tag.r.cast_code (u i)) r
 · rw[racked_off _ _ m,select,Mn]
   · simp
   ·rintro⟨i,rfl⟩;exact m (emb_mem ..)
@[simp] theorem label (u:(stockroom none s).c.Ω):
   ((racked none s).render x ((stockroom none s).code u)).1 =
     liftHom (BC s x) ((view s).b u):=by
 funext r;rw[liftHom_apply]
 induction x using DFinsupp.induction with
 | h0=>simp
 | ha i c x _ _ ih=>
   have e:BC s (DFinsupp.single i c:(letters F).Expr t)=c.1.comp (select s i):=by
     rw[BC,DFinsupp.sumAddHom_single]
     rfl
   simp [ih,e]
   exact HY c.1 (take s i u r)
variable(g:(letters F).Guard)
abbrev zG6:=Shape.pi λ i=>(emb g i).target.a
def ZX:(src s).Hom (zG6 g):=
 LinearMap.pi λ i=>BC s (emb g i).expr
def event(c:(letters F).Claim)(u:(stockroom none s).c.Ω):=
 liftHom (BC s c.expr) ((view s).b u)
def result(u:(stockroom none s).c.Ω):=liftHom (ZX s g) ((view s).b u)
lemma zHK:
   Ties (((racked none s).panel none g).pull (stockroom none s).code)
    (Test.exact 1 (result s g)):=by
 simp only [Assign.panel,Test.sum_pull,Assign.probe,ping_none,
   Test.exact_pull,Function.comp_def,label]
 change Ties (∑ c∈g,Test.exact 1 (event s c)) _
 apply Ties.both
 · apply Test.sum_le.mpr;intro c m
   obtain ⟨i,rfl⟩:=hits g m
   refine Test.exact_le.mpr λ _ _ h=>funext λ r=>
    congrFun (congrFun (h.eq (f:=result s g) AY) r) i
 · refine Test.exact_le.mpr λ _ _ h=>funext λ r=>funext λ i=>
    congrFun (h.eq (f:=event s (emb g i)) (Test.le_sum (T:=λ c=>Test.exact 1 (event s c)) (emb_mem g i))) r
lemma represent{a:Shape F.g}(x:(letters F).Expr (port F a)):
  ((racked none s).mold none g x).Same
   (((Kiln.glass (load s) none 0).ker (ZX s g)).map (BC s x)):=by
 refine ⟨view s,λ i=>rfl,?_,λ u=>label s x u⟩
 simp only [Assign.mold,Mold.map,Mold.ker,Mold.stamp,Kiln.glass,zero_add,Test.pull_id]
 exact zHK s g
end EllipticRank.Forge.Parcel
end
section
open RankCircuits.NSA Pin21
namespace EllipticRank.Forge
open FQ Gems RankCircuits NSA Growth Flow Press Engine Classical HX.Knobs
variable{z:Input}{a b:z.sig.Wire}
open HX
private lemma zho(L:Lab z)(E:Plan a)
   {g k} (hg:(stock z).Ok g) (hk:(stock z).Ok k)
   (h:∀ o,L.motor.Knows o E.lockup g):
   L.zone (E.plus (hg.sup hk))=L.zone (E.plus hg)⊓L.zone (E.plus hk):=by
 apply UJ
 · intro o p m
   obtain ⟨i,w,t,e⟩:=L.motor.b9.mp m
   change L.motor.Silent o ((EllipticRank.Engine.Op.load (plug i) ((E.g⊔(g⊔k))))) at t
   rw[Op.load_sup,Op.load_sup] at t
   rw[Zone.mem_inf]
   refine ⟨L.motor.b9.mpr ⟨i,w,?_,e⟩,L.motor.b9.mpr ⟨i,w,?_,e⟩⟩
   · rw[Card.plus,Op.load_sup];exact t.fst.both t.snd.fst
   · rw[Card.plus,Op.load_sup];exact t.fst.both t.snd.snd
 · intro o p m
   obtain ⟨a',b⟩:=Zone.mem_inf.mp m
   obtain ⟨i,w,t,rfl⟩:=L.motor.b9.mp b
   rw[Card.plus,Op.load_sup] at t
   refine L.motor.b9.mpr ⟨i,w,?_,rfl⟩
   rw[Card.plus,Op.load_sup,Op.load_sup]
   exact t.fst.both (((L.motor.Dh hg (h o) w.plays t.fst).mp a').both t.snd)
private lemma zhr(L:Lab z)(E:Plan a)(d:Tick z.G)
   {g} (hg:(stock z).Ok g)
   (h:∀ o,L.motor.Knows o E.lockup g):
   L.zone (E.plus (hg.shift d.e9)) =
    (L.zone E).rollPre (z.G.res d.val) (L.zone (E.plus hg)):=by
 apply UJ
 · intro o p m
   have a:=(L.motor.UV _ _) m
   exact Zone.mem_rollPre.mpr ⟨a,(L.motor.zrf d E hg (h o) a).mpr m⟩
 · intro o p m
   obtain ⟨a,b⟩:=Zone.mem_rollPre.mp m
   exact(L.motor.zrf d E hg (h o) a).mp b
namespace Batch
variable(x:Batch a)(r:z.Voices a)
def medium(r:z.Voices a):Target (abc z):=(by refine(im (GB (GB (GB start z.2 C2) a.1 (Q2 (Y1 W1 UF))) r (Q2 (Y1 (Y1 W1 L2) UF))) _ (d:=?_)).pick ?_;(constructor;exact(Q2 (Y1 W1 (K1 (Y1 W1 C3) rfl vT))));exact(λ ρ=>{ a:=ρ.1.2,r:=ρ.2 }))
def cord:Expr (medium r):=(by refine(im (GB (GB (GB (GB start z.2 C2) a.1 (Q2 (Y1 W1 UF))) x (Q2 (Y1 (Y1 W1 L2) UF))) r (Q2 (Y1 (Y1 W1 C3) L2))) _ (d:=?_)).pick ?_;(constructor;exact(Q2 (Y1 (Y1 W1 (K1 (Y1 W1 qh3) rfl vT)) (K1 (Y1 (Y1 (Y1 W1 qh3) C3) UF) rfl vT))));exact(λ ρ=>Kiln.cord ρ.1.2 ρ.2))
variable{r}
def heat(t:z.Cmd r):Sensor (medium r):=(by refine(im (GB (GB (GB (GB start z.2 C2) a.1 (Q2 (Y1 W1 UF))) r (Q2 (Y1 (Y1 W1 L2) UF))) t (Q2 (Y1 (Y1 (Y1 W1 C3) L2) UF))) _ (d:=?_)).pick ?_;(constructor;exact(Q2 (Y1 (Y1 W1 (K1 (Y1 W1 qh3) rfl vT)) (K1 (Y1 (Y1 (Y1 W1 qh3) C3) L2) rfl vT))));exact(λ ρ=>ρ.2))
def line(t:z.Cmd r):Guard (abc z):={see (heat t) 0 (x.cord r)}
lemma Jb:(x.cord r).support <= {x.slot r}:=
 zzl (by (refine(askWire (GB (GB (GB (GB start z.f C2) a.val (Q2 (Y1 W1 UF))) x (Q2 (Y1 (Y1 W1 L2) UF))) r (Q2 (Y1 (Y1 W1 C3) L2))) _ (d:=?_)).use ?_;(constructor;exact(W4 (Y1 (Y1 (Y1 (Y1 W1 qh3) (K1 (Y1 (Y1 (Y1 (Y1 W1 qh3) C3) L2) UF) rfl vT)) (K1 (Y1 (Y1 (Y1 W1 qh3) C3) UF) rfl vT)) (K1 (Y1 (Y1 (Y1 (Y1 W1 qh3) C3) L2) UF) rfl vT))));rintro⟨⟨⟨⟨_,cap0⟩,cap1⟩,x⟩,r⟩);exact⟨_,rfl⟩)
lemma QU(t:z.Cmd r):root (x.line t) <= {x.slot r}:=by
 rw[line,NE];exact x.Jb
variable{t:z.Cmd r}
lemma WJ(h:x.P5 r)(ht:z.Valid t):(stock z).Ok (x.line t):=by
 refine Budget.P4 ⟨?_,?_⟩ z.G.mod_zero (qFJ h (x.Jb))
 · rw[show WX (medium r)=a.val from by (refine (askWire (GB (GB (GB start z.f C2) a.val (Q2 (Y1 W1 UF))) r (Q2 (Y1 (Y1 W1 L2) UF))) _ (d:=?_)).use ?_;(constructor;(apply eqV;exact(K1 (Y1 (Y1 W1 C3) (K1 (Y1 (Y1 (Y1 W1 C3) L2) UF) rfl vT)) rfl vT);exact L2));rintro ⟨⟨⟨_,cap0⟩,cap1⟩,r⟩);rfl]
   exact a.property
 · (revert ht;refine(askWire (GB (GB (GB (GB start z.f C2) a.val (Q2 (Y1 W1 UF))) r (Q2 (Y1 (Y1 W1 L2) UF))) t (Q2 (Y1 (Y1 (Y1 W1 C3) L2) UF))) _ (d:=?_)).use ?_;(constructor;(apply impV;exact(W4 (Y1 (Y1 (Y1 (Y1 W1 qh3) C3) L2) UF));exact(W4 (Y1 (Y1 (Y1 W1 qh3) (K1 (Y1 (Y1 (Y1 W1 qh3) C3) L2) rfl vT)) (K1 (Y1 (Y1 (Y1 (Y1 W1 qh3) C3) L2) UF) rfl vT)))));rintro⟨⟨⟨⟨_,cap0⟩,cap1⟩,r⟩,t⟩ ht);exact ht
def AQ(h:x.P5 r)(t:z.Cmd r)(ht:z.Valid t):Plan a:=
 x.Ce h (x.WJ h ht)
def HM(t:z.Cmd r)(i:z.loc):Scene (hot z i) a:=
 (by refine(im (GB (GB (GB (GB (GB (GB start z.2 C2) a.1 (Q2 (Y1 W1 UF))) x (Q2 (Y1 (Y1 W1 L2) UF))) i (Q2 (Y1 W1 C3))) r (Q2 (Y1 (Y1 W1 qh3) C3))) t (Q2 (Y1 (Y1 (Y1 W1 qh4) qh3) UF))) _ (d:=?_)).pick ?_;(constructor;exact(Q2 (Y1 (Y1 (Y1 W1 qh5) (K1 (Y1 (Y1 W1 qh5) C3) rfl vT)) qh4)));exact(λ ρ=>Kiln.glass ρ.1.1.1.2 (some ρ.1.1.2) (Kiln.i7 ρ.1.2 ρ.2 ρ.1.1.2 0)))
variable(ω:Oracle.Eye)(i:z.loc)
private lemma zQu{F:Frame}{a:Shape F.g}(x:Bundle F.C.tokens a)(r:Voice a)(i:F.K.V)(t:F.Cmd r):
  ∃ q,Ties (Kiln.hear x r (some i) (Kiln.line x r t 0)) q/\Kiln.glass x (some i) (Kiln.i7 r t i 0)=Kiln.glass x (some i) q:=by
 refine ⟨_,?_,rfl⟩
 rw[Kiln.jO];exact .refl _
private lemma zQs{F:Frame}{a:Shape F.g}(x:Bundle F.C.tokens a)(r:Voice a)(i:F.K.V)(t:F.Cmd r)(u:F.Cmd r):
  ∃ q,Ties (Kiln.hear x r (some i) (Kiln.line x r t 0 ∪ Kiln.line x r u 0)) q/\Kiln.glass x (some i) (Kiln.i7 r (t+u) i 0)=Kiln.glass x (some i) q:=by
 refine ⟨_,?_,rfl⟩
 refine (Kiln.qG9 x r (some i) (Kiln.line x r t 0) (Kiln.line x r u 0)).trans ?_
 rw[Kiln.jO,Kiln.jO]
 simp [Kiln.i7]
 exact .refl _
private lemma zQw{F:Frame}{a:Shape F.g}(x:Bundle F.C.tokens a)(r:Voice a)(i:F.K.V)(t:F.Cmd r)(D:ℝ):
  ∃ q,Ties (Kiln.hear x r (some i) (Kiln.line x r t (-D))) q/\Kiln.glass x (some i) (Kiln.i7 r (λ v=>(t v).shift (-D)) i 0)=Kiln.glass x (some i) q:=by
 refine ⟨_,?_,rfl⟩
 rw[Kiln.jO]
 simp [Kiln.i7,GV]
 exact .refl _
private lemma zQv{F:Frame}{a:Shape F.g}(x:Bundle F.C.tokens a)(r:Voice a)(i:F.K.V)(t:F.Cmd r)(ht:F.Valid t):
  Kiln.hear x r (some i) (Kiln.line x r t 0)<=Kiln.hear x r (some i) {⟨_,eye F a,0,Kiln.rod x r⟩}:=by
 rw[Kiln.qG5,Kiln.jO]
 unfold Kiln.i7
 refine ((ht i).2.1.shift _).pull_le ?_
 simp [hurdle]
 exact λ _ _ h=>HY r.code (h.eq (f:=(λ w=>w)) AY)
lemma ZD(h:x.P5 r)(ht:z.Valid t):
  Depicts ω (x.HM t i) (x.AQ h t ht):=by
 refine eN ω h _ (x.line t) (qFz ..) rfl (x.QU _) ?_
 (refine (askWire (GB (GB (GB (GB (GB (GB start z.f C2) i (Q2 (Y1 W1 UF))) a.val (Q2 (Y1 W1 L2))) x (Q2 (Y1 (Y1 W1 C3) UF))) r (Q2 (Y1 (Y1 W1 qh3) L2))) t (Q2 (Y1 (Y1 (Y1 W1 qh4) C3) UF))) _ (d:=?_)).use ?_;(constructor;(apply W4;(iterate 7 apply Y1);apply W1;exact qh5;exact(K1 (Y1 (Y1 W1 qh5) qh4) rfl vT);exact qh3;exact C3;exact L2;(apply K1;apply Y1;apply Y1;apply W1;exact(Q2 (Y1 W1 (K1 (Y1 W1 qh5) rfl vT)));(apply K1;(iterate 5 apply Y1);apply W1;exact(K1 (Y1 W1 qh5) rfl vT);exact(K1 (Y1 (Y1 (Y1 W1 qh5) qh3) L2) rfl vT);exact(K1 (Y1 (Y1 (Y1 (Y1 W1 qh5) qh3) L2) UF) rfl vT);apply C2;exact(K1 (Y1 (Y1 (Y1 (Y1 W1 qh5) qh3) C3) L2) rfl vT);rfl;rfl);rfl;rfl);exact(K1 (Y1 (Y1 (Y1 (Y1 (Y1 (Y1 W1 qh5) qh3) C3) qh4) L2) UF) rfl vT)));intro y)
 dsimp only
 exact zQu y.1.1.2 y.1.2 y.1.1.1.1.2 y.2
private lemma zou{Γ:Type*}{C:Context Γ}{F:Γ->Frame}{A:∀ b,Shape (F b).g}
  {X:∀ b,Bundle (F b).C.tokens (A b)} {R:∀ b,Voice (A b)} {I:∀ b,(F b).K.V} {T:∀ b,(F b).Cmd (R b)}
  (hF:Val C z.f F) (ha:Val C a.val A) (hr:Val C r R) (ht:Val C t T) (hi:Val C i I) (hx:Val C x X):
  z.Valid t-> EQ (hot z i) (x.slot r) {see (seeAll a) 0 (x.rod r)} (x.line t):=by
 (refine (askWire C _ (d:=?_)).use ?_;(constructor;(apply impV;exact(W4 (Y1 (Y1 (Y1 (Y1 W1 hF) ha) hr) ht));(apply W4;(iterate 5 apply Y1);apply W1;exact hF;exact(K1 (Y1 (Y1 W1 hF) hi) rfl vT);exact(K1 (Y1 (Y1 (Y1 (Y1 W1 hF) ha) hx) hr) rfl vT);(apply K1;apply Y1;apply Y1;apply W1;exact(Q2 (Y1 W1 (K1 (Y1 W1 hF) rfl vT)));(apply K1;(iterate 5 apply Y1);apply W1;exact(K1 (Y1 W1 hF) rfl vT);exact(K1 (Y1 (Y1 (Y1 W1 hF) ha) hr) rfl vT);exact(K1 (Y1 (Y1 (Y1 (Y1 W1 hF) ha) hr) ht) rfl vT);apply C2;exact(K1 (Y1 (Y1 (Y1 (Y1 W1 hF) ha) hx) hr) rfl vT);rfl;rfl);rfl;rfl);(apply K1;apply Y1;apply Y1;apply W1;exact(Q2 (Y1 W1 (K1 (Y1 W1 hF) rfl vT)));(apply K1;(iterate 5 apply Y1);apply W1;exact(K1 (Y1 W1 hF) rfl vT);exact(K1 (Y1 (Y1 W1 hF) ha) rfl vT);exact(K1 (Y1 (Y1 W1 hF) ha) rfl vT);apply C2;exact(K1 (Y1 (Y1 (Y1 (Y1 W1 hF) ha) hx) hr) rfl vT);rfl;rfl);rfl;rfl))));intro b k)
 dsimp only at k ⊢
 exact zQv (X b) (R b) (I b) (T b) k
private lemma lock(h:x.P5 r)(ht:z.Valid t){o}:
  (Slice ω (hot z i)).motor.Knows o ((x.D8 r h).lockup) (x.line t):=by
 have e:(x.D8 r h).lockup = {see (seeAll a) 0 (x.rod r)}:=bot_sup_eq _
 have r0:root ({see (seeAll a) 0 (x.rod r)}:Guard (abc z)) <= {x.slot r}:=by rw[NE];exact x.footprint r
 refine zBZ h (Plan.QG _) (Eq.mpr (HY (λ g=>root g <= {x.slot r}) e) r0) (x.WJ h ht) (x.QU _) ?_
 refine Eq.mpr (HY (λ g=>EQ (hot z i) (x.slot r) g (x.line t)) e) ?_
 let Z:=(GB (GB (GB (GB (GB (GB start z.f C2) a.val (Q2 (Y1 W1 UF))) r (Q2 (Y1 (Y1 W1 L2) UF))) t (Q2 (Y1 (Y1 (Y1 W1 C3) L2) UF))) i (Q2 (Y1 W1 qh3))) x (Q2 (Y1 (Y1 W1 qh4) qh3)))
 exact zou (x:=x) (i:=i) (t:=t) (C:=Z) qh5 qh4 qh3 C3 L2 UF ht
abbrev L5(h:x.P5 r)(t:z.Cmd r)(ht:z.Valid t):=
 (Slice ω (hot z i)).zone (x.AQ h t ht)
lemma qXj(h:x.P5 r)(ht:z.Valid t):
  x.L5 ω i h t ht<=(Slice ω (hot z i)).zone (x.D8 r h):=
 (Slice ω (hot z i)).motor.UV (x.D8 r h) (x.WJ h ht)
private lemma pour{u:z.Cmd r}{Γ:Type*}{C:Context Γ}{F:Γ->Frame}{A:∀ b,Shape (F b).g}
  {X:∀ b,Bundle (F b).C.tokens (A b)} {R:∀ b,Voice (A b)} {I:∀ b,(F b).K.V} {T:∀ b,(F b).Cmd (R b)} {U:∀ b,(F b).Cmd (R b)}
  (hF:Val C z.f F) (hi:Val C i I) (ha:Val C a.val A) (hx:Val C x X) (hr:Val C r R) (ht:Val C t T) (hu:Val C u U):
  film x r (hot z i) (x.line t⊔x.line u) (x.HM (t+u) i):=by
 (refine (askWire C _ (d:=?_)).use ?_;(constructor;(apply W4;(iterate 7 apply Y1);apply W1;exact hF;exact(K1 (Y1 (Y1 W1 hF) hi) rfl vT);exact ha;exact hx;exact hr;(apply K1;(iterate 3 apply Y1);apply W1;exact(Q2 (Y1 W1 (K1 (Y1 W1 hF) rfl vT)));(apply K1;apply Y1;apply Y1;apply W1;exact(Q2 (Y1 W1 (K1 (Y1 W1 hF) rfl vT)));(apply K1;(iterate 5 apply Y1);apply W1;exact(K1 (Y1 W1 hF) rfl vT);exact(K1 (Y1 (Y1 (Y1 W1 hF) ha) hr) rfl vT);exact(K1 (Y1 (Y1 (Y1 (Y1 W1 hF) ha) hr) ht) rfl vT);apply C2;exact(K1 (Y1 (Y1 (Y1 (Y1 W1 hF) ha) hx) hr) rfl vT);rfl;rfl);rfl;rfl);(apply K1;apply Y1;apply Y1;apply W1;exact(Q2 (Y1 W1 (K1 (Y1 W1 hF) rfl vT)));(apply K1;(iterate 5 apply Y1);apply W1;exact(K1 (Y1 W1 hF) rfl vT);exact(K1 (Y1 (Y1 (Y1 W1 hF) ha) hr) rfl vT);exact(K1 (Y1 (Y1 (Y1 (Y1 W1 hF) ha) hr) hu) rfl vT);apply C2;exact(K1 (Y1 (Y1 (Y1 (Y1 W1 hF) ha) hx) hr) rfl vT);rfl;rfl);rfl;rfl);rfl;rfl);exact(K1 (Y1 (Y1 (Y1 (Y1 (Y1 (Y1 W1 hF) ha) hx) hi) hr) (K1 (Y1 (Y1 (Y1 (Y1 (Y1 W1 hF) ha) hr) ht) hu) rfl vT)) rfl vT)));intro b)
 dsimp only
 exact zQs (X b) (R b) (I b) (T b) (U b)
lemma qXf(h:x.P5 r){u:z.Cmd r}(ht:z.Valid t)(hu:z.Valid u):
  x.L5 ω i h (t+u) (ht.add hu)=x.L5 ω i h t ht⊓x.L5 ω i h u hu:=by
 refine Eq.trans ?_ (zho (Slice ω (hot z i)) (x.D8 r h)
  (x.WJ h ht) (x.WJ h hu) (λ _=>x.lock ω i h ht))
 apply (x.ZD ω i h (ht.add hu)).shows.eq
 apply Depicts.shows
 refine eN ω h _ (x.line t⊔x.line u) (bot_sup_eq _) rfl
  (by rw[TW];exact sup_le (x.QU t) (x.QU u)) ?_
 let Z:=(GB (GB (GB (GB (GB (GB (GB start z.f C2) i (Q2 (Y1 W1 UF))) a.val (Q2 (Y1 W1 L2))) x (Q2 (Y1 (Y1 W1 C3) UF))) r (Q2 (Y1 (Y1 W1 qh3) L2))) t (Q2 (Y1 (Y1 (Y1 W1 qh4) C3) UF))) u (Q2 (Y1 (Y1 (Y1 W1 qh5) qh3) L2)))
 exact pour (x:=x) (r:=r) (i:=i) (t:=t) (u:=u) (C:=Z) qh6 qh5 qh4 qh3 C3 L2 UF
private lemma delay(D:ND ℝ){Γ:Type*}{C:Context Γ}{F:Γ->Frame}{A:∀ b,Shape (F b).g}
  {X:∀ b,Bundle (F b).C.tokens (A b)} {R:∀ b,Voice (A b)} {I:∀ b,(F b).K.V} {T:∀ b,(F b).Cmd (R b)} {U:Γ->ℝ}
  (hF:Val C z.f F) (hi:Val C i I) (ha:Val C a.val A) (hx:Val C x X) (hr:Val C r R) (ht:Val C t T) (hu:Val C D U):
  film x r (hot z i) {see (heat t) (-D) (x.cord r)} (x.HM (z.waitCmd t D) i):=by
 (refine (askWire C _ (d:=?_)).use ?_;(constructor;(apply W4;(iterate 7 apply Y1);apply W1;exact hF;exact(K1 (Y1 (Y1 W1 hF) hi) rfl vT);exact ha;exact hx;exact hr;(apply K1;apply Y1;apply Y1;apply W1;exact(Q2 (Y1 W1 (K1 (Y1 W1 hF) rfl vT)));(apply K1;(iterate 5 apply Y1);apply W1;exact(K1 (Y1 W1 hF) rfl vT);exact(K1 (Y1 (Y1 (Y1 W1 hF) ha) hr) rfl vT);exact(K1 (Y1 (Y1 (Y1 (Y1 W1 hF) ha) hr) ht) rfl vT);(apply mapV;exact hu);exact(K1 (Y1 (Y1 (Y1 (Y1 W1 hF) ha) hx) hr) rfl vT);rfl;rfl);rfl;rfl);exact(K1 (Y1 (Y1 (Y1 (Y1 (Y1 (Y1 W1 hF) ha) hx) hi) hr) (K1 (Y1 (Y1 (Y1 (Y1 (Y1 W1 hF) ha) hr) ht) hu) rfl vT)) rfl vT)));intro b)
 dsimp only
 exact zQw (X b) (R b) (I b) (T b) (U b)
set_option maxHeartbeats 470000 in
lemma qXk(h:x.P5 r)(ht:z.Valid t)(d:Tick z.G):
   x.L5 ω i h _ (ht.waitCmd d.nonneg) =
    ((Slice ω (hot z i)).zone (x.D8 r h)).rollPre (z.G.res d.val) (x.L5 ω i h t ht):=by
 refine Eq.trans ?_ (zhr _ _ _ (x.WJ h ht) (λ _=>x.lock ω i h ht))
 apply (x.ZD ω i h (ht.waitCmd d.nonneg)).shows.eq
 apply Depicts.shows
 refine eN ω h _ {see (heat t) (-d.val) (x.cord r)} ?_ rfl
   (by rw[NE];exact x.Jb) ?_
 · change ⊥ ⊔ (x.line t).shift _=_
   simp [line]
 · let D:=d.val
   let Z:=(GB (GB (GB (GB (GB (GB (GB start z.f C2) i (Q2 (Y1 W1 UF))) a.val (Q2 (Y1 W1 L2))) x (Q2 (Y1 (Y1 W1 C3) UF))) r (Q2 (Y1 (Y1 W1 qh3) L2))) t (Q2 (Y1 (Y1 (Y1 W1 qh4) C3) UF))) D C2)
   exact delay (x:=x) (r:=r) (i:=i) (t:=t) (D:=D) (C:=Z) qh6 qh5 qh4 qh3 C3 L2 UF
end EllipticRank.Forge.Batch
end
namespace EllipticRank.Low
open RankCircuits.NSA.Pin21 RankCircuits RankCircuits.NSA RankCircuits.Growth RankCircuits.HX RankCircuits.Square
lemma Hr{plain}(z:Plates plain){x}(p)(U:(z.V x).Sub):
  (z.onDouble p U).zone=z.red₂ p U.zone:=by
 change _⊓z.red₂ p (z.v x)⊔z.den₂ p=_
 rw[inf_eq_left.mpr (z.Q.red_mono p U.hi), <- z.red_den,
  sup_eq_left.mpr (z.Q.red_mono p U.lo)]
namespace Render
variable{z:Plates false}{ρ:Scope z.toParams}{o:KitParts ρ.drop}(F:Render z ρ o)
private lemma Jj{u:ND ℝ}(r:Scope z.toParams)(h:z.d.Mod u):r.L.Mod u:=by
 have dr:z.d<z.r:=by
  by_contra! l
  exact z.gaps_d.2 (X3 z.on_r.2 l)
 exact h.mono (dr.trans (z.on_h.2.trans r.bigger)).le
include F
variable[Pages z]
lemma qFr:TrayPage o.out where
 free_Y₂_mass:=by
  intro s p h1 h2
  refine HH F.tune (@TrayPage.free_Y₂_mass false z _ s p h1 h2) (Rules.free (F.gentle_Y₂ s p) (JB _) (Tune.Fix.mul (F.tune.fix2) F.fix_B) (F.S6 (F.tune.fix_res ?_)))
  exact Jj (z:=z) ρ h1.mu.2
 ey₂_wide:=by
  intro s p x h k e
  have h':=z.ey₂_wide h k e
  rw[← Hr,HX.Obj.Sub.zone_inj] at h' ⊢
  refine HH F.tune (h') (Rules.and (Rules.epi (F.ey₂ s p x)) (Rules.sub_eq (dcv (F.ey₂ s p x)) (F.double x p (dcv (F.ev s x)))))
 roll_le_tray:=by
  intro s p q h1 h2 h3 m
  refine HH F.tune (@TrayPage.roll_le_tray false z _ s p q h1 h2 h3 m) (dcY (Portal.Gentle.roll (F.gentle_Y₂ s p) (JB _) F.fix_B) (F.tray s p q m))
 pour_surj:=by
  intro s p q h1 h2 h3 m
  refine HH F.tune (@TrayPage.pour_surj false z _ s p q h1 h2 h3 m) (Rules.epi (F.pour s p q m))
 pour_ker:=by
  intro s p q h1 h2 h3 m
  refine HH F.tune (@TrayPage.pour_ker false z _ s p q h1 h2 h3 m) (Rules.sub_eq (dcv (F.pour s p q m)) (Portal.Gentle.roll ((F.gentle_Y₂ s p).obj (F.tray s p q m)) (JB _) F.fix_B))
 tray_unwind:=by
  intro s p q h1 h2 h3
  refine HH F.tune (@TrayPage.tray_unwind false z _ s p q h1 h2 h3) (Rules.sub_eq (F.tray s p q (Params.unwind z.toParams p q .canon)) (Portal.Gentle.roll (F.gentle_Y₂ s p) (JB _) (Tune.Fix.half F.fix_B)))
 tray_dim_mass:=by
  classical
  intro s p q m h1 h2 h3 h4
  refine HH F.tune (@TrayPage.tray_dim_mass false z _ s p q m h1 h2 h3 h4) (dds (dc2 (F.tray s p q m)) (Tune.Span.sub (Tune.Span.add (Tune.Fix.times (Tune.Fix.half (Tune.Fix.mul (F.tune.fix3) F.fix_B)) (F.S6 (F.tune.fix_res ?_))) (F.cost s p m)) (zBE (p=z.q) (F.S6 (F.tune.fix_res ?_)) F.tune.zero)))
  · exact Jj (z:=z) ρ h1.mu.2
  · rw[Params.fare_eq]
    exact Jj (z:=z) ρ ((dc6 h3 ((z.log_mod z.q z.q_mem).mono z.gaps_d.1.le)).mul (z.nu29 h1))
 pour_sub:=by
  intro s p q m n h1 h2 h3 h4 h5 h6
  refine HH F.tune (@TrayPage.pour_sub false z _ s p q m n h1 h2 h3 h4 h5 (F.flies.mpr h6)) (Rules.kK (F.tray s p q m) (F.tray s p q n) (Portal.id _) (F.fly s p m n _) (F.pour s p q m) (F.pour s p q n))
 ey₂_vy₂:=by
  intro s p x y A h1 h2 h3
  refine HH F.tune (@TrayPage.ey₂_vy₂ false z _ s p x y A h1 h2 (F.pass h3)) (EH (Portal.Maps.comp (F.ey₂ s p y) (F.vy₂ p x y A)) (Portal.Maps.comp (F.ver₂ s p A) (F.ey₂ s p x)))
 res₂_ey₂:=by
  intro s t p x h1 h2 h3 h4
  refine HH F.tune (@TrayPage.res₂_ey₂ false z _ s t p x h1 h2 h3 h4) (EH (Portal.Maps.comp (F.res₂ s t p) (F.ey₂ s p x)) (F.ey₂ t p x))
 pour_res:=by
  intro s t p q m h1 h2 h3 h4 h5
  refine HH F.tune (@TrayPage.pour_res false z _ s t p q m h1 h2 h3 h4 h5) (Rules.kK (F.tray s p q m) (F.tray t p q m) (F.res₂ s t p) (F.resY s t p m) (F.pour s p q m) (F.pour t p q m))
 pour_ver:=by
  intro s p q m n A h1 h2 h3 h4 h5 h6 h7
  refine HH F.tune (@TrayPage.pour_ver false z _ s p q m n A h1 h2 h3 h4 h5 h6 (F.flies.mpr h7)) (Rules.kK (F.tray s p q m) (F.tray s p q n) (F.ver₂ s p A) (F.fly s p m n (Params.vertical z.toParams p A)) (F.pour s p q m) (F.pour s p q n))
 pour_ey:=by
  intro s p q x h1 h2 h3 h4
  refine HH F.tune (@TrayPage.pour_ey false z _ s p q x h1 h2 h3 h4) (Rules.kK (F.film x p) (F.tray s p q .canon) (Portal.Maps.comp (F.ver₂ s p (Params.powMat z.toParams z.q (hnatCast q))) (F.ey₂ s p x)) (F.ey s p x) (F.slice x p) (F.pour s p q .canon))
 pour_more:=by
  intro s p q q' m h1 h2 h3 h4 h5 h6
  refine HH F.tune (@TrayPage.pour_more false z _ s p q q' m h1 h2 h3 h4 h5 h6) (Rules.kK (F.tray s p q m) (F.tray s p q' m) (F.ver₂ s p (Params.powMat z.toParams z.q (hnatCast q' - hnatCast q))) (Portal.id (F.Y s p m)) (F.pour s p q m) (F.pour s p q' m))
lemma qFl:EdgePage o.out where
 fly_edge_cleared:=by
  intro s t p m n A h1 h2 h3 h4 h5 h6 h7
  refine HH F.tune (@EdgePage.fly_edge_cleared false z _ s t p m n A h1 h2 h3 h4 h5 (F.flies.mpr h6) (F.flies.mpr h7)) (dcY (Portal.Maps.image (F.fly s p m n A) (Portal.Maps.image (F.pour s p 0 m) (dcI (Portal.Matches.inc (F.tray s p _ m)) (dcv (F.res₂ s t p))))) (Portal.Maps.image (F.pour s p 0 n) (dcI (Portal.Matches.inc (F.tray s p _ n)) (dcv (F.res₂ s t p)))))
lemma qFp:MaskPage o.out where
 emit_MM:=by
  intro s p q x y m n A h1 h2 h3 h4 h5 h6 h7 h8 h9
  refine HH F.tune (@MaskPage.emit_MM false z _ s p q x y m n A h1 h2 h3 h4 h5 h6 h7 h8 (F.flies.mpr h9)) (dcY (Portal.Maps.image (Portal.Maps.prod (F.pour s p q m) (F.pour s p q n)) (dcI (Portal.Maps.prod (Portal.Matches.inc (F.tray s p q m)) (Portal.Matches.inc (F.tray s p q n))) (Portal.Maps.image (Portal.Maps.prod (F.ey₂ s p x) (F.ey₂ s p y)) (F.red_pair x y p (dcI (Portal.Maps.prod (F.ev s x) (F.ev s y)) (Portal.Maps.graph (F.br s A))))))) (Portal.Maps.graph (F.fly s p m n (Params.atPrime z.toParams p A))))
end EllipticRank.Low.Render
section
open RankCircuits.NSA Pin21
namespace EllipticRank.Forge
open FQ Gems RankCircuits NSA Growth Flow Press Engine HX.Knobs
variable{z:Input}{a b:z.sig.Wire}
def Batch.stage(x:Batch a):Stage z:=(by refine(im (GB (GB (GB start z.2 C2) a.1 (Q2 (Y1 W1 UF))) x (Q2 (Y1 (Y1 W1 L2) UF))) _ (d:=?_)).pick ?_;(constructor;exact(Q2 (Y1 W1 C3)));exact(λ ρ=>Bundle.ctx ρ.2))
abbrev Batch.Ready(x:Batch a):=x.stage.Sound
namespace Plan
open FiniteEnum
private lemma zgK{P:Probe}{s u:P-> bM z}(h:AD s)(g:AD u):AD (λ i=>s i⊔u i):=
 M1 _ _ _ (X1 _ _ (X1 _ _ (C4 _ P) h) g)
set_option maxHeartbeats 470000 in
private lemma zg9{P:Probe}{s:P->AlphabetH}{a:∀ i,Target (s i)}{e:∀ i,Expr (a i)}
  (hs:AD s) (ha:AD a) (h:AD e):AD (λ i=>(e i).support):=by
 classical
 let ctx:=λ i:P=>GB (GB (GB start (s i) C2) (a i)
  (a:=λ t=>t.2.Target) (Q2 (Y1 W1 UF))) (e i)
  (a:=λ t=>t.1.2.Expr t.2) (Q2 (Y1 (Y1 W1 L2) UF))
 have hctx:AD (λ i=>(ctx i).e):=X1 _ _
  (X1 _ _ (X1 _ _ (C4 _ P) hs) ha) h
 have pinned:=SV (P:=P)
  (Γ:=(r:(t:(_:Unit)×Alphabet)×t.2.Target)×r.1.2.Expr r.2)
  (C:=ctx) (I:=λ i=>HFinset (keys (s i))) (A:=λ r=>Finset r.1.1.2.Key)
  (v:=λ i=>Q2 (Y1 W1 (Q2 (Y1 W1 C3))))
  (f:=λ ρ=>DFinsupp.support ρ.2) hctx
 exact pinned
lemma qOZ:Legal (@Plan.i8 z):=by
 refine T4 λ _ a ha=>A4 λ I j E h=> ?_
 have u:=ha.reindex j
 have r:AD (λ i=>root (E i).g):=M1 _ _ _ (X1 _ _ (C4 _ I) h.1)
 exact zgK r (zg9 (s:=λ _=>abc z) constPlot (((Lab.cold z).motor.qPP I).app u) h.2)
def zC8(s:bM z):z.shapes:=(by refine(im (fgS z (GB start z.2 C2) s UF) _ (d:=?_)).pick ?_;(constructor;exact(Q2 (Y1 W1 L2)));exact(λ ρ=>Parcel.src ρ.2))
def zG5(g:Guard (abc z)):z.shapes:=(by refine(im (fgG z (GB start z.2 C2) g UF) _ (d:=?_)).pick ?_;(constructor;exact(Q2 (Y1 W1 L2)));exact(λ ρ=>Parcel.zG6 ρ.2))
lemma qd3{s}(h:(stock z).Fits s):z.Active (zC8 s):=by
 have:=h.1
 let w:=opack λ i=>Gl (Key.tag (atIdx s i))
 rw[show zC8 s=z.pi₀ w from by (refine (askWire (fgS z (GB start z.f C2) s UF) _ (d:=?_)).use ?_;(constructor;(apply eqV;exact(K1 (Y1 (Y1 W1 L2) UF) rfl vT);(apply K1;(iterate 3 apply Y1);apply W1;exact L2;exact(Q2 (Y1 (Y1 W1 (Q2 (Y1 W1 (K1 (Y1 W1 L2) rfl vT)))) UF));(apply packInterD;(case hi=>exact(Q2 (Y1 (Y1 W1 (Q2 (Y1 W1 (K1 (Y1 W1 L2) rfl vT)))) UF)));(case hj=>exact(Q2 (Y1 W1 L2)));(case k=>exact λ ρ=>(emb ρ.1.2 ρ.2).tag.a);(case hf=>intro;exact(K1 (Y1 (Y1 W1 C3) (K1 (Y1 (Y1 W1 (K1 (Y1 W1 C3) rfl vT)) (K1 (Y1 (Y1 (Y1 (Y1 W1 (Q2 (Y1 (Y1 W1 (Q2 (Y1 W1 (K1 (Y1 W1 C3) rfl vT)))) L2))) (Q2 (Y1 W1 (K1 (Y1 W1 C3) rfl vT)))) (K1 (Y1 (Y1 W1 (Q2 (Y1 W1 (K1 (Y1 W1 C3) rfl vT)))) L2) rfl vT)) UF) rfl vT)) rfl vT)) rfl vT));rfl;rfl);rfl;rfl)));rintro ⟨⟨_,cap0⟩,s⟩);dsimp only;erw [dite_eq_left (inferInstance:Finite (Seq s))]]
 apply z.pi_active
 letI:Testable (idx s):=E2 z.G _
 intro i;unfold w;rw[opack_apply (by exact T4 λ J j hj=>M1 _ _ _ (X1 _ _ (C4 _ J) (M1 _ _ _ (X1 _ _ (C4 _ J) ((G4 (atIdx s)).map hj)))))]
 exact(h.2 _ (mem ..)).1.1
lemma qd4{g}(h:(stock z).Ok g):z.Active (zG5 g):=by
 have:=h.1
 let w:=opack λ i=>WX (Claim.target (atIdx g i))
 rw[show zG5 g=z.pi₀ w from by (refine (askWire (fgG z (GB start z.f C2) g UF) _ (d:=?_)).use ?_;(constructor;(apply eqV;exact(K1 (Y1 (Y1 W1 L2) UF) rfl vT);(apply K1;(iterate 3 apply Y1);apply W1;exact L2;exact(Q2 (Y1 (Y1 W1 (Q2 (Y1 W1 (K1 (Y1 W1 L2) rfl vT)))) UF));(apply packInterD;(case hi=>exact(Q2 (Y1 (Y1 W1 (Q2 (Y1 W1 (K1 (Y1 W1 L2) rfl vT)))) UF)));(case hj=>exact(Q2 (Y1 W1 L2)));(case k=>exact λ ρ=>(emb ρ.1.2 ρ.2).target.a);(case hf=>intro;exact(K1 (Y1 (Y1 W1 C3) (K1 (Y1 (Y1 W1 (K1 (Y1 W1 C3) rfl vT)) (K1 (Y1 (Y1 (Y1 (Y1 W1 (Q2 (Y1 (Y1 W1 (Q2 (Y1 W1 (K1 (Y1 W1 C3) rfl vT)))) L2))) (Q2 (Y1 W1 (K1 (Y1 W1 C3) rfl vT)))) (K1 (Y1 (Y1 W1 (Q2 (Y1 W1 (K1 (Y1 W1 C3) rfl vT)))) L2) rfl vT)) UF) rfl vT)) rfl vT)) rfl vT));rfl;rfl);rfl;rfl)));rintro ⟨⟨_,cap0⟩,g⟩);dsimp only;erw [dite_eq_left (inferInstance:Finite (Seq g))]]
 apply z.pi_active
 letI:Testable (idx g):=E2 z.G _
 intro i;unfold w;rw[opack_apply (by exact T4 λ J j hj=>M1 _ _ _ (X1 _ _ (C4 _ J) (M1 _ _ _ (X1 _ _ (C4 _ J) ((G4 (atIdx g)).map hj)))))]
 exact(h.2 _ (mem ..)).1.1
variable(E:Plan a)
abbrev input:z.sig.Wire:=⟨_,qd3 E.Od⟩
abbrev query:z.sig.Wire:=⟨_,qd4 E.ok⟩
def load:Batch E.input:=(by refine(im (fgS z (GB start z.2 C2) E.i8 UF) _ (d:=?_)).pick ?_;(constructor;exact(Q2 (Y1 (Y1 W1 L2) (K1 (Y1 (Y1 W1 L2) UF) rfl vT))));exact(λ ρ=>Parcel.load ρ.2))
def probe:z.Map E.input E.query:=
 (by refine(im (fgG z (fgS z (GB start z.2 C2) E.i8 UF) E.g L2) _ (d:=?_)).pick ?_;(constructor;exact(Q2 (Y1 (Y1 (Y1 W1 C3) (K1 (Y1 (Y1 W1 C3) L2) rfl vT)) (K1 (Y1 (Y1 W1 C3) UF) rfl vT))));exact(λ ρ=>Parcel.ZX ρ.1.2 ρ.2))
def read:z.Map E.input a:=
 (by refine(im (GB (fgS z (GB (GB start z.2 C2) a.val (Q2 (Y1 W1 UF))) E.i8 L2) E.x (Q2 (Y1 (Y1 W1 (u0 z C3)) (dataV (Y1 (Y1 W1 C3) L2))))) _ (d:=?_)).pick ?_;(constructor;exact(Q2 (Y1 (Y1 (Y1 W1 qh3) (K1 (Y1 (Y1 W1 qh3) L2) rfl vT)) C3)));exact(λ ρ=>DFunLike.coe (Parcel.BC ρ.1.2) ρ.2))
lemma legal_load:Legal (@load z):=by
 refine T4 λ _ a ha=>A4 λ I j E h=> ?_
 have u:=ha.reindex j
 have f:=((qOZ (z:=z) I).app u).app h
 exact M1 _ _ _ (X1 _ _ (C4 _ I) f)
set_option maxHeartbeats 780000 in
lemma legal_read:Legal (@read z):=by
 refine T4 λ _ a ha=>A4 λ I j E h=> ?_
 have u:=ha.reindex j
 have f:=((qOZ (z:=z) I).app u).app h
 unfold read
 exact M1
  ((r:(t:(j:(_:Unit)×Frame)×Shape j.2.g)×Finset (letters t.1.2).Key) ×
   (letters r.1.1.2).Expr (port r.1.1.2 r.1.2))
  (λ t=>(Parcel.src t.1.2).Hom (port t.1.1.1.2 t.1.1.2).a)
  (λ t=>Parcel.BC t.1.2 t.2)
  (X1 _ _
   (X1 _ _
    (X1 _ _ (C4 _ I)
     (show AD (λ i=>(a (j i)).val) from u)) f)
   h.2)
lemma zW:E.load.Ready:=
 (Xd Oracle.master (cold z) E.i8 E.Od).ok.1.sound.project (by
  (refine (askWire (fgS z (GB start z.f C2) E.i8 UF) _).use ?_;rintro ⟨⟨_,F⟩,s⟩);have i:Finite (Seq s):=inferInstance
  simp only [Bed.basket];erw [dite_eq_left i]
  exact⟨_,.of_reindex (Parcel.view s)⟩)
private lemma zdj{F:Frame}{a:Shape F.g}(s:Finset (letters F).Key)
  (g:(letters F).Guard) (x:(letters F).Expr (port F a)):
  ((racked none s).mold none g x).Same
   (((Kiln.glass (Parcel.load s) none 0).ker (Parcel.ZX s g)).map (Parcel.BC s x)):=by
 have i:Finite (Seq s):=inferInstance
 let P (b:Σ u:Material F, ∀ i,u.Hom (tray none s i)):=
  let q:Assign b.1:=scatter (emb s) b.2
  (q.mold none g x).Same
   (((Kiln.glass (Parcel.load s) none 0).ker (Parcel.ZX s g)).map (Parcel.BC s x))
 change P (Bed.basket (tray none s))
 unfold Bed.basket
 split
 · exact Parcel.represent s g x
 ·contradiction
set_option maxHeartbeats 520000 in
private lemma qer{Γ:Type*}{C:Context Γ}{F:Γ->Frame}
  {A:∀ t,Shape (F t).g} {S:∀ t,Finset (letters (F t)).Key}
  {G:∀ t,(letters (F t)).Guard}
  {X:∀ t,(letters (F t)).Expr (port (F t) (A t))}
  (hF:Val C z.f F) (ha:Val C a.val A) (hs:Val C E.i8 S)
  (hg:Val C E.g G) (hx:Val C E.x X):
  (Y2 (rack (cold z) E.i8) (cold z) E.g E.x).Same
   (((E.load.scene (cold z)).ker E.probe).map E.read):=by
 (refine (askWire C _ (d:=?_)).use ?_;(constructor;exact(W4 (Y1 (Y1 (Y1 (Y1 (Y1 W1 hF) (K1 (Y1 W1 hF) rfl vT)) ha) (K1 (Y1 (Y1 (Y1 (Y1 (Y1 (Y1 (Y1 W1 hF) ha) (K1 (Y1 (Y1 (Y1 W1 (Q2 (Y1 (Y1 W1 (Q2 (Y1 W1 (K1 (Y1 W1 hF) rfl vT)))) hs))) hF) (K1 (Y1 (Y1 (Y1 W1 hF) (K1 (Y1 W1 hF) rfl vT)) hs) rfl vT)) rfl vT)) (K1 (Y1 (Y1 (Y1 W1 hF) (K1 (Y1 W1 hF) rfl vT)) hs) rfl vT)) (K1 (Y1 W1 hF) rfl vT)) hg) hx) rfl vT)) (K1 (Y1 (Y1 (Y1 (Y1 (Y1 (Y1 W1 hF) (K1 (Y1 W1 hF) rfl vT)) (K1 (Y1 (Y1 W1 hF) hs) rfl vT)) ha) (K1 (Y1 (Y1 (Y1 (Y1 (Y1 (Y1 W1 hF) (K1 (Y1 W1 hF) rfl vT)) (K1 (Y1 (Y1 W1 hF) hs) rfl vT)) (K1 (Y1 (Y1 W1 hF) hg) rfl vT)) (K1 (Y1 (Y1 (Y1 (Y1 W1 hF) (K1 (Y1 (Y1 W1 hF) hs) rfl vT)) (K1 (Y1 (Y1 W1 hF) hs) rfl vT)) (K1 (Y1 W1 hF) rfl vT)) rfl vT)) (K1 (Y1 (Y1 (Y1 W1 hF) hs) hg) rfl vT)) rfl vT)) (K1 (Y1 (Y1 (Y1 (Y1 W1 hF) ha) hs) hx) rfl vT)) rfl vT))));intro t)
 dsimp only
 exact zdj (F:=F t) (a:=A t) (S t) (G t) (X t)
lemma qth(ω:Oracle.Eye):
  Depicts ω (((E.load.scene (cold z)).ker E.probe).map E.read) E:=by
 refine ⟨_,_,Xd ω _ _ E.Od,?_⟩
 let C:=(GB (fgG z (fgS z (GB (GB start z.f C2) a.val (Q2 (Y1 W1 UF))) E.i8 L2) E.g C3) E.x (Q2 (Y1 (Y1 W1 (u0 z qh3)) (dataV (Y1 (Y1 W1 qh3) C3)))))
 exact qer E (C:=C) qh4 qh3 C3 L2 UF
end EllipticRank.Forge.Plan
end
end OAI.NumberTheory
end
noncomputable section
open OAI.NumberTheory.EllipticRank.Forge(qh3 qh4 qh5 qh6)
open OAI.NumberTheory.RankCircuits renaming NSA.Legal-> lL,NSA.Pin21.askWire-> aW,NSA.Pin21.extend-> pT,NSA.Pin21.prev-> pR,NSA.Pin21.start-> pS,NSA.Rep-> rR,NSA.Scale-> sC
namespace OAI.NumberTheory.EllipticRank
section
open RankCircuits.NSA.Pin21 RankCircuits.Growth RankCircuits.Tropic Steps
namespace Forge
open FQ Gems RankCircuits NSA Growth Flow Press Engine HX.Knobs
variable{z:Input}{a b:z.sig.Wire}
abbrev x9(a:z.Reg):=pT (extend pS z.f vM) a.val<|vC<|w3 here
abbrev gp(x:Batch a):=pT (x9 a) x<|vC<|w4 vI here
private abbrev xl(x:Batch a)(i:x.stage.idx):=pT (gp x) i<|vC<|w4 vJ<|wi<|v0 (w4 vJ vI) here
abbrev c5(x:Batch a)(r:z.Voices a):=pT (gp x) r<|vC<|w4 vJ vI
abbrev c0(x:Batch a)(y:Batch b):=pT (pT (pT (x9 a) b.val<|vC<|w3 vI) x<|vC<|w4 vJ vI) y<|vC<|w4 qh3 vI
abbrev cI(x:Batch a)(y:Batch b)(f:z.sig.Arr a b):=pT (pT (pT (gp x) b.val<|vC<|w3 vJ) y<|vC<|w4 qh3 here) f<|vC<|v0 (w4 qh4 qh3) vI
def bE(F:Frame)(l:SlotList F.C.Tok):ℝ:=(Finset.univ.sup (λi=>(l.slot i).depth):ℕ)
lemma bB(F:Frame)(l:SlotList F.C.Tok){d:ℝ}:bE F l<=d↔0<=d /\ ∀i,((l.slot i).depth:ℝ)<=d:=by
 unfold bE;constructor
 · intro h
   exact⟨(db5 _).trans h,λi=>le_trans (deB.mpr<|Finset.le_sup (f:=λj=>(l.slot j).depth)<|dcK i) h⟩
 · intro⟨h,g⟩
   rw[<-Nat.le_floor_iff h];exact Finset.sup_le λi _=>(Nat.le_floor_iff h).mpr<|g i
namespace Batch
variable(x:Batch a)
def count:qt:=(by refine(imB1 (gp x) _).pick ?_;exact(λR=>Nat.cast (SlotList.size R.2.l)))
def depth:qt:=(imB1 (gp x) _).pick λR=>bE R.1.1.2 R.2.l
def Fits:=pred (gp x) λR=>SlotList.All R.2.l<|Catalog.Tok.Fits R.1.1.2.s.M
def tok(i:x.stage.idx):Tok z:=(by refine(imB1 (xl x i) _ (d:=?_)).pick ?_;(constructor;exact(vC (v0 v3 qh3)));exact(λR=>R.1.2.l.slot R.2))
lemma Gy:x.count=hcard x.stage.idx:=by (refine(w7 (gp x) _) ?_;intro _);dsimp only[SlotList.size];erw [Nat.card_eq_fintype_card]
lemma depth_le{d}:x.depth<=d↔0<=d /\ ∀i,(x.tok i).depth<=d:=by (refine(w7 (pT (gp x) d vM) _) ?_;intro _);exact bB ..
lemma depth_nn:0<=x.depth:=(x.depth_le.mp vF).1
lemma fits_iff:x.Fits↔∀i,(x.tok i).Fits:=by(refine(w7 (gp x) _) ?_;intro _);rfl
lemma Qt(i):x.stage.atSlot i=(x.tok i).slot:=by(refine(aW (xl x i) _ (d:=?_)).use ?_;(constructor;(apply eqV;exact(vL (v0 (v0 (v0 v3 qh3) (vL (v0 (v0 (v0 v3 qh3) vJ) vI) rfl vT)) here) rfl vT);exact(vL (v0 (v0 v3 qh3) (vL (v0 (v0 (v0 (v0 v3 qh3) vJ) vI) here) rfl vT)) rfl vT)));intro _);rfl
lemma k0(i):z.G.Mod (x.tok i).size:=by
 have:0<=(x.tok i).size/\(x.tok i).size<=z.sz a:=by
  (refine(aW (xl x i) _ (d:=?_)).use ?_;(constructor;(apply andV;(apply leAt;apply vM;exact(vL (v0 (v0 v3 qh3) (vL (v0 (v0 (v0 (v0 v3 qh3) vJ) vI) here) rfl vT)) rfl vT));(apply leAt;exact(vL (v0 (v0 v3 qh3) (vL (v0 (v0 (v0 (v0 v3 qh3) vJ) vI) here) rfl vT)) rfl vT);exact(vL (v0 (v0 v3 qh3) vJ) rfl vT))));rintro⟨⟨_,x⟩,i⟩);constructor
  ·exact Shape.vol_nonneg _
  · rw[x.vol]
    exact Finset.single_le_sum (λj _=>Shape.vol_nonneg (x.l.slot j).shape)<|dcK i
 (exact dcL ((Input.sz_mod z a).2) this.1 this.2)
lemma ready(hc:z.G.Mod x.count)(hd:(Grow 2 x.depth z.A))(hf:x.Fits):x.Ready:=by
 rw[Gy] at hc;refine⟨⟨inferInstance,hc⟩,λi=>⟨x.tok i,⟨?_,x.k0 i,x.fits_iff.mp hf i⟩,x.Qt i⟩⟩;have:0<=(x.tok i).depth:=by(refine(aW (xl x i) _ (d:=?_)).use ?_;(constructor;(apply leAt;apply vM;exact(vL (v0 (v0 v3 qh3) (vL (v0 (v0 (v0 (v0 v3 qh3) vJ) vI) here) rfl vT)) rfl vT)));rintro⟨⟨_,x⟩,i⟩);positivity
 (exact let Q:=kb qt.El;let W:Basis Q:=tab 7 [z.A,((x.tok i).depth),x.depth,(Op.sub Q 1 z.A),1,(Op.sub Q ((x.tok i).depth) x.depth)];let E:=(x.tok i).depth;vi (λ R=>let T:=qc Q 2 E z.A R;let Y:= @vi (Cmp Q 2 E x.depth) λ U=>lf W 1 true true 0 (lp (oz (subp W 5 2 1 rfl))<|lp (sm W 2 true U)<|go W 5 true<|Iff.mp (dex Q E x.depth)<|((depth_le x).mp vF).right i) (by dsimp only[Checked,digit,W,tab];rfl) λ U=>T<|Step.sign_zero Q E this U;ddi Q 2<|fo W 0 1 2 R (db3 Q 2 1 z.A (ddC Q 1 z.A true<|@vi (Promo Q true 1 z.A) λ U=>lf W 4 true true 0 (lp (oz (subp W 3 0 4 rfl))<|lp (np W 0 true U)<|go W 3 true<|Iff.mp (dex Q 1 z.A) (Input.age_size z).left) (by dsimp only[Checked,digit,W,tab];rfl)<|ddg Q) λ U=>(ddg Q)<|Step.of_zero Q 1 true U) (ma (wk W 2 0 2 hd (db3 Q 2 E x.depth Y T)<|Mag.rootMark Q 2)<|wk W 1 2 2 Y T<|Mag.rootMark Q 2) (by dsimp only[Checked,digit,W,tab];rfl)))
namespace Ready
variable{x}
lemma count(h:x.Ready):z.G.Mod x.count:=by rw[Gy];exact h.small.mod
lemma active(h:x.Ready)(i):(x.tok i).Active:=by obtain⟨t,g,e⟩:=h.awake i;rwa[show x.tok i=t from by(revert e;refine(aW (pT (xl x i) t (vC (v0 v3 qh3))) _ (d:=?_)).use ?_;(constructor;(apply impV;(apply eqV;exact(vL (v0 (v0 (v0 v3 qh4) (vL (v0 (v0 (v0 v3 qh4) qh3) vJ) rfl vT)) vI) rfl vT);exact(vL (v0 (v0 v3 qh4) here) rfl vT));(apply eqV;exact(vL (v0 (v0 (v0 (v0 v3 qh4) qh3) vJ) vI) rfl vT);exact here)));rintro _ e);exact Catalog.Slot.key.inj e]
lemma fits(h:x.Ready):x.Fits:=x.fits_iff.mpr λi=>(active h i).fits
set_option maxHeartbeats 410000 in
lemma depth(h:x.Ready):(Grow 2 x.depth z.A):=by
 have:x.depth=0 \/ ∃i,x.depth=(x.tok i).depth:=by
  (refine(w7 (gp x) _) ?_;rintro⟨_,x⟩)
  dsimp only
  rcases isEmpty_or_nonempty x.l.I with n|n
  · left;simp[bE]
  · obtain⟨i,_,e⟩:=Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
     (λi=>(x.l.slot i).depth)
    exact .inr ⟨i,vW (Nat.cast:ℕ->ℝ) e⟩
 rcases this with e|⟨i,e⟩
 ·rw[e];exact Grow.zero _
 ·rw[e];exact(h.active i).depth
set_option maxHeartbeats 462000 in
lemma good(h:x.Ready):(pred (gp x) λR=>Inv.Palette.GoodLot R.1.1.2.toPalette R.2.l):=by
 have t:=λi=>(h.active i).good;have s:=h.size;let C:=gp x;obtain⟨j,r,g⟩:=C.ok;have v:rR j x.stage (λi=>(r i).2.ctx):=by exact NSA.Tiny.zr<|C.sound g
 have p:=(NSA.Transfer.Prog.tr_readProp _ _ _ _<|NSA.Tiny.zm (NSA.Tiny.zm NSA.Tiny.zk g.1.1.2) v).mp s
 have q:rR j x.stage.idx (λi=>(r i).2.ctx.I):=by
  exact NSA.Tiny.zt<|NSA.Tiny.zm (NSA.Tiny.zm NSA.Tiny.zk g.1.1.2) v
 have b:=(NSA.Transfer.tr_all (j:=j) x.stage.idx (λi=>(r i).2.ctx.I) (λi=>(x.tok i).Good) (λi k=>Inv.Palette.Good (r i).1.1.2.toPalette<|(r i).2.l.slot k) q (by
   intro i u y w
   have c:rR u.stage (x.tok i) (λk=>(r<|u k).2.l.slot<|y k):=by
    exact NSA.Tiny.zr<|(xl x i).sound (s:=λk=>⟨r<|u k,y k⟩) (j:=u.stage) ⟨C.ext g u,w⟩
   unfold Tok.Good pred
   exact NSA.Transfer.Prog.tr_readProp _ _ _ _<|NSA.Tiny.zm (NSA.Tiny.zm NSA.Tiny.zk<|g.1.1.2.reidx u) c)).mp t
 unfold pred;refine(NSA.Transfer.Prog.tr_readProp _ _ _ _<|C.sound g).mpr ?_
 filter_upwards [p,b] with i si ai
 exact⟨si.1,ai⟩
end Forge.Batch.Ready
end
section
open RankCircuits.NSA Pin21
section
open RankCircuits.Growth
namespace Forge
open FQ Gems RankCircuits NSA Growth Flow Press Engine HX.Knobs
variable{z:Input}{a b:z.sig.Wire}
def plain(a:z.Reg):z.Voices a:=(by refine(imB1 (x9 a) _ (d:=?_)).pick ?_;(constructor;exact(vC (v0 (v0 v3 vI) here)));exact(λR=>Voice.std R.2))
namespace Batch
variable(x:Batch a)
abbrev rate(ω:q7):=x.stage.rate ω
set_option maxHeartbeats 420000 in
lemma rate_le(h:x.Ready)(ω:q7):x.rate ω<=z.G.res (z.sz a):=by
 refine(h.rate_reads ω).le (reads_const (by(exact(Input.sz_mod z a).right))) h.on ?_
 (refine(w7 (gp x) _) ?_;rintro⟨_,x⟩)
 rintro w ⟨m,p,_,k⟩;rw[x.vol];refine dci λi _=>p.cap _ ?_;obtain⟨_,t,e⟩:=k i;rwa[Catalog.Slot.key.inj e]
def duet(r:z.Voices a):Scan (x.stage.prod x.stage):=(by refine(imB1 (c5 x r) _ (d:=?_)).pick ?_;(constructor;(apply vC;apply v0;apply v0;apply v3;exact qh3;exact(vL (v0 (v0 (v0 v3 qh3) (vL (v0 (v0 (v0 v3 qh3) vJ) vI) rfl vT)) (vL (v0 (v0 (v0 v3 qh3) vJ) vI) rfl vT)) rfl vT)));exact(λR=>{ Dest:=R.2.Band,fn:=λu=>R.2.code (u.1)-R.2.code (u.2) }))
def Clear(r:z.Voices a):=x.Ready /\ ∀ω,(x.duet r).h ω<=x.rate ω
variable{x}
lemma Clear.wy{r}(h:x.Clear r):x.P5 r:=by
 refine⟨⟨?_,?_⟩,?_⟩
 · rw[show Gl (x.slot r).tag=a.val from by(refine(aW (c5 x r) _ (d:=?_)).use ?_;(constructor;(apply eqV;exact(vL (v0 (v0 v3 qh3) (vL (v0 (v0 v3 (vL (v0 v3 qh3) rfl vT)) (vL (v0 (v0 (v0 (v0 v3 qh3) vJ) vI) here) rfl vT)) rfl vT)) rfl vT);exact vJ));rintro⟨⟨⟨⟨_,j⟩,l⟩,x⟩,r⟩);rfl]
   exact a.property
 · intro s d md
   let t:=raw (x.slot r).tag d;have e:t.stage=x.stage:=by(refine(aW (pT (c5 x r) d vM) _ (d:=?_)).use ?_;(constructor;(apply eqV;exact(vL (v0 (v0 v3 qh4) (vL (v0 (v0 (v0 v3 qh4) (vL (v0 (v0 v3 (vL (v0 v3 qh4) rfl vT)) (vL (v0 (v0 (v0 (v0 v3 qh4) qh3) vJ) vI) rfl vT)) rfl vT)) here) rfl vT)) rfl vT);exact(vL (v0 (v0 (v0 v3 qh4) qh3) vJ) rfl vT)));rintro⟨⟨⟨⟨⟨_,j⟩,l⟩,x⟩,r⟩,d⟩);rfl
   have k:t.Ready:=⟨by rw[e];exact h.1,λi=>by
     rwa[show t.start i=d from by(refine(aW (pT (pT (c5 x r) d vM) i (by(apply vC;apply v0;apply v0;apply v3;exact qh4;exact(vL (v0 (v0 v3 qh4) (vL (v0 (v0 (v0 v3 qh4) (vL (v0 (v0 v3 (vL (v0 v3 qh4) rfl vT)) (vL (v0 (v0 (v0 (v0 v3 qh4) qh3) vJ) vI) rfl vT)) rfl vT)) here) rfl vT)) rfl vT)))) _ (d:=?_)).use ?_;(constructor;(apply eqV;exact(vL (v0 (v0 (v0 v3 qh5) (vL (v0 (v0 (v0 v3 qh5) (vL (v0 (v0 v3 (vL (v0 v3 qh5) rfl vT)) (vL (v0 (v0 (v0 (v0 v3 qh5) qh4) qh3) vJ) rfl vT)) rfl vT)) vI) rfl vT)) here) rfl vT);exact vI));rintro⟨⟨⟨⟨⟨⟨_,j⟩,l⟩,x⟩,r⟩,d⟩,i⟩);rfl]⟩
   refine⟨k,k,Link.timely_refl _,?_⟩;change(Link.refl t).mix.h s<=t.rate s;rw[Bed.rate,e];refine le_trans (le_of_eq ?_)<|h.2 s;apply Scan.marginal _ _ _ (k.prod k).sound
   (refine(w7 (pT (c5 x r) d vM) _) ?_;rintro⟨⟨⟨⟨⟨_,j⟩,l⟩,x⟩,r⟩,d⟩)
   exact⟨_,.of_reindex (.swap ..),λ _ _=>Iff.rfl⟩
 · rw[show(x.slot r).time=0 from by(refine(aW (c5 x r) _ (d:=?_)).use ?_;(constructor;(apply eqV;exact(vL (v0 (v0 v3 (vL (v0 v3 qh3) rfl vT)) (vL (v0 (v0 (v0 (v0 v3 qh3) vJ) vI) here) rfl vT)) rfl vT);apply vM));intro _);rfl]
   exact z.G.mod_zero
def cells(x:Batch a):(Arr x.stage.idx (scans (x.stage.prod x.stage))):=(by refine(imB1 (gp x) _ (d:=?_)).pick ?_;(constructor;(apply vC;apply v0;apply v0;apply v3;(apply vC;apply v0;apply v0;apply v3;exact vJ;exact(vL (v0 (v0 (v0 v3 vJ) vI) here) rfl vT));(apply vC;apply v0;apply v0;apply v3;exact vJ;exact(vL (v0 (v0 (v0 v3 vJ) (vL (v0 (v0 (v0 v3 vJ) vI) here) rfl vT)) (vL (v0 (v0 (v0 v3 vJ) vI) here) rfl vT)) rfl vT))));exact(λρ i=>{ Dest:=ρ.1.1.2.g.Rep->((λi=>(Catalog.tokens ρ.1.1.2.C).shape (ρ.2.l.slot i)) i).Sig,fn:=λu j=>DFunLike.coe ρ.2.coords ((u.1) j-(u.2) j) i }))
lemma qi5{F:Frame}{a:Shape F.g}(x:Bundle F.C.tokens a)(i:x.l.I)(w:Oracle.World)(h:Window F x.ctx w):let y:=Bundle.single F.C.tokens (x.l.slot i)
 Db.fare (F.reader.table w) none (Tape.tap (y.ctx.prod y.ctx) 1 λu j=>u.1 j-u.2 j) ≤
  Db.rate (F.reader.table w) (Catalog.Slot.key<|x.l.slot i) + ((F.s.M:ℝ)⁻¹+Shape.vol (Catalog.Tok.shape<|x.l.slot i)/F.s.G):=by
 obtain⟨_,p,_,k⟩:=h;obtain⟨_,d,e⟩:=k i
 replace e:=Catalog.Slot.key.inj e
 subst_vars
 let y:=Bundle.single F.C.tokens<|x.l.slot i
 exact le_trans (le_of_eq ((Bundle.diff_tap y y).cost (v:=none) (F.reader.blanket w).toInvariant).symm)<|p.abs_self _ d
set_option maxHeartbeats 560000 in
open NSA.Tiny NSA.Transfer.Prog in
lemma cell_le(h:x.Ready)(ω:q7)(i):Scan.h ω (x.cells i)<=(x.stage.atSlot i).rate ω:=by
 let c:Stage z:=(by refine(imB1 (xl x i) _ (d:=?_)).pick ?_;(constructor;exact(vC (v0 v3 qh3)));exact(λR=>Bundle.ctx<|Bundle.single (Catalog.tokens R.1.1.1.2.C)<|R.1.2.l.slot R.2))
 let f:Scan (c.prod c):=(by refine(imB1 (xl x i) _ (d:=?_)).pick ?_;(constructor;(apply vC;apply v0;apply v0;apply v3;exact qh3;exact(vL (v0 (v0 (v0 v3 qh3) (vL (v0 (v0 (v0 (v0 v3 qh3) vJ) vI) here) rfl vT)) (vL (v0 (v0 (v0 (v0 v3 qh3) vJ) vI) here) rfl vT)) rfl vT)));exact(λR=>{ Dest:=R.1.1.1.2.g.Rep->((Catalog.tokens R.1.1.1.2.C).shape (R.1.2.l.slot R.2)).Sig,fn:=λu j=>(u.1) j-(u.2) j }))
 have m:Scan.Marginal (x.cells i) f:=by
  (refine(w6 (xl x i) _) ?_;rintro⟨⟨⟨⟨_,F⟩,a⟩,x⟩,i⟩)
  let y:=Bundle.single F.C.tokens<|x.l.slot i
  have p:Ctx.Project x.ctx y.ctx (λu j=>x.coords (u j) i):=⟨⟨λ _=>i,λ _ _ _=>rfl⟩,λ _=>rfl,λ _ _=>rfl⟩;refine⟨_,p.prod p,?_⟩;simp
 rw[Scan.marginal _ _ _ (deJ h h) m,x.Qt]
 have k:(c.prod c).Sound:=(deJ h h).project (by
  (revert m;refine(w6 (xl x i) _) ?_;rintro⟨⟨⟨⟨_,F⟩,a⟩,x⟩,i⟩ m);obtain⟨_,p,_⟩:=m;exact⟨_,p⟩)
 refine(f.recOne ω k).reads.ale ((h.active i).awake.reads ω) h.on ?_;intro w hw
 have:f.one.reader w<=(x.tok i).slot.reader w + (z.M⁻¹+(x.tok i).size/z.Gbig):=by
  let rr:Oracle.Read:=(by
   refine(imB1 (xl x i) _).pick ?_
   exact λρ w=>
    let y:=Bundle.single ρ.1.1.1.2.C.tokens<|ρ.1.2.l.slot ρ.2
    Db.fare (ρ.1.1.1.2.reader.table w) none<|Tape.tap (y.ctx.prod y.ctx) 1 λu j=>u.1 j-u.2 j)
  have b:f.one.reader=rr:=by
   refine(w7 (xl x i) _) ?_;exact λ _=>rfl
  rw[b];let C:=pT (xl x i) w vM;obtain⟨j,r,g⟩:=C.ok;have v:=g.1.1.1.1.2
  have e:rR j x.stage (λt=>(r t).1.1.2.ctx):=by
   exact zr<|(gp x).sound g.1.1
  have q:rR j (x.tok i) (λt=>(r t).1.1.2.l.slot (r t).1.2):=zr<|(xl x i).sound g.1
  have n:rR j (x.tok i).slot (λt=>Catalog.Slot.key<|(r t).1.1.2.l.slot (r t).1.2):=zr<|zm (zm zk v) q
  have o:rR j (x.tok i).size (λt=>Shape.vol<|Catalog.Tok.shape<|(r t).1.1.2.l.slot (r t).1.2):=zr<|zm (zm zk v) q
  have Q:rR j z.M (λt=>((r t).1.1.1.1.2.s.M:ℝ)):=by
   unfold FQ.Input.M;exact zr<|zm zk v
  have W:rR j z.Gbig (λt=>((r t).1.1.1.1.2.s.G:ℝ)):=by
   unfold FQ.Input.Gbig;exact zr<|zm zk v
  have E:=(tr_readProp _ _ _ _<|zm (zm (zm zk v) e) g.2).mp hw;have T:=P8 (rep_std j Oracle.World) (rep_std j ℝ) (show rR j rr _ from zr ((xl x i).sound g.1)) g.2
  have Z:=P8 (rep_std j Oracle.World) (rep_std j ℝ)
   (show rR j (x.tok i).slot.reader _ from zr (zm (zm zk v) n)) g.2
  refine(ple T<|pa Z<|pa (pii Q)<|pd o W).mpr ?_;exact E.mono λt win=>qi5 (F:=(r t).1.1.1.1.2) (r t).1.1.2 (r t).1.2 (r t).2 win
 have r:=(C5 (Press.maxPress z).invTiny).add
  (C5<|z.g_size.2.1.divTiny (h.active i).size)
 exact r.le.balance (by linarith only[this])
lemma Ready.clear(h:x.Ready):x.Clear (plain a):=by
 have:=h.small;let c:=deJ h h;refine⟨h,λω=>(Scan.many_le ω _ x.cells c ?_).trans ?_⟩
 · (refine(w7 (gp x) _) ?_;rintro⟨_,x⟩)
   intro s t k;exact funext λj=>x.coords.injective (funext λi=>congrFun (k i) j)
 · rw[rate,Stage.rate,(h.sum_reads ω).score_eq]
   refine dbZ ?_ ?_ (cell_le h ω)
   · change lL λi=>Scan.hs ω (x.cells i) c
     refine vD λP i hi=> ?_
     exact plot_reads (r:=λj=>(Scan.one<|x.cells<|i j).reader) (vm _ _ _<|vU _ _ (vU _ _ constPlot constPlot)<|vm _ _ _<|vU _ _ constPlot<|(vf x.cells).map hi)
      (λj=>(Scan.recOne ω _ c).reads)
   · refine vD λP i hi=> ?_
     exact plot_reads (r:=λp=>(x.stage.atSlot<|i p).reader) (vm _ _ _<|vU _ _ constPlot<|vm _ _ _<|vU _ _ constPlot hi)
      λp=>(h.awake _).reads ω
lemma Ready.wy(h:x.Ready):x.P5 (plain a):=h.clear.wy
end Forge.Batch
end
namespace Forge
open FQ Gems RankCircuits NSA Growth Flow Press Engine HX.Knobs
variable{z:Input}
abbrev C (z:Input):=(Lab.cold z).model
abbrev H(z:Input):=(ambient z).model
def span(v:Mode z):qt:=(imB1 (pT (extend pS z.2 vM) v<|vC<|w3 here) _).pick λR=>hurdle R.1.2 R.2
@[simp] theorem pP(z:Input):span (cold z)=1:=by(refine(aW (extend pS z.f vM) _ (d:=?_)).use ?_;(constructor;(apply eqV;exact(vL (v0 (v0 v3 here) (vL (v0 v3 here) rfl vT)) rfl vT);apply vM));intro _);rfl
@[simp] theorem pN(i:z.loc):span (hot z i)=z.D:=by(refine(aW (pT (extend pS z.f vM) i (vC (v0 v3 here))) _ (d:=?_)).use ?_;(constructor;(apply eqV;exact(vL (v0 (v0 v3 vI) (vL (v0 (v0 v3 vI) here) rfl vT)) rfl vT);exact(vL (v0 v3 vI) rfl vT)));intro _);rfl
lemma wL(v:Mode z):0<=span v/\z.G.Mod (span v):=by
 have:span v=1\/span v=z.D:=by(refine(aW (pT (extend pS z.f vM) v (vC (v0 v3 here))) _ (d:=?_)).use ?_;(constructor;(apply orV;(apply eqV;exact(vL (v0 (v0 v3 vI) here) rfl vT);apply vM);(apply eqV;exact(vL (v0 (v0 v3 vI) here) rfl vT);exact(vL (v0 v3 vI) rfl vT))));rintro⟨_,v⟩);cases v <;> simp[hurdle]
 rcases this with e|e
 ·rw[e];exact⟨q3,z.G.mod_one⟩
 · rw[e]
   obtain⟨_,d,u,b⟩:=z.d_size;exact⟨d,z.j_size.2.2.2.2.of_between d<|(u.trans b).trans z.j_size.2.2.2.1⟩
namespace Batch
variable(ω:q7)(v:Mode z){a:z.sig.Wire}(x:Batch a)
def plan(h:x.Ready):Plan a:=x.D8 _ h.wy
lemma gY:lL (@plan z):=by refine vD λ _ A hA=>vB λ _ j y hy=>vB λI k h _=> ?_;have u:=(hA.reindex j).reindex k;have p:Plot (λi=>plain<|A<|j<|k i):=vm _ _ _<|vU _ _ constPlot u;exact((((qPX (z:=z) I).app u).app<|hy.reindex k).app p).app (vd λi=>(h i).wy)
def pane(h:x.Ready):=(Slice ω v).zone<|x.plan h
lemma qPG:lL (@pane z ω v):=by refine vD λ _ A hA=>vB λ _ j y hy=>vB λI k h hh=> ?_;have u:=(hA.reindex j).reindex k;exact(((Slice ω v).legal_zone I).app u).app ((((gY (z:=z) I).app u).app<|hy.reindex k).app hh)
lemma shows(h:x.Ready):Shows (x.scene v) (x.pane ω v h):=(Qz _ _ h.wy).shows
lemma un(h:x.Ready){r}(s:x.P5 r):(Slice ω v).zone (x.D8 _ s)=x.pane ω v h:=(Qz _ _ s).shows.eq<|x.shows _ _ h
variable{b:z.sig.Wire}
def scan(f:z.sig.Arr a b):Scan x.stage:=(by refine(imB1 (pT (pT (gp x) b.val (vC (v0 v3 vJ))) f (vC (v0 (v0 (v0 v3 qh3) vJ) here))) _ (d:=?_)).pick ?_;(constructor;(apply vC;apply v0;apply v0;apply v3;exact qh4;exact(vL (v0 (v0 (v0 v3 qh4) qh3) vJ) rfl vT)));exact(λR=>{ Dest:=Shape.Label R.1.2,fn:=DFunLike.coe (liftHom R.2) }))
set_option maxHeartbeats 410000 in
lemma sO(h:x.Ready)(f:z.sig.Arr a b):Record ω ((x.scan f).tap v<|span v) ((x.pane ω v h).image f).dim:=by
 let g:=(x.scan f).good h v (wL v).2;refine⟨g,?_⟩;have e:=((x.shows ω v h).image f).reads
 have d:=e.eq (g.reads ω) h.on (by
  intro w hw
  (revert hw;refine(w6 (pT (pT (pT (pT (pT (x9 a) b.val<|vC<|w3 vI) x<|vC<|w4 vJ vI) f<|vC<|v0 (w4 qh3 vJ) vI) v<|vC<|w3 qh4) w vM) _) ?_;rintro _ hw)
  simp[Mold.invoice,Mold.map,Mold.lock,Mold.stamp,Kiln.glass]
  exact sub_eq_self.mpr<|hw.db.zero _)
 rw[d];exact g.reads ω
lemma BV(h:x.Ready):(x.pane ω v h).dim=z.G.res (span v)*x.rate ω:=by
 rw[<-HX.Zone.image_id (x.pane ω v h),<-(x.sO ω v h _).fare]
 rw[Scan.step_like ω _ h (by(refine(w7 (gp x) _) ?_;intro _);exact λ _ _=>(λw=>w)) _ (wL v).2,max_eq_left (wL v).1]
abbrev sale(h:x.Ready):=x.pane ω (cold z) h
lemma qQa:lL (@sale z ω):=qPG ω<|cold z
lemma QE(h:x.Ready):(x.sale ω h).dim=x.rate ω:=by simp[sale,BV]
lemma xo(h:x.Ready):Reads z ω x.stage.rateRead (x.sale ω h).dim:=by rw[QE];exact h.rate_reads ω
lemma dX(h:x.Ready)(f:z.sig.Arr a b):Record ω (x.scan f).one ((x.sale ω h).image f).dim:=by simpa only[pP] using! x.sO ω (cold z) h f
lemma Jn(h:x.Ready)(f:z.sig.Arr a b):(x.scan f).h ω=((x.sale ω h).image f).dim:=(x.dX ω h f).fare
abbrev zone(h:x.Ready):=x.sale ve h
lemma legal_zone:lL (@zone z):=qQa ve
end Forge.Batch
end
section
open RankCircuits.NSA.Pin21
namespace Forge
open FQ Gems RankCircuits NSA Growth Flow Press Engine
section
open HX.Knobs
variable{z:Input}{a b:z.sig.Wire}
namespace Batch
variable(ω:q7)(v:Mode z)(x:Batch a)(y:Batch b)
def pair:Batch (prod a b):=(by refine(imB1 (c0 x y) _ (d:=?_)).pick ?_;(constructor;(apply vC;apply v0;apply v0;apply v3;exact qh4;exact(vL (v0 (v0 (v0 v3 qh4) qh3) vJ) rfl vT)));exact(λR=>Bundle.prod R.1.2 R.2))
lemma qjt{F:Frame}{a b:Shape F.g}(x:Bundle F.C.tokens a)(y:Bundle F.C.tokens b):bE F (Bundle.prod x y).l=max (bE F x.l) (bE F y.l):=by
 apply eq_of_forall_ge_iff;intro t;rw[max_le_iff,bB,bB,bB];constructor
 ·exact λ ⟨h,a⟩=>⟨⟨h,λ _=>a (.inl _)⟩,⟨h,λ _=>a (.inr _)⟩⟩
 · rintro⟨⟨h,a⟩,_,b⟩
   refine⟨h,?_⟩
   rintro(_|_)
   ·exact a _
   ·exact b _
set_option maxHeartbeats 420000 in
@[simp] theorem Tz:(x.pair y).depth=max x.depth y.depth:=by
 (refine(aW (c0 x y) _ (d:=?_)).use ?_;(constructor;(apply eqV;exact(vL (v0 (v0 (v0 v3 qh4) (vL (v0 (v0 (v0 v3 qh4) qh3) vJ) rfl vT)) (vL (v0 (v0 (v0 (v0 (v0 v3 qh4) qh3) vJ) vI) here) rfl vT)) rfl vT);(apply mapV₂;exact(vL (v0 (v0 (v0 v3 qh4) qh3) vI) rfl vT);exact(vL (v0 (v0 (v0 v3 qh4) vJ) here) rfl vT))));rintro⟨⟨⟨⟨⟨_,F⟩,a⟩,b⟩,x⟩,y⟩)
 exact qjt (F:=F) x y
variable{x y}
lemma Ready.pair(h:x.Ready)(k:y.Ready):(x.pair y).Ready:=(deJ h k).project (by(refine(w7 (pT (pT (gp x) b.val<|vC<|w3 vJ) y<|vC<|w4 qh3 here) _) ?_;intro K);exact⟨_, .of_reindex (K.1.1.2.prodView K.2).symm⟩)
lemma Cj(h:x.Ready)(k:y.Ready):(x.pair y).pane ω v (h.pair k)=(x.pane ω v h).prod (y.pane ω v k):=by
 refine Shows.eq ((shows ω v _<|h.pair k).same ?_)<|(x.shows _ _ h).prod<|y.shows _ _ k
 (refine(w7 (pT (pT (pT (pT (pT (extend pS z.f vM) v<|vC<|w3 here) a.val<|vC<|w3 vI) b.val<|vC<|w3 vJ) x<|vC<|w4 qh3 vI) y<|vC<|w4 qh4 vI) _) ?_;rintro⟨⟨_,x⟩,y⟩)
 refine⟨x.prodView y,by rintro(_|_) <;> rfl,?_,λ _=>rfl⟩
 simp[Kiln.glass,Mold.pair,Block.prod];exact .refl _
lemma ji(h:x.Ready)(k:y.Ready):(x.pair y).sale ω (h.pair k)=(x.sale ω h).prod (y.sale ω k):=Cj ..
lemma zone_pair(h:x.Ready)(k:y.Ready):(x.pair y).zone (h.pair k)=(x.zone h).prod (y.zone k):=ji ..
lemma rate_pair(h:x.Ready)(k:y.Ready):(x.pair y).rate ω=x.rate ω+y.rate ω:=by
 refine(QE ω (x.pair y)<|h.pair k).symm.trans ?_;rw[ji ω h k,HX.Zone.dim_prod]
 exact congrArg₂ (· + ·) (QE ω x h)<|QE ω y k
lemma Clear.pair{r:z.Voices a}{s:z.Voices b}(h:x.Clear r)(k:y.Clear s):(x.pair y).Clear (z.prodVoice r s):=by
 have l:=h.1.pair k.1;refine⟨l,λω=> ?_⟩;rw[rate_pair ω h.1 k.1];let t:=z.prodVoice r s;let c:=(x.pair y).stage
 let f:Scan (c.prod c):=(by refine(imB1 (pT (pT (c0 x y) r (vC (v0 (v0 v3 qh4) qh3))) s (vC (v0 (v0 v3 qh5) qh3))) _ (d:=?_)).pick ?_;(constructor;(apply vC;apply v0;apply v0;apply v3;exact qh6;exact(vL (v0 (v0 (v0 v3 qh6) (vL (v0 (v0 (v0 v3 qh6) (vL (v0 (v0 (v0 v3 qh6) qh5) qh4) rfl vT)) (vL (v0 (v0 (v0 (v0 (v0 v3 qh6) qh5) qh4) qh3) vJ) rfl vT)) rfl vT)) (vL (v0 (v0 (v0 v3 qh6) (vL (v0 (v0 (v0 v3 qh6) qh5) qh4) rfl vT)) (vL (v0 (v0 (v0 (v0 (v0 v3 qh6) qh5) qh4) qh3) vJ) rfl vT)) rfl vT)) rfl vT)));exact(λR=>{ Dest:=R.1.2.Band,fn:=λu=>(((Voice.prod R.1.2 R.2).code (u.1)-(Voice.prod R.1.2 R.2).code (u.2)).1) }))
 let g:Scan (c.prod c):=(by refine(imB1 (pT (pT (c0 x y) s (vC (v0 (v0 v3 qh4) vJ))) r (vC (v0 (v0 v3 qh5) qh4))) _ (d:=?_)).pick ?_;(constructor;(apply vC;apply v0;apply v0;apply v3;exact qh6;exact(vL (v0 (v0 (v0 v3 qh6) (vL (v0 (v0 (v0 v3 qh6) (vL (v0 (v0 (v0 v3 qh6) qh5) qh4) rfl vT)) (vL (v0 (v0 (v0 (v0 (v0 v3 qh6) qh5) qh4) qh3) vJ) rfl vT)) rfl vT)) (vL (v0 (v0 (v0 v3 qh6) (vL (v0 (v0 (v0 v3 qh6) qh5) qh4) rfl vT)) (vL (v0 (v0 (v0 (v0 (v0 v3 qh6) qh5) qh4) qh3) vJ) rfl vT)) rfl vT)) rfl vT)));exact(λR=>{ Dest:=R.1.2.Band,fn:=λu=>(((Voice.prod R.2 R.1.2).code (u.1)-(Voice.prod R.2 R.1.2).code (u.2)).2) }))
 have j:=deJ l l;refine(Scan.pair_le ω _ f g j ?_).trans (le_trans (le_of_eq ?_)<|qa (h.2 ω)<|k.2 ω)
 · (refine(w7 (pT (pT (c0 x y) r<|vC<|w4 qh4 qh3) s<|vC<|w4 qh5 qh3) _) ?_;rintro⟨⟨⟨⟨⟨⟨⟨_,v⟩,q⟩,w⟩,x⟩,y⟩,r⟩,s⟩);exact λ _ _ a b=>Prod.ext a b
 refine congrArg₂ _ (f.marginal ω _ j ?_) (g.marginal ω _ j ?_)
 · (refine(w7 (pT (pT (c0 x y) r<|vC<|w4 qh4 qh3) s<|vC<|w4 qh5 qh3) _) ?_;rintro⟨⟨⟨⟨⟨⟨⟨_,v⟩,q⟩,w⟩,x⟩,y⟩,r⟩,s⟩)
   have p:=(Ctx.Project.fst _ _).comp (.of_reindex (x.prodView y));exact⟨_,p.prod p,λ _ _=>Iff.rfl⟩
 · (refine(w7 (pT (pT (c0 x y) s<|vC<|w4 qh4 vJ) r<|vC<|w4 qh5 qh4) _) ?_;rintro⟨⟨⟨⟨_,x⟩,y⟩,s⟩,r⟩)
   have p:=(Ctx.Project.snd _ _).comp (.of_reindex (x.prodView y));exact⟨_,p.prod p,λ _ _=>Iff.rfl⟩
end Batch
end
section
open HX HX.Knobs
variable{G:sC}{S:Sig G}{C:HX G S}{a b:S.Wire}
def delta(f:S.Arr b a):S.Arr (prod a b) a:=fst _ _-f.comp (snd _ _)
lemma qI9(U:C.Zone a)(V:C.Zone b)(f:S.Arr b a):(U.prod V).image (delta f)=U⊔V.image f:=by
 apply Zone.ext;intro h;simp[delta,Zone.mem_sup,db6,Pin.exists_pair];constructor
 · rintro⟨x,y,⟨u,v⟩,rfl⟩
   exact⟨x,u,-y,V.neg_mem v,by simp[dcT]⟩
 · rintro⟨x,u,y,v,rfl⟩
   exact⟨x,-y,⟨u,V.neg_mem v⟩,by simp⟩
lemma LQ{U V:C.Zone a}:(U⊔V).dim<=U.dim↔V<=U:=⟨λh=>sup_eq_left.mp (dbw le_sup_left h).symm,λh=>by rw[sup_eq_left.mpr h]⟩
end
open HX.Knobs
variable{z:Input}{a b:z.sig.Wire}
namespace Batch
variable(x:Batch a)(y:Batch b)
def fringe(f:z.sig.Arr b a):Scan (x.pair y).stage:=(x.pair y).scan<|delta f
def Project(f:z.sig.Arr a b):=pred (cI x y f) λR=>Ctx.Project (Bundle.ctx R.1.1.1.2) (Bundle.ctx R.1.2)<|DFunLike.coe<|liftHom R.2
variable{x y}(ω:q7)
lemma m2(v:Mode z)(h:x.Ready)(k:y.Ready)(f:z.sig.Arr b a):Record ω ((x.fringe y f).tap v<|span v) (x.pane ω v h⊔(y.pane ω v k).image f).dim:=by rw[<-qI9,<-Cj];exact sO ..
lemma qJ(h:x.Ready)(k:y.Ready)(f:z.sig.Arr b a):Record ω (x.fringe y f).one (x.sale ω h⊔(y.sale ω k).image f).dim:=by simpa only[pP] using! m2 ω (cold z) h k f
def ZS(x t:Batch a):Oracle.Read:=(imB1 (pT (gp x) t<|vC<|w4 vJ vI) _).pick λρ w=>Db.diff (ρ.1.1.1.2.reader.table w) ρ.1.2 ρ.2
lemma qkW{F:Frame}{a:Shape F.g}(x y:Bundle F.C.tokens a)(w):(F.reader.table w).fare none (.tap (x.prod y).ctx 1 (liftHom (a:=a.prod a) (b:=a) (LinearMap.fst F.g.𝕜 a.Sig a.Sig-(LinearMap.id:a.Hom a).comp (LinearMap.snd F.g.𝕜 a.Sig a.Sig))))=Db.diff (F.reader.table w) x y:=by have e:DFunLike.coe (liftHom (a:=a.prod a) (b:=a) (LinearMap.fst F.g.𝕜 a.Sig a.Sig-(LinearMap.id:a.Hom a).comp (LinearMap.snd F.g.𝕜 a.Sig a.Sig)))=(λu r=>(u r).1-(u r).2):=rfl;rw[e];rfl
open NSA.Tiny in
set_option maxHeartbeats 475000 in
lemma bT(h:x.Ready){t:Batch a}(k:t.Ready):Reads z ω (x.ZS t) (x.sale ω h⊔t.sale ω k).dim:=by
 have r:=(qJ ω h k<|HX.Knobs.id _).reads
 have o:(x.fringe t<|HX.Knobs.id _).one.reader=x.ZS t:=by
  let C:=pT (gp x) t<|vC<|w4 vJ vI;obtain⟨j,y,g⟩:=C.ok;let F:=λi=>(y i).1.1.1.2;let A:=λi=>(y i).1.1.2;let X:=λi=>(y i).1.2;let Y:=λi=>(y i).2;have s:rR j z.f F:=g.1.1.1.2;have l:rR j a.val A:=g.1.1.2;have u:rR j (prod a a).val (λi=>(A i).prod<|A i):=by exact zr<|zm (zm (zm zk s) l) l
  have p:rR j (x.pair t) (λi=>(X i).prod<|Y i):=by
   exact zr<|zm (zm (zm (zm (zm zk s) l) l) g.1.2) g.2
  have Q:rR j (HX.Knobs.id a) (λi=>(LinearMap.id:(A i).Hom (A i))):=by
   exact zr<|zm (zm zk s) l
  have W:rR j (fst a a) (λi=>LinearMap.fst (F i).g.𝕜 (A i).Sig (A i).Sig):=by exact zr<|zm (zm (zm zk s) l) l
  have E:rR j (snd a a) (λi=>LinearMap.snd (F i).g.𝕜 (A i).Sig (A i).Sig):=by exact zr<|zm (zm (zm zk s) l) l
  have q:=(show rR j ((HX.Knobs.id a).comp<|snd a a) _ from zr (zm (zm (zm (zm (zm (zm zk s) u) l) l) Q) E));dsimp only at q;have b:=(show rR j (delta<|HX.Knobs.id a) _ from zr (zm (zm (zm (zm (zm zk s) u) l) W) q));dsimp only at b;have v:=(show rR j (x.pair t).stage _ from zr (zm (zm (zm zk s) u) p));dsimp only at v;have c:=(show rR j (x.fringe t<|HX.Knobs.id a) _ from zr (zm (zm (zm (zm (zm zk s) u) p) l) b));dsimp only at c;have d:=(show rR j (cold z) _ from zr (zm zk s));have e:=(show rR j (x.fringe t<|HX.Knobs.id a).one _ from zr (zm (zm (zm (zm (zm zk s) d) v)<|rep_std j (1:ℝ)) c));dsimp only at e;have n:=(show rR j (x.fringe t<|HX.Knobs.id a).one.reader _ from zr (zm (zm (zm (zm zk s) v) d) e));dsimp only at n;have m:=(show rR j (x.ZS t) _ from zr (C.sound g))
  dsimp only at m;refine(n.eq_iff m).mpr (Filter.Eventually.of_forall λi=> ?_);funext w;exact qkW (F:=F i) (a:=A i) (X i) (Y i) w
 rw[HX.Zone.image_id,o] at r;exact r
lemma ta(h:x.Ready)(k:y.Ready)(f:z.sig.Arr a b)(j:(x.sale ω h).image f<=y.sale ω k)(v:Mode z):(x.pane ω v h).image f<=y.pane ω v k:=by rw[<-LQ,<-(m2 ω v k h f).fare,BV,<-QE ω _ k,<-sup_eq_left.mpr j];rw[<-(qJ ω k h f).fare];exact(y.fringe x f).cool ω (k.pair h) v (wL v).2 (wL v).1
lemma ug(h:x.Ready){u:Batch a}(k:u.Ready)(j:x.sale ω h<=u.sale ω k)(v:Mode z):x.pane ω v h<=u.pane ω v k:=by
 simpa using ta ω h k (HX.Knobs.id _) (by simpa) v
lemma as(h:x.Ready){u:Batch a}(k:u.Ready)(e:x.sale ω h=u.sale ω k)(v:Mode z):x.pane ω v h=u.pane ω v k:=vt (ug ω h k e.le v)<|ug ω k h e.ge v
variable{f:z.sig.Arr a b}
lemma Project.ready(p:x.Project y f)(h:x.Ready):y.Ready:=h.project (by(revert p;refine(w7 (cI x y f) _) ?_;rintro _ p);exact⟨_,p⟩)
lemma Project.image(p:x.Project y f)(h:x.Ready):(x.sale ω h).image f=y.sale ω (p.ready h):=by
 have k:=p.ready h;apply dbw
 · rw[<-LQ]
   apply le_of_eq;let g:=HX.Knobs.id b
   have e:=Scan.marginal ω (y.fringe x f) (y.fringe y g) (k.pair h) (by
    (revert p;refine(w7 (cI x y f) _) ?_;rintro⟨⟨⟨⟨⟨⟨_,l⟩,s⟩,x⟩,j⟩,y⟩,f⟩ p)
    exact⟨_,(Ctx.Project.of_reindex (y.prodView y).symm).comp<|((Ctx.Project.refl _).prod p).comp (.of_reindex (y.prodView x)),λ _ _=>Iff.rfl⟩)
   rw[Scan.h,Scan.h,(qJ ω k h f).fare,(qJ ω k k _).fare] at e;simpa[g] using e
 · have e:=Scan.marginal ω (x.scan f) (y.scan<|HX.Knobs.id _) h (by
    (revert p;refine(w7 (cI x y f) _) ?_;rintro⟨⟨⟨⟨_,x⟩,j⟩,y⟩,f⟩ p);exact⟨_,p,λ _ _=>Iff.rfl⟩)
   rw[x.Jn ω h,y.Jn ω k,HX.Zone.image_id] at e;exact e.ge
end Batch
open HX
namespace Batch
lemma qTp{F:Frame}{a:Shape F.g}(x:Bundle F.C.tokens a)(v:V F)(t:Test (F.K.ports v) a.Label)(j:t.Bounded (hurdle F v))(w):(Kiln.glass x v t).invoice w = (F.reader.table w).fare v (.tap x.ctx (hurdle F v) (λw=>w)) - (F.reader.table w).fare v (⟨0,t⟩:Tape x.ctx _):=by
 simp[Kiln.glass,Mold.invoice,Mold.lock,Mold.stamp];congr 1
 have h:t<=Test.exact (hurdle F v) (λw=>w):=by
  rw[<-Test.pull_id t];exact j.pull_le<|Test.exact_le.mp vF
 exact vt
  ((F.reader.blanket w).mono x.ctx v<|qa vF<|Test.add_le.mpr ⟨h,vF⟩)
  ((F.reader.blanket w).mono x.ctx v<|qa vF (Test.add_le.mp vF).2)
variable(x:Batch a)(ω:q7)(i:z.loc)
lemma qk8{F:Frame}{a:Shape F.g}(x:Bundle F.C.tokens a)(i:F.K.V)(r:Tape x.ctx (F.K.ports<|some i))(d:r.s=0)(t:r.t.Bounded F.depth)(w):(F.reader.table w).fare (some i) r = (F.reader.table w).fare (some i) (.tap x.ctx (hurdle F<|some i) (λw=>w)) - (Kiln.glass x (some i) r.t).invoice w:=by
 rw[qTp x (some i) r.t t,sub_sub_cancel];cases r;simp only at d
 subst_vars
 rfl
lemma qk3{Γ:Type _}{C:Context Γ}{x y:Oracle.Read}{a b:Γ->Oracle.Reader}(h:Val C x a)(k:Val C y b):Val C (x-y) (λt w=>a t w-b t w):=⟨λg=>rep_arrLift (rep_std _ Oracle.World) (λx y:ℝ=>x-y) (h.get g)<|k.get g⟩
private abbrev qkA{Γ:Type _}(C:Context Γ)(p:Prop) (d:Claim C p:=by
   constructor
   repeat' first
     | apply here | apply hereD | (with_reducible apply vI) | (with_reducible apply vJ)
     | (with_reducible apply selfModelB1)
     | (solve | repeat' first | rfl | apply here | apply hereD | apply prev | apply F4)
     | apply v3 | apply vM | apply v0
     | apply stepReader | apply qk3 | apply vC | apply vL | apply mapV | apply mapV₂ | apply stepTruth | apply W4 | apply eqV | apply andV | apply orV
     | apply iffV | apply negV | apply impV | apply factV | apply inhabitedV
     | apply everyV | apply someV
     | (intro;apply laterV)
     | (dsimp +instances only[imB1,Sigma.casesOn];rfl) | rfl
   all_goals try rfl
   all_goals try (simp only[Sigma.casesOn];rfl)
   all_goals try (solve | exact vI | exact vJ | exact pR here | exact pR vI | exact pR vJ | exact pR qh3)
   all_goals try rfl):=d
lemma bt(h:x.Ready){m:Scene (hot z i) a}{U}(s:Shows (ω:=ω) m U) (r:Reel x.stage (hot z i)) (e:(pred (pT (pT (pT (pT (pT (extend pS z.2 vM) i<|vC<|w3 here) a.val<|vC<|w3 vI) m<|vC<|v0 (w4 vJ<|wi<|w4 vJ vI) here) x<|vC<|w4 qh3 vI) r<|vC<|v0 (w4 qh4<|wi<|v0 (w4 qh4 vJ) here)<|wi<|w4 qh4 qh3) λR=>R.1.1.2=Kiln.glass R.1.2 (some R.1.1.1.1.2) R.2.t/\R.2.s=0/\Test.Bounded R.2.t R.1.1.1.1.1.2.depth)):Reads z ω r.reader ((x.pane ω (hot z i) h).dim-U.dim):=by
 have l:=(x.sO ω (hot z i) h<|HX.Knobs.id a).reads;rw[dcx] at l;convert (l.sub s.reads) using 1
 (revert e;refine(qkA (pT (pT (pT (pT (pT (extend pS z.f vM) i<|vC<|w3 here) a.val<|vC<|w3 vI) m<|vC<|v0 (w4 vJ<|wi<|w4 vJ vI) here) x<|vC<|w4 qh3 vI) r<|vC<|v0 (w4 qh4<|wi<|v0 (w4 qh4 vJ) here)<|wi<|w4 qh4 qh3) _).use ?_;rintro⟨⟨⟨⟨⟨_,i⟩,a⟩,m⟩,x⟩,r⟩ e)
 dsimp only at e;obtain⟨e,d,t⟩:=e;rw[e];funext w;exact qk8 x i r d t w
set_option maxHeartbeats 460000 in
lemma ar(h:x.Ready)(d:Tick z.G):
   ((x.pane ω (hot z i) h).roll<|z.G.res d.val).dim =
     max (z.G.res z.D-z.G.res d.val) 0*x.rate ω:=by
 let f:=x.scan<|HX.Knobs.id a;have s:=(qti ω (hot z i) h.wy d).shows;rw[Lab.zPd] at s;have mD:z.G.Mod z.D:=by simpa only[pN] using(wL<|hot z i).2
 calc
   _=(f.tap (hot z i) (z.D-d.val)).fare ω:=by
     rw[Motor.SW,d.rank]
     exact(Reel.Reads_fare _ (x.bt ω i h s _ (by
       have nn:=d.nonneg
       (revert nn;refine(w7 (pT (pT (gp x) i<|vC<|w3 vJ) d.val vM) _) ?_;rintro⟨⟨⟨⟨⟨_,F⟩,a⟩,x⟩,i⟩,D⟩ nn)
       exact⟨rfl,rfl,Test.bounded_exact.mpr<|dcj _ nn⟩))).symm
   _=_:=by
     rw[f.step_like ω h (by(refine(w7 (gp x) _) ?_;intro _);exact λ _ _=>(λw=>w)) _<|mD.sub d.mod,
       Scale.res_max (mD.sub d.mod) z.G.mod_zero,Scale.res_sub mD d.mod,db7]
variable{r:z.Voices a}
def Cq(t:z.Cmd r):Reel x.stage (hot z i):=(by refine(imB1 (pT (pT (pT (gp x) i (vC (v0 v3 vJ))) r (vC (v0 (v0 v3 qh3) vJ))) t (vC (v0 (v0 (v0 v3 qh4) qh3) here))) _ (d:=?_)).pick ?_;(constructor;(apply vC;(iterate 3 apply v0);apply v3;exact qh5;exact(vL (v0 (v0 (v0 v3 qh5) qh4) qh3) rfl vT);exact(vL (v0 (v0 v3 qh5) vJ) rfl vT)));exact(λR=>{ s:=0,t:=Kiln.i7 R.1.2 R.2 R.1.1.2 0 }))
variable{t:z.Cmd r}
lemma qXl(h:x.Clear r)(j:z.Valid t):Reads z ω (x.Cq i t).reader ((x.pane ω (hot z i) h.1).dim-(x.L5 ω i h.wy t j).dim):=by
 apply x.bt ω i h.1 (x.ZD _ _ h.wy j).shows
 (revert j;refine(w6 (pT (pT (pT (pT (x9 a) i<|vC<|w3 vI) x<|vC<|w4 vJ vI) r<|vC<|w4 qh3 vJ) t<|vC<|v0 (w4 qh4 qh3) here) _) ?_;intro K j)
 simp[Kiln.i7];simpa using(j K.1.1.1.2).2.1.shift K.1.1.1.1.1.2.depth
lemma qXn(h:x.Clear r)(j:z.Valid t):x.L5 ω i h.wy t j<=x.pane ω (hot z i) h.1:=by simpa only[un _ _ x h.1] using x.qXj ω i h.wy j
lemma qXo(h:x.Clear r)(j:z.Valid t)(d:Tick z.G):x.L5 ω i h.wy _ (j.waitCmd d.nonneg)=(x.pane ω (hot z i) h.1).rollPre (z.G.res d.val) (x.L5 ω i h.wy t j):=by rw[qXk (ht:=j),un _ _ x h.1]
lemma na(h:x.Clear r)(j:z.Valid t)(e:(pred (pT (pT (pT (pT (extend pS z.2 vM) i<|vC<|w3 here) a.val<|vC<|w3 vI) r<|vC<|w4 vJ here) t<|vC<|v0 (w4 qh3 vI) here) λR=>R.2 R.1.1.1.2=0)):x.L5 ω i h.wy t j=x.pane ω (hot z i) h.1:=by
 have s:=(x.ZD ω i h.wy j).shows
 have l:x.HM t i=x.scene (hot z i):=by
  (revert e;refine(w7 (pT (pT (pT (pT (pT (extend pS z.f vM) i<|vC<|w3 here) a.val<|vC<|w3 vI) r<|vC<|w4 vJ here) t<|vC<|v0 (w4 qh3 vI) here) x<|vC<|w4 qh4 vJ) _) ?_;rintro⟨_,x⟩ e);dsimp only at e;simp[Kiln.i7,e]
 rw[l] at s;exact s.eq<|x.shows _ _ h.1
lemma nY(h:x.Clear r)(j:z.Valid t)(f:z.sig.Arr a b)(e:(pred (pT (pT (pT (pT (pT (pT (extend pS z.2 vM) i<|vC<|w3 here) a.val<|vC<|w3 vI) r<|vC<|w4 vJ here) t<|vC<|v0 (w4 qh3 vI) here) b.val<|vC<|w3 qh4) f<|vC<|v0 (w4 qh5 qh3) here) λR=>R.1.1.2 R.1.1.1.1.1.2=Frame.tap R.1.1.1.1.1.1.2 R.1.1.1.2 R.2 R.1.1.1.1.1.2)):x.L5 ω i h.wy t j=(x.pane ω (hot z i) h.1).ker f:=by
 have s:=(x.ZD ω i h.wy j).shows
 have l:x.HM t i=(x.scene<|hot z i).ker f:=by
  (revert e;refine(w7 (pT (pT (pT (pT (pT (pT (pT (extend pS z.f vM) i<|vC<|w3 here) a.val<|vC<|w3 vI) r<|vC<|w4 vJ here) t<|vC<|v0 (w4 qh3 vI) here) b.val<|vC<|w3 qh4) f<|vC<|v0 (w4 qh5 qh3) here) x<|vC<|w4 qh6 qh4) _) ?_;rintro⟨_,x⟩ e)
  dsimp only at e;simp[Kiln.i7,e,Frame.tap,Function.comp_def,Voice.cast_code,Mold.ker,Mold.stamp,Kiln.glass];rfl
 rw[l] at s;exact s.eq<|(x.shows _ _ h.1).ker _
open Classical in
set_option maxHeartbeats 390000 in
lemma Vh(h:x.Clear r)(l:IPred z.loc):x.L5 ω i h.wy _ (ddD l) = if i∈l then ⊥ else x.pane ω (hot z i) h.1:=by
 split_ifs with e
 · rw[x.nY _ _ h _<|HX.Knobs.id a]
   · have h:=(x.pane ω (hot z i) h.1).dim_ker_add_image (HX.Knobs.id a)
     simpa using h
   (revert e;refine(w7 (pT (pT (pT (pT (extend pS z.f vM) l<|vC<|w4 (vC<|w3 here) vM) i<|vC<|w3 vI) a.val<|vC<|w3 vJ) r<|vC<|w4 qh3 here) _) ?_;rintro⟨⟨⟨⟨⟨_,j⟩,l⟩,i⟩,k⟩,r⟩ e);dsimp only at e;simp[Frame.blind,Frame.tap];exact λn=>(n e).elim
 ·exact x.na _ _ h _ (by(revert e;refine(w7 (pT (pT (pT (pT (extend pS z.f vM) l<|vC<|w4 (vC<|w3 here) vM) i<|vC<|w3 vI) a.val<|vC<|w3 vJ) r<|vC<|w4 qh3 here) _) ?_;rintro _ e);dsimp only at e;simp[Frame.blind,e])
set_option maxHeartbeats 435000 in
lemma qXm{s:z.Voices b}{y:Batch b}(h:x.Clear r)(k:y.Clear s){u:z.Cmd s}(j:z.Valid t)(hu:z.Valid u):(x.pair y).L5 ω i (h.pair k).wy _ (j.stereo hu) = (x.L5 ω i h.wy t j).prod (y.L5 ω i k.wy u hu):=by
 refine Shows.eq (((x.pair y).ZD ω i (h.pair k).wy<|j.stereo hu).shows.same ?_)
  ((x.ZD ω i h.wy j).shows.prod (y.ZD ω i k.wy hu).shows)
 (refine(aW (pT (pT (pT (pT (pT (pT (pT (pT (pT (extend pS z.f vM) i<|vC<|w3 here) a.val<|vC<|w3 vI) b.val<|vC<|w3 vJ) x<|vC<|w4 qh3 vI) y<|vC<|w4 qh4 vI) r<|vC<|w4 qh5 qh3) s<|vC<|w4 qh6 qh3) t<|vC<|v0 (w4 (pR qh6) qh5) vI) u<|vC<|v0 (w4 (pR<|pR qh6) qh5) vI) _ (d:=?_)).use ?_;(constructor;(apply W4;(iterate 5 apply v0);apply v3;exact pR<|pR<|pR qh6;(apply vL;apply v0;apply v0;apply v3;exact pR<|pR<|pR qh6;exact pR<|pR qh6;rfl;rfl);(apply vL;(iterate 3 apply v0);apply v3;exact pR<|pR<|pR qh6;exact pR qh6;exact qh6;rfl;rfl);(apply vL;(iterate 6 apply v0);apply v3;exact pR<|pR<|pR qh6;(apply vL;(iterate 3 apply v0);apply v3;exact pR<|pR<|pR qh6;exact pR qh6;exact qh6;rfl;rfl);(apply vL;(iterate 5 apply v0);apply v3;exact pR<|pR<|pR qh6;exact pR qh6;exact qh6;exact qh5;exact qh4;rfl;rfl);exact pR<|pR qh6;(apply vL;(iterate 5 apply v0);apply v3;exact pR<|pR<|pR qh6;exact pR qh6;exact qh6;exact qh3;exact vJ;rfl;rfl);(apply vL;(iterate 7 apply v0);apply v3;exact pR<|pR<|pR qh6;exact pR qh6;exact qh6;exact qh3;exact vJ;exact vI;exact here;rfl;rfl);rfl;rfl);(apply vL;(iterate 6 apply v0);apply v3;exact pR<|pR<|pR qh6;(apply vL;apply v0;apply v0;apply v3;exact pR<|pR<|pR qh6;exact pR<|pR qh6;rfl;rfl);exact pR qh6;exact qh6;(apply vL;(iterate 6 apply v0);apply v3;exact pR<|pR<|pR qh6;exact pR qh6;exact qh5;exact pR<|pR qh6;exact qh3;exact vI;rfl;rfl);(apply vL;(iterate 6 apply v0);apply v3;exact pR<|pR<|pR qh6;exact qh6;exact qh4;exact pR<|pR qh6;exact vJ;exact here;rfl;rfl);rfl;rfl)));rintro⟨⟨⟨⟨⟨⟨_,x⟩,y⟩,r⟩,s⟩,t⟩,u⟩)
 dsimp only
 refine⟨x.prodView y,by rintro(_|_) <;> rfl,?_,λ _=>rfl⟩
 simp[Kiln.glass,Mold.pair,Block.prod,Kiln.i7,Frame.stereo];exact .refl _
end Forge.Batch
end
section
open RankCircuits.NSA Pin21
section
open RankCircuits.Growth
namespace Forge
open FQ Gems RankCircuits NSA Growth Flow Press Engine
abbrev Coin(F:Frame)(a:Shape F.g):=Σ t:F.C.Tok,t.shape.Iso a
namespace Coin
variable{F:Frame}{a:Shape F.g}
abbrev batch(s:Coin F a):Bundle F.C.tokens a:=(Bundle.single F.C.tokens s.1).turn s.2
@[simp] theorem total(s:Coin F a) (g:F.C.Tok->ℝ):s.batch.l.total g=g s.1:=Fintype.sum_unique λ _:Unit=>g s.1
@[simp] theorem depth(s:Coin F a):bE F s.batch.l=s.1.depth:=by apply eq_of_forall_ge_iff;intro d;rw[bB];exact⟨λh=>h.2 (),λh=>⟨(db5 _).trans h,λ _=>h⟩⟩
variable(F)(a)(h:a.vol<=F.s.M)
def pad:Coin F a:=⟨.seed (F.zero a h).choose,(F.zero a h).choose_spec.1.some⟩
@[simp] theorem yj:(pad F a h).1.depth=0:=rfl
lemma qA3:(pad F a h).1.Fits F.s.M:=F.vol_le _
lemma x0(w):|(F.reader.table w).rkey (pad F a h).1| <= (F.s.M:ℝ)⁻¹:=by have p:=(F.reader.blanket w).fresh (.key (F.zero a h).choose);rw[(F.zero a h).choose_spec.2.1,sub_zero] at p;exact p
lemma qAf(w):F.reader.fee w (pad F a h).1=0:=vt ((F.reader.cap w).offer (F.zero a h).choose |>.trans_eq (F.zero a h).choose_spec.2.2) ((F.reader.cap w).nn _)
end Coin
open HX.Knobs
variable{z:Input}{a b:z.sig.Wire}
def stamps(a:z.sig.Wire):Obj.{0}:=obj (x9 a) λR=>Coin R.1.2 R.2
abbrev Stamp(a:z.sig.Wire):Type:=stamps a
namespace Stamp
variable(s:Stamp a)
def batch:Batch a:=(by refine(imB1 (pT (x9 a) s<|vC<|w4 vI here) _ (d:=?_)).pick ?_;(constructor;exact(vC (v0 (v0 v3 vJ) vI)));exact(λR=>Coin.batch R.2))
def depth:=s.batch.depth
def Fits:=s.batch.Fits
abbrev Ready:=s.batch.Ready
@[simp] theorem count:s.batch.count=1:=by (refine(w7 (pT (x9 a) s<|vC<|w4 vI here) _) ?_;intro _);rfl
lemma depth_nn:0<=s.depth:=s.batch.depth_nn
lemma ready(f:s.Fits)(d:(Grow 2 s.depth z.A)):s.Ready:=s.batch.ready (by rw[count];(exact J2 _ _)) d f
def dM(u:Stamp a):=pred (pT (x9 a) u<|vC<|w4 vI here) λR=>∃h,R.2=Coin.pad R.1.1.2 R.1.2 h
open NSA.Transfer NSA.Transfer.Prog NSA.Tiny
abbrev allowance(a:z.sig.Wire):Claim (x9 a) (z.sz a<=z.M):=⟨λt=>t.2.vol<=t.1.2.s.M,by
 constructor;intro j s h
 exact ple (show rR j (z.sz a) _ from zr ((x9 a).sound h))
  (show rR j z.M _ from zr (zm zk h.1.2))⟩
abbrev c4(a:z.sig.Wire):=hold (x9 a) (Press.pressBound (z.sz_mod a).2)<|allowance a
def pad(a:z.sig.Wire):Stamp a:=Image.pick (C:=c4 a) (I:=stamps a) ⟨λt=>Coin t.1.1.2 t.1.2,⟨λh=>zt<|(x9 a).sound h⟩⟩ λt=>Coin.pad t.1.1.2 t.1.2 t.2
lemma SG(a:z.sig.Wire):dM (pad a):=by
 obtain⟨j,s,h⟩:=(c4 a).ok
 have r:rR j (pad a) (λi=>Coin.pad (s i).1.1.2 (s i).1.2 (s i).2):=zr<|(c4 a).sound h
 refine(zq (s:=λi=>⟨(s i).1,Coin.pad (s i).1.1.2 (s i).1.2 (s i).2⟩)<|zm ((x9 a).sound h) r).mpr ?_;exact Filter.Eventually.of_forall λi=>⟨(s i).2,rfl⟩
lemma legal_pad:lL (@pad z):=by
 refine vD λI A h=> ?_
 refine plot_read {ρ:(ρ:(_:Unit)×Frame)×Shape ρ.2.g // ρ.2.vol<=ρ.1.2.s.M}
  (λρ=>Coin ρ.1.1.2 ρ.1.2) (λρ=>Coin.pad ρ.1.1.2 ρ.1.2 ρ.2)
  (e:=λi=>(c4<|A i).e) (A:=λi=>stamps<|A i) ?_
 refine plot_assumeProof ((ρ:(_:Unit)×Frame)×Shape ρ.2.g)
  (λR=>R.2.vol<=R.1.2.s.M) (e:=λi=>(x9<|A i).e)
  (p:=λi=>z.sz (A i)<=z.M) (x:=λi=>Press.pressBound (z.sz_mod<|A i).2) ?_
 exact plot_push ((_:Unit)×Frame) (λR=>Shape R.2.g)
  (e:=λ _=>(extend pS z.f vM).e) constPlot<|plot_val h
@[simp] theorem yj:(pad a).depth=0:=by
 have hp:=SG a
 (revert hp;refine(w6 (pT (x9 a) (pad a)<|vC<|w4 vI here) _) ?_;rintro⟨⟨⟨_,F⟩,a⟩,u⟩ hp)
 dsimp only at hp;obtain⟨h,rfl⟩:=hp;rw[Coin.depth,Coin.yj,ddF]
lemma uk:(pad a).Fits:=by
 have j:=SG a
 (revert j;refine(w6 (pT (x9 a) (pad a)<|vC<|w4 vI here) _) ?_;rintro⟨⟨⟨_,F⟩,a⟩,u⟩ j)
 dsimp only at j;obtain⟨h,rfl⟩:=j;exact λ _=>Coin.qA3 _ _ h
lemma wu(a:z.sig.Wire):(pad a).Ready:=ready _ uk (by rw[yj];(exact Grow.zero _))
end Stamp
namespace Batch
open NSA.Transfer NSA.Transfer.Prog NSA.Tiny
def pad(a:z.sig.Wire):=(Stamp.pad a).batch
lemma legal_pad:lL (@pad z):=by refine vD λI A h=> ?_;exact(vm _ _ _<|vU _ _ (vU _ _ constPlot h)<|(Stamp.legal_pad (z:=z) I).app h)
lemma wu(a:z.sig.Wire):(pad a).Ready:=Stamp.wu _
@[simp] theorem yj:(pad a).depth=0:=Stamp.yj
set_option maxHeartbeats 85000 in
lemma x0(ω:q7):(pad a).rate ω=0:=by
 refine((wu a).rate_reads ω).aeq reads_zero on_true ?_;intro w _;rw[iconst_apply]
 have: |(pad a).stage.rateRead w| <= z.M⁻¹:=by
  let C:=pT (Stamp.c4 a) w vM;obtain⟨j,s,h⟩:=C.ok;have k:=h.1.1.2
  have u:rR j (Stamp.pad a) (λi=>Coin.pad (s i).1.1.1.2 (s i).1.1.2 (s i).1.2):=zr<|(Stamp.c4 a).sound h.1
  have v:rR j (pad a) (λi=>(Coin.pad (s i).1.1.1.2 (s i).1.1.2 (s i).1.2).batch):=zr<|zm ((x9 a).sound h.1) u
  have p:rR j (pad a).stage (λi=>(Coin.pad (s i).1.1.1.2 (s i).1.1.2 (s i).1.2).batch.ctx):=zr<|zm ((x9 a).sound h.1) v
  have r:rR j z.M (λi=>((s i).1.1.1.2.s.M:ℝ)):=by
   unfold FQ.Input.M;exact zr<|zm zk k
  have t:=P8 (rep_std j Oracle.World) (rep_std j ℝ)
   (show rR j (pad a).stage.rateRead _ from zr (zm (zm zk k) p)) h.2
  have e(i): |(Coin.pad (s i).1.1.1.2 (s i).1.1.2 (s i).1.2).batch.l.total
    ((s i).1.1.1.2.reader.table (s i).2).rkey| <= ((s i).1.1.1.2.s.M:ℝ)⁻¹:=by
   rw[Coin.total];exact Coin.x0 _ _ _ _
  rw[ddj]
  exact⟨(ple (pn<|pii r) t).mpr (Filter.Eventually.of_forall λi=>(ddj.mp<|e i).1),(ple t<|pii r).mpr (Filter.Eventually.of_forall λi=>(ddj.mp<|e i).2)⟩
 exact C5<|(Press.maxPress z).invTiny.of_abs_bound this
@[simp] theorem uf (ω:q7) (v:Mode z):(pad a).pane ω v (wu _)=⊥ := by
 rw[<-HX.Zone.dim_eq_zero,BV,x0,mul_zero]
@[simp] theorem kn(ω:q7):(pad a).sale ω (wu _)=⊥ := uf ..
@[simp] theorem Lr:(pad a).zone (wu _)=⊥ := kn ..
end Forge.Batch
end
end
end OAI.NumberTheory.EllipticRank
end
noncomputable section
open OAI.NumberTheory.EllipticRank.Forge(qh3 qh4 qh5 qh6)
open OAI.NumberTheory.RankCircuits renaming NSA.Legal-> lL,NSA.Pin21.extend-> pT,NSA.Pin21.start-> pS,NSA.Rep-> rR
namespace OAI.NumberTheory.RankCircuits
namespace NSA.Pin21
open ShelfModel Transfer Transfer.Prog
universe u v
variable{Γ:Type u}{C:Context Γ}
lemma ba{A B:Obj.{v}}{x:A}{e:A=B}{a:Γ->Type v}{f:∀t,a t}(h:Val C x f):Val C (itransport A B e x) (a:=a) f:=by subst B;rw[itransport_eq];exact h
abbrev O1(C:Context Γ)(p:Prop) (d:Claim C p:=by
   constructor
   repeat' first
     | apply here | apply hereD | apply vI | apply vJ
     | (solve | repeat' first | apply here | apply hereD | apply F4 | rfl)
     | apply vM | apply v3 | apply v0
     | apply ba | apply packWire | apply vC | apply vL | apply mapV | apply mapV₂
     | apply evalAt
     | apply ltAt | apply leAt | apply finiteAt | apply truthAt
     | apply W4 | apply eqV | apply andV | apply orV
     | apply iffV | apply negV | apply impV | apply factV | apply inhabitedV
     | apply everyV | apply someV
     | (intro;apply laterV) | (intro)
     | (dsimp +instances only[im,Sigma.casesOn];rfl) | rfl
   all_goals try rfl
   all_goals try (simp only[Sigma.casesOn];rfl)
   all_goals try rfl):=d
abbrev qI6(C:Context Γ)(I:Obj.{v}) (d:Image C I:=by
   constructor
   repeat' first
     | apply here | apply hereD | apply vI | apply vJ
     | (solve | repeat' first | apply here | apply hereD | apply F4 | rfl)
     | apply vM | apply v3 | apply v0
     | apply ba | apply packWire | apply vC | apply vL | apply mapV | apply mapV₂
     | apply evalAt
     | apply ltAt | apply leAt | apply finiteAt | apply truthAt
     | apply W4 | apply eqV | apply andV | apply orV
     | apply iffV | apply negV | apply impV | apply factV | apply inhabitedV
     | apply everyV | apply someV
     | (intro;apply laterV) | (intro)
     | (dsimp +instances only[im,Sigma.casesOn];rfl) | rfl
   all_goals try rfl
   all_goals try (simp only[Sigma.casesOn];rfl)
   all_goals try rfl):=d
abbrev o0(C:Context Γ){I:Obj.{v}}(x:I) (d:Image C I:=by exact qI6 _ _):=extend C x d.val
end RankCircuits.NSA.Pin21
namespace EllipticRank.Forge
open FQ Gems RankCircuits NSA Pin21 Growth Flow Press Engine
section
open scoped EllipticRank.FQ
open HX.Knobs
variable{z:Input}{a b:z.sig.Wire}
open Classical
namespace Batch
open Transfer Transfer.Prog
variable{I:Obj.{0}}
def iR(z:Input):Obj.{1}:=obj (extend pS z.f vM) λR=>(a:Shape R.2.g)×Bundle (Catalog.tokens R.2.C) a
def wrap(x:Batch a):iR z:=let c:=pT (extend pS z.f vM) a.val<|vC<|w3 here;let d:=extend c x (vC<|w4 vI here)
 (by refine(imB1 d _ (d:=⟨_,vC<|w3 vJ⟩)).pick ?_;exact(λR=>⟨R.1.2,R.2⟩))
universe u in
def Ze{A B:Type u}(x:A)(y:B):A:=if h:B=A then cast h y else x
@[simp] theorem Af{A:Type*} (x y:A):Ze x y=y:=by simp[Ze]
def gather(v:(Arr I<|iR z))(x:Batch a):Batch a:=(by
 let k:=pT (extend pS z.f vM) a.val<|vC<|w3 here;let m:=extend k I vM;let n:=extend m v<|vC<|w4 here<|vC<|w3 vJ;let o:=extend n x<|vC<|w4 qh3 vJ;refine(imB1 o _ (d:=⟨_,vC<|w4 qh4 qh3⟩)).pick ?_
 exact λρ=>if h:Finite ρ.1.1.2 then
  letI:= @vl ρ.1.1.2 h
  Ze ρ.2 (Bundle.pi λi=>(ρ.1.2 i).2)
 else ρ.2)
variable[sm:wc z.G I]{w:I->z.sig.Wire}
def many(x:∀i,Batch<|w i):Batch (pi w):=gather (opack λi=>(x i).wrap)<|pad _
section
open Tiny ShelfModel Filter
variable{W:I->z.Reg}
private structure Origin (x:∀i,Batch<|W i) where
 j:NSA.ShelfModel.Stage
 J:Sample->Type
 F:Sample->Frame
 A:∀i,J i->Shape (F i).g
 X:∀i k,Bundle (F i).C.tokens<|A i k
 fin:∀i,Finite<|J i
 hi:rR j I J
 hf:rR j z.f F
 hw:rR j (z.skeleton W) A
 hb:rR j (z.many W).val (λi=>letI:=fin i;Shape.pi<|A i)
 originQx:letI:=E2 z.G I; ∀hx:lL x,rR j (packSec x hx) X
 hx:∀(k:I) (r:Reidx j) (u:∀i,J<|r i),rR r.stage k u →
  rR r.stage (x k) λi=>X (r i)<|u i
lemma origin(x:∀i,Batch<|W i)(T:lL W)(Z:lL x):Nonempty (Origin x):=by
 letI:Testable I:=E2 z.G I
 obtain⟨j,J,hi⟩:=exists_rep_hy I;obtain⟨p,F,hf⟩:=(rep_std j Frame).exists_rep z.f;have hi:=hi.reidx p;have hA:rR p.stage z.shapes (λi=>Shape (F i).g):=zt<|zm zk hf;obtain⟨r,A,ha⟩:=(TQ hi hA).exists_rep<|z.skeleton W;have hi:=hi.reidx r;have hf:=hf.reidx r;have hA:=hA.reidx r;obtain⟨s,B,hb⟩:=hA.exists_rep (z.many W).val;have hi:=hi.reidx s;have hf:=hf.reidx s;have ha:=ha.reidx s;have q:=z.packs W T
 have t:∀ᶠ i in base s.stage, ∃(_h:Finite (J<|p<|r<|s i)),B i=Shape.pi (A<|s i):=(tr_readProp ((ρ:(ρ:(_:(_:PUnit.{1})×Type)×Frame)×Shape ρ.2.g)×(ρ.1.1.2->Shape ρ.1.2.g)) (λρ=>∃(x:Finite ρ.1.1.1.2),ρ.1.2=Shape.pi ρ.2) _ _<|zm (zm (zm (zm zk hi) hf) hb) ha).mp q;obtain⟨l,_,h⟩:=reindex_of_eventually t;have hi:=hi.reidx l;have hf:=hf.reidx l;have ha:=ha.reidx l;have hb:=hb.reidx l;let d:=λi=>s<|l i;let y:=λi=>(h i).choose
 have n:rR l.stage (z.many W).val (λi=>letI:=y i;Shape.pi<|A<|d i):=by
  have e:(λi=>B<|l i)=(λi=>letI:=y i;Shape.pi<|A<|d i):=
   funext λi=>(h i).choose_spec
  exact e ▸ hb
 have m:rR l.stage (opack λi=>qhJ<|W i)
   (λi k=>Bundle (F<|r<|d i).C.tokens<|A (d i) k):=by
  refine opack_rep _ _ _ _ _ _ hi (rep_std _<|Type 1) ?_;intro k v u hu;have e:=P8 (hi.reidx v) (((hA.reidx s).reidx l).reidx v) (ha.reidx v) hu;rw[z.skeleton_apply W T] at e;exact zt<|zm (zm zk<|hf.reidx v) e
 obtain⟨w,X,E⟩:=(rep_darr hi m).exists_rep<|packSec x Z;refine⟨⟨w.stage,_,_,_,X,λi=>y<|w i,hi.reidx w,hf.reidx w,ha.reidx w,n.reidx w,λ _=>E,?_⟩⟩;intro k t u hu;have a:=(hi.reidx w).reidx t;have b:=(m.reidx w).reidx t;have R:=rep_deval a b (E.reidx t) hu;have o:=P8 a (rep_std _<|Type 1) b hu;have Q:=opack_apply Z.family k;have c:=o;rw[Q] at c;have l:=rep_itransport o c Q (λ _=>rfl) R;change rR _ (evalSec (packSec x Z) Z.family k) _ at l;rw[eval_pack_sec] at l;simpa using l
variable(x:∀i,Batch (W i))
def family(h:Origin x)(i:Sample):=letI:=h.fin i;letI:=vl (h.J i);Bundle.pi<|h.X i
lemma xV(h:Origin x)(hw:lL W){k:I.El}{r:Reidx h.j}{u:∀i,h.J<|r i}(s:rR r.stage k u):rR r.stage (W k).val (λi=>h.A (r i)<|u i):=by
 letI:Testable I:=E2 z.G I
 have l:rR h.j z.shapes (λi=>Shape (h.F i).g):=zt<|zm zk h.hf;rw[<-z.skeleton_apply W hw];exact P8 (h.hi.reidx r) (l.reidx r) (h.hw.reidx r) s
lemma tM{j:NSA.ShelfModel.Stage}{F:Sample->Frame}{A:∀i,Shape (F i).g}{X:∀i,Bundle (F i).C.tokens<|A i}{x:Batch a}(hf:rR j z.f F)(ha:rR j a.val A)(h:rR j x X):rR j x.stage (λi=>(X i).ctx):=by
 refine zr (Γ:=(ρ:(ρ:(_:Unit)×Frame)×Shape ρ.2.g)×Bundle ρ.1.2.C.tokens ρ.2)
  (s:=λi=>⟨⟨⟨(),F i⟩,A i⟩,X i⟩) ?_
 exact zm (zm (zm zk hf) ha) h
lemma qoF(h:Origin x)(t:lL W):rR h.j (opack λi=>(x i).wrap) (λi k=>(⟨h.A i k,h.X i k⟩:(a:Shape (h.F i).g)×Bundle (h.F i).C.tokens a)):=by
 letI:Testable I:=E2 z.G I
 have l:rR h.j (iR z)
   (λi=>(a:Shape (h.F i).g)×Bundle (h.F i).C.tokens a):=zt<|zm zk h.hf
 refine opack_rep _ _ _ _ _ _ h.hi l ?_;intro k r u hk
 refine zr (Γ:=(ρ:(ρ:(_:Unit)×Frame)×Shape ρ.2.g)×Bundle ρ.1.2.C.tokens ρ.2)
  (s:=λi=>⟨⟨⟨(),h.F<|r i⟩,h.A (r i)<|u i⟩,h.X (r i)<|u i⟩) ?_
 exact zm (zm (zm zk<|h.hf.reidx r)<|xV x h t hk)<|h.hx k r u hk
private lemma rL(h:Origin x)(t:lL W){r:Reidx h.j}{Y:∀i,letI:=h.fin<|r i;Bundle (h.F<|r i).C.tokens<|Shape.pi<|h.A<|r i}(u:rR r.stage (pad<|z.many W) Y):rR r.stage (many x) (λi=>family x h<|r i):=by
 have l:(λi=>if ht:Finite (h.J<|r i) then letI:= @vl _ ht;Ze (Y i) (Bundle.pi<|h.X<|r i) else Y i)=(λi=>family x h<|r i):=by
  funext i;rw[dif_pos<|h.fin<|r i,Af];rfl
 rw[<-l]
 refine zr (Γ:=(ρ:(ρ:(ρ:(ρ:(_:Unit)×Frame)×Shape ρ.2.g)×Type) × (ρ.2->(a:Shape ρ.1.1.2.g)×Bundle ρ.1.1.2.C.tokens a))×Bundle ρ.1.1.1.2.C.tokens ρ.1.1.2)
  (s:=λi=>letI:=h.fin (r i);⟨⟨⟨⟨⟨(),h.F<|r i⟩,Shape.pi<|h.A<|r i⟩,h.J<|r i⟩,λk=>⟨h.A (r i) k,h.X (r i) k⟩⟩,Y i⟩) ?_
 exact zm (zm (zm (zm (zm zk<|h.hf.reidx r)<|h.hb.reidx r)<|h.hi.reidx r)<|(qoF x h t).reidx r) u
lemma ux(h:Origin x)(l:lL W):rR h.j (many x) (family x h):=by
 have e:rR h.j (qhJ<|z.many W)
  (λi=>letI:=h.fin i;Bundle (h.F i).C.tokens<|Shape.pi<|h.A i):=zt<|zm (zm zk h.hf) h.hb
 obtain⟨r,Y,k⟩:=e.exists_rep<|pad _;exact(rL x h l (r:=r) k).trans (GermKit.pay_reidx r<|family x h)
def uq(h:Origin x)(i:Sample):=letI:=h.fin i;letI:=vl (h.J i);Ctx.pi λk=>(h.X i k).ctx
lemma kr[wg I](h:Origin x)(t:lL W):rR h.j (Press.Stage.pi (opack λi=>(x i).stage)) (uq x h):=by
 letI:Testable I:=E2 z.G I
 have a:rR h.j (contexts z) (λi=>Ctx (h.F i).C.tokens.Sym):=zt<|zm zk h.hf
 have y:rR h.j (opack λi=>(x i).stage) (λi k=>(h.X i k).ctx):=by
  refine opack_rep _ _ _ _ _ _ h.hi a ?_;intro k r u hk;exact tM (h.hf.reidx r) (xV x h t hk)<|h.hx k r u hk
 have l:(λi=>if fin:Finite (h.J i) then letI:= @vl _ fin;Ctx.pi (λk=>(h.X i k).ctx) else Ctx.pi ((λj:Empty=>j.elim):Empty->Ctx (h.F i).C.tokens.Sym))=uq x h:=by
  funext i;rw[dif_pos<|h.fin i];rfl
 rw[<-l]
 refine zr (Γ:=(ρ:(_:(_:Unit)×Type)×Frame)×(ρ.1.2->Ctx ρ.2.C.tokens.Sym))
  (s:=λi=>⟨⟨⟨(),h.J i⟩,h.F i⟩,λk=>(h.X i k).ctx⟩) ?_
 exact zm (zm (zm zk h.hi) h.hf) y
lemma qnQ{F:Frame}{J:Type}[Finite J][Fintype J]{A:J->Shape F.g}(X:∀i,Bundle F.C.tokens<|A i)(t:Oracle.World):(∑ i,Db.rate (F.reader.table t) ((Bundle.pi X).ctx.slot i)) = ∑ i,Db.rate (F.reader.table t) ((Ctx.pi λk=>(X k).ctx).slot i):=by exact(Bundle.piView X).a.sum_comp (λi=>Db.rate (F.reader.table t)<|(Ctx.pi λk=>(X k).ctx).slot i)
lemma qm2[wg I](h:Origin x)(r:lL W):(many x).stage.rateRead=(Press.Stage.pi (opack λi=>(x i).stage)).rateRead:=by
 have m:=tM h.hf h.hb<|ux x h r;have b:=kr x h r
 have l:rR h.j (many x).stage.rateRead
  (λi t=> ∑ k,Db.rate ((h.F i).reader.table t) ((family x h i).ctx.slot k)):=zr<|zm (zm zk h.hf) m
 have s:rR h.j (Press.Stage.pi (opack λi=>(x i).stage)).rateRead
  (λi t=> ∑ k,Db.rate ((h.F i).reader.table t) ((uq x h i).slot k)):=zr<|zm (zm zk h.hf) b
 refine(l.eq_iff s).mpr (Eventually.of_forall λi=> ?_);letI:=h.fin i;letI:=vl<|h.J i;exact funext<|qnQ (F:=h.F i)<|h.X i
lemma jp{j:NSA.ShelfModel.Stage}{F:Sample->Frame}{A:∀i,Shape (F i).g}{X:∀i,Bundle (F i).C.tokens<|A i}{x:Batch a}(hf:rR j z.f F)(ha:rR j a.val A)(h:rR j x X):rR j x.depth (λi=>bE (F i) (X i).l):=by
 refine zr (Γ:=(ρ:(ρ:(_:Unit)×Frame)×Shape ρ.2.g)×Bundle ρ.1.2.C.tokens ρ.2)
  (s:=λi=>⟨⟨⟨(),F i⟩,A i⟩,X i⟩) ?_
 exact zm (zm (zm zk hf) ha) h
end
variable{x:∀i,Batch (w i)}(hw:lL w)(hx:lL x)
include hw hx
set_option maxHeartbeats 430000 in
lemma zjR(k:I):(many x).Project (x k) (eval w k):=by
 obtain⟨h⟩:=origin x hw hx;obtain⟨r,u,j⟩:=h.hi.exists_rep k;have hf:=h.hf.reidx r;have hb:=h.hb.reidx r;have s:=xV x h hw j
 have v:rR r.stage (z.eval w k) (λi=>Input.want (letI:=h.fin<|r i;(Shape.pi<|h.A<|r i).Hom<|h.A (r i)<|u i)<|LinearMap.proj (R:=(h.F<|r i).g.𝕜) (φ:=λl=>(h.A (r i) l).Sig)<|u i):=J4<|W2 (W2 (W2 (W2 (W2 (W2 Y4 hf) hb) s)<|h.hi.reidx r)<|h.hw.reidx r) j
 have t:Tr r.stage ((many x).Project (x k)<|eval w k)
  (λi=>Ctx.Project (family x h<|r i).ctx (h.X (r i)<|u i).ctx<|liftHom<|Input.want (letI:=h.fin<|r i;(Shape.pi<|h.A<|r i).Hom<|h.A (r i)<|u i)<|LinearMap.proj (R:=(h.F<|r i).g.𝕜) (φ:=λl=>(h.A (r i) l).Sig)<|u i):=Tiny.zq<|W2 (W2 (W2 (W2 (W2 (W2 Y4 hf) hb)<|(ux x h hw).reidx r) s)<|h.hx k r u j) v
 refine t.mpr (Filter.Eventually.of_forall λi=> ?_);letI:=h.fin<|r i;letI:=vl<|h.J<|r i;simp[family];exact(Ctx.Project.proj _<|u i).comp (.of_reindex (Bundle.piView<|h.X<|r i))
set_option maxHeartbeats 430000 in
lemma qtw{d}(v:0<=d)(p:∀i,(x i).depth<=d):(many x).depth<=d:=by
 obtain⟨h⟩:=origin x hw hx;obtain⟨r,D,s⟩:=(rep_std h.j ℝ).exists_rep d
 have y:Tr r.stage (∀i,(x i).depth<=d)
   (λi=>∀k,bE (h.F<|r i) (h.X (r i) k).l<=D i):=by
  apply tr_all _ _ _ _<|h.hi.reidx r;intro k t u hu;apply ple _<|s.reidx t
  exact jp ((h.hf.reidx r).reidx t)
   (xV x h hw (r:=r.comp t) hu)<|h.hx k (r.comp t) u hu
 have u:rR h.j (many x).depth (λi=>bE (h.F i) (family x h i).l):=jp h.hf h.hb<|ux x h hw;refine(ple (u.reidx r) s).mpr ?_
 filter_upwards [(ple (rep_std r.stage (0:ℝ)) s).mp v,y.mp p] with i h0 g
 letI:=h.fin<|r i;letI:=vl<|h.J<|r i;exact(bB ..).mpr ⟨h0,λt=>((bB ..).mp<|g t.1).2 t.2⟩
set_option maxHeartbeats 430000 in
lemma QO(h:∀i,(x i).Ready):(many x).Ready:=by
 letI:Testable I:=E2 z.G I
 have:=sm.finite;let c:=opack λi=>(x i).stage
 have r:∀i,Stage.Sound (c i):=λi=>by
   rw[opack_apply (by
    exact vD λM i hi=>vm _ _ _<|plot_push _ _ (plot_push _ _ (v2 _ M)<|plot_val<|hw.map hi)<|hx.map hi)];exact h _
 apply(Stage.Sound.pi r).project;obtain⟨h⟩:=origin x hw hx;refine finish (j:=h.j) _ (λi=>∃f,Ctx.Project (uq x h i) (family x h i).ctx f) ?_ ?_
 · exact Tiny.zq (W2 (W2 (W2 Y4 h.hf)<|kr x h hw)
    (tM h.hf h.hb<|ux x h hw))
 intro i;letI:=h.fin i;letI:=vl<|h.J i;exact⟨_,.of_reindex (Bundle.piView<|h.X i).symm⟩
open HX
set_option maxHeartbeats 430000 in
lemma Cn(ω:q7)(h:∀i,(x i).Ready):(many x).sale ω (QO hw hx h)=Zone.pi (λi=>(x i).sale ω<|h i):=by
 have j:lL (λi=>(x i).sale ω<|h i):=by
   exact vD λJ u a=>((((qQa (z:=z) ω J).app<|hw.map a).app<|hx.map a).app (vd λi=>h<|u i))
 letI:Testable I:=E2 z.G I
 apply dbw
 · rw[dd7];intro p hp
   rw[Zone.mem_pi hw j];intro i;rw[<-(zjR hw hx i).image ω (QO hw hx h)];exact dce _ hp
 have:=sm.finite;rw[Zone.dim_pi λi=>(x i).sale ω<|h i];let c:=opack λi=>(x i).stage
 have e(i:I):c i=(x i).stage:=opack_apply (by
    exact vD λM i hi=>vm _ _ _<|plot_push _ _ (plot_push _ _ (v2 _ M)<|plot_val<|hw.map hi)<|hx.map hi) i
 have r:∀i,Stage.Sound (c i):=λi=>by rw[e];exact h _
 have g:(λi=>((x i).sale ω<|h i).dim)=λi=>Stage.rate ω (c i):=
   funext λi=>by rw[e i,QE]
 obtain⟨u⟩:=origin x hw hx;rw[g,<-Stage.Sound.rate_pi ω r,QE];change Stage.rate ω (many x).stage>=Stage.rate ω (Stage.pi c);exact ge_of_eq<|vW (score z ω)<|qm2 x u hw
lemma zPe(h:∀i,(x i).Ready):(many x).zone (QO hw hx h)=Zone.pi (λi=>(x i).zone<|h i):=Cn hw hx _ h
end Batch
end
namespace Pick
variable(F:Frame){a b:Shape F.g}(x:Bundle F.C.tokens (a.prod b))
abbrev io:Fin x.l.size ≃ x.l.I:=(Fintype.equivFin _).symm
abbrev fork:F.C.Fork where
 n:=x.l.size
 arg j:=x.l.slot<|io F x j
 K:=a.code
 I:=b.code
 e:=(LinearEquiv.piCongrLeft _ (λj=>(F.C.tokens.shape<|x.l.slot j).Sig)
  (io F x)).trans (x.coords.symm.trans<|a.codeIso.prodCongr b.codeIso)
abbrev k:Coin F a:=⟨(fork F x).k,a.codeIso.symm⟩
abbrev i:Coin F b:=⟨(fork F x).i,b.codeIso.symm⟩
def Lq:(fork F x).input.ctx.Reindex x.ctx where
 a:=io F x
 b:=Equiv.arrowCongr (.refl _) (a.codeIso.prodCongr b.codeIso).symm.toEquiv
 ha _:=rfl
 hb _ _:=rfl
lemma total(g:F.C.Tok->ℝ):(fork F x).src.total g=x.l.total g:=(io F x).sum_comp λj=>g<|x.l.slot j
lemma vol:(fork F x).shape.vol=(a.prod b).vol:=by rw[Shape.vol_eq_of_iso (fork F x).e];exact(Shape.vol_eq_of_iso<|a.codeIso.prodCongr b.codeIso).symm
lemma qvw:bE F (fork F x).src=bE F x.l:=by apply eq_of_forall_ge_iff;intro d;rw[bB,bB,<-(io F x).forall_congr_right]
lemma depth:((fork F x).depth:ℝ)=bE F x.l+1:=by rw[<-qvw,Catalog.Fork.depth,Nat.cast_add,Nat.cast_one];rfl
lemma fits(s:x.l.size<=F.s.M)(v:(a.prod b).vol<=F.s.M)(g:x.l.All (Catalog.Tok.Fits F.s.M)):(fork F x).Fits F.s.M:=⟨s,by rwa[vol],λ _=>g _⟩
lemma Zc{c d:Ctx F.C.tokens.Sym}(r:c.Reindex d){p:F.toPalette.Table}(k:Db.Invariant p){A B:Type}(e:A ≃ B)(f:c.Ω->F.g.Rep->A)(g:d.Ω->F.g.Rep->B)(h:∀u j,e (f u j)=g (r.b u) j)(v a):p.cost v (c.tap a f)=p.cost v (d.tap a g):=by refine(Block.Same.tap r _ _ _ ?_).cost k;intro u v;simp[funext_iff,<-h]
variable{p:F.toPalette.Table}(hp:Db.Invariant p)
include hp
lemma proj(v d):p.cost v (x.proj 0 d)=p.cost v ((fork F x).input.proj 0 d):=Zc F (Lq F x).symm hp b.codeIso.toEquiv (λu j=>(u j).2) (λu j=>(u j).2) (λ _ _=>rfl) v d
lemma rebate(B):p.rebate B x=p.rebate B (fork F x).input:=by simp[Db.rebate,proj F x hp]
lemma minusK:p.minusK x (k F x).batch = p.minusK (fork F x).input (.single F.C.tokens (fork F x).k):=by
 let r:=((x.prodView (k F x).batch).trans<|(Lq F x).symm.prod (Bundle.turnView ..)).trans
  ((fork F x).input.prodView _).symm
 refine Zc F r hp (a.codeIso.prodCongr b.codeIso).toEquiv
  (λu j=>(u j).1-((u j).2,0)) (λu j=>(u j).1-((u j).2,0)) ?_ none 1
 intro u j;change(a.codeIso.prodCongr b.codeIso) ((u j).1-((u j).2,0))=_;rw[map_sub,LinearEquiv.prodCongr_apply,LinearEquiv.prodCongr_apply,b.codeIso.map_zero];rfl
lemma minusI:p.minusI (i F x).batch x = p.minusI (.single F.C.tokens (fork F x).i) (fork F x).input:=by
 let r:=(((i F x).batch.prodView x).trans<|Ctx.Reindex.prod (Bundle.turnView ..) (Lq F x).symm).trans
  (Bundle.prodView ..).symm
 exact Zc F r hp b.codeIso.toEquiv (λu j=>(u j).1-(u j).2.2)
  (λu j=>(u j).1-(u j).2.2) (λ _ _=>map_sub b.codeIso _ _) none 1
omit hp
def tF(p:F.toPalette.Table){a:Shape F.g}(y:Bundle F.C.tokens a):=y.l.total p.rkey
structure Cut (p:F.toPalette.Table):Prop where
 proj: |p.proj x-tF F p (i F x).batch| <= (F.s.M:ℝ)⁻¹
 rate: |tF F p x-(tF F p (k F x).batch+tF F p (i F x).batch)| ≤
  (F.s.M:ℝ)⁻¹
 abs_ker:p.minusK x (k F x).batch<= tF F p x+F.s.slack (a.prod b).vol
 abs_img:p.minusI (i F x).batch x<= tF F p (i F x).batch+F.s.slack (a.prod b).vol
include hp in
lemma cut(h:Inv.Palette.Cut p (fork F x)):Cut F x p:=by
 have j:(k F x).batch.l.total p.rkey=p.rkey (fork F x).k:=Fintype.sum_unique λ _:Unit=>p.rkey (fork F x).k
 have s:(i F x).batch.l.total p.rkey=p.rkey (fork F x).i:=Fintype.sum_unique λ _:Unit=>p.rkey (fork F x).i
 constructor <;> simp only[tF,j,s]
 ·rw[Db.proj,proj F x hp];exact h.proj
 ·rw[<-total F x,<-sub_sub];exact h.rate
 ·rw[minusK F x hp,<-vol F x,<-total F x];exact h.abs_ker
 ·rw[minusI F x hp,<-vol F x];exact h.abs_img
end Pick
open HX.Knobs
variable{z:Input}{a b:z.sig.Wire}
namespace Batch
abbrev ub(a b:z.sig.Wire):=pT (pT (extend pS z.f vM) a.val<|vC<|w3 here) b.val<|vC<|w3 vI
abbrev gj(x:Batch (prod a b)):=pT (ub a b) x<|vC<|v0 (w3 vJ)<|vL (v0 (w4 vJ vI) here) rfl vT
variable(x:Batch (prod a b))
def low:Stamp a:=(by refine(imB1 (gj x) _ (d:=⟨_,vC<|w4 qh3 vJ⟩)).pick ?_;exact(λR=>Pick.k R.1.1.1.2 R.2))
def high:Stamp b:=(by refine(imB1 (gj x) _ (d:=⟨_,vC<|w4 qh3 vI⟩)).pick ?_;exact(λR=>Pick.i R.1.1.1.2 R.2))
@[simp] theorem qtv:x.low.depth=x.depth+1:=by (refine(w6 (gj x) _) ?_;rintro⟨K,x⟩);exact(Coin.depth<|Pick.k K.1.1.2 x).trans (Pick.depth K.1.1.2 x)
@[simp] theorem qtu:x.high.depth=x.depth+1:=by (refine(w6 (gj x) _) ?_;rintro⟨K,x⟩);exact(Coin.depth<|Pick.i K.1.1.2 x).trans (Pick.depth K.1.1.2 x)
variable{x}
namespace Ready
open NSA.Transfer NSA.Transfer.Prog NSA.Tiny NSA.ShelfModel Filter
lemma qnl(F:Frame){a b:Shape F.g}(x:Bundle F.C.tokens (a.prod b))(m:(a.prod b).vol<=F.s.M)(d:bE F x.l+1<=F.s.J)(s:Inv.Palette.GoodLot F.toPalette x.l)(f:x.l.All (Catalog.Tok.Fits F.s.M)):Inv.Palette.GoodFork F.toPalette (Pick.fork F x):=by
 rw[<-Pick.depth F x] at d;exact⟨Pick.fits F x s.1 m f,by exact_mod_cast d⟩
set_option maxHeartbeats 195000 in
lemma qno{j:NSA.ShelfModel.Stage}{F:Sample->Frame}{A:∀i,Shape (F i).g}{Y:∀i,Bundle (F i).C.tokens<|A i}{y:Batch a}(h:y.Ready)(hf:rR j z.f F)(ha:rR j a.val A)(q:rR j y Y):∀ᶠ i in base j,(A i).vol<=(F i).s.M/\bE (F i) (Y i).l+1<=(F i).s.J /\ Inv.Palette.GoodLot (F i).toPalette (Y i).l/\(Y i).l.All (Catalog.Tok.Fits (F i).s.M):=by
 have m:=Press.pressBound (z.sz_mod a).2
 have d:y.depth+1<=z.J:=(z.age_size.2.lt_of_mod (h.depth.add<|H9 z.age_size.1) z.j_size.2.1).le
 have t:rR j y.depth (λi=>bE (F i) (Y i).l):=by
  refine zr (Γ:=(ρ:(ρ:(_:Unit)×Frame)×Shape ρ.2.g)×Bundle ρ.1.2.C.tokens ρ.2)
   (s:=λi=>⟨⟨⟨(),F i⟩,A i⟩,Y i⟩) ?_
  exact zm (zm (zm zk hf) ha) q
 have v:rR j (z.sz a) (λi=>(A i).vol):=zr<|zm (zm zk hf) ha;have c:rR j z.M (λi=>((F i).s.M:ℝ)):=zr<|zm zk hf;have g:rR j z.J (λi=>((F i).s.J:ℝ)):=zr<|zm zk hf;have k:=(ple v c).mp m;have r:=(ple (Lift.rep_map₂ (λx y:ℝ=>x+y) t<|rep_std j (1:ℝ)) g).mp d;have u:=(tr_readProp _ _ _ _<|zm (zm (zm zk hf) ha) q).mp h.good;have p:=(tr_readProp _ _ _ _<|zm (zm (zm zk hf) ha) q).mp h.fits;exact k.and<|r.and<|u.and p
set_option maxHeartbeats 190000 in
lemma fO(h:x.Ready):(pred (gj x) λR=>Inv.Palette.GoodFork R.1.1.1.2.toPalette<|Pick.fork R.1.1.1.2 R.2):=by
 let D:=gj x;obtain⟨j,q,r⟩:=D.ok;let F:=λi=>(q i).1.1.1.2;let A:=λi=>(q i).1.1.2;let B:=λi=>(q i).1.2;let X:=λi=>(q i).2;have k:rR j z.f F:=r.1.1.1.2
 have l:rR j (prod a b).val (λi=>(A i).prod<|B i):=zr<|zm (zm (zm zk k) r.1.1.2) r.1.2;unfold pred;refine(tr_readProp _ _ _ _<|D.sound r).mpr ?_;refine(qno h k l r.2).mono λi u=> ?_;exact qnl (F i) (X i) u.1 u.2.1 u.2.2.1 u.2.2.2
lemma low(h:x.Ready):x.low.Ready:=x.low.ready (by have g:=h.fO;(revert g;refine(w6 (gj x) _) ?_;rintro _ g);exact λ _=>g.1)
   (by rw[qtv];exact h.depth.add<|H9 z.age_size.1)
lemma high(h:x.Ready):x.high.Ready:=x.high.ready (by have g:=h.fO;(revert g;refine(w6 (gj x) _) ?_;rintro _ g);exact λ _=>g.1)
   (by rw[qtu];exact h.depth.add<|H9 z.age_size.1)
end Ready
open NSA.Transfer NSA.Transfer.Prog NSA.Tiny NSA.ShelfModel Filter
def cutting(x:Batch (prod a b))(w:Oracle.Worlds):=pred (pT (gj x) w vM) λR=>Pick.Cut R.1.1.1.1.2 R.1.2<|R.1.1.1.1.2.reader.table R.2
set_option maxHeartbeats 300000 in
lemma PS(h:x.Ready):On z x.cutting:=by
 unfold On;have g:=h.fO;let D:=gj x;obtain⟨j,q,r⟩:=D.ok;let F:=λi=>(q i).1.1.1.2;let X:=λi=>(q i).2;have k:rR j z.f F:=r.1.1.1.2;have l:rR j z.Tickets (λi=>(F i).Ticket):=zt<|zm zk k;have s:=(tr_readProp _ _ _ _<|D.sound r).mp g
 refine(show Tr j (On z x.cutting) (λi=>∃t:(F i).Ticket,Requested (F i).book t /\ ∀w:Oracle.World,Inv.Palette.Holds (F i).extra ((F i).reader.table w) ((F i).reader.fee w) t -> Pick.Cut (F i) (X i) ((F i).reader.table w)) from ?_).mpr ?_
 · apply tr_ex _ _ _ _ l
   intro t p T hp;apply za
   ·exact zq<|zm (zm zk<|k.reidx p) hp
   apply tr_all _ _ _ _<|rep_std p.stage Oracle.World;intro w u W hu;apply zh
   ·exact zq<|zm (zm (zm zk<|(k.reidx p).reidx u) hu)<|hp.reidx u
   exact zq<|zm (D.sound<|D.ext (D.ext r p) u) hu
 refine s.mono λi ig=> ?_;exact⟨.cut _ ig,trivial,λw=>Pick.cut _ _ ((F i).reader.blanket w).toInvariant⟩
end Batch
def slack(a:z.Reg):=z.M⁻¹+z.sz a/z.Gbig
lemma yW{ω:q7}{r s:Oracle.Read}{x y:z.G.R}{p:Oracle.Worlds->Prop}(j:Reads z ω r x)(k:Reads z ω s y)(l:On z p)(a:z.Reg)(h:∀w,p w->r w<=s w+slack a):x<=y:=by
 unfold slack at h
 exact j.ale k l λw e=>by
  have r:=(C5 (Press.maxPress z).invTiny).add
   (C5<|z.g_size.2.1.divTiny (z.sz_mod a).2)
  exact r.le.balance (by linarith only[h w e])
lemma lK{ω:q7}{r s:Oracle.Read}{x y:z.G.R}{p:Oracle.Worlds->Prop}(j:Reads z ω r x)(k:Reads z ω s y)(l:On z p)(h:∀w,p w -> |r w-s w| <= z.M⁻¹):x=y:=j.aeq k l λw e=>(Press.maxPress z).invTiny.of_abs_bound<|h w e
namespace Batch
open NSA.Transfer NSA.Transfer.Prog NSA.Tiny NSA.ShelfModel Filter
variable{x:Batch (prod a b)}(ω:q7){j:NSA.ShelfModel.Stage}{F:Sample->Frame}{A B:∀i,Shape (F i).g}{X:∀i,Bundle (F i).C.tokens (A i)}{U:∀i,(A i).Hom (B i)}{d:Batch a}
end Batch
end Forge
end EllipticRank
end NumberTheory
end OAI
end
noncomputable section
open OAI.NumberTheory.EllipticRank.Forge(qh3 qh4 qh5 qh6)
open OAI.NumberTheory.RankCircuits renaming NSA.Rep-> rR
namespace OAI
namespace NumberTheory
namespace EllipticRank
namespace Forge
open FQ Gems RankCircuits NSA Pin21 Growth Flow Press Engine
open HX.Knobs
variable{z:Input}{a b:z.sig.Wire}
namespace Batch
open NSA.Transfer NSA.Transfer.Prog NSA.Tiny NSA.ShelfModel Filter
variable{x:Batch (prod a b)}(ω:q7){j:NSA.ShelfModel.Stage}{F:Sample->Frame}{A B:∀i,Shape (F i).g}{X:∀i,Bundle (F i).C.tokens (A i)}{U:∀i,(A i).Hom (B i)}{d:Batch a}
set_option maxHeartbeats 310000 in
lemma kt{s:Hy ℝ}{r:Sample->ℝ}(h:rR j s r):rR j |s| (λi=> |r i|):=by simpa only[abs_eq_max_neg] using pmax h (pn h)
lemma dU{s:Stamp a}{T:∀i,Coin (F i)<|A i}(hf:rR j z.f F)(ha:rR j a.val A)(h:rR j s T):rR j s.batch (λi=>(T i).batch):=by
 refine zr (Γ:=(ρ:(ρ:(_:Unit)×Frame)×Shape ρ.2.g)×Coin ρ.1.2 ρ.2)
  (s:=λi=>⟨⟨⟨(),F i⟩,A i⟩,T i⟩) ?_
 exact zm (zm (zm zk hf) ha) h
set_option maxHeartbeats 240000 in
lemma tb(hf:rR j z.f F)(ha:rR j a.val A)(hd:rR j d X):rR j d.stage.rateRead (λi v=>Pick.tF (F i) ((F i).reader.table v)<|X i):=by have k:=(show rR j d.stage _ from zr (zm (zm (zm zk hf) ha) hd));have h:=(show rR j d.stage.rateRead _ from zr (zm (zm zk hf) k));exact h
set_option maxHeartbeats 310000 in
lemma qPw{f:z.sig.Arr a b}(hf:rR j z.f F)(ha:rR j a.val A)(r:rR j b.val B)(hd:rR j d X)(hm:rR j f U):rR j (d.scan f).one.reader (λi w=>((F i).reader.table w).fare none (.tap (X i).ctx 1 (liftHom<|U i))):=by have k:=(show rR j d.stage _ from zr (zm (zm (zm zk hf) ha) hd));have h:=(show rR j (d.scan f) _ from zr (zm (zm (zm (zm (zm zk hf) ha) hd) r) hm));have l:=(show rR j (cold z) _ from zr (zm zk hf));have s:=(show rR j (d.scan f).one _ from zr (zm (zm (zm (zm (zm zk hf) l) k)<|rep_std j (1:ℝ)) h));exact zr<|zm (zm (zm (zm zk hf) k) l) s
end OAI.NumberTheory.EllipticRank.Forge.Batch
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.NSA
alias Plot.A:=Plot.app
alias Plot.R:=Plot.reindex
alias Legal.A:=Legal.app
alias Legal.M:=Legal.map
end OAI.NumberTheory.RankCircuits.NSA
end
noncomputable section
open OAI.NumberTheory.RankCircuits renaming NSA.Legal-> lL,NSA.Rep-> rR
open OAI.NumberTheory.RankCircuits.NSA.Pin21
namespace OAI.NumberTheory.EllipticRank.Casting
section
open RankCircuits Square Gate Gems FQ NSA Pin21 Growth HX ScaleSeq
open scoped Performance
open OAI.NumberTheory.RankCircuits.NSA.Pin21 OAI.NumberTheory.RankCircuits.NSA OAI.NumberTheory.RankCircuits
open scoped OAI.NumberTheory.EllipticRank.FQ
namespace Run
variable(z:Run){R S T:z.Reg}{I:NSA.Obj.{0}}[wc z.G I]{W:I->z.Reg}
open Flux.Blend
abbrev gather(x:∀i,z.Pool<|W i)(hw:lL W:=by assumption)(hx:lL x:=by assumption):z.Pool (Knobs.pi (K:=z.feed.knobs) W) :=f9 x hw hx
lemma zjS(x:∀i,z.Pool<|W i)(i)(hw:lL W:=by assumption)(hx:lL x:=by assumption):z.Projects (z.gather x hw hx) (x i) (Knobs.eval (K:=z.feed.knobs) W i):=by exact proj x i hw hx
variable{x:∀i,z.Pool (W i)}
section
open NSA.Transfer NSA.Transfer.Prog NSA.Tiny NSA.ShelfModel Filter
variable{z}
private structure CuePack(x:∀i,z.feed.Ore<|W i) where
 j:NSA.ShelfModel.Stage
 J:Sample->Type
 P:Sample->Production
 A:∀i,J i->Shape (P i).frame.g
 X:∀i k,Bundle (P i).frame.C<|A i k
 fin:∀i,Finite<|J i
 hi:rR j I J
 hf:rR j z.feed.f (λi=>(P i).frame)
 hp:rR j z.p P
 hw:rR j (z.feed.skeleton W) A
 hb:rR j (z.feed.many W).val (λi=>letI:=fin i;Shape.pi<|A i)
 qx:letI:=dby z.feed.G I; ∀hx:lL x,rR j (packSec x hx) X
 hx:∀(k:I) (r:Reidx j) (u:∀i,J<|r i),rR r.stage k u →
  rR r.stage (x k) (λi=>X (r i)<|u i)
set_option maxHeartbeats 480000 in
private lemma cuePack(x:∀i,z.feed.Ore<|W i)(hw:lL W)(hx:lL x):Nonempty (CuePack x):=by
 letI:Testable I:=dby z.feed.G I
 obtain⟨j,J,hi⟩:=exists_rep_hy I;obtain⟨p,P,E⟩:=(rep_std j Production).exists_rep z.p;let F:=λi=>(P i).frame;have hf:rR p.stage z.feed.f F:=zr<|zm zk E;have hi:=hi.reidx p;have hA:rR p.stage z.feed.shapes (λi=>Shape (P i).frame.g):=zt<|zm zk hf;obtain⟨r,A,ha⟩:=(dcR hi hA).exists_rep<|z.feed.skeleton W;have hi:=hi.reidx r;have hf:=hf.reidx r;have hA:=hA.reidx r;obtain⟨s,B,hb⟩:=hA.exists_rep (z.feed.many W).val;have hi:=hi.reidx s;have hf:=hf.reidx s;have ha:=ha.reidx s;have q:=z.feed.packs W hw
 have t:∀ᶠ i in NSA.base s.stage, ∃(_h:Finite (J<|p<|r<|s i)),B i=Shape.pi (A<|s i) :=(tr_readProp ((ρ:(ρ:(_:(_:PUnit.{1})×Type)×Frame)×Shape ρ.2.g)×(ρ.1.1.2->Shape ρ.1.2.g)) (λρ=>∃(x:Finite ρ.1.1.1.2),ρ.1.2=Shape.pi ρ.2) _ _<|zm (zm (zm (zm zk hi) hf) hb) ha).mp q;obtain⟨l,_,h⟩:=reindex_of_eventually t;have hi:=hi.reidx l;have hf:=hf.reidx l;have ha:=ha.reidx l;have hb:=hb.reidx l;let c:=λi=>s<|l i;let y:=λi=>(h i).choose
 have n:rR l.stage (z.feed.many W).val (λi=>letI:=y i;Shape.pi<|A<|c i):=by
  have e:(λi=>B<|l i)=(λi=>letI:=y i;Shape.pi<|A<|c i) :=
   funext λi=>(h i).choose_spec
  exact e ▸ hb
 have m:rR l.stage (opack (λi=>z.feed.Ore<|W i))
   (λi k=>Bundle (F<|r<|c i).C<|A (c i) k):=by
  refine opack_rep _ _ _ _ _ _ hi (rep_std _<|Type 1) ?_;intro k v u hu;have e:=db2 (hi.reidx v) (((hA.reidx s).reidx l).reidx v) (ha.reidx v) hu;rw[z.feed.skeleton_apply W hw] at e;exact zt<|zm (zm zk<|hf.reidx v) e
 obtain⟨w,X,R⟩:=(rep_darr hi m).exists_rep<|packSec x hx;refine⟨⟨w.stage,_,(λi=>P<|r<|c<|w i),_,X,λi=>y<|w i,hi.reidx w,hf.reidx w,(((E.reidx r).reidx s).reidx l).reidx w,ha.reidx w,n.reidx w,λ _=>R,?_⟩⟩;intro k t u hu;have a:=(hi.reidx w).reidx t;have b:=(m.reidx w).reidx t;have T:=rep_deval a b (R.reidx t) hu;have o:=db2 a (rep_std _<|Type 1) b hu;have Q:=opack_apply hx.family k;have d:=o;rw[Q] at d;have l:=rep_itransport o d Q (λ _=>rfl) T;change rR _ (evalSec (packSec x hx) hx.family k) _ at l;rw[eval_pack_sec] at l;simpa using l
private lemma cueds{j:NSA.ShelfModel.Stage}{P:Sample->Production}{A:∀i,(P i).Shape}{x:z.Pool R}{X:∀i,(P i).Ore<|A i}(hp:NSA.Rep j z.p P)(ha:NSA.Rep j R.val A)(hx:NSA.Rep j x X):Tr j (z.Cue x) (λi=>(P i).Cue<|X i):=by
 refine NSA.Transfer.Prog.tr_readProp ((ρ:(ρ:(_:Unit)×Production)×Production.Shape ρ.2) × Production.Ore ρ.1.2 ρ.2) (λρ=>Production.Cue ρ.1.1.2 ρ.2) _
  (λi=>⟨⟨⟨(),P i⟩,A i⟩,X i⟩) ?_
 exact zm (zm (zm zk hp) ha) hx
private lemma cuePi{x:∀i,z.Pool<|W i}(hw:lL W)(hx:lL x)(he:∀i,z.Cue<|x i):z.Cue (z.gather x hw hx):=by
 letI:Testable I:=dby z.G I
 obtain⟨h⟩:=cuePack x hw hx;let J:=h.J;let A:=h.A;let F:=λi=>(h.P i).frame;let Y:=λi=>letI:=h.fin i;letI:=vl<|J i;Bundle.pi<|h.X i
 have e:NSA.Rep h.j (z.gather x hw hx) Y:=by
  refine zr (Γ:={t:(ρ:(ρ:(ρ:(_:Unit)×Frame)×Type)×(ρ.2->Shape ρ.1.2.g)) × ((i:ρ.1.2)->Bundle ρ.1.1.2.C (ρ.2 i)) // Finite t.1.1.2})
   (s:=λi=>⟨⟨⟨⟨⟨(),F i⟩,h.J i⟩,h.A i⟩,h.X i⟩,h.fin i⟩) ?_
  exact models_assumeProof _ _ _ _ _ _ _<|zm (zm (zm (zm zk h.hf) h.hi) h.hw)<|h.qx hx
 have u:=cueds h.hp h.hb e
 have t:Tr h.j (∀i,z.Cue<|x i) (λi=>∀k,(h.P i).Cue<|h.X i k):=by
  apply tr_all _ _ _ _ h.hi;intro k r V hk;have l:NSA.Rep h.j z.feed.shapes (λi=>Shape (F i).g):=zt<|zm zk h.hf;have w:=db2 (h.hi.reidx r) (l.reidx r) (h.hw.reidx r) hk;rw[z.feed.skeleton_apply W hw] at w;exact cueds (h.hp.reidx r) w<|h.hx k r V hk
 refine u.mpr ((t.mp he).mono λi H => ?_);rintro⟨k,j⟩;exact H k j
end
lemma qAj(h:∀i,z.Feed<|x i)(hw:lL W:=by assumption)(hx:lL x:=by assumption):z.Feed (z.gather x hw hx):=by refine⟨fine x (λi=>(h i).fine) hw hx, ?_⟩;exact cuePi hw hx (λi=>(h i).cue)
lemma zmX(h:∀i,z.Feed<|x i)(hw:lL W:=by assumption)(hx:lL x:=by assumption):z.rc (z.gather x hw hx)=Zone.pi (λi=>z.rc<|x i) :=ingot x z.press.toMill (λi=>(h i).fine) hw hx
end Run
end
end OAI.NumberTheory.EllipticRank.Casting
end
