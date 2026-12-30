import Conjectures.CenterManuscripts.HilbertRationalRankAlgorithm.P102
import Conjectures.CenterManuscripts.HilbertRationalRankAlgorithm.P109
/- SPDX-License-Identifier: Apache-2.0
Modified for this proof from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2,
CGandGameEngineLearner/goldbach-proofs@e1d01966a06688ad52742408695dc1c57c922722
and cadamcat/tate-shafarevich-finiteness-lean4@7f684fc5d47bc2c0db67b59a84d9485c237994bf.
https://www.apache.org/licenses/LICENSE-2.0 -/
noncomputable section
namespace OAI.NumberTheory.RFS
open Conjectures.Bsd.SeedC03.HeckeWeil.AR OAI.NumberTheory.RankCircuits Filter Topology
variable [TapeTheory] [FlagTheory.{1}] {D:Script} {p:Nat.Primes}
namespace FinSum
variable [BasicPriceTheory] (S:FinSum D) (hp:Unram D.K p)
include hp
lemma price_const_anchor (a:ℝ):S.price (p:=p) (λ _=>anchor a)=anchor a:=by
 have h:=S.price_shift hp 0 (λ _=>a)
 rw [S.price_zero hp, <- Finset.sum_mul,VPlace.sum_weight,one_mul] at h
 exact h
lemma cap_price {a b} {x:VPlace D.K p->S.State}
  (h:∀ v,InCap a b (x v)):InCap a b (S.price x) :=
 ⟨(S.price_const_anchor hp a).symm.trans_le (S.price_mono hp (λv=>(h v).1)),
  (S.price_mono hp (λv=>(h v).2)).trans_eq (S.price_const_anchor hp b)⟩
end FinSum
namespace Ops
structure Relimit (l:Filter ℕ) (S:ℕ->Model D) (T:FinSum D) where
 m:CutMatch l (λn=>(S n).State) T.State
 move (g:Gate) {A a} :
  m.Rel A a->m.Rel (λn=>(S n).motion g (A n)) (T.motion g a)
 cheap (A) :
  (∀ n,(S n).Cheap (A n)) -> ∃ a,m.Rel A a/\T.Cheap a
 optimizer {p:Nat.Primes} (hp:Unram D.K p) (g:Levels)
   (x:(n:ℕ)->VPlace D.K p->(S n).State) (y:VPlace D.K p->T.State)
   (hx:∀ n v,g.Supports (x n v)) (hy:∀ v,g.Supports (y v))
   (match_levels:∀ v (i:Fin g.n),m.Rel
    (λn=>cut (x n v) (g i.succ)) (cut (y v) (g i.succ)))
   (free:∀ n v (i:Fin g.n),(S n).Cheap (cut (x n v) (g i.succ)))
   (t:ℝ) (ht:ContinuousAt (cut (T.price y)) t) :
  m.Rel (λn=>cut ((S n).price (x n)) t) (cut (T.price y) t)
namespace Relimit
variable {l:Filter ℕ} [l.NeBot] {S:ℕ->Model D} {T:FinSum D} (r:Relimit l S T)
lemma exists_meter :
   ∃ b:Meter T.State,b.action=T.motion/\(∀ v t,T.Cheap (cut (b.dial v) t)) ∧
    ∀ z t,r.m.Rel (λn=>cut ((S n).meter.eval z) t) (cut (b.eval z) t):=by
 choose A hA hC using λv t=>r.cheap _ λn=>(S n).cheap_dial v t
 obtain ⟨b,e,h⟩:=r.m.exists_meter (λn=>(S n).meter) T.motion
   (λn=>(S n).rate_state.trans T.rate_state.symm)
   (λg _ _ k=>by simp only [Model.action];exact r.move g k)
   (λv t=>⟨_,hA v t⟩)
 refine ⟨b,e,λv t => ?_,λz t => ?_⟩
 · rw [r.m.eq (h v t) (hA v t) (λ _=>rfl)]
   exact hC v t
 · simp only [Meter.eval,Meter.act,cut_gateAct,Model.action,e]
   exact r.move _ (h _ _)
variable [PriceTheory] (hp:Unram D.K p)
include hp
omit [l.NeBot] in
lemma lim_price
   (x:(n:ℕ)->VPlace D.K p->(S n).State) (y:VPlace D.K p->T.State)
   (h:∀ v t,r.m.Rel (λn=>cut (x n v) t) (cut (y v) t))
   (cheap:∀ n v t,(S n).Cheap (cut (x n v) t))
   (law:∀ n v,displ 0 (x n v)=displ 0 (y v)) :
   r.m.Lim (λn=>(S n).price (x n)) (T.price y):=by
 apply r.m.lim_of_approx
 intro ε he
 obtain ⟨i,hi⟩:=(eventually_all.mpr (λv =>
   Metric.tendsto_nhds.mp (Levels.tendsto_round_approx (y v)) ε he)).exists
 let g:=Levels.approx i
 refine ⟨λn=>(S n).price (λv=>g.round (x n v)),
   T.price (λv=>g.round (y v)), ?_,λn => ?_, ?_⟩
 · exact r.m.lim_of_cap (λn=>(S n).rate_state) T.rate_state
    (λn=>(S n).cap_price hp (λ _=>(g.supports_round _).cap))
    (T.cap_price hp (λ _=>(g.supports_round _).cap))
    (r.optimizer hp g _ _ (λ _ _=>g.supports_round _) (λ _=>g.supports_round _)
     (λ _ _=>by simp only [g.cut_round];exact h _ _)
     (λ _ _ _=>by rw [g.cut_round];exact cheap ..))
 · apply ((S n).lipschitz_price hp |>.dist_le_mul ..).trans_lt
   rw [NNReal.coe_one,one_mul]
   exact (dist_pi_lt_iff he).mpr λv =>
    (g.dist_round_congr (law ..)).trans_lt (hi v)
 · apply (T.lipschitz_price hp |>.dist_le_mul ..).trans_lt
   rw [NNReal.coe_one,one_mul]
   exact (dist_pi_lt_iff he).mpr hi
include r in
lemma compact {M:Menu} (menu:M<=T.menu)
   (fees:∀ b:Fee D,b.Valid M -> ∀ ε:ℝ,0<ε →
     ∀ᶠ n in l,T.fee b<=(S n).fee b+ε) :
   ∃ t:Requested D M,Nonempty (Transfer l (λn=>(S n).site hp M) (t.val.site hp M)):=by
 obtain ⟨b,a,c,h⟩:=r.exists_meter
 let out:Model D:=⟨T,b,a,c⟩
 refine ⟨⟨out,menu⟩,⟨{
   budget := ?_
   Rel:=r.m.Lim
   atom := ?_
   zero:=r.m.lim_zero
   shift:=CutMatch.Lim.shift
   dil:=CutMatch.Lim.dil
   sup:=CutMatch.Lim.sup
   inf:=CutMatch.Lim.inf
   trace:=CutMatch.Lim.trace
   size_limit:=CutMatch.Lim.tendsto_size
 }⟩⟩
 · intro f ε he
   change ∀ᶠ n in l,out.budget M f<=(S n).budget M f+ε
   by_cases w:f.Valid M
   · simp only [Model.budget_valid _ w]
     exact fees f w ε he
   · simp only [Model.budget_invalid _ w,zero_add]
     exact .of_forall λ _=>he.le
 · intro z
   exact r.lim_price hp (λn v=>(S n).meter.eval (z v)) (λv=>b.eval (z v))
     (λv=>h (z v)) (λn v=>(S n).cheap_eval (z v))
     (λn v=>by rw [Meter.law_eval,Meter.law_eval,FinSum.rate_state,FinSum.rate_state])
end Relimit
end Ops
end OAI.NumberTheory.RFS
end
noncomputable section
namespace OAI.NumberTheory.RFS
open OAI.NumberTheory.RankCircuits Conjectures.Bsd.SeedC03.HeckeWeil.AR Filter Topology Stage.Obj WC
open OAI.NumberTheory.RankCircuits.Square (Stamp)
variable {D:Script} [TapeTheory]
namespace FinSum.Bin
variable {S:FinSum D} (b:S.Bin)
variable (q:Nat.Primes) {d v w:ℝ}
lemma len_denom (hw:0<=w) :
  len (b.denom w)=S.tape.deg b.H b.lo+(b.a+w)*len b.lo :=
 b.opt_lo.len_sec (by linarith)
lemma len_numer (w):len (b.numer w)=(b.stockObj w).vol+len (b.denom w):=by
 rw [stockObj,Cut.vol_interval,gap,inf_eq_right.mpr (b.denom_le w),sub_add_cancel]
private lemma pre_mass (hd:0<=d) (hv:0<=v) (hw:w=d+v) :
  len ((S.send 1 (b.a+d) (b.a+w)).map (b.numer d) ⊔
   (S.send (D.pow q d) (b.a+v) (b.a+w)).map (b.numer v)) =
    (b.stockObj d).vol+(b.stockObj v).vol+len (b.denom w):=by
 have k:b.a+v+d<=b.a+w:=by linarith
 have h:=ValLat.len_val ((S.send 1 (b.a+d) (b.a+w)).map (b.numer d))
  ((S.send (D.pow q d) (b.a+v) (b.a+w)).map (b.numer v))
 rw [S.tape.len_overlap_sections q (S.tape.module_sec b.H b.hi)
   (S.tape.prefixClosed_sec ..) hd (s:=b.a) rfl (by linarith) k,
  Hom.len_map_of_injective (S.send_one_inj (by linarith)),
  Hom.len_map_of_injective (S.send_pow_inj q hd k),
  b.opt_hi.sec_eq (by linarith [b.δ_nonneg]),← b.opt_lo.sec_eq le_rfl,
  b.opt_lo.len_sec le_rfl,b.len_numer,b.len_numer,b.len_denom hd,b.len_denom hv] at h
 rw [b.len_denom (by linarith)]
 linear_combination h - len b.lo*hw
omit [TapeTheory] in
private lemma disjoint_of_mass {C:Stage} [C.Full] {X Y Z:C.Obj} (f:(OAI.NumberTheory.RFS.Stage.Obj.Hom X Z)) (g:(OAI.NumberTheory.RFS.Stage.Obj.Hom Y Z))
  (h:X.vol+Y.vol<=len (f.range⊔g.range)) :
  f.range⊓g.range = ⊥ := by
 have k:len f.range+len g.range<=X.vol+Y.vol:=add_le_add (f.len_map_le ⊤) (g.len_map_le ⊤)
 refine len_eq_zero.mp (le_antisymm ?_ (len_nonneg _))
 linear_combination k+h+ValLat.len_val f.range g.range
lemma radix (hd:0<=d) (hv:0<=v) (hw:w=d+v) :
  (b.send 1 d w).range⊓(b.send (D.pow q d) v w).range = ⊥ := by
 apply disjoint_of_mass
 rw [← add_le_add_iff_right (len (b.numer w⊓b.denom w)), <- Cut.len_pre,
  inf_eq_right.mpr (b.denom_le w), <- b.pre_mass q hd hv hw,Cut.pre_sup,
  (b.desc_one (by linarith)).send_eq,(b.desc_pow q hd (by linarith)).send_eq,
  Hom.pre_range,Hom.pre_range]
 exact len_mono (sup_le_sup le_sup_right le_sup_right)
end FinSum.Bin
end OAI.NumberTheory.RFS
end
noncomputable section
namespace OAI.NumberTheory.RFS
open Conjectures.Bsd.SeedC03.HeckeWeil.AR OAI.NumberTheory.RankCircuits Stage Stage.Obj Function
variable {D:Script} [TapeTheory] [FlagTheory.{1}]
 {S:FinSum D} {p q:Nat.Primes} {R:S.Dose p} {k:Gate}
lemma FinSum.Dose.Fixed.gate_on_hist (h:R.Fixed k) :
  R.hist.On (S.tape.Stable (Op.gate k)):=by
 refine (S.on_charges ..).mpr λv i=>le_of_eq ?_
 have hx:S.motion k (cut (R.Q v) (R.g i.succ))=cut (R.Q v) (R.g i.succ):=by
  rw [← cut_gateAct S.motion k (R.Q v),h v]
 exact congrArg (Subtype.val:S.states->_) hx
namespace Cross.Run
variable {s:S.menu} {d:ℝ} (r:Run R s q d)
def turn (h:R.Fixed k) (j:r.Time):(OAI.NumberTheory.RFS.Stage.Obj.Hom ((r.B j).obj) ((r.B j).obj)) :=
 (S.send (Op.gate k) _ _).subMap _ _
  (S.tape.sol_act (Op.good_gate _) h.gate_on_hist (D.wc_gate k le_rfl))
lemma symmetry (h:R.Fixed k) :
  r.path.Symmetry ((S.slot s).vert (Op.gate k)) (S.send (Op.gate k) d d) (r.turn h) where
 inj_s:=((S.slot s).vert_gate_bijective k).1
 inj_p:=(S.send_gate_bijective d k).1
 inj_b j _ _ e:=(r.X j).incl_injective
  ((S.send_gate_bijective (r.time j) k).1 (congrArg (r.includeMap j) e))
 slot j:=r.facts.gate (r.time j) h
 digit:=S.send_gate_integral d k
 sections j:=(S.send_gate_integral (r.time j) k).subMap _ _
  (S.tape.neutral_sol R.hist _).good (S.tape.neutral_sol R.hist _).good
  (S.tape.sol_act (Op.good_gate _) h.gate_on_hist (D.wc_gate k le_rfl))
 ev_comm j:=Hom.ext λx=>DFunLike.congr_fun
  (S.ev_send s (Op.good_gate k) (D.wc_gate _ le_rfl)) (r.includeMap j x)
 digit_comm i:=by
  have w:=S.tape.digit_act q d (Op.good_gate k) (D.wc_gate _ (le_refl (r.time i.castSucc)))
  rw [S.tape.digAct_eq_send q d (Op.good_gate k) (by simp)] at w
  exact Hom.ext λx=>DFunLike.congr_fun w (r.includeMap i.castSucc x)
end Cross.Run
end RFS
end OAI.NumberTheory
end
noncomputable section
namespace OAI.NumberTheory.RFS
open Conjectures.Bsd.SeedC03.HeckeWeil.AR
lemma undo_cadd {X:Type*} [Flags X] {x y z:X} (h:cadd y z=0)
  (k:pair x y+pair x z=0) :
  cadd (cadd x y) z=x:=by
 have n:=dist_cadd_le (cadd x y) z y z
 rw [h,dist_cadd_right,dist_self,add_zero,dist_origin] at n
 have g:=pair_cadd (cadd x y) z x
 rw [pair_cadd_left,pair_comm z x] at g
 apply dist_le_zero.mp
 apply le_of_sq_le_sq _ le_rfl
 rw [dist_sq_eq]
 linarith [pow_le_pow_left₀ (size_nonneg _) n 2]
namespace Model
variable {D:Script} [TapeTheory] [FlagTheory.{1}]
 (S:Model D) (e:ℕ ↪ ℕ) (p:Nat.Primes)
structure Fresh where
  Q:VPlace D.K p->S.State
  opp:VPlace D.K p->S.State
  g:Levels
  supports:∀ v,g.Supports (Q v)
  level:∀ v t,S.meter.Level (Set.range e) (cut (Q v) t)
  opp_level:∀ v,SimpleOn {u | S.meter.Level (Set.range e) u} (opp v)
  cancel:∀ v,cadd (Q v) (opp v)=0
lemma exists_fresh (c:VPlace D.K p->Chamber) (g:Levels) :
  ∃ F:S.Fresh e p,
   F.Q=(λv=>g.round (S.meter.eval ((c v).rename e))):=by
 have h (v):=S.meter.ch_eval ((c v).rename_range e)
 choose opp hop cancel using λv=>(h v).opp_round g
 exact ⟨⟨_,opp,g,λ _=>g.supports_round _,
  λv=>((h v).level_round g).mem,hop,cancel⟩,rfl⟩
variable {S e p}
namespace Fresh
variable (F:S.Fresh e p)
abbrev hist:=S.charges F.g F.Q
lemma simple (v):Simple (F.Q v):=(F.supports v).simple
lemma cheap (v):SimpleOn S.cheapLattice (F.Q v) :=
 ⟨F.simple _,λt=>S.cheap_level (F.level v t)⟩
lemma opp_cheap (v):SimpleOn S.cheapLattice (F.opp v) :=
 (F.opp_level v).mono λ _ hu=>S.cheap_level hu
lemma len_opp (v):len (F.Q v)+len (F.opp v)=0:=by
 rw [← len_cadd,F.cancel,len_zero]
lemma pay_opp {a} (ha:S.Silent e a) : -S.pay F.opp (indic a)=S.pay F.Q (indic a):=by
 unfold FinSum.pay
 symm;rw [eq_neg_iff_add_eq_zero, <- Finset.sum_add_distrib]
 refine Finset.sum_eq_zero λv _ => ?_
 rw [S.pair_silent_ind e ha (F.level v),S.pair_silent_ind e ha (F.opp_level v).mem,
  <- mul_add, <- add_mul,F.len_opp,zero_mul,mul_zero]
lemma undo {x} (hx:∀ t,S.Silent e (cut x t)) (v) :
  cadd (cadd x (F.Q v)) (F.opp v)=x:=by
 apply undo_cadd (F.cancel v)
 rw [S.pair_silent e hx (F.level v),S.pair_silent e hx (F.opp_level v).mem,
  <- mul_add,F.len_opp,mul_zero]
end Fresh
namespace Turn
variable {q:Nat.Primes} (T:S.Turn e p q) (F:S.Fresh e p)
lemma saturated {a} (ha:S.Silent e a) :
   S.gain F.Q T.hist a<=S.pay F.Q (indic a):=by
 rw [← F.pay_opp ha]
 by_cases h:p=q
 · subst q
   exact S.gain_le_rev T.supports (T.cheap rfl) F.cheap F.opp_cheap
    (λv=>F.undo (T.silent v).mem v) a
 · rw [S.gain_far h]
   exact S.gain_nil_le_rev F.cheap F.opp_cheap F.cancel a
def after (i:T.P.Index):S.tape.Hist :=
 (F.g.moves F.Q).instCut (λW=>(T.gr i W).val)
lemma persistent (W:S.states) :
   S.bid F.Q W+S.pay T.Q (indic W) ≤
    S.bid T.Q W+S.gain F.Q T.hist W:=by
 by_cases h:p=q
 · subst q
   rw [← S.bid_cadd T.supports (T.cheap rfl) F.cheap,
    funext (λv=>cadd_comm (T.Q v) (F.Q v))]
   exact S.le_bid_cadd F.cheap (T.cheap rfl) W
 · rw [S.gain_far h,FinSum.bid,FinSum.bid,add_right_comm]
   exact add_le_add (add_le_add le_rfl (S.le_gain T.simple [] W)) le_rfl
variable [PriceTheory]
lemma score_after_ge (i W) :
 T.score i F.hist (T.gr i W)<=T.score i (T.after F i) (T.gr i W):=add_le_add (S.rel_clamp F.supports (T.saturated F (T.silent_hi i))
 (T.P.lo_le_gr i W) (T.P.gr_le_hi i W)) le_rfl
variable {W:S.states}
lemma second_base (hW:S.Nice W) :
  S.bid T.Q W+S.gain F.Q T.hist W - pair T.P.upper (indic W) - F.g.hi*len W ≤
   ∑ i,T.score i (T.after F i) (T.gr i W):=by
 refine le_trans ?_ ((T.le_sum_score F.hist hW).trans
  (Finset.sum_le_sum λi _=>T.score_after_ge F i W))
 rw [S.bid_eq T.supports (S.adm W),add_right_comm,S.gain_eq F.supports _ (S.adm W)]
 rw [show len W=len W.val from rfl]
 exact le_of_eq (by unfold hist Fresh.hist;ring)
lemma second_lower (hW:S.Nice W) :
  S.bid F.Q W+S.pay T.Q (indic W) - pair T.P.upper (indic W) - F.g.hi*len W ≤
   ∑ i,T.score i (T.after F i) (T.gr i W) :=
 (sub_le_sub (sub_le_sub (T.persistent F W) le_rfl) le_rfl).trans (T.second_base F hW)
lemma second_joint (T:S.Turn e p p) (F:S.Fresh e p) (hW:S.Nice W) :
  S.bid (λv=>cadd (T.Q v) (F.Q v)) W - pair T.P.upper (indic W) - F.g.hi*len W ≤
   ∑ i,T.score i (T.after F i) (T.gr i W):=by
 rw [S.bid_cadd T.supports (T.cheap rfl) F.cheap]
 exact T.second_base F hW
end Turn
end Model
end RFS
namespace RFS.Model
open Conjectures.Bsd.SeedC03.HeckeWeil.AR OAI.NumberTheory.RankCircuits Ops Filter Topology
variable {D:Script} [TapeTheory] [FlagTheory.{1}]
 (S:Model D) (e:ℕ ↪ ℕ) (p:Nat.Primes) {q:Nat.Primes}
structure Spin (Q:VPlace D.K q->S.State) (H:S.states) where
 t:ℕ->S.Turn e p q
 approx:Tendsto (λn=>(t n).Q) atTop (𝓝 Q)
 mesh:Tendsto (λn=>(t n).P.mesh) atTop (𝓝 0)
 m:Bool->ℝ
 pos (i):0 < m i
 sel (i:Bool) (n:ℕ):Finset (t n).P.Index
 mass (i):Tendsto (λn => ∑ j∈sel i n,(t n).P.mass j ⊤) atTop (𝓝 (m i))
 factor:ℝ
 factor_pos:0<factor
 add (n:ℕ) (f:(t n).P.Index->ℝ) :
  factor * ∑ i, ∑ j∈sel i n,f j = ∑ j,f j
 split (a:S.states) :
  Tendsto (λn=>len H * ∑ j∈sel true n,(t n).P.mass j a)
   atTop (𝓝 (m true*len (H⊓a)))
variable {S e p} {Q:VPlace D.K q->S.State} {H:S.states}
private lemma mass_all (t:S.Turn e p q) : ∑ j,t.P.mass j ⊤ = 1 :=
 (t.P.sum_mass _).trans S.total_states
variable [PriceTheory]
private lemma tends_upper (t:ℕ->S.Turn e p q)
  (ha:Tendsto (λn=>(t n).Q) atTop (𝓝 Q))
  (hm:Tendsto (λn=>(t n).P.mesh) atTop (𝓝 0)) :
  Tendsto (λn=>(t n).P.upper) atTop (𝓝 (S.price Q)):=by
 have d (n):dist (S.price (t n).Q) (t n).P.upper<=(t n).P.mesh:=by
  simpa only [dist_comm (S.price _),S.rate_state,Real.sqrt_one,one_mul]
   using (t n).P.dist_upper
 exact (((S.continuous_price (t 0).active).tendsto Q).comp ha).congr_dist
  (squeeze_zero (λ _=>dist_nonneg) d hm)
private lemma group (t:ℕ->S.Turn e p q)
   (ha:Tendsto (λn=>(t n).Q) atTop (𝓝 Q))
   (hm:Tendsto (λn=>(t n).P.mesh) atTop (𝓝 0))
   (r:ℝ) (h:H=cut (S.price Q) r) :
   Nonempty (S.Spin e p Q H):=by
 by_cases deg:H = ⊥ \/ H = ⊤
 · refine ⟨⟨t,ha,hm,λ _=>1,λ _=>one_pos,λ _ _=>Finset.univ,
     λ _=>by simp only [mass_all];exact tendsto_const_nhds,
     1/2,by norm_num,λn f => ?_,λa => ?_⟩⟩
   · rw [Fintype.sum_bool];ring
   · simp_rw [Paving.sum_mass]
     rcases deg with bot|top
     · simp [bot]
     · simp [top,S.total_states]
 obtain ⟨j,hj⟩:=Paving.exists_boundary (λn=>(t n).P) (tends_upper t ha hm) r
 let s n:=(t n).P.tail (j n)
 have k (a:S.states) :
     Tendsto (λn => ∑ i∈s n,(t n).P.mass i a) atTop (𝓝 (len (H⊓a))):=by
   rw [h,inf_comm];simp only [s,Paving.mass_tail]
   exact (tendsto_const_nhds.inf_nhds hj).len
 refine ⟨⟨t,ha,hm,λi=>cond i (len H) (1 - len H), ?_,
   λi n=>cond i (s n) (s n)ᶜ, ?_,1,one_pos,
   λn f => ?_,λa=>(k a).const_mul (len H)⟩⟩
 · rintro (_|_)
   · exact sub_pos.mpr ((strictMono_len (lt_top_iff_ne_top.mpr (λh=>deg (.inr h)))).trans_eq
      S.total_states)
   · exact len_bot.symm.trans_lt (strictMono_len (bot_lt_iff_ne_bot.mpr (λh=>deg (.inl h))))
 · have top:=k ⊤
   rw [inf_top_eq] at top
   rintro (_|_)
   · simp only [Bool.cond_false]
     refine (tendsto_const_nhds.sub top).congr (λn => ?_)
     rw [sub_eq_iff_eq_add,add_comm,Finset.sum_add_sum_compl,mass_all]
   · exact top
 · rw [one_mul,Fintype.sum_bool,Bool.cond_true,Bool.cond_false,Finset.sum_add_sum_compl]
private lemma of_approx (hq:Unram D.K q)
   {x:ℕ->VPlace D.K q->S.State} (lim:Tendsto x atTop (𝓝 Q))
   (hs:∀ n v,SimpleOn (S.silent e) (x n v))
   (hc:∀ n,p=q -> ∀ v,SimpleOn S.cheapLattice (x n v))
   (r:ℝ) :
   Nonempty (S.Spin e p Q (cut (S.price Q) r)):=by
 choose t a b using λn =>
   S.exists_turn e p q hq (hs n) (hc n) (show 0<1/((n:ℝ)+1) by positivity)
 exact group t (by simpa only [a]) (squeeze_zero (λn=>(t n).P.grid.mesh_nonneg) b
   tendsto_one_div_add_atTop_nhds_zero_nat) r rfl
variable (S e)
lemma spin_main (hp:Unram D.K p) (d:VPlace D.K p->Chamber)
  (hd:∀ v,(d v).On (Set.range e)ᶜ) (r:ℝ) :
  Nonempty (S.Spin e p (S.meter.eval ∘ d) (cut (S.price (S.meter.eval ∘ d)) r)):=by
 have h n v:=(S.meter.ch_eval (hd v)).level_round (Levels.approx n)
 exact of_approx hp (x:=λn v=>(Levels.approx n).round (S.meter.eval (d v)))
  (tendsto_pi_nhds.mpr λ _=>Levels.tendsto_round_approx _)
  (λn v=>(h n v).mono (λ _ hu=>S.silent_level e hu))
  (λn _ v=>(h n v).mono (λ _ hu=>S.cheap_level hu)) r
lemma spin_auxiliary (hp:Unram D.K p) {M:Menu} {x:S.State}
  (hx:(S.site hp M).Term (Set.range e)ᶜ x) (r:ℝ) :
  Nonempty (S.Spin e p (q:=D.otherPrime p) (λ _=>x)
   (cut ((S.site hp M).aux x) r)):=by
 have h:=S.term_lives_silent e hp hx
 obtain ⟨y,hy,lim⟩:=mem_closure_iff_seq_limit.mp
  ((S.basis_silent e).mem_closure_simpleOn_iff.mpr h)
 exact of_approx (D.unram_otherPrime p) (x:=λn _=>y n)
  (tendsto_pi_nhds.mpr λ _=>lim) (λn _=>hy n)
  (λ _ h=>(D.otherPrime_ne p h.symm).elim) r
namespace Spin
variable {S e} (s:S.Spin e p Q H)
include s
omit [PriceTheory] in
lemma active:Unram D.K q:=(s.t 0).active
lemma tends_price :
  Tendsto (λn=>S.price (s.t n).Q) atTop (𝓝 (S.price Q)) :=
 ((S.continuous_price s.active).tendsto _).comp s.approx
lemma upper :
  Tendsto (λn=>(s.t n).P.upper) atTop (𝓝 (S.price Q)) :=
 tends_upper s.t s.approx s.mesh
omit [PriceTheory]
def wt (i:Bool):ℝ:=s.factor*s.m i
lemma wt_pos (i):0<s.wt i:=mul_pos s.factor_pos (s.pos i)
lemma combine {l:Filter ℕ} {f:(n:ℕ)->(s.t n).P.Index->ℝ}
  {z:Bool->ℝ}
  (h:∀ i,Tendsto (λn => ∑ j∈s.sel i n,f n j) l (𝓝 (s.m i*z i))) :
  Tendsto (λn => ∑ j,f n j) l (𝓝 (∑ i,s.wt i*z i)):=by
 simp_rw [wt,mul_assoc, <- Finset.mul_sum]
 exact ((tendsto_finsetSum _ (λi _=>h i)).const_mul s.factor).congr (λn=>s.add n _)
lemma sum_one : ∑ i,s.wt i=1:=by
 have l:=s.combine (f:=λn i=>(s.t n).P.mass i ⊤) (z:=λ _=>1)
  (l:=atTop) (λi=>by rw [mul_one];exact s.mass i)
 simp only [mass_all,mul_one] at l
 exact tendsto_nhds_unique l tendsto_const_nhds
end Spin
end RFS.Model
end OAI.NumberTheory
end
noncomputable section
namespace OAI.NumberTheory.RFS
namespace Model
open Conjectures.Bsd.SeedC03.HeckeWeil.AR OAI.NumberTheory.RankCircuits Ops
variable [TapeTheory] [FlagTheory.{1}] {D:Script}
def input (S:Model D) (e:ℕ ↪ ℕ) {p:Nat.Primes}
  (c:VPlace D.K p->Chamber):VPlace D.K p->S.State :=
 S.meter.eval ∘ readdr e c
lemma ch_input (S:Model D) (e:ℕ ↪ ℕ) {p:Nat.Primes}
  (c:VPlace D.K p->Chamber) (v) :
  S.meter.Ch (Set.range e) (S.input e c v) :=
 S.meter.ch_eval ((c v).rename_range e)
namespace Grading
variable {S:Model D} {e:ℕ ↪ ℕ} (f:S.Grading e)
variable {p:Nat.Primes}
def localY (R:VPlace D.K p->S.State) (i:Bool) :=
 (f.out i).price (f.G i ∘ R)
def Y (R:VPlace D.K p->S.State):f.X:=WProd.join (f.localY R)
lemma get_Y (R:VPlace D.K p->S.State) :
 WProd.get (f.Y R)=f.localY R:=WProd.get_join _
lemma rhs (R:VPlace D.K p->S.State) (x) :
  pair (f.Y R) (f.allG x) = ∑ i,f.wt i*pair (f.localY R i) (f.G i x):=by
 rw [WProd.pair_get]
 simp_rw [get_Y,get_allG]
 rfl
structure Stable (M:Menu) (l:S.State) (H:S.states):Prop where
 menu (i):M<=(f.out i).menu
 fees (b:Fee D) (hv:b.Valid M) :
  ∑ i,f.wt i*(f.out i).fee b<=S.fee b
 split (a):len (H⊓a)=len H*len (f.g true a)
 mask (i t):∃ b,IsCompl (f.g i (cut l t)) b/\(f.out i).Cheap b ∧
  ∀ ⦃u⦄, S.meter.Level (Set.range e) u →
   len (f.g i u⊓b)=len (f.g i u)*len b
variable [PriceTheory] (hp:Unram D.K p)
include hp
lemma continuous_Y:Continuous (f.Y (p:=p)) :=
 WProd.continuous_join.comp (continuous_pi λi =>
  ((f.out i).continuous_price hp).comp (continuous_pi λv =>
   (f.continuous_G i).comp (continuous_apply v)))
lemma len_Y (R:VPlace D.K p->S.State) :
    len (f.Y R)=len (S.price R):=by
  rw [WProd.len_get,f.get_Y,S.len_price hp]
  calc
    _ = ∑ i, ∑ v,v.weight*(f.wt i*len (f.G i (R v))):=by
      refine Finset.sum_congr rfl λi _ => ?_
      rw [localY,(f.out i).len_price hp,Finset.mul_sum]
      exact Finset.sum_congr rfl λ _ _=>mul_left_comm ..
    _=_:=by rw [Finset.sum_comm];simp_rw [← Finset.mul_sum,f.len_G]
lemma atom (M) (i) (c:VPlace D.K p->Chamber) :
  ((f.model i).site hp M).atom c=f.localY (S.input e c) i:=by
 change (f.out i).price _=(f.out i).price _
 exact congrArg _ (funext λv=>f.eval_model i (c v))
lemma len_localY_input (i) (c:VPlace D.K p->Chamber) :
  len (f.localY (S.input e c) i)=0:=by
 rw [localY,(f.out i).len_price hp]
 refine Finset.sum_eq_zero λv _=>mul_eq_zero_of_right _ ?_
 exact (congrArg len (f.eval_model i (c v))).symm.trans ((f.model i).meter.len_eval _)
namespace Stable
variable {f} {M:Menu} {l:S.State} {H:S.states} (h:f.Stable M l H)
include h
lemma pair_nonpos (c:VPlace D.K p->Chamber) :
    pair (f.Y (S.input e c)) (f.allG l)<=0:=by
  rw [f.rhs]
  refine Finset.sum_nonpos λi _=>mul_nonpos_of_nonneg_of_nonpos (f.pos i).le ?_
  have hy:=f.len_localY_input hp i c
  refine (Layered.pair_right _).le Layered.zero
    (by simp only [ind_top,pair_anchor,hy,mul_zero]) _ (λt => ?_)
  rw [f.cut_G]
  obtain ⟨b,k,kb,mix⟩:=h.mask i t
  have r:=pair_add_ind_le k (f.localY (S.input e c) i)
  rw [hy,pair_comm,pair_comm (ind b:(f.out i).State)] at r
  refine (le_add_of_nonneg_right ?_).trans r
  rw [localY]
  refine le_trans ?_ ((f.out i).support_cheap hp _ kb)
  apply le_of_eq
  calc
    0=len ((f.out i).price (f.G i ∘ S.input e c))*len (indic b):=by
      unfold localY at hy
      rw [hy,zero_mul]
    _=_:=by
      rw [(f.out i).len_price hp,Finset.sum_mul]
      refine Finset.sum_congr rfl λv _ => ?_
      rw [mul_assoc]
      refine congrArg _ (pair_eq_prod (f.out i).rate_state _ _ (λs => ?_)).symm
      rw [Function.comp_apply,f.cut_G,indic,pair_ind,len_ind]
      exact mix ((S.ch_input e c v).level s)
lemma upper (x) (c:VPlace D.K p->Chamber) :
    pair l x <= size l * √(∑ i,f.wt i*dist (f.G i x) (f.localY (S.input e c) i)^2):=by
  have d:=WProd.dist_sq_get (f.allG x) (f.Y (S.input e c))
  simp_rw [get_Y,get_allG] at d
  calc
    _<=pair (f.allG l) (f.allG x):=f.le_pair ..
    _<=pair (f.allG l) (f.allG x) - pair (f.allG l) (f.Y (S.input e c)) :=
      le_sub_iff_add_le.mpr (add_le_of_nonpos_right ((pair_comm ..).trans_le (h.pair_nonpos hp c)))
    _ <= size (f.allG l)*dist (f.allG x) (f.Y (S.input e c)) :=
      (le_abs_self _).trans (abs_pair_sub_right ..)
    _=_:=by
      rw [size_allG, <- Real.sqrt_sq dist_nonneg (x:=dist ..),d];rfl
omit hp [PriceTheory] in
lemma budget (b:Fee D) :
  ∑ i,f.wt i*(f.model i).budget M b<=S.budget M b:=by
 by_cases hv:b.Valid M
 · simp_rw [budget_valid _ hv];exact h.fees b hv
 · simp [budget_invalid _ hv]
omit hp [PriceTheory] in
lemma conditional (x) :
  pair (indic H) x=len H*len (f.G true x):=by
 have eqn (a:S.states):pair (indic H) (indic a)=len H*len (f.G true (indic a)):=by
  rw [G_indic,indic,indic,indic,pair_ind,len_ind]
  exact h.split _
 exact (Layered.pair_right (indic H)).eq
  ((Layered.len.comp_push (f.g_push true)).const_mul _) (eqn _) x (λ _=>eqn _)
omit hp [PriceTheory] in
def requested (i:Bool):Requested D M:=⟨f.model i,h.menu i⟩
def comp :
  Comparison (S.site hp M) (λi=>(f.model i).site hp M) l H where
 wt:=f.wt
 pos:=f.pos
 sum_one:=f.sum_one
 budget:=h.budget
 g:=f.G
 mono i:=(f.g_push i).push_mono
 zero i:=(f.g_push i).push_zero
 g_shift i:=(f.g_push i).push_shift
 g_dil i x a:=(f.g_push i).push_dil a x
 g_len:=f.len_G
 g_size:=f.size_G
 conditional:=h.conditional
 upper x c:=by
  simp_rw [f.atom]
  exact h.upper hp x c
lemma surplus (c) :
  (h.comp hp).surplus e c =
   pair (f.Y (S.input e c)) (f.allG (S.price (S.input e c))) -
    size (S.price (S.input e c))^2:=by
 simp only [Comparison.surplus,f.atom,f.rhs]
 rfl
end Stable
end Grading
end OAI.NumberTheory.RFS.Model
end
noncomputable section
namespace OAI.NumberTheory.RFS
namespace Model
open Conjectures.Bsd.SeedC03.HeckeWeil.AR OAI.NumberTheory.RankCircuits Ops Filter Topology
variable [TapeTheory] [FlagTheory.{1}] {D:Script}
 {S:Model D} {e:ℕ ↪ ℕ}
 {p q:Nat.Primes}
def joint (S:Model D) (Q R:VPlace D.K p->S.State):S.State :=
 S.price (λv=>cadd (Q v) (R v))
namespace Grading
variable (f:S.Grading e)
def MixedTest (p:Nat.Primes) (Q:VPlace D.K q->S.State):Prop :=
 ∀ (F:S.Fresh e p) (t:ℝ),
  let a:=ind (cut (S.price F.Q) t)
  pair (S.price F.Q) a+S.pay Q a ≤
   pair (f.Y F.Q) (f.allG a)+pair (S.price Q) a
def JointTest (Q:VPlace D.K p->S.State):Prop :=
 ∀ (F:S.Fresh e p) (t:ℝ),
  let a:=ind (cut (S.joint Q F.Q) t)
  pair (S.joint Q F.Q) a ≤
   pair (f.Y F.Q) (f.allG a)+pair (S.price Q) a
private lemma allG_top:f.allG (ind ⊤)=ind ⊤ := by
 unfold allG pushF
 rw [f.grade.toPush.push_ind,f.grade.top]
variable {f}
private lemma of_fresh (c:VPlace D.K p->Chamber)
    {motive:(VPlace D.K p->S.State)->Prop} (hc:IsClosed {x | motive x})
    (h:∀ F:S.Fresh e p,motive F.Q) :
    motive (S.input e c):=by
  let r (n:ℕ) (v):=(Levels.approx n).round (S.input e c v)
  have lim:Tendsto r atTop (𝓝 (S.input e c)) :=
    tendsto_pi_nhds.mpr λ _=>Levels.tendsto_round_approx _
  refine hc.mem_of_tendsto lim (.of_forall λn => ?_)
  obtain ⟨F,hF⟩:=S.exists_fresh e p c (Levels.approx n)
  exact (show F.Q=r n from hF) ▸ h F
variable [PriceTheory] (hp:Unram D.K p)
include hp
lemma MixedTest.lower (hq:Unram D.K q) {Q:VPlace D.K q->S.State}
  (h:f.MixedTest p Q) (c:VPlace D.K p->Chamber) :
  let R:=S.input e c
  size (S.price R)^2+S.pay Q (S.price R) ≤
   pair (f.Y R) (f.allG (S.price R))+pair (S.price Q) (S.price R):=by
 dsimp only
 have cp:=S.continuous_price hp
 have cy:=f.continuous_Y hp
 have ca:=f.continuous_allG
 have cpay:Continuous (S.pay Q):=continuous_finsetSum _ λv _ =>
  continuous_const.mul (continuous_const.pair continuous_id)
 refine of_fresh c (motive:=λR=>size (S.price R)^2+S.pay Q (S.price R) ≤
  pair (f.Y R) (f.allG (S.price R))+pair (S.price Q) (S.price R))
  (isClosed_le ((cp.size.pow 2).add (cpay.comp cp))
   ((cy.pair (ca.comp cp)).add (continuous_const.pair cp))) (λF => ?_)
 rw [← pair_self]
 have lp:Layered (S.pay Q) :=
  Layered.sum λ _ _=>(Layered.pair_right _).const_mul _
 have ly:Layered (λx=>pair (f.Y F.Q) (f.allG x)) :=
  (Layered.pair_right _).comp_push f.grade.toPush
 refine ((Layered.pair_right _).add lp).le (ly.add (Layered.pair_right _)) ?_
  (S.price F.Q) (h F)
 rw [f.allG_top]
 simp only [FinSum.pay,ind_top,pair_anchor,one_mul,f.len_Y hp,S.len_price hq]
lemma JointTest.lower {Q:VPlace D.K p->S.State} (h:f.JointTest Q)
  (c:VPlace D.K p->Chamber) :
  let R:=S.input e c
  let z:=S.joint Q R
  size z^2<=pair (f.Y R) (f.allG z)+pair (S.price Q) z:=by
 dsimp only
 have cp:=S.continuous_price hp
 have cj:Continuous (S.joint Q) :=
  cp.comp (continuous_pi λv=>continuous_const.cadd (continuous_apply v))
 have cy:=f.continuous_Y hp
 have ca:=f.continuous_allG
 refine of_fresh c (motive:=λR=>size (S.joint Q R)^2 ≤
  pair (f.Y R) (f.allG (S.joint Q R))+pair (S.price Q) (S.joint Q R))
  (isClosed_le (cj.size.pow 2)
   ((cy.pair (ca.comp cj)).add (continuous_const.pair cj))) (λF => ?_)
 rw [← pair_self]
 have ly:Layered (λx=>pair (f.Y F.Q) (f.allG x)) :=
  (Layered.pair_right _).comp_push f.grade.toPush
 refine (Layered.pair_right _).le (ly.add (Layered.pair_right _))
  ?_ (S.joint Q F.Q) (h F)
 rw [f.allG_top]
 simp only [ind_top,pair_anchor,one_mul,joint,f.len_Y hp,S.len_price hp,
  len_cadd,mul_add,Finset.sum_add_distrib]
 exact add_comm ..
variable {M:Menu} {H:S.states}
lemma Stable.energy {Q:VPlace D.K p->S.State}
    (k:f.Stable M (S.price Q) H) (h:f.JointTest Q) (c:VPlace D.K p->Chamber) :
    size (S.joint Q (S.input e c))^2 ≤
      size (f.Y (S.input e c))^2+size (S.price Q)^2:=by
  let R:=S.input e c
  let z:=S.joint Q R
  let l:=S.price Q
  let y:=f.Y R
  let a:=cadd y (f.allG l)
  have lo:size z^2<=pair a (f.allG z) :=
    (h.lower hp c).trans ((add_le_add le_rfl (f.le_pair l z)).trans (pair_cadd ..))
  calc
    size z^2 <= size a^2:=by
      have d:=dist_sq_eq a (f.allG z)
      rw [f.size_allG] at d
      linarith [sq_nonneg (dist a (f.allG z))]
    _ <= size y^2+size l^2:=by
      rw [show a=cadd y (f.allG l) from rfl,size_sq_cadd,f.size_allG]
      exact add_le_of_nonpos_right
        (mul_nonpos_of_nonneg_of_nonpos (by norm_num) (k.pair_nonpos hp c))
lemma Stable.surplus_lower (hq:Unram D.K q) {Q:VPlace D.K q->S.State}
  (k:f.Stable M (S.price Q) H) (h:f.MixedTest p Q)
  (c:VPlace D.K p->Chamber) :
  S.pay Q (S.price (S.input e c)) - pair (S.price Q) (S.price (S.input e c)) ≤
   (k.comp hp).surplus e c:=by
 rw [k.surplus]
 linarith [h.lower hp hq c]
lemma Stable.auxiliary (hq:Unram D.K q) {x:S.State}
  (k:f.Stable M (S.price (p:=q) λ _=>x) H)
  (h:f.MixedTest p (q:=q) (λ _=>x)) :
  (k.comp hp).Auxiliary e x where
 lower c:=by
  have lo:=k.surplus_lower hp hq h c
  rw [FinSum.pay, <- Finset.sum_mul,VPlace.sum_weight,one_mul] at lo
  exact lo
lemma Stable.main {d:VPlace D.K p->Chamber}
  (hd:∀ v,(d v).On (Set.range e)ᶜ)
  (k:f.Stable M (S.price (S.meter.eval ∘ d)) H)
  (h:f.MixedTest p (S.meter.eval ∘ d))
  (j:f.JointTest (S.meter.eval ∘ d)) :
  (k.comp hp).Main e d where
 lower c:=by
  rw [← zero_sub]
  refine le_trans (sub_le_sub ?_ le_rfl) (k.surplus_lower hp hp h c)
  refine Finset.sum_nonneg λv _=>mul_nonneg v.weight_pos.le ?_
  rw [pair_comm]
  refine le_trans (Finset.sum_nonneg ?_) (S.support_lives hp _ (S.cheap_eval (d v)))
  exact λu _=>mul_nonneg u.weight_pos.le
   (S.meter.pair_eval_disjoint ((c u).rename_range e) (hd v) disjoint_compl_right).ge
 energy c:=by
  let Q:=S.meter.eval ∘ d
  let R:=S.input e c
  have lo:=k.energy hp j c
  rw [WProd.size_sq_get (f.Y _),f.get_Y] at lo
  simp_rw [f.atom]
  change size (S.price (λv=>cadd (R v) (Q v)))^2<=_
  rw [funext λv=>cadd_comm (R v) (Q v)]
  exact lo
end Grading
end OAI.NumberTheory.RFS.Model
end
noncomputable section
namespace OAI.NumberTheory.RFS
open Conjectures.Bsd.SeedC03.HeckeWeil.AR Ops OAI.NumberTheory.RankCircuits Filter Topology Pack
lemma Gate.zpa (e:ℕ ↪ ℕ):Function.Injective (rename e):=by
 intro g h eqn
 apply Gate.ext;intro x;funext i
 obtain ⟨w,rfl⟩:=e.injective.surjective_comp_right x
 rw [← Gate.rename_eval, <- Gate.rename_eval,eqn]
lemma Gate.zpb (e:ℕ ↪ ℕ) (g:Gate) :
  (Gate.rename e g).On (Set.range e):=by
 obtain ⟨I,h⟩:=g.finite
 change g.On I at h
 exact (h.rename e).mono (Set.image_subset_range ..)
lemma Pack.ultra_le:ultra<=atTop:=by
 rw [← Nat.cofinite_eq_atTop];exact hyperfilter_le_cofinite
namespace Model
variable {D:Script} [TapeTheory] [FlagTheory.{1}]
 {S:Model D} {e:ℕ ↪ ℕ} {p q:Nat.Primes}
lemma Silent.motion {a} (ha:S.Silent e a) (g) :
  S.motion (Gate.rename e g) a=a:=by
 rw [← S.action];exact ha.fixed _ (Gate.zpb e g)
lemma Silent.stable {a} (ha:S.Silent e a) (g) :
  S.tape.Stable (Op.gate (Gate.rename e g)) a :=
 (ha.motion g).le
namespace Turn
variable (T:S.Turn e p q)
lemma stores:S.Stored T.hist:=S.stored_charges _ _ T.active
lemma qHR (P) (h:∀ a,S.Silent e a->P a.val):T.hist.On P :=
 (S.on_charges ..).mpr λv _=>h _ ((T.silent v).mem _)
lemma valid:S.Valid T.hist :=
 ⟨T.stores.active,T.qHR _ λ _ h=>h.nice.toFine⟩
variable [PriceTheory]
def bin (j:T.P.Index):S.Bin where
 H:=T.hist
 lo:=T.lo j
 hi:=T.hi j
 a:=T.delay j
 δ:=T.P.mesh
 valid:=T.valid
 fine_lo:=(T.silent_lo j).nice.toFine
 fine_hi:=(T.silent_hi j).nice.toFine
 le:=T.P.lo_le_hi j
 a_nonneg:=T.delay_nonneg j
 δ_nonneg:=T.P.grid.mesh_nonneg
 opt_lo:=T.opt_lo j
 opt_hi:=T.opt_hi j
 sp:=T.stores.inv
 sp_lo:=S.inv _
 sp_hi:=S.inv _
lemma respects (j):(T.bin j).Respects (Gate.rename e) where
 inj:=Gate.zpa e
 stable g:=T.qHR _ λ _ h=>h.stable g
 stable_lo g:=(T.silent_lo j).stable g
 stable_hi g:=(T.silent_hi j).stable g
lemma qiO (j):(T.bin j).mass=T.P.mass j ⊤ := by
 rw [Paving.mass,T.P.gr_top];rfl
lemma credits_le (f) : ∑ j,(T.bin j).credit f<=S.fee f:=by
 have h:=T.P.sum_through (λa:S.states=>S.phi T.hist f a)
 refine h.trans_le ?_
 change S.phi _ _ ⊤ - S.phi _ _ ⊥ <= _
 rw [S.phi_bot,sub_zero]
 exact T.valid.phi_top T.stores.inv f
end Turn
namespace Spin
variable [PriceTheory]
 {Q:VPlace D.K q->S.State} {H:S.states}
 (s:S.Spin e p Q H) (i:Bool)
def pack:Pack D where
 S _:=S.toFinSum
 J n:=s.sel i n
 bin n j:=(s.t n).bin j
 e:=Gate.rename e
 respects n j:=(s.t n).respects j
 m:=s.m i
 pos:=s.pos i
 mass:=((s.mass i).mono_left ultra_le).congr λn=>by
  simp_rw [Turn.qiO];exact ((s.sel i n).sum_coe_sort _).symm
 mesh ε he:=((s.mesh.mono_left ultra_le).eventually (ge_mem_nhds he)).mono λ _ h _=>h
lemma zFf (n) (f:(s.t n).P.Index->ℝ) :
  ∑ j:(s.pack i).J n,f j.val = ∑ j∈s.sel i n,f j :=
 (s.sel i n).sum_coe_sort f
lemma qqC (f n):(s.pack i).credits f n =
  ∑ j∈s.sel i n,((s.t n).bin j).credit f :=
 s.zFf i n (λj=>((s.t n).bin j).credit f)
lemma fits {M} (h:M<=S.menu):(s.pack i).Fits M where
 sub _:=h
 bound b:=⟨S.fee _, .of_forall λn=>by
  rw [qqC]
  refine le_trans ?_ ((s.t n).credits_le _)
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
   λ _ _ _=>FinSum.Bin.credit_nonneg ..⟩
structure Duo (M:Menu) where
 out:Bool->FinSum D
 menu (i:Bool):(out i).menu=M
 r (i:Bool):(s.pack i).Transfer (out i)
lemma duo [RebuildTheory] {M} (h:M<=S.menu):Nonempty (s.Duo M):=by
 choose out menu r using λi=>RebuildTheory.rebuild _ (s.fits i h)
 exact ⟨⟨out,menu,λi=>(r i).some⟩⟩
namespace Duo
variable {s} {M:Menu} (d:s.Duo M)
lemma fees (f:Fee D) (h:f.Valid M) :
  ∑ i,s.wt i*(d.out i).fee f<=S.fee f:=by
 have k (ε:ℝ) (he:0<ε) :
   ∑ i,s.wt i*(d.out i).fee f<=S.fee f+s.factor*(ε+ε):=by
  obtain ⟨n,hn⟩:=(eventually_all.mpr λi =>
   (d.r i).fee (f:=f) (by rwa [d.menu]) ε he).exists
  simp_rw [wt,mul_assoc, <- Finset.mul_sum]
  refine le_trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum λi _=>hn i) s.factor_pos.le) ?_
  simp_rw [qqC]
  rw [Finset.sum_add_distrib,mul_add,s.add,Fintype.sum_bool]
  exact add_le_add ((s.t n).credits_le f) le_rfl
 have h0:Tendsto (λε=>ε) (𝓝[>] (0:ℝ)) (𝓝 0):=tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
 simpa using ge_of_tendsto (tendsto_const_nhds.add ((h0.add h0).const_mul _))
  (eventually_nhdsWithin_of_forall k)
end Duo
end Spin
end Model
end RFS
namespace RFS.Area
open OAI.NumberTheory.RankCircuits Conjectures.Bsd.SeedC03.HeckeWeil.AR Filter Topology
variable {D:Script} {S:Square D} [TapeTheory]
namespace Trial
open Stage.Obj
variable (T:Trial S) {t u x:ℝ}
lemma zBb (ht:T.B.cost<=t) :
  len (T.solutions t)=t+T.rebate :=
 (S.tape.len_sol T.B ht).trans (add_comm ..)
lemma zOV (ht:t<=T.mu):len (T.zeroes t)=0:=by
 have h:=T.zeroes_le_ker t
 rw [Hom.ker_eq_bot.mpr (S.inj T.test ht)] at h
 rw [le_bot_iff.mp h,Cut.len_bot]
lemma zOU (ht:T.B.cost<=t) :
   len (T.zeroes (t+T.mu))=t+T.rebate:=by
 have h:len ((S.ev T.test (t+T.mu)).map (T.solutions (t+T.mu))) +
     len (T.zeroes (t+T.mu))=len (T.solutions (t+T.mu)):=Hom.rank ..
 have hp:0<=T.mu:=T.test.val.width_pos.le
 rw [T.zBb (by linarith),ev_sol_top T.B T.test
     (by rw [add_comm t];gcongr),
     show len (⊤ : (S.slot T.test).obj.Cut)=T.mu from S.slot_vol _] at h
 linarith
lemma zBa (ht:0<=t) :
   T.Book t x↔x<=len (T.solutions t):=by
 refine path_iff (b:=λs=>len (T.solutions s)) T.close ?_ T.step ?_ ?_ ht
 · rw [S.zero_len_V le_rfl]
   exact T.start _
 · intro u v _ huv
   have h:=S.tape.len_support T.sigma_module T.sigma_prefix v u
   have k:S.tape.span T.solutions v<=T.bank v:=le_sup_left
   linarith only [h,mul_le_mul_of_nonneg_left (len_mono k) (sub_nonneg.mpr huv)]
 · filter_upwards [eventually_ge_atTop T.B.cost,T.cap] with s hs hc
   rw [T.zBb hs]
   exact hc
lemma zOT (ht:0<=t) :
   T.Book t x↔x<=len (T.zeroes (t+T.mu)):=by
 refine path_iff (b:=λs=>len (T.zeroes (s+T.mu))) T.close ?_ T.step ?_ ?_ ht
 · rw [zero_add,T.zOV le_rfl]
   exact T.start _
 · intro u v _ huv
   have h:=S.tape.len_support T.zeroes_module T.zeroes_prefix (v+T.mu) (u+T.mu)
   have k:S.tape.span T.zeroes (v+T.mu)<=T.bank v:=le_sup_right
   linarith only [h,mul_le_mul_of_nonneg_left (len_mono k) (sub_nonneg.mpr huv)]
 · filter_upwards [eventually_ge_atTop T.B.cost,T.cap] with s hs hc
   rw [T.zOU hs]
   exact hc
lemma translate (t):len (T.zeroes (t+T.mu))=len (T.solutions t):=by
  rcases le_total 0 t with h | h
  · apply le_antisymm
    · rw [← T.zBa h,T.zOT h]
    · rw [← T.zOT h,T.zBa h]
  · rw [T.zOV (by linarith),S.zero_len_V h]
lemma slope (ht:0<=t) (hu:t<=u) :
  len (T.solutions t)+(u-t)*len (T.bank t)<=len (T.solutions u):=by
 rw [← T.zBa (ht.trans hu)]
 exact T.step ht ((T.zBa ht).mpr le_rfl) hu le_rfl
lemma qQ9 (ht:0<=t):len (T.bank t)<=len (S.tape.hn T.B t):=by
 refine ge_of_tendsto ((S.tape.span_tendsto T.B t).len) ?_
 filter_upwards [self_mem_nhdsWithin] with u (hu:t<u)
 have h:=S.tape.len_support T.sigma_module T.sigma_prefix u t
 change len (T.bank t)<=len (S.tape.span T.solutions u)
 apply le_of_mul_le_mul_left _ (sub_pos.mpr hu)
 linarith only [h,T.slope ht hu.le]
lemma zBS (ht:0<=t) :
  S.tape.span T.zeroes (t+T.mu)<=S.tape.hn T.B t:=by
 rw [← sup_eq_left]
 symm
 apply eq_of_len_eq le_sup_left
 refine le_antisymm (len_mono le_sup_left) (ge_of_tendsto (S.tape.hn_right T.B t).len ?_)
 filter_upwards [self_mem_nhdsWithin] with u (hu:t<u)
 refine le_trans (len_mono (sup_le_sup ?_ ?_)) (T.qQ9 (ht.trans hu.le))
 · exact (S.tape.opt_span T.B u).hn_le hu
 · exact S.tape.span_mono T.zeroes_module (by gcongr)
lemma qMZ (hu:t<u) :
  len (S.tape.hn T.B t)<=len (S.tape.span T.zeroes (u+T.mu)):=by
 have opt:=S.tape.opt_hn T.B t
 have h:=S.tape.len_support T.zeroes_module T.zeroes_prefix (u+T.mu) (t+T.mu)
 rw [T.translate,T.translate] at h
 unfold solutions at h
 apply le_of_mul_le_mul_left _ (sub_pos.mpr hu)
 linarith only [h,opt.eq,S.tape.le_len_sol T.B opt.small u]
end Trial
end OAI.NumberTheory.RFS.Area
end
namespace OAI.NumberTheory.RFS
open Conjectures.Bsd.SeedC03.HeckeWeil.AR OAI.NumberTheory.RankCircuits
variable [TapeTheory] [FlagTheory.{1}] [BasicPriceTheory]
variable {D:Script} {S:FinSum D} {p:Nat.Primes}
lemma facts (R:S.Dose p) (s:S.menu):R.Facts s where
 ev_le h w:=h.ev_sat ..
 reaches h:=(R.valid.ev_sec_opt (R.valid.fine_hn _) (S.tape.opt_hn _ _) s h).ge
 eval w:=R.valid.ready.integral_sol s w
 gate w _ h:=R.valid.current.integral_vert s (Op.good_gate _) h.gate_on_hist (D.wc_gate _ le_rfl)
 unit {q} hne d w w' v :=
  let A:=R.valid.current.plate s
  ⟨_,A.sync (D.rat_lift (D.rat_pow q d)) w w' ⟨p,v⟩,A.pow_other ⟨p,v⟩ hne d⟩
 top w:=by rw [← R.deg_top];exact R.valid.current.mass_charged s w
namespace Cross.Run
lemma ready {R:S.Dose p} {s q d} (r:Run R s q d) {M} (h:S.Mask s M) :
  r.Ready M:=by
 have hm j:S.Mask s (r.slide M j):=by
  rw [r.slide_eq]
  exact h.sup (.view (r.fine_refCut j))
 exact ⟨λj=>(hm j).cal,λj=>(hm j).good⟩
end Cross.Run
end OAI.NumberTheory.RFS
noncomputable section
namespace OAI.NumberTheory.RFS
open OAI.NumberTheory.RankCircuits Conjectures.Bsd.SeedC03.HeckeWeil.AR Filter Topology Stage.Obj WC
open OAI.NumberTheory.RankCircuits.Square (Stamp)
variable {D:Script} [TapeTheory]
namespace FinSum.Bin
variable {S:FinSum D} (b:S.Bin)
lemma res_ev {s t:S.menu} (k:t.val.Thin s.val) (w) :
  (b.res s t).comp (b.ev s w)=b.ev t w:=by
 rw [b.ev_patch,b.ev_patch,res,patch,
  Hom.comp_patch (b.res_vLo k).le (b.res_vHi k).le (b.ev_denom ..) (b.ev_numer ..),
  S.res_ev k]
namespace Respects
variable {b} {e:Gate →* Gate} (h:b.Respects e) {f:D.R} {v w:ℝ}
include h
lemma zo9 (hw:v+f.cost D.n<=w) :
 v+(Op.rename e f).cost D.n<=w:=by rwa [Op.cost_rename h.inj]
lemma desc (hf:f.Good D.n) (hw:v+f.cost D.n<=w) :
   b.Descent (Op.rename e f) v w :=
 ⟨S.tape.map_sec_le (hf.rename h.inj) (h.stable_rename hf.rat)
    (b.shift_cost (h.zo9 hw)) (h.stable_rename_lo hf.rat),
  S.tape.map_sec_le (hf.rename h.inj) (h.stable_rename hf.rat)
    (b.shift_cost (h.zo9 hw)) (h.stable_rename_hi hf.rat)⟩
lemma ev_send (s) (hf:f.Good D.n) (hw:v+f.cost D.n<=w) :
  (b.ev s w).comp (b.send (Op.rename e f) v w) =
   ((h.slot s).vert f).comp (b.ev s v):=by
 rw [b.ev_patch,b.ev_patch,send,
   Hom.comp_patch (b.ev_denom s w) (b.ev_numer s w)
    (h.desc hf hw).denom (h.desc hf hw).numer,
   S.ev_send s (hf.rename h.inj) (b.shift_cost (h.zo9 hw))]
 exact (Hom.comp_patch (h.stable_vLo_vert s hf.rat) (h.stable_vHi_vert s hf.rat)
  (b.ev_denom s v) (b.ev_numer s v)).symm
abbrev rack:Rack h where
 V:=b.stock
 neutral:=b.semistable_stock
 ev:=b.ev
 integral_ev:=b.integral_ev
 surj:=b.surj
 inj:=b.inj
 send T:=b.send (Op.rename e T)
 integral_send hf _ _ hw:=(h.desc hf hw).integral (hf.rename h.inj) (h.zo9 hw)
 ev_send s _ hf _ _ hw:=h.ev_send s hf hw
 radix q d w w' hd hw hw':=by
  rw [Op.rename_one,Op.rename_pure e (D.scalar_pow q d).pure]
  exact b.radix q hd hw hw'
 res_ev:=b.res_ev
end Respects
end FinSum.Bin
end RFS
namespace RFS.Model.Spin
open Conjectures.Bsd.SeedC03.HeckeWeil.AR Ops OAI.NumberTheory.RankCircuits Filter Topology Pack
variable {D:Script} [TapeTheory] [FlagTheory.{1}]
 {S:Model D} {e:ℕ ↪ ℕ} {p q:Nat.Primes}
variable [PriceTheory]
 {Q:VPlace D.K q->S.State} {H:S.states}
 (s:S.Spin e p Q H)
section
variable (i:Bool)
omit [PriceTheory] in
abbrev Family:=∀ n,(s.t n).P.Index->S.states
def restrict (X:s.Family):(s.pack i).Cuts :=
 λk=>(X k.1 k.2.val).val
structure Inside (X:s.Family):Prop where
 lo (n j):(s.t n).lo j<=X n j
 hi (n j):X n j<=(s.t n).hi j
lemma Inside.good {s:S.Spin e p Q H} {X} (h:s.Inside X):(s.pack i).Good (s.restrict i X) :=
 λ _=>⟨h.lo _ _,h.hi _ _,S.good _⟩
omit [PriceTheory]
lemma Inside.inf {s:S.Spin e p Q H} {X Y} (h:s.Inside X) (k:s.Inside Y) :
  s.Inside (X⊓Y) where
 lo _ _:=le_inf (h.lo ..) (k.lo ..)
 hi _ _:=inf_le_of_left_le (h.hi ..)
def value (X:s.Family) (n) := ∑ j,(s.t n).score j [] (X n j)
structure Lower (X:s.Family) (b:ℝ):Prop extends s.Inside X where
 nice (n j):S.Nice (X n j)
 bound:∃ A,Tendsto A atTop (𝓝 b) /\ ∀ n,A n <= s.value X n
end
namespace Lower
variable {s} {X:s.Family} {b:ℝ} (h:s.Lower X b) (i:Bool)
include h
private lemma compare (n) :
  (s.pack i).score [] (s.restrict i X) n∈Set.Icc (s.value X n) 0:=by
 have np j:=(s.t n).score_nonpos j (h.nice n j)
 have eqn:(s.pack i).score [] (s.restrict i X) n=_ :=
  s.zFf i n (λj=>(s.t n).score j [] (X n j))
 rw [eqn]
 refine ⟨?_,Finset.sum_nonpos (λj _=>np j)⟩
 unfold value
 rw [← Finset.sum_add_sum_compl (s.sel i n)]
 exact add_le_of_nonpos_right (Finset.sum_nonpos λj _=>np j)
lemma bounded:(s.pack i).Bounded (s.restrict i X) where
 fine _:=⟨h.lo .., h.hi .., (h.nice ..).toFine⟩
 bound:=by
  obtain ⟨A,t,le⟩:=h.bound
  obtain ⟨c,hc⟩:=exists_lt b
  exact ⟨c,((t.mono_left ultra_le).eventually (le_mem_nhds hc)).mono
   λn hn=>(show c<=A n from hn).trans ((le n).trans (h.compare i n).1)⟩
end Lower
namespace Duo
variable {s} {M:Menu} (d:s.Duo M) (i:Bool)
variable {X Y:s.Family}
def lift (X:s.Family):=(d.r i).lift (s.restrict i X)
lemma lift_lo:d.lift i (λn=>(s.t n).lo) = ⊥ := (d.r i).lift_lo
lemma lift_hi:d.lift i (λn=>(s.t n).hi) = ⊤ := (d.r i).lift_hi
lemma lift_inf (h:s.Inside X) (k:s.Inside Y) :
  d.lift i (X⊓Y)=d.lift i X⊓d.lift i Y :=
 (d.r i).lift_inf (h.good i) (k.good i)
lemma lift_sup (h:s.Inside X) (k:s.Inside Y) :
  d.lift i (X⊔Y)=d.lift i X⊔d.lift i Y :=
 (d.r i).lift_sup (h.good i) (k.good i)
lemma lift_motion (h:s.Inside X) (g:Gate) :
  d.lift i (λn j=>S.motion (Gate.rename e g) (X n j)) =
   (d.out i).tape.motion g (d.lift i X) :=
 (d.r i).lift_motion (h.good i) g
lemma nice_lift {b} (h:s.Lower X b):(d.out i).Nice (d.lift i X) :=
 (d.r i).nice_lift (h.bounded i) (λ _=>S.inv _)
lemma cheap_lift (h:s.Lower X 0):(d.out i).tape.Cheap (d.lift i X):=by
 obtain ⟨A,t,le⟩:=h.bound
 exact (d.r i).cheap_lift (h.bounded i)
  (tendsto_of_tendsto_of_tendsto_of_le_of_le (t.mono_left ultra_le)
   tendsto_const_nhds (λn=>(le n).trans (h.compare i n).1)
   (λn=>(h.compare i n).2))
lemma len_lift (h:s.Inside X) :
  Tendsto (λn => ∑ j∈s.sel i n,(len (X n j) - len ((s.t n).lo j)))
   ultra (𝓝 (s.m i*len (d.lift i X))) :=
 ((d.r i).len_lift (h.good i)).congr λn =>
  s.zFf i n (λj=>len (X n j) - len ((s.t n).lo j))
lemma qEr (h:s.Inside X) (k:s.Inside Y) :
  Tendsto (λn => ∑ j∈s.sel i n,gap (X n j) (Y n j))
   ultra (𝓝 (s.m i*gap (d.lift i X) (d.lift i Y))):=by
 rw [gap_eq, <- d.lift_inf i h k,mul_sub]
 refine ((d.len_lift i h).sub (d.len_lift i (h.inf k))).congr λn => ?_
 rw [← Finset.sum_sub_distrib]
 exact Finset.sum_congr rfl λj _=>by rw [sub_sub_sub_cancel_right,gap_eq];rfl
end Duo
end Model.Spin
namespace Area
open OAI.NumberTheory.RankCircuits Conjectures.Bsd.SeedC03.HeckeWeil.AR Filter Topology
variable {D:Script} {S:Square D} [TapeTheory]
namespace Trial
open Stage.Obj
variable (T:Trial S) {t u v:ℝ}
abbrev leader (t):=S.tape.hn T.B t
lemma qpQ (ht:0<=t) (v:ℝ) :
  S.gen T.zeroes (t+T.mu) v ≤
   S.tape.sec T.B (T.leader t) v⊓(S.ev T.test v).ker:=by
 have h:=T.zeroes_module.gen_le (t+T.mu) v
 have k:=S.tape.le_sat_of_small (S.module_gen _ _) (S.tape.small_hn T.B t)
  (T.zBS ht)
 exact le_inf (le_inf (h.trans (T.zeroes_le_sol v)) (k v))
  (h.trans (T.zeroes_le_ker v))
lemma zvk (ht:0<=t) (hu:t<u) (hv:u+T.mu<=v) :
  len ((S.ev T.test v).map (S.tape.sec T.B (T.leader t) v)) ≤
   (v-u)*len (T.leader u) - (v-(u+T.mu))*len (T.leader t):=by
 have le:T.leader t<=T.leader u:=S.tape.hn_mono T.B hu.le
 apply le_trans (len_mono ((S.ev T.test v).map_mono (S.tape.sec_mono T.B le v)))
 have uv:u<=v:=(le_add_of_nonneg_right T.test.val.width_pos.le).trans hv
 have opt:=S.tape.opt_hn T.B u
 have k:=len_mono (T.qpQ (ht.trans hu.le) v)
 rw [S.tape.len_gen T.zeroes_module T.zeroes_prefix hv,T.translate] at k
 rw [Hom.len_map,gap,opt.len_sec uv]
 unfold leader solutions at *
 linarith only [k,opt.eq,mul_le_mul_of_nonneg_left (T.qMZ hu) (sub_nonneg.mpr hv)]
lemma zvl (ht:0<=t) (hv:t+T.mu<v) :
  len ((S.ev T.test v).map (S.tape.sec T.B (T.leader t) v))<=T.mu*len (T.leader t):=by
 have i:Tendsto id (𝓝[>] t) (𝓝 t):=tendsto_id'.mpr nhdsWithin_le_nhds
 rw [show T.mu*len (T.leader t) =
  (v-t)*len (T.leader t) - (v-(t+T.mu))*len (T.leader t) by ring]
 refine ge_of_tendsto (((i.const_sub v).mul (S.tape.hn_right T.B t).len).sub
  (((i.add_const T.mu).const_sub v).mul_const (len (T.leader t)))) ?_
 filter_upwards [self_mem_nhdsWithin,(i.add_const T.mu).eventually (ge_mem_nhds hv)]
  with u hu hv' using T.zvk ht hu hv'
end Trial
end OAI.NumberTheory.RFS.Area
end
noncomputable section
open OAI.NumberTheory.RankCircuits renaming NSA.Obj-> SB,HX.Hom-> WD,NSA.fixed-> ND,NSA.Legal-> LD,NSA.Scale-> TD
namespace OAI.NumberTheory
section
open RankCircuits.NSA Pin21 RankCircuits.Tropic RankCircuits.Tropic.Steps
namespace RankCircuits.Square
section
open RankCircuits.Growth RankCircuits.Tropic RankCircuits.Tropic.Steps NSA Growth HX
section
open RankCircuits.HX.Obj
namespace Plates
variable{plain:Bool}(z:Plates plain)
lemma rrX {I:SB.{0}} {s:I->Slot} (l:LD s) :
  LD (λi=>z.X (s i)) :=
 T4 λJ _ hi=>(z.legal_X J).app ((l J).app hi)
lemma RK {I:SB.{0}} {s:I->Slot} (l:LD s) (x:ND ℝ) :
  LD (λi=>z.ev (s i) x) :=
 T4 λJ _ hi=>((z.legal_ev J).app ((l J).app hi)).app (C4 x J)
lemma zsx {I:SB.{0}} {s:I->Slot} (l:LD s) :
  LD (λi=>(s i).mu) :=
 T4 λJ _ hi=>G2 (λa b:ℝ=>a*b)
  (U2 Stamp.t ((l J).app hi)) (U2 Band.ell (U2 Stamp.toBand ((l J).app hi)))
set_option maxHeartbeats 850000 in
lemma qpf {I:SB.{0}} [z.G.Small I]
   (dim:∀ {x},z.Width x->(z.V x).dim=z.unit*z.G.res x)
   (band:∀ {s t x},z.Live s->t <= s->z.Width x →
     (z.res s t).comp (z.ev s x)=z.ev t x)
   (inc:∀ {s x y},z.Live s->z.Width x->z.Width y->x<=y →
     (z.ev s y).comp (z.vx x y 1)=z.ev s x)
   (balanced:∀ {x} {s:I->Slot},z.Width x->LD s->(∀ i,z.Live (s i)) →
     (∀ i j,i≠j->(s i).Apart (s j)) →
     z.G.res x=Scale.sum (λi=>z.G.res (s i).mu) →
     (Hom.pi (λi=>z.ev (s i) x)).Surjective)
   {x} {s:I->Slot} (hx:z.Width x) (leg:LD s) (live:∀ i,z.Live (s i))
   (apart:∀ i j,i≠j->(s i).Apart (s j)) :
   (Hom.pi (λi=>z.ev (s i) x)).range.dim =
     z.unit*min (z.G.res x) (Scale.sum (λi=>z.G.res (s i).mu)):=by
 have lm {t:I->Slot} (lt:LD t) (h:∀ i,z.Live (t i)) :
     LD (λi=>z.G.res (t i).mu) :=
   Scale.legal_res_of_mod (λ _=>A4 λJ _ _ hi=>G2 (λa b:ℝ=>a*b) (U2 Stamp.t ((lt J).app hi)) (U2 Band.ell (U2 Stamp.toBand ((lt J).app hi)))) (λi=>(h i).mu.2.mono (by letI:PrismAPI:=prismAPI;exact z.dLeG))
 have volume {t:I->Slot} (lt:LD t) (h:∀ i,z.Live (t i)) :
     ((HX.Obj.pi (λi=>z.X (t i)))).dim=z.unit*Scale.sum (λi=>z.G.res (t i).mu):=by
   rw [dim_pi (λi=>z.X (t i)) (z.rrX lt), <- dcy _ (lm lt h)]
   exact HY Scale.sum (funext (λi=>dim (h i).mu))
 have n:=Scale.sum_nonneg (lm leg live) (λi=>B35.nonneg ((live i).mu.2.mono (by letI:PrismAPI:=prismAPI;exact z.dLeG)) (live i).mu.1)
 rcases le_or_gt (z.G.res x) 0 with w|w
 · have e:=w.antisymm (B35.nonneg (hx.2.mono (by letI:PrismAPI:=prismAPI;exact z.dLeG)) hx.1)
   rw [min_eq_left (w.trans n), <- dim hx]
   apply UJ (Hom.rank_le_left _)
   rw [dim hx,e,mul_zero]
   exact Sub.dim_nonneg _
 rcases le_total (Scale.sum (λi=>z.G.res (s i).mu)) (z.G.res x) with k|k
 · obtain ⟨c,nc,vc,e⟩:∃ c:z.G.R,0<=c/\c<=1 ∧
      c*z.G.res x=Scale.sum (λi=>z.G.res (s i).mu) :=
     ⟨_,HK n w.le,(div_le_one w).mpr k,div_mul_cancel₀ _ w.ne'⟩
   let y:=c.val*x
   have hy:z.Width y :=
     ⟨TZ nc hx.1,(z.d.mod_one.of_between (x:=c.val) nc vc).mul hx.2⟩
   have l:y<=x:=mul_le_of_le_one_left hx.1 vc
   have j:=balanced hy leg live apart (by
     unfold y;rw [L3 c.mod (hx.2.mono (by letI:PrismAPI:=prismAPI;exact z.dLeG)),deh,e])
   rw [min_eq_right k,← volume leg live]
   refine UJ (Hom.rank_le_right _) ((Hom.surjective_iff_dim_le_rank).mp ?_)
   have r:(Hom.pi (λi=>z.ev (s i) x)).comp (z.vx y x 1)=Hom.pi (λi=>z.ev (s i) y):=by
     apply Hom.ext;intro a;apply El.pi_ext;intro i
     rw [Hom.comp_apply,Hom.eval_pi (z.rrX leg) (z.RK leg x),Hom.eval_pi (z.rrX leg) (z.RK leg y),← Hom.comp_apply,inc (live i) hy hx l]
   rw [← r] at j
   intro _ a
   obtain ⟨b,rfl⟩:=j a
   exact ⟨_,(Hom.comp_apply ..).symm⟩
 have u:=w.trans_le k
 obtain ⟨c,nc,vc,e⟩:∃ c:z.G.R,0<c/\c<=1 ∧
     c*Scale.sum (λi=>z.G.res (s i).mu)=z.G.res x :=
   ⟨_,ddK w u,(div_le_one u).mpr k,div_mul_cancel₀ _ u.ne'⟩
 let t (i):=Slot.mk (s i).I (c.val*(s i).t) (PU nc (s i).t_pos) (s i).b_le
 have l (i):t i <= s i:=by
   simp [t,Slot.le_def,HB.subset]
   exact mul_le_of_le_one_left (by (exact le_of_lt (Slot.t_pos (s i)))) vc
 have lt:LD t:=by
   unfold t
   refine T4 λJ _ hi => ?_
   have h:=(leg J).app hi
   exact Slot.zn5 (U2 Stamp.toBand h)
     (G2 (λu v:ℝ=>u*v) (C4 c.val J) (U2 Stamp.t h))
 have h (i):=(live i).mono (l i)
 have v:z.G.res x=Scale.sum (λi=>z.G.res (t i).mu):=by
   rw [← e,← dcy _ (lm leg live)]
   apply HY Scale.sum;funext i
   rw [show (t i).mu=c.val*(s i).mu by simp [t,Slot.mu,Slot.ell,AK],
     L3 c.mod ((live i).mu.2.mono (by letI:PrismAPI:=prismAPI;exact z.dLeG)),deh]
 have j:=(balanced hx lt h (by simpa [Slot.Apart,t] using apart) v).bijective
   (by rw [dim hx,volume lt h,v])
 rw [min_eq_left k,← dim hx]
 refine UJ (Hom.rank_le_left _) (Hom.injective_iff_dim_le_rank.mp ?_)
 have r:(Hom.block (λi=>z.res (s i) (t i))).comp (Hom.pi (λi=>z.ev (s i) x)) =
     Hom.pi (λi=>z.ev (t i) x):=by
   have ll:LD (λi=>z.res (s i) (t i)) :=
     T4 λJ _ hi=>((z.legal_res J).app ((leg J).app hi)).app ((lt J).app hi)
   apply Hom.ext;intro a;apply El.pi_ext;intro i
   rw [Hom.comp_apply,Hom.eval_block (z.rrX leg) (z.rrX lt) ll,Hom.eval_pi (z.rrX leg) (z.RK leg x),Hom.eval_pi (z.rrX lt) (z.RK lt x),← Hom.comp_apply,band (live i) (l i) hx]
 rw [← r] at j
 intro _ _ _ f
 exact j.1 (by rw[Hom.comp_apply,Hom.comp_apply,f])
end Plates
end
open HX.Obj
section
variable{G:TD}{κ:Sig G}{C:HX G κ}{o:Obs G}{X Y Z X' Y' Z':C.Obj}{r:Trace X X'}{s:Trace Y Y'}{t:Trace Z Z'}{L U:X.Sub}{K V:Y.Sub}{f:(WD X Y)}{f':(WD X' Y')}
lemma fan {P:RadialView X} {Q:RadialView X'} {a b}
  (h:P.On a b) (s:∀ x,Sends r r (P x) (Q x))
  (leg:LD Q:=by exact J1 _) :
  Q.On a b :=
 ⟨leg,λx y=>((s x).comp (s y)).eq (s _) (h.comp x y),
  (s a).zero_of h.left,(s b).self h.right⟩
lemma Frames.shade {P:RadialView X} {Q:RadialView X'} {a b}
  (hr:Frames r L U)
  (h:P.On a b) (s:∀ x,Sends r r (P x) (Q x))
  {x y} (e:x<=y) :
  (Q.slice x y).range.dim =
   ((P.slice x y).image U).dim - ((P.slice x y).image L).dim:=by
 exact((s y).sub (s x)).projector_dim hr (h.slice_proj e)
end
end
end RankCircuits.Square
end
end OAI.NumberTheory
end
noncomputable section
open OAI.NumberTheory.RankCircuits renaming Growth.AlmostEq-> eG,NSA.Pin21.adB1-> aB,NSA.Pin21.start-> pS,NSA.fixed-> nF
namespace OAI.NumberTheory
section
open RankCircuits.NSA.Pin21 RankCircuits.Growth
namespace EllipticRank.Casting
open RankCircuits Square NSA Growth ScaleSeq
namespace Playhouse
variable(z:Playhouse)
lemma nv:(Much Ceiling.v 1 ((z.n:(nF ℝ)))):=by
 rw[z.facts.2.1];exact(Q_gap (show 510000001<1000000000 by decide)).shrink (castEj_mod (j:=50))
lemma np:0<(z.n:(nF ℝ)):=by(exact(ddZ z.high.toSettings).left)
lemma coeff_eq:z.coeff=z.K0/100000000:=by(refine(askSt (aB pS z.p) _).use ?_;intro _);rfl
lemma coefficient:(Grow 2 z.coeff 1):=by
 rw[z.coeff_eq];have h:0<=z.K0:=(by norm_num:(0:Hy ℝ)<=10^12).trans z.facts.2.2.2.1
 exact(M4 (HK h (by norm_num))
   (div_le_self h (by norm_num:(1:Hy ℝ)<=100000000))).trans z.facts.2.2.2.2
lemma Nx:Ceiling.Mod z.coeff:=Grow.weaken z.coefficient
variable(s:Slot)
lemma Wi:0<s.m z.n:=by
 have m:(0:(nF ℝ))<s.m z.n:=by(nlinarith only[(Slot.m_bounds s z.n).left,(ddZ z.high.toSettings).left,Slot.t_pos s,z.high.bounds.right])
 (revert m;refine(askSt (aB (aB pS s) z.p) _).use ?_;rintro _ m);exact_mod_cast m
def dep:=(s.m z.n:(nF ℝ))/z.n
lemma Wb:(eG Ceiling.v (dep z s) s.t):=by
 have m:=s.m_bounds z.n;have a:s.t<=dep z s:=(le_div_iff₀' z.np).mpr m.1;have b:=(LY m.2.le z.np.le);rw[add_div,mul_div_cancel_left₀ _ z.np.ne'] at b;change dep z s<=_ at b;apply(z.nv.divTiny (Q6 _)).of_bound (dbt.mpr a);linarith only[b]
variable[z.OffBook]
lemma JC:Much Ceiling.v 1 z.F1:=by
 rw[z.gJ];exact(Ej_gap (show 50<75 by decide)).shrink (HQ _).1
lemma qCt:Ceiling.Tiny z.fold:=by
 rw[z.weather.2.2.1]
 exact z.JC.invTiny.of_bound (deK z.K5.1.le _)
  (pow_le_of_le_one z.K5.1.le z.K5.2 (by decide))
lemma wax:1<=z.F1/\Ceiling.Tiny (z.F1^6/z.n):=by
 refine⟨one_le_two.trans z.E6,?_⟩;rw[z.gJ,z.facts.2.1]
 have h:=(Q_gap (show 510000001<1000000000 by decide)).shrink
   (X5 (dd9 75).2.2)
 exact(h.divTiny ((J6 _).powOne 6)).shrink
   ((HQ 50).1.change (X5 (Ej_gap (show 50<75 by decide))))
lemma qFB:Ceiling.Tiny (z.k.dg*hexp (-z.F1)):=by
 have dg:=z.k.dg_ge
 have h:hlog z.k.dg<=z.F1/2:=by
   have m:Ceiling.Mod (hlog z.k.dg):=z.size.log_dg.mono (z.high.ur.le.trans z.high.rG.le)
   exact(le_div_iff₀ zero_lt_two).mpr
     (z.JC.leftDrop (m.mul (Z5 _)) (zero_lt_two.trans_le z.E6))
 have j:1<=z.F1:=z.wax.1
 have:0<=z.k.dg*hexp (-z.F1)/\z.k.dg*hexp (-z.F1)<=(z.F1/2)⁻¹:=by
   constructor <;> (have g:=daS.trans_le dg;have p:=(logPair (-z.F1)).1;have q:0<z.F1/2:=(by linarith);first | exact (PU g p).le | (apply (logOrder (PU g p) (inv_pos.mpr q)).mp;rw[logProduct g p,(logPair _).2,logInverse];have u:=(logOrder q (logPair _).1).mpr (show z.F1/2<=hexp (z.F1/2) by linarith [expLower (z.F1/2)]);rw[(logPair _).2] at u;linarith))
 apply dey _ this.1 this.2;rw[inv_div];exact z.JC.divTiny (Z5 _)
def tax(D:(nF ℝ)):=
 (s.m z.n:(nF ℝ))*s.ell+D*s.m z.n*hexp (-z.F1)
lemma zGw(hs:s.Mod Ceiling){D}(hD: |D| <= z.k.dg):
  (eG Ceiling.v (tax z s D/z.n) s.mu):=by
 rw[show tax z s D/z.n =
  dep z s*s.ell+dep z s*(D*hexp (-z.F1)) by unfold tax dep;ring]
 have a:Ceiling.Mod s.ell:=C1 Ceiling.mod_one s.ell_pos.le s.ell_lt.le;have b:Ceiling.Mod (dep z s):=(Wb z s).bounded hs.2.2
 have v:Ceiling.Tiny (D*hexp (-z.F1)):=by
  apply Much.of_abs_bound z.qFB;rw[abs_mul,abs_of_pos (logPair _).1];exact GX hD (logPair _).1.le
 have r:=((Wb z s).mul_right a).add (C5 (ddW v b));rwa[add_zero] at r
def amp:=s.a⁻¹-s.b⁻¹
def fF:=hlog (2/s.ell)
lemma qfc(hs:s.Mod Ceiling):
  Ceiling.Mod (amp s)/\Ceiling.Mod (amp s/s.ell)/\Ceiling.Mod (amp s*fF s):=by
 have a:0<amp s:=sub_pos.mpr ((inv_lt_inv₀ s.b_pos s.a_pos).mpr s.lt)
 have x:Ceiling.Mod (amp s):=
  C1 hs.2.1 a.le (dcj _ (inv_nonneg.mpr s.b_pos.le))
 have y:amp s/s.ell<=s.a⁻¹:=by
  apply(UK s.ell_pos).mpr;apply(mul_le_mul_iff_right₀ s.t_pos).mp;rw[WU s.a⁻¹,<-AK,<-JJ];exact s.nu_bounds.2
 have l:s.t*(s.t*(amp s*fF s))=s.self:=by
  unfold amp fF Slot.self Slot.nu;ring
 have p:0<=amp s*fF s:=by
  apply nonneg_of_mul_nonneg_right _ s.t_pos;apply nonneg_of_mul_nonneg_right _ s.t_pos;exact s.self_pos.le.trans l.ge
 have q:amp s*fF s<=2*s.a⁻¹:=by
  apply(mul_le_mul_iff_right₀ s.t_pos).mp;apply(mul_le_mul_iff_right₀ s.t_pos).mp;rw[l,<-AK s.t 2,<-JJ];exact s.self_bounds.2
 exact⟨x,C1 hs.2.1 (HK a.le s.ell_pos.le) y,
  C1 ((show Ceiling.Mod 2 from Z5 _).mul hs.2.1) p q⟩
def due(w d:(nF ℝ)):=
 (s.m z.n:(nF ℝ))*amp s *
  (w+s.m z.n*(d+z.coeff*fF s)+z.coeff*(z.F1)^6/s.ell)
lemma qwb(hs:s.Mod Ceiling){d}(md:Ceiling.Mod d){w y}(my:Ceiling.Mod y)(h:(eG Ceiling.v (w/z.n) y)):
  (eG Ceiling.v (due z s w d/(z.n:(nF ℝ))^2) (y*s.nu+z.coeff*s.self+s.t*s.nu*d)):=by
 let k:=amp s*d+amp s*fF s*z.coeff;have m:=qfc s hs;have p:Ceiling.Mod s.t:=by(exact hs.right.right)
 have l:=Wb z s;have r:Ceiling.Mod (dep z s):=by(exact AlmostEq.grow (dcp l) p)
 have u:Ceiling.Mod k:=(m.1.mul md).add (m.2.2.mul z.Nx)
 have j:(eG Ceiling.v ((amp s/s.ell)*z.coeff*((z.F1)^6/z.n)) 0):=
  C5 (ddW z.wax.2 (m.2.1.mul z.Nx))
 rw[show due z s w d/(z.n:(nF ℝ))^2=dep z s*((w/z.n)*amp s+dep z s*k +
    (amp s/s.ell)*z.coeff*((z.F1)^6/z.n)) by unfold k due dep;ring,
  show y*s.nu+z.coeff*s.self+s.t*s.nu*d =
   s.t*(y*amp s+s.t*k+0) by unfold k fF amp Slot.self Slot.nu;ring]
 exact l.mul (((h.mul_right m.1).add (l.mul_right u)).add j) r (by
  have t:Ceiling.Mod (w/z.n):=h.bounded my
  exact((t.mul m.1).add (r.mul u)).add (j.bounded Ceiling.mod_zero))
end EllipticRank.Casting.Playhouse
end
end OAI.NumberTheory
end
noncomputable section
open OAI.NumberTheory.RankCircuits renaming Growth.AlmostEq-> eG,NSA.Pin21.adB1-> aB,NSA.Pin21.start-> pS,NSA.fixed-> nF
namespace OAI.NumberTheory
namespace EllipticRank.Casting
open RankCircuits.NSA.Pin21 RankCircuits Square NSA Growth ScaleSeq
namespace Playhouse
variable(z:Playhouse)
lemma qY(w):z.rods*w/z.par=w/z.n:=by
 (refine(askSt (aB (aB pS z.p) w) _).use ?_;rintro⟨⟨_,P⟩,w⟩)
 exact mul_div_mul_left _ _ P.mH.ne'
lemma Nq(w):z.rods*w/z.rent=w/(z.n:(nF ℝ))^2:=by
 (refine(askSt (aB (aB pS z.p) w) _).use ?_;rintro⟨⟨_,P⟩,w⟩)
 change P.rods*w/P.rent=w/(P.n:ℝ)^2;rw[Scenery.rent,Scenery.par,AK,pow_two,mul_div_mul_left _ _ P.mH.ne']
lemma zpk:0<z.rent:=by
 have a:=z.np
 (revert a;refine(askSt (aB pS z.p) _).use ?_;rintro⟨_,P⟩ a)
 exact PU (PU P.mH a) a
lemma upper:
  1<=z.bar/\StageSize.R.Mod z.bar ∧
  0<=z.high.overhead/\Ceiling.Mod z.high.overhead:=by
 rw[z.facts.1]
 exact⟨one_le_two.trans StageSize.R.two_le,J6 _,z.high.overhead_mod.1,
  z.high.overhead_mod.2.mono (z.high.ur.le.trans z.high.rG.le)⟩
lemma disc:0<=z.k.rd/\StageSize.R.Mod z.k.rd:=by
 exact⟨z.k.rd_nonneg,z.size.rd.mono z.high.ur.le⟩
end Playhouse
namespace Advert
variable{z:Playhouse}(f:Advert z)
def jR:(nF ℝ):=(by refine(imB1 (aB (aB pS z.1) f) _).pick ?_;exact(λR=> ∑ j,Flyer.u R.2 j))
def vo:(nF ℝ):=(by refine(imB1 (aB (aB pS z.1) f) _).pick ?_;exact(λR=>Flyer.v R.2))
section
variable[z.OffBook]
lemma units:
   (eG Ceiling.v (f.jR/z.n) f.total) ∧
   (eG Ceiling.v (f.vo/z.n) f.y):=by
 have p:=z.np
 have a:f.jR/z.n=f.total-hcard z.Pod*(2*z.fold):=by
   (revert p;refine(askSt (aB (aB pS z.p) f) _).use ?_;rintro⟨⟨_,P⟩,f⟩ p)
   rw[Finset.sum_div];simp only[Flyer.u,Scenery.raw,mul_div_cancel_left₀ _ p.ne',deb];rw[Finset.sum_const,dd6,nsmul_eq_mul];rw[Nat.card_eq_fintype_card];congr
 have b:f.vo/z.n=f.y-2*z.fold:=by
   (revert p;refine(askSt (aB (aB pS z.p) f) _).use ?_;rintro _ p);exact mul_div_cancel_left₀ _ p.ne'
 rw[a,b];have c:Ceiling.Mod (hcard z.Pod):=Scale.Small.mod;have t:Ceiling.Tiny (2*z.fold):=ddW z.qCt (Z5 _)
 exact⟨(C5 (ddW t c)).symm.balance (by ring),
   (C5 t).symm.balance (by ring)⟩
variable{f}
omit [z.OffBook] in
lemma Fit.DW(h:f.Fit):
  f.s.Mod StageSize.R/\StageSize.R.Mod f.y:=by
 have a:=h.span
 exact⟨⟨C1 z.Z8 f.s.a_pos.le (f.s.lt.le.trans a.2.2.2.1),
  C1 z.Z8 (inv_nonneg.mpr f.s.a_pos.le) a.2.2.2.2,
  C1 z.Z8 f.s.t_pos.le a.2.2.1⟩,
  C1 z.Z8 a.1 a.2.1⟩
omit [z.OffBook] in
lemma Fit.normal(h:f.Fit):
  f.s.Mod Ceiling/\Ceiling.Mod f.y/\Ceiling.Mod f.total/\Ceiling.Mod f.earn:=by
 have a:=h.DW;have p:StageSize.R<=Ceiling:=z.high.rG.le;have q:View.mid.level<=Ceiling:=View.mid.range.2
 exact⟨⟨a.1.1.mono p,a.1.2.1.mono p,a.1.2.2.mono p⟩,a.2.mono p,
  h.qwy.1.mono q,h.qwy.2.mono q⟩
end
def entry:(nF ℝ):=(by refine(imB1 (aB (aB pS z.1) f) _).pick ?_;exact(λR=>Flyer.entry R.2))
def due(t:(nF ℝ)):(nF ℝ):=(by refine(imB1 (aB (aB (aB pS z.1) f) t) _).pick ?_;exact(λR=>Flyer.due R.1.2 R.2))
def factor:(nF ℝ):=(by refine(imB1 (aB (aB pS z.1) f) _).pick ?_;exact(λR=>Sharp.discFactor (Stamp.m R.2.s (Scenery.n R.1.2.toScenery))))
def fare(t:(nF ℝ)):=
 t*f.s.nu+z.coeff*f.s.self+f.s.t*f.s.nu*(f.factor*(z.k.rd/2))
lemma mult:1<=f.factor/\f.factor<=4:=by
 (refine(askSt (aB (aB pS z.p) f) _).use ?_;rintro⟨⟨_,P⟩,f⟩)
 change 1<=Sharp.discFactor (f.s.m P.n)/\Sharp.discFactor (f.s.m P.n)<=4
 unfold Sharp.discFactor;split <;> norm_num
lemma qyR(h:z.high.Dyad f.s):f.factor=1:=by
 (revert h;refine(askSt (aB (aB pS z.p) f) _).use ?_;rintro _ h);exact SJ h
section
variable{f}
lemma Fit.IP(h:f.Fit):StageSize.R.Mod f.s.nu/\StageSize.R.Mod f.s.self:=by
 have e:StageSize.R.Mod f.s.ell:=C1 StageSize.R.mod_one f.s.ell_pos.le f.s.ell_lt.le;obtain⟨_,u,t⟩:=h.DW.1;have w:StageSize.R.Mod 2:=Z5 _;constructor
 · refine C1 ((t.mul e).mul u) f.s.nu_pos.le ?_
   rw[<-JJ];exact f.s.nu_bounds.2
 · refine C1 (t.mul ((t.mul w).mul u)) f.s.self_pos.le ?_
   rw[<-JJ];exact f.s.self_bounds.2
end
end Advert
end Casting
end EllipticRank
end NumberTheory
end OAI
end
noncomputable section
open OAI.NumberTheory.RankCircuits renaming Growth.AlmostEq-> eG,NSA.Pin21.adB1-> aB,NSA.Pin21.start-> pS,NSA.fixed-> nF
namespace OAI
namespace NumberTheory
namespace EllipticRank
namespace Casting
open RankCircuits.NSA.Pin21 RankCircuits Square NSA Growth ScaleSeq
namespace Advert
variable{z:Playhouse}(f:Advert z)
section
variable{f}
lemma zHE(f:Advert z):StageSize.R.Mod (f.factor*(z.k.rd/2)):=by
 have m:=f.mult
 have e:StageSize.R.Mod 4:=
  C1 ((show StageSize.R.Mod 2 from Z5 _).pow 2) (by norm_num) (by norm_num)
 exact(C1 e (daM.trans m.1) m.2).mul
  (C1 z.disc.2 (HK z.disc.1 zero_le_two) (div_le_self z.disc.1 one_le_two))
lemma Fit.mild(h:f.Fit){t}(q:StageSize.R.Mod t):
  StageSize.R.Mod (f.fare t):=by
 have c:StageSize.R.Mod z.coeff:=Grow.weaken z.coefficient
 exact((q.mul h.IP.1).add (c.mul h.IP.2)).add
  ((h.DW.1.2.2.mul h.IP.1).mul (zHE f))
variable[z.OffBook]
lemma Fit.entry(h:f.Fit):(eG Ceiling.v (f.entry/z.n) f.earn):=by
 have e:f.entry=f.jR+f.vo-z.tax f.s z.k.dg -
   2*(z.k.dg*hexp (-z.F1)):=by
  rw[mul_left_comm (2:(nF ℝ))]
  (refine(askSt (aB (aB pS z.p) f) _).use ?_;rintro⟨_,f⟩);rfl
 rw[e,sub_div,sub_div,add_div]
 have a:=z.zGw f.s h.normal.1 (D:=z.k.dg)
  (abs_of_pos (daS.trans_le z.k.dg_ge)).le
 have c:Ceiling.Mod (2*(z.k.dg*hexp (-z.F1))):=
  (show Ceiling.Mod 2 from Z5 _).mul z.qFB.mod
 exact(((f.units.1.add f.units.2).sub a).sub (C5 (z.nv.divTiny c))).balance
  (by unfold earn;ring)
lemma qaw(x:Hy ℝ)(h:0<=x):
  0<=hlog (x+1)/\hlog (x+1)<=x+1:=by
 have p:1<=x+1:=JU h
 have q:=(logOrder (daS.trans_le p) (logPair (x+1)).1).mpr
  ((YZ XZ).trans (expLower (x+1)))
 exact⟨logLower p,q.trans_eq (logPair _).2⟩
set_option maxHeartbeats 560000 in
lemma Fit.due(h:f.Fit){t}(q:Ceiling.Mod t):
  (eG Ceiling.v (f.due t/(z.n:(nF ℝ))^2) (f.fare t)):=by
 let w:=z.high.overhead+(z.n*t+2*z.high.overhead+hlog (hcard z.Pod+1:(nF ℝ))
  + z.F1+10)
 have e:f.due t=z.due f.s w (f.factor*(z.k.rd/2)):=by
  unfold w;(refine(askSt (aB (aB (aB pS z.p) f) t) _).use ?_;rintro⟨⟨_,f⟩,t⟩);rfl
 rw[e];refine z.qwb f.s h.normal.1 ((zHE f).mono z.high.rG.le) q ?_
 have a:0<=hlog (hcard z.Pod+1:(nF ℝ)) ∧
   hlog (hcard z.Pod+1:(nF ℝ))<=hcard z.Pod+1:=by
  have q:(0:Hy ℝ)<=hcard z.Pod:=by rw[<-hnatCast_zero,dbJ];exact zero_le
  exact qaw _ q
 unfold w;simp only[add_div,mul_div_cancel_left₀ _ z.np.ne'];have o:=z.upper.2.2.2;have b:Ceiling.Mod (hcard z.Pod:Hy ℝ):=Scale.Small.mod;have c:=C1 (b.add Ceiling.mod_one) a.1 a.2;have u:Ceiling.Mod 2:=Z5 _;have v:Ceiling.Mod 10:=C1 (u.pow 4) (by norm_num) (by norm_num)
 have y:Ceiling.Tiny (z.F1/z.n):=
  dey z.wax.2 (HK (daM.trans z.wax.1) z.np.le)
   (LY (le_self_pow₀ z.wax.1 (by decide)) z.np.le)
 have k:=(z.nv.divTiny o).add ((((z.nv.divTiny (u.mul o)).add (z.nv.divTiny c)).add y).add (z.nv.divTiny v));exact(C5 k).balance (by ring)
end
def boxOffice:(nF ℝ):=(by refine(imB1 (aB (aB pS z.1) f) _).pick ?_;exact(λR=>Flyer.boxOffice R.2))
def slop:=
 z.high.overhead+100*hlog (4+(z.high.overhead+z.n*f.y) +
  2*(1*(z.n*f.s.t+1)))
variable{f}
set_option maxHeartbeats 560000 in
lemma Fit.slop(h:f.Fit):Ceiling.Tiny (f.slop/z.n):=by
 let x:=4+(z.high.overhead+z.n*f.y)+2*(1*(z.n*f.s.t+1))
 have a:1<=x/\x<=(z.n:(nF ℝ))^2:=by
  have y:=h.span.1;have t:=f.s.t_pos;have o:=z.upper.2.2;have u:Ceiling.Mod 2:=Z5 _;have c:Ceiling.Mod 6:=C1 (u.pow 3) (by norm_num) (by norm_num)
  have q:=z.nv.leftDrop (((c.add o.2).add h.normal.2.1).add (u.mul h.normal.1.2.2)) z.np;have a:=MX q z.np.le
  have b:=GX (one_le_two.trans z.uA)
    (NV (by norm_num:(0:Hy ℝ)<=6) o.1)
  have v:=TZ z.np.le y;have w:=TZ z.np.le t.le;unfold x;constructor
  ·linarith only[o.1,v,w]
  ·linarith only[a,b]
 have b:0<=hlog x/\hlog x<=2*hlog z.n:=by
  refine⟨logLower a.1,?_⟩;have u:=(logOrder (daS.trans_le a.1) (pow_pos z.np 2)).mpr a.2;rw[logNatPow] at u
  push_cast at u
  exact u
 change Ceiling.Tiny ((z.high.overhead+100*hlog x)/z.n);rw[z.facts.2.1] at b;have e:Ceiling.Mod (Ej 50):=(HQ 50).2
 have l:Ceiling.Mod (Q 0):=C1 e (UW _).le
  ((Q_strictMono.monotone (show 0<=510000000 by decide)).trans
    (Ej_zero.ge.trans (dd9 50).1))
 have r:=(X5 (logQ_large 1000000000).2.2).change l;have u:Ceiling.Mod 2:=Z5 _;have y:=C1 (u.mul r) b.1 b.2;have t:Ceiling.Mod 100:=C1 (u.pow 7) (by norm_num) (by norm_num)
 exact z.nv.divTiny (z.upper.2.2.2.add (t.mul y))
end OAI.NumberTheory.EllipticRank.Casting.Advert
end
noncomputable section
open OAI.NumberTheory.EllipticRank.Forge(qh3 qh4 qh5 qh6)
open OAI.NumberTheory.RankCircuits renaming Growth.AlmostEq-> eG,NSA.Pin21.adB1-> aB,NSA.Pin21.start-> pS,NSA.fixed-> nF
namespace OAI.NumberTheory.EllipticRank.Casting
open RankCircuits.NSA.Pin21 RankCircuits Square NSA Growth ScaleSeq
namespace Advert
variable{z:Playhouse}(f:Advert z)
variable{f}
lemma Fit.house(h:f.Fit)(y:f.s.mu<=f.y):
  (eG Ceiling.v (f.boxOffice/z.n) f.earn):=by
 have e:f.boxOffice=z.n*f.total+hcard z.Pod*2 +
   (max 0 (z.n*f.y-z.n*f.s.mu)+f.slop):=by
  (refine(askSt (aB (aB pS z.p) f) _).use ?_;intro _)
  dsimp only[askSt];rw[dew];rfl
 rw[e,max_eq_right (dbt.mpr (MX y z.np.le))];simp only[add_div,sub_div,mul_div_cancel_left₀ _ z.np.ne'];have m:Ceiling.Mod (hcard z.Pod:Hy ℝ):=Scale.Small.mod;have t:=(z.nv.divTiny (m.mul (Z5 _))).add h.slop;exact(C5 t).balance (by unfold earn;ring)
end Casting.Advert
end OAI.NumberTheory.EllipticRank
end
noncomputable section
open OAI.NumberTheory.EllipticRank.Forge(qh3 qh4 qh5 qh6)
open OAI.NumberTheory.RankCircuits renaming Growth.AlmostLE-> lE,NSA.Legal-> lL,NSA.Pin21.adB1-> aB,NSA.Pin21.extend-> pT,NSA.Pin21.start-> pS,NSA.Rep-> rR,NSA.fixed-> nF
namespace OAI.NumberTheory.EllipticRank
namespace Casting
open RankCircuits.NSA.Pin21
section
open RankCircuits Square NSA Growth ScaleSeq
namespace Advert
variable{z:Playhouse}(f:Advert z)
def Ready(t:(nF ℝ)):=(by refine Pin21.pred (aB (aB (aB pS z.1) f) t) ?_;exact(λR=>∃d,Flyer.room R.1.2 d R.2))
def clear:=(by refine Pin21.pred (aB (aB pS z.1) f) ?_;exact(λR=>R.2.A=0))
section
variable[z.OffBook][PrismAPI]{f}
lemma free(fit:f.Fit)(a:f.clear):f.Stock f.total 0:=by
 have b:f.Backed (z.rods*f.jR) 0:=by
  have g:=z.score
  (revert a;revert g;refine(askSt (aB (aB pS z.p) f) _).use ?_;rintro⟨_,f⟩ g a)
  have:=g.laws
  exact f.qqP a
 refine stock fit b fit.normal.2.2.1 (by(exact J2 _ _)) ?_ ?_
 ·rw[z.qY];exact f.units.1.symm.le
 ·rw[zero_div];(apply W5;positivity)
lemma mask(fit:f.Fit){t:(nF ℝ)}(ready:f.Ready t)(size:StageSize.R.Mod t):
  f.Stock f.earn (f.fare t):=by
 have b:f.Backed (z.rods*f.entry) (z.rods*f.due t):=by
  have g:=z.score;have m:=z.Wi f.s;have n:=z.wax.1
  (revert ready;revert n;revert m;revert g;refine(askSt (aB (aB (aB pS z.p) f) t) _).use ?_;rintro⟨⟨_,f⟩,t⟩ g m n ready)
  have:=g.laws
  obtain⟨d,h⟩:=ready;exact f.qFc g.packets m n h
 refine stock fit b fit.normal.2.2.2 ((fit.mild size).mono z.high.rG.le) ?_ ?_
 ·rw[z.qY];exact fit.entry.symm.le
 ·rw[z.Nq];exact(fit.due (size.mono z.high.rG.le)).le
end
def Sr:=(by refine Pin21.pred (aB (aB pS z.1) f) ?_;exact(λR=>Flyer.room R.2 1 R.2.y))
def saleCredit:=f.y*f.s.nu+z.coeff*f.s.self
variable{f} in
lemma Fit.saleCredit(fit:f.Fit):StageSize.R.Mod f.saleCredit:=by
 have c:StageSize.R.Mod z.coeff:=Grow.weaken z.coefficient;exact(fit.DW.2.mul fit.IP.1).add (c.mul fit.IP.2)
def qcG(p:HPrime)(r:(nF ℝ)):=
 (by refine Pin21.pred (aB (aB (aB (aB pS z.1) f) p) r) ?_;exact(λR=>Flyer.saleCredit R.1.1.2 R.1.2 R.2))
def Discount(d:(nF ℝ)):=
 (by refine Pin21.pred (aB (aB (aB pS z.1) f) d) ?_;exact(λR=>∃(save:Nat.Primes->ℝ),(∀p∈R.1.1.2.primes,Flyer.saleCredit R.1.2 p (save p))/\R.2 = ∑ p∈R.1.1.2.primes,save p))
variable[z.OffBook]{f}
lemma direct[PrismAPI](fit:f.Fit)(a:f.clear)(y:1<=f.y):
   f.Stock f.earn f.saleCredit:=by
 have b:f.Backed (z.rods*(f.jR+(f.vo-z.tax f.s 1)))
    (z.rods*z.due f.s f.vo 0):=by
   have g:=z.score;have m:=z.Wi f.s;have n:=z.wax.1
   have v:0<=f.vo:=by
    have t:=(Much.tinyBound f.units.2).1;have q:=(le_div_iff₀ z.np).mp (show 0<=f.vo/z.n by linarith only[t,y])
    simpa only[zero_mul] using q
   (revert a;revert v;revert n;revert m;revert g;refine(askSt (aB (aB pS z.p) f) _).use ?_;rintro⟨_,f⟩ g m n v a)
   have:=g.laws
   exact f.quU g.packets m n a v
 refine stock fit b fit.normal.2.2.2 (fit.saleCredit.mono z.high.rG.le) ?_ ?_
 · rw[z.qY,add_div,sub_div]
   have q:=z.zGw f.s fit.normal.1 (D:=1) (abs_one.le.trans z.k.dg_ge);apply AlmostEq.le;exact(f.units.1.add (f.units.2.sub q)).symm.balance (by unfold earn;ring)
 · rw[z.Nq,saleCredit]
   simpa only[mul_zero,add_zero] using
    (z.qwb f.s fit.normal.1 (d:=0) (by(exact J2 _ _)) fit.normal.2.1 f.units.2).le
lemma Fit.adjust(fit:f.Fit)(y:f.s.mu<=f.y):
  Ceiling.Tiny (HFinset.card z.primes *
   ((2*z.bar*z.n)*(f.boxOffice-f.entry))/(z.n:(nF ℝ))^2):=by
 have n:=z.np
 have c:Ceiling.Mod (HFinset.card z.primes:(nF ℝ)):=
  by
   have:Ceiling.Light z.primes:=z.sound.light_raw .high
   exact Ceiling.light_mod _
 rw[show HFinset.card z.primes *
   ((2*z.bar*z.n)*(f.boxOffice-f.entry))/(z.n:(nF ℝ))^2 =
   HFinset.card z.primes*(2*z.bar*(f.boxOffice/z.n-f.entry/z.n)) by
    field_simp]
 have b:Ceiling.Mod (2*z.bar):=
  (show Ceiling.Mod 2 from Z5 _).mul (z.upper.2.1.mono z.high.rG.le)
 exact ddW (ddW ((fit.house y).trans fit.entry.symm) b) c
lemma clearance[PrismAPI](fit:f.Fit)(y:f.s.mu<=f.y)(dyad:z.high.Dyad f.s)(room:f.Sr){d}(cp:f.Discount d)(full:(lE Ceiling.v (f.s.t*f.s.nu*(z.k.rd/2)) d)):
   f.Stock f.earn f.saleCredit:=by
 have b:f.Backed (z.rods*f.entry)
    (z.rods*(f.due f.y+HFinset.card z.primes *
     ((2*z.bar*z.n)*(f.boxOffice-f.entry)))-d*z.rent):=by
   have g:=z.score;have m:=z.Wi f.s;have n:=z.wax.1;have x(j):=(fit.range j).1;have y:=fit.span.1;have h:0<=2*z.bar*z.n:=by(nlinarith only[(ddZ z.high.toSettings).left,z.high.gaps.right.right.left])
   (revert cp;revert h;revert y;revert x;revert room;revert n;revert m;revert g;refine(askSt (aB (aB (aB pS z.p) f) d) _).use ?_;rintro⟨⟨⟨_,P⟩,f⟩,d⟩ g m n room x y h cp)
   have:=g.laws
   have:=g.harvest
   obtain⟨l,b,e⟩:=cp;change d = ∑ p∈P.primes,l p at e;subst d;exact f.zoo g.packets m n room x y h b
 refine stock fit b fit.normal.2.2.2 (fit.saleCredit.mono z.high.rG.le) ?_ ?_
 ·rw[z.qY];exact fit.entry.symm.le
 · rw[sub_div,z.Nq,mul_div_cancel_right₀ _ z.zpk.ne',add_div]
   have e:=fit.due fit.normal.2.1;rw[fare,f.qyR dyad,FU] at e;apply(e.le.add (C5 (fit.adjust y)).le).absorb full;unfold saleCredit;exact le_of_eq (by ring)
end Advert
end
section
open RankCircuits.Growth RankCircuits.Tropic Steps RankCircuits Square NSA Growth ScaleSeq
def Flyer.single(z:Scenery)(s:Stamp)(x y:ℝ)(A:z.Col):
  Flyer z where
 s:=s
 x j:=if j=0 then x else 0
 y:=y
 A _:=A
namespace Playhouse
variable(z:Playhouse)(s:Slot)(x y:(nF ℝ))(A:z.Col)
def Spot:=
 s.t<=z.master/\s.b<=z.master/\s.a⁻¹<=z.master
def Size(x:(nF ℝ)):=
 0<=x/\x<=z.master
def K2:=z.high.priceB A<=z.master
def card:Advert z:=
 (by refine(imB1 (aB (aB (aB (aB (aB pS z.1) s) x) y) A) _).pick ?_;exact(λR=>Flyer.single R.1.1.1.1.2.toScenery R.1.1.1.2 R.1.1.2 R.1.2 R.2))
@[simp] theorem dw:(z.card s x y A).s=s:=by(refine(askSt (aB (aB (aB (aB (aB pS z.p) s) x) y) A) _).use ?_;intro _);rfl
@[simp] theorem Ma:(z.card s x y A).x 0=x:=by(refine(askSt (aB (aB (aB (aB (aB pS z.p) s) x) y) A) _).use ?_;intro _);simp[Flyer.single]
lemma card_x'{j} (h:j≠0):(z.card s x y A).x j=0:=by(revert h;refine(askSt (aB (aB (aB (aB (aB (aB pS z.p) j) s) x) y) A) _).use ?_;rintro _ h);exact BJ h
@[simp] theorem wI:(z.card s x y A).y=y:=by(refine(askSt (aB (aB (aB (aB (aB pS z.p) s) x) y) A) _).use ?_;intro _);rfl
@[simp] theorem qlz(j):(z.card s x y A).A j=A:=by(refine(askSt (aB (aB (aB (aB (aB (aB pS z.p) s) x) y) A) j) _).use ?_;intro _);rfl
@[simp] theorem La:(z.card s x y A).total=x:=by
 (refine(askSt (aB (aB (aB (aB (aB pS z.p) s) x) y) A) _).use ?_;intro _);simp[Flyer.single]
@[simp] theorem qlD:(z.card s x y A).earn=x+y-s.mu:=by
 simp[Advert.earn]
lemma size_zero:z.Size 0:=⟨AY,KU _⟩
lemma u9:z.Size z.master:=⟨KU _,AY⟩
set_option maxHeartbeats 480000 in
lemma sE:2<=z.master:=by
 have u:=z.upper.1;have v:2<=z.bar:=StageSize.R.two_le.trans z.facts.1.ge;exact v.trans (le_self_pow₀ u (by decide))
lemma qGJ:z.K2 0:=by
 rw[K2,z.high.priceB_zero];exact KU _
lemma CJ:z.K2 1:=by
 rw[K2,z.high.priceB_one];exact KU _
variable{s x y A}
lemma uI(hs:z.Spot s)(hx:z.Size x)(hy:z.Size y)(ha:z.K2 A):
  (z.card s x y A).Fit:=by
 simp only[Advert.Fit,dw,wI,qlz];refine⟨λj=> ?_,hy.1,hy.2,hs.1,hs.2.1,hs.2.2,λ _=>ha⟩
 by_cases h:j=0
 ·rw[h,Ma];exact hx
 ·rw[card_x' _ _ _ _ _ h];exact z.size_zero
def cube(x:(nF ℝ)):=z.card default x 0 0
lemma KS(hx:z.Size x):(z.cube x).Fit:=by
 refine z.uI ?_ hx z.size_zero z.qGJ;have h:=z.sE
 (revert h;refine(askSt (aB pS z.p) _).use ?_;rintro _ h)
 refine⟨le_trans ?_ h,h,le_trans ?_ h⟩
 ·change 1<=_;norm_num
 ·change(1:ℝ)⁻¹<=_;norm_num
def tab:=z.master+2*z.master
lemma qcV(n q x f:ℝ)(pn:0<n)(h:x<=q)(k:0<=f):
  n*(x-2*f)+2*q*n<=n*(q+2*q):=by
 rw[MV n q,WU (2*q)]
 exact CZ (MX
  ((dcj x (TZ (by norm_num) k)).trans h) pn.le) AY
lemma qc2(P:Production)(s:Stamp)(x y:ℝ)(A:P.toScenery.Col)(q:ℝ)(hx:x<=q)(hy:y<=q)(ha:commonPrice A/P.n<=q)(p:0<(P.n:ℝ))(m:0<q):
   ∃d,(Flyer.single P.toScenery s x y A).room d (q+2*q):=by
 have k:0<=P.fold:=by unfold Scenery.fold;positivity
 obtain⟨d,h⟩:=commonPrice_exists
   (show commonPrice A<2*q*P.n by rw[<-deC p];exact ha.trans_lt (by linarith))
 refine⟨⟨d,(h 1).whole⟩,⟨?_,λ _ σ=>(h σ).integral⟩,?_,?_,?_⟩
 ·exact λe=>(h 1).ne (HY Subtype.val e)
 · change 0<=P.n*(q+2*q:ℝ)
   positivity
 · intro j σ
   have t:(if j=0 then x else 0)<=q:=by split;exact hx;exact m.le
   exact(CZ AY (h σ).row).trans (qcV _ q _ _ p t k)
 ·exact(CZ AY (h 1).house).trans (qcV _ q _ _ p hy k)
set_option maxHeartbeats 480000 in
lemma qlJ(s)(hx:z.Size x)(hy:z.Size y)(ha:z.K2 A):
  (z.card s x y A).Ready z.tab:=by
 have p:=z.np;have m:0<z.master:=zero_lt_two.trans_le z.sE
 (revert m;revert p;revert ha;revert hy;revert hx;refine(askSt (aB (aB (aB (aB (aB pS z.p) x) y) A) s) _).use ?_;rintro⟨⟨⟨⟨⟨_,P⟩,x⟩,y⟩,A⟩,s⟩ hx hy ha p m)
 exact qc2 P s x y A (P.bar^2) hx.2 hy.2 ha p m
variable[PrismAPI][z.OffBook]
lemma Ny(hx:z.Size x):(z.cube x).Stock x 0:=by
 simpa only[cube,La] using Advert.free (z.KS hx) (by(refine(askSt (aB (aB pS z.p) x) _).use ?_;intro _);rfl)
lemma f6:z.Open:=(z.Ny z.size_zero).choose
lemma qlM(hs:z.Spot s)(hx:z.Size x)(hy:z.Size y)(ha:z.K2 A):
  (z.card s x y A).Stock (x+y-s.mu) ((z.card s x y A).fare z.tab):=by
 rw[<-z.qlD s x y A]
 exact Advert.mask (z.uI hs hx hy ha) (z.qlJ s hx hy ha)
  (z.Z8.add ((show StageSize.R.Mod 2 from Z5 _).mul z.Z8))
end Playhouse
end
section
open RankCircuits Square NSA Growth ScaleSeq
namespace Playhouse
section
variable(z:Playhouse){s:Slot}{x:(nF ℝ)}{A:z.Col}
lemma PZ:z.bar<=z.master:=le_self_pow₀ z.upper.1 (by decide)
lemma yr(v:View){w:Hy ℝ}(h:(z.raw v).d.Mod w):w<=z.master:=
 ((z.raw v).gaps_d.2.leftDrop h (z.raw v).gaps.2.2.1).trans z.PZ
lemma Wv(v:View):(z.raw v).slotCap<=z.master:=by
 have p:=(z.raw v).gaps_slotCap.2.2.scale_le
  (daS.trans (z.raw v).gaps_floorWide.1)
 exact p.trans (z.yr v (X5 (z.raw v).gaps_floorWide.2.2))
lemma fC(v:View)(hx:(z.raw v).Width x):z.Size x:=by
 exact⟨hx.1,z.yr v hx.2⟩
lemma B6(v:View)(ha:(z.raw v).CheapB A):z.K2 A:=by
 change(z.raw v).priceB A<=_;exact z.yr v ha
lemma TU(v:View)(h:(z.raw v).Live s):z.Spot s:=by
 have e:=z.Wv v;exact⟨h.2.2.trans e,h.1.trans e,h.2.1.trans e⟩
lemma qzB(v:View)(h:(z.raw v).Extra s):z.Spot s:=by
 unfold Params.Extra at h
 have m:(z.raw v).bigger.Mod (z.raw v).loft:=
  dcc.mp (show(z.raw v).basic.mid (z.raw v).bigger<(z.raw v).bigger from(Scale.mid_gap (z.raw v).gaps_bigger.1).2).le
 exact⟨h.1.trans (((z.raw v).gaps_bigger.2.leftDrop m (z.raw v).gaps.2.2.1).trans z.PZ),
  h.2.2.trans (z.Wv v),h.2.1⟩
lemma nX:∃t:Arr z.Pod Quota, ∃u:Arr Quota z.Pod,
  (∀i,t (u i)=i)/\(∀j,u (t j)=j):=by
 have h:=z.pad;revert h;refine(askSt (aB (aB pS z.p) (EjN 14)) _).use ?_;rintro _ h;exact⟨Fin.cast h,Fin.cast h.symm,λ _=>by simp,λ _=>by simp⟩
def H5:Arr z.Pod Quota:=z.nX.choose
def seat:Arr Quota z.Pod:=z.nX.choose_spec.choose
@[simp] theorem zHG (j):z.H5 (z.seat j)=j:=
 z.nX.choose_spec.choose_spec.1 j
@[simp] theorem Wn (j):z.seat (z.H5 j)=j:=
 z.nX.choose_spec.choose_spec.2 j
variable(c:Quote)(a:z.high.Cart)
def cart:Advert z:=
 (by refine(imB1 (aB (aB (aB (aB (aB pS z.p) (EjN 14)) c) a) z.H5) _).pick ?_
     exact λρ=>⟨λ _=>ρ.1.1.2.x,ρ.1.1.2.y,ρ.1.1.2.s,λj=>ρ.1.2 (ρ.2 j)⟩)
@[simp] theorem kw(j):(z.cart c a).x j=c.x:=by(refine(askSt (aB (aB (aB (aB (aB (aB pS z.p) (EjN 14)) c) a) z.H5) j) _).use ?_;intro _);rfl
@[simp] theorem yI:(z.cart c a).y=c.y:=by(refine(askSt (aB (aB (aB (aB (aB pS z.p) (EjN 14)) c) a) z.H5) _).use ?_;intro _);rfl
@[simp] theorem GF:(z.cart c a).s=c.s:=by(refine(askSt (aB (aB (aB (aB (aB pS z.p) (EjN 14)) c) a) z.H5) _).use ?_;intro _);rfl
@[simp] theorem qeT(j):(z.cart c a).A j=a (z.H5 j):=by(refine(askSt (aB (aB (aB (aB (aB (aB pS z.p) (EjN 14)) c) a) z.H5) j) _).use ?_;intro _);rfl
variable{c a}
lemma CM(hc:z.high.Client c)(ha:z.high.Filled c a):
  (z.cart c a).Fit:=by
 simp only[Advert.Fit,kw,yI,GF,qeT];have s:=z.TU .high hc.live;obtain⟨x,y⟩:=hc.wide rfl;have h:=z.fC .high y.1
 exact⟨λ _=>z.fC .high x.1,h.1,h.2,s.1,s.2.1,s.2.2,
  λ _=>z.B6 .high ((ha _).cheap hc y)⟩
end
variable{z:Playhouse}{c:Quote}{a:z.high.Cart}
open NumberField
lemma qay(P:Production)(x y:ℝ)(s:Stamp)(a:P.toScenery.Cols)(pn:0<(P.n:ℝ))(hy:0<=y)(ok:∀j σ,Integral (a j σ))(fit:∀j,x+(⨆ σ,rowHt (a j σ))/P.n<=y):
   (⟨λ _=>x,y,s,a⟩:Flyer P.toScenery).room 1 y:=by
 have h x:P.raw x<=P.n*x:=by
   unfold Scenery.raw;gcongr;apply dcj;unfold Scenery.fold;positivity
 refine⟨⟨one_ne_zero,λj σ=> ?_⟩,TZ (db5 _) hy,
   λj σ=> ?_,?_⟩
 · rw[show((1:𝓞 P.K):P.K)=1 from rfl,one_smul]
   exact ok j σ
 · rw[show((1:𝓞 P.K):P.K)=1 from rfl,one_smul]
   change P.raw x+rowHt (a j σ)<=_;have f:=fit j;rw[<-le_sub_iff_add_le',div_le_iff₀' pn] at f
   refine(CZ (h _) ((le_ciSup
    (Set.finite_range (λi=>rowHt (a j i))).bddAbove σ).trans f)).trans_eq ?_
   change P.n*x+P.n*(y-x)=P.n*y;ring
 · rw[show((1:𝓞 P.K):P.K)=1 from rfl,house_one,add_zero]
   exact h _
lemma ql0(hc:z.high.Client c)(ha:z.high.Filled c a):
   (z.cart c a).clear\/(z.high.Dyad c.s/\(z.cart c a).Sr):=by
 have k(A:z.Col) (b:z.high.Buys c A):
     A=0\/(z.high.Dyad c.s/\c.x+z.high.htB A<=c.y):=by
   rcases b with e | ⟨B,rfl,d,_,l⟩
   ·exact .inl e
   · refine .inr ⟨d,(CZ AY (z.high.qjp B)).trans ?_⟩
     rw[GV (z.high.logSize _),<-ddv];exact(YZ (inv_pos.mpr (castEj_pos 0)).le).trans l
 by_cases h:∀i,a i=0
 · left;(revert h;refine(askSt (aB (aB (aB (aB (aB pS z.p) (EjN 14)) c) a) z.H5) _).use ?_;rintro⟨⟨⟨⟨⟨_,P⟩,q⟩,c⟩,a⟩,u⟩ h)
   exact funext λj=>h _
 right
 obtain⟨i,h⟩:=not_forall.mp h;obtain⟨t,l⟩:=(k _ (ha i)).resolve_left h;refine⟨t,?_⟩;have w:c.x<=c.y:=(YZ (z.high.htB_nonneg _)).trans l;have ok(i):=(ha i).ok
 have r i:c.x+z.high.htB (a i)<=c.y:=by
   rcases k _ (ha i) with e|d
   · rwa[e,z.high.htB_zero,add_zero]
   ·exact d.2
 have v:=z.np;have y:=(hc.wide rfl).2.1.1
 (revert r;revert ok;revert y;revert v;refine(askSt (aB (aB (aB (aB (aB pS z.p) (EjN 14)) c) a) z.H5) _).use ?_;rintro⟨⟨⟨⟨⟨_,P⟩,q⟩,c⟩,a⟩,u⟩ v y ok r)
 exact qay P c.x c.y c.s (λj=>a (u j)) v y (λj=>ok (u j)) (λj=>r (u j))
lemma qdr{K I:Type}[Field K][NumberField K][Fintype I][DecidableEq I]{A T:Matrix I I K}{m n:ℕ}(h:Integral A)(dv:m ∣ n)(he:T=(n:K)•(1:Matrix I I K)):
  Rect.Blurred (T*A) m:=by
 subst T;rw[smul_mul_assoc,FU];exact Rect.blurred_multiple h dv
open Classical in
lemma qhP(P:Production)(p:Nat.Primes)(m d:ℕ)(B T:Gal(P.K/ℚ)->Matrix P.L P.L P.K)(hf:Finite P.L)(ok:∀σ,Integral (B σ))(dv:p.val^m ∣ d)(scale:∀σ,T σ=(d:P.K)•(1:Matrix P.L P.L P.K)):
  letI:=Fintype.ofFinite P.L
  ∀σ,Rect.Blurred ((T*B) σ) (p.val^m):=by
 letI:=Fintype.ofFinite P.L
 intro σ;exact qdr (ok σ) dv (scale σ)
open NSA.ShelfModel NSA.Transfer NSA.Transfer.Prog NSA.Tiny
lemma qiP{j:ShelfModel.Stage}{k:NF}{G L:Obj.{0}}[h:HFinite L]{K:Sample->StationField}{g l:Sample->Type}{T B:Arr G (k.mat L L)}{t b:∀i,g i->Matrix (l i) (l i) (K i).K}(hk:rR j k K)(hg:rR j G g)(hl:rR j L l)(ht:rR j T t)(hb:rR j B b)(hf:∀i,Finite (l i)):
  rR j (T*B) (λi=>letI:=hf i;letI:=Fintype.ofFinite (l i);t i*b i):=by
 exact zr (models_assumeProof ((ρ:((ρ:((_:((_:((_:PUnit.{1})×(StationField)))×(Type 0)))×(Type 0)))×(ρ.1.2->Matrix ρ.2 ρ.2 ρ.1.1.2.K)))×(ρ.1.1.2->Matrix ρ.1.2 ρ.1.2 ρ.1.1.1.2.K)) (λρ=>Finite ρ.1.1.2) (IsHFinite L) _ h.out _ hf (zm (zm (zm (zm (zm zk hk) hg) hl) ht) hb))
open Classical in
set_option maxHeartbeats 96000 in
lemma qkw(B T:z.Col)(p:HPrime)(m d:nF ℕ)
  {j:NSA.ShelfModel.Stage} {P:Sample->Production} {R:Sample->Nat.Primes} {M D:Sample->ℕ}
  {X Y:∀i,Gal((P i).K/ℚ)->Matrix (P i).L (P i).L (P i).K}
  (hp:rR j z.p P) (hb:rR j B X) (ht:rR j T Y)
  (hp':rR j p R) (hm':rR j m M) (hd:rR j d D)
  (ok:z.high.OkB B)
  (dv:(by refine Pin21.pred (aB (aB (aB pS p) m) d) ?_;exact λt=>t.1.1.2.val^t.1.2 ∣ t.2))
  (scale:(by refine Pin21.pred (aB (aB (aB pS z.1) T) d) ?_;exact λt=>∀σ,t.1.2 σ=(t.2:t.1.1.2.K)•(1:Matrix t.1.1.2.L t.1.1.2.L t.1.1.2.K))):
  (by refine Pin21.pred (aB (aB (aB (aB pS z.1) (T*B)) p) m) ?_;exact λt=>∀σ:Gal(t.1.1.1.2.K/ℚ),Rect.Blurred (t.1.1.2 σ) (t.1.2.val^t.2)):=by
 have u:rR j (pH z.p) (λi=>(P i).toScenery):=by exact zr (zm zk hp)
 have l:rR j z.high.k (λi=>(P i).toScenery.toStationField):=by exact zr (zm zk u)
 have s:rR j z.high.L (λi=>(P i).L):=by exact zt (zm zk u)
 have q:=qiP (k:=z.high.k) (G:=z.high.k.Gal) (L:=z.high.L) (T:=T) (B:=B)
  l (NF.rep_Gal l) s ht hb (λi=>inferInstance)
 have w:Tr j (z.high.OkB B) (λi=>∀σ,Integral (X i σ)):=by
  refine tr_all z.high.k.Gal _ (λσ=>z.high.OK (B σ)) (λi σ=>Integral (X i σ))
    (NF.rep_Gal l) ?_
  intro σ r y h
  exact NF.rep_OK (l.reidx r) (s.reidx r) (s.reidx r)
   (P8 ((NF.rep_Gal l).reidx r) ((NF.rep_mat l s s).reidx r) (hb.reidx r) h)
 have o:=w.mp ok
 have v:=(tr_readProp ((_:(_:(_:Unit)×Nat.Primes)×ℕ)×ℕ)
  (λt=>t.1.1.2.val^t.1.2 ∣ t.2) _ (λi=>⟨⟨⟨(),R i⟩,M i⟩,D i⟩)
  (zm (zm (zm zk hp') hm') hd)).mp dv
 have e:=(tr_readProp ((_:(t:(_:Unit)×Production)×(Gal(t.2.K/ℚ)->Matrix t.2.L t.2.L t.2.K))×ℕ)
  (λt=>∀σ,t.1.2 σ=(t.2:t.1.1.2.K)•(1:Matrix t.1.1.2.L t.1.1.2.L t.1.1.2.K)) _
  (λi=>⟨⟨⟨(),P i⟩,Y i⟩,D i⟩)
  (zm (zm (zm zk hp) ht) hd)).mp scale
 have x:=tr_readProp
  ((_:(_:(t:(_:Unit)×Production)×(Gal(t.2.K/ℚ)->Matrix t.2.L t.2.L t.2.K))×Nat.Primes)×ℕ)
  (λt=>∀σ:Gal(t.1.1.1.2.K/ℚ),Rect.Blurred (t.1.1.2 σ) (t.1.2.val^t.2))
  _ (λi=>⟨⟨⟨⟨(),P i⟩,letI:=Fintype.ofFinite (P i).L;Y i*X i⟩,R i⟩,M i⟩) (zm (zm (zm (zm zk hp) q) hp') hm')
 refine x.mpr ?_;refine(o.and (v.and e)).mono ?_;intro i f;exact qhP (P i) (R i) (M i) (D i) (X i) (Y i) inferInstance f.1 f.2.1 f.2.2
open Classical in
set_option maxHeartbeats 143000 in
lemma qhM(B T:z.Col)(p:HPrime)(m d:nF ℕ)
  (ok:z.high.OkB B)
  (dv:(by refine Pin21.pred (aB (aB (aB pS p) m) d) ?_;exact λt=>t.1.1.2.val^t.1.2 ∣ t.2))
  (scale:(by refine Pin21.pred (aB (aB (aB pS z.1) T) d) ?_;exact λt=>∀σ,t.1.2 σ=(t.2:t.1.1.2.K)•(1:Matrix t.1.1.2.L t.1.1.2.L t.1.1.2.K))):
  (by refine Pin21.pred (aB (aB (aB (aB pS z.1) (T*B)) p) m) ?_;exact λt=>∀σ:Gal(t.1.1.1.2.K/ℚ),Rect.Blurred (t.1.1.2 σ) (t.1.2.val^t.2)):=by
 let k:=pT pS z.p C2;let l:=aB k B;let r:=aB l T;let u:=pT r p C2;let v:=pT u m C2;let q:=pT v d C2;refine Exists.elim q.ok (λj hj=> ?_);refine Exists.elim hj (λs h=> ?_);exact qkw (z:=z) B T p m d h.1.1.1.1.1.2 h.1.1.1.1.2 h.1.1.1.2 h.1.1.2 h.1.2 h.2 ok dv scale
set_option maxHeartbeats 97000 in
lemma blur{p:HPrime}{m:(nF ℕ)}(hp:z.high.Has p)(mb:m<=z.high.booking){A:z.Col}(b:z.high.Buys c A):
   (by refine Pin21.pred (aB (aB (aB (aB pS z.1) A) p) m) ?_;exact(λR=>∀(σ:Gal(R.1.1.1.2.K/ℚ)),Rect.Blurred (R.1.1.2 σ) (R.1.2.val^R.2))):=by
 have j:(by refine Pin21.pred (aB (aB (aB pS p) m) z.high.bookingNum) ?_;exact λρ=>ρ.1.1.2.val^ρ.1.2 ∣ ρ.2):=by
   (revert mb;revert hp;refine(askSt (aB (aB (aB (aB pS z.p) p) m) (Params.floorWide (high z))) _).use ?_;rintro⟨⟨⟨⟨_,P⟩,p⟩,m⟩,h⟩ hp mb)
   exact(pow_dvd_pow _ mb).trans (Finset.dvd_prod_of_mem (λp:Nat.Primes=>p.val ^ ⌈h*(P.n:ℝ)⌉₊) hp)
 rcases b with rfl | ⟨B,rfl,_,ok,_⟩
 · (refine(askSt (aB (aB (aB pS z.p) p) m) _).use ?_;rintro⟨⟨_,p⟩,m⟩);exact λ _=>Rect.blurred_zero _
 · classical
   refine qhM B (z.high.vert (z.high.natMat z.high.bookingNum)) p m _ ok j ?_;refine(askSt (aB (aB pS z.p) z.high.bookingNum) _).use ?_;exact λ _ _=>rfl
set_option maxHeartbeats 156000 in
lemma qlW(hc:z.high.Client c)(ha:z.high.Filled c a){p:HPrime}(hp:z.high.Has p){r:(nF ℝ)}(cp:z.coupon c.s p r):
   (z.cart c a).qcG p r:=by
 obtain⟨m,g,j,l⟩:=cp;have f:=l.trans (MX (hc.wide rfl).2.2 z.np.le)
 have b:(by refine Pin21.pred (aB (aB (aB (aB (aB pS z.p) (EjN 14)) a) p) m) ?_;exact(λR=>∀i (σ:Gal(R.1.1.1.1.2.K/ℚ)),Rect.Blurred (R.1.1.2 i σ) (R.1.2.val^R.2))):=by
   have v i:=blur hp j (ha i);revert v;let C:=aB (aB (aB (aB (aB pS z.p) (EjN 14)) a) p) m
   have h:Val C Quota (λt=>Fin t.1.1.1.2):=
     ⟨λw=>rep_hfin w.1.1.1.2⟩
   refine(askSt C _ (d:=by
     constructor;apply impV
     · refine everyV (C:=C) (a:=λt=>Fin t.1.1.1.2) (q:=λt=>∀σ:Gal(t.1.1.1.1.1.2.K/ℚ),
         Rect.Blurred (t.1.1.1.2 t.2 σ) (t.1.1.2.val^(t.1.2:ℕ)))
         h ?_
       intro i;apply laterV;apply W4;apply Y1
       · apply dab
         · apply dab
           ·exact dab dac qh5
           · apply daj
             repeat' first
               | apply dac | apply dab | apply daY
               | exact OAI.NumberTheory.RankCircuits.NSA.Pin21.here | exact dbs | exact dbF
               | exact qh3
               | exact qh4
               | exact qh5
               | apply daj | rfl
         ·exact C3
       ·exact L2
       ·rfl
     · apply W4
       exact selfModelB1)).use ?_
   intro t v;exact v
 (revert b;revert f;revert g;refine(askSt (aB (aB (aB (aB (aB (aB (aB (aB pS z.p) (EjN 14)) c) a) z.H5) p) m) r) _).use ?_;rintro⟨⟨_,m⟩,r⟩ g f b)
 exact⟨m,g,f,λ _=>b _⟩
lemma jw:(z.cart c a).saleCredit=z.high.cashBound c:=by
 rw[Advert.saleCredit,yI,GF,z.coeff_eq];rfl
set_option maxHeartbeats 125000 in
lemma qfW(f:Advert z)(save:Arr hPrimes (nF ℝ))(b:∀p,z.high.Has p->f.qcG p (save p)):
   f.Discount (hsumOn z.primes (λp=>save p)):=by
 let C:=aB (aB (aB pS z.p) f) save;have k:Val C hPrimes (λ _=>Nat.Primes):=C2
 have l:Val C (HMeasure.count z.primes) (a:=λ _=>FMeasure Nat.Primes)
     (λt=>FMeasure.count t.1.1.2.primes):=by
   repeat' first
     | apply K1 | apply Y1 | apply W1
     | exact k | exact C3 | exact C2 | rfl
 have r:Val C (hsumOn z.primes (λp=>save p)) (a:=λ _=>ℝ)
     (λt=>(FMeasure.count t.1.1.2.primes).eval (λp=>t.2 p)):=by
   refine evalAt (C:=C) (a:=λ _=>Nat.Primes)
     (F:=λt=>t.1.2 t.2) k l ?_
   intro x;constructor;intro j s h;exact P8 (rep_std j Nat.Primes) (rep_std j ℝ) h.1.2 h.2
 revert b
 refine(askAt C _ (d:=by
   constructor;apply impV
   · refine everyV (C:=C) (a:=λ _=>Nat.Primes)
       (q:=λt=>t.2∈t.1.1.1.2.primes->Flyer.saleCredit t.1.1.2 t.2 (t.1.2 t.2)) k ?_
     intro x;apply laterV
     · apply impV
       all_goals
         repeat' first
           | apply dde | apply dac | apply dab | apply daY
           | exact OAI.NumberTheory.RankCircuits.NSA.Pin21.here | exact dbs | exact dbF | exact qh3
           | apply evalAt | apply K1 | apply mapV | apply mapV₂ | apply C2 | rfl
     ·rfl
   · apply W4
     apply Y1
     ·exact Y1 (Y1 W1 C3) L2
     ·exact r)).use ?_
 rintro⟨⟨⟨_,P⟩,f⟩,save⟩ b;exact⟨save,b,rfl⟩
set_option maxHeartbeats 105000 in
lemma ql4[z.OffBook][PrismAPI](sale:z.M9)(hc:z.high.Client c)(ha:z.high.Filled c a):
   (z.cart c a).Stock (z.cart c a).earn (z.high.cashBound c):=by
 rw[<-jw (a:=a)];have y:=(hc.wide rfl).2.2;have j:=z.CM hc ha
 rcases ql0 hc ha with clear | ⟨d,ok⟩
 · refine Advert.direct j clear ?_
   rw[yI];exact z.high.gaps_floorWide.1.le.trans y
 · obtain⟨h,k,l⟩:=sale _ hc.live d
   refine Advert.clearance j ?_ ?_ ok
     (d:=hsumOn z.primes (λp=>h p)) ?_ ?_
   ·rw[GF,yI];exact hc.live.lt.le.trans y
   ·rw[GF];exact d
   ·exact qfW (z.cart c a) h (λp hp=>qlW hc ha hp (k p hp))
   ·rwa[GF]
end Playhouse
namespace Advert
variable{z:Playhouse}(f:Advert z)
structure Keeps (v:View) (k:z.Ticket) (e h:(nF ℝ)):Prop where
 stamp:f.Print k
 rate:(lE v.level.v e ((z.I0 v).rate ((z.I0 v).mask k)))
 cost:(lE v.level.v ((z.I0 v).cost ((z.I0 v).mask k)) h)
variable[PrismAPI][z.OffBook]
def look(e h:(nF ℝ)):z.Ticket:=f.index e h z.f6
lemma Stock.keeps{f:Advert z}{e h}(s:f.Stock e h)(v:View):
   f.Keeps v (f.look e h) e h:=by
 let k:=f.look e h
 have a:z.rate k<=(z.I0 v).rate ((z.I0 v).mask k)+z.F1⁻¹:=by
   (refine(askSt (aB (aB pS z.p) k) _).use ?_;rintro⟨⟨_,P⟩,k⟩);exact P.cast.quality.mask_rate _
 have b:(z.I0 v).cost ((z.I0 v).mask k)<=z.fee k+z.F1⁻¹:=by
   (refine(askSt (aB (aB pS z.p) k) _).use ?_;rintro⟨⟨_,P⟩,k⟩);exact P.cast.quality.mask_cost _
 obtain⟨_,p,l,r⟩:=s;change(lE Ceiling.v e (z.rate k)) at l;change(lE Ceiling.v (z.fee k) h) at r;change f.Keeps v k _ _;refine⟨p, ?_, ?_⟩
 · refine(l.shrink v.range.2).trans ?_
   apply AlmostLE.relax (z.JC.invTiny.shrink v.range.2) z.K5.1.le;linarith only[a]
 · refine dd3 ?_ (r.shrink v.range.2)
   apply AlmostLE.relax (z.JC.invTiny.shrink v.range.2) z.K5.1.le;linarith only[b]
end Advert
namespace Playhouse
variable(z:Playhouse)[PrismAPI][z.OffBook]
def N3(x:(nF ℝ)):z.Ticket:=
 (z.cube x).look x 0
def Z6(s:Slot)(x y:(nF ℝ))(A:z.Col):z.Ticket:=
 let f:=z.card s x y A
 f.look (x+y-s.mu) (f.fare z.tab)
def xI(c:Quote)(a:z.high.Cart):z.Ticket:=
 (z.cart c a).look (z.cart c a).earn (z.high.cashBound c)
lemma qgP:∃g:Arr (nF ℝ) z.Tickets, ∀x,g x=z.N3 x:=by
 let i:=Classical.choice (Advert.DH z.f6);let A:z.Col:=0;let s:Slot:=default;let c:=aB (aB (aB (aB pS z.p) i) s) A
 let g:Arr (nF ℝ) z.Tickets:=by
  refine(imB1 c _).pick ?_
  exact λt x=> @Program.index t.1.1.1.2.toProgram ⟨t.1.1.2⟩
   (Flyer.single t.1.1.1.2.toScenery t.1.2 x 0 t.2) x 0
 refine⟨g,λx=> ?_⟩;refine(askSt (aB c x) _).use ?_;intro _;rfl
lemma qOv:lL z.N3:=by
 obtain⟨g,h⟩:=z.qgP;rw[<-funext h];exact G4 _
lemma ZM(v:View){x}(hx:z.Size x):
  (z.cube x).Keeps v (z.N3 x) x 0:=
 (z.Ny hx).keeps v
lemma BM(v:View){s x y A}(hs:z.Spot s)(hx:z.Size x)(hy:z.Size y)(hA:z.K2 A):
  (z.card s x y A).Keeps v (z.Z6 s x y A)
   (x+y-s.mu) ((z.card s x y A).fare z.tab):=
 (z.qlM hs hx hy hA).keeps v
lemma Na(sale:z.M9)(v:View){c a}(hc:(z.raw v).Client c)(ha:(z.raw v).Filled c a):
  (z.cart c a).Keeps v (z.xI c a) (z.cart c a).earn (z.high.cashBound c):=
 (ql4 sale hc ha).keeps v
end Playhouse
end
end OAI.NumberTheory.EllipticRank.Casting
end
noncomputable section
open OAI.NumberTheory.EllipticRank.Forge(qh3 qh4 qh5 qh6)
open OAI.NumberTheory.RankCircuits renaming NSA.Legal-> lL,NSA.Pin21.adB1-> aB,NSA.Pin21.ask-> aA,NSA.Pin21.askWire-> aW,NSA.Pin21.prev-> pR,NSA.Pin21.start-> pS,NSA.Rep-> rR
namespace OAI.NumberTheory.EllipticRank.Casting
open RankCircuits.NSA.Pin21
section
open RankCircuits Square
section
open Gate Gems FQ NSA Growth HX ScaleSeq
open scoped Performance
namespace Run
variable(z:Run)
lemma zAB:
  (by refine(im (ad (ad (ad pS z.p) z.B0.val) z.panel) _).pick ?_;exact(λR=>Gems.Shape.vol (Production.Panel.Sock R.2)))=z.Z0*(z.view.volume+z.view.volume):=by
 (refine(aA (ad (ad (ad pS z.p) z.B0.val) z.panel) _).use ?_;rintro⟨⟨⟨_,P⟩,S⟩,F⟩)
 exact qc3 P S F
abbrev Sock:z.Reg:=
 ⟨(by refine(im (ad (ad (ad pS z.p) z.B0.val) z.panel) _).pick ?_;exact(λR=>Production.Panel.Sock R.2)),by
   unfold FQ.Input.Active
   have e:z.feed.vol (by refine(im (ad (ad (ad pS z.p) z.B0.val) z.panel) _).pick ?_;exact(λρ=>Production.Panel.Sock ρ.2))=(by refine(im (ad (ad (ad pS z.p) z.B0.val) z.panel) _).pick ?_;exact(λρ=>Gems.Shape.vol (Production.Panel.Sock ρ.2))):=by(refine(aA (aB (aB (aB pS z.p) z.B0.val) z.panel) _ (d:=?_)).use ?_;(constructor;(apply eqV;exact(K1 (Y1 (Y1 W1 (K1 (Y1 W1 C3) rfl vT)) (K1 (Y1 (Y1 (Y1 W1 C3) L2) here) rfl vT)) rfl vT);exact(K1 (Y1 (Y1 (Y1 W1 C3) L2) here) rfl vT)));intro _);rfl
   rw[e,z.zAB]
   exact z.O2.2.2.mul (z.view.quS.2.2.2.add z.view.quS.2.2.2)⟩
def spool(a:z.Path):z.Via z.Sock z.B0:=
 (by refine(im (ad (ad (ad (ad pS z.p) z.B0.val) z.panel) a) _).pick ?_;exact(λR=>Production.Panel.spool R.1.2 R.2))
def lot(k:z.Ticket):z.Pool z.Sock:=
 (by refine(im (ad (ad (ad (ad pS z.p) z.B0.val) z.panel) k) _).pick ?_;exact(λR=>Production.Panel.lot R.1.2 R.2))
lemma qcs(P:Production)(S:P.Shape)(F:P.Panel S)(k:P.U):
  ((F.lot k).l.size:ℝ)=Nat.card F.T:=by
 letI:=Fintype.ofFinite F.T
 rw[Nat.card_eq_fintype_card];rfl
lemma OO(k):z.feed.Fine (z.lot k):=by
 have e:z.feed.countOre (z.lot k)=z.Z0:=by
  (refine(aA (aB (aB (aB (aB pS z.p) z.B0.val) z.panel) k) _ (d:=?_)).use ?_;(constructor;(apply eqV;(apply K1;(apply Y1;(apply Y1;(apply Y1;apply W1;(apply K1;(apply Y1;apply W1;(exact(pR C3)));rfl;rfl));(apply K1;(apply Y1;(apply Y1;(apply Y1;apply W1;(exact(pR C3)));(exact C3));(exact L2));rfl;rfl));(apply K1;(apply Y1;(apply Y1;(apply Y1;(apply Y1;apply W1;(exact(pR C3)));(exact C3));(exact L2));(exact here));rfl;rfl));rfl;rfl);(apply mapV;(apply K1;(apply Y1;apply W1;(apply Q2;(apply Y1;(apply Y1;(apply Y1;apply W1;(exact(pR C3)));(exact C3));(exact L2))));rfl;rfl))));rintro⟨⟨⟨⟨_,P⟩,S⟩,F⟩,k⟩)
  exact qcs P S F k
 unfold FQ.Input.Fine;rw[e];exact z.O2.2.2
abbrev cable(k:z.Ticket):z.C.Zone z.Sock:=z.press.useOre _ (z.OO k)
open NSA.Transfer NSA.Transfer.Prog
lemma qOj:lL z.cable:=by
 refine T4 λJ k hk=> ?_
 have h:Plot (λj=>z.lot (k j)):=by
  unfold lot;exact plot_read _ _ _ (plot_push _ _ (C4 _ J) hk)
 exact(((z.press.toMill.legal_useOre J).app (C4 z.Sock J)).app h).app
  (E5 λj=>z.OO (k j))
abbrev pull:z.Via z.Sock z.B0:=z.spool z.here
abbrev push:z.Via z.Sock z.B0:=z.spool z.there
abbrev both:z.Via z.Sock (Knobs.prod z.B0 z.B0):=
 z.pull.pair z.push
end Run
end
section
open NSA Growth HX ScaleSeq
open scoped Performance
namespace Run
variable(z:Run)
def splice(i:z.Voices):z.Via z.Sock z.view.zcm:=
 (by refine(imB1 (aB (aB (aB (aB pS z.p) z.B0.val) z.panel) i) _).pick ?_;exact(λR=>Production.Panel.pocket R.1.2 R.2))
def cC(i:z.Voices):z.Via z.B0 z.view.rawWire:=
 z.qhn i
abbrev zz1:z.Via z.view.zcm (Knobs.prod z.view.rawWire z.view.rawWire):=
 (z.view.pick 0).prod (z.view.pick 0)
open Gate Gems FQ NSA.Tiny NSA.Transfer NSA.ShelfModel
section
variable{j:NSA.ShelfModel.Stage}{t:Input}{P:Sample->Frame}{a b c:t.Reg}{A B C:∀i,Shape (P i).g}
lemma qdo(h:rR j t.f P)(ha:rR j a.val A):
  rR j (t.pair a a).val (λi=>(A i).prod (A i)):=by
 refine zr (Γ:=(ρ:(ρ:(_:PUnit.{1})×Frame)×Shape ρ.2.g)×Shape ρ.1.2.g)
  (s:=λi=>⟨⟨⟨(),P i⟩,A i⟩,A i⟩) ?_
 exact zm (zm (zm zk h) ha) ha
lemma qdl(h:rR j t.f P)(ha:rR j a.val A)(hb:rR j b.val B){f g:t.Map a b}{F G:∀i,(A i).Hom (B i)}(hf:rR j f F)(hg:rR j g G):
  rR j (@Knobs.Arr.pair t.knobs b b a f g) (λi=>(F i).prod (G i)):=by
 refine zr (Γ:=(ρ:(ρ:(ρ:(ρ:(ρ:(_:PUnit.{1})×Frame)×Shape ρ.2.g) ×
   Shape ρ.1.2.g)×Shape ρ.1.1.2.g)×ρ.1.1.2.Hom ρ.1.2)×ρ.1.1.1.2.Hom ρ.1.2)
  (s:=λi=>⟨⟨⟨⟨⟨⟨(),P i⟩,A i⟩,B i⟩,B i⟩,F i⟩,G i⟩) ?_
 exact zm (zm (zm (zm (zm (zm zk h) ha) hb) hb) hf) hg
lemma qdm(h:rR j t.f P)(ha:rR j a.val A)(hb:rR j b.val B){f:t.Map a b}{F:∀i,(A i).Hom (B i)}(hf:rR j f F):
  rR j (@Knobs.Arr.prod t.knobs a b a b f f) (λi=>(F i).prodMap (F i)):=by
 have k:rR j (t.pair a a).val (λi=>(A i).prod (A i)):=zr (zm (zm (zm zk h) ha) ha)
 have l:rR j (Knobs.fst (K:=t.knobs) a a)
   (λi=>LinearMap.fst (P i).g.𝕜 (A i).Sig (A i).Sig):=zr (zm (zm (zm zk h) ha) ha)
 have s:rR j (Knobs.snd (K:=t.knobs) a a)
   (λi=>LinearMap.snd (P i).g.𝕜 (A i).Sig (A i).Sig):=zr (zm (zm (zm zk h) ha) ha)
 exact qdl h k hb (qdj h k ha hb hf l) (qdj h k ha hb hf s)
end
open Gate Gems FQ NSA.Tiny NSA.Transfer NSA.ShelfModel
section
variable{j:NSA.ShelfModel.Stage}{P:Sample->Production}{S:∀t,(P t).Shape}{F:∀t,(P t).Panel (S t)}{i:z.Voices}{k:z.Ticket}{K:∀t,(P t).U}{I:∀t,(F t).T}
lemma qet(hp:rR j z.p P)(hs:rR j z.B0.val S)(hf:rR j z.panel F)(hk:rR j k K)(hi:rR j i I):
  Tr j (z.feed.oreProjects (z.lot k) (z.view.note (z.view.mask k)) (z.splice i))
   (λt=>FQ.Projects ((F t).lot (K t)) ((P t).masked (K t)) ((F t).pocket (I t))):=by
 have h:rR j z.feed.f (λt=>(P t).frame):=zr (zm zk hp);have r:rR j z.Sock.val (λt=>(F t).Sock):=zr (zm (zm (zm zk hp) hs) hf);have l:rR j z.view.padWire.val (λt=>(P t).Stereo (P t).shard):=zr (zm zk hp)
 have u:rR j z.view.zcm.val (λt=>(P t).VH):=by
  refine zr (Γ:=(ρ:(ρ:(_:PUnit.{1})×Frame)×Gems.Shape ρ.2.g)×Gems.Shape ρ.1.2.g)
   (s:=λt=>⟨⟨⟨(),(P t).frame⟩,(P t).Stereo (P t).shard⟩,(P t).Stereo (P t).shard⟩) ?_
  exact zm (zm (zm zk h) l) l
 have v:rR j (z.lot k) (λt=>(F t).lot (K t)):=zr (zm (zm (zm (zm zk hp) hs) hf) hk)
 have q:rR j (z.view.mask k) (λt=>Gate.Script.Mark.mask (t:=(P t).script) (some (K t))):=
  zr (zm (zm zk hp) hk)
 have w:rR j (z.view.note (z.view.mask k)) (λt=>(P t).masked (K t)):=zr (zm (zm zk hp) q);have x:rR j (z.splice i) (λt=>(F t).pocket (I t)):=zr (zm (zm (zm (zm zk hp) hs) hf) hi)
 refine NSA.Transfer.Prog.tr_readProp ((ρ:(ρ:(ρ:(ρ:(ρ:(_:Unit)×Frame)×Gems.Shape ρ.2.g) ×
  Gems.Shape ρ.1.2.g)×Bundle ρ.1.1.2.C ρ.1.2)×Bundle ρ.1.1.1.2.C ρ.1.2)×ρ.1.1.1.2.Hom ρ.1.1.2)
  (λR=>FQ.Projects R.1.1.2 R.1.2 R.2) _
  (λt=>⟨⟨⟨⟨⟨⟨(),(P t).frame⟩,(F t).Sock⟩,(P t).VH⟩,(F t).lot (K t)⟩,
   (P t).masked (K t)⟩,(F t).pocket (I t)⟩) ?_
 exact zm (zm (zm (zm (zm (zm zk h) r) u) v) w) x
end
lemma Wo(k i):
  (z.cable k).image (z.splice i)=z.NA z.v k:=
 z.press.proj_ingot (y:=z.view.note (z.view.mask k)) (z.OO k) _ (by
  let C:=aB (aB (aB (aB (aB pS z.p) z.B0.val) z.panel) k) i;obtain⟨j,t,h⟩:=C.ok
  exact finish _ _ (z.qet h.1.1.1.1.2 h.1.1.1.2 h.1.1.2 h.1.2 h.2)
   λ _=>Production.Panel.Lk ..)
lemma qdH{j:NSA.ShelfModel.Stage}{P:Sample->Production}{S:∀t,(P t).Shape}{F:∀t,(P t).Panel (S t)}{i:z.Voices}{I:∀t,(F t).T}(hp:rR j z.p P)(hs:rR j z.B0.val S)(hf:rR j z.panel F)(hi:rR j i I):
   ((z.cC i).prod (z.cC i)).comp z.both=z.zz1.comp (z.splice i) ∧
   (z.cC i).comp z.pull=((Knobs.fst ..).comp z.zz1).comp (z.splice i):=by
 have h:rR j z.feed.f (λt=>(P t).frame):=zr (zm zk hp);have u:rR j z.Sock.val (λt=>(F t).Sock):=zr (zm (zm (zm zk hp) hs) hf);have b:rR j z.view.padWire.val (λt=>(P t).Stereo (P t).shard):=zr (zm zk hp)
 have q:=qdo h b
 have c:rR j (z.splice i) (λt=>(F t).pocket (I t)):=zr (zm (zm (zm (zm zk hp) hs) hf) hi);have d:rR j (z.cC i) (λt=>(F t).ear (I t)):=zr (zm (zm (zm (zm zk hp) hs) hf) hi);have k:rR j z.view.rawWire.val (λt=>(P t).Rim):=zr (zm zk hp);have w:rR j (0:z.view.Pad) (λt=>(0:(P t).Pad)):=zr (zm zk hp);have x:rR j z.here (λt=>(Sum.inl 0:(P t).Path)):=zr (zm (zm zk hp) w);have y:rR j z.there (λt=>(Sum.inr 0:(P t).Path)):=zr (zm (zm zk hp) w)
 have e:rR j z.pull (λt=>(F t).spool (.inl 0)):=zr (zm (zm (zm (zm zk hp) hs) hf) x);have n:rR j z.push (λt=>(F t).spool (.inr 0)):=zr (zm (zm (zm (zm zk hp) hs) hf) y);have m:rR j (z.view.pick 0) (λt=>Scenery.pick (P t).toScenery (P t).shard 0):=zr (zm (zm zk hp) w)
 letI sm (t:Sample):Module (P t).frame.g.𝕜 (F t).Sock.Sig:=(F t).Sock.mod
 letI rm (t:Sample):Module (P t).frame.g.𝕜 (P t).Rim.Sig:=(P t).Rim.mod
 have o:rR j (Knobs.fst (K:=z.feed.knobs) z.view.rawWire z.view.rawWire)
    (λt=>LinearMap.fst (P t).frame.g.𝕜 (P t).Rim.Sig (P t).Rim.Sig):=zr (zm (zm (zm zk h) k) k)
 have s:=qdo h k
 have v:=qdm h b k m;constructor
 · have l:=qdj h u (qdo h hs) s (qdm h hs k d) (qdl h u hs e n)
   have r:=qdj h u q s v c;refine(l.eq_iff r).mpr (Filter.Eventually.of_forall λt=> ?_);apply LinearMap.ext;intro a;apply Prod.ext
   ·exact(F t).BH (.inl 0) (I t) a
   ·exact(F t).BH (.inr 0) (I t) a
 · have l:=qdj h u hs k d e
   have r:=qdj h u q k (qdj h q s k o v) c;refine(l.eq_iff r).mpr (Filter.Eventually.of_forall λt=> ?_);apply LinearMap.ext;intro a;exact(F t).BH (.inl 0) (I t) a
lemma zCi(i):
  ((z.cC i).prod (z.cC i)).comp z.both=z.zz1.comp (z.splice i):=by
 let C:=aB (aB (aB (aB pS z.p) z.B0.val) z.panel) i;obtain⟨j,t,h⟩:=C.ok;exact(z.qdH h.1.1.1.2 h.1.1.2 h.1.2 h.2).1
lemma zCj(i):
  (z.cC i).comp z.pull =
   ((Knobs.fst ..).comp z.zz1).comp (z.splice i):=by
 let C:=aB (aB (aB (aB pS z.p) z.B0.val) z.panel) i;obtain⟨j,t,h⟩:=C.ok;exact(z.qdH h.1.1.1.2 h.1.1.2 h.1.2 h.2).2
lemma zCw(k i):
  ((z.cable k).image z.both).image ((z.cC i).prod (z.cC i))=z.pins z.v k:=by
 rw[<-dbv,zCi,dbv,Wo]
lemma zCv(k i):
  ((z.cable k).image z.pull).image (z.cC i)=z.pin z.v k:=by
 rw[<-dbv,zCj,dbv,Wo,dbv]
end Run
namespace Playhouse
variable(z:Playhouse)(v:View)
abbrev m3(r:Rack):Run:=⟨z,v,r⟩
def LH:(z.m3 v .solo).Voices:=(by refine(imB1 (aB pS z.p) _).pick ?_;exact(λR=>()))
lemma zCk:(z.m3 v .solo).cC (z.LH v)=Knobs.id _:=by
 (refine(aW (aB pS z.p) _ (d:=?_)).use ?_;(constructor;exact(eqV (K1 (Y1 (Y1 (Y1 (Y1 W1 YH) (K1 (Y1 W1 YH) rfl vT)) (K1 (Y1 W1 YH) rfl vT)) (K1 (Y1 W1 YH) rfl vT)) rfl vT) (K1 (Y1 (Y1 W1 (K1 (Y1 W1 YH) rfl vT)) (K1 (Y1 W1 YH) rfl vT)) rfl vT)));intro _);apply LinearMap.ext;intro;rfl
private def qcR(P:Production):P.VH.Hom P.zAZ.Sock:=
 LinearMap.pi λ(_:Unit)=>LinearMap.id
def Jm:
  (z.m3 v .solo).Via (z.I0 v).zcm (z.m3 v .solo).Sock:=
 (by refine(imB1 (aB pS z.1) _).pick ?_;exact(λR=>qcR R.2))
open Gate Gems FQ NSA.Tiny NSA.Transfer NSA.ShelfModel
lemma qhH{j:NSA.ShelfModel.Stage}{P:Sample->Production}(h:rR j z.p P):
  (z.Jm v).comp ((z.m3 v .solo).splice (z.LH v))=Knobs.id _:=by
 have k:rR j (z.input v).f (λt=>(P t).frame):=zr (zm zk h);have q:rR j (z.I0 v).padWire.val (λt=>(P t).Stereo (P t).shard):=zr (zm zk h)
 have w:=Run.qdo k q
 have r:rR j (z.m3 v .solo).B0.val (λt=>(P t).Rim):=zr (zm zk h);have u:rR j (z.m3 v .solo).panel (λt=>(P t).zAZ):=zr (zm zk h);have l:rR j (z.m3 v .solo).Sock.val (λt=>(P t).zAZ.Sock):=zr (zm (zm (zm zk h) r) u);have x:rR j (z.LH v) (λt=>()):=zr (zm zk h)
 have y:rR j ((z.m3 v .solo).splice (z.LH v)) (λt=>(P t).zAZ.pocket ()):=
  zr (zm (zm (zm (zm zk h) r) u) x)
 have b:rR j (z.Jm v) (λt=>qcR (P t)):=zr (zm zk h)
 have c:rR j (Knobs.id (K:=(z.input v).knobs) (z.m3 v .solo).Sock)
   (λt=>(LinearMap.id:(P t).zAZ.Sock.Hom (P t).zAZ.Sock)):=by
  refine zr (Γ:=(ρ:(_:PUnit.{1})×Frame)×Shape ρ.2.g)
   (s:=λi=>⟨⟨(),(P i).frame⟩,(P i).zAZ.Sock⟩) ?_
  exact zm (zm zk k) l
 exact((Run.qdj k l w l b y).eq_iff c).mpr (Filter.Eventually.of_forall λi=>rfl)
lemma zqc(k):
  (z.NA v k).image (z.Jm v)=(z.m3 v .solo).cable k:=by
 have e:(z.Jm v).comp ((z.m3 v .solo).splice (z.LH v))=Knobs.id _:=by
  obtain⟨j,P,h⟩:=exists_rep_hy z.p;exact z.qhH v h
 rw[<-(z.m3 v .solo).Wo k (z.LH v),<-dbv,e,dcx]
lemma zA6(k):
  ((z.m3 v .solo).cable k).image (z.m3 v .solo).both=z.pins v k:=by
 have h:=(z.m3 v .solo).zCw k (z.LH v)
 have e:
   ((z.m3 v .solo).cC (z.LH v)).prod ((z.m3 v .solo).cC (z.LH v)) =
    Knobs.id _:=by
  (refine(aW (aB pS z.p) _ (d:=?_)).use ?_;(constructor;exact(eqV (K1 (Y1 (Y1 (Y1 (Y1 (Y1 (Y1 W1 (K1 (Y1 W1 YH) rfl vT)) (K1 (Y1 (Y1 (Y1 W1 (K1 (Y1 W1 YH) rfl vT)) (K1 (Y1 W1 YH) rfl vT)) (K1 (Y1 W1 YH) rfl vT)) rfl vT)) (K1 (Y1 W1 YH) rfl vT)) (K1 (Y1 W1 YH) rfl vT)) (K1 (Y1 (Y1 (Y1 (Y1 (Y1 (Y1 W1 (K1 (Y1 W1 YH) rfl vT)) (K1 (Y1 (Y1 (Y1 W1 (K1 (Y1 W1 YH) rfl vT)) (K1 (Y1 W1 YH) rfl vT)) (K1 (Y1 W1 YH) rfl vT)) rfl vT)) (K1 (Y1 W1 YH) rfl vT)) (K1 (Y1 W1 YH) rfl vT)) (K1 (Y1 (Y1 (Y1 (Y1 W1 YH) (K1 (Y1 W1 YH) rfl vT)) (K1 (Y1 W1 YH) rfl vT)) (K1 (Y1 W1 YH) rfl vT)) rfl vT)) (K1 (Y1 (Y1 (Y1 W1 (K1 (Y1 W1 YH) rfl vT)) (K1 (Y1 W1 YH) rfl vT)) (K1 (Y1 W1 YH) rfl vT)) rfl vT)) rfl vT)) (K1 (Y1 (Y1 (Y1 (Y1 (Y1 (Y1 W1 (K1 (Y1 W1 YH) rfl vT)) (K1 (Y1 (Y1 (Y1 W1 (K1 (Y1 W1 YH) rfl vT)) (K1 (Y1 W1 YH) rfl vT)) (K1 (Y1 W1 YH) rfl vT)) rfl vT)) (K1 (Y1 W1 YH) rfl vT)) (K1 (Y1 W1 YH) rfl vT)) (K1 (Y1 (Y1 (Y1 (Y1 W1 YH) (K1 (Y1 W1 YH) rfl vT)) (K1 (Y1 W1 YH) rfl vT)) (K1 (Y1 W1 YH) rfl vT)) rfl vT)) (K1 (Y1 (Y1 (Y1 W1 (K1 (Y1 W1 YH) rfl vT)) (K1 (Y1 W1 YH) rfl vT)) (K1 (Y1 W1 YH) rfl vT)) rfl vT)) rfl vT)) rfl vT) (K1 (Y1 (Y1 W1 (K1 (Y1 W1 YH) rfl vT)) (K1 (Y1 (Y1 (Y1 W1 (K1 (Y1 W1 YH) rfl vT)) (K1 (Y1 W1 YH) rfl vT)) (K1 (Y1 W1 YH) rfl vT)) rfl vT)) rfl vT)));intro _);rfl
 rwa[e,dcx] at h
lemma zA5(k):
  ((z.m3 v .solo).cable k).image (z.m3 v .solo).pull=z.pin v k:=by
 have h:=(z.m3 v .solo).zCv k (z.LH v);rwa[zCk,dcx] at h
lemma zCh(j:T0):
  ∃i,(z.m3 v .big).cC i=z.ear v j:=by
 exact Run.qhe z v j
lemma qiF(k j):
  (((z.m3 v .big).cable k).image (z.m3 v .big).both).image
   ((z.ear v j).prod (z.ear v j))=z.pins v k:=by
 obtain⟨i,e⟩:=z.zCh v j;rw[<-e];exact Run.zCw ..
lemma qiE(k j):
  (((z.m3 v .big).cable k).image (z.m3 v .big).pull).image (z.ear v j) =
   z.pin v k:=by
 obtain⟨i,e⟩:=z.zCh v j;rw[<-e];exact Run.zCv ..
end Playhouse
end
open Gate Gems FQ NSA Growth HX ScaleSeq
open scoped Performance
section
open scoped EllipticRank.FQ
namespace Run
variable(z:Run){R S T:z.Reg}
def Cue(x:z.Pool R):Prop:=(pred (aB (aB (aB pS z.toPlayhouse.1) R.1) x) (λQ=>Production.Cue Q.1.1.2 Q.2))
structure Feed (x:z.Pool R):Prop where
 fine:z.feed.Fine x
 cue:z.Cue x
abbrev rc(x:z.Pool R):z.C.Zone R:=z.press.ingot x
abbrev combine(x:z.Pool R)(y:z.Pool S):z.Pool (Knobs.prod (K:=z.feed.knobs) R S):=
 z.feed.prodOre x y
open NSA.Tiny NSA.Transfer NSA.ShelfModel
lemma qgy{j:NSA.ShelfModel.Stage}{P:Sample->Production}{A:∀i,(P i).Shape}{x:z.Pool R}{X:∀i,(P i).Ore (A i)}(hp:rR j z.p P)(ha:rR j R.val A)(hx:rR j x X):
  Tr j (z.Cue x) (λi=>(P i).Cue (X i)):=by
 refine NSA.Transfer.Prog.tr_readProp ((ρ:(ρ:(_:Unit)×Production)×Production.Shape ρ.2) ×
  Production.Ore ρ.1.2 ρ.2) (λρ=>Production.Cue ρ.1.1.2 ρ.2) _
  (λi=>⟨⟨⟨(),P i⟩,A i⟩,X i⟩) ?_
 exact zm (zm (zm zk hp) ha) hx
lemma qdv{j:NSA.ShelfModel.Stage}{P:Sample->Production}{S:∀t,(P t).Shape}{F:∀t,(P t).Panel (S t)}{k:z.Ticket}{K:∀t,(P t).U}(hp:rR j z.p P)(hs:rR j z.B0.val S)(hf:rR j z.panel F)(hk:rR j k K):
  Tr j (z.Cue (z.lot k)) (λt=>(P t).Cue ((F t).lot (K t))):=by
 have h:rR j z.Sock.val (λt=>(F t).Sock):=zr (zm (zm (zm zk hp) hs) hf);have l:rR j (z.lot k) (λt=>(F t).lot (K t)):=zr (zm (zm (zm (zm zk hp) hs) hf) hk);exact z.qgy hp h l
lemma dA(k:z.Ticket):z.Feed (R:=z.Sock) (z.lot k):=by
 refine⟨z.OO k, ?_⟩;let C:=aB (aB (aB (aB pS z.p) z.B0.val) z.panel) k;obtain⟨j,t,h⟩:=C.ok;exact finish _ _ (z.qdv h.1.1.1.2 h.1.1.2 h.1.2 h.2) λ _=>Production.qqX _ _ _
def Projects(x:z.Pool R)(y:z.Pool S)(f:z.Via R S):Prop:=
 z.feed.oreProjects x y f
open NSA.Tiny NSA.Transfer NSA.ShelfModel
section
variable{j:NSA.ShelfModel.Stage}{P:Sample->Frame}{A B:∀i,Shape (P i).g}
lemma qhb{x:z.Pool R}{y:z.Pool S}{f:z.Via R S}{X:∀i,Bundle (P i).C (A i)}{Y:∀i,Bundle (P i).C (B i)}{M:∀i,(A i).Hom (B i)}(h:rR j z.feed.f P)(ha:rR j R.val A)(hb:rR j S.val B)(hx:rR j x X)(hy:rR j y Y)(hm:rR j f M):
  Tr j (z.Projects x y f) (λi=>FQ.Projects (X i) (Y i) (M i)):=by
 refine NSA.Transfer.Prog.tr_readProp ((ρ:(ρ:(ρ:(ρ:(ρ:(_:Unit)×Frame)×Shape ρ.2.g) ×
  Shape ρ.1.2.g)×Bundle ρ.1.1.2.C ρ.1.2)×Bundle ρ.1.1.1.2.C ρ.1.2)×ρ.1.1.1.2.Hom ρ.1.1.2)
  (λR=>FQ.Projects R.1.1.2 R.1.2 R.2) _
  (λi=>⟨⟨⟨⟨⟨⟨(),P i⟩,A i⟩,B i⟩,X i⟩,Y i⟩,M i⟩) ?_
 exact zm (zm (zm (zm (zm (zm zk h) ha) hb) hx) hy) hm
lemma qgx{x:z.Pool R}{y:z.Pool S}{X:∀i,Bundle (P i).C (A i)}{Y:∀i,Bundle (P i).C (B i)}(h:rR j z.feed.f P)(ha:rR j R.val A)(hb:rR j S.val B)(hx:rR j x X)(hy:rR j y Y):
   rR j (Knobs.prod (K:=z.feed.knobs) R S).val (λi=>(A i).prod (B i)) ∧
    rR j (z.combine x y) (λi=>(X i).prod (Y i)):=by
 constructor
 · refine zr (Γ:=(ρ:(ρ:(_:PUnit.{1})×Frame)×Shape ρ.2.g)×Shape ρ.1.2.g)
    (s:=λi=>⟨⟨⟨(),P i⟩,A i⟩,B i⟩) ?_
   exact zm (zm (zm zk h) ha) hb
 · refine zr (Γ:=(ρ:(ρ:(ρ:(ρ:(_:Unit)×Frame)×Shape ρ.2.g) ×
    Shape ρ.1.2.g)×Bundle ρ.1.1.2.C ρ.1.2)×Bundle ρ.1.1.1.2.C ρ.1.2)
    (s:=λi=>⟨⟨⟨⟨⟨(),P i⟩,A i⟩,B i⟩,X i⟩,Y i⟩) ?_
   exact zm (zm (zm (zm (zm zk h) ha) hb) hx) hy
end
end Run
end
end
end OAI.NumberTheory.EllipticRank.Casting
end
noncomputable section
open OAI.NumberTheory.EllipticRank.Forge(qh3 qh4 qh5 qh6)
open OAI.NumberTheory.RankCircuits renaming Growth.AlmostEq-> eG,Growth.AlmostLE-> lE,NSA.Legal-> lL,NSA.Pin21.adB1-> aB,NSA.Pin21.extend-> pT,NSA.Pin21.start-> pS,NSA.Rep-> rR,NSA.fixed-> nF
namespace OAI.NumberTheory.EllipticRank.Casting
open RankCircuits.NSA.Pin21
section
open RankCircuits.Growth RankCircuits.Tropic Steps RankCircuits Square Gate Gems FQ NSA Growth HX ScaleSeq
open scoped Performance
namespace Run
variable(z:Run){R T:z.Reg}
open NSA.Tiny NSA.Transfer NSA.ShelfModel
section
variable{j:NSA.ShelfModel.Stage}{P:Sample->Production}{A B:∀i,(P i).Shape}{x:z.Pool R}{X:∀i,(P i).Ore (A i)}
lemma qg9(hp:rR j z.p P)(ha:rR j R.val A)(hx:rR j x X):
  Tr j (pred (aB (aB (aB pS z.p) R.val) x) (λQ=>Production.Plain Q.1.1.2 Q.2))
   (λi=>(P i).Plain (X i)):=by
 refine NSA.Transfer.Prog.tr_readProp ((ρ:(ρ:(_:Unit)×Production)×Production.Shape ρ.2) ×
  Production.Ore ρ.1.2 ρ.2) (λρ=>Production.Plain ρ.1.1.2 ρ.2) _
  (λi=>⟨⟨⟨(),P i⟩,A i⟩,X i⟩) ?_
 exact zm (zm (zm zk hp) ha) hx
lemma qg6(hp:rR j z.p P)(ha:rR j R.val A)(hx:rR j x X)(cue:z.Cue x)(le:z.feed.countOre x<=z.feed.M^5):
  pred (aB (aB (aB pS z.p) R.val) x) (λQ=>Production.Plain Q.1.1.2 Q.2):=by
 have r:rR j z.feed.f (λi=>(P i).frame):=zr (zm zk hp)
 have h:rR j (z.feed.countOre x) (λi=>((X i).l.size:ℝ)):=by
  refine zr (Γ:=(ρ:(ρ:(_:PUnit.{1})×Frame)×Shape ρ.2.g)×Bundle ρ.1.2.C ρ.2)
   (s:=λi=>⟨⟨⟨(),(P i).frame⟩,A i⟩,X i⟩) ?_
  exact zm (zm (zm zk r) ha) hx
 have m:rR j z.feed.M (λi=>((P i).frame.s.M:ℝ)):=zr (zm zk r)
 have t:rR j (z.feed.M^5) (λi=>((P i).frame.s.M:ℝ)^5):=
  Lift.rep_map (λa:ℝ=>a^5) m
 refine(z.qg9 hp ha hx).mpr ?_
 filter_upwards [(z.qgy hp ha hx).mp cue,(ple h t).mp le] with i u k
 exact⟨u,by exact_mod_cast k⟩
end
abbrev qg2(x:z.Pool R)(f:z.Via R T):=
 let c1:=pT pS z.p C2;let c2:=pT c1 R.val (Q2 (Y1 W1 (dataV (Y1 W1 here))));let c3:=pT c2 T.val (Q2 (Y1 W1 (dataV (Y1 W1 L2))));let c4:=pT c3 x (Q2 (Y1 (Y1 W1 (dataV (Y1 W1 C3))) L2));let c5:=pT c4 f (Q2 (Y1 (Y1 (Y1 W1 (dataV (Y1 W1 qh3))) C3) L2))
 c5
def heard(x:z.Pool R)(f:z.Via R T):(nF ℝ):=
 (by refine(imB1 (z.qg2 x f) _).pick ?_;exact(λR=>Production.l8 R.1.1.1.1.2 R.1.2 R.2))
variable{x:z.Pool R}
lemma Feed.plain{z:Run}{R:z.Reg}{x:z.Pool R}(h:z.Feed x):
  (pred (aB (aB (aB pS z.toPlayhouse.1) R.1) x) (λQ=>Production.Plain Q.1.1.2 Q.2)):=by
 have s:z.feed.countOre x<=z.feed.M^5:=by
  obtain⟨v,b,m⟩:=z.feed.g_size;have p:=lt_of_le_of_ne v b.nonzero.symm
  exact((b.leftDrop h.fine p).trans m).trans
   (le_self_pow₀ ((b.le_one p).trans m) (by decide))
 obtain⟨j,t,d⟩:=(aB (aB (aB pS z.p) R.val) x).ok;exact z.qg6 d.1.1.2 d.1.2 d.2 h.cue s
lemma listen(ω:Oracle.Eye){F:Oracle.Read}{v}(b:Oracle.Bounded F)(e:∀w,z.feed.Good w->F w=v):
  (eG z.G.v (ω.eval F) v):=by
 obtain⟨w,d,l⟩:=z.feed.optimistic ω b;obtain⟨j,k,h⟩:=z.feed.pessimistic ω b;rw[e w d] at l;rw[e j k] at h
 (exact AlmostLE.antisymm l h)
lemma qg3{j:NSA.ShelfModel.Stage}{P:Sample->Production}{A B:∀i,(P i).Shape}{X:∀i,(P i).Ore (A i)}{f:z.Via R T}{M:∀i,(A i).Hom (B i)}{w:Oracle.Worlds}{W:Sample->Oracle.World}(hp:rR j z.p P)(ha:rR j R.val A)(hb:rR j T.val B)(hx:rR j x X)(hm:rR j f M)(hw:rR j w W)(plain:z.Feed x)(good:z.feed.Good w):
  z.feed.feeMap x f w=z.heard x f:=by
 have k:rR j z.feed.f (λi=>(P i).frame):=zr (zm zk hp)
 have h:rR j (z.feed.feeMap x f) (λi=>(P i).frame.feeMap (X i) (M i)):=by
  refine zr (Γ:=(ρ:(ρ:(ρ:(ρ:(_:PUnit.{1})×Frame)×Shape ρ.2.g) ×
   Shape ρ.1.2.g)×Bundle ρ.1.1.2.C ρ.1.2)×ρ.1.1.2.Hom ρ.1.2)
   (s:=λi=>⟨⟨⟨⟨⟨(),(P i).frame⟩,A i⟩,B i⟩,X i⟩,M i⟩) ?_
  exact zm (zm (zm (zm (zm zk k) ha) hb) hx) hm
 have d:rR j (z.heard x f) (λi=>(P i).l8 (X i) (M i)):=by
  refine zr (Γ:=(ρ:(ρ:(ρ:(ρ:(_:Unit)×Production)×Production.Shape ρ.2) ×
   Production.Shape ρ.1.2)×Production.Ore ρ.1.1.2 ρ.1.2)×ρ.1.1.2.Hom ρ.1.2)
   (s:=λi=>⟨⟨⟨⟨⟨(),P i⟩,A i⟩,B i⟩,X i⟩,M i⟩) ?_
  exact zm (zm (zm (zm (zm zk hp) ha) hb) hx) hm
 have g:Tr j (z.feed.Good w) (λi=>(P i).frame.Good (W i)):=by
  refine NSA.Transfer.Prog.tr_readProp ((_:(_:PUnit.{1})×Frame)×Oracle.World)
   (λR=>R.1.2.Good R.2) _ (λi=>⟨⟨(),(P i).frame⟩,W i⟩) ?_
  exact zm (zm zk k) hw
 refine((P8 (rep_std j Oracle.World) (rep_std j ℝ) h hw).eq_iff d).mpr ?_
 filter_upwards [(z.qg9 hp ha hx).mp plain.plain,g.mp good] with i b c
 exact(P i).qpg b c (M i)
lemma size_image(h:z.Feed x)(f:z.Via R T):
  (eG z.G.v (((z.rc x).image f).dim.val) (z.heard x f)):=by
 refine(z.press.fee_ingot h.fine f).symm.trans ?_;refine z.listen _ (z.feed.feeMap_bounded x f) ?_;intro w hw;let C:=pT (z.qg2 x f) w C2;obtain⟨j,t,d⟩:=C.ok;exact z.qg3 d.1.1.1.1.1.2 d.1.1.1.1.2 d.1.1.1.2 d.1.1.2 d.1.2 d.2 h hw
end Run
end
open RankCircuits Square
section
open NSA Growth ScaleSeq
open scoped Performance
namespace Playhouse
variable(z:Playhouse)[z.OffBook]
lemma curtain:(pred (aB pS z.1) (λ(ρ:(_:Unit)×Production)=>Scenery.Curtained ρ.2.toScenery)):=by
 have a:z.high.overhead<=z.F1:=z.JC.leftDrop z.upper.2.2.2 (zero_lt_two.trans_le z.E6);have b:=z.qCu;have c:=z.zJ4.le
 (revert a b c;refine(askSt (aB pS z.p) _).use ?_;rintro _ a b c)
 exact⟨a,b,c⟩
lemma qVc:z.master<=z.F1:=z.JC.leftDrop (z.Z8.mono z.high.rG.le) (zero_lt_two.trans_le z.E6)
end Playhouse
variable[PrismAPI][Spectrum.WAPI]
namespace Advert
variable{z:Playhouse}[z.OffBook]{v:View}
 {f:Advert z} {k:z.Ticket} {e h:(nF ℝ)}
lemma Keeps.sharp(s:f.Keeps v k e h)(fit:f.Fit)(y:f.y<=f.s.mu)(l:f.total<=e):
   (z.I0 v).Sharp k:=by
 refine⟨f.total+hcard z.Pod*(2/(z.n:(nF ℝ)))+1/z.n, ?_, ?_⟩
 · have t:=fit.span.2.2.1.trans z.qVc
   have r j:=(fit.range j).1;have c:=z.curtain;have d:=z.score;have p:=s.stamp
   (revert t r c d p y;refine(askSt (aB (aB (aB pS z.p) f) k) _).use ?_;rintro _ y t r c d p)
   letI:=d.laws
   rw[Nat.card_fin];exact λ _ a=>(Flyer.release c p a).peak c t y r
 · have g:=z.nv.shrink (dcc.mp v.range.2)
   have m:v.level.Mod (hcard z.Pod:Hy ℝ):=Scale.Small.mod;have a:=(ddW (g.divTiny (Z5 _)) m).add (g.divTiny (Q6 _));apply dd3 _ s.rate;apply(W5 l).absorb (C5 a).le;exact le_of_eq (by ring)
end Advert
namespace Playhouse
variable(z:Playhouse)[z.OffBook](v:View)
omit [PrismAPI] [Spectrum.WAPI] [z.OffBook] in
lemma VB{s}(h:z.Spot s):z.Size s.mu:=
 ⟨s.mu_pos.le,(mul_le_of_le_one_right s.t_pos.le s.ell_lt.le).trans h.1⟩
lemma qqT{x}(hx:z.Size x):
  (z.I0 v).Sharp (z.N3 x):=by
 refine(z.ZM v hx).sharp (z.KS hx) ?_ ?_
 · rw[cube,wI];exact Slot.mu_pos _ |>.le
 ·rw[cube,La]
lemma qlL{s x A}(hs:z.Spot s)(hx:z.Size x)(hA:z.K2 A):
  (z.I0 v).Sharp (z.Z6 s x s.mu A):=by
 refine(z.BM v hs hx (z.VB hs) hA).sharp
  (z.uI hs hx (z.VB hs) hA) ?_ ?_
 ·rw[wI,dw]
 ·rw[La,dcd]
end Playhouse
end
open Gate Gems FQ NSA Growth HX ScaleSeq
open scoped Performance
namespace Run
variable(z:Run)[PrismAPI][z.toPlayhouse.OffBook]
def axis(x:(nF ℝ)):z.C.Zone z.B0:=
 (z.cable (z.N3 x)).image z.pull
lemma qd0:lL z.axis:=by
 refine T4 λJ x hx=> ?_
 exact((((Zone.legal_image J).app (C4 z.Sock J)).app (C4 z.B0 J)).app
  (z.qOj.map (z.qOv.map hx))).app (C4 z.pull J)
abbrev liner:Liner true z.base where
 v x:=z.axis (min z.bar (max 0 x))
 legal_v:=T4 λJ x hx=>z.qd0.map
  (G2 (λa b:ℝ=>min a b) (C4 z.bar J)
   (G2 (λa b:ℝ=>max a b) (C4 (0:Hy ℝ) J) hx))
 den:=⊥
 le _:=bot_le
abbrev sheets:Sheets true:=⟨z.base,z.liner⟩
lemma A6{x}(h:z.cfg.Strip x):z.sheets.v x=z.axis x:=by
 change z.axis (min z.bar (max 0 x))=_;rw[max_eq_right h.1,min_eq_right (show x<=z.bar from h.2)]
lemma iI{x}(h:z.cfg.Width x):z.sheets.v x=z.axis x:=
 z.A6 h.strip
class Starry:Prop where
 dims {x}:z.Size x->(z.axis x).dim=z.base.unit*z.G.res x
 widen {x y}:z.Size x->z.Size y->(lE z.G.v x y)->z.axis x<=z.axis y
 sheath {k} {f:Advert z.toPlayhouse}:
  f.Fit->f.Print k->∀a,(z.cable k).image (z.spool a)<=z.axis (f.width a)
export Starry (dims widen sheath)
abbrev plates(p:Printing z.sheets):Plates true:=⟨z.sheets,p⟩
def Span:=
 z.Starry ∧
 (∃a:ScopeLaw (t:=z.sheets) z.motor,Canopy a.action StageSize.rolls) ∧
 ∃p:Printing z.sheets,SectionPage (z.plates p)
end Casting.Run
end OAI.NumberTheory.EllipticRank
end
noncomputable section
open OAI.NumberTheory.EllipticRank.Forge(qh3 qh4 qh5 qh6)
open OAI.NumberTheory.RankCircuits renaming Growth.AlmostEq-> eG,Growth.AlmostLE-> lE,NSA.Pin21.adB1-> aB,NSA.Pin21.start-> pS,NSA.fixed-> nF
namespace OAI.NumberTheory.EllipticRank
namespace Casting
section
open RankCircuits.NSA.Pin21 RankCircuits Square Gate Gems FQ NSA Growth HX ScaleSeq
open scoped Performance
namespace Run
variable(z:Run)
lemma qRX(k):
  z.feed.normOre (z.lot k)=z.Z0*z.view.rate (z.view.mask k) ∧
   z.feed.feeOre (z.lot k)=z.Z0*z.view.cost (z.view.mask k):=by
 (refine(askSt (aB (aB (aB (aB pS z.p) z.B0.val) z.panel) k) _).use ?_;rintro⟨⟨_,F⟩,k⟩)
 letI:= @Fintype.ofFinite F.T F.finite
 simp[Frame.normOre,Frame.feeOre,Production.Panel.lot,SlotList.total,SlotList.ofFamily,
  SlotList.wrap,Nat.card_eq_fintype_card]
 exact⟨.inl rfl,.inl rfl⟩
variable{f:Advert z.toPlayhouse}{k:z.Ticket}{e fee:(nF ℝ)}
lemma Ai{a b:(nF ℝ)}(h:(lE z.G.v a b)):
  (lE z.G.v (z.Z0*a) (z.Z0*b)):=by
 exact h.mul_left_nonneg (daM.trans z.O2.1) z.O2.2.2
lemma Bg(keeps:f.Keeps z.v k e fee)(m:z.G.Mod e):
  z.base.unit*z.G.res e<=(z.cable k).dim:=by
 have l:(eG z.G.v (z.Z0*z.view.rate (z.view.mask k)) ((z.cable k).dim.val)):=by
  rw[<-(z.qRX k).1];exact z.press.dim_ingot (z.OO _)
 rw[z.unit,<-L3 z.O2.2.2 m];exact(z.O2.2.2.mul m).approxRes ((z.Ai keeps.rate).trans l.le)
lemma qz7(keeps:f.Keeps z.v k e fee)(m:z.G.Mod fee):
  z.base.height (z.cable k)<=z.base.unit*z.G.res fee:=by
 have l:(lE z.G.v ((z.base.height (z.cable k)).val) (z.Z0*z.view.cost (z.view.mask k))):=by
  rw[<-(z.qRX k).2];exact z.press.ht_ingot (z.OO _)
 rw[z.unit,<-L3 z.O2.2.2 m];exact(z.O2.2.2.mul m).leRes (l.trans (z.Ai keeps.cost))
lemma H8{x}(h:z.Size x):z.G.Mod x:=by
 exact C1 (z.Z8.mono z.cfg.rG.le) h.1 h.2
variable[PrismAPI][z.toPlayhouse.OffBook]
lemma qMU{x}(h:z.Size x):
  z.base.unit*z.G.res x<=(z.cable (z.N3 x)).dim:=
 z.Bg (z.ZM z.v h) (z.H8 h)
lemma qDa{x}(h:z.Size x):
  z.base.height (z.axis x)=0:=by
 have:z.base.G.Light z.base.primes:=z.cfg.g_small
 refine UJ ((z.base.Q.ht_isWeight.image_le ..).trans ?_) (z.base.Q.ht_isWeight.nonneg _);simpa only[db7,mul_zero] using z.qz7 (z.ZM z.v h) (by(exact Grow.zero _))
end Run
end
section
open RankCircuits Square Gate Gems FQ NSA Growth HX ScaleSeq
open scoped Performance
namespace Run
variable(z:Run)
abbrev wheel:z.Via z.Sock (Knobs.prod (Knobs.pi λ _:Quota=>z.B0) z.B0):=
 (Knobs.tuple (λi=>z.spool (z.stepIn (z.seat i)))).pair z.push
variable[PrismAPI][z.toPlayhouse.OffBook]
abbrev l7(s x y A):=(z.cable (z.Z6 s x y A)).image z.both
abbrev wC(c f):=(z.cable (z.xI c f)).image z.wheel
structure B7 (p:Printing z.sheets):Prop
  extends SectionPage (z.plates p),ColdPage (z.plates p),PlusPage (z.plates p) where
 sale:(z.plates p).Sale
 ev_card {s x}:z.cfg.Live s\/z.cfg.Extra s->z.cfg.Width x →
  ((z.plates p).ev s x).graph.zone=z.l7 s x s.mu 1
 br_card {s A}:z.cfg.Live s->z.cfg.CheapB A →
  ((z.plates p).br s A).graph.zone=z.l7 s s.mu s.mu A
 cart {c f}:z.cfg.Client c->z.cfg.Filled c f →
  ((z.plates p).maskCols c.s c.x c.y f ⊥).zone=z.wC c f
 guard_MM {s x y A}:z.cfg.Live s->z.cfg.Width x->z.cfg.Width y->z.cfg.CheapB A →
  (z.plates p).MM s x y A<=z.l7 s x (max y s.mu) A
def Guard:=
 z.Span->z.M9->∃p,z.B7 p
end Run
end
end OAI.NumberTheory.EllipticRank.Casting
end
noncomputable section
open OAI.NumberTheory.EllipticRank.Forge(qh3 qh4 qh5 qh6)
namespace OAI.NumberTheory.EllipticRank.Casting
section
open RankCircuits Square Gate Gems FQ NSA Growth HX ScaleSeq
open scoped Performance
variable[PrismAPI]
namespace Run
variable(z:Run)[z.toPlayhouse.OffBook]
abbrev zF(p:Printing z.sheets)(k:Buoyant z.base):Boat:=
 ⟨z.plates p,k⟩
def Es[Spectrum.WAPI]:=
 Provisions z.p->z.Starry →
  ∀p:Printing z.sheets,z.B7 p->∃k,Fair (z.zF p k)
end Run
structure Hall [Spectrum.WAPI]:Prop where
 regatta:Regatta
 span (z:Run) [z.toPlayhouse.OffBook]:z.Span
 guard (z:Run) [z.toPlayhouse.OffBook]:z.Guard
 launch (z:Run) [z.toPlayhouse.OffBook]:z.Es
end
end OAI.NumberTheory.EllipticRank.Casting
end
noncomputable section
open OAI.NumberTheory.EllipticRank.Forge(qh3 qh4 qh5 qh6)
open OAI.NumberTheory.RankCircuits renaming NSA.Legal-> lL
namespace OAI
namespace NumberTheory
namespace EllipticRank
namespace Casting
open RankCircuits Square NSA Growth HX ScaleSeq
open scoped Performance
namespace Run
variable[PrismAPI](z:Run)[z.toPlayhouse.OffBook]
lemma zD6{p:Printing z.sheets}(s:z.B7 p)(h:Printing z.sheets):
  z.B7 ((z.plates p).stitch h) where
 toSectionPage:=letI:=s.toSectionPage;(z.plates p).hoist_sections h
 toColdPage:=letI:=s.toColdPage;(z.plates p).hoist_cold h
 toPlusPage:=letI:=s.toPlusPage;(z.plates p).hoist_plus h
 sale:=s.sale
 ev_card:=s.ev_card
 br_card:=s.br_card
 cart:=s.cart
 guard_MM:=s.guard_MM
structure Engagement where
 starry:z.Starry
 scope:ScopeLaw (t:=z.sheets) z.motor
 canopy:Canopy scope.action StageSize.rolls
 printing:Printing z.sheets
 colored:z.B7 printing
 pages:Pages (z.plates printing)
 gauge:Gauges (z.plates printing)
 air:∃a:Air (z.plates printing),AirPage a
end Run
variable[PrismAPI]
structure CurtainCall (z:Playhouse) [z.OffBook] where
 date (v r):(z.m3 v r).Engagement
namespace CurtainCall
variable{z:Playhouse}[z.OffBook](d:CurtainCall z)
abbrev piece:Showpiece z where
 liner v r:=(z.m3 v r).liner
 printing v r:=(d.date v r).printing
 scope v r:=(d.date v r).scope
 pages' v r:=(d.date v r).pages
 plus' v r:=(d.date v r).colored.toPlusPage
lemma ready:d.piece.Ready where
 canopy v r:=(d.date v r).canopy
 sale v r:=(d.date v r).colored.sale
 watered:=d.piece.zNh (d.date .mid .big).air (d.date .mid .big).colored.sale
lemma gauges:Gauges (d.piece.plates .mid .big):=
 (d.date .mid .big).gauge
end OAI.NumberTheory.EllipticRank.Casting.CurtainCall
end
noncomputable section
alias v0:=dab
alias v1:=dam
alias v2:=daf
alias v3:=dac
alias vA:=dad
alias vB:=dao
alias vC:=daY
alias vD:=daq
alias vF:=daE
alias vI:=dbs
alias vJ:=dbF
alias vL:=daj
alias vM:=dbn
alias vR:=OAI.NumberTheory.EllipticRank.Flux.Regime.high
alias vS:=OAI.NumberTheory.RankCircuits.HX.Hom.comp_apply
alias vU:=dak
alias vW:=daC
alias vX:=dap
alias vc:=daI
alias vd:=da6
alias ve:=OAI.NumberTheory.RankCircuits.NSA.Oracle.master
alias vf:=dal
alias vg:=db0
alias vh:=ddx
alias vi:=dah
alias vj:=daR
alias vk:=rankInstanceType
alias vl:=Fintype.ofFinite
alias vm:=daF
alias vr:=daJ
alias vs:=dbe
alias vt:=da2
alias vz:=daB
alias q3:=daM
alias q4:=dai
alias q5:=dbg
alias q6:=dbh
alias q7:=OAI.NumberTheory.RankCircuits.NSA.Oracle.Eye
alias q8:=da1
alias q9:=da5
alias qQ:=OAI.NumberTheory.RankCircuits.NSA.Transfer.Prog.empty
alias qR:=daP
alias qa:=daQ
alias qb:=daw
alias qc:=dbL
alias qd:=dbc
alias qh:=da0
alias ql:=dbB
alias qm:=dbR
alias qn:=OAI.NumberTheory.RankCircuits.NSA.Transfer.Prog.push
alias OAI.NumberTheory.RankCircuits.Square.Params.qp:=OAI.NumberTheory.RankCircuits.Square.Params.valid_sep
alias OAI.NumberTheory.RankCircuits.Square.Params.qq:=OAI.NumberTheory.RankCircuits.Square.Params.valid_canon
alias OAI.NumberTheory.EllipticRank.Casting.Run.qr:=OAI.NumberTheory.EllipticRank.Casting.Run.toPlayhouse
section
open OAI.NumberTheory.RankCircuits.NSA Pin21
abbrev qt:=fixed ℝ
abbrev qw:=fixed ℕ
abbrev qx:=Obj.{0}
abbrev w0{A:Obj}(a:A){B:Obj}(b:B)(u0:Image start A:=by exact im _ _)(u1:Image (ad start a u0) B:=by exact im _ _):=(ad (ad start a u0) b u1)
universe u v w
variable{Γ:Type u}{C:Context Γ}{I:Obj.{v}}{x:I}{A:Unit->Type v}{f:Γ->A ()}
abbrev w3(h:Val C x (a:=λ _=>A ()) f):=pushV (A:=A) emptyV h
abbrev w4{J:Obj.{w}} {y:J} {B:Sigma A->Type w} {g:∀ t:Γ,B ⟨(),f t⟩} (h:Val C x (a:=λ _=>A ()) f) (k:Val C y (a:=λ t=>B ⟨(),f t⟩) g):=pushV (A:=B) (w3 (A:=A) h) k
abbrev w5(D:Context Γ)(p:Prop)(d:Claim D p:=by exact ask _ _):=d.use
abbrev w6(D:Context Γ)(p:Prop)(d:Claim D p:=by exact askWire _ _):=d.use
abbrev w7(D:Context Γ)(p:Prop)(d:Claim D p:=by exact askSt _ _):=d.use
abbrev w8(D:Context Γ)(p:Prop)(d:Claim D p:=by exact askAt _ _):=d.use
abbrev w9(D:Context Γ)(Z:Obj.{v})(d:Image D Z:=by exact im _ _):=d.pick
section
variable{J:Probe}
abbrev wR{X:Sort u}{S:Space}[Law X S][AllLegal X](a:X):Plot (λ _:J=>a):=legal_auto a J
variable{α:J->Sort u}{β:∀i,α i->Type v}{γ:∀i,(a:α i)->β i a->Type w}{S T U:Space}[∀i,Law (α i) S][∀i a,Law (β i a) T][∀i a b,Law (γ i a b) U]
abbrev wa{p:∀i a b,γ i a b}(h:Plot p){a:∀i,α i}(k:Plot a){b:∀i,β i (a i)}(l:Plot b):=(h.app k).app l
abbrev wb{X:Sort u}{V:Space}[Law X V][AllLegal X]{γ:∀i:J,X->Type w}[∀i a,Law (γ i a) T]{f:∀i a,γ i a}(h:Plot f)(x:X):=h.app (legal_auto x J)
end
abbrev wc := @Scale.Small
abbrev wg:=HFinite
abbrev wh:=OAI.NumberTheory.EllipticRank.FQ.Input
alias wi:=dataV
end
open OAI.NumberTheory.EllipticRank.Forge(qh3 qh4 qh5 qh6)
open OAI.NumberTheory.RankCircuits renaming NSA.Legal-> lL
namespace OAI.NumberTheory.EllipticRank.Casting
open RankCircuits Square NSA Growth HX ScaleSeq
open scoped Performance
variable[PrismAPI]
namespace CurtainCall
variable{z:Playhouse}[z.OffBook](d:CurtainCall z)(v:View)
lemma axis(r){x}(h:(z.raw v).Width x):(d.piece.plates v r).v x=(z.m3 v r).axis x:=(z.m3 v r).iI h
lemma solo{x}(h:(z.raw v).Width x):(d.piece.plates v .solo).v x=z.pin v (z.N3 x):=by rw[d.axis v .solo h];exact z.zA5 v<|z.N3 x
lemma zAY{x}(h:(z.raw v).Width x)(j):((d.piece.plates v .big).v x).image (z.ear v j)=(d.piece.plates v .solo).v x:=by rw[d.axis v .big h,d.solo v h];exact z.qiE v (z.N3 x) j
lemma tU(r){x}(h:(z.raw v).Width x):((d.piece.plates v r).v x).dim=(z.chassis v r).unit*v.level.res x:=by let:=(d.date v r).starry;rw[d.axis v r h];exact Run.Starry.dims (z:=z.m3 v r)<|z.fC v h
lemma chorus{x}(l:(z.raw v).Width x):(d.piece.plates v .big).v x = Zone.pi (λ _:T0=>(d.piece.plates v .solo).v x):=by
 have h:lL (λ _:T0=>(d.piece.plates v .solo).w):=vh _;have k:lL (λ _:T0=>(d.piece.plates v .solo).v x):=vh _;apply dbw
 · apply dd7.mpr
   intro a ha;have:(⊤ : Obs v.level).q.Small T0:=inferInstanceAs<|v.level.Small T0;rw[Zone.mem_pi (hW:=h) (hU:=k)];intro j;exact(d.zAY v l j).le (dce _ ha)
 · rw[Zone.dim_pi λ _:T0=>(d.piece.plates v .solo).v x,q5,
    d.tU v .solo l,d.tU v .big l]
   change v.level.res (hcard T0)*(1*v.level.res x) ≤
    v.level.res (Ej 12)*v.level.res x
   simp[T0,deD]
end Casting.CurtainCall
end OAI.NumberTheory.EllipticRank
end
