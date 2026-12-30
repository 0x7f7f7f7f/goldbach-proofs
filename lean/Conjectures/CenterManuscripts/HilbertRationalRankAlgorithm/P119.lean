import Conjectures.CenterManuscripts.HilbertRationalRankAlgorithm.P116
import Conjectures.CenterManuscripts.HilbertRationalRankAlgorithm.P117
import Conjectures.CenterManuscripts.HilbertRationalRankAlgorithm.P118
/- SPDX-License-Identifier: Apache-2.0
Modified for this proof from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2,
CGandGameEngineLearner/goldbach-proofs@e1d01966a06688ad52742408695dc1c57c922722
and cadamcat/tate-shafarevich-finiteness-lean4@7f684fc5d47bc2c0db67b59a84d9485c237994bf.
https://www.apache.org/licenses/LICENSE-2.0 -/
noncomputable section
namespace OAI.NumberTheory.RFS
open Conjectures.Bsd.SeedC03.HeckeWeil.AR OAI.NumberTheory.RankCircuits Filter Topology
variable [TapeTheory] [FlagTheory.{1}] {D:Script}
namespace FinSum
lemma opt_cut_price [BasicPriceTheory] (S:FinSum D)
  {p} (hp:Unram D.K p) {g:Levels} {Q:VPlace D.K p->S.State}
  (h:∀ v,g.Supports (Q v)) (t) :
  S.tape.Opt (S.charges g Q) (g.hi - t) (cut (S.price Q) t:S.states).val:=by
 rw [S.cut_price' hp h]
 exact S.tape.opt_hn ..
lemma eq_cut_price [BasicPriceTheory] (S:FinSum D)
   {p} (hp:Unram D.K p) {g:Levels} {Q:VPlace D.K p->S.State}
   (h:∀ v,g.Supports (Q v)) {t} (ht:ContinuousAt (cut (S.price Q)) t)
   {X} (hx:S.tape.Opt (S.charges g Q) (g.hi - t) X) :
   X=(cut (S.price Q) t:S.states).val:=by
 apply le_antisymm
 · rw [S.cut_price' hp h]
   exact hx.le_hn
 have lim:Tendsto (λu=>(cut (S.price Q) u:S.states).val)
    (𝓝[>] t) (𝓝 (cut (S.price Q) t:S.states).val) :=
   continuous_subtype_val.continuousAt.tendsto.comp (ht.tendsto.mono_left nhdsWithin_le_nhds)
 exact le_of_tendsto lim <| eventually_mem_nhdsWithin.mono λ _ hu =>
   (S.opt_cut_price hp h _).mono hx (sub_lt_sub_left hu _)
end FinSum
namespace Ops.Compact
open Pack
variable (S:ℕ->Model D)
def pack:Pack D where
 S n:=(S n).toFinSum
 J _:=Unit
 bin n _:=(S n).wholeBin
 e:=MonoidHom.id Gate
 respects n _:=(S n).respects_wholeBin (λ _ _ e=>e)
 m:=1
 pos:=zero_lt_one
 mass:=by simp [FinSum.mass_wholeBin]
 mesh _ he := .of_forall λ _ _=>he.le
lemma sum_eq {n} (f:(pack S).J n->ℝ) : ∑ j,f j=f () :=
 show ∑ j:Unit,f j=_ from Fintype.sum_unique _
lemma credits_le (f:Fee D) (n:ℕ):(pack S).credits f n<=(S n).fee f:=by
 rw [credits,sum_eq]
 change (S n).phi [] f ⊤ - (S n).phi [] f ⊥ <= _
 rw [(S n).phi_bot,sub_zero]
 exact (S n).valid_nil.phi_top (History.on_nil _) _
lemma mass_one:(pack S).m=1:=rfl
abbrev Seq:=∀ n,(S n).states
def cuts (X:Seq S):(pack S).Cuts:=λi=>(X i.1).val
lemma good (X:Seq S):(pack S).Good (cuts S X) :=
 λi=>(S i.1).good_wholeBin ((S i.1).good _)
lemma weight (X:Seq S) (n) :
  (pack S).wt (cuts S X) n=len (X n):=by
 rw [wt,sum_eq]
 exact (S n).wt_wholeBin _
lemma score (B:(pack S).Hist) (X:Seq S) (n) :
  (pack S).score B (cuts S X) n =
   (S n).tape.deg ((pack S).run B ⟨n,()⟩) (X n):=by
 rw [Pack.score,sum_eq]
 exact (S n).score_wholeBin ..
lemma value (B:(pack S).Hist) (w:ℝ) (n) :
  (pack S).value B w n=len ((S n).tape.sol ((pack S).run B ⟨n,()⟩) w):=by
 rw [Pack.value,sum_eq]
 exact (S n).value_wholeBin ..
lemma score_cheap (X:Seq S) (h:∀ n,(S n).Cheap (X n)) (n) :
  (pack S).score [] (cuts S X) n=0:=by
 rw [score]
 change (S n).tape.deg [] (X n)=0
 rw [(S n).tape.deg_nil,(h n).raw.ht,neg_zero]
lemma bounded_cheap (X:Seq S) (h:∀ n,(S n).Cheap (X n)) :
  (pack S).Bounded (cuts S X) where
 fine i:=(S i.1).fine_wholeBin (h i.1).nice.toFine
 bound:=⟨0, .of_forall λn=>(score_cheap S X h n).ge⟩
variable {S} {T:FinSum D} (r:(pack S).Transfer T)
def matchCuts:CutMatch ultra (λn=>(S n).State) T.State where
 Rel X x:=r.lift (cuts S X)=(x:T.states).val
 bot:=r.lift_lo
 top:=r.lift_hi
 sup {X _ Y _} h k :=
  (r.lift_sup (good S X) (good S Y)).trans (congrArg₂ _ h k)
 inf {X _ Y _} h k :=
  (r.lift_inf (good S X) (good S Y)).trans (congrArg₂ _ h k)
 trace {X _} h:=by
  have t:=r.len_lift (good S X)
  rw [h,mass_one,one_mul] at t
  exact t.congr (weight S X)
lemma lift_optimizer {B} (k:(pack S).Valid B) (w:ℝ) (X:Seq S)
  (h:∀ n,(S n).tape.Opt ((pack S).run B ⟨n,()⟩) w (X n)) :
  T.tape.Opt (B.instCut r.lift) w (r.lift (cuts S X)):=by
 have hx:(pack S).Bounded (cuts S X):={
  fine:=λi=>(S i.1).fine_wholeBin ⟨(S i.1).good (X i.1),(h i.1).small⟩
  bound:=⟨-|w|, .of_forall λn=>by rw [score];exact (S n).deg_nil_lb (h n)⟩ }
 exact r.opt_lift k hx w λn=>by rw [score,weight,value];exact (h n).eq
variable [PriceTheory]
def relimit:Relimit ultra S T where
 m:=matchCuts r
 move g {X x} h :=
  (r.lift_motion (good S X) g).trans (congrArg (T.tape.motion g) h)
 cheap X h:=by
  have k:=bounded_cheap S X h
  have n:=r.nice_lift k (λi=>(S i.1).inv (X i.1))
  exact ⟨⟨_,n.mem_states⟩,rfl,r.cheap_lift k
   (tendsto_const_nhds.congr λn=>(score_cheap S X h n).symm)⟩
 optimizer {p} hp g x y hx hy samples free t ht:=by
  let a (v:VPlace D.K p) (i:Fin g.n):=cuts S (λn=>cut (x n v) (g i.succ))
  have valid:=valid_rounds hp g (a:=a)
   (λv i=>bounded_cheap S _ (λn=>free n v i))
  change r.lift (cuts S (λn=>cut ((S n).price (x n)) t))=_
  apply T.eq_cut_price hp hy ht
  rw [← r.lift_rounds g (a:=a) y samples]
  apply lift_optimizer r valid
  intro n
  have eq:(pack S).run (g.rounds a) ⟨n,()⟩=(S n).charges g (x n):=by
   rw [run,g.instCut_rounds,(S n).charges_eq]
   rfl
  rw [eq]
  exact (S n).opt_cut_price hp (hx n) t
variable [RebuildTheory]
lemma compact {p} (hp:Unram D.K p) {M:Menu} (hc:Countable M) :
  let site:=λw:Requested D M=>w.val.site hp M
  ∃ need:Set (Fee D),need.Countable /\ ∀ m:ℕ->Requested D M,
   (∀ b∈need, ∃ C:ℝ, ∀ᶠ n in ultra,(site (m n)).budget b<=C) →
   ∃ t,Nonempty (Ops.Transfer ultra (site ∘ m) (site t)):=by
 let ord (a:M):Fee D := .ordinary a.val
 refine ⟨Set.range ord,Set.countable_range _, ?_⟩
 intro m h
 let S n:=(m n).val
 have fits:(pack S).Fits M:=by
  refine ⟨λn=>(m n).property, ?_⟩
  intro a
  have valid:(ord a).Valid M:=Fee.valid_ordinary a.property
  obtain ⟨C,k⟩:=h _ (Set.mem_range_self a)
  exact ⟨C,k.mono λn hn=>(credits_le S (ord a) n).trans
   (((S n).budget_valid valid).symm.trans_le hn)⟩
 obtain ⟨T,e,⟨r⟩⟩:=RebuildTheory.rebuild _ fits
 apply (relimit r).compact hp e.ge
 intro f hf ε he
 filter_upwards [r.fee (hf.mono e.ge) ε he] with n hn
 rw [mass_one,one_mul] at hn
 exact hn.trans (add_le_add (credits_le S f n) le_rfl)
end Ops.Compact
end RFS
end OAI.NumberTheory
end
noncomputable section
namespace OAI.NumberTheory.RFS
namespace FinSum.Bin.Rack
open Filter OAI.NumberTheory.RankCircuits Conjectures.Bsd.SeedC03.HeckeWeil.AR WC Stage.Obj
open OAI.NumberTheory.RankCircuits.Square (Stamp)
variable {D:Script} [TapeTheory] {S:FinSum D} {b:S.Bin} {e:Gate →* Gate}
 {h:b.Respects e} (r:Rack h) (s:S.menu)
lemma qAc (f):r.qkX.fee f<=b.credit f:=by
 unfold credit
 by_cases hf:f.Valid S.menu
 · rw [r.qkX.fee_eq_extra hf,S.phi_eq_pot b.H hf,S.phi_eq_pot b.H hf]
   exact r.extra_le _ _
 · rw [r.qkX.fee_invalid hf,phi,phi,dite_eq_right hf,dite_eq_right hf,sub_self]
lemma deg_le_mass (X) :
  ((r.qkX.slot s).can s.val.width).deg X ≤
   ↑(r.qkX.ordinary s+b.δ*s.val.nu*b.mass):=by
 have i:=(r.qkX.slot s).integral_id
  (show s.val.width <= s.val.width+b.δ from le_add_of_nonneg_right b.δ_nonneg)
 refine ((i.map_inj (λ _ _ h=>h) X).trans
  (r.qkX.deg_le_mass s _ (r.surj s le_rfl) _)).trans_eq ?_
 apply congrArg
 rw [(r.qkX.slot s).mass_width s.val.width,Plate.capacity,Cabinet.ordinary,
  show (r.qkX.slot s).obj.vol=_ from h.slot_vol s, <- s.val.rate_mul]
 ring
lemma qAb (f:Fee D) : -(b.δ*f.slot.nu*b.mass)<=r.qkX.fee f:=by
 by_cases hf:f.Valid r.qkX.menu
 · rw [r.qkX.fee_eq_extra hf]
   exact r.qkX.extra_lb _ _ (r.deg_le_mass ⟨_,hf.mem⟩)
 · rw [r.qkX.fee_invalid hf]
   exact neg_nonpos.mpr (mul_nonneg (mul_nonneg b.δ_nonneg f.slot.nu_pos.le) b.mass_nonneg)
end FinSum.Bin.Rack
namespace Model.Spin
open Conjectures.Bsd.SeedC03.HeckeWeil.AR Ops OAI.NumberTheory.RankCircuits Filter Topology Pack
variable {D:Script} [TapeTheory] [FlagTheory.{1}]
 {S:Model D} {e:ℕ ↪ ℕ} {p q:Nat.Primes}
variable [PriceTheory]
 {Q:VPlace D.K q->S.State} {H:S.states}
 (s:S.Spin e p Q H)
def Mask (Y:s.Family):Prop :=
 ∀ n j,Y n j=(s.t n).lo j\/Y n j=(s.t n).hi j
lemma Mask.lower {s:S.Spin e p Q H} {Y} (h:s.Mask Y):s.Lower Y 0 where
 lo n j:=(h n j).elim (λe=>e.ge) (λe=>e.symm ▸ (s.t n).P.lo_le_hi j)
 hi n j:=(h n j).elim (λe=>e.symm ▸ (s.t n).P.lo_le_hi j) (λe=>e.le)
 nice n j:=by
  rcases h n j with l|r
  · exact l ▸ ((s.t n).silent_lo j).nice
  · exact r ▸ ((s.t n).silent_hi j).nice
 bound:=by
  have t:=s.mesh.neg.mul_const (len (⊤ : S.states))
  rw [neg_zero,zero_mul] at t
  refine ⟨_,t,λn => ?_⟩
  rw [← (s.t n).P.sum_mass,Finset.mul_sum]
  exact Finset.sum_le_sum λj _=>(s.t n).mask_le_score _ _ (h n j)
lemma masks (r:ℝ) :
   ∃ (x:ℕ->S.states) (Y:s.Family),Tendsto x atTop (𝓝 (cut (S.price Q) r)) ∧
    s.Mask Y/\s.seq x⊓Y=(λn=>(s.t n).lo) ∧
    s.seq x⊔Y=(λn=>(s.t n).hi):=by
 obtain ⟨b,t⟩:=Paving.exists_boundary _ s.upper r
 refine ⟨_,λn j =>
   if j∈(s.t n).P.tail (b n) then (s.t n).lo j else (s.t n).hi j,t, ?_, ?_, ?_⟩
 · intro n j
   dsimp only
   split
   · exact .inl rfl
   · exact .inr rfl
 · funext n j
   rw [Pi.inf_apply,Pi.inf_apply,seq,Turn.gr,(s.t n).P.gr_chain]
   split
   · exact inf_eq_right.mpr ((s.t n).P.lo_le_hi j)
   · exact inf_eq_left.mpr ((s.t n).P.lo_le_hi j)
 · funext n j
   rw [Pi.sup_apply,Pi.sup_apply,seq,Turn.gr,(s.t n).P.gr_chain]
   split
   · exact sup_eq_left.mpr ((s.t n).P.lo_le_hi j)
   · exact sup_eq_right.mpr ((s.t n).P.lo_le_hi j)
end Spin
end Model
end RFS
end NumberTheory
end OAI
end
noncomputable section
namespace OAI.NumberTheory
section
open RankCircuits.NSA Pin21
namespace RFS.Activation.Scene
open RankCircuits EC Jets Param Stage Conjectures.Bsd.SeedC03.HeckeWeil.AR
variable[TapeTheory][FlagTheory.{1}]{E:Geo}{u:Param}{d:ActData E u}(c:Scene d)(w:Workshop d (scale c.q))
section
variable(m:FinEmb d.K d.arena.p)
def gZ (V U G:d.script.Bop):Prop :=
 ((d.script.lift (Op.mask (Y8 w.probe (Jets.band d.n (scale c.q)))))*(V*U - G*V)).DivAt m (10*scale c.q*u.P)
private lemma split:(Board.Eye.see (c.day m)) (d.script.lift (Op.mask (V8 w.probe (Jets.band d.n (scale c.q)))))+(Board.Eye.see (c.day m)) (d.script.lift (Op.mask (Y8 w.probe (Jets.band d.n (scale c.q)))))=1:=by
 rw [← (c.day m).see_add (Script.valid_mask _) (Script.valid_mask _),
  show(d.script.lift (Op.mask (V8 w.probe (Jets.band d.n (scale c.q)))))+(d.script.lift (Op.mask (Y8 w.probe (Jets.band d.n (scale c.q)))))=1 from funext λ _=>high_low .., (c.day m).see_one]
variable{c w m}{V U G:d.script.Bop}
variable (v:(c.day m).Turn V) (a:(c.day m).Turn U)
 (b:(c.day m).Turn G) (h:c.gZ w m V U G)
include v a b h
set_option maxRecDepth 4096 in
private lemma qya:
   len ((Board.Eye.see (c.day m)) V*(Board.Eye.see (c.day m)) U - (Board.Eye.see (c.day m)) G*(Board.Eye.see (c.day m)) V).range <= scale c.q*u.P/u.L:=by
 let Δ:=(Board.Eye.see (c.day m)) V*(Board.Eye.see (c.day m)) U - (Board.Eye.see (c.day m)) G*(Board.Eye.see (c.day m)) V
 have van:(Board.Eye.see (c.day m)) (d.script.lift (Op.mask (Y8 w.probe (Jets.band d.n (scale c.q)))))*Δ=0:=by
   have r:=v.valid.mul a.valid
   have s:=b.valid.mul v.valid
   unfold Δ
   rw [← (c.day m).see_mul v.valid a.valid, <- (c.day m).see_mul b.valid v.valid,
     <- (c.day m).see_sub r s, <- (c.day m).see_mul (Script.valid_mask _) (r.sub s)]
   exact (c.day m).see_eq_zero ((Script.valid_mask _).mul (r.sub s)) h
 have sub:Δ.range<=((Board.Eye.see (c.day m)) (d.script.lift (Op.mask (V8 w.probe (Jets.band d.n (scale c.q)))))).range:=by
   have eq:Δ=(Board.Eye.see (c.day m)) (d.script.lift (Op.mask (V8 w.probe (Jets.band d.n (scale c.q)))))*Δ:=by
     calc
       _=((Board.Eye.see (c.day m)) (d.script.lift (Op.mask (V8 w.probe (Jets.band d.n (scale c.q)))))+(Board.Eye.see (c.day m)) (d.script.lift (Op.mask (Y8 w.probe (Jets.band d.n (scale c.q))))))*Δ:=by rw [split,FU]
       _=_:=by rw [AV,van,add_zero]
   rw [eq, <- Obj.Hom.map_top,Obj.Hom.mul_map]
   exact Obj.Hom.map_le_range ..
 have size:len (c.P.act (d.script.lift (Op.mask (V8 w.probe (Jets.band d.n (scale c.q)))))).range<=(actSlot c.q).width*(21/u.L^2):=by
   change len (c.P.vert (Op.mask _)).range<=_
   rw [c.full.rank_vert (Op.pure_mask _) (Op.rat_mask _),c.vol]
   exact MX w.high_rank (actSlot c.q).width_pos.le
 refine (len_mono sub).trans (((c.day m).len_range_le (Script.valid_mask _)).trans ?_)
 refine (MX size u.P_pos.le).trans ?_
 rw [actSlot_width]
 (have:=u.P_pos;have:=u.L_pos;have:=(scale_pos c.q);field_simp;nlinarith[u.ubP,u.ubL,u.P_pos,u.L_pos,(scale_pos c.q)])
set_option maxRecDepth 4096 in
lemma gZ.qu6 {x:F (c.day m).bar.Cut}
   (hx:InCap (-(2*C0) - r0) (2*C0) x):
   dist (warp ((Board.Eye.see (c.day m)) G) (warp ((Board.Eye.see (c.day m)) V) x)) (warp ((Board.Eye.see (c.day m)) V) (warp ((Board.Eye.see (c.day m)) U) x))<=c.mist:=by
 rw [dist_comm, <- warp_mul v.bijective a.bijective, <- warp_mul b.bijective v.bijective]
 apply le_of_sq_le_sq _ (by (unfold mist;have:=u.L_pos;positivity))
 refine (dist_sq_warp_le_rank (by norm_num [C0,r0]) hx
   (by exact v.bijective.comp a.bijective) (by exact b.bijective.comp v.bijective)).trans ?_
 refine (MX (qya v a b h) (by positivity)).trans ?_
 (have sq:=scale_pos c.q;have hp:=u.P_pos;have hl:=u.L_pos;rw[mist,div_pow,Real.sq_sqrt (PU sq hp).le,pow_two (u.L^(0.03:ℝ)),← Real.rpow_add hl];simpa only[Real.rpow_one] using u.slackDivL (PU sq hp).le 1 (0.03+0.03) (2*(2*C0 - (-(2*C0) - r0))^2) (by norm_num) (by norm_num[C0,r0]))
end
variable(N:ℕ)[NeZero N]
section
variable(J:ArchKit d.arena)(s:Switch d.arena c.M)(m:FinEmb d.K d.arena.p)
structure Leg (T U:d.script.Bop):Prop where
 start:c.Operator w T
 path (σ):Close w J c.l s (T σ) (U σ)
 here (σ):At (d.script.emb m σ) (U σ)
def Splice (T X:d.script.Bop):Prop :=
 ∃ V U G,c.Translation w m V/\c.Leg w J s m T U ∧
  c.Leg w J s m X G/\c.gZ w m V U G
variable{c w J s m}{T U X:d.script.Bop}
lemma Leg.turn (p:c.Leg w J s m T U):(c.day m).Turn U :=
 (c.day m).qw7 (λσ=>(p.path σ).finalEligible) p.here
namespace Primer
variable{N}[PriceTheory]{Y Z:c.Flag}(h:c.Primer w J N Y Z)
include h
set_option maxRecDepth 4096 in
lemma leg (p:c.Leg w J s m T U):
   dist (warp ((Board.Eye.see (c.day m)) U) ((Board.Eye.iris (c.day m)) (cadd (c.g5 N T Z) (c.offset w N)))) ((Board.Eye.iris (c.day m)) (c.load w N Z))<=c.mist:=by
 have bu:=c.full.uT (λσ=>(p.path σ).finalEligible)
 rw [← p.start.Oq N, <- dist_unwarp ((Board.Eye.see (c.day m)) U),unwarp_warp,
   <- (c.day m).iris_unwarp p.turn.valid bu p.turn.bijective]
 refine le_of_sq_le_sq ((c.day m).dist_sq .. |>.trans ?_) (by (have:=u.L_pos;unfold mist;positivity))
 change u.P*_<=_
 refine (MX
   (dist_sq_cap (h.Ia.unwarp _) (h.Ia.unwarp _)) u.P_pos.le).trans ?_
 rw [d1_eq_of_len_eq (by simp)]
 have k:=h.zea p.start.rat p.path
 refine (MX (MX
   (MX k (by norm_num)) (by norm_num [C0,r0])) u.P_pos.le).trans ?_
 (have sq:=scale_pos c.q;have hp:=u.P_pos;have hl:=u.L_pos
  rw [mist,div_pow,Real.sq_sqrt (PU sq hp).le,pow_two (u.L^(0.03:ℝ)),← Real.rpow_add hl]
  have t:u.L^(0.03+0.03:ℝ)<=u.P:=(Real.rpow_le_rpow_of_exponent_le u.L0 (show (0.03+0.03:ℝ)<=1 by norm_num)).trans ((Real.rpow_one _).le.trans u.LP)
  refine le_trans ?_ (ddU (PU sq hp).le (by positivity) t)
  field_simp
  ring_nf
  have e:=u.coefP (a:=1) (b:=A*2) (c:=8*C0+2*r0) (by norm_num[A]) (by norm_num[C0,r0]);rw[pow_one] at e;linarith only[e])
lemma splice (fine:u.P^(100*A)<=N) (sp:c.Splice w J s m T X):
  dist ((Board.Eye.iris (c.day m)) (c.g5 N T Z)) ((Board.Eye.iris (c.day m)) (c.g5 N X Z))<=5*c.mist:=by
 obtain ⟨V,U,G,v,p,q,transit⟩:=sp
 have fa:=p.start.fresh h.TT
 have fb:=q.start.fresh h.TT
 let a:=(Board.Eye.iris (c.day m)) (cadd (c.g5 N T Z) (c.offset w N))
 let b:=(Board.Eye.iris (c.day m)) (cadd (c.g5 N X Z) (c.offset w N))
 have ca:InCap (-(2*C0) - r0) (2*C0) a:=by
  apply c.qKu m
  rw [← p.start.Oq N]
  exact h.Ia.unwarp _
 have reach:dist (warp ((Board.Eye.see (c.day m)) G) (warp ((Board.Eye.see (c.day m)) V) a)) ((Board.Eye.iris (c.day m)) (c.load w N Z))<=3*c.mist:=by
  refine (dist_triangle4 _ (warp ((Board.Eye.see (c.day m)) V) (warp ((Board.Eye.see (c.day m)) U) a)) (warp ((Board.Eye.see (c.day m)) V) ((Board.Eye.iris (c.day m)) (c.load w N Z))) _).trans ?_
  rw [dist_warp ((Board.Eye.see (c.day m)) V)]
  exact (CZ (CZ (transit.qu6 v.turn p.turn q.turn ca)
   (h.leg p)) (v.motion fine h.TT)).trans_eq (by ring)
 refine (c.qKt w N m fa fb).ge.trans ?_
 refine (dist_triangle_left a b (warp ((Board.Eye.see (c.day m)) V) a)).trans ?_
 have near:dist (warp ((Board.Eye.see (c.day m)) V) a) b<=3*c.mist+c.mist:=by
  rw [← dist_warp ((Board.Eye.see (c.day m)) G)]
  exact (dist_triangle_right _ _ _).trans (CZ reach (h.leg q))
 exact(CZ (v.motion fine fa) near).trans_eq (by ring)
end Primer
end
variable {c w N} {J:ArchKit d.arena} {s:Switch d.arena c.M}
 {T:d.script.Bop} {m:FinEmb d.K d.arena.p}
private def raw (s:Switch d.arena c.M) (t:u.Index->u.Γ) (x) :=
 -(∑ i,s.β i x•t i)
private lemma branch (spec:Specs w J c.l s T) (σ) (good:Prop) (f)
   (hit:good->s.CanShift m σ (c.key m σ) f):
   ∃ X U G V g, ∃ a:c.α->u.Γ,
    Eligible d.n c.l.safe X/\OnPort w.pool X ∧
    Close w J c.l s (T σ) U/\At (d.script.emb m σ) U ∧
    Close w J c.l s X G/\At (d.script.emb m σ) G ∧
    Translate w (d.script.emb m σ) V ∧
    (Op.mask (Y8 w.probe (Jets.band d.n (scale c.q))) *
     (V*U - G*V)).DivAt d.n (d.script.emb m σ) (10*scale c.q*u.P) ∧
    g∈c.l.safe ∧
    c.l.shift f*(perm d c.l) σ=g*c.l.shift (a ∘ c.key m σ) ∧
    (good -> ∃ t,Endpoint w J c.l s σ t X/\g=(perm d c.l) σ*c.l.shift (raw s t)):=by
 have πs:(perm d c.l) σ∈c.l.safe:=λx=>c.l.mark_perm _ x
 have sh (f):c.l.shift f∈c.l.safe:=λx=>c.l.mark_shift f x
 by_cases h:good
 · obtain ⟨t,tHit,χ,e⟩:=hit h
   obtain ⟨X,U,G,V,x,_,p,u₁,q,u₂,a,b⟩:=spec.bridge m σ t tHit
   refine ⟨X,U,G,V,(perm d c.l) σ*c.l.shift (raw s t),(d.arena.action σ).symm ∘ χ,
    x.eligible,x.onPool,p,u₁,q,u₂,a,b,c.l.safe.mul_mem πs (sh _),
    ?_,λ _=>⟨t,x,rfl⟩⟩
   unfold perm
   rw [dbd, <- c.l.shift_add,c.l.perm_mul_shift]
   congr 2
   funext i
   simp only [db9,Pi.add_apply,map_add,AddEquiv.apply_symm_apply]
   exact e i
 · have el:=spec.eligible σ
   have pool:=spec.onPool σ
   have p:=Close.refl (J:=J) (S:=s) el pool.tri
   have k:=spec.atP σ (d.script.emb m σ)
   exact ⟨T σ,T σ,T σ,1,_,λ _=>0,el,pool,p,k,p,k,.one,
    by simp,c.l.safe.mul_mem (sh f) πs,
    (by change _=_*c.l.shift 0;simp),λg=>(h g).elim⟩
set_option maxRecDepth 4096 in
lemma Hf {x y:c.Flag} (h:dist x y <= √(scale c.q)/u.L^(0.04:ℝ)):
  dist ((Board.Eye.iris (c.day m)) x) ((Board.Eye.iris (c.day m)) y)<=c.mist:=by
 refine le_of_sq_le_sq (((c.day m).dist_sq ..).trans ?_) (by (unfold mist;have:=u.L_pos;positivity))
 change u.P*_<=_
 (have hs:=scale_pos c.q;have hl:=u.L_pos;have hp:=u.P_pos;refine(MX (pow_le_pow_left₀ dist_nonneg h 2) hp.le).trans ?_;rw[mist,div_pow,div_pow,Real.sq_sqrt hs.le,Real.sq_sqrt (PU hs hp).le,←mul_div_assoc,WU u.P,pow_two (u.L^(0.04:ℝ)),pow_two (u.L^(0.03:ℝ)),←Real.rpow_add hl,←Real.rpow_add hl];exact ddU (PU hs hp).le (by positivity) (Real.rpow_le_rpow_of_exponent_le u.L0 (by norm_num)))
namespace Primer
variable[PriceTheory]{Y Z:c.Flag}(h:c.Primer w J N Y Z)
include h
set_option maxRecDepth 4096 in
lemma shift (fine:u.P^(100*A)<=N) (spec:Specs w J c.l s T)
   {ev sh} (hit:s.Realizes ev sh c.tag) (hm:m∈ev):
   ∃ g a,(∀ σ,g σ∈c.l.safe) ∧
    (λ _=>c.l.shift (sh m))*(perm d c.l)=g*c.ripple m a ∧
    dist ((Board.Eye.iris (c.day m)) (c.g5 N T Z)) ((Board.Eye.iris (c.day m)) (c.P.route g (clip Y (-C0) C0)))<=7*c.mist:=by
 obtain ⟨F,many,can⟩:=hit.branches m hm
 choose X U G V g a el pool pu au pg ag translate transit safe gate finish
   using λσ=>branch spec σ _ _ (can σ)
 have sp:c.Splice w J s m T X :=
   ⟨V,U,G,⟨translate⟩,⟨c.jP spec,pu,au⟩,⟨⟨el,pool⟩,pg,ag⟩,transit⟩
 have approx:=h.ends s X g F many el finish
 refine ⟨g,a,safe,funext gate,?_⟩
 refine (dist_triangle4 _ ((Board.Eye.iris (c.day m)) (c.g5 N X Z)) ((Board.Eye.iris (c.day m)) (unwarp (c.P.act X) (clip Y (-C0) C0))) _).trans ?_
 refine (CZ (CZ (h.splice fine sp) (Hf ?_)) (Hf ?_)).trans_eq
   (by ring)
 · rw [g5,dist_unwarp,dist_comm]
   exact h.Ab
 · (have hs:=scale_pos c.q;have hl:=u.L_pos;apply le_of_sq_le_sq _ (by positivity);refine approx.trans ?_;rw[div_pow,Real.sq_sqrt hs.le,pow_two (u.L^(0.04:ℝ)),←Real.rpow_add hl];exact ddU hs.le (by positivity) (Real.rpow_le_rpow_of_exponent_le u.L0 (by norm_num)))
end RFS.Activation.Scene.Primer
section
open scoped BigOperators
namespace RFS.Activation.Scene
private lemma conditional {ι:Type*} [Fintype ι] {e:Finset ι} {f:ι->ℝ} {k b:ℝ}
   (he:e.Nonempty) (hf:∀ i,0<=f i) (hb:0<=b) (h:(𝔼 i,f i)<=b)
   (w:(Nat.card ι:ℝ)<=e.card*k):
   (𝔼 i∈e,f i)<=k*b:=by
 have:Nonempty ι:=⟨he.choose⟩
 rw [Finset.expect_eq_sum_div_card,dd6,UK (by positivity),
   <- Nat.card_eq_fintype_card] at h
 rw [Finset.expect_eq_sum_div_card,UK (by positivity)]
 calc
   _<=_:=Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (λi _ _=>hf i)
   _<=_:=h
   _<=_:=MX w hb
   _=_:=by ring
open RankCircuits EC Jets Param Stage Conjectures.Bsd.SeedC03.HeckeWeil.AR
variable[TapeTheory][FlagTheory.{1}]{E:Geo}{u:Param}{d:ActData E u}(c:Scene d)(w:Workshop d (scale c.q))(N:ℕ)[NeZero N]
variable {c w N} {J:ArchKit d.arena} {s:Switch d.arena c.M}
 {T:d.script.Bop} {m:FinEmb d.K d.arena.p}
namespace Primer
variable[PriceTheory]{Y Z:c.Flag}(h:c.Primer w J N Y Z)
include h
private lemma follow (fine:u.P^(100*A)<=N) (spec:Specs w J c.l s T)
   {ev sh} (hit:s.Realizes ev sh c.tag) (hm:m∈ev) {r:ℝ}
   (quiet:∀ a,dist ((Board.Eye.iris (c.day m)) (c.P.route (c.ripple m a) Y)) ((Board.Eye.iris (c.day m)) Y)^2<=r):
   dist ((Board.Eye.iris (c.day m)) (c.g5 N T Z)) ((Board.Eye.iris (c.day m)) (c.targetFlag (sh m) (c.PD N Z)))^2 ≤
     2*(8*c.mist)^2+2*r:=by
 obtain ⟨g,a,safe,gate,bound⟩:=h.shift fine spec hit hm
 rw [targetFlag,PD, <- c.P.route_mul,gate]
 let b:=c.ripple m a
 let δ:=dist ((Board.Eye.iris (c.day m)) (c.P.route b Y)) ((Board.Eye.iris (c.day m)) Y)
 have err:dist ((Board.Eye.iris (c.day m)) (c.P.route g (clip Y (-C0) C0))) ((Board.Eye.iris (c.day m)) (c.P.route (g*b) (clip Y (-C0) C0)))<=δ:=by
   rw [c.P.route_mul,(c.day m).iris_route safe,(c.day m).iris_route safe,dist_warp,dist_comm]
   have push (x:c.Flag):(Board.Eye.iris (c.day m)) (clip x (-C0) C0)=clip ((Board.Eye.iris (c.day m)) x) (-C0) C0 :=
     (c.day m).grade.toPush.push_clip ..
   rw [c.P.route_clip,push,push]
   exact dist_clip_le ..
 have back:dist ((Board.Eye.iris (c.day m)) (c.P.route (g*b) (clip Y (-C0) C0))) ((Board.Eye.iris (c.day m)) (c.P.route (g*b) (c.work N Z))) ≤
     c.mist:=by
   apply Hf
   rw [c.P.dist_route]
   exact h.Ab
 calc
   _<=(7*c.mist+δ+c.mist)^2:=by
     apply pow_le_pow_left₀ dist_nonneg
     exact (dist_triangle4 ..).trans (CZ (CZ bound err) back)
   _<=2*(8*c.mist)^2+2*δ^2:=by linarith only [KU (8*c.mist - δ)]
   _<=_:=CZ AY (MX (quiet a) zero_le_two)
set_option maxRecDepth 4096 in
lemma tracks (fine:u.P^(100*A)<=N) (spec:Specs w J c.l s T) (quiet:c.Quiet Y):
   c.Tracks (c.PD N Z) s (c.g5 N T Z):=by
 letI:=NumberField.Embeddings.instFintypeRingHom d.K (Cp d.arena.p)
 intro ev sh hit
 rcases ev.eq_empty_or_nonempty with rfl|he
 · rw [Finset.expect_empty];(have:=u.P_pos;have:=u.L_pos;have:=(scale_pos c.q);positivity)
 obtain ⟨ε,p,av,bd⟩:=quiet
 calc
   _<=𝔼 m∈ev,(2*(8*c.mist)^2+2*(scale c.q*u.P/u.L^(0.1:ℝ)+ε m)) :=
     Finset.expect_le_expect λm hm=>h.follow fine spec hit hm (bd m)
   _<=_:=by
     rw [Finset.expect_add_distrib,Finset.expect_const he, <- Finset.mul_expect,
       Finset.expect_add_distrib,Finset.expect_const he]
     refine (CZ AY (MX (CZ AY
       (conditional he p (by (have:=u.X_pos;have:=(scale_pos c.q);positivity)) av hit.mass)) zero_le_two)).trans ?_
     (have sq:=scale_pos c.q;have hp:=u.P_pos;have hl:=u.L_pos;have hx:=u.X_pos;have hs:=PU sq hp
      have h1:=u.slackDivL hs.le 0.06 0.01 384 (by norm_num) (by norm_num)
      have h2:=u.slackDivL hs.le 0.1 0.01 6 (by norm_num) (by norm_num)
      have h3:12*(scale c.q*u.X^50) <= scale c.q*u.P/u.L^(0.01:ℝ):=by
        rw [le_div_iff₀ (Real.rpow_pos_of_pos hl _)]
        have a:=(Real.rpow_le_rpow_of_exponent_le u.L0 (show (0.01:ℝ)<=1 by norm_num)).trans (show u.L^(1:ℝ)<=u.X by rw [Real.rpow_one];exact u.LX)
        refine (dae a (by positivity:0<=12*(scale c.q*u.X^50))).trans ?_
        rw [dbd,dbd,← pow_succ,mul_left_comm]
        exact MX (u.coefX (b:=100) (by decide) (by norm_num)) sq.le
      have e:c.mist^2=scale c.q*u.P/u.L^(0.06:ℝ):=by
        rw [mist,div_pow,Real.sq_sqrt hs.le,pow_two,← Real.rpow_add hl]
        norm_num
      rw [mul_pow,e]
      linarith only[h1,h2,h3])
end RFS.Activation.Scene.Primer
end
namespace RFS
section
open RankCircuits EC Jets Param Filter
variable[TapeTheory][FlagTheory.{1}][PriceTheory][PrimerTheory][PulseTheory]
namespace Activation
variable{E:Geo}{u:Param}{d:ActData E u}
private lemma active (kit:MatrixKit d) (c:Scene d) (v:Voucher d c.q)
   (tensor:c.Tensor) (bill:v.plan.bill c.S.fee<=21):
   c.Active:=by
 obtain ⟨budget,ticket⟩:=v.plan.pieces_le c.S.fee_nonneg bill
 have low:c.critical.mass <= scale c.q*u.L^4 :=
   (c.S.fee_ordinary c.slot).ge.trans budget
 have fine:u.P^(100*A)<=v.N:=v.plan.mesh_large
 obtain ⟨Y,Z,h⟩:=PrimerTheory.primer c v.w kit.arch v.N fine tensor low
 have quiet:=PulseTheory.quiet low h.pulse
 refine ⟨c.PD v.N Z, ?_,h.zyS,λs => ?_⟩
 · obtain ⟨s,z⟩:=kit.idle c.M
   obtain ⟨T,p⟩:=kit.switch v.w c.l s
   rw [← c.idle p z]
   exact h.test v tensor ticket p
 · obtain ⟨T,p⟩:=kit.switch v.w c.l s
   exact⟨c.g5 v.N T Z,h.test v tensor ticket p,h.tracks fine p quiet⟩
end Activation
open Activation in
lemma qd2
  (jets:∀ E:Geo, ∀ᶠ u in large, ∀ d:ActData E u,Nonempty (MatrixKit d)):
  ActivationTheory where
 activate E:=by
  refine (jets E).mono λu get d => ?_
  obtain ⟨kit⟩:=get d
  let v (q:ℚ):Voucher d q:=Classical.ofNonempty
  exact⟨qdK v,λc=>active kit c (v c.q)⟩
end
end RFS
end
end OAI.NumberTheory
end
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA.Pin21
namespace OAI.NumberTheory.EllipticRank.Flux.Job
lemma aZ{p:Prop}(h:p:=by decide):p:=h
lemma aJ(z:FQ.Input)[Regime z]:RankCircuits.ScaleSeq.EjS 50<=z.G:=vR
end OAI.NumberTheory.EllipticRank.Flux.Job
end
noncomputable section
open OAI.NumberTheory.RankCircuits renaming Growth.AlmostEq-> eG,NSA.Legal-> lL,NSA.Pin21.adB1-> aB,NSA.Pin21.prev-> pR,NSA.Pin21.start-> pS,NSA.Rep-> rR,NSA.Scale-> sC,NSA.fixed-> nF,HX.Knobs.prod-> vq,HX.Knobs.id-> q2,HX.Obj.prod-> hO,NSA.Pin21.extend-> pT,NSA.Obj-> oI,NSA.ShelfModel.Stage-> QEM,NSA.ShelfModel.Sample-> QEN,NSA.Transfer.Prog.tr_readProp-> V8x
open OAI.NumberTheory.RankCircuits.NSA.Pin21
namespace OAI.NumberTheory.EllipticRank.Casting
section
open RankCircuits Square Gate Gems FQ NSA Pin21 Growth HX ScaleSeq
section
open RankCircuits.NSA RankCircuits
open scoped Performance EllipticRank.FQ
namespace Run
variable(z:Run){R:z.feed.sig.Wire}{r:z.Horn R}{I:qx}
def z6(I:qx)(r:z.Horn R):=(obj (let c1:=pT pS z.p vM;
  let c2:=pT c1 z.B0.val<|vC<|v0 (v3)<|wi<|v0 (v3) here;let c3:=pT c2 z.panel<|vC<|v0 (v0 (v3) vI) here;let c4:=pT c3 R.val<|vC<|v0 (v3)<|wi<|v0 (v3) vJ;let c5:=pT c4 I vM;let c6:=pT c5 r<|vC<|v0 (v0 (v3)<|wi<|v0 (v3)<|pR<|pR vJ) vI;
  c6) (λρ=>ρ.1.1.1.1.1.2.PA ρ.1.1.1.2.Seats ρ.1.2 ρ.2))
abbrev X22(I:qx)(r:z.Horn R):=(let c1:=pT pS z.p vM;
  let c2:=pT c1 z.B0.val<|vC<|v0 (v3)<|wi<|v0 (v3) here;let c3:=pT c2 z.panel<|vC<|v0 (v0 (v3) vI) here;let c4:=pT c3 R.val<|vC<|v0 (v3)<|wi<|v0 (v3) vJ;let c5:=pT c4 I vM;let c6:=pT c5 r<|vC<|v0 (v0 (v3)<|wi<|v0 (v3)<|pR<|pR vJ) vI;
  c6)
abbrev X2X(f:z.z6 I r):=pT (z.X22 I r) f<|vC (s:=λt=>t) ⟨λm=>(z.X22 I r).sound m⟩
abbrev X1Q(x:z.Pool R)(f:z.z6 I r):=pT (z.X2X f) x<|vC<|v0 (v0 (v3)<|wi<|v0 (v3)<|pR<|pR<|pR<|pR vJ)<|pR vJ
def Focus(x:z.Pool R)(f:z.z6 I r)(w:(nF ℝ)):=Pin21.pred (pT (z.X1Q x f) w vM) (λρ=>ρ.1.1.1.1.1.1.1.1.2.Focus ρ.1.1.1.1.1.1.2.xD ρ.2 (ρ.1.1.1.1.1.1.1.1.2.floor ρ.1.2)<|ρ.1.1.1.1.1.1.1.1.2.tC ρ.1.2 ρ.1.1.2)
section
open NSA.Tiny NSA.Transfer Filter
variable[PrismAPI][fin:wg I]{p:HPrime}
abbrev X36:=((_:Unit)×Production)
abbrev X37:=((ρ:X36)×ρ.2.Shape)
abbrev X1M:=((ρ:X37)×ρ.1.2.Panel ρ.2)
abbrev X2H:=((_:X1M)×Nat.Primes)
abbrev X0Y:=((ρ:X2H)×(∀p,ρ.1.1.1.2.Port p))
abbrev X2I:=((_:X0Y)×Type)
abbrev X38:=((ρ:X2I)×ρ.1.1.1.1.1.2.Shape)
abbrev X2J:=((ρ:X38)×FQ.Voice ρ.2)
abbrev X0M:=((ρ:X2J)×ρ.1.1.1.1.1.1.1.2.PA ρ.1.1.1.1.1.2.Seats ρ.1.1.2 ρ.2)
abbrev X1n:=((ρ:X0M)×(ρ.1.1.1.1.2 ρ.1.1.1.1.1.2).Land ρ.1.1.1.2)
abbrev Tone:={ρ:X1n // Finite ρ.1.1.1.1.2}
abbrev X1r(p:HPrime):Context X2H :=(let c1:=pT pS z.p vM;
   let c2:=pT c1 z.B0.val<|vC<|v0 (v3)<|wi<|v0 (v3) here;let c3:=pT c2 z.panel<|vC<|v0 (v0 (v3) vI) here;let c4:=pT c3 p vM;
  c4)
abbrev X1H(p:HPrime)(I:qx):Context X2I :=(let c4:=z.X1r p;
  let c5:=pT c4 z.cfg.maps<|vC<|v0 (v0 (v0 (v3)<|wi<|v0 (v3)<|wi<|v0 (v3)<|pR vJ)<|wi<|v0 (v3)<|wi<|v0 (v3)<|pR vJ)<|wi<|v0 (v3)<|wi<|v0 (v3)<|pR vJ;let c6:=pT c5 I vM;
  c6)
abbrev X1G(p:HPrime)(I:qx)(r:z.Horn R):Context X2J :=(let c6:=z.X1H p I;
  let c7:=pT c6 R.val<|vC<|v0 (v3)<|wi<|v0 (v3)<|pR<|pR<|pR vJ;let c8:=pT c7 r<|vC<|v0 (v0 (v3)<|wi<|v0 (v3)<|pR<|pR<|pR<|pR vJ) here;
  c8)
abbrev X07(p:HPrime)(f:z.z6 I r):Context X0M :=(let c8:=z.X1G p I r;
  let c9:=pT c8 f<|vC<|v0 (v0 (v0 (v0 (v0 (v0 (v3)<|pR<|pR<|pR<|pR<|pR vJ)<|pR<|pR<|pR<|pR vJ)<|pR<|pR<|pR vJ) vI) vJ) here;
  c9)
abbrev X2e(f:z.z6 I r)(X:z.cfg.Land p I):Context X1n :=(let c9:=z.X07 p f;
  let c10:=pT c9 X<|vC<|v0 (v0 (v0 (v0 (v0 (v0 (v3)<|wi<|v0 (v3)<|wi<|v0 (v3)<|pR<|pR<|pR<|pR<|pR<|pR vJ)<|pR<|pR<|pR vJ)<|wi<|v0 (v3)<|wi<|v0 (v3)<|pR<|pR<|pR<|pR<|pR<|pR vJ)<|wi<|v0 (v3)<|wi<|v0 (v3)<|pR<|pR<|pR<|pR<|pR<|pR vJ)<|pR<|pR vJ)<|pR vJ;
  c10)
abbrev X0C(f:z.z6 I r)(X:z.cfg.Land p I):Context Tone :=hold (z.X2e f X) fin.out ⟨_,dde<|v0 (v3)<|pR<|pR vJ⟩
abbrev X1T(ξ:Tone):Type 1 :=ξ.1.1.1.1.1.1.1.1.1.1.2.frame.Cmd ξ.1.1.1.2
set_option maxHeartbeats 345000 in
def X0A(ξ:Tone):X1T ξ :=let ρ:=ξ.1;letI:=ξ.2;ρ.1.1.1.1.1.1.1.1.1.2.ya (I:=ρ.1.1.1.1.2) (R:=ρ.1.1.1.2) (T:=ρ.1.1.1.1.1.1.1.2.Seats) (r:=ρ.1.1.2) (p:=ρ.1.1.1.1.1.1.2) (ρ.1.1.1.1.1.2 ρ.1.1.1.1.1.1.2) ρ.1.2 ρ.2
lemma X17{j:QEM}{P:QEN->Production}{S:∀i,(P i).Shape}{T:∀i,FQ.Voice<|S i}(h:rR j z.p P)(d:rR j R.val S)(t:rR j r T):rR j (z.Call r) (λi=>(P i).frame.Cmd<|T i):=by
 have F:rR j z.feed.f (λi=>(P i).frame):=zr<|zm zk h
 refine zt (Γ:=(ρ:(ρ:(_:Unit)×Frame)×Gems.Shape ρ.2.g)×FQ.Voice ρ.2)
  (s:=λi=>⟨⟨⟨(),(P i).frame⟩,S i⟩,T i⟩) ?_
 exact zm (zm (zm zk F) d) t
set_option maxHeartbeats 490000 in
lemma X18(f:z.z6 I r)(X:z.cfg.Land p I){j:QEM}{q:QEN->Tone}(m:(z.X0C f X).valid j q):rR j (z.Call r) (λi=>X1T<|q i):=z.X17 (R:=R) (r:=r) m.1.1.1.1.1.1.1.1.1.2 m.1.1.1.2 m.1.1.2
set_option maxHeartbeats 480000 in
def ya(f:z.z6 I r)(X:z.cfg.Land p I):z.Call r :=Transfer.Prog.read _ X1T X0A (z.X0C f X).e (z.Call r) (by
  obtain⟨j,q,m⟩:=(z.X0C f X).ok
  exact zg ((z.X0C f X).sound (s:=q) m)<|z.X18 f X (q:=q) m)
abbrev lock(x:z.Pool R)(f:z.z6 I r)(X:z.cfg.Land p I):=z.mute p x<|z.ya f X
open NSA.ShelfModel
lemma X1y{j:QEM}{q:Sample->Tone}{f:z.z6 I r}{X:z.cfg.Land p I}(m:(z.X0C f X).valid j q):rR j (z.ya f X) (λi=>X0A<|q i):=Transfer.Prog.rep_read _ _ _ _ _ _ q<|(z.X0C f X).sound (s:=q) m
variable[z.qr.OffBook]
lemma X1w{j:QEM}{P:QEN->Production}{S:∀i,(P i).Shape}{T:∀i,FQ.Voice<|S i}{u:z.Call r}{U:∀i,(P i).frame.Cmd<|T i}(h:rR j z.p P)(d:rR j R.val S)(t:rR j r T)(e:rR j u U):Tr j (z.Valid u) (λi=>(P i).frame.Valid<|U i):=by
 have F:rR j z.feed.f (λi=>(P i).frame):=zr<|zm zk h
 refine V8x ((ρ:(ρ:(ρ:(_:Unit)×Frame)×Gems.Shape ρ.2.g) × FQ.Voice ρ.2)×ρ.1.1.2.Cmd ρ.2) _ _
  (λi=>⟨⟨⟨⟨(),(P i).frame⟩,S i⟩,T i⟩,U i⟩) ?_
 exact zm (zm (zm (zm zk F) d) t) e
lemma toneInk(t:Tone)(h:t.1.1.1.1.1.1.1.1.1.1.2.qbn):t.1.1.1.1.1.1.1.1.1.1.2.frame.Valid (X0A t):=by letI:=t.2;let j:=t.1;exact j.1.1.1.1.1.1.1.1.1.2.y2 (I:=j.1.1.1.1.2) (R:=j.1.1.1.2) (T:=j.1.1.1.1.1.1.1.2.Seats) (r:=j.1.1.2) (p:=j.1.1.1.1.1.1.2) (j.1.1.1.1.1.2 j.1.1.1.1.1.1.2) j.1.2 j.2 h
set_option maxHeartbeats 354000 in
lemma y2(f:z.z6 I r)(X:z.cfg.Land p I):z.Valid (z.ya f X):=by have h:=z.ink;obtain⟨j,q,m⟩:=(z.X0C f X).ok;have P:=m.1.1.1.1.1.1.1.1.1.2;have a:=(V8x _ _ _ _<|zm zk P).mp h;have U:=z.X1y (R:=R) (r:=r) (I:=I) (p:=p) (q:=q) (f:=f) (X:=X) m;refine(z.X1w (R:=R) (r:=r) (u:=z.ya f X) (P:=λi=>(q i).1.1.1.1.1.1.1.1.1.1.2) (S:=λi=>(q i).1.1.1.1.2) (T:=λi=>(q i).1.1.1.2) (U:=λi=>X0A<|q i) P m.1.1.1.2 m.1.1.2 U).mpr ?_;exact a.mono λi hi=>toneInk (q i) hi
variable{x:z.Pool R}
set_option maxHeartbeats 540000 in
lemma X1x(f:z.z6 I r):lL (λ(p:HPrime) (X:z.cfg.Land p I)=>z.ya f X):=by
 refine λJ=>vB λK _ p hp=>vB λL t X hX => ?_
 have k:Plot (λi=>(z.X1r<|p<|t i).e) :=vU _ _ (v2 _ L)<|hp.reindex t
 have l:Plot (λi=>(z.X1H (p<|t i) I).e) :=vU _ _ (vU _ _ k<|v2 z.cfg.maps L)<|v2 I L
 have u:Plot (λi=>(z.X1G (p<|t i) I r).e) :=vU _ _ (vU _ _ l<|v2 R.val L)<|v2 r L
 have v:Plot (λi=>(z.X07 (p<|t i) f).e) :=vU _ _ u<|v2 f L;have w:Plot (λi=>(z.X2e f<|X i).e):=vU _ _ v hX;have y:Plot (λi=>(z.X0C f<|X i).e):=Transfer.Prog.plot_assumeProof _ _ (p:=λ _=>IsHFinite I) (x:=λ _=>fin.out) w
 exact vm Tone X1T X0A (A:=λ _=>z.Call r)
  (h:=λi=>by
   obtain⟨j,q,m⟩:=(z.X0C f<|X i).ok
   exact zg ((z.X0C f<|X i).sound (s:=q) m)<|z.X18 f (X i) (q:=q) m) y
lemma qTr(q:z.Cued x r)(f:z.z6 I r):lL (λ(p:HPrime) (X:z.cfg.Land p I)=>z.lock x f X):=by
 change lL (λp X =>z.press.silence (z.label z.v p) x (z.ya f X) q.listen (z.y2 ..));refine λJ=>vB λK _ p hp=>vB λL t X hX => ?_
 have U:Plot (λi=>z.label z.v<|p<|t i) :=vm _ _ _<|vU _ _ (v2 _ L)<|hp.reindex t;have V:=(((z.X1x f K).app hp).reindex t).app hX
 exact(((((wb ((z.press.legal_silence L).app U) R).app<|v2 x L).app<|wR r).app V).app<|vd (λ _=>q.listen)).app
  (vd (λi=>z.y2 f<|X i))
lemma PC(q:z.Cued x r)(f:z.z6 I r)(X:z.cfg.Land p I):z.lock x f X<=z.flood p x :=z.mute_le p q (z.y2 ..)
omit [z.qr.OffBook]
variable{f:z.z6 I r}{w:(nF ℝ)}
abbrev X0x{Γ:Type _}(_:Context Γ):=Γ
set_option maxHeartbeats 530000 in
lemma X16{j:QEM}{q:Sample->X0M}(m:(z.X07 p f).valid j q){X:∀i,(q i).1.1.1.1.1.1.1.1.2.Ore (q i).1.1.2}(a:rR j x X){W:Sample->ℝ}(b:rR j w W):Tr j (z.Focus x f w) (λi=>let t:=q i;t.1.1.1.1.1.1.1.1.2.Focus t.1.1.1.1.1.1.2.xD (W i) (t.1.1.1.1.1.1.1.1.2.floor<|X i)<|t.1.1.1.1.1.1.1.1.2.tC (X i) t.2):=by
 let g:=pT (z.X1Q x f) w vM
 let v:Sample->X0x g:=λi=>let t:=q i;
  ⟨⟨⟨⟨⟨⟨t.1.1.1.1.1.1,t.1.1.2⟩,t.1.1.1.2⟩,t.1.2⟩,t.2⟩,X i⟩,W i⟩
 exact V8x _ _ _ v<|g.sound (s:=v) ⟨⟨⟨⟨⟨⟨m.1.1.1.1.1.1,m.1.1.2⟩,m.1.1.1.2⟩,m.1.2⟩,m.2⟩,a⟩,b⟩
lemma X0U{j:QEM}{P:Sample->Production}{B:∀i,(P i).Shape}{V:∀i,FQ.Voice<|B i}{X:∀i,(P i).Ore<|B i}{p:HPrime}{D:Sample->Nat.Primes}{t u:z.Call r}{T U:∀i,(P i).frame.Cmd<|V i}(h:rR j z.p P)(b:rR j R.val B)(v:rR j r V)(a:rR j x X)(d:rR j p D)(g:rR j t T)(k:rR j u U):Tr j (z.gB p x t u) (λi=>(P i).gB (X i) (D i) (T i)<|U i):=by
 refine V8x ((ρ:(ρ:(_:(ρ:(ρ:(ρ:(_:Unit)×Production)×ρ.2.Shape)×FQ.Voice ρ.2)×ρ.1.1.2.Ore ρ.1.2)×Nat.Primes)×ρ.1.1.1.1.2.frame.Cmd ρ.1.1.2)×ρ.1.1.1.1.1.2.frame.Cmd ρ.1.1.1.2) _ _
  (λi=>⟨⟨⟨⟨⟨⟨⟨(),P i⟩,B i⟩,V i⟩,X i⟩,D i⟩,T i⟩,U i⟩) ?_
 exact zm (zm (zm (zm (zm (zm (zm zk h) b) v) a) d) g) k
lemma X1f{j:QEM}{P:Sample->Production}{B:∀i,(P i).Shape}{V:∀i,FQ.Voice<|B i}{X:∀i,(P i).Ore<|B i}{p:HPrime}{D:Sample->Nat.Primes}{t:z.Call r}{T:∀i,(P i).frame.Cmd<|V i}(h:rR j z.p P)(b:rR j R.val B)(v:rR j r V)(a:rR j x X)(d:rR j p D)(g:rR j t T):rR j (z.meter p x t) (λi=>(P i).fee (X i) (D i)<|T i):=by
 refine zr (Γ:=(ρ:(_:(ρ:(ρ:(ρ:(_:Unit)×Production)×ρ.2.Shape)×ρ.1.2.Ore ρ.2)×FQ.Voice ρ.1.2)×Nat.Primes)×ρ.1.1.1.1.2.frame.Cmd ρ.1.2)
  (s:=λi=>⟨⟨⟨⟨⟨⟨(),P i⟩,B i⟩,X i⟩,V i⟩,D i⟩,T i⟩) ?_
 exact zm (zm (zm (zm (zm (zm zk h) b) a) v) d) g
universe uCall
set_option maxHeartbeats 390000 in
lemma X15(p:HPrime)(f:z.z6 I r)(x:z.Pool R)(w:Hy ℝ){A:oI.{uCall}}{α:X0M->Type uCall}(t:A)(d:Val (z.X07 p f) A α){B:Prop}(go:∀{j:QEM} {q:Sample->X0M},(z.X07 p f).valid j q->(∀i,Finite (q i).1.1.1.2) -> ∀{X:∀i,(q i).1.1.1.1.1.1.1.1.2.Ore (q i).1.1.2} {W:Sample->ℝ} {T:∀i,α<|q i},rR j x X->rR j w W->rR j t T->B):B:=by
 obtain⟨j,q,m⟩:=(z.X07 p f).ok;have P:=m.1.1.1.1.1.1.1.1.2;have F:=(show rR j z.feed.f _ from zr (zm zk P));have V:=(show rR j (z.feed.Ore R) _ from zt (zm (zm zk F) m.1.1.2));obtain⟨a,X,h⟩:=V.exists_rep x;obtain⟨b,W,g⟩:=(rep_std a.stage ℝ).exists_rep w;obtain⟨c,T,u⟩:=(((d.get (s:=q) m).reidx a).reidx b).exists_rep t;obtain⟨r,_,e⟩:=reindex_of_eventually<|(rep_finite<|((m.1.1.1.2.reidx a).reidx b).reidx c).mp fin.out;have k:=(z.X07 p f).ext m a;have l:=(z.X07 p f).ext k b;have v:=(z.X07 p f).ext l c
 exact go (q:=λi=>q<|a<|b<|c<|r i) ((z.X07 p f).ext v r) e
  (((h.reidx b).reidx c).reidx r) ((g.reidx c).reidx r)<|u.reidx r
end
open NSA.Transfer NSA.Tiny NSA.ShelfModel NSA.HFinset Filter
variable{x:z.Pool R}{f:z.z6 I r}{w:nF ℝ}{p:HPrime}[PrismAPI][fin:wg I]
abbrev X02(q:X0M):=q.1.1.1.1.2 q.1.1.1.1.1.2
abbrev X1B(q:X0M):=(⟨⟨⟨⟨⟨(),q.1.1.1.1.1.1.1.1.2.toStationField⟩,q.1.1.1.1.1.2⟩,q.1.1.1.1.1.1.1.1.2.n⟩,q.1.1.1.1.1.1.1.1.2.bar⟩,q.1.1.1.1.2⟩ :(ρ:(_:(_:(_:(_:Unit)×StationField)×Nat.Primes)×ℕ)×ℝ) × ((p:Nat.Primes)->Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2))
lemma X0R{p:HPrime}{j:QEM}{q:Sample->X0M}(m:(z.X07 p f).valid j q):Transfer.Prog.Models j (z.cfg.landSpace p).e (λi=>X1B<|q i):=by have P:=m.1.1.1.1.1.1.1.1.2;have S:=(show rR j (pH z.p) _ from zr (zm zk P));have K:=(show rR j z.cfg.k _ from zr (zm zk S));have N:=(show rR j z.cfg.n _ from zr (zm zk S));have B:=(show rR j z.cfg.bar _ from zr (zm zk S));exact zm (zm (zm (zm (zm zk K) m.1.1.1.1.1.2) N) B) m.1.1.1.1.2
lemma X1P{p:HPrime}{j:QEM}{q:Sample->X0M}(m:(z.X07 p f).valid j q):Tr j (z.cfg.Has p) (λi=>(q i).1.1.1.1.1.2∈(q i).1.1.1.1.1.1.1.1.2.primes):=by have P:=m.1.1.1.1.1.1.1.1.2;have S:=(show rR j (pH z.p) _ from zr (zm zk P));have T:=(show rR j z.cfg.primes _ from zr (zm zk S));exact rep_mem (zs Nat.Primes) T m.1.1.1.1.1.2
lemma X0i(p:HPrime)(f:z.z6 I r):Val (z.X07 p f) (z.cfg.parcel p I) (λρ=>(X02 ρ).Land ρ.1.1.1.2):=by constructor;intro j q m;exact zt<|zm (z.X0R (q:=q) (f:=f) (p:=p) m) m.1.1.1.2
lemma X0K{p:HPrime}{j:QEM}{q:Sample->X0M}(m:(z.X07 p f).valid j q)(fi:∀i,Finite (q i).1.1.1.2){X:z.cfg.Land p I}{U:∀i,(X02<|q i).Land (q i).1.1.1.2}(h:rR j X U):rR j (z.ya f X) (λi=>X0A ⟨⟨q i,U i⟩,fi i⟩):=by
 have S:=(z.X07 p f).sound (s:=q) m
 refine Transfer.Prog.rep_read Tone X1T X0A _ (z.Call r) _
  (λi=>⟨⟨q i,U i⟩,fi i⟩) ?_
 refine Transfer.Prog.models_assumeProof X1n (λρ=>Finite ρ.1.1.1.1.2)
  (IsHFinite I) _ fin.out (λi=>⟨q i,U i⟩) fi ?_
 exact zm S h
variable[z.qr.OffBook]
set_option maxHeartbeats 660000 in
lemma ac(hp:z.cfg.Has p)(q:z.Cued x r)(h:z.Focus x f w){j:(nF ℕ)}(hj:j<=z.cfg.countMaster p)(lo:w+2<=z.n*z.cfg.fare p j):z.lock x f (z.cfg.crates (p:=p) j)=⊥ := by
 refine bot_unique ((z.bonus hp q (z.y2 ..) (FQ.Input.valid_tap<|q2 (K:=z.feed.knobs) R) ?_).trans ?_)
 · have s:=z.score
   refine z.X15 (A:=nF ℕ) (α:=λ _=>ℕ) p f x w j (vM (x:=ℕ)) ?_;intro i a m fin X W J hX hW hJ;have P:=m.1.1.1.1.1.1.1.1.2;have D:=m.1.1.1.1.1.2;have Rb:=m.1.1.2;have K:=m.1.2;have F:=(show rR i z.feed.f _ from zr (zm zk P));have Q:=(show rR i (q2 (K:=z.feed.knobs) R) _ from zr (zm (zm zk F) Rb))
   have U:=(show rR i (z.feed.tap r<|q2 (K:=z.feed.knobs) R) _ from zr (zm (zm (zm (zm (zm zk F) Rb) Rb) K) Q));have H:=z.X0R (q:=a) (p:=p) (f:=f) m;have G:=(show rR i (z.cfg.crates (I:=I) (p:=p) j) _ from zr (zm (zm H hJ) m.1.1.1.2));have V:=z.X0K (q:=a) (X:=z.cfg.crates (I:=I) (p:=p) j) (p:=p) (f:=f) m fin G;have E:=(V8x _ _ _ _<|zm zk P).mp s;have A:=(z.X16 (q:=a) (x:=x) (f:=f) (w:=w) (p:=p) m hX hW).mp h;have B:=(z.X1P (q:=a) (p:=p) (f:=f) m).mp hp;have S:=(show rR i (pH z.p) _ from zr (zm zk P));have N:=(show rR i z.cfg.n _ from zr (zm zk S));have Y:=(show rR i z.cfg.bar _ from zr (zm zk S));have L:=Lift.rep_map Real.log<|phnat (α:=ℝ)<|Lift.rep_map (λq:Nat.Primes=>q.val) D
   have W2:=(show rR i (z.cfg.fare p j) _ from pd (pm (phint (α:=ℝ)<|phnat (α:=ℤ) hJ) L) (phnat (α:=ℝ) N));have O:=(ple (pa hW<|zs (2:ℝ))<|pm (phnat (α:=ℝ) N) W2).mp lo
   have Z:=(show rR i (z.cfg.countMaster p) _ from zr (zm (zm (zm zk<|ppow Y<|zs (2:ℕ)) N) D));refine(z.X0U (R:=R) (r:=r) (x:=x) (p:=p) P Rb K hX D V U).mpr ?_
   filter_upwards [A,B,E,O,(ple hJ Z).mp hj] with i h hp s lo hj
   letI:=fin i;letI:=s.laws;let P:=(a i).1.1.1.1.1.1.1.1.2;apply P.zzo (A:=X02<|a i) hp hj _ h
   rwa[mul_div_cancel₀ _ (show(P.n:ℝ)≠0 from P.stage.n_pos.ne'),Int.cast_natCast] at lo
 · rw[z.mute_tap p q]
   intro _ _ m;rw[Zone.mem_ker,HX.act_id] at m;exact Zone.mem_bot.mpr m.2
omit [z.qr.OffBook] in
set_option maxHeartbeats 940000 in
lemma qTs[Spectrum.WAPI](g:Provisions z.p)(hw:0<=w)(h:z.Focus x f w)(hp:z.cfg.Has p){X:z.cfg.Land p I}(hX:z.cfg.sea<=X):z.meter p x (z.ya f X) <= z.Z0*z.cfg.vol X z.cfg.earth + 2*z.bar*(8*(z.Z0*z.cfg.multiple I/z.n)) /\ z.meter p x (z.ya f<|z.cfg.sea (p:=p)) <= z.meter p x (z.ya f X) + z.Z0*z.cfg.vol z.cfg.sea (X⊓z.cfg.earth) + 2*z.bar*((w+8)*(z.Z0*z.cfg.multiple I/z.n) - z.heard x (q2 (K:=z.feed.knobs) R)):=by
 have a:=g.privileges;rw[← z.cfg.total_req,← z.cfg.total_req];refine z.X15 (A:=z.cfg.parcel p I) (α:=λt=>(X02 t).Land t.1.1.1.2) p f x w X (z.X0i p f) ?_;intro j q m fi Y W U hy hw' hu;have P:=m.1.1.1.1.1.1.1.1.2;have D:=m.1.1.1.1.1.2;have s:=m.1.1.2;have V:=m.1.2;have F:=(show rR j z.feed.f _ from zr (zm zk P));have Q:=(show rR j (q2 (K:=z.feed.knobs) R) _ from zr (zm (zm zk F) s));have S:=(show rR j (pH z.p) _ from zr (zm zk P))
 have N:=(show rR j z.cfg.n _ from zr (zm zk S));have B:=(show rR j z.cfg.bar _ from zr (zm zk S));have L:=(show rR j z.cfg.L _ from zt (zm zk S));have K:=(show rR j z.cfg.k _ from zr (zm zk S));have J:=m.1.1.1.2;have M:=zm (α:=λ _=>Type) (I:=nF Type) (x:=I) (y:=λi=>(q i).1.1.1.2) (z.X0R (q:=q) (p:=p) (f:=f) m) J;have E:=(show rR j (z.cfg.earth (p:=p) (I:=I)) _ from zr M);have A:=(show rR j (z.cfg.sea (p:=p) (I:=I)) _ from zr M);have Z:=(show rR j (X⊓z.cfg.earth) _ from zr (zm (zm M hu) E));have C:=(show rR j (z.cfg.req X z.cfg.earth) _ from zr (zm (zm M hu) E));have T:=(show rR j (z.cfg.req z.cfg.sea (X⊓z.cfg.earth)) _ from zr (zm (zm M A) Z))
 have o:=(show rR j (z.cfg.tab<|z.cfg.req X z.cfg.earth) _ from zr (zm (zm (zm (zm (zm zk K) D) C) L) N))
 have T':=(show rR j (z.cfg.tab<|z.cfg.req z.cfg.sea (X⊓z.cfg.earth)) _ from zr (zm (zm (zm (zm (zm zk K) D) T) L) N));have X':=z.X0K (q:=q) (X:=X) (p:=p) (f:=f) m fi hu;have A':=z.X0K (q:=q) (X:=z.cfg.sea) (p:=p) (f:=f) m fi A;have v:=z.X1f (R:=R) (r:=r) (x:=x) (p:=p) P s V hy D X';have u:=z.X1f (R:=R) (r:=r) (x:=x) (p:=p) P s V hy D A';have G:=(show rR j z.Voices _ from zt (zm (zm (zm zk P) m.1.1.1.1.1.1.1.2) m.1.1.1.1.1.1.2))
 have H:=(show rR j (z.heard x<|q2 (K:=z.feed.knobs) R) _ from zr (zm (zm (zm (zm (zm zk P) s) s) hy) Q));have g:=phnat (α:=ℝ)<|rep_hcard G;have k:=pm (zs (2:ℝ)) B;have d:=pd (pm g<|pd (phnat (α:=ℝ)<|rep_hcard J)<|phnat (α:=ℝ)<|rep_hcard L)<|phnat (α:=ℝ) N;have l:=(V8x _ _ _ _<|zm (zm M A) hu).mp hX;have e:=(V8x _ _ _ _<|zm zk P).mp a;have b:=(z.X16 (q:=q) (x:=x) (f:=f) (w:=w) (p:=p) m hy hw').mp h;have c:=(z.X1P (q:=q) (p:=p) (f:=f) m).mp hp
 refine(za (ple v<|pa (pm g o)<|pm k<|pm (zs (8:ℝ)) d)<|ple u<|pa (pa v<|pm g T')<|pm k<|ps (pm (pa hw'<|zs (8:ℝ)) d) H).mpr ?_
 filter_upwards [l,e,b,c,(ple (zs (0:ℝ)) hw').mp hw] with i hX a h hp hw
 letI:=fi i;letI:=a.score.laws;exact(q i).1.1.1.1.1.1.2.zNw a.house.some.estate hw h hp hX
end Run
end
open scoped Performance
section
open RankCircuits.Growth RankCircuits
namespace Run
variable(z:Run)
def rangeLog(x:(nF ℝ)):(nF ℝ):=z.n*(x-z.fold)
variable{R:z.feed.sig.Wire}{r:z.Horn R}{I:qx}
structure cJ(x:z.Pool R)(f:z.z6 I r):Prop extends z.Cued x r where
 focus:z.Focus x f (z.rangeLog z.master)
 mass:z.G.Mod (z.cfg.multiple I)
 weight:(z.rc x).dim=z.base.unit*(z.G.res (z.cfg.multiple I)*z.G.res z.master)
lemma bar_mod:z.G.Mod z.bar:=z.cfg.on_r.2.mono z.cfg.rG.le
lemma Lc:z.G.Mod (2*z.bar):=(show z.G.Mod 2 from qb _).mul z.bar_mod
lemma kh:z.G.Mod 8:=by convert (show z.G.Mod 2 from qb _).pow 3 using 1;norm_num
lemma mG:z.G.Mod z.master:=z.bar_mod.pow 2
variable{x:z.Pool R}{f:z.z6 I r}{p:HPrime}
lemma qlR(h:z.cJ x f):(eG z.G.v (z.heard x<|q2 (K:=z.feed.knobs) R) (z.Z0*(z.cfg.multiple I*z.master))):=by
 refine(z.size_image h.toFeed _).symm.trans ?_
 rw[dcx,h.weight,←dcn h.mass z.mG,z.unit,←dcn z.O2.2.2 (h.mass.mul z.mG)];exact(daG<|z.O2.2.2.mul<|h.mass.mul z.mG).symm
variable[PrismAPI][wg I]
lemma sx(h:z.cJ x f)(hp:z.cfg.Has p):(eG z.G.v ((z.flood p x).dim.val) (z.Z0*z.cfg.vol (I:=I) (p:=p) z.cfg.sea z.cfg.earth)):=by
 refine AlmostEq.trans ?_ ((z.cfg.vol_all hp h.mass).symm.mul_left z.O2.2.2)
 have d:2*z.base.B=z.G.res (2*z.bar):=by
  unfold Params.B;rw[dcn,Scale.res_ofNat]
  · (exact daT (Settings.on_G z.cfg.toSettings).1)
  ·exact z.bar_mod
 have m:=z.Lc
 rw[flood,Chassis.red₂,z.base.Q.dim_red_pos hp,h.weight,d,mul_left_comm,z.unit,←dcn h.mass z.mG, <-dcn m (h.mass.mul z.mG),←dcn z.O2.2.2 (m.mul<|h.mass.mul z.mG)];exact(daG<|z.O2.2.2.mul<|m.mul<|h.mass.mul z.mG).symm
variable[z.qr.OffBook]
lemma aU(h:z.cJ x f)(hp:z.cfg.Has p):z.lock x f (z.cfg.sea (p:=p))=⊥ := by
 rw[← z.cfg.crates_master];apply z.ac hp h.toCued h.focus vF;have l:z.master<=z.cfg.fare p (z.cfg.countMaster p):=(z.cfg.fare_step ..).1;apply le_trans _<|dae l (by (linarith only[(ddZ z.high.toSettings).1]))
 rw[rangeLog,mul_sub];linarith only[z.Vd]
omit [PrismAPI] [wg I] in
private lemma qT5(h:z.cJ x f):(eG z.G.v (2*z.bar*((z.rangeLog z.master+8)*(z.Z0*z.cfg.multiple I/z.n) - z.heard x (q2 (K:=z.feed.knobs) R))) 0):=by
 have b:=z.Lc
 have g:(eG z.G.v ((z.rangeLog z.master+8)/z.n) z.master):=by
  rw[add_div,rangeLog,mul_div_cancel_left₀ _ (by(exact Much.nonzero z.high.bounds.2))];have g:=z.nv.shrink<|dcc.mp z.v.range.2;have c:=(daW z.qCt).shrink<|dcc.mp z.v.range.2
  simpa only[add_zero,sub_zero] using
   ((ddw z.master).congrSub c).add<|daW<|g.divTiny z.kh
 have k:=(g.mul_left h.mass).mul_left z.O2.2.2;rw[←mul_div_assoc,vs (z.rangeLog z.master+8),mul_div_assoc,dbd z.Z0];simpa only[sub_self,mul_zero] using(k.congrSub<|z.qlR h).mul_left b
variable[Spectrum.WAPI](g:Provisions z.p)
include g
open Params
lemma Wq(h:z.cJ x f)(hp:z.cfg.Has p){X:z.cfg.Land p I}(hX:z.cfg.sea<=X):(eG z.G.v ((z.lock x f X).dim.val) (z.Z0*z.cfg.vol z.cfg.sea (X⊓z.cfg.earth))):=by
 have t:=z.sx h hp
 rw[← z.cfg.vol_add link_rect (le_inf hX Land.sea_earth) inf_le_right,z.cfg.vol_inf,dch] at t
 have e:(eG z.G.v (2*z.bar*(8*(z.Z0*z.cfg.multiple I/z.n))) 0):=by
   have n:=z.nv.shrink<|dcc.mp z.v.range.2;have d:=daW<|n.divTiny<|z.O2.2.2.mul h.mass;simpa only[mul_zero] using(d.mul_left z.kh).mul_left z.Lc
 have r:0<=z.rangeLog z.master:=vj z.np.le<|dbt.mpr<|z.YN.2.trans<|one_le_two.trans z.sE
 have j(Y:z.cfg.Land p I) :(eG z.G.v (((z.flood p x).dim-(z.lock x f Y).dim).val)<|z.meter p x<|z.ya f Y) :=z.Ci hp h.toCued (z.y2 ..);have b:=j z.cfg.sea;rw[z.aU h hp,Zone.dim_bot,sub_zero] at b;obtain⟨a,c⟩:=z.qTs g r h.focus hp hX;have g:=j X;rw[da7] at g;apply AlmostLE.antisymm
 · have i:=(b.le.trans<|vz c).trans
    (((g.symm.add (.refl _)).add<|z.qT5 h).le)
   exact i.balance (by linarith only[])
 · have i:=(g.le.trans<|vz a).trans
    (((ddw _).add e).le)
   apply i.absorb t.symm.le;linarith only[]
lemma qTo(h:z.cJ x f)(hp:z.cfg.Has p):z.lock x f (z.cfg.earth (p:=p))=z.flood p x:=by refine dbw (z.PC h.toCued ..) ?_;have d:=z.Wq g h hp Land.sea_earth;rw[inf_idem] at d;exact dbI.mpr ((z.sx h hp).trans d.symm).le
end Run
end
open RankCircuits
namespace Production.Panel
local instance tideMod (P:Production) (S:P.Shape):Module (P.stage.g P.shard).𝕜 S.Sig:=S.mod
variable{P:Production}{S:P.Shape}(F:P.Panel S)
def wind:(P.Path->F.Line) →+ F.Sock.Label where
 toFun s i:=F.tape.symm (λa=>F.record (s a) i)
 map_zero':=by funext i;apply F.tape.injective;simp;rfl
 map_add' x y:=by funext i;apply F.tape.injective;simp;rfl
lemma zOi(s:P.Path->F.Line)(a i):F.spool a (F.wind s i)=F.record (s a) i :=congrFun (F.tape.apply_symm_apply _) a
abbrev gq:Voice F.Sock where
 Band:=P.Path->F.Line
 code u a:=F.replay (λi=>F.spool a<|u i)
 cast:=F.wind
 cast_code v:=by funext i;apply F.IQ;intro a;rw[zOi,F.record_replay]
abbrev music(a:P.Path):F.gq.Band →+ F.Line:=Pi.evalAddMonoidHom _ a
open Real
lemma qgc{f:Flyer P.toScenery}{k:P.U}(cover:P.Curtained)(h:f.Print (P.item k).sku P.tix)(le:∀a,P.n*(f.span a-P.fold)+4<=P.n*P.dial.width):P.gT (F.lot k) F.gq:=by
 let x:=F.lot k;let t:=x.prod x;intro u v e;funext a;let w:=P.n*(f.span a-P.fold)
 have r:2*exp (max w w+1)<(2:ℝ)^P.dial.k:=by
  rw[← log_lt_log_iff (by positivity) (by positivity),log_mul (by norm_num) (exp_pos _).ne',log_exp,log_pow,max_self]
  have b:=le a;rw[Dial.width,mul_div_cancel₀ _ (show(P.n:ℝ)≠0 from P.stage.n_pos.ne')] at b;unfold w;linarith only[b,Real.log_le_sub_one_of_pos (show(0:ℝ)<2 by norm_num)]
 have j(s):F.Box (max w w+1) (P.RI F.gq (P.call t s) a):=by
  rw[RI,dcT]
  exact((F.KB (Projects.fst x x) h cover a).range s).add
    ((F.KB (Projects.snd x x) h cover a).range s).neg
 apply(j u).qxW (j v) r;funext i
 have l:(P.call t u i).1-(P.call t u i).2=(P.call t v i).1-(P.call t v i).2 :=congrFun e i
 simpa only[RI,gq,Pi.sub_apply,map_sub,F.record_replay] using!
  vW (F.spool a) l
end Production.Panel
open RankCircuits.NSA.Pin21 NSA.Tiny NSA.Transfer NSA.ShelfModel Filter
namespace Run
variable(z:Run)
abbrev X04:Context X1M :=(let c1:=pT pS z.p vM;
  let c2:=pT c1 z.B0.val<|vC<|v0 (v3)<|wi<|v0 (v3) here;let c3:=pT c2 z.panel<|vC<|v0 (v0 (v3) vI) here;
  c3)
def gq:z.Horn z.Sock :=(imB1 z.X04 (z.Horn z.Sock) (d:=⟨_,vC<|v0 (w3<|wi<|w3 vJ)<|wi<|v0 (w4 vJ vI) here⟩)).pick (λρ=>ρ.2.gq)
variable[z.qr.OffBook]
set_option maxHeartbeats 510000 in
lemma qIh{k}{f:Advert z.qr}(b:f.Fit)(h:f.Print k):z.Cued (z.lot k) z.gq:=by
 refine⟨z.dA k,z.clear (z.dA k) ?_⟩;have r:=z.curtain
 have l(a):z.n*(f.width a-z.fold)+4<=z.n*z.A7:=by
  have d:0<=f.width a/\f.width a<=z.master:=b.qV a
  have l:f.width a-z.fold+2<=z.A7:=by
   linarith only[z.Gd,z.sE,z.YN.1,d.2]
  linarith only[dae l z.np.le,z.uA]
 let C:=pT (pT z.X04 f<|vC<|w3 vJ) k
  (vC<|w3<|pR vJ)
 obtain⟨j,q,m⟩:=C.ok;have P:=m.1.1.1.1.2;have F:=z.X04.sound (s:=λi=>(q i).1.1) m.1.1;have V:=(show rR j z.Sock.val _ from zr F);have X:=(show rR j (z.lot k) _ from zr (zm F m.2));have U:=(show rR j z.gq _ from zr F);have A:=(show rR j z.Path _ from zt (zm zk P));have B:=(show rR j z.A7 _ from zr (zm zk P));have N:=(show rR j z.cfg.n _ from zr (zm zk (show rR j (pH z.p) _ from zr (zm zk P))));have H:=phnat (α:=ℝ) N;have D:=(show rR j z.fold _ from zr (zm zk P));have K:=(V8x _ _ _ _<|zm (zm (zm zk P) m.1.2) m.2).mp h;have T:=(V8x _ _ _ _<|zm zk P).mp r
 have L:=(tr_all z.Path _ (λa=>z.n*(f.width a-z.fold)+4<=z.n*z.A7) (λi a=>let u:=q i;let P:=u.1.1.1.1.2;(P.n:ℝ)*(u.1.2.span a-P.fold)+4<=P.n*P.dial.width) A (by
   intro a t y g;have W:=(show rR t.stage (f.width a) _ from zr (zm (zm (zm zk<|P.reidx t)<|m.1.2.reidx t) g))
   exact ple (pa (pm (H.reidx t)<|ps W<|D.reidx t)<|zs (4:ℝ))<|pm (H.reidx t)<|B.reidx t)).mp l
 have v:Tr j (z.gT (z.lot k) z.gq)
   (λi=>(q i).1.1.1.1.2.gT ((q i).1.1.2.lot (q i).2) (q i).1.1.2.gq):=by
  refine V8x
   ((u:(u:(u:(_:Unit)×Production)×u.2.Shape)×u.1.2.Ore u.2)×FQ.Voice u.1.2)
   _ _ (λi=>let a:=(q i).1.1;⟨⟨⟨⟨(),a.1.1.2⟩,a.2.Sock⟩,a.2.lot (q i).2⟩,a.2.gq⟩) ?_
  exact zm (zm (zm (zm zk P) V) X) U
 refine v.mpr ?_
 filter_upwards [T,K,L] with i r h l
 exact(q i).1.1.2.qgc r h l
end Run
end
section
open RankCircuits Square Gate Gems FQ NumberField WPrism DeskTheory
namespace Scenery
variable(z:Scenery)
abbrev twins:=z.L ⊕ z.L
def join:z.Rod×z.Rod ≃+ (z.twins->𝓞 z.K) where
 toFun x:=Sum.elim x.1 x.2
 invFun f:=(f ∘ .inl,f ∘ .inr)
 left_inv _:=rfl
 right_inv f:=by funext i;cases i <;> rfl
 map_add' _ _:=by funext i;cases i <;> rfl
def cb:z.Rod×z.Rod ≃+ z.Tape z.twins :=z.join.trans<|z.kit.coord _
end Scenery
namespace Production.Panel
local instance tideMod2 (P:Production) (S:P.Shape):Module (P.stage.g P.shard).𝕜 S.Sig:=S.mod
variable{P:Production}{S:P.Shape}(F:P.Panel S)
abbrev qdy:=F.Seats->P.Tape P.L
def yx(a:P.Path):P.PA F.Seats P.L F.gq where
 toFun x s:=P.encode<|F.music a x s.1 s.2
 map_zero':=by funext s;exact map_zero P.encode
 map_add' _ _:=by funext s;simp
abbrev zKF:=F.gq.prod F.gq
def gi(a:P.Path):P.PA F.Seats P.twins F.zKF where
 toFun x s:=P.cb (F.music a x.1 s.1 s.2,F.music a x.2 s.1 s.2)
 map_zero':=by funext s;exact map_zero _
 map_add' _ _:=by funext s;rw[Pi.add_apply,← map_add];rfl
variable{f:Flyer P.toScenery}{k:P.U}{a:P.Path}
 (h:f.Print (P.item k).sku P.tix) (cover:P.Curtained)
 (empty:∀b,b≠a->f.span b=0)
include h cover empty
lemma recover{R:P.Shape}{x:P.Ore R}{g:R.Hom F.Sock}(m:Projects x (F.lot k) g){u v}(e:F.l5 x ((F.spool a).comp g) u=F.l5 x ((F.spool a).comp g) v):P.hear x g u=P.hear x g v:=by
 funext i;apply F.IQ;intro b
 have E:F.l5 x ((F.spool b).comp g) u=F.l5 x ((F.spool b).comp g) v:=by
  by_cases ha:b=a
  ·subst b;exact e
  have r:=(F.KB m h cover b).range
  have j:P.n*(f.span b-P.fold)<0 :=mul_neg_of_pos_of_neg P.stage.n_pos<|sub_neg.mpr (by rw[empty b ha];exact P.jJ)
  exact((r u).zero j).trans ((r v).zero j).symm
 have H:=vW F.record E;rw[PL,PL] at H;exact congrFun H i
set_option maxHeartbeats 385000 in
lemma qCh :P.Focus F.xD (P.n*(f.span a-P.fold)) (P.floor<|F.lot k) (P.tC (F.lot k)<|F.yx a):=by
 have m:=Projects.refl<|F.lot k;have b:=F.KB m h cover a
 refine⟨?_,λu s=>b.range u s.1 s.2,λs =>(b.timbre s.1 s.2).by_eq (λ _ _=>vW P.encode)⟩;intro u v e;apply P.EF
 exact F.recover h cover empty m
  (funext λi=>funext λj=>P.encode.injective<|congrFun e (i,j))
set_option maxHeartbeats 1160000 in
lemma qCg :P.Focus F.xD (P.n*(f.span a-P.fold)) (P.floor<|F.duo k k) (P.tC (F.duo k k)<|F.gi a):=by
 have l:=Projects.fst (F.lot k)<|F.lot k;have r:=Projects.snd (F.lot k)<|F.lot k;have b:=F.KB l h cover a;have c:=F.KB r h cover a;constructor
 · intro u v e
   have t(s):=P.cb.injective<|congrFun e s
   have left:F.l5 (F.duo k k) ((F.spool a).comp<|LinearMap.fst (P.stage.g P.shard).𝕜 _ _) u = F.l5 (F.duo k k) ((F.spool a).comp<|LinearMap.fst (P.stage.g P.shard).𝕜 _ _) v :=
    funext λm=>funext λn=>vW Prod.fst<|t (m,n)
   have right:F.l5 (F.duo k k) ((F.spool a).comp<|LinearMap.snd (P.stage.g P.shard).𝕜 _ _) u = F.l5 (F.duo k k) ((F.spool a).comp<|LinearMap.snd (P.stage.g P.shard).𝕜 _ _) v :=
    funext λm=>funext λn=>vW Prod.snd<|t (m,n)
   apply P.EF;funext i
   exact Prod.ext (congrFun (F.recover h cover empty l left) i)
    (congrFun (F.recover h cover empty r right) i)
 · rintro u s ⟨(i|i),j⟩
   ·exact b.range u s.1 s.2 (i,j)
   ·exact c.range u s.1 s.2 (i,j)
 · intro s
   exact(b.timbre s.1 s.2).by_pair (c.timbre s.1 s.2)
    (λ _ _ e d=>vW P.cb<|Prod.ext e d)
end Production.Panel
end
open RankCircuits Square Gate Gems FQ NSA Pin21 Growth HX ScaleSeq
open scoped Performance
section
open RankCircuits RankCircuits.NSA.Pin21 NSA.Tiny NSA.Transfer NSA.ShelfModel Filter
namespace Run
variable(z:Run)
def yx:z.z6 z.cfg.L z.gq :=by refine(imB1 (let c1:=pT pS z.p vM;let c2:=pT c1 z.B0.val<|vC<|v0 (v3)<|wi<|v0 (v3) here;let c3:=pT c2 z.panel<|vC<|v0 (v0 (v3) vI) here;c3) _).pick ?_;exact(λρ=>ρ.2.yx (.inl 0))
abbrev Ov:=z.Both z.gq z.gq
def gi:z.z6 z.cfg.twin z.Ov :=by refine(imB1 (let c1:=pT pS z.p vM;let c2:=pT c1 z.B0.val<|vC<|v0 (v3)<|wi<|v0 (v3) here;let c3:=pT c2 z.panel<|vC<|v0 (v0 (v3) vI) here;c3) _).pick ?_;exact(λρ=>ρ.2.gi (.inl 0))
variable[PrismAPI][z.qr.OffBook]
abbrev sail(x:(nF ℝ)):=z.lot<|z.N3 x
abbrev mast:=z.sail z.master
abbrev QC:=z.combine z.mast z.mast
lemma Pb{x}(hx:z.Size x):z.Cued (z.sail x) z.gq :=z.qIh (z.KS hx)<|z.XA hx
private lemma X12{j:QEM}{q:Sample->X1M}(m:z.X04.valid j q){I:qx}{L:Sample->Type}{R:z.Reg}{S:∀i,(q i).1.1.2.Shape}{r:z.Horn R}{V:∀i,FQ.Voice<|S i}{x:z.Pool R}{X:∀i,(q i).1.1.2.Ore<|S i}{f:z.z6 I r}{F:∀i,(q i).1.1.2.PA (q i).2.Seats (L i)<|V i}{w:Hy ℝ}{W:Sample->ℝ}(a:rR j R.val S)(b:rR j I L)(c:rR j r V)(d:rR j f F)(e:rR j x X)(g:rR j w W):Tr j (z.Focus x f w) (λi=>let P:=(q i).1.1.2;P.Focus (q i).2.xD (W i) (P.floor<|X i)<|P.tC (X i)<|F i):=by let t:=pT (z.X1Q x f) w vM;let u:Sample->X0x t:=λi=>⟨⟨⟨⟨⟨⟨q i,S i⟩,L i⟩,V i⟩,F i⟩,X i⟩,W i⟩;exact V8x _ _ _ u<|t.sound (s:=u) ⟨⟨⟨⟨⟨⟨m,a⟩,b⟩,c⟩,d⟩,e⟩,g⟩
set_option maxHeartbeats 740000 in
private lemma X3d{j:QEM}{q:Sample->X1M}{k:z.Ticket}{k':∀i,(q i).1.1.2.U}{w:Hy ℝ}{w':Sample->ℝ}(m:z.X04.valid j q)(a:rR j k k')(H:rR j w w'):Tr j (z.Focus (z.lot k) z.yx w/\z.Focus (z.combine (z.lot k)<|z.lot k) z.gi w) (λi=>let P:=(q i).1.1.2;let R:=(q i).2;let K:=k' i;P.Focus R.xD (w' i) (P.floor<|R.lot K) (P.tC (R.lot K)<|R.yx (.inl 0)) /\ P.Focus R.xD (w' i) (P.floor<|R.duo K K) (P.tC (R.duo K K)<|R.gi (.inl 0))):=by
 have P:=m.1.1.2;have F:=z.X04.sound (s:=q) m;have T:=(show rR j z.feed.f (λi=>(q i).1.1.2.frame) from zr (zm zk P));have V:=(show rR j z.Sock.val (λi=>(q i).2.Sock) from zr F);have X:=(show rR j (z.lot k) (λi=>(q i).2.lot<|k' i) from zr (zm F a));have U:=(show rR j z.gq (λi=>(q i).2.gq) from zr F);have S:=(show rR j (pH z.p) _ from zr (zm zk P));have L:=(show rR j z.cfg.L (λi=>(q i).1.1.2.L) from zt (zm zk S));have B:=(show rR j z.yx (λi=>(q i).2.yx (.inl 0)) from zr F);have G:=z.qgx (R:=z.Sock) (S:=z.Sock) (x:=z.lot k) (y:=z.lot k) T V V X X;have h:=(show rR j z.cfg.twin (λi=>(q i).1.1.2.twins) from zt (zm zk L))
 have l:rR j z.Ov (λi=>(q i).2.zKF):=by
  refine zr (Γ:= (ρ:(ρ:(ρ:(ρ:(_:Unit)×FQ.Frame)×Gems.Shape ρ.2.g) × Gems.Shape ρ.1.2.g)×FQ.Voice ρ.1.2)×FQ.Voice ρ.1.2)
   (s:=λi=>let a:=q i;⟨⟨⟨⟨⟨(),a.1.1.2.frame⟩,a.2.Sock⟩,a.2.Sock⟩,a.2.gq⟩,a.2.gq⟩) ?_
  exact zm (zm (zm (zm (zm zk T) V) V) U) U
 have t:=(show rR j z.gi (λi=>(q i).2.gi (.inl 0)) from zr F);have u:=z.X12 (q:=q) (R:=z.Sock) (r:=z.gq) (I:=z.cfg.L) (f:=z.yx) (x:=z.lot k) (w:=w) m V L U B X H
 have v:=z.X12 (q:=q) (R:=vq (K:=z.feed.knobs) z.Sock z.Sock) (r:=z.Ov) (I:=z.cfg.twin) (f:=z.gi) (x:=z.combine (z.lot k)<|z.lot k) (w:=w) m G.1 h l t G.2 H;exact za u v
set_option maxHeartbeats 720000 in
private lemma X19(f:Advert z.qr)(k:z.Ticket)(h:f.Print k)(empty:∀a,a≠z.here->f.width a=0):z.Focus (z.lot k) z.yx (z.rangeLog<|f.width z.here) /\ z.Focus (z.combine (z.lot k)<|z.lot k) z.gi (z.rangeLog<|f.width z.here):=by
 let C:=pT (pT z.X04 f<|vC<|w3 vJ) k
  (vC<|w3<|pR vJ)
 obtain⟨j,q,m⟩:=C.ok;let t:=λi=>(q i).1.1;have P:=m.1.1.1.1.2;have A:=(show rR j z.Path _ from zt (zm zk P));have S:=(show rR j (pH z.p) _ from zr (zm zk P));have N:=(show rR j z.cfg.n _ from zr (zm zk S));have D:=(show rR j z.fold _ from zr (zm zk P));have R:=(show rR j (0:z.view.Pad) _ from zr (zm zk P));have J:=(show rR j z.here _ from zr (zm (zm zk P) R));have W:=(show rR j (f.width z.here) _ from zr (zm (zm (zm zk P) m.1.2) J));have H:=pm (phnat (α:=ℝ) N)<|ps W D;have K:=(V8x _ _ _ _<|zm (zm (zm zk P) m.1.2) m.2).mp h;have E:=(V8x _ _ _ _<|zm zk P).mp z.curtain
 have I:=(tr_all z.Path _ (λa=>a≠z.here->f.width a=0) (λi a=>a≠Sum.inl 0->(q i).1.2.span a=0) A (by
   intro a r y g;have w:=(show rR r.stage (f.width a) _ from zr (zm (zm (zm zk<|P.reidx r)<|m.1.2.reidx r) g))
   exact zh (zn<|ze g<|J.reidx r)<|ze w<|zs (0:ℝ))).mp empty
 refine(z.X3d (q:=t) (k:=k) (w:=z.rangeLog<|f.width z.here) m.1.1 m.2 H).mpr ?_
 filter_upwards [K,E,I] with i h c e
 exact⟨(t i).2.qCh h c e,(t i).2.qCg h c e⟩
lemma qCk{x}(hx:z.Size x):z.Focus (z.sail x) z.yx (z.rangeLog x):=by simpa only[z.AC] using(z.X19 _ _ (z.XA hx)<|z.zT x).1
lemma qCi:z.Focus z.QC z.gi (z.rangeLog z.master):=by simpa only[z.AC] using(z.X19 _ _ (z.XA z.u9)<|z.zT z.master).2
lemma KG4:z.Cued z.mast z.gq:=z.Pb z.u9
lemma together:z.Cued z.QC z.Ov:=z.KG4.combine z.KG4
variable[z.Starry]
lemma bF{x}(hx:z.Size x):(z.rc<|z.sail x).dim=z.base.unit*z.G.res x :=(z.zGi hx).dim.symm.trans<|z.dims hx
lemma Zf:z.cJ z.mast z.yx:=by refine⟨z.KG4,z.qCk z.u9,z.cfg.modL,?_⟩;rw[z.cfg.multiple_L,dc7,dbr];exact z.bF z.u9
lemma Q1J:z.cJ z.QC z.gi:=by
 refine⟨z.together,z.qCi,z.cfg.modTwin,?_⟩
 rw[QC,z.cH z.KG4.toFeed z.KG4.toFeed,Zone.dim_prod,z.cfg.multiple_twin,Scale.res_ofNat,mast,z.bF z.u9,two_mul,dch]
end Run
end
section
open RankCircuits.NSA
section
open RankCircuits
section
variable{G:sC}{sigX:Sig G}{H:HX G sigX}{o:Obs G}
 {A B C D:sigX.Wire}
structure gQ(X:H.Zone A)(f:sigX.Arr A B)(Y:H.Zone B):Prop where
 onto:X.image f=Y
 dim:Y.dim=X.dim
namespace gQ
variable{X:H.Zone A}{f:sigX.Arr A B}{Y:H.Zone B}
 (h:gQ X f Y)
include h
lemma act{x:H.Pin o A}(m:((X).contains x)):((Y).contains<|H.act f x):=by rw[← h.onto];exact dce _ m
lemma lift{y:H.Pin o B}(m:((Y).contains y)):∃x,(X).contains x/\H.act f x=y:=by rw[← h.onto] at m;exact db6.mp m
lemma inj{x y:H.Pin o A}(m:((X).contains x))(n:((X).contains y))(e:H.act f x=H.act f y):x=y:=by
 have b:X.ker f=⊥ := by
  have:=X.dim_ker_add_image f
  rw[h.onto,h.dim] at this;exact ddp.mp (by simpa using this)
 have a:((X.ker f).contains (x-y)) :=Zone.mem_ker.mpr ⟨X.sub_mem m n,by simp[e]⟩
 rw[b,Zone.mem_bot] at a;exact sub_eq_zero.mp a
lemma dim_image{U}(l:U<=X):(U.image f).dim=U.dim :=Zone.dim_image_of_inj λ _ m e=>h.inj (l m) X.zero_mem (by simp[e])
lemma mem{U}(l:U<=X){x:H.Pin o A}(m:((X).contains x)):((U.image f).contains<|H.act f x)↔((U).contains x):=by refine⟨λa => ?_,dce f⟩;obtain⟨y,n,e⟩:=db6.mp a;exact h.inj (l n) m e ▸ n
lemma hO{U:H.Zone C}{g:sigX.Arr C D}{V:H.Zone D}(k:gQ U g V):gQ (X.prod U) (f.prod g) (Y.prod V):=by
 constructor
 ·rw[Zone.image_prod,h.onto,k.onto]
 ·rw[Zone.dim_prod,Zone.dim_prod,h.dim,k.dim]
end gQ
end
namespace Run
variable(z:Run)
abbrev nT:=z.pull.prod z.pull
variable[PrismAPI][z.qr.OffBook]
abbrev b3(p:HPrime):=z.base.red₂ p<|z.axis z.master
lemma qOX:lL z.b3:=by
 refine vD λJ _ h => ?_
 exact(wb ((Chassis.legal_red₂ z.base J).app h) z.B0).app
  (v2 (z.axis z.master) J)
variable[z.Starry]
lemma lD(p){x}(hx:z.Size x):gQ (z.flood p<|z.sail x) z.pull (z.base.red₂ p<|z.axis x):=by have h:=z.zGi hx;rw[axis,h.zoE];exact⟨rfl,(h.red p).dim⟩
lemma anchor(p):gQ (z.flood p z.mast) z.pull (z.b3 p) :=z.lD p z.u9
lemma KCZ(p):gQ (z.flood p z.QC) z.nT ((z.b3 p).prod<|z.b3 p):=by rw[QC,z.Sd p z.KG4.toFeed z.KG4.toFeed];exact(z.anchor p).hO (z.anchor p)
lemma oZ(p){x}(hx:z.Size x):z.base.red₂ p (z.axis x)<=z.b3 p :=z.base.Q.red_mono _<|z.widen hx z.u9<|vz hx.2
end Run
end
open RankCircuits.Growth RankCircuits.Tropic RankCircuits.Tropic.Steps RankCircuits
namespace Run
variable(z:Run)
lemma Qv{d:z.G.R}{w:(nF ℝ)}(h:(eG z.G.v d.val (z.Z0*w))):(eG z.G.v ((d/z.base.unit).val) w):=by
 have l:(eG z.G.v ((d/z.base.unit).val) (d.val/z.Z0)):=by
  have e:d/z.base.unit=z.G.res (d.val/z.Z0):=by
   rw[z.unit,Scale.res_div d.mod z.O2.2.2 (λg=>g<|dcg z.O2.1),deh]
  rw[e];rw[daU];exact(daG<|d.mod.mul (dcg z.O2.1).invBound).symm
 refine l.trans ?_;have m:z.G.Mod z.Z0⁻¹:=(dcg z.O2.1).invBound;have k:=h.mul_left m;rw[inv_mul_cancel_left₀ (daS.trans_le z.O2.1).ne'] at k;rwa[div_eq_inv_mul]
variable[PrismAPI][z.qr.OffBook]{p:HPrime}
abbrev O4(X:z.cfg.soil p):=(z.lock z.mast z.yx X).image z.pull
abbrev Q08(X:z.cfg.ground p):=(z.lock z.QC z.gi X).image z.nT
omit [z.qr.OffBook] in
private lemma aw{I:qx}{R T:z.feed.sig.Wire}(a:∀p,z.cfg.Land p I->z.H.Zone R)(ha:lL a)(b:z.Via R T):lL (λp X=>(a p X).image b):=by
 refine λJ=>vB λK _ p h=>vB λL t X k => ?_
 exact((wb (wb (z.H.legal_imageZone L) R) T).app<|(((ha K).app h).reindex t).app k).app (wR b)
lemma qPW:lL (@O4 z _ _):=z.aw _ (z.qTr z.KG4 z.yx) _
lemma Q1N:lL (@Q08 z _ _):=z.aw _ (z.qTr z.together z.gi) _
variable[z.Starry]
lemma nU(X:z.cfg.soil p):z.O4 X<=z.b3 p :=(Zone.image_mono _ (z.PC z.KG4 ..)).trans (z.anchor p).onto.le
lemma Q0c(X:z.cfg.ground p):z.Q08 X<=(z.b3 p).prod (z.b3 p) :=(Zone.image_mono _ (z.PC z.together ..)).trans (z.KCZ p).onto.le
lemma zlu(hp:z.cfg.Has p):z.O4 (p:=p) z.cfg.sea=⊥ := by
 rw[O4,z.aU z.Zf hp,Zone.image_bot]
variable[Spectrum.WAPI](g:Provisions z.p)
include g
lemma zlr(hp:z.cfg.Has p):z.O4 (p:=p) z.cfg.earth=z.b3 p:=by rw[O4,z.qTo g z.Zf hp,(z.anchor p).onto]
lemma nb(hp:z.cfg.Has p){X:z.cfg.soil p}(h:z.cfg.sea<=X):(eG z.G.v (((z.O4 X).dim/z.base.unit).val)<|z.cfg.vol z.cfg.sea (X⊓z.cfg.earth)):=by rw[O4,(z.anchor p).dim_image (z.PC z.KG4 ..)];exact z.Qv<|z.Wq g z.Zf hp h
lemma Q0b(hp:z.cfg.Has p){X:z.cfg.ground p}(h:z.cfg.sea<=X):(eG z.G.v (((z.Q08 X).dim/z.base.unit).val)<|z.cfg.vol z.cfg.sea (X⊓z.cfg.earth)):=by
 have e:=(z.KCZ p).dim_image<|z.PC z.together z.gi X
 exact(vW (λt:z.G.R=>eG z.G.v ((t/z.base.unit).val)<|z.cfg.vol z.cfg.sea (X⊓z.cfg.earth)) e.symm).mp (z.Qv<|z.Wq g z.Q1J hp h)
end Run
end
open RankCircuits.Growth RankCircuits RankCircuits.NSA.Pin21 NSA.Tiny NSA.Transfer NSA.ShelfModel Filter
namespace Run
variable(z:Run){R:z.feed.sig.Wire}{r:z.Horn R}{o:Obs z.G}
lemma fe{x:z.Pool R}{p:HPrime}{y:z.H.Pin o R}(q:z.Cued x r)(m:((z.flood p x).contains y)){u:z.Call r}(v:z.Valid u){a}(pos:0<=a)(mod:z.G.Mod a):((z.mute p x u).contains<|y.roll<|z.G.res a)↔((z.mute p x<|z.feed.waitCmd u a).contains y):=by rw[mute,mute,z.press.mute_wait _ q.listen v pos mod,Zone.mem_rollPre,deI m]
variable[PrismAPI][z.qr.OffBook]
 {I:qx} [fin:wg I]
 {p:HPrime} {d:z.cfg.Pulse p} {t:z.G.R}
private abbrev X0L :=(ρ:(_:(_:(_:(_:Unit)×StationField)×Nat.Primes)×ℕ)×ℝ) × ((p:Nat.Primes)->Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)
private abbrev X03(q:X0L):=q.2 q.1.1.1.2
private abbrev X1C:=(ρ:X0L)×(X03 ρ).Chip
private lemma X0o{j:QEM}{q:Sample->X0L}{C:∀i,(X03<|q i).Chip}{e:Transfer.Prog.Env X1C}(f:∀a:X0L,(X03 a).Chip->ℝ)(m:Transfer.Prog.Models j e (λi=>⟨q i,C i⟩)):rR j (Transfer.Prog.read X1C (λ _=>ℝ) (λρ=>f ρ.1 ρ.2) e (nF ℝ)<|Transfer.Prog.fits _ _ _ _ _ _ m<|zs ℝ) (λi=>f (q i)<|C i) :=Transfer.Prog.rep_read _ _ _ _ _ _ _ m
set_option maxHeartbeats 340000 in
private lemma X1D{j:QEM}{q:Sample->X0L}(A:Params)(H:Transfer.Prog.Models j (A.landSpace p).e q){c:A.Cell p}{C:∀i,(X03<|q i).Chip}(g:rR j c C):rR j c.freq (λi=>(C i).cell.b)/\rR j c.tick (λi=>(C i).P.μ) /\ rR j c.lo (λi=>(C i).cell.a):=by
 have M:=zm (α:=λρ=>(X03 ρ).Chip) (I:=A.chip p) (x:=c) (y:=C) H g
 exact⟨X0o (q:=q) (C:=C) (λ _ x=>x.cell.b) M,X0o (q:=q) (C:=C) (λ _ x=>x.P.μ) M,X0o (q:=q) (C:=C) (λ _ x=>x.cell.a) M⟩
set_option maxHeartbeats 840000 in
private lemma X1W{j:QEM}{q:Sample->X0L}(A:Params){d:A.Pulse p}(H:Transfer.Prog.Models j (A.landSpace p).e q){a:Hy ℝ}{W:Sample->ℝ}{D:∀i,(X03<|q i).Chip->ℕ}(N:rR j A.n (λi=>(q i).1.1.2))(hw:rR j a W)(hd:rR j d D):Tr j (∀c:A.Cell p,a*A.n*c.freq<=d c*c.tick) (λi=>∀c:(X03<|q i).Chip,W i*(q i).1.1.2*c.cell.b<=D i c*c.P.μ) /\ Tr j (∀c:A.Cell p,d c*c.tick<=a*A.n*c.lo) (λi=>∀c:(X03<|q i).Chip,D i c*c.P.μ<=W i*(q i).1.1.2*c.cell.a):=by
 have n:=pm hw<|phnat (α:=ℝ) N;have G:=(show rR j (A.chip p) (λi=>(X03<|q i).Chip) from zt H)
 have lo:=tr_all (A.chip p) (λi=>(X03<|q i).Chip) (λc:A.Cell p=>a*A.n*c.freq<=d c*c.tick)
  (λi c=>W i*(q i).1.1.2*c.cell.b<=D i c*c.P.μ) G (by
   intro c r y g;have M:=X1D (p:=p) (q:=λi=>q<|r i) (c:=c) (C:=y) A (H.reidx r) g;have w:=phnat (α:=ℝ)<|db2 (G.reidx r) (zs ℕ) (hd.reidx r) g
   exact ple (pm (n.reidx r) M.1)
    (pm w M.2.1))
 have h:=tr_all (A.chip p) (λi=>(X03<|q i).Chip) (λc:A.Cell p=>d c*c.tick<=a*A.n*c.lo)
  (λi c=>D i c*c.P.μ<=W i*(q i).1.1.2*c.cell.a) G (by
   intro c r y g;have M:=X1D (p:=p) (q:=λi=>q<|r i) (c:=c) (C:=y) A (H.reidx r) g;have w:=phnat (α:=ℝ)<|db2 (G.reidx r) (zs ℕ) (hd.reidx r) g
   exact ple (pm w M.2.1)
    (pm (n.reidx r) M.2.2))
 exact⟨lo,h⟩
set_option maxHeartbeats 1290000 in
private lemma X2q(hp:z.cfg.Has p)(f:z.z6 I r){X:z.cfg.Land p I}(h:z.cfg.sea<=X)(x:z.Pool R)(a:Hy ℝ)(nn:0<=a*z.n){j:QEM}{q:Sample->X0M}(m:(z.X07 p f).valid j q)(fi:∀i,Finite (q i).1.1.1.2){Y:∀i,(q i).1.1.1.1.1.1.1.1.2.Ore (q i).1.1.2}{W:Sample->ℝ}{U:∀i,(X02<|q i).Land (q i).1.1.1.2}{D:∀i,(X02<|q i).Chip->ℕ}(hy:rR j x Y)(hw:rR j a W)(hu:rR j X U)(hd:rR j d D):((∀c:z.cfg.Cell p,a*z.n*c.freq<=d c*c.tick) -> z.gB p x (z.feed.waitCmd (z.ya f X) a) (z.ya f<|(z.cfg.time d).pull X)) /\ ((∀c:z.cfg.Cell p,d c*c.tick<=a*z.n*c.lo) -> z.gB p x (z.ya f<|(z.cfg.time d).pull X) (z.feed.waitCmd (z.ya f X) a)):=by
 have P:=m.1.1.1.1.1.1.1.1.2;have S:=(show rR j (pH z.p) _ from zr (zm zk P));have N:=(show rR j z.cfg.n (λi=>(q i).1.1.1.1.1.1.1.1.2.n) from zr (zm zk S));have F:=(show rR j z.feed.f _ from zr (zm zk P));have H:=z.X0R (q:=q) (p:=p) (f:=f) m;have J:=m.1.1.1.2;have M:=zm (α:=λ _=>Type) (I:=nF Type) (x:=I) (y:=λi=>(q i).1.1.1.2) H J;have A:=(show rR j (z.cfg.sea (p:=p) (I:=I)) _ from zr M);have B:=(show rR j (z.cfg.time (I:=I) d) _ from zr (zm M hd));have T:=(show rR j ((z.cfg.time d).pull X) _ from zr (zm (zm (zm M J) B) hu));have w:=z.X0K (q:=q) (X:=X) (p:=p) (f:=f) m fi hu;have t:=z.X0K (q:=q) (X:=(z.cfg.time d).pull X) (p:=p) (f:=f) m fi T;have k:=m.1.1.2;have V:=m.1.2
 have L:=(show rR j (z.feed.waitCmd (z.ya f X) a) _ from zr (zm (zm (zm (zm (zm zk F) k) V) w) hw));have v:=z.X0U (R:=R) (r:=r) (x:=x) (p:=p) P k V hy m.1.1.1.1.1.2 L t;have u:=z.X0U (R:=R) (r:=r) (x:=x) (p:=p) P k V hy m.1.1.1.1.1.2 t L;have n:=pm hw<|phnat (α:=ℝ) N;obtain⟨lo,b⟩:=X1W (q:=λi=>X1B<|q i) z.cfg (a:=a) (d:=d) (p:=p) H N hw hd;have l:=(V8x _ _ _ _<|zm (zm M A) hu).mp h;have s:=(V8x _ _ _ _<|zm zk P).mp z.score;have c:=(z.X1P (q:=q) (p:=p) (f:=f) m).mp hp;refine(za (zh lo v)<|zh b u).mpr ?_
 filter_upwards [l,s,c,(ple (zs (0:ℝ)) n).mp nn] with i h s hp nn
 letI:=fi i;letI:=s.laws
 exact⟨(q i).1.1.1.1.1.1.1.1.2.qsb _ _ _ hp (D i) h nn,(q i).1.1.1.1.1.1.1.1.2.qsa _ _ _ hp (D i) h nn⟩
set_option maxHeartbeats 450000 in
private lemma X10(hp:z.cfg.Has p)(f:z.z6 I r){X:z.cfg.Land p I}(h:z.cfg.sea<=X)(x:z.Pool R)(a:Hy ℝ)(nn:0<=a*z.n):((∀c:z.cfg.Cell p,a*z.n*c.freq<=d c*c.tick) -> z.gB p x (z.feed.waitCmd (z.ya f X) a) (z.ya f<|(z.cfg.time d).pull X)) /\ ((∀c:z.cfg.Cell p,d c*c.tick<=a*z.n*c.lo) -> z.gB p x (z.ya f<|(z.cfg.time d).pull X) (z.feed.waitCmd (z.ya f X) a)):=by
 refine z.X15 (A:=z.cfg.parcel p I) (α:=λt=>(X02 t).Land t.1.1.1.2)
  p f x a X (z.X0i p f) ?_
 intro k q₀ m₀ fi₀ Y W U hy₀ hw₀ hu₀;have l:=z.X0R (q:=q₀) (p:=p) (f:=f) m₀;have s:=(show rR k (z.cfg.chip p) _ from zt l);obtain⟨e,D,u⟩:=(dcR s<|zs ℕ).exists_rep d;let j:=e.stage;let q:=λi=>q₀<|e i
 exact z.X2q (d:=d) (q:=q) (j:=j) hp f h x a nn ((z.X07 p f).ext m₀ e)
  (λi=>fi₀<|e i) (hy₀.reidx e) (hw₀.reidx e) (hu₀.reidx e) u
lemma zre{x:z.Pool R}{y:z.H.Pin o R}(hp:z.cfg.Has p)(q:z.Cued x r)(k:z.cfg.Plays d t)(f:z.z6 I r){X:z.cfg.Land p I}(h:z.cfg.sea<=X)(m:((z.flood p x).contains y)):((z.lock x f X).contains<|y.roll t)↔((z.lock x f<|(z.cfg.time d).pull X).contains y):=by
 have v:=z.y2 f X;have w:=z.y2 f<|(z.cfg.time d).pull X;unfold lock;constructor
 · obtain⟨a,j,l,rfl,b⟩:=k.low
   rw[z.fe q m v j l];intro u;refine z.bonus hp q (v.waitCmd j) w ?_ u;have s:0<=a*z.n:=(by nlinarith only[j,(ddZ z.high.toSettings).1]);exact(z.X10 (d:=d) hp f h x a s).1 b
 · obtain⟨a,j,l,rfl,c⟩:=k.high
   rw[z.fe q m v j l];intro u;refine z.bonus hp q w (v.waitCmd j) ?_ u;have s:0<=a*z.n:=(by nlinarith only[j,(ddZ z.high.toSettings).1]);exact(z.X10 (d:=d) hp f h x a s).2 c
lemma zlt[z.Starry]{x:z.H.Pin o z.B0}(hp:z.cfg.Has p)(k:z.cfg.Plays d t){X:z.cfg.soil p}(h:z.cfg.sea<=X)(m:((z.b3 p).contains x)):((z.O4 X).contains<|x.roll t)↔((z.O4<|(z.cfg.time d).pull X).contains x):=by
 have:wg z.cfg.L:=z.qr.fin;obtain⟨y,n,rfl⟩:=(z.anchor p).lift m
 rw[O4,O4,← Pin.act_roll,(z.anchor p).mem (z.PC z.KG4 ..)<|Zone.roll_mem _ t n,(z.anchor p).mem (z.PC z.KG4 ..) n];exact z.zre hp z.KG4 k z.yx h n
end OAI.NumberTheory.EllipticRank.Casting.Run
namespace OAI.NumberTheory.EllipticRank.Casting
open RankCircuits Square Gate Gems FQ NSA Pin21 Growth HX ScaleSeq
open scoped Performance
section
open RankCircuits.NSA RankCircuits
namespace Run
variable(z:Run)
namespace Bench
open Filter
variable{z}(b:z.Bench){I:qx}[wc z.G I]
local instance:(⊤ : Obs z.G).q.Small I:=inferInstanceAs<|wc z.G I
local instance:z.feed.knobs.Ar I:=⟨inferInstance⟩
private lemma X29{G:sC}{K:HX.Sig G}{C:HX G K}{s:Obs G}{J:oI}[wc G J][s.q.Small J]{W:J->K.Wire}{U:∀i,C.Zone<|W i}{a:∀i,C.Pin s<|W i}(hw:lL W)(hu:lL U)(ha:lL a)(h:∀i,(U i).contains<|a i):(Zone.pi U).contains (Pin.pi a):=by rw[Zone.mem_pi hw hu];intro i;rw[Pin.eval_pi i hw ha];exact h i
set_option maxHeartbeats 320000 in
lemma zHH{k:I->z.Ticket}(lk:lL k){a:I->z.C.Pin ⊤ z.Sock}(la:lL a)(h:∀i,((z.cable<|k i).contains<|a i)):∀ᶠ b:z.Bench in atTop, ∃g:I->z.Via b.R z.Sock,lL g /\ ∀i,z.Projects b.x (z.lot<|k i) (g i)/\z.C.act (g i) b.a=a i:=by
 letI:Testable I:=dby z.G I
 letI:=z.feed.sig.coherent;have feed:=λi=>z.dA<|k i;have l:lL (λ _:I=>z.Sock):=λJ=>vB λM _ _ _=>v2 _ M
 have r:lL (λi=>z.lot<|k i):=by
   refine vD λJ j hj => ?_;exact vm _ _ _<|vU _ _ (v2 _ J)<|lk.map hj
 have m:((z.rc<|z.gather (λi=>z.lot<|k i) l r).contains<|Pin.pi a):=by
   rw[z.zmX feed l r];change((Zone.pi (λi=>z.cable<|k i)).contains _)
   have t:lL (λi=>z.cable<|k i) :=vD λ _ _ x=>z.qOj.map<|lk.map x
   exact X29 (C:=z.C) (s:=⊤) (W:=λ _:I=>z.Sock)
    (U:=λi=>z.cable<|k i) (a:=a) l t la h
 filter_upwards [eventually_ge_atTop (⟨_,_,z.qAj feed l r,_,m⟩:z.Bench)]
   with b acq
 obtain⟨f,v,e⟩:=acq;change z.C.act f b.a=Pin.pi a at e
 refine⟨λi=>(Knobs.eval (K:=z.feed.knobs) (λ _=>z.Sock) i).comp f,?_,λi=>⟨v.trans<|z.zjS _ i l r,?_⟩⟩
 · have u:z.feed.knobs.Ar I:=inferInstance
   exact λJ=>vB λM _ _ a =>v1 (v1 (v1 (v1 (v1 (Knobs.Coherent.legal_comp (K:=z.feed.knobs) M)<|v2 b.R M)<|v2 (Knobs.pi (K:=z.feed.knobs) (λ _:I=>z.Sock)) M)<|v2 z.Sock M)<|v1 (v1 (v1 (v1 (Knobs.Coherent.legal_eval (K:=z.feed.knobs) M)<|v2 I M)<|vd (λ _=>u))<|l M) a)<|v2 f M
 rw[HX.act_comp,e,Pin.act_eval,Pin.eval_pi _ l la]
lemma pairs{k:I->z.Ticket}(lk:lL k)(a c:z.C.Pin ⊤ z.B0)(h:∀i,(((z.cable<|k i).image z.both).contains<|a.pair c)):∀ᶠ b:z.Bench in atTop, ∃g:I->z.Via b.R z.Sock,lL g /\ ∀i,z.Projects b.x (z.lot<|k i) (g i) /\ z.C.act (z.pull.comp<|g i) b.a=a/\z.C.act (z.push.comp<|g i) b.a=c:=by
 letI:Testable I:=dby z.G I
 obtain⟨m,j,t⟩:=Zone.lift_image (λi=>z.cable<|k i) (λ _=>z.both) _ h (λJ=>vB λM _ _ _=>v2 _ M)
  (λJ=>vB λM _ _ _=>v2 _ M)
  (vD λ _ _ t=>z.qOj.map<|lk.map t)
  (λJ=>vB λM _ _ _=>v2 _ M)
  (λJ=>vB λM _ _ _=>v2 _ M)
 filter_upwards [zHH lk j (λi=>(t i).1)] with b q
 obtain⟨g,l,r⟩:=q;refine⟨g,l,λi=>⟨(r i).1,?_⟩⟩;rw[HX.act_comp,HX.act_comp,(r i).2];simpa[both] using(t i).2
lemma Mi{R:z.feed.sig.Wire}(g:I->z.Via b.R R)(lg:lL g)(h:∀i,b.Q9<|g i):∀ᶠ d in b.rows, ∀i,b.Off d (g i):=by
 have:=z.feed.sig.coherent;have j:lL (λ _:I=>R):=λJ=>vB λM _ _ _=>v2 _ M
 have p:b.Q9 (Knobs.tuple g):=by
  unfold Q9;refine Pin.pi_ext (W:=λ _:I=>R) ?_ j;intro i;rw[Pin.eval_act_tuple j lg,Pin.eval_zero];exact h i
 filter_upwards [b.off p] with d e i
 rw[←Knobs.Coherent.eval_tuple j lg];exact b.Ni _ _ _ e
end Run.Bench
end
section
open RankCircuits.NSA.Pin21 RankCircuits
namespace Run
variable(z:Run)
namespace Bench
open Filter
variable{z}(b:z.Bench)
local instance:wg z.high.L:=z.qr.fin
abbrev X00 :=let m:=pT pS z.p vM;let s:=pT m z.B0.val<|vC<|w3<|wi<|w3 here;let p:=pT s z.panel<|vC<|w4 vI here;let r:=pT p b.R.val (vC<|w3<|wi<|w3 vJ)
 pT r b.x<|vC<|w4 (wi<|w3<|pR vJ) here
def Swab:Wire :=(by refine(imB1 (X00 b) _ (d:=⟨_,vM⟩)).pick ?_;exact(λρ=>StdWire.mk<|ρ.1.1.2.Swab ρ.2))
lemma X05:Val b.X00 b.Swab (a:=λ _=>StdWire) (λρ=>StdWire.mk<|ρ.1.1.2.Swab ρ.2):=by refine wi (s:=λt=>t) ?_;exact⟨λk=>b.X00.sound k⟩
lemma X0Z{Γ:Type _}{C:Context Γ}{P:Γ->Production}(h:Val C z.p P):Val C z.Col (λi=>(P i).toScenery.Col):=by have s:=(show Val C (pH z.p) _ from wi (w3 h));have k:=(show Val C z.k _ from wi (w3 s));have g:=(show Val C z.k.Gal _ from vC (w3 k));have r:=(show Val C z.high.L _ from vC (w3 s));exact vC<|w4 g<|vC<|v0 (w4 k r) r
def dye(f:z.Via b.R z.B0):b.Swab :=(by refine(imB1 (pT (X00 b) f<|vC<|v0 (v0 (v0 (v3)<|wi<|v0 (v3)<|pR<|pR vJ) vI)<|pR vJ) _ (d:=⟨_,mapV (u:=StdWire.G)<|pR b.X05⟩)).pick ?_;exact(λρ=>ρ.1.1.1.2.dye ρ.1.2 ρ.2))
private abbrev X0n(A:z.Col):=pT (X00 b) A<|X0Z (z:=z)<|pR<|pR vJ
open NSA.Tiny NSA.Transfer Filter
section
variable{Γ:Type _}{C:Context Γ}{W:Wire}{a:Γ->StdWire}
 (w:Val C W (a:=λ _=>StdWire) a) (g:∀t,(a t) →+ (a t))
private def amp(x:W):W :=(imB1 (pT C x<|mapV (u:=StdWire.G) w) W.G (d:=⟨_,mapV (u:=StdWire.G)<|pR w⟩)).pick (λρ=>g ρ.1 ρ.2)
private lemma X3D{j:QEM}{q:QEN->Γ}(m:C.valid j q){x:W}{u:∀i,a<|q i}(r:rR j x u):rR j (amp w g x) (λi=>g (q i)<|u i) :=zr<|zm (C.sound m) r
private lemma X2M(x y:W):amp w g (x+y)=amp w g x+amp w g y:=by
 obtain⟨j,q,r⟩:=(pT (pT C x<|mapV (u:=StdWire.G) w) y<|mapV (u:=StdWire.G)<|pR w).ok;have h:=w.get (s:=λi=>(q i).1.1) r.1.1;have m:=C.sound (s:=λi=>(q i).1.1) r.1.1;have l:=(show rR j (amp w g (x+y)) _ from zr (zm m<|Wire.rep_wadd h r.1.2 r.2));have u:=(show rR j (amp w g x) _ from zr (zm m r.1.2));have v:=(show rR j (amp w g y) _ from zr (zm m r.2))
 exact(l.eq_iff<|Wire.rep_wadd h u v).mpr (Eventually.of_forall λi =>(g (q i).1.1).map_add (q i).1.2 (q i).2)
private def X3B:W →+ W where
 toFun:=amp w g
 map_zero':=by
  have h:=(X2M w g 0 0).symm;rw[zero_add] at h;exact add_left_cancel<|h.trans (add_zero _).symm
 map_add':=X2M w g
end
set_option synthInstance.maxSize 2048 in
private def X1k{P:Production}{B S:P.Shape}(x:P.Ore B)(F:P.Panel S)
  (A:P.Col):F.Swab x →+ F.Swab x where
 toFun:=F.belt A
 map_zero':=by funext j a;exact(P.play A).map_zero
 map_add':=by intro c d;funext j a;exact(P.play A).map_add (c j a) (d j a)
private def X0s(A:z.Col):b.Swab →+ b.Swab :=X3B (C:=b.X0n A) (pR b.X05) (λρ=>X1k ρ.1.2 ρ.1.1.1.2 ρ.2)
def belt(A:z.Col)(c:b.Swab):b.Swab :=b.X0s A c
abbrev X0V{Γ:Type _}(_:Context Γ):=Γ
lemma X0D{j:QEM}{q:QEN->X0V b.X00}(m:b.X00.valid j q){A:z.Col}{a:∀i,(q i).1.1.1.1.2.toScenery.Col}(h:rR j A a){x:b.Swab}{u:∀i,(q i).1.1.2.Swab (q i).2}(r:rR j x u):rR j (b.belt A x) (λi=>(q i).1.1.2.belt (a i)<|u i) :=by
  apply X3D (C:=b.X0n A) (q:=λi=>⟨q i,a i⟩)
   (pR b.X05) (λρ=>X1k ρ.1.2 ρ.1.1.1.2 ρ.2) ⟨m,h⟩ r
set_option maxHeartbeats 300000 in
lemma qh0(A c p):b.belt A (c+p)=b.belt A c+b.belt A p:=by exact(b.X0s A).map_add c p
set_option maxHeartbeats 300000 in
lemma qhZ(A):b.belt A 0=0:=by exact(b.X0s A).map_zero
def zf3(A:z.Col):b.Swab →+ b.Swab where
 toFun:=b.belt A
 map_zero':=b.qhZ A
 map_add':=b.qh0 A
set_option maxHeartbeats 300000 in
lemma Hu(c:b.Swab):b.belt (iconst z.k.Gal<|NF.matrixOne z.k z.high.L) c=c:=by
 let D:=pT b.X00 c<|mapV (u:=StdWire.G) b.X05;obtain⟨j,q,r⟩:=D.ok;have M:=b.X00.sound (s:=λi=>(q i).1) r.1;have P:=r.1.1.1.1.1.2;have T:=(show rR j (pH z.p) _ from zr (zm zk P));have K:=(show rR j z.k _ from zr (zm zk T));have G:=(show rR j z.k.Gal _ from zt (zm zk K));have I:=(show rR j z.high.L _ from zt (zm zk T));have Q:=(show rR j (iconst z.k.Gal<|NF.matrixOne z.k z.high.L) _ from rep_iconst G (NF.rep_mat K I I) (NF.rep_matrixOne K I));have L:=b.X0D (q:=λi=>(q i).1) r.1 Q r.2;refine(L.eq_iff r.2).mpr (Eventually.of_forall ?_);intro i
 classical
 funext j a;exact(q i).1.1.1.1.1.2.zgp _
set_option maxHeartbeats 215000 in
private lemma X1U(A B:z.Col)(c:b.Swab){j:QEM}{q:QEN->X0V b.X00}(m:b.X00.valid j q){a v:∀i,(q i).1.1.1.1.2.toScenery.Col}(ha:rR j A a)(hb:rR j B v){x:∀i,(q i).1.1.2.Swab (q i).2}(hc:rR j c x):b.belt (NF.brAdd z.k z.k.Gal z.high.L A B) c=b.belt A c+b.belt B c:=by have W:=b.X05.get (s:=q) m;have P:=m.1.1.1.1.2;have T:=(show rR j (pH z.p) _ from zr (zm zk P));have K:=(show rR j z.k _ from zr (zm zk T));have G:=(show rR j z.k.Gal _ from zt (zm zk K));have I:=(show rR j z.high.L _ from zt (zm zk T));have Q:=(show rR j (NF.brAdd z.k z.k.Gal z.high.L A B) _ from zr (zm (zm (zm (zm (zm zk K) G) I) ha) hb));have L:=b.X0D (q:=q) m Q hc;have U:=b.X0D (q:=q) m ha hc;have V:=b.X0D (q:=q) m hb hc;refine(L.eq_iff<|Wire.rep_wadd W U V).mpr (Eventually.of_forall ?_);intro i;funext y w;exact(q i).1.1.1.1.2.play_add (a i) (v i) ((x i) y w)
lemma qhX(A B:z.Col)(c:b.Swab):b.belt (NF.brAdd z.k z.k.Gal z.high.L A B) c=b.belt A c+b.belt B c:=by let D:=pT (b.X0n A) B<|X0Z (z:=z)<|pR<|pR<|pR vJ;let E:=pT D c<|mapV (u:=StdWire.G)<|pR<|pR b.X05;obtain⟨j,q,r⟩:=E.ok;exact b.X1U A B c (q:=λi=>(q i).1.1.1) r.1.1.1 r.1.1.2 r.1.2 r.2
set_option maxHeartbeats 215000 in
private lemma X1V(A B:z.Col)(c:b.Swab){j:QEM}{q:QEN->X0V b.X00}(m:b.X00.valid j q){a v:∀i,(q i).1.1.1.1.2.toScenery.Col}(ha:rR j A a)(hb:rR j B v){x:∀i,(q i).1.1.2.Swab (q i).2}(hc:rR j c x):b.belt (NF.brMul z.k z.k.Gal z.high.L A B z.qr.fin.out) c=b.belt A (b.belt B c):=by
 have W:=b.X05.get (s:=q) m;have P:=m.1.1.1.1.2;have T:=(show rR j (pH z.p) _ from zr (zm zk P));have K:=(show rR j z.k _ from zr (zm zk T));have G:=(show rR j z.k.Gal _ from zt (zm zk K));have I:=(show rR j z.high.L _ from zt (zm zk T));have Q:=(show rR j (NF.brMul z.k z.k.Gal z.high.L A B z.qr.fin.out) _ from zr (zv (y:=λi=>by infer_instance)<|zm (zm (zm (zm (zm zk K) G) I) ha) hb))
 have L:=b.X0D (q:=q) m Q hc;have V:=b.X0D (q:=q) m hb hc;have U:=b.X0D (q:=q) m ha V;refine(L.eq_iff U).mpr (Eventually.of_forall ?_);intro i;funext y w;exact(q i).1.1.1.1.2.zgo (a i) (v i) ((x i) y w)
lemma qh1(A B:z.Col)(c:b.Swab):b.belt (NF.brMul z.k z.k.Gal z.high.L A B z.qr.fin.out) c=b.belt A (b.belt B c):=by let D:=pT (b.X0n A) B<|X0Z (z:=z)<|pR<|pR<|pR vJ;let E:=pT D c<|mapV (u:=StdWire.G)<|pR<|pR b.X05;obtain⟨j,q,r⟩:=E.ok;exact b.X1V A B c (q:=λi=>(q i).1.1.1) r.1.1.1 r.1.1.2 r.1.2 r.2
variable[PrismAPI]
def Solvent(W:Wire):oI:=obj (pT pS W vM) (λρ=>AddSubgroup ρ.2.G)
section
variable{W:Wire}(S:Solvent W)
private abbrev X3T:=pT (pT pS W vM) S<|vC<|w3 here
private abbrev X2N(c:W):=pT (X3T S) c<|mapV (u:=StdWire.G) vI
def kH(c:W):=Pin21.pred (X2N S c) (λρ=>ρ.2∈ρ.1.2)
omit [PrismAPI] in
lemma zqO:kH S 0:=by(refine(w7 (X3T S) _) ?_;intro K);exact AddSubgroup.zero_mem _
omit [PrismAPI] in
lemma zqN(c p):kH S c->kH S p->kH S (c+p):=by (refine(w7 (pT (X2N S c) p<|mapV (u:=StdWire.G) vJ) _) ?_;intro K);exact AddSubgroup.add_mem _
omit [PrismAPI] in
lemma zqP(c):kH S c->kH S (-c):=by (refine(w7 (X2N S c) _) ?_;intro K);exact AddSubgroup.neg_mem _
end
def zqM(d:b.GD)(s:Slot):Solvent b.Swab :=(by refine(imB1 (pT (pT (X00 b) d<|vC<|v0 (v0 (v0 (v3)<|pR<|pR vJ) vI) here) s vM) _ (d:=⟨_,vC<|w3<|pR<|pR b.X05⟩)).pick ?_;exact(λρ=>ρ.1.1.1.1.2.wash ρ.1.2 ρ.2))
def wash(d:b.GD)(s:Slot)(c:b.Swab):=kH (b.zqM d s) c
private lemma X3K{j:QEM}{W:Wire}{w:QEN->StdWire}(rw:rR j W w){S:Solvent W}{s:∀i,AddSubgroup<|w i}(rs:rR j S s){X:W}{x:∀i,w i}(rx:rR j X x):Tr j (kH S X) (λi=>x i∈s i) :=zq<|zm (zm (zm zk rw) rs) rx
set_option maxHeartbeats 410000 in
lemma X0N{j:QEM}{q:QEN->X0V b.X00}(m:b.X00.valid j q){d:b.GD}{y:∀i,(q i).1.1.1.1.2.Row (q i).2}(h:rR j d y){s:Slot}{a:QEN->Stamp}(k:rR j s a){x:b.Swab}{u:∀i,(q i).1.1.2.Swab (q i).2}(r:rR j x u):Tr j (b.wash d s x) (λi=>u i∈(q i).1.1.2.wash (y i) (a i)):=by have W:=b.X05.get (s:=q) m;have U:=(show rR j (b.zqM d s) _ from zr (zm (zm (b.X00.sound m) h) k));exact X3K W U r
private lemma X1z{j:QEM}{q:QEN->X0V b.X00}(m:b.X00.valid j q){d:b.GD}{y:∀i,(q i).1.1.1.1.2.Row (q i).2}(h:rR j d y){s:Slot}{a:QEN->Stamp}(k:rR j s a){x:b.Swab}{u:∀i,(q i).1.1.2.Swab (q i).2}(r:rR j x u){t:Slot}{v:QEN->Stamp}(e:rR j t v)(l:t<=s)(w:b.wash d s x):b.wash d t x:=by
 have c:=(rep_truth<|Lift.rep_map₂ (λ(x y:Stamp)=>x<=y) e k).mp l;have p:=(b.X0N m h k r).mp w;refine(b.X0N m h e r).mpr ?_
 filter_upwards [c,p] with i g a
 exact(q i).1.1.2.zM8 _ g a
private lemma X2G{j:QEM}{q:QEN->X0V b.X00}(m:b.X00.valid j q){d:b.GD}{y:∀i,(q i).1.1.1.1.2.Row (q i).2}(h:rR j d y){s:Slot}{a:QEN->Stamp}(k:rR j s a){x:b.Swab}{u:∀i,(q i).1.1.2.Swab (q i).2}(r:rR j x u){A:z.Col}{v:∀i,(q i).1.1.1.1.2.toScenery.Col}(e:rR j A v)(w:b.wash d s x):b.wash d s (b.belt A x):=by have p:=(b.X0N m h k r).mp w;refine(b.X0N m h k<|b.X0D m e r).mpr ?_;exact p.mono λi g=>(q i).1.1.2.Gu g _
lemma zM7(d s):b.wash d s 0:=zqO _
lemma bg(d s c p):b.wash d s c->b.wash d s p->b.wash d s (c+p):=zqN _ _ _
lemma be(d s c):b.wash d s c->b.wash d s (-c):=zqP _ _
def HA(s:Slot):AddSubgroup b.Swab:={carrier:={c | ∀ᶠ d in b.rows,b.wash d s c}, zero_mem':=(by simp only[Set.mem_ofPred_eq];exact Eventually.of_forall λd=>b.zM7 d s), add_mem':=(by simp only[Set.mem_ofPred_eq];exact λh k=>Eventually.mp (Eventually.and h k) (Eventually.of_forall λ _ h=>b.bg _ _ _ _ h.1 h.2)), neg_mem':=(by simp only[Set.mem_ofPred_eq];exact λh=>Eventually.mp h (Eventually.of_forall λ _=>b.be _ _ _))}
lemma tL{c s}:c∈b.HA s↔∀ᶠ d in b.rows,b.wash d s c := .rfl
open NSA.ShelfModel
universe washU washV washW washY
lemma X0v{Γ:Type _}{C:Context Γ}{A:oI.{washU}}{B:oI.{washV}}{D:oI.{washW}}{X:oI.{washY}}{a:Γ->Type washU}{b:Γ->Type washV}{d:Γ->Type washW}{x:Γ->Type washY}(ta:Val C A a)(tb:Val C B b)(td:Val C D d)(tx:Val C X x){P:Prop}(u:A)(v:B)(w:D)(y:X)(f:∀{j:QEM} {q:Sample->Γ},C.valid j q -> ∀{U:∀i,a<|q i} {V:∀i,b<|q i} {W:∀i,d<|q i} {Y:∀i,x<|q i},rR j u U->rR j v V->rR j w W->rR j y Y->P):P:=by obtain⟨j,q,r⟩:=(pT (pT (pT (pT C u ta) v<|pR tb) w<|pR<|pR td) y<|pR<|pR<|pR tx).ok;exact f (q:=λi=>(q i).1.1.1.1) r.1.1.1.1 r.1.1.1.2 r.1.1.2 r.1.2 r.2
set_option maxHeartbeats 410000 in
private lemma X2m(d:b.GD)(s t:Slot)(c:b.Swab)(le:t<=s)(hd:b.wash d s c):b.wash d t c:=by
 refine X0v (C:=b.X00) vM vM (mapV (u:=StdWire.G) b.X05)
  (vC<|v0 (w4 (pR<|pR vJ) vI) here) t s c d ?_
 intro j q m U V W Y a k r h;exact b.X1z (q:=q) m h k r a le hd
set_option maxHeartbeats 350000 in
lemma k7{s t:Slot}(le:t<=s):b.HA s<=b.HA t:=by intro c h;exact(show ∀ᶠ d in b.rows,b.wash d s c from h).mono λd hd=>b.X2m d s t c le hd
abbrev Dye(s:Slot):=b.Swab ⧸ b.HA s
abbrev paint(s:Slot):=QuotientAddGroup.mk'<|b.HA s
lemma xK{s c p}:b.paint s c=b.paint s p↔c-p∈b.HA s:=by rw[←sub_eq_zero, <-map_sub];exact QuotientAddGroup.eq_zero_iff _
set_option maxHeartbeats 410000 in
private lemma X2l(d:b.GD)(s:Slot)(A:z.Col)(c:b.Swab)(f:b.wash d s c):b.wash d s (b.belt A c):=by
 refine X0v (C:=b.X00) (X0Z (z:=z)<|pR<|pR vJ) vM
  (mapV (u:=StdWire.G) b.X05)
  (vC<|v0 (w4 (pR<|pR vJ) vI) here) A s c d ?_
 intro j q m U V W Y a k r h;exact b.X2G (q:=q) m h k r a f
def tint(s:Slot)(A:z.Col):b.Dye s →+ b.Dye s :=QuotientAddGroup.map _ _ (b.zf3 A) (by
  rintro c (h:∀ᶠ d in b.rows,b.wash d s c)
  show ∀ᶠ d in b.rows,b.wash d s<|b.belt A c
  exact h.mono λd f=>b.X2l d s A c f)
lemma KEH(s:Slot)(A c):b.tint s A (b.paint s c)=b.paint s (b.belt A c):=rfl
set_option maxHeartbeats 360000 in
lemma X1m{j:QEM}{q:QEN->X0V b.X00}(m:b.X00.valid j q){d:b.GD}{y:∀i,(q i).1.1.1.1.2.Row (q i).2}(h:rR j d y){s:Slot}{a:QEN->Stamp}(k:rR j s a){f:z.Via b.R z.B0}{u:∀i,(q i).1.2.Hom (q i).1.1.1.2}(r:rR j f u)(p:b.Off d f):b.wash d s (b.dye f):=by
 have U:=(show rR j (b.dye f) _ from zr (zm (b.X00.sound m) r))
 have e:=(V8x _ _ _ _<|zm (zm (zm (zm (zm (zm zk m.1.1.1.1.2) m.1.2) m.1.1.1.2) m.2) h) r).mp p;refine(b.X0N m h k U).mpr ?_;exact e.mono λi g=>(q i).1.1.2.Qc g _
lemma qwv(s){f}(h:b.Q9 f):b.dye f∈b.HA s:=by refine(b.off h).mono ?_;intro d p;let D:=pT (pT (pT (X00 b) s vM) d<|vC<|v0 (v0 (v0 (v3)<|pR<|pR<|pR vJ) vJ) vI) f<|vC<|v0 (v0 (v0 (v3)<|wi<|v0 (v3)<|pR<|pR<|pR<|pR vJ)<|pR vJ)<|pR<|pR<|pR vJ;obtain⟨j,q,r⟩:=D.ok;exact b.X1m (q:=λi=>(q i).1.1.1) r.1.1.1 r.1.2 r.1.1.2 r.2 p
lemma paint_zero{s c}:b.paint s c=0↔c∈b.HA s :=QuotientAddGroup.eq_zero_iff _
lemma dq(s)(x):b.tint s 1 x=x:=by obtain⟨c,rfl⟩:=QuotientAddGroup.mk'_surjective (b.HA s) x;change b.tint s 1 (b.paint s c)=_;exact vW (b.paint s)<|b.Hu c
lemma zIi(s)(A B)(x):b.tint s (A+B) x=b.tint s A x+b.tint s B x:=by obtain⟨c,rfl⟩:=QuotientAddGroup.mk'_surjective (b.HA s) x;change b.tint s (A+B) (b.paint s c)=_;rw[KEH,KEH,KEH, <-map_add];exact vW (b.paint s)<|b.qhX A B c
lemma Zp(s)(A B)(x):b.tint s (A*B) x=b.tint s A (b.tint s B x):=by obtain⟨c,rfl⟩:=QuotientAddGroup.mk'_surjective (b.HA s) x;change b.tint s (A*B) (b.paint s c)=_;exact vW (b.paint s)<|b.qh1 A B c
end Run.Bench
end
section
open RankCircuits.Growth RankCircuits.Tropic RankCircuits.Tropic.Steps RankCircuits
namespace Run
variable(z:Run)
def wv(s:Slot):=z.Spot s/\s.t<=z.bar
variable{s t:Slot}
lemma x4(h:z.cfg.Live s):z.wv s :=⟨z.TU z.v h,h.2.2.trans<|(z.cfg.gaps_slotCap.2.2.scale_le<|daS.trans z.cfg.gaps_floorWide.1).trans<|z.cfg.gaps_d.2.leftDrop (daT z.cfg.gaps_floorWide.2.2) z.cfg.gaps.2.2.1⟩
lemma KAU(h:z.cfg.Extra s):z.wv s :=⟨z.qzB z.v h,h.1.trans<|z.cfg.gaps_bigger.2.leftDrop (daT z.cfg.qTw.2.2) z.cfg.gaps.2.2.1⟩
lemma lamp(h:z.cfg.Live s\/z.cfg.Extra s):z.wv s :=h.elim (z.x4 ·) (z.KAU ·)
variable{z}
lemma wv.mono(h:z.wv s)(e:t<=s):z.wv t:=by obtain⟨u,v⟩:=(Slot.le_def ..).mp e;obtain⟨a,b⟩:=HB.subset.mp u;exact⟨⟨v.trans h.1.1,b.trans h.1.2.1,(inv_anti₀ s.a_pos a).trans h.1.2.2⟩,v.trans h.2⟩
lemma wv.mu(h:z.wv s):z.cfg.Strip s.mu :=⟨s.mu_pos.le,(mul_le_of_le_one_right s.t_pos.le s.ell_lt.le).trans h.2⟩
end Run
end
section
open RankCircuits.NSA.Pin21 RankCircuits.Growth RankCircuits.Tropic RankCircuits.Tropic.Steps RankCircuits
namespace Run
variable(z:Run)
def loud:=z.master*z.n
lemma fd:(z.n:Hy ℝ)<=z.loud:=le_mul_of_one_le_left z.np.le<|one_le_two.trans z.sE
lemma KXU:1<=z.loud:=one_le_two.trans<|z.uA.trans z.fd
lemma KWU:z.loud<=5*z.loud:=by linarith only[z.KXU]
lemma qTR:5*z.loud<=6*z.loud:=by linarith only[z.KXU]
lemma qTN:z.loud+1<=5*z.loud:=by linarith only[z.KXU]
lemma qTQ[z.qr.OffBook]:6*z.master+1<=z.A7:=by
 have e:Much StageSize.R.v 1 (StageSize.rolls:Hy ℝ) :=(Q_gap (show 300000000<500000000 by decide)).shrink (QS_cmp _).1
 have h:StageSize.R.Mod 2:=qb _
 have j:StageSize.R.Mod 6:=by
  convert (h.add h).add h using 1;norm_num
 apply le_trans _ z.tape.1;rw[le_div_iff₀ zero_lt_two];exact e.leftDrop (((j.mul z.Z8).add StageSize.R.mod_one).mul h)<|ddu _
open NSA.Tiny NSA.Transfer
lemma X3C{j:QEM}{P:QEN->Production}(hp:rR j z.p P):rR j (z.n:nF ℝ) (λt=>((P t).n:ℝ)):=by
 have e:z.n=((by refine(imB1 (aB pS z.p) _).pick ?_;exact λt=>t.2.n):nF ℕ):=by
   refine(w7 (aB pS z.p) _) ?_;intro;rfl
 rw[e];exact phnat (α:=ℝ)<|zr<|zm zk hp
open Real in
lemma ah[z.qr.OffBook]{w:(nF ℝ)}(small:w<=6*z.loud):Pin21.pred (pT (pT pS w vM) z.p vM) (λρ=>2*exp ρ.1.2<(2:ℝ)^ρ.2.dial.k):=by
 have l:w+2<=z.A7*z.n:=by
   have a:=dau z.qTQ z.np.le;unfold loud at small;linarith only[a,small,z.uA]
 obtain⟨j,q,m⟩:=(pT (pT pS w vM) z.p vM).ok;have D:=(show rR j z.A7 _ from zr (zm zk m.2));have L:=(ple (pa m.1.2<|zs (2:ℝ))<|pm D<|z.X3C m.2).mp l;refine(V8x _ _ _ _<|zm (zm zk m.1.2) m.2).mpr ?_;refine L.mono λi l => ?_;let P:=(q i).2;let w:=(q i).1.2;have n:0<(P.n:ℝ):=P.stage.n_pos;rw[Gate.Dial.width,div_mul_cancel₀ _ n.ne'] at l
 rw[←log_lt_log_iff (by positivity) (by positivity),log_mul (by norm_num) (by positivity),log_pow,log_exp]
 norm_num at l;linarith only[l,Real.log_le_sub_one_of_pos (show(0:ℝ)<2 by norm_num)]
namespace Bench
variable{z}(b:z.Bench)
open NSA.Tiny NSA.Transfer Filter
universe uAmp vAmp wAmp
lemma X25{Γ:Type _}{C:Context Γ}{A:oI.{uAmp}}{B:oI.{vAmp}}{D:oI.{wAmp}}{a:Γ->Type uAmp}{b:Γ->Type vAmp}{d:Γ->Type wAmp}(ta:Val C A a)(tb:Val C B b)(td:Val C D d){P:Prop}(u:A)(v:B)(w:D)(f:∀{j:QEM} {q:QEN->Γ},C.valid j q -> ∀{U:∀i,a<|q i} {V:∀i,b<|q i} {W:∀i,d<|q i},rR j u U->rR j v V->rR j w W->P):P:=by obtain⟨j,q,r⟩:=(pT (pT (pT C u ta) v<|pR tb) w<|pR<|pR td).ok;exact f (q:=λi=>(q i).1.1.1) r.1.1.1 r.1.1.2 r.1.2 r.2
private lemma X21{Γ:Type _}{C:Context Γ}{P:Γ->Production}{R S:z.Reg}{a d:∀i,(P i).Shape}(h:Val C z.p P)(r:Val C R.val a)(s:Val C S.val d):Val C (z.feed.Map R S) (λt=>(a t).Hom<|d t):=by
 have F:Val C z.feed.f (λi=>(P i).frame):=wi<|w3 h;constructor;intro j q m
 refine zt (Γ:=(ρ:(ρ:(_:Unit)×Frame)×Gems.Shape ρ.2.g)×Gems.Shape ρ.1.2.g)
  (s:=λi=>⟨⟨⟨(),(P<|q i).frame⟩,a<|q i⟩,d<|q i⟩) ?_
 exact zm (zm (zm zk<|F.get m)<|r.get m)<|s.get m
lemma X0d:Val b.X00 (z.feed.Map b.R z.B0) (λt=>t.1.2.Hom t.1.1.1.2) :=X21 (z:=z) (R:=b.R) (S:=z.B0) (pR<|pR vJ) vI<|pR vJ
lemma X1S:Val b.X00 (z.feed.Map b.R z.Sock) (λt=>t.1.2.Hom t.1.1.2.Sock) :=X21 (z:=z) (R:=b.R) (S:=z.Sock) (pR<|pR vJ) vI<|wi<|v0 (w4 (pR<|pR vJ)<|pR vJ) vJ
private def meter{Γ:Type _}{C:Context Γ}{A:qx}{a:Γ->Type}(t:Val C A a)(U:∀i,ℝ->a i->Prop)(w:Hy ℝ)(x:A):=Pin21.pred (pT (pT C w vM) x<|pR t) (λρ=>U ρ.1.1 ρ.1.2 ρ.2)
private lemma X2Z{Γ:Type _}{C:Context Γ}{A:qx}{a:Γ->Type}(t:Val C A a)(U:∀i,ℝ->a i->Prop){j:QEM}{q:QEN->Γ}(m:C.valid j q){w:Hy ℝ}{v:QEN->ℝ}(h:rR j w v){x:A}{u:∀i,a<|q i}(r:rR j x u):Tr j (meter t U w x) (λi=>U (q i) (v i)<|u i) :=zq<|zm (zm (C.sound m) h) r
def Tight(w:(nF ℝ))(f:z.Via b.R z.B0):=meter b.X0d (λt=>t.1.1.2.Tight t.2) w f
set_option maxHeartbeats 550000 in
lemma X0I{j:QEM}{q:QEN->X0V b.X00}(m:b.X00.valid j q){w:Hy ℝ}{v:QEN->ℝ}(hw:rR j w v){f:z.Via b.R z.B0}{u:∀i,(q i).1.2.Hom (q i).1.1.1.2}(r:rR j f u):Tr j (b.Tight w f) (λi=>(q i).1.1.2.Tight (q i).2 (v i)<|u i) :=X2Z (q:=q) b.X0d (λt=>t.1.1.2.Tight t.2) m hw r
lemma X0F{j:QEM}{q:QEN->X0V b.X00}(m:b.X00.valid j q){f:z.Via b.R z.B0}{u:∀i,(q i).1.2.Hom (q i).1.1.1.2}(r:rR j f u):rR j (b.dye f) (λi=>(q i).1.1.2.dye (q i).2<|u i) :=zr<|zm (b.X00.sound m) r
set_option maxHeartbeats 560000 in
lemma KUQ{w u:Hy ℝ}{f}(l:w<=u)(h:b.Tight w f):b.Tight u f:=by
 refine X25 (C:=b.X00) (vM (x:=ℝ)) (vM (x:=ℝ)) b.X0d w u f ?_;intro j q m W U F a d r;refine(b.X0I (q:=q) m d r).mpr ?_
 filter_upwards [(ple a d).mp l,(b.X0I (q:=q) m a r).mp h] with i l h
 exact h.mono l
abbrev Short:=b.Tight z.loud
abbrev Mild:=b.Tight (5*z.loud)
lemma mild{f}(h:b.Short f):b.Mild f :=b.KUQ z.KWU h
variable[z.qr.OffBook]
section
variable[PrismAPI]
open NSA.Tiny NSA.Transfer NSA.ShelfModel
set_option maxHeartbeats 650000 in
lemma X0w{k g f}(pr:z.Projects b.x (z.lot k) g)(p:Advert.Print f k)(a):b.Tight (z.n*(f.width a-z.fold)) ((z.spool a).comp g):=by
 refine X0v (C:=b.X00) (A:=z.Tickets) (D:=z.qad) (X:=z.Path)
  (vC<|w3<|pR<|pR vJ) b.X1S
  (vC<|w3<|pR<|pR vJ)
  (vC<|w3<|pR<|pR vJ) k g f a ?_
 intro j q m K G F A k' g' f' a';have P:=m.1.1.1.1.2;have S:=m.1.1.1.2;have M:=(show rR j z.feed.f _ from zr (zm zk P));have T:=(show rR j z.Sock.val _ from zr ((zm (zm (zm zk P) S) m.1.1.2)));have V:=(show rR j (z.spool a) _ from zr (zm (zm (zm (zm zk P) S) m.1.1.2) a'));have L:=(show rR j (z.lot k) _ from zr (zm (zm (zm (zm zk P) S) m.1.1.2) k'));have U:=qdj (t:=z.feed) (a:=b.R) (b:=z.Sock) (c:=z.B0) M m.1.2 T S V g';have W:=(show rR j (f.width a) _ from zr (zm (zm (zm zk P) f') a'));have D:=(show rR j z.fold _ from zr (zm zk P));have N:=z.X3C P;have h:=(qhb (z:=z) (R:=b.R) (S:=z.Sock) M m.1.2 T m.2 L g').mp pr;have t:=(V8x _ _ _ _<|zm (zm (zm zk P) f') k').mp p;have v:=(V8x _ _ _ _<|zm zk P).mp z.curtain;refine(b.X0I (q:=q) m (pm N<|ps W D) U).mpr ?_
 filter_upwards [h,t,v] with i h t v
 exact((q i).1.1.2.KB h t v<|A i).range
lemma yX{k g f}(pr:z.Projects b.x (z.lot k) g)(p:Advert.Print f k){a}(h:z.Size (f.width a)):b.Short ((z.spool a).comp g):=by
 have le:(z.n:(nF ℝ))*(f.width a-z.fold)<=z.loud:=by
  rw[vs]
  exact dau
   ((dcj _ z.YN.1).trans h.2) z.np.le
 apply b.KUQ le;exact b.X0w pr p _
set_option maxHeartbeats 560000 in
lemma KTQ{w:Hy ℝ}{f g}(low:w<=5*z.loud)(h:b.Tight w f)(k:b.Tight w g):b.Tight (w+1) (f-g)/\b.dye (f-g)=b.dye f-b.dye g:=by
 have t:=z.ah (w:=w+1) (by linarith only[low,z.KXU])
 refine X25 (C:=b.X00) (vM (x:=ℝ)) b.X0d b.X0d w f g ?_;intro j q m W F G a d r;have P:=m.1.1.1.1.2;have H:=(b.X0I (q:=q) m a d).mp h;have K:=(b.X0I (q:=q) m a r).mp k;have l:=(show rR j (w+1) _ from pa a (zs (1:ℝ)));have T:=(V8x _ _ _ _<|zm (zm zk l) P).mp t;have M:=(show rR j (qCW z.p) _ from zr (zm zk P));have S:=(show rR j (f-g) _ from zr (zm (zm (zm (zm (zm zk M) m.1.2) m.1.1.1.2) d) r));have A:=b.X05.get (s:=q) m
 refine(za (b.X0I (q:=q) m l S)<|ze (b.X0F (q:=q) m S)<|Wire.rep_wsub A (b.X0F (q:=q) m d)<|b.X0F (q:=q) m r).mpr ?_
 filter_upwards [H,K,T] with i p v t
 exact(q i).1.1.2.qww p v t
lemma zcf(s){f g}(h:b.Mild f)(k:b.Mild g)(e:z.C.act f b.a=z.C.act g b.a):b.paint s (b.dye f)=b.paint s (b.dye g):=by
 rw[xK, <-(b.KTQ vF h k).2];exact b.qwv s (by simp[Q9,e])
end
open NSA.ShelfModel
private lemma matVal:Val b.X00 z.cfg.mat (λρ=>Matrix ρ.1.1.1.1.2.L ρ.1.1.1.1.2.L ρ.1.1.1.1.2.K):=by have h:Val b.X00 z.p _:=pR<|pR vJ;have s:=(show Val b.X00 (pH z.p) _ from wi (w3 h));have k:=(show Val b.X00 z.k _ from wi (w3 s));have r:=(show Val b.X00 z.high.L _ from vC (w3 s));exact vC<|v0 (w4 k r) r
set_option maxHeartbeats 660000 in
private lemma X1l{A:z.cfg.mat}{w:Hy ℝ}{f}(ok:z.cfg.OK A)(mild:b.Tight w f)(t:Pin21.pred (pT (pT pS (w+(NF.ht A+2*z.cfg.overhead)) vM) z.p vM) (λρ=>2*Real.exp ρ.1.2<(2:ℝ)^ρ.2.dial.k)):b.Tight (w+(NF.ht A+2*z.cfg.overhead)) ((z.motor.strut<|z.cfg.table A).comp f) /\ b.dye ((z.motor.strut<|z.cfg.table A).comp f)=b.belt (z.cfg.vert A) (b.dye f):=by
 refine X25 (C:=b.X00) b.matVal (vM (x:=ℝ)) b.X0d A w f ?_;intro j q m X W U ha hw hf;let P:=λi=>(q i).1.1.1.1.2;have y:=m.1.1.1.1.2;have h:rR j (pH z.p) (λi=>(P i).toScenery):=zr<|zm zk y;have u:rR j z.cfg.k (λi=>(P i).toStationField):=zr<|zm zk h;have r:rR j z.cfg.L (λi=>(P i).L):=zt<|zm zk h;have n:rR j z.cfg.kit (λi=>(P i).kit):=zr<|zm zk h;letI:PrismAPI:=prismAPI;have ht:=qkr (z:=z.cfg) u r n ha (λi=>inferInstance)
 have Q:rR j z.cfg.overhead (λi=>(P i).kit.surcharge) :=zr (Γ:=(ρ:(_:PUnit.{1})×StationField)×Kit ρ.2.K)
   (s:=λi=>⟨⟨(),(P i).toStationField⟩,(P i).kit⟩)<|zm (zm zk u) n
 have d:rR j (2:nF ℝ) (λ _=>(2:ℝ)):=rep_std j 2;have o:=pa hw<|pa (NF.rep_ht u r r ha)<|pm d Q;have E:=(show rR j z.feed.f _ from zr (zm zk y))
 have T:=(show rR j (z.motor.strut<|z.cfg.table A) _ from by
  rw[z.Fj]
  exact zr<|zm (zm (zm (zm zk y) m.1.1.1.2) m.1.1.2) ht)
 have g:=qdj (t:=z.feed) (a:=b.R) (b:=z.B0) (c:=z.B0) E m.1.2 m.1.1.1.2 m.1.1.1.2 T hf;have v:=rep_iconst (NF.rep_Gal u) (NF.rep_mat u r r) ha;have B:=b.X0D (q:=q) m v<|b.X0F (q:=q) m hf;have L:=(V8x _ _ _ _<|zm (zm zk o) y).mp t;refine(za (b.X0I (q:=q) m o g)<|ze (b.X0F (q:=q) m g) B).mpr ?_
 filter_upwards [(b.X0I (q:=q) m hw hf).mp mild,(NF.rep_OK u r r ha).mp ok,L] with i a p l
 have e:vl (P i).L=(inferInstance:Fintype (P i).L):=dcw _ _;rw[e];exact(q i).1.1.2.gv a p l
lemma gv{u v A f}(ok:z.cfg.Pass u v A)(h:b.Short f):b.Mild ((z.base.track A).comp f) /\ b.dye ((z.base.track A).comp f)=b.belt (z.cfg.vert A) (b.dye f):=by
 have k:z.loud+(NF.ht A+2*z.cfg.overhead)<=5*z.loud:=by
  have l:=ok.covers;unfold Params.ht at l;have q:=(Much.tinyBound l).2
  have a:u+NF.ht A/z.n-v<1 :=lt_of_le_of_lt (q8 _ _) q;have n:=z.nv.shrink<|dcc.mp z.v.range.2
  have o:z.cfg.overhead<=z.n :=n.leftDrop (z.cfg.overhead_mod.2.mono<|z.cfg.ur.le.trans z.cfg.rG.le) z.np
  have e:NF.ht A<=(z.master+1)*z.n:=by
   apply(dbb z.np).mp;linarith only[a,ok.left.1,(z.fC z.v ok.right).2]
  unfold loud;have j:=z.fd;unfold loud at j;linarith only[e,o,j]
 have t:=z.ah<|k.trans z.qTR;rw[←z.motor.strut_table ok.ok];refine And.imp (b.KUQ k) id ?_;exact b.X1l ok.ok h t
end Run.Bench
end
section
open RankCircuits
namespace Run
variable(z:Run)
abbrev Note:=z.C.Pin ⊤ z.B0
namespace Bench
variable{z}(b:z.Bench)
open scoped Classical in
def read(a:z.Note):z.Via b.R z.B0 :=if h:∃f,b.Mild f/\z.C.act f b.a=a then h.choose else 0
lemma n6{f}(h:b.Mild f):b.Mild (b.read<|z.C.act f b.a)/\z.C.act (b.read<|z.C.act f b.a) b.a=z.C.act f b.a :=by have ex:∃g,b.Mild g/\z.C.act g b.a=z.C.act f b.a:=⟨f,h,rfl⟩;rw[read,dite_eq_left ex];exact ex.choose_spec
variable[PrismAPI]
def echo(s:Slot)(a:z.Note):b.Dye s :=b.paint s<|b.dye<|b.read a
@[simp] lemma qwN (s):b.echo s 0=0:=by
 rw[echo,paint_zero];apply b.qwv;unfold read;split
 · next h=>exact h.choose_spec.2
 ·exact HX.act_zero_map _
lemma qwI{s t:Slot}(le:t<=s){a a'}(h:b.echo s a=b.echo s a'):b.echo t a=b.echo t a' :=b.xK.mpr<|b.k7 le<|b.xK.mp h
lemma qwM{s t:Slot}(le:t<=s){a a' A}(h:b.echo s a'=b.tint s A (b.echo s a)):b.echo t a'=b.tint t A (b.echo t a):=by simp only[echo,KEH,xK] at h ⊢;exact b.k7 le h
variable[z.qr.OffBook]
lemma CC(s){f}(h:b.Mild f):b.echo s (z.C.act f b.a)=b.paint s (b.dye f) :=b.zcf _ (b.n6 h).1 h (b.n6 h).2
lemma qwG(s){f g}(h:b.Short f)(k:b.Short g):b.echo s (z.C.act f b.a-z.C.act g b.a) = b.echo s (z.C.act f b.a)-b.echo s (z.C.act g b.a):=by
 obtain⟨d,e⟩:=b.KTQ z.KWU h k
 rw[←HX.act_sub_map,b.CC _<|b.mild h,b.CC _<|b.mild k,b.CC _<|b.KUQ z.qTN d,e,map_sub]
lemma xk(s){x y A f}(ok:z.cfg.Pass x y A)(h:b.Short f):b.echo s (z.C.act (z.base.track A)<|z.C.act f b.a) = b.tint s (z.cfg.vert A) (b.echo s<|z.C.act f b.a):=by obtain⟨d,e⟩:=b.gv ok h;rw[←HX.act_comp,b.CC _<|b.mild h,b.CC _ d,e,KEH]
end Bench
variable[PrismAPI][z.qr.OffBook]
open Filter
lemma pM{x}{a:z.Note}(ha:((z.axis x).contains a)):∀ᶠ b:z.Bench in atTop, ∃g,z.Projects b.x (z.lot<|z.N3 x) g /\ z.C.act (z.pull.comp g) b.a=a:=by
 obtain⟨m,h,rfl⟩:=db6.mp ha
 filter_upwards [Bench.lot h] with b q
 obtain⟨g,j,e⟩:=q;exact⟨g,j,by rw[HX.act_comp,e]⟩
variable{z} in
lemma Bench.SB(b:z.Bench){x g}(hx:z.Size x)(pr:z.Projects b.x (z.lot<|z.N3 x) g):b.Short (z.pull.comp g) :=b.yX pr (z.XA hx) (by rw[z.AC];exact hx)
lemma Ut(s){x}{a a':z.Note}(hx:z.Size x)(ha:((z.axis x).contains a))(ha':((z.axis x).contains a')):∀ᶠ b:z.Bench in atTop,b.echo s (a-a')=b.echo s a-b.echo s a':=by
 filter_upwards [z.pM ha,z.pM ha'] with b f g
 obtain⟨_,f,rfl⟩:=f;obtain⟨_,g,rfl⟩:=g;exact b.qwG _ (b.SB hx f)<|b.SB hx g
lemma qgB(s){x}{a a':z.Note}(hx:z.Size x)(ha:((z.axis x).contains a))(ha':((z.axis x).contains a')):∀ᶠ b:z.Bench in atTop,b.echo s (a+a')=b.echo s a+b.echo s a':=by
 filter_upwards [z.Ut s hx (Zone.add_mem _ ha ha') ha'] with b e
 rw[dcd] at e;exact(eq_sub_iff_add_eq.mp e).symm
lemma xk(s){x y A}{a:z.Note}(ok:z.cfg.Pass x y A)(ha:((z.axis x).contains a)):∀ᶠ b:z.Bench in atTop,b.echo s (z.C.act (z.base.track A) a) = b.tint s (z.cfg.vert A) (b.echo s a):=by
 filter_upwards [z.pM ha] with b f
 obtain⟨_,f,rfl⟩:=f;exact b.xk _ ok<|b.SB (z.fC z.v ok.left) f
end Run
end
end OAI.NumberTheory.EllipticRank.Casting
end
noncomputable section
open OAI.NumberTheory.RankCircuits renaming NSA.Pin21.prev-> pR,NSA.Rep-> rR,NSA.fixed-> nF,NSA.Pin21.extend-> pT,NSA.Obj-> oI,NSA.ShelfModel.Stage-> QEM,NSA.ShelfModel.Sample-> QEN,Square.Params.Land.Holds-> sH,NSA.Transfer.Prog.tr_readProp-> V8x
open OAI.NumberTheory.RankCircuits.NSA.Pin21
namespace OAI.NumberTheory.EllipticRank.Casting
section
open RankCircuits Square Gate Gems FQ NSA Pin21 Growth HX ScaleSeq
open scoped Performance
open RankCircuits
namespace Run
open Filter
variable[PrismAPI](z:Run)
 {R U:z.feed.sig.Wire} {p:HPrime} {x:z.Pool R} {r:z.Horn R}
open NSA.Pin21
section
open Params NSA.Transfer NSA.ShelfModel DeskTheory
abbrev X3Q:=(t:X0Y)×t.1.1.1.1.2.Shape
abbrev X2K:=(t:X3Q)×t.1.1.1.1.1.2.Ore t.2
abbrev X08:=(t:X2K)×t.1.1.1.1.1.1.2.Trial (t.1.1.2 t.1.1.1.2) t.2 t.1.1.1.1.2.Seats
abbrev X2y:=(t:X08)×FQ.Voice t.1.1.2
abbrev grain(p:HPrime):=pT (z.X1r p) z.cfg.maps<|z.X14<|pR vJ
abbrev X0h(p:HPrime)(x:z.Pool R):=(let c6:=pT (z.grain p) R.val (vC<|v0 (v3)<|wi<|v0 (v3)<|pR<|pR vJ);pT c6 x<|vC<|v0 (v0 (v3)<|wi<|v0 (v3)<|pR<|pR<|pR vJ) here)
def jh(p:HPrime)(x:z.Pool R):=obj (z.X0h p x) (λρ=>ρ.1.1.1.1.1.1.2.Trial (ρ.1.1.2 ρ.1.1.1.2) ρ.2 ρ.1.1.1.1.2.Seats)
abbrev xe(D:z.jh p x):=pT (z.X0h p x) D<|vC (s:=λt=>t) ⟨λm=>(z.X0h p x).sound m⟩
open NSA.Tiny NSA.Transfer DeskTheory
lemma X09(p:HPrime):Model (z.grain p) (z.cfg.landSpace p).e (λt=>⟨⟨⟨⟨⟨(),t.1.1.1.1.2.toStationField⟩,t.1.2⟩,t.1.1.1.1.2.n⟩,t.1.1.1.1.2.bar⟩,t.2⟩) :=z.X0S (C:=z.grain p) (pR<|pR vJ) vI here
lemma X30(p:HPrime):Val (z.grain p) (z.cfg.chip p) (λt=>(t.2 t.1.2).Chip) :=vC<|z.X09 p
set_option maxHeartbeats 440000 in
def cell(D:z.jh p x):z.cfg.Cell p :=(im (z.xe D) (z.cfg.chip p) ⟨_,pR<|pR<|pR<|z.X30 p⟩).pick (λt=>t.2.c)
variable{I:qx}{s:z.Horn U}
abbrev X20(D:z.jh p x)(I:qx):=pT (z.xe D) I vM
set_option maxHeartbeats 660000 in
lemma jar(D:z.jh p x)(I:qx):Val (z.X20 D I) (z.cfg.vec (z.cell D) I) (λt=>Atlas.Chip.Vec t.1.2.c t.2):=by have C:Val (z.xe D) (z.cell D) (λi=>i.2.c) :=wi (s:=λt=>t) ⟨λm=>(z.xe D).sound m⟩;let G:=z.grain p;let P:=λt:X0Y=>t.1.1.1.1.2;have a:Val G z.p P:=pR<|pR vJ;have B:Val G (pH z.p) (λi=>(P i).toScenery):=wi<|w3 a;have K:Val G z.k (λi=>(P i).toStationField):=wi<|w3 B;have N:Val G z.n (λi=>(P i).n):=wi<|w3 B;have X:Val G z.bar (λi=>(P i).bar):=wi<|w3 B;constructor;intro j q m;have g:=m.1.1.1.1;exact zt<|zm (zm (zm (zm (zm (zm (zm zk<|K.get g) g.1.2)<|N.get g)<|X.get g) g.2) m.2)<|C.get m.1
abbrev X3c(D:z.jh p x)(I:qx)(U:z.feed.sig.Wire):=pT (z.X20 D I) U.val<|vC<|v0 (v3)<|wi<|v0 (v3)<|pR<|pR<|pR<|pR<|pR<|pR vJ
abbrev X3S(D:z.jh p x)(I:qx)(s:z.Horn U):=pT (z.X3c D I U) s<|vC<|v0 (v0 (v3)<|wi<|v0 (v3)<|pR<|pR<|pR<|pR<|pR<|pR<|pR vJ) here
lemma X2u(D:z.jh p x)(I:qx)(s:z.Horn U):Val (z.X3S D I s) (z.feed.Map R U) (λt=>t.1.1.1.1.1.2.Hom t.1.2):=by constructor;intro j q m;have F:=(show rR j z.feed.f _ from zr (zm zk m.1.1.1.1.1.1.1.1.1.1.2));exact zt<|zm (zm (zm zk F) m.1.1.1.1.1.2) m.1.2
abbrev X3R(D:z.jh p x)(I:qx)(s:z.Horn U)(g:z.Via R U):=pT (z.X3S D I s) g<|z.X2u D I s
lemma X2t(D:z.jh p x)(I:qx)(s:z.Horn U)(g:z.Via R U):Val (z.X3R D I s g) (z.z6 I s) (λt=>t.1.1.1.1.1.1.1.1.1.1.1.2.PA t.1.1.1.1.1.1.1.1.1.2.Seats t.1.1.1.2 t.1.2):=by constructor;intro j q m;have M:=m.1.1.1.1.1.1.1.1.1;exact zt<|zm (zm (zm (zm (zm (zm zk M.1.1.2) M.1.2) M.2) m.1.1.2) m.1.1.1.2) m.1.2
abbrev X3b(D:z.jh p x)(g:z.Via R U)(f:z.z6 I s):=pT (z.X3R D I s g) f<|z.X2t D I s g
abbrev X0H(D:z.jh p x)(r:z.Horn R):=pT (z.xe D) r<|vC<|v0 (v0 v3<|wi<|w3<|pR<|pR<|pR<|pR<|pR vJ) vJ
private lemma X3U{Γ:Type _}{C:Context Γ}{P:Γ->Production}{B:∀i,(P i).Shape}{u:∀i,Voice<|B i}(h:Val C z.p P)(l:Val C R.val B)(v:Val C r u):Val C (z.feed.Cmd r) (λi=>(P i).frame.Cmd<|u i):=by have F:Val C z.feed.f (λi=>(P i).frame):=wi<|w3 h;exact vC<|v0 (w4 F l) v
set_option maxHeartbeats 480000 in
lemma X24(D:z.jh p x)(r:z.Horn R):Val (z.X0H D r) (z.feed.Cmd r) (λi=>i.1.1.1.1.1.1.1.1.2.frame.Cmd i.2) :=by have h:Val (z.X0H D r) z.p (λt=>t.1.1.1.1.1.1.1.1.2):=pR<|pR<|pR<|pR<|pR<|pR vJ;have l:Val (z.X0H D r) R.val (λt=>t.1.1.1.2):=pR vJ;exact z.X3U (R:=R) (r:=r) (C:=z.X0H D r) (u:=λt=>t.2) h l here
set_option maxHeartbeats 260000 in
def Sees(D:z.jh p x)(a:z.Call r):=Pin21.pred (pT (z.X0H D r) a<|z.X24 D r) (λt=>t.1.1.2.Sees t.2)
end
open NSA.Tiny NSA.Transfer DeskTheory
variable{I:qx}{s:z.Horn U}
open NSA.ShelfModel
abbrev uL(q:X08):=q.1.1.1.1.1.1.1.2
abbrev X33:=(_:X08)×Type
abbrev X35:=(t:X33)×(uL t.1).Shape
abbrev X34:=(t:X35)×Voice t.2
abbrev X32:=(t:X34)×t.1.1.1.1.1.2.Hom t.1.2
abbrev X0z:=(t:X32)×(uL t.1.1.1.1).PA t.1.1.1.1.1.1.1.1.1.2.Seats t.1.1.1.2 t.1.2
abbrev X2r(t:X0z):=Atlas.Chip.Vec t.1.1.1.1.1.2.c t.1.1.1.1.2
def X0p(t:X0z):X2r t :=t.1.1.1.1.1.2.val (I:=t.1.1.1.1.2)<|t.1.1.1.1.1.1.1.1.1.1.1.1.2.pC (R:=t.1.1.1.1.1.1.1.2) (S:=t.1.1.1.2) (s:=t.1.1.2) (I:=t.1.1.1.1.2) (T:=t.1.1.1.1.1.1.1.1.1.1.2.Seats) t.1.1.1.1.1.1.2 t.1.2 t.2
def X0g(D:z.jh p x)(g:z.Via R U)(f:z.z6 I s):Context X0z :=z.X3b D g f
set_option maxHeartbeats 580000 in
lemma X2O(D:z.jh p x)(g:z.Via R U)(f:z.z6 I s):Val (z.X0g D g f) (z.cfg.vec (z.cell D) I) X2r:=by constructor;intro j t m;exact(z.jar D I).get (s:=λi=>(t i).1.1.1.1) m.1.1.1.1
def pigment(D:z.jh p x)(g:z.Via R U)(f:z.z6 I s):z.cfg.vec (z.cell D) I :=(im (z.X0g D g f) _ ⟨X2r,z.X2O D g f⟩).pick X0p
lemma X27{D:z.jh p x}{g:z.Via R U}{f:z.z6 I s}{j:QEM}{t:Sample->X0z}(h:(z.X0g D g f).valid j t):rR j (z.pigment D g f) (λi=>X0p<|t i) :=zr (Γ:=X0z) (α:=X2r) (f:=X0p) (s:=t)<|(z.X0g D g f).sound (s:=t) h
set_option maxHeartbeats 620000 in
lemma X0j{D:z.jh p x}{j:QEM}{q:Sample->X08}{g:z.Via R U}{f:z.z6 I s}(m:(z.xe D).valid j q){J:Sample->Type}{B:∀i,(uL<|q i).Shape}{W:∀i,Voice<|B i}{G:∀i,(q i).1.1.2.Hom<|B i}{F:∀i,(uL<|q i).PA (q i).1.1.1.1.1.2.Seats (J i)<|W i}(i0:rR j I J)(u0:rR j U.val B)(s0:rR j s W)(g0:rR j g G)(f0:rR j f F):rR j (z.pigment D g f) (λi=>(q i).2.val (I:=J i)<|(uL<|q i).pC (R:=(q i).1.1.2) (S:=B i) (s:=W i) (I:=J i) (T:=(q i).1.1.1.1.1.2.Seats) (q i).1.2 (G i)<|F i):=by
 refine z.X27 (D:=D) (g:=g) (f:=f)
  (t:=λi=>⟨⟨⟨⟨⟨q i,J i⟩,B i⟩,W i⟩,G i⟩,F i⟩) ?_
 exact⟨⟨⟨⟨⟨m,i0⟩,u0⟩,s0⟩,g0⟩,f0⟩
abbrev asP(t:Tone):=t.1.1.1.1.1.1.1.1.1.1.2
abbrev asU(t:Tone):=t.1.1.1.1.2
abbrev X1O(t:Tone):=t.1.1.1.1.1.1.1.1.2.Seats
abbrev X0l(t:Tone){B:(asP t).Shape}(x:(asP t).Ore B):=(asP t).Trial (X02 t.1.1) x<|X1O t
abbrev X1N(t:Tone){B:(asP t).Shape}(x:(asP t).Ore B)(g:B.Hom (asU t))(D:X0l t x):=D.val<|(asP t).pC (I:=t.1.1.1.1.1.2) (T:=X1O t) (s:=t.1.1.1.2) x g t.1.1.2
abbrev X1F(t:Tone){B:(asP t).Shape}{r:Voice B}(x:(asP t).Ore B)(g:B.Hom (asU t))(a:(asP t).frame.Cmd r):=∀d:X0l t x,d.Sees a->X1N t x g d∈t.1.2 d.c
set_option maxHeartbeats 480000 in
lemma X2k(t:Tone){B:(asP t).Shape}{r:Voice B}(x:(asP t).Ore B)(g:B.Hom (asU t))(a b:(asP t).frame.Cmd r)(e:(asP t).Relay (r:=r) (s:=t.1.1.1.2) g a (X0A t))(k:letI:=t.2;Score (asP t).theater.P (asP t).K0 /\ t.1.1.1.1.1.1.1.2∈(asP t).primes /\ (X02 t.1.1).sea t.1.1.1.1.1.2<=t.1.2):X1F t (r:=r) x g a/\(X1F t (r:=r) x g b -> (asP t).gB x t.1.1.1.1.1.1.1.2 b a):=by
 letI:=@vl _ t.2;letI:=k.1.laws;constructor
 · intro d h
   exact Production.Relay.sees (P:=asP t) (r:=r) (s:=t.1.1.1.2)
    (A:=X02 t.1.1) (f:=t.1.1.2) (T:=X1O t) (X:=t.1.2) k.2.1 k.2.2 e d h
 · intro h
   exact Production.Relay.free (P:=asP t) (r:=r) (s:=t.1.1.1.2)
    (A:=X02 t.1.1) (f:=t.1.1.2) (T:=X1O t) (X:=t.1.2) (x:=x) k.2.1 k.2.2 e b h
section
open NSA.HFinset
abbrev X3N:=(t:Tone)×(asP t).Shape
abbrev X3f:=(t:X3N)×FQ.Voice t.2
variable[fin:wg I](f:z.z6 I s)(X:z.cfg.Land p I)
abbrev Mask:=IPred z.feed.loc
abbrev X0O(t:X0Y):=t.1.1.1.1.2
lemma X13(p:HPrime):Rel (z.grain p) (z.cfg.Has p) (λt=>t.1.2∈(X0O t).primes):=by constructor;intro j q m;have S:=(show rR j (pH z.p) _ from zr (zm zk m.1.1.1.1.2));have T:=(show rR j z.cfg.primes _ from zr (zm zk S));exact rep_mem (zs Nat.Primes) T m.1.2
lemma X2h{j:QEM}{q:Sample->X0Y}(m:(z.grain p).valid j q){J:Sample->Type}(t:rR j I J){Y:∀i,((q i).2 (q i).1.2).Land<|J i}(u:rR j X Y)(h:z.cfg.sea<=X):∀ᶠ i in NSA.base j,((q i).2 (q i).1.2).sea (J i)<=Y i:=by have B:=(z.X09 p).get (s:=q) m;have M:=zm (α:=λ _=>Type) (I:=nF Type) (x:=I) (y:=J) B t;have A:=(show rR j (z.cfg.sea (p:=p) (I:=I)) _ from zr M);exact(V8x _ _ _ _<|zm (zm M A) u).mp h
abbrev X0B:Context Tone :=hold (pT (z.X07 p f) X<|z.X0i p f) fin.out ⟨_,dde<|v0 (v3)<|pR<|pR vJ⟩
abbrev toneGr(t:Tone):X0Y:=t.1.1.1.1.1.1
lemma toneGrain{j:QEM}{q:Sample->Tone}(m:(z.X0B f X).valid j q):(z.grain p).valid j (λi=>toneGr<|q i) :=⟨⟨⟨⟨⟨rfl,m.1.1.1.1.1.1.1.1.1.2⟩,m.1.1.1.1.1.1.1.1.2⟩,m.1.1.1.1.1.1.1.2⟩,m.1.1.1.1.1.1.2⟩,m.1.1.1.1.1.2⟩
lemma toneRepI{j:QEM}{q:Sample->Tone}(m:(z.X0B f X).valid j q):@rR j (nF Type) (λ _=>Type) I (λi=>(q i).1.1.1.1.1.2):=m.1.1.1.1.2
lemma toneRepX{j:QEM}{q:Sample->Tone}(m:(z.X0B f X).valid j q):@rR j (z.cfg.parcel p I) (λi=>(X02 (q i).1.1).Land (q i).1.1.1.1.1.2) X (λi=>(q i).1.2):=m.2
lemma toneBound{j:QEM}{q:Sample->Tone}(m:(z.X0B f X).valid j q)(h:z.cfg.sea<=X):∀ᶠ i in NSA.base j,(X02 (q i).1.1).sea (q i).1.1.1.1.1.2<=(q i).1.2 :=z.X2h (p:=p) (I:=I) X (q:=λi=>toneGr<|q i) (z.toneGrain f X (q:=q) m) (J:=λi=>(q i).1.1.1.1.1.2) (z.toneRepI (q:=q) f X m) (Y:=λi=>(q i).1.2) (z.toneRepX (q:=q) f X m) h
variable[z.qr.OffBook]
lemma X2Q{j:QEM}{P:Sample->Production}(m:rR j z.p P):∀ᶠ i in NSA.base j,Score (P i).theater.P (P i).K0 :=(V8x _ _ _ _<|zm zk m).mp z.score
lemma toneLaws{j:QEM}{q:Sample->Tone}(m:(z.X0B f X).valid j q)(hp:z.cfg.Has p)(h:z.cfg.sea<=X):∀ᶠ i in NSA.base j,let t:=q i;
   Score (asP t).theater.P (asP t).K0 /\ t.1.1.1.1.1.1.1.2∈(asP t).primes /\ (X02 t.1.1).sea t.1.1.1.1.1.2<=t.1.2:=by
 exact(z.X2Q (P:=λi=>asP<|q i) m.1.1.1.1.1.1.1.1.1.2).and
  ((((z.X13 p).get (s:=λi=>toneGr<|q i)<|z.toneGrain f X (q:=q) m).mp hp).and<|z.toneBound f X (q:=q) m h)
end
section
variable[fin:wg I](f:z.z6 I s)(X:z.cfg.Land p I)
lemma toneF:Val (z.X0B f X) z.feed.f (λt=>(asP t).frame) :=wi<|w3 (show Val (z.X0B f X) z.p asP from⟨λm=>m.1.1.1.1.1.1.1.1.1.2⟩)
abbrev X3W(R:z.feed.sig.Wire):=pT (z.X0B f X) R.val<|vC<|w3<|z.toneF f X
abbrev X23(r:z.Horn R):=pT (z.X3W f X R) r<|vC<|w4 (pR<|z.toneF f X) here
lemma X1a(r:z.Horn R):Val (z.X23 f X r) (z.Call r) (λt=>(asP t.1.1).frame.Cmd t.2) :=by
  constructor;intro j q m
  exact z.X17 (P:=λi=>asP (q i).1.1) (S:=λi=>(q i).1.2) (T:=λi=>(q i).2)
   m.1.1.1.1.1.1.1.1.1.1.1.2 m.1.2 m.2
lemma X2v{j:QEM}{P:Sample->Production}{B:∀i,(P i).Shape}(hp:rR j z.p P)(hb:rR j R.val B):rR j (z.Pool R) (λi=>(P i).Ore<|B i):=by
 have F:rR j z.feed.f (λi=>(P i).frame):=zr<|zm zk hp
 refine zt (Γ:=(ρ:(_:Unit)×Frame)×Gems.Shape ρ.2.g)
  (s:=λi=>⟨⟨(),(P i).frame⟩,B i⟩) ?_
 exact zm (zm zk F) hb
lemma X1R{j:QEM}{P:Sample->Production}{B C:∀i,(P i).Shape}(hp:rR j z.p P)(hb:rR j R.val B)(hc:rR j U.val C):rR j (z.feed.Map R U) (λi=>(B i).Hom<|C i):=by
 have F:rR j z.feed.f (λi=>(P i).frame):=zr<|zm zk hp
 refine zt (Γ:=(ρ:(ρ:(_:Unit)×Frame)×Gems.Shape ρ.2.g)×Gems.Shape ρ.1.2.g)
  (s:=λi=>⟨⟨⟨(),(P i).frame⟩,B i⟩,C i⟩) ?_
 exact zm (zm (zm zk F) hb) hc
lemma X2Y(r:z.Horn R):Val (z.X23 f X r) (z.Pool R) (λt=>(asP t.1.1).Ore t.1.2):=by
 constructor;intro j q m
 exact z.X2v (R:=R) (P:=λi=>asP (q i).1.1) (B:=λi=>(q i).1.2)
  m.1.1.1.1.1.1.1.1.1.1.1.2 m.1.2
lemma X2s(r:z.Horn R):Val (z.X23 f X r) (z.feed.Map R U) (λt=>t.1.2.Hom<|asU t.1.1):=by
 constructor;intro j q m
 exact z.X1R (R:=R) (U:=U) (P:=λi=>asP (q i).1.1) (B:=λi=>(q i).1.2)
  (C:=λi=>asU (q i).1.1) m.1.1.1.1.1.1.1.1.1.1.1.2 m.1.2 m.1.1.1.1.1.2
end
abbrev X01(q:X08):=q.1.1.1.1.1.2
abbrev X0c(q:X08):=q.1.1.1.1.2
abbrev X1I(q:X08):=q.1.1.1.2<|X0c q
abbrev X0J(q:X08):=q.1.1.2.Hom q.1.1.1.1.1.1.2
set_option maxHeartbeats 740000 in
lemma X0r{D:z.jh p x}{j:QEM}{q:Sample->X08}(m:(z.xe D).valid j q){W:∀i,Voice (q i).1.1.2}{a:z.Call r}{A:∀i,(uL<|q i).frame.Cmd<|W i}(hw:rR j r W)(ha:rR j a A):Tr j (z.Sees D a) (λi=>(q i).2.Sees (r:=W i)<|A i):=by
 have O:=(z.X0H D r).sound (s:=λi=>⟨q i,W i⟩) ⟨m,hw⟩
 refine zq (Γ:=(t:X2y)×t.1.1.1.1.1.1.1.1.2.frame.Cmd t.2)
  (F:=λt=>t.1.1.2.Sees (r:=t.1.2) t.2)
  (s:=λi=>⟨⟨q i,W i⟩,A i⟩) ?_
 exact zm O ha
lemma X1o{D:z.jh p x}{j:QEM}{q:Sample->X08}(m:(z.xe D).valid j q){J:Sample->Type}(t:rR j I J){X:z.cfg.Land p I}{Y:∀i,(X1I<|q i).Land<|J i}{v:z.cfg.vec (z.cell D) I}{V:∀i,(q i).2.c.Vec<|J i}(h:rR j X Y)(hv:rR j v V):Tr j (Params.Land.Holds X v) (λi=>V i∈Y i (q i).2.c):=by have A:=(z.X09 p).get (s:=λi=>(q i).1.1.1) m.1.1.1;have M:=zm (α:=λ _=>Type) (I:=nF Type) (x:=I) (y:=J) A t;have C:=(show rR j (z.cell D) _ from zr ((z.xe D).sound (s:=q) m));exact V8x _ _ _ _<|zm (zm (zm M C) h) hv
lemma X0t{z:Run}{R S:z.feed.sig.Wire}{r:z.Horn R}{s:z.Horn S}{f:z.Via R S}{a:z.Call r}{b:z.Call s}{j:QEM}{P:Sample->Production}{A B:∀i,(P i).Shape}{V:∀i,Voice<|A i}{W:∀i,Voice<|B i}{M:∀i,(A i).Hom<|B i}{X:∀i,(P i).frame.Cmd<|V i}{Y:∀i,(P i).frame.Cmd<|W i}(hp:rR j z.p P)(ha:rR j R.val A)(hb:rR j S.val B)(hv:rR j r V)(hw:rR j s W)(hm:rR j f M)(hx:rR j a X)(hy:rR j b Y):Tr j (z.Relay f a b) (λi=>(P i).Relay (M i) (X i)<|Y i):=by
 refine zq (Γ:=(ρ:(ρ:(ρ:(ρ:(ρ:(ρ:(ρ:(_:Unit)×Production)×Shape (ρ.2.frame).g)×Shape (ρ.1.2.frame).g)×Voice ρ.1.2)×Voice ρ.1.2)×ρ.1.1.1.2.Hom ρ.1.1.2)×(ρ.1.1.1.1.1.2.frame).Cmd ρ.1.1.2)×(ρ.1.1.1.1.1.1.2.frame).Cmd ρ.1.1.2)
  (s:=λi=>⟨⟨⟨⟨⟨⟨⟨⟨(),P i⟩,A i⟩,B i⟩,V i⟩,W i⟩,M i⟩,X i⟩,Y i⟩) ?_
 exact(zm (zm (zm (zm (zm (zm (zm (zm zk hp) ha) hb) hv) hw) hm) hx) hy)
private lemma X3A{j:QEM}{P:QEN->Production}{B:∀i,(P i).Shape}{u:∀i,Voice<|B i}(h:rR j z.p P)(l:rR j R.val B)(v:rR j r u){a b:z.Call r}{t w:∀i,(P i).frame.Cmd<|u i}(ta:rR j a t)(tb:rR j b w):rR j (a+b) (λi=>t i+w i):=by have F:=(show rR j z.feed.f _ from zr (zm zk h));exact zr<|zm (zm (zm (zm (zm zk F) l) v) ta) tb
set_option maxHeartbeats 580000 in
lemma cc(D:z.jh p x)(a b:z.Call r):z.Sees D (a+b)↔z.Sees D a/\z.Sees D b:=by
 let C:=z.X0H D r;have V:=z.X24 D r;obtain⟨j,q,m⟩:=(pT (pT C a V) b<|pR V).ok;have M:=C.sound (s:=λi=>(q i).1.1) m.1.1;have P:=m.1.1.1.1.1.1.1.1.1.1.2
 have E:=z.X3A (R:=R) (r:=r) (a:=a) (b:=b)
  (P:=λi=>(q i).1.1.1.1.1.1.1.1.1.1.2) (B:=λi=>(q i).1.1.1.1.1.2)
  (u:=λi=>(q i).1.1.2) (t:=λi=>(q i).1.2) (w:=λi=>(q i).2) P m.1.1.1.1.1.2 m.1.1.2 m.1.2 m.2
 refine(zi (zq<|zm M E)<|za (zq<|zm M m.1.2)<|zq<|zm M m.2).mpr ?_;exact Filter.Eventually.of_forall λi=>(q i).1.1.1.2.cc (r:=(q i).1.1.2) (q i).1.2 (q i).2
section
variable[fin:wg I]{f:z.z6 I s}{X:z.cfg.Land p I}{g:z.Via R U}
set_option maxHeartbeats 660000 in
private lemma X1h{j:QEM}{q:Sample->Tone}(m:(z.X0B f X).valid j q){B:∀i,(asP<|q i).Shape}{Y:∀i,(asP<|q i).Ore<|B i}{W:∀i,Voice<|B i}{G:∀i,(B i).Hom<|asU<|q i}{a:z.Call r}{A:∀i,(asP<|q i).frame.Cmd<|W i}(hB:rR j R.val B)(hY:rR j x Y)(hW:rR j r W)(hG:rR j g G)(hA:rR j a A):Tr j (∀D:z.jh p x,z.Sees D a->Params.Land.Holds X (z.pigment D g f)) (λi=>∀d:X0l (q i) (Y i),d.Sees (r:=W i) (A i) -> X1N (q i) (Y i) (G i) d∈(q i).1.2 d.c):=by
 let t:Sample->X2K:=λi=>⟨⟨(q i).1.1.1.1.1.1,B i⟩,Y i⟩;have b:(z.X0h p x).valid j t:=⟨⟨z.toneGrain f X (q:=q) m,hB⟩,hY⟩;have M:rR j (z.jh p x) (λi=>X0l (q i)<|Y i):=zt (Γ:=X2K) (s:=t)<|(z.X0h p x).sound (s:=t) b;refine tr_all (z.jh p x) (λi=>X0l (q i)<|Y i) _ _ M ?_;intro D ρ d hd;let w:Sample->X08:=λi=>⟨t<|ρ i,d i⟩;have n:(z.xe D).valid ρ.stage w:=⟨(z.X0h p x).ext (s:=t) b ρ,hd⟩;have l:=(z.toneRepI f X (q:=q) m).reidx ρ;have y:=(z.toneRepX f X (q:=q) m).reidx ρ;refine tr_arrow _ _ _ _ ?_ ?_
 · exact z.X0r (D:=D) (q:=w) (r:=r) (a:=a) (W:=λi=>W<|ρ i) (A:=λi=>A<|ρ i)
    n (hW.reidx ρ)<|hA.reidx ρ
 · have V:=z.X0j (D:=D) (q:=w) (g:=g) (f:=f) n
    (J:=λi=>(q<|ρ i).1.1.1.1.1.2) (B:=λi=>asU<|q<|ρ i)
    (W:=λi=>(q<|ρ i).1.1.1.2) (G:=λi=>G<|ρ i) (F:=λi=>(q<|ρ i).1.1.2)
    l (m.1.1.1.2.reidx ρ) (m.1.1.2.reidx ρ) (hG.reidx ρ)<|m.1.2.reidx ρ
   exact z.X1o (D:=D) (q:=w) (J:=λi=>(q<|ρ i).1.1.1.1.1.2) (I:=I) n l
    (X:=X) (Y:=λi=>(q<|ρ i).1.2)
    (v:=z.pigment D g f) (V:=λi=>X1N (q<|ρ i) (Y<|ρ i) (G<|ρ i)<|d i) y V
variable[z.qr.OffBook](hp:z.cfg.Has p)
 {X:z.cfg.Land p I} (h:z.cfg.sea<=X)
 {a:z.Call r} {f:z.z6 I s} {g:z.Via R U}
 (e:z.Relay g a (z.ya f X))
include hp h e
set_option maxHeartbeats 850000 in
private lemma X1J(b:z.Call r):(∀D:z.jh p x,z.Sees D a->Params.Land.Holds X (z.pigment D g f)) /\ ((∀D:z.jh p x,z.Sees D b->Params.Land.Holds X (z.pigment D g f))->z.gB p x b a):=by
 refine Bench.X0v (C:=z.X23 f X r) (z.X2Y f X r) (z.X2s f X r)
   (z.X1a f X r) (z.X1a f X r) x g a b ?_
 intro j q m Y G A B hy hg ha hb;let w:=λi=>(q i).1.1;have k:(z.X0B f X).valid j w:=m.1.1;have c:rR j z.p (λi=>asP<|w i):=k.1.1.1.1.1.1.1.1.1.2;have v:=z.toneLaws f X (q:=w) k hp h
 have n:=z.X0K (R:=U) (r:=s) (q:=λi=>(w i).1.1) (p:=p) (I:=I) (f:=f) (X:=X)
   (U:=λi=>(w i).1.2) k.1 (λi=>(w i).2)<|z.toneRepX f X (q:=w) k
 have l:=(X0t (z:=z) (R:=R) (S:=U) (r:=r) (s:=s) (a:=a) (b:=z.ya f X) (f:=g) (P:=λi=>asP<|w i) (A:=λi=>(q i).1.2) (B:=λi=>asU<|w i) (V:=λi=>(q i).2) (W:=λi=>(w i).1.1.1.2) (M:=G) (X:=A) (Y:=λi=>X0A<|w i) c m.1.2 k.1.1.1.2 m.2 k.1.1.2 hg ha n).mp e
 have K:=(l.and v).mono λi y=>X2k (w i) (r:=(q i).2)
   (Y i) (G i) (A i) (B i) y.1 y.2
 constructor
 · exact(z.X1h (R:=R) (x:=x) (p:=p) (s:=s) (f:=f) (X:=X) (g:=g) (q:=w)
    (r:=r) (a:=a) (B:=λi=>(q i).1.2) (Y:=Y) (W:=λi=>(q i).2) (G:=G) (A:=A)
    k m.1.2 hy m.2 hg ha).mpr (K.mono λ _ y=>y.1)
 · intro d
   have E:=(z.X1h (R:=R) (x:=x) (p:=p) (s:=s) (f:=f) (X:=X) (g:=g) (q:=w) (r:=r) (a:=b) (B:=λi=>(q i).1.2) (Y:=Y) (W:=λi=>(q i).2) (G:=G) (A:=B) k m.1.2 hy m.2 hg hb).mp d
   exact(z.X0U (R:=R) (r:=r) (p:=p) (x:=x) (P:=λi=>asP<|w i) (B:=λi=>(q i).1.2) (V:=λi=>(q i).2) (X:=Y) (D:=λi=>(w i).1.1.1.1.1.1.1.2) (t:=b) (u:=a) (T:=B) (U:=A) c m.1.2 m.2 hy k.1.1.1.1.1.1.2 hb ha).mpr ((K.and E).mono λ _ y=>y.1.2 y.2)
lemma zo0(D:z.jh p x)(saw:z.Sees D a):Params.Land.Holds X (z.pigment D g f) :=(z.X1J (x:=x) hp h e a).1 D saw
lemma zoX(b:z.Call r)(read:∀D:z.jh p x,z.Sees D b->Params.Land.Holds X (z.pigment D g f)):z.gB p x b a:=(z.X1J (x:=x) hp h e b).2 read
end
variable{z}{o:Obs z.G}
namespace Session
variable(b:z.Session p o)
def filter:Filter (z.jh p b.load) where
  sets:={U | ∃a,z.Valid a/\b.Silent a ∧
    ∀D,z.Sees D a->D∈U}
  univ_sets:=⟨0,FQ.Input.valid_zero,b.Ho,by simp⟩
  sets_of_superset:=by
    rintro _ _ ⟨a,v,s,h⟩ l;exact⟨a,v,s,λD hd=>l<|h D hd⟩
  inter_sets:=by
    rintro _ _ ⟨a,v,s,h⟩ ⟨u,w,t,k⟩;refine⟨a+u,v.add w,(b.zyZ v w).mpr ⟨s,t⟩,λD hd => ?_⟩;rw[cc] at hd;exact⟨h D hd.1,k D hd.2⟩
lemma ao{a}(v:z.Valid a)(s:b.Silent a):∀ᶠ D in b.filter,z.Sees D a :=⟨a,v,s,λ _=>id⟩
variable{b}[z.qr.OffBook]
lemma Access.IH[wg I](hp:z.cfg.Has p){X:z.cfg.Land p I}(h:z.cfg.sea<=X){d:z.Session p o}{g}(k:b.Access d g)(f:z.z6 I d.horn):((z.lock d.load f X).contains d.pin) ↔ ∀ᶠ D in b.filter,(sH X<|z.pigment D g f):=by obtain ⟨a,v,e,s⟩:=k.listen<|z.y2 f X;change d.Silent _↔_;rw[← s];refine⟨λquiet=>(b.ao v quiet).mono<|z.zo0 hp h e,?_⟩;rintro ⟨u,w,t,j⟩;exact z.bonus hp b.x8 w v (z.zoX hp h e u j) t
end Run.Session
end
section
open RankCircuits Square Gate Gems FQ NumberField WPrism DeskTheory Spectrum
open RankCircuits.Flow (Test)
namespace Production
section
variable{P:Production}{p:Nat.Primes}{A:P.Port p}
 {R S U:P.Shape} {x:P.Ore R} {r:Voice R}
lemma qHc(f:U.Hom S)(g:R.Hom U){i j:(P.floor x).Ω}(h:P.hear x g i=P.hear x g j):P.hear x (f.comp g) i=P.hear x (f.comp g) j :=funext λk=>vW f<|congrFun h k
lemma Relay.blind(hp:p∈P.primes){u:Voice U}{g:R.Hom U}{mask:P.frame.K.V->Prop}{a:P.frame.Cmd r}(e:P.Relay g a (P.frame.blind u mask)){v:FinEmb P.K p}(m:mask (P.emb hp v)):P.L4 x a v=Test.exact P.I2 (P.hear x g):=by
 erw [e.heard hp,Frame.blind,q9 m,Test.exact_shift,Test.exact_retime,Test.exact_pull,zero_add,vs]
 erw [show ⇑u.cast ∘ u.code ∘ P.hear x g=P.hear x g from funext λ _=>u.cast_code _]
 rfl
namespace Trial
lemma qDA{I T:Type}[Finite I](D:P.Trial A x T){y:(P.floor x).Ω->T->I->𝓞 P.K}{α:Type}{g:(P.floor x).Ω->α}(m:Flow.Read.exact P.I2 g∈D.t)(fact:Function.FactorsThrough y g):D.val y∈A.sea I D.c:=by
 let:=vl I
 refine(P.reads vF (y · D.seat) D.c.v D.w).mp ?_ _ _ D.mem
 obtain⟨u,rfl⟩:=(Function.factorsThrough_iff y).mp fact;intro i r _;rw[Ray.heard]
 simpa only[sub_zero] using! D.att.exact (Test.mem_add.mpr (.inl m))
  ((A.P D.c.v).tone (λa=>P.kit.coord I<|u a D.seat) r)
  ((P.horn A D.c.v).ray i).label
end Trial
namespace Panel
variable(F:P.Panel S)(D:P.Trial A x F.Seats)
def wave(f:R.Hom S):D.c.Vec P.L :=D.val (λi j=>F.l5 x f i j.1 j.2)
lemma xc(f):F.wave D f∈A.earth P.L D.c :=D.c.P.blend_O _ _
lemma bn{α:Type}{l:(P.floor x).Ω->α}(m:Flow.Read.exact P.I2 l∈D.t){f}(fact:Function.FactorsThrough (P.hear x f) l):F.wave D f∈A.sea P.L D.c:=by unfold wave l5;refine D.qDA m λ _ _ e => ?_;simp only[db9,fact e]
lemma cY(hp:p∈P.primes){f}(s:D.Sees (P.frame.tap r f)):F.wave D f∈A.sea P.L D.c:=by
 erw [Trial.Sees,P.mA hp (r:=r) (S:=S) f x D.c.v] at s
 exact F.bn D (s _ (Test.mem_exact.mpr rfl)) (λ _ _=>id)
lemma c1(hp:p∈P.primes){u:Voice U}{g:R.Hom U}{mask:P.frame.K.V->Prop}{a:P.frame.Cmd r}(e:P.Relay g a (P.frame.blind u mask))(s:D.Sees a)(m:mask (P.emb hp D.c.v))(f:U.Hom S):F.wave D (f.comp g)∈A.sea P.L D.c:=by
 erw [Trial.Sees,e.blind hp m] at s
 exact F.bn D (s _ (Test.mem_exact.mpr rfl)) (λ _ _=>qHc f g)
lemma zNm(g:R.Hom F.Sock)(a):D.val (P.pC x g<|F.yx a) = F.wave D ((F.spool a).comp g):=by unfold wave;refine vW D.val (funext λi=>funext λj => ?_);exact P.encode.symm_apply_apply _
abbrev left(g:R.Hom (F.Sock.prod F.Sock))(a):=(F.spool a).comp<|(LinearMap.fst ..).comp g
abbrev right(g:R.Hom (F.Sock.prod F.Sock))(a):=(F.spool a).comp<|(LinearMap.snd ..).comp g
lemma zNs(f g:R.Hom S):D.val (λi j=>Sum.elim (F.l5 x f i j.1 j.2)<|F.l5 x g i j.1 j.2) = Atlas.zip (F.wave D f) (F.wave D g):=by ext(_|_) <;> simp[wave,Trial.val,Atlas.zip,blend_apply]
lemma zNj(g:R.Hom (F.Sock.prod F.Sock))(a):D.val (P.pC x g<|F.gi a) = Atlas.zip (F.wave D<|F.left g a) (F.wave D<|F.right g a):=by rw[← zNs];refine vW D.val (funext λi=>funext λj => ?_);exact(P.kit.coord _).symm_apply_apply _
end Panel
end
namespace Panel
variable{P:Production}{S R:P.Shape}(F:P.Panel S)
 {p:Nat.Primes} {A:P.Port p} {x:P.Ore R}
 (D:P.Trial A x F.Seats)
private abbrev line(f:R.Hom S)(i):=F.l5 x f i D.seat.1 D.seat.2
private abbrev k1(i:(P.floor x).Ω)(d:F.Swab x):P.L->P.K :=d D.seat.1 i D.seat.2 1
set_option synthInstance.maxSize 2048 in
lemma gu{f g h}(e:F.dye x h=F.dye x f-F.dye x g):F.wave D h=F.wave D f-F.wave D g:=by
 rw[eq_sub_iff_add_eq] at e ⊢
 have l:F.line D h+F.line D g=F.line D f:=by
  funext i j;apply Subtype.ext;exact congrFun (vW (F.k1 D i) e) j
 exact(blend_add _ D.hue (F.line D h)<|F.line D g).symm.trans
  (vW (D.c.P.blend D.hue) l)
lemma ca{f g}{M:Matrix P.L P.L P.K}(e:F.dye x g=F.belt (λ _=>M) (F.dye x f)):F.wave D g=A.nib M D.c (F.wave D f) :=blend_mul _ D.hue M (F.line D f) (F.line D g) (λi=>vW (F.k1 D i) e.symm)
end Production.Panel
end
open RankCircuits Square Gate Gems FQ NSA Pin21 Growth HX ScaleSeq
open scoped Performance
open RankCircuits
namespace Run
open NSA.Pin21 Params NSA.Transfer NSA.Tiny DeskTheory
variable[PrismAPI](z:Run){p:HPrime}{R:z.feed.sig.Wire}{x:z.Pool R}
abbrev LD(R:z.feed.sig.Wire):=z.Via R z.B0
private lemma X3L(D:z.jh p x):Val (z.xe D) (z.cfg.vec (z.cell D) z.cfg.L) (λt=>t.2.c.Vec t.1.1.1.1.1.1.1.2.L):=by
 have h:=(show Val (z.xe D) z.p (λt=>t.1.1.1.1.1.1.1.2) from⟨λm=>m.1.1.1.1.1.1.1.2⟩);have e:=(show Val (z.xe D) (pH z.p) _ from wi (w3 h));have i:=(show Val (z.xe D) z.cfg.L _ from vC (w3 e));have j:=z.X0S h (pR<|pR vJ)<|pR vJ
 have C:Val (z.xe D) (z.cell D) (λi=>i.2.c) :=wi (s:=λt=>t) ⟨λm=>(z.xe D).sound m⟩;exact vC<|v0 (v0 j i) C
lemma X0G(D:z.jh p x):Val (z.xe D) (z.feed.Map R z.B0) (λt=>t.1.1.2.Hom t.1.1.1.1.1.1.2):=by
 have h:=(show Val (z.xe D) z.p (λt=>t.1.1.1.1.1.1.1.2) from⟨λm=>m.1.1.1.1.1.1.1.2⟩);have F:=(show Val (z.xe D) z.feed.f _ from wi (w3 h));constructor;intro j t b
 refine zt (Γ:=(ρ:(ρ:(_:Unit)×Frame)×Gems.Shape ρ.2.g)×Gems.Shape ρ.1.2.g)
  (s:=λi=>⟨⟨⟨(),(t i).1.1.1.1.1.1.1.2.frame⟩,(t i).1.1.2⟩,(t i).1.1.1.1.1.1.2⟩) ?_
 exact zm (zm (zm zk<|F.get b) b.1.1.2) b.1.1.1.1.1.1.2
def wave(D:z.jh p x)(f:z.LD R):z.cfg.yarn (z.cell D) :=(im (pT (z.xe D) f<|z.X0G D) _ ⟨_,pR<|z.X3L D⟩).pick (λt=>t.1.1.1.1.1.1.2.wave t.1.2 t.2)
open Filter NSA.ShelfModel NSA.HFinset
section
variable{D:z.jh p x}{j:QEM}{q:Sample->X08}
 (m:(z.xe D).valid j q)
include m
lemma X0q:rR j z.cfg.L (λi=>(uL<|q i).L):=by have P:rR j z.p (λi=>uL<|q i):=m.1.1.1.1.1.1.1.2;have S:=(show rR j (pH z.p) _ from zr (zm zk P));exact zt<|zm zk S
lemma X06{f:z.LD R}{F:∀i,X0J<|q i}(h:rR j f F):rR j (z.wave D f) (λi=>(X01<|q i).wave (q i).2<|F i):=by have N:=(z.xe D).sound (s:=q) m;exact zr<|zm N h
lemma X1t{f:z.LD R}{F:∀i,X0J<|q i}(h:rR j f F):Params.Land.Holds z.cfg.earth (z.wave D f):=by have I:=z.X0q (D:=D) (q:=q) m;have A:=(z.X09 p).get (s:=λi=>(q i).1.1.1) m.1.1.1;have M:=zm (α:=λ _=>Type) (I:=nF Type) (x:=z.cfg.L) (y:=λi=>(uL<|q i).L) A I;have E:=(show rR j (z.cfg.earth (p:=p) (I:=z.cfg.L)) _ from zr M);have C:=(show rR j (z.cell D) _ from zr ((z.xe D).sound (s:=q) m));have Y:=z.X06 (D:=D) (q:=q) (F:=F) (f:=f) m h;refine(V8x _ _ _ _<|zm (zm (zm M C) E) Y).mpr ?_;exact Eventually.of_forall λi=>(X01<|q i).xc (q i).2<|F i
lemma X1g{f:z.LD R}{F:∀i,X0J<|q i}(h:rR j f F)(u:∀ᶠ i in NSA.base j,(X01<|q i).wave (q i).2 (F i) ∈ (X1I<|q i).sea (uL<|q i).L (q i).2.c):Params.Land.Holds z.cfg.sea (z.wave D f):=by have I:=z.X0q (D:=D) (q:=q) m;have A:=(z.X09 p).get (s:=λi=>(q i).1.1.1) m.1.1.1;have M:=zm (α:=λ _=>Type) (I:=nF Type) (x:=z.cfg.L) (y:=λi=>(uL<|q i).L) A I;have E:=(show rR j (z.cfg.sea (p:=p) (I:=z.cfg.L)) _ from zr M);have C:=(show rR j (z.cell D) _ from zr ((z.xe D).sound (s:=q) m));have Y:=z.X06 (D:=D) (q:=q) (F:=F) (f:=f) m h;exact(V8x _ _ _ _<|zm (zm (zm M C) E) Y).mpr u
end
lemma xc(D:z.jh p x)(f:z.LD R):Params.Land.Holds z.cfg.earth (z.wave D f):=by obtain⟨j,t,h⟩:=(pT (z.xe D) f<|z.X0G D).ok;exact z.X1t (D:=D) (q:=λi=>(t i).1) (F:=λi=>(t i).2) (f:=f) h.1 h.2
variable{r:z.Horn R}
lemma X2g{D:z.jh p x}{j:QEM}{q:Sample->X08}(m:(z.xe D).valid j q){W:∀i,Voice (q i).1.1.2}{f:z.LD R}{F:∀i,X0J<|q i}(hw:rR j r W)(hf:rR j f F):rR j (z.feed.tap r f) (λi=>(uL<|q i).frame.tap (W i)<|F i):=by have P:rR j z.p (λi=>uL<|q i):=m.1.1.1.1.1.1.1.2;have H:=(show rR j z.feed.f _ from zr (zm zk P));have B:rR j R.val (λi=>(q i).1.1.2):=m.1.1.2;have S:rR j z.B0.val (λi=>(q i).1.1.1.1.1.1.2):=m.1.1.1.1.1.1.2;exact zr<|zm (zm (zm (zm (zm zk H) B) S) hw) hf
lemma auxSeat{I:Type}{W:oI}(t:Arr W (fixed I))(v:W)(j:I):
 let m(s:Set I):IPred W:=by refine(im (w0 W t) _).pick ?_;exact λR u=>R.2 u∉s
 (t v=std j→v∈m {j}ᶜ)∧(t v≠std j→v∈m {j}):=by
 intro m;let U:=w0 W t;obtain⟨a,q,g⟩:=(ad U v).ok
 have H:=ze (db2 g.1.1.2 (zs I) g.1.2 g.2) (zs j)
 have A(s:Set I):=rep_truth (db2 g.1.1.2 (zs Prop) (show rR a (m s) _ from zr (U.sound (s:=λi=>(q i).1) g.1)) g.2)
 exact⟨λh=>(A _).mpr ((H.mp h).mono λ _ e f=>f e),λh=>(A _).mpr ((tr_not _ _ H).mp h)⟩
end OAI.NumberTheory.EllipticRank.Casting.Run
end
