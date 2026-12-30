import Conjectures.CenterManuscripts.HilbertRationalRankAlgorithm.P076
import Conjectures.CenterManuscripts.HilbertRationalRankAlgorithm.P077
/- SPDX-License-Identifier: Apache-2.0
Modified for this proof from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2,
CGandGameEngineLearner/goldbach-proofs@e1d01966a06688ad52742408695dc1c57c922722
and cadamcat/tate-shafarevich-finiteness-lean4@7f684fc5d47bc2c0db67b59a84d9485c237994bf.
https://www.apache.org/licenses/LICENSE-2.0 -/
noncomputable section
namespace OAI.NumberTheory.RFS
open OAI.NumberTheory.RankCircuits Conjectures.Bsd.SeedC03.HeckeWeil.AR Tower WC Filter
open OAI.NumberTheory.RankCircuits.Square (Stamp)
variable {D:Script} [TapeTheory]
namespace Square
variable (S:Square D)
 (view:∀ s,S.tape.Cut->(S.slot s).obj.Cut)
 (B:S.tape.Hist) (s:S.menu)
variable {S view B} {Good:S.tape.Cut->Prop} {m:Move D.K S.tape.Cut}
lemma Core.sum_gap_guard (H:S.Core Good view) (hm:Good m.X) {X}
  (hx:(S.slot s).Split X) (c:ℝ) :
  ∑ u∈D.fiber m.v.1,D.wt u*(c*gap X (S.guard view s m u)) =
   m.v.2.weight*(c*gap X (view s m.X)):=by
 rw [hx.gap (H.split s hm)]
 simp only [hx.gap (H.split_guard s hm _),Finset.mul_sum]
 rw [Finset.sum_comm]
 refine Finset.sum_congr rfl (λσ _ => ?_)
 rw [D.sum_fiber, <- D.sum_here σ]
 refine Finset.sum_congr rfl (λe _ => ?_)
 rw [S.branch_guard]
 split
 · rfl
 · rw [gap_eq_zero.mpr ((S.slot s).branch_mono σ le_top),mul_zero]
namespace Current
variable (H:S.Current Good view B)
include H
lemma bite_le (hm:Good m.X) {X} (hx:(S.slot s).Split X)
  (hc:(S.slot s).Cal X)
  (hi:∀ u,(S.slot s).Cal (X⊓S.guard view s m u)) :
  S.bite view B s m X <= m.cost*s.val.rate*gap X (view s m.X):=by
 rw [Move.cost,mul_assoc _ m.d,mul_assoc m.v.2.weight,
  <- H.core.sum_gap_guard s hm hx,S.bite_eq]
 refine Finset.sum_le_sum (λu hu =>
  mul_le_mul_of_nonneg_left ?_ (D.wt_pos u).le)
 rw [S.bases_cons,ite_eq_left ((D.mem_fiber _ _).mp hu)]
 refine (Sub.idx_part_le ((S.slot s).red_mono u (inf_le_right (a:=X)))
  ((S.slot s).red_mono u inf_le_left) (H.shift_pos s u m.nonneg)).trans_eq ?_
 rw [(S.slot s).idx_shift u hc.stable,(S.slot s).idx_shift u (hi u).stable,
  hc.eq,(hi u).eq,gap]
 ring
lemma bite_top (hm:Good m.X) :
  S.bite view B s m ⊤ = m.cost*s.val.nu*(1 - len m.X):=by
 have e:S.bite view B s m ⊤ = m.cost*s.val.rate*gap ⊤ (view s m.X):=by
  rw [Move.cost,mul_assoc _ m.d,mul_assoc m.v.2.weight,
   <- H.core.sum_gap_guard s hm (S.slot s).split_top,S.bite_eq]
  refine Finset.sum_congr rfl (λu hu=>congrArg (D.wt u * ·) ?_)
  rw [S.bases_cons,ite_eq_left ((D.mem_fiber _ _).mp hu),
   Sub.idx_part ((S.slot s).red_mono u le_top) (H.shift_pos s u m.nonneg),
   (S.slot s).idx_shift u (S.slot s).stable_top,
   (S.slot s).idx_shift u (H.core.cal_guard s hm u).stable,
   (S.slot s).calibrated.eq,(H.core.cal_guard s hm u).eq,gap,top_inf_eq]
  ring
 rw [e,gap,top_inf_eq,H.core.len_view s hm,← s.val.rate_mul]
 change _*((S.slot s).obj.vol - _)=_
 rw [S.slot_vol]
 ring
lemma paid_top :
    S.paid view B s ⊤ = -(s.val.nu*S.tape.deg B ⊤):=by
  induction B with
  | nil=>simp
  | cons m B ih =>
    rw [paid_cons,ih H.tail,H.tail.bite_top s H.good.head,S.tape.deg_cons_top H.adm.head]
    ring
lemma mass_charged (w) :
  (S.chargedWith view B s w).mass =
   ((S.slot s).can w).mass+s.val.nu*S.tape.deg B ⊤ := by
 unfold Bundle.mass
 rw [S.price_paid view B s w (S.slot s).good_top,H.paid_top,neg_add_cancel_right]
end Current
end Square
namespace Square
variable (S:Square D)
 (view:∀ s,S.tape.Cut->(S.slot s).obj.Cut)
 (B:S.tape.Hist) (s:S.menu)
lemma bases_cons_mem (m u) {x} (hx:x∈S.basesWith view B s u)
  (hx':x∈(S.slot s).red u (S.guard view s m u)) :
  x∈S.basesWith view (m :: B) s u:=by
 rw [bases_cons]
 split
 · exact Sub.mem_part_of_mem hx hx'
 · exact hx
lemma branch_guard_le (m u σ) (h:D.here u σ≠m.v) :
    (S.slot s).branch σ ⊤ <= S.guard view s m u:=by
  let Z:=((S.slot s).pr {τ | D.here u τ≠m.v}).range
  have k:(S.slot s).Split Z:=(S.slot s).split_top.map (D.rat_proj _)
  refine le_trans ?_ (show Z<=S.guard view s m u from le_sup_right)
  have e:=k σ
  unfold Z at e
  rwa [Stage.Obj.Hom.range,BAction.branch_pr,ite_eq_left (show σ ∈ {τ | D.here u τ≠m.v} from h)] at e
namespace Current
variable {Good:S.tape.Cut->Prop}
variable {S view B} (H:S.Current Good view B)
include H
variable (m:Move D.K S.tape.Cut) {u:FinPlace D.K}
lemma mem_cons_of_affected (hu:Unram D.K u.1)
   {x} (hx:x∈S.basesWith view B s u)
   (ha:∀ σ,D.here u σ=m.v →
    (S.slot s).bp u σ x∈S.basesWith view (m :: B) s u) :
   x∈S.basesWith view (m :: B) s u:=by
 rw [← (S.slot s).sum_bp_apply u x]
 refine (S.basesWith view (m :: B) s u).sg.sum_mem (λσ _ => ?_)
 by_cases he:D.here u σ=m.v
 · exact ha σ he
 · exact S.bases_cons_mem view B s m u
    (H.splitLat_bases s hu σ hx)
    ((S.slot s).red_mono u (S.branch_guard_le view s m u σ he)
     ((S.slot s).bp_carries u σ ⊤ (by simp)))
lemma mem_cons_shift {x} (hx:x∈(S.slot s).shift u m.d (S.basesWith view B s u)) :
  x∈S.basesWith view (m :: B) s u:=by
 rw [S.bases_cons]
 split
 · exact Sub.le_part _ _ _ hx
 · exact H.shift_pos s u m.nonneg hx
lemma sends_cons {T:D.Bop} (ht:T.Rat) (h:S.Honors B u T)
  (hu:Unram D.K u.1) (hi:T.IntegralAt u.2)
  (ha:∀ σ,D.here u σ=m.v->(T σ).DivAt D.n (D.emb u.2 σ) m.d) :
  ((S.slot s).hot u T).Sends (S.basesWith view B s u) (S.basesWith view (m :: B) s u):=by
 intro x hx
 refine H.mem_cons_of_affected s m hu (H.sends_bases_unram s ht h hu hi hx) (λσ he => ?_)
 rw [← Hom.mul_apply,Board.bp,← (S.slot s).hot_mul (D.rat_proj _) ht]
 refine H.mem_cons_shift s m (H.sends_shift_unram s ((D.rat_proj _).mul ht)
  ((H.honors_proj _ _).mul h (D.rat_proj _) ht) hu ?_ hx)
 intro τ
 by_cases k:τ=σ
 · simpa [k,D.proj_apply] using ha σ he
 · simp [D.proj_apply,k]
lemma sends_cons_scalar (ha:Unram D.K m.v.1)
   {f:D.R} (hf:f.Good D.n) (hs:f.Scalar)
   (hd:f.DivAt D.n m.v.2.rep m.d) (u) :
   ((S.slot s).hot u (D.lift f)).Sends
    (S.basesWith view B s u) (S.basesWith view (m :: B) s u):=by
 have h:=H.honors_scalar (D.rat_lift hf.rat) (D.scalar_lift hs) u
 by_cases k:u.1=m.v.1
 · refine H.sends_cons s m (D.rat_lift hf.rat) h (k.symm ▸ ha)
    ((D.good_lift hf).integralAt _) (λσ he => ?_)
   rw [← he] at hd
   exact hd.congr (VPlace.mk_rep _)
 · rw [S.bases_cons,ite_eq_right k]
   exact H.sends_bases s (D.rat_lift hf.rat) h ((D.good_lift hf).integralAt _)
    (D.blockConst_lift _ _)
end Current
end Square
end RFS
namespace RFS
namespace Activation.Scene
open OAI.NumberTheory.RankCircuits EC Conjectures.Bsd.SeedC03.HeckeWeil.AR
variable [TapeTheory] [FlagTheory.{1}]
variable {E:Geo} {u:Param} {d:ActData E u} (c:Scene d)
lemma cheap_marker (v):Lives c.S.cheapLattice (c.marker v):=by
 unfold marker Meter.f
 apply Lives.dil
 exact c.S.cheap_read _
def dose:c.S.Dose d.arena.p where
 active:=d.arena.unram
 g:=Chi.grid u c.q
 Q v:=Chi.charge u c.q (c.marker v)
 supports _:=Chi.supports_charge ..
 hi:=Chi.hi ..
 cheap v:=(((c.cheap_marker v).dil _).shift _).round _
lemma cut_dose (v) (i:Fin c.dose.g.n) :
  cut (c.dose.Q v) (c.dose.g i.succ)=cut (c.marker v) (Chi.pull u c.q (c.dose.g i.succ)) :=
 Chi.cut_charge ..
lemma cash_eq:c.cash=Chi.cash u c.q:=by unfold cash Chi.cash Chi.mult;ring
lemma near (v) :
  dist (shift (c.dose.Q v) c.cash) (c.target v) <= scale c.q/u.P:=by
 rw [c.cash_eq]
 exact Chi.near _ _ c.S.meter (c.balanced v) c.entropy_lo c.entropy_hi c.S.rate_state
lemma act_marker {g:Gate} (h:∀ x,c.l.mark (g x)=c.l.mark x) (v) :
  c.S.meter.act g (c.marker v)=c.marker v :=
 c.S.meter.act_f _ g (c.balanced v) (c.balanced v) (by simp [h])
lemma fixed {g:Gate} (h:∀ x,c.l.mark (g x)=c.l.mark x):c.dose.Fixed g:=by
 intro v
 rw [← c.S.action]
 change push (c.S.meter.action g) (Chi.charge _ _ (c.marker v)) =
  Chi.charge u c.q (c.marker v)
 have p:=(c.S.meter.action g).toPush
 rw [Chi.charge,p.push_round,p.push_shift,p.push_dil,show push _ _ =
  c.S.meter.act g (c.marker v) from rfl,c.act_marker h]
end Activation.Scene
namespace FinSum.Dose
open Conjectures.Bsd.SeedC03.HeckeWeil.AR OAI.NumberTheory.RankCircuits
variable {D:Script} [TapeTheory] [FlagTheory.{1}] {S:FinSum D} {p:Nat.Primes}
variable (R:S.Dose p) (s:S.menu)
abbrev can (w:ℝ):=S.charged R.hist s w
abbrev bar (u:FinEmb D.K p) (P:ℝ) :=
 (R.can s s.val.width).trace ⟨p,u⟩ P
def cost (M:(S.slot s).obj.Cut):ℝ :=
 ((S.slot s).can s.val.width).mass - (R.can s s.val.width).price M +
  s.val.rate*pair (R.quoteOn s) (indic M)
end OAI.NumberTheory.RFS.FinSum.Dose
end
namespace OAI.NumberTheory.RFS.FinSum.Dose
open Conjectures.Bsd.SeedC03.HeckeWeil.AR
variable {D:Script} [TapeTheory] [FlagTheory.{1}] {S:FinSum D} [BasicPriceTheory]
 {p q:Nat.Primes} (R:S.Dose p) (s:S.menu) {d:ℝ}
lemma signal_of_indic (hd:0<=d) (M:(S.slot s).obj.Cut) (x:F (S.V d).obj.Cut)
   (ht:len x=d*(len R.price - (s.val.width - len M)))
   (h:∀ Z,S.Cheap Z →
    d*(S.tape.deg R.hist Z - gap (S.realize s Z) M)<=pair x (indic (S.readout q d Z)))
   {A:S.State} (hA:Lives S.cheapLattice A) (ha:len A=0) :
   d*((∑ v,v.weight*pair (R.Q v) A)+pair (indic M) (pushF (S.realize s) A)) ≤
    pair x (pushF (S.readout q d) A):=by
 have hl:Layered (λA:S.State =>
    d*((∑ v,v.weight*pair (R.Q v) A)+pair (indic M) (push (S.realize s) A) -
     s.val.width*len A)) :=
   (((Layered.sum λv _=>(Layered.pair_right (R.Q v)).const_mul v.weight).add
    ((Layered.pair_right _).comp_push (S.embed_realize s).toPush)).sub
     (Layered.len.const_mul _)).const_mul d
 have hr:Layered (λA:S.State=>pair x (push (S.readout q d) A)) :=
   (Layered.pair_right _).comp_push (S.grade_readout q hd).toPush
 rw [← sub_zero ((∑ v,_)+_), <- mul_zero s.val.width, <- ha]
 refine hl.le hr ?_ A ?_
 · rw [ind_top,(S.embed_realize s).toPush.push_anchor,
    (S.grade_readout q hd).toPush.push_anchor]
   simp only [pair_anchor,one_mul,len_anchor,S.rate_state,indic,len_ind,ht,R.len_price]
   ring
 · intro t
   rw [(S.embed_realize s).toPush.push_ind,(S.grade_readout q hd).toPush.push_ind,
    len_ind,indic,pair_ind]
   have hc:=S.mem_cheapLattice.mp (hA t)
   refine (mul_le_mul_of_nonneg_left ?_ hd).trans (h _ hc)
   rw [inf_comm M,gap,(S.embed_realize s).len_eq,sub_sub_eq_add_sub]
   exact sub_le_sub (add_le_add (S.pair_le_deg_charge R.active R.supports R.hi hc) le_rfl) le_rfl
end OAI.NumberTheory.RFS.FinSum.Dose
noncomputable section
namespace OAI.NumberTheory.RFS.Activation.Scene
open OAI.NumberTheory.RankCircuits EC
variable [TapeTheory] [FlagTheory.{1}] [PriceTheory]
variable {E:Geo} {u:Param} {d:ActData E u} (c:Scene d)
abbrev site:=c.S.site d.arena.unram targetMenu
abbrev Tensor:=TensorModel c.site
end Activation.Scene
namespace Assembly
open OAI.NumberTheory.RankCircuits EC Filter
variable {E:Geo} {u:Param}
section
variable [TapeTheory] [FlagTheory.{1}]
 {a:ActData E u} (ac:Account a) (S:Model a.script)
lemma bill_budget (q:ℚ) :
  ac.bill q (S.budget targetMenu)=ac.bill q S.fee :=
 ac.congr (λ _ hb=>S.budget_valid hb)
variable [PriceTheory]
abbrev here:=S.site a.arena.unram targetMenu
lemma bill_here (q:ℚ) :
 ac.bill q (here S).budget=ac.bill q S.fee:=bill_budget ac S q
end
class Access [TapeTheory] [FlagTheory.{1}] [PriceTheory]:Prop where
 activate (E:Geo):∀ᶠ u in large, ∀ a:ActData E u,
  ∃ ac:Account a, ∀ S:Model a.script,targetMenu<=S.menu->TensorModel (here S) →
   ∀ q:a.arena.Offsets,a.arena.Prepared q->Ready (here S) q ac.bill
end Assembly
end OAI.NumberTheory.RFS
end
noncomputable section
namespace OAI.NumberTheory
namespace RFS
open OAI.NumberTheory.RankCircuits Conjectures.Bsd.SeedC03.HeckeWeil.AR Tower WC Filter
open OAI.NumberTheory.RankCircuits.Square (Stamp)
variable {D:Script} [TapeTheory]
namespace Square
variable (S:Square D)
 (view:∀ s,S.tape.Cut->(S.slot s).obj.Cut)
 (B:S.tape.Hist) (s:S.menu)
structure Ready (Good:S.tape.Cut->Prop)
  (view:∀ s,S.tape.Cut->(S.slot s).obj.Cut)
  (B:S.tape.Hist):Prop extends S.Current Good view B where
 small:B.On S.tape.Small
 cover:B.On λX=>∀ s w,(S.ev s w).map (S.tape.sat X w)<=view s X
namespace Ready
variable {Good:S.tape.Cut->Prop}
variable {S view B} {m:Move D.K S.tape.Cut}
lemma tail (H:S.Ready Good view (m :: B)):S.Ready Good view B :=
 ⟨H.toCurrent.tail,H.small.tail,H.cover.tail⟩
variable (u:FinPlace D.K)
private lemma bridge
   (H:S.Ready Good view (m :: B))
   (h:∀ w,(S.V w).Pass u (S.hotEv s w u) (S.basesWith view B s u) (S.tape.sol B w))
   {f} (hf:D.Clears m.v m.d f) (w) :
   (S.V w).Pass u (S.hotEv s w u) (S.basesWith view (m :: B) s u)
    (S.tape.bridge B m f w):=by
 rw [Tape.bridge,sup_comm]
 have hw:=S.tape.wc_bridge hf w
 refine (S.neutral _).pass_grade (S.neutral _) (S.integral_send hf.good hw)
   (S.send_spec hf.good hw u) (S.tape.neutral_sol _ _) (S.tape.neutral_sec _ _ _) ?_ ?_
 · rw [S.hotEv_send s hf.good hw]
   intro x hx hx'
   exact H.tail.sends_cons_scalar s m H.active.head hf.good hf.scalar hf.divAt u (h _ hx hx')
 · intro x hx hx'
   refine S.bases_cons_mem view B s m u
    (h _ hx ((S.V w).red_mono u (S.tape.sec_le_sol B _ w) hx')) ?_
   refine (S.ev_spec s w u).carries ?_ hx'
   exact ((S.ev s w).map_mono (S.tape.sec_le_sat B _ w)).trans
    ((H.cover.head s w).trans (S.view_le_guard ..))
variable (H:S.Ready Good view B)
include H
lemma pass_ev (w) :
    (S.V w).Pass u (S.hotEv s w u) (S.basesWith view B s u) (S.tape.sol B w):=by
  induction B generalizing w with
  | nil=>exact λ _ hx _=>(S.ev_spec s w u).sends hx
  | cons m B ih =>
    obtain ⟨f,hf⟩:=D.exists_clears m.v m.nonneg
    refine ((S.V w).isClosed_pass ..).mem_of_tendsto
      ((S.tape.prefixClosed_sol _).tendsto_comap (S.tape.dist_bridge B H.small.head hf) w)
      ((eventually_ge_atTop w).mono (λw' hw => ?_))
    have k:=(H.bridge s u (ih H.tail) hf w').comp_spec
      (S.send_spec Op.good_one (D.wc_one hw) u)
      (Stage.Obj.Hom.gc _ _ _ |>.mpr le_rfl)
    rwa [S.hotEv_send_one s hw] at k
lemma integral_restrict (w) {X} (hx:(S.V w).Good X) (hle:X<=S.tape.sol B w) :
  ((S.V w).sub X hx).Integral (S.chargedWith view B s w) ((S.ev s w).comp X.incl) :=
 (S.integral_ev s w).pass_modify (S.basesWith view B s) (S.bases_fin view B s) hx
  (λu _ k k'=>H.pass_ev s u w k ((S.V w).red_mono u hle k'))
lemma integral_sol (w) :
  ((S.V w).sub _ (S.tape.neutral_sol B w).good).Integral (S.chargedWith view B s w)
   ((S.ev s w).comp (S.tape.sol B w).incl) :=
 H.integral_restrict s w _ le_rfl
lemma integral_sec (X w) :
  ((S.V w).sub _ (S.tape.neutral_sec B X w).good).Integral (S.chargedWith view B s w)
   ((S.ev s w).comp (S.tape.sec B X w).incl) :=
 H.integral_restrict s w _ (S.tape.sec_le_sol B X w)
lemma quote_restrict (w) {X} (hx:(S.V w).Neutral X) (hle:X<=S.tape.sol B w) :
  (S.chargedWith view B s w).Quote ((S.ev s w).map X) 0:=by
 have k:=(S.neutral w).sub hx
 have q:=(k.quote k.top).map (H.integral_restrict s w hx.good hle)
 rw [Stage.Obj.Hom.comp_map] at q
 simpa using q
lemma quote_sol (w) :
  (S.chargedWith view B s w).Quote ((S.ev s w).map (S.tape.sol B w)) 0 :=
 H.quote_restrict s w (S.tape.neutral_sol B w) le_rfl
lemma quote_sec (X w) :
  (S.chargedWith view B s w).Quote ((S.ev s w).map (S.tape.sec B X w)) 0 :=
 H.quote_restrict s w (S.tape.neutral_sec B X w) (S.tape.sec_le_sol B X w)
end Ready
end Square
end RFS
end OAI.NumberTheory
end
noncomputable section
namespace OAI.NumberTheory
namespace EllipticRank.Geo
namespace Rise
open scoped Classical
variable {p:Stage} (r:Rise p)
open Finset Apex
variable {n:ℕ}
structure Atlas (p:Stage) (n:ℕ):Prop where
 fine:Fine p n
 cap:(n:ℝ)<=1/p.e.s^10000
open Real in
set_option maxRecDepth 4096 in
private lemma log_card (h:Atlas p n) :
   log (Nat.card (r.Pass×Pad p.e.d n))<=(p.A:ℝ)^47:=by
 rw [Nat.card_eq_fintype_card,Fintype.card_prod,Fintype.card_fin,card_pad,
   Nat.cast_mul,Nat.cast_pow]
 rcases Nat.eq_zero_or_pos r.bypass with e|pos
 · rw [e,Nat.cast_zero,zero_mul,Real.log_zero];exact pow_nonneg p.A_pos'.le _
 apply (log_le_log (by have:=h.fine.pos;positivity)
   (mul_le_mul r.bypass_rule (pow_le_pow_left₀ (by positivity) h.cap _) (by positivity)
     (Nat.cast_nonneg _))).trans
 rw [log_mul (by exact_mod_cast r.src.lanes_pos.ne') (pow_pos (one_div_pos.mpr (pow_pos p.s_rule.1 _)) _).ne',log_pow,Shape.lanes,Nat.cast_pow,Nat.cast_ofNat,log_pow]
 rw [p.s_exp,exp_neg,one_div,inv_pow,inv_inv,log_pow,log_exp]
 have b:r.src.bits<=p.e.d :=
   (Nat.sub_le _ _).trans (by
     have hu i:=(r.src.le i).trans (p.full_hi i)
     unfold Hue.sum
     have:=p.spec_pay
     have:=hu Hue.red
     have:=hu Hue.blue
     have:=hu Hue.mark
     have:=hu Hue.fog
     omega)
 norm_num only [Nat.cast_ofNat]
 have hcat:p.cat<=p.e.d:=(Nat.le_mul_of_pos_left _ (show 0<1 by decide)).trans (p.npay (a:=90) (b:=200) (by decide) (by decide))
 have w:((r.src.bits+4*p.cat:ℕ):ℝ)<=5*p.e.d:=by
   exact_mod_cast (show r.src.bits+4*p.cat<=5*p.e.d by omega)
 have ha:((r.src.bits+4*p.cat:ℕ):ℝ)*log 2<=5*p.e.d:=by
   apply le_trans _ w
   exact mul_le_of_le_one_right (Nat.cast_nonneg _) (by linarith only [log_le_sub_one_of_pos (by norm_num:(0:ℝ)<2)])
 have hb:(p.e.d:ℝ)*(10000*p.N^40)<=10000*p.N^240 :=
   by rw [p.cast_d,mul_left_comm, <-pow_add]
 have hc:10005*p.N^240<=(p.A:ℝ)^47 :=
   (p.powPay (b:=500) (by norm_num) (by decide)).trans (by rw [←p.cast_A];exact le_self_pow₀ p.A1 (by decide))
 have hd:(p.e.d:ℝ)<=p.N^240:=by rw [p.cast_d];exact pow_le_pow_right₀ p.N1 (by decide)
 linarith only [ha,hb,hc,hd]
abbrev Suite (p:Stage):=Fin p.tests->Design p
def Regular (n:ℕ) (S:Suite p) :=
 ∀ (a:r.Pass) (g:Pad p.e.d n),
  |freq (λt=>r.keepX (S t) a (knots 1 g)) -
   freq (λσ=>r.keepX σ a (knots 1 g))| <= 1/(p.A:ℝ)^47
open OAI.NumberTheory.RankCircuits.NSA in
set_option maxRecDepth 4096 in
lemma regular (h:Atlas p n):∃ S,r.Regular n S:=by
 let f (v:r.Pass×Pad p.e.d n) σ:=yn (r.keepX σ v.1 (knots 1 v.2))
 obtain ⟨S,_,hs⟩:=(FProb.uniform univ univ_nonempty).empirical (n:=p.tests) f (b:=(p.A:ℝ)^47) ((show (10:ℝ)<=p.A by linarith only [p.A_big]).trans (le_self_pow₀ p.A1 (by decide)))
   (λi j _=>(abs_of_nonneg (yn_nonneg _)).trans_le ((yn_le_one _).trans (one_le_pow₀ p.A1)))
   (r.log_card h) (by rw [p.cast_tests,←pow_mul];exact pow_le_pow_right₀ p.A1 (by decide))
 refine ⟨S,λa g => ?_⟩
 simpa only [FProb.eval_uniform,freq,expect_eq_sum_div_card,card_univ,Fintype.card_fin]
   using hs (a,g)
def Covered (S:Suite p) (a:r.Pass) (x) :=
 r.beta<=freq (λt=>r.keepX (S t) a x)
open scoped BigOperators
set_option maxRecDepth 4096 in
lemma uncovered (h:Fine p n) {S} (hs:r.Regular n S) (a) :
    freq (λg:Pad p.e.d n=>¬ r.Covered S a (knots 1 g))<=1/(p.A:ℝ)^130:=by
  let:NeZero n:=⟨h.pos.ne'⟩
  let v (g:Pad p.e.d n):=freq (λσ=>r.keepX σ a (knots 1 g))
  have e:r.alpha - 1/(p.A:ℝ)^185<=𝔼 g,v g:=by
    unfold v freq
    rw [expect_comm]
    exact le_expect univ_nonempty λσ _=>r.x_retention_ge h σ a
  have pos (g):v g<=r.alpha+1/(p.A:ℝ)^185:=r.shift_retention_le _ _
  apply le_of_mul_le_mul_left _ (show (0:ℝ)<1/(p.A:ℝ)^44 from one_div_pos.mpr (pow_pos p.A_pos' _))
  rw [freq,mul_expect]
  calc
    _<=𝔼 g,(r.alpha+1/(p.A:ℝ)^185 - v g):=by
      apply expect_le_expect
      intro g _
      by_cases c:r.Covered S a (knots 1 g)
      · rw [yn_eq_zero (not_not.mpr c),mul_zero]
        exact sub_nonneg.mpr (pos g)
      rw [yn_eq_one c,mul_one]
      have b:1/(p.A:ℝ)^44+1/(p.A:ℝ)^47<=1/(p.A:ℝ)^40:=by
        linarith only [p.AScale (by norm_num:(2:ℝ)<=2^40) (by decide:40<44),
          p.AScale (by norm_num:(2:ℝ)<=2^40) (by decide:40<47)]
      have h:=(abs_le.mp (hs a g)).1
      unfold Covered beta at c
      unfold v
      linarith only [h,not_le.mp c,b,one_div_pos.mpr (pow_pos p.A_pos' 185)]
    _<=2*(1/(p.A:ℝ)^185):=by
      rw [expect_sub_distrib,Fintype.expect_const]
      linarith
    _<=_:=by
      rw [one_div_mul_one_div,←pow_add]
      exact p.AScale (by norm_num) (by decide)
end Rise
end EllipticRank.Geo
end OAI.NumberTheory
end
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA
open OAI.NumberTheory.RankCircuits.NSA.Pin21
section
open OAI.NumberTheory.RankCircuits.NSA.Pin21
section
open OAI.NumberTheory.RankCircuits.Growth
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square
open NSA Growth
open NumberField WPrism
section
variable {k₀:StationField} {p:Nat.Primes} {n:ℕ} {b:ℝ}
namespace Atlas
variable (A:Atlas k₀ p n b)
variable {A}
def len {I} (X Y:A.Land I) (c:A.Chip):=c.P.len (X c) (Y c)
end Atlas
end
section
open HMeasure
variable {I:Obj} (μ:HMeasure I) {f g:I->(fixed ℝ)}
def Native (f:I->(fixed ℝ)):Prop :=
 ∃ f':(Arr I (fixed ℝ)), ∀ i,f i=f' i
set_option maxHeartbeats 456000 in
set_option maxRecDepth 4096 in
lemma Native.unpack (hf:Native f):∃ f':(Arr I (fixed ℝ)),f=λi=>f' i :=
 let ⟨_,e⟩:=hf;⟨_,funext e⟩
set_option maxHeartbeats 456000 in
set_option maxRecDepth 4096 in
lemma native_const (a:fixed ℝ):Native (I:=I) (λ _=>a):=by
 refine (askLand (adLand (adLand start I) a) _).use ?_
 intro t
 exact ⟨λ _=>t.2,λ _=>rfl⟩
lemma eval_monoNative (hf:Native f) (hg:Native g) :
  (∀ i,f i<=g i)->heval μ f<=heval μ g:=by
 obtain ⟨F,rfl⟩:=hf.unpack
 obtain ⟨G,rfl⟩:=hg.unpack
 (refine (askMass (adLand (adLand (adLand (adLand start I) μ) F) G) _).use ?_;rintro ⟨⟨⟨⟨_,I⟩,μ⟩,F⟩,G⟩)
 exact λh=>μ.mono_on (λi _=>h i)
set_option maxHeartbeats 456000 in
set_option maxRecDepth 4096 in
lemma eval_addNative (hf:Native f) (hg:Native g) :
  heval μ (λi=>f i+g i)=heval μ f+heval μ g:=by
 obtain ⟨F,rfl⟩:=hf.unpack
 obtain ⟨G,rfl⟩:=hg.unpack
 (refine (askMass (adLand (adLand (adLand (adLand start I) μ) F) G) _).use ?_;rintro ⟨⟨⟨⟨_,I⟩,μ⟩,F⟩,G⟩)
 exact μ.eval_add ..
set_option maxHeartbeats 456000 in
set_option maxRecDepth 4096 in
lemma eval_subNative (hf:Native f) (hg:Native g) :
  heval μ (λi=>f i - g i)=heval μ f - heval μ g:=by
 obtain ⟨F,rfl⟩:=hf.unpack
 obtain ⟨G,rfl⟩:=hg.unpack
 (refine (askMass (adLand (adLand (adLand (adLand start I) μ) F) G) _).use ?_;rintro ⟨⟨⟨⟨_,I⟩,μ⟩,F⟩,G⟩)
 exact μ.eval_sub ..
set_option maxHeartbeats 456000 in
set_option maxRecDepth 4096 in
lemma eval_mulNative (c) (hf:Native f) :
  heval μ (λi=>c*f i)=c*heval μ f:=by
 obtain ⟨F,rfl⟩:=hf.unpack
 (refine (askMass (adLand (adLand (adLand (adLand start I) μ) c) F) _).use ?_;rintro ⟨⟨⟨⟨_,I⟩,μ⟩,c⟩,F⟩)
 exact μ.eval_mul ..
set_option maxHeartbeats 456000 in
set_option maxRecDepth 4096 in
open Filter ShelfModel Transfer Transfer.Prog in
private lemma bounds_aux (f:(Arr I (fixed Real))) :
   (mass μ=0/\eval μ f=0) ∨
   (0 < mass μ /\ ∃ i∈supp μ, ∃ j∈supp μ,
    mass μ*f i<=eval μ f/\eval μ f <= mass μ*f j):=by
 obtain ⟨j,a,hi⟩:=exists_rep_hy I
 obtain ⟨r,m,hm⟩:=(rep_hMeasure hi).exists_rep μ
 obtain ⟨t,b,hb⟩:=(rep_arr (hi.reidx r) (rep_std _ ℝ)).exists_rep f
 have u:=(hi.reidx r).reidx t
 have v:=hm.reidx t
 have w:=rep_mass u v
 have e:=rep_eval u v hb
 rcases (mass_nonneg μ).eq_or_lt with z|z
 · left
   refine ⟨z.symm,(e.eq_iff (pz _)).mpr ?_⟩
   filter_upwards [(w.eq_iff (pz _)).mp z.symm] with i h
   have q:(m (t i)).supp = ∅ := Finset.not_nonempty_iff_eq_empty.mp
    (by rw [FMeasure.supp_nonempty_iff,h];simp)
   simp [FMeasure.eval_eq,q]
 right
 obtain ⟨s,_,hs⟩:=reindex_of_eventually ((plt (pz _) w).mp z)
 have hi:=u.reidx s
 have hu:=(rep_supp u v).reidx s
 have ne i:=(m (t (s i))).supp_nonempty_iff.mpr (hs i)
 choose x hx hmin using λi=>Finset.exists_min_image _ (b (s i)) (ne i)
 choose y hy hmax using λi=>Finset.exists_max_image _ (b (s i)) (ne i)
 obtain ⟨l,hl⟩:=hi.exists_represented x
 obtain ⟨k,hk⟩:=hi.exists_represented y
 refine ⟨z,l,(HFinset.rep_mem hi hu hl).mpr (Eventually.of_forall hx),
   k,(HFinset.rep_mem hi hu hk).mpr (Eventually.of_forall hy),?_,?_⟩
 · apply (ple (pm (w.reidx s) (rep_ieval hi (rep_std _ ℝ) (hb.reidx s) hl)) (e.reidx s)).mpr
   exact Eventually.of_forall λi=>by
    rw [← FMeasure.eval_const]
    exact FMeasure.mono_on _ (hmin i)
 · apply (ple (e.reidx s) (pm (w.reidx s) (rep_ieval hi (rep_std _ ℝ) (hb.reidx s) hk))).mpr
   exact Eventually.of_forall λi=>by
    rw [← FMeasure.eval_const]
    exact FMeasure.mono_on _ (hmax i)
lemma eval_aeqNative {s:(fixed ℝ)} (hm:(Grow s (mass μ) 1))
    (hf:Native f) (hg:Native g) (h:∀ i∈supp μ,(AlmostEq s (f i) (g i))) :
    (AlmostEq s (heval μ f) (heval μ g)):=by
  have:Native (λi=>f i - g i):=by
    obtain ⟨F,rfl⟩:=hf.unpack
    obtain ⟨G,rfl⟩:=hg.unpack
    (refine (askMass (adLand (adLand (adLand start I) F) G) _).use ?_;rintro ⟨⟨⟨_,I⟩,F⟩,G⟩);exact ⟨λi=>F i - G i,λ _=>rfl⟩
  obtain ⟨r,e⟩:=this
  have b:=bounds_aux μ r
  rw [← heval_arr μ r, <- funext e,eval_subNative μ hf hg] at b
  rcases b with h0 | ⟨p,i,hi,j,hj,hb⟩
  · unfold AlmostEq
    rw [h0.2]
    exact Much.zero_one _
  · have low:=(h i hi).mul_left hm
    have high:=(h j hj).mul_left hm
    rcases le_total 0 (heval μ f - heval μ g) with hpos|hneg
    · apply Grow.trans_much _ (show Much s ((mass μ)*(f j - g j)) 1 from by
        simpa only [AlmostEq,mul_sub] using high)
      apply Grow.of_abs_le
      rw [abs_of_nonneg hpos]
      exact hb.2.trans (le_abs_self _)
    · apply Grow.trans_much _ (show Much s ((mass μ)*(f i - g i)) 1 from by
        simpa only [AlmostEq,mul_sub] using low)
      apply Grow.of_abs_le
      rw [abs_of_nonpos hneg]
      exact (neg_le_neg hb.1).trans (neg_le_abs _)
end
namespace Params
variable [PrismAPI] (z:Params) {p:HPrime}
variable {I:NSA.Obj.{0}}
set_option maxHeartbeats 456000 in
set_option maxRecDepth 4096 in
def density (X Y:z.Land p I) (c:z.Cell p):(fixed ℝ) :=
 (by refine (imLand (adLand (adLand (adLand (z.landAxis p I) X) Y) c) (fixed ℝ)).pick ?_;exact (λρ=>Atlas.len ρ.1.1.2 ρ.1.2 ρ.2))/c.freq/z.area
def vol (X Y:z.Land p I):(fixed ℝ) :=
 heval (z.cloud p) (z.density X Y)
def multiple (I:NSA.Obj.{0}):(fixed ℝ) :=
 hcard I/(hcard z.L:(fixed ℝ))
omit [PrismAPI] in
set_option maxHeartbeats 456000 in
set_option maxRecDepth 4096 in
lemma multiple_L:z.multiple z.L=1:=by unfold multiple;exact div_self (by (linarith only [Settings.lge z.toSettings]))
set_option maxHeartbeats 456000 in
set_option maxRecDepth 4096 in
lemma density_nonneg (X Y:z.Land p I) (c:z.Cell p):0<=z.density X Y c:=by
 refine div_nonneg (div_nonneg ?_ (by (linarith only [(Cell.frequencies c).left,(Cell.frequencies c).right.left]))) (show 0<=z.area from
     mul_nonneg (mul_nonneg (mul_nonneg (zero_le_one.trans z.k.dg_ge)
      (zero_le_one.trans z.lge)) z.on_n.1.le) z.on_n.1.le)
 (refine (askMass (adLand (adLand (adLand (z.landAxis p I) X) Y) c) _).use ?_;intro t);exact t.2.P.len_nonneg ..
set_option maxHeartbeats 456000 in
set_option maxRecDepth 4096 in
lemma native_density (X Y:z.Land p I):Native (z.density X Y):=by
 let E:=adLand (adLand (adLand (z.landAxis p I) X) Y) z.area
 let A:=imLand E (Arr (z.chip p) (fixed ℝ))
 refine ⟨A.pick (λt c=>Atlas.len t.1.1.2 t.1.2 c/c.cell.b/t.2), ?_⟩
 intro c
 refine (askLand (adLand E c) _).use ?_
 intro t
 rfl
set_option maxHeartbeats 415000 in
set_option maxRecDepth 4096 in
private def volReadMass (X Y:z.Land p I):fixed ℝ :=
 (by refine (imLand (adLand (adLand (adLand (z.landAxis p I) X) Y) z.area) _).pick ?_;exact λt=>(t.1.1.1.1.2 t.1.1.1.1.1.1.1.2).measure.eval (λc=>Atlas.len t.1.1.2 t.1.2 c/c.cell.b/t.2))
set_option maxHeartbeats 520000 in
set_option maxRecDepth 4096 in
private lemma volRead_eq (X Y:z.Land p I):z.vol X Y=z.volReadMass X Y:=by
 (refine (askMass (adLand (adLand (adLand (z.landAxis p I) X) Y) z.area) _).use ?_;intro t);rfl
set_option maxHeartbeats 525000 in
set_option maxRecDepth 4096 in
private abbrev MassAxis:Type 1 :=
 (_:(ρ:(_:(_:(_:(_:Unit)×StationField)×Nat.Primes)×ℕ)×ℝ) ×
  ((p:Nat.Primes)->Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2))×Type
private abbrev MassLand (t:MassAxis):=(t.1.2 t.1.1.1.1.2).Land t.2
private abbrev MassPair:Type 1:=(t:Sigma MassLand)×MassLand t.1
private abbrev massPair (X Y:z.Land p I):Context MassPair :=
 adLand (adLand (z.landAxis p I) X) Y
private abbrev massSpace (X Y:z.Land p I):Context ((_:MassPair)×ℝ) :=
 adLand (z.massPair X Y) z.area
private lemma plotStepMass {Γ:Type*} {N:Probe} {e:N->Transfer.Prog.Env Γ}
  (he:Plot e) (a:Γ->Type) (B:N->NSA.Obj.{0}) {x:∀ i,B i} (hx:Plot x) :
  Plot (λi=>Transfer.Prog.push Γ a (B i) (e i) (x i)) :=
 Transfer.Prog.plot_push Γ a (A:=B) he hx
private lemma plotPickMass {Γ:Type*} {N:Probe} (C:N -> Context Γ)
  (he:Plot (λi=>(C i).e)) (f:Γ->ℝ) :
  Plot (λi=>(show Image (C i) (fixed ℝ) from ⟨λ _=>ℝ,constV⟩).pick f):=by
 exact Transfer.Prog.plot_read Γ (λ _=>ℝ) f he
private lemma plot_landAxis {N:Probe} {p:N->HPrime} {I:N->NSA.Obj}
  (hp:Plot p) (hI:Plot I) :
  Plot (λi=>((z.landAxis (p i) (I i)).e:Transfer.Prog.Env MassAxis)):=by
 have u₁:=Transfer.Prog.plot_push _ (λ _=>Nat.Primes) (A:=λ _=>fixed Nat.Primes)
  (legal_auto (adLand start z.k).e N) hp
 have u₂:=Transfer.Prog.plot_push _ (λ _=>ℕ) (A:=λ _=>fixed ℕ) u₁ (legal_auto z.n N)
 have u₃:=Transfer.Prog.plot_push _ (λ _=>ℝ) (A:=λ _=>fixed ℝ) u₂ (legal_auto z.bar N)
 have u₄:=Transfer.Prog.plot_push _ (λt=>(p:Nat.Primes)->Atlas t.1.1.1.2 p t.1.2 t.2)
  (A:=λ _=>z.atlases) u₃ (legal_auto z.maps N)
 exact Transfer.Prog.plot_push _ (λ _=>Type) (A:=λ _=>fixed Type) u₄ hI
set_option maxHeartbeats 780000 in
set_option maxRecDepth 4096 in
private lemma plot_landPair {N:Probe} {p:N->HPrime} {I:N->NSA.Obj}
  {X Y:∀ i,z.Land (p i) (I i)}
  (hp:Plot p) (hI:Plot I) (hX:Plot X) (hY:Plot Y) :
  Plot (λi=>(z.massPair (X i) (Y i)).e):=by
 have u₅:=z.plot_landAxis (N:=N) (p:=p) (I:=I) hp hI
 have u₆:=plotStepMass (Γ:=MassAxis) (N:=N) (e:=λi=>((z.landAxis (p i) (I i)).e:Transfer.Prog.Env MassAxis)) u₅
  MassLand (λi=>z.parcel (p i) (I i)) hX
 have u₇:=plotStepMass u₆ (λt=>MassLand t.1)
  (λi=>z.parcel (p i) (I i)) hY
 exact u₇
set_option maxHeartbeats 780000 in
set_option maxRecDepth 4096 in
private lemma plot_volRead {N:Probe} {p:N->HPrime} {I:N->NSA.Obj}
  {X Y:∀ i,z.Land (p i) (I i)}
  (hp:Plot p) (hI:Plot I) (hX:Plot X) (hY:Plot Y) :
  Plot (λi=>z.volReadMass (X i) (Y i)):=by
 have u₇:=z.plot_landPair (N:=N) (p:=p) (I:=I) (X:=X) (Y:=Y) hp hI hX hY
 have u₈:=plotStepMass (Γ:=MassPair) (N:=N)
  (e:=λi=>(z.massPair (X i) (Y i)).e) u₇
  (λ _=>ℝ) (λ _=>fixed ℝ) (legal_auto z.area N)
 let E:=λi=>z.massSpace (X i) (Y i)
 have h:=plotPickMass E u₈ (λt=>(t.1.1.1.1.2 t.1.1.1.1.1.1.1.2).measure.eval
  (λc=>Atlas.len t.1.1.2 t.1.2 c/c.cell.b/t.2))
 exact h
private lemma legal_volRead:Legal (@volReadMass _ z):=by
 exact λ _=>plot_fun λ _ _ p hp=>plot_fun λ _ t I hI =>
  plot_fun λ _ u X hX=>plot_fun λN v Y hY =>
   z.plot_volRead (((hp.reindex t).reindex u).reindex v) ((hI.reindex u).reindex v)
    (hX.reindex v) hY
lemma legal_vol:Legal (@vol _ z):=by
 have e : @vol _ z = @volReadMass _ z:=by
  funext p I X Y
  exact z.volRead_eq X Y
 rw [e]
 exact z.legal_volRead
variable [fin:HFinite I]
set_option maxHeartbeats 456000 in
set_option maxRecDepth 4096 in
lemma density_ordinary {fld:StationField} {p:Nat.Primes} {n:ℕ} {bar:ℝ}
  (A:Atlas fld p n bar) (I L:Type) [Finite I] (c:A.Chip) :
  Atlas.len (A.sea I) (A.earth I) c/c.cell.b /
   ((Module.finrank ℚ fld.K:ℝ)*Nat.card L*n*n) =
   ((Nat.card I:ℝ)/Nat.card L)*((A.k:ℝ)/n) *
    (((8*c.beat:ℕ):ℝ)*c.P.μ/c.cell.b/n):=by
 rw [Atlas.len,Atlas.sea,Atlas.earth,c.P.len_lanes,c.P.length_crate]
 norm_num [Atlas.Chip.D,Atlas.k,ell]
 have hd:(Module.finrank ℚ fld.K:ℝ)≠0:=by exact_mod_cast Module.finrank_pos.ne'
 field_simp
set_option maxHeartbeats 478000 in
set_option maxRecDepth 4096 in
lemma density_all (c:z.Cell p) :
  z.density (I:=I) z.sea z.earth c =
   z.multiple I*z.runs (z.countMaster p)*c.height (z.rhythm 8 c):=by
 have fi:=fin.out
 (revert fi;refine (askMass (adLand (adLand (z.landAxis p I) z.L) c) _).use ?_;intro t fin)
 letI:Finite t.1.1.2:=fin
 exact density_ordinary (t.1.1.1.2 t.1.1.1.1.1.1.2) t.1.1.2 t.1.2 t.2
omit [HFinite I] in
set_option maxHeartbeats 456000 in
set_option maxRecDepth 4096 in
lemma vol_constant (hp:z.Has p) {X Y:z.Land p I} {a:(fixed ℝ)}
  (ma:z.G.Mod a) (e:∀ c,(AlmostEq z.G.v (z.density X Y c) a)) :
  (AlmostEq z.G.v (z.vol X Y) (p.log*a)):=by
 let:=z.mod_cloud hp
 unfold vol
 have h:(AlmostEq z.G.v (heval (z.cloud p) (z.density X Y)) (heval (z.cloud p) (λ _=>a))) :=
  eval_aeqNative (s:=z.G.v) (f:=z.density X Y) (g:=λ _=>a)
   (z.cloud p) (z.G.mod_mass (z.cloud p)) (z.native_density X Y) (native_const a) (λc _=>e c)
 rw [heval_const] at h
 exact h.trans ((z.mass_cloud hp).mul_right ma)
set_option maxHeartbeats 456000 in
set_option maxRecDepth 4096 in
lemma vol_all (hp:z.Has p) (mi:z.G.Mod (z.multiple I)) :
  (AlmostEq z.G.v (z.vol (I:=I) (p:=p) z.sea z.earth) ((2*z.bar)*(z.multiple I*z.wideMaster))):=by
 rw [show (2*z.bar)*(z.multiple I*z.wideMaster) =
  p.log*(z.multiple I*(z.wideMaster/p.log)*(2*z.bar)) by
   have:=p.log_pos.ne';field_simp]
 have mb:=z.gaps.2.2.2.1.mono z.rG.le
 have md:z.G.Mod (z.wideMaster/p.log):=by
  apply B35.fareUndo p.log_bounds.1
  rw [div_mul_cancel₀ _ p.log_pos.ne']
  exact mb.pow 2
 have mc:=(B35.twoMod z.G).mul mb
 refine z.vol_constant hp ((mi.mul md).mul mc) λc => ?_
 rw [density_all]
 have e:=z.beats_full p c
 have u:=((z.run_master p).2).mul_left mi
 exact u.mul e (u.symm.grow (mi.mul md)) (e.symm.grow mc)
end Params
end OAI.NumberTheory.RankCircuits.Square
end
end
end
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square
open NSA Growth
open NumberField WPrism
open NumberField
variable {K:Type} [Field K] [NumberField K] {p:Nat.Primes}
 {v:FinEmb K p} {J:ℤ} (P:WPrism v J)
namespace Cabin
variable {P} (X:Cabin P)
variable {ι α:Type} [Fintype ι]
open Classical SignalLab
variable (f:α->Gal(K/ℚ)->K) (l:ι->α) (k:ι->ℤ)
variable {f l k}
variable {A B:Matrix ι ι ℤ} {h:ℕ}
variable (uh:UniversalOrder A B l k h)
include uh
set_option maxHeartbeats 456000 in
set_option maxRecDepth 4096 in
lemma order_here (r:P.F) (ξ:α->P.Fˣ)
  (d:∀ a,r ∣ (ξ a:P.F) - 1) (i j:ι) :
  r^h ∣ (A.map (Int.castRingHom P.F) *
   Matrix.diagonal (λs=>((ξ (l s)^k s:P.Fˣ):P.F)) *
   B.map (Int.castRingHom P.F)) i j:=by
 have u:=uh P.F (Ideal.span {r}) ξ (λa=>Ideal.mem_span_singleton.mpr (d a)) i j
 rw [Ideal.span_singleton_pow,Ideal.mem_span_singleton] at u
 rwa [Subsingleton.elim (Fintype.ofFinite ι) (inferInstance:Fintype ι)] at u
variable [PrismAPI] (t:∀ a,TensorUnit p (f a))
include t
set_option maxHeartbeats 456000 in
set_option maxRecDepth 4096 in
lemma boost (W:Matrix ι ι P.F)
  (w:∀ i j,P.Represents X.j X.m (W i j) (λσ=>whirl f l k σ i j)) (i j:ι) :
  P.ι (P.X X.j^min h X.m) ∣
   (A.map (Int.castRingHom P.F) *
    (X.outer f l k*(W*B.map (Int.castRingHom P.F)))) i j:=by
 rw [← P.atX_zero, <- map_zero (P.atX _)]
 apply P.combine_B;intro σ;rw [map_zero]
 have e:(P.atX (P.B X.j (min h X.m) σ)).mapMatrix W =
   (P.atX (P.B X.j (min h X.m) σ)).mapMatrix (P.float (whirl f l k σ)):=by
  ext a b
  exact P.atX_mono (pow_dvd_pow _ (min_le_right h X.m)) (w a b σ)
 obtain ⟨ξ,d,m⟩:=X.outer_ratio l k t σ
 change (P.atX (P.B X.j (min h X.m) σ)).mapMatrix
  (A.map (Int.castRingHom P.F)*(X.outer f l k*(W*B.map (Int.castRingHom P.F)))) i j=_
 rw [map_mul,map_mul,map_mul,e,
  <- map_mul,← map_mul,← map_mul,← mul_assoc (X.outer f l k),m,
  RingHom.mapMatrix_apply,Matrix.map_apply,P.atX_zero,WPrism.B,map_pow,← mul_assoc]
 exact (pow_dvd_pow _ (min_le_left h X.m)).trans (order_here uh _ ξ d i j)
def spring (q:ℕ):=P.I (P.X X.j^min X.m (max q 1))
set_option maxHeartbeats 456000 in
set_option maxRecDepth 4096 in
lemma boost_ghost (q:ℕ) {r} (w:X.Letter r (whirl f l k)) :
  lanes ι (X.spring q)<=(lanes ι (X.spring (q+h))).comap
   ((penNib (P.float (A.map (Int.castRingHom K)))).comp
    ((X.trimNib f l k).comp
     (r.comp (penNib (P.float (B.map (Int.castRingHom K))))))):=by
 have e (M:Matrix ι ι ℤ):P.float (M.map (Int.castRingHom K)) =
   M.map (Int.castRingHom P.F):=by ext;simp [float]
 obtain ⟨W,rfl,w⟩:=w
 rw [trimNib,e,e,← penNib_mul,← penNib_mul,← penNib_mul,penNib_le]
 intro i j;apply scale_le.mpr
 intro x hx
 rw [spring,mem_I,P.atX_zero] at hx ⊢
 refine dvd_trans ?_ (mul_dvd_mul (X.boost uh t W w i j) hx)
 rw [← map_mul,← pow_add]
 exact map_dvd _ (pow_dvd_pow _ (by omega))
end Cabin
end OAI.NumberTheory.RankCircuits.Square
open OAI.NumberTheory.RankCircuits.NSA
open OAI.NumberTheory.RankCircuits.NSA.Pin21
section
open OAI.NumberTheory.RankCircuits.Growth
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square
open NSA Growth
open NumberField WPrism
section
variable {k₀:StationField} {p:Nat.Primes} {n:ℕ} {b:ℝ}
namespace Atlas
variable (A:Atlas k₀ p n b)
variable {A}
def Link {I} (X Y:A.Land I):=∀ c,Linked (X c) (Y c)
def volume {I} (X Y:A.Land I) (r:ℝ) :=
 A.measure.eval λc=>Atlas.len X Y c/c.cell.b/r
lemma volume_add {I} (X Z Y:A.Land I) (r:ℝ)
  (link:Atlas.Link X Z) (h:X<=Y) (k:Y<=Z) :
  Atlas.volume X Y r+Atlas.volume Y Z r=Atlas.volume X Z r:=by
 unfold volume
 rw [← FMeasure.eval_add]
 congr 1
 funext c
 unfold len
 rw [← add_div, <- add_div,c.P.len_add (link c).1 (h c) (k c)]
lemma volume_inf {I} (X Y:A.Land I) (r:ℝ) :
  Atlas.volume (X⊓Y) Y r=Atlas.volume X Y r:=by
 unfold volume
 congr 1
 funext c
 have h:Atlas.len (X⊓Y) Y c=Atlas.len X Y c :=
  congrArg (λn:ℕ=>Real.log n*c.P.factor) (rix_inf (X c) (Y c))
 rw [h]
lemma volume_sup {I} (X Y:A.Land I) (r:ℝ) :
  Atlas.volume X (X⊔Y) r=Atlas.volume X Y r:=by
 unfold volume
 congr 1
 funext c
 have h:Atlas.len X (X⊔Y) c=Atlas.len X Y c :=
  congrArg (λn:ℕ=>Real.log n*c.P.factor) (rix_sup (X c) (Y c))
 rw [h]
lemma volume_zero {I} (X Y:A.Land I) (r:ℝ) (h:Y<=X) :
  Atlas.volume X Y r=0:=by
 unfold volume
 have e:(λc=>Atlas.len X Y c/c.cell.b/r)=λ _=>(0:ℝ):=by
  funext c
  rw [Atlas.len,c.P.len_zero (h c),zero_div,zero_div]
 rw [e,FMeasure.eval_const,mul_zero]
end Atlas
end
namespace Params
variable [PrismAPI] (z:Params) {p:HPrime}
variable {I:NSA.Obj.{0}}
variable {X Y Z:z.Land p I}
def Link (X Y:z.Land p I):Prop:=(by refine (pred (adLand (adLand (z.landAxis p I) X) Y) ?_);exact (λρ=>Atlas.Link ρ.1.2 ρ.2))
lemma vol_nonneg (X Y:z.Land p I):0<=z.vol X Y:=by
 unfold vol
 rw [← heval_zero (z.cloud p)]
 exact eval_monoNative (f:=λ _=>0) (g:=z.density X Y) _ (native_const 0) (z.native_density X Y)
  (z.density_nonneg X Y)
namespace LandLift
section
variable {Γ:Type*} (C:Context Γ) (A:Γ->Type) [∀ t,Lattice (A t)]
 (f:∀ t,A t->A t->ℝ->ℝ) (r:fixed ℝ) (l:∀ t,A t->A t->Prop)
private def readVol (X Y:Carrier C A):fixed ℝ :=
 (by refine (imLand (adLand (adLand (adLand C X) Y) r) _).pick ?_
     exact λt=>f t.1.1.1 t.1.1.2 t.1.2 t.2)
private def readLink (X Y:Carrier C A):Prop :=
 (by refine (pred (adLand (adLand C X) Y) ?_)
     exact λt=>l t.1.1 t.1.2 t.2)
private lemma readVol_add (h:∀ t x z y a,l t x z->x<=y->y<=z →
  f t x y a+f t y z a=f t x z a) (X Z Y:Carrier C A) :
  readLink C A l X Z->X<=Y->Y<=Z →
  readVol C A f r X Y+readVol C A f r Y Z=readVol C A f r X Z:=by
 refine (askLand (adLand (adLand (adLand (adLand C X) Z) Y) r) _).use ?_
 intro t
 exact h t.1.1.1.1 t.1.1.1.2 t.1.1.2 t.1.2 t.2
private lemma readVol_inf (h:∀ t x y a,f t (x⊓y) y a=f t x y a) (X Y:Carrier C A) :
  readVol C A f r (X⊓Y) Y=readVol C A f r X Y:=by
 refine (askLand (adLand (adLand (adLand C X) Y) r) _).use ?_
 intro t
 exact h t.1.1.1 t.1.1.2 t.1.2 t.2
private lemma readVol_sup (h:∀ t x y a,f t x (x⊔y) a=f t x y a) (X Y:Carrier C A) :
  readVol C A f r X (X⊔Y)=readVol C A f r X Y:=by
 refine (askLand (adLand (adLand (adLand C X) Y) r) _).use ?_
 intro t
 exact h t.1.1.1 t.1.1.2 t.1.2 t.2
private lemma readVol_zero (h:∀ t x y a,y<=x->f t x y a=0) (X Y:Carrier C A) :
  Y<=X -> readVol C A f r X Y=0:=by
 refine (askLand (adLand (adLand (adLand C X) Y) r) _).use ?_
 intro t
 exact h t.1.1.1 t.1.1.2 t.1.2 t.2
end
end LandLift
private abbrev InkAxis:Type 1 :=
 (_:(ρ:(_:(_:(_:(_:Unit)×StationField)×Nat.Primes)×ℕ)×ℝ) ×
  ((p:Nat.Primes)->Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2))×Type
private abbrev InkLand (t:InkAxis):=(t.1.2 t.1.1.1.1.2).Land t.2
private def inkF (t:InkAxis) (X Y:InkLand t):=Atlas.volume X Y
private def inkL (t:InkAxis) (X Y:InkLand t):=Atlas.Link X Y
def inkVol (X Y:z.Land p I):fixed ℝ :=
 (by refine (imLand (adLand (adLand (adLand (z.landAxis p I) X) Y) z.area) _).pick ?_
     exact λt=>Atlas.volume t.1.1.2 t.1.2 t.2)
set_option maxHeartbeats 415000 in
set_option maxRecDepth 4096 in
lemma inkVol_eq (X Y:z.Land p I):z.vol X Y=z.inkVol X Y:=by
 refine (askMass (adLand (adLand (adLand (z.landAxis p I) X) Y) z.area) _).use ?_
 intro t
 rfl
lemma vol_add (link:z.Link X Z) (h:X<=Y) (k:Y<=Z) :
  z.vol X Y+z.vol Y Z=z.vol X Z:=by
 rw [z.inkVol_eq,z.inkVol_eq,z.inkVol_eq]
 exact LandLift.readVol_add (z.landAxis p I) InkLand inkF z.area inkL
  (λ _=>Atlas.volume_add) X Z Y link h k
lemma vol_inf (X Y:z.Land p I):z.vol (X⊓Y) Y=z.vol X Y:=by
 rw [z.inkVol_eq,z.inkVol_eq]
 exact LandLift.readVol_inf (z.landAxis p I) InkLand inkF z.area
  (λ _=>Atlas.volume_inf) X Y
lemma vol_sup (X Y:z.Land p I):z.vol X (X⊔Y)=z.vol X Y:=by
 rw [z.inkVol_eq,z.inkVol_eq]
 exact LandLift.readVol_sup (z.landAxis p I) InkLand inkF z.area
  (λ _=>Atlas.volume_sup) X Y
lemma vol_zero (h:Y<=X):z.vol X Y=0:=by
 rw [z.inkVol_eq]
 exact LandLift.readVol_zero (z.landAxis p I) InkLand inkF z.area
  (λ _=>Atlas.volume_zero) X Y h
variable {z}
variable [fin:HFinite I]
lemma link_ground (h:z.sea<=X) (l:X<=Y) (k:Y<=X⊔z.earth):z.Link X Y:=by
 (have fin₀:=fin.out;revert fin₀ h l k;refine (askMass (adLand (adLand (z.landAxis p I) X) Y) _).use ?_;rintro ⟨⟨⟨⟨⟨⟨⟨⟨_,cap2⟩,p⟩,cap4⟩,cap5⟩,cap6⟩,I⟩,X⟩,Y⟩ h l k fin);let:=fin
 intro c
 refine linked_of_le (l c) (rix_ne_zero ?_ le_rfl (k c))
 change rix (X c) (X c⊔_)≠0
 rw [rix_sup]
 exact rix_ne_zero ((c.P.crate_link ..).lanes I).1 (h c) le_rfl
lemma link_rect:z.Link (p:=p) (I:=I) z.sea z.earth :=
 link_ground le_rfl Land.sea_earth le_sup_right
omit [HFinite I] in
lemma vol_trim (l:X<=Y) (k:Y<=X⊔z.earth) :
  z.vol (X⊓z.earth) (Y⊓z.earth)=z.vol X Y:=by
 rw [← inf_of_le_left l,inf_assoc,z.vol_inf, <- z.vol_sup X,inf_of_le_left l,
  inf_comm Y _, <- sup_inf_assoc_of_le _ l,inf_of_le_right k]
end Params
end OAI.NumberTheory.RankCircuits.Square
end
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square
open NSA Growth
open NumberField WPrism
section
variable {k₀:StationField} {p:Nat.Primes} {n:ℕ} {b:ℝ}
namespace Atlas
variable (A:Atlas k₀ p n b)
def Rod (I J:Type):=∀ c:A.Chip,c.Vec I →ₗ[c.P.T] c.Vec J
variable {A} {I J K:Type}
namespace Rod
variable (r s:A.Rod I J)
def hit {c:A.Chip} (x:c.Vec I):c.Vec J:=r c x
def pull (Y:A.Land J):A.Land I:=λc=>(Y c).comap (r c)
def send (X:A.Land I):A.Land J:=λc=>(X c).map (r c)
def comp (t:A.Rod J K) (u:A.Rod I J):A.Rod I K :=
 λc=>(t c).comp (u c)
def id:A.Rod I I:=λ _ => .id
def zero:A.Rod I J:=λ _=>0
def add (r s:A.Rod I J):A.Rod I J:=λc=>r c+s c
def sub (r s:A.Rod I J):A.Rod I J:=λc=>r c - s c
private lemma volume_rod {I J} (r:A.Rod I J) (X:A.Land I) (Y:A.Land J) (a:ℝ) :
  Atlas.volume (Atlas.Rod.pull r Y) X a=Atlas.volume Y (Atlas.Rod.send r X) a:=by
 unfold Atlas.volume
 congr 1
 funext c
 have e:Atlas.len (Atlas.Rod.pull r Y) X c=Atlas.len Y (Atlas.Rod.send r X) c :=
  congrArg (λn:ℕ=>Real.log n*c.P.factor) (rix_comap (r c) (X c) (Y c))
 rw [e]
end Rod
def time (d:A.Chip->ℕ):A.Rod I I :=
 λc=>c.P.U^d c•LinearMap.id
end Atlas
end
namespace Params
variable [PrismAPI] (z:Params) {p:HPrime}
variable {I J K:NSA.Obj.{0}}
private abbrev RodSingleAxis:Type 1 :=
 (_:(ρ:(_:(_:(_:(_:Unit)×StationField)×Nat.Primes)×ℕ)×ℝ) ×
  ((p:Nat.Primes)->Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2))×Type
abbrev RodAxis:Type 1 :=
 (_:(_:(ρ:(_:(_:(_:(_:Unit)×StationField)×Nat.Primes)×ℕ)×ℝ) ×
  ((p:Nat.Primes)->Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2))×Type)×Type
abbrev rodAxis (p:HPrime) (I J:NSA.Obj.{0}):Context RodAxis :=
 adLand (z.landAxis p I) J
def rods (p:HPrime) (I J:NSA.Obj.{0}):NSA.Obj.{0} :=
 (by refine (obj (z.rodAxis p I J) ?_);exact (λρ=>Atlas.Rod (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2 ρ.2))
abbrev Rod p I J:=(z.rods p I J).El
abbrev Pen p:=z.Rod p z.L z.L
variable {c:z.Cell p}
def time (d:z.Pulse p):z.Rod p I I:=(by refine (imLand (adLand (z.landAxis p I) d) _).pick ?_;exact (λρ=>Atlas.time ρ.2))
namespace Rod
variable {z} (r:z.Rod p I J) {X:z.Land p I} {Y:z.Land p J}
def hit (x:z.vec c I):z.vec c J:=(by refine (imLand (adLand (adLand (adLand (z.rodAxis p I J) r) c) x) _).pick ?_;exact (λρ=>Atlas.Rod.hit ρ.1.1.2 ρ.2))
def pull (Y:z.Land p J):z.Land p I:=(by refine (imLand (adLand (adLand (z.rodAxis p I J) r) Y) _).pick ?_;exact (λρ=>Atlas.Rod.pull ρ.1.2 ρ.2))
def send (X:z.Land p I):z.Land p J:=(by refine (imLand (adLand (adLand (z.rodAxis p I J) r) X) _).pick ?_;exact (λρ=>Atlas.Rod.send ρ.1.2 ρ.2))
def comp (t:z.Rod p J K) (r:z.Rod p I J):z.Rod p I K:=(by refine (imLand (adLand (adLand (adLand (z.rodAxis p I J) K) t) r) _).pick ?_;exact (λρ=>Atlas.Rod.comp ρ.1.2 ρ.2))
def id:z.Rod p I I:=(by refine (imLand (z.landAxis p I) _).pick ?_;exact (λρ=>Atlas.Rod.id))
instance:Zero (z.Rod p I J):=⟨(by refine (imLand (z.rodAxis p I J) _).pick ?_;exact (λρ=>Atlas.Rod.zero))⟩
instance:Add (z.Rod p I J):=⟨λa b=>(by refine (imLand (adLand (adLand (z.rodAxis p I J) a) b) _).pick ?_;exact (λρ=>Atlas.Rod.add ρ.1.2 ρ.2))⟩
instance:Sub (z.Rod p I J):=⟨λa b=>(by refine (imLand (adLand (adLand (z.rodAxis p I J) a) b) _).pick ?_;exact (λρ=>Atlas.Rod.sub ρ.1.2 ρ.2))⟩
section
abbrev InkHub :=
 (ρ:(_:(_:(_:(_:Unit)×StationField)×Nat.Primes)×ℕ)×ℝ) ×
  ((p:Nat.Primes)->Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)
abbrev InkChart (t:InkHub):=t.2 t.1.1.1.2
abbrev InkCell (t:InkHub):=(InkChart t).Chip
variable {Γ:Type*} {D:Context Γ} {g:Γ->InkHub} {i j l:Γ->Type}
 {R S:∀ t,(InkChart (g t)).Rod (i t) (j t)}
 {T:∀ t,(InkChart (g t)).Rod (j t) (l t)} {k:∀ t,InkCell (g t)}
 {u v:∀ t,(k t).Vec (i t)}
 {r s:z.Rod p I J} {x y:z.vec c I} {a:z.Rod p J K}
lemma inkValHit (hg:Model D (z.landSpace p).e g)
   (hi:Val D I (a:=λt=>Type) i)
   (hj:Val D J (a:=λt=>Type) j)
   (hr:Val D r (a:=λt=>(InkChart (g t)).Rod (i t) (j t)) R)
   (hc:Val D c (a:=λt=>InkCell (g t)) k)
   (hx:Val D x (a:=λt=>(k t).Vec (i t)) u)
   : Val D (r.hit x) (a:=λt=>(k t).Vec (j t)) (λt=>(R t (k t)) (u t)):=by
 apply dataD
 · apply pushV
   · apply pushV
     · apply pushV
       · apply pushV
         · apply pushV
           · exact hg
           · exact hi
         · exact hj
       · exact hr
     · exact hc
   · exact hx
 all_goals rfl
lemma inkValSub (hg:Model D (z.landSpace p).e g)
   (hi:Val D I (a:=λt=>Type) i)
   (hc:Val D c (a:=λt=>InkCell (g t)) k)
   (hx:Val D x (a:=λt=>(k t).Vec (i t)) u)
   (hy:Val D y (a:=λt=>(k t).Vec (i t)) v)
   : Val D (x-y) (a:=λt=>(k t).Vec (i t)) (λt=>u t - v t):=by
 apply dataD
 · apply pushV
   · apply pushV
     · apply pushV
       · apply pushV
         · exact hg
         · exact hi
       · exact hc
     · exact hx
   · exact hy
 all_goals rfl
lemma inkValAdd (hg:Model D (z.landSpace p).e g)
   (hi:Val D I (a:=λt=>Type) i)
   (hc:Val D c (a:=λt=>InkCell (g t)) k)
   (hx:Val D x (a:=λt=>(k t).Vec (i t)) u)
   (hy:Val D y (a:=λt=>(k t).Vec (i t)) v)
   : Val D (x+y) (a:=λt=>(k t).Vec (i t)) (λt=>u t+v t):=by
 apply dataD
 · apply pushV
   · apply pushV
     · apply pushV
       · apply pushV
         · exact hg
         · exact hi
       · exact hc
     · exact hx
   · exact hy
 all_goals rfl
lemma inkValZero (hg:Model D (z.landSpace p).e g)
   (hi:Val D I (a:=λt=>Type) i)
   (hc:Val D c (a:=λt=>InkCell (g t)) k)
   : Val D (0:z.vec c I) (a:=λt=>(k t).Vec (i t)) (λ _=>0):=by
 apply dataD
 · apply pushV
   · apply pushV
     · exact hg
     · exact hi
   · exact hc
 all_goals rfl
lemma inkValAddR (hg:Model D (z.landSpace p).e g)
   (hi:Val D I (a:=λt=>Type) i)
   (hj:Val D J (a:=λt=>Type) j)
   (hr:Val D r (a:=λt=>(InkChart (g t)).Rod (i t) (j t)) R)
   (hs:Val D s (a:=λt=>(InkChart (g t)).Rod (i t) (j t)) S)
   : Val D (r+s) (a:=λt=>(InkChart (g t)).Rod (i t) (j t)) (λt=>Atlas.Rod.add (R t) (S t)):=by
 apply dataD
 · apply pushV
   · apply pushV
     · apply pushV
       · apply pushV
         · exact hg
         · exact hi
       · exact hj
     · exact hr
   · exact hs
 all_goals rfl
lemma inkValSubR (hg:Model D (z.landSpace p).e g)
   (hi:Val D I (a:=λt=>Type) i)
   (hj:Val D J (a:=λt=>Type) j)
   (hr:Val D r (a:=λt=>(InkChart (g t)).Rod (i t) (j t)) R)
   (hs:Val D s (a:=λt=>(InkChart (g t)).Rod (i t) (j t)) S)
   : Val D (r-s) (a:=λt=>(InkChart (g t)).Rod (i t) (j t)) (λt=>Atlas.Rod.sub (R t) (S t)):=by
 apply dataD
 · apply pushV
   · apply pushV
     · apply pushV
       · apply pushV
         · exact hg
         · exact hi
       · exact hj
     · exact hr
   · exact hs
 all_goals rfl
lemma inkValZeroR (hg:Model D (z.landSpace p).e g)
   (hi:Val D I (a:=λt=>Type) i)
   (hj:Val D J (a:=λt=>Type) j)
   : Val D (0:z.Rod p I J) (a:=λt=>(InkChart (g t)).Rod (i t) (j t)) (λ _=>Atlas.Rod.zero):=by
 apply dataD
 · apply pushV
   · apply pushV
     · exact hg
     · exact hi
   · exact hj
 all_goals rfl
lemma inkValId (hg:Model D (z.landSpace p).e g)
   (hi:Val D I (a:=λt=>Type) i)
   : Val D (id:z.Rod p I I) (a:=λt=>(InkChart (g t)).Rod (i t) (i t)) (λ _=>Atlas.Rod.id):=by
 apply dataD
 · apply pushV
   · exact hg
   · exact hi
 all_goals rfl
lemma inkValComp (hg:Model D (z.landSpace p).e g)
   (hi:Val D I (a:=λt=>Type) i)
   (hj:Val D J (a:=λt=>Type) j)
   (hl:Val D K (a:=λt=>Type) l)
   (ha:Val D a (a:=λt=>(InkChart (g t)).Rod (j t) (l t)) T)
   (hr:Val D r (a:=λt=>(InkChart (g t)).Rod (i t) (j t)) R)
   : Val D (a.comp r) (a:=λt=>(InkChart (g t)).Rod (i t) (l t)) (λt=>Atlas.Rod.comp (T t) (R t)):=by
 apply dataD
 · apply pushV
   · apply pushV
     · apply pushV
       · apply pushV
         · apply pushV
           · exact hg
           · exact hi
         · exact hj
       · exact hl
     · exact ha
   · exact hr
 all_goals rfl
end
section
open Transfer Transfer.Prog
lemma inkPropD {Γ:Type*} {Δ:Type*} {D:Context Γ} {p:Δ->Prop} {e:Env Δ}
 {s:Γ->Δ} {q:Γ->Prop} (h:Model D e s) (eq:(λt=>p (s t))=q) :
 Pin21.Rel D (readProp Δ p e) q:=eq ▸ propV h
lemma inkTypeD {Γ:Type*} {Δ:Type*} {D:Context Γ} {A:Δ->Type} {e:Env Δ}
 {s:Γ->Δ} {q:Γ->Type} (h:Model D e s) (eq:(λt=>A (s t))=q) :
 Val D (readType Δ A e) (a:=λ _=>Type) q:=eq ▸ typeV h
variable {Γ:Type*} {D:Context Γ} {g:Γ->InkHub} {i j:Γ->Type}
 {R:∀ t,(InkChart (g t)).Rod (i t) (j t)} {k:∀ t,InkCell (g t)}
 {F H:∀ t,(InkChart (g t)).Land (i t)} {G:∀ t,(InkChart (g t)).Land (j t)}
 {u:∀ t,(k t).Vec (i t)} {ww:∀ t,(k t).Vec (j t)} {b:Γ->ℝ}
 {r:z.Rod p I J} {x:z.vec c I} {w:z.vec c J}
 {X Z:z.Land p I} {Y:z.Land p J}
lemma inkValPull (hg:Model D (z.landSpace p).e g)
   (hi:Val D I (a:=λt=>Type) i)
   (hj:Val D J (a:=λt=>Type) j)
   (hr:Val D r (a:=λt=>(InkChart (g t)).Rod (i t) (j t)) R)
   (hY:Val D Y (a:=λt=>(InkChart (g t)).Land (j t)) G)
   : Val D (r.pull Y) (a:=λt=>(InkChart (g t)).Land (i t)) (λt=>Atlas.Rod.pull (R t) (G t)):=by
 apply dataD
 · apply pushV
   · apply pushV
     · apply pushV
       · apply pushV
         · exact hg
         · exact hi
       · exact hj
     · exact hr
   · exact hY
 all_goals rfl
lemma inkValSend (hg:Model D (z.landSpace p).e g)
   (hi:Val D I (a:=λt=>Type) i)
   (hj:Val D J (a:=λt=>Type) j)
   (hr:Val D r (a:=λt=>(InkChart (g t)).Rod (i t) (j t)) R)
   (hX:Val D X (a:=λt=>(InkChart (g t)).Land (i t)) F)
   : Val D (r.send X) (a:=λt=>(InkChart (g t)).Land (j t)) (λt=>Atlas.Rod.send (R t) (F t)):=by
 apply dataD
 · apply pushV
   · apply pushV
     · apply pushV
       · apply pushV
         · exact hg
         · exact hi
       · exact hj
     · exact hr
   · exact hX
 all_goals rfl
private lemma inkValMeasure (hg:Model D (z.landSpace p).e g)
   (hi:Val D I (a:=λt=>Type) i)
   (hX:Val D X (a:=λt=>(InkChart (g t)).Land (i t)) F)
   (hZ:Val D Z (a:=λt=>(InkChart (g t)).Land (i t)) H)
   (ha:Val D z.area (a:=λt=>ℝ) b)
   : Val D (z.inkVol X Z) (a:=λt=>ℝ) (λt=>Atlas.volume (F t) (H t) (b t)):=by
 apply dataD
 · apply pushV
   · apply pushV
     · apply pushV
       · apply pushV
         · exact hg
         · exact hi
       · exact hX
     · exact hZ
   · exact ha
 all_goals rfl
lemma inkHolds (hg:Model D (z.landSpace p).e g)
   (hi:Val D I (a:=λt=>Type) i)
   (hc:Val D c (a:=λt=>InkCell (g t)) k)
   (hX:Val D X (a:=λt=>(InkChart (g t)).Land (i t)) F)
   (hx:Val D x (a:=λt=>(k t).Vec (i t)) u)
   : Pin21.Rel D (Land.Holds X x) (λt=>Atlas.landHas (F t) (u t)):=by
 apply inkPropD
 · apply pushV
   · apply pushV
     · apply pushV
       · apply pushV
         · exact hg
         · exact hi
       · exact hc
     · exact hX
   · exact hx
 all_goals rfl
lemma inkVecTy (hg:Model D (z.landSpace p).e g)
   (hi:Val D I (a:=λt=>Type) i)
   (hc:Val D c (a:=λt=>InkCell (g t)) k)
   : Val D (z.vec c I) (a:=λ _=>Type) (λt=>(k t).Vec (i t)):=by
 apply inkTypeD
 · apply pushV
   · apply pushV
     · exact hg
     · exact hi
   · exact hc
 all_goals rfl
lemma inkLE (hg:Model D (z.landSpace p).e g)
   (hi:Val D I (a:=λt=>Type) i)
   (hX:Val D X (a:=λt=>(InkChart (g t)).Land (i t)) F)
   (hZ:Val D Z (a:=λt=>(InkChart (g t)).Land (i t)) H)
   : Pin21.Rel D (X<=Z) (λt=>F t<=H t):=by
 apply inkPropD
 · apply pushV
   · apply pushV
     · apply pushV
       · exact hg
       · exact hi
     · exact hX
   · exact hZ
 all_goals rfl
variable {d:z.Pulse p} {d₀:∀ t,InkCell (g t)->ℕ}
lemma inkValTime (hg:Model D (z.landSpace p).e g)
   (hi:Val D I (a:=λt=>Type) i)
   (hd:Val D d (a:=λt=>InkCell (g t)->ℕ) d₀)
   : Val D (z.time (I:=I) d) (a:=λt=>(InkChart (g t)).Rod (i t) (i t)) (λt=>Atlas.time (d₀ t)):=by
 apply dataD
 · apply pushV
   · apply pushV
     · exact hg
     · exact hi
   · exact hd
 all_goals rfl
lemma inkSent (hg:Model D (z.landSpace p).e g)
  (hi:Val D I (a:=λt=>Type) i)
  (hj:Val D J (a:=λt=>Type) j)
  (hr:Val D r (a:=λt=>(InkChart (g t)).Rod (i t) (j t)) R)
  (hc:Val D c (a:=λt=>InkCell (g t)) k)
  (hX:Val D X (a:=λt=>(InkChart (g t)).Land (i t)) F)
  (hw:Val D w (a:=λt=>(k t).Vec (j t)) ww)
  : Pin21.Rel D (∃ x,Land.Holds X x/\r.hit x=w)
   (λt=>∃ v,Atlas.landHas (F t) v/\R t (k t) v=ww t):=by
 refine someV (q:=λt=>Atlas.landHas (F t.1) t.2/\R t.1 (k t.1) t.2=ww t.1)
  (inkVecTy hg hi hc) ?_
 intro x
 have g₁:=modelStepLand (x:=x) (h:=inkVecTy hg hi hc) hg
 have m:=inkHolds g₁ (prev hi) (prev hc) (prev hX) here
 have n:=inkValHit g₁ (prev hi) (prev hj) (prev hr) (prev hc) here
 exact andV m (eqV n (prev hw))
end
section
variable (s:z.Rod p I J) (x y:z.vec c I)
private abbrev RodArghitzeroStep2 (t:RodAxis):=(t.1.1.2 t.1.1.1.1.1.2).Rod t.1.2 t.2
private abbrev RodArghitzeroStep3 (t:(Sigma RodArghitzeroStep2)):=(t.1.1.1.2 t.1.1.1.1.1.1.2).Chip
private abbrev RodArghitzero:=(Sigma RodArghitzeroStep3)
private abbrev ctxRodArghitzero (I:NSA.Obj.{0}) (J:NSA.Obj.{0}) (r:z.Rod p I J) (c:z.Cell p):Context RodArghitzero :=
 (adLand (adLand (z.rodAxis p I J) r) c)
@[simp] lemma hit_zero:r.hit (0:z.vec c I)=0:=by
 let D:=ctxRodArghitzero I J r c
 have hg:Model D (z.landSpace p).e (λt=>t.1.1.1.1) :=
  modelStepLand (modelStepLand (modelStepLand (modelStepLand (selfModelLand))))
 have hi:Val D I (a:=λt=>Type) (λt=>t.1.1.1.2):=prev (here2)
 have hj:Val D J (a:=λt=>Type) (λt=>t.1.1.2):=here2
 have hr:Val D r (a:=λt=>(InkChart t.1.1.1.1).Rod t.1.1.1.2 t.1.1.2) (λt=>t.1.2):=here1
 have hc:Val D c (a:=λt=>InkCell t.1.1.1.1) (λt=>t.2):=here
 have h₁:=inkValHit hg hi hj hr hc (inkValZero hg hi hc)
 have h₂:=inkValZero hg hj hc
 exact Claim.use (C:=D) ⟨_,eqV h₁ h₂⟩ (λt=>map_zero (t.1.2 t.2))
private abbrev RodArghitsubStep2 (t:RodAxis):=(t.1.1.2 t.1.1.1.1.1.2).Rod t.1.2 t.2
private abbrev RodArghitsubStep3 (t:(Sigma RodArghitsubStep2)):=(t.1.1.1.2 t.1.1.1.1.1.1.2).Chip
private abbrev RodArghitsubStep4 (t:(Sigma RodArghitsubStep3)):=t.2.Vec t.1.1.1.2
private abbrev RodArghitsubStep5 (t:(Sigma RodArghitsubStep4)):=t.1.2.Vec t.1.1.1.1.2
private abbrev RodArghitsub:=(Sigma RodArghitsubStep5)
private abbrev ctxRodArghitsub (I:NSA.Obj.{0}) (J:NSA.Obj.{0}) (r:z.Rod p I J) (c:z.Cell p) (x:z.vec c I) (y:z.vec c I):Context RodArghitsub :=
 (adLand (adLand (adLand (adLand (z.rodAxis p I J) r) c) x) y)
@[simp] lemma hit_sub:r.hit (x-y)=r.hit x - r.hit y:=by
 let D:=ctxRodArghitsub I J r c x y
 have hg:Model D (z.landSpace p).e (λt=>t.1.1.1.1.1.1) :=
  modelStepLand (modelStepLand (modelStepLand (modelStepLand (modelStepLand (modelStepLand (selfModelLand))))))
 have hi:Val D I (a:=λt=>Type) (λt=>t.1.1.1.1.1.2):=prev (prev (prev (here2)))
 have hj:Val D J (a:=λt=>Type) (λt=>t.1.1.1.1.2):=prev (prev (here2))
 have hr:Val D r (a:=λt=>(InkChart t.1.1.1.1.1.1).Rod t.1.1.1.1.1.2 t.1.1.1.1.2) (λt=>t.1.1.1.2):=prev (here2)
 have hc:Val D c (a:=λt=>InkCell t.1.1.1.1.1.1) (λt=>t.1.1.2):=here2
 have hx:Val D x (a:=λt=>t.1.1.2.Vec t.1.1.1.1.1.2) (λt=>t.1.2):=here1
 have hy:Val D y (a:=λt=>t.1.1.2.Vec t.1.1.1.1.1.2) (λt=>t.2):=here
 have h₁:=inkValHit hg hi hj hr hc (inkValSub hg hi hc hx hy)
 have h₂:=inkValSub hg hj hc (inkValHit hg hi hj hr hc hx) (inkValHit hg hi hj hr hc hy)
 exact Claim.use (C:=D) ⟨_,eqV h₁ h₂⟩ (λt=>map_sub (t.1.1.1.2 t.1.1.2) t.1.2 t.2)
private abbrev RodArgcomphitStep2 (t:RodAxis):=Type
private abbrev RodArgcomphitStep3 (t:(Sigma RodArgcomphitStep2)):=(t.1.1.1.2 t.1.1.1.1.1.1.2).Rod t.1.2 t.2
private abbrev RodArgcomphitStep4 (t:(Sigma RodArgcomphitStep3)):=(t.1.1.1.1.2 t.1.1.1.1.1.1.1.2).Rod t.1.1.1.2 t.1.1.2
private abbrev RodArgcomphitStep5 (t:(Sigma RodArgcomphitStep4)):=(t.1.1.1.1.1.2 t.1.1.1.1.1.1.1.1.2).Chip
private abbrev RodArgcomphitStep6 (t:(Sigma RodArgcomphitStep5)):=t.2.Vec t.1.1.1.1.1.2
private abbrev RodArgcomphit:=(Sigma RodArgcomphitStep6)
private abbrev ctxRodArgcomphit (I:NSA.Obj.{0}) (J:NSA.Obj.{0}) (K:NSA.Obj.{0}) (t:z.Rod p J K) (r:z.Rod p I J) (c:z.Cell p) (x:z.vec c I):Context RodArgcomphit :=
 (adLand (adLand (adLand (adLand (adLand (z.rodAxis p I J) K) t) r) c) x)
@[simp] lemma comp_hit (t:z.Rod p J K):(t.comp r).hit x=t.hit (r.hit x):=by
 let D:=ctxRodArgcomphit I J K t r c x
 have hg:Model D (z.landSpace p).e (λt=>t.1.1.1.1.1.1.1) :=
  modelStepLand (modelStepLand (modelStepLand (modelStepLand (modelStepLand (modelStepLand (modelStepLand (selfModelLand)))))))
 have hi:Val D I (a:=λt=>Type) (λt=>t.1.1.1.1.1.1.2):=prev (prev (prev (prev (here2))))
 have hj:Val D J (a:=λt=>Type) (λt=>t.1.1.1.1.1.2):=prev (prev (prev (here2)))
 have hl:Val D K (a:=λt=>Type) (λt=>t.1.1.1.1.2):=prev (prev (here2))
 have ha:Val D t (a:=λt=>(InkChart t.1.1.1.1.1.1.1).Rod t.1.1.1.1.1.2 t.1.1.1.1.2) (λt=>t.1.1.1.2):=prev (here2)
 have hr:Val D r (a:=λt=>(InkChart t.1.1.1.1.1.1.1).Rod t.1.1.1.1.1.1.2 t.1.1.1.1.1.2) (λt=>t.1.1.2):=here2
 have hc:Val D c (a:=λt=>InkCell t.1.1.1.1.1.1.1) (λt=>t.1.2):=here1
 have hx:Val D x (a:=λt=>t.1.2.Vec t.1.1.1.1.1.1.2) (λt=>t.2):=here
 have h₁:=inkValHit hg hi hl (inkValComp hg hi hj hl ha hr) hc hx
 have h₂:=inkValHit hg hj hl ha hc (inkValHit hg hi hj hr hc hx)
 exact Claim.use (C:=D) ⟨_,eqV h₁ h₂⟩ (λt=>rfl)
private abbrev RodArgidhitStep1 (t:RodSingleAxis):=(t.1.2 t.1.1.1.1.2).Chip
private abbrev RodArgidhitStep2 (t:(Sigma RodArgidhitStep1)):=t.2.Vec t.1.2
private abbrev RodArgidhit:=(Sigma RodArgidhitStep2)
private abbrev ctxRodArgidhit (I:NSA.Obj.{0}) (c:z.Cell p) (x:z.vec c I):Context RodArgidhit :=
 (adLand (adLand (z.landAxis p I) c) x)
@[simp] lemma id_hit:id.hit x=x:=by
 let D:=ctxRodArgidhit I c x
 have hg:Model D (z.landSpace p).e (λt=>t.1.1.1) :=
  modelStepLand (modelStepLand (modelStepLand (selfModelLand)))
 have hi:Val D I (a:=λt=>Type) (λt=>t.1.1.2):=here2
 have hc:Val D c (a:=λt=>InkCell t.1.1.1) (λt=>t.1.2):=here1
 have hx:Val D x (a:=λt=>t.1.2.Vec t.1.1.2) (λt=>t.2):=here
 have h₁:=inkValHit hg hi hi (inkValId hg hi) hc hx
 have h₂:=hx
 exact Claim.use (C:=D) ⟨_,eqV h₁ h₂⟩ (λt=>rfl)
private abbrev RodArgzerohitStep2 (t:RodAxis):=(t.1.1.2 t.1.1.1.1.1.2).Chip
private abbrev RodArgzerohitStep3 (t:(Sigma RodArgzerohitStep2)):=t.2.Vec t.1.1.2
private abbrev RodArgzerohit:=(Sigma RodArgzerohitStep3)
private abbrev ctxRodArgzerohit (I:NSA.Obj.{0}) (J:NSA.Obj.{0}) (c:z.Cell p) (x:z.vec c I):Context RodArgzerohit :=
 (adLand (adLand (z.rodAxis p I J) c) x)
@[simp] lemma zero_hit:(0:z.Rod p I J).hit x=0:=by
 let D:=ctxRodArgzerohit I J c x
 have hg:Model D (z.landSpace p).e (λt=>t.1.1.1.1) :=
  modelStepLand (modelStepLand (modelStepLand (modelStepLand (selfModelLand))))
 have hi:Val D I (a:=λt=>Type) (λt=>t.1.1.1.2):=prev (here2)
 have hj:Val D J (a:=λt=>Type) (λt=>t.1.1.2):=here2
 have hc:Val D c (a:=λt=>InkCell t.1.1.1.1) (λt=>t.1.2):=here1
 have hx:Val D x (a:=λt=>t.1.2.Vec t.1.1.1.2) (λt=>t.2):=here
 have h₁:=inkValHit hg hi hj (inkValZeroR hg hi hj) hc hx
 have h₂:=inkValZero hg hj hc
 exact Claim.use (C:=D) ⟨_,eqV h₁ h₂⟩ (λt=>rfl)
private abbrev RodArgaddhitStep2 (t:RodAxis):=(t.1.1.2 t.1.1.1.1.1.2).Rod t.1.2 t.2
private abbrev RodArgaddhitStep3 (t:(Sigma RodArgaddhitStep2)):=(t.1.1.1.2 t.1.1.1.1.1.1.2).Rod t.1.1.2 t.1.2
private abbrev RodArgaddhitStep4 (t:(Sigma RodArgaddhitStep3)):=(t.1.1.1.1.2 t.1.1.1.1.1.1.1.2).Chip
private abbrev RodArgaddhitStep5 (t:(Sigma RodArgaddhitStep4)):=t.2.Vec t.1.1.1.1.2
private abbrev RodArgaddhit:=(Sigma RodArgaddhitStep5)
private abbrev ctxRodArgaddhit (I:NSA.Obj.{0}) (J:NSA.Obj.{0}) (r:z.Rod p I J) (s:z.Rod p I J) (c:z.Cell p) (x:z.vec c I):Context RodArgaddhit :=
 (adLand (adLand (adLand (adLand (z.rodAxis p I J) r) s) c) x)
@[simp] lemma add_hit:(r+s).hit x=r.hit x+s.hit x:=by
 let D:=ctxRodArgaddhit I J r s c x
 have hg:Model D (z.landSpace p).e (λt=>t.1.1.1.1.1.1) :=
  modelStepLand (modelStepLand (modelStepLand (modelStepLand (modelStepLand (modelStepLand (selfModelLand))))))
 have hi:Val D I (a:=λt=>Type) (λt=>t.1.1.1.1.1.2):=prev (prev (prev (here2)))
 have hj:Val D J (a:=λt=>Type) (λt=>t.1.1.1.1.2):=prev (prev (here2))
 have hr:Val D r (a:=λt=>(InkChart t.1.1.1.1.1.1).Rod t.1.1.1.1.1.2 t.1.1.1.1.2) (λt=>t.1.1.1.2):=prev (here2)
 have hs:Val D s (a:=λt=>(InkChart t.1.1.1.1.1.1).Rod t.1.1.1.1.1.2 t.1.1.1.1.2) (λt=>t.1.1.2):=here2
 have hc:Val D c (a:=λt=>InkCell t.1.1.1.1.1.1) (λt=>t.1.2):=here1
 have hx:Val D x (a:=λt=>t.1.2.Vec t.1.1.1.1.1.2) (λt=>t.2):=here
 have h₁:=inkValHit hg hi hj (inkValAddR hg hi hj hr hs) hc hx
 have h₂:=inkValAdd hg hj hc (inkValHit hg hi hj hr hc hx) (inkValHit hg hi hj hs hc hx)
 exact Claim.use (C:=D) ⟨_,eqV h₁ h₂⟩ (λt=>rfl)
private abbrev RodArgsubhitStep2 (t:RodAxis):=(t.1.1.2 t.1.1.1.1.1.2).Rod t.1.2 t.2
private abbrev RodArgsubhitStep3 (t:(Sigma RodArgsubhitStep2)):=(t.1.1.1.2 t.1.1.1.1.1.1.2).Rod t.1.1.2 t.1.2
private abbrev RodArgsubhitStep4 (t:(Sigma RodArgsubhitStep3)):=(t.1.1.1.1.2 t.1.1.1.1.1.1.1.2).Chip
private abbrev RodArgsubhitStep5 (t:(Sigma RodArgsubhitStep4)):=t.2.Vec t.1.1.1.1.2
private abbrev RodArgsubhit:=(Sigma RodArgsubhitStep5)
private abbrev ctxRodArgsubhit (I:NSA.Obj.{0}) (J:NSA.Obj.{0}) (r:z.Rod p I J) (s:z.Rod p I J) (c:z.Cell p) (x:z.vec c I):Context RodArgsubhit :=
 (adLand (adLand (adLand (adLand (z.rodAxis p I J) r) s) c) x)
@[simp] lemma sub_hit:(r-s).hit x=r.hit x - s.hit x:=by
 let D:=ctxRodArgsubhit I J r s c x
 have hg:Model D (z.landSpace p).e (λt=>t.1.1.1.1.1.1) :=
  modelStepLand (modelStepLand (modelStepLand (modelStepLand (modelStepLand (modelStepLand (selfModelLand))))))
 have hi:Val D I (a:=λt=>Type) (λt=>t.1.1.1.1.1.2):=prev (prev (prev (here2)))
 have hj:Val D J (a:=λt=>Type) (λt=>t.1.1.1.1.2):=prev (prev (here2))
 have hr:Val D r (a:=λt=>(InkChart t.1.1.1.1.1.1).Rod t.1.1.1.1.1.2 t.1.1.1.1.2) (λt=>t.1.1.1.2):=prev (here2)
 have hs:Val D s (a:=λt=>(InkChart t.1.1.1.1.1.1).Rod t.1.1.1.1.1.2 t.1.1.1.1.2) (λt=>t.1.1.2):=here2
 have hc:Val D c (a:=λt=>InkCell t.1.1.1.1.1.1) (λt=>t.1.2):=here1
 have hx:Val D x (a:=λt=>t.1.2.Vec t.1.1.1.1.1.2) (λt=>t.2):=here
 have h₁:=inkValHit hg hi hj (inkValSubR hg hi hj hr hs) hc hx
 have h₂:=inkValSub hg hj hc (inkValHit hg hi hj hr hc hx) (inkValHit hg hi hj hs hc hx)
 exact Claim.use (C:=D) ⟨_,eqV h₁ h₂⟩ (λt=>rfl)
end
private abbrev RodCasevolStep2 (t:RodAxis):=(t.1.1.2 t.1.1.1.1.1.2).Rod t.1.2 t.2
private abbrev RodCasevolStep3 (t:(Sigma RodCasevolStep2)):=(t.1.1.1.2 t.1.1.1.1.1.1.2).Land t.1.1.2
private abbrev RodCasevolStep4 (t:(Sigma RodCasevolStep3)):=(t.1.1.1.1.2 t.1.1.1.1.1.1.1.2).Land t.1.1.2
private abbrev RodCasevolStep5 (t:(Sigma RodCasevolStep4)):=ℝ
private abbrev RodCasevol:=(Sigma RodCasevolStep5)
lemma vol (X:z.Land p I) (Y:z.Land p J) :
  z.vol (r.pull Y) X=z.vol Y (r.send X):=by
 let D:Context RodCasevol:=(adLand (adLand (adLand (adLand (z.rodAxis p I J) r) X) Y) z.area)
 have hg:Model D (z.landSpace p).e (λt=>t.1.1.1.1.1.1) :=
  modelStepLand (modelStepLand (modelStepLand (modelStepLand (modelStepLand (modelStepLand (selfModelLand))))))
 have hi:Val D I (a:=λt=>Type) (λt=>t.1.1.1.1.1.2):=prev (prev (prev (here2)))
 have hj:Val D J (a:=λt=>Type) (λt=>t.1.1.1.1.2):=prev (prev (here2))
 have hr:Val D r (a:=λt=>(InkChart t.1.1.1.1.1.1).Rod t.1.1.1.1.1.2 t.1.1.1.1.2) (λt=>t.1.1.1.2):=prev (here2)
 have hX:Val D X (a:=λt=>(InkChart t.1.1.1.1.1.1).Land t.1.1.1.1.1.2) (λt=>t.1.1.2):=here2
 have hY:Val D Y (a:=λt=>(InkChart t.1.1.1.1.1.1).Land t.1.1.1.1.2) (λt=>t.1.2):=here1
 have harea:Val D z.area (a:=λt=>ℝ) (λt=>t.2):=here
 have h₁:=inkValMeasure hg hi (inkValPull hg hi hj hr hY) hX harea
 have h₂:=inkValMeasure hg hj hY (inkValSend hg hi hj hr hX) harea
 rw [z.inkVol_eq,z.inkVol_eq]
 exact Claim.use (C:=D) ⟨_,eqV h₁ h₂⟩ (λt=>Atlas.Rod.volume_rod _ _ _ _)
private abbrev RodCaseholdspullStep2 (t:RodAxis):=(t.1.1.2 t.1.1.1.1.1.2).Rod t.1.2 t.2
private abbrev RodCaseholdspullStep3 (t:(Sigma RodCaseholdspullStep2)):=(t.1.1.1.2 t.1.1.1.1.1.1.2).Chip
private abbrev RodCaseholdspullStep4 (t:(Sigma RodCaseholdspullStep3)):=(t.1.1.1.1.2 t.1.1.1.1.1.1.1.2).Land t.1.1.2
private abbrev RodCaseholdspullStep5 (t:(Sigma RodCaseholdspullStep4)):=t.1.2.Vec t.1.1.1.1.2
private abbrev RodCaseholdspull:=(Sigma RodCaseholdspullStep5)
@[simp] lemma holds_pull {x:z.vec c I}:(OAI.NumberTheory.RankCircuits.Square.Params.Land.Holds (r.pull Y) x)↔(OAI.NumberTheory.RankCircuits.Square.Params.Land.Holds Y (r.hit x)):=by
 let D:Context RodCaseholdspull:=(adLand (adLand (adLand (adLand (z.rodAxis p I J) r) c) Y) x)
 have hg:Model D (z.landSpace p).e (λt=>t.1.1.1.1.1.1) :=
  modelStepLand (modelStepLand (modelStepLand (modelStepLand (modelStepLand (modelStepLand (selfModelLand))))))
 have hi:Val D I (a:=λt=>Type) (λt=>t.1.1.1.1.1.2):=prev (prev (prev (here2)))
 have hj:Val D J (a:=λt=>Type) (λt=>t.1.1.1.1.2):=prev (prev (here2))
 have hr:Val D r (a:=λt=>(InkChart t.1.1.1.1.1.1).Rod t.1.1.1.1.1.2 t.1.1.1.1.2) (λt=>t.1.1.1.2):=prev (here2)
 have hc:Val D c (a:=λt=>InkCell t.1.1.1.1.1.1) (λt=>t.1.1.2):=here2
 have hY:Val D Y (a:=λt=>(InkChart t.1.1.1.1.1.1).Land t.1.1.1.1.2) (λt=>t.1.2):=here1
 have hx:Val D x (a:=λt=>t.1.1.2.Vec t.1.1.1.1.1.2) (λt=>t.2):=here
 have h₁:=inkHolds hg hi hc (inkValPull hg hi hj hr hY) hx
 have h₂:=inkHolds hg hj hc hY (inkValHit hg hi hj hr hc hx)
 exact Claim.use (C:=D) ⟨_,iffV h₁ h₂⟩ (λ _=>Iff.rfl)
private abbrev RodCaseholdssendStep2 (t:RodAxis):=(t.1.1.2 t.1.1.1.1.1.2).Rod t.1.2 t.2
private abbrev RodCaseholdssendStep3 (t:(Sigma RodCaseholdssendStep2)):=(t.1.1.1.2 t.1.1.1.1.1.1.2).Chip
private abbrev RodCaseholdssendStep4 (t:(Sigma RodCaseholdssendStep3)):=(t.1.1.1.1.2 t.1.1.1.1.1.1.1.2).Land t.1.1.1.2
private abbrev RodCaseholdssendStep5 (t:(Sigma RodCaseholdssendStep4)):=t.1.2.Vec t.1.1.1.2
private abbrev RodCaseholdssend:=(Sigma RodCaseholdssendStep5)
lemma holds_send {y:z.vec c J}:(OAI.NumberTheory.RankCircuits.Square.Params.Land.Holds (r.send X) y) ↔ ∃ x,(OAI.NumberTheory.RankCircuits.Square.Params.Land.Holds X x)/\r.hit x=y:=by
 let D:Context RodCaseholdssend:=(adLand (adLand (adLand (adLand (z.rodAxis p I J) r) c) X) y)
 have hg:Model D (z.landSpace p).e (λt=>t.1.1.1.1.1.1) :=
  modelStepLand (modelStepLand (modelStepLand (modelStepLand (modelStepLand (modelStepLand (selfModelLand))))))
 have hi:Val D I (a:=λt=>Type) (λt=>t.1.1.1.1.1.2):=prev (prev (prev (here2)))
 have hj:Val D J (a:=λt=>Type) (λt=>t.1.1.1.1.2):=prev (prev (here2))
 have hr:Val D r (a:=λt=>(InkChart t.1.1.1.1.1.1).Rod t.1.1.1.1.1.2 t.1.1.1.1.2) (λt=>t.1.1.1.2):=prev (here2)
 have hc:Val D c (a:=λt=>InkCell t.1.1.1.1.1.1) (λt=>t.1.1.2):=here2
 have hX:Val D X (a:=λt=>(InkChart t.1.1.1.1.1.1).Land t.1.1.1.1.1.2) (λt=>t.1.2):=here1
 have hw:Val D y (a:=λt=>t.1.1.2.Vec t.1.1.1.1.2) (λt=>t.2):=here
 have h₁:=inkHolds hg hj hc (inkValSend hg hi hj hr hX) hw
 have h₂:=inkSent hg hi hj hr hc hX hw
 exact Claim.use (C:=D) ⟨_,iffV h₁ h₂⟩ (λ _=>Iff.rfl)
def Sends (X:z.Land p I) (Y:z.Land p J) :=
 ∀ ⦃c:z.Cell p⦄ ⦃x:z.vec c I⦄, (OAI.NumberTheory.RankCircuits.Square.Params.Land.Holds X x)->(OAI.NumberTheory.RankCircuits.Square.Params.Land.Holds Y (r.hit x))
lemma pull_iff:X<=r.pull Y↔r.Sends X Y:=by simp [Land.le_iff,Sends]
lemma send_iff:r.send X<=Y↔r.Sends X Y:=by simp [Land.le_iff,Sends,holds_send]
lemma into (X):r.Sends X (r.send X):=r.send_iff.mp le_rfl
lemma from_pull (Y):r.Sends (r.pull Y) Y:=r.pull_iff.mp le_rfl
lemma adjoint:GaloisConnection r.send r.pull :=
 λ _ _=>r.send_iff.trans r.pull_iff.symm
lemma send_mono:Monotone r.send:=r.adjoint.monotone_l
lemma pull_mono:Monotone r.pull:=r.adjoint.monotone_u
lemma send_sup (X X'):r.send (X⊔X')=r.send X⊔r.send X':=r.adjoint.l_sup
variable {r}
lemma Sends.pull (h:r.Sends X Y):X<=r.pull Y:=r.pull_iff.mpr h
lemma Sends.send (h:r.Sends X Y):r.send X<=Y:=r.send_iff.mpr h
lemma Sends.to {Z} (h:r.Sends X Y) (l:Y<=Z):r.Sends X Z :=
 r.send_iff.mp (h.send.trans l)
lemma Sends.on {W} (h:r.Sends X Y) (l:W<=X):r.Sends W Y :=
 r.pull_iff.mp (l.trans h.pull)
end Rod
private abbrev RodTimedStep1 (t:RodSingleAxis):=(t.1.2 t.1.1.1.1.2).Land t.2
private abbrev RodTimedStep2 (t:(Sigma RodTimedStep1)):=(t.1.1.2 t.1.1.1.1.1.2).Chip->ℕ
private abbrev RodTimed:=(Sigma RodTimedStep2)
lemma time_sends (d:z.Pulse p) (X:z.Land p I):(z.time d).Sends X X:=by
 apply (Rod.send_iff (z.time d)).mp
 let D:Context RodTimed:=adLand (adLand (z.landAxis p I) X) d
 have hg:Model D (z.landSpace p).e (λt=>t.1.1.1) :=
  modelStepLand (modelStepLand (modelStepLand (selfModelLand)))
 have hi:Val D I (a:=λt=>Type) (λt=>t.1.1.2):=here2
 have hX:Val D X (a:=λt=>(Rod.InkChart t.1.1.1).Land t.1.1.2) (λt=>t.1.2):=here1
 have hd:Val D d (a:=λt=>Rod.InkCell t.1.1.1->ℕ) (λt=>t.2):=here
 have h₁:=Rod.inkValSend hg hi hi (Rod.inkValTime hg hi hd) hX
 refine Claim.use (C:=D) ⟨_,Rod.inkLE hg hi h₁ hX⟩ ?_
 intro t c
 exact Submodule.map_le_iff_le_comap.mpr (λ _ hx=>(t.1.2 c).smul_mem (c.P.U^t.2 c) hx)
end Params
namespace Atlas
variable {k₀:StationField} {p:Nat.Primes} {n:ℕ} {b:ℝ} {I:Type}
variable (A:Atlas k₀ p n b)
def fee (X Y:A.Land I) (v:FinEmb k₀.K p) :=
 ∑ i,(A.g.cell i).mu*len X Y ⟨v,i⟩
private lemma fee_total (X Y:A.Land I) (a:ℝ) :
  (∑ v,DeskTheory.wt k₀.K*A.fee X Y v)/a=Atlas.volume X Y a:=by
 unfold Atlas.volume
 rw [Atlas.measure_eval,Finset.sum_div]
 refine Finset.sum_congr rfl (λv _ => ?_)
 rw [Atlas.fee,mul_div_assoc,Finset.sum_div]
 congr 1
 refine Finset.sum_congr rfl (λi _ => ?_)
 rw [← mul_div_assoc,mul_comm (A.g.cell i).b,mul_assoc _ (A.g.cell i).b,
  mul_div_cancel₀ _ (A.g.cell i).pos'.ne']
def crates (j:ℕ) (I:Type):A.Land I :=
 λc=>lanes I (c.P.crate j c.D.d)
end Atlas
namespace Params
variable [PrismAPI] (z:Params) {p:HPrime}
abbrev soil (p):=z.Land p z.L
abbrev yarn (c:z.Cell p):=z.vec c z.L
abbrev Flag (p):=IPred (z.chip p)
section
variable {I:NSA.Obj.{0}}
open DeskTheory
abbrev costs (p:HPrime):=(Arr (z.k.fin p) (fixed ℝ))
def tab (a:z.costs p):(fixed ℝ) :=
 (by refine (imLand (adLand (adLand (adLand (adLand (adLand start z.k) p) a) z.L) z.n) _).pick ?_;exact (λρ=>(∑ v,wt ρ.1.1.1.1.2.K*ρ.1.1.2 v)/(Nat.cast (Module.finrank ℚ ρ.1.1.1.1.2.K)*Nat.cast (Nat.card ρ.1.2)*Nat.cast ρ.2*Nat.cast ρ.2)))
def crates (j:(fixed ℕ)):z.Land p I :=
 (by refine (imLand (adLand (adLand (z.landSpace p) j) I) _).pick ?_;exact (λρ=>Atlas.crates (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2 ρ.2))
lemma crates_master:z.crates (I:=I) (p:=p) (z.countMaster p)=z.sea:=by
 (refine (askMass (z.landAxis p I) _).use ?_;intro t);rfl
def req (X Y:z.Land p I):z.costs p :=
 (by refine (imLand (adLand (adLand (z.landAxis p I) X) Y) _).pick ?_;exact (λρ=>Atlas.fee (ρ.1.1.1.2 ρ.1.1.1.1.1.1.2) ρ.1.2 ρ.2))
set_option maxHeartbeats 428000 in
lemma total_req (X Y:z.Land p I):z.tab (z.req X Y)=z.vol X Y:=by
 rw [z.inkVol_eq]
 refine (askLand (adLand (adLand (adLand (z.landAxis p I) X) Y) z.L) _).use ?_
 intro t
 exact Atlas.fee_total (t.1.1.1.1.2 t.1.1.1.1.1.1.1.2) t.1.1.2 t.1.2 _
end
variable {z} {K L M N:z.soil p}
variable {c:z.Cell p}
variable {r s t:z.Pen p}
instance:One (z.Pen p):=⟨.id⟩
instance:Mul (z.Pen p):=⟨Rod.comp⟩
namespace Rod
section
variable {Γ:Type*} {D:Context Γ} {g:Γ->InkHub} {i:Γ->Type}
 {R S:∀ t,(InkChart (g t)).Rod (i t) (i t)}
set_option maxHeartbeats 575000 in
set_option maxRecDepth 4096 in
private lemma extClaim (hg:Model D (z.landSpace p).e g)
  (hi:Val D z.L (a:=λ _=>Type) i)
  (hr:Val D r (a:=λt=>(InkChart (g t)).Rod (i t) (i t)) R)
  (hs:Val D s (a:=λt=>(InkChart (g t)).Rod (i t) (i t)) S) :
  Pin21.Rel D (∀ (c:z.Cell p) (x:z.yarn c),r.hit x=s.hit x)
   (λt=>∀ (c:InkCell (g t)) (x:c.Vec (i t)),R t c x=S t c x):=by
 have hc:Val D (z.chip p) (a:=λ _=>Type) (λt=>InkCell (g t)):=by
  apply inkTypeD
  · exact hg
  rfl
 refine everyV (C:=D) (a:=λt=>InkCell (g t)) (p:=λc:z.Cell p =>
  ∀ x:z.yarn c,r.hit x=s.hit x)
  (q:=λt=>∀ x:t.2.Vec (i t.1),R t.1 t.2 x=S t.1 t.2 x) hc ?_
 intro c
 have gc:=modelStepLand (x:=c) (h:=hc) hg
 have tc:=inkVecTy gc (prev hi) here
 refine everyV (C:=Pin21.extend D c hc) (a:=λt=>t.2.Vec (i t.1))
  (p:=λx:z.yarn c=>r.hit x=s.hit x)
  (q:=λt=>R t.1.1 t.1.2 t.2=S t.1.1 t.1.2 t.2) tc ?_
 intro x
 have gx:=modelStepLand (x:=x) (h:=tc) gc
 exact eqV
  (inkValHit gx (prev (prev hi)) (prev (prev hi)) (prev (prev hr)) here1 here)
  (inkValHit gx (prev (prev hi)) (prev (prev hi)) (prev (prev hs)) here1 here)
private abbrev ExtData (t:InkHub) (i:Type):=(InkChart t).Rod i i
private abbrev ExtStep:=(t:(_:InkHub)×Type)×ExtData t.1 t.2
private abbrev ExtAxis:=(t:ExtStep)×ExtData t.1.1 t.1.2
end
lemma ext (h:∀ (c:z.Cell p) (x:z.yarn c),r.hit x=s.hit x):r=s:=by
 let D:Context ExtAxis:=adLand (adLand (z.landAxis p z.L) r) s
 have hg:Model D (z.landSpace p).e (λt=>t.1.1.1) :=
  modelStepLand (modelStepLand (modelStepLand selfModelLand))
 have hi:Val D z.L (a:=λ _=>Type) (λt=>t.1.1.2):=here2
 have hr:Val D r (a:=λt=>ExtData t.1.1.1 t.1.1.2) (λt=>t.1.2):=here1
 have hs:Val D s (a:=λt=>ExtData t.1.1.1 t.1.1.2) (λt=>t.2):=here
 have e:=impV (extClaim hg hi hr hs) (eqV hr hs)
 exact Claim.use (C:=D) ⟨_,e⟩ (λ _ w=>funext λc=>LinearMap.ext (w c)) h
@[simp] lemma one_hit (x:z.yarn c):(1:z.Pen p).hit x=x:=id_hit ..
@[simp] lemma mul_hit (r s:z.Pen p) (x:z.yarn c):(r*s).hit x=r.hit (s.hit x):=comp_hit ..
instance:Monoid (z.Pen p) where
 one_mul _:=ext (by simp)
 mul_one _:=ext (by simp)
 mul_assoc _ _ _:=ext (by simp)
lemma sends_one:(1:z.Pen p).Sends K L↔K<=L:=by simp [Sends,Land.le_iff]
lemma Sends.mul (h:r.Sends L M) (k:s.Sends K L):(r*s).Sends K M:=by
 intro _ _ m;rw [mul_hit];exact h (k m)
lemma Sends.add (h:r.Sends K L) (k:s.Sends K L):(r+s).Sends K L:=by
 intro _ _ m;rw [add_hit];exact (h m).add (k m)
lemma Sends.sub (h:r.Sends K L) (k:s.Sends K L):(r-s).Sends K L:=by
 intro _ _ m;rw [sub_hit];exact (h m).sub (k m)
lemma Sends.sup (h:r.Sends K M) (k:r.Sends L M):r.Sends (K⊔L) M :=
 r.pull_iff.mp (sup_le h.pull k.pull)
lemma Sends.inf (h:r.Sends K L) (k:r.Sends K M):r.Sends K (L⊓M) :=
 r.send_iff.mp (le_inf h.send k.send)
variable (r s)
lemma mul_pull (L):(r*s).pull L=s.pull (r.pull L):=by
 apply le_antisymm <;> simp [Land.le_iff]
lemma mul_send (L):(r*s).send L=r.send (s.send L):=by
 apply eq_of_forall_ge_iff;intro M
 rw [adjoint,adjoint,adjoint,mul_pull]
lemma one_send (L):(1:z.Pen p).send L=L :=
 eq_of_forall_ge_iff (λ _=>(send_iff _).trans sends_one)
lemma one_pull (L):(1:z.Pen p).pull L=L :=
 eq_of_forall_le_iff (λ _=>(pull_iff _).trans sends_one)
end Rod
end Params
section
variable {k₀:StationField} {p:Nat.Primes} {n:ℕ} {b:ℝ}
namespace Atlas
variable (A:Atlas k₀ p n b)
def Fog (x y:ℝ) (c:A.Chip):Prop :=
 ∃ j,x<rho p j*(A.g.cell c.i).a/\rho p j*(A.g.cell c.i).b<y
variable {A} {x y r s:ℝ} {c:A.Chip}
lemma Fog.mono (h:A.Fog x y c) (l:r<=x) (u:y <= s):A.Fog r s c :=
 let ⟨j,a,b⟩:=h
 ⟨j,l.trans_lt a,b.trans_le u⟩
lemma Fog.lt (h:A.Fog x y c):x<y :=
 let ⟨_,a,b⟩:=h
 a.trans ((mul_lt_mul_of_pos_left (A.g.cell _).lt (rho_pos ..)).trans b)
lemma Fog.shift (h:A.Fog x y c) (k:ℤ) :
  A.Fog (x*rho p k) (y*rho p k) c:=by
 obtain ⟨j,a,b⟩:=h
 refine ⟨k+j, ?_⟩
 rw [rho_add,mul_assoc,mul_assoc,mul_comm x,mul_comm y]
 exact ⟨mul_lt_mul_of_pos_left a (rho_pos ..),mul_lt_mul_of_pos_left b (rho_pos ..)⟩
lemma layer_at (I:Band) (j:ℤ) :
  A.g.At I c.i j ↔
  I.a<rho p j*(A.g.cell c.i).a/\rho p j*(A.g.cell c.i).b<I.b:=by
 rw [Mesh.At,Band.Inside,Mesh.layer,Band.a_scale _ (rho_pos ..),Band.b_scale _ (rho_pos ..)]
lemma fog_band (I:Band):A.Fog I.a I.b c↔c.i∈A.g.active I:=by
 simp only [Mesh.mem_active,layer_at,Fog]
lemma fog_prefix {I:Band} (sm:Slim p I) (h:c.i∈A.g.active I) :
  A.Fog I.a y c↔rho p (A.g.lap I c.i)*(A.g.cell c.i).b<y:=by
 refine ⟨?_,λu=>⟨_,(Mesh.lap_at h).left,u⟩⟩
 rcases le_total I.b y with l|l
 · exact λ _=>(Mesh.lap_at h).right.trans_le l
 rintro ⟨j,a,b⟩
 rwa [((layer_at I _).mpr ⟨a,b.trans_le l⟩).lap sm]
lemma fog_sep {I:Band} (sm:Slim p I) (h:A.Fog x I.b c) (l:I.a<=x) :
  ¬ A.Fog I.a x c:=by
 obtain ⟨j,a,b⟩:=h
 have k:=(layer_at I _).mpr ⟨l.trans_lt a,b⟩
 rw [fog_prefix sm k.active,k.lap sm]
 exact not_lt.mpr (a.trans (mul_lt_mul_of_pos_left (A.g.cell _).lt (rho_pos ..))).le
end Atlas
end
namespace Params
variable [PrismAPI] (z:Params) {p:HPrime}
def fog (x y:(fixed ℝ)):z.Flag p:=(by refine (imLand (adLand (adLand (z.landSpace p) x) y) _).pick ?_;exact (λρ=>Atlas.Fog (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2 ρ.2))
variable {c:z.Cell p} {x y r s:(fixed ℝ)}
lemma fog_lt:c∈z.fog x y->x<y:=by (refine (askMass (adLand (adLand (adLand (z.landSpace p) x) y) c) _).use ?_;rintro ⟨⟨⟨⟨⟨⟨⟨⟨_,fld⟩,p⟩,n⟩,bar⟩,maps⟩,x⟩,y⟩,c⟩;let a₀:=maps p);exact Atlas.Fog.lt
lemma fog_mono (l:r<=x) (u:y <= s):c∈z.fog x y->c∈z.fog r s:=by
 (revert l u;refine (askMass (adLand (adLand (adLand (adLand (adLand (z.landSpace p) r) x) y) s) c) _).use ?_;rintro ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_,fld⟩,p⟩,n⟩,bar⟩,maps⟩,r⟩,x⟩,y⟩,s⟩,c⟩ l u;let a₀:=maps p);exact λh=>Atlas.Fog.mono h l u
lemma fog_shift (x y) (k:(fixed ℤ)) :
  z.fog (x*p.num^k) (y*p.num^k)=z.fog (p:=p) x y:=by
 (refine (askMass (adLand (adLand (adLand (z.landSpace p) x) k) y) _).use ?_;rintro ⟨⟨⟨⟨⟨⟨⟨⟨_,fld⟩,p⟩,n⟩,bar⟩,maps⟩,x⟩,k⟩,y⟩;let a₀:=maps p)
 funext c;apply propext
 refine ⟨λh => ?_,λh=>h.shift k⟩
 change a₀.Fog (x*rho p k) (y*rho p k) c at h
 have e:rho p k*rho p (-k)=1:=by rw [← rho_add,add_neg_cancel,rho,zpow_zero]
 simpa only [mul_assoc,e,mul_one] using h.shift (-k)
lemma fog_sep (hx:0<x) (l:x<=y) (u:r<=x*p.num) :
  c∈z.fog y r->c∉z.fog x y:=by
 (revert hx l u;refine (askMass (adLand (adLand (adLand (adLand (z.landSpace p) x) y) r) c) _).use ?_;rintro ⟨⟨⟨⟨⟨⟨⟨⟨⟨_,fld⟩,p⟩,n⟩,bar⟩,maps⟩,x⟩,y⟩,r⟩,c⟩ hx l u;let a₀:=maps p)
 intro h
 exact Atlas.fog_sep (I:=⟨x,r,hx,l.trans_lt (Atlas.Fog.lt h)⟩)
  (by simpa [Slim,mul_comm] using u) h l
end Params
section
variable {k₀:StationField} {p:Nat.Primes} {n:ℕ} {b:ℝ}
namespace Atlas
variable (A:Atlas k₀ p n b)
abbrev Wind:=∀ c:A.Chip,c.P.Fˣ
variable {A} {I:Type}
namespace Wind
def mul (a b:A.Wind):A.Wind:=a*b
def one:A.Wind:=1
def inv (a:A.Wind):A.Wind:=a⁻¹
def pen (a:A.Wind):A.Rod I I :=
 λc=>(a c:c.P.F)•LinearMap.id
lemma comm (a:A.Wind) (r:A.Rod I I):Rod.comp (pen a) r=Rod.comp r (pen a):=by
 funext c;apply LinearMap.ext;intro x
 exact ((IsLocalization.linearMap_compatibleSMul (.powers c.P.pivot) _ _ _).map_smul
  (r c) (a c:c.P.F) x).symm
end Wind
end Atlas
end
namespace Params
variable [PrismAPI] (z:Params) {p:HPrime}
def winds (p:HPrime):NSA.Obj.{0}:=(by refine (obj (z.landSpace p) ?_);exact (λρ=>Atlas.Wind (ρ.2 ρ.1.1.1.2)))
abbrev Wind (p):=(z.winds p).El
variable {z}
namespace Wind
abbrev WindLift (t:Rod.InkHub):=(Rod.InkChart t).Wind
private noncomputable def windGroup {Γ:Type*} (C:Context Γ) (A:Γ->Type)
  [∀ t,CommGroup (A t)]:CommGroup (LandLift.Carrier C A):=by
 letI:One (LandLift.Carrier C A):=⟨(by refine (imLand C _).pick ?_;exact λ _=>1)⟩
 letI:Mul (LandLift.Carrier C A):=⟨λx y =>
  (by refine (imLand (adLand (adLand C x) y) _).pick ?_;exact λt=>t.1.2*t.2)⟩
 letI:Inv (LandLift.Carrier C A):=⟨λx =>
  (by refine (imLand (adLand C x) _).pick ?_;exact λt=>t.2⁻¹)⟩
 exact {
  mul_one:=by
   intro x
   refine (askLand (adLand C x) _).use ?_
   intro t
   exact mul_one t.2
  one_mul:=by
   intro x
   refine (askLand (adLand C x) _).use ?_
   intro t
   exact one_mul t.2
  mul_comm:=by
   intro x y
   refine (askLand (adLand (adLand C x) y) _).use ?_
   intro t
   exact mul_comm t.1.2 t.2
  mul_assoc:=by
   intro x y z
   refine (askLand (adLand (adLand (adLand C x) y) z) _).use ?_
   intro t
   exact mul_assoc t.1.1.2 t.1.2 t.2
  inv_mul_cancel:=by
   intro x
   refine (askLand (adLand C x) _).use ?_
   intro t
   exact inv_mul_cancel t.2 }
instance:CommGroup (z.Wind p):=windGroup (z.landSpace p) WindLift
def pen (a:z.Wind p):z.Pen p:=(by refine (imLand (adLand (z.landAxis p z.L) a) _).pick ?_;exact (λρ=>Atlas.Wind.pen ρ.2))
variable (a b:z.Wind p)
section
variable {Γ:Type*} {D:Context Γ} {g:Γ->Rod.InkHub} {i:Γ->Type}
 {A B:∀ t,WindLift (g t)}
 {a b:z.Wind p}
lemma inkPen (hg:Model D (z.landSpace p).e g)
   (hi:Val D z.L (a:=λ _=>Type) i)
   (ha:Val D a (a:=λt=>WindLift (g t)) A) :
   Val D a.pen (a:=λt=>(Rod.InkChart (g t)).Rod (i t) (i t))
     (λt=>Atlas.Wind.pen (A t)):=by
 apply dataD
 · apply pushV
   · apply pushV
     · exact hg
     · exact hi
   · exact ha
 all_goals rfl
lemma inkMul (hg:Model D (z.landSpace p).e g)
   (ha:Val D a (a:=λt=>WindLift (g t)) A)
   (hb:Val D b (a:=λt=>WindLift (g t)) B) :
   Val D (a*b) (a:=λt=>WindLift (g t)) (λt=>A t*B t):=by
 apply dataD
 · apply pushV
   · apply pushV
     · exact hg
     · exact ha
   · exact hb
 all_goals rfl
lemma inkOne (hg:Model D (z.landSpace p).e g) :
  Val D (1:z.Wind p) (a:=λt=>WindLift (g t)) (λ _=>1):=by
 apply dataD
 · exact hg
 all_goals rfl
private abbrev WindLine:=(t:(_:Rod.InkHub)×Type)×WindLift t.1
private abbrev WindPair:=(t:WindLine)×WindLift t.1.1
private abbrev WindRod:=(t:WindLine)×(Rod.InkChart t.1.1).Rod t.1.2 t.1.2
end
lemma pen_mul:(a*b).pen=a.pen*b.pen:=by
 let D:Context WindPair:=adLand (adLand (z.landAxis p z.L) a) b
 have hg:Model D (z.landSpace p).e (λt=>t.1.1.1) :=
  modelStepLand (modelStepLand (modelStepLand selfModelLand))
 have hi:Val D z.L (a:=λ _=>Type) (λt=>t.1.1.2):=here2
 have ha:Val D a (a:=λt=>WindLift t.1.1.1) (λt=>t.1.2):=here1
 have hb:Val D b (a:=λt=>WindLift t.1.1.1) (λt=>t.2):=here
 have h₁:=inkPen hg hi (inkMul hg ha hb)
 have h₂:=Rod.inkValComp hg hi hi hi (inkPen hg hi ha) (inkPen hg hi hb)
 refine Claim.use (C:=D) ⟨_,eqV h₁ h₂⟩ ?_
 intro t
 funext c
 apply LinearMap.ext
 intro x
 exact mul_smul (t.1.2 c:c.P.F) (t.2 c:c.P.F) x
lemma pen_one:(1:z.Wind p).pen=1:=by
 let D:Context ((_:Rod.InkHub)×Type):=z.landAxis p z.L
 have hg:Model D (z.landSpace p).e (λt=>t.1):=modelStepLand selfModelLand
 have hi:Val D z.L (a:=λ _=>Type) (λt=>t.2):=here
 refine Claim.use (C:=D) ⟨_,eqV (inkPen hg hi (inkOne hg)) (Rod.inkValId hg hi)⟩ ?_
 intro t
 funext c
 apply LinearMap.ext
 intro x
 exact one_smul c.P.F x
lemma comm (r:z.Pen p):a.pen*r=r*a.pen:=by
 let D:Context WindRod:=adLand (adLand (z.landAxis p z.L) a) r
 have hg:Model D (z.landSpace p).e (λt=>t.1.1.1) :=
  modelStepLand (modelStepLand (modelStepLand selfModelLand))
 have hi:Val D z.L (a:=λ _=>Type) (λt=>t.1.1.2):=here2
 have ha:Val D a (a:=λt=>WindLift t.1.1.1) (λt=>t.1.2):=here1
 have hr:Val D r (a:=λt=>(Rod.InkChart t.1.1.1).Rod t.1.1.2 t.1.1.2)
  (λt=>t.2):=here
 have h₁:=Rod.inkValComp hg hi hi hi (inkPen hg hi ha) hr
 have h₂:=Rod.inkValComp hg hi hi hi hr (inkPen hg hi ha)
 exact Claim.use (C:=D) ⟨_,eqV h₁ h₂⟩ (λ _=>Atlas.Wind.comm _ _)
end Wind
abbrev Wind.blow (a:z.Wind p) (K:z.soil p):=a.pen.send K
namespace Wind
variable (a b:z.Wind p) (K L:z.soil p) (r:z.Pen p)
lemma send (K):a.pen.send K=(OAI.NumberTheory.RankCircuits.Square.Params.Wind.blow a K):=rfl
lemma mul:(OAI.NumberTheory.RankCircuits.Square.Params.Wind.blow ((a*b)) K)=(OAI.NumberTheory.RankCircuits.Square.Params.Wind.blow a ((OAI.NumberTheory.RankCircuits.Square.Params.Wind.blow b K))):=by rw [blow,pen_mul,Rod.mul_send]
lemma one:(OAI.NumberTheory.RankCircuits.Square.Params.Wind.blow 1 K)=K:=by rw [blow,pen_one,Rod.one_send]
lemma inv:(OAI.NumberTheory.RankCircuits.Square.Params.Wind.blow (a⁻¹) ((OAI.NumberTheory.RankCircuits.Square.Params.Wind.blow a K)))=K:=by rw [← mul,inv_mul_cancel,one]
lemma inv':(OAI.NumberTheory.RankCircuits.Square.Params.Wind.blow a ((OAI.NumberTheory.RankCircuits.Square.Params.Wind.blow (a⁻¹) K)))=K:=by rw [← mul,mul_inv_cancel,one]
lemma mono:Monotone (blow a):=a.pen.send_mono
lemma le_iff:(OAI.NumberTheory.RankCircuits.Square.Params.Wind.blow a K)<=(OAI.NumberTheory.RankCircuits.Square.Params.Wind.blow a L)↔K<=L:=by
 exact ⟨λh=>by simpa [inv] using (a⁻¹).mono h,λh=>a.mono h⟩
lemma le_left:(OAI.NumberTheory.RankCircuits.Square.Params.Wind.blow a K)<=L↔K<=(OAI.NumberTheory.RankCircuits.Square.Params.Wind.blow (a⁻¹) L):=by rw [← a.le_iff K,a.inv']
lemma le_right:K<=(OAI.NumberTheory.RankCircuits.Square.Params.Wind.blow a L)↔(OAI.NumberTheory.RankCircuits.Square.Params.Wind.blow (a⁻¹) K)<=L:=by rw [← a.le_iff ((OAI.NumberTheory.RankCircuits.Square.Params.Wind.blow (a⁻¹) _)),a.inv']
lemma pull:a.pen.pull K=(OAI.NumberTheory.RankCircuits.Square.Params.Wind.blow (a⁻¹) K):=by
 apply eq_of_forall_le_iff;intro;rw [← le_left, <- send,Rod.adjoint]
lemma sup:(OAI.NumberTheory.RankCircuits.Square.Params.Wind.blow a ((K⊔L)))=(OAI.NumberTheory.RankCircuits.Square.Params.Wind.blow a K)⊔(OAI.NumberTheory.RankCircuits.Square.Params.Wind.blow a L):=a.pen.send_sup ..
lemma inf:(OAI.NumberTheory.RankCircuits.Square.Params.Wind.blow a ((K⊓L)))=(OAI.NumberTheory.RankCircuits.Square.Params.Wind.blow a K)⊓(OAI.NumberTheory.RankCircuits.Square.Params.Wind.blow a L):=by
 apply eq_of_forall_le_iff;intro;simp only [le_inf_iff,a.le_right]
lemma swap:(OAI.NumberTheory.RankCircuits.Square.Params.Wind.blow a ((OAI.NumberTheory.RankCircuits.Square.Params.Wind.blow b K)))=(OAI.NumberTheory.RankCircuits.Square.Params.Wind.blow b ((OAI.NumberTheory.RankCircuits.Square.Params.Wind.blow a K))):=by rw [← mul,mul_comm,mul]
lemma send_blow:r.send ((OAI.NumberTheory.RankCircuits.Square.Params.Wind.blow a K))=(OAI.NumberTheory.RankCircuits.Square.Params.Wind.blow a (r.send K)):=by
 rw [← send, <- Rod.mul_send, <- comm,Rod.mul_send]
lemma pull_blow:r.pull ((OAI.NumberTheory.RankCircuits.Square.Params.Wind.blow a K))=(OAI.NumberTheory.RankCircuits.Square.Params.Wind.blow a (r.pull K)):=by
 apply eq_of_forall_le_iff;intro;rw [← Rod.adjoint,le_right, <- send_blow,Rod.adjoint,
  <- le_right]
lemma sends:r.Sends ((OAI.NumberTheory.RankCircuits.Square.Params.Wind.blow a K)) ((OAI.NumberTheory.RankCircuits.Square.Params.Wind.blow a L))↔r.Sends K L:=by
 rw [← Rod.send_iff,send_blow,le_iff,Rod.send_iff]
lemma vol:z.vol ((OAI.NumberTheory.RankCircuits.Square.Params.Wind.blow a K)) ((OAI.NumberTheory.RankCircuits.Square.Params.Wind.blow a L))=z.vol K L:=by
 rw [← a.send L, <- Rod.vol,pull,inv]
end Wind
end Params
end OAI.NumberTheory.RankCircuits.Square
end
end
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA.Tiny OAI.NumberTheory.RankCircuits.NSA.ShelfModel OAI.NumberTheory.RankCircuits.NSA.Transfer OAI.NumberTheory.RankCircuits.NSA.Transfer.Prog
namespace OAI.NumberTheory.EllipticRank.Casting
open OAI.NumberTheory.RankCircuits Square NSA Growth ScaleSeq
inductive View
| mid
| high
deriving DecidableEq
abbrev View.level:View->Scale
  | .mid=>EjS 17
  | .high=>EjS 50
lemma castEj_lt {i j:ℕ} (h:i<j):EjS i<EjS j:=by
 intro e
 exact Ej_gap h (((EjS_cmp j).2.change e).change (EjS_cmp i).1)
lemma castEj_mod {j:ℕ}:Grow (Q 510000001) (EjS j).v 1 :=
 (EjS_cmp j).1.change (Grow.of_not_flip (Ej_trigger j).2.2)
lemma castEj_pos (j:ℕ):0<Ej j:=zero_lt_two.trans_le (Ej_two_le j)
lemma castEj_pow {i j:ℕ} (h:i<j) (m:ℕ):(Ej i)^m<=Ej j :=
 ((Ej_gap h).lt_of_mod ((Grow.selfBound _).powOne m) (castEj_pos j).le).le
lemma castEj_big {i:ℕ} (h:510000001 <= i) (j m:ℕ):(Ej j)^m<=Q i :=
 ((Ej_trigger j).2.2.lt_of_mod ((Grow.selfBound _).powOne m)
  (Q_pos 510000001).le).le.trans (Q_strictMono.monotone h)
lemma View.range (v):EjS 17<=View.level v/\View.level v<=EjS 50:=by
 have h:=(castEj_lt (show 17<50 by decide)).le
 cases v
 · exact ⟨le_rfl,h⟩
 · exact ⟨h,le_rfl⟩
namespace StageSize
abbrev U:=QS 200000000
abbrev R:=QS 300000000
abbrev H:=QS 400000000
abbrev floorG:=SlackS 600000000
abbrev ceilG:=EjS 54
abbrev rolls:=QN 500000000
lemma floor_le (j:ℕ):floorG<=EjS j:=by
 have s:=(Slack_growth 600000000).2.2.1
 rw [Slack_zero, <- Ej_zero] at s
 exact Scale.of_le.mpr (Scale.Mod.of_between (show (EjS j).Mod (Ej j) from (EjS_cmp j).2)
  (Slack_positive _).le (s.trans (Ej_trigger j).1))
lemma H_floor:H<floorG:=by
 have a:=Grow.of_not_flip (Q_gap (show 400000000<509999999 by decide))
 intro e
 exact Q_Slack_gap 600000000 ((((SlackS_cmp 600000000).2.change e).change (QS_cmp 400000000).1).change a)
lemma U_pos:⊥ < U:=by
 intro e
 have g:Grow (⊥ : Scale).v (Q 200000000) 1:=(QS_cmp _).2.change e
 rw [Scale.v_bot] at g
 exact (Q_large _).2 g
lemma ceil_mod {x:Scale} (hx:x<=ceilG):Grow (Q 700000000) x.v 1 :=
 (Scale.le_def.mp hx).change (castEj_mod.change
  (Grow.of_not_flip (Q_gap (show 510000001<700000000 by decide))))
lemma U_Slack (i:ℕ):Much U.v 1 (Slack i) :=
 (Q_Slack_gap i).shrink (((QS_cmp 200000000).1).change
  (Grow.of_not_flip (Q_gap (by decide:200000000<509999999))))
end StageSize
open StageSize
structure StageData where
 k:NF
 kit:k.kits
 K0:(fixed ℝ)
 n:(fixed ℕ)
 bar:(fixed ℝ)
 L:Obj.{0}
 primes:HFinset hPrimes
 q:HPrime
 [fin:HFinite L]
 [nonempty:Nonempty L]
instance rinstbd2e6cc7:rankInstanceType (@StageData.fin) := @StageData.fin
instance rinstf01c42df:rankInstanceType (@StageData.nonempty) := @StageData.nonempty
structure StageLimits (z:StageData):Prop where
 complex:(readProp ((_:PUnit.{1})×StationField) (λρ=>NumberField.IsTotallyComplex ρ.2.K) (push _ (λρ=>StationField) _ Prog.empty (z.1)))
 bound_K0:10^12<=z.K0/\(Grow 2 z.K0 1)
 bar:z.bar=R.v
 n:z.n=QN 1000000000
 lanes:(hcard z.L:(fixed ℝ))<=Cloud 640000000
 q_mem:z.q∈z.primes
 small:U.Light z.primes
 num (p:HPrime):p∈z.primes->p.num<=Q 100000000
 log_dg:U.Mod (hlog z.k.dg)
 rd:U.Mod z.k.rd
 kit:U.Mod (z.k.kitCost z.kit)
 ram (p:HPrime):z.k.Ram p->p∈z.primes
structure Soundstage extends StageData where
 size:StageLimits toStageData
namespace Soundstage
variable (z:Soundstage)
abbrev ambient:Ambient where
 k:=z.k
 kit:=z.kit
 complex:=z.size.complex
 K0:=z.K0
 bound_K0:=⟨le_trans (by norm_num) z.size.bound_K0.1,z.size.bound_K0.2⟩
abbrev params (G sharp:Scale) (roomy:Bool)
  (hG:floorG<=G) (h:G <= sharp) (h':sharp<=ceilG):Params where
 toAmbient:=z.ambient
 G:=G
 sharp:=sharp
 sharp_ge:=h
 h:=H
 r:=R
 bar:=z.bar
 u:=U
 gaps:=by
  rw [z.size.bar]
  exact ⟨U_pos,Scale.lt_def.mp (QS_strictMono (by decide:200000000<300000000)),
    R.v_pos,Scale.le_def.mp le_rfl,QS_strictMono (by decide:300000000<400000000),
    H_floor.trans_le hG⟩
 n:=z.n
 T:=QN 700000000
 bounds:=by
  rw [z.size.n]
  have u:=ceil_mod h'
  have a:Much sharp.v 1 (Q 700000000):=by
    intro g
    exact Q_gap (show 510000001<700000000 by decide)
      (g.change ((Scale.le_def.mp h').change castEj_mod))
  have b:=Q_gap (show 700000000<1000000000 by decide)
  exact ⟨a,(((Grow.selfBound _).powOne 4).trans_much b).shrink u⟩
 L:=z.L
 primes:=z.primes
 small:=z.size.small
 q:=z.q
 q_mem:=z.size.q_mem
 log_mod p hp:=Scale.Mod.of_between
  (Scale.Mod.mono (show (QS 100000000).Mod (Q 100000000) from (QS_cmp _).2)
    (QS_strictMono (show 100000000<200000000 by decide)).le)
  p.log_pos.le (p.log_bounds.2.trans (z.size.num p hp))
 roomy:=roomy
 fits:=⟨z.size.log_dg,z.size.rd,z.size.kit,z.size.ram⟩
abbrev raw (v:View):Params :=
 z.params v.level v.level true ((floor_le _).trans v.range.1) le_rfl
  (v.range.2.trans (castEj_lt (show 50<54 by decide)).le)
abbrev finish:Params :=
 z.params floorG ceilG false le_rfl (floor_le 54) le_rfl
lemma facts :
  (z.bar=R.v)/\((z.n:(fixed ℝ))=Q 1000000000) ∧
  (hcard z.L:(fixed ℝ))<=Cloud 640000000/\10^12<=z.K0 :=
 ⟨z.size.bar,by rw [z.size.n];rfl,z.size.lanes,z.size.bound_K0.1⟩
instance test_L:Testable z.L:=by
 rw [testable_iff_card]
 exact (Grow.of_nonneg_le (trop_hnatCast _) z.size.lanes).trans
  (Grow.of_not_flip (Cloud_below (by decide:0<640000000)))
instance light_u:U.Light z.primes:=z.size.small
instance light_r:R.Light z.primes:=z.finish.r_small
instance light_finish:floorG.Light z.primes:=z.finish.g_small
instance light_raw (v:View):v.level.Light z.primes:=(z.raw v).g_small
instance light_high:(EjS 50).Light z.primes:=z.light_raw .high
instance light_mid:(EjS 17).Light z.primes:=z.light_raw .mid
end Soundstage
end OAI.NumberTheory.EllipticRank.Casting
end
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA.Pin21
open OAI.NumberTheory.RankCircuits.Growth
namespace OAI.NumberTheory.EllipticRank.Casting
open OAI.NumberTheory.RankCircuits NSA Growth ScaleSeq
namespace Drum
open Geo (N0)
def J:=N0^6
def M:=(2:(fixed ℕ))^J
def H:=(M:(fixed ℝ))^(J^4)
abbrev G:=EjN 55
abbrev l:=EjN 15
abbrev L:=Ej 16
abbrev B:=Ej 1
lemma nPos:(0:Hy ℝ)<N0:=by
 rw [Geo.N0_trigger]
 exact pow_pos Geo.n_trigger.1 _
lemma nCore:(N0:Hy ℝ)^8192=Q 510000000:=by
 rw [Geo.N0_trigger,← pow_mul]
 exact Geo.n_trigger.2
lemma nBig:Much (Q 0) 1 (N0:Hy ℝ):=by
 intro h
 apply Q_gap (show 0<510000000 by decide)
 rw [← nCore]
 exact h.powOne _
lemma nMega:(1000000:Hy ℝ)<=N0 :=
 (nBig.toWeaker.lt_of_mod (grow_std (1000000:ℝ)) nPos.le).le
lemma nOne:(1:Hy ℝ)<=N0:=nBig.le_one nPos
lemma nLow:(N0:Hy ℝ)<=Q 510000000:=by
 rw [← nCore]
 exact le_self_pow₀ nOne (by decide)
lemma nMod:Grow (Q 510000000) (N0:Hy ℝ) 1 :=
 (Grow.of_nonneg_le nPos.le nLow).trans (Grow.selfBound _)
lemma nEj {j:ℕ} (hj:0<j):Much (Q 510000000) 1 (Ej j):=by
 rw [← Ej_zero]
 exact Ej_gap hj
lemma core :
  1<=logHorizonCore/\logHorizonCore<=(N0:(fixed ℝ))^5:=by
 refine ⟨(toLogHorizonCore (i:=0) (by decide)).le_one logHorizonCore_pos, ?_⟩
 have n:1<=(N0:(fixed ℝ)):=nOne
 unfold logHorizonCore
 (apply (logOrder (logPair _).1 (pow_pos (zero_lt_one.trans_le n) _)).mp;rw [(logPair _).2,logNatPow];norm_num;linarith [logLower n,Geo.hlog_N0_trigger,Geo.hlog_n_trigger])
lemma jtr:(J:(fixed ℝ))=(N0:(fixed ℝ))^6:=hnatCast_pow _ _
lemma age:1<=logHorizonCore/\(Much 2 logHorizonCore ((J:(fixed ℝ)))):=by
 rw [jtr]
 refine ⟨core.1,(Grow.of_nonneg_le logHorizonCore_pos.le core.2).trans_much ?_⟩
 have h:=nBig.toWeaker.mul_cancel_right (pow_pos nPos 5).ne'
 rw [one_mul,mul_comm] at h
 rw [show 6=5+1 by decide,pow_succ _ 5]
 exact h
lemma width:Oracle.width<=(M:(fixed ℝ)):=by
 unfold Oracle.width M J
 have n:1000000<=(N0:(fixed ℝ)):=nMega
 have h:1<=hlog horizonH/\hlog horizonH<=2*(N0:(fixed ℝ))^5:=by
  have m:horizonH<=hexp logHorizonCore*2:=by linarith [core,horizonH_bounds,expLower logHorizonCore]
  constructor <;> (have p:=(logPair logHorizonCore).1;have l:=p.trans_le horizonH_bounds.1;have h₁:=(logOrder p l).mpr horizonH_bounds.1;have h₂:=(logOrder l (mul_pos p (by norm_num))).mpr m;rw [(logPair _).2] at h₁;rw [logProduct p (by norm_num),(logPair _).2] at h₂;linarith [core,hlog_two])
 have h':hexp (17/16*hlog (hlog horizonH))<=(N0:(fixed ℝ))^6/2:=by (have p:(0:Hy ℝ)<N0:=(by linarith);have q:(0:Hy ℝ)<2:=(by norm_num);have r:=(logOrder (zero_lt_one.trans_le h.1) (mul_pos q (pow_pos p _))).mpr h.2;rw [logProduct q (pow_pos p _),logNatPow] at r;have a:=(logOrder (pow_pos q 3) p).mpr (by norm_num;linarith);rw [logNatPow] at a;rw [le_div_iff₀ q];apply (logOrder (mul_pos (logPair _).1 q) (pow_pos p _)).mp;rw [logProduct (logPair _).1 q,(logPair _).2,logNatPow];push_cast at *;linarith)
 (have a:=logOfTwoPow (N0^6);apply (logOrder (logPair _).1 a.1).mp;rw [(logPair _).2,a.2,hnatCast_pow];linarith [mul_le_mul_of_nonneg_left hlog_two.1 (show 0<=(N0:Hy ℝ)^6 from by positivity)])
lemma logM:0<(M:(fixed ℝ))/\hlog M=(J:(fixed ℝ))*hlog 2:=by
  unfold M;constructor <;> (first | exact (logOfTwoPow J).1 | exact (logOfTwoPow J).2)
lemma logH:0<H/\hlog H=(J:(fixed ℝ))^4*hlog M:=by
  have:=logM.1
  unfold H;constructor <;> (have h:=logHyperPow (M:Hy ℝ) (J^4) logM.1;rw [hnatCast_pow] at h;first | exact h.1 | exact h.2)
lemma jOne:1<=(J:Hy ℝ):=by
 rw [jtr]
 exact one_le_pow₀ nOne
lemma large:Q 2000000000<=(M:(fixed ℝ))/\(M:(fixed ℝ))<=H:=by
 constructor
 · have a:1<=Q 2000000000:=by (exact Much.le_one (Q_large 2000000000).right (Q_large 2000000000).left)
   have b:hlog (Q 2000000000)<=(J:(fixed ℝ))/2:=by
    have u:=(logQ_large 2000000000).2.2.scale_le (Q_pos 0)
    have v:=nBig.lt_of_mod ((Grow.selfBound _).mulOne (Grow.twoBound _)) nPos.le
    rw [jtr,le_div_iff₀ (by norm_num:(0:Hy ℝ)<2)]
    exact ((mul_le_mul_of_nonneg_right u zero_le_two).trans v.le).trans
     (le_self_pow₀ nOne (by decide))
   unfold M
   (apply (logOrder (zero_lt_one.trans_le a) logM.1).mp;rw [logM.2];have p:(0:Hy ℝ)<=J:=(by rw [jtr];positivity);linarith [mul_le_mul_of_nonneg_left hlog_two.1 p])
 · have e:hlog M<=hlog H:=by
    rw [logH.2]
    apply le_mul_of_one_le_left _ (one_le_pow₀ jOne)
    rw [logM.2]
    exact mul_nonneg (trop_hnatCast _) (by linarith only [hlog_two])
   exact (logOrder logM.1 logH.1).mp e
lemma gap:H^10000<=hexp ((N0:(fixed ℝ))^40):=by
  have e:10000*hlog H<=(N0:(fixed ℝ))^40:=by
    rw [logH.2,logM.2,jtr]
    have m:=mul_le_of_le_one_right (pow_pos nPos 6).le hlog_two.2
    calc
      _<=(N0:Hy ℝ)*(((N0:Hy ℝ)^6)^4*(N0:Hy ℝ)^6):=by
        have g:(10000:Hy ℝ)<=N0:=le_trans (by norm_num) nMega
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left m (pow_nonneg (pow_pos nPos _).le _))
          (by norm_num:(0:Hy ℝ)<=10000) |>.trans
            (mul_le_mul_of_nonneg_right g (mul_nonneg (pow_nonneg (pow_pos nPos _).le _) (pow_pos nPos _).le))
      _=(N0:Hy ℝ)^31:=by ring
      _<=_:=pow_le_pow_right₀ nOne (by decide)
  (apply (logOrder (pow_pos logH.1 _) (logPair _).1).mp;rw [logNatPow,(logPair _).2];push_cast;exact e)
def On (I:Hy Inv.Scale):Prop :=
 (by refine (im (ad start I) _).pick ?_;exact (λρ=>ρ.2.J))=J/\(by refine (im (ad start I) _).pick ?_;exact (λρ=>ρ.2.l))=l/\(by refine (im (ad start I) _).pick ?_;exact (λρ=>ρ.2.G))=G/\(by refine (im (ad start I) _).pick ?_;exact (λρ=>ρ.2.M))=M/\(by refine (im (ad start I) _).pick ?_;exact (λρ=>ρ.2.B))=B/\(by refine (im (ad start I) _).pick ?_;exact (λρ=>ρ.2.L))=L
lemma On.h {I} (h:On I):(by refine (im (ad start I) _).pick ?_;exact (λρ=>Inv.Scale.H ρ.2))=H:=by
  unfold H
  rw [←h.1,←h.2.2.2.1]
  (refine (ask (ad start I) _).use ?_;rintro ⟨_,I⟩);rfl
lemma start:∃ I,On I:=by
 have a:10^6<=J:=by
  apply (hnatCast_le (α:=ℝ)).mp
  rw [jtr,hnatCast_pow,hnatCast_ofNat]
  exact pow_le_pow_left₀ (by norm_num) (le_trans (by norm_num) nMega) _
 have b:J<=l:=by
  apply (hnatCast_le (α:=ℝ)).mp
  rw [jtr]
  exact ((nEj (show 0<15 by decide)).lt_of_mod (nMod.powOne 6) (castEj_pos _).le).le
 have c:(l:(fixed ℝ))^32<=L:=castEj_pow (by decide:15<16) _
 have d:L^32<=G:=castEj_pow (by decide:16<55) _
 have e:(G:(fixed ℝ))^64<=M :=
  (castEj_big (show 510000001<=2000000000 by decide) 55 64).trans large.1
 have f:M<=2^J:=le_refl _
 have g:B<=l:=(Ej_gap (show 1<15 by decide)).scale_le (castEj_pos _)
 have h:1<=B:=one_le_two.trans (Ej_two_le 1)
 unfold On
 (revert a b c d e f g h;refine (ask (ad (ad (ad (ad (ad OAI.NumberTheory.RankCircuits.NSA.Pin21.start J) (EjN 15)) (Ej 16)) (EjN 55)) (Ej 1)) _).use ?_;rintro ⟨⟨⟨⟨⟨_,cap0⟩,cap2⟩,cap4⟩,cap6⟩,cap11⟩ a b c d e f g h)
 exact ⟨⟨_,_,_,_,_,_,a,b,c,d,e,f,g,h⟩,rfl,rfl,rfl,rfl,rfl,rfl⟩
end Drum
end OAI.NumberTheory.EllipticRank.Casting
end
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA.Tiny OAI.NumberTheory.RankCircuits.NSA.ShelfModel OAI.NumberTheory.RankCircuits.NSA.Transfer OAI.NumberTheory.RankCircuits.NSA.Transfer.Prog
namespace OAI.NumberTheory.EllipticRank.FW
open OAI.NumberTheory.RankCircuits Growth NSA HX HX.Obj Geo Hue
variable {G:Scale} {kx:HX.Sig G} {C:HX G kx} {V:C.Obj}
set_option maxHeartbeats 1600000 in
set_option maxRecDepth 4096 in
abbrev Scene (p:(fixed Geo.Stage)):Type:=(readType ((_:PUnit.{1})×Geo.Stage) (λρ=>Board ρ.2) (push _ (λρ=>Geo.Stage) _ Prog.empty (p)))
set_option maxHeartbeats 1600000 in
set_option maxRecDepth 4096 in
abbrev Color:=(fixed Hue)
variable {p:(fixed Geo.Stage)}
set_option maxHeartbeats 1600000 in
set_option maxRecDepth 4096 in
def Scene.push (s:Scene p) (i:Color) (k:(fixed ℕ)):Scene p:=(Prog.read ((_:(_:(ρ:(_:PUnit.{1})×Geo.Stage)×Board ρ.2)×Hue)×ℕ) (λρ=>Board ρ.1.1.1.2) (λρ=>ρ.1.1.2.push ρ.1.2 ρ.2) (Prog.push _ (λρ=>ℕ) _ (Prog.push _ (λρ=>Hue) _ (Prog.push _ (λρ=>Board ρ.2) _ (Prog.push _ (λρ=>Geo.Stage) _ Prog.empty (p)) (s)) (i)) (k)) _ (zc (λw0=>(zx (p) (zs (Geo.Stage)) (λw1 w2=>(zd (s) (zt (zm zk w2)) (λw3 w4 w5=>(zx (i) (zs (Hue)) (λw6 w7=>(zx (k) (zs (ℕ)) (λw8 w9=>(zb (zg (zm (zm (zm (zm zk (w2.reidx w3)) w5) w7) w9) (zt (zm zk (w2.reidx w3))))))))))))))))
set_option maxHeartbeats 1600000 in
set_option maxRecDepth 4096 in
def Scene.Pending (s:Scene p) (i:Color):Prop:=(readProp ((_:(ρ:(_:PUnit.{1})×Geo.Stage)×Board ρ.2)×Hue) (λρ=>ρ.1.2.n ρ.2<ρ.1.1.2.full ρ.2) (Prog.push _ (λρ=>Hue) _ (Prog.push _ (λρ=>Board ρ.2) _ (Prog.push _ (λρ=>Geo.Stage) _ Prog.empty (p)) (s)) (i)))
set_option maxHeartbeats 1600000 in
set_option maxRecDepth 4096 in
def pop (p:fixed Geo.Stage) (G:Scale):G.R:=G.res (Nbar p)
set_option maxHeartbeats 1600000 in
set_option maxRecDepth 4096 in
structure Skeleton (p:(fixed Geo.Stage)) (V:C.Obj) where
 store:Scene p->V.Sub
 edge:Scene p -> Color->(HX.Hom V V)
 unit:G.R
 signal:G.R
set_option maxHeartbeats 1600000 in
set_option maxRecDepth 4096 in
structure Pack (a:Skeleton p V) (s:Scene p) where
 toss:HFin (Prog.read ((_:PUnit.{1})×Geo.Stage) (λρ=>ℕ) (λρ=>ρ.2.n^130) (push _ (λρ=>Geo.Stage) _ Prog.empty (p)) _ (zc (λw0=>(zx (p) (zs (Geo.Stage)) (λw1 w2=>(zb (zg (zm zk w2) (zs (ℕ)))))))))->(fixed ℕ)->((HX.Hom V V))
 read:HFin (Prog.read ((_:PUnit.{1})×Geo.Stage) (λρ=>ℕ) (λρ=>ρ.2.n^130) (push _ (λρ=>Geo.Stage) _ Prog.empty (p)) _ (zc (λw0=>(zx (p) (zs (Geo.Stage)) (λw1 w2=>(zb (zg (zm zk w2) (zs (ℕ)))))))))->((HX.Hom V V))
 clip:(HX.Hom V V)
 legal_toss:Legal toss
 keeps (i):(toss i 0).image (a.store s)<=a.store s
 recover (i):(read i).comp (toss i 0)=clip
 separates (i j):i≠j->(read i).comp (toss j 0)=0
 miss:(a.store s⊓(a.edge s (std red)).ker⊓clip.ker).dim<=a.signal/pop p G^200
 natural (i k):k<(Prog.read ((_:PUnit.{1})×Geo.Stage) (λρ=>ℕ) (λρ=>ρ.2.full blue) (push _ (λρ=>Geo.Stage) _ Prog.empty (p)) _ (zc (λw0=>(zx (p) (zs (Geo.Stage)) (λw1 w2=>(zb (zg (zm zk w2) (zs (ℕ))))))))) →
  let f:=a.edge (s.push (std blue) k) (std blue)
  f.comp (toss i k)=(toss i (k+1)).comp f
set_option maxHeartbeats 1600000 in
set_option maxRecDepth 4096 in
set_option synthInstance.maxSize 2048 in
structure Cube (p:(fixed Geo.Stage)) (V:C.Obj) extends Skeleton p V where
 mod_n:G.Mod (Nbar p)
 big:Much 2 1 (Nbar p)
 sep:(Hom.id V+Hom.id V).ker = ⊥
 signal_pos:0<signal
 legal_store:Legal store
 legal_edge:Legal edge
 fixed (s i):¬s.Pending i->edge s i=Hom.id V
 sends (s i):s.Pending i->(edge s i).image (store s) <= store (s.push i 1)
 square (s i j):i≠j->s.Pending i->s.Pending j →
  (edge (s.push i 1) j).comp (edge s i)=(edge (s.push j 1) i).comp (edge s j)
 short (s i):s.Pending i →
  (store (s.push i 1)).dim - ((edge s i).image (store s)).dim <= signal/pop p G^200
 rough (s) : |(store s).dim - unit| <= signal*pop p G^2
 clear (s:Scene p):(readProp ((ρ:(_:PUnit.{1})×Geo.Stage)×Board ρ.2) (λρ=>ρ.2.n fog=0) (push _ (λρ=>Board ρ.2) _ (push _ (λρ=>Geo.Stage) _ Prog.empty (p)) (s))) →
  |(store s).dim - unit| <= signal/pop p G
 fogged (s:Scene p):(readProp ((ρ:(_:PUnit.{1})×Geo.Stage)×Board ρ.2) (λρ=>ρ.2.n fog=ρ.1.2.spec) (push _ (λρ=>Board ρ.2) _ (push _ (λρ=>Geo.Stage) _ Prog.empty (p)) (s))) →
  |(store s).dim - (unit - signal*G.res (Prog.read ((ρ:(_:PUnit.{1})×Geo.Stage)×Board ρ.2) (λρ=>ℝ) (λρ=>ρ.2.count) (push _ (λρ=>Board ρ.2) _ (push _ (λρ=>Geo.Stage) _ Prog.empty (p)) (s)) _ (zc (λw0=>(zx (p) (zs (Geo.Stage)) (λw1 w2=>(zd (s) (zt (zm zk w2)) (λw3 w4 w5=>(zb (zg (zm (zm zk (w2.reidx w3)) w5) (zs (ℝ))))))))))))| <= signal/pop p G
 pack (s:Scene p):s.Pending (std red)->(readProp ((ρ:(_:PUnit.{1})×Geo.Stage)×Board ρ.2) (λρ=>ρ.2.n blue=0) (push _ (λρ=>Board ρ.2) _ (push _ (λρ=>Geo.Stage) _ Prog.empty (p)) (s)))->(readProp ((ρ:(_:PUnit.{1})×Geo.Stage)×Board ρ.2) (λρ=>ρ.2.n fog=ρ.1.2.spec) (push _ (λρ=>Board ρ.2) _ (push _ (λρ=>Geo.Stage) _ Prog.empty (p)) (s))) →
  Nonempty (Pack toSkeleton s)
end OAI.NumberTheory.EllipticRank.FW
end
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA.Pin21
open OAI.NumberTheory.RankCircuits.Growth
namespace OAI.NumberTheory.RankCircuits
namespace NSA
set_option maxHeartbeats 1600000 in
set_option maxRecDepth 4096 in
lemma Legal.pay_steps {G:Scale} {n:(fixed ℕ)} {f:(fixed ℕ)->G.R} (hf:Legal f)
  (hn:G.Mod n) (p:G.R) (h:∀ i<n,f (i+1)<=f i+p) :
  f n<=f 0+G.res n*p:=by
 have:=Scale.small_hFin hn
 rw [← sub_le_iff_le_add', <- hf.sum_step,
  show G.res n*p=Scale.sum (λ _:HFin n=>p) by
   rw [Scale.sum_const,show hcard (HFin n)=n by (refine (ask (ad start n) _).use ?_;rintro ⟨_,n⟩);simp]]
 exact Scale.sum_mono (by
  refine legal_fun λI i hi => ?_
  have vi:=legal_hval.map hi
  exact ((Scale.legal_sub.map (hf.map (Lift.plot_map₂ (λu v:ℕ=>u+v) vi (legal_auto (1:Hy ℕ) I)))).app (hf.map vi)))
  (by exact λI=>plot_fun λJ r x a=>legal_auto p J)
  (λi=>sub_le_iff_le_add'.mpr (h _ (by (refine (ask (ad (ad start n) i) _).use ?_;rintro ⟨⟨_,n⟩,i⟩);exact i.isLt)))
end NSA
namespace HX.Hom
open NSA Obj
variable {G:Scale} {kx:Sig G} {C:HX G kx} {X Y Z:C.Obj}
set_option maxHeartbeats 1600000 in
set_option maxRecDepth 4096 in
lemma self_image (U:X.Sub):(id X).image U=U:=by apply Obj.Sub.ext;intro x;simp [Hom.mem_image]
variable (n:(fixed ℕ)) (hn:G.Mod n)
set_option maxHeartbeats 1600000 in
set_option maxRecDepth 4096 in
lemma rank_after_le (f:(HX.Hom X Y)) (g:(HX.Hom Y Z)) :
  (g.comp f).rank<=f.rank:=by
 unfold rank range;rw [image_comp]
 exact dim_image_le ..
variable (f:(fixed ℕ)->((HX.Hom X X))) (hf:Legal f)
set_option maxHeartbeats 1600000 in
set_option maxRecDepth 4096 in
lemma advance_square (g:(fixed ℕ)->((HX.Hom Y Y))) (hg:Legal g)
  (a:(fixed ℕ)->((HX.Hom X Y)))
  (h:∀ i<n,(a (i+1)).comp (f i)=(g i).comp (a i))
  (ha:Legal a) :
  (a n).comp (advance n hn f hf n)=(advance n hn g hg n).comp (a 0):=by
 let E i:=(a i).comp (advance n hn f hf i) - (advance n hn g hg i).comp (a 0)
 have z:E 0=0:=by simp [E]
 have hz:(E n).rank<=(E 0).rank:=by
  apply Legal.descend (f:=λi=>(E i).rank) (by unfold E;exact λI=>plot_fun λJ r x a_1=>Plot.app (Plot.app (Plot.app (legal_rank J) (legal_auto X J)) (legal_auto Y J)) (Plot.app (Plot.app (Plot.app (Plot.app (legal_sub J) (legal_auto X J)) (legal_auto Y J)) (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_comp J) (legal_auto X J)) (legal_auto X J)) (legal_auto Y J)) (Plot.app (ha J) ‹Plot x›)) (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_advance J) (legal_auto X J)) (legal_auto n J)) (plot_proof λi=>hn)) (hf J)) (plot_proof λi=>hf)) ‹Plot x›))) (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_comp J) (legal_auto X J)) (legal_auto Y J)) (legal_auto Y J)) (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_advance J) (legal_auto Y J)) (legal_auto n J)) (plot_proof λi=>hn)) (hg J)) (plot_proof λi=>hg)) ‹Plot x›)) (legal_auto (a 0) J)))) hn
  intro i hi
  have e:E (i+1)=(g i).comp (E i):=by
   unfold E
   rw [advance_succ _ _ _ _ i hi,advance_succ _ _ _ _ i hi,
    <- comp_assoc,h i hi]
   apply Hom.ext;intro x;simp
  rw [e]
  exact rank_after_le ..
 rw [z,rank_zero] at hz
 exact sub_eq_zero.mp (rank_eq_zero.mp (le_antisymm hz (rank_nonneg _)))
variable (U:(fixed ℕ)->X.Sub)
 (h:∀ i<n,(f i).image (U i)<=U (i+1))
include h
set_option maxHeartbeats 1600000 in
set_option maxRecDepth 4096 in
lemma advance_in {k:(fixed ℕ)} (hk:k<=n)
  (hU:Legal U) :
  (advance n hn f hf k).image (U 0)<=U k:=by
 let A i:=(advance n hn f hf i).image (U 0)
 have z:A 0=U 0:=by simp [A,self_image]
 have m:G.Mod k:=by
  have e:0<=(k:(fixed ℝ))/\(k:(fixed ℝ))<=n:=by (revert hk;refine (ask (ad (ad start k) n) _).use ?_;rintro ⟨⟨_,k⟩,n⟩ hk);norm_cast;omega
  (exact Grow.boundedBy hn (trop_hnatCast k) e.2)
 have hz:(A k).leak (U k)<=(A 0).leak (U 0):=by
  apply Legal.descend (f:=λi=>(A i).leak (U i)) (by unfold A;exact λI=>plot_fun λJ r x a=>Plot.app (Plot.app (Plot.app (Sub.legal_leak J) (legal_auto X J)) (Plot.app (Plot.app (Plot.app (Plot.app (legal_image J) (legal_auto X J)) (legal_auto X J)) (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_advance J) (legal_auto X J)) (legal_auto n J)) (plot_proof λi=>hn)) (hf J)) (plot_proof λi=>hf)) ‹Plot x›)) (legal_auto (U 0) J))) (Plot.app (hU J) ‹Plot x›)) m
  intro i hi
  have lt:i<n:=hi.trans_le hk
  unfold A
  rw [advance_succ _ _ _ _ i lt,image_comp]
  exact (Sub.leak_anti_right _ (h i lt)).trans (leak_image_le ..)
 rw [z,Sub.leak_eq_zero.mpr le_rfl] at hz
 exact Sub.leak_eq_zero.mp (le_antisymm hz (Sub.leak_nonneg ..))
set_option maxHeartbeats 1600000 in
set_option maxRecDepth 4096 in
lemma advance_short (p:G.R)
    (step:∀ i<n,(U (i+1)).dim - ((f i).image (U i)).dim<=p)
    (hU:Legal U) :
    (U n).dim - ((advance n hn f hf n).image (U 0)).dim<=G.res n*p:=by
  let A i:=(advance n hn f hf i).image (U 0)
  have z:A 0=U 0:=by simp [A,self_image]
  calc
    _<=(U n).leak (A n) :=
      sub_le_iff_le_add'.mpr (Sub.dim_le_add_leak _ _)
    _<=(U 0).leak (A 0)+G.res n*p:=by
      apply Legal.pay_steps (f:=λi=>(U i).leak (A i)) (by unfold A;exact λI=>plot_fun λJ r x a=>Plot.app (Plot.app (Plot.app (Sub.legal_leak J) (legal_auto X J)) (Plot.app (hU J) ‹Plot x›)) (Plot.app (Plot.app (Plot.app (Plot.app (legal_image J) (legal_auto X J)) (legal_auto X J)) (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_advance J) (legal_auto X J)) (legal_auto n J)) (plot_proof λi=>hn)) (hf J)) (plot_proof λi=>hf)) ‹Plot x›)) (legal_auto (U 0) J))) hn
      intro i hi
      refine (Sub.leak_triangle _ ((f i).image (U i)) _).trans ?_
      rw [add_comm]
      apply add_le_add
      · unfold A;rw [advance_succ _ _ _ _ i hi,image_comp]
        exact leak_image_le ..
      · rw [Sub.leak,inf_eq_right.mpr (h i hi)]
        exact step i hi
    _=_:=by rw [z,Sub.leak_eq_zero.mpr le_rfl,zero_add]
set_option maxHeartbeats 1600000 in
set_option maxRecDepth 4096 in
lemma advance_null (p:G.R)
  (step:∀ i<n,(U i⊓(f i).ker).dim<=p)
  (hU:Legal U) :
  (U 0⊓(advance n hn f hf n).ker).dim<=G.res n*p:=by
 let A i:=(advance n hn f hf i).image (U 0)
 have z:A 0=U 0:=by simp [A,self_image]
 have cost : -(A n).dim <= -(A 0).dim+G.res n*p:=by
  apply Legal.pay_steps (f:=λi => -(A i).dim) (by unfold A;exact λI=>plot_fun λJ r x a=>Plot.app (Scale.legal_neg J) (Plot.app (Plot.app (Sub.legal_dim J) (legal_auto X J)) (Plot.app (Plot.app (Plot.app (Plot.app (legal_image J) (legal_auto X J)) (legal_auto X J)) (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_advance J) (legal_auto X J)) (legal_auto n J)) (plot_proof λi=>hn)) (hf J)) (plot_proof λi=>hf)) ‹Plot x›)) (legal_auto (U 0) J)))) hn
  intro i hi
  have le:A i<=U i:=advance_in n hn f hf U h hi.le hU
  have e:A (i+1)=(f i).image (A i):=by
   unfold A;rw [advance_succ _ _ _ _ i hi,image_comp]
  rw [e]
  have k:(A i⊓(f i).ker).dim<=p :=
   (Sub.dim_mono (inf_le_inf_right _ le)).trans (step i hi)
  linarith only [k,(f i).dim_inf_ker_add_image (A i)]
 rw [z] at cost
 unfold A at cost
 linarith only [cost,(advance n hn f hf n).dim_inf_ker_add_image (U 0)]
end HX.Hom
end OAI.NumberTheory.RankCircuits
end
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Casting
open OAI.NumberTheory.RankCircuits Square
open Gate
structure Program extends Scenery where
 U:Type
 [finiteItem:Finite U]
 item:U->toScenery.theater.Item
 bits:ℕ
instance rinst648a1607:rankInstanceType (@Program.finiteItem) := @Program.finiteItem
namespace Program
variable (s:Program)
abbrev roll:=Inv.Roll.dyadic s.bits
abbrev script:Script where
 toTheater:=s.theater
 U:=s.U
 item:=s.item
 roll:=s.roll
 J:=s.stage.Line s.U s.roll
 demand:=Gate.Stage.Line.demand
 side _:={
  Aux:=Empty
  alphabet a:=a.elim
  finite a:=a.elim
  inh a:=a.elim
  packet a:=a.elim
  rate_le a:=a.elim
  cost_le a:=a.elim
 }
lemma broad:s.script.Broad:=λl=>⟨l,rfl⟩
end Program
lemma countable_key (t:Script):Countable t.Key:=by
  let p:Option t.U ⊕ t.stock.Table ⊕ t.J ⊕ t.Stub->t.Key
    | .inl u => .mark (.mask u)
    | .inr (.inl g) => .mark (.gate g)
    | .inr (.inr (.inl j)) => .win j
    | .inr (.inr (.inr a)) => .nil a
  have:Function.Surjective p:=by
    rintro ((u | g) | j | a)
    · exact ⟨.inl u,rfl⟩
    · exact ⟨.inr (.inl g),rfl⟩
    · exact ⟨.inr (.inr (.inl j)),rfl⟩
    · exact ⟨.inr (.inr (.inr a)),rfl⟩
  have:Finite t.Stub:=inferInstanceAs (Finite t.toStage.SmallCode)
  exact Function.Surjective.countable ‹Function.Surjective p›
structure Production extends Program where
 cast:Show toProgram.script
 book:FQ.Book toProgram.theater.clock
 reader:FQ.Reader (cast.x.palette cast.meets) (cast.x.extra cast.meets) book
namespace Production
variable (s:Production)
abbrev shard:=s.cast.r
abbrev frame:FQ.Frame where
 toPalette:=s.cast.x.palette s.cast.meets
 extra:=s.cast.x.extra s.cast.meets
 key_small:=countable_key _
 book:=s.book
 reader:=s.reader
 depth:=2*s.bar
 depth_nn:=mul_nonneg (by norm_num) s.depth_fit.1
 depth_le:=s.depth_fit.2
 Label:=Nat.Primes
 labels:=s.primes
 group:=s.group
 grouped _:=s.group_mass
 disjoint _ _:=s.group_disjoint
abbrev eligible:s.frame.C.Key->Prop:=s.script.Eligible
lemma broadRich:s.frame.Rich s.frame.extra s.eligible :=
 s.cast.x.broadRich s.broad s.cast.meets
end Production
end OAI.NumberTheory.EllipticRank.Casting
end
section
open OAI.NumberTheory.RankCircuits.NSA
open OAI.NumberTheory.RankCircuits.NSA.Pin21
section
open OAI.NumberTheory.RankCircuits.Growth
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square
open NSA Growth
open NumberField WPrism
section
variable {k₀:StationField} {p:Nat.Primes} {n:ℕ} {b:ℝ}
namespace Atlas
variable (A:Atlas k₀ p n b)
open Classical
lemma fog_sum (I:Band) (f:A.g.Tile->ℝ) :
  A.measure.eval (λc=>if A.Fog I.a I.b c then f c.i else 0) =
   ∑ i∈A.g.active I,((A.g.cell i).b*(A.g.cell i).mu)*f i:=by
 simp only [A.fog_band]
 rw [A.measure_vary (λi=>if i∈A.g.active I then f i else 0)]
 simp only [mul_ite,mul_zero,← Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.univ_inter]
lemma fog_bounds {I} (sm:Slim p I) :
  let M:=A.measure.eval (λc=>if A.Fog I.a I.b c then 1 else 0)
  I.ell<=M+2*A.g.err/\M<=I.ell+A.g.err*I.ell:=by
 rw [A.fog_sum _ (λ _=>1)]
 simp only [mul_one]
 have h:=A.g.clip_ell sm
 refine ⟨(sub_le_iff_le_add'.mp h.2).trans (add_le_add
  (Finset.sum_le_sum λ _ _=>A.g.cell_upper _)
  (mul_le_mul_of_nonneg_left A.g.δ_err (by norm_num))), ?_⟩
 refine (Finset.sum_le_sum (s:=A.g.active I) (λ _ _=>A.g.cell_over _)).trans ?_
 rw [← Finset.mul_sum,← one_add_mul]
 exact mul_le_mul_of_nonneg_left (sub_nonneg.mp h.1)
  (add_nonneg zero_le_one A.g.err_pos.le)
end Atlas
end
namespace Params
variable [PrismAPI] (z:Params) {p:HPrime}
variable {x y:(fixed ℝ)}
lemma dustTiny (p:HPrime):z.G.Tiny (z.dust p):=by
 refine Grow.trans_much (Grow.of_abs_le ?_) ((z.tinyRatio z.u.mod_one).mono z.sharp_ge)
 rw [abs_of_nonneg (z.dust_fine p).1.le,one_div]
 exact ((z.dust_fine p).2.1.trans (z.dust_fine p).2.2).trans (le_abs_self _)
omit [PrismAPI] in
lemma mod_fog (hp:z.Has p) (hx:0<x) (l:x<=y) (u:y<=x*p.num) :
  z.G.Mod (hlog (y/x)):=by
 obtain ⟨a,b⟩:0<=hlog (y/x)/\hlog (y/x)<=p.log:=by
  (revert hx l u;refine (askMass (adLand (adLand (adLand start x) y) p) _).use ?_;rintro ⟨⟨⟨_,x⟩,y⟩,p⟩ hx l u)
  have g:=(one_le_div hx).mpr l
  exact ⟨Real.log_nonneg g,Real.log_le_log (zero_lt_one.trans_le g)
   ((div_le_iff₀ hx).mpr (by rwa [mul_comm]))⟩
 exact B35.down ((z.log_mod _ hp).mono (z.ur.trans z.rG).le) a b
open Classical
def shade (f:z.Flag p) (c:z.Cell p):(fixed ℝ):=if c∈f then 1 else 0
private def drizzleKernel {V:Type} (w:V->Prop) (c:V):ℝ :=
 if w c then 1 else 0
private def drizzleFun {U:NSA.Obj.{0}} (w:IPred U):Arr U (fixed ℝ) :=
 (by refine (imLand (adLand (adLand start U) w) _).pick ?_
     exact λt=>drizzleKernel t.2)
private def drizzleEye {U:NSA.Obj.{0}} (w:IPred U) (c:U):fixed ℝ:=drizzleFun w c
private lemma drizzle_pos {U:NSA.Obj.{0}} (w:IPred U) (c:U) :
  c∈w->drizzleEye w c=1:=by
 refine (askMass (adLand (adLand (adLand start U) w) c) _).use ?_
 intro t h
 exact if_pos h
private lemma drizzle_neg {U:NSA.Obj.{0}} (w:IPred U) (c:U) :
  c∉w->drizzleEye w c=0:=by
 refine (askMass (adLand (adLand (adLand start U) w) c) _).use ?_
 intro t h
 exact if_neg h
private lemma shade_eq (w:z.Flag p):z.shade w=drizzleEye w:=by
 funext c
 unfold shade
 split
 · exact (drizzle_pos w c (by assumption)).symm
 · exact (drizzle_neg w c (by assumption)).symm
private lemma drizzle_native {U:NSA.Obj.{0}} (w:IPred U):Native (drizzleEye w) :=
 ⟨drizzleFun w,λ _=>rfl⟩
lemma shade_native (w:z.Flag p):Native (z.shade w):=by
 rw [shade_eq]
 exact drizzle_native w
lemma native_mul_const {U:NSA.Obj.{0}} (a:fixed ℝ) {f:U->fixed ℝ} (h:Native f) :
  Native (λc=>a*f c):=by
 obtain ⟨F,rfl⟩:=h.unpack
 refine (askMass (adLand (adLand (adLand start U) F) a) _).use ?_
 intro t
 exact ⟨λc=>t.2*t.1.2 c,λ _=>rfl⟩
set_option maxHeartbeats 580000 in
lemma fog_measure (hp:z.Has p) (hx:0<x) (l:x<=y) (u:y<=x*p.num) :
   (AlmostEq z.G.v (heval (z.cloud p) (z.shade (z.fog x y))) (hlog (y/x))):=by
 rcases l.eq_or_lt with rfl|e
 · rw [show (z.shade (z.fog (p:=p) x x))=λ _=>0 by
     funext c;exact ite_eq_right λh=>lt_irrefl x (z.fog_lt h),
    heval_zero,div_self hx.ne',show hlog 1=0 by (refine (askMass start _).use ?_;intro _);exact Real.log_one]
   (exact AlmostEq.fromEq (Eq.refl 0))
 have bounds:let M:=heval (z.cloud p) (z.shade (z.fog x y));
      hlog (y/x)<=M+2*z.dust p/\M<=hlog (y/x)+z.dust p*hlog (y/x):=by
   rw [shade_eq]
   revert hx e u
   refine (askMass (adLand (adLand (z.landSpace p) x) y) _).use ?_
   rintro ⟨⟨⟨⟨⟨⟨⟨_,fld⟩,p⟩,n⟩,bar⟩,maps⟩,x⟩,y⟩ hx u e
   exact (maps p).fog_bounds (I:=⟨x,y,hx,e⟩) (u.trans (mul_comm ..).le)
 have ht:=z.dustTiny p
 apply AlmostLE.antisymm
 · exact B35.bound (ht.mul_mod (z.mod_fog hp hx l u)) (sub_le_iff_le_add'.mpr bounds.2)
 · have k:=ht.mul_mod (B35.twoMod z.G)
   rw [mul_comm] at k
   exact B35.bound k (sub_le_iff_le_add'.mpr bounds.1)
lemma integrate_shade {d:(fixed ℝ)} (hp:z.Has p)
   (hx:0<x) (l:x<=y) (u:y<=x*p.num) (md:z.G.Mod d)
   (f:z.Cell p->(fixed ℝ)) (hf:Native f)
   (on:∀ c∈z.fog x y,(AlmostEq z.G.v (f c) d))
   (off:∀ c∉z.fog x y,(AlmostEq z.G.v (f c) 0)) :
   (AlmostEq z.G.v (heval (z.cloud p) f) (d*hlog (y/x))):=by
 have:=z.mod_cloud hp
 refine (eval_aeqNative (s:=z.G.v) (g:=λc=>d*z.shade (z.fog x y) c)
   (z.cloud p) (z.G.mod_mass (z.cloud p)) hf (native_mul_const d (z.shade_native _)) (λc _ => ?_)).trans ?_
 · unfold shade
   split
   · rw [mul_one];exact on _ ‹_›
   · rw [mul_zero];exact off _ ‹_›
 · rw [eval_mulNative (f:=z.shade (z.fog (p:=p) x y)) (hf:=z.shade_native _)]
   exact (z.fog_measure hp hx l u).mul_left md
end Params
end OAI.NumberTheory.RankCircuits.Square
end
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square
open NSA Growth
open NumberField WPrism
section
variable {k₀:StationField} {p:Nat.Primes} {n:ℕ} {b:ℝ}
namespace Atlas
variable (A:Atlas k₀ p n b)
variable {A}
def gust (d:A.Chip->ℕ):A.Wind:=λc=>c.P.uu^d c
def ballast (e:ℤ):A.Wind:=λc=>c.P.pp^e
lemma gust_pen {I:Type} (d:A.Chip->ℕ) :
  (gust d).pen=(time d:A.Rod I I):=by
 funext c;apply LinearMap.ext;intro x
 change (↑(c.P.uu^d c):c.P.F)•x=_
 rw [uu_pow];exact algebraMap_smul _ _ x
end Atlas
end
namespace Params
variable [PrismAPI] (z:Params) {p:HPrime}
def gust (d:z.Pulse p):z.Wind p:=(by refine (imLand (adLand (z.landSpace p) d) _).pick ?_;exact (λρ=>Atlas.gust ρ.2))
def ballast (e:(fixed ℤ)):z.Wind p:=(by refine (imLand (adLand (z.landSpace p) e) _).pick ?_;exact (λρ=>Atlas.ballast ρ.2))
private def sumArr {U:NSA.Obj.{0}} (d e:Arr U (fixed ℕ)):Arr U (fixed ℕ) :=
 (by refine (imLand (adLand (adLand (adLand start U) d) e) _).pick ?_
     exact λt=>t.1.2+t.2)
private def diffArr {U:NSA.Obj.{0}} (d e:Arr U (fixed ℕ)):Arr U (fixed ℕ) :=
 (by refine (imLand (adLand (adLand (adLand start U) d) e) _).pick ?_
     exact λt=>t.2 - t.1.2)
set_option maxHeartbeats 350000 in
private lemma sumArr_anti {U:NSA.Obj.{0}} (d e:Arr U (fixed ℕ)) (l:∀ c,d c<=e c) :
  ∃ w,e=sumArr d w:=by
 refine ⟨diffArr d e, ?_⟩
 revert l
 refine (askMass (adLand (adLand (adLand start U) d) e) _).use ?_
 intro t l
 exact funext λc=>(Nat.add_sub_cancel' (l c)).symm
def dplus (d e:z.Pulse p):z.Pulse p:=sumArr d e
section
variable {Γ:Type*} {D:Context Γ} {g:Γ->Rod.InkHub}
 {d e:z.Pulse p} {F G:∀ t,Rod.InkCell (g t)->ℕ}
lemma gustVal (hg:Model D (z.landSpace p).e g)
   (hd:Val D d (a:=λt=>Rod.InkCell (g t)->ℕ) F) :
   Val D (z.gust d) (a:=λt=>Wind.WindLift (g t)) (λt=>Atlas.gust (F t)):=by
 apply dataD
 · apply pushV
   · exact hg
   · exact hd
 all_goals rfl
lemma dplusVal (hg:Model D (z.landSpace p).e g)
   (hd:Val D d (a:=λt=>Rod.InkCell (g t)->ℕ) F)
   (he:Val D e (a:=λt=>Rod.InkCell (g t)->ℕ) G) :
   Val D (z.dplus d e) (a:=λt=>Rod.InkCell (g t)->ℕ) (λt=>F t+G t):=by
 apply dataD
 · apply pushV
   · apply pushV
     · apply pushV
       · exact emptyV
       · apply Rod.inkTypeD
         · exact hg
         rfl
     · exact hd
   · exact he
 all_goals rfl
private abbrev PulseSpace:=(t:Rod.InkHub)×(Rod.InkCell t->ℕ)
private abbrev PulsePair:=(t:PulseSpace)×(Rod.InkCell t.1->ℕ)
private abbrev PulseAxis:=(t:(_:Rod.InkHub)×Type)×(Rod.InkCell t.1->ℕ)
end
lemma gust_dplus (d e:z.Pulse p):z.gust (z.dplus d e)=z.gust d*z.gust e:=by
 let D:Context PulsePair:=adLand (adLand (z.landSpace p) d) e
 have hg:Model D (z.landSpace p).e (λt=>t.1.1):=modelStepLand (modelStepLand selfModelLand)
 have hd:Val D d (a:=λt=>Rod.InkCell t.1.1->ℕ) (λt=>t.1.2):=here1
 have he:Val D e (a:=λt=>Rod.InkCell t.1.1->ℕ) (λt=>t.2):=here
 refine Claim.use (C:=D) ⟨_,eqV (z.gustVal hg (z.dplusVal hg hd he))
  (Wind.inkMul hg (z.gustVal hg hd) (z.gustVal hg he))⟩ ?_
 intro t
 funext c
 exact pow_add ..
lemma gust_pen (d:z.Pulse p):(z.gust d).pen=z.time d:=by
 let D:Context PulseAxis:=adLand (z.landAxis p z.L) d
 have hg:Model D (z.landSpace p).e (λt=>t.1.1):=modelStepLand (modelStepLand selfModelLand)
 have hi:Val D z.L (a:=λ _=>Type) (λt=>t.1.2):=here1
 have hd:Val D d (a:=λt=>Rod.InkCell t.1.1->ℕ) (λt=>t.2):=here
 refine Claim.use (C:=D) ⟨_,eqV (Wind.inkPen hg hi (z.gustVal hg hd)) (Rod.inkValTime hg hi hd)⟩ ?_
 exact λt=>Atlas.gust_pen t.2
lemma gust_le (d:z.Pulse p) (L:z.soil p):(OAI.NumberTheory.RankCircuits.Square.Params.Wind.blow (z.gust d) L)<=L:=by
 rw [Wind.blow,gust_pen];exact (z.time_sends d L).send
lemma gust_anti {d e:z.Pulse p} (l:∀ c,d c<=e c) (L:z.soil p) :
  (OAI.NumberTheory.RankCircuits.Square.Params.Wind.blow (z.gust e) L)<=(OAI.NumberTheory.RankCircuits.Square.Params.Wind.blow (z.gust d) L):=by
 obtain ⟨w,rfl⟩:∃ w,e=z.dplus d w:=by
  exact sumArr_anti d e l
 rw [gust_dplus,Wind.mul,Wind.le_iff];exact z.gust_le ..
lemma ballastVal {Γ:Type*} {D:Context Γ} {g:Γ->Rod.InkHub}
   {a:fixed ℤ} {f:Γ->ℤ}
   (hg:Model D (z.landSpace p).e g)
   (ha:Val D a (a:=λ _=>ℤ) f) :
   Val D (z.ballast (p:=p) a) (a:=λt=>Wind.WindLift (g t))
    (λt=>Atlas.ballast (f t)):=by
 apply dataD
 · apply pushV
   · exact hg
   · exact ha
 all_goals rfl
lemma windInvVal {Γ:Type*} {D:Context Γ} {g:Γ->Rod.InkHub}
   {a:z.Wind p} {A:∀ t,Wind.WindLift (g t)}
   (hg:Model D (z.landSpace p).e g)
   (ha:Val D a (a:=λt=>Wind.WindLift (g t)) A) :
   Val D a⁻¹ (a:=λt=>Wind.WindLift (g t)) (λt=>(A t)⁻¹):=by
 apply dataD
 · apply pushV
   · exact hg
   · exact ha
 all_goals rfl
private abbrev EdgePair:=(_:(_:Rod.InkHub)×ℤ)×ℤ
lemma ballast_add (a b):z.ballast (p:=p) (a+b)=z.ballast a*z.ballast b:=by
 let D:Context EdgePair:=adLand (adLand (z.landSpace p) a) b
 have hg:Model D (z.landSpace p).e (λt=>t.1.1):=modelStepLand (modelStepLand selfModelLand)
 have ha:Val D a (a:=λ _=>ℤ) (λt=>t.1.2):=here1
 have hb:Val D b (a:=λ _=>ℤ) (λt=>t.2):=here
 have h₁:=z.ballastVal hg (mapV₂ (u:=λx y:ℤ=>x+y) ha hb)
 have h₂:=Wind.inkMul hg (z.ballastVal hg ha) (z.ballastVal hg hb)
 refine Claim.use (C:=D) ⟨_,eqV h₁ h₂⟩ ?_
 intro t
 funext c
 exact zpow_add ..
lemma ballast_neg (a):z.ballast (p:=p) (-a)=(z.ballast a)⁻¹:=by
 let D:Context ((_:Rod.InkHub)×ℤ):=adLand (z.landSpace p) a
 have hg:Model D (z.landSpace p).e (λt=>t.1):=modelStepLand selfModelLand
 have ha:Val D a (a:=λ _=>ℤ) (λt=>t.2):=here
 have h₁:=z.ballastVal hg (mapV (u:=λx:ℤ => -x) ha)
 have h₂:=z.windInvVal hg (z.ballastVal hg ha)
 refine Claim.use (C:=D) ⟨_,eqV h₁ h₂⟩ ?_
 intro t
 funext c
 exact zpow_neg ..
private abbrev BallastSpace:=(t:(_:Rod.InkHub)×Type)×(Rod.InkChart t.1).Land t.2
private abbrev BallastChoice:=(_:BallastSpace)×ℕ
lemma ballast_le_nat (a:(fixed ℕ)) (L:z.soil p) :
  Wind.blow (z.ballast a) L<=L:=by
 let D:Context BallastChoice:=adLand (adLand (z.landAxis p z.L) L) a
 have hg:Model D (z.landSpace p).e (λt=>t.1.1.1) :=
  modelStepLand (modelStepLand (modelStepLand selfModelLand))
 have hi:Val D z.L (a:=λ _=>Type) (λt=>t.1.1.2):=here2
 have hL:Val D L (a:=λt=>(Rod.InkChart t.1.1.1).Land t.1.1.2) (λt=>t.1.2):=here1
 have ha:Val D a (a:=λ _=>ℕ) (λt=>t.2):=here
 have h₁:=Rod.inkValSend hg hi hi (Wind.inkPen hg hi (z.ballastVal (a:=(a:fixed ℤ)) hg (mapV (u:=λn:ℕ=>(n:ℤ)) ha))) hL
 refine Claim.use (C:=D) ⟨_,Rod.inkLE hg hi h₁ hL⟩ ?_
 intro t c
 apply Submodule.map_le_iff_le_comap.mpr
 intro x h
 change (↑(c.P.pp^(t.2:ℤ)):c.P.F)•x∈t.1.2 c
 rw [zpow_natCast,pp_pow]
 exact algebraMap_smul c.P.F (c.P.pi^t.2) x ▸ (t.1.2 c).smul_mem _ h
lemma ballast_anti {a b} (l:a<=b) (L:z.soil p) :
  (OAI.NumberTheory.RankCircuits.Square.Params.Wind.blow (z.ballast b) L)<=(OAI.NumberTheory.RankCircuits.Square.Params.Wind.blow (z.ballast a) L):=by
 obtain ⟨n,rfl⟩:∃ n:(fixed ℕ),b=a+n:=by (revert l;refine (askMass (adLand (adLand start a) b) _).use ?_;rintro ⟨⟨_,a⟩,b⟩ l);exact ⟨(b-a).toNat,by change a<=b at l;change b=a + ↑(b-a).toNat;rw [Int.toNat_of_nonneg (sub_nonneg.mpr l)];abel⟩
 rw [ballast_add,Wind.mul,Wind.le_iff];exact z.ballast_le_nat ..
abbrev stroke (r:(fixed ℕ)):z.Wind p:=z.gust (z.rhythm r)
lemma rhythmVal {Γ:Type*} {D:Context Γ} {g:Γ->Rod.InkHub}
   {a:fixed ℕ} {f:Γ->ℕ}
   (hg:Model D (z.landSpace p).e g)
   (ha:Val D a (a:=λ _=>ℕ) f) :
   Val D (z.rhythm (p:=p) a) (a:=λt=>Rod.InkCell (g t)->ℕ)
    (λt c=>f t*Atlas.Chip.beat c):=by
 apply dataD
 · apply pushV
   · exact hg
   · exact ha
 all_goals rfl
lemma stroke_add (r s):z.stroke (p:=p) (r+s)=z.stroke r*z.stroke s:=by
 rw [← z.gust_dplus];unfold stroke
 congr 1
 (refine (askMass (adLand (adLand (z.landSpace p) r) s) _).use ?_;rintro ⟨⟨⟨⟨⟨⟨⟨_,cap0⟩,p⟩,cap2⟩,cap3⟩,cap4⟩,r⟩,s⟩);funext;exact add_mul ..
lemma stroke_anti {r s} (l:r <= s) (L:z.soil p) :
  (OAI.NumberTheory.RankCircuits.Square.Params.Wind.blow (z.stroke s) L)<=(OAI.NumberTheory.RankCircuits.Square.Params.Wind.blow (z.stroke r) L) :=
 z.gust_anti (by
  revert l
  refine (askMass (adLand (adLand (z.landSpace p) r) s) _).use ?_
  intro t l
  exact λ _=>Nat.mul_le_mul_right _ l) _
variable {z} {K L M N:z.soil p}
section
variable {Γ:Type*} {D:Context Γ} {g:Γ->Rod.InkHub} {i:Γ->Type}
 {F G:∀ t,(Rod.InkChart (g t)).Land (i t)}
lemma linkVal (hg:Model D (z.landSpace p).e g)
   (hi:Val D z.L (a:=λ _=>Type) i)
   (hK:Val D K (a:=λt=>(Rod.InkChart (g t)).Land (i t)) F)
   (hL:Val D L (a:=λt=>(Rod.InkChart (g t)).Land (i t)) G) :
   Pin21.Rel D (z.Link K L) (λt=>Atlas.Link (F t) (G t)):=by
 apply Rod.inkPropD
 · apply pushV
   · apply pushV
     · apply pushV
       · exact hg
       · exact hi
     · exact hK
   · exact hL
 all_goals rfl
end
end Params
end Square
end RankCircuits
end NumberTheory
end OAI
end
end
