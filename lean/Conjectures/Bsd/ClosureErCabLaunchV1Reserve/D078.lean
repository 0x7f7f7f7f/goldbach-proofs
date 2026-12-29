import Conjectures.Bsd.ClosureErCabLaunchV1Reserve.D077
section
-- SPDX-License-Identifier: Apache-2.0
-- Transfer terms adapted from Yao Xu, cadamcat/tate-shafarevich-finiteness-lean4 at 7f684fc5d47bc2c0db67b59a84d9485c237994bf
-- openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits
open NSA ScaleSeq Growth Square HX HX.Obj Igneous Freeze Assembly Pas VF Prism
namespace Ink
variable {G : Scale} {κC : HX.Sig G} {C : HX G κC} {V : C.Obj} (u : V.Aut)
set_option synthInstance.maxSize 2048 in
private lemma fixed_conj (b : V.Aut) {X : V.Flag} (hb : b • X = X) (h : u • X = X) :
    (b * u * b⁻¹) • X = X := by rw [mul_smul, inv_smul_eq_iff.mpr hb.symm,mul_smul,h,hb]
end Ink
variable {z : Archive} {s : Slot} {p : HPrime} {m : (NSA.fixed ℕ)} {D : Rotor z.Spect m} {t : (NSA.fixed ℝ)}
namespace Ink.Shot
variable (h : Shot z s p)
include h
variable (T : Torch z)
variable [PlaceAPI]
set_option synthInstance.maxSize 2048 in
lemma key (v : D.Valid t) (w : D.Sized) (large : OAI_S2Pin.NumberTheory.RankCircuits.Growth.Much (2) (p.num * depth z s p) (m * D.θ))
    {r} (per : D.Periodic p r) {o} (ho : hpFree D.strip o) :
    ∃ u, h.Key T D o r u := by
  obtain ⟨u,A,seat,code,fixed⟩ := h.seats v w ho
  let b := h.grip T D.k r
  refine ⟨b * u * b⁻¹, ?_, fixed_conj u b (h.grip_ramp ..) (h.seat_ramp seat), ?_, ?_⟩
  · have sort : b • (lens z s p) (D.sorted z s o) = (lens z s p) (D.sorted z s o) := by
      rw [h.sorted v,act_add,act_scale,h.grip_ramp,h.grip_stripe _ _ _ (v.ink _)]
    rw [mul_smul, inv_smul_eq_iff.mpr sort.symm,mul_smul,code]
    unfold b grip
    rw [mul_smul,
      ← nd_act (h.deck.yaw T D.k), smul_inv_smul,h.gate]
    exact h.blackout v w T per large
  · intro f pf ord
    rw [h.stripe pf]
    exact fixed_conj u b (h.grip_stripe _ _ _ pf) (fixed f pf ord)
  · intro F q hq
    dsimp only
    rw [mul_smul,inv_smul_smul,mul_smul,nd_act]
    exact h.seat_lamp F hq seat
end Ink.Shot
end OAI.NumberTheory.RankCircuits
end
end
end
section
-- SPDX-License-Identifier:Apache-2.0
-- openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2
namespace OAI.NumberTheory
noncomputable section
section
namespace RankCircuits.Archive
open Square Igneous NSA Ramp XTR Tunnel Bisque Bisque.Relay
local instance (a:Archive) [a.main.C.FullStock]:a.Paver:=avenue a
theorem bisq (z:Archive) [z.main.C.FullStock] [PlaceAPI] [SQ.Passage]
  [Rails] [z.Ukulele] (strings:z.HasStrings)
  (album:Album z.main (ticket z.E))
  (middle:∀ h:Horn z.E z.Z,Glost h):
  ∃ _:z.Printer,
   z.PrinterOK∧z.Weld ∧
   (∀ x,z.Gobo (actorTag z.E) (z.enact x)) ∧
   (∀ s (l:Low s) x,z.Visible l (z.Zdrop (z.enact x))) ∧
   z.ClearHarp z.seed ∧
   Nonempty z.Lacquer∧z.Forte:=by
 have:=ticket_testable z.E
 obtain ⟨r⟩:=z.avenue_album album
 have:=z.avenue_OK strings r
 obtain ⟨p⟩:=Bisque.lower r
 obtain ⟨pot,g⟩:=middle p.horn
 let s:Smelt z:=⟨p,pot,g⟩
 refine ⟨printer,printer_ok,weld,gobo,?_,?_,⟨lacquer⟩,forte⟩
 · intro i l x
   exact s.heat Fire.low (z.visible_kiln l) (z.visible_raw l) _ (uniform_print x)
 · rw [← Fire.shed_high z z.seed]
   refine s.heat Fire.high z.kiln_clearHarp ?_ _ (uniform_print z.seedCast)
   intro u hu a b
   rw [Fire.shed_high]
   exact z.clear_raw u hu a b
end RankCircuits.Archive
end
section
namespace RankCircuits.DeskTheory.Proof
open Config Clock Filter
open scoped Topology NumberField
variable {S:Scene} {K:Type} [Field K] [NumberField K] {C:Costs S K}
variable {Ω Ω' α β:Type}
open Spectrum
variable {v:FinPlace K}
open Flow (Test Read Ctx Request)
open Kit
variable [WAPI] {k:Kit C}
namespace Estate
variable (E:Estate k) [Finite Ω] [Nonempty Ω] {x:Reel C Ω α} {T:Config S K α}
lemma promote (hx:x.Stock) (v:FinPlace K):
  (hx.world (E.arena v)).Carries id ((k.desk hx.promote).world v) id:=
 (hx.watches _).flight hx.promote.toStock (E.watch hx.promote v)
lemma intermediate (hx:x.Stock) (hT:T.Good) (v:FinPlace K):
  ((hx.attach hT).world (E.arena v)).Carries id ((k.desk (hx.upgrade hT)).world v) id:=
 E.promote (hx.attach hT) v
include E
lemma upgrade (hx:x.Ready) (hT:T.Good):
  (k.desk hx).Carries id (k.desk (hx.upgrade hT)) id:=fun v =>
 ((E.watch hx v).attach ((hx.attach hT).watches _)).trans (E.intermediate hx.toStock hT v)
end Estate
end RankCircuits.DeskTheory.Proof
end
section
namespace RankCircuits.DeskTheory.Proof
open Config Clock Filter
open scoped Topology NumberField
variable {S:Scene} {K:Type} [Field K] [NumberField K] {C:Costs S K}
variable {Ω Ω' α β:Type}
open Spectrum
variable {v:FinPlace K}
open Flow (Test Ctx)
section
variable {P:Setup K S} [Flow.Laws P.flow]
lemma Q_injective (x:Desk P α) (v) {d:ℝ} (hd:0≤ d)
  {f:α→β} (inj:Function.Injective f):
  x.ctx.Q v 0 (.exact d f)=d*x.e:=by
 change _=d*x.ctx.ent id
 rw [x.ctx.ent_inj Function.injective_id,Finset.mul_sum,
  x.ctx.Q_exact_inj v 0 (fun _=>hd) inj]
 simp
lemma quiet_of_sound [World.Rules S v.1] (x:Desk P α)
  (s:Sound x.ctx v 0 0 0 (x.world v)) (q:(x.world v).Quiet id):
  x.e=0:=by
 have:=x.finite
 let:=Fintype.ofFinite α
 let n:=Fintype.card α
 let σ:α ≃ Fin n:=Fintype.equivFin α
 let f:α→ℤ:=fun i=>(σ i).val
 have inj:Function.Injective (fun i=>(f i:ZMod (v.1.val^n))):=by
  have val (i):(f i:ZMod (v.1.val^n)).val=(σ i).val:=by
   rw [show (f i:ZMod (v.1.val^n))=((σ i).val:ℕ) by simp [f]]
   exact ZMod.val_natCast_of_lt ((σ i).isLt.trans (Nat.lt_pow_self v.1.property.one_lt))
  intro i j e
  exact σ.injective (Fin.ext (by rw [← val,← val];exact congrArg ZMod.val e))
 let F:=Classical.ofNonempty (α:=Frame S)
 let b:Band:=⟨1,v.1.val,one_pos,by exact_mod_cast v.1.property.one_lt⟩
 obtain ⟨d,hd,h⟩:=World.Rules.quiet_hit (fun i=>(f i:Ainf v.1))
  (bandLabel F b n) (q (fun i=>(f i:Ainf v.1)) n)
 have cost:=s.add_digit 0 d F b n f (one_mul _) hd.le (by rw [sub_zero];exact h)
 rw [add_zero,zero_add,Flow.Ctx.Q_zero,Q_injective x _ hd.le inj] at cost
 exact le_antisymm (nonpos_of_mul_nonpos_right cost hd) x.e_nonneg
end
open Kit
namespace Estate
variable [WAPI] {k:Kit C} (E:Estate k)
include E
lemma single (d:Desk k.setup α) (v:FinPlace K):
  Sound d.ctx v 0 0 0 (d.world v):=by
 let:Flow.Laws k.setup.flow:=k.flow_laws
 let p:=(st d).reel.console
 have q:p.Prices (E.arena v) (d.ctx.Q (some v) 0):=by
  rw [funext (Q_single d (some v)),E.lab v]
  exact (st d).ready.console_prices (E.arena v)
 apply q.sound (c:=d.ctx) (p:=p) (st d).ready.console _ (E.forward d v)
 · exact fun _=>World.Carries.refl _ id
 · intro i
   exact (eventually_ge 0).mono fun _ hr=>(st d).ready.ported hr
 · have e:p.run (v:=v) 0=(st d).reel.bare:=funext p.run_zero
   rw [e]
   exact E.see d v
lemma sound (c:Ctx k.setup.flow) (v:FinPlace K) (s) (t) (h)
  (hh:∀ i,h≤ s i):
  ∃ w,Sound c v s t h w:=by
 let:Flow.Laws k.setup.flow:=k.flow_laws
 let x:=rig c s
 have run:=rig_run c s
 let p:=x.panel h
 have g:p.Valid:=run.panel h
 have q:p.Prices (E.arena v) (c.Q (some v) s):=by
  rw [funext (Q_eq c (some v) s),E.lab v]
  exact run.panel_prices (E.arena v) (rig_anchor c hh)
 obtain ⟨w,sw⟩:=Sees.exists_world (E.arena v)
  (p.run_light t (run.panel_light h)) (g.open t)
 have add:=Eventually.of_forall (f:=horizon) (x.panel_run_add h t)
 refine ⟨w,q.sound g sw (sw.forward (rig_behind c s) add) ?_ ?_⟩
 · intro i
   exact (E.see (c.desk i).2 v).sees sw add (rig_inlet c s i)
 · intro i
   filter_upwards [eventually_ge 0] with r hr
   exact (rig_start c s i hr).add
theorem probing:Probing k.setup where
 single:=E.single
 sound:=E.sound
 quiet d v:=
  letI:Flow.Laws k.setup.flow:=k.flow_laws
  quiet_of_sound d (E.single d v)
 cold:=cold_limit
 scale:=cold_scale
end Estate
end RankCircuits.DeskTheory.Proof
end
section
namespace RankCircuits.Igneous.Freeze
open NSA Growth ScaleSeq
open EC Crystal.Deck Harp Square
variable {E:Env} {z:Archive}
set_option synthInstance.maxSize 2048 in
structure Clearance (U:z.main.branch):Prop where
 price:Growth.Much (2) (z.main.priceB U) (z.main.d.v)
 full:∀ σ,NF.Full (U σ)
 unit:∀ {p},TestPrime z.E p→∀ σ,z.k.UnitAt p (U σ)
namespace Clearance
variable {U V:z.main.branch} (h:Clearance U) (g:Clearance V)
theorem ready (h:Clearance U):z.main.ReadyPilot U:=by
 refine ⟨?_,h.full⟩
 have d:=Much.abs_lt h.price
 rw [abs_of_pos z.main.d.v_pos] at d
 exact (le_abs_self _).trans d.le
theorem cheap (h:Clearance U):z.main.CheapB U:=h.ready.cheap
open ShelfModel Transfer Filter
set_option maxHeartbeats 1500000 in
private theorem integral_pair {k:NF} {I:Obj} [f:HFinite I] {A B:k.mat I I} {p}
  (a:k.IntegralAt p A) (b:k.IntegralAt p B):k.IntegralAt p (A*B):=by
 obtain ⟨j,K,L,hk,hl⟩:=pair_rep_hy k I
 obtain ⟨r,P,hp⟩:=(rep_std j Nat.Primes).exists_rep p
 have u:=NF.rep_mat (hk.reidx r) (hl.reidx r) (hl.reidx r)
 obtain ⟨v,X,hx⟩:=u.exists_rep A
 obtain ⟨w,Y,hy⟩:=(u.reidx v).exists_rep B
 obtain ⟨t,_,ht⟩:=reindex_of_eventually ((rep_finite (((hl.reidx r).reidx v).reidx w)).mp f.out)
 have m:=(((hk.reidx r).reidx v).reidx w).reidx t
 have n:=(((hl.reidx r).reidx v).reidx w).reidx t
 have q:=((hp.reidx v).reidx w).reidx t
 have x:=(hx.reidx w).reidx t
 have y:=hy.reidx t
 apply (FlightRep.ia m n q (NF.rep_mmul m n n n x y f.out ht)).mpr
 filter_upwards [(FlightRep.ia m n q x).mp a,(FlightRep.ia m n q y).mp b] with i ha hb
 letI:=ht i
 letI:=Fintype.ofFinite (L (r (v (w (t i)))))
 intro e l d
 rw [Matrix.mul_apply,map_sum]
 apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one
 intro c _
 rw [map_mul,norm_mul]
 exact (mul_le_of_le_one_left (norm_nonneg _) (ha e l c)).trans (hb e c d)
set_option maxHeartbeats 1000000 in
private theorem pairApply97 (U V:z.main.branch) (σ:z.main.k.Gal):
  (U*V) σ=U σ*V σ:=by
 obtain ⟨j,_,_,_,_,g,l,u,v,d⟩:=FlightRep.getB z.main.toParams U V
 obtain ⟨r,_,h⟩:=(NF.rep_Gal g).exists_rep σ
 have k:=g.reidx r
 have t:=l.reidx r
 have m:=NF.rep_mat k t t
 have a:=NF.rep_Gal k
 have x:=u.reidx r
 have y:=v.reidx r
 let e:=fun i=>d (r i)
 exact (rep_ieval a m (FlightRep.mulB k t x y z.main.finite.out e) h).unique
  (NF.rep_mmul k t t t (rep_ieval a m x h) (rep_ieval a m y h) z.main.finite.out e)
private theorem unit_pair {k:NF} {I:Obj} [HFinite I] {A B:k.mat I I} {p}
  (a:k.UnitAt p A) (b:k.UnitAt p B):k.UnitAt p (A*B):=by
 have f:=a.1.prod_facts b.1
 exact ⟨f.1,integral_pair a.2.1 b.2.1,f.2 ▸ integral_pair b.2.2 a.2.2⟩
include h g in
theorem mul:Clearance (U*V):=by
 have e:=pairApply97 (z:=z) U V
 refine ⟨?_,fun σ=>(e σ).symm ▸ ((h.full σ).prod_facts (g.full σ)).1,fun t σ=>?_⟩
 · refine Grow.trans_much (Grow.of_abs_le ?_) (Much.add h.price g.price)
   rw [abs_of_nonneg (z.main.priceB_nonneg _)]
   exact (z.main.priceB_mul U V).trans (le_abs_self _)
 rw [e]
 exact unit_pair (h.unit t σ) (g.unit t σ)
open HX
include h g in
theorem pilot_mul {s} (hs:z.main.Live s):
  z.main.pilot s (U*V)=z.main.pilot s U*z.main.pilot s V:=by
 apply Obj.Iso.hom_injective
 rw [Obj.Iso.hom_mul,z.main.pilot_hom hs h.ready,z.main.pilot_hom hs g.ready,
  z.main.pilot_hom hs (h.mul g).ready,z.main.br_mul hs h.cheap g.cheap]
 rfl
end Clearance
theorem Safe.clearance (T:Torch z) {u:Swarm z} (h:Safe u):
  Clearance (T.branch u) where
 price:=by
  have cap {i j:ℕ} (l:i≤ j):(QS j).Mod (Q i):=
   (Scale.of_le (h:=Q_below i)).mp (QS_strictMono.monotone l)
  have a:(QS 200000000).Mod (fee z.E):=
   (fee_size z.E).2.grow.weaken.trans (cap (by decide))
  have b:(QS 200000000).Mod (fee z.E/Q 1000000000):=by
   refine Grow.trans (Grow.of_abs_le ?_) a
   rw [abs_div,abs_of_pos (Q_pos _)]
   exact div_le_self (abs_nonneg _) (by simpa [abs_of_pos (Q_pos _)] using (Q_large 1000000000).2.abs_lt.le)
  have c:=(cap (by decide:100000000≤200000000)).add b
  intro q
  apply (Grow.trans_much c (Scale.lt_def.mp z.main.gaps_d.1))
  refine q.weaken.trans (Grow.of_abs_le ?_)
  rw [abs_of_nonneg (z.main.priceB_nonneg _)]
  exact (Signal.price T h).trans (le_abs_self _)
 full:=Signal.full T h
 unit hp σ:=by
  have c:=h.cooled hp
  have e:T.branch u⁻¹*T.branch u=1:=by
   rw [T.branch_comm,← T.branch_mul,c.mul_inv,T.branch_one]
  refine .linv ?_ (c.integral T hp σ) (c.inv.integral T hp σ)
  rw [← Clearance.pairApply97 (z:=z),e]
  exact iconst_apply _ _
def PMBranch (U:z.main.branch):Prop:=
 ∀ σ,∃ f,U σ=z.k.pm f
namespace PMBranch
open NSA.Pin27 NSA.ShelfModel NSA.Transfer NF FlightRep Filter
variable {U:z.main.branch} (h:PMBranch U)
include h
theorem ok:z.main.OkB U:=fun σ=>by
 obtain ⟨f,e⟩:=h σ;rw [e];exact z.k.ok_pm _
theorem height:z.main.htB U≤0:=by
 have l (σ):NF.ht (U σ)≤0:=by obtain ⟨f,e⟩:=h σ;rw [e,z.k.ht_pm]
 unfold Params.htB
 apply div_nonpos_of_nonpos_of_nonneg _ z.main.on_n.1.le
 obtain ⟨j,k,I,a,b⟩:=pair_rep_hy z.k z.main.L
 obtain ⟨r,x,f⟩:=(rep_arr (NF.rep_Gal a) (NF.rep_mat a b b)).exists_rep U
 obtain ⟨s,y,u⟩:=(rep_std r.stage ℝ).exists_rep (0:Hy ℝ)
 have p:=(a.reidx r).reidx s
 have q:=(b.reidx r).reidx s
 have e:=NF.rep_Gal p
 have v:=f.reidx s
 have c:=(tr_all _ _ (fun σ=>NF.ht (U σ)≤0)
  (fun i σ=>rowHt (x (s i) σ)≤ y i) e (fun _ w _ hw =>
   ple (NF.rep_ht (p.reidx w) (q.reidx w) (q.reidx w)
    (rep_ieval (e.reidx w) ((NF.rep_mat p q q).reidx w) (v.reidx w) hw)) (u.reidx w))).mp l
 exact (ple (NF.rep_heightAll p q v) u).mpr (c.mono fun _ m=>ciSup_le m)
omit h in
private theorem pm_integral {k:NF} {I:Obj} {p} (f:HPerm I):
  k.IntegralAt p (k.pm f):=by
 obtain ⟨j,_,_,_,g,l,m⟩:=reps₃ k I p
 obtain ⟨r,_,u⟩:=(rep_mat g l l).exists_rep (k.pm f)
 have a:=g.reidx r
 have b:=l.reidx r
 apply (ia a b (m.reidx r) u).mpr
 filter_upwards [(rep_OK a b b u).mp (k.ok_pm f)] with i e
 exact fun v i j=>finEmb_norm_le_one v ⟨_,e i j⟩
theorem clearance:Clearance U where
 price:=by
  have e:=le_antisymm ((z.main.priceB_le h.ok).trans h.height) (z.main.priceB_nonneg U)
  rw [e]
  exact fun l=>z.main.d.v_pos.ne' l.eq_zero
 full σ:=by obtain ⟨f,e⟩:=h σ;rw [e];exact z.k.full_pm _
 unit _ σ:=by
  obtain ⟨f,e⟩:=h σ;rw [e]
  exact .linv (by rw [← NF.pm_mul,inv_mul_cancel,NF.pm_one])
   (pm_integral f) (pm_integral f⁻¹)
open HX
variable [PlaceAPI]
theorem freight {s:Slot} (hs:s.Mod z.main.u):
  z.main.Freight s (z.main.pilot s U).hom (z.main.frostFee s):=by
 rw [z.main.pilot_hom (z.main.live hs) h.clearance.ready]
 simpa using Station.Freight.br hs h.ok le_rfl z.main.u.mod_zero (AlmostLE.of_le h.height)
end PMBranch
end RankCircuits.Igneous.Freeze
end
section
namespace RankCircuits.PF
open OAI.NumberTheory.Transcendence.Tensor
open Real (log exp)
open Filter Topology
variable {S:Scene} {K:Type} [Field K]
open OAI.NumberTheory.ExtendedRiemannHypothesis Set
open scoped Classical
namespace Chart
variable (C:Chart S)
lemma near [Price.Geometry]
  {v:AbsoluteValue K ℝ} {W} (p:Price W v) (h:C.Sound p.d 0)
  (x:S.Site) (hx:C.Ready x):
  p.d (C.name x) (.inl (C.visible x))^2≤20*C.ε*C.R:=by
 rcases em (x∈range S.core) with ⟨y,rfl⟩|hoff
 swap
 · rw [C.name_off x hoff,p.d_self]
   have:0< C.R:=by linarith [C.big]
   have:=C.pos
   norm_num;positivity
 let z:C.H:=⟨y,hx (mem_range_self _)⟩
 let b:=C.visible (S.core z)
 rw [C.name_core z z.prop]
 let d:=p.d C.l C.r
 have lo:C.A≤ d:=h.length.1
 have hi:d≤3*C.R:=h.length.2
 have left:p.d C.l (.inr z)≤ y+C.R:=by simpa using! h.left z
 have right:p.d (.inr z) C.r≤ d - (y+C.R):=by simpa using! h.right z
 have line:OnLine p C.l C.r (.inr z) (y+C.R):=by
  constructor <;> linarith [p.d_triangle C.l (.inr z) C.r]
 have low:-C.R< y:=C.lo z
 have high:y< C.R - 1:=C.hi z
 have be:b.val=S.core y:=C.visible_val _ (C.named z)
 have dl:C.d C.L b=dist (-C.R) y:=C.exact_d _ _ _ (by rw [be];exact .core _ _)
 have du:C.d b C.U=dist y C.R:=C.exact_d _ _ _ (by rw [be];exact .core _ _)
 have lbd:p.d C.l (.inl b)≤ y+C.R+2*C.ε:=by
  have:=h.visible C.L b;rw [dl,Real.dist_eq] at this
  unfold l
  rw [abs_of_nonpos (show -C.R-y≤0 by linarith)] at this
  linarith only [(abs_le.mp this).2,C.pos]
 have rbd:p.d (.inl b) C.r≤ d - (y+C.R)+2*C.ε:=by
  have:=h.visible b C.U;rw [du,Real.dist_eq] at this
  change |p.d (.inl b) C.r - _|≤_ at this
  rw [abs_of_nonpos (show y-C.R≤0 by linarith)] at this
  unfold A at lo
  linarith only [(abs_le.mp this).2,lo,C.pos]
 apply (line_stable p (C.Apos.trans_le lo) line (by linarith [C.pos]) lbd rbd).trans
 nlinarith only [mul_le_mul_of_nonneg_right hi C.pos.le,
  mul_le_mul_of_nonneg_left (show C.ε≤ C.R by linarith [C.big,C.small]) C.pos.le,
  mul_nonneg C.pos.le (show 0≤ C.R by linarith [C.big])]
end Chart
def second:Ultrafilter ℕ:=Ultrafilter.of atTop
lemma second_top:second.toFilter≤ atTop:=Ultrafilter.of_le _
def Atlas.double (M:Atlas S):Ultrafilter (Chart S × ℕ):=
 M.u.bind (fun C=>second.map (Prod.mk C))
abbrev Atlas.f (M:Atlas S):=M.double.toFilter
lemma Atlas.ev (M:Atlas S) {p:Chart S × ℕ→Prop}:
  (∀ᶠ i in M.f,p i) ↔ ∀ᶠ C in M.u.toFilter,∀ᶠ n in second.toFilter,p (C,n):=Iff.rfl
namespace Atlas
variable (M:Atlas S)
lemma eventually {p:Chart S × ℕ→Prop}
  (h:∀ C,∀ᶠ n in atTop,p (C,n)):∀ᶠ i in M.f,p i:=
 M.ev.mpr (.of_forall fun C=>(h C).filter_mono second_top)
lemma snd:Tendsto Prod.snd M.f atTop:=
 fun _ h=>M.eventually (fun _=>h)
lemma fst:Tendsto Prod.fst M.f M.u:=
 fun _ h=>M.ev.mpr (Eventually.mono h fun _ hi=>.of_forall fun _=>hi)
lemma ready (x:S.Site):∀ᶠ i in M.f,i.1.Ready x:=
 (M.fst.eventually (M.hidden x.1)).mono fun _ h _=>h
lemma tendsto {g:Chart S × ℕ→ℝ} {r}
  (h:∀ C,Tendsto (fun n=>g (C,n)) atTop (𝓝 r)):Tendsto g M.f (𝓝 r):=
 fun _ hs=>M.eventually (fun C=>(h C).eventually hs)
lemma vanish (g:Chart S→ℝ):
  Tendsto (fun i=>g i.1/N i.2) M.f (𝓝 0):=
 M.tendsto fun C=>(tendsto_const_nhds (x:=g C)).div_atTop large_N
lemma shift:Tendsto (fun i=>i.1.shift i.2) M.f (𝓝 0):=
 M.tendsto fun C=>(tendsto_const_nhds (x:=10*C.R)).div_atTop ((tendsto_pow_atTop (by decide:(2:ℕ) ≠ 0)).comp large_N)
end Atlas
structure Trail (S:Scene) (a:Air K) (c:ℝ) where
 p (C:Chart S) (n:ℕ):LocalPrice C a c n
 sound (C:Chart S):∀ᶠ n in atTop,C.Sound (p C n).dist (η n)
namespace Trail
variable {a:Air K} {c:ℝ} (T:Trail S a c)
lemma cool_chart (C:Chart S):
  ∃ W:Finset C.Site→ℝ,∃ p:Price W (trivAV a.L),
   C.Sound p.d 0∧∀ x y,Tendsto (fun n=>(T.p C n).dist x y) second (𝓝 (p.d x y)):=by
 have ev:=(T.sound C).filter_mono second_top
 have hb (x:C.Site):∃ B,∀ᶠ n in second.toFilter,(T.p C n).dist (.inl C.L) x≤ B:=by
  cases x with
  | inl x =>
    refine ⟨C.d C.L x+C.ε,ev.mono (fun n h=>?_)⟩
    linarith only [(abs_le.mp (h.visible C.L x)).2]
  | inr x =>
    refine ⟨x+C.R+1,?_⟩
    filter_upwards [ev,(small_η.mono_left second_top).eventually
     (ge_mem_nhds zero_lt_one)] with n h hn
    linarith only [h.left x,hn]
 have tk:Tendsto (fun n=>c/date n) second (𝓝 0):=
  (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp large_date)).mono_left second_top
 obtain ⟨W,p,t⟩:=cool a.arch second (T.p C) tk _ hb
 have u:=small_η.mono_left second_top
 refine ⟨W,p,⟨?_,?_,?_,?_⟩,t⟩
 · exact fun x y=>le_of_tendsto ((t ..).sub_const _).abs (ev.mono fun _ h=>h.visible x y)
 · exact fun x y=>le_of_tendsto_of_tendsto ((t ..).sub_const _).abs
    (u.const_mul _) (ev.mono fun _ h=>h.core x y)
 · exact fun x=>le_of_tendsto_of_tendsto (t ..) (u.const_add _) (ev.mono fun _ h=>h.left x)
 · exact fun x=>le_of_tendsto_of_tendsto (t ..) (((t ..).sub_const _).add u)
    (ev.mono fun _ h=>h.right x)
variable (M:Atlas S)
lemma hidden_near [Price.Geometry] (x:S.Site):
  Tendsto (fun i=>(T.p i.1 i.2).dist (i.1.name x) (.inl (i.1.visible x)))
   M.f (𝓝 0):=by
 refine Metric.tendsto_nhds.mpr fun δ hδ=>M.ev.mpr ?_
 filter_upwards [M.hidden x.1,M.precise (δ^2/30) (by positivity)] with C h hid
 obtain ⟨_,p,hp,t⟩:=T.cool_chart C
 refine (t _ _) (U:=Metric.ball 0 δ) (Metric.isOpen_ball.mem_nhds ?_)
 rw [Metric.mem_ball,Real.dist_eq]
 have hi:=C.near p hp x (fun _=>h)
 rw [sub_zero]
 by_contra! he
 have hsq:=pow_le_pow_left₀ hδ.le he 2
 rw [sq_abs] at hsq
 nlinarith only [hsq,hi,hid,sq_pos_of_pos hδ]
lemma sound_ev:∀ᶠ i in M.f,i.1.Sound (T.p i.1 i.2).dist (η i.2):=
 M.eventually T.sound
lemma step [Price.Geometry] {x y:S.Site} {r} (h:Scene.Step x y r):
  Tendsto (fun i=>(T.p i.1 i.2).dist (i.1.name x) (i.1.name y))
   M.f (𝓝 r):=by
 refine Metric.tendsto_nhds.mpr fun δ hδ=>?_
 have hd:=ge_mem_nhds (by positivity:0<δ/4)
 filter_upwards [T.sound_ev M,M.fst.eventually (M.visible x),M.fst.eventually (M.visible y),
  (T.hidden_near M x).eventually hd,(T.hidden_near M y).eventually hd,
  M.fst.eventually (M.precise (δ/4) (by positivity))]
 rintro ⟨C,n⟩ hp hx hy h1 h2 hr
 have ex:=C.exact_d (C.visible x) (C.visible y) r
  (by rw [C.visible_val x hx,C.visible_val y hy];exact h)
 have hi:=hp.visible (C.visible x) (C.visible y)
 dsimp only at *
 rw [ex] at hi
 rw [Real.dist_eq]
 have hv:=pair_diff _ (T.p C n).dist_comm (T.p C n).dist_triangle
  (C.name x) (C.name y) (.inl (C.visible x)) (.inl (C.visible y))
 have he:=mul_le_mul_of_nonneg_left C.big C.pos.le
 rw [abs_lt];constructor <;> linarith only [h1,h2,hr,hδ,he,C.pos,
  (abs_le.mp hi).1,(abs_le.mp hi).2,(abs_le.mp hv).1,(abs_le.mp hv).2]
end Trail
lemma close_limit {ι:Type*} {l:Filter ι} {f g b:ι→ℝ} {x:ℝ}
  (hg:Tendsto g l (𝓝 x)) (hb:Tendsto b l (𝓝 0))
  (h:∀ᶠ i in l,|f i - g i|≤ b i):Tendsto f l (𝓝 x):=by
 have t:=(squeeze_zero_norm' (f:=fun i=>f i - g i) h hb).add hg
 simpa using t
namespace Trail
variable {a:Air K} {c:ℝ} (T:Trail S a c)
abbrev Index (S:Scene):=Chart S × ℕ
def mark (i:Index S):a.State S c:=a.mark i.1 i.2 (T.p i.1 i.2)
abbrev Also (S:Scene) (a:Air K) (c:ℝ):=
 (i:Index S)→QPrice S.Site a.v a.na (c/date i.2)
def state (q:Also S a c) (i:Index S):a.State S c:=
 ⟨date i.2,date_pos _,q i⟩
variable {M:Atlas S} {q:Also S a c}
def Close (M:Atlas S) (q:Also S a c):=
 ∀ᶠ i in M.f,i.1.Close i.2 (T.p i.1 i.2) (q i)
lemma close_exists [Price.Geometry] [NumberField K] (M:Atlas S) (hv:Valid a c):
  ∃ q,T.Close M q:=by
 have ultra:a.na=true→IsNonarchimedean a.v:=by
  cases hv with
  | base=>exact fun _=>trivAV_ultra _
  | place w =>
    cases w with
    | arch=>intro h;contradiction
    | fin e =>
      have na (F:Type) [NormedField F] [IsUltrametricDist F]:
        IsNonarchimedean (NormedField.toAbsoluteValue F):=
       fun x y=>IsUltrametricDist.norm_add_le_max x y
      exact fun _=>na (Cp e.1)
 have ex (C:Chart S) (n):
   ∃ q,C.Sound (T.p C n).dist (η n)→C.Close n (T.p C n) q:=by
  by_cases h:C.Sound (T.p C n).dist (η n)
  · obtain ⟨q,hq⟩:=C.relocate n _ h ultra (by have:=hv.nn;positivity)
    exact ⟨q,fun _=>hq⟩
  · exact ⟨(T.p C n).pull C.name,fun hp=>(h hp).elim⟩
 choose q h using ex
 exact ⟨fun i=>q i.1 i.2,(T.sound_ev M).mono fun i=>h i.1 i.2⟩
lemma fits [Price.Geometry] (hq:T.Close M q):
  Good (M.double.map (state q)).toFilter:=by
 change Good (map (state q) M.f)
 refine ⟨tendsto_map'_iff.mpr (large_date.comp M.snd),?_,?_,?_⟩
 · intro x y r h
   rw [tendsto_map'_iff]
   have lim:Tendsto (fun i=>2*i.1.shift i.2) M.f (𝓝 0):=by
    simpa using M.shift.const_mul 2
   exact close_limit (T.step M h) lim (by
    filter_upwards [hq,M.ready x,M.ready y] with i hi hx hy
    exact hi.dist hx hy)
 · intro h R
   rw [eventually_map]
   filter_upwards [hq,M.fst.eventually (M.large (R+1))] with i hi he x hx y hy
   have hr:R+1≤ i.1.R:=he
   exact hi.core h x (by constructor <;> linarith [hx.1,hx.2])
    y (by constructor <;> linarith [hy.1,hy.2])
 · intro x y
   rw [tendsto_map'_iff]
   apply squeeze_zero_norm' _ (M.vanish (fun C=>(20*C.R+2)*8))
   filter_upwards [hq,T.sound_ev M,
    M.fst.eventually (M.hidden x),M.fst.eventually (M.hidden y)]
   rintro ⟨C,n⟩ hi hp hx hy
   have h1:=hi.dist (x:=S.core x) (y:=S.core y) (fun _=>hx) (fun _=>hy)
   dsimp only at *
   rw [C.name_core _ hx,C.name_core _ hy] at h1
   have h2:=hp.core ⟨x,hx⟩ ⟨y,hy⟩
   dsimp only at h2
   have ey:|(q (C,n)).dist (S.core x) (S.core y) - dist x y|≤2*C.shift n+2*η n:=by
    rw [Real.dist_eq]
    rw [abs_le];constructor <;> linarith only [(abs_le.mp h1).1,(abs_le.mp h1).2,(abs_le.mp h2).1,(abs_le.mp h2).2]
   simp only [Function.comp_apply,state,Real.norm_eq_abs,abs_mul]
   have ln:=Real.log_nonneg (by exact_mod_cast date_pos n:1≤(date n:ℝ))
   rw [abs_of_nonneg ln]
   apply (mul_le_mul ey (log_date n) ln (by have:=C.shift_pos n;have:=ηpos n;positivity)).trans
   unfold Chart.shift η
   have:1≤ N n:=by unfold N;linarith
   field_simp
   nlinarith [one_le_pow₀ this (n:=2)]
lemma action_near (hq:T.Close M q) (m:Menu S K) (j:Option m.I):
  Tendsto (fun i =>
   m.action a.σ (T.mark i) j - m.action a.σ (state q i) j) M.f (𝓝 0):=by
 cases j with
 | none=>simp [Menu.action]
 | some j =>
   let g:=m.card j
   obtain ⟨b,hb⟩:=g.format_date
   apply squeeze_zero_norm' _ (M.vanish (fun C=>g.rate*(10*C.R)*b))
   filter_upwards [hq,M.snd.eventually hb,
    eventually_all.mpr (fun d=>M.ready (g.site d))]
   rintro ⟨C,n⟩ hi hn h
   let r:=g.round (date n)
   have hcost:=hi.real r.lay (a.σ ∘ r.tensor) g.site h
   change ‖g.play _ _ - g.play _ _‖≤_
   simp only [Card.play,mark,Air.mark,state,add_sub_add_left_eq_sub,← mul_sub,
    Real.norm_eq_abs,abs_mul,abs_of_pos g.pos]
   rw [abs_sub_comm]
   apply (mul_le_mul_of_nonneg_left (hcost.trans
    (mul_le_mul_of_nonneg_left hn (C.shift_pos n).le)) g.pos.le).trans
   dsimp only [Chart.shift]
   apply le_of_eq
   have:=Npos n
   field_simp
lemma near (hq:T.Close M q) (m:Menu S K):
  Tendsto (fun i=>m.play a.σ (T.mark i) - m.play a.σ (state q i)) M.f (𝓝 0):=by
 refine Metric.tendsto_nhds.mpr fun δ hd=>?_
 filter_upwards [eventually_all.mpr fun j =>
  Metric.tendsto_nhds.mp (T.action_near hq m j) (δ/2) (by positivity)] with i hi
 simp only [Real.dist_eq,sub_zero] at *
 have left:m.play a.σ (T.mark i)≤ m.play a.σ (state q i)+δ/2:=
  ciSup_le (fun j=>by linarith only [(abs_lt.mp (hi j)).2,m.le_play a.σ (state q i) j])
 have right:m.play a.σ (state q i)≤ m.play a.σ (T.mark i)+δ/2:=
  ciSup_le (fun j=>by linarith only [(abs_lt.mp (hi j)).1,m.le_play a.σ (T.mark i) j])
 rw [abs_lt];constructor <;> linarith
lemma representative [NumberField K] [Price.Geometry] (M:Atlas S) (h:Valid a c):
  ∃ p:a.Rep S c,∀ m:Menu S K,
   Tendsto (fun i=>m.play a.σ (T.mark i)) M.f (𝓝 (m.eval a.σ p)):=by
 obtain ⟨q,hq⟩:=T.close_exists M h
 let p:a.Rep S c:=⟨_,T.fits hq⟩
 refine ⟨p,fun m=>?_⟩
 have t:Tendsto (fun i=>m.play a.σ (state q i)) M.f (𝓝 (m.eval a.σ p)):=
  tendsto_map'_iff.mp (m.tendsto a.σ p h.mode)
 simpa using (T.near hq m).add t
end Trail
end RankCircuits.PF
end
section
namespace RankCircuits
open NSA Growth ScaleSeq Square Igneous Freeze HX HX.Obj VF Assembly Pas
namespace Assembly.Cab
variable [PlaceAPI]
variable {z:Archive}
open Shore
variable {F:Cab z} {s:Slot} {p:HPrime} {q r:HParam}
variable {e:(fixed Nat)}
namespace Sonar
open Compression
variable (h:F.Sonar s p e q)
omit [PlaceAPI] in
private lemma mantle_hitch (z:Archive) (p:HPrime) (P):
  Mantle (z.hitch p P):=
 Ink.Shot.mantle_hitch (z:=z) (p:=p) P
lemma bye_seat (P):Bye ((z.main.engrave s p e) (F.lamp s q)) (h.ear.helm.seat P):=by
 rw [← h.post.steam F h.ns]
 exact (h.post.boiler F h.ns).mantle (mantle_hitch z p P)
lemma bye_shift {m} {x:HP z.Spect (HFin m)} {t} (ht:hpFree x t):
  Bye ((z.main.engrave s p e) (F.lamp s q)) (h.ear.helm.shift x t).hom:=by
 rw [h.ear.covers.shift trivial trivial ht]
 exact h.bye_seat _
variable {m:(fixed Nat)} (x:HP z.Spect (HFin (2*m)))
lemma bite_fite (pos:0< m) (hv:Vol (2*m)) (thin:p.nat*e≤ m+1) (t:(fixed Int)):
  Growth.AlmostLE (2) (bite ((h.ear.fite F.torch) x (iconst _ t) • ((z.main.engrave s p e) (F.lamp s q))) ((z.main.engrave s p e) (F.lamp s q))) (
     bite ((h.ear.fite F.torch) (smallAxis x) (bitShift x) • ((z.main.engrave s p e) (F.lamp s q))) ((z.main.engrave s p e) (F.lamp s q))):=by
 obtain ⟨A,B,eq⟩:=h.ear.fite_compress F.torch x t e (h.post.landing.vl_depth e) thin
 exact bite_factor h.skid.toLoft
  (a:=⟨h.ear.helm.seat _,vl_seat_den h.post.landing e
   (by first | positivity | solve_by_elim [pow_pos,mul_pos,div_pos]) hv⟩) (h.bye_seat _) (h.bye_shift (.const x t))
  (h.bye_shift (free_bitShift x)) (h.bye_seat A) (h.bye_seat B) eq
omit [PlaceAPI] in
private lemma nn97 (n:fixed ℕ):0≤(n:fixed ℝ):=trop_hnatCast n
omit [PlaceAPI] in
private lemma volume97 {n:fixed ℕ} (hn:(n:fixed ℝ)≤ volLong):Vol n:=by
 refine Grow.trans (Grow.of_abs_le ?_) vol_volLong
 rw [abs_of_nonneg (nn97 n),abs_of_nonneg (nn97 volLong)]
 exact hn
omit [PlaceAPI] in
set_option maxHeartbeats 900000 in
private lemma tiny97 (good:s.Good gS) (u:fixed ℝ)
  (hu:0≤ u) (lim:u≤ volLong):
  Growth.Much 2
   ((drive:fixed ℝ)*u) (shearBase*hsqrt s.a):=by
 have a:0< shearBase:=(expU_large _).1
 have b:=Q_pos 10000000
 have p:0< pencilWidth:=Q_pos _
 have d:0<(drive:fixed ℝ):=by
  simpa using (hintCast_strictMono (α:=ℝ)) drive_pos
 have le:1≤ Q 10000000:=by
  simpa only [abs_one,abs_of_pos b] using (Much.abs_lt (Q_large 10000000).2).le
 have v:u*Q 10000000≤ pencilWidth*Q 10000000^(22:ℕ):=by
  rw [volLong_real] at lim
  apply le_trans (mul_le_mul_of_nonneg_right lim b.le)
  rw [mul_assoc,← pow_succ]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ le (by decide)) p.le
 have l:(drive:fixed ℝ)*u*Q 10000000≤ shearBase:=by
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left v d.le).trans
   ((le_div_iff₀ (mul_pos p (pow_pos b 22))).mp drive_round.2)
 intro g
 have rt:=good.1.1.root24.mul good.1.2.1
 have t:=Grow.mul (Grow.weaken g) rt
 rw [mul_one,← mul_assoc,mul_assoc shearBase,← sq,(trop_hsqrt s.a).2,
  max_eq_left s.a_pos.le,mul_assoc,mul_inv_cancel₀ s.a_pos.ne',mul_one] at t
 have k:=Grow.change t (QS_cmp 1000000).1
 have pos:=lt_of_le_of_ne (mul_nonneg d.le hu) (Ne.symm (Grow.nonzero k a.ne'))
 obtain ⟨n,f⟩:=k
 apply Q_gap (by decide:1000000<10000000)
 refine ⟨n,?_⟩
 rw [abs_one,mul_one,abs_of_pos b]
 rw [abs_of_pos a,abs_of_pos pos,mul_comm _ ((drive:fixed ℝ)*u)] at f
 exact (mul_le_mul_iff_right₀ pos).mp (l.trans f)
private lemma bit_half (lim:(m:(fixed Real))≤ volLong):
  Growth.AlmostLE (2) (bite ((h.ear.fite F.torch) (smallAxis x) (bitShift x) • ((z.main.engrave s p e) (F.lamp s q))) ((z.main.engrave s p e) (F.lamp s q))) (
     3/4*bite ((h.ear.roll F.torch) (smallAxis x) (-(iconst _ (m:(fixed Int)))) • ((z.main.engrave s p e) (F.lamp s q))) ((z.main.engrave s p e) (F.lamp s q))):=by
 have v:=volume97 lim
 have eq:=h.bite_flake (bit_ready x v) (k:=0) LoadsOn.zero
  lim (by simp) (by
   intro i
   have b:=bit_bound x i
   simpa using! tiny97 h.good _ b.1 (b.2.trans lim))
 rw [(h.ear.trio F.torch).gun_zero,one_smul] at eq
 exact AlmostLE.trans (AlmostEq.le (AlmostEq.symm eq)) (bit_prize x v h.skid.toLinen h.skid.tuned
  ((h.ear.trio F.torch).move_zero _))
variable {k t:(fixed Int)}
lemma half (pos:0< m) (lim:((2*m:(fixed Nat)):(fixed Real))≤ volLong)
  (thin:p.nat*e≤ m+1)
  (ht:Growth.Grow (pasFuel) ((t:(fixed Real))) (pencilWidth))
  (hk:Growth.Grow (pasFuel) ((k:(fixed Real))) (shearBase))
  (div:(p.nat:(fixed Int)) ∣ k) (fade:Growth.Much (2) (drive*(t:(fixed Real))+k) ((shearBase*hsqrt s.a))):
  Growth.AlmostLE (2) (bite ((h.ear.roll F.torch) x (-(iconst _ t)) • ((z.main.engrave s p e) (F.lamp s q))) ((h.ear.gun F.torch) (iconst _ k) • ((z.main.engrave s p e) (F.lamp s q)))) (
     3/4*bite ((h.ear.roll F.torch) (smallAxis x) (-(iconst _ (m:(fixed Int)))) • ((z.main.engrave s p e) (F.lamp s q))) ((z.main.engrave s p e) (F.lamp s q))):=by
 have v:=volume97 lim
 have ll:(m:fixed ℝ)≤ volLong:=by
  rw [hnatCast_mul,hnatCast_ofNat] at lim
  linarith only [nn97 m,lim]
 exact AlmostLE.trans (AlmostEq.le (h.bite_flake (.const v x ht) (.const hk) lim
   (by intro i;rw [iconst_apply];exact div)
   (by intro i;rw [iconst_apply,iconst_apply];exact fade))) <|
  AlmostLE.trans (h.bite_fite x pos v thin t) (h.bit_half x ll)
end Sonar
end Assembly.Cab
end RankCircuits
end
section
namespace RankCircuits.DeskTheory.Proof
open Config Clock Filter
open scoped Topology NumberField
variable {S:Scene} {K:Type} [Field K] [NumberField K] {C:Costs S K}
variable {Ω Ω' α β:Type}
open Spectrum
variable {v:FinPlace K}
open Flow (Test Read Ctx Request)
open Kit
variable [WAPI] {k:Kit C}
open scoped RealInnerProductSpace Classical
omit [WAPI] in
lemma flank_width (F:Frame S) (n:F.M) (hn:n ≠ 0) {t:ℝ} (ht:0≤ t):
  gwidth {n+t • F.H,0,n} - gwidth {0,n}≤ t*(flankFee F n+t/(4*‖n‖)):=by
 have unit:‖F.H‖=1:=by
  have sq:‖F.H‖^2=1:=(real_inner_self_eq_norm_sq _).symm.trans (F.inner_H _)
  nlinarith only [sq,norm_nonneg F.H]
 have step:‖t • F.H‖=t:=by
  rw [norm_smul,Real.norm_of_nonneg ht,unit,mul_one]
 rw [Gaussian.width_triangle,Gaussian.perim3,Gaussian.width_pair,dist_zero_right,
  dist_zero_left,dist_comm n,dist_eq_norm,add_sub_cancel_left,step,flankFee]
 have e:=norm_add_sq_real n (t • F.H)
 rw [step,real_inner_smul_right,real_inner_comm,F.inner_H] at e
 have p:0<‖n‖:=norm_pos_iff.mpr hn
 field_simp
 nlinarith only [e,sq_nonneg (‖n+t • F.H‖-‖n‖)]
variable [Finite Ω] [Nonempty Ω] {x:Reel C Ω α}
namespace Reel
omit [WAPI] in
lemma Ready.flank (hx:x.Ready) (F:Frame S) (n:F.M) (hn:n ≠ 0) (f:α→β):
  x.loss (record (F.site n) f)≤ flankFee F n*rangeLog f:=by
 let T:Config S K α:=record (F.site n) f
 let fee (t:ℝ):=(flankFee F n+t/(4*‖n‖))*rangeLog f
 have cont:Continuous fee:=by unfold fee;fun_prop
 rw [show flankFee F n*rangeLog f=fee 0 by simp [fee]]
 apply ge_of_tendsto (cont.continuousWithinAt (s:=Set.Ioi 0) (x:=0))
 filter_upwards [self_mem_nhdsWithin] with t ht
 change 0< t at ht
 have held:∀ᶠ s in horizon,∀ q∈({0,n}:Finset _),
   (x.trial T s).cfg.Holds (F.site q) (f ∘ x.port):=by
  filter_upwards [eventually_ge 0] with s hs
  simp only [Finset.forall_mem_insert,Finset.mem_singleton,forall_eq]
  rw [show F.site 0=0 by exact F.apt.site_zero]
  exact ⟨((hx.ported hs).comp f).add,(holds_record.pull x.port).add_left⟩
 have l:=hx.copy_bound (T:=T) good_record F f _ (Finset.insert_nonempty ..)
  held (n+t • F.H)
 have lower:=hx.slope (T:=record (F.site n) f) good_record t
 rw [shift_record] at lower
 rw [show F.site (n+t • F.H)=Scene.shift t (F.site n) by exact F.apt.site_shift ..] at l
 apply (mul_le_mul_iff_right₀ ht).mp
 unfold fee
 rw [← mul_assoc t _ (rangeLog f)]
 apply (add_le_add_iff_left (x.price .cold T)).mp
 have:=hx.finite
 have:Nonempty α:=Nonempty.map x.port inferInstance
 have nn:0≤ rangeLog f:=
  Real.log_nonneg (by exact_mod_cast (Nat.card_pos (α:=Set.range f)))
 exact lower.trans (l.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right
  (flank_width F n hn ht.le) nn)))
end Reel
namespace Estate
variable (E:Estate k)
include E
lemma flank_reel (hx:x.Ready) (F:Frame S) (n:F.M) (hn:n ≠ 0) (f:α→β):
  ∃ y,Flank (k.desk hx) F n f y:=by
 have hT:(record (K:=K) (F.site n) f).Good:=good_record
 refine ⟨k.desk (hx.upgrade hT),?_⟩
 constructor
 · exact k.dom_of_extension _ _ (hx.upgrade_ext hT)
 · exact E.upgrade hx hT
 · intro t
   exact hx.flank_liquid (F.site n) f (fun w=>good_manifest S K (t w))
 · intro v U i bd e g
   apply (E.intermediate hx.toStock hT v).zero F U i bd (g ∘ f)
   refine Sees.proj_zero ((hx.attach hT).watches (E.arena v)) i (far_ray n e ?_) g
   intro t _
   filter_upwards [Clock.eventually_now t] with s hs
   refine ⟨s.now,hs,?_⟩
   rw [Scene.shift_zero]
   simp only [Reel.bare,Reel.attach_cfg,scale_record,pull_record]
   exact holds_record.add_left
 · rw [desk_e,desk_e]
   exact hx.flank F n hn f
lemma flank (d:Desk k.setup α) (F:Frame S) (n:F.M) (hn:n ≠ 0) (f:α→β):
  ∃ y,Flank d F n f y:=
 E.flank_reel (st d).ready F n hn f
end Estate
end RankCircuits.DeskTheory.Proof
end
section
namespace RankCircuits.DeskTheory.Proof
open Config Clock Filter
open scoped Topology NumberField
variable {S:Scene} {K:Type} [Field K] [NumberField K] {C:Costs S K}
variable {Ω Ω' α β:Type}
open Spectrum
variable {v:FinPlace K}
open Flow (Test Read Ctx Request)
variable [Finite Ω] [Nonempty Ω] {x:Reel C Ω α}
variable {T:Config S K α} {b:Band} {f:α→𝓞 K} {t:ℝ}
def Shutter (b:Band) (t:ℝ) (e:Band):Prop:=
 -1< t∧t<1∧e.a=b.a/(1+t)∧e.b=b.b/(1-t)
lemma shutter_zero (b:Band):Shutter b 0 b:=by simp [Shutter]
lemma planted {A:Spectrum.Arena C v.2} {w:World S v.1 α} (h:(x.attach T).Watches A w)
  (mem:⟨b,f,t,1⟩∈T.sensors)
  {e:Band} (he:Shutter b t e) (F:Frame S) (j:Band) (hj:j.Inside e):
  w.Tag F (F.slab j) v.2 1 f:=by
 apply (w.tag_one F (F.slab_cell j) _ _).mpr
 rw [← norm_eq_zero]
 let word:=(Word.leaf (fun i=>v.2 (f i))).cut F _ (F.slab_cell j)
 suffices w.N word≤0 by
  simpa [World.N,word,Model.Symbol.eval] using this
 rcases he with ⟨ht,ht',ea,eb⟩
 have hp:=neg_lt_iff_pos_add'.mp ht
 have hm:=sub_pos.mpr ht'
 let δ:=min (j.a*(1+t) - b.a) (b.b - j.b*(1-t))
 have pos:0<δ:=
  lt_min (sub_pos.mpr ((div_lt_iff₀ hp).mp (ea ▸ hj.1)))
   (sub_pos.mpr ((lt_div_iff₀ hm).mp (eb ▸ hj.2)))
 have tn:Tendsto Clock.now horizon atTop:=
  tendsto_atTop.2 Clock.eventually_now
 apply le_of_tendsto_of_tendsto (h.atWord word)
  (Real.tendsto_exp_neg_atTop_nhds_zero.comp (tn.atTop_mul_const pos))
 filter_upwards [h.exposed,tn.eventually (eventually_gt_atTop 0)] with s hs hn
 let z:Sensor K Ω:=⟨b,f ∘ x.port,s.now*t,s.now⟩
 dsimp [Session.signal,word]
 rw [Word.map,Word.map]
 refine A.sensor hs.valid (z:=z) ?_ ?_ (hs.held.comp f) F j (s.now*δ) ?_
 · dsimp only [Reel.bare]
   rw [Reel.attach_cfg,sensors_add]
   apply Multiset.mem_add.mpr
   right
   rw [pull,sensors_map,scale,sensors_map]
   refine Multiset.mem_map.mpr ⟨_,Multiset.mem_map.mpr ⟨_,mem,rfl⟩,?_⟩
   simp [z]
 · exact ⟨sub_neg.mpr (mul_lt_of_lt_one_right hn ht'),by
    simpa [add_comm,z,Sensor.plus,mul_add] using mul_pos hn hp⟩
 · intro r hr
   dsimp [z,Sensor.tent,Sensor.plus,Sensor.minus]
   have d₁:δ≤ r*(1+t) - b.a:=
    (min_le_left _ _).trans (by gcongr;exact hr.1.le)
   have d₂:δ≤ b.b - r*(1-t):=
    (min_le_right _ _).trans (by gcongr;exact hr.2.le)
   exact le_min (by linarith [mul_le_mul_of_nonneg_left d₁ hn.le])
    (by linarith [mul_le_mul_of_nonneg_left d₂ hn.le])
set_option maxHeartbeats 600000 in
lemma Estate.plant [WAPI] [IsGalois ℚ K] {k:Kit C} (E:Estate k) (hx:x.Stock)
  (hT:T.Good) (mem:⟨b,f,t,1⟩∈T.sensors)
  {e:Band} (he:Shutter b t e):
  (k.desk (hx.upgrade hT)).Tag e f:=by
 intro v F j hj
 exact World.TagRules.carries_tag ((E.intermediate hx hT v).comp f) (F.slab_cell j)
  ⟨j.a,j.b,subset_rfl⟩ (planted ((hx.attach hT).watches _) mem he F j hj)
end RankCircuits.DeskTheory.Proof
end
section
namespace RankCircuits.DeskTheory.Proof
open Spectrum Filter
open scoped Topology NumberField
open Flow (Test Read Ctx)
variable {K:Type} [Field K] [NumberField K] {S:Scene}
variable {P:Setup K S} {v:FinPlace K} {α β:Type}
namespace SpreadCap
variable {f:α→𝓞 K} {z:α→ZMod v.1.val}
open scoped Pointwise in
lemma hit_tag [Finite α] {w:World S v.1 α} {F:Frame S} {b:Band}
  (hz:∀ i,‖v.2 (f i) - (z i).val‖<1)
  (tag:w.Tag F (F.slab b) v.2 1 f):
  ∀ᶠ d in 𝓝[>] (0:ℝ),w.Hit (bandLabel F b 1) 0 d (fun i=>(z i).val):=by
 have t:Tendsto (b.b*·) (𝓝[>] 0) (𝓝 0):=by
  apply tendsto_nhdsWithin_of_tendsto_nhds
  simpa using ((show Tendsto id (𝓝 (0:ℝ)) (𝓝 0) from tendsto_id).const_mul b.b)
 have e:Tendsto (fun d=>Real.exp (-(b.b*d))) (𝓝[>] 0) (𝓝 1):=by
  simpa using t.neg.rexp
 filter_upwards [t.eventually (gt_mem_nhds (Real.log_pos
   (show 1<(v.1.val:ℝ) by exact_mod_cast v.1.property.one_lt))),
  self_mem_nhdsWithin,
  eventually_all.mpr (fun i=>e.eventually (lt_mem_nhds (hz i)))]
  with d hd pos h
 apply World.hit_of_deep (b:=b.b*d) _
  (fun q m=>by rw [zero_add];exact mul_le_mul_of_nonneg_right m.2.le (le_of_lt pos))
 change W.Deep 1 _ (w.M.wact.e F (F.slab b) (w.x.wval (fun i=>(z i).val)))
 rw [W.deep_ghost (j:=0) (by simpa using hd.le)]
 intro i hi
 obtain rfl:i=0:=by omega
 rw [Function.iterate_zero_apply,w.M.ghost_e _ (F.slab_cell b),
  Model.Symbol.ghost_wval,zpow_zero,one_smul,one_mul]
 simp only [map_natCast]
 rw [← sub_zero (w.M.act.e _ _ _),
  ← (w.tag_one _ (F.slab_cell b) v.2 f).mp tag,
  ← map_sub,← map_sub]
 refine (w.M.contraction _ (F.slab_cell b) _).trans (w.x.bound _ (Real.exp_pos _).le ?_)
 intro i
 rw [Pi.sub_apply,norm_sub_rev]
 exact (h i).le
lemma shrink (b:Band) (r:ℝ) (h:r< b.ell):
  ∃ j:Band,j.Inside b∧r< j.ell:=by
 have l:Tendsto (b.a+·) (𝓝[>] (0:ℝ)) (𝓝 b.a):=by
  apply tendsto_nhdsWithin_of_tendsto_nhds
  simpa using ((show Tendsto id (𝓝 (0:ℝ)) (𝓝 0) from tendsto_id).const_add b.a)
 have u:Tendsto (b.b - ·) (𝓝[>] (0:ℝ)) (𝓝 b.b):=by
  apply tendsto_nhdsWithin_of_tendsto_nhds
  simpa using ((show Tendsto id (𝓝 (0:ℝ)) (𝓝 0) from tendsto_id).const_sub b.b)
 obtain ⟨t,h,tlt,pos⟩:=((((u.div l b.pos.ne').log (div_pos b.pos' b.pos).ne').eventually
  (lt_mem_nhds h)).and ((l.eventually_lt u b.lt).and self_mem_nhdsWithin)).exists
 change 0< t at pos
 exact ⟨⟨_,_,add_pos b.pos pos,tlt⟩,⟨lt_add_of_pos_right _ pos,sub_lt_self _ pos⟩,h⟩
def Saving (x:Desk P α) (v:FinPlace K) (f:α→𝓞 K) (r:ℝ):=
 r≤0 ∨ ∃ b:Band,b.b≤ b.a*(v.1.val:ℝ)∧x.Tag b f∧r≤ b.ell
lemma economize [Probing P] [Flow.Laws P.flow] {x:Desk P α}
  (hz:∀ i,‖v.2 (f i) - (z i).val‖<1)
  {r r':ℝ} (save:Saving x v f r) (lt:r'< r):
  ∀ᶠ d in 𝓝[>] (0:ℝ),Cap x.ctx (some v) 0 0 (.exact d z)
   ((Real.log v.1.val - r')*d):=by
 have s:=Probing.single x v
 have:=x.finite
 rcases save with r0 | ⟨b,bp,tag,le⟩
 · filter_upwards [self_mem_nhdsWithin] with d (pos:0< d)
   have c:=digit_full (k:=1) s pos.le fun i=>(z i).val
   rw [pow_one] at c
   simp only [Int.cast_natCast,ZMod.natCast_zmod_val,Nat.cast_one,one_mul] at c
   exact c.enlarge (mul_le_mul_of_nonneg_right (show Real.log v.1.val≤_ - r' from by linarith) pos.le)
 obtain ⟨j,hj,ej⟩:=shrink b _ (lt.trans_le le)
 have jp:=hj.2.trans_le (bp.trans (mul_le_mul_of_nonneg_right hj.1.le (by positivity)))
 let F:Frame S:=Classical.ofNonempty
 filter_upwards [self_mem_nhdsWithin,hit_tag hz (tag v F j hj)] with d (pos:0< d) h
 have c:=digit_save (F:=F) (k:=1) s pos.le jp (f:=fun i=>(z i).val) (by simpa only [Int.cast_natCast] using h)
 rw [pow_one] at c
 simp only [Int.cast_natCast,ZMod.natCast_zmod_val,Nat.cast_one,one_mul] at c
 exact c.enlarge (mul_le_mul_of_nonneg_right (by gcongr) pos.le)
lemma viaFiber [Finite β] [Flow.Laws P.flow] {x:Desk P α} {d r:ℝ} (hd:0< d)
  (z:α→β) (bal:∀ a b,Nat.card {i // z i=a}=Nat.card {i // z i=b})
  (cap:Cap x.ctx (some v) 0 0 (.exact d z) (r*d)):
  x.e≤ Real.log (Nat.card α) - Real.log (Nat.card β)+r:=by
 have:=x.finite
 obtain ⟨i⟩:=x.nonempty
 have:Nonempty α:=⟨i⟩
 have:Nonempty β:=⟨z i⟩
 let G:={j // z j=z i}
 have:Nonempty G:=⟨⟨i,rfl⟩⟩
 let e:α ≃ β × G:=(Equiv.sigmaFiberEquiv z).symm.trans <|
  (Equiv.sigmaCongrRight fun a=>(Finite.card_eq.mp (bal a (z i))).some).trans
   (Equiv.sigmaEquivProd β G)
 let y:=Prod.snd ∘ e
 rw [Nat.card_congr e,Nat.card_prod,Nat.cast_mul,
  Real.log_mul (by exact_mod_cast Nat.card_pos.ne') (by exact_mod_cast Nat.card_pos.ne'),add_sub_cancel_left]
 apply le_of_mul_le_mul_left _ hd
 rw [mul_add,mul_comm d r,← Q_injective x (some v) hd.le e.injective]
 have bill:=cap (.exact d y)
 rw [zero_add] at bill
 refine (x.ctx.Q_mono _ _ ?_).trans (bill.trans (add_le_add_left ?_ _))
 · rw [Test.exact_le]
   intro j k h
   exact Prod.ext (show z j=z k from h le_rfl (by simp)) (show y j=y k from h le_rfl (by simp))
 · refine (Flow.Laws.aligned _ _ _ hd.le _).trans (mul_le_mul_of_nonneg_left ?_ hd.le)
   refine (Flow.Laws.size _ _).trans ?_
   apply Real.log_le_log (by exact_mod_cast Nat.card_pos)
   exact_mod_cast Nat.card_le_card_of_injective _ Subtype.val_injective
variable [Probing P] [Flow.Laws P.flow] {I:Type} [Fintype I] {f:I→α→𝓞 K}
lemma bound (x:Desk P α) {r:I→ℝ} (spread:Spread v f)
  (save:∀ i,Saving x v (f i) (r i)):
  x.e≤ Real.log (Nat.card α) - ∑ i,r i:=by
 obtain ⟨z,hz,bal⟩:=spread
 have tend:Tendsto (fun ε:ℝ=>∑ i,(r i - ε)) (𝓝[>] 0) (𝓝 (∑ i,r i)):=by
  apply tendsto_finsetSum
  intro i _
  simpa using ((show Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0)
   from tendsto_id'.mpr nhdsWithin_le_nhds).const_sub (r i))
 apply ge_of_tendsto (tend.const_sub _)
 filter_upwards [self_mem_nhdsWithin] with ε (pos:0<ε)
 obtain ⟨d,hd,c⟩:=((eventually_mem_nhdsWithin).and (eventually_all.mpr fun i =>
  economize (hz i) (save i) (sub_lt_self _ pos))).exists
 refine (viaFiber (v:=v) (r:=∑ i,(Real.log v.1.val - (r i - ε))) hd z bal ?_).trans ?_
 · rw [Finset.sum_mul]
   exact Cap.of_sep _ _ c fun _ _ h=>funext h
 · have:NeZero v.1.val:=⟨v.1.property.ne_zero⟩
   rw [Nat.card_fun,Nat.card_eq_fintype_card (α:=I),Nat.card_eq_fintype_card
    (α:=ZMod _),ZMod.card,Nat.cast_pow,Real.log_pow,Finset.sum_sub_distrib,
    Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
   linarith
lemma ceiling (x:Desk P α) (v:FinPlace K) (b:I→Band) (f:I→α→𝓞 K)
  (hb:∀ i,(b i).b≤(b i).a*(v.1.val:ℝ)) (hs:Spread v f)
  (htag:∀ i,x.Tag (b i) (f i)):
  x.e≤ Real.log (Nat.card α) - ∑ i,(b i).ell:=
 bound x hs fun i=>.inr ⟨_,hb i,htag i,le_rfl⟩
end SpreadCap
end RankCircuits.DeskTheory.Proof
end
section
namespace RankCircuits.Igneous.Freeze
open NSA Growth ScaleSeq
open EC Crystal.Deck Harp Square
variable {E:Env} {z:Archive}
abbrev Course (z:Archive):Type:=(NSA.ProdObj (Duet) (Gamma z.E))
namespace Course
def pack (z:Archive) (a:Duet) (Γ:Gamma z.E):Course z:=ipair a Γ
variable (C:Course z)
def duet:=ifst C
def gamma:=isnd C
theorem duet_pack (z:Archive) (a) (Γ):(pack z a Γ).duet=a:=ifst_ipair a Γ
theorem gamma_pack (z:Archive) (a) (Γ):(pack z a Γ).gamma=Γ:=isnd_ipair a Γ
def row:=duetRow C.duet 0
def tail:=duetRow C.duet 1
def level:=ifst C.duet
def y:=labels z.E C.level
theorem stringed:Stringed C.y:=labels_stringed _
def torch:Torch z:=flame C.duet C.gamma
def keys:=strum C.row (belt C.gamma)
def radio:Torch z:=spool C.level C.keys
theorem displays:Displays C.keys C.row C.gamma:=
 displays_strum _ _
def landing:z.main.branch:=
 opack fun σ=>sky (z.k.pm (mooring C.duet C.gamma C.y σ))
def beltMat (c:(fixed Nat)):z.main.mat:=
 sky (play (ribbon C.row C.gamma c C.y))
def board (c:(fixed Nat)):z.main.branch:=
 C.landing*z.main.vert (C.beltMat c)
section
open NSA.ShelfModel NSA.Pin21 NSA.Transfer NSA.Transfer.Prog
universe u97
private lemma push97 {A B:NSA.Obj.{0}} {T:Type u97} {D:Context T}
  (a:Image D A) (b:Image D B) (f:∀p:Sigma a.ty,b.ty p.1):
  IsInternal (fun x:A=>(Image.pick (C:=extend D x a.val) (I:=B)
   ⟨_,prev b.val⟩ f)):=by
 obtain ⟨j,u,h⟩:=D.ok
 have l:=a.val.get h
 have m:=b.val.get h
 obtain ⟨d,e⟩:=(rep_arr l m).exists_represented (fun i t=>f ⟨u i,t⟩)
 refine ⟨d,funext fun x=>?_⟩
 obtain ⟨r,v,g⟩:=l.exists_rep x
 exact Rep.unique (rep_read _ _ f _ _ _ _ (models_push _ a.ty A D.e x _ _ (D.sound (D.ext h r)) g))
  (rep_ieval (l.reidx r) (m.reidx r) (e.reidx r) g)
private lemma str97 (k:NF) (S I:NSA.Obj.{0}):IsInternal (@NF.strand k S I):=by
 let d:=ad (ad (ad start k) S) I
 exact push97 (im d (k.mat S S)) (im d (k.mat (ProdObj S I) (ProdObj S I))) fun p=>Pas.strand p.1.2 p.2
private lemma dit97 (k:NF) (S I:NSA.Obj.{0}):IsInternal (@NF.ditto k S I):=by
 let d:=ad (ad (ad start k) S) I
 let a:=im d (Arr S (k.mat I I))
 let b:=im d (k.mat (ProdObj S I) (ProdObj S I))
 have r:IsInternal (@NF.bundle k S I):=by
  refine push97 a b ?_
 refine r.comp (g:=iconst S) ?_
 obtain ⟨j,a,b,u,v⟩:=pair_rep_hy S (k.mat I I)
 have l:=rep_arr u v
 obtain ⟨w,t⟩:=(rep_arr v l).exists_represented (fun i x _=>x)
 refine ⟨w,funext fun x=>?_⟩
 obtain ⟨r,y,h⟩:=v.exists_rep x
 exact (rep_iconst (u.reidx r) (v.reidx r) h).unique (rep_ieval (v.reidx r) (l.reidx r) (t.reidx r) h)
open Classical in
private lemma pm97 (k:NF) (I:NSA.Obj.{0}):IsInternal (@NF.pm k I):=by
 let d:=ad (ad start k) I
 let a:=im d (HPerm I)
 let b:=im d (k.mat I I)
 refine push97 a b ?_
end
open NSA.Pin21 hiding ad ask im
open NSA.Pin25
private theorem duo97:Val crR Duet (fun t=>StdDuet t.2):=(im crR Duet).val
private theorem gam97 (E:Env):Val crR (Gamma E) (fun t=>Dot E→t.2.Cols):=(im crR (Gamma E)).val
private abbrev loom97 (a:Duet) (g:Gamma E):=ad (ad (crJ E) a ⟨_,prev duo97⟩) g ⟨_,prev (prev (gam97 E))⟩
set_option maxHeartbeats 2200000 in
set_option synthInstance.maxSize 2048 in
theorem landing_apply (σ):
  C.landing σ=sky (z.k.pm (mooring C.duet C.gamma C.y σ)):=by
 refine ipack_apply_of_internal ((dit97 z.k z.Spect _).comp ((str97 z.k _ (Pack z.E)).comp
  ((str97 z.k (Actor z.E) _).comp ((pm97 z.k _).comp (g:=mooring C.duet C.gamma C.y) ?_)))) σ
 let d:=ad (loom97 C.duet C.gamma) C.y
 unfold mooring
 refine push97 (im d (field z.E).Gal) (im d (HPerm (Actor z.E))) ?_
theorem board_apply (c σ):
  C.board c σ=sky (dock C.duet C.gamma c C.y σ):=by
 have e:C.board c σ=C.landing σ*C.beltMat c:=by
  unfold board
  rw [Clearance.pairApply97 (z:=z),Params.vert_apply]
 rw [e,landing_apply,dock_eq,sky_clone.mul];rfl
def marker (c:(fixed Nat)):Vibe z:=iconst _ (mark c C.y)
theorem belt_radio (c):
  C.beltMat c=C.radio.vertical (C.marker c):=by
 rw [radio,marker,spool_vertical,← C.displays.ribbon];rfl
theorem belt_branch (c):
  z.main.vert (C.beltMat c)=C.radio.branch (uniform (C.marker c)):=by
 rw [Torch.branch_uniform,belt_radio]
theorem landing_pm:PMBranch C.landing:=by
 intro σ
 rw [landing_apply,sky,Archive.mainLift,awaken,NF.strand_pm,NF.strand_pm,NF.ditto_pm]
 exact ⟨_,rfl⟩
def cost (c:(fixed Nat)):(fixed Real):=ticket z.E C.level c 1
theorem signal {c} (hc:c ∣ masterN z.E):Signal (C.cost c) (uniform (C.marker c)):=by
 apply signal_uniform;intro i
 rw [marker,iconst_apply]
 have h:=watch_mark_ticket C.level hc 1
 have e:(1:(fixed Int)) • labels z.E C.level=C.y:=by (try simp only [std_inj,std_lt,std_le]);exact one_smul ..
 rwa [e] at h
def Admits (c:(fixed Nat)):Prop:=
 c ∣ masterN z.E∧C.cost c≤ Q 100000000
variable {C} {c:(fixed Nat)}
theorem Admits.belt (h:C.Admits c):Clearance (z.main.vert (C.beltMat c)):=by
 rw [belt_branch]
 exact ((C.signal h.1).safe h.2).clearance _
theorem Admits.clearance (h:C.Admits c):Clearance (C.board c):=
 C.landing_pm.clearance.mul h.belt
open HX
variable {s:Slot}
theorem Admits.belt_freight (h:C.Admits c) (hs:s.Mod z.main.u):
  z.main.Freight s (z.main.pilot s (z.main.vert (C.beltMat c))).hom (C.cost c*s.nu):=by
 rw [belt_branch]
 exact (C.signal h.1).freight_uniform _ hs h.2
theorem Admits.freight [PlaceAPI] (h:C.Admits c) (hs:s.Mod z.main.u):
  z.main.Freight s (z.main.pilot s (C.board c)).hom
   (C.cost c*s.nu+z.main.frostFee s):=by
 rw [board,C.landing_pm.clearance.pilot_mul h.belt (z.main.live hs)]
 exact (C.landing_pm.freight hs).mul (h.belt_freight hs)
end RankCircuits.Igneous.Freeze.Course
end
section
namespace RankCircuits.PF
open OAI.NumberTheory.Transcendence.Tensor
open Real (log exp)
open Filter Topology
variable {S:Scene} {K:Type} [Field K]
open OAI.NumberTheory.ExtendedRiemannHypothesis
abbrev Bag (S:Scene) (K:Type) [Field K]:=Multiset (Menu S K)
def Bag.total (g:Menu S K→ℝ):Bag S K →+ ℝ where
 toFun x:=(x.map g).sum
 map_zero':=by simp
 map_add':=by simp
def Air.profile (a:Air K) {c} (p:a.Rep S c):Bag S K →+ ℝ:=
 Bag.total (fun m=>m.eval a.σ p)
def Bag.pay (c:ℝ) (x:Bag S K):Bag S K:=x.map (Menu.pay c)
def Listing.bag (l:Listing S K):Bag S K:=
 Finset.univ.val.map l.menu
lemma Listing.pay_bag (l:Listing S K) (d:ℝ):(l.pay d).bag=l.bag.pay d:=by
 rw [Bag.pay,bag,bag,Multiset.map_map]
 rfl
lemma Listing.profile_bag (l:Listing S K) (a:Air K) {c} (p:a.Rep S c):
  a.profile p l.bag=∑ i,(l.menu i).eval a.σ p:=by
 change (l.bag.map (fun m=>m.eval a.σ p)).sum=_
 rw [bag,Multiset.map_map]
 rfl
def Bag.list (x:Bag S K):Listing S K:=
 ⟨Fin x.toList.length,x.toList.get⟩
lemma Bag.bag_list (x:Bag S K):x.list.bag=x:=by
 change Finset.univ.val.map x.toList.get=x
 rw [Fin.univ_val_map,List.ofFn_get,Multiset.coe_toList]
lemma Listing.empty_bag:(Listing.empty (S:=S) (K:=K)).bag=0:=by
 simp [empty,bag]
 exact Finset.univ_eq_empty
variable [NumberField K]
def record (a:Air K) (c:ℝ) (l:Listing S K) (i:Trail.Index S):=book i.1 a c l i.2
private lemma depChoice {A:Type*} {B:A→Type*} [∀ i,Nonempty (B i)]
  {p:∀ i,B i→Prop} {l:Filter A} (h:∀ᶠ i in l,∃ y,p i y):
  ∃ f:(∀ i,B i),∀ᶠ i in l,p i (f i):=by
 choose! f hf using fun i (hi:∃ y,p i y)=>hi
 exact ⟨f,h.mono hf⟩
namespace Atlas
variable (M:Atlas S) {a:Air K} {c:ℝ}
def V (a:Air K) (c:ℝ) (x:Bag S K):=
 limUnder M.f (record a c x.list)
lemma empty (hv:Valid a c):
  Tendsto (record a c Listing.empty) M.f (𝓝 0):=
 M.tendsto fun C=>book_empty C hv
variable [Price.Geometry]
lemma diff_ev (hv:Valid a c) (l l':Listing S K):
  ∃ p:a.Rep S c,∀ r > a.profile p l.bag - a.profile p l'.bag,
   ∀ᶠ i in M.f,record a c l i - record a c l' i≤ r:=by
 have:∀ C:Chart S,∀ n,Nonempty (LocalPrice C a c n):=
  fun C n=>local_nonempty C hv.nn n
 choose f hf using fun C:Chart S=>depChoice (book_difference C hv l l')
 let T:Trail S a c:=⟨f,fun C=>(hf C).mono (fun _ h=>h.1)⟩
 obtain ⟨p,hp⟩:=T.representative M hv
 let P (k:Listing S K) i:=∑ j,(k.menu j).play a.σ (T.mark i)
 have tend (k:Listing S K):Tendsto (P k) M.f (𝓝 (a.profile p k.bag)):=by
  rw [Listing.profile_bag]
  exact tendsto_finsetSum _ (fun _ _=>hp _)
 have hd:=((tend l).sub (tend l')).add (small_η.comp M.snd)
 rw [add_zero] at hd
 have ev:∀ᶠ i in M.f,record a c l i - record a c l' i≤ P l i - P l' i+η i.2:=
  M.eventually (fun C=>(hf C).mono fun _ h=>h.2)
 exact ⟨p,fun _ h=>(ev.and (hd.eventually (ge_mem_nhds h))).mono fun _ k=>k.1.trans k.2⟩
lemma limit_exists (hv:Valid a c) (l:Listing S K):
  Tendsto (record a c l) M.f (𝓝 (limUnder M.f (record a c l))):=by
 have bound l l':∃ r,∀ᶠ i in M.f,record a c l i - record a c l' i≤ r:=by
  obtain ⟨p,h⟩:=M.diff_ev hv l l'
  exact ⟨_,h _ (lt_add_one _)⟩
 obtain ⟨b,hb⟩:=bound l Listing.empty
 obtain ⟨d,hd⟩:=bound Listing.empty l
 have ev:∀ᶠ i in M.f,record a c l i∈Set.Icc (-1-d) (b+1):=by
  filter_upwards [hb,hd,(M.empty hv).eventually (Icc_mem_nhds
   (by norm_num:(-1:ℝ)<0) (by norm_num:(0:ℝ)<1))] with i hi hi' h
  constructor <;> linarith [h.1,h.2]
 obtain ⟨x,_,hx⟩:=isCompact_Icc.ultrafilter_le_nhds (M.double.map (record a c l))
  (le_principal_iff.mpr ev)
 exact tendsto_nhds_limUnder ⟨x,hx⟩
lemma limit_diff (hv:Valid a c) (l l':Listing S K):
  ∃ p:a.Rep S c,limUnder M.f (record a c l) - limUnder M.f (record a c l') ≤
   a.profile p l.bag - a.profile p l'.bag:=by
 obtain ⟨p,h⟩:=M.diff_ev hv l l'
 exact ⟨p,le_of_forall_gt_imp_ge_of_dense fun _ hr=>le_of_tendsto
  ((M.limit_exists hv l).sub (M.limit_exists hv l')) (h _ hr)⟩
lemma diff (hv:Valid a c) (x y:Bag S K):
  ∃ p:a.Rep S c,M.V a c x - M.V a c y≤ a.profile p x - a.profile p y:=by
 simpa only [Bag.bag_list,V] using M.limit_diff hv x.list y.list
lemma limit (hv:Valid a c) (l:Listing S K):
  Tendsto (record a c l) M.f (𝓝 (M.V a c l.bag)):=by
 have h (m k:Listing S K) (e:m.bag=k.bag):
   limUnder M.f (record a c m)≤ limUnder M.f (record a c k):=by
  obtain ⟨_,hi⟩:=M.limit_diff hv m k
  rwa [e,sub_self,sub_nonpos] at hi
 unfold V
 rw [le_antisymm (h _ l (Bag.bag_list _)) (h l _ (Bag.bag_list _).symm)]
 exact M.limit_exists hv l
lemma V_zero (hv:Valid a c):M.V a c 0=0:=
 by simpa only [Listing.empty_bag] using tendsto_nhds_unique (M.limit hv Listing.empty) (M.empty hv)
lemma list_limit (hv:Valid a c) (x:Bag S K):
  Tendsto (record a c x.list) M.f (𝓝 (M.V a c x)):=
 M.limit_exists hv _
lemma upper (hc:0< c) (x:Bag S K) (w:Place K):
  M.V (warm w) c x≤ M.V (cold K) 0 (x.pay (compRate w c)):=by
 have t:=M.limit .base (x.list.pay (compRate w c))
 rw [Listing.pay_bag,Bag.bag_list] at t
 refine le_of_forall_pos_le_add (fun δ hd=>le_of_tendsto_of_tendsto
  (M.list_limit (.place w hc) x) (t.add_const δ) ?_)
 exact M.eventually fun C=>book_upper C x.list hc w hd
lemma product (hc:0< c) (x:Bag S K) (s:Finset (FinPlace K)):
  ∑ _∈spots s,M.V (cold K) 0 x≤∑ w∈spots s,M.V (warm w) c x:=
 le_of_tendsto_of_tendsto'
  (tendsto_finsetSum _ fun _ _=>M.list_limit .base x)
  (tendsto_finsetSum _ fun w _=>M.list_limit (.place w hc) x)
  (fun i=>book_product i.1 x.list hc i.2 s)
end Atlas
end RankCircuits.PF
end
section
namespace RankCircuits
open NSA Growth ScaleSeq Square Igneous Freeze HX HX.Obj VF Assembly Pas
namespace Pas
def turnRate (m:(fixed Nat)):=m/pencilWidth
def Range (m:(fixed Nat)):=
 (Q 10000000)^(18:ℕ)*pencilWidth≤(m:(fixed Real))∧(m:(fixed Real))≤ volLong
def Turn (t:(fixed Int)):=Growth.Grow (Q 5000000) (drive*(t:(fixed Real))) (shearBase)
def back (S:NSA.Obj.{0}) (t:(fixed Int)):=-(iconst S t)
variable {m:(fixed Nat)} {s:Slot} {t:(fixed Int)} {p:HPrime}
lemma Range.limit (h:Range m):(m:(fixed Real))≤ volLong:=h.2
lemma Range.vol (h:Range m):Vol m:=Assembly.Cab.Sonar.volume97 h.limit
lemma Range.priced (h:Range m):PriceRate (turnRate m):=by
 unfold PriceRate turnRate
 have p:0< pencilWidth:=Q_pos _
 rw [le_div_iff₀ p,div_le_iff₀ p,mul_comm ((Q 10000000)^(20:ℕ)),← volLong_real]
 exact h
private lemma drive97:1≤(drive:fixed ℝ):=by
 simpa using (hintCast_le (α:=ℝ)).mpr (hint_lt.mp drive_pos)
private lemma shear97:shearBase≤2*Q 10000000^(22:ℕ)*(drive*pencilWidth):=by
 have l:shearBase/(pencilWidth*Q 10000000^(22:ℕ))≤2*drive:=by
  linarith only [drive_round.1,drive97]
 exact ((div_le_iff₀ (mul_pos (Q_pos _) (pow_pos (Q_pos _) _))).mp l).trans_eq (by ring)
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 1300000 in
lemma Turn.size (h:Turn t):Growth.Grow (pasFuel) ((t:(fixed Real))) (pencilWidth):=by
 have p:0< pencilWidth:=Q_pos _
 have q:=Q_pos 10000000
 have a:=zero_lt_one.trans_le drive97
 have s:0< shearBase:=(expU_large _).1
 have b:=shear97
 have lower (i:ℕ) (hi:i≤25000000):Grow pasFuel (Q i) 1:=by
  apply Grow.base_of_le
  rw [abs_of_pos (Q_pos i),abs_of_pos (Q_pos 25000000)]
  exact Q_strictMono.monotone hi
 have two:Grow pasFuel 2 1:=by
  apply Grow.trans _ (Grow.scale_self pasFuel)
  exact Grow.of_abs_le (by rw [abs_of_pos zero_lt_two,abs_of_pos (Growth.scale_pos _)];exact Growth.two_le_scale _)
 have m:Grow pasFuel (2*Q 10000000^(22:ℕ)) 1:=by
  simpa only [one_pow,mul_one] using
   Grow.mul two (Grow.pow (lower 10000000 (by decide)) 22)
 have r:=Grow.mul m (Grow.refl ((drive:fixed ℝ)*pencilWidth))
 rw [one_mul] at r
 have j:=Grow.trans (Grow.change h (lower 5000000 (by decide)))
  (Grow.trans (Grow.of_abs_le ((abs_of_pos s).le.trans (b.trans (le_abs_self _)))) r)
 obtain ⟨n,k⟩:=j
 rw [abs_mul,abs_mul,abs_of_pos a,mul_left_comm _ (drive:fixed ℝ)] at k
 exact ⟨n,(mul_le_mul_iff_right₀ a).mp k⟩
lemma Turn.ready {S} (h:Turn t) (x:HP S (HFin m)) (hm:Vol m):
  Pas.Ready x (back S t):=(Ready.const hm x h.size).neg
set_option synthInstance.maxSize 2048 in
lemma turn_size (hm:(m:(fixed Real))≤ volLong):Turn m:=by
 unfold Turn
 rw [hintCast_hnatCast]
 have b:=Q_pos 10000000
 have p:0< pencilWidth:=Q_pos _
 have d:0<(drive:fixed ℝ):=by
  simpa using (hintCast_strictMono (α:=ℝ)) drive_pos
 have le:1≤ Q 10000000:=by
  simpa only [abs_one,abs_of_pos b] using (Much.abs_lt (Q_large 10000000).2).le
 rw [volLong_real] at hm
 refine Grow.of_abs_le ?_
 rw [abs_of_nonneg (mul_nonneg d.le (Assembly.Cab.Sonar.nn97 m))]
 exact (mul_le_mul_of_nonneg_left
  (hm.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ le (by decide:20≤22)) p.le))
  d.le).trans (((le_div_iff₀ (mul_pos p (pow_pos b 22))).mp drive_round.2).trans (le_abs_self _))
lemma range_long:Range volLong:=by
 refine ⟨?_,le_rfl⟩
 have q:1≤ Q 10000000:=by
  simpa only [abs_one,abs_of_pos (Q_pos 10000000)] using (Much.abs_lt (Q_large 10000000).2).le
 rw [volLong_real,mul_comm _ pencilWidth]
 exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ q (by decide)) (Q_pos _).le
def Thin (m:(fixed Nat)) (p:HPrime) (e:(fixed Nat)):=
 p.num*e≤ m/(2:(fixed Real))
lemma Thin.le {e} (h:Thin (2*m) p e):p.nat*e≤ m+1:=by
 unfold Thin at h
 rw [hnatCast_mul,hnatCast_ofNat,mul_div_cancel_left₀ _ zero_lt_two.ne'] at h
 apply (hnatCast_le (α:=ℝ)).mp
 rw [hnatCast_mul,hnatCast_add,hnatCast_one]
 exact h.trans (le_add_of_nonneg_right zero_le_one)
abbrev seep (m:(fixed Nat)) (p:HPrime):=shallow (turnRate m) p
lemma thin_seep (hm:Range m) (hp:InPacket p):Thin m p (seep m p):=by
 have e:turnRate m*pencilWidth=m:=div_mul_cancel₀ _ (Q_pos _).ne'
 have k:=shallow_est (turnRate m) p
 rw [e] at k
 unfold seep
 have b:1≤ Q 10000000:=by
  simpa only [abs_one,abs_of_pos (Q_pos 10000000)] using (Much.abs_lt (Q_large 10000000).2).le
 have wp:0< pencilWidth:=Q_pos _
 have w:pencilWidth≤(m:fixed ℝ):=
  (le_mul_of_one_le_left wp.le (one_le_pow₀ b)).trans hm.1
 have g:Grow packetMax (4*packetMax) 1:=by
  have a:Grow packetMax packetMax 1:=Grow.base_of_le le_rfl
  simpa only [nsmul_eq_mul,Nat.cast_ofNat] using Grow.trans (Grow.nsmul packetMax 4) a
 have f:=Much.abs_lt (Grow.trans_much g (Q_gap (by decide:10000003<1000000000)))
 rw [abs_of_pos wp] at f
 have d:4*p.num≤(m:fixed ℝ):=
  (mul_le_mul_of_nonneg_left hp.1.2 (by norm_num:(0:fixed ℝ)≤4)).trans
   ((le_abs_self _).trans (f.le.trans w))
 have m0:=Assembly.Cab.Sonar.nn97 m
 have j:=k.2
 rw [max_eq_left (div_nonneg m0 (mul_pos (by norm_num) p.num_pos).le)] at j
 have l:=mul_le_mul_of_nonneg_left j p.num_pos.le
 rw [mul_add,mul_one,show p.num*((m:fixed ℝ)/(8*p.num))=(m:fixed ℝ)/8 by
  field_simp [p.num_pos.ne']] at l
 unfold Thin
 linarith only [l,d,m0]
variable {e:(fixed Nat)}
set_option synthInstance.maxSize 2048 in
lemma Thin.lower (h:Thin m p e) (hm:Range m) (hp:InPacket p):
  e≤ Shore.inside.deep:=by
 let B:=Q 10000000
 have q:0< B:=Q_pos _
 have g:Grow B (B^44) 1:=by
  simpa only [one_pow] using Grow.pow (show Grow B B 1 from Grow.base_of_le le_rfl) 44
 have b:B^44≤ packetMax:=
  (le_abs_self _).trans ((Much.abs_lt (Grow.trans_much g
   (Q_gap (by decide:10000000<10000003)))).le.trans (abs_of_pos (Q_pos _)).le)
 have j:B^22≤ p.num:=by
  refine le_trans ?_ hp.1.1.le
  apply le_of_sq_le_sq _ (trop_hsqrt packetMax).1
  rw [← pow_mul,(trop_hsqrt packetMax).2]
  exact b.trans (le_max_left ..)
 have big:2≤ B:=by
  have t:=Much.abs_lt (Grow.trans_much
   (show Grow (2:fixed ℝ) 2 1 from Grow.base_of_le le_rfl) (Q_large 10000000).2)
  simpa only [abs_of_pos (zero_lt_two:(0:Hy ℝ)<2),abs_of_pos (Q_pos 10000000)] using! t.le
 have l:2*B^2*(e:fixed ℝ)≤ pencilWidth:=by
  apply (mul_le_mul_iff_right₀ (pow_pos q 20)).mp
  have u:=hm.limit
  rw [volLong_real] at u
  calc
   _=2*(B^22*(e:fixed ℝ)):=by ring
   _≤2*(p.num*(e:fixed ℝ)):=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right j
     (Assembly.Cab.Sonar.nn97 e)) zero_le_two
   _≤_:=by rw [mul_comm (B^20)];unfold Thin at h;linarith only [u,h]
 apply (hnatCast_le (α:=ℝ)).mp
 rw [Shore.cast_deep,Shore.factor]
 change (e:fixed ℝ)≤ pencilWidth*(B⁻¹^2*(1-B⁻¹))
 have v:1/2≤1-B⁻¹:=by
  have t:=one_div_le_one_div_of_le zero_lt_two big
  rw [one_div B] at t
  linarith only [t]
 rw [← mul_assoc]
 refine le_trans ?_ (mul_le_mul_of_nonneg_left v
  (mul_nonneg (Q_pos _).le (sq_nonneg _)))
 field_simp [q]
 linarith only [l]
set_option synthInstance.maxSize 2048 in
lemma fare_seep (z:Archive) (hm:Range m) (hp:InPacket p):
  Growth.Grow (Q 20000000) (1) (z.main.fare p (seep m p)):=by
 have v:=Q_pos 10000000
 have base:1≤ turnRate m:=by
  have u:1≤ Q 10000000:=by
   simpa only [abs_one,abs_of_pos v] using (Much.abs_lt (Q_large 10000000).2).le
  exact (one_le_pow₀ u).trans hm.priced.1
 have w:0< pencilWidth:=Q_pos _
 have l:pencilWidth≤8*p.num*(seep m p:fixed ℝ):=
  (le_mul_of_one_le_left w.le base).trans
   ((div_le_iff₀ (mul_pos (by norm_num) p.num_pos)).mp (shallow_est (turnRate m) p).1
    |>.trans_eq (mul_comm ..))
 have d:Grow (Q 20000000) p.num 1:=
  Grow.base_of_le (by
   rw [abs_of_pos p.num_pos,abs_of_pos (Q_pos _)]
   exact hp.1.2.trans (Q_strictMono.monotone (by decide:10000003≤20000000)))
 have k:Grow (Q 20000000) (16*p.num) 1:=by
  simpa only [nsmul_eq_mul,Nat.cast_ofNat] using Grow.trans (Grow.nsmul p.num 16) d
 have t:=Grow.mul k (Grow.refl (z.main.fare p (seep m p)))
 rw [one_mul] at t
 refine Grow.trans (Grow.of_abs_le ?_) t
 rw [abs_one]
 apply le_trans _ (le_abs_self _)
 rw [Params.fare,z.main_n,pencilWidthN_cast,hintCast_hnatCast,← mul_div_assoc,
  le_div_iff₀ w,one_mul]
 have pos:=mul_pos (by norm_num:(0:fixed ℝ)<16) p.num_pos
 linarith only [l,mul_le_mul_of_nonneg_left p.log_bounds.1
  (mul_nonneg pos.le (Assembly.Cab.Sonar.nn97 (seep m p)))]
private lemma Thin.bound97 (hm:Range m) (d:Thin m p e):
  (e:fixed ℝ)≤ volLong:=by
 have x:=Assembly.Cab.Sonar.nn97 e
 have u:=Assembly.Cab.Sonar.nn97 m
 exact (le_mul_of_one_le_left x (one_le_two.trans p.num_two_le)).trans
  (d.trans ((div_le_self u one_le_two).trans hm.limit))
lemma hold_seep (z:Archive) (hm:Range m) (hp:InPacket p) (hs:s.Good gS):
  Hold z s p (seep m p):=
 ⟨hs,hp,Thin.bound97 hm (thin_seep hm hp),fare_seep z hm hp⟩
end Pas
namespace Assembly.Cab
variable [PlaceAPI]
open Shore
variable {z:Archive} {F:Cab z} {s:Slot} {p:HPrime} {q r:HParam}
variable {m e:(fixed Nat)} {t:(fixed Int)}
lemma Radar.sonar (h:F.Radar s p q) (hm:Range m) (thin:Pas.Thin m p e)
  (fare:Growth.Grow (Q 20000000) (1) (z.main.fare p e)):
  F.Sonar s p e q:=
 ⟨h,⟨h.good,h.packet,Pas.Thin.bound97 hm thin,fare⟩,Pas.Thin.lower thin hm h.packet⟩
lemma Radar.seeping (h:F.Radar s p q) (hm:Range m):
  F.Sonar s p (seep m p) q:=
 h.sonar hm (thin_seep hm h.packet) (fare_seep z hm h.packet)
abbrev furl (F:Cab z) (s) (x:(HP z.Spect (HFin m))) (t):=F.torch.roll s x (back z.Spect t)
set_option synthInstance.maxSize 2048 in
lemma legal_furl (F:Cab z):Legal (fun m=>furl (m:=m) F):=by
 refine legal_fun fun _ _ m=>plot_fun fun _ r _ s=>plot_fun fun _ u _ x =>
  plot_fun fun I v _ t=>?_
 have b:=(s.reindex u).reindex v
 have a:=((m.reindex r).reindex u).reindex v
 apply (((F.torch.legal_roll.map b).app a).app (x.reindex v)).app
 have e (k:fixed ℤ):back z.Spect k=iconst z.Spect (-k):=by
  apply arr_ext
  intro i
  rw [back,Arr.neg_apply,iconst_apply,iconst_apply]
 simp only [e]
 unfold iconst
 exact Transfer.Prog.plot_read _ _ _ (Transfer.Prog.plot_push _ _ (legal_auto _ I)
  (Lift.plot_map (fun t:ℤ=>-t) t))
lemma caravan_furl (F:Cab z) (hm:Vol m) (x:(HP z.Spect (HFin m))) (ht:Turn t):
  Caravan (fun s=>F.furl s x t)
   (fun _ _ K=>K.roll F.torch x (back z.Spect t)):=
 Caravan.roll F.torch (ht.ready x hm)
lemma neat_furl (F:Cab z) (s) (x:(HP z.Spect (HFin m))) (t):Neat (F.furl s x t):=
 Neat.roll ..
def shortToll (F:Cab z) (s) (q) (x:(HP z.Spect (HFin m))):=
 bite (F.furl s x m • F.lamp s q) (F.lamp s q)
set_option synthInstance.maxSize 2048 in
lemma legal_shortToll (F:Cab z):Legal (fun m=>shortToll (m:=m) F):=by
 refine legal_fun fun _ _ m=>plot_fun fun _ r _ s=>plot_fun fun _ u _ q =>
  plot_fun fun I v _ x=>?_
 have b:=(s.reindex u).reindex v
 have a:=((m.reindex r).reindex u).reindex v
 have l:=(F.legal_lamp.map b).app (q.reindex v)
 have k:=(((F.legal_furl.map a).app b).app x).app (Lift.plot_map (fun n:ℕ=>(n:ℤ)) a)
 have w:=z.main.legal_X.map b
 exact (((Flag.legal_ntail.map w).app (((Flag.legal_smul.map w).app k).app l)).app l).app
  (legal_auto 0 I)
end Assembly.Cab
end RankCircuits
end
end
end OAI.NumberTheory
end
section
-- SPDX-License-Identifier:Apache-2.0
-- openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2
namespace OAI.NumberTheory
noncomputable section
section
namespace RankCircuits.DeskTheory.Proof
open Config Clock Filter
open scoped Topology NumberField
variable {S:Scene} {K:Type} [Field K] [NumberField K] {C:Costs S K}
variable {Ω Ω' α β:Type}
open Spectrum
open scoped RealInnerProductSpace Classical
namespace Aperture
variable (K α) (F:Frame S)
def row (q:F.M):Config S K α:=record (F.site q) id
def cloud (B:Finset F.M):Config S K α:=∑ q∈B,row K α F q
def crown (N:Finset F.M) (t u:ℝ):Config S K α:=
 row K α F 0+∑ n∈N,(row K α F (t • n)+row K α F (t • n+u • F.H))
section
omit [NumberField K]
lemma cloud_held (B:Finset F.M) {q} (hq:q∈B):
  (cloud K α F B).Holds (F.site q) id:=
 holds_sum hq holds_record
lemma cloud_valid {B:Finset F.M} (ne:B.Nonempty):
  (cloud K α F B).Valid:=by
 obtain ⟨q,hq⟩:=ne
 rw [cloud,← Finset.add_sum_erase _ _ hq]
 exact valid_id.add ((good_sum ..).mpr fun _ _=>good_record)
lemma cloud_insert (B:Finset F.M) (q:F.M):
  Match (cloud K α F B+row K α F q) (cloud K α F (insert q B)):=by
 by_cases e:q∈B
 · rw [Finset.insert_eq_of_mem e]
   exact (RD.holds (cloud_held K α F B e)).cert.symm
 · unfold cloud
   rw [Finset.sum_insert e,add_comm]
   exact .refl _
lemma overlap (N:Finset F.M) (t u b:ℝ):
  Match (crown K α F N t u+row K α F (b • F.H)) (cloud K α F (tips F N t u b)):=by
 induction N using Finset.induction_on with
 | empty =>
   simpa [cloud,crown,tips] using cloud_insert K α F {0} (b • F.H)
 | @insert n N hn ih =>
   have e:tips F (insert n N) t u b =
     insert (t • n+u • F.H) (insert (t • n) (tips F N t u b)):=by
    simp only [tips,Finset.image_insert]
    ext
    simp only [Finset.mem_insert,Finset.mem_union]
    tauto
   have g:crown K α F (insert n N) t u+row K α F (b • F.H) =
     crown K α F N t u+row K α F (b • F.H)+row K α F (t • n) +
      row K α F (t • n+u • F.H):=by
    rw [crown,crown,Finset.sum_insert hn]
    abel
   rw [g,e]
   exact (((ih.add_right _).trans (cloud_insert ..)).add_right _).trans (cloud_insert ..)
lemma crown_valid (N:Finset F.M) (t u):(crown K α F N t u).Valid:=
 valid_id.add ((good_sum ..).mpr fun _ _=>good_record.add good_record)
lemma crown_root (N:Finset F.M) (t u):(crown K α F N t u).Holds (F.site 0) id:=
 holds_record.add
lemma crown_low (N:Finset F.M) (t u) {n} (hn:n∈N):
  (crown K α F N t u).Holds (F.site (t • n)) id:=
 Holds.add_left (holds_sum hn holds_record.add)
lemma crown_high (N:Finset F.M) (t u) {n} (hn:n∈N):
  (crown K α F N t u).Holds (F.site (t • n+u • F.H)) id:=
 Holds.add_left (holds_sum hn holds_record.add_left)
lemma row_scale {r:ℝ} (hr:0≤ r) (q:F.M):
  scale r (row K α F q)=row K α F (r • q):=by
 simp only [row,scale_record,Frame.site,F.apt.site_smul hr]
lemma crown_scale (N:Finset F.M) (t u) {r:ℝ} (hr:0≤ r):
  scale r (crown K α F N t u)=crown K α F N (r*t) (r*u):=by
 simp only [crown,map_add,map_sum,row_scale K α F hr,smul_zero,smul_add,smul_smul]
lemma row_push {a b c:F.M} (e:a+b=c):
  Push (row K α F a) (row K α F b) (row K α F c):=by
 intro t ht
 have p:=sub_pos.mpr ht.2
 rw [row_scale _ _ _ (inv_nonneg.mpr p.le),row_scale _ _ _ (inv_nonneg.mpr ht.1.le)]
 have eq:(1-t) • (1-t)⁻¹ • a+t • t⁻¹ • b=c:=by
  rw [smul_inv_smul₀ p.ne',smul_inv_smul₀ ht.1.ne',e]
 rw [← eq]
 exact Mix.record id (.apt F.apt _ _)
lemma crown_push (N:Finset F.M) (t u t' u'):
  Push (crown K α F N t u) (crown K α F N t' u') (crown K α F N (t+t') (u+u')):=by
 refine Push.add (row_push K α F (add_zero _)) ?_
 induction N using Finset.induction_on with
 | empty=>simp only [Finset.sum_empty];exact Push.zero
 | @insert n N hn ih =>
   simp only [Finset.sum_insert hn]
   refine Push.add (Push.add (row_push _ _ _ ?_) (row_push _ _ _ ?_)) ih
   · rw [add_smul]
   · rw [add_smul,add_smul];abel
end
variable {K} (C:Costs S K)
variable (N:Finset F.M)
def reel:Reel C α α where
 shot s:=
  let u:=s.now
  let t:=s.rest.now
  ⟨crown K α F N t u,
   (t*gwidth (insert 0 N)+u*litWeight F N)*Real.log (Nat.card α)⟩
 port:=id
variable [Finite α] [Nonempty α] (v:Flavor K)
lemma cost (t u b):
  C.cost v (crown K α F N t u+row K α F (b • F.H)) =
   gwidth (tips F N t u b)*Real.log (Nat.card α):=
 ((overlap K α F N t u b).cost C v
  ((crown_valid ..).add good_record)
  (cloud_valid _ _ _ (nonempty ..))).trans (C.diag v α F.apt (nonempty ..))
lemma trial_bill (s:Clock) (b:ℝ):
  (((reel α F C N)).trial (row K α F (b • F.H)) s).bill v =
   (gwidth (tips F N s.rest.now s.now b) - s.rest.now*gwidth (insert 0 N) -
    s.now*litWeight F N)*Real.log (Nat.card α):=by
 simp only [Shot.bill,Reel.trial_cfg,Reel.trial_q,reel,Config.pull_id,cost]
 ring
lemma tendsto_trial (n0:0 ∉ N) {b:ℝ} (hb:0≤ b) (a:Clock):
  Tendsto (fun s=>(((reel α F C N)).trial (row K α F (b • F.H)) (s-a)).bill v)
   horizon (𝓝 (b*chamberWeight F N*Real.log (Nat.card α))):=by
 refine Clock.tendsto_cons ?_ tendsto_const_nhds
 filter_upwards [slow_le (eventually_ge_atTop a.now)] with u hu
 have lim:=(tips_limit F N n0 (sub_nonneg.mpr hu) hb).sub_const ((u-a.now)*litWeight F N)
 rw [add_sub_cancel_left] at lim
 have g:Tendsto (fun s:Clock=>s.now-a.rest.now) horizon atTop:=by
  refine tendsto_atTop.2 fun z=>?_
  exact (Clock.eventually_now (z+a.rest.now)).mono fun _ h=>le_sub_iff_add_le.mpr h
 simp only [trial_bill,Clock.now_sub,Clock.rest_sub,now_cons,rest_cons]
 exact (lim.comp g).mul_const _
lemma tendsto_bill (n0:0 ∉ N) (a:Clock):
  Tendsto (fun s=>(((reel α F C N)).shot (s-a)).bill v) horizon (𝓝 0):=by
 have h:=tendsto_trial α F C N v n0 le_rfl a
 rw [zero_mul,zero_mul,zero_smul] at h
 refine h.congr (fun s=>?_)
 simp only [Shot.bill,Reel.trial_cfg,Reel.trial_q,reel,Config.pull_id]
 exact congrArg (· - _) (C.free v (crown_valid ..) (crown_root ..))
lemma stock (n0:0 ∉ N):((reel α F C N)).Stock where
 light:=by
  apply Light.step
  intro u
  apply Light.step
  intro t
  exact Light.const (((reel α F C N)).shot (Clock.cons u (Clock.cons t 0)))
 valid _:=crown_valid ..
 capture:=tendsto_bill α F C N .cold n0
 onto:=Function.surjective_id
 ported:=by
  intro s _
  rw [show (0:S.Site)=F.site 0 by exact F.apt.site_zero.symm]
  exact crown_root ..
 joined:=
  {left:=rfl
   right:=rfl
   adv:=by
    intro s t _ _
    exact ⟨crown_push K α F N _ _ _ _,by simp only [reel,rest_add,now_add];ring⟩ }
 hom:=by
  intro r hr s _
  apply Shot.ext
  · exact (crown_scale _ _ _ _ _ _ hr).symm
  · simp only [Shot.q_scale,reel,rest_smul,now_smul]
    ring
lemma base (n0:0 ∉ N):((reel α F C N)).price v 0=0:=
 tendsto_nhds_unique ((stock _ _ _ _ n0).roll.tendsto_base v)
  (by simpa using tendsto_bill α F C N v n0 0)
lemma entropy (n0:0 ∉ N):
  ((reel α F C N)).e=chamberWeight F N*Real.log (Nat.card α):=by
 have g:=tendsto_trial α F C N .cold n0 zero_le_one 0
 simp only [sub_zero,one_mul,one_smul,row,Frame.site_H] at g
 exact tendsto_nhds_unique ((stock _ _ _ _ n0).roll.tendsto .cold good_record) g
lemma free (n0:0 ∉ N) {n} (hn:n∈N):((reel α F C N)).ray (F.site n):=by
 rw [Reel.ray,← zero_add (record _ _)]
 refine ((stock _ _ _ _ n0).roll.record_free .cold good_zero ?_).trans
  (base α F C N _ n0)
 filter_upwards [rest_tendsto.eventually (Clock.eventually_now 1)] with s st
 rw [Reel.trial_zero]
 let t:=s.rest.now
 have p:0< t:=one_pos.trans_le st
 have m:=Scene.Mix.apt (t:=t⁻¹) F.apt 0 (t • n)
 rw [smul_zero,inv_smul_smul₀ p.ne',zero_add] at m
 exact RD.chord ⟨(inv_pos.mpr p).le,inv_le_one_of_one_le₀ st⟩ m
  (RD.holds (crown_root ..)) (RD.holds (crown_low _ _ _ _ _ _ hn))
omit [Finite α] [Nonempty α] in
lemma wall (v:FinPlace K) {n} (hn:n∈N) {U}
  (pos:PosBand U) (clip:∀ q∈U,0≤⟪n,q⟫):
  Far (((reel α F C N)).bare (v:=v)) 0 id F U:=by
 obtain ⟨a,_,ha,q⟩:=pos
 intro B
 filter_upwards [rest_tendsto.eventually (Clock.eventually_now 0),
  Clock.eventually_now (B/a),Clock.eventually_now 0] with s st sb sz
 refine ⟨s.rest.now • n+s.now • F.H,?_,?_⟩
 · rw [Scene.shift_zero]
   exact crown_high _ _ _ _ _ _ hn
 · intro r hr
   rw [inner_add_left,real_inner_smul_left,real_inner_smul_left,F.inner_H]
   exact ((div_le_iff₀ ha).mp sb).trans
    ((mul_le_mul_of_nonneg_left (q hr).1.le sz).trans
     (le_add_of_nonneg_left (mul_nonneg st (clip r hr))))
open Reel
lemma height (n0:0 ∉ N):
  (stock α F C N n0).promote.ht=0:=by
 have hx:=stock α F C N n0
 refine le_antisymm (sub_nonpos.mpr ?_) hx.promote.ht_nonneg
 apply hx.promote_pot.trans
 apply le_trans _ hx.promote.cap_nonneg
 simp [pot,flux,profile,fun v=>base α F C N v n0]
end Aperture
open Aperture
lemma Estate.chamber [WAPI] {k:Kit C} (E:Estate k)
  (α:Type) [Nonempty α] [Finite α] (F:Frame S) (N:Finset F.M) (n0:0 ∉ N):
  ∃ d:Desk k.setup α,Chamber d F N:=by
 have hx:=stock α F C N n0
 refine ⟨k.desk hx.promote,?_⟩
 constructor
 · rw [k.desk_ht,height α F C N n0]
 · rw [k.desk_e,hx.promote_e]
   exact entropy α F C N n0
 · exact fun _ hn=>hx.promote_ray (free α F C N n0 hn)
 · intro n hn v U i pos clip g
   apply (E.promote hx v).zero F U i pos.hBd g
   exact (hx.watches _).proj_zero (f:=id) i (wall α F C N v hn pos clip) g
theorem Estate.angular [WAPI] {k:Kit C} (E:Estate k):Angular k.setup where
 flank:=E.flank
 scale_ray:=Kit.scale_ray
 chamber:=E.chamber
 common c F N n0 h _ f:=Kit.common c F N n0 h f
end RankCircuits.DeskTheory.Proof
end
section
namespace RankCircuits.DeskTheory.Proof
open Config Clock Filter
open scoped Topology NumberField
variable {S:Scene} {K:Type} [Field K] [NumberField K] {C:Costs S K}
variable {Ω Ω' α β:Type}
open Spectrum
variable {v:FinPlace K}
open Flow (Test Read Ctx Request)
open Kit
variable [WAPI] {k:Kit C}
omit [WAPI] in
lemma span_cases (b:Band) {t:ℝ} (ht:-1< t) (ht':t≤0):
  span b t≤0 ∨ ∃ e:Band,Shutter b t e∧span b t=e.ell∧e ⊆ b:=by
 have ht1:=ht'.trans_lt zero_lt_one
 have ha:=neg_lt_iff_pos_add'.mp ht
 have hb:=sub_pos.mpr ht1
 have pa:=div_pos b.pos ha
 have pb:=div_pos b.pos' hb
 rcases le_or_gt (b.b/(1-t)) (b.a/(1+t)) with g|g
 · exact .inl (max_le le_rfl (Real.log_nonpos (div_pos pb pa).le
    ((div_le_one pa).mpr g)))
 · let e:Band:=⟨_,_,pa,g⟩
   refine .inr ⟨e,⟨ht,ht1,rfl,rfl⟩,max_eq_right e.ell_pos.le,Band.subset_iff.mpr ⟨?_,?_⟩⟩
   · exact (le_div_iff₀ ha).mpr (mul_le_of_le_one_right b.pos.le (by linarith))
   · exact (div_le_iff₀ hb).mpr (le_mul_of_one_le_right b.pos'.le (by linarith))
open Reel
variable {I:Type} [Fintype I] {b:I→Band} {f:I→α→𝓞 K}
omit [WAPI] [NumberField K] in
lemma mem_array (t:ℝ) (i:I):
  ⟨b i,f i,t,1⟩∈(Config.shift t (array S b f)).sensors:=by
 rw [array,map_sum,sensors_sum]
 exact Multiset.mem_sum.mpr ⟨i,Finset.mem_univ i,by rw [shift_mask];simp [mask]⟩
namespace Estate
variable [IsGalois ℚ K] (E:Estate k) [Finite α] [Nonempty α]
include E
lemma span_lower (hb:∀ i,(b i).b≤(b i).a*(v.1.val:ℝ)) (hs:Spread v f)
  {t:ℝ} (ht:-1< t) (ht':t≤0):
  (∑ i,span (b i) t)≤(fresh C α).loss (Config.shift t (array S b f)):=by
 have g:(Config.shift t (array S b f)).Good:=by simp [good_array]
 rw [loss,fresh_e,← k.desk_e (fresh_ready.upgrade g),le_sub_comm]
 have:=E.grading
 have:=E.probing
 apply SpreadCap.bound _ hs
 intro i
 rcases span_cases (b i) ht ht' with le | ⟨e,h,eqn,sub⟩
 · exact .inl le
 · refine .inr ⟨e,?_,E.plant fresh_ready.toStock g (mem_array t i) h,eqn.le⟩
   obtain ⟨l,r⟩:=Band.subset_iff.mp sub
   exact r.trans ((hb i).trans (mul_le_mul_of_nonneg_right l (by positivity)))
lemma rate_lower (hb:∀ i,(b i).b≤(b i).a*(v.1.val:ℝ)) (hs:Spread v f):
  (∑ i,(b i).rate)≤(fresh C α).price .cold (array S b f):=by
 have g (t):(Config.shift t (array S b f)).Good:=by simp [good_array]
 rw [← Config.shift_zero (x:=array S b f)]
 refine Eddy.integrate b (fun t=>(fresh C α).price .cold (Config.shift t _))
  (fun t=>fresh_ready.roll.nonneg (g t)) ?_
 intro s t h st t0
 have sl:=fresh_ready.slope (C:=C) (g s) (t-s)
 rw [Config.shift_shift,add_sub_cancel] at sl
 exact le_trans (add_le_add_right (mul_le_mul_of_nonneg_left
  (E.span_lower hb hs h (st.trans t0)) (sub_nonneg.mpr st)) _) sl
lemma marker (hb:∀ i,(b i).b≤(b i).a*(v.1.val:ℝ)) (hs:Spread v f):
  ∃ x:Desk k.setup α,Marker x b f:=by
 refine ⟨k.desk (mark_ready (b:=b) (f:=f)),?_,?_,?_⟩
 · intro i
   exact E.plant fresh_ready.toStock good_array
    (by simpa using mem_array (S:=S) (b:=b) (f:=f) 0 i) (shutter_zero _)
 · rw [k.desk_e,mark,← fresh_e (C:=C),eq_sub_iff_add_eq,add_comm,← eq_sub_iff_add_eq]
   apply le_antisymm _ (fresh_ready.array_loss (E.arena v) b f)
   simpa [span_zero] using E.span_lower hb hs (by norm_num) le_rfl
 · intro U r d hd c
   rw [k.desk_liquid]
   simpa using mark_ticket (E.rate_lower hb hs) r d hd c
end Estate
end RankCircuits.DeskTheory.Proof
end
section
namespace RankCircuits.DeskTheory.Proof
open Config Clock Filter
open scoped Topology NumberField
variable {S:Scene} {K:Type} [Field K] [NumberField K] {C:Costs S K}
variable {Ω Ω' α β:Type}
open Spectrum
variable {v:FinPlace K}
open Flow (Test Read Ctx Request)
variable [Finite Ω] [Nonempty Ω] {x:Reel C Ω α}
lemma factor_pos (b:Band) {k:ℝ} (hk:1< k):0< factor b k:=
 (add_pos) b.pos' (div_pos (half_pos (sub_pos.mpr b.lt)) (sub_pos.mpr hk))
omit [NumberField K] in
lemma prize_shape (b:Band) (f:α→𝓞 K) {k r:ℝ} (hk:1< k) (hr:0< r):
  ∃ s > 0,
   let z:Sensor K α:=⟨b,f,r,s⟩
   0∈Set.Ioo z.minus z.plus ∧
   (expand b k hk).a≤ z.lo 0∧z.hi 0≤(expand b k hk).b ∧
   ∀ t,z.tent 0 t≤ factor b k*r:=by
 let u:=r/(k-1)
 have up:=div_pos hr (sub_pos.mpr hk)
 have kp:=zero_lt_one.trans hk
 let s:=r+u
 have sk:s=k*u:=by
  dsimp [s,u]
  field_simp [(sub_pos.mpr hk).ne']
  ring
 have sp:0< s:=add_pos hr up
 have plus:=add_pos hr sp
 have minus:r-s=-u:=by unfold s;ring
 refine ⟨s,sp,?_⟩
 dsimp [Sensor.minus,Sensor.plus,Sensor.lo,Sensor.hi,expand,Sensor.tent]
 rw [minus]
 simp only [sub_zero,zero_sub,neg_neg]
 refine ⟨⟨neg_lt_zero.mpr up,plus⟩,(div_le_div_iff₀ kp plus).mpr ?_,
  (div_le_iff₀ up).mpr ?_,?_⟩
 · rw [mul_assoc]
   apply mul_le_mul_of_nonneg_left _ b.pos.le
   linarith [mul_lt_mul_of_pos_left hk hr]
 · rw [sk,mul_assoc]
 · intro t
   rw [show factor b k*r=b.b*r+(b.b-b.a)/2*u by unfold factor u;ring]
   rw [min_le_iff]
   rcases le_total t ((b.a+b.b)/2) with h|h
   · left
     have:=mul_le_mul_of_nonneg_left h plus.le
     dsimp [s] at *
     linarith
   · right
     have:=mul_le_mul_of_nonneg_left h up.le
     dsimp [s,u] at *
     linarith
def zone {L:Type} (w:Word S L α) (F:Frame S) (b:Band):=
 w.cut F (F.slab b) (F.slab_cell b)
lemma zone_mono {L:Type} [NormedField L] {N:Word S L α→ℝ}
  (h:Realizable.{1} N) (w:Word S L α) (F:Frame S)
  {i j:Band} (sub:i ⊆ j):
  N (zone w F i)≤ N (zone w F j):=by
 obtain ⟨M,x,hx⟩:=h
 have sub':F.slab i ⊆ F.slab j:=fun _ m=>sub m
 rw [← hx,← hx,zone,zone,Model.Symbol.eval,Model.Symbol.eval]
 simpa [M.act.inter F (F.slab_cell i) (F.slab_cell j),Set.inter_eq_left.mpr sub'] using
  M.contraction F (F.slab_cell i) (M.act.e F (F.slab j) (x.eval w))
namespace Reel
variable {A:Spectrum.Arena C v.2} {w:World S v.1 α} {f:α→𝓞 K}
lemma Stock.swap (hx:x.Stock) (hw:x.Watches A w)
  {b:Band} {k r:ℝ} (hk:1< k) (hr:0< r)
  (F:Frame S)
  (pay:w.N (zone (.leaf fun i=>v.2 (f i)) F (expand b k hk)) <
   Real.exp (-(factor b k*r))):
  ∃ s > 0,x.price (.fin v) (mask b f r s)≤ x.price (.fin v) 0:=by
 obtain ⟨s,sp,mid,lo,hi,tent⟩:=prize_shape b (f ∘ x.port) hk hr
 let z:Sensor K Ω:=⟨b,f ∘ x.port,r,s⟩
 refine ⟨s,sp,hx.roll.compare_raw _ (good_mask.mpr sp.le) good_zero ?_⟩
 filter_upwards [hw.exposed,(hw.atWord _).eventually (gt_mem_nhds pay)]
  with t ht lim
 rw [trial_cfg,trial_cfg,pull_mask,map_zero,add_zero]
 have val:(x.shot t).cfg.Valid:=ht.valid.1
 rw [← A.base (val.add (good_mask.mpr sp.le)),← A.base val]
 refine (A.add_sensor ht.valid z mid (ht.held.comp f) F ?_).le
 intro i l h a bound
 have sub:i ⊆ expand b k hk:=Band.subset_iff.mpr ⟨lo.trans l,h.trans hi⟩
 obtain ⟨q,hq⟩:=Set.nonempty_Ioo.mpr i.lt
 have lower:=(bound q hq).trans (tent q)
 have save:=(zone_mono (ht.realizable A) _ _ sub).trans
  (lim.le.trans (Real.exp_le_exp.mpr (neg_le_neg lower)))
 rw [Session.signal,Function.comp_apply,zone,Word.map,Word.map] at save
 exact save
variable (b:Band) (f:α→𝓞 K)
lemma Ready.mask_pay (hx:x.Ready) (v:Flavor K) {s:ℝ} (hs:0≤ s) (r:ℝ):
  (x.upgrade (mask b f 0 1)).price v 0+r*x.loss (mask b f 0 1) ≤
   x.price v (mask b f r s):=by
 have g:(mask (S:=S) b f 0 1).Good:=good_mask.mpr zero_le_one
 have h:=hx.support v g good_zero hs r
 rw [add_zero,scale_mask,mul_one,mul_zero,shift_mask,zero_add] at h
 exact (le_sub_iff_add_le.mp h).trans (sub_le_self _ (mul_nonneg hs (hx.roll.nonneg g)))
lemma Ready.reward_pos (hx:x.Ready) (hw:x.Watches A w)
  {k r:ℝ} (hk:1< k) (hr:0< r) (F:Frame S)
  (pay:w.N (zone (.leaf fun i=>v.2 (f i)) F (expand b k hk)) ≤
   Real.exp (-(factor b k*r))):
  (x.upgrade (mask b f 0 1)).price (.fin v) 0+r*x.loss (mask b f 0 1) ≤
   x.price (.fin v) 0:=by
 have lim:Tendsto (fun r=>r) (𝓝[<] r) (𝓝 r):=
  tendsto_id'.mpr nhdsWithin_le_nhds
 apply le_of_tendsto ((lim.mul_const _).const_add _)
 filter_upwards [Ioo_mem_nhdsLT hr] with u hu
 obtain ⟨s,hs,g⟩:=hx.swap hw hk hu.1 F (pay.trans_lt (Real.exp_lt_exp.mpr
  (neg_lt_neg (mul_lt_mul_of_pos_left hu.2 (factor_pos b hk)) )))
 exact (hx.mask_pay b f _ hs.le u).trans g
lemma Ready.arch_discount (hx:x.Ready) (σ:Arch K)
  {h d:ℝ} (hh:0≤ h) (hw:Width f h) (hd:1≤ d):
  (x.upgrade (mask b f 0 1)).price (.arch σ) 0 +
   (-((h+d)/b.a)*x.loss (mask b f 0 1) - 100*Real.exp (-d)/b.a) ≤
   x.price (.arch σ) 0:=by
 let s:=(h+d)/b.a
 have s0:0≤ s:=div_nonneg (add_nonneg hh (zero_le_one.trans hd)) b.pos.le
 rw [← add_sub_assoc,sub_le_iff_le_add]
 refine (hx.mask_pay b f _ s0 (-s)).trans ?_
 apply le_of_tendsto_of_tendsto (hx.roll.tendsto _ (good_mask.mpr s0))
  ((hx.roll.tendsto_base _).add_const _)
 filter_upwards [Clock.eventually_ge 0] with t ht
 rw [Shot.bill,trial_cfg,trial_q,pull_mask,Shot.bill,sub_add_eq_add_sub,
  sub_le_sub_iff_right]
 refine C.arch_held (hx.valid ht) (z:=⟨b,f ∘ x.port,-s,s⟩) s0
  (by simpa [Sensor.plus] using (hx.ported ht).comp f) hd ?_
 intro i
 change d+Real.log (max 1 ‖σ (f (x.port i))‖)≤(h+d)/b.a*b.a
 rw [div_mul_cancel₀ _ b.pos.ne',add_comm h,add_le_add_iff_left,
  Real.log_le_iff_le_exp (by positivity)]
 exact max_le (Real.one_le_exp_iff.mpr hh) (hw _ _)
end Reel
end RankCircuits.DeskTheory.Proof
end
section
namespace RankCircuits.Igneous.Freeze
open NSA Growth ScaleSeq
open EC Crystal.Deck Harp Square
variable {E:Env} {z:Archive}
private lemma wick97:wickRatio^5≤ Q 100000000:=
 (pow_le_one₀ (inv_pos.mpr (Q_pos _)).le (inv_le_one_of_one_le₀ (qlow _))).trans (qlow _)
private lemma rate97 (z:Archive) (l:Level) (b:Hy Bool):Bnd anchorFreq (levelPrice z.E l b)⁻¹:=by
 have p:=levelPrice_pos z.E l b
 have k:=(targetPrice_bound b).1.trans_lt (levelPrice_bound z.E l b).2
 refine Bnd.down ((qB (by decide:3000≤2000000)).times
  ((bsmall (primeBase_size z.E).2).power 2)) (inv_pos.mpr p).le ?_
 rw [←one_div,div_le_iff₀ p]
 rw [←one_div,div_lt_iff₀ (Q_pos _)] at k
 exact k.le.trans_eq (by ring)
private lemma factor97:Bnd anchorFreq (1+1/S):=by
 have t:1≤ S:=P743Read.simpleMono (expJ_large 3).1 (expJ_large 3).2
 rw [one_div]
 exact Bnd.plus (Grow.refl _) (Bnd.down (Grow.refl _)
  (inv_pos.mpr (zero_lt_one.trans_le t)).le (inv_le_one_of_one_le₀ t))
private lemma low97 {u x:Hy ℝ} (h:LowFreq u) (k:Grow anchorFreq x u):x≤ wickRatio^5:=by
 have p:0< u:=(inv_pos.mpr (Q_pos _)).trans_le h.1
 have a:=k.mul (Grow.refl u⁻¹)
 rw [mul_inv_cancel₀ p.ne',←div_eq_mul_inv] at a
 have b:=(div_le_iff₀ p).mp (Bnd.drop a (Q_pos 10000000) (Q_gap (by decide))).le
 refine b.trans ((mul_le_mul_of_nonneg_left h.2 (Q_pos _).le).trans ?_)
 rw [pow_succ' wickRatio 7,←mul_assoc,mul_inv_cancel₀ (Q_pos _).ne',one_mul]
 exact pow_le_pow_of_le_one (inv_pos.mpr (Q_pos _)).le (inv_le_one_of_one_le₀ (qlow _)) (by decide)
namespace Course
variable (C:Course z)
def base:(fixed Nat):=levelC z.E C.level hor
def eta:(fixed Real):=levelPrice z.E C.level hor
theorem cost_eq (c:(fixed Nat)):
  C.cost c=rank z.E*labelCost z.E C.level c*(1+1/S):=by
 rw [cost,ticket_eq]
 rw [hintCast_one,one_pow,one_mul]
theorem cost_base:
  C.cost C.base=rank z.E*(anchorFreq/C.eta)*(1+1/S):=by
 rw [cost_eq,base,labelCost_hor];rfl
theorem admits_base:C.Admits C.base:=by
 refine ⟨levelC_dvd ..,?_⟩
 rw [C.cost_base,div_eq_mul_inv]
 exact (((bsmall (rank_size z.E).2).times
  ((selfB anchorFreq).times (rate97 z C.level hor))).times factor97).drop
  (Q_pos _) (Q_gap (by decide)) |>.le
def scaled (u:(fixed Real)):=
 encode z.E (baseDensity z.E C.level hor) (C.eta*anchorFreq/u)
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 1100000 in
theorem scaled_spec {u} (hu:LowFreq u):
  0<(C.scaled u:(fixed Real)) ∧
  baseDensity z.E C.level hor*(C.scaled u:(fixed Real))^2≤ C.eta*anchorFreq/u ∧
  C.eta*anchorFreq/u< baseDensity z.E C.level hor *
   (C.scaled u:(fixed Real))^2*primeBase z.E^2:=by
 have p:0< u:=(inv_pos.mpr (Q_pos _)).trans_le hu.1
 have m:=master_pos z.E
 have t:=baseBig z.E C.level hor
 have d:0< baseDensity z.E C.level hor:=div_pos (zero_lt_one.trans_le t) m
 refine ⟨?_,encode_spec _ ?_ ?_⟩
 · rw [←hnatCast_zero (α:=ℝ),hnatCast_lt]
   exact encode_pos ..
 · have w:1≤ levelSize z.E C.level hor:=by
    rw [levelSize,←hnatCast_one (α:=ℝ),hnatCast_le]
    simpa using hnat_lt.mp (levelC_pos z.E C.level hor)
   have e:u≤1:=hu.2.trans (pow_le_one₀ (inv_pos.mpr (Q_pos _)).le (inv_le_one_of_one_le₀ (qlow _)))
   rw [le_div_iff₀ p]
   exact mul_le_mul (le_mul_of_one_le_right d.le (one_le_pow₀ w)) (e.trans (qlow _))
    p.le (levelPrice_pos ..).le
 · have v:C.eta≤1:=(levelPrice_bound z.E C.level hor).1.trans
    ((targetPrice_bound _).2.trans (inv_le_one_of_one_le₀ (qlow _)))
   have k:=((pu 2000000 6).times (pu 20000000 6)).drop m (master_size z.E).2.1
   have l:u⁻¹≤ Q 20000000:=by
    simpa only [one_div,inv_inv] using one_div_le_one_div_of_le (inv_pos.mpr (Q_pos _)) hu.1
   rw [div_eq_mul_inv]
   refine lt_of_le_of_lt (mul_le_mul (mul_le_of_le_one_left (Q_pos _).le v) l
    (inv_pos.mpr p).le (Q_pos _).le) (k.trans_le ?_)
   rw [baseDensity,div_mul_eq_mul_div,le_div_iff₀ m,←sq]
   exact le_mul_of_one_le_left (sq_nonneg _) t
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 1250000 in
theorem scaled_cheap {u} (hu:LowFreq u):
  C.cost (C.scaled u)≤ wickRatio^5:=by
 have h:=C.scaled_spec hu
 let w:Hy ℝ:=C.scaled u
 have p:0< u:=(inv_pos.mpr (Q_pos _)).trans_le hu.1
 have d:0< baseDensity z.E C.level hor:=div_pos
  (zero_lt_one.trans_le (baseBig ..)) (master_pos _)
 have a:0< C.eta:=levelPrice_pos ..
 have r:0< anchorFreq:=Q_pos _
 have w0:0< w:=h.1
 have e:labelCost z.E C.level (C.scaled u)=anchorFreq/(baseDensity z.E C.level hor*w^2):=by
  rw [labelCost,div_pow,(ySpan_spec z.E C.level).2,base_hv]
  have t:0< pencilWidth:=Q_pos _
  have v:=h.1
  unfold w
  field_simp
 have m:=mul_pos d (pow_pos w0 2)
 have l:anchorFreq/(baseDensity z.E C.level hor*w^2)≤ primeBase z.E^2*C.eta⁻¹*u:=by
  rw [div_le_iff₀ m]
  apply le_of_mul_le_mul_left _ a
  have k:=(div_lt_iff₀ p).mp h.2.2
  exact k.le.trans_eq (by unfold w;field_simp)
 rw [cost_eq,e]
 apply low97 hu
 have g:=Grow.trans (bn (div_pos r m).le l)
  (Grow.mul (Bnd.times (Bnd.power (bsmall (primeBase_size z.E).2) 2)
   (rate97 z C.level hor)) (Grow.refl u))
 simpa only [one_mul,mul_one] using (((bsmall (rank_size z.E).2).mul g).mul factor97)
theorem admits_scaled {u} (hu:LowFreq u):C.Admits (C.scaled u):=
 ⟨encode_dvd ..,(C.scaled_cheap hu).trans wick97⟩
end Course
def SmallStep (s:Slot) (j:(fixed Int)):=
 Growth.Grow (2) ((j:(fixed Real))) (shearBase*hsqrt s.a)
namespace Torch
variable (T:Torch z)
def returner (j:(fixed Int)):=T.branch (T.rock (iconst _ j))
variable {s:Slot} {j:(fixed Int)}
set_option synthInstance.maxSize 2048 in
theorem stub_small_step (hs:Low s) (hj:SmallStep s j):
  T.stub j≤ wickRatio^5:=by
 rw [stub_formula,div_eq_mul_inv (rank z.E*_)]
 have t:=Grow.mul hj (Grow.refl shearBase⁻¹)
 rw [mul_right_comm shearBase,mul_inv_cancel₀ (epU _).ne',one_mul,←div_eq_mul_inv] at t
 have a:=Grow.pow t 2
 rw [(trop_hsqrt s.a).2,max_eq_left s.a_pos.le] at a
 apply low97 hs.1
 have v:=(((bsmall (rank_size z.E).2).mul (Grow.weaken a)).mul
  (rate97 z T.level ver)).mul factor97
 simpa only [one_mul,mul_one] using! v
theorem small_signal (hs:Low s) (hj:SmallStep s j):
  Signal (wickRatio^5) (T.rock (iconst _ j)):=
 T.rock_signal fun _=>by rw [iconst_apply];exact T.stub_small_step hs hj
theorem returner_clearance (hs:Low s) (hj:SmallStep s j):
  Clearance (T.returner j):=
 ((T.small_signal hs hj).safe wick97).clearance _
end Torch
variable [PlaceAPI]
section
open NSA.Pin27 NSA.ShelfModel NSA.Transfer NSA.Transfer.Prog
set_option maxHeartbeats 490000 in
private lemma job97 {E:EC.Env} {j:Stage} {J:Sample→EC.Job E} (h:Rep j (job E) J):
 Rep j (field E) (fun i=>Igneous.Job.nf (J i)):=by
 have m:=models_push Unit (fun _=>EC.Job E) (fixed (EC.Job E)) Prog.empty (job E)
  (fun _=>()) J (models_empty (j:=j)) h
 have r:=rep_read _ (fun _=>StationField) (fun ρ:Σ _:Unit,EC.Job E=>Igneous.Job.nf ρ.2)
  _ (fixed StationField) (fits _ _ _ _ _ _ m (rep_std j StationField)) _ m
 exact r
private abbrev coal97A (x y:ℝ):=if x=0 then 0 else 2*(x+y)
set_option maxHeartbeats 450000 in
private lemma he97 {j:Stage} {k:NF} {K:Sample→StationField} {s:HFinset hPrimes}
 {S:Sample→Finset Nat.Primes} (d:Rep j k K) (u:Rep j s S):
 Rep j (hsumOn s (fun p:HPrime=>map₂ coal97A (k.diff p) p.log))
  (fun i=>(FMeasure.count (S i)).eval (fun p=>coal97A (diffLog (K i).K p) (Real.log p.val))):=
 rep_heval (rep_std j Nat.Primes) (HMeasure.rep_count (rep_std j Nat.Primes) u)
  _ (fun i p=>coal97A (diffLog (K i).K p) (Real.log p.val))
  (fun _ a _ g=>mapRep₂ coal97A (NF.repD29 (d.reidx a) g)
   (Lift.rep_map Real.log (phnat (Lift.rep_map (fun q:Nat.Primes=>q.val) g))))
set_option maxHeartbeats 380000 in
private lemma sm97 {E:EC.Env} (v:EC.Job E) (S:Finset Nat.Primes):
 (FMeasure.count S).eval (fun p=>coal97A (diffLog v.K p) (Real.log p.val))
 ≤ 2*((FMeasure.count S).eval (diffLog v.K)+∑ p∈E.bad,Real.log p.val):=by
 let c:=∑ p∈E.bad,Real.log p.val
 let f:=diffLog v.K
 rw [FMeasure.eval_count,FMeasure.eval_count]
 change (∑ p∈S,if f p=0 then 0 else 2*(f p+Real.log p.val))≤2*((∑ p∈S,f p)+c)
 have q (p:Nat.Primes):0≤ Real.log p.val:=
  Real.log_nonneg (by exact_mod_cast p.prop.one_lt.le)
 have b:(∑ p∈S,if p∈E.bad then Real.log p.val else 0)≤ c:=by
  rw [←Finset.sum_filter]
  exact Finset.sum_le_sum_of_subset_of_nonneg
   (fun p hp=>(Finset.mem_filter.mp hp).2) (fun p _ _=>q p)
 refine le_trans ?_ (mul_le_mul_of_nonneg_left (add_le_add le_rfl b) zero_le_two)
 rw [←Finset.sum_add_distrib,Finset.mul_sum]
 apply Finset.sum_le_sum
 intro p _
 by_cases e:p∈E.bad
 · rw [if_pos e]
   split
   · exact mul_nonneg zero_le_two (add_nonneg (diffLog_nonneg _ _) (q p))
   · exact le_rfl
 · have t:f p=0:=Unram.diffLog_eq (job_unram E v p e)
   simp [t,e]
end
open NSA.ShelfModel NSA.Transfer in
set_option maxHeartbeats 680000 in
set_option synthInstance.maxSize 2048 in
theorem ash_small (z:Archive):(QS 200).Mod z.main.ash:=by
 let c:=∑ p∈z.E.bad,Real.log p.val
 have v:(QS 200).Mod 2:=(QS 200).mod_std (2:ℝ)
 refine Bnd.down (v.mul (v.mul ((field_rd z.E).add ((QS 200).mod_std c)))) z.main.ash_bounds.1 ?_
 rw [←z.main.sum_diff,Station.ash]
 apply mul_le_mul_of_nonneg_left _ zero_le_two
 obtain ⟨j,J,h⟩:=exists_rep_hy (job z.E)
 obtain ⟨r,S,u⟩:=(rep_hFinset (rep_std j Nat.Primes)).exists_rep z.main.primes
 have d:=(job97 h).reidx r
 exact (ple (he97 d u) (pm (rep_std _ (2:ℝ)) (pa (NF.repS29 d u) (rep_std _ c)))).mpr
  (Filter.Eventually.of_forall fun i=>sm97 (J (r i)) (S i))
private def C97 (z:Archive):=12*(z.main.K0+2)+z.main.ash
private lemma c97 (z:Archive):Bnd (Q 3000000) (C97 z):=
 ((bsmall (grow_std 12)).times (bsmall (B35.plusTwo z.main.bound_K0.2))).plus
  (Grow.change (Grow.change (ash_small z) (QS_cmp 200).1) (qB (by decide)))
open NSA.ShelfModel NSA.Transfer in
set_option maxHeartbeats 1200000 in
private lemma fee97 (z:Archive) (s:Slot) {b:Hy ℝ} (h:s.t*C97 z≤ b*s.ell):
  z.main.frostFee s≤ b*s.nu:=by
 have m:0≤ z.main.K0+2:=add_nonneg (zero_le_one.trans z.main.bound_K0.1) zero_le_two
 have v:=mul_pos s.t_pos s.nu_pos
 have l:hlog (2/s.ell)≤2/s.ell:=by
  obtain ⟨j,a,e⟩:=exists_rep_hy (2/s.ell)
  exact (ple (Lift.rep_map Real.log e) e).mpr (((ple (pz j) e).mp
   (div_nonneg zero_le_two s.ell_pos.le)).mono fun _ k=>Real.log_le_self k)
 rw [Station.frostFee,Station.tax,Slot.self]
 refine (add_le_add (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
  (mul_le_mul_of_nonneg_left l v.le) m) (by norm_num))
  (div_le_div_of_nonneg_left (mul_nonneg v.le z.main.ash_bounds.1)
   s.ell_pos (s.ell_lt.le.trans one_le_two))).trans ?_
 exact le_trans (le_of_eq (show _=s.t*C97 z/s.ell*s.nu by unfold C97;ring))
  (mul_le_mul_of_nonneg_right ((div_le_iff₀ s.ell_pos).mpr h) s.nu_pos.le)
set_option maxHeartbeats 1400000 in
theorem frost_low (z:Archive) {s:Slot} (l:Low s):
  z.main.frostFee s≤ wickRatio*s.nu/Q 2000000:=by
 have p:=Q_pos 2000000
 have r:0< wickRatio:=inv_pos.mpr (Q_pos _)
 have w:=lowWidth_rule
 have u:lowWidth≤1:=by
  apply le_of_pow_le_pow_left₀ (by decide:10≠0) zero_le_one
  rw [w.2,one_pow]
  exact inv_le_one_of_one_le₀ (qlow _)
 let d:=4*C97 z*Q 2000000
 have e:d^2≤ Q 10000000:=(K36.cap ((((bsmall (grow_std 4)).times (c97 z)).times
  (qB (by decide))).power 2) (Q_gap (by decide)) (Q_pos _)).le
 have a:wickRatio*d≤ lowWidth:=by
  apply le_of_sq_le_sq _ w.1.le
  rw [mul_pow]
  apply (mul_le_mul_of_nonneg_left e (sq_nonneg wickRatio)).trans
  rw [sq,mul_assoc,wickRatio,inv_mul_cancel₀ (Q_pos _).ne',mul_one]
  exact w.2.symm.le.trans (pow_le_pow_of_le_one w.1.le u (by decide))
 have m:0≤ C97 z:=by
  have h:=z.main.bound_K0.1
  have k:=z.main.ash_bounds.1
  unfold C97
  positivity
 rw [mul_div_right_comm]
 apply fee97
 refine (mul_le_mul_of_nonneg_right l.2.2.2.2 m).trans (le_trans ?_
  (mul_le_mul_of_nonneg_left l.2.1 (div_pos r p).le))
 rw [div_mul_eq_mul_div,le_div_iff₀ p]
 unfold d at a
 linarith only [mul_le_mul_of_nonneg_left a r.le]
set_option maxHeartbeats 1200000 in
theorem frost_high (z:Archive):
  z.main.frostFee hiSlot≤ hiSlot.mu/Q 2000000:=by
 have h:(C97 z*Q 3000000)^2≤ Q 10000000:=
  (K36.cap (((c97 z).times (selfB _)).power 2) (Q_gap (by decide)) (Q_pos _)).le
 have r:0< wickRatio:=inv_pos.mpr (Q_pos _)
 have a:hsqrt wickRatio*(C97 z*Q 3000000)≤1:=by
  apply le_of_sq_le_sq _ zero_le_one
  rw [mul_pow,(trop_hsqrt _).2,max_eq_left r.le,one_pow]
  exact (mul_le_mul_of_nonneg_left h r.le).trans_eq (inv_mul_cancel₀ (Q_pos _).ne')
 refine (fee97 z hiSlot (b:=1) ?_).trans ?_
 · rw [hiSlot_eq.2.2,Slot.ell,hiSlot_eq.2.1,←div_eq_mul_inv,le_div_iff₀ (Q_pos _),mul_assoc]
   exact a
 · rw [one_mul]
   simpa only [Slot.a,hiSlot_eq.1] using hiSlot.nu_bounds.2
end RankCircuits.Igneous.Freeze
end
section
namespace RankCircuits.PF
open OAI.NumberTheory.Transcendence.Tensor
open Real (log exp)
open Filter Topology
variable {S:Scene} {K:Type} [Field K]
abbrev Factor:Type:=Set.Ioi (0:ℝ)
def Factor.prod (a b:Factor):Factor:=⟨a.val*b.val,Set.mem_Ioi.mpr (mul_pos (Set.mem_Ioi.mp a.2) (Set.mem_Ioi.mp b.2))⟩
lemma Factor.pos (a:Factor):0< a.val:=a.2
lemma Menu.scale_prod (m:Menu S K) {r s:ℝ} (hr:0< r) (hs:0< s):
  m.scale _ (mul_pos hr hs)=(m.scale s hs).scale r hr:=by
 simp [Menu.scale,Card.scale,Scene.mul_smul_site hr.le hs.le,div_eq_mul_inv,mul_assoc]
lemma Menu.scale_pay (m:Menu S K) {r} (hr:0< r) {d e} (he:e=d/r):
  (m.scale r hr).pay d=(m.pay e).scale r hr:=by
 simp [Menu.scale,Menu.pay,Card.scale,Card.pay,he,mul_div_assoc',div_mul_eq_mul_div]
lemma Menu.pay_zero (m:Menu S K):m.pay 0=m:=by
 simp [Menu.pay,Card.pay]
variable (x y:Bag S K)
namespace Bag
def scale (r:Factor) (x:Bag S K):Bag S K:=x.map (Menu.scale r.val r.pos)
lemma scale_add (r):scale r (x+y)=scale r x+scale r y:=Multiset.map_add ..
lemma pay_add (d):pay d (x+y)=pay d x+pay d y:=Multiset.map_add ..
lemma scale_prod (r s):scale (Factor.prod r s) x=scale r (scale s x):=by
 unfold scale
 rw [Multiset.map_map]
 exact congrArg (Multiset.map · x) (funext fun m=>m.scale_prod r.pos s.pos)
lemma scale_pay (r:Factor) {d e:ℝ} (he:e=d/r.val):
  pay d (scale r x)=scale r (pay e x):=by
 unfold pay scale
 simp only [Multiset.map_map]
 exact congrArg (Multiset.map · x) (funext fun m=>m.scale_pay r.pos he)
lemma zero_pay:pay 0 x=x:=by
 simp [pay,show Menu.pay (S:=S) (K:=K) 0=id from funext Menu.pay_zero]
lemma pay_empty (d:ℝ):pay d (0:Bag S K)=0:=rfl
end Bag
variable {a:Air K} {c c':ℝ}
lemma Menu.scale_play (m:Menu S K) (i:State S a.v a.na c)
  {r} (hr:0< r) (e:c'=c/r):
  (m.scale r hr).play a.σ i=m.play a.σ (i.zoom r hr c' e):=by
 unfold Menu.play
 refine iSup_congr ?_
 rintro (_|j)
 · rfl
 · simp [Menu.action,Menu.scale,Card.play,Card.scale,Round.zoom_cost,State.zoom_t,
    div_eq_mul_inv,mul_assoc]
variable [NumberField K]
lemma Menu.scale_eval (m:Menu S K) (h:Valid a c) (p:a.Rep S c)
  {r} (hr:0< r) (e:c'=c/r):
  (m.scale r hr).eval a.σ p=m.eval a.σ (p.zoom r hr c' e):=by
 refine tendsto_nhds_unique (m.scale r hr |>.tendsto a.σ p h.mode) ?_
 subst c'
 have t:=m.tendsto a.σ (p.zoom r hr _ rfl) (h.mode.zoom hr)
 rw [Rep.zoom_f,tendsto_map'_iff] at t
 exact t.congr' (Eventually.of_forall fun i=>(m.scale_play i hr rfl).symm)
omit [NumberField K] in
lemma Air.profile_one (p:a.Rep S c) (m:Menu S K):
  a.profile p {m}=m.eval a.σ p:=by
 change (Multiset.map (fun u:Menu S K=>u.eval a.σ p) ({m}:Bag S K)).sum=_
 simp
lemma Air.zoom_eq (h:Valid a c) (p:a.Rep S c) (r:Factor) (e:c'=c/r.val):
  a.profile p (x.scale r)=a.profile (p.zoom r.val r.pos c' e) x:=by
 change ((x.scale r).map (fun m=>m.eval a.σ p)).sum =
  (x.map (fun m=>m.eval a.σ (p.zoom r.val r.pos c' e))).sum
 rw [Bag.scale,Multiset.map_map]
 exact congrArg (fun f=>(Multiset.map f x).sum) (funext fun m=>m.scale_eval h p r.pos e)
lemma Air.bounded (h:Valid a c):
  Mean.Bounded (fun p:a.Rep S c=>a.profile p x):=by
 induction x using Multiset.induction_on with
 | empty=>simp only [map_zero];exact .const 0
 | cons m x ih =>
   simp only [← Multiset.singleton_add,map_add,Air.profile_one]
   exact (m.bounded a.σ h.mode).add ih
lemma Menu.pay_bound (m:Menu S K) (h:Valid a c):
  ∃ C,∀ (p:a.Rep S c) (d δ:ℝ),0≤δ→d≤δ →
   (m.pay d).eval a.σ p≤ m.eval a.σ p+C*δ:=by
 obtain ⟨b,hb⟩:=(Set.finite_range (fun i=>(m.card i).bill)).bddAbove
 refine ⟨|b|,fun p d δ hn hd=>le_of_tendsto_of_tendsto'
  ((m.pay _).tendsto _ p h.mode) ((m.tendsto _ p h.mode).add_const _) ?_⟩
 intro i
 refine (m.pay d).play_le _ _ ((m.floor_le a.σ i).trans (by exact le_add_of_nonneg_right (by positivity))) ?_
 intro (j:m.I)
 have hv:=m.card_le a.σ i j
 have hw:(m.card j).bill≤ b:=hb (Set.mem_range_self j)
 unfold Card.play at hv
 simp only [pay,Card.pay,Card.play]
 linarith only [hv,mul_le_mul_of_nonneg_left hd (m.card j).nonneg,
  mul_le_mul_of_nonneg_right (hw.trans (le_abs_self b)) hn]
lemma Air.pay_bound (h:Valid a c):
  ∃ C,∀ (p:a.Rep S c) (d δ:ℝ),0≤δ→d≤δ →
   a.profile p (x.pay d)≤ a.profile p x+C*δ:=by
 induction x using Multiset.induction_on with
 | empty=>exact ⟨0,by simp [Bag.pay_empty]⟩
 | cons m x ih =>
   obtain ⟨A,hA⟩:=m.pay_bound h
   obtain ⟨B,hB⟩:=ih
   refine ⟨A+B,fun p d δ hn hd=>?_⟩
   rw [← Multiset.singleton_add,Bag.pay_add,show Bag.pay d {m}={m.pay d}
    by simp [Bag.pay]]
   simp only [map_add,Air.profile_one]
   linarith only [hA p d δ hn hd,hB p d δ hn hd]
end RankCircuits.PF
end
section
namespace RankCircuits
open NSA Growth ScaleSeq Square Igneous Freeze HX HX.Obj VF Assembly Pas
namespace Pas
variable {G:Scale} {a b c r:G.R}
def Soft (a b:G.R):=∃ u:G.R,AlmostEq 2 u 1∧AlmostLE 2 (u*a) b
namespace Soft
private lemma inv97 (h:AlmostEq 2 r 1):
  0< r∧Grow 2 r⁻¹ 1∧AlmostEq 2 r⁻¹ 1:=by
 have q:0< r:=by
  have k:=Much.abs_lt h.symm
  rw [abs_one] at k
  exact (sub_lt_self_iff (1:G.R)).mp ((le_abs_self _).trans_lt k)
 have t:Grow 2 1 r:=by
  by_contra w
  have m:=Much.add h.symm (show Much 2 r 1 from w)
  rw [sub_add_cancel] at m
  exact m (Grow.refl _)
 have b:=t.inv_bounded
 have a:=h.symm.mul_right b
 rw [one_mul,mul_inv_cancel₀ q.ne'] at a
 exact ⟨q,b,a⟩
lemma direct (h:AlmostLE 2 a b):Soft a b:=
 ⟨1,AlmostEq.refl _,by rwa [one_mul]⟩
lemma trans (h:Soft a b) (k:Soft b c):Soft a c:=by
 obtain ⟨u,x,y⟩:=h
 obtain ⟨v,p,q⟩:=k
 have m:=p.bounded (Grow.refl _)
 refine ⟨v*u,(x.mul_left m).trans ?_,?_⟩
 · rwa [mul_one]
 rw [mul_assoc]
 exact (y.mul_left_nonneg (inv97 p).1.le m).trans q
lemma shrink (h:Soft a b):Soft (3/4*a) (3/4*b):=by
 obtain ⟨u,x,y⟩:=h
 refine ⟨u,x,?_⟩
 rw [mul_left_comm]
 exact y.mul_left_nonneg (by norm_num) (Grow.of_abs_le (by norm_num))
lemma firm (h:Soft a b) (small:Grow 2 b 1) (nn:0≤ a):AlmostLE 2 a b:=by
 obtain ⟨u,x,y⟩:=h
 obtain ⟨p,m,e⟩:=inv97 x
 have v:=y.mul_left_nonneg (inv_pos.mpr p).le m
 rw [inv_mul_cancel_left₀ p.ne'] at v
 apply v.trans
 simpa only [one_mul] using (e.mul_right small).le
lemma of_square (nn:0≤ b) (h:Soft (a^2) (b^2)):Soft a b:=by
 obtain ⟨u,x,y⟩:=h
 let t:=min u 1
 have l:AlmostEq 2 t 1:=by
  simpa only [min_self] using x.min (AlmostEq.refl 1)
 have k:t^2≤ u:=by
  rw [sq]
  exact (mul_le_of_le_one_right (inv97 l).1.le (min_le_right u 1)).trans (min_le_left ..)
 refine ⟨t,l,Pas.of_square nn (AlmostLE.trans ?_ y)⟩
 rw [mul_pow]
 exact AlmostLE.of_le (mul_le_mul_of_nonneg_right k (sq_nonneg _))
lemma via (near:AlmostEq 2 r 1) (h:AlmostLE 2 a (r*b)):Soft a b:=by
 obtain ⟨p,m,e⟩:=inv97 near
 have l:=h.mul_left_nonneg (inv_pos.mpr p).le m
 rw [inv_mul_cancel_left₀ p.ne'] at l
 exact ⟨_,e,l⟩
end Soft
variable {z:Archive} {s:Slot} {p:HPrime} {e:(fixed Nat)}
private lemma near_band (z:Archive) (n:Much 2 s.ell 1):
  AlmostEq 2 (z.main.band s) 1:=by
 have m:Grow 2 (s.b/s.a) 1:=
  (Grow.of_abs_le ((abs_of_pos (div_pos s.b_pos s.a_pos)).le.trans
   (s.de37.trans (le_abs_self _)))).trans (Grow.base_of_le le_rfl)
 have t:=Foam.Matches.of_res z.main.G _ (Grow.weaken m)
 apply (t.iff_aeq (Foam.Matches.one _) (Foam.Matches.ofNat _ 2)).mpr
 apply Grow.trans_much _ (Much.mul_bounded n m)
 apply Grow.of_abs_le
 rw [show s.b/s.a-1=(s.b-s.a)/s.a by rw [sub_div,div_self s.a_pos.ne'],
  abs_of_pos (div_pos (sub_pos.mpr s.lt) s.a_pos)]
 apply le_trans _ (le_abs_self _)
 rw [← mul_div_assoc,mul_comm s.ell]
 exact div_le_div_of_nonneg_right s.rel_width.2 s.a_pos.le
namespace Hold
variable (h:Hold z s p e) (n:Much 2 s.ell 1)
variable {X Y:(z.main.X s).Flag}
variable (x:Station.SheetStable pin X) (y:Station.SheetStable pin Y)
include h n x y
lemma soft_bite:Soft (bite ((z.main.engrave s p e) X) ((z.main.engrave s p e) Y)) (bite X Y):=by
 apply Soft.of_square (X.ntail_nonneg Y 0)
 apply Soft.via (near_band z n)
 exact fun u=>(h.vaulted.contract x y).ntail_sq (Grow.weaken u)
lemma soft_nd:Soft (((z.main.engrave s p e) X).nd ((z.main.engrave s p e) Y)) (X.nd Y):=by
 apply Soft.of_square (X.nd_nonneg Y)
 apply Soft.via (near_band z n)
 exact fun u=>(h.vaulted.contract x y).nd_sq (h.vaulted.contract y x) (Grow.weaken u)
end Hold
end Pas
end RankCircuits
end
section
open scoped Classical
namespace EllipticRank.Wind
open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.DeskTheory OAI.NumberTheory.RankCircuits.DeskTheory.Proof
open Config Spectrum Aperture Filter MeasureTheory
open scoped RealInnerProductSpace NumberField
variable {S:Scene} {ι:Type} [Fintype ι]
 {F:Type} [Field F] [NumberField F]
section Width
theorem weight_eq_mass (a:Chart S ι) (K:Sector ι):
  chamberWeight (frame a) K.normals=K.mass:=by
 have m:=margin (frame a) K.normals K.zero_notMem_normals
 have hU:=Finset.singleton_nonempty (0:Face ι)
 have w:=width_limit K hU (Finset.subset_insert (coord none) _)
 simp only [camp,Finset.image_insert,Finset.image_singleton,dual_void,map_zero,
  Finset.union_insert,Finset.union_singleton,
  faceTop_sup hU,faceTop_sup (Finset.insert_nonempty _ _),
  Finset.sup'_insert hU,Finset.sup'_singleton,zero_apply,
  coord_apply,dir_none,sup_of_le_left zero_le_one,sub_zero,setIntegral_const,smul_eq_mul,
  mul_one] at w
 refine tendsto_nhds_unique m (w.congr fun t=>?_)
 unfold rays
 rw [show (fun x y:(frame a).E=>Classical.propDecidable (x=y)) =
   (inferInstance:DecidableEq (EuclideanSpace ℝ ι)) from Subsingleton.elim ..]
 rfl
end Width
section Fresh
variable (C:Costs S F) (a:Chart S ι) (K:Sector ι)
 (α:Type) [Finite α] [Nonempty α]
def sectorReel:Reel C α α:=
 (reel α (frame a) C K.normals).promote
lemma sectorReady:(sectorReel C a K α).Ready:=
 (stock α (frame a) C _ K.zero_notMem_normals).promote
abbrev sectorStation:Station C α:=(sectorReady C a K α).box
variable {C} [WAPI] {k:Kit C}
lemma sectorChamber (E:Estate k):
  Chamber (k.desk (sectorReady C a K α)) (frame a) K.normals:=by
 let N:Finset (frame a).M:=K.normals
 have n0:0 ∉ N:=K.zero_notMem_normals
 have hx:=stock α _ C N n0
 change Chamber (k.desk hx.promote) (frame a) N
 constructor
 · rw [k.desk_ht,height _ _ _ _ n0]
 · rw [k.desk_e,hx.promote_e]
   exact Aperture.entropy _ _ _ _ n0
 · exact fun _ hn=>hx.promote_ray (Aperture.free _ _ _ _ n0 hn)
 · intro n hn v U i pos clip g
   apply (E.promote hx v).zero _ U i pos.hBd g
   exact (hx.watches _).proj_zero (f:=id) i (Aperture.wall _ _ _ _ v hn pos clip) g
open Clock in
lemma sectorWall (E:Estate k) (n:(frame a).M) (hn:n∈K.normals):
  (k.desk (sectorReady C a K α)).Wall (frame a) n id:=by
 let N:Finset (frame a).M:=K.normals
 have n0:0 ∉ N:=K.zero_notMem_normals
 have hx:=stock α _ C N n0
 change (k.desk hx.promote).Wall (frame a) n id
 rintro v U i bd ⟨b,hb,e⟩ g
 apply (E.promote hx v).zero _ U i bd g
 refine (hx.watches _).proj_zero (f:=id) i ?_ g
 intro B
 filter_upwards [rest_tendsto.eventually (Clock.eventually_now 0),
  rest_tendsto.eventually (Clock.eventually_now (B/b))] with s s0 sb
 refine ⟨s.rest.now • n,?_,?_⟩
 · rw [Scene.shift_zero]
   exact crown_low _ _ _ _ _ _ hn
 · intro q hq
   rw [real_inner_smul_left]
   exact ((div_le_iff₀ hb).mp sb).trans (mul_le_mul_of_nonneg_left (e _ hq) s0)
end Fresh
end EllipticRank.Wind
end
section
namespace RankCircuits.DeskTheory.Proof
open Config Clock Filter
open scoped Topology NumberField
variable {S:Scene} {K:Type} [Field K] [NumberField K] {C:Costs S K}
variable {Ω Ω' α β:Type}
open Spectrum
variable {v:FinPlace K}
open Flow (Test Read Ctx Request)
open Kit
variable [WAPI] {k:Kit C}
omit [WAPI] in
lemma arch_count:wt K*Fintype.card (Arch K)=1:=by
 simp [wt,Arch,NumberField.Embeddings.card,Module.finrank_pos.ne']
namespace Estate
variable (E:Estate k) [Finite Ω] [Nonempty Ω] {x:Reel C Ω α}
include E
lemma reward (hx:x.Ready) (b:Band) (f:α→𝓞 K) (r:ℝ)
  (h:Reward (k.desk hx) b f v r):
  (x.upgrade (mask b f 0 1)).price (.fin v) 0+r*x.loss (mask b f 0 1) ≤
   x.price (.fin v) 0:=by
 rcases h with rfl|⟨pos,j,hj,F,h⟩
 · rw [zero_mul,add_zero]
   exact hx.upgrade_na .fin (by simp) good_zero
 exact hx.reward_pos b f (E.watch hx v) hj pos F (by
  simpa [radialNorm,World.N,zone,Model.Symbol.eval] using h)
variable [IsGalois ℚ K]
lemma step_reel (hx:x.Ready) (b:Band) (f:α→𝓞 K):
  ∃ y,SensorStep (k.desk hx) b f y:=by
 have hT:(mask (S:=S) b f 0 1).Good:=by simp
 refine ⟨k.desk (hx.upgrade hT),?_⟩
 constructor
 · exact k.dom_of_extension _ _ (hx.upgrade_ext hT)
 · exact E.upgrade hx hT
 · exact E.plant hx.toStock hT (by simp [mask]) (shutter_zero b)
 · rw [desk_e,desk_e]
   exact hx.mask_loss (E.arena Classical.ofNonempty) b f
 · intro h d hh hw hd s r hr
   rw [desk_e,desk_e,desk_ht,desk_ht]
   have pay:=hx.liquid_rebate (hx.upgrade hT) (t:=0) (u:=0)
    (fun _=>hx.upgrade_na .fin hT good_zero) s (fun v=>r v*x.loss (mask b f 0 1))
    (fun _=>_)
    (fun v m=>E.reward hx b f _ (hr v m))
    (fun σ=>hx.arch_discount b f σ hh hw hd)
   rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
    ← mul_assoc (wt K) (Fintype.card (Arch K):ℝ),arch_count,
    ← Finset.sum_mul,Reel.Ready.liquid_zero,Reel.Ready.liquid_zero] at pay
   unfold Reel.loss at pay
   linarith only [pay,hx.upgrade_cap hT]
theorem sensors:Sensors k.setup where
 cap x v b f:=by
  have:=E.grading
  have:=E.probing
  exact SpreadCap.ceiling x v b f
 marker _ _ _:=E.marker
 sensor x:=E.step_reel (st x).ready
end Estate
end RankCircuits.DeskTheory.Proof
end
section
namespace RankCircuits.PF
open OAI.NumberTheory.Transcendence.Tensor
open Real (log exp)
open Filter Topology
variable {S:Scene} {K:Type} [Field K]
open OAI.NumberTheory.ExtendedRiemannHypothesis Set
def defect {A:Type} (d:A→A→ℝ) (t:ℝ) (x y z:A):=
 √((1-t)*d x z^2+t*d y z^2 - t*(1-t)*d x y^2)
variable {v:AbsoluteValue K ℝ} {k t:ℝ}
section
variable [Price.Geometry] {A D X:Type} [Fintype D] [Finite X]
lemma approximate_between {W:Finset A→ℝ} (p:Price W v)
  (L:Layout D X) (T:X→K) (x y z:D→A) (ht:t∈Icc 0 1):
  p.real (L.map z) T≤(1-t)*p.real (L.map x) T+t*p.real (L.map y) T +
   ∑ i,defect p.d t (x i) (y i) (z i)*log (Nat.card (L.Leg i)):=by
 classical
 let:DecidableEq (A ⊕ D):=Classical.typeDecidableEq _
 obtain ⟨_,q,hq,hb⟩:=Price.Geometry.insert_many p x y _ (fun _=>ht)
 have e (f:D→A):
   p.real (L.map f) T=q.real (L.map (Sum.inl ∘ f)) T:=by
  rw [Layout.map_comp]
  exact congrArg (WithBot.unbotD 0) (hq _ T).symm
 rw [e x,e y,e z]
 have hc:=q.real_between L T (Sum.inl ∘ x) (Sum.inl ∘ y) Sum.inr ht (fun i _=>hb i)
 refine (sub_le_iff_le_add'.mp ((le_abs_self _).trans
  (q.move_on L T (Sum.inl ∘ z) Sum.inr Finset.univ (by simp)))).trans
  (add_le_add hc (Finset.sum_le_sum fun i _ =>
   mul_le_mul_of_nonneg_right ?_ (Real.log_natCast_nonneg _)))
 change q.d _ _≤_
 rw [q.d_comm]
 refine Real.le_sqrt_of_sq_le ?_
 simpa only [Function.comp_apply,hq.d] using Price.Geometry.cat q ht (hb i) (.inl (z i))
lemma q_between (p:QPrice A v true k) (hv:IsNonarchimedean v) (hk:0≤ k)
  (L:Layout D X) (T:X→K) (x y z:D→A) (ht:t∈Icc 0 1):
  p.real (L.map z) T≤(1-t)*p.real (L.map x) T+t*p.real (L.map y) T +
   ∑ i,defect p.dist t (x i) (y i) (z i)*log (Nat.card (L.Leg i)):=by
 obtain ⟨_,h,e⟩:=QPrice.exists_target hv hk
 exact approximate_between (p.toPrice h e) L T x y z ht
end
lemma affine_defect {A:Type} [NormedAddCommGroup A] [NormedSpace ℝ A] (x y:A) (r:ℝ):
  defect dist r x y ((1-r) • x+r • y)=0:=by
 simp only [defect,dist_eq_norm]
 rw [show x - ((1-r) • x+r • y)=r • (x-y) by module,
  show y - ((1-r) • x+r • y)=(r-1) • (x-y) by module]
 simp only [norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
 apply (congrArg Real.sqrt ?_).trans Real.sqrt_zero
 ring
variable {b:Bool}
lemma Rep.small_defect (p:Rep S v b k) {x y z} (h:Scene.Mix t x y z):
  Tendsto (fun i=>defect i.price.dist t x y z) p.f (𝓝 0):=by
 cases h with
 | apt a u w =>
   have sq r s:=(p.good.step (.apt a r s)).pow 2
   rw [← affine_defect u w t]
   exact ((((sq ..).const_mul _).add ((sq ..).const_mul _)).sub ((sq ..).const_mul _)).sqrt
lemma Rep.exact_defect (p:Rep S v true k) (x y z:ℝ) (hz:z=(1-t) • x+t • y):
  ∀ᶠ i in p.f,defect i.price.dist t (S.core x) (S.core y) (S.core z)=0:=by
 let R:=|x|+|y|+|z|
 filter_upwards [p.good.core rfl R] with i hi
 have hx:x∈Icc (-R) R:=by constructor <;> (unfold R;linarith only [le_abs_self x,le_abs_self y,le_abs_self z,neg_le_abs x,neg_le_abs y,neg_le_abs z])
 have hy:y∈Icc (-R) R:=by constructor <;> (unfold R;linarith only [le_abs_self x,le_abs_self y,le_abs_self z,neg_le_abs x,neg_le_abs y,neg_le_abs z])
 have hz':z∈Icc (-R) R:=by constructor <;> (unfold R;linarith only [le_abs_self x,le_abs_self y,le_abs_self z,neg_le_abs x,neg_le_abs y,neg_le_abs z])
 rw [defect,hi _ hx _ hz',hi _ hy _ hz',hi _ hx _ hy,hz]
 exact affine_defect x y t
variable (C:Card S K) (σ:Arch K) (p:Cold S)
lemma ray_term (j:C.D) (ht:0< t):
  Tendsto (fun i=>defect i.price.dist t 0 (C.site j) (t • C.site j) *
   log (Nat.card ((C.round i.t).lay.Leg j))) p.f (𝓝 0):=by
 by_cases h:C.site j∈range S.core
 · obtain ⟨r,hr⟩:=h
   apply tendsto_const_nhds.congr'
   filter_upwards [p.exact_defect 0 r (t*r) (t:=t) (by simp)] with i hi
   rw [Scene.core_zero] at hi
   rw [← hr,Scene.smul_core ht.le,hi,zero_mul]
 obtain ⟨b,hb⟩:=C.leg j h
 have hm:Scene.Mix t 0 (C.site j) (t • C.site j):=by
  obtain ⟨a,x,e⟩:=Scene.exists_site (C.site j)
  rw [← e,← a.site_smul ht.le]
  simpa using Scene.Mix.apt (t:=t) a 0 x
 have l:=(p.small_defect hm).mul_const b
 rw [zero_mul] at l
 refine squeeze_zero' (.of_forall fun i =>
  mul_nonneg (Real.sqrt_nonneg _) (Real.log_natCast_nonneg _))
  ((p.good.temp.eventually hb).mono fun i hi =>
   mul_le_mul_of_nonneg_left hi (Real.sqrt_nonneg _)) l
private lemma unbot_nonpos {x:WithBot ℝ} (h:x≤0):x.unbotD 0≤0:=by
 cases x with
 | bot=>exact le_rfl
 | coe=>exact WithBot.coe_le_coe.mp h
lemma origin_le {D X:Type} [Finite X]
  (i:State S (trivAV ℂ) true 0) (L:Layout D X) (T:X→ℂ):
  i.price.real (L.map fun _=>0) T≤0:=by
 let:=Fintype.ofFinite X
 rw [Layout.map_const]
 apply unbot_nonpos
 rw [QPrice.val_atom,QPrice.width_singleton_na,soft_zero]
 apply Finset.sup_le
 intro x _
 cases logBot _ <;> simp [scaleBot]
variable [Price.Geometry]
lemma ray_card (ht:0< t) (ht':t≤1) {δ:ℝ} (hd:0<δ):
  ∀ᶠ i in p.f,(C.scale t ht).play σ i≤ C.play σ i+δ:=by
 let:=Fintype.ofFinite C.D
 have l:=(tendsto_finsetSum Finset.univ (fun j _=>ray_term C p j ht)).const_mul (C.rate/t)
 rw [Finset.sum_const_zero,mul_zero] at l
 filter_upwards [l.eventually (ge_mem_nhds hd)] with i hi
 have h:=q_between i.price (trivAV_ultra _) (by simp) (C.round i.t).lay
  (σ ∘ (C.round i.t).tensor) (fun _=>0) C.site (fun j=>t • C.site j) ⟨ht.le,ht'⟩
 simp only [Card.play,Card.scale,Round.cost]
 have hj:=div_pos C.pos ht
 have ho:=origin_le i (C.round i.t).lay (σ ∘ (C.round i.t).tensor)
 have hh:=mul_le_mul_of_nonneg_left h hj.le
 have hz:=mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hj.le (sub_nonneg.mpr ht')) ho
 rw [mul_add,mul_add,← mul_assoc _ t,div_mul_cancel₀ _ ht.ne'] at hh
 linarith only [hi,hh,hz]
lemma ray_menu (m:Menu S K) (ht:0< t) (ht':t≤1):
  (m.scale t ht).eval σ p≤ m.eval σ p:=by
 refine le_of_forall_pos_le_add fun δ hd=>le_of_tendsto_of_tendsto
  ((m.scale t ht).tendsto σ p (.cold σ)) ((m.tendsto σ p (.cold σ)).add_const δ) ?_
 filter_upwards [eventually_all.mpr fun a=>ray_card (m.card a) σ p ht ht' hd] with i hi
 exact (m.scale t ht).play_le σ i ((m.floor_le σ i).trans (by linarith))
  fun a=>(hi a).trans (add_le_add (m.card_le σ i a) le_rfl)
lemma ray_mono [NumberField K] (x:Bag S K) {r s:Factor} (h:r≤ s)
  (q:(cold K).Rep S 0):
  (cold K).profile q (x.scale r)≤(cold K).profile q (x.scale s):=by
 let a:Factor:=⟨r.val/s.val,Set.mem_Ioi.mpr (div_pos r.pos s.pos)⟩
 have ha:a.val≤1:=(div_le_one s.pos).mpr h
 rw [show r=a.prod s from Subtype.ext (div_mul_cancel₀ _ s.pos.ne').symm,Bag.scale_prod]
 generalize x.scale s=y
 induction y using Multiset.induction_on with
 | empty=>exact le_rfl
 | cons m y ih =>
   rw [← Multiset.singleton_add,Bag.scale_add,map_add,map_add]
   apply add_le_add _ ih
   simp only [Bag.scale,Multiset.map_singleton,Air.profile_one]
   exact ray_menu (arch0 K) q m a.pos ha
end RankCircuits.PF
end
section
namespace RankCircuits
open NSA Growth ScaleSeq Square Igneous Freeze HX HX.Obj VF Assembly Pas
namespace Pas
private lemma driveFloor97:1≤(drive:fixed ℝ):=by
 simpa using (hintCast_le (α:=ℝ)).mpr (hint_lt.mp drive_pos)
private lemma shearCap97:shearBase≤2*Q 10000000^(22:ℕ)*(drive*pencilWidth):=by
 have l:shearBase/(pencilWidth*Q 10000000^(22:ℕ))≤2*drive:=by
  linarith only [drive_round.1,driveFloor97]
 exact ((div_le_iff₀ (mul_pos (Q_pos _) (pow_pos (Q_pos _) _))).mp l).trans_eq (by ring)
end Pas
namespace Assembly.Cab
variable [PlaceAPI]
open Shore
variable {z:Archive} {s:Slot} {p:HPrime} {q r:HParam}
variable {m e:(fixed Nat)} {t:(fixed Int)}
omit [PlaceAPI] in
open NSA.ShelfModel NSA.Transfer in
set_option maxHeartbeats 2000000 in
set_option synthInstance.maxSize 2048 in
private lemma shift_cost (x:(HP z.Spect (HFin m))) (hm:Range m) (ht:Turn t):
  z.main.ht (z.hawser.map (hpShift x (iconst _ t)))≤(widthBill (turnRate m)):=by
 let X:=Q 10000000
 have p:=Q_pos 10000000
 let u:=hlog (X^(6:ℕ))
 obtain ⟨j,w,h⟩:=exists_rep_hy X
 have r:=pnp 6 h
 have e:hexp u=X^(6:ℕ):=
  ((Lift.rep_map Real.exp (Lift.rep_map Real.log r)).eq_iff r).mpr
   (((plt (pz j) r).mp (pow_pos p 6)).mono fun _ v=>Real.exp_log v)
 have a:u=6*hlog X:=by
  apply ((Lift.rep_map Real.log r).eq_iff
   (pm (rep_std j (6:ℝ)) (Lift.rep_map Real.log h))).mpr
  exact Filter.Eventually.of_forall fun i=>by simpa using Real.log_pow (w i) 6
 have y:=logQ_large 10000000
 have up:0≤ u:=a.symm ▸ mul_nonneg (by norm_num) y.1.le
 have l:6+u≤ hlog (Q 10000001):=by
  rw [a]
  apply le_of_lt
  apply K36.cap _ (logQ_gap (by decide:10000000<10000001)) (logQ_large _).1
  have b:Bnd (hlog X) 6:=Grow.weaken (grow_std 6)
  exact b.plus (b.times (selfB _))
 have v:|(t:fixed ℝ)|≤ m*hexp u:=by
  obtain ⟨n,k⟩:=ht
  have d:=zero_lt_one.trans_le Pas.driveFloor97
  have q:2≤ X:=(K36.cap (K36.same 2) (Q_large _).2 p).le
  have g:Growth.scale (Q 5000000)^n≤ X:=
   (K36.cap (K36.pow (Grow.scale_self _) n) (Q_gap (by decide)) p).le
  rw [abs_mul,abs_of_pos d,abs_of_pos (expU_large _).1] at k
  rw [e]
  apply (mul_le_mul_iff_right₀ d).mp
  refine k.trans ((mul_le_mul g Pas.shearCap97 (expU_large _).1.le p.le).trans ?_)
  have z:0< pencilWidth:=Q_pos _
  calc
   _≤ X*(X*X^(22:ℕ)*(drive*pencilWidth)):=by gcongr
   _=(drive:fixed ℝ)*(X^(18:ℕ)*pencilWidth*X^(6:ℕ)):=by ring
   _≤_:=mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hm.1
    (pow_pos p _).le) d.le
 have k:=zHt_hpShift x (iconst _ t) up (fun _=>by rw [iconst_apply];exact v)
 apply (z.hawser.ht _).trans
 rw [z.main_n,pencilWidthN_cast,widthBill,turnRate,div_mul_eq_mul_div]
 exact div_le_div_of_nonneg_right (k.trans (mul_le_mul_of_nonneg_left l
  ((mul_pos (pow_pos p 18) (Q_pos _)).le.trans hm.1))) (Q_pos _).le
set_option maxHeartbeats 1600000 in
set_option synthInstance.maxSize 2048 in
private lemma fuel (F:Cab z) (hs:s.Good gS) {k:Steps z}
  (hk:∀ i,Growth.Grow (Q 5000000) ((k i:(fixed Real))) (shearBase)):
  z.main.Freight s (F.torch.gun s k).hom (Q 9000000):=by
 have g:=F.torch.rock_signal (k:=k) (r:=Q 8000000) (fun i=>by
  rw [Torch.stub_formula,div_eq_mul_inv (rank z.E*_)]
  have c:=Grow.mul (hk i) (Grow.refl shearBase⁻¹)
  rw [mul_inv_cancel₀ (epU _).ne',←div_eq_mul_inv] at c
  have m:Bnd (Q 5000000) anchorFreq:=qB (by decide)
  have f:=((bsmall (rank_size z.E).2).times (Bnd.power c 2)).times
   (Grow.change (Freeze.rate97 z F.torch.level ver) m)
  exact (K36.cap (f.times (Grow.change Freeze.factor97 m))
   (Q_gap (by decide)) (Q_pos _)).le)
 refine (g.freight F.torch (Slot.later35 hs.1 (gS_u z))
  (Q_strictMono.monotone (by decide))).relax (AlmostLE.of_le ?_)
 let D:=QS 8000000
 have w:=Slot.later35 hs.1 (show gS≤ D from QS_strictMono.monotone (by decide))
 have n:=Slot.nu35 w
 have a:D.Mod (z.main.tax s):=Grow.trans (Grow.weaken (z.main.tax_std s)) (Slot.self35 w)
 have b:D.Mod (z.main.frostFee s):=by
  unfold Station.frostFee
  rw [div_eq_mul_inv]
  exact ((D.mod_std 6).mul a).add (((w.2.2.mul n).mul
   ((ash_small z).mono (QS_strictMono.monotone (by decide)))).mul
    (B35.unit _ (by norm_num) (by norm_num)))
 exact (K36.cap (Grow.change (b.add (Scale.Mod.mul (QS_cmp 8000000).2 n)) (QS_cmp 8000000).1)
  (Q_gap (by decide)) (Q_pos _)).le
abbrev Billed {s:Slot} (m:(fixed Nat)) (f:(z.main.X s).Aut) (c):=
 (z.main.slot s 0 z.fixture.base).Budget z.main.u
  (z.main.slot s (widthBill (turnRate m)) z.fixture.base) f.hom c
omit [PlaceAPI] in
private lemma width_mod (z:Archive) (hm:Range m):
  z.main.u.Mod (widthBill (turnRate m)):=by
 have h:=hm.priced
 exact (B35.down ((N36.mq (by decide:10000000≤200000000)).pow 20)
  ((pow_pos (Q_pos _) 18).le.trans h.1) h.2).mul
  (B35.down (N36.mq (by decide:0≤200000000)) (logQ_large 10000001).1.le
   (K36.cap (K36.same _) (logQ_large _).2.2 (Q_pos _)).le)
omit [PlaceAPI] in
private lemma sc97 (a b:fixed ℤ):Lift.map₂ (fun x y:ℤ=>x • y) a b=a*b:=by
 rw [show (fun x y:ℤ=>x • y)=(·*·) from funext fun x=>funext fun y=>smul_eq_mul x y]
 rfl
variable (F:Cab z) (hs:s.Good gS) (hm:Range m) (x:HP z.Spect (HFin m))
include hs hm
set_option synthInstance.maxSize 2048 in
private lemma wheel_bill (ht:Turn t):
  Billed m (Board.wheel (z.helm s) (F.torch.gun s) x (back _ t)) (((Q 9000000)+0)+(Q 9000000)):=by
 have n:=F.fuel hs (k:=drive • hpNode x) fun i=>by
  have h:=hpNode_bdd x i
  have k:=turn_size hm.limit
  unfold Pas.Turn at k
  rw [hintCast_hnatCast] at k
  rw [grid_smul,sc97,hintCast_mul]
  apply Grow.trans _ k
  apply Grow.of_abs_le
  rw [abs_mul,abs_mul,abs_of_nonneg h.1]
  exact mul_le_mul_of_nonneg_left (h.2.le.trans (le_abs_self _)) (abs_nonneg _)
 have sm:=Slot.later35 hs.1 (gS_u z)
 have old:=z.fixture.worn_base
 have shift:Billed m ((z.helm s).shift x (iconst _ t)) 0:=by
  unfold Billed
  rw [(z.cold_fueled (z.main.live sm)).shift_seat (.const hm.vol x ht.size),
   z.helm_seat]
  exact z.main.slot_ver sm z.main.u.mod_zero (width_mod z hm)
   old old (z.hawser.ok _)
   (by rw [zero_add];exact AlmostLE.of_le (shift_cost x hm ht))
   (fun _ _=>z.hawser.flies ..)
 unfold Billed
 rw [Board.wheel_eq,back,neg_neg,mul_assoc]
 exact (n.inverse.raw (width_mod z hm) old).comp (shift.comp (n.raw z.main.u.mod_zero old))
set_option synthInstance.maxSize 2048 in
lemma furl_bill (ht:Turn t):
  Billed m (F.furl s x t) (Q 10000000)∧Billed m (F.furl s x t)⁻¹ (Q 10000000):=by
 have g:=F.fuel hs (k:=drive • back _ t) fun i=>by
  rw [grid_smul,sc97,hintCast_mul,back,Arr.neg_apply,iconst_apply,hintCast_neg,mul_neg]
  exact (Grow.of_abs_le (abs_neg _).le).trans ht
 have sm:=Slot.later35 hs.1 (gS_u z)
 have old:=z.fixture.worn_base
 have b:=K36.same (Q 9000000)
 have w:=(K36.cap ((b.add b).add b) (Q_gap (by decide:9000000<10000000)) (Q_pos _)).le
 rw [furl,Torch.roll,Board.move_eq,mul_inv_rev]
 refine ⟨((g.raw (width_mod z hm) old).comp (F.wheel_bill hs hm x ht)).relax (AlmostLE.of_le (by linarith only [w])),?_⟩
 rw [← (z.cold_fueled (z.main.live sm)).wheel_neg (F.torch.gun s) (ht.ready x hm.vol),
   show -back z.Spect t=back z.Spect (-t) by apply arr_ext;intro i;simp only [back,Arr.neg_apply,iconst_apply]]
 have n:Turn (-t):=by
  unfold Pas.Turn;rw [hintCast_neg,mul_neg]
  exact (Grow.of_abs_le (abs_neg _).le).trans ht
 exact ((F.wheel_bill hs hm x n).comp (g.inverse.raw z.main.u.mod_zero old)).relax (AlmostLE.of_le (by linarith only [w]))
end Assembly.Cab
end RankCircuits
end
section
namespace RankCircuits
open NSA Growth Square Curve Bundle HX HX.Obj
open scoped Square.CastFees
open Pas Igneous Igneous.Freeze
namespace Prism.Rotor
open ScaleSeq
variable {z:Archive} {m:(fixed Nat)} {D:Rotor z.Spect m}
variable (k:SQ.Fixture z.main) {s:Slot}
namespace Valid
variable (hs:s.Mod z.main.u) (h:D.Valid s.t)
include hs h
lemma sorted_lower (r):
  Growth.AlmostLE (z.main.u.v) (-(14*k.tax s)) ((k.bank s).dg (D.sorted z s r)):=by
 have l:z.main.Live s:=z.main.live hs
 rw [h.sorted_eq,show 14*k.tax s=2*(7*k.tax s) by ring]
 have u:0≤ k.tax s:=mul_nonneg (zero_le_one.trans k.K_bounds.1) s.self_pos.le
 exact k.bank_join ((z.main.rampX_box s).mono (by norm_num)) (h.stripe_box l r) h.a_pos h.a
  (mul_nonneg (by norm_num) u) (k.rampX_lower hs)
  (k.striped_lower z.hawser hs (h.stripe_box l r)
   ((z.hawser.cold_covers l).stripe (h.ink r)))
variable (w:D.Sized)
include w
lemma plain_lower:
  Growth.AlmostLE (z.main.u.v) (-(14*k.tax s+32*D.bill*s.nu)) ((k.bank s).dg (D.plain z s)):=by
 have l:z.main.Live s:=z.main.live hs
 have m:(QS 25000000).Mod D.bill:=Grow.change (h.bill_load w) (QS_cmp _).2
 have n:z.main.u.Mod D.bill:=m.mono (QS_strictMono.monotone (by decide:25000000≤200000000))
 have a:z.main.u.Mod 8:=by simpa only [std_ofNat] using z.main.u.mod_std 8
 have bud:=z.hawser.raw_seat hs k.worn_base (a.mul n) (P:=D.encode) (AlmostLE.of_le h.ht)
 rw [← h.pulse w l] at bud
 have e:1+D.a/2≤2:=by linarith [h.a]
 have q:=k.bank_move ((h.sorted_box l (natural _)).mono e) (D.pulse z s) bud
 unfold plain
 convert ((h.sorted_lower k hs (natural _)).trans q).add (AlmostLE.refl (-(4*(8*D.bill*s.nu)))) using 1 <;> ring
variable [PlaceAPI] [Keeps z]
lemma gate_lower (T:Torch z):
  Growth.AlmostLE (z.main.u.v) (-(39*k.tax s+32*D.bill*s.nu)) ((k.bank s).dg (D.gate T s)):=by
 have l:z.main.Live s:=z.main.live hs
 have b:=(h.plain_box l).mono (show 1+D.a/2≤2 by linarith [h.a])
 have lo:=h.plain_lower k hs w
 have cost:z.main.u.Mod ((k.bank s).dg (D.plain z s)):=by
  have t:z.main.u.Mod (k.tax s):=(B35.unif k.K_bounds.2 _).mul (Slot.self35 hs)
  have m:(QS 25000000).Mod D.bill:=Grow.change (h.bill_load w) (QS_cmp _).2
  have n:z.main.u.Mod D.bill:=m.mono (QS_strictMono.monotone (by decide:25000000≤200000000))
  have a:z.main.u.Mod 14:=by simpa only [std_ofNat] using z.main.u.mod_std 14
  have c:z.main.u.Mod 32:=by simpa only [std_ofNat] using z.main.u.mod_std 32
  have d:z.main.u.Mod 6:=by simpa only [std_ofNat] using z.main.u.mod_std 6
  exact B35.bounded ((a.mul t).add ((c.mul n).mul (Slot.nu35 hs))).neg (d.mul t) lo (k.bank_upper hs b)
 have rd:haze*z.main.ash≤1:=by
  have m:=Grow.change (ash_small z) (QS_cmp 200).1
  have u:=Much.abs_lt (Grow.trans_much m (Q_gap (by decide:200<300000)))
  rw [abs_of_pos (Q_pos 300000)] at u
  rw [haze,inv_mul_le_iff₀ (Q_pos _),mul_one]
  exact (le_abs_self _).trans u.le
 have hn:0≤ haze:=(inv_pos.mpr (Q_pos 300000)).le
 have hm:z.main.u.Mod haze:=by
  refine Grow.trans (Grow.of_abs_le ?_) z.main.u.mod_one
  rw [abs_of_nonneg hn,abs_one]
  apply inv_le_one_of_one_le₀
  simpa only [abs_one,abs_of_pos (Q_pos 300000)] using (Much.abs_lt (Q_large 300000).2).le
 have p:=k.dg_portico hs b cost (T.pivot_ok _) (T.pivot_ht _) _ (T.yaw_hom l (-D.k))
  (h.window l w T) hn hm rd
 unfold gate
 convert (lo.trans p).add (AlmostLE.refl (-(25*k.tax s))) using 1 <;> ring
end Valid
end Prism.Rotor
end RankCircuits
end
end
end OAI.NumberTheory
end
