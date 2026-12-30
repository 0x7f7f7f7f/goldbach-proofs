import Conjectures.CenterManuscripts.HilbertRationalRankAlgorithm.P098
import Conjectures.CenterManuscripts.HilbertRationalRankAlgorithm.P100
/- SPDX-License-Identifier: Apache-2.0
Modified for this proof from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2,
CGandGameEngineLearner/goldbach-proofs@e1d01966a06688ad52742408695dc1c57c922722
and cadamcat/tate-shafarevich-finiteness-lean4@7f684fc5d47bc2c0db67b59a84d9485c237994bf.
https://www.apache.org/licenses/LICENSE-2.0 -/
noncomputable section
namespace OAI.NumberTheory
namespace RFS
namespace Activation.Scene
open OAI.NumberTheory.RankCircuits EC Conjectures.Bsd.SeedC03.HeckeWeil.AR
variable [TapeTheory] [FlagTheory.{1}]
variable {E:Geo} {u:Param} {d:ActData E u} (c:Scene d)
structure Duo where
 v:VPlace d.K d.arena.p
 neg:c.S.State
 ch:c.S.meter.Ch c.l.mark.bits neg
 zero:cadd (c.marker v) neg=0
 g:FinEmb d.K d.arena.p->d.script.Br->Gate
 hg (w σ):(g w σ).On c.l.mark.bits
 tag (w σ x):c.key w σ (c.l.mark (g w σ x))=c.tag v (c.l.mark x)
lemma marker_dep (v):DependsOn (c.tag v ∘ c.l.mark) c.l.mark.bits :=
 c.l.mark.dep.map _
instance:Nonempty c.Duo:=by
 obtain ⟨v⟩:Nonempty (VPlace d.K d.arena.p):=inferInstance
 obtain ⟨y,hy,h⟩:=(c.ch_marker v).exists_opp
 choose g hg tag using λw σ=>(c.balanced (VPlace.mk ((w:FinEmb d.K d.arena.p).comp
  (σ:d.script.Br)))).exists_gate_on (c.balanced v) (c.marker_dep _) (c.marker_dep _)
 exact ⟨v,y,hy,h,g,hg,tag⟩
lemma norm_ch {x:c.S.State} (hx:c.S.meter.Ch c.l.mark.bits x)
  (hs:size x^2=Real.log (Nat.card c.α)/u.h):Chi.Normal u x:=by
 obtain ⟨z,-,rfl⟩:=hx
 rw [c.S.meter.size_eval_sq,c.S.rate_state,one_mul] at hs
 refine ⟨_, ?_, ?_,c.S.meter.law_eval z⟩ <;>
  rw [Real.coe_toNNReal _ (varianceBits_nonneg _),hs]
 · exact (one_le_div u.h_pos).mpr c.entropy_lo
 · exact (div_le_iff₀ u.h_pos).mpr c.entropy_hi
namespace Duo
variable {c} (m:c.Duo)
lemma opp:Chi.Opp u (c.marker m.v) m.neg:=by
 have s:size (c.marker m.v)^2=Real.log (Nat.card c.α)/u.h:=by
  rw [marker,c.S.meter.size_f_sq u (c.balanced _),c.S.rate_state,one_mul]
 have h:=dist_cadd_left (c.marker m.v) m.neg
 rw [m.zero,dist_origin_left] at h
 refine ⟨c.norm_ch (c.ch_marker _) s,c.norm_ch m.ch (h ▸ s),m.zero, ?_⟩
 rw [s,c.S.rate_state,one_mul]
 exact (div_le_iff₀ u.h_pos).mpr c.entropy_hi
abbrev src:c.Flag:=c.showFlag (c.marker m.v)
abbrev dst:c.Flag:=c.showFlag m.neg
lemma source:Chi.Opp u m.src m.dst :=
 m.opp.transport (c.S.embed_realize _)
def fst (w:FinEmb d.K d.arena.p):c.Flag:=c.P.route (m.g w) m.src
def snd (w:FinEmb d.K d.arena.p):c.Flag:=c.P.route (m.g w) m.dst
lemma destination (w):Chi.Opp u (m.fst w) (m.snd w) :=
 m.source.transport (warpIso _).embed
lemma cheapNeg:Lives c.S.cheapLattice m.neg:=by
 obtain ⟨z,-,e⟩:=m.ch
 rw [← e]
 exact λt=>c.S.cheap_eval ..
lemma send (w σ) :
  c.S.meter.act (m.g w σ) (c.marker m.v)=c.marker (VPlace.mk (w.comp σ)):=by
 refine c.S.meter.act_f _ _ (c.balanced _) (c.balanced _) λx y => ?_
 change _↔c.key w σ (c.l.mark (m.g w σ x))=c.key w σ (c.l.mark (m.g w σ y))
 rw [m.tag,m.tag]
 rfl
lemma conjugate (w a) :
   c.ripple w a*m.g w=m.g w*(λσ=>c.l.shift (a σ ∘ c.tag m.v)):=by
 funext σ
 rw [Pi.mul_apply,Pi.mul_apply,ripple]
 have e:=c.l.y.dep.gate_eq (m.hg w σ) (Finset.disjoint_coe.mpr c.l.disj)
 apply Gate.ext
 intro x
 rw [Gate.mul_apply,Gate.mul_apply]
 apply c.l.y.eq_of_eq_and_out
 · rw [c.l.y_shift,e,e,c.l.y_shift,Function.comp_apply,m.tag]
   rfl
 · intro i hi
   rw [c.l.shift_out _ _ hi]
   by_cases j:i∈(c.l.mark.bits:Set ℕ)
   · exact (m.hg w σ).agree (c.l.mark.eq_iff.mp (c.l.mark_shift _ _).symm) i j
   rw [(m.hg w σ).out _ j,(m.hg w σ).out _ j,c.l.shift_out _ _ hi]
variable {Y:c.Flag}
lemma orthos (seed:c.Pulse Y) (w):pair (m.snd w) Y=0/\pair Y (m.fst w)=0:=by
 rw [Conjectures.Bsd.SeedC03.HeckeWeil.AR.pair_comm, <- seed.fixed _ (m.hg w),snd,fst,c.P.pair_route,c.P.pair_route]
 exact ⟨seed.ortho m.ch,seed.ortho (c.ch_marker _)⟩
lemma absorb (seed:c.Pulse Y) (w a) :
  dist (c.P.route (c.ripple w a) (cadd Y (m.fst w))) (cadd Y (m.fst w))^2 ≤
   scale c.q/u.L^(0.2:ℝ):=by
 rw [← seed.fixed _ (m.hg w),fst, <- c.P.route_cadd, <- c.P.route_mul,
  m.conjugate,c.P.route_mul,c.P.dist_route]
 exact seed.absorb ..
end Duo
abbrev screen (w) (x:c.Flag):=pushF (c.dose.bar c.slot w u.P) x
set_option maxRecDepth 4096 in
lemma grade (w):Grade u.P (c.dose.bar c.slot w u.P) :=
 (c.dose.can ..).grade_trace _ u.P_pos.le
lemma cut_screen (w x t) :
  cut (c.screen w x) t=c.dose.bar c.slot w u.P (cut x t) :=
 (c.grade w).toPush.cut_push ..
end Activation.Scene
open Conjectures.Bsd.SeedC03.HeckeWeil.AR OAI.NumberTheory.RankCircuits Stage Stage.Obj Function
variable {D:Script} [TapeTheory] [FlagTheory.{1}]
 {S:FinSum D} {p:Nat.Primes} (R:S.Dose p) (s:S.menu)
namespace FinSum.Dose
abbrev cutSec (w):=S.tape.sol R.hist w
abbrev sections (w) :=
 (S.V w).sub (R.cutSec w) ((S.tape.neutral_sol R.hist w).good)
structure Facts:Prop where
 ev_le {X}:S.Fine X -> ∀ w,(S.ev s w).map (S.tape.sat X w)<=S.view s X
 reaches {r w} (h:r+s.val.width<=w) :
  let X:=S.tape.hn R.hist r
  S.view s X<=(S.ev s w).map (S.tape.sec R.hist X w)
 eval (w):(R.sections w).Integral (R.can s w) ((S.ev s w).comp (R.cutSec w).incl)
 gate (w) {k} (h:R.Fixed k) :
  (R.can s w).Integral (R.can s w) ((S.slot s).vert (Op.gate k))
 unit {q} (hne:q≠p) (d w w':ℝ) (v:FinEmb D.K p) :
  ∃ g,(R.can s w).Spec (R.can s w') ((S.slot s).vert (D.pow q d)) ⟨p,v⟩ g
 top (w) :
  (R.can s w).mass=((S.slot s).can w).mass+s.val.nu*len R.price
end FinSum.Dose
namespace Cross
structure Run (q:Nat.Primes) (d:ℝ) extends Mesh d where
 ne:q≠p
 long:R.hist.cost+s.val.width<=toMesh.T
 facts:R.Facts s
namespace Run
variable {R s} {q:Nat.Primes} {d:ℝ} (r:Run R s q d)
lemma long':R.hist.cost<=r.T :=
 (le_add_of_nonneg_right s.val.width_pos.le).trans r.long
lemma step_eq (i:Fin r.grid.n):r.time i.succ+d=r.time i.castSucc :=
 (r.step i).symm
include r in
lemma away:R.hist.At (λv=>v.1≠q) :=
 R.hist_at.imp λ _ h=>h ▸ r.ne.symm
abbrev Time:=Fin (r.grid.n+1)
abbrev B (j:r.Time):=R.sections (r.time j)
abbrev X (j:r.Time):=R.cutSec (r.time j)
abbrev includeMap (j:r.Time):(OAI.NumberTheory.RFS.Stage.Obj.Hom ((r.B j).obj) ((S.V (r.time j)).obj)) :=
 (r.X j).incl
abbrev ev (j:r.Time):(OAI.NumberTheory.RFS.Stage.Obj.Hom ((r.B j).obj) ((S.slot s).obj)) :=
 (S.ev s (r.time j)).comp (r.includeMap j)
lemma vol (j):(r.B j).obj.vol=len (r.X j):=(r.X j).vol_sub
lemma vol_last:(r.B (.last _)).obj.vol=0:=by
 rw [r.vol]
 apply le_antisymm ((r.X _).len_le_vol.trans ?_) (r.X _).len_nonneg
 rw [S.V_vol,r.toMesh.time_last,max_self]
lemma vol_zero [BasicPriceTheory]:(r.B 0).obj.vol=len R.price+r.T:=by
 rw [r.vol,X,FinSum.Dose.cutSec,r.toMesh.time_zero,S.tape.len_sol R.hist r.long',R.deg_top]
end Run
end Cross
end OAI.NumberTheory.RFS
end
namespace OAI.NumberTheory.RFS
open Conjectures.Bsd.SeedC03.HeckeWeil.AR OAI.NumberTheory.RankCircuits
variable [TapeTheory] [FlagTheory.{1}]
namespace FinSum.Dose
variable {D:Script} {S:FinSum D} {p:Nat.Primes} (R:S.Dose p) (s:S.menu)
structure Report (q:Nat.Primes) (d P:ℝ) where
 flag:(S.slot s).obj.Cut->F (S.V d).obj.Cut
 penalty:(S.slot s).obj.Cut->FinEmb D.K p->ℝ
 simple {M}:S.Mask s M->Simple (flag M)
 good {M}:S.Mask s M -> ∀ t,(S.V d).Good (cut (flag M) t)
 near {M}:S.Mask s M →
  dist (flag M) (pushF (S.readout q d) R.price) <= √d*(s.val.width+d)
 mean {M}:S.Mask s M->len (flag M)=d*(len R.price - (s.val.width - len M))
 signal {M}:S.Mask s M -> ∀ {A:S.State},Lives S.cheapLattice A->len A=0 →
  d*((∑ v,v.weight*pair (R.Q v) A)+pair (indic M) (pushF (S.realize s) A)) ≤
   pair (flag M) (pushF (S.readout q d) A)
 nonneg {M}:S.Mask s M -> ∀ u,0<=penalty M u
 budget {M}:S.Mask s M →
  (∫ t, -(S.V d).price (cut (flag M) t))/d+(∑ u,penalty M u)/(2*D.g) ≤
   R.cost s M+s.val.nu*d
 comparison {M N}:S.Mask s M->S.Mask s N →
  ∀ {k},R.Fixed k -> ∀ u:FinEmb D.K p,
   (∫ t,dist ((S.V d).trace ⟨p,u⟩ P (S.sendMotion d k (cut (flag M) t)))
      ((S.V d).trace ⟨p,u⟩ P (cut (flag N) t))) ≤
    d*(dist (R.bar s u P (((S.slot s).vert (Op.gate k)).map M)) (R.bar s u P N) +
     penalty M u+penalty N u)
end FinSum.Dose
class CrossTheory:Prop where
 report {D:Script} {S:FinSum D} {p} (R:S.Dose p) (s:S.menu)
   {q} (hne:q≠p) {d P} (hd:0<d) (hP:0<P) :
  Nonempty (R.Report s q d P)
namespace FinSum.Dose
variable [CrossTheory] {D:Script} {S:FinSum D} {p:Nat.Primes} (R:S.Dose p)
lemma cost_nonneg {s} {M} (hM:S.Mask s M):0<=R.cost s M:=by
 refine le_of_forall_pos_le_add λε hε => ?_
 obtain ⟨q,hq⟩:=exists_ne p
 let d:=ε/s.val.nu
 have hd:0<d:=div_pos hε s.val.nu_pos
 obtain ⟨P⟩:=CrossTheory.report R s hq hd zero_lt_one
 rw [← show s.val.nu*d=ε from mul_div_cancel₀ _ s.val.nu_pos.ne']
 refine le_trans (add_nonneg (div_nonneg (MeasureTheory.integral_nonneg ?_) hd.le)
  (div_nonneg (Finset.sum_nonneg λu _=>P.nonneg hM u)
   (mul_nonneg (by norm_num) D.g_pos.le))) (P.budget hM)
 refine λt=>neg_nonneg.mpr ?_
 have h:=(S.neutral d).le (cut (P.flag M) t)
 rwa [(P.good hM t).price, <- WithBot.coe_zero,WithBot.coe_le_coe] at h
end FinSum.Dose
end OAI.NumberTheory.RFS
noncomputable section
namespace OAI.NumberTheory.RFS
open Conjectures.Bsd.SeedC03.HeckeWeil.AR Stage Obj
lemma warp_indic [FlagTheory.{1}] {C:Stage} [C.Full] {V:C.Obj}
  {f:(OAI.NumberTheory.RFS.Stage.Obj.Hom V V)} (hf:Function.Bijective f) (X:V.Cut) :
  warp f (indic X)=indic (f.map X):=by
 unfold warp indic
 rw [(warpIso f).toPush.push_ind,warpIso,dite_eq_left hf,Hom.rIso_apply]
end RFS
namespace RFS.Activation.Scene
open OAI.NumberTheory.RankCircuits EC Conjectures.Bsd.SeedC03.HeckeWeil.AR Stage.Obj
variable [TapeTheory] [FlagTheory.{1}]
variable {E:Geo} {u:Param} {d:ActData E u} (c:Scene d)
def Still (I:Finset ℕ) (X:c.Cut):Prop :=
 ∀ g:Gate,g.On (I:Set ℕ)ᶜ->(c.P.vert (Op.gate g)).Stable X
variable {c} {I:Finset ℕ} {X Y:c.Cut}
lemma Still.inf (h:c.Still I X) (k:c.Still I Y):c.Still I (X⊓Y) :=
 λg hg=>(h g hg).inf (k g hg)
lemma Still.sup (h:c.Still I X) (k:c.Still I Y):c.Still I (X⊔Y) :=
 λg hg=>(h g hg).sup (k g hg)
lemma Still.route (h:c.Still I X) {g:Gate} (hg:g.On (I:Set ℕ)ᶜ) :
  c.P.route (λ _=>g) (indic X)=indic X:=by
 unfold BAction.route
 rw [warp_indic (c.P.gates_bijective _)]
 congr 1
 exact (h g hg).map_eq (c.P.vert_gate_bijective _).1
variable [PriceTheory] {x:c.S.State}
lemma Still.nonpos (h:c.Still I X) (T:c.Tensor) (d:Disjoint I c.l.mark.bits)
   (hx:c.site.Marker c.l.mark.bits x) :
   pair (c.showFlag x) (indic X)<=0:=by
 refine hx.replica T d (λy=>pair (c.showFlag y) (indic X))
    ?_ ?_ ?_ (√((actSlot c.q).width)*size (indic X)) ?_
 · erw [c.show_zero]
   simp
 · intro y z
   erw [c.show_cadd y z]
   exact pair_cadd ..
 · intro g hg
   change pair (c.showFlag (c.S.meter.act g x)) _=_
   rw [c.show_act, <- h.route hg,c.P.pair_route,h.route hg]
 · intro y
   exact (pair_le ..).trans_eq (by erw [c.size_show];exact mul_right_comm ..)
structure Uncolored (c:Scene d) (I:Finset ℕ) (X:c.Cut):Prop where
 still:c.Still I X
 zero {x:c.S.State} (h:c.site.Marker c.l.mark.bits x) :
  pair (c.showFlag x) (indic X)=0
namespace Uncolored
lemma bot:c.Uncolored I ⊥ where
 still _ _ := .bot
 zero _:=by rw [indic,ind_bot];simp
lemma top:c.Uncolored I ⊤ where
 still _ _ := .top
 zero h:=by erw [indic,ind_top,pair_anchor,c.len_show,h.len_zero];ring
lemma inf_sup (T:c.Tensor) (d:Disjoint I c.l.mark.bits)
  (h:c.Uncolored I X) (k:c.Uncolored I Y) :
  c.Uncolored I (X⊓Y)/\c.Uncolored I (X⊔Y):=by
 have hi:=h.still.inf k.still
 have hs:=h.still.sup k.still
 suffices z:∀ {x:c.S.State},c.site.Marker c.l.mark.bits x →
   pair (c.showFlag x) (indic (X⊓Y))=0/\pair (c.showFlag x) (indic (X⊔Y))=0 from
  ⟨⟨hi,λhx=>(z hx).1⟩,⟨hs,λhx=>(z hx).2⟩⟩
 intro x hx
 have a:=pair_supermod (indic X) (indic Y) (c.showFlag x)
 rw [← ind_inf, <- ind_sup] at a
 simp_rw [← pair_comm (c.showFlag x)] at a
 constructor <;> linarith only [hi.nonpos T d hx,hs.nonpos T d hx,a,h.zero hx,k.zero hx]
lemma basis (T:c.Tensor) (d:Disjoint I c.l.mark.bits) :
    IsBasisLattice {X | c.Uncolored I X} where
  top_mem:=top
  bot_mem:=bot
  supClosed _ h _ k:=(inf_sup T d h k).2
  infClosed _ h _ k:=(inf_sup T d h k).1
open MeasureTheory
lemma factor (h:c.Still I X) (k:ℝ)
  (e:∀ Z,len (c.S.realize c.slot Z⊓X)=len (c.S.realize c.slot Z)*k) :
  c.Uncolored I X where
 still:=h
 zero {x} hx:=by
  have hx0:len x=0:=hx.len_zero
  have ha:pair (c.showFlag x) (anchor k)=0:=by
   rw [pair_anchor,c.len_show,hx0,mul_zero,mul_zero]
  rw [← ha, <- integral_layer_pair, <- integral_layer_pair (c.showFlag x)]
  refine integral_congr_ae (Filter.Eventually.of_forall λt => ?_)
  have et:=e ⊤
  rw [c.embed.top] at et
  simp only [layer,indic,pair_ind,pair_anchor,len_ind,c.cut_show,e,et,
   mul_comm k]
lemma flag {z:c.Flag} (h:∀ t,c.Uncolored I (cut z t))
  (hx:c.site.Marker c.l.mark.bits x):pair z (c.showFlag x)=0:=by
 rw [← integral_layer_pair]
 have l (t):layer (λX=>pair (ind X) (c.showFlag x)) z t=0:=by
  rw [layer,pair_comm,(h t).zero hx,pair_comm,(top (I:=I)).zero hx]
  simp
 simp_rw [l]
 exact integral_zero _ _
end Uncolored
end OAI.NumberTheory.RFS.Activation.Scene
end
namespace OAI.NumberTheory.RFS.FinSum
open Conjectures.Bsd.SeedC03.HeckeWeil.AR OAI.NumberTheory.RankCircuits Filter Topology
variable {D:Script} [TapeTheory] [FlagTheory.{1}] [BasicPriceTheory]
 (S:FinSum D) {p:Nat.Primes} (hp:Unram D.K p)
include hp
private lemma test {y} (hy:SimpleOn S.fin y) :
  ∃ C:ℝ, ∀ x:S.State,
   pair y x<=pair y (S.price (p:=p) (λ _=>x))+C:=by
 obtain ⟨g,hg⟩:=hy.simple.levels
 let X (i:Fin g.n):S.states:=cut y (g i.succ)
 refine ⟨∑ i,g.jump i*S.tape.ht (X i),λx => ?_⟩
 rw [hg.pair_eq,hg.pair_eq,S.len_price hp, <- Finset.sum_mul,VPlace.sum_weight,one_mul,add_assoc, <- Finset.sum_add_distrib]
 refine add_le_add le_rfl (Finset.sum_le_sum λi _ => ?_)
 rw [← mul_add,pair_comm _ x,pair_comm _ (S.price _)]
 apply mul_le_mul_of_nonneg_left _ (g.jump_pos i).le
 have b:=S.support_price hp (λ _=>x) (X:=X i) (hy.mem _)
 rw [← Finset.sum_mul,VPlace.sum_weight,one_mul] at b
 exact b
lemma asymptote_price (x:S.State) :
  Tendsto (λt:ℝ=>dil t⁻¹ (S.price (p:=p) (λ _=>dil t x))) atTop (𝓝 x):=by
 apply Metric.tendsto_nhds.mpr
 intro ε he
 obtain ⟨y,hy,hyx⟩:=(S.basis_fin.dense_simpleOn S.dense_fin).exists_dist_lt x (half_pos he)
 rw [dist_comm] at hyx
 obtain ⟨C,hC⟩:=S.test hp hy
 have lim:Tendsto (λt:ℝ=>dist y x^2+2*(t⁻¹*C)) atTop
   (𝓝 (dist y x^2)):=by
  simpa using ((tendsto_inv_atTop_zero.mul_const C).const_mul 2).const_add (dist y x^2)
 filter_upwards [eventually_gt_atTop 0,lim.eventually
  (gt_mem_nhds ((sq_lt_sq₀ dist_nonneg (half_pos he).le).mpr hyx))] with t ht hk
 let z:=dil t⁻¹ (S.price (p:=p) (λ _=>dil t x))
 have it:=(inv_pos.mpr ht).le
 have test:pair y x<=pair y z+t⁻¹*C:=by
  have k:=mul_le_mul_of_nonneg_left (hC (dil t x)) it
  rw [pair_dil_right ht.le,inv_mul_cancel_left₀ ht.ne',mul_add, <- pair_dil_right it] at k
  exact k
 have norm:size z <= size x:=by
  unfold z
  rw [size_dil it]
  refine (mul_le_mul_of_nonneg_left (S.size_price_const_le hp _) it).trans_eq ?_
  rw [size_dil ht.le,inv_mul_cancel_left₀ ht.ne']
 have d:dist y z<ε/2:=by
  apply (sq_lt_sq₀ dist_nonneg (half_pos he).le).mp
  refine lt_of_le_of_lt ?_ hk
  rw [dist_sq_eq,dist_sq_eq]
  linarith [pow_le_pow_left₀ (size_nonneg _) norm 2]
 rw [dist_comm] at d
 exact (dist_triangle z y x).trans_lt (by linarith)
end OAI.NumberTheory.RFS.FinSum
noncomputable section
namespace OAI.NumberTheory.RFS.Model
open Conjectures.Bsd.SeedC03.HeckeWeil.AR OAI.NumberTheory.RankCircuits
variable {D:Script} [TapeTheory] [FlagTheory.{1}] (S:Model D) (e:ℕ ↪ ℕ)
lemma cheap_level {I} {u} (hu:S.meter.Level I u):S.Cheap u:=by
 obtain ⟨_,⟨c,_,rfl⟩,t,rfl⟩:=hu
 exact S.cheap_eval c t
structure Silent (a:S.states):Prop where
 nice:S.Nice a
 fixed (g:Gate):g.On (Set.range e)->S.meter.action g a=a
 prod {u}:S.meter.Level (Set.range e) u->len (a⊓u)=len a*len u
lemma silent_level {a} (ha:S.meter.Level (Set.range e)ᶜ a) :
  S.Silent e a where
 nice:=(S.cheap_level ha).nice
 fixed g hg:=by
  obtain ⟨_,hx,t,rfl⟩:=ha
  have h:=congrArg (λx=>cut x t) (hx.fixed hg disjoint_compl_right)
  simpa only [Meter.act,cut_gateAct] using h
 prod hu:=ha.len_inf hu S.rate_state disjoint_compl_left
lemma silent_top:S.Silent e ⊤ := S.silent_level e S.meter.level_top
lemma silent_bot:S.Silent e ⊥ := S.silent_level e S.meter.level_bot
private lemma empirical {a:S.states}
  (ha:∀ g:Gate,g.On (Set.range e)->S.meter.action g a=a)
  {u} (hu:S.meter.Level (Set.range e) u) :
  len (a⊓u)<=len a*len u:=by
 rw [inf_comm,mul_comm]
 exact hu.len_inf_le S.rate_state (Set.infinite_range_of_injective e.injective) ha
private lemma both {a b} (ha:S.Silent e a) (hb:S.Silent e b) :
  S.Silent e (a⊓b)/\S.Silent e (a⊔b):=by
 have f (g:Gate) (h:g.On (Set.range e)) :
   S.meter.action g (a⊓b)=a⊓b:=by rw [map_inf,ha.fixed g h,hb.fixed g h]
 have k (g:Gate) (h:g.On (Set.range e)) :
   S.meter.action g (a⊔b)=a⊔b:=by rw [map_sup,ha.fixed g h,hb.fixed g h]
 have both {u} (hu:S.meter.Level (Set.range e) u) :
   len (a⊓b⊓u)=len (a⊓b)*len u/\len ((a⊔b)⊓u)=len (a⊔b)*len u:=by
  have h:=pair_supermod (indic a) (indic b) (indic u)
  unfold indic at h
  rw [← ind_inf, <- ind_sup,pair_ind,pair_ind,pair_ind,pair_ind,ha.prod hu,hb.prod hu,
   <- add_mul, <- len_val] at h
  constructor <;> linarith [S.empirical e f hu,S.empirical e k hu]
 exact ⟨⟨ha.nice.inf hb.nice,f,λhu=>(both hu).1⟩,
  ⟨ha.nice.sup hb.nice,k,λhu=>(both hu).2⟩⟩
def silent:Set S.states:={a | S.Silent e a}
lemma basis_silent:IsBasisLattice (S.silent e) where
 top_mem:=S.silent_top e
 bot_mem:=S.silent_bot e
 supClosed _ h _ k:=(S.both e h k).2
 infClosed _ h _ k:=(S.both e h k).1
variable {x y:S.State}
lemma fixed_silent (hx:∀ t,S.Silent e (cut x t)) {g:Gate} (hg:g.On (Set.range e)) :
  S.meter.act g x=x:=by
 apply cut_ext
 intro t
 rw [Meter.act,cut_gateAct,(hx t).fixed g hg]
lemma pair_silent_level (hx:∀ t,S.Silent e (cut x t))
  {u} (hu:S.meter.Level (Set.range e) u) :
  pair x (indic u)=len x*len u:=by
 rw [← len_ind]
 exact pair_eq_prod S.rate_state _ _ λt=>by rw [pair_ind,len_ind,(hx t).prod hu]
lemma pair_silent_ind {a} (ha:S.Silent e a)
  (hy:∀ t,S.meter.Level (Set.range e) (cut y t)) :
  pair y (indic a)=len y*len a:=by
 unfold indic;rw [← len_ind (X:=S.State) a]
 exact pair_eq_prod S.rate_state _ _ λt=>by
  rw [pair_ind,len_ind,inf_comm,ha.prod (hy t),mul_comm]
lemma pair_silent (hx:∀ t,S.Silent e (cut x t))
  (hy:∀ t,S.meter.Level (Set.range e) (cut y t)) :
  pair x y=len x*len y :=
 pair_eq_prod₂ S.rate_state _ _ λs t=>(hx s).prod (hy t)
variable [PriceTheory] {p:Nat.Primes} (hp:Unram D.K p)
include hp
lemma silent_cut_price {Q:VPlace D.K p->S.State}
   (h:∀ v,SimpleOn (S.silent e) (Q v)) (t) :
   S.Silent e (cut (S.price Q) t):=by
 have fix (r) (g:Gate) (hg:g.On (Set.range e)) :
    S.meter.action g (cut (S.price Q) r)=cut (S.price Q) r:=by
   have k:S.meter.act g (S.price Q)=S.price Q:=by
    rw [← (S.price_law hp).act,funext λv=>S.fixed_silent e (h v).mem hg]
   rw [← cut_gateAct,show gateAct _ _ _=_ from k]
 refine ⟨S.nice_cut_price_simple hp (λv=>(h v).simple) t,fix t, ?_⟩
 intro u hu
 suffices pair (ind (cut (S.price Q) t)) (ind u) =
    len (ind (cut (S.price Q) t))*len u by
   simpa only [pair_ind,len_ind]
 refine (Layered.pair_left (ind u)).tight (Layered.len.mul_const (len u))
   (continuous_id.pair continuous_const) (continuous_len.mul continuous_const) ?_ (S.price Q) ?_ ?_ t
 · rw [pair_ind,top_inf_eq,len_ind,len_top,total_obj,S.rate_state,one_mul]
 · intro r
   rw [pair_ind,len_ind]
   exact S.empirical e (fix r) hu
 · rw [S.len_price hp,Finset.sum_mul]
   refine le_trans (Finset.sum_le_sum ?_) (S.support_cheap hp Q (S.cheap_level hu))
   intro v _
   rw [S.pair_silent_level e (h v).mem hu,mul_assoc]
lemma price_lives_silent {Q:VPlace D.K p->S.State}
    (h:∀ v,Lives (S.basis_silent e).complete (Q v)) :
    Lives (S.basis_silent e).complete (S.price Q):=by
  let d:={x:S.State | SimpleOn (S.silent e) x}
  have cl:Q∈closure {Q | ∀ v,Q v∈d}:=by
    rw [Ops.closure_forall_mem (λ _=>d)]
    exact λv=>(S.basis_silent e).mem_closure_simpleOn_iff.mpr (h v)
  refine closure_induction Q cl ((lives_closed _).preimage (S.continuous_price hp)) ?_
  intro R k t
  exact (S.basis_silent e).subset_complete (S.silent_cut_price e hp k t)
lemma term_lives_silent {M:Menu} {x:(S.site hp M).X}
    (hx:(S.site hp M).Term (Set.range e)ᶜ x) :
    Lives (S.basis_silent e).complete x:=by
  induction hx with
  | zero=>exact lives_zero _
  | shift _ t ih=>exact ih.shift t
  | dil _ t ih=>exact ih.dil t
  | sup _ _ ih jh=>exact ih.sup jh
  | inf _ _ ih jh=>exact ih.inf jh
  | atom c hc =>
    exact S.price_lives_silent e hp (Q:=S.meter.eval ∘ c) λv t =>
      (S.basis_silent e).subset_complete (S.silent_level e ((S.meter.ch_eval (hc v)).level t))
end Model
end OAI.NumberTheory.RFS
end
noncomputable section
section
open OAI.NumberTheory.RankCircuits.NSA
open Pin21
open OAI.NumberTheory.RankCircuits.Growth
open OAI.NumberTheory.RankCircuits.Tropic
open OAI.NumberTheory.RankCircuits.Tropic.Steps
namespace OAI
namespace NumberTheory
namespace RankCircuits
namespace XTR
namespace Player
open NSA Growth ScaleSeq HX Lab
variable {G:Scale} [Deep G] {κ:HX.Sig G} {C:HX G κ} {E:Lab C}
open Gain
namespace Deck
variable {I:NSA.Obj.{0}}
variable {d:Deck E}
lemma Box.field (box:d.Box maxRad) (e:Seats I) (f) (v w) :
   (d.field e f v w).box certRadius:=by
 have k (t:Tok) :
    ((jump f*cool).on (d.tok t) w).box certRadius:=by
   unfold Gain.on HX.Obj.Flag.box
   rw [Ray.bend_val]
   (suffices q0:∀ (x:NSA.Obj.El (fixed ℝ)), ∀ (y:NSA.Obj.El (fixed ℝ)),(Scale.Mod G x)->(Scale.Mod G y)->(@And (@Eq (NSA.Obj.El (fixed ℝ)) (hintCast (hfloor x)) x) (hintCast (-maxRad)<=x/\x<=hintCast maxRad)) -> -certRadius<=(curve (jump f*cool) G).run x/\(curve (jump f*cool) G).run x<=certRadius from (by rename_i qi1;have q1 := @Obj.Stage.Eval.x G κ C (E.V w) ((d.tok t).val w) ((d.tok t).val w) (Obj.stageOf ((d.tok t).val w) ((d.tok t).val w));have q2:=Obj.Stage.Eval.rescore q1 _ (@Curve.mono G (curve (jump f*cool) G)) (@Curve.mod G (curve (jump f*cool) G)) (@Curve.legal G (curve (jump f*cool) G));have q3:=Obj.Stage.Eval.within_iff q2 (-certRadius) certRadius;have q4:=Obj.Stage.usingHyp _ (Obj.Stage.Two.goal q3) (@Obj.Stage.Two.hyp G κ C _ _ _ _ _ _ (@stage_ZOn G κ C _ _ _ _ _ _ q1 _ _)) (box t w);exact Obj.Stage.finish _ q4 q0))
   rintro x y _ _ ⟨_,lo,hi⟩
   dsimp only [curve]
   rw [hintCast_neg] at lo
   have r:(QS 507400000).Mod (maxRad:fixed ℝ):=zradMod le_rfl
   have u:(QS 507400000).Mod x:=Grow.boundedAbs r (abs_le.mpr ⟨lo,hi⟩)
   have k:accuracy.Mod (jump f).val:=by
    rw [xU,div_eq_mul_inv]
    exact (FU f).2.2.mul XD.mod
   have m:accuracy.Mod cool.val:=Grow.invBound (Grow.notSmall (qOne 507000000))
   have w:=(k.mul m).mono (QS_strictMono.monotone (by decide:503000000<=507400000))
   exact abs_le.mp (sgTiny (w.mul u)
    (gapQ (by decide:507400000<508000000)) (Q_pos _))
 unfold Deck.field;split
 · rw [Ray.zero_val]
   unfold HX.Obj.Flag.box
   (suffices q0:∀ (x y:NSA.Obj.El (fixed ℝ)),Scale.Mod G x->Scale.Mod G y -> -certRadius<=0/\0<=certRadius from (by rename_i qi1 _;have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing;have q3:=Tropic.spot_intro ({ K:=Hy ℝ,field:=instFieldHy,order:=instLinearOrderHy,strict:=q2 }) ({ base:=3,env:=λh=>Tropic.Step.one { K:=Hy ℝ,field:=instFieldHy,order:=instLinearOrderHy,strict:=q2 } }) 0 (Tropic.Step.one { K:=Hy ℝ,field:=instFieldHy,order:=instLinearOrderHy,strict:=q2 }) 3 rfl rfl;have q5:=Tropic.Op.ltNot ({ K:=Hy ℝ,field:=instFieldHy,order:=instLinearOrderHy,strict:=q2 }) (Tropic.Step.zero { K:=Hy ℝ,field:=instFieldHy,order:=instLinearOrderHy,strict:=q2 }) (Q 510000000);have q8:=λ(q4:Tropic.Good { K:=Hy ℝ,field:=instFieldHy,order:=instLinearOrderHy,strict:=q2 } false false (Q 510000000))=>have q6:=(Tropic.Step.of_zero ({ K:=Hy ℝ,field:=instFieldHy,order:=instLinearOrderHy,strict:=q2 }) (Q 510000000) true q4 :);(@Iff.mp (0<Q 510000000) (¬Tropic.Good { K:=Hy ℝ,field:=instFieldHy,order:=instLinearOrderHy,strict:=q2 } true true (Q 510000000)) q5 (@And.left _ _ (@Q_large _)) q6 :);have q9:=Tropic.Step.cmp_link ({ K:=Hy ℝ,field:=instFieldHy,order:=instLinearOrderHy,strict:=q2 }) (Scale.v G) (Q 510000000) (Tropic.Step.one { K:=Hy ℝ,field:=instFieldHy,order:=instLinearOrderHy,strict:=q2 }) (@tall _ qi1) q8;have q10:=Tropic.Mag.zero ({ K:=Hy ℝ,field:=instFieldHy,order:=instLinearOrderHy,strict:=q2 }) ({ base:=3,env:=λh=>Tropic.Step.one { K:=Hy ℝ,field:=instFieldHy,order:=instLinearOrderHy,strict:=q2 } }) (Scale.v G);have q12:=λ(q1:¬Scale.Mod G 1)=>have q11:=(Tropic.Mag.forceOut _ _ _ _ _ _ q3 _ _ q3 q1 q9 _ q10 (@Tropic.checked _ _ _ 3 rfl rfl) :);(Tropic.Mag.finish _ _ q11 :);have q13:=Classical.byContradiction q12;have q14 := @Obj.Stage.Eval.zero G κ C (E.V w) ((const E 1 q13).val w) ((const E 1 q13).val w) (Obj.stageOf ((const E 1 q13).val w) ((const E 1 q13).val w));have q15:=Obj.Stage.Eval.within_iff q14 (-certRadius) certRadius;exact Obj.Stage.finish _ (Obj.Stage.Two.goal q15) q0))
   intros;exact ⟨neg_nonpos.mpr (Q_pos _).le,(Q_pos _).le⟩
 · exact k _
variable {Ω:NSA.Obj.{0}} [HFinite Ω] [Testable Ω] [Nonempty Ω]
variable {V:C.Obj} {pos:0<V.dim}
open OAI.NumberTheory.RankCircuits.Normal
lemma Late.field [HFinite I] {e:Seats I} {f:Fuel} {d:Deck (room Ω pos)}
  (l:d.Late f) (free:d.Free) (h:Seating e)
  {v w:Temp I} {a}
  (mv:∀ i,accuracy.Mod (v i)) (mw:∀ i,accuracy.Mod (w i)) (ma:accuracy.Mod a) :
  (AlmostEq accuracy.v (((d.field e f v).tail2 (d.field e f w) (G.res a)).val) (htail (sigma v w) a^2)):=by
 have add:=l.plays.qRZ (jump f)
  (stamp_valid e v) (stamp_valid e w) (stamp_change_valid e v w) (stamp_change e _ _)
 set X:=d.line (jump f) (stamp e (changeBy (quant v) (quant w))) plus N
 have near:(OAI.NumberTheory.RankCircuits.XTR.Lab.Ray.Near (aim G) (d.field e f v) (d.field e f w+X)) :=
  (((l.plays.field e f v).trans add).trans
   ((l.plays.field e f w).symm.add (.refl X))).mono (ND G)
 have clt:(AlmostEq accuracy.v ((X.tail2 0 (G.res a)).val) (htail (sigma v w) a^2)):=by
  have k:=l.clt free (h.walk f mv mw) ma plus
  unfold X
  have e:=Sigma.stable h.size mv mw (point_near mv) (point_near mw)
  exact k.trans (zAu e (Sigma.mild h.size mv mw) ma).symm
 have m:(Grow (aim G) (X.tail2 0 (G.res a)) 1):=by
  exact (clt.bounded ((Heat.MF (Sigma.mild h.size mv mw) ma).powOne 2)).expand (aimBridge G).1
 exact (jt (Ray.displacement near (ma.mono (deepAim G)) m)).trans clt
end Deck
end OAI.NumberTheory.RankCircuits.XTR.Player
end
section
open OAI.NumberTheory.RankCircuits.NSA.Pin21
namespace OAI.NumberTheory.EllipticRank.Casting
open OAI.NumberTheory.RankCircuits Square
open NSA Growth ScaleSeq
namespace Playhouse
variable (z:Playhouse)
def F1:(fixed ℝ):=(by refine (imB1 (adB1 start z.1) _).pick ?_;exact (λρ=>Nat.cast (Scenery.N ρ.2.toScenery)))
def QI:(fixed ℝ):=(by refine (imB1 (adB1 start z.1) _).pick ?_;exact (λρ=>Nat.cast ρ.2.dial.I.G))
def fold:(fixed ℝ):=(by refine (imB1 (adB1 start z.1) _).pick ?_;exact (λρ=>Scenery.fold ρ.2.toScenery))
def trim:(fixed ℝ):=(by refine (imB1 (adB1 start z.1) _).pick ?_;exact (λρ=>Scenery.trim ρ.2.toScenery))
def tix:(fixed ℝ):=(by refine (imB1 (adB1 start z.1) _).pick ?_;exact (λρ=>Scenery.tix ρ.2.toScenery))
def A7:(fixed ℝ):=(by refine (imB1 (adB1 start z.1) _).pick ?_;exact (λρ=>Gate.Dial.width ρ.2.dial))
def UT:(fixed ℝ):=(by refine (imB1 (adB1 start z.1) _).pick ?_;exact (λρ=>ρ.2.dial.s))
variable [z.OffBook]
lemma gJ:z.F1=Ej 75:=by
 rw [← EjN_cast]
 exact Eq.trans (by (refine (askSt (adB1 start z.p) _).use ?_;rintro ⟨_,P⟩);rfl) (congrArg hnatCast z.pitch.N)
lemma jc:z.QI=Ej 55:=by
 rw [← EjN_cast]
 exact Eq.trans (by (refine (askSt (adB1 start z.p) _).use ?_;rintro ⟨_,P⟩);rfl) (congrArg hnatCast z.pitch.drum.2.2.1)
lemma tape:StageSize.rolls/2<=z.A7/\z.A7<=StageSize.rolls:=by
 rw [show z.A7=Pitch.W from Eq.trans (by (refine (askSt (adB1 start z.p) _).use ?_;rintro ⟨_,P⟩);rfl) z.pitch.width]
 exact Pitch.offset
lemma weather :
   z.F1=Ej 75/\z.QI=Ej 55 ∧
   z.fold=z.F1⁻¹^10/\z.trim=z.F1⁻¹^100 ∧
   z.tix=((z.n:(fixed ℝ))+1)⁻¹^2:=by
 refine ⟨z.gJ,z.jc, ?_, ?_, ?_⟩
 · (refine (askSt (adB1 start z.p) _).use ?_;rintro ⟨_,P⟩);rfl
 · (refine (askSt (adB1 start z.p) _).use ?_;rintro ⟨_,P⟩);rfl
 · have hn:z.n=(by refine (imB1 (adB1 start z.1) _).pick ?_;exact (λρ=>ρ.2.dial.n)):=by (refine (askSt (adB1 start z.p) _).use ?_;rintro ⟨_,P⟩);rfl
   rw [hn]
   (refine (askSt (adB1 start z.p) _).use ?_;rintro ⟨_,P⟩)
   rfl
end Playhouse
end Casting
end EllipticRank
end NumberTheory
end OAI
end
end
noncomputable section
section
open OAI.NumberTheory.RankCircuits.NSA.Pin21
namespace OAI
namespace NumberTheory
namespace EllipticRank
namespace Casting
open OAI.NumberTheory.RankCircuits Square
open NSA Growth ScaleSeq
namespace Playhouse
variable (z:Playhouse)
variable [z.OffBook]
lemma qDI:0<z.UT/\z.UT<=z.F1⁻¹^1000:=by
 have a:z.UT=Pitch.s:=by
  unfold Pitch.s
  have h:=z.pitch.env
  (revert h;refine (askSt (adB1 (adB1 (adB1 start z.p) Geo.N0) (Ej 20)) _).use ?_;rintro ⟨⟨⟨_,P⟩,cap1⟩,cap2⟩ h);exact congrArg Housing.Env.s h
 rw [a,z.gJ]
 refine ⟨Pitch.str.1,?_⟩
 have:0<Ej 75/\1000*hlog (Ej 75)<=(Geo.N0:(fixed ℝ))^40:=by
  have a:=(Ej_trigger 75).2.2.scale_le (Q_pos 510000001)
  have l:=(logOrder (castEj_pos _) (Q_pos _)).mpr a
  have b:=l.trans ((logQ_large 510000001).2.2.scale_le (Q_pos 0))
  have c:Grow (Q 0) 1000 1:=(grow_std (1000:ℝ)).change (Grow.twoBound _)
  have e:=Drum.nBig.lt_of_mod (c.mulOne (Grow.selfBound _)) Drum.nPos.le
  exact ⟨castEj_pos _,((mul_le_mul_of_nonneg_left b (by norm_num:(0:Hy ℝ)<=1000)).trans e.le).trans
    (le_self_pow₀ Drum.nOne (by decide))⟩
 (apply (logOrder Pitch.str.1 (pow_pos (inv_pos.mpr this.1) _)).mp;rw [Pitch.str.2,logNatPow,logInverse];push_cast;linarith [this.2])
lemma E6:2<=z.F1:=z.gJ.symm ▸ Ej_two_le 75
lemma Hd (m:ℕ):z.F1^m<=(z.n:Hy ℝ):=by
 rw [z.gJ,z.facts.2.1]
 exact castEj_big (by decide) 75 m
lemma K5:0<z.F1⁻¹/\z.F1⁻¹<=1 :=
 ⟨inv_pos.mpr (zero_lt_two.trans_le z.E6),
  inv_le_one_of_one_le₀ (one_le_two.trans z.E6)⟩
lemma YN:0<=z.fold/\z.fold<=1:=by
 rw [z.weather.2.2.1]
 exact ⟨pow_nonneg z.K5.1.le _,pow_le_one₀ z.K5.1.le z.K5.2⟩
lemma zJ1:0<=z.trim/\z.trim<=1:=by
 rw [z.weather.2.2.2.1]
 exact ⟨pow_nonneg z.K5.1.le _,pow_le_one₀ z.K5.1.le z.K5.2⟩
lemma zIH:z.tix<=z.F1⁻¹^1000:=by
 rw [z.weather.2.2.2.2,show 1000=500*2 by decide,pow_mul,
     show z.F1⁻¹^500=(z.F1^500)⁻¹ by rw [inv_pow]]
 apply pow_le_pow_left₀ (inv_pos.mpr (by linarith only [z.uA])).le
 apply inv_anti₀ (pow_pos (zero_lt_two.trans_le z.E6) _)
 exact (z.Hd _).trans (le_add_of_nonneg_right zero_le_one)
lemma zJ4:z.tix+z.UT^5<z.trim:=by
 have u:=z.qDI.2
 have low:=pow_le_one₀ z.K5.1.le z.K5.2 (n:=1000)
 have b:=(pow_le_of_le_one z.qDI.1.le (u.trans low) (show 5≠0 by decide)).trans u
 refine (add_le_add z.zIH b).trans_lt ?_
 rw [z.weather.2.2.2.1, <- two_mul,inv_pow,inv_pow, <- div_eq_mul_inv, <- one_div]
 have p:=zero_lt_two.trans_le z.E6
 rw [div_lt_div_iff₀ (pow_pos p _) (pow_pos p _),one_mul]
 have m:(2:Hy ℝ)<z.F1^2:=by nlinarith only [z.E6]
 have v:=mul_lt_mul_of_pos_right m (pow_pos p 100)
 rw [← pow_add] at v
 exact v.trans_le (pow_le_pow_right₀ (one_le_two.trans z.E6) (by decide))
lemma qCu :
  z.tix+z.F1^10<=z.n*z.fold:=by
 have p:=zero_lt_two.trans_le z.E6
 have e:z.tix<=1:=z.zIH.trans (pow_le_one₀ z.K5.1.le z.K5.2)
 rw [z.weather.2.2.1,inv_pow, <- div_eq_mul_inv,le_div_iff₀ (pow_pos p _)]
 have b:=mul_le_mul_of_nonneg_right (e.trans (one_le_pow₀ (one_le_two.trans z.E6) (n:=10))) (pow_pos p 10).le
 rw [add_mul]
 refine (add_le_add b le_rfl).trans ?_
 rw [← two_mul, <- pow_add]
 exact (mul_le_mul_of_nonneg_right z.E6 (pow_pos p _).le).trans (by
  rw [← pow_succ']
  exact z.Hd _)
end Playhouse
namespace Advert
def Ml {z:Playhouse} (f:Advert z)
  (p:obj (adB1 start z.p) (λ(ρ:(_:Unit)×Production)=>Scenery.Path ρ.2.toScenery)) :
  fixed ℝ:=by
 refine (imB1 (adB1 (adB1 (adB1 start z.p) f) p) _).pick ?_
 exact λρ=>Flyer.span ρ.1.2 ρ.2
def Nl {z:Playhouse} (f:Advert z)
  (a:obj (adB1 start z.p) (λ(ρ:(_:Unit)×Production)=>Scenery.Lane ρ.2.toScenery)) :
  fixed ℝ:=by
 refine (imB1 (adB1 (adB1 (adB1 start z.p) f) a) _).pick ?_
 exact λρ=>Flyer.widths ρ.1.2 ρ.2
variable {z:Playhouse} [z.OffBook] {f:Advert z}
variable (h:f.Fit)
include h
omit [z.OffBook] in
lemma Fit.qV :
   (∀ p:(obj (adB1 start z.1) (λ(ρ:(_:Unit)×Production)=>Scenery.Path ρ.2.toScenery)),0<=(Ml f p)/\(Ml f p)<=z.master):=by
 have hz:0<=z.master:=sq_nonneg _
 have x:=h.range
 have y:=And.intro h.span.1 h.span.2.1
 (revert hz x y;refine (askSt (adB1 (adB1 start z.p) f) _).use ?_;rintro ⟨⟨_,P⟩,f⟩ hz x y)
 rintro (i|j)
 · exact x i
 · simp only [Flyer.span,Scenery.format]
   split
   · exact y
   · exact ⟨le_rfl,hz⟩
set_option maxHeartbeats 318000 in
lemma Fit.widths (a:(obj (adB1 start z.p) (λ(ρ:(_:Unit)×Production)=>ρ.2.Lane))) :
   |(Nl f a)| <= (z.n:(fixed ℝ))^2 ∧
    (Nl f a)<=z.n*(z.A7 - z.trim):=by
 obtain ⟨p,e⟩:∃ p:(obj (adB1 start z.p) (λ(ρ:(_:Unit)×Production)=>ρ.2.Path)),(Nl f a) =
    (z.n:Hy ℝ)*((Ml f p) - 2*z.fold):=by
   (refine (askSt (adB1 (adB1 (adB1 start z.p) f) a) _).use ?_;rintro ⟨⟨⟨_,P⟩,f⟩,a⟩)
   obtain ⟨p,i,rfl⟩:=P.lane a
   exact ⟨p,f.widths_walk p i⟩
 have n:=z.uA
 have b:=h.qV p
 rw [e]
 constructor
 · rw [abs_mul,abs_of_nonneg (trop_hnatCast z.n),pow_two]
   apply mul_le_mul_of_nonneg_left _ (trop_hnatCast _)
   rw [abs_le]
   constructor <;> linarith only [n,b,z.aV,z.YN]
 · apply mul_le_mul_of_nonneg_left _ (trop_hnatCast _)
   linarith only [b,z.qU8,z.tape.1,z.zJ1,z.YN]
omit [z.OffBook] in
lemma Fit.logs :
  |hlog f.s.a| <= (z.n:(fixed ℝ))^2 /\ |hlog f.s.b| <= (z.n:(fixed ℝ))^2:=by
 have a:=f.s.a_pos
 have b:=f.s.b_pos
 have facts:f.s.b<=(z.n:(fixed ℝ))^2/\f.s.a⁻¹<=(z.n:(fixed ℝ))^2:=by
  have t:z.master<=(z.n:Hy ℝ)^2 :=
   (show z.master<=(z.n:Hy ℝ) by linarith only [z.aV]).trans
     (le_self_pow₀ (one_le_two.trans z.uA) (by decide))
  exact ⟨h.span.2.2.2.1.trans t,h.span.2.2.2.2.trans t⟩
 have l:=f.s.lt
 constructor <;> rw [abs_le] <;> constructor <;>
  (have u:=(logOrder b (logPair f.s.b).1).mpr (show f.s.b<=hexp f.s.b by linarith [expLower f.s.b]);have v:=(logOrder (inv_pos.mpr a) (logPair f.s.a⁻¹).1).mpr (show f.s.a⁻¹<=hexp f.s.a⁻¹ by linarith [expLower f.s.a⁻¹]);rw [(logPair _).2] at u;rw [logInverse,(logPair _).2] at v;linarith [(logOrder a b).mpr l.le])
lemma Fit.box:(pred (adB1 (adB1 start z.1) f) (λρ=>Flyer.Box ρ.2)):=by
 have g:=h.logs
 have u:=h.widths
 have m:(f.s.m z.n:(fixed ℝ))<=(z.n:(fixed ℝ))^2:=by
  have a:=mul_le_mul_of_nonneg_left (h.span.2.2.1.trans
   (show z.master<=(z.n:Hy ℝ)-1 by linarith only [z.aV])) (trop_hnatCast z.n)
  linarith only [a,(f.s.m_bounds z.n).2,z.uA]
 have p (j):NF.total (f.A j)<(z.n:(fixed ℝ))^2:=by
  have l:=h.price j
  unfold Params.priceB at l
  have p:0<(z.n:Hy ℝ):=zero_lt_two.trans_le z.uA
  rw [pow_two]
  exact ((div_le_iff₀ p).mp l).trans_lt (mul_lt_mul_of_pos_right
   (show z.master<(z.n:Hy ℝ) by linarith only [z.aV]) p)
 (revert g u m p;refine (askSt (adB1 (adB1 start z.p) f) _).use ?_;rintro ⟨⟨_,P⟩,f⟩ g u m p)
 exact ⟨λi=>(u i).1,g.1,g.2,m,p⟩
end Advert
end OAI.NumberTheory.EllipticRank.Casting
end
section
open OAI.NumberTheory.RankCircuits.NSA
open Pin21
namespace OAI.NumberTheory.RankCircuits.Square
open NSA Growth HX NumberField
open scoped Classical
namespace Kit
variable {K L:Type} [Field K] [NumberField K] [Fintype L]
 (k:Kit K)
lemma table_add {A B:Matrix L L K} (ha:Integral A) (hb:Integral B) :
  k.table (A+B)=k.table A+k.table B:=by
 apply k.table_eq
 intro x
 rw [Matrix.add_mulVec,table_coord,table_coord, <- map_add]
 apply congrArg
 funext i
 apply Subtype.ext
 have t:=Track.coe_act (ha.add hb) x
 rw [Matrix.add_mulVec, <- Track.coe_act ha, <- Track.coe_act hb] at t
 exact congrFun t.symm i
lemma table_mul {A B:Matrix L L K} (ha:Integral A) (hb:Integral B) :
  k.table (A*B)=k.table A*k.table B:=by
 apply k.table_eq
 intro x
 rw [←Matrix.mulVec_mulVec,table_coord,table_coord]
 apply congrArg
 funext i
 apply Subtype.ext
 have t:=Track.coe_act (ha.mul hb) x
 rw [←Matrix.mulVec_mulVec, <- Track.coe_act hb, <- Track.coe_act ha] at t
 exact congrFun t.symm i
end Kit
namespace Params
variable (z:Params)
open NSA.ShelfModel NSA.Transfer NSA.Transfer.Prog NSA.Tiny
private abbrev Ds :=
 (ρ:(ρ:(_:(_:PUnit.{1})×StationField)×Type)×Kit ρ.1.2.K)×Matrix ρ.1.2 ρ.1.2 ρ.1.1.2.K
private abbrev qbi :=
 (ρ:(ρ:(ρ:(_:(_:PUnit.{1})×StationField)×Type)×Kit ρ.1.2.K) ×
  Matrix (ρ.1.2×Arch ρ.1.1.2.K) (ρ.1.2×Arch ρ.1.1.2.K) ℤ) ×
  Matrix ρ.1.1.2 ρ.1.1.2 ρ.1.1.1.2.K
private lemma iO {j:Stage} {k:Sample->StationField} {L:Sample->Type}
  {u:∀ i,Kit (k i).K} {A:z.mat} {v:∀ i,Matrix (L i) (L i) (k i).K}
  (hk:Rep j z.k k) (hl:Rep j z.L L) (hu:Rep j z.kit u)
  (hv:Rep j A v) (hf:∀ i,Finite (L i)) :
  Rep j (z.table A) (λi=>letI:=hf i;letI:=Fintype.ofFinite (L i);(u i).table (v i)):=by
 unfold table
 refine rep_read { ρ:Ds // Finite ρ.1.1.2 } _ _ _ _ _
  (λi=>⟨⟨⟨⟨⟨(),k i⟩,L i⟩,u i⟩,v i⟩,hf i⟩) ?_
 refine models_assumeProof Ds (λρ=>Finite ρ.1.1.2) _ _ _
  (λi=>⟨⟨⟨⟨(),k i⟩,L i⟩,u i⟩,v i⟩) hf ?_
 exact zm (zm (zm (zm zk hk) hl) hu) hv
private lemma qGz:Legal z.table:=by
 unfold table
 apply legal_fun
 intro I x hx
 apply Prog.plot_read
 apply Prog.plot_assumeProof
 apply Prog.plot_push
 · exact legal_auto _ I
 · exact hx
lemma zpG {M A}:z.Represents M A↔z.OK A/\z.table A=M:=by
 constructor
 · rintro ⟨ha,h⟩
   refine ⟨ha,?_⟩
   suffices H:∀ {j:NSA.ShelfModel.Stage} {K:Sample->StationField} {L:Sample->Type}
     {T:∀ i,Kit (K i).K} {X:∀ i,Matrix (L i) (L i) (K i).K}
     {W:∀ i,Matrix (L i×Arch (K i).K) (L i×Arch (K i).K) ℤ},
     NSA.Rep j z.k K->NSA.Rep j z.L L->NSA.Rep j z.kit T →
     NSA.Rep j A X->NSA.Rep j M W->(∀ i,Finite (L i))->z.table A=M by
    let C:=(adB1 (adB1 (adB1 (adB1 (adB1 start z.k) z.L) z.kit) A) M)
    obtain ⟨j,s,w⟩:=C.ok
    obtain ⟨r,_,hF⟩:=reindex_of_eventually ((rep_finite w.1.1.1.2).mp z.finite.out)
    exact H (w.1.1.1.1.2.reidx r) (w.1.1.1.2.reidx r) (w.1.1.2.reidx r) (w.1.2.reidx r) (w.2.reidx r) hF
   intro j K L T X W hk hl ht hx hw hf
   letI f (i:Sample):Finite (L i):=hf i
   letI ft (i:Sample):Fintype (L i):=Fintype.ofFinite (L i)
   have he:Tr j (representsCore z.k z.L z.kit M A z.finite.out)
     (λi=>∀ v,(W i).mulVec ((T i).coord (L i) v)=(T i).coord (L i) (Track.act (X i) v)):=by
    unfold representsCore
    refine zq (s:=λi=>(⟨⟨⟨⟨⟨⟨(),K i⟩,L i⟩,T i⟩,W i⟩,X i⟩,hf i⟩ :
     {ρ:qbi // Finite ρ.1.1.1.2})) ?_
    exact zv (zm (zm (zm (zm (zm zk hk) hl) ht) hw) hx)
   apply ((z.iO hk hl ht hx hf).eq_iff hw).mpr
   exact (he.mp h).mono λi hi=>Kit.table_eq (T i) hi
 · rintro ⟨ha,rfl⟩
   exact z.rankRepresents ha
private lemma qGE {A B} (ha:z.OK A) (hb:z.OK B) :
   z.table (A+B)=z.table A+z.table B/\z.table (A*B)=z.table A*z.table B:=by
 suffices H:∀ {j:NSA.ShelfModel.Stage} {K:Sample->StationField} {L:Sample->Type}
    {T:∀ i,Kit (K i).K} {X Y:∀ i,Matrix (L i) (L i) (K i).K},
    NSA.Rep j z.k K->NSA.Rep j z.L L->NSA.Rep j z.kit T →
    NSA.Rep j A X->NSA.Rep j B Y->(∀ i,Finite (L i)) →
    z.table (A+B)=z.table A+z.table B/\z.table (A*B)=z.table A*z.table B by
   let C:=(adB1 (adB1 (adB1 (adB1 (adB1 start z.k) z.L) z.kit) A) B)
   obtain ⟨j,s,w⟩:=C.ok
   obtain ⟨r,_,hF⟩:=reindex_of_eventually ((rep_finite w.1.1.1.2).mp z.finite.out)
   exact H (w.1.1.1.1.2.reidx r) (w.1.1.1.2.reidx r) (w.1.1.2.reidx r) (w.1.2.reidx r) (w.2.reidx r) hF
 intro j K L T X Y hk hl ht hx hy hf
 letI f (i:Sample):Finite (L i):=hf i
 letI ft (i:Sample):Fintype (L i):=Fintype.ofFinite (L i)
 let D:=λi=>L i×Arch (K i).K
 have hi:=rep_prod hl (NF.rep_arch hk)
 have ha':=(NF.rep_OK hk hl hl hx).mp ha
 have hb':=(NF.rep_OK hk hl hl hy).mp hb
 have hu:=z.iO hk hl ht hx hf
 have hv:=z.iO hk hl ht hy hf
 constructor
 · have hs:NSA.Rep j (z.table A+z.table B) (λi=>(T i).table (X i)+(T i).table (Y i)) :=
    zr (zm (zm (zm zk hi) hu) hv)
   have h:=z.iO (A:=A+B) hk hl ht (NF.rep_matrixAdd hk hl hl hx hy) hf
   exact (h.eq_iff hs).mpr ((ha'.and hb').mono λi hi=>(T i).table_add hi.1 hi.2)
 · letI fd (i:Sample):Finite (D i):=inferInstanceAs (Finite (L i×Arch (K i).K))
   letI ft' (i:Sample):Fintype (D i):=Fintype.ofFinite (D i)
   have hs:NSA.Rep j (z.table A*z.table B) (λi =>
     letI:=Fintype.ofFinite (L i×Arch (K i).K)
     (T i).table (X i)*(T i).table (Y i)):=by
    refine zr (Γ:={ρ:(ρ:(ρ:(_:PUnit.{1})×Type)×Matrix ρ.2 ρ.2 ℤ) ×
     Matrix ρ.1.2 ρ.1.2 ℤ // Finite ρ.1.1.2})
     (s:=λi=>⟨⟨⟨⟨(),D i⟩,(T i).table (X i)⟩,(T i).table (Y i)⟩,fd i⟩) ?_
    exact zv (zm (zm (zm zk hi) hu) hv)
   have h:=z.iO (A:=A*B) hk hl ht
    (NF.rep_mmul hk hl hl hl hx hy z.finite.out hf) hf
   apply (h.eq_iff hs).mpr
   refine (ha'.and hb').mono λi hi => ?_
   refine ((T i).table_mul hi.1 hi.2).trans ?_
   exact congrArg (λd:Fintype (L i×Arch (K i).K) =>
    letI:=d
    (T i).table (X i)*(T i).table (Y i)) (Subsingleton.elim _ _)
lemma table_add {A B} (ha:z.OK A) (hb:z.OK B) :
 z.table (A+B)=z.table A+z.table B:=(z.qGE ha hb).1
lemma table_mul {A B} (ha:z.OK A) (hb:z.OK B) :
 z.table (A*B)=z.table A*z.table B:=(z.qGE ha hb).2
end Params
end OAI.NumberTheory.RankCircuits.Square
end
section
open OAI.NumberTheory.RankCircuits.NSA.Pin21
open OAI.NumberTheory.RankCircuits.NSA
namespace OAI.NumberTheory.EllipticRank.Casting
open OAI.NumberTheory.RankCircuits Square
open NSA Growth HX ScaleSeq FQ
section Block
variable {z:Input} (I:NSA.Obj.{0}) [z.G.Small I] (A:z.knobs.Wire)
private lemma pG (f:z.knobs.Arr A A) (i:I) :
  (Knobs.eval (λ _:I=>A) i).comp (Knobs.block (λ _:I=>f)) =
   f.comp (Knobs.eval (λ _:I=>A) i):=by
 have ha:Legal (λ _:I=>A):=λJ=>plot_fun λM _ _ _=>legal_auto A M
 have hi:z.knobs.Ar I:=inferInstance
 apply Knobs.Coherent.eval_tuple (W:=λ _:I=>A)
  (f:=λj=>f.comp (Knobs.eval (λ _:I=>A) j)) ha
 exact λJ=>plot_fun λM r x a =>
  Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Knobs.Coherent.legal_comp (K:=z.knobs) M)
   (legal_auto (Knobs.pi (λ _:I=>A)) M)) (legal_auto A M)) (legal_auto A M)) (legal_auto f M))
   (Plot.app (Plot.app (Plot.app (Plot.app (Knobs.Coherent.legal_eval (K:=z.knobs) M)
    (legal_auto I M)) (plot_proof (λ _=>hi))) (ha M)) a)
private lemma Fe (m n:z.knobs.Arr (Knobs.pi (λ _:I=>A)) (Knobs.pi (λ _:I=>A)))
   (h:∀ i:I,(Knobs.eval (λ _:I=>A) i).comp m =
    (Knobs.eval (λ _:I=>A) i).comp n):m=n:=by
 obtain ⟨a,b⟩:=A
 have p:=z.packs (λ _:I=>⟨a,b⟩)
 let d1:=Pin21.extend start I constV
 let d2:=Pin21.extend d1 z.f constV
 let d3:=Pin21.extend d2 (z.many (λ _:I=>⟨a,b⟩)).val (typeV (pushV emptyV here))
 let d4:=Pin21.extend d3 a (typeV (pushV emptyV (prev here)))
 let d5:=Pin21.extend d4 m (typeV (pushV (pushV (pushV emptyV (prev (prev here))) (prev here)) (prev here)))
 let d6:=Pin21.extend d5 n (typeV (pushV (pushV (pushV emptyV (prev (prev (prev here)))) (prev (prev here))) (prev (prev here))))
 revert h
 revert p
 refine (askWire d6 _ (d := ?_)).use ?_
 · constructor
   (apply impV;(apply propV;apply pushV;apply pushV;apply pushV;apply pushV;apply emptyV;(apply backV;exact (prev (prev (prev (prev here))));rfl;rfl);(apply backV;exact (prev (prev (prev here)));rfl;rfl);(apply backV;exact (prev (prev here));rfl;rfl);(apply packInterD;(case hi=>(apply backV;exact (prev (prev (prev (prev here))));rfl;rfl));(case hj=>(apply typeV;apply pushV;apply emptyV;(apply backV;exact (prev (prev (prev here)));rfl;rfl)));(case hf=>intro;(apply backV;exact (prev (prev here));rfl;rfl));rfl;rfl));(apply impV;(apply everyV;(case h=>(apply backV;exact (prev (prev (prev (prev here))));rfl;rfl));(case k=>intro;apply laterV;(apply eqV;(apply dataD;apply pushV;apply pushV;apply pushV;apply pushV;apply pushV;apply pushV;apply emptyV;(apply backV;exact (prev (prev (prev (prev here))));rfl;rfl);(apply backV;exact (prev (prev (prev here)));rfl;rfl);(apply backV;exact (prev (prev (prev here)));rfl;rfl);(apply backV;exact (prev (prev here));rfl;rfl);(apply dataD;apply pushV;apply pushV;apply pushV;apply pushV;apply pushV;apply pushV;apply emptyV;(apply backV;exact (prev (prev (prev (prev here))));rfl;rfl);(apply backV;exact (prev (prev (prev here)));rfl;rfl);(apply backV;exact (prev (prev here));rfl;rfl);(apply backV;exact (prev (prev (prev (prev (prev here)))));rfl;rfl);(apply packInterD;(case hi=>(apply backV;exact (prev (prev (prev (prev (prev here)))));rfl;rfl));(case hj=>(apply typeV;apply pushV;apply emptyV;(apply backV;exact (prev (prev (prev (prev here))));rfl;rfl)));(case hf=>intro;(apply backV;exact (prev (prev (prev here)));rfl;rfl));rfl;rfl);(apply hereD <;> rfl);rfl;rfl);(apply backV;exact (prev here);rfl;rfl);rfl;rfl);(apply dataD;apply pushV;apply pushV;apply pushV;apply pushV;apply pushV;apply pushV;apply emptyV;(apply backV;exact (prev (prev (prev (prev here))));rfl;rfl);(apply backV;exact (prev (prev (prev here)));rfl;rfl);(apply backV;exact (prev (prev (prev here)));rfl;rfl);(apply backV;exact (prev (prev here));rfl;rfl);(apply dataD;apply pushV;apply pushV;apply pushV;apply pushV;apply pushV;apply pushV;apply emptyV;(apply backV;exact (prev (prev (prev (prev here))));rfl;rfl);(apply backV;exact (prev (prev (prev here)));rfl;rfl);(apply backV;exact (prev (prev here));rfl;rfl);(apply backV;exact (prev (prev (prev (prev (prev here)))));rfl;rfl);(apply packInterD;(case hi=>(apply backV;exact (prev (prev (prev (prev (prev here)))));rfl;rfl));(case hj=>(apply typeV;apply pushV;apply emptyV;(apply backV;exact (prev (prev (prev (prev here))));rfl;rfl)));(case hf=>intro;(apply backV;exact (prev (prev (prev here)));rfl;rfl));rfl;rfl);(apply hereD <;> rfl);rfl;rfl);(apply backV;exact here;rfl;rfl);rfl;rfl));rfl));(apply eqV;(apply backV;exact here;rfl;rfl);(apply hereD <;> rfl))))
 rintro ⟨⟨⟨⟨⟨⟨_,I⟩,F0⟩,W⟩,a⟩,m⟩,n⟩ p h
 change Gems.Shape F0.g at a
 change ∃ t:Finite I,W=Gems.Shape.pi (λ _:I=>a) at p
 rcases p with ⟨_,rfl⟩
 apply LinearMap.ext
 intro x
 funext i
 have e:=h i
 simp at e
 exact congrArg (λl=>l x) e
private lemma qGx (B:z.knobs.Wire) (x:z.knobs.Arr B A) :
   (Knobs.id A).comp x=x.comp (Knobs.id B):=by
 refine (askSt (adB1 (adB1 (adB1 (adB1 start z.f) A.val) B.val) x) _ (d := ?_)).use ?_
 · constructor
   (apply eqV;(apply dataD;apply pushV;apply pushV;apply pushV;apply pushV;apply pushV;apply pushV;apply emptyV;(apply backV;exact (prev (prev here));rfl;rfl);(apply backV;exact here;rfl;rfl);(apply backV;exact (prev here);rfl;rfl);(apply backV;exact (prev here);rfl;rfl);(apply dataD;apply pushV;apply pushV;apply emptyV;(apply backV;exact (prev (prev here));rfl;rfl);(apply backV;exact (prev here);rfl;rfl);rfl;rfl);(apply hereD <;> rfl);rfl;rfl);(apply dataD;apply pushV;apply pushV;apply pushV;apply pushV;apply pushV;apply pushV;apply emptyV;(apply backV;exact (prev (prev here));rfl;rfl);(apply backV;exact here;rfl;rfl);(apply backV;exact here;rfl;rfl);(apply backV;exact (prev here);rfl;rfl);(apply hereD <;> rfl);(apply dataD;apply pushV;apply pushV;apply emptyV;(apply backV;exact (prev (prev here));rfl;rfl);(apply backV;exact here;rfl;rfl);rfl;rfl);rfl;rfl))
 intro t
 rfl
private lemma qGs (B:z.knobs.Wire) (x:z.knobs.Arr B A)
   (f g:z.knobs.Arr A A) :
   (f+g).comp x=f.comp x+g.comp x:=by
 let d1:=Pin21.extend start z.f constV
 let d2:=Pin21.extend d1 A.val (typeV (pushV emptyV here))
 let d3:=Pin21.extend d2 B.val (typeV (pushV emptyV (prev here)))
 let d4:=Pin21.extend d3 x (typeV (pushV (pushV (pushV emptyV (prev (prev here))) here) (prev here)))
 let d5:=Pin21.extend d4 f (typeV (pushV (pushV (pushV emptyV (prev (prev (prev here)))) (prev (prev here))) (prev (prev here))))
 let d6:=Pin21.extend d5 g (typeV (pushV (pushV (pushV emptyV (prev (prev (prev (prev here))))) (prev (prev (prev here)))) (prev (prev (prev here)))))
 refine (askSt d6 _ (d := ?_)).use ?_
 · constructor
   (apply eqV;(apply dataD;apply pushV;apply pushV;apply pushV;apply pushV;apply pushV;apply pushV;apply emptyV;(apply backV;exact (prev (prev (prev (prev here))));rfl;rfl);(apply backV;exact (prev (prev here));rfl;rfl);(apply backV;exact (prev (prev (prev here)));rfl;rfl);(apply backV;exact (prev (prev (prev here)));rfl;rfl);(apply dataD;apply pushV;apply pushV;apply pushV;apply pushV;apply pushV;apply emptyV;(apply backV;exact (prev (prev (prev (prev here))));rfl;rfl);(apply backV;exact (prev (prev (prev here)));rfl;rfl);(apply backV;exact (prev (prev (prev here)));rfl;rfl);(apply backV;exact here;rfl;rfl);(apply hereD <;> rfl);rfl;rfl);(apply backV;exact (prev here);rfl;rfl);rfl;rfl);(apply dataD;apply pushV;apply pushV;apply pushV;apply pushV;apply pushV;apply emptyV;(apply backV;exact (prev (prev (prev (prev here))));rfl;rfl);(apply backV;exact (prev (prev here));rfl;rfl);(apply backV;exact (prev (prev (prev here)));rfl;rfl);(apply dataD;apply pushV;apply pushV;apply pushV;apply pushV;apply pushV;apply pushV;apply emptyV;(apply backV;exact (prev (prev (prev (prev here))));rfl;rfl);(apply backV;exact (prev (prev here));rfl;rfl);(apply backV;exact (prev (prev (prev here)));rfl;rfl);(apply backV;exact (prev (prev (prev here)));rfl;rfl);(apply backV;exact here;rfl;rfl);(apply backV;exact (prev here);rfl;rfl);rfl;rfl);(apply dataD;apply pushV;apply pushV;apply pushV;apply pushV;apply pushV;apply pushV;apply emptyV;(apply backV;exact (prev (prev (prev (prev here))));rfl;rfl);(apply backV;exact (prev (prev here));rfl;rfl);(apply backV;exact (prev (prev (prev here)));rfl;rfl);(apply backV;exact (prev (prev (prev here)));rfl;rfl);(apply hereD <;> rfl);(apply backV;exact (prev here);rfl;rfl);rfl;rfl);rfl;rfl))
 intro t
 rfl
private lemma qGv (B:z.knobs.Wire) (x:z.knobs.Arr B A)
   (f g:z.knobs.Arr B B) :
   x.comp (f+g)=x.comp f+x.comp g:=by
 let d1:=Pin21.extend start z.f constV
 let d2:=Pin21.extend d1 A.val (typeV (pushV emptyV here))
 let d3:=Pin21.extend d2 B.val (typeV (pushV emptyV (prev here)))
 let d4:=Pin21.extend d3 x (typeV (pushV (pushV (pushV emptyV (prev (prev here))) here) (prev here)))
 let d5:=Pin21.extend d4 f (typeV (pushV (pushV (pushV emptyV (prev (prev (prev here)))) (prev here)) (prev here)))
 let d6:=Pin21.extend d5 g (typeV (pushV (pushV (pushV emptyV (prev (prev (prev (prev here))))) (prev (prev here))) (prev (prev here))))
 refine (askSt d6 _ (d := ?_)).use ?_
 · constructor
   (apply eqV;(apply dataD;apply pushV;apply pushV;apply pushV;apply pushV;apply pushV;apply pushV;apply emptyV;(apply backV;exact (prev (prev (prev (prev here))));rfl;rfl);(apply backV;exact (prev (prev here));rfl;rfl);(apply backV;exact (prev (prev here));rfl;rfl);(apply backV;exact (prev (prev (prev here)));rfl;rfl);(apply backV;exact (prev here);rfl;rfl);(apply dataD;apply pushV;apply pushV;apply pushV;apply pushV;apply pushV;apply emptyV;(apply backV;exact (prev (prev (prev (prev here))));rfl;rfl);(apply backV;exact (prev (prev here));rfl;rfl);(apply backV;exact (prev (prev here));rfl;rfl);(apply backV;exact here;rfl;rfl);(apply hereD <;> rfl);rfl;rfl);rfl;rfl);(apply dataD;apply pushV;apply pushV;apply pushV;apply pushV;apply pushV;apply emptyV;(apply backV;exact (prev (prev (prev (prev here))));rfl;rfl);(apply backV;exact (prev (prev here));rfl;rfl);(apply backV;exact (prev (prev (prev here)));rfl;rfl);(apply dataD;apply pushV;apply pushV;apply pushV;apply pushV;apply pushV;apply pushV;apply emptyV;(apply backV;exact (prev (prev (prev (prev here))));rfl;rfl);(apply backV;exact (prev (prev here));rfl;rfl);(apply backV;exact (prev (prev here));rfl;rfl);(apply backV;exact (prev (prev (prev here)));rfl;rfl);(apply backV;exact (prev here);rfl;rfl);(apply backV;exact here;rfl;rfl);rfl;rfl);(apply dataD;apply pushV;apply pushV;apply pushV;apply pushV;apply pushV;apply pushV;apply emptyV;(apply backV;exact (prev (prev (prev (prev here))));rfl;rfl);(apply backV;exact (prev (prev here));rfl;rfl);(apply backV;exact (prev (prev here));rfl;rfl);(apply backV;exact (prev (prev (prev here)));rfl;rfl);(apply backV;exact (prev here);rfl;rfl);(apply hereD <;> rfl);rfl;rfl);rfl;rfl))
 intro t
 exact LinearMap.comp_add ..
private lemma He (B D E:z.knobs.Wire) (x:z.knobs.Arr B A)
   (f:z.knobs.Arr D B) (g:z.knobs.Arr E D) :
   (x.comp f).comp g=x.comp (f.comp g):=by
 let d1:=Pin21.extend start z.f constV
 let d2:=Pin21.extend d1 A.val (typeV (pushV emptyV here))
 let d3:=Pin21.extend d2 B.val (typeV (pushV emptyV (prev here)))
 let d4:=Pin21.extend d3 D.val (typeV (pushV emptyV (prev (prev here))))
 let d5:=Pin21.extend d4 E.val (typeV (pushV emptyV (prev (prev (prev here)))))
 let d6:=Pin21.extend d5 x (typeV (pushV (pushV (pushV emptyV (prev (prev (prev (prev here))))) (prev (prev here))) (prev (prev (prev here)))))
 let d7:=Pin21.extend d6 f (typeV (pushV (pushV (pushV emptyV (prev (prev (prev (prev (prev here)))))) (prev (prev here))) (prev (prev (prev here)))))
 let d8:=Pin21.extend d7 g (typeV (pushV (pushV (pushV emptyV (prev (prev (prev (prev (prev (prev here))))))) (prev (prev here))) (prev (prev (prev here)))))
 refine (askSt d8 _ (d := ?_)).use ?_
 · constructor
   (apply eqV;(apply dataD;apply pushV;apply pushV;apply pushV;apply pushV;apply pushV;apply pushV;apply emptyV;(apply backV;exact (prev (prev (prev (prev (prev (prev here))))));rfl;rfl);(apply backV;exact (prev (prev here));rfl;rfl);(apply backV;exact (prev (prev (prev here)));rfl;rfl);(apply backV;exact (prev (prev (prev (prev (prev here)))));rfl;rfl);(apply dataD;apply pushV;apply pushV;apply pushV;apply pushV;apply pushV;apply pushV;apply emptyV;(apply backV;exact (prev (prev (prev (prev (prev (prev here))))));rfl;rfl);(apply backV;exact (prev (prev (prev here)));rfl;rfl);(apply backV;exact (prev (prev (prev (prev here))));rfl;rfl);(apply backV;exact (prev (prev (prev (prev (prev here)))));rfl;rfl);(apply backV;exact (prev here);rfl;rfl);(apply backV;exact here;rfl;rfl);rfl;rfl);(apply hereD <;> rfl);rfl;rfl);(apply dataD;apply pushV;apply pushV;apply pushV;apply pushV;apply pushV;apply pushV;apply emptyV;(apply backV;exact (prev (prev (prev (prev (prev (prev here))))));rfl;rfl);(apply backV;exact (prev (prev here));rfl;rfl);(apply backV;exact (prev (prev (prev (prev here))));rfl;rfl);(apply backV;exact (prev (prev (prev (prev (prev here)))));rfl;rfl);(apply backV;exact (prev here);rfl;rfl);(apply dataD;apply pushV;apply pushV;apply pushV;apply pushV;apply pushV;apply pushV;apply emptyV;(apply backV;exact (prev (prev (prev (prev (prev (prev here))))));rfl;rfl);(apply backV;exact (prev (prev here));rfl;rfl);(apply backV;exact (prev (prev (prev here)));rfl;rfl);(apply backV;exact (prev (prev (prev (prev here))));rfl;rfl);(apply backV;exact here;rfl;rfl);(apply hereD <;> rfl);rfl;rfl);rfl;rfl))
 intro t
 rfl
lemma qjd :
  Knobs.block (λ _:I=>Knobs.id A)=Knobs.id _:=by
 apply Fe I A
 intro i
 rw [pG]
 exact qGx ..
lemma block_add (f g:z.knobs.Arr A A) :
  Knobs.block (λ _:I=>f+g) =
   Knobs.block (λ _:I=>f)+Knobs.block (λ _:I=>g):=by
 apply Fe I A
 intro i
 rw [pG,qGs,qGv,pG,pG]
lemma qjb (f g:z.knobs.Arr A A) :
  Knobs.block (λ _:I=>f.comp g) =
   (Knobs.block (λ _:I=>f)).comp (Knobs.block (λ _:I=>g)):=by
 apply Fe I A
 intro i
 rw [pG, <- He,pG,He _ _ _ _ f (Knobs.eval (λ _:I=>A) i),pG,He]
end Block
inductive Rack where
  | solo
  | big
abbrev T0:=HFin (EjN 12)
instance (v:View):v.level.Small T0 :=
 Scale.small_hFin (Scale.Mod.mono
  (show (EjS 12).Mod (Ej 12) from (EjS_cmp _).2)
  ((castEj_lt (show 12<17 by decide)).le.trans (View.range v).1))
instance:View.high.level.Small T0 :=
 Scale.small_hFin (Scale.Mod.mono
  (show (EjS 12).Mod (Ej 12) from (EjS_cmp _).2)
  ((castEj_lt (show 12<17 by decide)).le.trans (View.range .high).1))
instance:View.mid.level.Small T0 :=
 Scale.small_hFin (Scale.Mod.mono
  (show (EjS 12).Mod (Ej 12) from (EjS_cmp _).2)
  ((castEj_lt (show 12<17 by decide)).le.trans (View.range .mid).1))
namespace Playhouse
variable (z:Playhouse) (v:View)
abbrev rawWire:=(z.I0 v).rawWire
def beam (M:(z.raw v).intGrid):(z.I0 v).Beam:=(by refine (imB1 (adB1 (adB1 start z.1) M) _).pick ?_;exact (λρ=>ρ.2))
abbrev strut (M:(z.raw v).intGrid) :
  (z.input v).knobs.Arr (z.rawWire v) (z.rawWire v) :=
 (z.I0 v).strut (z.beam v M)
lemma strut_one :
  z.strut v 1=Knobs.id _:=by
 (refine (askWire (adB1 start z.p) _).use ?_;rintro ⟨_,P⟩)
 exact @Scenery.strut_one _ _ (_)
lemma strut_add (M N) :
  z.strut v (M+N)=z.strut v M+z.strut v N:=by
 (refine (askWire (adB1 (adB1 (adB1 start z.p) M) N) _).use ?_;rintro ⟨⟨⟨_,P⟩,M⟩,N⟩);exact P.strut_add ..
section
open NSA.Tiny NSA.Transfer NSA.ShelfModel
variable {j:NSA.ShelfModel.Stage} {P:NSA.ShelfModel.Sample->Production}
variable {M N:(z.raw v).intGrid} {U V:∀ i,(P i).Beam}
private lemma qGB (hp:Rep j z.p P) (hu:Rep j M U) (hv:Rep j N V) :
  Rep j (M*N) (λi=>letI:=Fintype.ofFinite (P i).Rows;U i*V i):=by
 have hs:Rep j (pH z.p) (λi=>(P i).toScenery):=zr (zm zk hp)
 have hk:Rep j (z.raw v).k (λi=>(P i).toStationField):=zr (zm zk hs)
 have hl:Rep j (z.raw v).L (λi=>(P i).L):=zt (zm zk hs)
 have hi:=rep_prod hl (NF.rep_arch hk)
 refine zr (Γ:={ρ:(ρ:(ρ:(_:PUnit.{1})×Type)×Matrix ρ.2 ρ.2 ℤ) ×
   Matrix ρ.1.2 ρ.1.2 ℤ // Finite ρ.1.1.2})
  (s:=λi=>⟨⟨⟨⟨(),(P i).Rows⟩,U i⟩,V i⟩,inferInstance⟩) ?_
 exact zv (zm (zm (zm zk hi) hu) hv)
private lemma Ie (hp:Rep j z.p P) (hu:Rep j M U) :
  Rep j (z.strut v M) (λi=>(P i).strut (P i).shard (U i)):=by
 have h:Rep j (z.beam v M) U:=zr (zm (zm zk hp) hu)
 exact zr (zm (zm zk hp) h)
private lemma qGy (hp:Rep j z.p P) (hu:Rep j M U) (hv:Rep j N V) :
  Rep j ((z.strut v M).comp (z.strut v N)) (λi =>
   ((P i).strut (P i).shard (U i)).comp ((P i).strut (P i).shard (V i))):=by
 have hf:Rep j (z.input v).f (λi=>(P i).frame):=zr (zm zk hp)
 have ha:Rep j (z.rawWire v).val (λi=>(P i).Raw (P i).shard):=zr (zm zk hp)
 have hu':=z.Ie v hp hu
 have hv':=z.Ie v hp hv
 refine zr (Γ:=(ρ:(ρ:(ρ:(ρ:(ρ:(_:PUnit.{1})×Frame)×Gems.Shape ρ.2.g) ×
   Gems.Shape ρ.1.2.g)×Gems.Shape ρ.1.1.2.g)×ρ.1.2.Hom ρ.2)×ρ.1.1.1.2.Hom ρ.1.1.2)
  (s:=λi=>⟨⟨⟨⟨⟨⟨(),(P i).frame⟩,(P i).Raw (P i).shard⟩,(P i).Raw (P i).shard⟩,
   (P i).Raw (P i).shard⟩,(P i).strut (P i).shard (U i)⟩,(P i).strut (P i).shard (V i)⟩) ?_
 exact zm (zm (zm (zm (zm (zm zk hf) ha) ha) ha) hu') hv'
private lemma qGA (hp:Rep j z.p P) (hu:Rep j M U) (hv:Rep j N V) :
  z.strut v (M*N)=(z.strut v M).comp (z.strut v N):=by
 letI ft (i:NSA.ShelfModel.Sample):=Fintype.ofFinite (P i).Rows
 have l:=z.Ie v hp (z.qGB v hp hu hv)
 have r:=z.qGy v hp hu hv
 exact (l.eq_iff r).mpr (Filter.Eventually.of_forall λi=>(P i).strut_mul _ _ _)
end
lemma strut_mul (M N) :
  z.strut v (M*N)=(z.strut v M).comp (z.strut v N):=by
 let C:=adB1 (adB1 (adB1 start z.p) M) N
 obtain ⟨j,t,h⟩:=C.ok
 exact z.qGA v h.1.1.2 h.1.2 h.2
lemma legal_strut:Legal (z.strut v):=by
 unfold strut
 exact λI =>
  plot_fun λJ r x a =>
   Transfer.Prog.plot_read ((ρ:(_:PUnit.{1})×Production)×Scenery.Beam ρ.2.toScenery)
    (λρ =>
     Gems.Shape.Hom (Scenery.Raw ρ.1.2.toScenery (Production.shard ρ.1.2))
      (Scenery.Raw ρ.1.2.toScenery (Production.shard ρ.1.2)))
    (λρ=>Scenery.strut ρ.1.2.toScenery (Production.shard ρ.1.2) ρ.2)
    (Transfer.Prog.plot_push ((_:PUnit.{1})×Production) (λρ=>Scenery.Beam ρ.2.toScenery)
     (legal_auto
      (Transfer.Prog.push PUnit.{1} (λρ=>Production) (fixed Production) Transfer.Prog.empty
       (I0 z v).1)
      J)
     (Transfer.Prog.plot_read
      ((ρ:(_:PUnit.{1})×Production)×Matrix (ρ.2.L×Arch ρ.2.K) (ρ.2.L×Arch ρ.2.K) ℤ)
      (λρ=>Matrix (ρ.1.2.L×Arch ρ.1.2.K) (ρ.1.2.L×Arch ρ.1.2.K) ℤ) (λρ=>ρ.2)
      (Transfer.Prog.plot_push ((_:PUnit.{1})×Production)
       (λρ=>Matrix (ρ.2.L×Arch ρ.2.K) (ρ.2.L×Arch ρ.2.K) ℤ)
       (legal_auto
        (Transfer.Prog.push PUnit.{1} (λρ=>Production) (fixed Production)
         Transfer.Prog.empty z.1)
        J)
       ‹Plot x›)))
variable (r:Rack)
abbrev wire:(z.input v).knobs.Wire :=
  match r with
  | .solo=>z.rawWire v
  | .big=>Knobs.pi (λ _:T0=>z.rawWire v)
abbrev bank (M:(z.raw v).intGrid) :
    (z.input v).knobs.Arr (z.wire v r) (z.wire v r) :=
  match r with
  | .solo=>z.strut v M
  | .big=>Knobs.block λ _=>z.strut v M
lemma qu :
   z.bank v r 1=Knobs.id _:=by
 cases r
 · exact z.strut_one _
 · show Knobs.block (λ _:T0=>z.strut v 1)=_
   rw [strut_one]
   exact qjd ..
lemma Zt (M N) :
   z.bank v r (M+N)=z.bank v r M+z.bank v r N:=by
 cases r
 · exact z.strut_add ..
 · show Knobs.block (λ _:T0=>z.strut v (M+N))=_
   rw [strut_add]
   exact block_add ..
lemma iu (M N) :
   z.bank v r (M*N)=(z.bank v r M).comp (z.bank v r N):=by
 cases r
 · exact z.strut_mul ..
 · show Knobs.block (λ _:T0=>z.strut v (M*N))=_
   rw [strut_mul]
   exact qjb ..
lemma qN4:Legal (z.bank v r):=by
 cases r
 · exact z.legal_strut _
 · show Legal (λM=>Knobs.block (λ _:T0=>z.strut v M))
   apply legal_fun
   intro I x a
   have cnt:(z.input v).knobs.Ar T0:=(z.input v).sig.arity
   letI co:(z.input v).knobs.Coherent:=(λy:Input=>show y.knobs.Coherent from inferInstance) (z.input v)
   have u:=((Knobs.legal_block (K:=(z.input v).knobs) I).app
    (legal_auto T0 I)).app (plot_proof λ _=>cnt)
   have w:Plot (λ _:I=>λ _:T0=>z.rawWire v) :=
    plot_fun λJ _ _ _=>legal_auto _ J
   exact ((u.app w).app w).app (plot_fun λJ t _ _ =>
    (z.legal_strut v).map (a.reindex t))
set_option maxHeartbeats 384000 in
abbrev chassis:Chassis where
  toParams:=z.raw v
  motor:={
    sigX:=(z.input v).sig
    Q:=z.gauge v
    w:=z.wire v r
    track:=λA=>z.bank v r ((z.raw v).table A)
    legal_track:=by
      apply legal_fun
      intro I x a
      apply (z.qN4 v r).map
      exact ((z.raw v).qGz).map a
    track_one:=by rw [Params.table_one,qu]
    track_add ha hb:=by rw [Params.table_add _ ha hb,Zt]
    track_mul ha hb:=by rw [Params.table_mul _ ha hb,iu]
    unit:=match r with
      | .solo=>1
      | .big=>v.level.res (Ej 12) }
abbrev qFZ:GridMotor (z.chassis v r) where
 strut:=z.bank v r
 legal_strut:=z.qN4 v r
 strut_one:=z.qu ..
 strut_add:=z.Zt v r
 strut_mul:=z.iu v r
 strut_track h:=by
  obtain ⟨-,rfl⟩:=Params.zpG _ |>.mp h
  rfl
end Playhouse
end OAI.NumberTheory.EllipticRank.Casting
end
section
open OAI.NumberTheory.RankCircuits.NSA
open Pin21
namespace OAI.NumberTheory.EllipticRank.Casting
open scoped OAI.NumberTheory.EllipticRank.FQ
open OAI.NumberTheory.RankCircuits Square
open NSA HX Growth ScaleSeq
instance (v:View):v.level.Small Quota :=
 Scale.small_hFin (Scale.Mod.mono
  (show (EjS 14).Mod (Ej 14) from (EjS_cmp _).2)
  ((castEj_lt (show 14<17 by decide)).le.trans (View.range v).1))
instance:View.high.level.Small Quota :=
 Scale.small_hFin (Scale.Mod.mono
  (show (EjS 14).Mod (Ej 14) from (EjS_cmp _).2)
  ((castEj_lt (show 14<17 by decide)).le.trans (View.range .high).1))
instance:View.mid.level.Small Quota :=
 Scale.small_hFin (Scale.Mod.mono
  (show (EjS 14).Mod (Ej 14) from (EjS_cmp _).2)
  ((castEj_lt (show 14<17 by decide)).le.trans (View.range .mid).1))
structure ScopeLaw {t:Sheets true} (g:GridMotor t.toChassis):Prop where
 image_strut {M x y u} :
  t.Scoped u (t.gloss M)->t.Width x->t.Width y->(AlmostLE t.sharp.v (x+u/t.n) y) →
  (t.v x).image (g.strut M)<=t.v y
abbrev ScopeLaw.action {t:Sheets true} {g:GridMotor t.toChassis} (a:ScopeLaw (t:=t) g) :
  GridAction t where
 toGridMotor:=g
 den_img _:=by
  change (⊥ : t.C.Zone t.w).image _ <= ⊥
  simp
 image_strut:=a.image_strut
structure Showpiece (z:Playhouse) where
 liner v r:Liner true (z.chassis v r)
 printing v r:Printing ⟨z.chassis v r,liner v r⟩
 scope v r:ScopeLaw (t:=⟨z.chassis v r,liner v r⟩) (z.qFZ v r)
 pages' v r:Pages ⟨⟨z.chassis v r,liner v r⟩,printing v r⟩
 plus' v r:PlusPage ⟨⟨z.chassis v r,liner v r⟩,printing v r⟩
namespace Showpiece
variable {z:Playhouse} (b:Showpiece z) (v:View) (r:Rack)
abbrev plates:Plates true :=
 ⟨⟨z.chassis v r,b.liner v r⟩,b.printing v r⟩
instance pages:Pages ⟨no_index ((b.plates v r).toSheets),b.printing v r⟩:=b.pages' v r
instance plus:PlusPage ⟨no_index ((b.plates v r).toSheets),b.printing v r⟩:=b.plus' v r
abbrev grid:GridAction (b.plates v r).toSheets :=
 (b.scope v r).action
structure Ready:Prop where
 canopy v r:Canopy (b.grid v r) StageSize.rolls
 sale v r:(b.plates v r).Sale
 watered:Watered (b.plates .mid .big)
end Showpiece
end Casting
namespace Casting
open OAI.NumberTheory.RankCircuits Square
open NSA HX Growth ScaleSeq
open scoped OAI.NumberTheory.EllipticRank.FQ
structure Souvenirs (z:Playhouse) where
 cube:(Arr (fixed ℝ) ((z.I0 .high).U))
 cart:(Arr Quotes ((Arr ((z.raw .high).Cart) ((z.I0 .high).U))))
 out:(z.input .high).knobs.Arr (z.I0 .high).zcm
  (Knobs.prod (Knobs.pi λ _:Quota=>z.wire .high .solo) (z.wire .high .solo))
 card:(Arr (fixed Stamp) ((Arr (fixed ℝ) ((Arr ((z.raw .high).branch) ((z.I0 .high).U))))))
namespace Playhouse
variable (z:Playhouse) (v:View)
abbrev NA (k:(z.I0 v).U) :=
 (z.I0 v).MC (z.fuel v).toMill ((z.I0 v).mask k)
abbrev pins (k:(z.I0 v).U) :
  (z.gauge v).C.Zone (Knobs.prod (z.rawWire v) (z.rawWire v)) :=
 (z.NA v k).image (((z.I0 v).pick 0).prod ((z.I0 v).pick 0))
abbrev pin (k:(z.I0 v).U):(z.gauge v).C.Zone (z.rawWire v) :=
 (z.pins v k).image (Knobs.fst ..)
abbrev ear (j:T0) :
  (z.input v).knobs.Arr (z.wire v .big) (z.rawWire v) :=
 @Knobs.eval (z.input v).knobs T0 (λ _=>z.rawWire v) j
lemma qQF:Legal (z.NA v):=by unfold NA;exact λI=>plot_fun λJ r x a=>Plot.app (Performance.qPc (I0 z v) (fuel z v).toMill J) (Transfer.Prog.plot_read
  ((ρ:(_:PUnit.{1})×Production)×ρ.2.U) (λρ=>Gate.Script.Mark (Program.script ρ.1.2.toProgram)) (λρ=>Gate.Script.Mark.mask (some ρ.2)) (Transfer.Prog.plot_push ((_:PUnit.{1})×Production) (λρ=>ρ.2.U) (legal_auto
  (Transfer.Prog.push PUnit.{1} (λρ=>Production) (fixed Production) Transfer.Prog.empty (I0 z v).1) J) ‹Plot x›))
set_option maxHeartbeats 375000 in
lemma qPL:Legal (z.pins v):=by
 unfold pins
 apply legal_fun
 intro I x a
 have f:=((@Zone.legal_image (z.raw v).G (z.input v).sig (z.gauge v).C I).app
  (legal_auto (Performance.zcm (z.I0 v)) I)).app
   (legal_auto (Knobs.prod (z.rawWire v) (z.rawWire v)) I)
 exact (f.app ((z.qQF v).map a)).app
  (legal_auto (((z.I0 v).pick 0).prod ((z.I0 v).pick 0)) I)
lemma legal_pin:Legal (z.pin v):=by
 unfold pin
 apply legal_fun
 intro I x a
 have f:=((@Zone.legal_image (z.raw v).G (z.input v).sig (z.gauge v).C I).app
  (legal_auto (Knobs.prod (z.rawWire v) (z.rawWire v)) I)).app (legal_auto (z.rawWire v) I)
 exact (f.app ((z.qPL v).map a)).app (legal_auto (Knobs.fst ..) I)
end Playhouse
end OAI.NumberTheory.EllipticRank.Casting
end
end
noncomputable section
section
open OAI.NumberTheory.RankCircuits.NSA.Pin21
open OAI.NumberTheory.RankCircuits.Growth
open OAI.NumberTheory.RankCircuits.Tropic
open OAI.NumberTheory.RankCircuits.Tropic.Steps
namespace OAI.NumberTheory.RankCircuits.XTR.Player
open NSA Growth ScaleSeq HX Lab
variable {G:Scale} [Deep G] {κ:HX.Sig G} {C:HX G κ} {E:Lab C}
variable {Ω:NSA.Obj.{0}} [HFinite Ω] [Testable Ω] [Nonempty Ω]
variable {V:C.Obj} {pos:0<V.dim}
open Gain
variable {I:NSA.Obj.{0}}
open Classical
def uM (s:HFinset I):IV I:=(by refine (im (ad (ad start I) s) _).pick ?_;exact (λρ i=>if i∈ρ.2 then 1 else 0))
lemma Yu (e:Seats I) (s):Binary (stamp e (uM s)):=by
 intro b
 rcases bank_cases e b with ⟨j,i,rfl⟩|k
 · rw [stamp_hit];simp only [show isnd (ipair j i)=i by simp]
   (refine (ask (ad (ad (ad start I) s) i) _).use ?_;rintro ⟨⟨⟨_,I⟩,s⟩,i⟩);dsimp;split <;> simp
 · exact Or.inl (stamp_miss _ _ _ k)
lemma qi8 (e:Seats I) (s):Valid (stamp e (uM s)):=by
 intro i
 rcases Yu e s i with h|h
 · rw [h,abs_zero];exact capNonneg
 · rw [h,abs_one]
   simpa using (hnatCast_le (α:=ℤ)).mpr (hnat_lt.mp (QN_pos 503600000))
def shelf (e:Seats I) (s:HFinset I):Reads:=marks live (stamp e (uM s)) N
lemma zxJ (e:Seats I) (s j i) :
  ipair live (e (ipair j i))∈shelf e s↔i∈s:=by
 have ok (b:Bank):hval b<N:=by
  refine (ask (ad (ad start (QN 506000000)) b) _).use ?_
  rintro ⟨⟨_,n⟩,i⟩;exact i.isLt
 simp [shelf,qUG,ok]
 refine (ask (ad (ad (ad start I) s) i) _).use ?_;rintro ⟨⟨⟨_,I⟩,s⟩,i⟩;simp
lemma qi7 (e:Seats I) (s b f i) :
   sign plus*((jump f).val*stamp e (quant (indicator s (sign b))) i) =
     sign b*((launch f).val*stamp e (uM s) i):=by
 rcases bank_cases e i with ⟨j,k,rfl⟩|h
 · classical
   simp only [sign_plus,one_mul,stamp_hit]
   rw [show isnd (ipair j k)=k by simp,quant_apply,
     show indicator s (sign b) k=if k∈s then sign b else 0 by
      generalize sign b=x
      split <;> rename_i h <;> revert h <;>
       refine (ask (ad (ad (ad (ad start I) s) x) k) _).use ?_
      · rintro ⟨⟨⟨⟨_,I⟩,s⟩,x⟩,k⟩ h;exact if_pos h
      · rintro ⟨⟨⟨⟨_,I⟩,s⟩,x⟩,k⟩ h;exact if_neg h,
     show uM s k=if k∈s then 1 else 0 by
      split <;> rename_i h <;> revert h <;>
       refine (ask (ad (ad (ad start I) s) k) _).use ?_
      · rintro ⟨⟨⟨_,I⟩,s⟩,k⟩ h;exact if_pos h
      · rintro ⟨⟨⟨_,I⟩,s⟩,k⟩ h;exact if_neg h]
   split
   · have d:(δz:(fixed ℝ))=δ:=by rw [δz,hintCast_hnatCast,QN_cast]
     rcases signs b with rfl|rfl <;>
      simp [xU,d,J5.ne']
   · simp
 · rw [stamp_miss _ _ _ h,stamp_miss _ _ _ h];simp
namespace Deck
lemma Late.qJB {d:Deck E} {f} (l:d.Late f) (e:Seats I) (s b) :
  (OAI.NumberTheory.RankCircuits.XTR.Lab.Ray.Near (aim G) (d.field e f (indicator s (sign b))) ((launch f).on (d.Y (shelf e s) b))):=by
 have eq:=l.plays.qR1 (stamp_valid e _) (qi8 e s) (qi7 e s b f)
 refine (((l.plays.field _ _ _).trans eq).mono (ND G)).trans ?_
 rw [qR4,Ray.Near,Gain.d2,shelf]
 have tiny:=(l.melt.eq live _ b (Yu e s)).mono
  ((NR G).expand (N4 G (by decide:505000000<=506000000)))
 exact Much.tiny_by tiny ((aimRes G (FU f).2.2).powOne _)
variable {d:Deck (room Ω pos)} {f:Fuel}
lemma Late.keeps (l:d.Late f) (e:Seats I) (g:HPerm Ω) (s b)
  (h:(OAI.NumberTheory.RankCircuits.XTR.Lab.Ray.Near (peak G) ((d.base (shelf e s) b).pull g) (d.base (shelf e s) b))) :
  (OAI.NumberTheory.RankCircuits.XTR.Lab.Ray.Near (aim G) ((d.field e f (indicator s (sign b))).pull g) (d.field e f (indicator s (sign b)))):=by
 have eq:=l.qJB e s b
 refine (eq.pull g).trans (Ray.Near.trans ?_ eq.symm)
 rw [Y,Gain.pull,Gain.pull]
 exact ((launch f).near (cool.near h)).mono (ND G)
lemma Late.rotates (l:d.Late f) (e:Seats I) (p:HPerm I) (g:HPerm Ω)
  (x:∀ i,d.Spot g (ipair live (bankSpin e p i)) (ipair live i)) (v:Temp I) :
  (OAI.NumberTheory.RankCircuits.XTR.Lab.Ray.Near (peak G) ((d.field e f (spin p v)).pull g) (d.field e f v)):=by
 refine ((l.plays.field _ _ _).pull g).trans (Ray.Near.trans ?_ (l.plays.field _ _ _).symm)
 rw [line,line,Gain.pull]
 apply Gain.near
 apply l.plays.spin _ _ _ _ _ (bankSpin e p) x
 simp [stamp_moves]
def Rest (d:Deck (room Ω pos)) (g:HPerm Ω) :=
 ∀ i,d.Spot g (ipair spare i) (ipair spare i)
structure Accent [HFinite I] (d:Deck (room Ω pos)) (e:Seats I) (menu:Menu I)
  (act:HPerm (Packet I)->HPerm Ω):Prop where
 rotate (p:HPerm I) (i) :
  d.Spot (act (sew p)) (ipair live (bankSpin e p i)) (ipair live i)
 plus (p) (in_menu:p∈menu) (s) (k:Preserves p s) :
  (OAI.NumberTheory.RankCircuits.XTR.Lab.Ray.Near (peak G) ((d.base (shelf e s) plus).pull (act p)) (d.base (shelf e s) plus))
 minus (p) (in_menu:p∈menu) (s) (k:Preserves p (oppSet s)) :
  (OAI.NumberTheory.RankCircuits.XTR.Lab.Ray.Near (peak G) ((d.base (shelf e s) minus).pull (act p)) (d.base (shelf e s) minus))
 rotate_rest (p:HPerm I):d.Rest (act (sew p))
 menu_rest (p) (in_menu:p∈menu):d.Rest (act p)
end Deck
end OAI.NumberTheory.RankCircuits.XTR.Player
end
section
open OAI.NumberTheory.RankCircuits.NSA.Pin21
namespace OAI.NumberTheory.RankCircuits.XTR.Player
open NSA Growth ScaleSeq HX Lab
variable {G:Scale} [Deep G] {κ:HX.Sig G} {C:HX G κ} {E:Lab C}
variable {Ω:NSA.Obj.{0}} [HFinite Ω] [Testable Ω] [Nonempty Ω]
variable {V:C.Obj} {pos:0<V.dim}
variable {H:Scale} [Deep H] {μ:HX.Sig H} {B:HX H μ} {D:Lab B}
variable {Ω':NSA.Obj.{0}} [HFinite Ω'] [Testable Ω'] [Nonempty Ω']
variable {W:B.Obj} {pos':0<W.dim}
def active:Patch Bank Pairing :=
 (by refine (im (ad start (QN 506000000)) _).pick ?_
     exact (λρ=>{ toFun:=λi=>(false,i),inj':=λ _ _ e=>congrArg Prod.snd e }))
def engage (p:HPerm Bank):HPerm Pairing:=raise active p
lemma qxB (p i):engage p (ipair live i)=ipair live (p i):=by
 have k (j):ipair live j=active j:=by (refine (ask (ad (ad start (QN 506000000)) j) _).use ?_;rintro ⟨⟨_,cap0⟩,j⟩);rfl
 rw [k,k,engage,raise_hit]
lemma qxC (p i):engage p (ipair spare i)=ipair spare i :=
 raise_miss p (by (refine (ask (ad (ad start (QN 506000000)) i) _).use ?_;rintro ⟨⟨_,cap0⟩,i⟩);simp;intro x h;exact Bool.noConfusion (congrArg Prod.fst h))
namespace Deck
variable {d:Deck (room Ω pos)} {e:Deck (room Ω' pos')}
def Shadow (d:Deck (room Ω pos)) (e:Deck (room Ω' pos'))
  (a:HPerm Ω) (b:HPerm Ω') :=
 ∀ r r' s,(OAI.NumberTheory.RankCircuits.XTR.Lab.Ray.Near (peak G) ((d.base r s).pull a) (d.base r' s)) →
  (OAI.NumberTheory.RankCircuits.XTR.Lab.Ray.Near (peak H) ((e.base r s).pull b) (e.base r' s))
lemma Shadow.spot {a b} (h:d.Shadow e a b) {u v}
  (x:d.Spot a u v):e.Spot b u v :=
 λs=>h _ _ _ (x s)
lemma Even.send (ev:d.Even) (sh:∀ a, ∃ b,d.Shadow e a b):e.Even:=by
 intro p
 obtain ⟨a,x⟩:=ev p
 obtain ⟨b,h⟩:=sh a
 exact ⟨b,λu=>h.spot (x u)⟩
lemma Even.release (ev:d.Even) (sh:∀ a,d.Rest a -> ∃ b,d.Shadow e a b) :
  e.Free:=by
 intro p
 obtain ⟨a,x⟩:=ev (engage p)
 have r:d.Rest a:=by intro i;simpa [qxC] using x (ipair spare i)
 obtain ⟨b,h⟩:=sh a r
 refine ⟨b,λi=>h.spot ?_⟩
 simpa [qxB] using x (ipair live i)
lemma Accent.send {I:NSA.Obj.{0}} [HFinite I] {m:Menu I} {k} {a b}
  (ac:d.Accent k m a)
  (sh:∀ p,d.Rest (a p)->d.Shadow e (a p) (b p)) :
  e.Accent k m b where
 rotate p i:=(sh _ (ac.rotate_rest p)).spot (ac.rotate p i)
 plus p h s k:=sh _ (ac.menu_rest p h) _ _ _ (ac.plus p h s k)
 minus p h s k:=sh _ (ac.menu_rest p h) _ _ _ (ac.minus p h s k)
 rotate_rest p i:=(sh _ (ac.rotate_rest p)).spot (ac.rotate_rest p i)
 menu_rest p h i:=(sh _ (ac.menu_rest p h)).spot (ac.menu_rest p h i)
lemma Rest.raw {a} (r:d.Rest a) (p:d.Plays) :
  (OAI.NumberTheory.RankCircuits.XTR.Lab.Ray.Near (peak G) ((d.raw plus).pull a) (d.raw plus)) :=
 p.hold _ _ _ le_rfl (λi _=>r i)
end Deck
end OAI.NumberTheory.RankCircuits.XTR.Player
end
section
open OAI.NumberTheory.RankCircuits.NSA
open Pin21
namespace OAI.NumberTheory.RankCircuits.XTR.Player
open NSA Growth ScaleSeq HX Lab
variable {G:Scale} [Deep G] {κ:HX.Sig G} {C:HX G κ} {E:Lab C}
variable {Ω:NSA.Obj.{0}} [HFinite Ω] [Testable Ω] [Nonempty Ω]
variable {V:C.Obj} {pos:0<V.dim}
variable {I:NSA.Obj.{0}} [HFinite I]
structure Sampling (act:HPerm (Packet I)->HPerm Ω) where
 roll:Lane I lanes->Ω
 legal:Legal roll
 mean {H:Scale} (t:Ω->H.R) (l:Legal t) :
  ravg (λx=>t (roll x))=ravg t
 follows (g x):roll (relay g x)=act g (roll x)
variable {act:HPerm (Packet I)->HPerm Ω}
omit [Deep G] in
lemma Sampling.score (r:Sampling act) (X Y:(room Ω pos).Ray) (a) :
  (ravg (λx=>(X (r.roll x)).tail (Y (r.roll x)) a ^2))/V.dim =
   X.tail2 Y a:=by
 unfold Ray.tail2 Lab.mean;rw [room_mass]
 rw [r.mean (λw=>(X w).tail (Y w) a ^2) (legal_fun λQ _ hw =>
  (Scale.legal_pow 2).map ((((HX.Obj.Flag.legal_tail.map (legal_auto V Q)).app
   (X.legal.map hw)).app (Y.legal.map hw)).app (legal_auto a Q)))]
lemma Sampling.d (r:Sampling act) (g) (X Y:(room Ω pos).Ray)
  (e:(OAI.NumberTheory.RankCircuits.XTR.Lab.Ray.Near (aim G) (X.pull (act g)) Y)) :
  accuracy.Tiny (ravg (λx=>(X (r.roll (relay g x))).d (Y (r.roll x)) ^2)/V.dim).val:=by
 have eq:ravg (λx=>(X (r.roll (relay g x))).d (Y (r.roll x)) ^2)/V.dim =
   (X.pull (act g)).d2 Y:=by
  unfold Ray.d2 Lab.mean;rw [room_mass]
  conv_rhs=>rw [← r.mean _ (legal_fun λQ _ hw =>
   (Scale.legal_pow 2).map (((HX.Obj.Flag.legal_d.map (legal_auto V Q)).app
    ((X.pull (act g)).legal.map hw)).app (Y.legal.map hw)))]
  congr 2
  funext x;rw [r.follows];rfl
 rw [eq]
 exact (show Much (aim G).val ((X.pull (act g)).d2 Y).val 1 from e).shrink (aimBridge G).1
def Show (P:Recipient C) (menu:Menu I) :=
 ∃ (V:C.Obj) (ok:V.Sub->Prop) (cert:Cert V accuracy certRadius lanes menu),
  P V ok/\0<V.dim /\ ∀ v l t,ok ((cert.flag v l).cut t)
namespace Deck
lemma output {P:Recipient C} {menu:Menu I} {e:Seats I}
   {d:Deck (room Ω pos)} {f:Fuel} {ok:V.Sub->Prop}
   (l:d.Late f) (free:d.Free) (box:d.Box maxRad)
   (want:P V ok) (safe:d.Safe (λ _=>ok))
   (h:Seating e) (ac:d.Accent e menu act) (r:Sampling act) :
   Show P menu:=by
 refine ⟨V,ok,?_,want,pos,?_⟩
 · exact {
    flag:=λv x=>d.field e f v (r.roll x)
    legal:=legal_fun λ _ _ hv=>plot_fun λQ u _ hx =>
     (Ray.legal_val.map ((d.qOU e f).map (hv.reindex u))).app (r.legal.map hx)
    zero x:=by rw [field,ite_eq_left rfl];rfl
    box _ _:=box.field ..
    law:=by
     intro v w a mv mw ma
     rw [r.score]
     exact l.field free h mv mw ma
    cov:=λ _ g=>r.d (sew g) _ _
     ((l.rotates e g _ (ac.rotate g) _).mono (ND G))
    keep_pos:=λs g m k=>r.d g _ _
     (by simpa only [sign_plus] using l.keeps e (act g) s plus (ac.plus g m s k))
    keep_neg:=λs g m k=>r.d g _ _
     (by simpa only [sign_minus] using l.keeps e (act g) s minus (ac.minus g m s k))
   }
 · intro v x t;exact safe.field e f v _ t
end Deck
end OAI.NumberTheory.RankCircuits.XTR.Player
end
namespace OAI.NumberTheory.RankCircuits.XTR.Vertical
open NSA Growth HX HX.Obj
variable {G H:Scale} {κ:HX.Sig G} {C:HX G κ} {κ₂:HX.Sig H} {E:HX H κ₂}
variable {V:E.Obj} {O:C.Obj} (v:Vertical ledgerD V O)
open ScaleSeq
namespace Plateau
variable {v} {tokens:V.Sector->Prop} (p:Plateau v tokens)
def s:=(p.h,p.l)
def F:=v.flow p.h p.l
lemma zh:p.zone p.h:=p.moveH (.mono .read (by decide))
lemma zl:p.zone p.l:=p.moveL (.mono .read (by decide))
lemma th:v.Tight p.h:=p.tight p.zh
lemma tl:v.Tight p.l:=p.tight p.zl
lemma width:1/2<=v.mass p.h - v.mass p.l:=by
 have a:=p.cheapH
 have b:=p.cheapL
 unfold high at a;unfold low at b
 linarith only [a,b,p.nn p.zh,p.nn p.zl]
lemma XN:1/2<=p.F :=
 p.width.trans (v.flow_ge p.th p.tl)
structure Near (d:ℕ) (x:V.Sector×V.Sector):Prop where
 fst:Move tokens p.h d x.1
 snd:Move tokens p.l d x.2
lemma idle (d):p.Near d p.s :=
 ⟨.mono .read (Nat.zero_le d), .mono .read (Nat.zero_le d)⟩
variable {p} {x y:V.Sector×V.Sector} {d e:ℕ}
lemma Near.mono (a:p.Near d x) (k:d<=e):p.Near e x :=
 ⟨a.fst.mono k,a.snd.mono k⟩
lemma Near.inf (a:p.Near d x) (b:p.Near d y):p.Near (d+1) (x⊓y) :=
 ⟨a.fst.inf b.fst,a.snd.inf b.snd⟩
lemma Near.sup (a:p.Near d x) (b:p.Near d y):p.Near (d+1) (x⊔y) :=
 ⟨a.fst.sup b.fst,a.snd.sup b.snd⟩
lemma Near.mix (a:p.Near d x) (b:p.Near d y):p.Near d (x.1,y.2) :=
 ⟨a.fst,b.snd⟩
lemma Near.R (a:p.Near d x) (k:d<=5:=by decide):p.Near 5 x:=a.mono k
lemma Near.z₁ (a:p.Near 5 x):p.zone x.1:=p.moveH a.fst
lemma Near.z₂ (a:p.Near 5 x):p.zone x.2:=p.moveL a.snd
lemma Near.t₁ (a:p.Near 5 x):v.Tight x.1:=p.tight a.z₁
lemma Near.t₂ (a:p.Near 5 x):v.Tight x.2:=p.tight a.z₂
variable (p)
structure Label (d:ℕ) (a:V.Sector):Prop where
 diag:p.Near d (a,a)
 zero:p.charge a=0
 tight:v.Tight a
variable {a b:V.Sector}
lemma label (d) (h:tokens a):p.Label d a:=by
 have w:p.Near 0 (a,a):=⟨.token h,.token h⟩
 exact ⟨w.mono (Nat.zero_le d),p.free h,w.R.t₁⟩
variable {p}
lemma Label.inf (u:p.Label d a) (w:p.Label d b) (k:d<5:=by decide) :
    p.Label (d+1) (a⊓b):=by
  have m:=u.diag.inf w.diag
  have i:p.zone (a⊓b):=(m.R k).z₁
  have j:p.zone (a⊔b):=((u.diag.sup w.diag).R k).z₁
  refine ⟨m,le_antisymm ?_ (p.nn i),p.tight i⟩
  have h:=p.submod (a:=a) (b:=b)
    (u.diag.R k.le).z₁ (w.diag.R k.le).z₁ i j
  linarith only [h,u.zero,w.zero,p.nn j]
end Plateau
end OAI.NumberTheory.RankCircuits.XTR.Vertical
section
open OAI.NumberTheory.RankCircuits.NSA
open Pin21
namespace OAI.NumberTheory.RankCircuits.XTR.Vertical
open NSA Growth HX HX.Obj
variable {G H:Scale} {κ:HX.Sig G} {C:HX G κ} {κ₂:HX.Sig H} {E:HX H κ₂}
variable {V:E.Obj} {O:C.Obj} (v:Vertical ledgerD V O)
open ScaleSeq
private lemma identify {p q b c w:G.R} (coarse:ledgerD<=G)
  (hp:0<=p/\p<=2) (hq:0<=q/\q<=2) (hb:0<=b) (hc:0<=c)
  (hw:0<=w)
  (score:w+tariff p+tariff q+b+c<fineRate G/10000) :
  p<=1/1000/\q<=1/1000/\b<fineRate G/\c<fineRate G:=by
 have k:=lt_of_lt_of_le zero_lt_one (costly coarse)
 have:=zGu coarse hp.1 hp.2
 have:=zGu coarse hq.1 hq.2
 have:=mul_nonneg k.le hp.1
 have:=mul_nonneg k.le hq.1
 rw [← mul_le_mul_iff_right₀ k (b:=p),← mul_le_mul_iff_right₀ k (b:=q)]
 constructor; · linarith
 constructor; · linarith
 constructor <;> linarith
variable {J:NSA.Obj.{0}} {tile:J->V.Sector}
lemma zfZ [shelf.Small J] (idc:V.IDC iterCap)
   (gap:G<H) (live:¬ ledgerD.Tiny O.dim.val) (leg:Legal tile)
   (tight:∀ j,v.Tight (tile j))
   (north:v.north∈Set.range tile) (south:v.south∈Set.range tile) :
   Nonempty (Plateau v (· ∈ Set.range tile)):=by
 obtain ⟨t,et⟩:=north
 obtain ⟨s,es⟩:=south
 have:Nonempty J:=⟨t⟩
 have:=Scale.Small.testable shelf J
 obtain ⟨f⟩:=v.forest idc leg (λj=>bound_tight (tight j))
 obtain ⟨g⟩:=guard f gap leg tight
 obtain ⟨μ,lm,bm,em⟩:=g.mass_est
 obtain ⟨n,n0,en⟩:=f.root t
 obtain ⟨d,d0,ed⟩:=f.root s
 let z i:=g.charge (f.y i)
 have lz:Legal z:=g.leg
 let p i:=z i+(1 - μ i)
 let q i:=z i+μ i
 let w (r:(ProdObj f.I f.I)):=v.flow (f.y (ifst r)) (f.y (isnd r))
 have lw:Legal w:=v.flow_leg (by exact λI=>plot_fun λJ_1 r x a=>Plot.app (f.leg J_1) (Transfer.Prog.plot_read _ _ _ (Transfer.Prog.plot_push _ _ (legal_auto (Transfer.Prog.push ((_:PUnit.{1})×Type) (λρ=>Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (λρ=>Type) (GermKit.U.standard Type) Transfer.Prog.empty f.I) f.I) J_1) ‹Plot x›))) (by exact λI=>plot_fun λJ_1 r x a=>Plot.app (f.leg J_1) (Transfer.Prog.plot_read _ _ _ (Transfer.Prog.plot_push _ _ (legal_auto (Transfer.Prog.push ((_:PUnit.{1})×Type) (λρ=>Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (λρ=>Type) (GermKit.U.standard Type) Transfer.Prog.empty f.I) f.I) J_1) ‹Plot x›))) (λ _=>f.safe _) (λ _=>f.safe _)
 let score i j:=load (w (ipair i j))+tariff (p i)+tariff (q j)+f.bill i+f.bill j
 have:Nonempty ((ProdObj f.I f.I)):=⟨ipair n d⟩
 obtain ⟨i,j,min⟩:∃ i j, ∀ a b,score i j <= score a b:=by
   obtain ⟨r,hr⟩:=Legal.exists_min (f:=λr:(ProdObj f.I f.I) =>
    score (ifst r) (isnd r)) (by
     refine legal_fun λT _ h => ?_
     have a:=legal_ifst.map h
     have b:=legal_isnd.map h
     have pp:=(Scale.legal_add.map (lz.map a)).app
      ((Scale.legal_sub.map (legal_auto (1:G.R) T)).app (lm.map a))
     have qq:=(Scale.legal_add.map (lz.map b)).app (lm.map b)
     have u:=legal_load.map (lw.map ((legal_ipair.map a).app b))
     have y:=(Scale.legal_add.map u).app (qQz.map pp)
     have z:=(Scale.legal_add.map y).app (qQz.map qq)
     exact (Scale.legal_add.map ((Scale.legal_add.map z).app (f.qiM.map a))).app (f.qiM.map b))
   exact ⟨ifst r,isnd r,λa b=>by simpa using hr (ipair a b)⟩
 have root:score n d<fineRate G/10000:=by
   have zn:g.charge (f.y n)=0:=by rw [en,g.root]
   have zd:g.charge (f.y d)=0:=by rw [ed,g.root]
   have pn:p n=0:=by
    dsimp [p,z]
    rw [zn,em _ (by rw [zn];norm_num),en,et,mass_north _ (dim_pos live)]
    ring
   have qd:q d=0:=by
    dsimp [q,z]
    rw [zd,em _ (by rw [zd];norm_num),ed,es,mass_south]
    ring
   have bn:f.bill n=0:=by rw [Forest.bill,n0];push_cast;simp
   have bd:f.bill d=0:=by rw [Forest.bill,d0];push_cast;simp
   simpa [score,w,en,ed,et,es,pn,qd,tariff,bn,bd] using load_small v.coarse (v.flow_bound live)
 have zu r:0<=z r/\z r<=1:=⟨g.nn (Set.mem_range_self _),g.peak _⟩
 obtain ⟨cp,cq,bi,bj⟩:=identify v.coarse
   (p:=p i) (by unfold p;constructor <;> linarith only [bm i,zu i])
   (q:=q j) (by unfold q;constructor <;> linarith only [bm j,zu j])
   (f.bill_nn i) (f.bill_nn j) (load_nn _) ((min n d).trans_lt root)
 have zi:z i<=1/1000:=by unfold p at cp;linarith only [cp,bm i]
 have zj:z j<=1/1000:=by unfold q at cq;linarith only [cq,bm j]
 have si:=f.early bi
 have sj:=f.early bj
 have ci:=zi.trans (show (1:G.R)/1000<=1/4 by norm_num)
 have cj:=zj.trans (show (1:G.R)/1000<=1/4 by norm_num)
 refine ⟨⟨live,f.y i,f.y j,g.charge,g.warm,
   λm=>g.move si zi m,λm=>g.move sj zj m,
   λh=>g.zMY h,λh=>g.nn h.1,?_,?_,?_,
   λa b c d=>g.zMR a b c d,?_⟩⟩
 · rw [high,← em _ ci];exact cp
 · rw [low,← em _ cj];exact cq
 · rintro _ ⟨r,rfl⟩
   exact g.root _
 have bridge {a b} (ca:z a<=1/4) (cb:z b<=1/4) :
    score a b=v.cost g.charge (f.y a) (f.y b)+f.bill a+f.bill b:=by
   simp [score,w,p,q,z,cost,high,low,em _ ca,em _ cb]
 intro a b ma mb
 obtain ⟨u,tu,rfl⟩:=f.step i si a ma
 obtain ⟨r,tr,rfl⟩:=f.step j sj b mb
 have h:=min u r
 rw [bridge ci cj,bridge (g.move si zi ma).2 (g.move sj zj mb).2,
   f.qiN tu,f.qiN tr] at h
 linarith only [h]
end OAI.NumberTheory.RankCircuits.XTR.Vertical
end
namespace OAI.NumberTheory.RankCircuits.XTR.Vertical
open NSA Growth HX HX.Obj
variable {G H:Scale} {κ:HX.Sig G} {C:HX G κ} {κ₂:HX.Sig H} {E:HX H κ₂}
variable {V:E.Obj} {O:C.Obj} (v:Vertical ledgerD V O)
open ScaleSeq
namespace Plateau
variable {v} {tokens:V.Sector->Prop} (p:Plateau v tokens)
def P:=v.high p.charge
def D3:=v.low p.charge
def slope (x:G.R):=fineRate G*(5 - 2*x)
def A:=slope (p.P p.h)
def B:=slope (p.D3 p.l)
include p in theorem cost_pos:0<fineRate G:=lt_of_lt_of_le zero_lt_one (costly v.coarse)
include p in
lemma zzZ {x:G.R} (nn:0<=x) (le:x<=1/1000) :
   0 <= slope x/\slope x<=5*fineRate G:=by
 unfold slope
 rw [mul_comm 5]
 exact ⟨mul_nonneg p.cost_pos.le (by linarith),
   mul_le_mul_of_nonneg_left (by linarith) p.cost_pos.le⟩
lemma Ar:0<=p.A/\p.A<=5*fineRate G :=
 p.zzZ (add_nonneg (p.nn p.zh) (sub_nonneg.mpr (mass_le ..))) p.cheapH
lemma Br:0<=p.B/\p.B<=5*fineRate G :=
 p.zzZ (add_nonneg (p.nn p.zl) (mass_nn ..)) p.cheapL
def volume (x:V.Sector×V.Sector):=v.flow x.1 x.2/(1+p.F)
def energy (x:V.Sector×V.Sector) :=
 p.volume x+p.A*p.P x.1+p.B*p.D3 x.2
lemma zMu {x} (u:p.Near 5 x):0<=p.volume x:=by
 exact div_nonneg (v.flow_nn (bound_tight u.t₁) (bound_tight u.t₂)) (by linarith [p.XN])
include p in
lemma strong (x y:G.R) :
  tariff y - tariff x+(y-x)^2 <= slope x*y - slope x*x:=by
 unfold tariff slope
 linear_combination (y-x)^2*costly v.coarse
def excess (x:V.Sector×V.Sector) :=
 (p.P x.1 - p.P p.h)^2+(p.D3 x.2 - p.D3 p.l)^2
lemma qyX (x):0<=p.excess x:=by unfold excess;positivity
lemma tangent {x} (u:p.Near 5 x) :
  p.energy p.s+p.excess x<=p.energy x+2*rent G:=by
 have c:=p.stable u.fst u.snd
 have n:0<=v.flow p.h p.l:=(by norm_num:(0:G.R)<=1/2).trans p.XN
 have w:=load_tangent n (v.flow_nn (bound_tight u.t₁) (bound_tight u.t₂))
 rw [sub_div] at w
 have a:=p.strong (v.high p.charge p.h) (v.high p.charge x.1)
 have b:=p.strong (v.low p.charge p.l) (v.low p.charge x.2)
 unfold cost at c
 dsimp only [s,energy,volume,F,excess,A,B,P,D3]
 linarith only [c,w,a,b]
lemma zF4 {x} (u:p.Near 5 x) :
  p.energy p.s<=p.energy x+2*rent G :=
 (le_add_of_nonneg_right (p.qyX _)).trans (p.tangent u)
lemma diagonal {a d} (u:p.Label d a) :
  p.energy (a,a)=p.A*(1 - v.mass a)+p.B*v.mass a:=by
 simp [energy,P,D3,volume,high,low,u.zero]
lemma quY {x a} (u:p.Near 5 x) (t:v.Tight a) (le:x.1<=a) :
  p.A*(1 - v.mass a)<=p.energy x:=by
 have h:1 - v.mass a<=p.P x.1 :=
  (sub_le_sub_left (v.mass_mono u.t₁ t le) 1).trans (le_add_of_nonneg_left (p.nn u.z₁))
 have n:0<=p.D3 x.2:=add_nonneg (p.nn u.z₂) (mass_nn ..)
 unfold energy
 linarith only [mul_le_mul_of_nonneg_left h p.Ar.1,p.zMu u,mul_nonneg p.Br.1 n]
lemma quZ {x a} (u:p.Near 5 x) (t:v.Tight a) (le:a<=x.2) :
  p.B*v.mass a<=p.energy x:=by
 have h:v.mass a<=p.D3 x.2 :=
  (v.mass_mono t u.t₂ le).trans (le_add_of_nonneg_left (p.nn u.z₂))
 have n:0<=p.P x.1:=add_nonneg (p.nn u.z₁) (sub_nonneg.mpr (mass_le ..))
 unfold energy
 linarith only [mul_le_mul_of_nonneg_left h p.Br.1,p.zMu u,mul_nonneg p.Ar.1 n]
lemma Gk {a b} (x:p.zone a) (y:p.zone b)
  (i:p.zone (a⊓b)) (j:p.zone (a⊔b)) :
  p.P (a⊓b)+p.P (a⊔b)<=p.P a+p.P b ∧
  p.D3 (a⊓b)+p.D3 (a⊔b)<=p.D3 a+p.D3 b:=by
 unfold P D3 high low
 constructor <;> linarith only [p.submod x y i j,v.mass_balance (p.tight x) (p.tight y)]
lemma comp {d x y} (u:p.Near d x) (w:p.Near d y) (k:d<5:=by decide) :
    p.energy (x⊓y)+p.energy (x⊔y)<=p.energy x+p.energy y:=by
  have i:=(u.inf w).R k
  have j:=(u.sup w).R k
  have a:=u.R k.le;have b:=w.R k.le
  have h:=(p.Gk a.z₁ b.z₁ i.z₁ j.z₁).1
  have l:=(p.Gk a.z₂ b.z₂ i.z₂ j.z₂).2
  have t:p.volume (x⊓y)+p.volume (x⊔y)<=p.volume x+p.volume y:=by
    unfold volume;rw [←add_div, <-add_div]
    exact div_le_div_of_nonneg_right (v.flow_submod a.t₁ a.t₂ b.t₁ b.t₂) (by linarith [p.XN])
  simp only [energy,Prod.fst_inf,Prod.fst_sup,Prod.snd_inf,Prod.snd_sup]
  linear_combination t+mul_le_mul_of_nonneg_left h p.Ar.1+mul_le_mul_of_nonneg_left l p.Br.1
end Plateau
end OAI.NumberTheory.RankCircuits.XTR.Vertical
section
open OAI.NumberTheory.RankCircuits.NSA
open Pin21
namespace OAI.NumberTheory.RankCircuits.XTR.Vertical
open NSA Growth HX HX.Obj
variable {G H:Scale} {κ:HX.Sig G} {C:HX G κ} {κ₂:HX.Sig H} {E:HX H κ₂}
variable {V:E.Obj} {O:C.Obj} (v:Vertical ledgerD V O)
open ScaleSeq
namespace Plateau
variable {v} {tokens:V.Sector->Prop} (p:Plateau v tokens)
def window:v.Window where
 L:=p.l
 H:=p.h⊔p.l
 tight_L:=p.tl
 tight_H:=v.tight_sup p.th p.tl
 ord:=le_sup_right
 large:=by
  have r:=v.mass_mono p.th (v.tight_sup p.th p.tl) le_sup_left
  have b:1/2<=v.mass (p.h⊔p.l) - v.mass p.l :=
   p.width.trans (sub_le_sub_right r _)
  rw [mass,mass,←sub_div,le_div_iff₀ (dim_pos p.live)] at b
  intro k
  apply p.live
  refine zIG (x:=O.dim) (y:=2*((v.pass (p.h⊔p.l)).dim - (v.pass p.l).dim)) ?_
   O.dim_nonneg (by linarith only [b])
  rw [mul_comm,Scale.R.val_mul]
  exact k.mul_mod (Grow.twoBound _)
def sector:=p.l.through (p.h⊔p.l)
abbrev space:=p.sector.obj
lemma peak:p.sector.hi=p.h.lo⊔p.l.hi:=by
 change (p.h.lo⊔p.l.lo)⊔p.l.hi=_
 rw [sup_assoc,sup_eq_right.mpr p.l.le]
lemma room:p.space.dim=p.h.lo.leak p.l.hi:=by
 change p.sector.obj.dim=_
 rw [Sector.dim_obj,p.peak,Sub.leak_eq];rfl
def image (x:V.Sector):p.space.Sub:=p.sector.down (p.h⊓x).lo
lemma legal_image:Legal p.image:=by unfold image;exact λI=>plot_fun λJ r x a=>Plot.app (Plot.app (Plot.app (Sector.legal_down J) (legal_auto V J)) (legal_auto (sector p) J)) (Plot.app (Plot.app (Sector.legal_lo J) (legal_auto V J)) (Plot.app (Plot.app (Plot.app (Sector.legal_inf J) (legal_auto V J)) (legal_auto p.h J)) ‹Plot x›))
lemma image_mono:Monotone p.image:=λ _ _ h =>
 p.sector.down_mono (inf_le_inf le_rfl h.1)
lemma read (x):p.sector.up (p.image x)=(p.h⊓x).lo⊔p.l.hi:=by
 have h:(p.h⊓x).lo<=p.sector.hi:=by
  rw [p.peak];exact inf_le_left.trans le_sup_left
 rw [image,Sector.up_down,inf_eq_left.mpr h]
 rfl
lemma qJd {x} (t:v.Tight x):p.window.Live (p.image x):=by
 refine ⟨(p.h⊓x)⊔p.l,v.tight_sup (v.tight_inf p.th t) p.tl,
  le_sup_right,sup_le_sup inf_le_left le_rfl,?_⟩
 change ((p.h⊓x).lo⊔p.l.lo)⊔p.l.hi=p.sector.up _
 rw [p.read,sup_assoc,sup_eq_right.mpr p.l.le]
@[simp] theorem qJi:p.image v.south = ⊥ := by
 apply p.sector.up_injective
 rw [p.read,inf_eq_right.mpr p.th.1]
 exact sup_eq_right.mpr (p.tl.1.1.trans p.l.le)
@[simp] theorem qJf:p.image v.north = ⊤ := by
 apply p.sector.up_injective
 rw [p.read,inf_eq_left.mpr p.th.2.1]
 exact p.peak.symm
lemma leaf (x):p.sector.up (p.image x)<=(p.l⊔x).hi:=by
 rw [p.read,Sector.hi_sup]
 exact sup_le (inf_le_right.trans (x.le.trans le_sup_right)) le_sup_left
lemma zee (y:p.space.Sub) {k:V.Sector}
  (g:p.sector.up y<=k.hi) :
  y.dim+p.h.lo.leak k.hi<=p.space.dim:=by
 have a:p.h.lo<=p.sector.hi:=by rw [p.peak];exact le_sup_left
 have b:=(Sub.leak_anti_right p.h.lo g).trans (Sub.leak_mono_left a _)
 have e:=p.sector.leak_up ⊤ y
 rw [Sector.up_top] at e
 rw [e,Sub.leak_eq ⊤,top_sup_eq,Sub.dim_top] at b
 exact (le_sub_iff_add_le'.mp b)
lemma zed (y:p.space.Sub) {u:V.Sector}
  (g:u.lo<=p.sector.up y) :
  u.lo.leak p.l.hi<=y.dim:=by
 apply (Sub.leak_mono_left g _).trans
 have e:=p.sector.leak_up y ⊥
 rw [Sector.up_bot] at e
 change (p.sector.up y).leak p.l.hi=_ at e
 rw [e]
 exact sub_le_self _ (Sub.dim_nonneg _)
end Plateau
end OAI.NumberTheory.RankCircuits.XTR.Vertical
end
namespace OAI.NumberTheory.RankCircuits.XTR.Vertical
open NSA Growth HX HX.Obj
variable {G H:Scale} {κ:HX.Sig G} {C:HX G κ} {κ₂:HX.Sig H} {E:HX H κ₂}
variable {V:E.Obj} {O:C.Obj} (v:Vertical ledgerD V O)
open ScaleSeq
namespace Plateau
variable {v} {tokens:V.Sector->Prop} (p:Plateau v tokens)
def narrow (a:V.Sector):=p.s⊓(a,a)
def wide (a:V.Sector):=p.s⊔(a,a)
def span (a b c):=p.narrow a⊔p.narrow b⊔p.narrow c
def jam (a b):=p.wide a⊓p.wide b
def extra (a b c):=(p.wide a⊔p.wide b)⊓p.wide c
def K8 (a):=p.A*(1 - v.mass a)+p.B*v.mass a
variable {a b c:V.Sector}
variable (u:p.Label 2 a) (w:p.Label 2 b) (z:p.Label 2 c)
include u in
lemma KG:p.Near 3 (p.narrow a):=(p.idle 2).inf u.diag
include u in
lemma wide_near:p.Near 3 (p.wide a):=(p.idle 2).sup u.diag
include u in
lemma launch :
  p.energy (p.narrow a)+p.energy (p.wide a)<=p.energy p.s+p.K8 a:=by
 exact (p.comp (p.idle 2) u.diag).trans_eq (congrArg _ (p.diagonal u))
include u w
lemma Jf:p.Near 5 (p.jam a b) :=
 ((p.wide_near u).inf (p.wide_near w)).R
include z
lemma Uo:p.Near 5 (p.span a b c) :=
 ((p.KG u).sup (p.KG w)).sup ((p.KG z).mono (by decide))
lemma qzA:p.Near 5 (p.extra a b c) :=
 ((p.wide_near u).sup (p.wide_near w)).inf ((p.wide_near z).mono (by decide))
lemma qYw :
  p.energy (p.span a b c)+p.A*(1 - v.mass (a⊓b))
   + p.A*(1 - v.mass ((a⊔b)⊓c)) ≤
  p.energy (p.narrow a)+p.energy (p.narrow b)+p.energy (p.narrow c):=by
 have m:=p.KG u;have n:=p.KG w
 have r:=(p.KG z).mono (show 3<=4 by decide)
 have j:=m.sup n
 have i:=p.quY (m.inf n).R (v.tight_inf u.tight w.tight)
  (inf_le_inf inf_le_right inf_le_right)
 have k:=p.quY (j.inf r) (v.tight_inf (v.tight_sup u.tight w.tight) z.tight)
  (inf_le_inf (sup_le_sup inf_le_right inf_le_right) inf_le_right)
 unfold span
 linarith only [p.comp m n,p.comp j r,i,k]
lemma zNO :
  p.energy (p.jam a b)+p.energy (p.extra a b c)+p.B*v.mass (a⊔b⊔c) ≤
  p.energy (p.wide a)+p.energy (p.wide b)+p.energy (p.wide c):=by
 have m:=p.wide_near u;have n:=p.wide_near w
 have r:=(p.wide_near z).mono (show 3<=4 by decide)
 have j:=m.sup n
 have k:=p.quZ (j.sup r) (v.tight_sup (v.tight_sup u.tight w.tight) z.tight)
  (sup_le_sup (sup_le_sup le_sup_right le_sup_right) le_sup_right)
 unfold jam extra
 linarith only [p.comp m n,p.comp j r,k]
omit u w z in
private lemma rebate (ta:v.Tight a) (tb:v.Tight b) :
  p.K8 (a⊓b)+p.K8 (a⊔b)=p.K8 a+p.K8 b:=by
 unfold K8
 linear_combination (p.B - p.A)*v.mass_balance ta tb
lemma zjX :
  p.excess (p.span a b c)+p.excess (p.jam a b) ≤
   p.A*(1 - v.mass (a⊔b⊔c))
   + p.B*v.mass (a⊓b)
   + p.B*v.mass ((a⊔b)⊓c)
   + 6*rent G:=by
 have e:p.K8 (a⊓b)+p.K8 ((a⊔b)⊓c) +
   p.K8 (a⊔b⊔c)=p.K8 a+p.K8 b+p.K8 c:=by
  rw [add_assoc,p.rebate (v.tight_sup u.tight w.tight) z.tight,
   <- add_assoc,p.rebate u.tight w.tight]
 conv_lhs at e=>unfold K8
 linear_combination
  p.tangent (p.Uo u w z)+p.tangent (p.Jf u w)
  + p.zF4 (p.qzA u w z)
  + p.qYw u w z+p.zNO u w z
  + p.launch u+p.launch w+p.launch z
  - e
end Plateau
end OAI.NumberTheory.RankCircuits.XTR.Vertical
section
open OAI.NumberTheory.RankCircuits.Growth
namespace OAI.NumberTheory.RankCircuits.XTR.Vertical
open NSA Growth HX HX.Obj
variable {G H:Scale} {κ:HX.Sig G} {C:HX G κ} {κ₂:HX.Sig H} {E:HX H κ₂}
variable {V:E.Obj} {O:C.Obj} (v:Vertical ledgerD V O)
open ScaleSeq
namespace Plateau
variable {v} {tokens:V.Sector->Prop} (p:Plateau v tokens)
def drop (x:V.Sector×V.Sector):=1 - v.flow x.1 x.2/p.F
def coef:=(1+p.F)/p.F
lemma Ud:0<p.F:=by linarith [p.XN]
lemma EI:0<=p.coef/\p.coef<=3:=by
 have h:=p.Ud
 unfold coef;constructor
 · positivity
 rw [div_le_iff₀ h];linarith [p.XN]
lemma pay {x} (u:p.Near 5 x) :
  p.drop x<=p.coef *
   (p.A*(p.P x.1 - p.P p.h)+p.B*(p.D3 x.2 - p.D3 p.l)+2*rent G):=by
 have h:=p.zF4 u
 have i:p.drop x=p.coef*(p.volume p.s - p.volume x):=by
  unfold drop coef volume
  change _=_*(p.F/_ - _)
  have:=p.Ud
  field_simp
 rw [i]
 apply mul_le_mul_of_nonneg_left _ p.EI.1
 rw [energy,energy] at h
 change p.volume p.s+p.A*p.P p.h+p.B*p.D3 p.l<=_ at h
 linarith only [h]
private lemma iV (T:Scale) {a:fixed ℝ} (n:0<=a) (m:a<=8):T.Mod a :=
 (Grow.of_nonneg_le n (m.trans (show (8:Hy ℝ)<=2^3 by norm_num))).trans
   ((Grow.twoBound _).powOne _)
private lemma zIu {T:Scale} {x y:G.R}
  (k:T.Tiny (x^2+y^2).val):T.Tiny x.val:=by
 have b:=zIG k (sq_nonneg x) (le_add_of_nonneg_right (sq_nonneg _))
 intro h
 have p:=h.mul h
 rw [one_mul,←sq,←Scale.R.val_pow] at p
 exact b p
private lemma CD {T:Scale} {x y:G.R} (m:T.Mod x.val) (h:T.Tiny y.val) :
 T.Tiny (x*y).val:=by rw [mul_comm];exact h.mul_mod m
variable {T:Scale} (lo:QS 100<=T) (hi:T<=QS 509999900)
include lo hi
lemma budget :
  T<=G/\T.Tiny (rent G).val/\T.Mod p.A.val/\T.Mod p.B.val:=by
 have c:=v.coarse
 have a:=p.Ar;have b:=p.Br
 unfold fineRate at a b
 have k:=zpi c
 unfold ledgerD at c
 have tg:T<=G:=hi.trans
  ((QS_strictMono.monotone (by decide:509999900<=510000000)).trans c)
 have m:=zkH lo tg
 have d:=(iV T (a:=5) (by norm_num) (by norm_num)).mul m
 exact ⟨tg,k.mono hi,Scale.Mod.of_between d a.1 a.2,Scale.Mod.of_between d b.1 b.2⟩
lemma fair {x} (u:p.Near 5 x)
  (tiny:T.Tiny (p.excess x).val) :
  (AlmostLE T.v ((p.drop x).val) 0):=by
 have t:T.Tiny (p.P x.1 - p.P p.h).val/\T.Tiny (p.D3 x.2 - p.D3 p.l).val:=by
  unfold excess at tiny
  exact ⟨zIu tiny,zIu (y:=p.P x.1 - p.P p.h) (by rwa [add_comm])⟩
 obtain ⟨_,d,l,r⟩:=p.budget lo hi
 have e:T.Mod p.coef.val:=iV T p.EI.1
  ((show p.coef.val<=(3:Hy ℝ) from p.EI.2).trans (by norm_num))
 have y:=CD (x:=p.A) l (y:=p.P x.1 - p.P p.h) t.1
 have z:=CD (x:=p.B) r (y:=p.D3 x.2 - p.D3 p.l) t.2
 have b:=CD (x:=(2:G.R)) (T:=T) (Grow.twoBound _) (y:=rent G) d
 have m:=CD (x:=p.coef) e
  (y:=p.A*(p.P x.1 - p.P p.h)+p.B*(p.D3 x.2 - p.D3 p.l)+2*rent G)
  ((y.add z).add b)
 exact (AlmostLE.of_le (Scale.R.val_le.mpr (p.pay u))).trans (AlmostEq.ofTiny m).le
def strict (a b c):=((p.span a b c).1,(p.jam a b).2)
lemma channel {a b c}
  (u:p.Label 2 a) (w:p.Label 2 b) (z:p.Label 2 c)
  (ta:T.Tiny (1 - v.mass (a⊔b⊔c)).val)
  (tb:T.Tiny (v.mass (a⊓b)).val)
  (tc:T.Tiny (v.mass ((a⊔b)⊓c)).val) :
  (AlmostLE T.v ((p.drop (p.strict a b c)).val) 0):=by
 apply p.fair lo hi ((p.Uo u w z).mix (p.Jf u w))
 have e:p.excess (p.strict a b c)<=p.excess (p.span a b c)+p.excess (p.jam a b):=by
  simp only [strict,excess];(nlinarith)
 change T.Tiny (p.excess (p.strict a b c)).val
 obtain ⟨_,d,l,r⟩:=p.budget lo hi
 refine zIG ?_ (p.qyX _) (e.trans (p.zjX u w z))
 exact (((CD (x:=p.A) l (y:=1-v.mass (a⊔b⊔c)) ta).add
  (CD (x:=p.B) r (y:=v.mass (a⊓b)) tb)).add
   (CD (x:=p.B) r (y:=v.mass ((a⊔b)⊓c)) tc)).add
    (CD (x:=(6:G.R)) (iV T (by norm_num) (by norm_num)) (y:=rent G) d)
def IL (a):=(p.h,p.l⊔a)
omit lo hi in
lemma qna {a} (u:p.Label 2 a) :
   p.drop (p.IL a)<=G.res (Q 0)*v.mass a+6*rent G:=by
 have m:=(p.KG u).R
 have n:=(p.wide_near u).R
 have z:=u.diag.R
 have c:=(p.Gk (a:=p.l) (b:=a) p.zl z.z₂ m.z₂ n.z₂).2
 have nn:0<=p.D3 (p.l⊓a):=add_nonneg (p.nn m.z₂) (v.mass_nn _)
 have qa:p.D3 a=v.mass a:=by simp [D3,low,u.zero]
 have h:p.Near 5 (p.IL a):=(p.idle 5).mix n
 apply (p.pay h).trans
 simp only [IL,sub_self,mul_zero,zero_add,mul_add]
 apply add_le_add
 · have b:p.coef*p.B<=G.res (Q 0):=by
    apply (mul_le_mul p.EI.2 p.Br.2 p.Br.1 (by norm_num)).trans
    have:=p.cost_pos
    unfold fineRate at *
    linarith only [this]
   rw [← mul_assoc]
   exact (mul_le_mul_of_nonneg_right b (v.mass_nn _)).trans' (by
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg p.EI.1 p.Br.1)
    linarith only [c,nn,qa])
 · rw [← mul_assoc]
   exact mul_le_mul_of_nonneg_right (by linarith only [p.EI.2]) (zpj v.coarse)
lemma len_price {a} (u:p.Label 2 a) :
  (AlmostLE T.v ((p.drop (p.IL a)).val) (Q 0*(v.mass a).val)):=by
 have c:=v.coarse;unfold ledgerD at c
 have e:(AlmostEq T.v ((G.res (Q 0)).val*(v.mass a).val) (Q 0*(v.mass a).val)):=by
  have e:=((Scale.res_approx (qTinyMod v.coarse)).shrink (p.budget lo hi).1).symm
  change T.Tiny (_ - _)
  rw [← sub_mul]
  exact Scale.Tiny.mul_mod (show T.Tiny ((G.res (Q 0)).val - Q 0) from e)
   (Grow.of_nonneg_le (show 0<=(v.mass a).val from v.mass_nn a)
    (show (v.mass a).val<=1 from v.mass_le a))
 have d:=(p.budget lo hi).2.1
 have y:=CD (x:=(6:G.R)) (iV T (by norm_num) (by norm_num)) (y:=rent G) d
 have w:=e.le.add (AlmostEq.ofTiny y).le
 rw [add_zero] at w
 exact (AlmostLE.of_le (Scale.R.val_le.mpr (p.qna u))).trans w
end Plateau
namespace Plateau
variable {v} {tokens:V.Sector->Prop} (p:Plateau v tokens)
def loss (x:V.Sector×V.Sector):=p.space.dim - x.1.lo.leak x.2.hi
lemma qRc (a):(p.image a).dim<=p.loss (p.IL a) :=
 le_sub_iff_add_le.mpr (p.zee _ (p.leaf a))
lemma zBR (a b c):(p.strict a b c).1<=p.h :=
 sup_le (sup_le inf_le_left inf_le_left) inf_le_left
lemma qKN (a b c):p.l<=(p.strict a b c).2 :=
 le_inf le_sup_left le_sup_left
lemma qqv (a b c) :
  p.space.dim - (p.image a⊔p.image b⊔p.image c).dim<=p.loss (p.strict a b c):=by
 have k x:(p.h⊓x).lo<=p.sector.up (p.image x):=by rw [p.read];exact le_sup_left
 apply sub_le_sub_left
 apply (Sub.leak_anti_right _ (p.qKN a b c).2).trans
 exact p.zed _ (sup_le_sup (sup_le_sup (k _) (k _)) (k _))
lemma qJ8 (a b c) :
  (p.image a⊓p.image b).dim<=p.loss (p.strict a b c):=by
 apply le_sub_iff_add_le.mpr
 exact (add_le_add le_rfl (Sub.leak_mono_left (p.zBR a b c).1 _)).trans
  (p.zee _ (inf_le_inf (p.leaf _) (p.leaf _)))
lemma zlY:0<G.res (v.raw p.h p.l).val:=by
 have h:=p.Ud
 rw [F,flow,lt_div_iff₀ (dim_pos p.live),zero_mul] at h
 exact h
lemma zl3 :
  G.Mod (v.raw p.h p.l).val/\0<v.raw p.h p.l /\ ¬ G.Tiny (v.raw p.h p.l).val:=by
 have m:=v.raw_mod (bound_tight p.th) (bound_tight p.tl)
 refine ⟨m,?_,λt=>p.zlY.ne' (res_tiny_zero t)⟩
 by_contra! e
 have h:=resLow m G.mod_zero (show (v.raw p.h p.l).val<=0 from e)
 rw [Scale.res_zero] at h
 exact p.zlY.not_ge h
lemma CQ:0<p.space.dim:=by
 have g:=p.zl3.2.1
 rw [raw,lt_div_iff₀ v.unit_pos,zero_mul,← p.room] at g
 exact g
lemma qTK {x} (m:p.Near 5 x) :
  (AlmostEq G.v ((p.loss x/p.space.dim).val) ((p.drop x).val)):=by
 have k:=v.raw_mod (bound_tight m.t₁) (bound_tight m.t₂)
 have e:p.loss x/p.space.dim=1 - v.raw x.1 x.2/v.raw p.h p.l:=by
  rw [loss,raw,raw,← p.room,div_div_div_cancel_right₀ v.unit_pos.ne',
   sub_div,div_self p.CQ.ne']
 rw [e,drop,F,flow,flow,div_div_div_cancel_right₀ (dim_pos p.live).ne']
 obtain ⟨a,_,b⟩:=p.zl3
 rw [Scale.R.val_sub,Scale.R.val_one,Scale.R.val_div,
  <- Scale.res_div k a b,← Scale.res_one (G:=G),← Scale.res_sub G.mod_one (by (exact k.div_nz b))]
 exact Scale.res_approx (by (exact G.mod_one.sub (k.div_nz b)))
variable {T:Scale} (lo:QS 100<=T) (hi:T<=QS 509999900)
include lo hi
lemma qRg {a} (ha:tokens a) :
  (AlmostLE T.v (((p.image a).dim/p.space.dim).val) (Q 0*(v.mass a).val)):=by
 have u:=p.label 2 ha
 have m:p.Near 5 (p.IL a):=(p.idle 5).mix (p.wide_near u).R
 have lt:=div_le_div_of_nonneg_right (p.qRc a) p.CQ.le
 exact (AlmostLE.of_le (Scale.R.val_le.mpr lt)).trans
  (((p.qTK m).le.shrink (p.budget lo hi).1).trans (p.len_price lo hi u))
lemma quV {a b c}
  (u:p.Label 2 a) (w:p.Label 2 b) (z:p.Label 2 c)
  (ta:T.Tiny (1 - v.mass (a⊔b⊔c)).val)
  (tb:T.Tiny (v.mass (a⊓b)).val)
  (tc:T.Tiny (v.mass ((a⊔b)⊓c)).val) :
  T.Tiny ((p.space.dim - (p.image a⊔p.image b⊔p.image c).dim)/p.space.dim).val ∧
  T.Tiny ((p.image a⊓p.image b).dim/p.space.dim).val:=by
 have m:p.Near 5 (p.strict a b c):=(p.Uo u w z).mix (p.Jf u w)
 have k {e} (n:0<=e) (l:e<=p.loss (p.strict a b c)) :
   T.Tiny (e/p.space.dim).val:=by
  have h:=(AlmostLE.of_le (Scale.R.val_le.mpr
   (div_le_div_of_nonneg_right l p.CQ.le))).trans
   (((p.qTK m).le.shrink (p.budget lo hi).1).trans (p.channel lo hi u w z ta tb tc))
  have hn:0<=(e/p.space.dim).val:=div_nonneg n p.CQ.le
  unfold AlmostLE at h
  rwa [sub_zero,max_eq_left hn] at h
 exact ⟨k (sub_nonneg.mpr (Sub.dim_le _)) (p.qqv ..),
  k (Sub.dim_nonneg _) (p.qJ8 ..)⟩
end Plateau
namespace Plateau
variable {v} {tokens:V.Sector->Prop} (p:Plateau v tokens)
variable {T:Scale} (lo:QS 100<=T) (hi:T<=QS 509999900)
 (south:tokens v.south)
include lo hi south
lemma Ht {a b} (x:p.Label 2 a) (y:p.Label 2 b)
  (tap:T.Tiny (apart (v.pass a) (v.pass b)/O.dim).val) :
  T.Tiny (apart (p.image a) (p.image b)/p.space.dim).val:=by
 obtain ⟨m,c⟩:=(v.zIw T (dim_pos p.live) x.tight y.tight).mp tap
 have e:=(v.tight_sup x.tight y.tight).1
 have d:=p.quV lo hi x y (p.label 2 south)
  (by rwa [sup_eq_left.mpr e]) m
  (by rw [inf_eq_right.mpr e,mass_south,Scale.R.val_zero];(exact Much.zero_one _))
 rw [zIv]
 rw [p.qJi,sup_bot_eq] at d
 exact d.symm
lemma qgM {a a' b b' c} (x:tokens a) (x':tokens a') (y:tokens b)
  (y':tokens b') (z:tokens c)
  (t:T.Tiny (bad (v.pass a) (v.pass a') (v.pass b) (v.pass b') (v.pass c)/O.dim).val) :
  T.Tiny (bad (p.image a) (p.image a') (p.image b)
   (p.image b') (p.image c)/p.space.dim).val:=by
 rw [zIx] at t ⊢
 obtain ⟨⟨a₁,b₁⟩,r⟩:=t
 have ta:=p.label 2 x;have ta':=p.label 2 x'
 have tb:=p.label 2 y;have tb':=p.label 2 y'
 refine ⟨⟨p.Ht lo hi south ta ta' a₁,p.Ht lo hi south tb tb' b₁⟩,?_⟩
 have pos:=dim_pos p.live
 have m:=((v.zIw T pos ta.tight ta'.tight).mp a₁).1
 have n:=((v.zIw T pos tb.tight tb'.tight).mp b₁).1
 have h:=(p.label 1 x).inf (p.label 1 y')
 have xy:=(p.label 0 x).inf (p.label 0 y)
 have tc:=p.label 1 z
 have k:=xy.inf tc
 have u:=v.tight_sup h.tight k.tight
 rw [sub_div,div_self pos.ne',
  <- v.pass_inf ta.tight tb'.tight, <- v.pass_inf ta.tight tb.tight,
  <- v.pass_inf xy.tight tc.tight, <- v.pass_sup h.tight k.tight,
  <- v.pass_sup u ta'.tight] at r
 have i:(a⊓b')⊓(a⊓b⊓c)<=b⊓b' :=
  le_inf (inf_le_right.trans (inf_le_left.trans inf_le_right))
   (inf_le_left.trans inf_le_right)
 have j:((a⊓b')⊔(a⊓b⊓c))⊓a'≤a⊓a' :=
  inf_le_inf (sup_le inf_le_left (inf_le_left.trans inf_le_left)) le_rfl
 have w:=(p.quV lo hi h k ta' r
  (zIG n (mass_nn ..) (v.mass_mono (v.tight_inf h.tight k.tight)
   (v.tight_inf tb.tight tb'.tight) i))
  (zIG m (mass_nn ..) (v.mass_mono (v.tight_inf u ta'.tight)
   (v.tight_inf ta.tight ta'.tight) j))).1
 exact zIy w (sub_nonneg.mpr (Sub.dim_le _))
  (sub_le_sub_left (Sub.dim_mono (sup_le_sup (sup_le_sup
   (le_inf (p.image_mono inf_le_left) (p.image_mono inf_le_right))
   (le_inf (le_inf (p.image_mono (inf_le_left.trans inf_le_left))
    (p.image_mono (inf_le_left.trans inf_le_right))) (p.image_mono inf_le_right))) le_rfl)) _)
  p.space.dim_nonneg
end Plateau
end OAI.NumberTheory.RankCircuits.XTR.Vertical
end
section
open OAI.NumberTheory.RankCircuits.NSA.Pin21
open OAI.NumberTheory.RankCircuits.NSA
open OAI.NumberTheory.RankCircuits.Growth
namespace OAI.NumberTheory.RankCircuits.XTR.Vertical
open NSA Growth HX HX.Obj
variable {G H:Scale} {κ:HX.Sig G} {C:HX G κ} {κ₂:HX.Sig H} {E:HX H κ₂}
variable {V:E.Obj} {O:C.Obj} (v:Vertical ledgerD V O)
open ScaleSeq
variable {I:NSA.Obj.{0}} {n:(fixed ℤ)}
open BraidAux
lemma chart [shelf.Small I] (idc:V.IDC iterCap) (gap:G<H)
    (live:¬ ledgerD.Tiny O.dim.val)
    {x:I->(fixed ℤ)->V.Sector} (leg:Legal x) (mn:FitsZ ledgerD n)
    (r:∀ i,v.Ready n (x i)) (c:∀ i,v.clean (x i)) :
    ∃ tokens:V.Sector->Prop,tokens v.south/\(∀ i j,tokens (x i j)) ∧
      Nonempty (v.Plateau tokens):=by
  by_cases h:Nonempty I
  · let tile (p:(ProdObj I (ZSeg 0 (n+1)))):=x (ifst p) (ZSeg.val (isnd p))
    have b:FitsZ shelf (n+1) :=
      (mn.add ⟨zero_le_one,by rw [hintCast_one];exact ledgerD.mod_one⟩).mono shelfBase
    have:=b.seg
    have mem i j (l:0<=j) (u:j<=n+1):x i j∈Set.range tile :=
      ⟨ipair i (ZSeg.mk j l u),by simp [tile]⟩
    obtain ⟨i⟩:=h
    have s:=mem i _ b.nn le_rfl
    have t:=mem i _ le_rfl b.nn
    rw [(r i).above (by linarith)] at s
    rw [(r i).below le_rfl] at t
    refine ⟨(· ∈ Set.range tile),s,λi j => ?_,
      v.zfZ idc gap live (legal_fun λ _ _ h=>(leg.map (legal_ifst.map h)).app (ZSeg.legal_val.map (legal_isnd.map h))) (λ _=>c _ _) t s⟩
    rcases le_total j 0 with l | l
    · rw [(r i).below l];exact t
    rcases le_total j (n+1) with u | u
    · exact mem i j l u
    rw [(r i).above (by linarith)];exact s
  · let tile (b:Bit):=if b=off then v.south else v.north
    have s:v.south∈Set.range tile:=⟨off,ite_eq_left rfl⟩
    refine ⟨(· ∈ Set.range tile),s,λi=>(h ⟨i⟩).elim,
      v.zfZ idc gap live (legal_fun λT _ z=>plot_ite
        (((legal_internal_eq.map (legal_auto Bit T)).app z).app (legal_auto off T))
        (legal_auto v.south T) (legal_auto v.north T)) ?_
        ⟨on,ite_eq_right (by unfold on off;refine (ask start _).use ?_;intro;change true≠false;decide)⟩ s⟩
    intro b;unfold tile;split
    · exact v.tight_south
    · exact v.tight_north
lemma carry [shelf.Small I] (idc:V.IDC iterCap) (gap:G<H)
   (live:¬ ledgerD.Tiny O.dim.val)
   {X:I->O.Flag} (leg:Legal X) (mn:FitsZ ledgerD n)
   {a:(fixed ℤ)} (ma:H.Mod a) (b:∀ i,(X i).ZOn a (a+n)) :
   ∃ (w:v.Window) (Y:I->w.obj.Flag),0<w.obj.dim/\Legal Y ∧
     (∀ i,(Y i).ZOn a (a+n)) ∧
     (∀ i t,w.Live ((Y i).cut t)) ∧
     ∀ T,locPrice<=T->T<=locTier->FlagTransfer T (Q 0) X Y:=by
 have:=Scale.Small.testable shelf I
 obtain ⟨x,lx,d⟩:=v.encode (mn.mono v.coarse) leg b
 obtain ⟨tokens,s,tx,⟨p⟩⟩:=v.chart idc gap live lx mn
   (λi=>(d i).ready) (λi=>(d i).clean)
 have step i:Flag.StepCuts (λj=>p.image (x i (j-a))) a (a+n) :=
   { anti:=λ _ _ e=>p.image_mono ((d i).ready.anti (by linarith))
     full:=by rw [(d i).ready.below (by linarith),p.qJf]
     empty:=λ _ _=>by rw [(d i).ready.above (by linarith),p.qJi] }
 have mb:H.Mod (a+n:(fixed ℤ)):=by
   rw [hintCast_add];exact ma.add ((mn.mod.mono v.coarse).mono v.fine)
 have le:a<=a+n:=by linarith [mn.nn]
 have lx' (i):Legal (λj=>p.image (x i (j-a))):=legal_fun λT _ h =>
   p.legal_image.map (((lx T).app (legal_auto i T)).app
     (Lift.plot_map₂ (λi j:ℤ=>i-j) h (legal_auto a T)))
 let Y i:=(step i).flag le ma mb (lx' i)
 have ly:Legal Y:=by
   refine legal_fun λT _ h => ?_
   unfold Y
   refine (((((((((Flag.StepCuts.legal_flag T).app (legal_auto p.window.obj T)).app
     (legal_auto a T)).app (legal_auto (a+n) T)).app ?_).app (plot_proof _)).app
     (plot_proof _)).app (plot_proof _)).app (plot_proof _)).app (plot_proof _)
   refine plot_fun λJ r _ b => ?_
   exact p.legal_image.map (((lx.map h).reindex r).app
     (Lift.plot_map₂ (λi j:ℤ=>i-j) b (legal_auto a J)))
 refine ⟨p.window,Y,p.CQ,ly,λi=>Flag.StepCuts.zOn _,
   λi t=>p.qJd ((d i).clean (hceil t-a)), ?_⟩
 let z (q:I×(fixed ℝ)):=x q.1 (hceil q.2 - a)
 have seen q:lit X q=v.pass (z q):=by
   unfold z;rw [(d q.1).cut]
   simpa [lit] using ((b q.1).integral q.2).symm
 have tz q:tokens (z q):=tx _ _
 intro T l r
 constructor
 · intro q;unfold litLen;rw [seen]
   exact p.qRg l r (tz q)
 · intro q u b b' c
   unfold litBad
   rw [seen,seen,seen,seen,seen]
   exact p.qgM l r s (tz _) (tz _) (tz _) (tz _) (tz _)
end Vertical
open NSA Growth HX HX.Obj
variable {G H D:Scale} {κ:HX.Sig G} {C:HX G κ} {κ₂:HX.Sig H} {E:HX H κ₂}
variable {V:E.Obj} {O:C.Obj} (v:Vertical D V O)
open Vertical
lemma Equipped.carries {P:Recipient E} (h:Equipped O P):Carries O P:=by
 intro W hw live I inst b r nr mr X leg box
 obtain ⟨V,v,idc,good⟩:=h.focus hw
 have:shelf.Small I :=
  ⟨inst.finite,by
   have t:0<=(hcard I:(fixed ℝ)):=by (refine (ask (ad start I) _).use ?_;rintro ⟨_,I⟩);positivity
   (exact Grow.boundedBy shelf_cmp.1 (trop_hnatCast (hcard I)) b)⟩
 have m:FitsZ ledgerD r:=⟨nr,mr⟩
 have e : -r+(r+r)=r:=by ring
 obtain ⟨w,Y,pos,ly,by',seen,flag⟩:=v.carry idc h.fine live leg (m.add m)
  (a := -r) (by rw [hintCast_neg];exact ((mr.mono h.coarse).mono h.fine.le).neg) (by rw [e];exact box)
 rw [e] at by'
 exact ⟨_,_,Y,good w,pos,ly,by',seen,flag⟩
end OAI.NumberTheory.RankCircuits.XTR
end
namespace OAI.NumberTheory.EllipticRank.Casting
open OAI.NumberTheory.RankCircuits Square
namespace Rect
open Frost Real NumberField Module DeskTheory Usher
variable {K L J:Type} [Field K] [NumberField K] {S:Scene}
 {P:Setup K S} {α:Type}
def bound (k:Kit K) (u:J->ℝ) (v:ℝ) (p:Letter K L J):Prop :=
 (∀ j,Frost.Fits k (u j) (p.1 j))/\Frost.Fits k v p.2
lemma OT {k:Kit K} {u v:ℝ} {x:Rod K L}
  (h:Frost.Fits k u x) (l:u<=v):Frost.Fits k v x :=
 λi=>(h i).trans (exp_le_exp.mpr l)
lemma qjO {k:Kit K} {u u':J->ℝ} {v v':ℝ} {p:Letter K L J}
  (h:bound k u v p) (l:∀ j,u j<=u' j) (l':v<=v'):bound k u' v' p :=
 ⟨λj=>OT (h.1 j) (l j),OT h.2 l'⟩
variable [PrismAPI] [IsGalois ℚ K] [Fintype L] [Fintype J]
variable (P)
def mark (n:ℕ) (s:Stamp) (A:Cols K L J) (d:𝓞 K) :
  Mark P (Letter K L J) :=
 Mark.all λσ=>Mark.all λi =>
  (hue P n s σ).pull ((Pi.evalAddMonoidHom _ i).comp (form A d σ))
abbrev Batch (k:Kit K) (n:ℕ) (s:Stamp) (A:Cols K L J) (d:𝓞 K)
  (u:J->ℝ) (v:ℝ) :=
 Load (mark P n s A d) (bound k u v)
end Rect
namespace Rect
open Frost Real NumberField Module DeskTheory Usher
variable {K L J:Type} [Field K] [NumberField K] {S:Scene}
 {P:Setup K S} {α:Type}
variable [Fintype L] [Fintype J] [PrismAPI] [IsGalois ℚ K]
variable {n:ℕ} {s:Stamp} {A:Cols K L J} {d:𝓞 K} {x:Desk P α}
 {f:α->Letter K L J} {k:Kit K} {b:ℝ}
 {u:J->ℝ} {v:ℝ}
lemma zqJ (hd:d≠0) (h:(mark P n s A d).check x f)
  (e:x.Vanish (Prod.fst ∘ f)) (σ:(Gal(K/ℚ))) (i:L) :
  x.Tagged (entry n s σ) (λa=>(f a).2 i):=by
 let m:=hue P n s σ
 have mark:m.check x (λa=>form A d σ (f a) i):=h σ i
 have gone:m.check x (λa=>columns A d σ (f a).1 i) :=
  m.vanish (e.comp (λa=>columns A d σ a i))
 apply (m.mul hd (f:=λa=>(f a).2 i)).mp
 convert m.add mark gone using 1
 funext a
 simp [form]
def gR (n:ℕ) (s:Stamp) (b:ℝ) (u:J->ℝ) (v extraA:ℝ) :=
 (∑ j,u j)+Nat.card J*2 +
  (max 0 (v - n*(s.t*s.ell))+zz9 n b 1 v extraA)
variable [Grading P] [Harvest P]
lemma qGo (hd:d≠0) (hu:∀ j,0<=u j) (hv:0<=v) (hb:s.t<=b)
   (bd:∀ a,bound k u v (f a))
   (tag:(mark P n s A d).check x f) (inj:Function.Injective f) :
   x.e<=((((finrank ℚ K:ℝ))*Nat.card L))*gR n s b u v k.surcharge:=by
 let r:=x.reveal (Prod.fst ∘ f)
 have tag':=(mark P n s A d).carry tag (r.kernel.carry.comp f)
 have tagged:=zqJ hd tag' r.kernel.vanish
 have l:r.k.e<=r.k.H (Prod.snd ∘ f):=by
   rw [← r.k.H_inj inj, <- zero_add (r.k.H (Prod.snd ∘ f)), <- r.kernel.trivial]
   exact r.k.ctx.ent_pair_le _ _
 rw [gR,mul_add,show x.e=x.H (Prod.fst ∘ f)+r.k.e by rw [r.kernel.e];ring]
 refine add_le_add ?_ (l.trans ?_)
 · rw [← show (∑ j,(u j+2))=(∑ j,u j)+Nat.card J*2 by
    simp [Finset.sum_add_distrib],Finset.mul_sum]
   exact (subarray ..).trans (Finset.sum_le_sum λj _ =>
    zJ3 (k:=k) (λa=>(bd a).1 j) (hu j) x)
 · simpa using ceiling (k:=k) (f:=Prod.snd ∘ f) (λ _:Unit=>s) n r.k
    (λ _ _ ne=>(ne rfl).elim) (λ _=>hb) hv (λa=>(bd a).2) (λ _=>tagged)
lemma qGm (hd:d≠0) (hu:∀ j,0<=u j) (hv:0<=v) (hb:s.t<=b)
   (bd:∀ a,bound k u v (f a))
   (tag:(mark P n s A d).check x f) :
   x.H f<=((((finrank ℚ K:ℝ))*Nat.card L))*gR n s b u v k.surcharge:=by
 obtain ⟨y,h⟩:=Grading.image x f
 rw [← h.e]
 exact qGo hd hu hv hb (by rintro ⟨_,a,rfl⟩;exact bd a)
   ((mark ..).carry tag h.carry) Subtype.val_injective
lemma qGn (hd:d≠0) (hu:∀ j,0<=u j) (hv:0<=v) (hb:s.t<=b)
  {u':J->ℝ} {v'} (l:∀ j,u' j<=u j) (l':v'≤v)
  (B:Batch P k n s A d u' v') :
  B.floor<=((((finrank ℚ K:ℝ))*Nat.card L))*gR n s b u v k.surcharge:=by
 rw [Load.floor,div_le_iff₀' (Nat.cast_pos.mpr Nat.card_pos)]
 apply (subarray ..).trans
 simpa using (Finset.sum_le_sum (s:=Finset.univ) λi _ =>
  qGm hd hu hv hb (λa=>qjO (B.bound i a) l l') (B.tag i))
end Rect
namespace Rect
open Frost Real NumberField Module DeskTheory Usher
variable {K L J:Type} [Field K] [NumberField K] {S:Scene}
 {P:Setup K S} {α:Type}
variable {k:Kit K} {d:𝓞 K} {g q v:ℝ}
set_option maxHeartbeats 370000 in
lemma qA6 {x:Rod K L} (h:Frost.Fits k v x) :
  Frost.Fits k (v+Square.house (d:K)+2*k.surcharge) (d•x):=by
 rintro ⟨i,j⟩
 rw [show v+Square.house (d:K)+2*k.surcharge =
  k.surcharge+(Square.house (d:K)+(k.surcharge+v)) by ring]
 refine k.size_bwd (x:=d*x i) (w:=Square.house (d:K)+(k.surcharge+v)) ?_ j
 intro σ
 rw [exp_add]
 push_cast
 rw [map_mul,norm_mul]
 exact mul_le_mul (Square.le_house σ (d:K)) (k.size_fwd (x:=x i) (w:=v) (λt=>h ⟨i,t⟩) σ)
  (norm_nonneg _) (exp_nonneg _)
structure Room (a:Cols K L J) (d:𝓞 K) (u:J->ℝ) (v q:ℝ):Prop where
 ok:Coherent a d
 nn:0<=q
 left (j σ):u j+rowHt ((d:K)•a j σ)<=q
 right:v+Square.house (d:K)<=q
def curtain (k:Kit K) (J:Type) (q g:ℝ) :=
 q+2*k.surcharge+log (Nat.card J+1)+g+10
lemma Ty:q+g+10<=curtain k J q g:=by
 unfold curtain
 linarith [k.surcharge_nonneg,log_nonneg
  (show 1<=(Nat.card J:ℝ)+1 by simp)]
variable [Fintype J] [Fintype L] {a:Cols K L J} {u:J->ℝ}
lemma Room.size (h:Room a d u v q) {p:Letter K L J}
    (bd:bound k u v p) (σ:(Gal(K/ℚ))) :
    Frost.Fits k (curtain k J q g - g - 4) (form a d σ p):=by
  intro i
  let t:=q+2*k.surcharge
  have left j:Frost.Fits k t (Track.act ((d:K)•a j σ) (p.1 j)) :=
    OT (k.size_act (h.ok.2 j σ) (bd.1 j)) (add_le_add (h.left ..) le_rfl)
  have right:Frost.Fits k t (d•p.2) :=
    OT (qA6 bd.2) (add_le_add h.right le_rfl)
  change |(k.coord L (d•p.2 - ∑ j,Track.act ((d:K)•a j σ) (p.1 j)) i:ℝ)| <= _
  rw [map_sub,Pi.sub_apply,Int.cast_sub,map_sum,Finset.sum_apply,Int.cast_sum]
  calc
    _<=exp t + ∑ _j:J,exp t :=
      (abs_sub ..).trans (add_le_add (right i) ((Finset.abs_sum_le_sum_abs ..).trans
        (Finset.sum_le_sum λj _=>left j i)))
    _=exp (t+log (Nat.card J+1)):=by
      rw [exp_add t,exp_log (by positivity)]
      simp;ring
    _<=_:=exp_le_exp.mpr (by unfold curtain t;linarith)
end Rect
open DeskTheory NumberField Rect
namespace Flyer
variable {z:Scenery} (f:Flyer z)
def u (j):=z.raw (f.x j)
def v:=z.raw f.y
lemma zyo {p:z.Letter} (h:bound z.kit f.u f.v p) (d) :
   (f.sku d).Short 0 (z.place p):=by
 intro a
 obtain ⟨l,i,rfl⟩:=z.lane a
 change _<=Real.exp (f.widths _+_)
 rw [Scenery.place_walk,widths_walk,add_zero]
 rcases l with j|j
 · exact h.1 j i
 · simp only [span,Scenery.format]
   split
   · exact h.2 i
   · simp;positivity
def Backed (rate price:ℝ):Prop :=
 ∃ d,Usher.Coherent f.A d/\(f.sku d).Supply z.theater.P price rate
variable [PrismAPI]
abbrev Parcel (d:𝓞 z.K) :=
 Batch z.theater.P z.kit z.n f.s f.A d f.u f.v
set_option maxRecDepth 8900 in
set_option maxHeartbeats 780000 in
lemma parcel [Grading z.theater.P] {d} (hd:Usher.Coherent f.A d)
   {B:f.Parcel d} {e h:ℝ} (l:e<=B.floor) (p:B.price<=h) :
   f.Backed e h:=by
 refine ⟨d,hd,?_⟩
 obtain ⟨y,s⟩:=Grading.image (P:=z.theater.P) B.x B.f
 refine ⟨B.I,_,inferInstance,inferInstance,y,λa i=>z.place (a.val i),
   ?_,?_,?_,?_⟩
 · exact s.ht.trans ((div_le_iff₀ (Nat.cast_pos.mpr Nat.card_pos)).mp p)
 · erw [s.e]
   exact (le_div_iff₀ (Nat.cast_pos.mpr Nat.card_pos)).mp l
 · exact λ _ _ e=>Subtype.ext (funext λi=>z.place_injective (congrFun e i))
 intro i
 constructor
 · rintro ⟨_,a,rfl⟩
   exact f.zyo (B.bound i a) d
 erw [ANG.SKU.trueOn_zero]
 rintro _ ⟨σ,j,rfl⟩
 change Sharp.PowerTag _ _ _ y (λa =>
   Usher.form f.A d σ (z.read (z.place (a.val i))) j)
 have ef (a:Set.range B.f) :
    Usher.form f.A d σ (z.read (z.place (a.val i))) j=Usher.form f.A d σ (a.val i) j :=
   congrArg (λv=>Usher.form f.A d σ v j) (z.read_place (a.val i))
 erw [funext ef]
 exact (mark ..).carry (B.tag i) (s.carry.comp (λa=>a i)) σ j
end Flyer
end Casting
namespace Casting
open OAI.NumberTheory.RankCircuits Square
open DeskTheory
namespace Scenery
variable (z:Scenery)
def deg:ℝ:=Module.finrank ℚ z.K
def rods:ℝ:=z.deg*Nat.card z.L
lemma mH:0<z.rods :=
 mul_pos (Nat.cast_pos.mpr Module.finrank_pos) (Nat.cast_pos.mpr Nat.card_pos)
def par:=z.rods*z.n
def rent:=z.par*z.n
lemma base_eq:z.theater.base=z.par:=by
 change (z.n:ℝ)*Nat.card (Fin z.pad×(z.L×Arch z.K))/z.pad=_
 rw [Nat.card_prod,Nat.card_fin,Nat.card_prod,
  Nat.card_eq_fintype_card (α:=Arch _),NumberField.Embeddings.card]
 push_cast
 have e:(z.pad:ℝ)≠0:=Nat.cast_ne_zero.mpr (NeZero.ne _)
 rw [div_eq_iff e]
 unfold par rods deg;ring
def ceiling:=(z.dial.I.G:ℝ)^4
def wide:=(z.n:ℝ)*(z.dial.width - z.trim)
def coeff:=z.K0/100000000
end Scenery
namespace Flyer
variable {z:Scenery} (f:Flyer z)
lemma list [Grading z.theater.P] (pn:0<(z.n:ℝ))
   (w:∀ a,f.widths a<=z.wide)
   {r p} (b:f.Backed r p) {e h}
   (er:e <= max (r/z.par) 0) (ph:p/z.rent<=h)
   (ec:0<=e/\e<=z.ceiling) (hc:h<=z.ceiling) :
   ∃ i:z.Item,f.Print i.sku 0/\i.e=e/\i.h=h:=by
 obtain ⟨d,t,I,α,m,n,D,x,u,v,inj,fit⟩:=b
 refine ⟨⟨f.sku d,w,f.sku_band d,h,e,?_,hc,ec.1,ec.2⟩,f.print_sku t,rfl,rfl⟩
 have base:0<z.par:=mul_pos z.mH pn
 rw [z.base_eq]
 refine ⟨I,α,m,n,D,x,?_,?_,inj,fit⟩
 · exact u.trans (mul_le_mul_of_nonneg_right
     ((div_le_iff₀ (mul_pos base pn)).mp ph) (Nat.cast_nonneg _))
 · rcases le_max_iff.mp er with l|l
   · exact (mul_le_mul_of_nonneg_right ((le_div_iff₀ base).mp l)
      (Nat.cast_nonneg _)).trans v
   · rw [le_antisymm l ec.1,zero_mul,zero_mul]
     letI afLaws:OAI.NumberTheory.RankCircuits.Flow.Laws z.theater.P.flow:=Grading.laws (P:=z.theater.P)
     exact @Desk.e_nonneg _ _ _ _ z.theater.P _ afLaws D
end Flyer
end Casting
namespace Casting
open OAI.NumberTheory.RankCircuits Square
namespace Rect
open Frost Real NumberField Module DeskTheory Usher
variable {K L J:Type} [Field K] [NumberField K] {S:Scene}
 {P:Setup K S} {α:Type}
variable [Fintype J] [Fintype L] [Nonempty L] [Grading P] (k:Kit K)
 {I:Type} [Fintype I] [Nonempty I]
lemma fresh (u:J->ℝ) :
   ∃ (α:Type) (x:Desk P α) (f:α->I->J->Rod K L),
    Function.Injective f/\(∀ a i j,Frost.Fits k (u j) (f a i j)) ∧
    ((((finrank ℚ K:ℝ))*Nat.card L)) * ∑ j,u j<=x.e/Nat.card I/\x.ht<=0:=by
 choose α x f inj bd e h using λj =>
   zq6 (P:=P) (I:=I) (L:=L) k (u j)
 refine ⟨_,Desk.pi x,λa i j=>f j (a j) i,
   λ _ _ q=>funext λj=>inj j
    (funext λi=>congrFun (congrFun q i) j),
   λ _ _ j=>bd j _ _,?_,?_⟩
 · rw [Desk.e_pi,Finset.mul_sum,Finset.sum_div]
   exact Finset.sum_le_sum λj _=>e j
 · exact (Desk.ht_pi x).trans (Finset.sum_nonpos λj _=>h j)
variable [PrismAPI] [IsGalois ℚ K]
omit [PrismAPI] [IsGalois ℚ K] [Fintype L] [Nonempty L] [Fintype J] in
lemma Eb:Coherent (0:Cols K L J) 1 :=
 ⟨one_ne_zero,λ _ _=>by simp;exact integral_zero⟩
omit [PrismAPI] [IsGalois ℚ K] [Nonempty L] in
lemma qCF (σ) (p:Letter K L J) (i) :
  form 0 1 σ p i=p.2 i:=by
 ext
 rw [form_value σ Eb]
 simp
lemma qqV (n:ℕ) (s:Stamp) (u:J->ℝ) (v:ℝ) :
   ∃ B:Batch P k n s (0:Cols K L J) 1 u v,
    ((((finrank ℚ K:ℝ))*Nat.card L)) * ∑ j,u j<=B.floor/\B.price<=0:=by
 obtain ⟨α,x,f,inj,bd,e,h⟩:=fresh (P:=P) (I:=Unit) (L:=L) k u
 let r (a) (i):Letter K L J:=(f a i,0)
 refine ⟨⟨Unit,α,x,r,?_,?_⟩,?_,?_⟩
 · intro i σ b
   change (hue P n s σ).check x (λa=>form 0 1 σ (r a i) b)
   simp_rw [qCF]
   exact (hue P n s σ).zero
 · exact λi a=>⟨bd a i,λ _=>by simp [r];positivity⟩
 · change _<=x.H r/_
   rw [x.H_inj (λ _ _ q=>inj (funext λi=>congrArg Prod.fst (congrFun q i)))]
   exact e
 · exact div_nonpos_of_nonpos_of_nonneg h (Nat.cast_nonneg _)
lemma quW {n:ℕ} {s:Stamp} {c g v:ℝ}
   (pack:Sharp.Packets P c) (hn:0<s.m n) (hv:0<=v) (hg:1<=g)
   (u:J->ℝ) :
   ∃ B:Batch P k n s (0:Cols K L J) 1 u v,
    ((((finrank ℚ K:ℝ))*Nat.card L))*((∑ j,u j)+(v - bill s n g 1))<=B.floor ∧
    B.price<=((((finrank ℚ K:ℝ))*Nat.card L))*qwi s n c g v 0:=by
 obtain ⟨a',sw,en,ht⟩:=qeR pack k s hn hv hg
 let b:=a'.spread (Equiv.refl (a'.I×L))
 have copy:a'.Copy b.batch:=a'.copy_spread _
 have sw' (σ):=(sw σ).copy copy
 obtain ⟨α,x,l,il,bl,el,hl⟩:=fresh (P:=P) (I:=a'.I) (L:=L) k u
 let f (t:α×b.α) (i:a'.I):Letter K L J :=
   (l t.1 i,λj=>b.signal t.2 (i,j))
 have inj:Function.Injective f:=λ _ _ h=>Prod.ext
   (il (funext λi=>congrArg Prod.fst (congrFun h i)))
   (b.inj (funext λi=>congrFun (congrArg Prod.snd (congrFun h i.1)) i.2))
 refine ⟨⟨a'.I,_,x.pair b.desk,f,?_,?_⟩,?_,?_⟩
 · intro i σ j
   let m:=hue P n s σ
   change m.check (x.pair b.desk) (λt=>form 0 1 σ (f t i) j)
   simp_rw [qCF]
   exact m.carry ((sw' σ).tag (i,j))
    ((x.carry_snd b.desk).comp (λa=>b.signal a (i,j)))
 · intro i t
   exact ⟨bl _ _,λj=>((sw' 1).mem _ (i,j.1) j.2).abs.le⟩
 · change _<=(x.pair b.desk).H f/Nat.card a'.I
   rw [Desk.H_inj _ inj,Desk.e_pair,add_div,mul_add]
   refine add_le_add el ?_
   rw [qhI L b,mul_comm ((finrank ℚ K:ℝ)),mul_assoc]
   exact mul_le_mul_of_nonneg_left (en.trans_eq copy.e.symm) (by positivity)
 · change (x.pair b.desk).ht/Nat.card a'.I<=_
   apply (div_le_div_of_nonneg_right ((x.ht_pair _).trans (add_le_of_nonpos_left hl))
    (Nat.cast_nonneg _)).trans
   rw [qhI L b,mul_comm ((finrank ℚ K:ℝ)),mul_assoc (Nat.card L:ℝ) ((finrank ℚ K:ℝ))]
   exact mul_le_mul_of_nonneg_left (copy.h.trans ht) (by positivity)
end Rect
open Gate
namespace Scenery
variable (z:Scenery) (r:Shard)
abbrev Seat:=z.stage.RowLabel r×z.stock.slot
abbrev aperture {r} (v:z.Seat r):=z.stage.site v.1.2 (z.stock.color v.2)
def xF := ∑ᶠ v:z.Seat r,(z.aperture v).mass
abbrev Song:=z.Seat r->z.Rod
variable {r}
lemma rows:(Nat.card z.Rows:ℝ)=z.rods:=by
 rw [Nat.card_prod,Nat.card_eq_fintype_card (α:=Arch z.K),NumberField.Embeddings.card,
  Nat.cast_mul,mul_comm]
 rfl
lemma zu9 (v:z.Seat r):z.dial.eps^100<=(z.aperture v).mass :=
 z.stage.site_lower ..
variable (r)
lemma qEF :
  z.stage.W=z.rods*(∑ᶠ a,z.stage.ω (z.stock.color a)):=by
 rw [Stage.W,FSum.prod]
 simp only [FSum.const, <- mul_finsum]
 have e:(Nat.card z.stage.D:ℝ)=z.stage.ratio*z.rods:=by
  change (Nat.card (z.Pad×z.Rows):ℝ)=_
  rw [Nat.card_prod,Nat.card_fin,Nat.cast_mul,rows];rfl
 rw [e,mul_assoc,mul_div_cancel_left₀ _ z.stage.ratio_pos.ne']
 rfl
lemma qgi :
  z.xF r*z.rods=Nat.card (z.stage.RowLabel r)*z.stage.W:=by
 rw [qEF,xF,FSum.prod,FSum.comm]
 simp only [aperture]
 have labs (j:z.stock.slot) :
   (∑ᶠ i:z.stage.RowLabel r,(z.stage.site i.2 (z.stock.color j)).mass) =
   Nat.card (z.stage.RowLabel r)*z.stage.ω (z.stock.color j):=z.stage.labs_mass r _
 simp_rw [labs]
 rw [← mul_finsum]
 ring
lemma VR :
  z.xF r*z.par=z.stage.E r:=by
 rw [par,← mul_assoc,qgi]
 rw [mul_comm]
 unfold Stage.E
 rw [mul_assoc];rfl
lemma qgh :
  z.xF r*z.rent=z.stage.Z r:=by
 rw [rent,← mul_assoc,VR];rfl
lemma Rt:0<z.xF r:=by
 have h:=z.stage.E_pos r
 rw [← VR] at h
 exact pos_of_mul_pos_left h (mul_nonneg z.mH.le (by positivity))
end Scenery
end Casting
namespace Casting
open OAI.NumberTheory.RankCircuits Square
namespace Scenery
open DeskTheory
variable {z:Scenery} {I:Type} [Fintype I] {s:I->Stamp} {x:ℝ}
set_option maxRecDepth 8900 in
lemma Reach.still [PrismAPI] [Spectrum.WAPI] [Laws z.theater.P]
   (r:z.Reach s x) (extraA:z.kit.surcharge<=z.N)
   {α:Type} {d:Desk z.theater.P α} {f:α->z.Rod}
   (tag:∀ i,z.qAo d (s i) f)
   (soft:∀ a,z.Soft x (f a)) :
   d.H f<=z.rods*z.dial.eps^101:=by
 classical
 have ep:=z.dial.eps_pos
 rcases lt_or_ge x z.fold with h|h
 · rw [show f=λ _=>0 from funext (λ _=>z.soft_zero h (soft _)),Desk.H,d.ctx.ent_const]
   exact mul_nonneg z.mH.le (by positivity)
 have sp:0<=z.kit.surcharge+z.n*(x-z.fold):=add_nonneg z.kit.surcharge_nonneg (mul_nonneg (by positivity) (by linarith))
 have be:=(mul_le_mul_of_nonneg_right r.breadth ep.le).trans (Wharf.beat z.dial)
 have ee:=(mul_le_mul_of_nonneg_right
   (Frost.qxa _ _) ep.le).trans be
 have size:1<=(z.N:ℝ)^2:=one_le_pow₀ (le_trans (by norm_num) z.dial.N_large)
 have trim:Frost.qdc z.kit (z.n*(x-z.fold)) f:=soft
 have sum:=low_strict ⟨_,ep,Wharf.small z.dial⟩ Zeta.basic r.separate
   (x:=d) (f:=f)
   (λp j=>tag p.1 p.1.2 p.2 j)
   sp trim.width be ee size (by
    apply le_trans _ r.total
    rw [mul_sub,mul_sub]
    have wage:=Wharf.room z.dial
    change z.N+7+(z.N:ℝ)^2+z.n*(z.N*(z.N*(2*z.trim)))<=z.n*z.fold at wage
    linarith only [wage,extraA])
 have t:=sum.trans (mul_le_mul_of_nonneg_left (Wharf.wage z.dial) (by positivity))
 rw [← Nat.card_eq_fintype_card,mul_left_comm (Nat.card z.L:ℝ),mul_assoc] at t
 have t':=le_of_mul_le_mul_left t (by dsimp;positivity)
 unfold rods
 rw [mul_assoc]
 exact (inv_mul_le_iff₀ (show 0<z.deg by
   unfold deg;exact_mod_cast Module.finrank_pos)).mp t'
end Scenery
end OAI.NumberTheory.EllipticRank.Casting
end
