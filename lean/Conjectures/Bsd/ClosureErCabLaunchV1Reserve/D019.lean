import Conjectures.Bsd.ClosureErCabLaunchV1Reserve.D017
import Conjectures.Bsd.ClosureErCabLaunchV1Reserve.D018
import Conjectures.Bsd.ClosureErCabLaunchV1Reserve.D016
import Conjectures.Bsd.ClosureP03TowerExistence.Cohomology
import Conjectures.Bsd.LfunctionRational.Part65
import Conjectures.Bsd.ShaAvInitP269ErhDedekindZeta.SharedCompound
import Conjectures.Bsd.ClosureErVerbatimHxArchiveW28Reserve
section
-- SPDX-License-Identifier: Apache-2.0
-- openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2
-- Selected terms adapted from Yao Xu, cadamcat/tate-shafarevich-finiteness-lean4 at 7f684fc5d47bc2c0db67b59a84d9485c237994bf
open OAI.NumberTheory.RankCircuits.NSA renaming legal_auto → lA, legal_fun → lF, plot_fun → pF
open OAI.NumberTheory.RankCircuits.NSA.Plot renaming app → pA
section
open OAI.NumberTheory.RankCircuits.NSA
open ShelfModel Transfer Filter
universe u v w
variable {A: Obj.{u}} {B: Obj.{v}} {C: Obj.{w}}
private theorem p68ifst: IsInternal (@ifst A B):=by
 obtain ⟨_,_,_,a,b⟩:=pair_rep_hy A B
 obtain ⟨f,h⟩:=(rep_arr (rep_prod a b) a).exists_represented (fun _ x=>x.1)
 refine ⟨f,funext fun x=>?_⟩
 obtain ⟨r,_,e⟩:=(rep_prod a b).exists_rep x
 exact ((rep_ifst (a.reidx r) (b.reidx r) e).eq_iff
  (rep_ieval (rep_prod (a.reidx r) (b.reidx r)) (a.reidx r) (h.reidx r) e)).mpr (Eventually.of_forall fun _=>rfl)
private theorem p68isnd: IsInternal (@isnd A B):=by
 obtain ⟨_,_,_,a,b⟩:=pair_rep_hy A B
 obtain ⟨f,h⟩:=(rep_arr (rep_prod a b) b).exists_represented (fun _ x=>x.2)
 refine ⟨f,funext fun x=>?_⟩
 obtain ⟨r,_,e⟩:=(rep_prod a b).exists_rep x
 exact ((rep_isnd (a.reidx r) (b.reidx r) e).eq_iff
  (rep_ieval (rep_prod (a.reidx r) (b.reidx r)) (b.reidx r) (h.reidx r) e)).mpr (Eventually.of_forall fun _=>rfl)
private theorem p68pair {f:A→B} {g:A→C} (p:IsInternal f) (q:IsInternal g):
  IsInternal (fun x=>ipair (f x) (g x)):=by
 obtain ⟨f,rfl⟩:=p
 obtain ⟨g,rfl⟩:=q
 obtain ⟨j,_,_,a,b⟩:=pair_rep_hy A B
 obtain ⟨r,_,c⟩:=(rep_std j (Type w)).exists_rep C
 obtain ⟨t,y,h⟩:=(rep_arr (a.reidx r) (b.reidx r)).exists_rep f
 obtain ⟨s,z,k⟩:=(rep_arr ((a.reidx r).reidx t) (c.reidx t)).exists_rep g
 have a:=((a.reidx r).reidx t).reidx s
 have b:=((b.reidx r).reidx t).reidx s
 have c:=(c.reidx t).reidx s
 obtain ⟨F,e⟩:=(rep_arr a (rep_prod b c)).exists_represented (fun i x=>(y (s i) x,z i x))
 refine ⟨F,funext fun x=>?_⟩
 obtain ⟨l,_,u⟩:=a.exists_rep x
 have a:=a.reidx l
 have b:=b.reidx l
 have c:=c.reidx l
 exact ((rep_ipair b c (rep_ieval a b ((h.reidx s).reidx l) u)
  (rep_ieval a c (k.reidx l) u)).eq_iff (rep_ieval a (rep_prod b c) (e.reidx l) u)).mpr
  (Eventually.of_forall fun _=>rfl)
private theorem p68curry (f:Arr (ProdObj A B) C):
  ∃ k:Arr A (Arr B C),∀ x y,k x y=f (ipair x y):=by
 obtain ⟨j,_,_,a,b⟩:=pair_rep_hy A B
 obtain ⟨r,_,c⟩:=(rep_std j (Type w)).exists_rep C
 obtain ⟨t,y,h⟩:=(rep_arr (rep_prod (a.reidx r) (b.reidx r)) c).exists_rep f
 have a:=(a.reidx r).reidx t
 have b:=(b.reidx r).reidx t
 have c:=c.reidx t
 obtain ⟨k,e⟩:=(rep_arr a (rep_arr b c)).exists_represented (fun i x z=>y i (x,z))
 refine ⟨k,fun x z=>?_⟩
 obtain ⟨s,_,p⟩:=a.exists_rep x
 obtain ⟨l,_,q⟩:=(b.reidx s).exists_rep z
 have a:=(a.reidx s).reidx l
 have b:=(b.reidx s).reidx l
 have c:=(c.reidx s).reidx l
 have p:=p.reidx l
 exact ((rep_ieval b c (rep_ieval a (rep_arr b c) ((e.reidx s).reidx l) p) q).eq_iff
  (rep_ieval (rep_prod a b) c ((h.reidx s).reidx l) (rep_ipair a b p q))).mpr (Eventually.of_forall fun _=>rfl)
end
section
open OAI.NumberTheory.RankCircuits.NSA
open ShelfModel Transfer Filter
universe u v w
variable {A:Obj.{u}} {B:Obj.{v}} {C:Obj.{w}}
private theorem p68eval {f:A→Arr B C} {g:A→B} (hf:IsInternal f) (hg:IsInternal g):
  IsInternal (fun x=>f x (g x)):=by
 obtain ⟨f,rfl⟩:=hf
 obtain ⟨g,rfl⟩:=hg
 obtain ⟨j,_,_,a,b⟩:=pair_rep_hy A B
 obtain ⟨r,_,c⟩:=(rep_std j (Type w)).exists_rep C
 obtain ⟨t,y,h⟩:=(rep_arr (a.reidx r) (rep_arr (b.reidx r) c)).exists_rep f
 obtain ⟨s,z,k⟩:=(rep_arr ((a.reidx r).reidx t) ((b.reidx r).reidx t)).exists_rep g
 have a:=((a.reidx r).reidx t).reidx s
 have b:=((b.reidx r).reidx t).reidx s
 have c:=(c.reidx t).reidx s
 obtain ⟨F,e⟩:=(rep_arr a c).exists_represented (fun i x=>y (s i) x (z i x))
 refine ⟨F,funext fun x=>?_⟩
 obtain ⟨l,_,u⟩:=a.exists_rep x
 have a:=a.reidx l
 have b:=b.reidx l
 have c:=c.reidx l
 exact ((rep_ieval b c (rep_ieval a (rep_arr b c) ((h.reidx s).reidx l) u)
  (rep_ieval a b (k.reidx l) u)).eq_iff (rep_ieval a c (e.reidx l) u)).mpr (Eventually.of_forall fun _=>rfl)
private theorem p68pred {I:Obj} {f g:I→fixed ℝ} (h:IsInternal f) (k:IsInternal g)
  (p:ℝ→ℝ→Prop): IsPredicate (fun i=>Truth (Lift.map₂ p (f i) (g i))):=by
 obtain ⟨f,rfl⟩:=h
 obtain ⟨g,rfl⟩:=k
 obtain ⟨j,_,a⟩:=exists_rep_hy I
 obtain ⟨r,x,b⟩:=(rep_arr a (rep_std j ℝ)).exists_rep f
 obtain ⟨s,y,c⟩:=(rep_arr (a.reidx r) (rep_std r.stage ℝ)).exists_rep g
 have a:=(a.reidx r).reidx s
 obtain ⟨q,d⟩:=(rep_arr a (rep_std s.stage Prop)).exists_represented (fun i u=>p (x (s i) u) (y i u))
 refine ⟨q,fun i=>?_⟩
 obtain ⟨l,z,e⟩:=a.exists_rep i
 have a:=a.reidx l
 exact (rep_truth (Lift.rep_map₂ p (rep_ieval a (rep_std _ ℝ) ((b.reidx s).reidx l) e)
  (rep_ieval a (rep_std _ ℝ) (c.reidx l) e))).trans (rep_truth (rep_ieval a (rep_std _ Prop) (d.reidx l) e)).symm
end
namespace OAI.NumberTheory
noncomputable section
namespace EllipticRank.Low
open RankCircuits
open NSA Growth HX
open Obj Cable
namespace Shoot
section
open OAI.NumberTheory.RankCircuits.NSA
open ShelfModel Transfer Transfer.Prog Filter
private theorem p68tick {n:fixed ℕ}:IsInternal (@tick n):=by
 obtain ⟨j,u,h⟩:=exists_rep_hy n
 obtain ⟨f,b⟩:=(rep_arr (rep_hfin h) (rep_std j ℝ)).exists_represented (fun _ x=>(x.val:ℝ))
 refine ⟨f,funext fun x=>?_⟩
 obtain ⟨r,y,k⟩:=(rep_hfin h).exists_rep x
 have a:Rep r.stage (tick x) (fun i=>(y i).val:Sample→ℝ):=by
  unfold tick
  exact rep_read _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ models_empty (h.reidx r)) k)
 exact (a.eq_iff (rep_ieval (rep_hfin (h.reidx r)) (rep_std _ ℝ) (b.reidx r) k)).mpr (Eventually.of_forall fun _=>rfl)
private theorem p68prev {n:fixed ℕ}:IsInternal (@prev n):=by
 obtain ⟨j,u,h⟩:=exists_rep_hy n
 let d {m:ℕ} (x:Fin m):Fin m:=⟨if x.val=0 then m-1 else x.val-1,by split <;> omega⟩
 obtain ⟨f,b⟩:=(rep_arr (rep_hfin h) (rep_hfin h)).exists_represented (fun _=>d)
 refine ⟨f,funext fun x=>?_⟩
 obtain ⟨r,y,k⟩:=(rep_hfin h).exists_rep x
 have a:Rep r.stage (prev x) (fun i=>d (y i)):=by
  unfold prev
  exact rep_read _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ models_empty (h.reidx r)) k)
 have c:=rep_hfin (h.reidx r)
 exact (a.eq_iff (rep_ieval c c (b.reidx r) k)).mpr (Eventually.of_forall fun _=>rfl)
variable {n:fixed ℕ} {I:Obj} {i j:I→HFin n}
private theorem p68le (p:IsInternal i) (q:IsInternal j):IsPredicate (fun u=>tick (i u)≤tick (j u)):=
 p68pred (p68tick.comp p) (p68tick.comp q) (·≤·)
private theorem p68zero (p:IsInternal i):IsPredicate (fun u=>tick (i u)=0):=by
 have h:∀ a:fixed ℝ, Truth (Lift.map₂ (·=·) a 0) ↔ a=0:=by
  intro a
  obtain ⟨j,_,b⟩:=exists_rep_hy a
  exact (rep_truth (Lift.rep_map₂ (·=·) b (rep_std j (0:ℝ)))).trans (b.eq_iff (rep_std j (0:ℝ))).symm
 simpa only [h] using p68pred (p68tick.comp p) (isInternal_const I (0:fixed ℝ)) (·=·)
end
variable {r:Reel} {q:Cold r.C} (s:Shoot q) {a b:r.sig.Wire}
open Classical
def Rising (U:Film s.hall a):=
 ∀ ⦃i j⦄,tick i≤tick j→U.frame i≤U.frame j
set_option synthInstance.maxSize 2048 in
def lag (U:Film s.hall a):Film s.hall a:=
 ⟨fun j=>if tick j=0 then ⊥ else U.still (prev j),fun I=>pF fun J _ x _=>plot_ite (pA (pA (pA (legal_internal_eq J) (lA (fixed ℝ) J)) (pA (legal_tick J) ‹Plot x›))
   (lA 0 J)) (pA (Sub.legal_bot J) (pA (pA (Hall.legal_room (hall s) J) (lA a J)) ‹Plot x›)) (pA (pA (pA (Film.legal_still_fn J)
   (lA a J)) (lA U J)) (pA (legal_prev J) ‹Plot x›))⟩
theorem still_lag (U:Film s.hall a) (j) :
 (s.lag U).still j=if tick j=0 then ⊥ else U.still (prev j):=rfl
theorem frame_lag (U:Film s.hall a) (j) :
  (s.lag U).frame j=if tick j=0 then (bay a).den else U.frame (prev j):=by
 rw [Film.frame,still_lag]
 split <;> rfl
variable {U:Film s.hall a}
theorem rise_lag (h:s.Rising U):s.Rising (s.lag U):=by
 intro i j le
 rw [frame_lag,frame_lag]
 split
 · split; exact le_rfl
   exact U.lo _
 · rename_i hi
   have hj:tick j≠0:=ne_of_gt ((lt_of_le_of_ne (bounds i).1 (Ne.symm hi)).trans_le le)
   rw [ite_eq_right hj]
   apply h; linarith [tick_prev hi,tick_prev hj]
theorem delay (h:s.Rising U):(s.lag U).Same s.meter U:=by
 have e:(HX.LeAt (s.meter.zoom ⊤) ((s.lag U).montage) (U.montage)):=by
  apply LeAt.of_le
  rw [← Sub.zone_le,Film.montage_zone,Film.montage_zone]
  refine Zone.pi_mono (hW:=fun I=>pF fun J _ x _=>lA (core a) J) (hV:=fun I=>pA (pA (Film.legal_frame I) (lA a I)) (lA U I)) ?_
  intro j; rw [frame_lag]
  split
  · exact U.lo _
  · rename_i w; apply h; linarith [tick_prev w]
 refine ⟨e,(Film.detect e _).mpr ?_⟩
 rw [vanish_top,sub_eq_zero]
 obtain ⟨k,w⟩:=s.lag_sum (f:=fun j=>(U.still j).dim)
  (g:=fun j=>((s.lag U).still j).dim) (fun I=>pF fun J _ x _=>pA (pA (Sub.legal_dim J) (pA (pA (Hall.legal_room (hall s) J) (lA a J)) ‹Plot x›)) (pA (pA (Plot.app
    (Film.legal_still_fn J) (lA a J)) (lA U J)) ‹Plot x›)) (fun I=>pF fun J _ x _=>pA (pA (Sub.legal_dim J) (pA (pA (Hall.legal_room (hall s) J) (lA a J)) ‹Plot x›))
  (pA (pA (pA (Film.legal_still_fn J) (lA a J)) (lA (lag s U) J)) ‹Plot x›))
  (fun j=>by rw [still_lag]; split; exact Sub.dim_bot; rfl)
 have sl:=s.thin_slice ((s.bay_size a).of_le (U.still k).dim_nonneg (Sub.dim_mono le_top))
 rw [← add_zero ((s.lag U).len s.meter)]
 apply U.span_dim.eq ((s.lag U).span_dim.add sl)
 rw [Film.montage,Film.montage,Sub.dim_pi (hA:=fun I=>pA (Hall.legal_room (hall s) I) (lA a I))
  (hU:=fun I=>pA (pA (Film.legal_still_fn I) (lA a I)) (lA U I)) U.still,Sub.dim_pi (hA:=fun I=>pA (Hall.legal_room (hall s) I) (lA a I))
  (hU:=fun I=>pA (pA (Film.legal_still_fn I) (lA a I)) (lA (lag s U) I)) (s.lag U).still]
 exact w.symm
set_option synthInstance.maxSize 2048 in
def spool:Spool s.hall where
 compiler:=q.toCompiler
 budget:=s.budget
 cap:=s.start+16+64*(s.n:(NSA.fixed ℝ))
 pos:=s.pos_budget
 capped j:=by unfold budget; linarith [(bounds j).2]
 cap_nonneg:=by
  have:0≤(s.n:(NSA.fixed ℝ)):=trop_hnatCast _
  linarith [s.nonneg]
 wall:=s.wall
 Script:=s.Rising
 bot:=by intro _ i j _; exact le_rfl
 top:=by intro _ i j _; exact le_rfl
 image f h _ _ le:=by
  rw [Film.frame_image,Film.frame_image]
  exact sup_le_sup (Zone.image_mono _ (h le)) le_rfl
 ker f h _ _ le:=by
  rw [Film.frame_ker,Film.frame_ker]
  intro z x; simp only [Zone.mem_whereIn]
  exact fun k=>⟨h le k.1,k.2⟩
 prod h k _ _ le:=by
  rw [Film.frame_prod,Film.frame_prod]
  intro z x w; have hx:=Zone.mem_prod.mp w
  exact Zone.mem_prod.mpr ⟨h le hx.1,k le hx.2⟩
 pi {I} _ {A U} hA hU h i j le:=by
  rw [Film.frame_pi hA hU,Film.frame_pi hA hU]
  exact Zone.pi_mono (fun t=>h t le)
    (lF fun _ _ e=>legal_core.map (hA.map e))
    (lF fun _ _ e=>((Film.legal_frame.map (hA.map e)).app (hU.map e)).app (lA j).plot)
 lag:=s.lag
 lag_script:=s.rise_lag
 lag_rush b run _ g hg j hj:=by
  obtain ⟨j,rfl⟩:=hj
  refine q.piece (fun k=>tick (j k)=0) (p68zero (isInternal_arr j)) ?_ ?_
    (b g hg _ (isInternal_arr j)) (run g hg (fun k=>prev (j k)) (p68prev.comp (isInternal_arr j)))
  · intro k h; rw [frame_lag,ite_eq_left h]; exact ⟨rfl,le_rfl⟩
  · intro k h; rw [frame_lag,ite_eq_right h]; refine ⟨rfl,?_⟩
    unfold budget; linarith [tick_prev h]
end Shoot
end EllipticRank.Low
end
noncomputable section
namespace EllipticRank.Low
open RankCircuits
open NSA Growth HX
local instance {G:Scale} {I:NSA.Obj} [h:G.Small I]:(⊤: Obs G).q.Small I:=topSmall
variable {r:Reel} {h:Hall r} {a b c:r.sig.Wire}
open Obj Cable
variable {t:Tune r.G r.L}
namespace Spool
variable {s:Spool h}
section
open Extend
variable {I:NSA.Obj.{3}} {D:I→NSA.Obj.{0}} {A: ∀ i,D i→ r.sig.Wire}
def Round (s:Spool h) (U: ∀ i k,Film h (A i k)):=
 ∀ ⦃K:NSA.Obj.{3}⦄ (u:K→I),IsInternal u →
  ∀ k: ∀ x,D (u x),Boxed k→s.Stock (fun x=>U (u x) (k x))
theorem round_choose (d:IsInternal D)
   (R: ∀ i k,Film h (A i k)→Prop)
   (H: ∃ V,s.Stock V ∧ ∀ i:Extend D,R (index i) (d.slot i) (V i)) :
   ∃ U,s.Round U ∧ ∀ i k,R i k (U i k):=by
 obtain ⟨V,hV,g⟩:=H
 let U: ∀ i k,Film h (A i k):=d.curry V
 refine ⟨U,?_,?_⟩
 · intro K u hu k hk
   let Goal (p:K→Σ i,D i):=s.Stock (fun x=>U (p x).1 (p x).2)
   change Goal (fun x=>⟨u x,k x⟩)
   rw [← funext (fun x=>d.slot_pair (u x) (k x))]
   dsimp [Goal,U]
   simp only [IsInternal.curry_slot]
   exact hV.pull _ (d.pair_internal hu hk)
 · rw [d.forall_slot]
   simpa only [U,IsInternal.curry_slot] using g
variable {U: ∀ i k,Film h (A i k)}
theorem Round.legal (hU:s.Round U) (i) (hA:Legal (A i)):Legal (U i):=by
 apply lF; intro K k hk
 exact plot_iff_legal.mpr ((hU (fun _=>i) (isInternal_const _ i) k hk.asLegal.isBoxed).legal (lF fun _ _ e=>hA.map (hk.asLegal.map e)))
theorem Round.script_pi (hU:s.Round U) (i) [r.L.Small (D i)] (hA:Legal (A i)) :
  s.Script (Film.pi (U i)):=
 s.pi hA (hU.legal i hA) (fun k =>
  (hU (fun _:Probe.solo=>i) (isInternal_const _ i) (fun _=>k)
   ((isInternal_const ..).boxed)).script (std PUnit.unit))
end
theorem lag_pi {I:NSA.Obj.{3}} {P:Probe} (g:I→P) (hg:IsInternal g)
  {D:P→NSA.Obj.{0}} [∀ p,r.L.Small (D p)]
  (A: ∀ p,D p→ r.sig.Wire) (hD:Legal D) (hA:Legal A)
  {U: ∀ i k,Film h (A (g i) k)}
  (hU:s.Round U) :
  s.Stock (fun i=>s.lag (Film.pi (U i))):=
 lag_stock (hA:=fun I=>pF fun J _ x _=>pA (pA (pA (Knobs.Coherent.legal_pi J) (pA (hD J) ‹Plot x›)) (plot_proof fun i=>arLow)) (pA (hA J) ‹Plot x›)) g (fun p=>Knobs.pi (A p))
  (Rush.pi (hD:=fun I=>hD I) (hA:=fun I=>hA I) g A U (fun u hu k hk=>(hU u hu k hk).rush)
    (fun i=>hU.legal i (fun I=>pA (hA I) (lA (g i) I))) s.pos hg)
  (by intro; linarith) (fun i=>hU.script_pi i (fun I=>pA (hA I) (lA (g i) I))) hg
theorem round_joint [Ready s t]
  {P:Probe} {D:P→NSA.Obj.{0}} [∀ p,Testable (D p)]
  {A: ∀ p,D p→ r.sig.Wire} {U: ∀ p k,Film h (A p k)}
  (hD:Legal D) (hA:Legal A) (hU:Legal U)
  (all: ∀ p k,s.Dubs t (U p k)) :
  ∃ V: ∀ p k,Film h (A p k),s.Round V ∧ ∀ p k,(V p k).Same t (U p k):=by
 have d:=hD.internal
 have l:=d.boxed_slot.legal
 have l':=d.index_internal.legal
 exact round_choose d (fun i k v=>v.Same t (U i k)) (Ready.joint (U:=fun p=>U (Extend.index p) (d.slot p)) (P:=⟨_,d.testable_extend⟩)
  (fun I=>pF fun J _ x _=>pA (pA (hA J) (pA (l' J) ‹Plot x›)) (pA (l J) ‹Plot x›)) (fun I=>pF fun J _ x _=>pA (pA (hU J) (pA (l' J) ‹Plot x›)) (Plot.app
    (l J) ‹Plot x›)) (fun p=>all _ _))
variable [Sized h t] [Ready s t]
theorem Cheap.io {U:Film h a} (hU:s.Cheap U) (f:r.sig.Arr a b) :
  s.Cheap (s.lag (U.image f))∧s.Cheap (s.lag (U.ker f)):=
 lag_io (fun i:Probe.solo=>i) (fun _=>a) (fun _=>b) (fun _=>f)
  hU (⟨iid _,funext fun x=>(iid_apply x).symm⟩)
  (lF fun _ _ _=>(lA a).plot) (lF fun _ _ _=>(lA b).plot)
  (lF fun _ _ _=>(lA f).plot)
theorem Dubs.io {U:Film h a} (hU:s.Dubs t U) (f:r.sig.Arr a b) :
   s.Dubs t (U.image f)∧s.Dubs t (U.ker f):=
 let ⟨_,hX,e⟩:=hU
 ⟨⟨_,(hX.io f).1,(Ready.lag (s.image f hX.script)).trans (e.image f)⟩,
  ⟨_,(hX.io f).2,(Ready.lag (s.ker f hX.script)).trans (e.ker f)⟩⟩
set_option synthInstance.maxSize 2048 in
def bill (s:Spool h) (t:Tune r.G r.L) [Sized h t] [Ready s t]:Playbill h t where
 OK:=s.Dubs t
 sat e k:=k.of_same e
 bot:=s.cheap_bot.dubs
 top:=s.cheap_top.dubs
 image f hU:=(hU.io f).1
 ker f hU:=(hU.io f).2
 prod {a b U V} hU hV:=by
  obtain ⟨X,hX,e⟩:=hU; obtain ⟨Y,hY,f⟩:=hV
  exact ⟨_,lag_prod (fun i:Probe.solo=>i) (fun _=>a) (fun _=>b) hX hY (⟨iid _,funext fun x=>(iid_apply x).symm⟩)
   (lF fun _ _ _=>(lA a).plot) (lF fun _ _ _=>(lA b).plot),
   (Ready.lag (s.prod hX.script hY.script)).trans (e.prod f)⟩
 pi {I} _ {A U} hA hU k:=by
  letI : Testable I:=Scale.Small.testable r.L _
  have d:Legal (fun _:Probe.solo=>I):=lF fun _ _ _=>(lA I).plot
  have a:Legal (fun _:Probe.solo=>A):=lF fun _ _ _=>hA.plot
  have u:Legal (fun _:Probe.solo=>U):=lF fun _ _ _=>hU.plot
  obtain ⟨V,hV,e⟩:=round_joint (s:=s) (t:=t) (U:=fun _:Probe.solo=>U) d a u (fun _=>k)
  let j:(Probe.solo:NSA.Obj):=std PUnit.unit
  exact ⟨_,(lag_pi (fun i:Probe.solo=>i) ⟨iid _,funext fun x=>(iid_apply x).symm⟩
    (fun _=>A) d a hV).cheap j,
   (Ready.lag (hV.script_pi j hA)).trans (Film.Same.pi hA (hV.legal j hA) hU (e j))⟩
 Stock:=s.Stock
abbrev low (s:Spool h) (t:Tune r.G r.L) [Sized h t] [Ready s t]:HX r.L r.sig:=
 (s.bill t).theater
end Spool
end EllipticRank.Low
end
noncomputable section
namespace EllipticRank.Low
open RankCircuits
open NSA Growth HX
open Obj Cable
namespace Shoot
variable {r:Reel} {q:Cold r.C} (s:Shoot q) {a b:r.sig.Wire}
local instance {G:Scale} {I:NSA.Obj} [h:G.Small I]:(⊤: Obs G).q.Small I:=topSmall
def mask (Y:s.J→ r.C.Zone (core a)) (j k:s.J):=
 if tick k≤tick j then Y k else ⊥
set_option synthInstance.maxSize 2048 in
theorem legal_mask:Legal (@mask r q s):=by
 refine lF fun _ _ ha=>pF fun _ d _ y=>pF fun _ t _ j=>pF fun _ e _ k=>?_
 exact plot_ite (legal_truth.map (Lift.plot_map₂ (fun a b:ℝ=>a≤b)
  (legal_tick.map k) (legal_tick.map (j.reindex e))))
  (((y.reindex t).reindex e).app k)
  (Zone.legal_bot.map (legal_core.map (((ha.reindex d).reindex t).reindex e)))
def plate (Y:s.J→ r.C.Zone (core a)) (j:s.J):=
 (Zone.pi (s.mask Y j)).image (Knobs.codiag _ _)
theorem legal_plate:Legal (@plate r q s):=by
 refine lF fun _ _ ha=>pF fun _ d _ y=>pF fun J t _ j=>?_
 have a:=(ha.reindex d).reindex t
 have c:=legal_core.map a
 have cm:=((s.legal_mask.map a).app (y.reindex t)).app j
 have hJ:=lA s.J J
 have cp:=((Knobs.legal_codiag.map hJ).app (plot_proof fun _=>@Sig.arity _ r.K _ s.small)).app c
 refine (((Zone.legal_image.map ?_).app c).app ?_).app cp
 · exact ((Knobs.Coherent.legal_pi.map hJ).app (plot_proof fun _=>@Sig.arity _ r.K _ s.small)).app
    (pF fun _ e _ _=>c.reindex e)
 · exact (((Zone.legal_pi.map hJ).app (plot_proof fun _=>s.small)).app
    (pF fun _ e _ _=>c.reindex e)).app cm
set_option synthInstance.maxSize 2048 in
def develop (Y:s.J→ r.C.Zone (core a)) (hY:Legal Y):Film s.hall a:=
 Film.showFrames (fun j=>(s.plate Y j ⊓ (bay a).num) ⊔ (bay a).den)
  (fun I=>pF fun J _ x _=>pA (pA (pA (Zone.legal_sup J) (lA (core a) J)) (pA (pA (pA (Zone.legal_inf J) (lA (core a) J)) (pA (pA (Plot.app
   (legal_plate s J) (lA a J)) (hY J)) ‹Plot x›)) (lA (bay a).num J))) (lA (bay a).den J)) (fun _=>le_sup_right) (fun _=>sup_le inf_le_right (bay a).le)
theorem develops {Y:s.J→ r.C.Zone (core a)} (hY:Legal Y) :
  s.Rising (s.develop Y hY):=by
 intro i j le
 have m (k):s.mask Y i k≤ s.mask Y j k:=by
  unfold mask; split
  · rename_i h; rw [ite_eq_left (h.trans le)]
  · exact bot_le
 have p:s.plate Y i≤ s.plate Y j:=Zone.image_mono _ (Zone.pi_mono m
  (lF fun _ _ _=>(lA (core a)).plot)
  (((s.legal_mask.app (lA a)).app hY).app (lA j)))
 exact sup_le_sup (inf_le_inf p le_rfl) le_rfl
theorem le_plate {Y:s.J→ r.C.Zone (core a)} (hY:Legal Y) (j) :
   Y j≤ s.plate Y j:=by
 refine Zone.le_iff.mpr fun x hx=>Zone.mem_image.mpr
   ⟨r.C.act (Knobs.single (fun _=>core a) j) x,?_,?_⟩
 · have l:Legal (fun _:s.J=>core a):=lF fun _ _ _=>(lA (core a)).plot
   rw [Zone.mem_pi l (((s.legal_mask.app (lA a)).app hY).app (lA j))]
   intro i; by_cases e:i=j
   · subst i; rw [Pin.eval_act_single_self l,mask,ite_eq_left le_rfl]
     exact hx
   · rw [Pin.eval_act_single_of_ne e l]; simp
 · rw [← HX.act_comp,Knobs.Coherent.codiag_single,HX.act_id]
theorem positive {Y:s.J→ r.C.Zone (core a)} (hY:Legal Y)
  {U:Film s.hall a} (e:Y=U.frame) (h:s.Rising U) :
  s.develop Y hY=U:=by
 subst Y
 apply Film.byFrame
 intro j
 have e:s.plate U.frame j=U.frame j:=by
  refine le_antisymm ?_ (s.le_plate hY j)
  refine le_trans ?_ (Zone.image_codiag_le s.J (U.frame j))
  refine Zone.image_mono _ (Zone.pi_mono (fun k=> ?_)
    (lF fun _ _ _=>(lA (core a)).plot)
    (lF fun _ _ _=>(lA (U.frame j)).plot))
  unfold mask; split
  · exact h ‹_›
  · exact bot_le
 change (s.plate U.frame j ⊓ _ ⊔ _)=_
 rw [e]
 erw [inf_eq_left.mpr (U.hi j),sup_eq_left.mpr (U.lo j)]
set_option synthInstance.maxSize 2048 in
def Negative {I:NSA.Obj.{3}} {A:I→ r.sig.Wire}
  (Y: ∀ i,s.J→ r.C.Zone (core (A i))):Prop:=
 ∀ ⦃K:NSA.Obj.{3}⦄ (u:K→I),IsInternal u →
  ∀ j:K→s.J,IsInternal j →
   q.Fast (fun k=>s.budget (j k)) (fun k=>Y (u k) (j k))
theorem leg {I:NSA.Obj.{3}} {A:I→ r.sig.Wire}
  {Y: ∀ i,s.J→ r.C.Zone (core (A i))} (hY:s.Negative Y) (i) :
  Legal (Y i):=by
 apply lF; intro P j hj
 exact plot_iff_legal.mpr (hY (fun _=>i) (isInternal_const _ i) j hj.internal).legal
set_option maxHeartbeats 750000 in
theorem stock {I:NSA.Obj.{3}} {P:Probe} (g:I→P) (A:P→ r.sig.Wire)
  {Y: ∀ i,s.J→ r.C.Zone (core (A (g i)))} (hY:s.Negative Y)
  (hg:IsInternal g) (hA:Legal A) :
  s.spool.Stock (fun i=>s.lag (s.develop (Y i) (s.leg hY i))):=by
 refine Spool.lag_stock g A ?_ (fun _=>le_rfl) (fun _=>s.develops _) hg hA
 intro K u hu j hj
 have ca:Legal (fun p=>core (A p)):=lF fun _ _ w=>legal_core.map (hA.map w)
 have cj:Legal (fun _:P=>s.J):=lF fun _ _ _=>(lA s.J).plot
 have cw:Legal (fun p (_:s.J)=>core (A p)):=lF fun _ _ w=>pF fun _ u _ _=>(ca.map w).reindex u
 have pile:=q.toCompiler.fast_pi _
  (fun p (_:s.J)=>core (A p)) (fun k=>s.mask (Y (u k)) (j k))
  (fun k=>s.pos_budget (j k))
  (by
    intro M v hv k hk
    refine q.piece (fun m=>tick (k m)≤tick (j (v m))) ?_ ?_ ?_
      (hY _ (hu.comp hv) k hk.internal)
      ((q.bot (a:=fun p=>core (A p)) ca).pull _ (hg.comp (hu.comp hv)))
    · exact p68le hk.internal (hj.comp hv)
    · intro m e; exact ⟨ite_eq_left e,s.old e⟩
    · intro m e; exact ⟨ite_eq_right e,s.pos_budget _⟩) (hg.comp hu) cj cw
 have push:=pile.image _ _ (fun p=>core (A p)) (fun _=>Knobs.codiag _ _) (hg.comp hu)
  (lF fun _ _ e=>((Knobs.Coherent.legal_pi.map (cj.map e)).app
    (plot_proof fun _=>@Sig.arity _ r.K _ s.small)).app (cw.map e)) ca
  (lF fun _ _ e=>((Knobs.legal_codiag.map (cj.map e)).app
    (plot_proof fun _=>@Sig.arity _ r.K _ s.small)).app (ca.map e))
 have hi:=(s.wall hA).2 _ (hg.comp hu) j hj
 have lo:=(s.wall hA).1 _ (hg.comp hu) j hj
 have restrict:=push.inf _ (fun p=>core (A p)) (hi.relax (by intro; linarith)) (hg.comp hu) ca
 have final:=restrict.sup _ (fun p=>core (A p)) (lo.relax (by intro; linarith)) (hg.comp hu) ca
 exact final.relax (by intro k; change _≤ s.budget (j k)+64; linarith)
end Shoot
end EllipticRank.Low
end
noncomputable section
namespace EllipticRank.Low
open RankCircuits
open NSA Growth HX
local instance {G:Scale} {I:NSA.Obj} [h:G.Small I]:(⊤: Obs G).q.Small I:=topSmall
variable {r:Reel} {h:Hall r} {a b c:r.sig.Wire}
open Obj Cable
variable {t:Tune r.G r.L}
variable {s:Spool h} [Sized h t] [s.Ready t]
def Screens (U:Film h a) (u:(s.low t).Zone a):Prop:=
 Plays (p:=s.bill t) U u
namespace Screens
variable {U V:Film h a} {u v:(s.low t).Zone a}
theorem mem (e:Screens U u) {o:Obs r.L} (x:(s.low t).Pin o a) :
  ((u).contains (x))↔((U.montage).contains (x)):=
 Plays.watch e x
theorem size (e:Screens U u):u.dim=U.len t:=Plays.size e
theorem dim (e:Screens U u):t.Span U.montage.dim u.dim:=by
 rw [e.size]; exact U.span_dim
theorem le_iff (e:Screens U u) (k:Screens V v) :
  u≤v↔(HX.LeAt (t.zoom ⊤) (U.montage) (V.montage)):=
 Zone.le_iff.trans (Plays.incl e k _)
theorem eq_iff (e:Screens U u) (k:Screens V v) :
  u=v↔U.Same t V:=
 Plays.equate e k
theorem unique (e:Screens U u) (k:Screens U v):u=v:=
 Plays.eq e k
theorem same (e:Screens U u) (k:Screens V u):U.Same t V:=Plays.same e k
theorem change (e:Screens U u) (k:U.Same t V):Screens V u:=
 Plays.of_same e k
theorem dubs (e:Screens U u):s.Dubs t U:=Plays.ok e
theorem exists_rep (u:(s.low t).Zone a): ∃ U,Screens U u:=
 ⟨_,Slide.play _⟩
theorem of_mem (k: ∀ x:(s.low t).Pin ⊤ a,((u).contains (x))↔((U.montage).contains (x))):Screens U u:=
 let ⟨_,e⟩:=exists_rep u
 e.change (Film.same_of_mem (fun x=>(e.mem x).symm.trans (k x)))
theorem lag (e:Screens U u) (k:s.Script U):Screens (s.lag U) u:=
 e.change (Spool.Ready.lag k).symm
theorem bot:Screens ⊥ (⊥: (s.low t).Zone a):=Slide.plays_bot
theorem prod (e:Screens U u) {V:Film h b} {v:(s.low t).Zone b} (k:Screens V v) :
 Screens (U.prod V) (u.prod v):=Slide.plays_prod e k
theorem image (e:Screens U u) (f:r.sig.Arr a b) :
 Screens (U.image f) (u.image f):=Slide.plays_image e _
theorem ker (e:Screens U u) (f:r.sig.Arr a b) :
 Screens (U.ker f) (u.ker f):=Slide.plays_ker e _
theorem inf (e:Screens U u) (k:Screens V v):Screens (U ⊓ V) (u ⊓ v):=
 of_mem (by
  intro x
  rw [Zone.mem_inf,e.mem,k.mem,Film.montage_inf]
  exact Sub.mem_inf.symm)
theorem leak (e:Screens U u) (k:Screens V v) :
  t.Span (U.montage.leak V.montage) (u.leak v):=by
 rw [Zone.leak,e.size,(e.inf k).size]
 exact U.span_leak V
theorem plot {I:Probe} {A:I→ r.sig.Wire} {u: ∀ i,(s.low t).Zone (A i)} :
  Plot u ↔ ∃ U,Plot U ∧ ∀ i,Screens (U i) (u i):=
 Plays.plot
theorem legal {I:NSA.Obj} [Testable I] {A:I→ r.sig.Wire}
  {u: ∀ i,(s.low t).Zone (A i)} :
  Legal u ↔ ∃ U: ∀ i,Film h (A i),Legal U ∧ ∀ i,Screens (U i) (u i):=
 Plays.legal
theorem rplot {I:NSA.Obj.{3}} {A:I→ r.sig.Wire}
 {u: ∀ i,(s.low t).Zone (A i)} :
 (s.low t).rplot u ↔ ∃ U,s.Stock U ∧ ∀ i,Screens (U i) (u i):=Iff.rfl
section
variable {I:NSA.Obj.{0}} [r.L.Small I] {A:I→ r.sig.Wire}
 {U: ∀ i,Film h (A i)} {u: ∀ i,(s.low t).Zone (A i)}
theorem piZone (e: ∀ i,Screens (U i) (u i)) (hA:Legal A) (hU:Legal U) :
  Screens (Film.pi U) ((s.low t).piZone u):=
 Slide.plays_pi hA hU e
theorem pi (e: ∀ i,Screens (U i) (u i)) (hA:Legal A) (hU:Legal U) :
  Screens (Film.pi U) (Zone.pi u):=by
 letI:Testable I:=Scale.Small.testable r.L I
 rw [Zone.pi,ite_eq_left (And.intro hA (Screens.legal.mpr ⟨_,hU,e⟩))]
 exact piZone e hA hU
end
end Screens
namespace Spool
def project (s:Spool h) (t:Tune r.G r.L) [Sized h t] [s.Ready t]
  (U:Film h a) (ok:s.Dubs t U):(s.low t).Zone a:=
 (s.bill t).cast U ok
theorem screens (s:Spool h) (t:Tune r.G r.L) [Sized h t] [s.Ready t]
  (U:Film h a) (ok:s.Dubs t U) :
  Screens U (s.project t U ok):=
 (s.bill t).plays U ok
theorem legal_project:Legal (fun a=>s.project (a:=a) t):=
 (s.bill t).legal_cast
def roof (s:Spool h) (t:Tune r.G r.L) [Sized h t] [s.Ready t]
  (a:r.sig.Wire):(s.low t).Zone a:=
 s.project t ⊤ s.cheap_top.dubs
theorem legal_roof:Legal (s.roof t):=by
 exact lF fun _ _ a=>((s.legal_project (t:=t)).map a).app (Film.legal_top.map a) |>.app (plot_proof fun _=>s.cheap_top.dubs)
theorem roof_screens:Screens ⊤ (s.roof t a):=s.screens ..
theorem mem_roof {o} (x:(s.low t).Pin o a):((s.roof t a).contains (x)):=by
 rw [roof_screens.mem,Film.montage_top]; exact Sub.mem_top
theorem roof_all (u:(s.low t).Zone a):u≤ s.roof t a:=by
 rw [Zone.le_iff]; exact fun x _=>mem_roof x
end Spool
end EllipticRank.Low
end
noncomputable section
namespace EllipticRank.Low
open RankCircuits
open NSA Growth HX
open Obj Cable
namespace Shoot
variable {r:Reel} {q:Cold r.C} (s:Shoot q) {a b:r.sig.Wire}
theorem shelf {P:Probe} {A:P→ r.sig.Wire} (hA:Legal A) :
  Nonempty (s.spool.Shelf A):=by
 letI:Testable s.J:=Scale.Small.testable r.G s.J
 obtain ⟨d⟩:=q.pairDrawer (A:=fun p=>core (A p))
  s.legal_budget (lF fun _ _ w=>legal_core.map (hA.map w)) (fun j=>⟨s.pos_budget j,s.budget_ok j⟩)
 let Y (p:P) (t:(NSA.Arr (s.J) (d.T))) j:=d.zone p j (t j)
 have run {I:NSA.Obj.{3}} {g:I→P} {k:I→((NSA.Arr (s.J) (d.T)))}
   (hg:IsInternal g) (hk:IsInternal k) :
   s.Negative (fun i=>Y (g i) (k i)):=by
  intro K u hu j hj
  refine d.fast _ _ _ (hg.comp hu) hj ?_
  exact p68eval (hk.comp hu) hj
 have leg (p t):Legal (Y p t):=
  s.leg (run (g:=fun _:Probe.solo=>p) (k:=fun _=>t)
   (isInternal_const _ _) (isInternal_const _ _)) (std PUnit.unit)
 refine ⟨{
  T:=_
  give:=fun p t=>s.lag (s.develop (Y p t) (leg p t))
  ne:=d.ne.elim (fun x=>(isInternal_const s.J x).elim fun f _=>⟨f⟩)
  stock:=fun g _ hg hk=>s.stock g A (run hg hk) hg hA
  cover:= ?_
 }⟩
 intro I g U hg hU
 obtain ⟨t,⟨t,rfl⟩,eq⟩:=d.cover (fun x:(NSA.ProdObj (I) (s.J))=>g (ifst x)) isnd
  (hg.comp (p68ifst)) (p68isnd) _
  (hU.rush ifst (p68ifst) isnd (p68isnd))
 obtain ⟨k,k_t⟩: ∃ k:(NSA.Arr (I) ((NSA.Arr (s.J) (d.T)))),∀ i j,k i j=t (ipair i j):=by
  exact p68curry t
 refine ⟨k,isInternal_arr _,fun i=>congrArg s.lag
  (s.positive (leg _ _) (funext fun j=> ?_) (hU.script i))⟩
 unfold Y; rw [k_t]
 specialize eq (ipair i j)
 rw [ifst_ipair,isnd_ipair] at eq
 exact eq
set_option synthInstance.maxSize 2048 in
instance:s.spool.Ready s.meter where
 lag:=s.delay
 joint:=by
  intro P A U hA hU h
  obtain ⟨m⟩:=s.shelf hA
  obtain ⟨_,u⟩:=q.supply (Z:=fun p=>(U p).montage.zone) (lF fun _ _ w=>legal_wire.map (s.hall.legal_box.map (hA.map w)))
   (lF fun _ _ w=>(Sub.legal_zone.map (s.hall.legal_box.map (hA.map w))).app
    ((Film.legal_montage.map (hA.map w)).app (hU.map w)))
  exact m.fit s.low s.delay hA ⟨_,u⟩ h
end Shoot
end EllipticRank.Low
end
noncomputable section
namespace EllipticRank.Low
open RankCircuits
open NSA Growth HX
local instance {G:Scale} {I:NSA.Obj} [h:G.Small I]:(⊤: Obs G).q.Small I:=topSmall
variable {r:Reel} {h:Hall r} {a b c:r.sig.Wire}
open Obj Cable
variable {t:Tune r.G r.L}
variable {s:Spool h} [Sized h t] [s.Ready t]
instance:Max (Film h a):=⟨fun U V=>(U.prod V).image (Knobs.add _)⟩
@[simp] theorem Film.frame_sup (U V:Film h a) (j) :
  (U ⊔ V).frame j=U.frame j ⊔ V.frame j:=by
 change ((U.prod V).image (Knobs.add _)).frame j=_
 rw [Film.frame_image,Film.frame_prod]
 change U.frame j ⊔ V.frame j ⊔ _=_
 exact sup_eq_left.mpr ((U.lo j).trans le_sup_left)
namespace Screens
variable {U V:Film h a} {u v:(s.low t).Zone a}
theorem sup (e:Screens U u) (d:Screens V v):Screens (U ⊔ V) (u ⊔ v):=
 (e.prod d).image _
theorem le (e:Screens U u) (d:Screens V v) (k: ∀ j,U.frame j≤V.frame j):u≤v:=by
 rw [← inf_eq_left]
 have h:U ⊓ V=U:=
  Film.byFrame (fun j=>by rw [Film.frame_inf,inf_eq_left.mpr (k j)])
 exact ((e.inf d).unique (by rw [h]; exact e))
theorem between (e:Screens U u) (d:Screens V v) (k: ∀ j,U.frame j≤V.frame j)
   {w} (h₁:u≤w) (h₂:w≤v) :
   ∃ W,Screens W w ∧ ∀ j,U.frame j≤W.frame j∧W.frame j≤V.frame j:=
 let ⟨Z,g⟩:=exists_rep w
 ⟨U ⊔ (Z ⊓ V),by simpa only [inf_eq_left.mpr h₂,sup_eq_right.mpr h₁] using e.sup (g.inf d),
   fun j=>by rw [Film.frame_sup,Film.frame_inf]; exact ⟨le_sup_left,sup_le (k j) inf_le_right⟩⟩
end Screens
end EllipticRank.Low
end
noncomputable section
namespace EllipticRank.Low
open RankCircuits
open NSA Growth HX
local instance {G:Scale} {I:NSA.Obj} [h:G.Small I]:(⊤: Obs G).q.Small I:=topSmall
variable {r:Reel} {h:Hall r} {a b c:r.sig.Wire}
open Obj Cable
variable {t:Tune r.G r.L}
variable {s:Spool h} [Sized h t] [s.Ready t]
open Spool
theorem paste {I:NSA.Obj} (p:IPred I) {α:I→Sort*}
   (l: ∀ j:ISub p,α (ival j)) (r: ∀ j:ISub (otherSide p),α (ival j)) :
   ∃ x: ∀ i,α i,(∀ j,x (ival j)=l j)∧(∀ j,x (ival j)=r j):=by
 classical
 refine ⟨fun i=>if h:i∈p then ival_isub i h ▸ l (isub i h)
   else ival_isub i (mem_other.mpr h) ▸ r (isub i (mem_other.mpr h)),?_,?_⟩
 · intro j; dsimp only; rw [dite_eq_left (ival_mem j)]
   apply eq_of_heq
   apply (eqRec_heq ..).trans
   rw [show isub _ (ival_mem j)=j from ival_inj (ival_isub ..)]
 · intro j; dsimp only; rw [dite_eq_right (mem_other.mp (ival_mem j))]
   apply eq_of_heq
   apply (eqRec_heq ..).trans
   rw [show isub _ (ival_mem j)=j from ival_inj (ival_isub ..)]
theorem Spool.wealth (s:Spool h) (t:Tune r.G r.L) [Sized h t] [Ready s t]
  (low:Oracle.Low r.L):(s.low t).Wealth where
 pull g _ h hg:=
  let ⟨_,hU,e⟩:=Screens.rplot.mp h
  Screens.rplot.mpr ⟨_,hU.pull g hg,fun j=>e _⟩
 split {I a u} p _ l r:=by
  obtain ⟨L,hL,e⟩:=Screens.rplot.mp l
  obtain ⟨R,hR,k⟩:=Screens.rplot.mp r
  obtain ⟨U,uL,uR⟩:=paste p (α:=fun i=>Film h (a i)) L R
  refine Screens.rplot.mpr ⟨U,?_,?_⟩
  · apply Stock.split p (otherSide p) (fun _=>mem_other)
    · simpa only [uL]
    · simpa only [uR]
  · intro i
    by_cases hi:i∈p
    · rw [← ival_isub i hi,uL]; exact e _
    · rw [← ival_isub i (mem_other.mpr hi),uR]; exact k _
 probe {P a u} ha:=by
  rw [Screens.rplot,Screens.legal]
  constructor
  · exact fun ⟨_,hU,e⟩=>⟨_,hU.legal ha,e⟩
  · rintro ⟨U,hU,e⟩
    obtain ⟨_,hV,k⟩:=Ready.joint ha hU (fun i=>(e i).dubs)
    exact ⟨_,hV,fun i=>(e i).change (k i).symm⟩
 length {I P a} g _ hg ha hu:=by
  obtain ⟨_,hU,e⟩:=Screens.rplot.mp hu
  simp only [(e _).size]
  exact hU.twoWay (hA:=fun I=>ha I) g a low hg
 prod {I P a b} g _ _ hg ha hb hu hv:=
  let ⟨_,hU,e⟩:=Screens.rplot.mp hu
  let ⟨_,hV,k⟩:=Screens.rplot.mp hv
  Screens.rplot.mpr ⟨_,lag_prod (hA:=fun I=>ha I) (hB:=fun I=>hb I) g a b hU hV hg,
    fun i=>((e i).prod (k i)).lag (s.prod (hU.script _) (hV.script _))⟩
 imageKer {I P a b} g f _ hg ha hb hf hu:=
  let ⟨_,hU,e⟩:=Screens.rplot.mp hu
  let ⟨img,k⟩:=lag_io (hA:=fun I=>ha I) (hB:=fun I=>hb I) (hf:=fun I=>hf I) g a b f hU hg
  ⟨Screens.rplot.mpr ⟨_,img,fun i=>((e i).image _).lag (s.image _ (hU.script _))⟩,
   Screens.rplot.mpr ⟨_,k,fun i=>((e i).ker _).lag (s.ker _ (hU.script _))⟩⟩
 pi {I P D} _ {a} g u hg hD ha hu:=by
  have d:=hD.internal.comp hg
  obtain ⟨U,hU,e⟩:=round_choose d (fun i k U=>Screens U (u i k))
    (Screens.rplot.mp (hu _ d.index_internal _ d.boxed_slot))
  have l (i):Legal (a (g i)):=fun I=>pA (ha I) (lA (g i) I)
  exact Screens.rplot.mpr ⟨_,lag_pi g hg a hD ha hU,fun i =>
    (Screens.piZone (e i) (l i) (hU.legal i (l i))).lag (hU.script_pi i (l i))⟩
end EllipticRank.Low
end
noncomputable section
namespace EllipticRank.Low
open RankCircuits
open NSA Growth HX
variable {r:Reel} {h:Hall r} {a b c:r.sig.Wire}
open Obj Cable
variable {t:Tune r.G r.L}
variable [h.B.Rolls] (q:Hot h.B)
theorem Hot.every {P:Probe} {A:P→ r.sig.Wire} {U: ∀ p,Film h (A p)}
  (hA:Legal A) (hU:Legal U) :
  Rush q.toCompiler (fun _=>0) U:=by
 letI:Testable h.J:=Scale.Small.testable r.G h.J
 let K:Probe:=⟨(NSA.ProdObj (P) (h.J)),inferInstance⟩
 intro I g hg j hj
 have run:=q.supply (a:=fun k:K=>core (A (ifst k)))
  (Z:=fun k=>(U (ifst k)).frame (isnd k)) (lF fun _ _ w=>legal_core.map (hA.map (legal_ifst.map w)))
  (lF fun _ _ w=>((Film.legal_frame.map (hA.map (legal_ifst.map w))).app
   (hU.map (legal_ifst.map w))).app (legal_isnd.map w))
 let Goal (p:I→P) (j:I→h.J):=q.Fast (fun _=>0) (fun i=>(U (p i)).frame (j i))
 have mid:Goal (fun i=>ifst (ipair (g i) (j i))) (fun i=>isnd (ipair (g i) (j i))):=
  run.pull (fun i=>ipair (g i) (j i))
   (p68pair hg hj)
 simpa only [ifst_ipair,isnd_ipair] using mid
set_option synthInstance.maxSize 2048 in
def Hot.spool:Spool h where
 compiler:=q.toCompiler
 budget _:=0
 cap:=0
 pos _:=le_rfl
 capped _:=le_rfl
 cap_nonneg:=le_rfl
 wall hA:=⟨q.every hA (fun I=>pF fun J _ x _=>pA (Film.legal_bot J) (pA (hA J) ‹Plot x›)),q.every hA (fun I=>pF fun J _ x _=>pA (Film.legal_top J) (pA (hA J) ‹Plot x›))⟩
 Script _:=True
 bot:=trivial
 top:=trivial
 image:=by intros; trivial
 ker:=by intros; trivial
 prod:=by intros; trivial
 pi:=by intros; trivial
 lag U:=U
 lag_script:=by intros; trivial
 lag_rush:=by
  intro I A U _ k K g hg j hj
  exact q.reset (k g hg j hj)
instance:(Hot.spool q).Ready t where
 lag _:= .refl
 joint hA hU _:=⟨_,⟨fun _=>trivial,q.every hA hU⟩,fun _=> .refl⟩
theorem Hot.dubs (t:Tune r.G r.L) (U:Film h a):(Hot.spool q).Dubs t U:=
 Spool.Cheap.dubs ⟨fun _=>trivial,q.every (fun I=>pF fun J _ x _=>lA a J) (fun I=>pF fun J _ x _=>lA U J)⟩
end EllipticRank.Low
end
noncomputable section
namespace EllipticRank.Low
open RankCircuits
open NSA Growth HX
open Obj
section
variable {G:Scale} {K:Sig G} {C:HX G K} [C.Wealth]
 {P:Probe} {A:P→K.Wire}
private theorem clip {I:Obj.{3}} {g:I→P} (hg:IsInternal g) (hA:Legal A)
  {U: ∀ i,C.Zone (A (g i))} (hU:C.rplot U)
  {V W: ∀ p,C.Zone (A p)} (hV:Legal V) (hW:Legal W) :
  C.rplot (fun i=>U i ⊓ V (g i) ⊔ W (g i)):=by
 have m:=Wealth.prod g hg hA hA hU (Wealth.pull g hA.petit ((Wealth.probe hA).mpr hV) hg)
 have k:=(Wealth.imageKer g (fun _=>Knobs.sub _) hg (fun I=>pF fun J r x a=>pA (pA (Knobs.Coherent.legal_prod J) (pA (hA J) ‹Plot x›)) (pA (hA J) ‹Plot x›)) hA
  (fun I=>pF fun J r x a=>pA (Knobs.legal_sub J) (pA (hA J) ‹Plot x›)) m).2
 have inf:=(Wealth.imageKer g (fun _=>Knobs.fst _ _) hg (fun I=>pF fun J r x a=>pA (pA (Knobs.Coherent.legal_prod J) (pA (hA J) ‹Plot x›)) (pA (hA J) ‹Plot x›)) hA
  (fun I=>pF fun J r x a=>pA (pA (Knobs.Coherent.legal_fst J) (pA (hA J) ‹Plot x›)) (pA (hA J) ‹Plot x›)) k).1
 have n:=Wealth.prod g hg hA hA inf (Wealth.pull g hA.petit ((Wealth.probe hA).mpr hW) hg)
 exact (Wealth.imageKer g (fun _=>Knobs.add _) hg (fun I=>pF fun J r x a=>pA (pA (Knobs.Coherent.legal_prod J) (pA (hA J) ‹Plot x›)) (pA (hA J) ‹Plot x›)) hA
  (fun I=>pF fun J r x a=>pA (Knobs.legal_add J) (pA (hA J) ‹Plot x›)) n).1
theorem mint_sub (X:P→C.Obj) (hX:Legal X)
  (h:Minted (fun p=>C.Zone (X p).wire)) :
  Minted (fun p=>(X p).Sub):=by
 obtain ⟨m⟩:=h
 let F p t:(X p).Sub:=
  ⟨m.get p t ⊓ (X p).num ⊔ (X p).den,le_sup_right,sup_le inf_le_right (X p).le⟩
 have e {p t} {x:(X p).Sub} (h:x.zone=m.get p t):x=F p t:=by
  apply Sub.zone_injective
  change _=m.get p t ⊓ _ ⊔ _
  rw [← h,inf_eq_left.mpr x.hi,sup_eq_left.mpr x.lo]
 exact ⟨{
  T:=_
  ne:=m.ne
  get:=F
  surj:=fun p x=>let ⟨_,k⟩:=m.surj p x.zone; ⟨_,(e k.symm).symm⟩
  rich:=fun _ _ hg hk =>
    let ⟨a,b⟩:=rich_zone_iff.mp (m.rich _ _ hg hk)
    rich_sub_iff.mpr (rich_zone_iff.mpr ⟨a,clip (A:=fun p=>(X p).wire)
      (V:=fun p=>(X p).num) (W:=fun p=>(X p).den) hg (fun I=>pF fun J r x a=>pA (legal_wire J) (pA (hX J) ‹Plot x›)) b (fun I=>pF fun J r x a=>pA (legal_num J) (Plot.app
       (hX J) ‹Plot x›)) (fun I=>pF fun J r x a=>pA (legal_den J) (pA (hX J) ‹Plot x›))⟩)
  lift:=fun _ _ hg hx =>
    let ⟨_,hk,w⟩:=m.lift _ _ hg (rich_sub_iff.mp hx)
    ⟨_,hk,funext fun i=>e (congrFun w i)⟩
  }⟩
end
variable {r:Reel} {h:Hall r} {s:Spool h} {a:r.sig.Wire}
 {t:Tune r.G r.L} [Sized h t] [s.Ready t]
theorem Screens.cheap (u:(s.low t).Zone a): ∃ U,s.Cheap U∧Screens U u:=
 let ⟨_,e⟩:=Screens.exists_rep u
 let ⟨_,hU,w⟩:=e.dubs
 ⟨_,hU,e.change w.symm⟩
theorem Spool.Shelf.mint [(s.low t).Wealth] {P:Probe} {A:P→ r.sig.Wire}
   (m:s.Shelf A) (hA:Legal A) :
   Minted (fun p=>(s.low t).Zone (A p)):=
 ⟨{ T:=_
    ne:=m.ne
    get:=fun p k=>s.project t (m.give p k) (m.cheap p k).dubs
    rich:=fun g _ hg hk=>rich_zone_iff.mpr ⟨hA.petit.pull g hg,
     Screens.rplot.mpr ⟨_,m.stock _ _ hg hk,fun _=>s.screens ..⟩⟩
    surj:=fun p u =>
     let ⟨_,hU,e⟩:=Screens.cheap u
     let ⟨k,a⟩:=m.get_lag p hU
     ⟨k,(s.screens ..).unique (a.symm ▸ e.lag hU.script)⟩
    lift:=fun _ _ hg hx =>
     let ⟨_,hU,e⟩:=Screens.rplot.mp (rich_zone_iff.mp hx).2
     let ⟨_,hk,w⟩:=m.cover _ hg hU
     ⟨_,hk,funext fun i=>((s.screens ..).unique
       ((w i).symm ▸ (e i).lag (hU.script i))).symm⟩
   }⟩
variable {q:Cold r.C} (S:Shoot q)
abbrev Shoot.ice:=S.spool.low S.meter
set_option synthInstance.maxSize 2048 in
instance:S.ice.FullStock:=
 letI:=S.spool.wealth S.meter S.low
 { minted:=fun X hX =>
    let ⟨m⟩:=S.shelf (A:=fun p=>(X p).wire) (lF fun _ _ e=>legal_wire.map (hX.map e))
    mint_sub _ hX (m.mint (lF fun _ _ e=>legal_wire.map (hX.map e))) }
end EllipticRank.Low
end
end OAI.NumberTheory
end
section
-- SPDX-License-Identifier: Apache-2.0
-- openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2
open OAI.NumberTheory.RankCircuits.NSA
open OAI.NumberTheory.RankCircuits.NSA.Transfer OAI.NumberTheory.RankCircuits.NSA.Transfer.Prog
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Crystal.Deck
open NSA Igneous ScaleSeq Growth
abbrev shoeScale:= expU 4095
open Matrix hiding mul_inv_rev
open NSA.Pin21 NSA.ShelfModel
section
universe u v w z y
variable {Γ:Type u} {C:Context Γ}
private theorem repSub26 {A:NSA.Obj.{v}} {j:Stage} {a:Sample→Type v}
  (h:Rep j A a) (e:∀ i,Subsingleton (a i)) (x:A) (f:∀ i,a i):Rep j x f:=by
 obtain ⟨y,b⟩:=h.exists_represented f
 suffices x=y by rwa [this]
 obtain ⟨r,Z,k⟩:=h.exists_rep x
 exact (k.eq_iff (b.reidx r)).mpr (Filter.Eventually.of_forall fun i => (e (r i)).elim ..)
private lemma fin26 {α:Type v} [Fintype α] [DecidableEq α]:
   Val C (idxFin (I:=fixed α)) (a:=fun _=> Fintype α) (fun _=>inferInstance):=
 ⟨fun _ =>repSub26 (rep_FintObj (rep_std _ α)) (fun _=>inferInstance) _ _⟩
private lemma dec26 {α:Type v} [Fintype α] [DecidableEq α]:
   Val C (idxDec (I:=fixed α)) (a:=fun _=> DecidableEq α) (fun _=>inferInstance):=
 ⟨fun _ =>repSub26 (rep_DecEqObj (rep_std _ α)) (fun _=>inferInstance) _ _⟩
private abbrev turns26 (C:Context Γ):Image C Turns:=
 glImage24 ℝ (s:=fun _=>Fin 2) constV fin26 dec26
private abbrev clocks26 (C:Context Γ):Image C Clocks:=
 ⟨fun _=>ℝ × ℝ,⟨fun _=>rep_prod (rep_std _ ℝ) (rep_std _ ℝ)⟩⟩
variable {A:NSA.Obj.{v}} {a:Γ→Type v}
private lemma hereTwo26 {x:A} {h:Val C A a} {J:Obj.{w}} {y:J}
  {b:Sigma a → Type w} {g:Val (extend C x h) J b} {K:Obj.{z}} {k:K}
  {c:Sigma b → Type z} {l:Val (extend (extend C x h) y g) K c}
  {d:Sigma c → Type v} {m:∀ t,d t}
  (e:(fun t:Sigma c => a t.1.1.1)=d) (p:HEq (fun t:Sigma c=>t.1.1.2) m):
  Val (extend (extend (extend C x h) y g) k l) x m:=by
 subst d
 obtain rfl:=eq_of_heq p
 exact here2
private lemma arr26 {R:Type w} {S:Type z} {T:Type y} {op:R→S→T}
   {x:Arr A (fixed R)} {b:Arr A (fixed S)}
   {f:∀ t,a t→R} {l:∀ t,a t→S} (r:Val C A a)
   (h:Val C x (a:=fun t=>a t→R) f) (k:Val C b (a:=fun t=>a t→S) l):
   Val C (arrLift op x b) (a:=fun t=>a t→T) (fun t i=>op (f t i) (l t i)):=
 ⟨fun q=>rep_arrLift (r.get q) op (h.get q) (k.get q)⟩
private lemma icon26 {R:Type w} {x:Hy R} {f:Γ→R}
   (r:Val C A a) (h:Val C x (a:=fun _=>R) f):
   Val C (iconst A x) (a:=fun t=>a t→R) (fun t _=>f t):=
 ⟨fun q=>rep_iconst (r.get q) (rep_std _ R) (h.get q)⟩
private abbrev askFix26 (C:Context Γ) (p:Prop)
 (d:Claim C p:=by
  constructor
  repeat' first
   | apply here | apply hereD | apply here1 | apply here1D | apply here2 | apply hereTwo26
   | (solve | repeat' first | apply here | apply hereD | apply here1 | apply here1D | apply backV | rfl)
   | apply constV | apply fin26 | apply dec26 | apply emptyV | apply pushV | apply typeV | apply dataD
   | apply arr26 | apply icon26 | apply mapV | apply mapV₂ | apply propV | apply eqV | apply andV | apply orV
   | apply iffV | apply negV | apply impV | apply factV | apply inhabitedV | apply everyV | apply someV
   | (intro;apply laterV) | (dsimp +instances only [im,Sigma.casesOn];rfl) | rfl
  all_goals try rfl
  all_goals try (simp only [Sigma.casesOn];rfl)):=d
end
private abbrev mat26 {Γ:Type*} (R:Type) (C:Context Γ):Image C (HMatrix Legs Legs R):=
 HMatrix.matImage R (s:=fun _=>Fin 2) (r:=fun _=>Fin 2) constV constV
private abbrev vec26 {Γ:Type*} (C:Context Γ):Image C (Arr Legs (fixed ℂ)):=
 HMatrix.vecImage ℂ (s:=fun _=>Fin 2) constV
open OAI_S2Pin.NumberTheory.RankCircuits.Growth.Grow renaming mul → gmul26, add → gadd26, zero → gz26, refl → gr26, eq_zero → gzero26, of_abs_le → gle26, trans → gt26, trans_much → gtm26, pow → gp26
open OAI_S2Pin.NumberTheory.RankCircuits.Growth.Much renaming abs_lt → mlt26
private lemma grow26 {r a b:Hy ℝ} (h:0≤a) (e:a≤b):Grow r a b:=
 gle26 ((abs_of_nonneg h).le.trans (e.trans (le_abs_self _)))
private lemma times26 {r a b:Hy ℝ} (h:Grow r a 1) (k:Grow r b 1):Grow r (a*b) 1:=by
 simpa only [one_mul] using gmul26 h k
private lemma lv26:(1:Legs)≠0:=by
 refine (askFix26 start _).use ?_
 intro
 exact (show (1:Fin 2)≠0 from by decide)
private lemma twoLegal26 (u:Legs → Hy ℂ) : Legal u:=by
 have e:u=(fun i => if i=0 then u 0 else u 1):=by
  funext i;rcases legs_cases i with rfl|rfl
  · exact (if_pos rfl).symm
  · exact (if_neg lv26).symm
 rw [e]
 exact legal_fun fun W _ h => plot_ite (((legal_internal_eq.map (legal_auto Legs W)).app h).app (legal_auto (0:Legs) W))
  (legal_auto (u 0) W) (legal_auto (u 1) W)
def dial (c: Clocks) : Turns :=
 by
 refine (im (ad start c (clocks26 _)) _ (turns26 _)).pick ?_
 rintro ⟨_,c⟩;exact (SPD.diagE ((1/2:ℝ) • ![c.1,c.2])).gl
def pulse (c: Clocks) (i) := hsqrt (hexp (tick c i))
lemma pulse_sq (c i) : 0 < pulse c i ∧ pulse c i ^ 2 = hexp (tick c i) := by
 unfold pulse
 generalize tick c i = x
 refine (askFix26 (ad start x ⟨_,constV⟩) _).use ?_;rintro ⟨_,x⟩
 change 0 < Real.sqrt (Real.exp x) ∧ Real.sqrt (Real.exp x) ^ 2 = Real.exp x
 exact ⟨by positivity,Real.sq_sqrt (by positivity)⟩
def tempo (c: Clocks) : PlaneV :=
 ipack (fun i => hcOfReal (pulse c i))
lemma tempo_apply (c i) : tempo c i = pulse c i:=
 ipack_apply (twoLegal26 (fun i => hcOfReal (pulse c i))) i
private def tv26 (c:Clocks):PlaneV:=by
 refine (im (ad start c (clocks26 _)) _ (vec26 _)).pick ?_
 rintro ⟨_,c⟩;exact (fun i:Fin 2 => Complex.ofReal (Real.sqrt (Real.exp (![c.1,c.2] i))))
private lemma te26 (c:Clocks):tempo c=tv26 c:=by
 apply arr_ext; intro i
 rw [tempo_apply]; unfold pulse
 rcases legs_cases i with rfl|rfl
 · rw [tick_h]
   refine (askFix26 (ad start c (clocks26 _)) _).use ?_;rintro ⟨_,c⟩;rfl
 · rw [tick_v]
   refine (askFix26 (ad start c (clocks26 _)) _).use ?_;rintro ⟨_,c⟩;rfl
lemma inc_dial (c) : incM (hm (dial c)) = diagM (tempo c) := by
 rw [te26]
 refine (askFix26 (ad start c (clocks26 _)) _).use ?_;rintro ⟨_,c⟩
 change ((SPD.diagE ((1/2:ℝ) • ![c.1,c.2])).gl.val.map Complex.ofRealHom) =
   Matrix.diagonal (fun i:Fin 2 => Complex.ofReal (Real.sqrt (Real.exp (![c.1,c.2] i))))
 rw [SPD.val_gl,SPD.mat_diagE]
 apply Matrix.ext; intro i j
 by_cases e: i=j
 · subst j
   have t (x) : Real.sqrt (Real.exp x) = Real.exp ((1/2)*x) := by
    nth_rw 1 [show x=(1/2)*x+(1/2)*x by ring]
    rw [Real.exp_add,← sq,Real.sqrt_sq (by positivity)]
   simp [t,Matrix.diagonal_apply]
 · simp [e,Matrix.diagonal_apply]
def slope (z: (fixed ℝ)) : Turns:=by
 refine (im (ad start z ⟨_,constV⟩) _ (turns26 _)).pick ?_
 rintro ⟨_,z⟩;exact SPD.shear z
lemma inc_slope (z) : incM (hm (slope z)) = slant z:= by
 refine (askFix26 (ad start z ⟨_,constV⟩) _).use ?_;rintro ⟨_,z⟩
 change (SPD.shear z).val.map Complex.ofRealHom = !![(1:ℂ),0;(z:ℂ),1]
 rw [SPD.val_shear]; apply Matrix.ext; intro i j
 fin_cases i <;> fin_cases j <;> simp
lemma slope_inv (z) : (slope z)⁻¹ = slope (-z) := by
 refine (askFix26 (ad start z ⟨_,constV⟩) _).use ?_;rintro ⟨_,z⟩;exact (SPD.shear_neg _).symm
lemma tempo_ne (c i) : tempo c i ≠ 0:= by
 rw [tempo_apply]
 intro h
 exact (pulse_sq c i).1.ne' (hcOfReal_inj.mp (h.trans hcOfReal_zero.symm))
lemma inc_dial_inv (c) : incM (hm (dial c)⁻¹) = diagM (recipV (tempo c)) := by
 refine left_inv_eq_right_inv (a:= diagM (tempo c)) ?_ (diagM_cancel (tempo_ne c))
 rw [← inc_dial,← incM_mul,← hm_mul,inv_mul_cancel,hm_one,incM_one]
def shoe (c: Clocks) (z: (fixed ℝ)) : Turns:= dial c * slope z
lemma ppull_shoe (c z) : ppull 1 (shoe c z) = shape c z:= by
 refine (askFix26 (ad (ad start c (clocks26 _)) z ⟨_,constV⟩) _).use ?_;rintro ⟨⟨_,c⟩,z⟩
 change (1:SPD (Fin 2)).pull ((SPD.diagE ((1/2:ℝ) • ![c.1,c.2])).gl * SPD.shear z) = SPD.hv c.1 c.2 z
 simpa [SPD.hv,SPD.flat_zero] using SPD.flat_shift (SPD.shear z) ![c.1,c.2] 0
def gait (f: Foot) (c: Clocks) (z: (fixed ℝ)) (d: Clocks) (w: (fixed ℝ)) : RealM :=
 hm (shoe c z * turn f * (shoe d w)⁻¹)
def IsO (o: RealM) : Prop:= htrans o * o = 1
variable {f: Foot} {c d: Clocks} {z w: (fixed ℝ)}
set_option maxHeartbeats 800000 in
private lemma orth26 (L:Turns) (p:ppull 1 L=1):IsO (hm L):=by
 unfold IsO
 revert p
 refine (askFix26 (ad start L (turns26 _)) _).use ?_;rintro ⟨_,L⟩
 change (1:SPD (Fin 2)).pull L=1 → L.valᵀ*L.val=1
 intro p
 simpa [SPD.mat_pull] using congrArg SPD.mat p
set_option maxHeartbeats 800000 in
private lemma ortPull26 (L M K:Turns) (e:ppull (ppull 1 L) K=ppull 1 M):
  ppull 1 (L*K*M⁻¹)=1:=by
 revert e
 refine (askFix26 (ad (ad (ad start L (turns26 _)) M (turns26 _)) K (turns26 _)) _).use ?_;rintro ⟨⟨⟨_,L⟩,M⟩,K⟩
 change ((1:SPD (Fin 2)).pull L).pull K=(1:SPD (Fin 2)).pull M →
  (1:SPD (Fin 2)).pull (L*K*M⁻¹)=1
 intro e
 rw [← SPD.pull_pull,← SPD.pull_pull,e,SPD.pull_inv_cancel]
lemma Fits.isO (h: Fits f c z d w) : IsO (gait f c z d w) := by
 have e:=h.2
 rw [← ppull_shoe,← ppull_shoe] at e
 exact orth26 _ (ortPull26 (shoe c z) (shoe d w) (turn f) e)
lemma IsO.col_sq {o} (h: IsO o) (j) :
  (o 0 j)^2 + (o 1 j)^2 = 1:= by
 unfold IsO at h
 revert h
 refine (askFix26 (ad (ad start o (mat26 ℝ _)) j ⟨_,constV⟩) _).use ?_;rintro ⟨⟨_,o⟩,j⟩
 change (o:Matrix (Fin 2) (Fin 2) ℝ)ᵀ * o = 1 → (o 0 j)^2 + (o 1 j)^2 = 1
 intro h
 simpa [Matrix.mul_apply,Fin.sum_univ_two,sq] using congrArg (fun m => m j j) h
lemma IsO.entry {o} (h: IsO o) (i j) : Grow (2) (o i j) (1) := by
 have e:=h.col_sq j
 apply gle26
 rw [abs_one,abs_le]
 rcases legs_cases i with rfl|rfl
 · constructor <;> nlinarith [sq_nonneg (o 1 j)]
 · constructor <;> nlinarith [sq_nonneg (o 0 j)]
lemma IsO.mesh {o} (h: IsO o) (r) : Mesh r (incM o) (incM o) := by
 refine .refl fun i j => ?_
 rw [incM_apply,Foggy.real]
 apply Grow.change (g:=r) (x:=(2:Hy ℝ))
 · exact gt26 (gle26 (abs_abs _).le) (h.entry i j)
 · exact ⟨1,by rw [pow_one,abs_one,mul_one,abs_of_pos zero_lt_two];exact two_le_scale _⟩
private lemma big26 {r x:Hy ℝ} (p:0<x) (h:Much r 1 x):1≤x:=by
 have t:=mlt26 h
 rw [abs_one,abs_of_pos p] at t
 exact t.le
private lemma sBig26 (i:ℕ):1≤expU i:=big26 (expU_large i).1 (expU_large i).2
private lemma cmp26 {r x:Hy ℝ} (h:Much r 1 x):|r|≤|x|:=by
 exact le_of_not_ge fun a=>h (Grow.base_of_le a)
private lemma bounded26 {r x:Hy ℝ} (p:0<x) (q:1≤r) (e:x^2≤r):Grow r x 1:=by
 apply Grow.base_of_le
 rw [abs_of_pos p,abs_of_pos (zero_lt_one.trans_le q)]
 nlinarith [sq_nonneg (x-1)]
private lemma pulseBounds26 {c z} (h:Room c z) (i):Grow shoeScale (pulse c i) 1 ∧ Grow shoeScale 1 (pulse c i):=by
 obtain ⟨p,e⟩:=pulse_sq c i
 obtain ⟨_,a,b⟩:=clock_bound (h.bound i)
 rw [← e] at a b
 have qi:Grow shoeScale (pulse c i)⁻¹ 1 :=
  bounded26 (inv_pos.mpr p) (sBig26 4095) (by rw [inv_pow]; exact b)
 refine ⟨bounded26 p (sBig26 4095) a,?_⟩
 simpa only [inv_mul_cancel₀ p.ne',one_mul] using gmul26 qi (gr26 (pulse c i))
lemma Room.tempo (h: Room c z) : Strand shoeScale (tempo c) := by
 intro i
 change Grow shoeScale (hnorm (Deck.tempo c i)) 1 ∧ Grow shoeScale 1 (hnorm (Deck.tempo c i))
 rw [tempo_apply,Foggy.real,abs_of_pos (pulse_sq c i).1]
 exact pulseBounds26 h i
lemma Room.slope (h: Room c z) :
  Mesh shoeScale (slant z) (slant z) :=
 .slant (.refl (by
  rw [Foggy.real]
  exact Grow.base_of_le ((abs_abs z).le.trans (h.2.trans (le_abs_self _)))))
lemma Room.slope_inv (h: Room c z) :
  Mesh shoeScale (slant ((-z: (fixed ℝ)) : (fixed ℂ))) (slant ((-z: (fixed ℝ)) : (fixed ℂ))) :=
 .slant (.refl (by
  rw [Foggy.real,abs_neg]
  exact Grow.base_of_le ((abs_abs z).le.trans (h.2.trans (le_abs_self _)))))
def silver (f: Foot) := incM (hm (turn f))
set_option maxHeartbeats 800000 in
lemma inc_gait (f c z d w) :
  incM (gait f c z d w) =
   wrap (tempo c) (tempo d) (slant z * silver f * slant (- (w:(fixed ℂ)))) := by
 simp only [gait,shoe,mul_inv_rev,slope_inv,hm_mul,incM_mul,inc_dial,
  inc_slope,inc_dial_inv,wrap,silver,mul_assoc,hcOfReal_neg]
set_option maxHeartbeats 800000 in
lemma Fits.silver (h: Fits f c z d w) (a: Room c z) (b: Room d w) :
  Mesh shoeScale (silver f) (silver f) := by
 have e :
   Deck.silver f =
    slant ((-z: (fixed ℝ)):(fixed ℂ)) * (diagM (recipV (tempo c)) * incM (gait f c z d w) *
     diagM (tempo d)) * slant w:= by
  rw [← inc_slope,← inc_slope,← slope_inv,← inc_dial_inv,← inc_dial]
  simp only [Deck.silver,← incM_mul,gait,← hm_mul]
  congr 2
  unfold shoe; group
 rw [e]
 exact (a.slope_inv.mul (((Mesh.diag fun i => .refl (a.tempo.recip i).1).mul
  (h.isO.mesh _)).mul (.diag fun i => .refl (b.tempo i).1))).mul b.slope
lemma Fits.gait_one (h: Fits f c z d w) (e: turn f = 1) : gait f c z d w = 1:= by
 obtain ⟨rfl,rfl⟩ := (fits_one e).mp h
 simp [gait,e]
def reach: (fixed ℝ) := shearBase * hsqrt anchorFreq
def span (i: Legs) : (fixed ℝ) := if i = 0 then reach else 1
def lasting:PlaneV:=ipack (fun i => hcOfReal (span i))
lemma lasting_apply (i) : lasting i = span i:= by
 exact ipack_apply (twoLegal26 (fun i => hcOfReal (span i))) i
lemma span_h: span 0 = reach:= ite_eq_left rfl
lemma span_v: span 1 = 1:= ite_eq_right lv26
private lemma root26 (x:Hy ℝ) (p:1≤x):1≤hsqrt x ∧ hsqrt x≤x:=by
 revert p
 refine (askFix26 (ad start x ⟨_,constV⟩) _).use ?_;rintro ⟨_,x⟩
 change 1≤(x:ℝ) → 1≤Real.sqrt x ∧ Real.sqrt x≤x
 intro h
 have a:=Real.sqrt_nonneg x
 have b:=Real.sq_sqrt (show 0≤x by linarith)
 constructor <;> nlinarith [sq_nonneg (Real.sqrt x-1)]
private lemma freq26:1≤anchorFreq:=big26 (Q_pos _) (Q_large _).2
private lemma reach26:shearBase≤reach:=le_mul_of_one_le_right (expU_large _).1.le (root26 _ freq26).1
private lemma shGap26:Much shoeScale 1 shearBase:=expU_gap 4095 5119 (by decide)
lemma reach_pos :
  0 < reach ∧ Grow (shearBase) (reach) (1) ∧ Much (shoeScale) (1) (reach) := by
 have p:0<shearBase:=(expU_large _).1
 have r:=p.trans_le reach26
 refine ⟨r,?_,fun e=>shGap26 (gt26 (grow26 p.le reach26) e)⟩
 have b:Grow shearBase anchorFreq 1:=Grow.base_of_le (cmp26 (Q_expU_gap 2000000 5119).2)
 exact times26 (Grow.base_of_le le_rfl)
  (gt26 (grow26 (zero_le_one.trans (root26 _ freq26).1) (root26 _ freq26).2) b)
lemma span_pos (i) :
   1 ≤ span i ∧ Grow (shearBase) (span i) (1) := by
 unfold span;split
 · exact ⟨(sBig26 5119).trans reach26,reach_pos.2.1⟩
 · exact ⟨le_rfl,gr26 _⟩
lemma lasting_strand: Strand shearBase lasting:= by
 intro i
 change Grow shearBase (hnorm (lasting i)) 1 ∧ Grow shearBase 1 (hnorm (lasting i))
 rw [lasting_apply,Foggy.real,abs_of_pos (zero_lt_one.trans_le (span_pos i).1)]
 exact ⟨(span_pos i).2,grow26 zero_le_one (span_pos i).1⟩
private lemma ub26 {c z} (h:Room c z) (i):
  Grow shearBase (pulse c i * span i) 1 ∧ Grow shearBase 1 (pulse c i * span i):=by
 have b:Grow shearBase shoeScale 1:=Grow.base_of_le (cmp26 shGap26)
 have s:=pulseBounds26 h i
 refine ⟨times26 (Grow.change s.1 b) (span_pos i).2,?_⟩
 simpa only [one_mul] using gmul26 (Grow.change s.2 b) (grow26 zero_le_one (span_pos i).1)
private lemma pos26 (c i):0<pulse c i * span i:=mul_pos (pulse_sq c i).1 (zero_lt_one.trans_le (span_pos i).1)
private lemma den26 (E d j):0<step E ^ 3 * (pulse d j * span j):=mul_pos (pow_pos (step_size E).1 _) (pos26 d j)
def speed (E: EC.Env) (c d: Clocks) (i j: Legs) : (fixed ℝ) :=
 (pulse c i * span i) / (step E ^ 3 * (pulse d j * span j))
lemma speed_pos (E c d i j) : 0 < speed E c d i j:= by
 exact div_pos (pos26 c i) (den26 E d j)
lemma Room.speed_gap (h: Room c z) (k: Room d w) (E i j) :
   Much (shearBase) (speed E c d i j) (1) ∧
   Grow (step E) (1) (speed E c d i j) := by
 have t:Much shearBase 1 (step E):=fun e=>
   (step_size E).2.1 (Grow.change e (Grow.base_of_le (cmp26 (expU_gap 5119 8190 (by decide)))))
 have y:Grow (step E) shearBase 1:=Grow.base_of_le (cmp26 t)
 obtain ⟨a,b⟩:=ub26 h i
 obtain ⟨p,q⟩:=ub26 k j
 let D:=step E ^ 3 * (pulse d j * span j)
 have nd:D≠0:=(den26 E d j).ne'
 unfold speed
 constructor
 · intro e
   have bd:Grow shearBase D 1:=by
    have r:=gmul26 e (gr26 D)
    rw [one_mul,div_mul_cancel₀ _ nd] at r
    exact gt26 r a
   have m:Grow shearBase (step E ^ 3) D:=by
    simpa only [mul_one] using gmul26 (gr26 (step E ^ 3)) q
   apply t
   exact gt26 (grow26 (step_size E).1.le (le_self_pow₀ (big26 (step_size E).1 t) (by decide : (3:ℕ)≠0))) (gt26 m bd)
 · have bd:Grow (step E) D 1:=by
    have s:Grow (step E) (step E) 1:=Grow.base_of_le le_rfl
    exact times26 (by simpa only [one_pow] using gp26 s 3) (Grow.change p y)
   have r:=gmul26 (gt26 bd (Grow.change b y)) (gr26 D⁻¹)
   rw [mul_inv_cancel₀ nd] at r
   exact (div_eq_mul_inv _ D).symm ▸ r
lemma Room.speed_legs (h: Room c z) (d E j) :
  Much (shoeScale) (speed E c d 1 j) (speed E c d 0 j) := by
 unfold speed
 rw [span_v,span_h]
 rw [mul_one]
 intro e
 let D:=step E ^ 3 * (pulse d j * span j)
 have nd:D≠0:=(den26 E d j).ne'
 have r:=gmul26 e (gr26 D)
 rw [div_mul_cancel₀ _ nd,div_mul_cancel₀ _ nd] at r
 apply reach_pos.2.2
 have a:Grow shoeScale reach (pulse c 0 * reach):=by
  simpa only [one_mul] using gmul26 (pulseBounds26 h 0).2 (gr26 reach)
 exact gt26 a (gt26 r (pulseBounds26 h 1).1)
lemma speed_entry (E c d) (X: PlaneM) (i j) :
  wrap (tempo c) (tempo d) (wrap lasting lasting (((step E:(fixed ℂ))^3)⁻¹ • X)) i j =
   (speed E c d i j: (fixed ℂ)) * X i j:= by
 rw [wrap_apply,wrap_apply,tempo_apply,tempo_apply,lasting_apply,lasting_apply,
  HMatrix.smul_apply]
 unfold speed
 simp only [hcOfReal_div,hcOfReal_mul,hcOfReal_pow]
 simp only [div_eq_mul_inv,mul_inv]
 ring
end OAI.NumberTheory.RankCircuits.Crystal.Deck
end
end
end
section
-- SPDX-License-Identifier: Apache-2.0
-- openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2
open OAI.NumberTheory.RankCircuits.NSA
open OAI.NumberTheory.RankCircuits.NSA.Transfer OAI.NumberTheory.RankCircuits.NSA.Transfer.Prog
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA.ShelfModel
universe w₁ w₂
private structure CapturePack (Γ: Type w₁) where
 data: Env Γ
 holds: (j: Stage) → (Sample → Γ) → Prop
 valid: ∃ j s,Models j data s ∧ holds j s
 move: ∀ {j s},holds j s → ∀ r: Reidx j,holds r.stage (fun i => s (r i))
private abbrev wdBase: CapturePack Unit where
 data:= empty
 holds _ _:= True
 valid:= ⟨.first,_,models_empty,trivial⟩
 move _ _:= trivial
private abbrev wdPush {Γ: Type w₁} (b: CapturePack Γ) (F: Γ → Type w₂)
  {I: Obj.{w₂}} (x: I)
  (hr: ∀ j s,b.holds j s → Rep j I (fun i => F (s i)) := by
    intro j s h
    casesm* _ ∧ _
    solve_by_elim (maxDepth:= 32) [rep_std,rep_readType,models_push,models_empty,rep_read]) :
  CapturePack (Sigma F) where
 data:= push _ F _ b.data x
 holds j u:= b.holds j (fun i => (u i).1) ∧ Rep j x (fun i => (u i).2)
 valid:= by
  obtain ⟨j,s,m,h⟩ := b.valid
  obtain ⟨r,y,k⟩ := (hr j s h).exists_rep x
  exact ⟨_,_,models_push _ _ _ _ _ _ _ (m.reidx r) k,b.move h r,k⟩
 move h r:= ⟨b.move h.1 r,h.2.reidx r⟩
private abbrev wdProof {Γ: Type w₁} (b: CapturePack Γ) (F: Γ → Prop)
  {p: Prop} (x: p)
  (hr: ∀ j s,b.holds j s → Tr j p (fun i => F (s i)) := by
    intro j s h
    casesm* _ ∧ _
    solve_by_elim (maxDepth:= 32) [tr_readProp,tr_nonempty,tr_not,rep_std,rep_readType,models_push,models_empty,rep_read]) :
  CapturePack (Subtype F) where
 data:= assumeProof _ F _ b.data x
 holds j u:= b.holds j (fun i => (u i).1)
 valid:= by
  obtain ⟨j,s,m,h⟩ := b.valid
  obtain ⟨r,_,k⟩ := reindex_of_eventually ((hr j s h).mp x)
  exact ⟨_,_,models_assumeProof Γ F p b.data x _ k (m.reidx r),b.move h r⟩
 move h r:= b.move h r
private abbrev wdRead {Γ: Type w₁} (b: CapturePack Γ) (F: Γ → Type w₂)
 (f: ∀ u,F u) {I: Obj.{w₂}}
 (hr: ∀ j s,b.holds j s → Rep j I (fun i => F (s i)) := by
  intro j s h
  casesm* _ ∧ _
  solve_by_elim (maxDepth:= 32) [rep_std,rep_readType,models_push,models_empty,rep_read]) :
 I:= read _ F f b.data I (by
  obtain ⟨j,s,m,h⟩ := b.valid
  exact fits _ _ _ _ _ _ m (hr j s h))
end
open OAI.NumberTheory.RankCircuits.NSA.ShelfModel in
private theorem wdPoint {p: Prop}
  (s: {q: Sample → Prop // Tr .first p q} := by
   refine ⟨?_,?r⟩
   case r =>
    solve_by_elim (maxDepth:= 48) [tr_eq,tr_and,tr_or,tr_not,tr_arrow,tr_iff,
     tr_fact,tr_all,tr_ex,tr_nonempty,tr_std,tr_readProp,rep_read,rep_readType,
     models_push,models_assumeProof,models_empty,rep_std,Rep.reidx])
  (h: ∀ i,s.val i) : p :=
 Transfer.finish p _ s.property h
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.NSA
open Matrix
universe uPlane
variable {I:Obj.{uPlane}} [HIdx I]
open Pin21
universe vvPlane
private lemma vecPlane {Γ:Type*} {D:Context Γ} {S:Obj.{vvPlane}} {s:Γ->Type vvPlane}
   {A B E:Type} {op:A->B->E} {x:Arr S (fixed A)} {y:Arr S (fixed B)}
   {f:∀t,s t->A} {g:∀t,s t->B}
   (hs:Val D S s) (hx:Val D x (a:=λ t=>s t->A) f) (hy:Val D y (a:=λ t=>s t->B) g):
   Val D (arrLift op x y) (a:=λ t=>s t->E) (λ t i=>op (f t i) (g t i)):=
 ⟨λ h=>rep_arrLift (hs.get h) op (hx.get h) (hy.get h)⟩
private abbrev askPlane {Γ:Type*} (C:Context Γ) (p:Prop)
 (d:Claim C p:=by
  constructor
  repeat' first
   | apply here | apply hereD | apply here1 | apply here1D | apply here2
   | (solve | repeat' first | apply here | apply hereD | apply here1 | apply here1D | apply backV | rfl)
   | apply constV | apply emptyV | apply pushV | apply vecPlane
   | apply typeV | apply dataD | apply mapV | apply mapV₂ | apply propV | apply eqV | apply andV | apply orV
   | apply iffV | apply negV | apply impV | apply factV | apply inhabitedV
   | apply everyV | apply someV
   | (intro;apply laterV)
   | (dsimp +instances only [im,Sigma.casesOn];rfl) | rfl
  all_goals try rfl
  all_goals try (simp only [Sigma.casesOn];rfl)
  all_goals try rfl):=d
private abbrev ix31 (I:Obj) [HIdx I]:=ad (ad (ad start I ⟨_,constV⟩) (idxFin (I:=I)) (HMatrix.finImage here)) (idxDec (I:=I)) (HMatrix.decImage here1)
set_option maxHeartbeats 880000 in
lemma hmvec_one (x:(NSA.Arr I ((fixed ℝ)))):hmvec 1 x=x:=by
 refine (askM (ad (ix31 I) x (HMatrix.vecImage ℝ here2)) _).use ?_
 rintro ⟨⟨⟨⟨_,I⟩,fi⟩,de⟩,x⟩
 letI:Fintype I:=fi
 letI:DecidableEq I:=de
 exact one_mulVec _
set_option maxHeartbeats 880000 in
lemma ext_hmvec {A B:HMatrix I I ℝ}
  (h: ∀ x,hmvec A x=hmvec B x):A=B:=by
 revert h
 refine (askM (ad (ad (ix31 I) A (HMatrix.matImage ℝ here2 here2)) B (HMatrix.matImage ℝ (prev here2) (prev here2))) _).use ?_
 rintro ⟨⟨⟨⟨⟨_,I⟩,fi⟩,de⟩,A⟩,B⟩ h
 letI:Fintype I:=fi
 letI:DecidableEq I:=de
 classical
 ext i j
 simpa using congrFun (h (Pi.single j 1)) i
set_option maxHeartbeats 880000 in
def asGL (A:HMatrix I I ℝ):HGL I ℝ:=
 by
 refine (im (ad (ix31 I) A (HMatrix.matImage ℝ here2 here2)) _ (glImage24 ℝ (prev here2) here2 here1)).pick ?_
 rintro ⟨⟨⟨⟨_,I⟩,fi⟩,de⟩,A⟩
 letI:Fintype I:=fi
 letI:DecidableEq I:=de
 classical
 exact if h:IsUnit A then h.unit else 1
set_option maxHeartbeats 880000 in
lemma asGL_eq {A B:HMatrix I I ℝ} (h:A*B=1):hm (asGL A)=A:=by
 revert h
 refine (askM (ad (ad (ix31 I) A (HMatrix.matImage ℝ here2 here2)) B (HMatrix.matImage ℝ (prev here2) (prev here2))) _).use ?_
 rintro ⟨⟨⟨⟨⟨_,I⟩,fi⟩,de⟩,A⟩,B⟩ h
 letI:Fintype I:=fi
 letI:DecidableEq I:=de
 have:IsUnit A:=IsUnit.of_mul_eq_one _ h
 classical
 change (if h:IsUnit A then h.unit else (1:Matrix.GeneralLinearGroup I ℝ)).val=A
 rw [dite_eq_left this]
 rfl
namespace Window2
variable (i j:I) (a b c d:(fixed ℝ))
private abbrev planeCtx0 (i j:I):=ad (ad (ix31 I) i ⟨_,here2⟩) j ⟨_,prev here2⟩
private abbrev planeCtx1 (i j:I) (a b:fixed ℝ):=ad (ad (planeCtx0 i j) a ⟨_,constV⟩) b ⟨_,constV⟩
private abbrev planeCtx2 (i j:I) (a b c d:fixed ℝ):=ad (ad (planeCtx1 i j a b) c ⟨_,constV⟩) d ⟨_,constV⟩
set_option maxHeartbeats 1850000 in
set_option synthInstance.maxHeartbeats 240000 in
def mat (i j:I) (a b c d:fixed ℝ):HMatrix I I ℝ:=
 by
 refine (im (planeCtx2 i j a b c d) _ (HMatrix.matImage ℝ (prev (prev (prev (prev (prev (prev here2)))))) (prev (prev (prev (prev (prev (prev here2)))))))).pick ?_
 rintro ⟨⟨⟨⟨⟨⟨⟨⟨⟨_,I⟩,fi⟩,de⟩,i⟩,j⟩,a⟩,b⟩,c⟩,d⟩
 letI:Fintype I:=fi
 letI:DecidableEq I:=de
 change Matrix I I ℝ
 exact Matrix.of fun k:I=>
  if k=i then (Pi.single i a:I→ℝ)+(Pi.single j b:I→ℝ)
  else if k=j then (Pi.single i c:I→ℝ)+(Pi.single j d:I→ℝ)
  else (Pi.single k 1:I→ℝ)
variable (x:(NSA.Arr I ((fixed ℝ))))
set_option maxHeartbeats 880000 in
lemma top:hmvec (mat i j a b c d) x i=a*x i+b*x j:=by
 refine (askM (ad (planeCtx2 i j a b c d) x (HMatrix.vecImage ℝ (prev (prev (prev (prev (prev (prev here2)))))))) _).use ?_
 rintro ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_,I⟩,fi⟩,de⟩,i⟩,j⟩,a⟩,b⟩,c⟩,d⟩,x⟩
 letI:Fintype I:=fi
 letI:DecidableEq I:=de
 simp [mulVec,add_dotProduct,-Pi.add_apply]
variable {i j}
set_option maxHeartbeats 880000 in
lemma bot (ne:i ≠ j):hmvec (mat i j a b c d) x j=c*x i+d*x j:=by
 revert ne
 refine (askM (ad (planeCtx2 i j a b c d) x (HMatrix.vecImage ℝ (prev (prev (prev (prev (prev (prev here2)))))))) _).use ?_
 rintro ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_,I⟩,fi⟩,de⟩,i⟩,j⟩,a⟩,b⟩,c⟩,d⟩,x⟩ ne
 letI:Fintype I:=fi
 letI:DecidableEq I:=de
 simp [mulVec,add_dotProduct,-Pi.add_apply,Ne.symm ne]
set_option maxHeartbeats 880000 in
lemma away {k:I} (ki:k ≠ i) (kj:k ≠ j):hmvec (mat i j a b c d) x k=x k:=by
 revert ki kj
 refine (askM (ad (ad (planeCtx2 i j a b c d) x (HMatrix.vecImage ℝ (prev (prev (prev (prev (prev (prev here2)))))))) k ⟨_,(prev (prev (prev (prev (prev (prev (prev here2)))))))⟩) _).use ?_
 rintro ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_,I⟩,fi⟩,de⟩,i⟩,j⟩,a⟩,b⟩,c⟩,d⟩,x⟩,k⟩ ki kj
 letI:Fintype I:=fi
 letI:DecidableEq I:=de
 simp [mulVec,ki,kj]
lemma detone (ne:i ≠ j) (h:a*d - b*c=1):
   mat i j a b c d*mat i j d (-b) (-c) a=1:=by
 apply ext_hmvec
 intro x
 rw [hmvec_mul,hmvec_one]
 apply arr_ext
 intro k
 by_cases ki:k=i
 · rw [ki,top,top,bot (ne:=ne)]
   linear_combination (x i)*h
 by_cases kj:k=j
 · rw [kj,bot (ne:=ne),top,bot (ne:=ne)]
   linear_combination (x j)*h
 simp [away (ki:=ki) (kj:=kj)]
set_option maxHeartbeats 880000 in
lemma trans (ne:i ≠ j):htrans (mat i j a b c d)=mat i j a c b d:=by
 revert ne
 refine (askM (planeCtx2 i j a b c d) _).use ?_
 rintro ⟨⟨⟨⟨⟨⟨⟨⟨⟨_,I⟩,fi⟩,de⟩,i⟩,j⟩,a⟩,b⟩,c⟩,d⟩ ne
 letI:Fintype I:=fi
 letI:DecidableEq I:=de
 dsimp only [Sigma.casesOn]
 ext k l
 have split' (p:I):p=i ∨ p=j ∨ (p ≠ i ∧ p ≠ j):=by grind
 rcases split' k with e | e | e <;> rcases split' l with f | f | f <;>
  simp [e,f,ne,Ne.symm ne,Pi.single_apply]
 simp [eq_comm]
set_option maxHeartbeats 1200000 in
lemma off {p:IPred I} (hi:i ∈ p) (hj:j ∈ p) (k l:I)
   (h:k ∉ p ∨ l ∉ p):
   mat i j a b c d k l=hm (1:HGL I ℝ) k l:=by
 have q:(k≠i∧k≠j)∨(l≠i∧l≠j):=by
   rcases h with h|h
   · exact Or.inl ⟨fun e=>h (e ▸ hi),fun e=>h (e ▸ hj)⟩
   · exact Or.inr ⟨fun e=>h (e ▸ hi),fun e=>h (e ▸ hj)⟩
 clear h hi hj p
 revert q
 refine (askM (ad (ad (planeCtx2 i j a b c d) k ⟨_,prev (prev (prev (prev (prev (prev here2)))))⟩) l
   ⟨_,prev (prev (prev (prev (prev (prev (prev here2))))))⟩) _).use ?_
 rintro ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_,I⟩,fi⟩,de⟩,i⟩,j⟩,a⟩,b⟩,c⟩,d⟩,k⟩,l⟩ q
 letI:Fintype I:=fi
 letI:DecidableEq I:=de
 change (k ≠ i ∧ k ≠ j) ∨ (l ≠ i ∧ l ≠ j) at q
 rcases q with ⟨ki,kj⟩ | ⟨li,lj⟩
 · simp [ki,kj,Matrix.one_apply,Pi.single_apply]
   simp [eq_comm]
 · by_cases ki:k=i
   · simp [ki,li,lj,li.symm,Matrix.one_apply]
   by_cases kj:k=j
   · subst k; simp [ki,li,lj,lj.symm,Matrix.one_apply]
   simp [ki,kj,Matrix.one_apply,Pi.single_apply]
   simp [eq_comm]
end Window2
variable (i j:I) (c s t:(fixed ℝ))
def plane:HGL I ℝ:=
 asGL (Window2.mat i j c (-s) s c)
def slider:HGL I ℝ:=
 asGL (Window2.mat i j 1 t 0 1)
variable {i j c s t}
section
variable (ne:i ≠ j) (h:c^2+s^2=1)
include ne h
lemma hm_plane:hm (plane i j c s)=Window2.mat i j c (-s) s c:=
 asGL_eq (Window2.detone _ _ _ _ ne (by linear_combination h))
lemma plane_off {p:IPred I} (hi:i ∈ p) (hj:j ∈ p):
  FixedOff p (plane i j c s):=by
 unfold FixedOff; rw [hm_plane ne h]; exact Window2.off _ _ _ _ hi hj
lemma plane_turn:Turn (plane i j c s):=by
 rw [turn_iff,hm_plane ne h,Window2.trans _ _ _ _ ne]
 simpa using Window2.detone c s (-s) c ne (by linear_combination h)
lemma plane_inv:(plane i j c s)⁻¹=plane i j c (-s):=by
 apply hm_injective
 rw [← (plane_turn ne h),hm_plane ne h,Window2.trans _ _ _ _ ne,
  hm_plane ne (by simpa using h),neg_neg]
variable (x:(NSA.Arr I ((fixed ℝ))))
lemma plane_i:hmvec (hm (plane i j c s)) x i=c*x i - s*x j:=by
 rw [hm_plane ne h,Window2.top,neg_mul,sub_eq_add_neg]
lemma plane_j:hmvec (hm (plane i j c s)) x j=s*x i+c*x j:=by
 rw [hm_plane ne h]; exact Window2.bot _ _ _ _ x ne
lemma plane_k {k:I} (ki:k ≠ i) (kj:k ≠ j):
  hmvec (hm (plane i j c s)) x k=x k:=by
 rw [hm_plane ne h]; exact Window2.away _ _ _ _ x ki kj
end
section
variable (ne:i ≠ j)
include ne
lemma hm_slider:hm (slider i j t)=Window2.mat i j 1 t 0 1:=
 asGL_eq (Window2.detone _ _ _ _ ne (by simp))
lemma slider_inv:(slider i j t)⁻¹=slider i j (-t):=by
 symm
 apply eq_inv_of_mul_eq_one_right
 apply hm_injective
 rw [hm_mul,hm_slider ne,hm_slider ne,hm_one]
 simpa using Window2.detone 1 t 0 1 ne (by simp)
lemma slider_i (x:(NSA.Arr I ((fixed ℝ)))):hmvec (hm (slider i j t)) x i=x i+t*x j:=by
 rw [hm_slider ne,Window2.top,one_mul]
lemma slider_k (x:(NSA.Arr I ((fixed ℝ)))) {k:I} (ki:k ≠ i):
   hmvec (hm (slider i j t)) x k=x k:=by
 rw [hm_slider ne]
 by_cases kj:k=j
 · rw [kj,Window2.bot _ _ _ _ _ ne,zero_mul,one_mul,zero_add]
 · exact Window2.away _ _ _ _ x ki kj
set_option maxHeartbeats 880000 in
lemma slider_row_i:
  hrow (hm (slider i j t)) i=hsingle i 1+hsingle j t:=by
 rw [hm_slider ne]
 refine (askPlane (ad (ad (ad (ix31 I) i ⟨_,here2⟩) j ⟨_,(prev here2)⟩) t ⟨_,constV⟩) _).use ?_
 rintro ⟨⟨⟨⟨⟨⟨_,I⟩,fi⟩,de⟩,i⟩,j⟩,t⟩
 letI:Fintype I:=fi
 letI:DecidableEq I:=de
 funext; simp
set_option maxHeartbeats 880000 in
lemma slider_row_k {k:I} (ki:k ≠ i):
   hrow (hm (slider i j t)) k=hsingle k 1:=by
 rw [hm_slider ne]
 revert ki
 refine (askPlane (ad (ad (ad (ad (ix31 I) i ⟨_,here2⟩) j ⟨_,(prev here2)⟩) t ⟨_,constV⟩) k ⟨_,(prev (prev (prev here2)))⟩) _).use ?_
 rintro ⟨⟨⟨⟨⟨⟨⟨_,I⟩,fi⟩,de⟩,i⟩,j⟩,t⟩,k⟩ ki
 letI:Fintype I:=fi
 letI:DecidableEq I:=de
 funext; by_cases kj:k=j
 · subst k; simp [ki]
 · simp [ki,kj]
end
end OAI.NumberTheory.RankCircuits.NSA
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.NSA
open Matrix Pin21
universe uPlane
variable {I:Obj.{uPlane}} [HIdx I]
private lemma quadratic (t:(fixed ℝ)) (ht: 0≤t):
   ∃ z:(fixed ℝ),0≤z ∧ z≤t ∧
    t=hexp z - hexp (-z):=by
 revert ht
 refine (askM (ad start t ⟨_,constV⟩) _).use ?_
 rintro ⟨_,t⟩ ht
 let r:=Real.sqrt (t^2+4)
 let l:=(t+r)/2
 have hsq:r^2=_:=Real.sq_sqrt (by positivity)
 have two: 2≤r:=(Real.le_sqrt (by norm_num) (by positivity)).mpr (by nlinarith)
 have one: 1≤l:=by unfold l; linarith
 have pos: 0<l:=by linarith
 have eqn:t=l - l⁻¹:=by
   field_simp
   unfold l
   nlinarith
 refine ⟨Real.log l,Real.log_nonneg one,(Real.log_le_sub_one_of_pos pos).trans ?_,?_⟩
 · linarith [inv_le_one_of_one_le₀ one]
 · rw [Real.exp_neg,Real.exp_log pos]; exact eqn
def duolog (i j:I) (r:(fixed ℝ)):(NSA.Arr I ((fixed ℝ))):=
 hsingle i r - hsingle j r
variable {i j:I}
set_option maxHeartbeats 820000 in
lemma duolog_i (ne:i ≠ j) (r:(fixed ℝ)):duolog i j r i=r:=by
 revert ne
 refine (askPlane (ad (ad (ad (ix31 I) i ⟨_,here2⟩) j ⟨_,prev here2⟩) r ⟨_,constV⟩) _).use ?_
 rintro ⟨⟨⟨⟨⟨⟨_,I⟩,fi⟩,de⟩,i⟩,j⟩,r⟩ ne
 letI:Fintype I:=fi
 letI:DecidableEq I:=de
 simp [ne]
set_option maxHeartbeats 820000 in
lemma duolog_j (ne:i ≠ j) (r:(fixed ℝ)):duolog i j r j = -r:=by
 revert ne
 refine (askPlane (ad (ad (ad (ix31 I) i ⟨_,here2⟩) j ⟨_,prev here2⟩) r ⟨_,constV⟩) _).use ?_
 rintro ⟨⟨⟨⟨⟨⟨_,I⟩,fi⟩,de⟩,i⟩,j⟩,r⟩ ne
 letI:Fintype I:=fi
 letI:DecidableEq I:=de
 simp [Ne.symm ne]
set_option maxHeartbeats 820000 in
lemma duolog_rest {k:I} (ki:k ≠ i) (kj:k ≠ j) (r:(fixed ℝ)):
  duolog i j r k=0:=by
 revert ki kj
 refine (askPlane (ad (ad (ad (ad (ix31 I) i ⟨_,here2⟩) j ⟨_,prev here2⟩) r ⟨_,constV⟩) k ⟨_,prev (prev (prev here2))⟩) _).use ?_
 rintro ⟨⟨⟨⟨⟨⟨⟨_,I⟩,fi⟩,de⟩,i⟩,j⟩,r⟩,k⟩ ki kj
 letI:Fintype I:=fi
 letI:DecidableEq I:=de
 simp [ki,kj]
set_option maxHeartbeats 820000 in
lemma duolog_total (i j:I) (r:(fixed ℝ)):htotal (duolog i j r)=0:=by
 refine (askPlane (ad (ad (ad (ix31 I) i ⟨_,here2⟩) j ⟨_,prev here2⟩) r ⟨_,constV⟩) _).use ?_
 rintro ⟨⟨⟨⟨⟨⟨_,I⟩,fi⟩,de⟩,i⟩,j⟩,r⟩
 letI:Fintype I:=fi
 letI:DecidableEq I:=de
 simp [Finset.sum_sub_distrib,Pi.single_apply]
private lemma legs (l:(fixed ℝ)):∃ c:(fixed ℝ),c^2+(l*c)^2=1:=by
 refine (askM (ad start l ⟨_,constV⟩) _).use ?_
 rintro ⟨_,l⟩
 refine ⟨(Real.sqrt (1+l^2))⁻¹,?_⟩
 rw [mul_pow,inv_pow,Real.sq_sqrt (by positivity)]
 field_simp
set_option maxHeartbeats 820000 in
lemma slider_factors (ne:i ≠ j) (t:(fixed ℝ)) (ht: 0≤t):
   ∃ r:(fixed ℝ),0≤r ∧ r≤2*t ∧
    ∃ u v:HGL I ℝ,Turn u ∧ Turn v ∧
     slider i j t=u*dil (duolog i j r)*v:=by
 obtain ⟨z,hz,zt,rfl⟩:=quadratic t ht
 obtain ⟨c,h⟩:=legs (hexp z)
 have h':(hexp z*c)^2+c^2=1:=by rw [add_comm,h]
 refine ⟨2*z,by linarith,by linarith,
   _,_,plane_turn ne h',(plane_turn ne h).inv,?_⟩
 rw [eq_mul_inv_iff_mul_eq]
 apply hm_injective
 rw [hm_mul,hm_mul]
 apply ext_hmvec
 intro x
 rw [hmvec_mul,hmvec_mul]
 have inv:hexp z*hexp (-z)=1:=by
   refine (askM (ad start z ⟨_,constV⟩) _).use ?_
   rintro ⟨_,z⟩
   change Real.exp z * Real.exp (-z) = 1
   rw [← Real.exp_add];simp
 have e: 2*z/2=z:=by ring
 apply arr_ext
 intro k
 by_cases ki:k=i
 · rw [ki,slider_i ne,plane_i ne h,plane_j ne h,plane_i ne h',
    dil_mulVec,dil_mulVec,duolog_i ne,duolog_j ne,neg_div,e]
   linear_combination -c*(x i)*inv
 rw [slider_k ne _ ki]
 by_cases kj:k=j
 · rw [kj,plane_j ne h,plane_j ne h',
    dil_mulVec,dil_mulVec,duolog_i ne,duolog_j ne,neg_div,e]
   linear_combination -c*(x j)*inv
 have z0:hexp 0=1:=by
   refine (askM start _).use ?_
   intro _
   exact Real.exp_zero
 rw [plane_k ne h _ ki kj,plane_k ne h' _ ki kj,
   dil_mulVec,duolog_rest ki kj,zero_div,z0,one_mul]
end OAI.NumberTheory.RankCircuits.NSA
end
end
end
section
-- SPDX-License-Identifier: Apache-2.0
-- openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2
-- Selected terms adapted from Yao Xu, cadamcat/tate-shafarevich-finiteness-lean4 at 7f684fc5d47bc2c0db67b59a84d9485c237994bf
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA
open ShelfModel Transfer Transfer.Prog
universe u v
variable {j b:Stage} {p:Prop} {G:Type u} {A:G→Type v} {I:Obj.{v}} {e:Prog.Env G}
variable {s:Sample→G} {y: ∀ i,A (s i)} {x:I} {f: ∀ t,A t}
private abbrev zm:= @models_empty j
private abbrev zp:= @models_push j G A I e x s y
private abbrev zt:= @rep_readType j G A e s
private abbrev zr {h:Fits G A f e I}:= @rep_read j G A f e I h s
private abbrev zf:= @Prog.fits j G A f e I s
private abbrev zd (w:I) (a:Sample→Type v):= @discharge j b p I w a
private abbrev zx (w:I) (a:Type v):= @dischargeFixed j b p I w a
private abbrev zb:=doneBase j p
private abbrev zc:=doneClose b p
private abbrev zs {C:Type u}:= @rep_std j C
private abbrev zi {C:Sample→Type v} {w: ∀ i,C i}:= @Rep.reidx j I C x w
private abbrev zu (F:G→Type v) {J:Obj.{v}}:=Prog.push G F J
end
section
open OAI.NumberTheory.RankCircuits.NSA.Transfer OAI.NumberTheory.RankCircuits.NSA.Transfer.Prog
noncomputable section
namespace OAI.NumberTheory.RankCircuits.NSA
universe u v w
open Growth
namespace Budget
abbrev Decoder:= ℕ→ℕ→ℕ→ℕ
private theorem decoder_embedding:Nonempty (Decoder ↪ ShelfModel.Letter):=by
 let pair (i s t j:ℕ):= i.pair (s.pair (t.pair j))
 let graph (d:Decoder):Set ℕ:=
  {p | ∃ i s t,p=pair i s t (d i s t)}
 refine ⟨fun d=> ⟨1,graph d⟩,fun d e he=> ?_⟩
 have eq:graph d=graph e:= eq_of_heq (Sigma.mk.inj he).2
 funext i s t
 obtain ⟨x,y,z,g⟩:pair i s t (d i s t)∈graph e:=
  eq ▸ (show _∈graph d from ⟨_,_,_,rfl⟩)
 simp only [pair,Nat.pair_eq_pair] at g
 obtain ⟨rfl,rfl,rfl,h⟩:= g
 exact h
private theorem catalogue {X:Type u} (f:X→ℕ) (inj:Function.Injective f)
   (i s:ℕ) (l:List Decoder)
   (Q:ℝ) (hQ:0≤Q) (hl:(l.length:ℝ)≤Q/2) :
   ∃ p:X→Prop,Finite (Subtype p)∧Real.log (Nat.card (Subtype p))≤Q ∧
     ∀ x d,d∈l → ∀ t:ℕ,Real.log (t+1)≤Q/2→f x=d i s t→p x:=by
 let B:= Real.exp (Q/2)
 let g (j:Fin l.length×Fin ⌊B⌋₊):= l.get j.1 i s j.2
 let p x:= ∃ j,f x=g j
 choose j hj using fun (x:Subtype p)=> x.property
 have jin:Function.Injective j:=by
   intro x y e
   apply Subtype.ext
   exact inj ((hj x).trans ((congrArg _ e).trans (hj y).symm))
 let:Finite (Subtype p):= Finite.of_injective _ jin
 refine ⟨p,inferInstance,?_,?_⟩
 · rcases (Nat.card (Subtype p)).eq_zero_or_pos with h | h
   · simp [h,hQ]
   rw [Real.log_le_iff_le_exp (by positivity)]
   have k:= Nat.card_le_card_of_injective _ jin
   rw [Nat.card_prod,Nat.card_fin,Nat.card_fin] at k
   calc
     _≤(l.length:ℝ)*⌊B⌋₊:=by exact_mod_cast k
     _≤B*B:= mul_le_mul (hl.trans (by unfold B; linarith [Real.add_one_le_exp (Q/2)]))
      (Nat.floor_le (Real.exp_pos _).le) (by positivity) (Real.exp_pos _).le
     _=_:=by dsimp [B]; rw [← Real.exp_add,add_halves]
 · intro x d hd t ht e
   obtain ⟨j,rfl⟩:= List.mem_iff_get.mp hd
   have tlt:t+1 ≤ ⌊B⌋₊:= Nat.le_floor (by
     push_cast
     exact (Real.log_le_iff_le_exp (by positivity)).mp ht)
   exact ⟨(j,⟨t,tlt⟩),e⟩
open Filter ShelfModel Lift
set_option maxHeartbeats 900000 in
private theorem menu49 {b:Budget} {Q:fixed ℝ} (hi:(idx:fixed ℝ)≤Q/2)
 (hgap:¬ b.q.Mod Q) {X:Obj.{u}} (hX:Brief b X)
 {f:Arr X (fixed ℕ)} (hf:Brief b f) {l:Hy (List Decoder)}
 (cov:∀ d:Decoder,Truth (Lift.map (fun l=>d∈l) l))
 {j:Stage} {A:Sample→Type u} {F:∀ i,A i→ℕ} {I B:Sample→ℕ}
 {L:Sample→List Decoder} {q:Sample→ℝ}
 (ax:Rep j X A) (m:Rep j f F) (ih:Rep j idx I) (bh:Rep j b.seed B)
 (lh:Rep j l L) (qh:Rep j Q q)
 (K:∀ i,Function.Injective (F i)∧((L i).length:ℝ)≤q i/2):
 ∃ p:IPred X,HFinite (ISub p)∧hlog (hcard (ISub p))≤Q ∧ ∀ x,Brief b x→x∈p:=by
 have dh:=pd qh (rep_std _ (2:ℝ))
 have Y (i:Sample):=catalogue (F i) (K i).1 (I i) (B i) (L i) (q i)
   (by have a:=(Nat.cast_nonneg (α:=ℝ) _).trans (K i).2;linarith only [a]) (K i).2
 choose P fin le useP using Y
 obtain ⟨p,H⟩:=(rep_arr ax (rep_std _ Prop)).exists_represented P
 have W:=rep_isubtype ax H
 refine ⟨p,⟨(rep_finite W).mpr (.of_forall fin)⟩,
   (ple (rep_map Real.log (phnat (rep_hcard W))) qh).mpr (.of_forall le),?_⟩
 intro x hx
 have y:Brief b (f x):=brief_read _ _ _ _ _ _ (brief_push _ _ _ _ _
  (brief_push _ _ _ _ _ (brief_push _ _ _ _ _
    (brief_push _ _ _ _ _ brief_empty hX) (Brief.standard b ℕ)) hf) hx)
 obtain ⟨n,hn,D,e⟩:=y.has
 have Hn:hlog (n+1:fixed ℝ)≤Q/2:=by
  by_contra! E
  have l₀:(0:fixed ℝ)≤ idx:=(ple (pz _) (phnat repr_idx)).mpr
    (.of_forall fun _=>Nat.cast_nonneg _)
  unfold Small at hn
  exact hgap ((hn.add hn).of_between (by linarith only [l₀,hi]) (by linarith only [E]))
 obtain ⟨j,_,k⟩:=ax.exists_rep x
 obtain ⟨d,_,N⟩:=(rep_std j.stage ℕ).exists_rep n
 let T:=j.comp d
 have E:=ax.reidx T
 have M:=rep_ieval E (rep_std _ ℕ) (m.reidx T) (k.reidx d)
 have O:=rep_map₂ (fun v n=>D v.1 v.2 n)
    (rep_map₂ Prod.mk (ih.reidx T) (bh.reidx T)) N
 apply (rep_truth (rep_ieval E (rep_std _ Prop) (H.reidx T) (k.reidx d))).mpr
 filter_upwards [(rep_truth (rep_map (fun l=>D∈l) (lh.reidx T))).mp (cov D),
   (ple (rep_map Real.log (pa (phnat N) (po _))) (dh.reidx T)).mp Hn,
   (M.eq_iff O).mp e] with i l₁ n₁ e₁
 exact useP (T i) _ D l₁ _ n₁ e₁
set_option maxHeartbeats 500000 in
private theorem inj49 {X:Obj.{u}} {f:Arr X (fixed ℕ)}
 {j:Stage} {A:Sample→Type u} {F:∀ i,A i→ℕ}
 (xh:Rep j X A) (m:Rep j f F):
 Tr j (∀ x y,f x=f y→x=y) (fun i=>∀ x y,F i x=F i y→x=y):=by
  refine tr_all _ _ _ _ xh fun x g _ hx=>?_
  refine tr_all _ _ _ _ (xh.reidx g) fun y d _ hy=>?_
  have E:=xh.reidx (g.comp d)
  have M:=m.reidx (g.comp d)
  exact tr_arrow _ _ _ _ ((rep_ieval E (rep_std _ ℕ) M (hx.reidx d)).eq_iff
   (rep_ieval E (rep_std _ ℕ) M hy)) ((hx.reidx d).eq_iff hy)
private theorem rel49 {A B:Type} {x:Hy A} {y:Hy B} {p:A→B→Prop}
 {j:Stage} {X:Sample→A} {Y:Sample→B}
 (h:Truth (Lift.map₂ p x y)) (a:Rep j x X) (b:Rep j y Y):
 ∀ᶠ i in base j,p (X i) (Y i):=(rep_truth (rep_map₂ p a b)).mp h
private theorem cap49:capacity≤ idx:=(ple repr_capacity repr_idx).mpr (idx_ge id)
set_option maxHeartbeats 900000 in
theorem capture_map (b:Budget) (Q:fixed ℝ)
 (hi:(idx:fixed ℝ)≤Q/2)
 (hgap:¬ b.q.Mod Q)
   {X:Obj.{u}} (hX:Brief b X)
   {f:(Arr X (fixed ℕ))} (hf:Brief b f) (inj:Function.Injective f) :
   ∃ p:IPred X,HFinite (ISub p)∧hlog (hcard (ISub p))≤Q ∧
     ∀ x,Brief b x→x∈p:=by
 obtain ⟨l,hl,cov⟩:=standard_book decoder_embedding.some
 obtain ⟨r,L,a⟩:=(rep_std .first (List Decoder)).exists_rep l
 obtain ⟨s,B,bh⟩:=(rep_std r.stage ℕ).exists_rep b.seed
 obtain ⟨t,q,c⟩:=(rep_std s.stage ℝ).exists_rep Q
 obtain ⟨v,A,h⟩:=(rep_std t.stage (Type u)).exists_rep X
 obtain ⟨w,F,m⟩:=(rep_arr h (rep_std _ ℕ)).exists_rep f
 let v1:=v.comp w
 let v2:=t.comp v1
 let v3:=s.comp v2
 let v4:=r.comp v3
 have xh:=h.reidx w
 have ih:=repr_idx.reidx v4
 have ch:=repr_capacity.reidx v4
 have lh:=a.reidx v3
 have qh:=c.reidx v1
 have dh:=pd qh (rep_std _ (2:ℝ))
 have R:=rel49 hl lh ch
 have U:=(ple (phnat ih) dh).mp hi
 have H:∀ᶠ i in base w.stage,Function.Injective (F i)∧((L (v3 i)).length:ℝ)≤q (v1 i)/2:=by
  filter_upwards [(inj49 xh m).mp (fun _ _ e=>inj e),R,(ple ch ih).mp cap49,U] with i D E N T
  exact ⟨fun {_ _} e=>D _ _ e,(Nat.cast_le.mpr (E.trans N)).trans T⟩
 refine (reindex_of_eventually H).elim fun g t=>?_
 exact menu49 hi hgap hX hf cov (xh.reidx g) (m.reidx g) (ih.reidx g)
  (bh.reidx (v2.comp g)) (lh.reidx g) (qh.reidx g) t.2
theorem capture (b:Budget) (Q:fixed ℝ)
 (hi:(idx:fixed ℝ)≤Q/2)
 (hgap:¬ b.q.Mod Q)
   {X:Obj.{u}} (hX:Brief b X) [HFinite X] :
   ∃ p:IPred X,hlog (hcard (ISub p))≤Q ∧
     (∀ x,Brief b x→x∈p) ∧
     ∃ c,b≤ c∧c.q=b.q∧Brief c p:=by
 obtain ⟨p,_,len,cov⟩:=b.capture_map Q hi hgap hX hX.baddr (Brief.address_injective X)
 have hp:Brief b (IPred X):=brief_readType _ _ _
  (brief_push _ _ _ _ _ (brief_push _ _ _ _ _ brief_empty hX) (Brief.standard b Prop))
 exact ⟨p,len,cov,extend hp p⟩
end Budget
end OAI.NumberTheory.RankCircuits.NSA
end
end
section
open OAI.NumberTheory.RankCircuits.NSA.Transfer OAI.NumberTheory.RankCircuits.NSA.Transfer.Prog
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Ramp
open NSA Growth ScaleSeq Igneous Leaf
open scoped Rack
open NSA.ShelfModel NSA.Lift Filter
private def tab69 (n:ℕ):ℕ→Prop:=fun x=>x∈(Encodable.decode (α:=List ℕ) n).getD []
private def unpack69 (n:fixed ℕ):IPred (fixed ℕ):=
 Prog.read (Σ _:Unit,ℕ) (fun _=>ℕ→Prop) (fun r=>tab69 r.2)
  (push Unit (fun _=>ℕ) (fixed ℕ) Prog.empty n) _ (by
   obtain ⟨j,N,a⟩:=exists_rep_hy n
   exact Prog.fits _ _ _ _ _ _ (models_push _ _ _ _ _ (fun _=>()) _ zm a)
    (rep_arr (rep_std _ ℕ) (rep_std _ Prop)))
private theorem unpack69_rep {j:Stage} {n:fixed ℕ} {N:Sample→ℕ} (a:Rep j n N):
  Rep j (unpack69 n) (fun i=>tab69 (N i)):=
 zr (models_push _ _ _ _ _ (fun _=>()) _ zm a)
private theorem code69 (p:ℕ→Prop) (h:Finite (Subtype p)):∃ n,p=tab69 n:=by
 letI:=Fintype.ofFinite (Subtype p)
 let l:=(Finset.univ (α:=Subtype p)).toList.map Subtype.val
 refine ⟨Encodable.encode l,?_⟩
 funext x
 simp [tab69,l]
private theorem dice {p:IPred (fixed ℕ)} (h:HFinite (ISub p)) (b:Budget) :
  ∃ n,Brief (b.insert n) p:=by
 obtain ⟨r,P,a⟩:=(rep_arr (rep_std .first ℕ) (rep_std .first Prop)).exists_rep p
 obtain ⟨s,_,k⟩:=reindex_of_eventually ((rep_finite (rep_isubtype (rep_std _ ℕ) a)).mp h.out)
 choose N e using fun i=>code69 _ (k i)
 obtain ⟨n,c⟩:=(rep_std s.stage ℕ).exists_represented N
 have l:p=unpack69 n:=((a.reidx s).eq_iff (unpack69_rep c)).mpr (.of_forall e)
 exact ⟨n,l.symm ▸ (show Brief (b.insert n) (unpack69 n) from
  brief_read _ _ _ _ _ _ (brief_push _ _ _ _ _ brief_empty (b.brief_insert n)))⟩
structure Tower (b:Budget) (i j:ℕ) where
 high:Budget
 le:b≤high
 scale:high.q=QS j
 capture {X:Obj.{0}} (h:Brief b X) [HFinite X] :
  ∃ p:IPred X,info (ISub p)≤Q i∧(∀ x,Brief b x→x∈p)∧Brief high p
private theorem pull69 {X:Obj.{0}} [f:HFinite X] (p:IPred (fixed ℕ)) (fin:HFinite (ISub p)):
   info (ISub (icomp p (Brief.address X)))≤ info (ISub p):=by
 obtain ⟨j,A,a⟩:=exists_rep_hy X
 obtain ⟨r,Y,m⟩:=(rep_arr a (rep_std _ ℕ)).exists_rep (Brief.address X)
 obtain ⟨s,P,t⟩:=(rep_arr (rep_std r.stage ℕ) (rep_std _ Prop)).exists_rep p
 have h:=(a.reidx r).reidx s
 have l:=m.reidx s
 have n:=rep_std s.stage ℕ
 have k:=rep_isubtype n t
 have w:=rep_isubtype h (rep_icomp h n (rep_std _ Prop) t l)
 apply (ple (rep_map Real.log (phnat (rep_hcard w))) (rep_map Real.log (phnat (rep_hcard k)))).mpr
 filter_upwards [(Budget.inj49 h l).mp (fun _ _ e=>Brief.address_injective X e),
   (rep_finite k).mp fin.out] with i e ff
 let y:=Y (s i)
 let q:=P i ∘ y
 have c:Nat.card (Subtype q)≤ Nat.card (Subtype (P i)) :=
   Nat.card_le_card_of_injective (fun z=>⟨y z.val,z.property⟩)
    fun _ _ hz=>Subtype.ext (e _ _ (congrArg Subtype.val hz))
 change Real.log (Nat.card (Subtype q))≤Real.log (Nat.card (Subtype (P i)))
 rcases (Nat.card (Subtype q)).eq_zero_or_pos with z | z
 · rw [z,Nat.cast_zero,Real.log_zero]
   cases Nat.card (Subtype (P i)) with
   | zero=>simp
   | succ _=>exact Real.log_nonneg (by simp)
 exact Real.log_le_log (by positivity) (by exact_mod_cast c)
theorem tower (b:Budget) (i j:ℕ) (size:(idx:(fixed ℝ))≤Q i/2) (l: ¬ b.q.Mod (Q i)) (m:b.q≤QS j) :
   Nonempty (Tower b i j):=by
 have hn:Brief b (fixed ℕ):=Brief.standard b ℕ
 have hi:Brief b (iid (fixed ℕ)):=brief_read _ _ _ _ _ _ (brief_push _ _ _ _ _ brief_empty hn)
 obtain ⟨p,fin,s,w⟩:=b.capture_map (Q i) size l hn hi (by intro x y; rw [iid_apply,iid_apply]; exact id)
 let b':= { b with q:=QS j }
 obtain ⟨n,t⟩:=dice fin b'
 have le:b≤b'.insert n:=(b.rescale m).trans (b'.le_insert n)
 refine ⟨⟨_,le,rfl,?_⟩⟩
 intro X h f
 let y:=Brief.address X
 have a:=h.baddr
 refine ⟨icomp p y,(pull69 p fin).trans s,?_,?_⟩
 · intro x c
   change Truth (icomp p y x)
   rw [icomp_apply]
   exact w _ (brief_read _ _ _ _ _ _ (brief_push _ _ _ _ _ (brief_push _ _ _ _ _
    (brief_push _ _ _ _ _ (brief_push _ _ _ _ _ brief_empty h) hn) a) c))
 · exact brief_read _ _ _ _ _ _ (brief_push _ _ _ _ _
     (brief_push _ _ _ _ _ (brief_push _ _ _ _ _
      (brief_push _ _ _ _ _ (brief_push _ _ _ _ _ brief_empty (h.mono le))
      (hn.mono le)) (Brief.standard _ Prop)) t) (a.mono le))
private theorem limit69 (i:ℕ):(idx:fixed ℝ)≤Q i/2:=by
 have a:(idx:fixed ℝ)≤hlog (Q 0):=by
  by_contra! h
  apply idx_growth.2.2
  refine ⟨1,?_⟩
  rw [abs_of_pos (logQ_large 0).1,abs_one,mul_one,pow_one]
  exact h.le.trans ((le_abs_self _).trans (le_max_right _ _))
 have b:2*hlog (Q 0)≤Q 0:=by
  by_contra! h
  apply (logQ_large 0).2.2
  refine ⟨2,?_⟩
  rw [abs_of_pos (Q_pos _),abs_one,mul_one]
  have u:hlog (Q 0)≤ max (2:fixed ℝ) |hlog (Q 0)|:=(le_abs_self _).trans (le_max_right _ _)
  exact h.le.trans (by rw [sq];exact mul_le_mul (le_max_left ..) u (logQ_large 0).1.le (by exact le_trans (by norm_num) (le_max_left ..)))
 linarith only [a,b,Q_strictMono.monotone (Nat.zero_le i)]
private theorem gap69 {i j:ℕ} (h:i<j):¬(QS i).Mod (Q j):=
 fun r=>Q_gap h (Grow.change r (QS_cmp i).1)
def tiers:Tower terseBudget 40000 100000 :=
 Classical.choice (tower _ _ _ (limit69 _) (gap69 (i:=30000) (by decide))
  (QS_strictMono.monotone (by decide:30000≤100000)))
abbrev song:=tiers.high
theorem terse_song:terseBudget≤ song:=tiers.le
def normalBudget:Budget:={ song with q:=QS 20000000 }
theorem song_normal:song≤normalBudget :=
 song.rescale (by rw [tiers.scale]; exact QS_strictMono.monotone (by decide))
def lists:Tower normalBudget 30000000 50000000 :=
 Classical.choice (tower _ _ _ (limit69 _) (gap69 (i:=20000000) (by decide))
  (QS_strictMono.monotone (by decide:20000000≤50000000)))
def wideBudget:=lists.high
theorem wide_scale:wideBudget.q=QS 50000000:=lists.scale
theorem normal_wide:normalBudget≤wideBudget:=lists.le
abbrev Briefly {I:Obj} (x:I):=Brief normalBudget x
abbrev Broad {I:Obj} (x:I):=Brief wideBudget x
theorem briefly_info {I:Obj} (h:Briefly I) [HFinite I]
  (s:(QS 20000000).Mod (info I)) (x:I):Briefly x :=
 Brief.small h s x
theorem broad_info {I:Obj} (h:Broad I) [HFinite I]
  (s:(QS 50000000).Mod (info I)) (x:I):Broad x :=
 Brief.small h (by rw [wide_scale]; exact s) x
abbrev WideArrow {I J:Obj} (f:(Arr I J)):=BriefArrow wideBudget f
abbrev Named {I J:Obj} (f:(Arr I J)):=BriefArrow normalBudget f
end OAI.NumberTheory.RankCircuits.Ramp
end
end
section
open OAI.NumberTheory.RankCircuits.NSA.Transfer OAI.NumberTheory.RankCircuits.NSA.Transfer.Prog
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Ramp
open NSA Growth ScaleSeq Igneous Leaf
open scoped Rack
open Igneous.Radio
def alpha:(fixed ℝ):=U^512/hsqrt (aepBatch:(fixed ℝ))
set_option maxHeartbeats 950000 in
theorem brief_alpha (b:Budget):Brief b alpha:=by
 have a:Brief b aepBatch:=((brief_rack b).has.map fun r:Rack=>r.radio.aepBatch).brief
 have h:Brief b (aepBatch:fixed ℝ):=(a.has.map fun x:ℕ=>(x:ℝ)).brief
 have c:Brief b (hsqrt (aepBatch:fixed ℝ)):=brief_read _ _ _ _ _ _ (brief_push _ _ _ _ _ brief_empty h)
 exact (((brief_Q b 0).has.map fun x:ℝ=>x^512).map₂ (fun x:ℝ=>fun y:ℝ=>x/y) c.has).brief
abbrev Temp (E:EC.Env):=XTR.Temp (Button E)
variable {E:EC.Env}
abbrev silence (E:EC.Env):=XTR.tempZero (Button E)
abbrev MaskBits (E:EC.Env):=HFinset (Button E)
def volume (v w:Temp E):=alpha*XTR.sigma v w
def loud (v:Temp E):=volume v (silence E)
def Audible (v:Temp E):=loud v≤Q 1220000
def Soft (v:Temp E):=loud v≤Q 977
abbrev red (s:MaskBits E):=XTR.indicator s
abbrev blue (s:MaskBits E):=XTR.indicator s (-1)
abbrev DialKey (E:EC.Env):=(ProdObj (MaskBits E) (fixed Bool))
open NSA.Pin21 hiding im ad ask
open NSA.Pin25
private def select69 {A:Obj.{0}} (k:ProdObj (HFinset A) (fixed Bool)):XTR.Temp A:=by
 classical
 refine (im (ad (ad start A) k) _).pick ?_
 rintro ⟨_,s,b⟩ i
 exact if b=true then if i∈s then 1 else 0 else if i∈s then -1 else 0
def select (k:DialKey E):Temp E:=select69 k
abbrev Chip (E:EC.Env):=(ProdObj (DialKey E) (Ear E))
abbrev OnEar (E:EC.Env) (I:Obj.{0}):=(Arr (Ear E) I)
abbrev SongChip (E:EC.Env):=OnEar E (Chip E)
private def hit69 {A B:Obj.{0}} (k:A):Arr B (ProdObj A B):=
 (im (ad (ad (ad start A) B) k) _).pick fun t i=>(t.2,i)
def hit (k:DialKey E):SongChip E:=hit69 k
set_option synthInstance.maxSize 2048 in
def blank (E:EC.Env):Chip E := by
 refine (im (ad (ad start rack) (job E)) _).pick ?_
 intro t
 exact ((∅,true),Classical.choice inferInstance)
abbrev breaths:=QN 991
abbrev Beat:=HFin breaths
abbrev full:=Qbits 1200000
abbrev Pipe:=HFin (2^full)
abbrev Coat (E:EC.Env):=(Arr Beat (Arr Pipe (Chip E)))
abbrev Sheet (E:EC.Env):=OnEar E (Coat E)
abbrev Ink (E:EC.Env):=(ProdObj (Coat E) (Chip E))
private def stripe69 {I J:Obj.{0}} (n m:fixed ℕ)
  (c:Arr I (Arr (HFin n) (Arr (HFin m) J))) (g:J) (i j:fixed ℕ):Arr I J:=by
 refine (im (ad (ad (ad (ad (ad (ad (ad (ad start I) J) n) m) c) g) i) j) _).pick ?_
 rintro ⟨⟨⟨⟨⟨⟨_,n⟩,m⟩,c⟩,g⟩,i⟩,j⟩ w
 exact if hi:i < n then if hj:j < m then c w ⟨i,hi⟩ ⟨j,hj⟩ else g else g
def stripe (c:Sheet E) (i j:(fixed ℕ)):SongChip E :=
 stripe69 breaths (2^full) c (blank E) i j
def wash (E:EC.Env):Coat E:=iconst Beat (iconst Pipe (blank E))
private def push69 {J I:Obj.{0}} (p:HPerm J) (f:Arr J I):Arr J I:=by
 refine (im (ad (ad (ad (ad start J) I) f) p) _).pick ?_
 rintro ⟨⟨_,g⟩,q⟩ i
 exact g (q.symm i)
def hpush {I:Obj.{0}} (p:HPerm (Ear E)) (f:OnEar E I):OnEar E I :=push69 p f
end OAI.NumberTheory.RankCircuits.Ramp
end
end
section
open OAI.NumberTheory.RankCircuits.NSA.Transfer OAI.NumberTheory.RankCircuits.NSA.Transfer.Prog
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Ramp
open NSA Growth ScaleSeq Igneous Leaf
open scoped Rack
open Igneous.Radio
section Cubes
variable {A:Arena topS} {V:A.Obj}
structure Binary (d:(fixed ℕ)) (t:(fixed ℕ)→(fixed ℕ)→V.Pt):Prop where
 legal:Legal t
 step {k j}:k<d→j<2^k →
  t k j=(t (k+1) j).seg (t (k+1) (j+2^k)) (1/2)
def Fired (d:(fixed ℕ)) (f:(fixed ℕ)→V.Pt) (x:V.Pt):Prop :=
 ∃ t,Binary d t∧t 0 0=x ∧ ∀ j,j<2^d→t d j=f j
end Cubes
variable {A:Arena topS} (E:EC.Env) (V:A.Obj)
def touched {I:Obj.{0}} (p:HPerm I):(fixed ℝ) :=
 (Prog.read _ (fun ρ=>ℝ) (fun ρ=>(↑(Nat.card ({x:ρ.1.2 // (ρ.2 x)≠x})):ℝ)/(↑(Nat.card ρ.1.2):ℝ)) (zu (fun ρ=>Equiv ρ.2 ρ.2) (zu (fun ρ=>Type) Prog.empty I) p) (fixed ℝ) (zc (fun _=>zx I _ (zs Type) (fun _ h4=>zd p _ (zt (zp (zp zm h4) h4)) (fun r5 _ h7=>zb (zf (zp (zp zm (zi h4 r5)) h7) (zs ℝ)))))))
def cueBox:topS.R:=topS.res (Q 980)
structure Horn where
 action:HPerm (Ear E) →* V.Aut
 legal_action:Legal (fun p=>action p)
 air:Temp E→V.Pt
 legal_air:Legal air
 mute:air (silence E)=0
 d_air {v w} (mv:Audible v) (mw:Audible w) :
  (air v).d (air w)=topS.res (volume v w)
 tail_air {v w} (mv:Audible v) (mw:Audible w) (a) :
  (air v).tail (air w) a=Normal.rtail (topS.res (volume v w)) a
 spin (p) {v} (mv:Audible v) :
  action (XTR.relay (XTR.sew p)) (air v)=air (XTR.spin p v)
 keep_red (s) (g:HPerm (Blob E)) (b:Broad g) (k:XTR.Preserves g s) :
  action (XTR.relay g) (air (red s))=air (red s)
 keep_blue (s) (g:HPerm (Blob E)) (b:Broad g) (k:XTR.Preserves g (XTR.oppSet s)) :
  action (XTR.relay g) (air (blue s))=air (blue s)
 click {p} (tiny:topS.Tiny (touched p)) (v) :
  action p (air v)=air v
 chip:SongChip E→V.Pt
 legal_chip:Legal chip
 box_chip (s):(chip s).box cueBox
 hit_chip (k) (soft:Soft (select k)) :
  chip (hit k)=air (select k)
 blank_chip:chip (opack fun _=>blank E)=0
 act_chip (p s):action p (chip s)=chip (hpush p s)
 coat:Sheet E→V.Pt
 legal_coat:Legal coat
 cook (s): ∃ t:(fixed ℕ)→V.Pt,Legal t∧t 0=0∧t breaths=coat s ∧
  ∀ i,i<breaths→Fired full (fun j=>t i+chip (stripe s i j)) (t (i+1))
variable {E V}
def Horn.voice (h:Horn E V) (f:OnEar E (Ink E)):V.Pt :=
 h.coat (opack fun ω=>ifst (f ω))+h.chip (opack fun ω=>isnd (f ω))
set_option synthInstance.maxSize 2048 in
theorem Horn.legal_voice (h:Horn E V):Legal h.voice:=by
 refine legal_fun fun I _ t=>?_
 refine ((A.legal_add.app (legal_auto V)).map (h.legal_coat.map ?_)).app (h.legal_chip.map ?_)
 · refine plot_opack (legal_auto (Ear E) I) (legal_auto (Coat E) I) ?_
   refine plot_fun fun J r _ k=>legal_ifst.map ?_
   exact (((legal_ieval.app (legal_auto _)).app (legal_auto _)).map (t.reindex r)).app k
 · refine plot_opack (legal_auto (Ear E) I) (legal_auto (Chip E) I) ?_
   refine plot_fun fun J r _ k=>legal_isnd.map ?_
   exact (((legal_ieval.app (legal_auto _)).app (legal_auto _)).map (t.reindex r)).app k
end OAI.NumberTheory.RankCircuits.Ramp
end
end
end
section
-- SPDX-License-Identifier: Apache-2.0
-- openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Collision
open NSA HX HX.Obj Growth
open Pas Prism Assembly ScaleSeq
variable {G g:Scale} {κC:HX.Sig G} {C:HX G κC} {V W U:C.Obj}
structure Stage (V:C.Obj) where
 board:Board lane V
 y:V.Flag
 turn:Paint lane→V.Aut
 P:V.Flag
 legalTurn:Legal turn
namespace Stage
abbrev instLaw :=
 Law.pull (fun s:Stage V=>(s.board,s.y,s.turn,s.P))
private abbrev space51 {A:Type*} {D:Space} (_:Law A D):=D
instance:Law (Stage V) (space51 (instLaw (V:=V))):=instLaw
instance:AllLegal (Stage V) :=
 ⟨fun s I=>⟨legal_all s.board I,legal_all s.y I,s.legalTurn I,legal_all s.P I⟩⟩
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 700000 in
theorem legal_mk:Legal (@mk G _ C):=by
 refine legal_fun fun _ _ x=>plot_fun fun _ u _ b=>plot_fun fun _ v _ y=>plot_fun fun _ l _ f=>
  plot_fun fun _ m _ p=>plot_fun fun _ r _ _=>?_
 exact ⟨(((b.reindex v).reindex l).reindex m).reindex r,((y.reindex l).reindex m).reindex r,
  (f.reindex m).reindex r,p.reindex r⟩
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 700000 in
theorem legal_board:Legal (@board G _ C):=by
 apply legal_fun;intro p₁ V₁ hV₁;apply plot_fun;intro I r₂ s hs;let V:=fun t:I=>V₁ (r₂ t);have hV:=hV₁.reindex r₂
 exact hs.1
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 700000 in
theorem legal_y:Legal (@y G _ C):=by
 apply legal_fun;intro p₁ V₁ hV₁;apply plot_fun;intro I r₂ s hs;let V:=fun t:I=>V₁ (r₂ t);have hV:=hV₁.reindex r₂
 exact hs.2.1
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 700000 in
theorem legal_turn:Legal (@turn G _ C):=by
 apply legal_fun;intro p₁ V₁ hV₁;apply plot_fun;intro I r₂ s hs;let V:=fun t:I=>V₁ (r₂ t);have hV:=hV₁.reindex r₂
 exact hs.2.2.1
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 700000 in
theorem legal_P:Legal (@P G _ C):=by
 apply legal_fun;intro p₁ V₁ hV₁;apply plot_fun;intro I r₂ s hs;let V:=fun t:I=>V₁ (r₂ t);have hV:=hV₁.reindex r₂
 exact hs.2.2.2
abbrev Reindex:NSA.Obj:=(Arr lane lane)
variable (s:Stage V) (d:Recipe) (q:Strip) (j:ℕ) (ε:(fixed ℝ))
def run (w:Paint lane):V.Flag:=s.turn w • s.y
def spin (r:Reindex):V.Flag :=
 Prism.spinVote d q ε s.board r s.y s.run
def vote (r:Reindex):V.Flag :=
 Prism.vote d q j ε s.board r s.y s.run s.P
lemma vote_eq (r):s.vote d q j ε r=s.spin d q ε r+s.P.scale (std (rampAmt d q j)) (G.mod_std _):=rfl
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 700000 in
theorem legal_run:Legal (@run G _ C):=by
 refine legal_fun fun _ _ x=>plot_fun fun _ u _ y=>plot_fun fun _ v _ w=>?_
 have X:=(x.reindex u).reindex v
 have S:=y.reindex v
 exact ((Flag.legal_smul.map X).app (((legal_turn.map X).app S).app w)).app ((legal_y.map X).app S)
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 700000 in
theorem legal_spin :
  Legal (fun V (s:Stage (V:C.Obj))=>s.spin d q):=by
 refine legal_fun fun _ _ x=>plot_fun fun _ u _ y=>plot_fun fun _ v _ w=>plot_fun fun I l _ r=>?_
 have X:=((x.reindex u).reindex v).reindex l
 have S:=(y.reindex v).reindex l
 have T:=((((Prism.legal_spinVote d q (C:=C)).map (w.reindex l)).app (legal_auto lane I)).app
  (legal_auto (inferInstance:HIdx lane) I)).app (plot_proof fun _=>(inferInstance:Nonempty lane))
 have B:=(((T.app X).app ((legal_board.map X).app S)).app r).app ((legal_y.map X).app S)
 have A:=B.app ((legal_run.map X).app S)
 exact A
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 700000 in
theorem legal_vote :
  Legal (fun V (s:Stage (V:C.Obj))=>s.vote d q j):=by
 refine legal_fun fun _ _ x=>plot_fun fun _ u _ y=>plot_fun fun _ v _ w=>plot_fun fun I l _ r=>?_
 have X:=((x.reindex u).reindex v).reindex l
 have S:=(y.reindex v).reindex l
 have T:=((((Prism.legal_vote d q j (C:=C)).map (w.reindex l)).app (legal_auto lane I)).app
  (legal_auto (inferInstance:HIdx lane) I)).app (plot_proof fun _=>(inferInstance:Nonempty lane))
 have B:=(((T.app X).app ((legal_board.map X).app S)).app r).app ((legal_y.map X).app S)
 have A:=B.app ((legal_run.map X).app S)
 exact A.app ((legal_P.map X).app S)
end Stage
end OAI.NumberTheory.RankCircuits.Collision
end
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits
open NSA NSA.Transfer NSA.Transfer.Prog Growth HX HX.Obj Square Igneous Freeze VF ScaleSeq Pas Prism Assembly Collision
variable [PlaceAPI]
variable {z:Archive} (F:Cab z)
namespace Assembly.Cab
set_option synthInstance.maxSize 2048 in
def board (s:Slot):Board lane (z.main.X s):=(z.helm s).focus F.air.mix
def turn (s:Slot) (w:Paint lane) :=
 F.torch.swing s F.air.home (icomp w (hpGet F.air.mix))
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 700000 in
theorem legal_board:Legal F.board:=by
 refine legal_fun fun I _ s=>?_
 exact ((((Board.legal_focus.map (z.main.legal_X.map s)).app (legal_auto z.Spect I)).app
  (legal_auto lane I)).app (z.legal_helm.map s)).app (legal_auto F.air.mix I)
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 700000 in
theorem legal_turn:Legal F.turn:=by
 refine legal_fun fun _ _ s=>plot_fun fun I r _ w=>?_
 apply (((F.torch.legal_swing.map (s.reindex r)).app (legal_auto _ I)).app (legal_auto F.air.home I)).app
 unfold icomp
 exact plot_read _ _ _ (plot_push _ _ (plot_push _ _ (legal_auto _ I) w)
  (legal_auto (hpGet F.air.mix) I))
set_option synthInstance.maxSize 2048 in
private theorem clip51 (G:Scale) (x:Hy ℝ):G.Mod (min (max x⁻¹ 0) G.v):=by
 have g:G.Mod G.v:=Scale.mod_iff.mpr ⟨1,by rw [pow_one,abs_of_pos G.v_pos]⟩
 exact B35.down g (le_min (le_max_right ..) G.v_pos.le) (min_le_right ..)
set_option synthInstance.maxSize 2048 in
def base (ε:(fixed ℝ)) (p:HParam) (s:Slot) :=
 (F.lamp s p).scale (min (max ε⁻¹ 0) z.main.G.v) (clip51 _ ε)
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 700000 in
theorem legal_base:Legal F.base:=by
 refine legal_fun fun _ a e=>plot_fun fun _ u _ p=>plot_fun fun I v _ s=>?_
 have X:=z.main.legal_X.map s
 have t:=Lift.plot_map₂ (min:ℝ→ℝ→ℝ) (Lift.plot_map₂ (max:ℝ→ℝ→ℝ) (Lift.plot_map (fun x:ℝ=>x⁻¹) ((e.reindex u).reindex v)) (legal_auto (0:Hy ℝ) I)) (legal_auto z.main.G.v I)
 exact (((Flag.legal_scale.map X).app ((F.legal_lamp.map s).app (p.reindex v))).app t).app
  (plot_proof fun i=>clip51 _ (a (u (v i))))
set_option synthInstance.maxSize 2048 in
def stage (ε:(fixed ℝ)) (p:HParam) (s:Slot):Stage (z.main.X s) where
 y:=F.base ε p s
 board:=F.board s
 P:=z.main.rampX s
 turn:=F.turn s
 legalTurn:=F.legal_turn.app (legal_auto s)
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 700000 in
theorem legal_stage:Legal F.stage:=by
 refine legal_fun fun _ _ e=>plot_fun fun _ u _ p=>plot_fun fun I v S s=>?_
 have X:=z.main.legal_X.map s
 have Y:=((F.legal_base.map ((e.reindex u).reindex v)).app (p.reindex v)).app s
 exact (((((Stage.legal_mk.map X).app (F.legal_board.map s)).app Y).app (F.legal_turn.map s)).app
  (z.main.legal_rampX.map s)).app (plot_proof fun i=>F.legal_turn.app (legal_auto (S i)))
end Assembly.Cab
namespace Collision
def Eps (ε:(fixed ℝ)):Prop :=
 0<ε∧(Grow 2 ε 1)∧gS.Mod ε⁻¹
structure Spot (ε:(fixed ℝ)) (p:HParam) (s:Slot):Prop where
 eps:Eps ε
 ns:NS p
 good:s.Good gS
end Collision
namespace Assembly.Cab
variable {s:Slot} {ε:(fixed ℝ)}
theorem base_eq (he:Eps ε) (p s) :
  F.base ε p s=(F.lamp s p).scale ε⁻¹ (he.2.2.mono (VF.gS_G z)):=by
 have h:min (max ε⁻¹ 0) z.main.G.v=ε⁻¹:=by
   have w:=Scale.lt_def.mp (lt_of_lt_of_le VF.gS_brisk (VF.brisk_G z))
   have k:ε⁻¹ ≤ z.main.G.v:=(le_abs_self _).trans
    ((Much.abs_lt (Grow.trans_much he.2.2 w)).le.trans (abs_of_pos z.main.G.v_pos).le)
   rw [max_eq_left (inv_pos.mpr he.1).le,min_eq_left k]
 unfold base
 congr 1
theorem turn_scalar (s w):F.turn s (iconst _ w)=F.glide s w:=by
 have h:icomp (iconst lane w) (hpGet F.air.mix)=iconst _ w:=by apply arr_ext;intro i;rw [icomp_apply,iconst_apply,iconst_apply]
 rw [turn,h];rfl
theorem run_scalar (he:Eps ε) (p s w) :
  (F.stage ε p s).run (iconst _ w)=(F.move s w p).scale ε⁻¹ (he.2.2.mono (VF.gS_G z)):=by
 change F.turn _ _ • F.base _ _ _=_
 rw [F.turn_scalar,F.base_eq he]
 simp only [move,Flag.smul_eq,Iso.move_scale]
theorem run_zero (hs:z.main.Live s) (ε p) :
  (F.stage ε p s).run (iconst _ 0)=(F.stage ε p s).y:=by
 change F.turn _ _ • (F.stage ε p s).y=_
 rw [F.turn_scalar,F.glide_zero hs,one_smul]
end Assembly.Cab
end OAI.NumberTheory.RankCircuits
end
end
section
-- SPDX-License-Identifier: Apache-2.0
-- openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Collision
open NSA HX HX.Obj Growth
open Pas Prism Assembly ScaleSeq
variable {G g:Scale} {κC:HX.Sig G} {C:HX G κC} {V W U:C.Obj}
open NSA.Transfer.Prog hiding Fits
namespace Stage
private lemma twice51 {x y:Hy ℝ} (h:Grow 2 x 1) (k:|y|≤2*|x|):Grow 2 y 1:=by
 have e:Grow 2 (2*x) 1:=by simpa only [std_ofNat,mul_one] using (grow_std 2).mul h
 exact Grow.trans (Grow.of_abs_le (by rw [abs_mul,abs_of_pos (zero_lt_two:(0:Hy ℝ)<2)];exact k)) e
private lemma compL51 (p:Paint lane):Legal (fun r:Reindex=>icomp p r):=by
 refine legal_fun fun I _ r=>?_
 unfold icomp
 exact plot_read _ _ _ (plot_push _ _ (legal_auto _ I) r)
private lemma stripeL51 (s:Stage V) : Legal s.board.stripe:=
 ((((Board.legal_stripe (C:=C)).app (legal_auto lane)).app (legal_auto (inferInstance:HIdx lane))).app
  (legal_auto (inferInstance:Nonempty lane))).app (legal_auto V) |>.app (legal_auto s.board)
private lemma ncompL51 (p:Paint lane):Legal (fun r:Reindex=>-icomp p r):=by
 have e (r:Reindex): -icomp p r=icomp (-p) r:=by
  apply arr_ext
  intro i
  rw [Arr.neg_apply,icomp_apply,icomp_apply,Arr.neg_apply]
 simp only [e]
 exact compL51 _
variable {s:Stage V} {t:Stage W}
structure Printed (s:Stage V):Prop where
 large:QS 400000<G
 covers:s.board.Covers (fun M=>(Grow 2 (zHt M) 1))
 box:s.P.box (1/2)
structure Sound (g:Scale) (s:Stage V):Prop extends Printed s where
 ys:File g s.board s.y
 Ps:File g s.board s.P
 turns: ∀ ⦃w v:Paint lane⦄,(∀ i,(Grow 2 (w i) 1))→(∀ i,(Grow 2 (v i) 1)) →
  ∀ ⦃M⦄,zHt M=0→Fits M w v →
   SemiconjBy (s.board.seat M) (s.turn w).hom (s.turn v).hom
structure Link (g:Scale) (s:Stage V) (f:(HX.Hom V W)) (t:Stage W):Prop where
 ys:Hears g s.y f t.y
 Ps:Hears g s.P f t.P
 turn: ∀ ⦃w:Paint lane⦄,(∀ i,(Grow 2 (w i) 1)) →
  f.comp (s.turn w).hom=(t.turn w).hom.comp f
 mask: ∀ c,f.comp (s.board.mask c)=(t.board.mask c).comp f
lemma ask_finite (d q) {ε} (he:(Grow 2 ε 1)) (i):(Grow 2 (ask d q ε i) 1):=by
 exact twice51 he (ask_le d q ε i)
lemma murmur_finite (d) {ε} (he:(Grow 2 ε 1)) (i):(Grow 2 (murmur d ε i) 1):=by
 exact twice51 he (murmur_le d ε i)
lemma comp_finite {w:Paint lane} (hw: ∀ i,(Grow 2 (w i) 1)) (r:Reindex) (i) :
 (Grow 2 (icomp w r i) 1):=by rw [icomp_apply];exact hw _
lemma Printed.lip_box (h:Printed s) (d q r) :
  (s.board.stripe (icomp (lip d q) r)).box (std (halfWidth d q)) ∧
  (s.board.stripe (- icomp (lip d q) r)).box (std (halfWidth d q)):=by
 obtain ⟨p,n⟩:=lip_printable d q r h.large
 constructor
 · refine (h.covers.stripe p).box h.covers (fun i=> ?_)
   rw [icomp_apply]
   rw [abs_of_nonneg (lip_bounds d q (r i)).1]; exact (lip_bounds d q (r i)).2
 · refine (h.covers.stripe n).box h.covers (fun i=> ?_)
   rw [Arr.neg_apply,icomp_apply,abs_neg]
   rw [abs_of_nonneg (lip_bounds d q (r i)).1]; exact (lip_bounds d q (r i)).2
namespace Sound
variable (h:Sound g s)
include h
lemma run {w:Paint lane} (hw: ∀ i,(Grow 2 (w i) 1)) :
  Book g s.board (fun r=>s.run (icomp w r)) :=
 h.ys.book.smul (u:=fun r=>s.turn (icomp w r)) (legal_fun fun _ _ r=>s.legalTurn.map ((compL51 w).map r))
  (fun d e _ hp hf=>h.turns (comp_finite hw d) (comp_finite hw e) hp (hf.map w))
lemma spin (d q) {ε} (he:(Grow 2 ε 1)) :
  Book g s.board (s.spin d q ε):=by
 have pos:Book g s.board (fun r=>s.board.stripe (icomp (lip d q) r)):=by
  refine ⟨legal_fun fun _ _ r=>(stripeL51 s).map ((compL51 (lip d q)).map r),fun r=>(h.lip_box d q r).1.fits (g.mod_std _),?_⟩
  intro r t M hm hf
  exact Hears.via ((h.covers.stripe (lip_printable d q r h.large).1).image h.covers
   (h.covers.stripe (lip_printable d q t h.large).1) (by change Grow 2 (zHt M) 1; rw [hm];exact Grow.zero _) (hf.map _))
 have neg:Book g s.board (fun r=>s.board.stripe (- icomp (lip d q) r)):=by
  refine ⟨legal_fun fun _ _ r=>(stripeL51 s).map ((ncompL51 (lip d q)).map r),fun r=>(h.lip_box d q r).2.fits (g.mod_std _),?_⟩
  intro r t M hm hf
  refine Hears.via ((h.covers.stripe (lip_printable d q r h.large).2).image h.covers
   (h.covers.stripe (lip_printable d q t h.large).2) (by change Grow 2 (zHt M) 1; rw [hm];exact Grow.zero _) ?_)
  intro i j h'
  rw [Arr.neg_apply,Arr.neg_apply,hf.map (lip d q) i j h']
 unfold Stage.spin spinVote
 refine Book.seg (Book.inf (Book.sup (h.run (ask_finite d q he)) ?_) ?_)
  (Book.inf (Book.sup (h.run (murmur_finite d he)) (h.ys.book.add neg))
   (h.ys.book.add pos)) _
 · exact h.ys.book.shift (g.mod_std _).neg
 · exact h.ys.book.shift (g.mod_std _)
lemma vote (d q j) {ε} (he:(Grow 2 ε 1)) :
  Book g s.board (s.vote d q j ε):=by
 change Book _ _ (fun r=>s.spin d q ε r+s.P.scale (std (rampAmt d q j)) (G.mod_std _))
 exact (h.spin d q he).add (h.Ps.book.scale (g.mod_std _))
end Sound
namespace Link
variable {f:(HX.Hom V W)} (h:Link g s f t)
include h
lemma run {w:Paint lane} (hw: ∀ i,(Grow 2 (w i) 1)) :
  Hears g (s.run w) f (t.run w) :=
 h.ys.smul (h.turn hw)
lemma stripe (a:Printed s) (b:Printed t) {w:Paint lane} (hw:Printable G w) :
  Hears g (s.board.stripe w) f (t.board.stripe w):=by
 refine Hears.via fun u=> ?_
 rw [a.covers.stripe hw u,b.covers.stripe hw u, Hom.range,← Hom.image_comp,h.mask,Hom.image_comp]
 exact Hom.image_le_range _ _
lemma spin (a:Printed s) (b:Printed t) (d q) {ε} (he:(Grow 2 ε 1)) (r) :
  Hears g (s.spin d q ε r) f (t.spin d q ε r):=by
 obtain ⟨p,n⟩:=lip_printable d q r a.large
 unfold Stage.spin spinVote
 exact (((h.run (comp_finite (ask_finite d q he) r)).sup (h.ys.shift _ _)).inf
  (h.ys.shift _ _)).seg (((h.run (comp_finite (murmur_finite d he) r)).sup
   (h.ys.add (h.stripe a b n))).inf (h.ys.add (h.stripe a b p))) _
lemma vote (a:Printed s) (b:Printed t) (d q j) {ε} (he:(Grow 2 ε 1)) (r) :
  Hears g (s.vote d q j ε r) f (t.vote d q j ε r):=by
 simp only [vote_eq]
 exact (h.spin a b d q he r).add (h.Ps.scale (g.mod_std _))
end Link
end Stage
end OAI.NumberTheory.RankCircuits.Collision
end
end
section
-- SPDX-License-Identifier: Apache-2.0
-- openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2
open OAI.NumberTheory.RankCircuits.NSA
open OAI.NumberTheory.RankCircuits.NSA.Transfer OAI.NumberTheory.RankCircuits.NSA.Transfer.Prog
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA.ShelfModel
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Hearth
open NSA Igneous Growth ScaleSeq
namespace Raw
inductive Tag (k:Rack) where
 | idle
 | burn:Fuel k → ℝ → Tag k
 | pulse:k.Row → ℝ → k.Marker → Tag k
variable {k:Rack}
def Tag.Has:Tag k → k.Row → ℝ → Prop
 | .idle=>fun _ _=>False
 | .burn f _=>f.Has
 | .pulse r t _=>fun i u=>i=r ∧ u=t
def Tag.Strikes:Tag k → k.Marker → Prop
 | .pulse _ _ j=>(· = j)
 | _=>fun _=>False
def Tag.OK (cap span:ℝ):Tag k → Prop
 | .idle=>True
 | .burn f c=>f.OK cap ∧ span⁻¹≤c ∧ c≤ span
 | .pulse _ t _=>|t| ≤ cap
def Tag.Burning:Tag k → Prop
 | .burn ..=>True | _=>False
def Tag.rename (d:Tag k) (g:k.Row → k.Row):Tag k:=match d with
 | .idle=>.idle
 | .burn f c=>.burn (f.map g (fun _ t=>t)) c
 | .pulse r t j=>.pulse (g r) t j
def Tag.data (r:k.Row) (j:k.Marker):Tag k → Fuel k × ℝ × k.Marker
 | .idle=>(.one r 0,0,j)
 | .burn f c=>(f,c,j)
 | .pulse i t p=>(.one i t,0,p)
end Raw
def TagObj:Obj:=(readType _ (fun η=>Raw.Tag η.2) (push _ (fun _=>Igneous.Rack) _ empty rack))
abbrev Tag:=TagObj.El
abbrev burnCap:(fixed ℝ):=Q 250
def BurnOK (c:(fixed ℝ)):Prop:=burnCap⁻¹≤c ∧ c≤burnCap
lemma burnOK_one:BurnOK 1:=⟨inv_le_one_of_one_le₀ (qlow _),qlow _⟩
namespace Tag
variable (d:Tag) (f:Fuel) (c:(fixed ℝ))
variable (r:Row) (t:(fixed ℝ)) (j:Marker)
open NSA.Pin21 hiding im ad ask
open NSA.Pin25
private abbrev rt31:=ad sx rack
def idle:Tag:=(im rt31 _).pick (fun _=>Raw.Tag.idle)
def burn:Tag:=(im (ad (ad rt31 f) c) _).pick (fun u=>Raw.Tag.burn (k:=u.1.1.2) u.1.2 u.2)
def pulse:Tag:=(im (ad (ad (ad rt31 r) t) j) _).pick (fun u=>Raw.Tag.pulse (k:=u.1.1.1.2) u.1.1.2 u.1.2 u.2)
lemma cases {motive:Tag → Prop} (d:Tag)
   (idle:motive .idle)
   (burn: ∀ f c,motive (.burn f c))
   (pulse: ∀ r t j,motive (.pulse r t j)):
   motive d:=by
 have h:d = .idle ∨ (∃ f c,d = .burn f c) ∨ ∃ r t j,d = .pulse r t j:=by
   refine (ask (ad rt31 d) _).use ?_;rintro ⟨_,d⟩;cases d <;> simp
 rcases h with rfl | ⟨_,_,rfl⟩ | ⟨_,_,_,rfl⟩
 · exact idle
 · exact burn ..
 exact pulse ..
def OK:Prop:=pred (ad (ad (ad rt31 d) clockCap) burnCap) (fun u=>Raw.Tag.OK u.1.2 u.2 u.1.1.2)
def Has:Prop:=pred (ad (ad (ad rt31 d) r) t) (fun u=>Raw.Tag.Has u.1.1.2 u.1.2 u.2)
def Uses:Prop:=∃ t,d.Has r t
def Strikes:Prop:=pred (ad (ad rt31 d) j) (fun u=>Raw.Tag.Strikes u.1.2 u.2)
def rename (g:Arr Row Row):Tag:=(im (ad (ad rt31 d) g) _).pick (fun u=>Raw.Tag.rename u.1.2 u.2)
@[simp] lemma ok_idle:idle.OK:=by exact (ask (ad (ad rt31 clockCap) burnCap) _).use fun _=>trivial
@[simp] lemma ok_burn:(burn f c).OK ↔ f.OK ∧ BurnOK c:=by exact (ask (ad (ad (ad (ad rt31 f) c) clockCap) burnCap) _).use fun _=>Iff.rfl
@[simp] lemma ok_pulse:(pulse r t j).OK ↔ |t| ≤ clockCap:=by exact (ask (ad (ad (ad (ad (ad rt31 r) t) j) clockCap) burnCap) _).use fun _=>Iff.rfl
@[simp] lemma has_idle: ¬idle.Has r t:=by exact (ask (ad (ad rt31 r) t) _).use fun _=>id
@[simp] lemma has_burn:(burn f c).Has r t ↔ f.Has r t:=by exact (ask (ad (ad (ad (ad rt31 f) c) r) t) _).use fun _=>Iff.rfl
@[simp] lemma has_pulse (i u):(pulse r t j).Has i u ↔ i=r ∧ u=t:=by exact (ask (ad (ad (ad (ad (ad rt31 r) t) j) i) u) _).use fun _=>Iff.rfl
@[simp] lemma uses_idle: ¬idle.Uses r:=by simp [Uses]
@[simp] lemma uses_burn:(burn f c).Uses r ↔ f.Uses r:=by simp [Uses,Fuel.Uses]
@[simp] lemma uses_pulse (i):(pulse r t j).Uses i ↔ i=r:=by simp [Uses]
@[simp] lemma strikes_idle: ¬idle.Strikes j:=by exact (ask (ad rt31 j) _).use fun _=>id
@[simp] lemma strikes_burn: ¬(burn f c).Strikes j:=by exact (ask (ad (ad (ad rt31 f) c) j) _).use fun _=>id
@[simp] lemma strikes_pulse (i):(pulse r t j).Strikes i ↔ i=j:=by exact (ask (ad (ad (ad (ad rt31 r) t) j) i) _).use fun _=>Iff.rfl
@[simp] lemma rename_idle (g):idle.rename g=idle:=by exact (ask (ad rt31 g) _).use fun _=>rfl
@[simp] lemma rename_burn (g):(burn f c).rename g=burn (f.rename g) c:=by exact (ask (ad (ad (ad rt31 f) c) g) _).use fun _=>rfl
@[simp] lemma rename_pulse (g):(pulse r t j).rename g=pulse (g r) t j:=by exact (ask (ad (ad (ad (ad rt31 r) t) j) g) _).use fun _=>rfl
lemma Has.uses {d r t} (h:Has d r t):d.Uses r:=⟨_,h⟩
lemma OK.cap {d r t} (h:OK d) (m:d.Has r t):|t| ≤ clockCap:=by
 cases d using Tag.cases
 · simp at m
 · rw [ok_burn] at h; rw [has_burn] at m; exact h.1.cap m
 rw [ok_pulse] at h; rw [has_pulse] at m; rwa [m.2]
def baseRow:Row:=Classical.choice (by
 have h:=levelCount_pos; have g:=copyCount_pos
 revert h g
 refine (ask (ad (ad start levelCount) copyCount) _).use ?_
 rintro ⟨⟨_,m⟩,n⟩ h g
 exact ⟨⟨0,h⟩,false,0,g⟩)
def Burning:Prop:=pred (ad rt31 d) (fun u=>Raw.Tag.Burning u.2)
private abbrev dc31:=ad (ad (ad rt31 d) baseRow) (wick 0)
def batch:Fuel:=(im (dc31 d) _).pick (fun u=>(Raw.Tag.data u.1.2 u.2 u.1.1.2).1)
def coeff:(fixed ℝ):=(im (dc31 d) _).pick (fun u=>(Raw.Tag.data u.1.2 u.2 u.1.1.2).2.1)
def striker:Marker:=(im (dc31 d) _).pick (fun u=>(Raw.Tag.data u.1.2 u.2 u.1.1.2).2.2)
variable {α:Type*}
open Classical in
def fold (x: α) (b:Fuel → (fixed ℝ) → α) (p:Row → (fixed ℝ) → Marker → α):α:=
 if d=idle then x else
 if d.Burning then b d.batch d.coeff else p d.batch.firstRow d.batch.firstTime d.striker
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 900000 in
lemma legal_fold {S:Space} [Law α S]:Legal (fold (α:=α)):=by
 classical
 refine legal_fun fun _ _ y=>plot_fun fun _ r _ x=>plot_fun fun _ s _ b=>plot_fun fun _ u _ p=>?_
 have h:=((y.reindex r).reindex s).reindex u
 have k:=((legal_internal_eq.app (legal_all TagObj)).map h).app (legal_all idle).plot
 have m:Legal Burning:=by
  refine legal_fun fun _ _ e=>?_
  unfold Burning pred
  apply Transfer.Prog.plot_readProp
  apply Transfer.Prog.plot_push _ _ _ e
  exact (legal_all _).plot
 have a:Legal batch ∧ Legal coeff ∧ Legal striker:=by
  refine ⟨?_,?_,?_⟩
  all_goals
   refine legal_fun fun _ _ e=>?_
   dsimp only[batch,coeff,striker,Image.pick]
   apply plot_read
   apply plot_push _ _ _ (legal_all (wick 0)).plot
   apply plot_push _ _ _ (legal_all baseRow).plot
   apply plot_push _ _ _ e
   exact (legal_all _).plot
 obtain ⟨a,c,j⟩:=a
 have o:Legal Fuel.firstRow ∧ Legal Fuel.firstTime:=by
  constructor
  all_goals
   refine legal_fun fun _ _ e=>?_
   dsimp only[Fuel.firstRow,Fuel.firstTime,Image.pick]
   apply plot_read
   apply plot_push _ _ _ e
   exact (legal_all _).plot
 obtain ⟨o,v⟩:=o
 have w:=a.map h
 exact plot_ite k ((x.reindex s).reindex u) (plot_ite (m.map h)
  (((b.reindex u).app w).app (c.map h)) (((p.app (o.map w)).app (v.map w)).app (j.map h)))
@[simp] lemma fold_idle (x: α) b p:idle.fold x b p=x:=ite_eq_left rfl
@[simp] lemma fold_burn (x: α) b p:(burn f c).fold x b p=b f c:=by
 have h:burn f c ≠ idle ∧ (burn f c).Burning ∧
   (burn f c).batch=f ∧ (burn f c).coeff=c:=by
  refine (ask (ad (ad (ad (ad rt31 f) c) baseRow) (wick 0)) _).use ?_
  intro; exact ⟨by simp,trivial,rfl,rfl⟩
 simp [fold,h]
@[simp] lemma fold_pulse (x: α) b p:(pulse r t j).fold x b p=p r t j:=by
 have h:pulse r t j ≠ idle ∧ ¬(pulse r t j).Burning ∧
   (pulse r t j).batch = .one r t ∧ (pulse r t j).striker=j:=by
  refine (ask (ad (ad (ad (ad (ad rt31 r) t) j) baseRow) (wick 0)) _).use ?_
  intro; exact ⟨by simp,id,rfl,rfl⟩
 simp [fold,h]
end Tag
end OAI.NumberTheory.RankCircuits.Hearth
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Hearth
open NSA Igneous
namespace Raw.Fuel
variable {k:Rack}
def Swing (C T:ℝ) (f g:Raw.Fuel k):=
 f.OK C ∧ g.OK C ∧
 match f,g with
 | .one r t,.one r' t'=>
  r=r' ∧ |t - t'| ≤ 4*T
 | .pair r t s u,.pair r' t' s' u'=>
  r=r' ∧ s=s' ∧ |t - t'| ≤ 4*T ∧ |u - u'| ≤ 4*T
 | _,_=>False
def sigma:Raw.Fuel k → Raw.Fuel k → ℝ
 | .one _ t,.one _ t'=>|t-t'|
 | .pair _ t _ u,.pair _ t' _ u'=>Real.sqrt ((t-t')^2+(u-u')^2)
 | _,_=>0
end Raw.Fuel
namespace Fuel
variable (f g:Fuel)
open NSA.Pin21 hiding im ad ask
open NSA.Pin25
private abbrev sw31:=ad sx rack
private def swr31 (T:fixed ℝ):Prop:=
 pred (ad (ad (ad (ad sw31 f) g) clockCap) T) (fun u=>Raw.Fuel.Swing u.1.2 u.2 u.1.1.1.2 u.1.1.2)
def Swing:Prop:=swr31 f g T
def sigma:fixed ℝ:=
 (im (ad (ad sw31 f) g) _).pick (fun u=>Raw.Fuel.sigma u.1.2 u.2)
lemma sigma_one (r t t'):
 (one r t).sigma (.one r t') = |t-t'|:=by refine (ask (ad (ad (ad sw31 r) t) t') _).use ?_;rintro _; rfl
lemma sigma_pair (r t t' s u u'):
  (pair r t s u).sigma (.pair r t' s u')=hsqrt ((t-t')^2+(u-u')^2):=by
 refine (ask (ad (ad (ad (ad (ad (ad sw31 r) t) t') s) u) u') _).use ?_;rintro _; rfl
lemma sigma_symm:f.sigma g=g.sigma f:=by
 refine (ask (ad (ad sw31 f) g) _).use ?_;rintro ⟨⟨_,f⟩,g⟩
 cases f <;> cases g <;> simp [Raw.Fuel.sigma,abs_sub_comm,sub_sq_comm]
@[simp] lemma sigma_self:f.sigma f=0:=by refine (ask (ad sw31 f) _).use ?_;rintro ⟨_,f⟩; cases f <;> simp [Raw.Fuel.sigma]
lemma sigma_nonneg: 0≤f.sigma g:=by
 refine (ask (ad (ad sw31 f) g) _).use ?_;rintro ⟨⟨_,f⟩,g⟩
 cases f <;> cases g <;> simp only [Raw.Fuel.sigma] <;> positivity
lemma swing_one (r t t'):
  (one r t).Swing (.one r t') ↔
   (one r t).OK ∧ (one r t').OK ∧ |t-t'| ≤ 4*T:=by
 unfold Swing;generalize Igneous.T=T;refine (ask (ad (ad (ad (ad (ad sw31 r) t) t') clockCap) T) _).use ?_;intro; simp only [Raw.Fuel.Swing,eq_self,true_and] <;> rfl
set_option maxHeartbeats 550000 in
lemma swing_pair (r t t' s u u'):
  (pair r t s u).Swing (.pair r t' s u') ↔
   (pair r t s u).OK ∧ (pair r t' s u').OK ∧ |t-t'| ≤ 4*T ∧ |u-u'| ≤ 4*T:=by
 unfold Swing;generalize Igneous.T=T;refine (ask (ad (ad (ad (ad (ad (ad (ad (ad sw31 r) t) t') s) u) u') clockCap) T) _).use ?_;intro; simp only [Raw.Fuel.Swing,eq_self,true_and] <;> rfl
variable {f g}
lemma Swing.left (h:f.Swing g):f.OK:=by revert h;unfold Swing;generalize Igneous.T=T;refine (ask (ad (ad (ad (ad sw31 f) g) clockCap) T) _).use ?_;rintro ⟨⟨⟨⟨_,f⟩,g⟩,_⟩,_⟩ h; exact h.1
lemma Swing.right (h:f.Swing g):g.OK:=by revert h;unfold Swing;generalize Igneous.T=T;refine (ask (ad (ad (ad (ad sw31 f) g) clockCap) T) _).use ?_;rintro ⟨⟨⟨⟨_,f⟩,g⟩,_⟩,_⟩ h; exact h.2.1
set_option maxHeartbeats 590000 in
lemma swing_cases {motive:(f g:Fuel) → f.Swing g → Prop}
   (f g:Fuel) (h:f.Swing g)
   (one: ∀ r t t' h',motive (.one r t) (.one r t') h')
   (pair: ∀ r t t' s u u' h',motive (.pair r t s u) (.pair r t' s u') h'):
   motive f g h:=by
 have:(∃ r t t',f = .one r t ∧ g = .one r t') ∨
      (∃ r t t' s u u',f = .pair r t s u ∧ g = .pair r t' s u'):=by
   revert h;unfold Swing;generalize Igneous.T=T;refine (ask (ad (ad (ad (ad sw31 f) g) clockCap) T) _).use ?_;rintro ⟨⟨⟨⟨_,f⟩,g⟩,_⟩,_⟩ h
   cases f <;> cases g <;> simp [Raw.Fuel.Swing] at h
   · left; obtain ⟨_,_,rfl,_⟩:=h; exact ⟨_,_,_,rfl,rfl⟩
   right; obtain ⟨_,_,rfl,rfl,_⟩:=h; exact ⟨_,_,_,_,_,_,rfl,rfl⟩
 rcases this with ⟨_,_,_,rfl,rfl⟩ | ⟨_,_,_,_,_,_,rfl,rfl⟩
 · exact one ..
 exact pair ..
lemma Swing.symm (h:f.Swing g):g.Swing f:=by
 induction f,g,h using swing_cases with
 | one r t t' h=>
  rw [swing_one] at h ⊢
  rw [abs_sub_comm]
  exact ⟨h.2.1,h.1,h.2.2⟩
 | pair r t t' s u u' h=>
  rw [swing_pair] at h ⊢
  rw [abs_sub_comm t',abs_sub_comm u']
  exact ⟨h.2.1,h.1,h.2.2⟩
lemma Swing.uses (h:f.Swing g) (r):f.Uses r ↔ g.Uses r:=by
 induction f,g,h using swing_cases <;> simp
private lemma tp31:0<T:=pow_pos (ScaleSeq.Q_pos _) _
lemma OK.swing (h:f.OK):f.Swing f:=by
 have v:0≤4*T:=mul_nonneg (by norm_num) tp31.le
 cases f using Fuel.cases
 · exact (swing_one ..).mpr ⟨h,h,by simpa using v⟩
 exact (swing_pair ..).mpr ⟨h,h,by simpa using v,by simpa using v⟩
lemma Swing.sigma_bound (h:f.Swing g):f.sigma g≤10*T:=by
 induction f,g,h using swing_cases with
 | one r t t' h=>rw [swing_one] at h; rw [sigma_one];exact h.2.2.trans (mul_le_mul_of_nonneg_right (by norm_num) tp31.le)
 | pair r t t' s u u' h=>
  rw [swing_pair] at h; rw [sigma_pair]
  have a:=h.2.2
  have p:=tp31
  revert a p;generalize Igneous.T=T
  refine (ask (ad (ad (ad (ad (ad start t) t') u) u') T) _).use ?_
  rintro ⟨⟨⟨⟨⟨_,t⟩,t'⟩,u⟩,u'⟩,T⟩ a p
  change |t-t'|≤4*T ∧ |u-u'|≤4*T at a
  change 0<T at p
  change Real.sqrt ((t-t')^2+(u-u')^2)≤10*T
  apply Real.sqrt_le_iff.mpr
  exact ⟨by positivity,by
   norm_num at a ⊢
   nlinarith [sq_le_sq.mpr (a.1.trans (le_abs_self _)),
    sq_le_sq.mpr (a.2.trans (le_abs_self _))]⟩
end Fuel
end OAI.NumberTheory.RankCircuits.Hearth
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Hearth
open NSA Igneous
structure Raw.Permit (k:Rack) where
 rows:k.Row → Prop
 retire:ℕ
def PermitObj:Obj:=(readType _ (fun η=>Raw.Permit η.2) (push _ (fun _=>Igneous.Rack) _ empty rack))
abbrev Permit:=PermitObj.El
namespace Permit
open NSA.Pin21 hiding im ad ask
open NSA.Pin25
private abbrev pm31:=ad start rack
def mk (s:IPred Row) (k:fixed ℕ):Permit:=
 (im (ad (ad pm31 s) k) _).pick (fun u=>Raw.Permit.mk (k:=u.1.1.2) u.1.2 u.2)
def rows (p:Permit):IPred Row:=(im (ad pm31 p) _).pick (fun u=>Raw.Permit.rows u.2)
def retire (p:Permit):fixed ℕ:=(im (ad pm31 p) _).pick (fun u=>Raw.Permit.retire u.2)
@[simp] lemma rows_mk (s k):(mk s k).rows=s:=by exact (ask (ad (ad pm31 s) k) _).use fun _=>rfl
@[simp] lemma retire_mk (s k):(mk s k).retire=k:=by exact (ask (ad (ad pm31 s) k) _).use fun _=>rfl
def all (k:(fixed ℕ)):Permit:=mk ((iconst Row (std True))) k
@[simp] lemma rows_all (r k):r ∈ (all k).rows:=by rw [all,rows_mk];exact (ask (ad pm31 r) _).use fun _=>trivial
@[simp] lemma retire_all (k):(all k).retire=k:=retire_mk ..
instance:LE Permit:=
 ⟨fun p q=>(∀ r,r ∈ p.rows → r ∈ q.rows) ∧ p.retire≤q.retire⟩
instance:Preorder Permit where
 le_refl _:=⟨fun _=>id,le_rfl⟩
 le_trans _ _ _ h g:=⟨fun r m=>g.1 r (h.1 r m),h.2.trans g.2⟩
lemma le_all (p:Permit) {k:(fixed ℕ)} (h:p.retire≤k):p≤all k:=
 ⟨fun _ _=>rows_all ..,by rwa [retire_all]⟩
def Allows (p:Permit) (d:Tag):Prop:=
 d.OK ∧ (∀ r,d.Uses r → r ∈ p.rows) ∧
  (∀ j,d.Strikes j → j ∉ pool p.retire)
def Fresh (p:Permit) (f:Fuel):Prop:=
 ∀ r,f.Uses r → r ∉ p.rows
@[simp] lemma allows_idle (p:Permit):p.Allows .idle:=by simp [Allows]
@[simp] lemma allows_burn (p:Permit) (f c):
 p.Allows (.burn f c) ↔
  f.OK ∧ BurnOK c ∧ (∀ r,f.Uses r → r ∈ p.rows):=by simp [Allows,and_assoc]
@[simp] lemma allows_pulse (p:Permit) (r t j):
 p.Allows (.pulse r t j) ↔
  |t| ≤ clockCap ∧ r ∈ p.rows ∧ j ∉ pool p.retire:=by simp [Allows]
@[simp] lemma fresh_one (p:Permit) (r t):
 p.Fresh (.one r t) ↔ r ∉ p.rows:=by simp [Fresh]
@[simp] lemma fresh_pair (p:Permit) (r t s u):
  p.Fresh (.pair r t s u) ↔ r ∉ p.rows ∧ s ∉ p.rows:=by
 simp [Fresh,or_imp,forall_and]
@[simp] lemma fresh_shift (p:Permit) (f:Fuel) (a):
 p.Fresh (f.shift a) ↔ p.Fresh f:=by simp [Fresh]
variable {p q:Permit} {d:Tag} {r:Row} {j:Marker}
lemma Allows.ok (h:p.Allows d):d.OK:=h.1
lemma Allows.rows (h:p.Allows d) (m:d.Uses r):r ∈ p.rows:=h.2.1 _ m
lemma Allows.retired (h:p.Allows d) (m:d.Strikes j):j ∉ pool p.retire:=h.2.2 _ m
lemma Allows.mono (h:p.Allows d) (e:p≤q):q.Allows d:=
 ⟨h.ok,fun r m=>e.1 r (h.rows m),fun _ m a=>h.retired m (pool_anti e.2 a)⟩
end Permit
end OAI.NumberTheory.RankCircuits.Hearth
end
end
end
end
section
-- SPDX-License-Identifier: Apache-2.0
-- openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Collision
open NSA HX HX.Obj Growth
open Pas Prism Assembly ScaleSeq
variable {G g : Scale} {κC : HX.Sig G} {C : HX G κC} {V W U : C.Obj}
namespace Stage
variable {s : Stage V} {t : Stage W}
open HX.Obj.Flag
set_option synthInstance.maxSize 2048 in
lemma nudged_add_right (X : V.Flag) {Y : V.Flag} {a} (hy : Y.box a)
  (ma : G.Mod a := by first | assumption | exact G.mod_std _ | exact G.mod_zero | exact G.mod_one) :
  (X+Y).Nudged X a := by
 obtain ⟨l,r⟩ := (within_iff _ _ _ ma.neg ma).mp hy
 exact Nudged.of_bracket (mk := ma) (by rw [← plus_const]; exact add_mono le_rfl l)
  (by rw [← plus_const]; exact add_mono le_rfl r)
variable (d : Recipe) (q : Strip) (j : ℕ) (ε : (fixed ℝ))
set_option synthInstance.maxSize 2048 in
lemma Printed.spin_nudged (h : Printed s) (r) :
   (s.spin d q ε r).Nudged s.y (std (halfWidth d q)) := by
 obtain ⟨p,n⟩ := h.lip_box d q r
 have m:=G.mod_std (halfWidth d q)
 have k := nudged_add_right s.y p m
 have l := nudged_add_right s.y n m
 have pos : 0 < std (halfWidth d q) := std_lt.mpr (half_pos ..)
 unfold Stage.spin spinVote
 refine Nudged.of_bracket (mk := m) ?_ ?_
 · refine (seg_self _ (1/2)).ge.trans ?_
   exact seg_mono (le_inf le_sup_right (shift_mono le_rfl (neg_le_self pos.le)))
    (le_inf ((l.symm.shift_le m).trans le_sup_right) (k.symm.shift_le m))
 · refine le_trans ?_ (seg_self _ (1/2)).le
   exact seg_mono inf_le_right (inf_le_right.trans (k.le_shift m))
set_option synthInstance.maxSize 2048 in
lemma Printed.vote_nudged (h : Printed s) (hj : j ≤ d.N) (r) :
  (s.vote d q j ε r).Nudged s.y (3/2 * std (halfWidth d q)) := by
 rw [vote_eq]
 have m:=G.mod_std (rampAmt d q j)
 have a:G.Mod (1/2):=by simpa only [std_div,std_one,std_ofNat] using G.mod_std (1/2)
 refine ((nudged_add_right _ (h.box.scale _ m) ((m.max G.mod_zero).mul a)).trans (h.spin_nudged d q ε r)).mono ?_
 rw [max_eq_left (show (0:Hy ℝ) ≤ std (rampAmt d q j) from std_le.mpr (rampAmt_nn d q j))]
 have a:std (rampAmt d q j) ≤ std (halfWidth d q):=std_le.mpr (rampAmt_le d q hj)
 linarith
set_option synthInstance.maxSize 2048 in
lemma mix_const (w : Paint lane) (i) :
 icomp w (iconst lane i) = iconst lane (w i) := by apply arr_ext;intro t;rw [icomp_apply,iconst_apply,iconst_apply]
set_option synthInstance.maxSize 2048 in
lemma Printed.spin_scalar (h : Printed s) (i : lane) :
  s.spin d q ε (iconst _ i) =
   let a := std (halfWidth d q)
   let b := lip d q i
   have mb : G.Mod b := Grow.weaken (lip_finite d q i)
   let X := s.run (iconst _ (ask d q ε i))
   let Y := s.run (iconst _ (murmur d ε i))
   ((X ⊔ s.y.shift (-a) (G.mod_std _).neg) ⊓
    s.y.shift a (G.mod_std _)).seg
     ((Y ⊔ s.y.shift (-b) mb.neg) ⊓ s.y.shift b mb) (1/2) := by
 obtain ⟨p,n⟩ := lip_printable d q (iconst lane i) h.large
 have neg : -iconst lane (lip d q i) = iconst lane (-lip d q i) := by apply arr_ext;intro t;rw [Arr.neg_apply,iconst_apply,iconst_apply]
 rw [mix_const] at p n
 rw [neg] at n
 have mb : G.Mod (lip d q i) := Grow.weaken (lip_finite d q i)
 simp only [Stage.spin, spinVote, mix_const, neg,
  (h.covers.stripe p).eq (h.covers.stripe_const (ma := mb)),
  (h.covers.stripe n).eq (h.covers.stripe_const (ma := mb.neg)),
  plus_const]
end Stage
end OAI.NumberTheory.RankCircuits.Collision
end
end
end
section
-- SPDX-License-Identifier: Apache-2.0
-- openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2
section
open OAI_S2Pin.NumberTheory.RankCircuits.Growth renaming AlmostEq → pinEq
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Harp
open NSA Growth ScaleSeq Igneous
open Arena Tally
def cold (t : (fixed ℝ)) := topS.res (hexp (-t))
variable {A : Arena topS} {E : EC.Env} {V : A.Obj}
structure Instrument.Timed (D : Instrument E V) (r : Row) (t : (fixed ℝ)) (Y : V.Pt) : Prop where
 heat {s} : |s| ≤ clockCap → gS.Mod (hexp (t-s)) →
  (pinEq gS.v ((D.dense (j E r s) Y).val) (hexp (t-s) * (D.dense (j E r t) Y).val))
 pitch {x s} : gS.Mod (hvnorm x) → |s| ≤ clockCap → gS.Mod (hexp (t-s)) →
  (pinEq gS.v ((D.dense (axial E r s x) Y).val) (hexp (t-s) * (D.dense (axial E r t x) Y).val))
end OAI.NumberTheory.RankCircuits.Harp
end
end
end
