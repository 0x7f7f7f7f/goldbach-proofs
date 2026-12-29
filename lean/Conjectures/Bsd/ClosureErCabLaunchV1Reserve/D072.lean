import Conjectures.Bsd.ClosureErCabLaunchV1Reserve.D071
import Conjectures.Bsd.ClosureErCabLaunchV1Reserve.D069
import Conjectures.Bsd.ClosureErCabLaunchV1Reserve.D070
section
-- SPDX-License-Identifier: Apache-2.0
-- Transfer terms adapted from Yao Xu,cadamcat/tate-shafarevich-finiteness-lean4 at 7f684fc5d47bc2c0db67b59a84d9485c237994bf
-- openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Gate
open Gems OAI.NumberTheory.EllipticRank.Inv OAI.NumberTheory.RankCircuits
abbrev Script.Price (t: Script) (r: Shard):= Db (t.cat r).tokens.Sym t.clock
namespace Cast
variable {t: Script} {r: Shard} (x: Cast t r)
abbrev cues (c: Ctx (t.cat r).Sym): Flow.Ctx t.P.flow:=
 .ofFamily fun i => (x.packet (c.slot i)).desk
abbrev messages (c: Ctx (t.cat r).Sym) (a: (x.cues c).Ω): c.Ω:=
 c.symbols.symm fun i => (x.packet (c.slot i)).signal (a i)
def physical: Db (t.cat r).Sym t.clock:= fun q =>
 (x.cues q.c).Q (t.mode q.v) (fun i => t.n * q.s i)
  (((t.toTest q.v q.t).retime (t.n * ·)).pull (x.messages q.c)) /
  t.Z r + ∑ i,q.s i * x.rate (q.c.slot i)
structure Direct (p: t.Price r): Prop where
 plain (q: Query (t.cat r).Sym t.clock)
   (h: q.c.size ≤ t.I.M ^ 5)
   (good: ∀ i,t.plain r (q.c.slot i)) :
  p ((t.cat r).offer.query q) = x.physical q
 winner (j: t.J) :
  x.score j ≤ - x.cost (.key (.win j)) +
   t.I.L * p.rkey (.seed (.win j)) -
   2 * t.I.L * (x.award j).ask (t.cat r).offer p
    (.single (t.cat r).tokens (.seed (.win j))) + t.I.dust
end Cast
end Gate
end EllipticRank
end NumberTheory
end OAI
end
end
end
section
-- SPDX-License-Identifier: Apache-2.0
-- openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.LEX
open OAI.NumberTheory.RankCircuits
open DeskTheory DeskTheory.Proof
open OAI.NumberTheory.RankCircuits.Flow (Test Read Ctx)
open Filter
open scoped Topology NumberField
structure Env where
 K : Type
 [field : Field K]
 [num : NumberField K]
 S : Scene
 C : Config.Costs S K
 kit : Kit C
 D : ℝ
 D_pos : 0 < D
 Z : ℝ
 Z_pos : 0 < Z
 Kind : Type
 Arg : Kind → Type
 Pad : Kind → Type
 pad (k : Kind) : Station C (Pad k)
 Out : Kind → Type
 residual (k : Kind) : Arg k → Pad k → Out k
instance cabLaunchInst0110x1 : (fun {t : Sort _} (_ : t) => t) (@Env.field) := @Env.field
instance cabLaunchInst0110x2 : (fun {t : Sort _} (_ : t) => t) (@Env.num) := @Env.num
namespace Env
variable (E : Env)
abbrev Place := FinPlace E.K
abbrev Mode := Option E.Place
abbrev port (v : E.Mode) := DeskTheory.ports E.S v
abbrev P := E.kit.setup
abbrev flow := E.kit.flow
instance (k : E.Kind) : Nonempty (E.Pad k) := (E.pad k).nonempty
instance (k : E.Kind) : Finite (E.Pad k) := (E.pad k).finite
structure Color where
 n : ℕ
 h : ℕ
 reel : Reel E.C (Fin (h + 1)) (Fin (n + 1))
 ready : reel.Ready
variable {E}
abbrev Color.Sym (c : E.Color) := Fin (c.n + 1)
def Color.st (c : E.Color) : Station E.C c.Sym := c.ready.box
variable (E)
structure Root where
 color : E.Color
 index : ℕ
theorem Root.ext {E : Env} {x y : Root E}
  (h0 : x.color = y.color) (h1 : x.index = y.index) : x = y := by
 cases x
 cases y
 simp_all
variable {E}
abbrev Root.Sym (r : E.Root) := r.color.Sym
abbrev Root.st (r : E.Root) : Station E.C r.Sym := r.color.st
def Name (E : Env) (n : ℕ) (k : E.Kind) : Type :=
 ((∀ r : E.Root, r.Sym) × (∀ (i : Fin n) (j : E.Kind), E.Name i j → E.Pad j)) → E.Arg k
termination_by n
decreasing_by exact Fin.isLt i
abbrev Levels (E : Env) (n : ℕ) :=
 (∀ r : E.Root, r.Sym) × (∀ (i : Fin n) (j : E.Kind), E.Name i j → E.Pad j)
def Name.equiv (n : ℕ) (k : E.Kind) : E.Name n k ≃ (E.Levels n → E.Arg k) :=
 Equiv.cast (by rw [Env.Name])
structure Key (E : Env) where
 n : ℕ
 kind : E.Kind
 name : E.Name n kind
inductive Spot (E : Env)
 | root (r : E.Root)
 | key (a : E.Key)
namespace Spot
def level : E.Spot → ℕ
 | root _ => 0
 | key a => a.n + 1
def Sym : E.Spot → Type
 | root r => r.Sym
 | key a => E.Pad a.kind
def st : (p : E.Spot) → Station E.C p.Sym
 | root r => r.st
 | key a => E.pad a.kind
abbrev bundle (p : E.Spot) : E.flow.Desk := ⟨p.Sym, E.kit.box p.st⟩
instance (p : E.Spot) : Nonempty p.Sym := p.st.nonempty
instance (p : E.Spot) : Finite p.Sym := p.st.finite
end Spot
def Ω (E : Env) := ∀ p : E.Spot, p.Sym
instance : Nonempty E.Ω := inferInstanceAs (Nonempty (∀ p : E.Spot, p.Sym))
def Spot.sym (p : E.Spot) (ω : E.Ω) : p.Sym := ω p
def Root.sym (r : E.Root) : E.Ω → r.Sym := (Spot.root r).sym
def Key.pad (a : E.Key) : E.Ω → E.Pad a.kind := (Spot.key a).sym
def levels (n : ℕ) (ω : E.Ω) : E.Levels n :=
 ⟨fun r => r.sym ω, fun i k name => ω (.key ⟨i,k,name⟩)⟩
def Key.arg (a : E.Key) : E.Ω → E.Arg a.kind :=
 Name.equiv _ _ a.name ∘ levels _
def Key.res (a : E.Key) (ω : E.Ω) : E.Out a.kind :=
 E.residual _ (a.arg ω) (a.pad ω)
def First {k : E.Kind} (f : E.Ω → E.Arg k) (n : ℕ) (name : E.Name n k) : Prop :=
 (∃ x y, f x ≠ f y) ∧
 (Key.mk n k name).arg = f ∧
 ∀ m (b : E.Name m k), (Key.mk m k b).arg = f → n ≤ m
open Classical in
def split (E : Env) (k : E.Kind) (f : E.Ω → E.Arg k) : E.Ω → E.Pad k :=
 if h : ∃ n, ∃ a, First f n a then (Key.mk h.choose k h.choose_spec.choose).pad
 else fun _ ↦ Classical.ofNonempty
end Env
end OAI.NumberTheory.EllipticRank.LEX
end
end
end
section
-- SPDX-License-Identifier: Apache-2.0
-- openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2
open OAI_S2Pin.NumberTheory.RankCircuits.Growth renaming AlmostLE→PL94,AlmostEq→PE94,Much→PM94
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square
open NSA Growth HX Obj Dense
namespace Params
variable (z:Params)
def cuff (c:Quote):=(z.ports:(fixed Real)) - c.s.mu
end Params
namespace Plates
variable (z:Plates true) [z.G.Small Quota]
abbrev Load (c:Quote):=
 (HX.Obj.prod (((HX.Obj.prod ((z.V c.x).pow Quota) (z.V c.y)))) (z.V (z.cuff c)))
abbrev closeUp (c:Quote):=z.linkUp c.s.mu (z.cuff c) z.ports
abbrev issueCols (c:Quote) (f:z.Cart):=z.emitCols c.s c.x c.y f
lemma legal_load:Legal z.Load:=by
 refine legal_fun fun I _ k=>?_
 have q:=Lift.plot_map QuoteData.s k
 have u:=Lift.plot_map₂ (· * ·) (Lift.plot_map Stamp.t q)
  (Lift.plot_map Band.ell (Lift.plot_map Stamp.toBand q))
 have f:=Lift.plot_map₂ (· - ·) (legal_auto (z.ports:NSA.fixed ℝ) I) u
 have x:=z.toSheets.legal_V.map (Lift.plot_map QuoteData.x k)
 have y:=z.toSheets.legal_V.map (Lift.plot_map QuoteData.y k)
 have w:=((Obj.legal_pow.map x).app (legal_auto Quota I)).app (plot_proof fun _=>(inferInstance:z.G.Small Quota))
 exact (Obj.legal_prod.map ((Obj.legal_prod.map w).app y)).app (z.toSheets.legal_V.map f)
end Plates
namespace Marquee
variable {z:Plates true} {s t:Slot} {x y:(fixed Real)} {m:Marquee z} {U:(z.V 1).Sub}
variable [Pages z] [z.G.Small Quota]
variable (m)
def tube (c:Quote) (f:z.Cart):(HX.Hom (z.Load c) ((z.V 1).pow z.Ports)):=
 m.unsay.comp ((z.closeUp c).comp ((z.issueCols c f).prod (Hom.id _)))
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 900000 in
lemma legal_tube:Legal m.tube:=by
 refine legal_fun fun _ _ a=>plot_fun fun I r _ b=>?_
 have k:=a.reindex r
 have q:=Lift.plot_map QuoteData.s k
 have u:=Lift.plot_map₂ (· * ·) (Lift.plot_map Stamp.t q)
  (Lift.plot_map Band.ell (Lift.plot_map Stamp.toBand q))
 have p:=legal_auto (z.ports:NSA.fixed ℝ) I
 have f:=Lift.plot_map₂ (· - ·) p u
 have x:=Lift.plot_map QuoteData.x k
 have y:=Lift.plot_map QuoteData.y k
 have V:=z.toSheets.legal_V
 have w:=((Obj.legal_pow.map (V.map x)).app (legal_auto Quota I)).app (plot_proof fun _=>(inferInstance:z.G.Small Quota))
 have d:=(Obj.legal_prod.map w).app (V.map y)
 have t:=V.map f
 have h:=z.toSheets.legal_X.map q
 have j:=(Obj.legal_prod.map h).app t
 have v:=((legal_ieval.map (legal_auto Quota I)).app (legal_auto z.branch I)).app b
 have l:=(((((z.legal_emitCols.map (legal_auto Quota I)).app (plot_proof fun _=>(inferInstance:z.G.Small Quota))).app q).app x).app y).app v
 have g:=(((((Hom.legal_prod.map d).app h).app t).app t).app l).app (Hom.legal_id.map t)
 have e:=((z.legal_linkUp.map u).app f).app p
 have L:=z.legal_load.map k
 have M:=V.map p
 have c:=((((Hom.legal_comp.map L).app j).app M).app e).app g
 exact ((((Hom.legal_comp.map L).app M).app (legal_auto ((z.V 1).pow z.Ports) I)).app
  (legal_auto m.unsay I)).app c
variable {c:Quote}
set_option synthInstance.maxSize 2048 in
omit [Pages z] [z.G.Small Quota] in
include m in
lemma cuff_width (h:z.Client c):z.Width (z.cuff c):=by
 exact ⟨sub_nonneg.mpr (le_trans (le_add_of_nonneg_right zero_le_one) h.live.offstage.ports),
  m.stage.2.sub h.live.mu.2⟩
set_option synthInstance.maxSize 2048 in
omit [z.G.Small Quota] in
include m in
lemma close_bij (h:z.Client c):(z.closeUp c).Bijective:=
 z.bij_linkUp h.live.mu (m.cuff_width h) m.stage (by unfold Params.cuff; rw [add_comm,sub_add_cancel]; exact AlmostEq.refl _)
lemma tube_surj (h:z.Client c) (f):(m.tube c f).Surjective:=by
 intro σ v
 have p:=h.live.mu.pass (h.wide m.roomy).2.width (AlmostLE.of_le (h.live.lt.le.trans (h.wide m.roomy).2.2))
 obtain ⟨a,e⟩:=(m.close_bij h).2 (z.parcel _ v)
 refine ⟨El.pair (El.pair 0 (z.vx _ _ 1 a.fst)) a.snd,?_⟩
 rw [tube,Hom.comp_apply,Hom.comp_apply]
 simp only [Hom.prod_apply,Plates.issueCols,Plates.emitCols,Hom.copair_apply,El.fst_pair,
  El.snd_pair,Hom.apply_zero,zero_add,Hom.id_apply]
 rw [← Hom.comp_apply (g:=z.ev ..),z.ev_vx h.live p,z.ev_self h.live,z.ver_one h.live,
  Hom.comp_id,Hom.id_apply,El.eta,e,unsay,Hom.inv_apply]
set_option synthInstance.maxSize 2048 in
omit [z.G.Small Quota] in
lemma packed:m.unsay.preimage (U.pow z.Ports)=m.reach U z.ports:=by
 rw [← m.parcel_image U m.stage]
 apply Sub.ext; intro a; rw [Hom.mem_preimage,Hom.mem_image]; constructor
 · intro h; exact ⟨_,h,Hom.apply_inv ..⟩
 · rintro ⟨b,h,rfl⟩; rwa [unsay,Hom.inv_apply]
set_option synthInstance.maxSize 2048 in
omit [z.G.Small Quota] in
lemma reach_ht (level:z.height U.zone=0) (x):
  z.height (m.reach U x).zone=0:=
 z.Q.ht_isWeight.sup_zero
  (z.Q.ht_isWeight.inf_zero (m.height_spread U level) (z.ht_v x)) z.ht_den
variable {m}
lemma pocket (h:z.Client c) (full:m.Full U) (f):
  (m.tube c f).preimage (U.pow z.Ports) =
   (z.maskCols c.s c.x c.y f (m.reach U c.s.mu)).prod (m.reach U (z.cuff c)):=by
 have e:=full.splice h.live.mu (m.cuff_width h) m.stage (by unfold Params.cuff; rw [add_comm,sub_add_cancel]; exact AlmostEq.refl _)
 rw [tube,Hom.preimage_comp,m.packed,Hom.preimage_comp,← e,
  (m.close_bij h).1.preimage_image]
 apply Sub.ext; intro; simp [Plates.maskCols,Plates.issueCols]
lemma probe_eq (h:z.Client c) (full:m.Full U) (level:z.height U.zone=0) (f):
  z.height ((m.tube c f).preimage (U.pow z.Ports)).zone =
   z.costCart c f (m.spread U).zone:=by
 rw [pocket h full]
 exact (z.Q.ht_isWeight.prod ..).trans
  ((congrArg (_ + ·) (m.reach_ht level _)).trans (add_zero _))
set_option synthInstance.maxSize 2048 in
omit [Pages z] [z.G.Small Quota] in
lemma spread_bot (m:Marquee z):m.spread ⊥ = ⊥:=by
 rw [spread,Sub.pow,Sub.pi_bot,Hom.image_bot]
lemma probe_zero (m:Marquee z) (h:z.Client c) (f):
  z.height (m.tube c f).ker.zone=z.costCart c f ⊥:=by
 have full:m.Full ⊥:=by
  intro A; unfold Paddle.Stores; rw [spread_bot,Hom.image_bot]
 have q:=probe_eq h full z.ht_den f
 rw [spread_bot,Sub.pow,Sub.pi_bot] at q
 exact q
end Marquee
end OAI.NumberTheory.RankCircuits.Square
end
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Low
open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.NSA OAI.NumberTheory.RankCircuits.Growth
open OAI.NumberTheory.RankCircuits.HX
open Obj Cable
set_option synthInstance.maxSize 2048 in
structure Lamp (b:Booth) where
 h:Hall b.reel
 s:Spool h
 [size:Sized h b.t]
 [ready:s.Ready b.t]
 room (a:b.W):Band h.B (core a)
 prod_n (a c:b.W):(room (Knobs.prod a c)).n=(room a).n.prod (room c).n
 prod_d (a c:b.W):(room (Knobs.prod a c)).d=(room a).d.prod (room c).d
 desc {a c} (f:b.reel.sig.Arr a c):Descends (room a).obj (room c).obj (up f)
 pad (a):(HX.Hom (b.tune.film (room a).obj) (h.box a))
 mono (a):(pad a).Injective
 natural {a c} (f:b.reel.sig.Arr a c):
  (h.shift f).comp (pad a)=(pad c).comp (b.tune.shot (desc f).hom)
 echo {a} (U:h.B.Zone (core a)):Film h a
 montage {a} {U} (k:(room a).Has U):
  (echo U).montage=(pad a).image (b.tune.cell (Band.box k))
 product {a c} {U V} (k:(room a).Has U) (w:(room c).Has V):
  echo (a:=Knobs.prod a c) (U.prod V)=(echo U).prod (echo V)
namespace Lamp
instance {b:Booth} (l:Lamp b):Sized l.h b.t:=l.size
instance {b:Booth} (l:Lamp b):l.s.Ready b.t:=l.ready
variable {b:Booth} {a c:b.W}
abbrev H (ℓ:Lamp b):=ℓ.h.B
abbrev L (ℓ:Lamp b):=ℓ.s.low b.t
set_option synthInstance.maxSize 2048 in
structure Hit (ℓ:Lamp b) (U:ℓ.H.Zone (core a)) (u:ℓ.L.Zone a):Prop where
 has:(ℓ.room a).Has U
 screens:Screens (ℓ.echo U) u
set_option synthInstance.maxSize 2048 in
structure Lit (ℓ:Lamp b) (X:Band ℓ.H (core a)) (x:Band ℓ.L a):Prop where
 n:ℓ.Hit X.n x.n
 d:ℓ.Hit X.d x.d
variable {ℓ:Lamp b} {U:ℓ.H.Zone (core a)} {u:ℓ.L.Zone a}
variable {X:Band ℓ.H (core a)} {x:Band ℓ.L a}
theorem Hit.span (e:ℓ.Hit U u):
  b.tune.Span (U.dim - (ℓ.room a).d.dim) u.dim:=by
 have hd:=e.screens.dim
 rw [ℓ.montage e.has,(ℓ.mono _).dim_image,Tune.cell,
  Sub.dim_pi (fun _=>Band.box e.has) (hA:=(by exact legal_fun fun _ _ _=>legal_auto _ _)) (hU:=(by exact legal_fun fun _ _ _=>legal_auto _ _)),b.s.sum_const] at hd
 exact (b.s.meter_span ..).mp hd
theorem has_prod {V:ℓ.H.Zone (core c)}
   (k:(ℓ.room a).Has U) (w:(ℓ.room c).Has V):
   (ℓ.room (Knobs.prod a c)).Has (U.prod V):=
 ⟨by rw [ℓ.prod_d]; exact Band.prod_mono k.1 w.1,
  by rw [ℓ.prod_n]; exact Band.prod_mono k.2 w.2⟩
theorem Hit.prod {V:ℓ.H.Zone (core c)} {v:ℓ.L.Zone c}
   (e:ℓ.Hit U u) (d:ℓ.Hit V v):
   ℓ.Hit (U.prod V) (u.prod v):=
 ⟨has_prod e.has d.has,by rw [ℓ.product e.has d.has]; exact e.screens.prod d.screens⟩
theorem Lit.prod {Y:Band ℓ.H (core c)} {y:Band ℓ.L c}
   (i:ℓ.Lit X x) (j:ℓ.Lit Y y):
   ℓ.Lit (X.product Y) (x.product y):=
 ⟨i.n.prod j.n,i.d.prod j.d⟩
theorem Lit.has (i:ℓ.Lit X x) (W:X.obj.Sub):(ℓ.room a).Has W.zone:=
 ⟨i.d.has.1.trans W.lo,W.hi.trans i.n.has.2⟩
end Lamp
end OAI.NumberTheory.EllipticRank.Low
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits
open Square Igneous NSA Growth HX HX.Obj
namespace Square.Station.Scope
variable {z:Station} (p:z.Scope)
theorem height_head {M} (m:z.Thin M) (U:p.tape.Sub):
  z.height ((p.head M).image U).zone+z.height ((p.head M).dusk U).zone ≤
   z.height U.zone:=by
 have i:=image_strut m p.width p.width (by rw [zero_div,add_zero]; exact AlmostLE.refl _)
 have e:p.head M=(z.v _).map _ _ i:=by
  apply Hom.ext; intro x
  apply p.val_inj.mp
  exact (p.head_thin m x).symm.trans (Zone.val_map _ _ _ i x).symm
 erw [e,Zone.map,Descends.zone_image,Hom.dusk,Sub.zone_inf,Hom.ker,Descends.zone_preimage]
 change z.height (U.zone.image (z.strut M) ⊔ ⊥) +
  z.height (U.zone ⊓ p.tape.num.whereIn (z.strut M) ⊥)≤ _
 have a:U.zone ⊓ p.tape.num.whereIn (z.strut M) ⊥ = U.zone.ker (z.strut M):=by
  apply Zone.ext; intro; simp
  exact fun h _=>U.hi h
 rw [a,sup_bot_eq,add_comm]
 exact z.Q.ht_isWeight.grade ..
end Square.Station.Scope
namespace Archive
open Butterfly
variable (z:Archive) {s:Slot} (a:s.Good z.main.u)
theorem tariff:
  (z.rigAt a).Tariff (fun U=>z.main.height U.zone):=by
 have:=z.main.g_small
 exact {
  legal:=legal_fun fun I _ h=>(z.main.legal_height.map (legal_auto _ I)).app ((Sub.legal_zone.map (legal_auto _ I)).app h)
  lip:=⟨z.main.Q.lip,fun u v=>by simpa only [Sub.leak_zone] using z.main.Q.ht_change u.zone v.zone⟩
  sup _ _:=z.main.Q.ht_isWeight.sup_le ..
  split _ _:=Station.Scope.height_head _ (z.main.slat_thin _) _
  perm _ u:=le_trans (le_add_of_nonneg_right (z.main.Q.ht_isWeight.nonneg _))
   (Station.Scope.height_head _ (z.main.prism_thin _) u) }
theorem dues [z.main.C.FullStock] (F:z.craft a) (h:z.Afloat a F):
  z.main.height (z.armada _ F).zone=0:=by
 have:=z.main.g_small
 refine le_antisymm ((z.tariff a).bound (z.win ..) |>.trans_eq ?_) (z.main.Q.ht_isWeight.nonneg _)
 have e i:z.main.height ((z.wake a F).val i).zone=0:=by
  let j:=z.mouth (z.marina.send i)
  obtain ⟨u,b,w⟩:=h j
  change z.main.height (F.val.val j).zone=_
  rw [← w]
  change z.main.height (u ⊓ z.main.v _ ⊔ ⊥)=_
  rw [sup_bot_eq]
  exact z.main.Q.ht_isWeight.inf_zero b.ht (z.main.ht_v _)
 exact (congrArg ravg (funext e)).trans (ravg_const _)
end Archive
end OAI.NumberTheory.RankCircuits
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits
open Square Igneous NSA Growth HX HX.Obj
namespace Square.Station
theorem reed_of_fine (z:Station) {U} (u:z.FineCut U) {s} (hs:z.Live s):
  Reed s (z.res s) z.rad (fun t=>z.restrict U t.mu) (z.mass U) where
 mod:=by
  have k:z.d < z.r:=lt_of_not_ge fun e=>z.gaps_d.2 (z.gaps.2.2.2.1.mono e)
  have u:=(k.trans (z.on_h.2.trans z.on_G.2.1)).le
  exact ⟨hs.mod.1.mono u,hs.mod.2.1.mono u,hs.mod.2.2.mono u⟩
 radial ht:=z.rad_on (hs.mono ht.le)
 comm ht:=z.res_rad hs ht.le
 surj ht:=z.res_surj hs ht.le
 rank ht:=by
  rw [z.rad_rank_mass hs ht.cell,ht.muOn]
  exact (z.dim_V_mass (hs.mono ht.le).mu).symm
 preserves ht:=by
  have e:=z.res_ev hs ht.le hs.mu
  rw [z.ev_self hs,Hom.comp_id] at e
  rw [e]; exact u.ev (hs.mono ht.le) hs.mu
 dim ht:=u.dim_restrict (hs.mono ht.le).mu
end Square.Station
namespace Archive
variable (z:Archive) [z.main.C.FullStock] {s:Slot} (a:s.Good z.main.u)
 (F:z.craft a) (h:z.Afloat a F)
include h
theorem preserved (f:(z.main.X s).End)
   (comm:∀ A,z.main.Cheap A→f.comp (z.main.ver s A)=(z.main.ver s A).comp f)
   (first:∀ U,z.main.FineCut U →
    f.image (z.main.restrict U s.mu)≤ z.main.restrict U s.mu):
   f.image (z.armada _ F)≤ z.armada _ F:=by
 refine (z.win a F).route (z.win a F) f (fun _=>⟨fun _=>f,by (apply legal_fun; intro I _ _; exact (legal_auto _).plot)⟩)
   (by solve_by_elim [legal_auto,Legal.app,legal_fun,Legal.map,Plot.app]) (fun i _=>?_) (fun _ _=>rfl) (fun _ _=>rfl) (fun i=>?_) (fun i=>?_)
 · rw [z.mask_is_ver]
   exact comm _ (by unfold Params.Cheap Params.price; rw [NF.price_panelMask,zero_div]; exact z.main.d.mod_zero)
 · rw [z.lane_is_ver]
   exact comm _ (by unfold Params.Cheap Params.price; rw [NF.price_pm,zero_div]; exact z.main.d.mod_zero)
 · let j:=z.mouth (z.marina.send i)
   change f.image (F.val.val j)≤ F.val.val j
   obtain ⟨_,u,e⟩:=h j
   rw [← e]; exact first _ u
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 650000 in
theorem steady {g} (m:g≤ z.main.d):
  z.main.Stable s g (z.armada _ F) where
 split x:=.of_le (z.preserved a F h _
  (fun _ c=>z.main.rad_ver (z.main.live a.1) c x)
  (fun _ u=>(z.main.reed_of_fine u (z.main.live a.1)).stable x))
 scalar b c:=
  let t:z.main.Cheap (z.main.scalar b):=c.mono m
  .of_le (z.preserved a F h _
   (fun _ v=>(z.main.ver_scalar_comm (z.main.live a.1) t v).symm)
   (fun _ u=>u.br (z.main.live a.1) ((z.main.cheapB_vert _).mpr t)))
end Archive
end OAI.NumberTheory.RankCircuits
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square
open NSA Growth HX
open ScaleSeq
open HX.Obj
namespace Span
variable {z:Plates true} [Rooted z] (b:Span z)
set_option synthInstance.maxSize 2048 in
instance digit:DigitPage b.paper where
 cut_vy hp hx hy xy:=b.cut_vy hp hy hx xy
 cut_comp hp hx hy hw xy yw:=b.cut_comp hp hy hx xy hw yw
 arc_on hp hx ha:=fan (z.arc_on hp (b.width hx) ha) (b.sends_arc hp hx ha) (((b.paper.legal_arc.app (legal_auto _)).app (legal_auto _)).app (legal_auto _))
 arc_step hp hx ha ad dc c:=((b.sends_arc hp hx ha _).sub (b.sends_arc hp hx ha _)).eq
  (b.sends_arc hp hx (ha.trans_le ad) _) (z.arc_step hp (b.width hx) ha ad dc c)
 arc_shift {p _ _} hp hx ha d k:=by
  have p0:0 < p.num ^ k:=by
   obtain ⟨j,a,c,l,r⟩:=pair_rep_hy p.num k
   apply (plt (pz _) (ppow l r)).mpr
   exact ((plt (pz _) l).mp p.num_pos).mono fun _ h=>zpow_pos h _
  exact (b.sends_arc hp hx (mul_pos ha p0) _).eq (b.sends_arc hp hx ha _)
   (z.arc_shift hp (b.width hx) ha d k)
 arc_free_mass {p x a d} hp hx ha ad s:=by
  have f:=z.arc_on hp (b.width hx) ha
  have s':=b.sends_arc hp hx ha
  apply free_projected ((fan f s' (((b.paper.legal_arc.app (legal_auto _)).app (legal_auto _)).app (legal_auto _))).proj d) (b.paper.free_Vy_dim hp x) (Sub.le_iff.mpr fun _ _=>Sub.mem_top)
  have r:VF.SliceOK p a d:=⟨ha,ad,s⟩
  change (b.paper.arc p x a d).range.dim=_
  erw [(s' d).projector_dim (b.ff (b.slim hx) hp) (f.proj d),
   (b.syncU.arc_free hp (b.slim hx) r).dim,(b.syncL.arc_free hp (b.slim hx) r).dim,
   ← mul_sub,← sub_mul]
  rfl
 cut_arc hp hx hy xy ha d:=((b.sends_cut hp hy hx xy).comp (b.sends_arc hp hy ha d)).eq
  ((b.sends_arc hp hx ha d).comp (b.sends_cut hp hy hx xy))
  (z.cut_arc hp (b.width hx) (b.width hy) (b.near_le xy) ha d)
 arc_vy hp j ha d:=((b.sends_arc hp j.right ha d).comp (b.sends_vy hp j)).eq
  ((b.sends_vy hp j).comp (b.sends_arc hp j.left ha d))
  (z.arc_vy hp (b.pass j) ha d)
 arc_shift_vy {p _ _ e _} hp hx hy w ha d:=by
  have t:=b.sends_vy hp (b.paper.pass_power (p:=p) (e:=e) hx hy (AlmostEq.le w))
  exact ((b.sends_arc hp hy ha d).comp t).eq (t.comp (b.sends_arc hp hx ha d))
   (z.arc_shift_vy hp (b.width hx) (b.width hy) (b.near_eq w) ha d)
 cut_shift_zero hp hx hy w hd i:=((b.sends_cut hp hy hd (AlmostLE.trans i (AlmostLE.trans (AlmostLE.of_le (le_add_of_nonneg_left hx.1)) w))).comp
  (b.sends_vy hp (b.paper.pass_power hx hy w))).zero_of
   (z.cut_shift_zero hp (b.width hx) (b.width hy) (b.near_le w) (b.width hd) (b.near_le i))
 ey_arc_surj {s _ _} hs hp hx w:=((b.sends_ey hs hp hx).comp (b.sends_arc hp hx s.a_pos _)).surj
  (b.ff (b.slim hx) hp) (b.fy hs hp _) (by rw [Hom.image_comp,b.syncU.ey_arc hs hp w])
 ey_prefix_eq hs hp hx ha g e h:=b.full_read hp hx ha g hs h e
 prefix_le_ey hs hp hx ha g h:=b.suffix_rolls hp hx ha g hs h
end Span
end OAI.NumberTheory.RankCircuits.Square
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square
open NSA Growth HX
section
open HX.Obj
variable {G:Scale} {κ:Sig G} {C:HX G κ} {o:Obs G}
variable {X Y Z X' Y' Z' : C.Obj}
variable {r:Trace X X'} {s:Trace Y Y'} {t:Trace Z Z'}
variable {L U:X.Sub} {K V:Y.Sub}
variable {f:(HX.Hom (X) (Y))} {f' : (HX.Hom (X') (Y'))}
theorem Sends.neg (h:Sends r s f f'):Sends r s (-f) (-f'):=by
 simpa using (Sends.zero h.source h.target).sub h
end
open HX.Obj
namespace Span
variable {z:Plates true} [Rooted z] (b:Span z)
variable {s x y A} (hs:b.paper.Live s)
variable (hx:b.paper.Wide x) (hy:b.paper.Wide y)
variable (ha:b.paper.CheapB A)
include hs hx hy ha
theorem sends_row:
  Sends (couple (b.rx x) (b.rx y)) (b.rx s.mu) (z.row s x y A) (b.paper.row s x y A):=
 ((b.sends_br hs ha).comp (b.sends_ev hs hx.width)).neg.copair (b.sends_ev hs hy.width)
theorem lay:
  b.paper.MM s x y A=((couple (b.rx x) (b.rx y)).down (z.row s x y A).ker).zone:=by
 have e:=b.sends_row hs hx hy ha
 erw [← b.paper.row_ker,e.ker
  ((b.fx (b.slim hx.width)).prod (b.fx (b.slim hy.width))) (b.fx (b.slim hs.mu))
  ((le_trans inf_le_right (b.syncL.row hs (b.width hx.width) (b.wide hy) (b.cheapB ha)).ge))]
theorem lift_MM {p} (hp:z.Has p) (g:z.FliesB s p .canon .canon A):
  z.red₂ p (b.paper.MM s x y A) =
   ((couple (b.rf₂ x p) (b.rf₂ y p)).down (z.row₂ s p x y A).ker).zone:=by
 have i:=b.slim hx.width
 have j:=b.slim hy.width
 have c:=(b.ax i).prod (b.ax j)
 have h:=(b.af₂ i hp).prod (b.af₂ j hp)
 erw [b.lay hs hx hy ha,c.down_zone,h.down_zone]
 exact red_hem z.Q.toQBar hp c.lo h.lo (z.Q.red_prod ..)
  (b.syncL.row_sync hs hp (b.wide hx) (b.wide hy) (b.cheapB ha) g).1
  (b.syncU.row_sync hs hp (b.wide hx) (b.wide hy) (b.cheapB ha) g).1
theorem clear_shadow {p} (hp:z.Has p) (g:z.FliesB s p .canon .canon A)
  {f:(HX.Hom (b.paper.Y₂ s p) (b.paper.Y₂ s p))}
  (h:Sends (b.ry₂ s p) (b.ry₂ s p) (z.air.fly₂ s p (z.atPrime p A)) f):
  b.paper.shadow s p x y A≤ f.graph:=by
 rw [Plates.shadow,Hom.image_le,← toll_ker]
 have t:=(h.comp (b.sends_ey₂ hs hp hx.width)).neg.copair (b.sends_ey₂ hs hp hy.width)
 intro _ w m
 obtain ⟨a,d,i,rfl⟩:=mem_hull.mp m
 erw [b.lift_MM hs hx hy ha hp g] at d
 obtain ⟨v,k,r⟩:=mem_down.mp ((Sub.view_mem (h:=i)).mpr d)
 have e:=t.sends r
 change Match _ (z.row₂ s p x y A v) _ at e
 erw [Hom.mem_ker.mp k] at e
 exact Hom.mem_ker.mpr (h.target.eq e Match.zero)
end Span
end OAI.NumberTheory.RankCircuits.Square
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Collision
open NSA HX HX.Obj Growth
namespace Compass
open Square Igneous Freeze VF ScaleSeq Por Assembly Window SQ Eng
variable [PlaceAPI]
variable {z:Archive} {F:Cab z} {ξ ε:(fixed Real)} (R:Compass F ξ ε)
lemma dial_small {m:Scale} (hm:QS 10000≤ m):m.Small R.dial.Arc:=
 Scale.small_hFin (R.dial_mod.mono hm)
include R in
lemma living (q:Strip):z.main.Live (q.slot ε):=by
 have e:=R.tangent
 have a:(q.slot ε).Good gS:=q.slot_good e.1 (Much.grow e.2.1).weaken
  (e.2.2.mono (QS_strictMono.monotone (by decide:10000≤ 1000000)))
 have v:gS≤ z.main.u:=QS_strictMono.monotone (by decide:1000000≤ 200000000)
 exact z.main.live ⟨a.1.1.mono v,a.1.2.1.mono v,a.1.2.2.mono v⟩
open Transfer.Prog ShelfModel
private theorem read94.{u} {α:Type} {j:NSA.ShelfModel.Stage} {Γ:Type u}
  {e:Env Γ} {s:Sample→Γ} (f:Γ→α) (t:Models j e s):
  Rep j (Transfer.Prog.read Γ (fun _=>α) f e (fixed α)
    (fits Γ (fun _=>α) f e (fixed α) s t (rep_std j α))) (fun i=>f (s i)):=
 rep_read _ _ _ _ _ _ _ t
private theorem rec94 (s:Slot) (i:HB):
  Chart.recrop s i=Lift.map₂ Chart.clipStamp s i:=by
 obtain ⟨j,x,y,a,b⟩:=pair_rep_hy s i
 have u:=models_push PUnit.{1} (fun _=>Stamp) (fixed Stamp) _ s _ x
  (@models_empty j) a
 have e:=models_push _ (fun _=>Band) (fixed Band) _ i _ y u b
 exact (read94 (fun r:((_:(_:PUnit.{1}) × Stamp) × Band)=>Chart.clipStamp r.1.2 r.2) e).unique (Lift.rep_map₂ Chart.clipStamp a b)
set_option maxHeartbeats 610000 in
private theorem lo94 {D:Dial} (C:Chart D):Legal C.lo:=by
 apply IsInternal.legal
 obtain ⟨j,n,h⟩:=exists_rep_hy D.n
 let d:=C.mesh.d
 let L (i) (x:Fin (n i)):=(x.val:ℝ)*(d/n i)
 let S (i) (x:Fin (n i)):=Int.ceil ((C.start-L i x)/d)
 obtain ⟨a,l⟩:=(rep_arr (rep_hfin h) (rep_std _ ℝ)).exists_represented
  (fun i x=>L i x+(S i x:ℝ)*d)
 refine ⟨a,funext fun x=>?_⟩
 obtain ⟨r,y,m⟩:=(rep_hfin h).exists_rep x
 have b:=h.reidx r
 have u₀:=models_push Unit (fun _=>ℕ) (fixed ℕ) _ D.n _ _
  (@models_empty r.stage) b
 have u₁:=models_push _ (fun t=>Fin t.2) D.Arc _ x _ y u₀ m
 have w:Rep r.stage (C.rise x) (fun i=>S (r i) (y i)):=
  read94 (fun t:((u:(_:Unit) × ℕ) × Fin u.2)=>Int.ceil ((C.start-((t.2.val:ℝ)*(d/t.1.2)))/d)) u₁
 have u:Rep r.stage (C.mesh.left x) (fun i=>L (r i) (y i)):=
  pm (phnat (rep_hval b m)) (pd (rep_std _ d) (phnat b))
 exact (pa u (pm (phint w) (rep_std _ d))).unique
  (rep_ieval (rep_hfin b) (rep_std _ ℝ) (l.reidx r) m)
private theorem slot94 {D:Dial} (C:Chart D) (s:Slot) (f:D.Arc→fixed ℝ)
  (a:Legal f):Legal (fun x:C.Post=>Chart.recrop s (fence (f (ival x)) C.mesh.ℓ)):=by
 simp only [rec94]
 exact legal_fun fun I _ h=>Lift.plot_map₂ Chart.clipStamp (legal_all s I)
  (Lift.plot_map₂ logBand (a.map (HMeasure.legal_ival.map h)) (legal_all C.mesh.ℓ I))
variable {I E:Type} (L:Layout I E) (leg:L.Legal (airspace z)) (j:L.d.Run)
include leg
def trip (e:E):(L.board z j ε).Edge z.torque:=
 let C:=L.chart R.dial e
 { low:=(L.step e).low
   high:=(L.step e).high
   p:=C.prime
   n:=std (ppow C.p)
   limited:=Archive.numStd _
   has:=std_has _ _
   coat:=clean_coat (leg.edges e).1
   ne:=clean_not₀ (leg.edges e).1
   lowLive:=R.living C.q
   highLive:=R.living C.r
   Arc:=C.Post
   small:=@Chart.small _ C _ (R.dial_small (QS_strictMono.monotone (by decide:10000≤ 500000)))
   lo:=fun x=>C.lowSlot ε (ival x)
   hi:=fun x=>C.highSlot ε (ival x)
   legal_lo:=slot94 C _ C.lo (lo94 C)
   legal_hi:=slot94 C _ C.hi (legal_fun fun I _ h=>
    Lift.plot_map₂ (·+·) ((lo94 C).map h) (legal_all (std (shift C.p)) I))
   sub_lo:=fun x=>C.low_sub (C.posted x)
   sub_hi:=fun x=>C.high_sub (C.posted x)
   pair:=fun x=>R.hit_pair C (C.posted x)
   disjoint:=by
    intro x y h
    rw [Slot.Apart,C.lowSlot_I (C.posted x),C.lowSlot_I (C.posted y)]
    exact L.low_apart leg R.dial e e rfl _ _ (C.posted x) (C.posted y)
     (fun k=>h (ival_inj (congrArg Prod.snd k))) }
def trips:(L.board z j ε).Routes z.torque E where
 edge:=R.trip L leg j
 injective a b k:=by
  simp only [Prod.mk.injEq] at k
  have p:(L.step a).q.1=(L.step b).q.1:=std_injective k.1
  have s:=(leg.route a b p).2 (Or.inl k.2.2.1)
  exact leg.injective (Step.mk.injEq .. |>.mpr ⟨s,k.2.2⟩)
 compatible a b k:=by
  have h:=leg.route a b (std_injective k)
  exact ⟨h.1,fun e=>congrArg (fun p=>std (ppow p)) (h.2 e)⟩
end Compass
end OAI.NumberTheory.RankCircuits.Collision
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits
open NSA Growth ScaleSeq Square Igneous Freeze HX HX.Obj VF Assembly Pas
namespace Pas
variable (z:Archive)
def echo (q r:Param) (x:ℝ):=
 Param.ρ z.rankR (q.shear (x - (q.θ - r.θ))) r
def slopeCost (q:Param):=Real.sqrt (2*Real.exp (q.v-q.h))
lemma slopeCost_nn (q):0≤ slopeCost q:=Real.sqrt_nonneg _
lemma echo_speed (q:Param) (x:ℝ):echo z q q x≤ slopeCost q * |x|:=by
 rw [echo,sub_self,sub_zero,Param.ρ_comm,slopeCost,← Real.sqrt_sq_eq_abs,
  ← Real.sqrt_mul (by positivity),Param.ρ]
 exact Real.sqrt_le_sqrt (Param.dsq_shear_le ..)
lemma echo_angle (q r:Param):echo z q r (q.θ-r.θ)=Param.ρ z.rankR q r:=by
 simp [echo]
lemma echo_zero (q:Param):echo z q q 0=0:=by simp [echo]
private theorem echoReal94 (q r:Param) (x:ℝ):
  dist ((q.panel (Dot z.E)).chamber x) ((r.panel (Dot z.E)).chamber 0) =
  Real.sqrt (Param.dsq z.rankR (q.shear (x-(q.θ-r.θ))) r):=by
 rw [Chamber.dist_eq]
 rw [← Param.dsq_shear _ _ _ (-r.θ),Param.shear_shear,
   show z.rankR=Fintype.card (Dot z.E) by simp [Archive.rankR,Dot],
   ← Param.dsq_chamber]
 simp only [Param.panel_shear]
 simp only [Param.shear]
 ring_nf
open Transfer.Prog
set_option maxHeartbeats 500000 in
lemma echo_chamber (q r:HParam) (x:(fixed Real)):
  hdist ((q.dome z.E).chamber x) ((r.dome z.E).chamber 0) =
  HParam.ρ (std z.rankR) (q.shear (x-(q.θ-r.θ))) r:=by
 obtain ⟨j,Q,R,u,v⟩:=pair_rep_hy q r
 obtain ⟨t,y,h⟩:=(rep_std j ℝ).exists_rep x
 have l:=u.reidx t
 have k:=v.reidx t
 have f:=Lift.rep_map₂ dist
  (Lift.rep_map₂ Panel.chamber (Lift.rep_map (Param.panel (Dot z.E)) l) h)
  (Lift.rep_map₂ Panel.chamber (Lift.rep_map (Param.panel (Dot z.E)) k) (rep_std _ (0:ℝ)))
 have i:=Lift.rep_map₂ Param.shear l (ps h (ps (Lift.rep_map Param.θ l) (Lift.rep_map Param.θ k)))
 have d:=Lift.rep_map₂ (fun e:ℝ × Param=>Param.dsq e.1 e.2)
  (Lift.rep_map₂ Prod.mk (rep_std _ z.rankR) i) k
 have a:=models_push PUnit.{1} (fun _=>ℝ) (fixed ℝ) _ _ _ _ (@models_empty t.stage) d
 have b:=rep_read _ (fun _=>ℝ) (fun e:((_:PUnit.{1}) × ℝ)=>Real.sqrt e.2) _ (fixed ℝ)
  (fits _ _ _ _ _ _ a (rep_std t.stage ℝ)) _ a
 exact (f.eq_iff b).mpr (Filter.Eventually.of_forall fun _=>echoReal94 z _ _ _)
variable {q r:HParam} {a b:Param}
lemma echo_near (hq:Near q a) (hr:Near r b)
  {x:(fixed Real)} {y:ℝ} (hx:HasSt x y):
  HasSt (hdist ((q.dome z.E).chamber x) ((r.dome z.E).chamber 0))
    (echo z a b y):=by
 rw [echo_chamber]
 apply HParam.ρ_near (.of_std _) _ hr
 exact HParam.shear_near hq (hx.sub (((HParam.near_iff.mp hq).2.2.1).sub
  ((HParam.near_iff.mp hr).2.2.1)))
end Pas
namespace Assembly.Cab
variable [PlaceAPI]
variable {z:Archive}
open Shore
variable {F:Cab z} {s:Slot} {p:HPrime} {q r:HParam}
variable {a b:Param} {x:ℝ} {k:(fixed Int)}
private theorem sample94 {G:Scale} {x:fixed ℝ} {a:ℝ} (h:HasSt x a):
  AlmostLE 2 (G.res x) (G.ofReal a):=by
 have r:=Scale.res_approx (show G.Mod x from h.bdd.weaken)
 have t:AlmostEq 2 x (G.res x).val:=fun k=>r (Grow.weaken k)
 have u:AlmostEq 2 (G.res x).val (std a):=AlmostEq.trans (AlmostEq.symm t) h
 exact AlmostEq.le u
lemma echo_low (F:Cab z) (hs:Igneous.Low s) (hq:Near q a) (hr:Near r b)
  (hk:HasSt (phase s.a k) x):
  PL94 (2) ((F.torch.gun s (iconst _ k) • F.lamp s q).nd (F.lamp s r)) (
   (z.main.G).ofReal (echo z a b x)):=by
 have h:=F.remote hs (q.ns_dome _ ⟨_,hq⟩) (r.ns_dome _ ⟨_,hr⟩) k hk.bdd
 have c:PL94 (2) ((F.torch.gun s (iconst _ k) • F.lamp s q).nd (F.lamp s r)) (
   (z.main.G).res (hdist ((q.dome z.E).chamber (phase s.a k)) ((r.dome z.E).chamber 0))):=by
  unfold Torch.dock Arena.Obj.act Flare.pt display at h
  rw [Arena.Obj.move_project] at h
  exact h
 exact AlmostLE.trans c (sample94 (echo_near z hq hr hk))
end Assembly.Cab
end OAI.NumberTheory.RankCircuits
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits
open NSA Growth ScaleSeq Square Igneous Freeze HX Pas
namespace Pas
def chordAxis (j:ℤ):Fin 12:=
 if j=0 then 0 else if j=1 then 1 else ⟨2+(j % 3).toNat,by omega⟩
lemma chord_small (j):chordAxis j < 8:=by
 show (chordAxis j).val < 8
 unfold chordAxis; split_ifs <;> norm_num; omega
lemma chord_ne {i j} (h:i=0 ∨ i=1 ∨ j=i+1 ∨ j=i+2) (e:i ≠ j):chordAxis i ≠ chordAxis j:=by
 apply ne_of_apply_ne Fin.val
 unfold chordAxis; split_ifs <;> norm_num <;> omega
end Pas
namespace Assembly.Cab
variable [PlaceAPI] {z:Archive} {p:HPrime}
variable {X:z.main.H.Obj} (F:Cab z) (K:Deck z p X)
namespace Boiler
variable {F K} (B:Boiler F K)
def roller (g:Pas.Gear) (step:ℤ→(fixed Real)) (θ C:ℝ):Rotor X.Flag where
 C:=C
 θ:=θ
 p:=((p.nat:(fixed Int)))
 a:=traceP z.E p
 step:=step
 full:=g = .rollers
 d U V:=(U.nd V).val
 o:=(B.steam)
 M j b Z:=F.hum K g j (chordAxis j) b • Z
namespace Pitch
variable {B} {g:Pas.Gear} {step:ℤ→(fixed Real)} {θ C:ℝ} (h:B.Pitch g step θ C)
include h
variable {b:(fixed Int)}
omit h [PlaceAPI] in
lemma mist_iff (x y:X.Flag):Mist 2 x y↔PM94 (2) ((x.nd y).val) (1):=by
 exact Iff.rfl
lemma good:((B.roller g step θ C)).Good where
 C_nn:=h.rate
 p_pos:=by
  have a:=(hnatCast_lt (α:=ℤ)).mpr p.nat_pos
  rw [hnatCast_zero] at a
  exact a
 phase:=by
  dsimp only [roller]; rw [hintCast_hnatCast]; exact h.phase
 step_next j _:=by dsimp only [roller]; rw [hintCast_hnatCast]; exact h.rise j
 step_pos j _:=h.pos j
 step_tiny j _:=h.tiny j
 fog:=⟨fun x=>congrArg Scale.R.val x.unitPt.d_self,fun x y=>congrArg Scale.R.val (x.unitPt.d_comm y.unitPt),
  fun x y z=>x.unitPt.d_triangle y.unitPt z.unitPt⟩
 iso _ _ _ _ _:=congrArg Scale.R.val (nd_smul ..)
 speed j hj _ hb:=h.speed_all j hj (chordAxis j) hb
 comm i j k _ _ _ _ hb hc:=by
  have e:i=j ∨ chordAxis i ≠ chordAxis j:=
   or_iff_not_imp_left.mpr (chord_ne (by omega))
  intro Z
  dsimp only [roller]
  rw [← mul_smul,← mul_smul,(hum_comm (chord_small _) (chord_small _) e
   (h.fits (j:=i) hb) (h.fits (j:=j) hc)).eq]
 add j _ _ _ hb hc:=
  (mist_iff ..).mp <| B.hum_add (chord_small j) j (h.fits (j:=j) hb) (h.fits (j:=j) hc)
 relation j _ _ hb:=
  (mist_iff ..).mp <| h.relation (i:=chordAxis j) (o:=chordAxis (j+1)) (r:=chordAxis (j+2)) j
   ⟨chord_small _,chord_small _,chord_small _,chord_ne (by omega) (by omega),
    chord_ne (by omega) (by omega),chord_ne (by omega) (by omega)⟩
   (h.fits (j:=j+2) hb)
variable {u:ℝ} {j m:ℤ} {i o:Fin 12}
lemma matchAxis (hi:i < 8) (hb:HasSt (b*step j) u):
  Mist 2 ((F.hum K g) j i b • (B.steam)) ((F.hum K g) j (chordAxis j) b • (B.steam)):=
 h.axis j hi (chord_small _) (h.fits (j:=j) hb.bdd)
lemma wobble (hg:g = .rollers) {c:(fixed Int)} (hi:i < 8) (ho:o < 8)
  (hb:HasSt (b*step j) u) (hc:HasSt (c*step m) u):
  PL94 (2) (((F.hum K g) j i b • (B.steam)).nd ((F.hum K g) m o c • (B.steam))) (z.main.G.ofReal (Roll.wobble θ (4*C) u m j)):=by
 have q:PL94 (2) ((((F.hum K g) j (chordAxis j) b • (B.steam)).nd ((F.hum K g) m (chordAxis m) c • (B.steam))).val) (
   std (Roll.wobble θ (4*C) u m j)):=
  h.good.return_wobble (i:=m) (j:=j) hg hb hc
 exact AlmostLE.trans (AlmostEq.le ((h.matchAxis hi hb).nd (h.matchAxis ho hc))) q
lemma formula (hg:g = .rollers) (hi:i < 8) {c d:(fixed Int)}
  (hb:HasSt (b*step j) u)
  (hc:HasSt (c*step 0) (Roll.va θ (j*θ)*u))
  (hd:HasSt (d*step 1) (Roll.vb θ (j*θ)*u)):
  Mist 2 ((F.hum K g) j i b • (B.steam)) ((F.hum K g) 0 0 c • (F.hum K g) 1 1 d • (B.steam)):=
 (h.matchAxis hi hb).trans ((mist_iff ..).mpr (h.good.formula (j:=j) hg hb hc hd))
end Pitch
end Boiler
end Assembly.Cab
end OAI.NumberTheory.RankCircuits
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Ballet
open NSA ScaleSeq Growth HX Square Assembly Pas Sticky St
open Prism (lane)
variable {G:Scale} {κC:HX.Sig G} {C:HX G κC} {κH:HX.Sig G} {H:HX G κH} {t:Roof G} {w:Curve C H t}
 {V:C.Obj} {V' : HPrime→H.Obj} {a:w.Bundle V V'}
variable {d:Recipe} {q:Strip} {ε:(fixed Real)}
variable {p:Play d q ε V} {z:G.R} {m K:ℝ}
open Velo
namespace Fit
variable (hp:Fit p z K)
def stage (j:ℕ):Focus ((HX.Obj.prod (V) (V))).unitView:=
 ⟨(p.duet j (fun _=>p.y.base)).unitPt,hp.wide.pair.mass⟩
def Reads (j:ℕ) (a:ℝ) (f:Sticky.Label) (x:(hp.stage j).Tang):=
 ∃ F,x.Seen (p.duet j F).unitPt∧∀ i,hp.Labelled j a f i (F i)
variable {hp} {j:ℕ}
lemma reads_of {F:Bin→V.Flag} {a f}
   (h:∀ i,hp.Labelled j a f i (F i)):
   ∃ x,hp.Reads j a f x∧x.Seen (p.duet j F).unitPt:=
 let s:=(hp.stage j).seen_proj (p.duet_ui j hp.wide (fun i=>(h i).ui))
 ⟨_,⟨F,s,h⟩,s⟩
variable (hp)
lemma sees_strand (j k A) {a} (nn:0≤ a):
  ∃ x,hp.Reads j a (A.stripe k) x∧x.Seen (p.setting j k p.y A a).unitPt:=
 reads_of (hp.strand j k A nn)
def screen (j:ℕ):Screen (hp.stage j).Tang where
 reads:=hp.Reads j
 strand ha A k:=
  let ⟨_,r,_⟩:=hp.sees_strand j k A ha
  ⟨_,r⟩
 mono':=by
  rintro _ _ _ _ _ _ ⟨F,sx,x⟩ ⟨G,sy,y⟩ le
  rw [sx.le sy]
  have h:PM94 (2) (((p.duet j F).ntail (p.duet j G) 0)^2) (1):=by
    rw [Play.duet,Play.duet,couple,couple,hp.wide.ntail_sq,
      move_ntail_sq,move_ntail_sq]
    have h i:=(x i).order (y i) (le i)
    have k (i):=Much.mul_bounded (h i) (Much.grow (h i))
    rw [sq,sq,div_eq_mul_inv]
    exact Much.mul_bounded ((k .main).add (k .store)) (HasSt.inv (HasSt.ofNat 2) (by norm_num)).bdd
  intro k
  exact h (by simpa only [one_pow] using Grow.pow k 2)
 inf:=by
  rintro _ _ _ _ _ ⟨F,sx,x⟩ ⟨G,sy,y⟩
  refine ⟨fun i=>F i ⊓ G i,?_,fun i=>(x i).inf (y i)⟩
  rw [← Play.duet_inf,HX.Obj.Flag.unitPt_inf]
  exact sx.inf sy
 sup:=by
  rintro _ _ _ _ _ ⟨F,sx,x⟩ ⟨G,sy,y⟩
  refine ⟨fun i=>F i ⊔ G i,?_,fun i=>(x i).sup (y i)⟩
  rw [← Play.duet_sup,HX.Obj.Flag.unitPt_sup]
  exact sx.sup sy
 mid:=by
  rintro _ _ _ _ _ ⟨F,sx,x⟩ ⟨G,sy,y⟩
  refine ⟨_,?_,fun i=>(x i).mid (y i)⟩
  rw [← Play.duet_seg,unit_seg]
  exact sx.seg sy _
 trace:=by
  rintro _ _ _ _ _ _ _ _ _ _
    ⟨F,sx,x⟩ ⟨Y,sy,y⟩ ⟨F',sx',x'⟩ ⟨G',sy',y'⟩ eq
  apply ((sx.diff sy).eq (sx'.diff sy')).mpr
  simp only [Play.duet_ntr _ _ _ hp.wide]
  have h i:=(x i).trace (y i) (x' i) (y' i) eq
  have w:=Much.mul_bounded ((h .main).add (h .store)) (HasSt.inv (HasSt.ofNat (K:=G.R) 2) (by norm_num)).bdd
  convert w using 1 <;> ring
 control:=by
  intro e ep
  obtain ⟨c,pos,acc⟩:=hp.accuracy (show 0 < √(e/2) by positivity)
  refine ⟨c,pos,?_⟩
  rintro _ _ _ _ _ ⟨F,sx,x⟩ ⟨G',sy,y⟩ le
  have span:=p.duet_span j hp.wide fun i=>acc (x i) (y i) (le i)
  refine lt_of_le_of_lt (Capped.back (a:=(√(e/2))^2) ?_ (sx.D sy))
    (by rw [Real.sq_sqrt (by positivity)]; linarith)
  rw [Capped,EmbedStd.pow]
  have m:=HX.Obj.Flag.nd_nonneg (p.duet j F) (p.duet j G')
  unfold Span Capped at span
  rcases le_total ((p.duet j F).nd (p.duet j G')) (EmbedStd.up (√(e/2))) with h|h
  · exact AlmostLE.of_le (pow_le_pow_left₀ m h 2)
  · have a:=AlmostLE.antisymm span (.of_le h)
    exact (a.pow (a.bounded (EmbedStd.bounded _)) 2).le
end Fit
end OAI.NumberTheory.RankCircuits.Ballet
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Ballet
open NSA ScaleSeq Growth HX Square Assembly Pas Sticky St
open Prism (lane)
variable {G:Scale} {κC:HX.Sig G} {C:HX G κC} {κH:HX.Sig G} {H:HX G κH} {t:Roof G} {w:Curve C H t}
 {V:C.Obj} {V' : HPrime→H.Obj} {a:w.Bundle V V'}
variable {d:Recipe} {q:Strip} {ε:(fixed Real)}
variable {p:Play d q ε V} {z:G.R} {m K:ℝ}
open Velo Window
open Prism (halfWidth murmur lip)
lemma signed_clip (s a x:ℝ):clip (|s| * a) (s*x)=s*clip a x:=by
 rcases le_total 0 s with h|h
 · rw [abs_of_nonneg h,clip_scale h]
 · rw [abs_of_nonpos h,show s*x=-(-s*x) by ring,clip_neg,clip_scale (neg_nonneg.mpr h)]
   ring
def spanAsk (d:Recipe) (q:Strip) (ε:(fixed Real)) (c:ℝ):Paint lane:=
 tempo d ε • (std (2*c) • Prism.color d q)
namespace Play
variable (p:Play d q ε V)
def sweep (c:ℝ):=
 let w:=|c| * halfWidth d q
 let V:=p.y.run (spanAsk d q ε c)
 (V ⊔ p.y.base.shift (std (-w)) (G.mod_std _)) ⊓ p.y.base.shift (std w) (G.mod_std _)
def eddy (c:ℝ):=
 let W:=p.y.run (murmur d ε)
 let edge (f):=p.y.base+(p.b.stripe f).scale (std |c|) (G.mod_std _)
 (W ⊔ edge (-lip d q)) ⊓ edge (lip d q)
def sway (c:ℝ):=(p.sweep c).seg (p.eddy c) (std (1/2:ℝ))
lemma vote_sway (j):
  p.vote j=p.sway (-1)+p.P.scale (std (Prism.rampAmt d q j)) (G.mod_std _):=by
 have e:spanAsk d q ε (-1)=Prism.ask d q ε:=by
  apply arr_ext; intro i
  rw [spanAsk,Arr.smul_apply,Arr.smul_apply,Prism.ask_eq,tempo]
  norm_num [std_neg,std_ofNat]
 have id (u:Paint lane):icomp u (iid lane)=u:=by
  apply arr_ext; intro i; rw [icomp_apply,iid_apply]
 simp [vote,Prism.vote,Prism.spinVote,id,sway,sweep,eddy,e,
  show ∀ x:ℝ,std (-x) = -std x by intro x; exact std_neg x,
  show std (2⁻¹:ℝ)=2⁻¹ by rw [std_inv]; rfl]
end Play
namespace Fit
variable (hp:Fit p z K)
def Script (X:V.Flag) (f:lane→Velo.Label):=
 ∃ L,Shows p z X L∧∀ l,hp.Draw (f l) (L l)
lemma blank:hp.Script p.y.base (fun _ _=>0):=
 ⟨_,hp.base p.live_y,fun _=>hp.draw_zero⟩
namespace Script
variable {hp} {X Y:V.Flag} {f g:lane→Velo.Label}
variable (x:hp.Script X f)
include x
lemma congr (e:∀ l v,f l v=g l v):hp.Script X g:=
 (show f=g by ext; exact e _ _) ▸ x
lemma shift (c:ℝ):hp.Script (X.shift (std c) (G.mod_std _)) (fun l v=>f l v+c):=
 let ⟨_,s,h⟩:=x
 ⟨_,s.shift c,fun l=>(h l).shift (HasSt.ofReal G c)⟩
lemma clamp {w:lane→ℝ} (nn:∀ l,0≤ w l)
   {L U} (lo:hp.Script L (fun l _=>- w l)) (hi:hp.Script U (fun l _=>w l)):
   hp.Script ((X⊔L)⊓U) (fun l v=>clip (w l) (f l v)):=
 let ⟨_,sx,a⟩:=x
 let ⟨_,sl,b⟩:=lo
 let ⟨_,su,c⟩:=hi
 ⟨_,(sx.sup sl).inf su,fun l=>
   (((a l).sup (b l)).inf (c l)).congr fun v=>by
     beta_reduce
     rw [clip_eq_min_max (nn l),min_comm,max_comm]⟩
lemma mid (y:hp.Script Y g):hp.Script (X.seg Y (std (1/2:ℝ)))
   (fun l v=>(1-1/2)*f l v+(1/2)*g l v):=
 let ⟨_,sx,a⟩:=x
 let ⟨_,sy,b⟩:=y
 ⟨_,sx.seg sy _,fun l=>(a l).seg (b l) half⟩
end Script
lemma script_run (f:Paint lane) (t:lane→(fixed Real)) (τ:lane→ℝ)
   (eq:∀ l,f l=tempo d ε*t l) (st:∀ l,HasSt (t l) (τ l)):
   hp.Script (p.y.run f) (fun l v=>q.δ d*τ l*v.1):=
 ⟨_,hp.run p.live_y f t (fun l=>(st l).bdd) eq,
   fun l=>hp.draw_line (st l)⟩
lemma script_shift (c:ℝ):
  hp.Script (p.y.base.shift (std c) (G.mod_std _)) (fun _ _=>c):=
 (hp.blank.shift c).congr fun _ _=>zero_add _
lemma width:halfWidth d q=q.δ d*(2*q.C):=rfl
lemma script_sweep (c):hp.Script (p.sweep c)
  (fun l v=>(q.δ d*2*c)*clip q.C (σ d q l*v.1)):=by
 have motion:=hp.script_run (spanAsk d q ε c)
  (fun l=>std (2*c)*Prism.color d q l) (fun l=>2*c*σ d q l)
  (by intro i; rw [spanAsk,Arr.smul_apply,Arr.smul_apply])
  (fun l=>(HasSt.of_std _).mul (σ_st d q l))
 refine (motion.clamp (w:=fun _=>|c| * halfWidth d q)
  (fun _=>mul_nonneg (abs_nonneg _) (Prism.half_pos ..).le)
  (hp.script_shift _) (hp.script_shift _)).congr fun l v=>?_
 rw [← signed_clip,width,abs_mul (q.δ d*2),abs_of_pos
  (mul_pos (q.δ_pos d) (by norm_num:(0:ℝ)<2))]
 ring_nf
lemma script_edge (f:Paint lane) (print:Printable G f)
  (bd:∀ l,|f l| ≤ std (halfWidth d q))
  {F:lane→ℝ} (st:∀ l,HasSt (f l) (F l)) (c:ℝ):
  hp.Script (p.y.base+(p.b.stripe f).scale (std |c|) (G.mod_std _)) (fun l _=>|c| * F l):=by
 refine ⟨_,(hp.base p.live_y).add ((hp.stripe print _ bd).scale _),fun l=>?_⟩
 have e:G.ofReal |c| • V.unitView.const (G.res (f l)) =
    V.unitView.const (G.ofReal |c| * G.res (f l)):=by
  let j:=Arena.Pt.joint p.y.base.unitPt p.y.base.unitPt
  refine (j.rep_eq (j.rep_smul _ (j.rep_const _)) (j.rep_const _)).mpr ?_
  apply j.of_all; intro x y
  have hc:0≤ G.ofReal |c|:=EmbedStd.mono.monotone (abs_nonneg c)
  rw [max_eq_left hc]
 rw [e]
 have h:=st l
 have t:=Scale.res_approx (show G.Mod (f l) from h.bdd.weaken)
 have m:AlmostEq 2 (f l) (G.res (f l)).val:=fun v=>t (Grow.weaken v)
 have k:HasSt (G.res (f l)) (F l):=HasSt.val.mp (AlmostEq.trans (AlmostEq.symm m) h)
 exact (hp.draw_zero.shift ((HasSt.ofReal G _).mul k)).congr fun _=>zero_add _
lemma lip_st (l):
  HasSt (lip d q l) (halfWidth d q * |air d q l|):=by
 rw [Prism.lip_eq]
 have s:=(jitter_st d q l).abs
 rw [abs_mul,(σ_sign d q l).abs,one_mul] at s
 exact (HasSt.of_std _).mul s
lemma script_eddy (c):hp.Script (p.eddy c)
  (fun l v=>(-(q.δ d*2*air d q l)) *
   clip (|c| * q.C) (d.η*(σ d q l*v.1))):=by
 have motion:=hp.script_run (murmur d ε)
  (fun l=>-2*std d.η*Prism.jitterU l)
  (fun l=>-2*d.η*(σ d q l*air d q l))
  (Prism.murmur_eq d ε)
  (fun l=>(((HasSt.ofNat _).neg).mul (HasSt.of_std _)).mul (jitter_st d q l))
 have print:=Prism.lip_printable d q (iid lane) hp.large
 rw [show icomp (lip d q) (iid lane)=lip d q by
  apply arr_ext; intro i; rw [icomp_apply,iid_apply]] at print
 have neg l:(-lip d q) l = -lip d q l:=Arr.neg_apply _ _
 have bd l:|lip d q l| ≤ std (halfWidth d q):=by
  rw [abs_of_nonneg (Prism.lip_bounds d q l).1]
  exact (Prism.lip_bounds d q l).2
 have lo:=hp.script_edge _ print.2 (fun l=>by rw [neg,abs_neg]; exact bd _)
  (F:=fun l=>-(halfWidth d q * |air d q l|))
  (fun l=>by rw [neg]; exact (lip_st _).neg) c
 refine (motion.clamp (fun l=>by have:=Prism.half_pos d q; positivity)
  (lo.congr (fun _ _=>mul_neg _ _))
  (hp.script_edge _ print.1 bd lip_st c)).congr fun l v=>?_
 rw [← signed_clip,width,abs_neg,abs_mul (q.δ d*2),
  abs_of_pos (mul_pos (q.δ_pos d) (by norm_num:(0:ℝ)<2))]
 ring_nf
lemma script_sway (c):hp.Script (p.sway c)
  (fun l v=>q.δ d*(c*clip q.C (σ d q l*v.1) -
   air d q l*clip (|c| * q.C) (d.η*(σ d q l*v.1)))):=
 ((hp.script_sweep c).mid (hp.script_eddy c)).congr fun _ _=>by ring
lemma Script.label {hp:Fit p z K} {X:V.Flag} {f:lane→Velo.Label}
  (x:hp.Script X f) {j a c g i} (nn:0≤ a) (amp:c=q.δ d*a)
  (eq:∀ l v,f l v=content d q j g i l v):
  hp.Labelled j a g i (X+p.P.scale (std c) (G.mod_std _)):=by
 subst c
 obtain ⟨_,sx,s⟩:=x.congr eq
 exact ⟨_,sx.add (hp.ramp.scale _),fun l=>(s l).read nn⟩
end Fit
end OAI.NumberTheory.RankCircuits.Ballet
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Archive
open Square Igneous NSA Growth HX
open Butterfly
variable (z:Archive)
theorem hit_crossing {s t:Slot} (a:s.Good z.main.u) (b:t.Good z.main.u)
  {p} (h:p ∈ z.main.hits s t):
  (z.rigAt a).Crossing (z.rigAt b) (z.main.poolLowCut h) (z.main.poolHighCut h):=by
 obtain ⟨q,f,g⟩:=z.main.prism_pair h a b
 exact ⟨f.gentle,g.gentle,
  fun i=>by rw [z.rig_mask,z.rig_mask]; exact ⟨_,f.sync _,g.sync _⟩,
  fun i=>by rw [z.rig_lane,z.rig_lane]; exact ⟨_,f.perm _,g.perm _⟩⟩
variable [z.main.C.FullStock]
theorem shared_pool (H:z.craft z.mastHigh) (a:z.Afloat _ H)
  {s} (l:Low s):
  ∃ F:z.craft (z.mastLow l),z.Afloat _ F ∧
    z.main.poolLow s hiSlot (z.armada _ F) =
     z.main.poolHigh s hiSlot (z.armada _ H):=by
 obtain ⟨F,b,w⟩:=z.lower H a l
 refine ⟨F,b,?_⟩
 rw [z.main.poolLow_eq,z.main.poolHigh_eq]
 congr 1
 exact funext fun j=>by
  have g:=z.main.mem_hits_ival j
  refine (z.hit_crossing (z.mastLow l) z.mastHigh g).agree (z.win ..) (z.win ..) (fun i=>?_)
  let x:=z.mouth (z.marina.send i)
  obtain ⟨U,u,e,d⟩:=w x
  change z.main.poolLowCut g (F.val.val x)=z.main.poolHighCut g (H.val.val x)
  rw [← e,← d,z.main.fine_hit g u]
end OAI.NumberTheory.RankCircuits.Archive
end
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Low
open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.NSA OAI.NumberTheory.RankCircuits.Growth
open OAI.NumberTheory.RankCircuits.HX
open Obj Cable
namespace Lamp
variable {b:Booth} {ℓ:Lamp b} {a c:b.W}
variable {U:ℓ.H.Zone (core a)} {u:ℓ.L.Zone a}
variable {V:ℓ.H.Zone (core c)} {v:ℓ.L.Zone c}
variable {X:Band ℓ.H (core a)} {x:Band ℓ.L a}
variable {Y:Band ℓ.H (core c)} {y:Band ℓ.L c}
abbrev film (ℓ:Lamp b) (X:Band ℓ.H (core a)):=
 b.tune.film X.obj
abbrev ambient (ℓ:Lamp b) (a:b.W):=ℓ.film (ℓ.room a)
abbrev Ray (ℓ:Lamp b) (a:b.W):=ℓ.H.Pin b.tune.obs (ℓ.ambient a).wire
abbrev rays (ℓ:Lamp b) (U:ℓ.H.Zone (core a)):=
 Zone.pi fun _:b.J=>U
theorem num:(ℓ.film X).num=ℓ.rays X.n:=Obj.pi_num (X:=fun _:b.J=>X.obj) (by exact legal_fun fun _ _ _=>legal_auto _ _)
theorem rays_mono {U V:ℓ.H.Zone (core a)} (k:U≤ V):ℓ.rays U≤ ℓ.rays V:=
 Zone.pi_mono (fun _=>k) (by exact legal_fun fun _ _ _=>legal_auto _ _) (by exact legal_fun fun _ _ _=>legal_auto _ _)
theorem cell (W:X.obj.Sub):(b.tune.cell W).zone=ℓ.rays W.zone:=Sub.zone_pi (by exact legal_fun fun _ _ _=>legal_auto _ _) (by exact legal_fun fun _ _ _=>legal_auto _ _)
open Classical in
def light (ℓ:Lamp b) (p:ℓ.Ray a):ℓ.L.Pin ⊤ a:=
 if h:(((ℓ.ambient a).num).contains (p)) then ℓ.pad a ((ℓ.ambient a).view p h) else 0
variable {p q:ℓ.Ray a}
theorem shines (hp:(((ℓ.ambient a).num).contains (p))):
 ℓ.light p=ℓ.pad a ((ℓ.ambient a).view p hp):=dite_eq_left hp
theorem light_sub (hp:(((ℓ.ambient a).num).contains (p))) (hq:(((ℓ.ambient a).num).contains (q))):
  ℓ.light p - ℓ.light q=ℓ.light (p-q):=by
 rw [shines hp,shines hq,shines (Zone.sub_mem _ hp hq)]
 exact (Hom.apply_sub _ _ _).symm
theorem light_add (hp:(((ℓ.ambient a).num).contains (p))) (hq:(((ℓ.ambient a).num).contains (q))):
  ℓ.light p+ℓ.light q=ℓ.light (p+q):=by
 rw [shines hp,shines hq,shines (Zone.add_mem _ hp hq)]
 exact (Hom.apply_add _ _ _).symm
theorem admitted (k:(ℓ.room a).Has U) (hp:((ℓ.rays U).contains (p))):
 (((ℓ.ambient a).num).contains (p)):=by rw [num]; exact rays_mono k.2 hp
theorem reflect (k:(ℓ.room a).Has U) (hp:(((ℓ.ambient a).num).contains (p))):
  (((ℓ.echo U).montage).contains (ℓ.light p))↔((ℓ.rays U).contains (p)):=by
 rw [shines hp,ℓ.montage k,Hom.mem_image]
 simp only [(ℓ.mono a).eq_iff,exists_eq_right,Sub.view_mem,cell]
theorem lift_member (k:(ℓ.room a).Has U) {t:ℓ.L.Pin ⊤ a}
  (ht:(((ℓ.echo U).montage).contains (t))):
  ∃ p,((ℓ.rays U).contains (p))∧ℓ.light p=t:=by
 erw [ℓ.montage k,Hom.mem_image] at ht
 rw [exists_view] at ht
 obtain ⟨p,hp,k,rfl⟩:=ht
 rw [Sub.view_mem,cell] at k
 exact ⟨p,k,shines hp⟩
theorem Hit.react (e:ℓ.Hit U u) (hp:(((ℓ.ambient a).num).contains (p))):
  ((u).contains (ℓ.light p))↔((ℓ.rays U).contains (p)):=
 (e.screens.mem _).trans (reflect e.has hp)
theorem Hit.light_mem (e:ℓ.Hit U u) (hp:((ℓ.rays U).contains (p))):
 ((u).contains (ℓ.light p)):=(e.react (admitted e.has hp)).mpr hp
theorem Hit.lift (e:ℓ.Hit U u) {t:ℓ.L.Pin ⊤ a} (ht:((u).contains (t))):
  ∃ p,((ℓ.rays U).contains (p))∧ℓ.light p=t:=
 lift_member e.has ((e.screens.mem _).mp ht)
theorem Hit.le {W:ℓ.H.Zone (core a)} {w:ℓ.L.Zone a}
  (e:ℓ.Hit U u) (d:ℓ.Hit W w) (h:U≤ W):u≤ w:=
 Zone.le_iff.mpr fun _ ht=>
  let ⟨_,k,r⟩:=e.lift ht
  r ▸ d.light_mem (rays_mono h k)
end Lamp
end OAI.NumberTheory.EllipticRank.Low
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square
open NSA Growth HX
open ScaleSeq
open HX.Obj
namespace Span
variable {z:Plates true} [Rooted z] (b:Span z)
variable {s p q x y m n A}
variable (hs:b.paper.Live s) (hp:b.paper.Has p) (hq:b.paper.Seat q)
variable (hx:b.paper.Width x) (hy:b.paper.Width y)
variable (hm:b.paper.Valid m) (hn:b.paper.Valid n)
variable (ha:b.paper.CheapB A) (g:b.paper.FliesB s p m n A)
include hs hp hx hy ha
theorem muted {e} (he:b.paper.Seat e)
  (k:z.Sky s p (z.vertical p (z.powMat p e)*z.atPrime p A))
  {f:(HX.Hom (b.paper.Y₂ s p) (b.paper.Y₂ s p))}
  (h:Sends (b.ry₂ s p) (b.ry₂ s p)
    (z.air.fly₂ s p (z.vertical p (z.powMat p e)*z.atPrime p A)) f)
  {o} {u v:(b.paper.Y₂ s p).El o} (w:((b.paper.shadow s p x y A).contains (u.pair v))):
  f u=b.paper.ver₂ s p (b.paper.powMat p e) v:=by
 have w0:=b.paper.wide_floor.width
 have w1:b.paper.d.Mod (b.paper.fare p e):=by
  rw [b.paper.fare_eq]
  exact Scale.Mod.mul he ((b.paper.on_p p hp).mono b.paper.gaps_d.1.le)
 have x':b.paper.Wide (x+b.paper.floorWide):=
  ⟨⟨add_nonneg hx.1 w0.1,hx.2.add w0.2⟩,le_add_of_nonneg_left hx.1⟩
 have y':b.paper.Wide (y+b.paper.floorWide+|b.paper.fare p e|):=
  ⟨⟨add_nonneg (add_nonneg hy.1 w0.1) (abs_nonneg _),(hy.2.add w0.2).add w1.abs⟩,
  (le_add_of_nonneg_left hy.1).trans (le_add_of_nonneg_right (abs_nonneg _))⟩
 have i:=hx.pass x'.width (AlmostLE.of_le (le_add_of_nonneg_right w0.1))
 have j:b.paper.Pass y _ (b.paper.powMat p e):=
  ⟨hy,y'.width,b.paper.ok_powMat ..,AlmostLE.of_le (add_le_add
    (le_add_of_nonneg_right w0.1) ((b.paper.ht_powMat p e).trans (le_abs_self _)))⟩
 have c:=((b.paper.cheapB_vert _).mpr j.cheap).mul ha
 have a:Sends (b.ry₂ s p) (b.ry₂ s p)
    (z.air.fly₂ s p (z.atPrime p (z.vert (z.powMat p e)*(show z.branch.El from A)))) f:=by
  rw [z.atPrime_mul]
  exact h
 have one:b.paper.ver₂ s p 1=Hom.id _:=(b.sends_ver₂ hs hp z.ok_one).self (z.double_one hs hp)
 have sh:=b.paper.shadow_push hs i j ha hp w
 rw [one,Hom.id_apply] at sh
 have g:z.FliesB s p .canon .canon (z.vert (z.powMat p e)*(show z.branch.El from A)):=by
  rw [Plates.FliesB,z.atPrime_mul]
  exact k.flies
 exact Hom.pair_mem_graph.mp (b.clear_shadow hs x' y' c hp g a sh)
include hq hm hn g
theorem emits:
  b.paper.emit s p q x y m n (b.paper.MM s x y A) ≤
   (b.paper.brY s p m n A).graph:=by
 rw [Plates.emit,Hom.image_le]
 intro _ w u
 rw [Hom.mem_preimage,Hom.prod_apply] at u ⊢
 rw [Hom.pair_mem_graph]
 obtain ⟨e,he,k⟩:=b.raise hs hp hm hn g
 obtain ⟨f,h⟩:=b.sends_air hs hp k
 have hv:=hn.twist he
 have i:=b.paper.flies_twist s p n e
 have l:=b.paper.pour_ver hs hp hq hn hv (b.paper.ok_powMat p e) i
 have r:=b.pour_air hs hp k h hq hm hv (b.paper.flies_mul i g)
 obtain ⟨a,c,d⟩:=l.lift w.snd
 obtain ⟨a',c',d'⟩:=r.lift w.fst
 have eq:a' = a:=
  Sub.inc_injective _ <| c'.trans ((b.muted hs hp hx hy ha he k h u).trans c.symm)
 subst a'
 apply (b.paper.verY_twist hs hp hn hv).1
 refine Eq.trans ?_ (d'.symm.trans d)
 rw [← Hom.comp_apply,Plates.verY,Plates.brY,
  ← b.paper.fly_mul hs hp hm hn hv i g]
 rfl
set_option synthInstance.maxSize 2048 in
omit hs hp hq hx hy hm hn ha g in
instance masks:MaskPage b.paper where
 emit_MM:=b.emits
end Span
end OAI.NumberTheory.RankCircuits.Square
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square
open NSA Growth HX
open ScaleSeq
section
open HX.Obj
variable {G:Scale} {κ:Sig G} {C:HX G κ} {o:Obs G}
variable {X Y Z X' Y' Z' : C.Obj}
variable {r:Trace X X'} {s:Trace Y Y'} {t:Trace Z Z'}
variable {L U:X.Sub} {K V:Y.Sub}
variable {f:(HX.Hom (X) (Y))} {f' : (HX.Hom (X') (Y'))}
theorem Sends.kernel_within (h:Sends r s f f') (hr:Frames r L U) (hs:Frames s K V)
  {D} (i:K ⊓ f.image D≤ f.image (L ⊓ D)):
  r.down D ⊓ f'.ker≤ r.down (D ⊓ f.ker):=by
 intro _ _ a
 obtain ⟨d,k⟩:=Sub.mem_inf.mp a
 obtain ⟨x,d,m⟩:=mem_down.mp d
 obtain ⟨l,p,e⟩:=Hom.mem_image.mp <| i <| Sub.mem_inf.mpr
  ⟨(hs.lower_iff (h.sends m)).mpr (Hom.mem_ker.mp k),f.mem_image_of_mem d⟩
 obtain ⟨c,d'⟩:=Sub.mem_inf.mp p
 exact mem_down.mpr ⟨x-l,Sub.mem_inf.mpr ⟨D.sub_mem d d',by simp [e]⟩,
  by simpa using m.sub (hr.lower.mpr c)⟩
end
open HX.Obj
namespace Span
variable {z:Plates true} [Rooted z] (b:Span z)
variable {s t p k} (h:z.Pairing s t p k)
include h
theorem lo_ker:(b.paper.lo s t p).ker=(b.ry s p .canon).down (z.lo s t p).ker:=
 (b.sends_lo ⟨_,h⟩).ker (b.fy h.low h.has _) (b.fl h) inf_le_right
theorem hi_ker:(b.paper.hi s t p).ker=(b.ry t p .canon).down (z.hi s t p).ker:=
 (b.sends_hi ⟨_,h⟩).ker (b.fy h.high h.has _) (b.fl h)
  (inf_le_right.trans (b.syncL.hi h).ge)
theorem layer_kernel {w} (ws:w≤ s) (j:w.I=s.I):
  (b.paper.lo s t p).ker ⊓ (b.paper.resY s w p .canon).ker ≤
    (b.ry s p .canon).down ((z.lo s t p).ker ⊓ (z.resY s w p .canon).ker):=by
 have i:z.Pairing w t p k:=
  ⟨h.low.mono ws,h.high,h.has,h.pos,
    by rw [Slot.a,Slot.a,j]; exact h.left,by rw [Slot.b,Slot.b,j]; exact h.right⟩
 rw [b.lo_ker h]
 apply (b.sends_resY h.low h.has ws b.paper.valid_canon).kernel_within
  (b.fy h.low h.has _) (b.fy i.low h.has _)
 rw [b.syncL.res_lo h ws i]
 exact inf_le_inf le_rfl (z.res_lo_ker h ws le_rfl i)
theorem paired {x} (hx:b.paper.Width x) (e:(s.t+t.t)*p.log=x):
  ((b.paper.ey s p x).pair (b.paper.ey t p x)).image (b.paper.arc p x s.a s.b).range =
   ((b.paper.lo s t p).copair (-(b.paper.hi s t p))).ker:=by
 have pair:=((b.sends_ey h.low h.has hx).pair (b.sends_ey h.high h.has hx)).comp
  (b.sends_arc h.has hx s.a_pos s.b)
 have cop:=(b.sends_lo ⟨_,h⟩).copair (b.sends_hi ⟨_,h⟩).neg
 have fr:=(b.fy h.low h.has .canon).prod (b.fy h.high h.has .canon)
 erw [Hom.range,← Hom.image_comp,Hom.image_top,
  pair.range (b.ff (b.slim hx) h.has),Hom.image_comp,b.syncU.joint h e,fr.down_cap,
  cop.ker fr (b.fl h)]
 apply le_trans inf_le_right
 intro _ _ j
 obtain ⟨v,d,rfl⟩:=Hom.mem_image.mp j
 exact Hom.mem_image.mpr ⟨v.pair 0,by simp [d],by simp⟩
set_option synthInstance.maxSize 2048 in
omit [Rooted z] in
theorem hi_safe {e:(fixed Nat)} (j:(PL94 (z.sharp.v) (z.fare p e) ((s.t - t.t/(p.num ^ k))*p.log))):
  z.Seat e:=by
 have u:=div_nonneg t.t_pos.le (zero_le_one.trans (one_le_num_pow p k))
 have m:z.d.Mod s.t:=h.low.mod.2.2
 have f:=z.fare_nonneg p e
 rw [z.fare_eq] at f j
 refine (m.add (B35.twoMod _)).of_between ((mul_nonneg_iff_of_pos_right p.log_pos).mp f) ?_
 apply le_of_mul_le_mul_right _ p.log_pos
 have v:=(le_max_left _ _).trans ((le_abs_self _).trans (Much.abs_lt j).le)
 rw [abs_one] at v
 nlinarith only [v,p.log_bounds.1,mul_nonneg u p.log_pos.le]
set_option synthInstance.maxSize 2048 in
omit h in
instance glass:LensPage b.paper where
 lo_surj i:=(b.sends_lo ⟨_,i⟩).surj (b.fy i.low i.has _) (b.fl i) rfl
 hi_surj i:=(b.sends_hi ⟨_,i⟩).surj (b.fy i.high i.has _) (b.fl i) (b.syncU.hi i)
 dim_Lens_mass i:=(b.fl i).dim.trans (by
  rw [b.syncU.dim_glaze i,b.syncL.dim_glaze i,← sub_mul]; rfl)
 lo_ey i hx:=((b.sends_lo ⟨_,i⟩).comp (b.sends_ey i.low i.has hx)).eq
  ((b.sends_hi ⟨_,i⟩).comp (b.sends_ey i.high i.has hx)) (z.lo_ey i (b.width hx))
 ey_joint i:=b.paired i
 le_lo_ker i:=by
  erw [b.lo_ker i,← b.rollY i.low i.has b.paper.valid_canon]
  exact down_mono _ (z.le_lo_ker i)
 lo_ker_le i:=by
  erw [b.lo_ker i,← b.rollY i.low i.has b.paper.valid_canon]
  exact down_mono _ (z.lo_ker_le i)
 le_hi_ker i j:=by
  erw [b.hi_ker i,(b.sends_pow i.high i.has b.paper.valid_canon _).range (b.fy i.high i.has _)]
  exact down_mono _ ((Hom.image_le_range ..).trans (z.le_hi_ker i (b.near_le j)))
 hi_ker_le i j:=by
  erw [b.hi_ker i,
   b.pow_down i.high i.has b.paper.valid_canon (hi_safe (z:=z) i (b.near_le j))]
  exact down_mono _ (z.hi_ker_le i (b.near_le j))
 lo_ker_layer i ws same:=by
  erw [← b.rollY i.low i.has b.paper.valid_canon]
  exact (b.layer_kernel i ws same).trans (down_mono _ (z.lo_ker_layer i ws same))
 focus_comm i a d j:=by
  have f:=b.sends_focus ⟨_,i,a,d,j⟩
  have g:=z.focus_comm i a d j
  exact ⟨(f.comp (b.sends_lo ⟨_,i⟩)).eq
   ((b.sends_lo ⟨_,j⟩).comp (b.sends_resY i.low i.has a b.paper.valid_canon)) g.1,
   (f.comp (b.sends_hi ⟨_,i⟩)).eq
   ((b.sends_hi ⟨_,j⟩).comp (b.sends_resY i.high i.has d b.paper.valid_canon)) g.2⟩
 beam_comm i a c u v j:=by
  have f:=b.sends_beam ⟨_,i,a,c,u,v,j⟩
  have g:=z.beam_comm i a c u v j
  have m:=b.paper.valid_canon
  exact ⟨(f.comp (b.sends_lo ⟨_,i⟩)).eq
   ((b.sends_lo ⟨_,i⟩).comp (b.sends_fly i.low i.has m m
    (z.flies_coherent a u le_rfl le_rfl _))) g.1,
   (f.comp (b.sends_hi ⟨_,i⟩)).eq
   ((b.sends_hi ⟨_,i⟩).comp (b.sends_fly i.high i.has m m
    (z.flies_coherent c v le_rfl le_rfl _))) g.2⟩
end Span
end OAI.NumberTheory.RankCircuits.Square
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square
open NSA Growth HX
section
open HX.Obj
variable {G:Scale} {κ:Sig G} {C:HX G κ} {o:Obs G}
variable {X Y Z X' Y' Z' : C.Obj}
variable {r:Trace X X'} {s:Trace Y Y'} {t:Trace Z Z'}
variable {L U:X.Sub} {K V:Y.Sub}
variable {f:(HX.Hom (X) (Y))} {f' : (HX.Hom (X') (Y'))}
theorem Sends.porthole (h:Sends r s f f') (hs:Frames s K V):
   f'.ker=r.down (f.preimage K):=by
 apply Sub.ext
 intro x'
 rw [Hom.mem_ker,mem_down]
 constructor
 · intro k
   obtain ⟨x,m⟩:=h.source.lift x'
   exact ⟨_,Hom.mem_preimage.mpr ((hs.lower_iff (h.sends m)).mpr k),m⟩
 · rintro ⟨_,a,m⟩
   exact (hs.lower_iff (h.sends m)).mp (Hom.mem_preimage.mp a)
end
open HX.Obj
namespace Span
variable {z:Plates true} [Rooted z] (b:Span z)
theorem value {c:Quote} (hs:b.paper.Live c.s) (hx:b.paper.Wide c.x) (hy:b.paper.Wide c.y)
  {A} (a:b.paper.CheapB A):
  z.height (b.paper.MM c.s c.x c.y A)≤ z.height (b.helm c A).zone:=by
 erw [← b.paper.row_ker,(b.sends_row hs hx hy a).porthole (b.fx (b.slim hs.mu)),
  ((b.ax (b.slim hx.width)).prod (b.ax (b.slim hy.width))).down_zone,inf_comm]
 change z.height ((b.helm c A).zone ⊔ b.L.prod b.L)≤ _
 have i:=z.Q.ht_whereIn_plain (b.helm c A).zone (Knobs.id _) (b.L.prod b.L)
 have d:z.Q.ht b.L=0:=b.syncL.ht
 rw [Zone.image_knob_id,z.Q.ht_prod,d,add_zero,add_zero] at i
 exact le_trans (le_add_of_nonneg_left (z.Q.ht_nonneg _)) i
theorem sale [z.G.Small Quota] {q} (m:b.Mint q):MeshSale b.paper q:=by
 intro j c hx hy A a
 have d:b.paper.Client c:=m.quoted j
 exact b.helm_paid (m.quoted j) m.pos m.big (m.paid j) a (b.value d.1 hx hy (a.cheap d hy))
end Span
end OAI.NumberTheory.RankCircuits.Square
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Collision
open NSA HX HX.Obj Growth
namespace Compass
open Square Igneous Freeze VF ScaleSeq Por Assembly Window SQ Eng
variable [PlaceAPI]
variable {z:Archive} {F:Cab z} {ξ ε:(fixed Real)} (R:Compass F ξ ε)
variable (C:Chart R.dial) (d:Recipe) (j:d.Run) (χ:Color)
def ringLow {a} (h:C.Hit a):=
 z.main.loCut (R.hit_pair C h) (R.living C.q) (C.low_sub h).le
def ringHigh {a} (h:C.Hit a):=
 z.main.hiCut (R.hit_pair C h) (R.living C.r) (C.high_sub h).le
def point {a} (h:C.Hit a):z.main.G.R:=
 Board.polar (z.main.G.res (ε*std (C.q.D d))) (z.main.G.res (ε*std (C.r.D d)))
  ((R.ringLow C h).map (F.lamp _ y₀)).unitPt
  ((R.ringHigh C h).map (F.lamp _ y₀)).unitPt
  ((R.ringLow C h).map (F.ideal d C.q j ε χ)).unitPt
  ((R.ringHigh C h).map (F.ideal d C.r j ε χ)).unitPt/z.main.G.res ε ^ 2
def cents (a:R.dial.Arc):z.main.G.R:=
 z.main.G.ofReal C.q.α/z.main.G.res ε*(z.main.G.ofReal C.r.α/z.main.G.res ε) *
  (z.main.Lens (C.lowSlot ε a) (C.highSlot ε a) C.prime).dim /
  z.main.G.res C.mesh.ℓ
private theorem arcSlot94 {D:Dial} (C:Chart D) (s:Slot) (f:D.Arc→fixed ℝ)
  (a:Legal f):Legal (fun x:D.Arc=>Chart.recrop s (fence (f x) C.mesh.ℓ)):=by
 simp only [rec94]
 exact legal_fun fun I _ h=> Lift.plot_map₂ Chart.clipStamp (legal_all s I)
  (Lift.plot_map₂ logBand (a.map h) (legal_all C.mesh.ℓ I))
private theorem low94 {D:Dial} (C:Chart D) (ε:fixed ℝ):Legal (C.lowSlot ε):=
 arcSlot94 C _ C.lo (lo94 C)
private theorem high94 {D:Dial} (C:Chart D) (ε:fixed ℝ):Legal (C.highSlot ε):=
 arcSlot94 C _ C.hi (legal_fun fun I _ h=>
  Lift.plot_map₂ (·+·) ((lo94 C).map h) (legal_all (std (shift C.p)) I))
set_option maxHeartbeats 860000 in
theorem legal_point:
  Legal (fun a (h:C.Hit a)=>R.point C d j χ h):=by
 refine legal_fun fun _ _ w=>plot_fun fun I t u _=>?_
 have l:=(low94 C ε).map (w.reindex t)
 have r:=(high94 C ε).map (w.reindex t)
 have p:=legal_auto C.prime I
 have n:=legal_auto (std (ppow C.p)) I
 have k:=((z.main.legal_Lens.map l).app r).app p
 have e:=plot_proof fun i=>R.hit_pair C (u i)
 have x:=legal_auto (C.q.slot ε) I
 have y:=legal_auto (C.r.slot ε) I
 have g:=(((((((z.main.legal_loCut.map x).app p).app l).app r).app n).app e).app
  (plot_proof fun _=>R.living C.q)).app (plot_proof fun i=>(C.low_sub (u i)).le)
 have f:=(((((((z.main.legal_hiCut.map y).app p).app l).app r).app n).app e).app
  (plot_proof fun _=>R.living C.r)).app (plot_proof fun i=>(C.high_sub (u i)).le)
 have a:=((CutMap.legal_map.map (z.main.legal_X.map x)).app k).app g
 have b:=((CutMap.legal_map.map (z.main.legal_X.map y)).app k).app f
 have m:=HX.Obj.Flag.legal_unitPt.map k
 have o:=(((Board.legal_polar (z.main.H.views z.main.G)).map (HX.Obj.legal_unitView.map k)).app
  (legal_auto (z.main.G.res (ε*std (C.q.D d))) I)).app
  (legal_auto (z.main.G.res (ε*std (C.r.D d))) I)
 exact (Scale.legal_div_const (z.main.G.res ε ^ 2)).map
  ((((o.app (m.app (a.app (legal_auto (F.lamp (C.q.slot ε) y₀) I)))).app
   (m.app (b.app (legal_auto (F.lamp (C.r.slot ε) y₀) I)))).app
   (m.app (a.app (legal_auto (F.ideal d C.q j ε χ) I)))).app
   (m.app (b.app (legal_auto (F.ideal d C.r j ε χ) I))))
theorem legal_cents:Legal (R.cents C):=by
 refine legal_fun fun I _ h=>?_
 have k:=((z.main.legal_Lens.map ((low94 C ε).map h)).app ((high94 C ε).map h)).app
  (legal_auto C.prime I)
 exact (Scale.legal_div_const (z.main.G.res C.mesh.ℓ)).map
  ((Scale.legal_mul.map (legal_auto
   (z.main.G.ofReal C.q.α/z.main.G.res ε*(z.main.G.ofReal C.r.α/z.main.G.res ε)) I)).app
   (HX.Obj.legal_dim.map k))
lemma point_nn {a} (h:C.Hit a):0≤ R.point C d j χ h:=
 div_nonneg (le_max_left ..) (sq_nonneg _)
lemma cents_nn (a):0≤ R.cents C a:=by
 have pos (v:fixed ℝ) (a:0 < v) (b:Grow 2 v 1):0≤ z.main.G.res v:=by
  rw [← Scale.res_zero (G:=z.main.G)]
  exact (Scale.res_le_iff z.main.G.mod_zero (Grow.weaken b)).mpr (AlmostLE.of_le a.le)
 have e:=pos ε R.tangent.1 (Much.grow R.tangent.2.1)
 have w:=pos C.mesh.ℓ (R.arc_width C).1
  (Grow.trans (R.arc_width C).2.1 (Much.grow R.arc.2.1))
 have q:0 < z.main.G.ofReal C.q.α:=EmbedStd.mono C.q.α_pos
 have r:0 < z.main.G.ofReal C.r.α:=EmbedStd.mono C.r.α_pos
 exact div_nonneg (mul_nonneg (mul_nonneg (div_nonneg q.le e) (div_nonneg r.le e))
  (z.main.Lens (C.lowSlot ε a) (C.highSlot ε a) C.prime).dim_nonneg) w
def postFee (x:C.Post):=R.cents C (ival x)*R.point C d j χ (C.posted x)
theorem legal_postFee:Legal (R.postFee C d j χ):=by
 refine legal_fun fun _ x h=>?_
 have a:=HMeasure.legal_ival.map h
 exact (Scale.legal_mul.map ((R.legal_cents C).map a)).app
  (((R.legal_point C d j χ).map a).app (plot_proof fun i=>C.posted (x i)))
variable (hp:C.p.1 ∈ airspace z)
def Ticketed:Prop:=
 ∀ (a:R.dial.Arc) (n:ℤ) (h:C.Hit a),
  C.rise a=std n→HasSt (C.lo a) (C.x n a)→HasSt (C.hi a) (C.y n a) →
   ∃ W:OAI.NumberTheory.RankCircuits.Prism.lane→z.main.G.R,Legal W ∧
    (∀ i,PL94 (2) (z.main.G.ofReal (C.floor d χ ((R.fleet.rib _ hp).wind a) a n (sign d i) (jit i))) (
     W i)) ∧
    PL94 (2) (rexpect (HDist.unif _) W) (R.point C d j χ h)
set_option maxHeartbeats 890000 in
lemma Ticketed.harvest [z.main.G.Small R.dial.Arc] (tk:R.Ticketed C d j χ hp):
  PL94 (2) (z.main.G.ofReal (C.q.reward C.r d R.tracks χ C.p/d.N^2)) (
   Scale.sum fun x=>z.main.G.res C.mesh.ℓ*R.postFee C d j χ x):=by
 refine C.harvest_posts d χ R.fleet hp (R.postFee C d j χ) (R.legal_postFee C d j χ)
  (fun x=>AlmostLE.of_le (mul_nonneg (R.cents_nn C (ival x)) (R.point_nn C d j χ (C.posted x)))) ?_
 intro x n hr hx hy
 obtain ⟨W,lw,paid,bill⟩:=tk _ _ (C.posted x) hr hx hy
 have s:C.Funded d χ R.fleet hp (sway d z.main.G) (ival x) n W:=by
  refine ⟨lw,?_⟩
  intro i v u _ _ hv hu
  have a:=sway_sign d z.main.G i
  rw [hv] at a
  rw [(HasSt.ofReal _ _).unique a,hu.unique (sway_jit _ _ _)]
  exact paid _
 have c:HasSt (R.cents C (ival x)) (C.rate (ival x) n):=
  R.fee_rate C (C.posted x) n hy
 exact AlmostLE.trans (s.yield C d χ R.fleet hp (R.cents C (ival x)) c)
  (AlmostLE.mul_left_nonneg bill (R.cents_nn C (ival x)) c.bdd)
end Compass
end OAI.NumberTheory.RankCircuits.Collision
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits
open NSA Growth ScaleSeq Square Igneous HX Pas
open NSA.Pin35
private lemma root94 {x:Hy ℝ} (p:0<x):0<hsqrt x:=by
 have t:=trop_hsqrt x
 exact lt_of_le_of_ne t.1 fun e=>by
  have h:=t.2
  rw [←e,zero_pow (by decide:2≠0),max_eq_left p.le] at h
  exact p.ne h
private lemma sub94 {i j:ℕ} {x y:Hy ℝ} (e:i≤ j) (h:Grow (Q i) x y):Grow (Q j) x y:=
 K36.inc (Q_pos _) (Q_strictMono.monotone e) (Q_pos _).le h
private lemma bound94 {g x y:Hy ℝ} (h:Grow g x 1) (k:Grow g y 1):Grow g (x*y) 1:=by
 simpa only [one_mul] using Grow.mul h k
private lemma rat94 {g w:Hy ℝ} (h:Grow g 1 w) (p:0<w):Grow g w⁻¹ 1:=by
 have t:=h.mul (Grow.refl w⁻¹)
 rwa [one_mul,mul_inv_cancel₀ p.ne'] at t
private lemma weighted94 {g w x:Hy ℝ} (h:PM94 g x 1) (t:Grow g w 1):PM94 g (x*w) 1:=by
 apply Grow.trans_much _ h
 simpa only [mul_one] using Grow.mul (Grow.refl x) t
private lemma drive94:0<(drive:Hy ℝ)∧(drive:Hy ℝ)*K.P*K.B^22≤ K.S ∧
  K.S≤(drive:Hy ℝ)*(2*(K.P*K.B^22)):=
 K36.floor K.p (zero_lt_one.trans_le (K.bp _)) K.limit drive_round
private lemma plus94:PM94 (Q 1000000) 1 (volLong:Hy ℝ):=by
 rw [volLong_real]
 intro h
 refine Q_gap (by decide:1000000<1000000000) (Grow.trans ?_ h)
 exact K36.rise K.p.le (le_mul_of_one_le_right K.p.le (K.bp _))
private lemma tiny94:PM94 (Q 1000) ((volExtra:Hy ℝ)*tick) 1:=by
 refine Grow.trans_much ?_ (K36.inv (Q_gap (by decide:1000<10000000)))
 rw [volExtra_real]
 refine K36.rise (mul_nonneg (mul_nonneg K.p.le (pow_pos (Q_pos _) _).le) tick_pos.le) ?_
 rw [←one_div,le_div_iff₀ (Q_pos _),tick_def]
 change K.P*K.B^21*((drive:Hy ℝ)/K.S)*K.B≤ 1
 rw [←mul_div_assoc,div_mul_eq_mul_div,div_le_iff₀ K.s,one_mul]
 convert drive94.2.1 using 1
 ring
private lemma inv94:Grow pasFuel tick⁻¹ K.P:=by
 refine Grow.trans (K36.rise (inv_pos.mpr tick_pos).le
  (K36.tick K.p (K.bp _) K.s drive94).2.2) ?_
 simpa only [one_mul,mul_one] using Grow.mul (Grow.weaken B35.twice)
  (Grow.mul (Grow.refl K.P) (K36.pow K.r 22))
namespace Assembly.Cab
variable [PlaceAPI] {z:Archive} {p:HPrime}
variable {X:z.main.H.Obj} (F:Cab z) (K:Deck z p X)
lemma Rooted.steam {F K} {Y:X.Flag} (h:F.Rooted (p:=p) K Y):
  ∃ B:Boiler F K,Mist 2 Y B.steam:=by
 obtain ⟨s,d,e,f,hf,b,_,q,good,logp,link,limit,fare,size,depth,ns,bound,h⟩:=h
 exact ⟨⟨s,d,good,e,limit,depth,logp,fare,size,f,hf,link,q,ns,b,bound⟩,h⟩
variable (w:ℤ→(fixed Real))
private lemma strike_glide (n i x):
  F.strike K w n i x =
   K.helm.glide ((K.retag (std (-n))).gun F.torch) (F.axle i) (iconst _ (x*w n)):=by
 rw [strike,Deck.swing,K.retag_helm]
private lemma strike_hum (n i x):
  F.strike K w n i x=F.hum K .rollers (-n) i (ticks (x*w n)):=by
 rw [strike_glide,Board.glide,show tickMany (iconst z.Spect (x*w n)) =
  iconst _ (ticks (x*w n)) by
   refine arr_ext fun i=>?_
   rw [tickMany_apply,iconst_apply,iconst_apply]]
 rfl
variable {F K w}
private abbrev Both (w:ℤ→(fixed Real)):=
 ∀ n,0 < w n∧Grow (Q 1000) (w n) (1)∧Grow (Q 1000) (1) (w n)
private abbrev beatStep (w:ℤ→(fixed Real)) (j):=tick/w (-j)
omit [PlaceAPI] in
private lemma wt94 (hw:Both w) (n) {x:Hy ℝ} (hx:Grow 2 x 1):Grow pasFuel (x*w n) 1:=
 bound94 hx.weaken (sub94 (by decide:1000≤ 25000000) (hw n).2.1)
omit [PlaceAPI] in
private lemma beatSt (hw:Both w) (n) {x:(fixed Real)} {u} (hx:HasSt x u):
  HasSt (ticks (x*w n)*beatStep w (-n)) u:=by
 rw [beatStep,neg_neg,← mul_div_assoc]
 have h:=ticks_phase (x*w n)
 have e:ticks (x*w n)*tick/w n - x =
   (ticks (x*w n)*tick - x*w n)/w n:=by
  field_simp [(hw n).1.ne']
 have t:PM94 (Q 1000) (ticks (x*w n)*tick-x*w n) 1:=by
  have l:=(ticks36 _ (wt94 hw n hx.bdd)).1
  intro g
  exact l (sub94 (by decide:1000≤ 10000000) (g.trans (Grow.of_abs_le (abs_abs _).symm.le)))
 have r:=weighted94 t (rat94 (hw n).2.2 (hw n).1)
 refine AlmostEq.trans ?_ hx
 rw [AlmostEq,e,div_eq_mul_inv]
 exact fun g=>r (Grow.weaken g)
private lemma hum_strike (hw:Both w) (j i b):
  F.hum K .rollers j i b=F.strike K w (-j) i (b*beatStep w j):=by
 rw [strike_hum,neg_neg,beatStep,mul_assoc,div_mul_cancel₀ _ (hw _).1.ne',
  ticks,mul_div_cancel_right₀ _ tick_pos.ne',
  show hfloor (b:(fixed Real))=b by exact (ask (ad start b) _).use fun _=>Int.floor_intCast _]
variable {C θ:ℝ} {Y:X.Flag} {B:Boiler F K}
set_option maxHeartbeats 650000 in
private lemma beat_pitch
  (hw:Both w) (step:∀ n,w (n+1)=hsqrt p.num*w n)
  (hp:Grow (pasFuel) (p.num) (1)) (phase:HasSt ((traceP z.E p:(fixed Real))/hsqrt p.num) (2*Real.cos θ))
  (hy:Mist 2 Y B.steam) (hc:0≤ C) (h:F.Pulses K w Y C):
  B.Pitch .rollers (beatStep w) θ C where
 cap:=hp
 phase:=phase
 rate:=hc
 pos j:=div_pos tick_pos (hw _).1
 rise j:=by
  have e:=step (-(j+1))
  rw [show -(j+1)+1 = -j by omega] at e
  rw [beatStep,beatStep,e]
  field_simp [(root94 p.num_pos).ne']
 range j:=by
  rw [Gear.radius,beatStep,one_div,inv_div,div_eq_mul_inv]
  simpa only [one_mul] using Grow.mul (sub94 (by decide:1000≤ 25000000) (hw (-j)).2.1) inv94
 node j:=by
  rw [beatStep,div_eq_mul_inv,←mul_assoc]
  exact fun g=>weighted94 tiny94 (rat94 (hw (-j)).2.2 (hw (-j)).1) (Grow.weaken g)
 speed j _ b hb:=by
  rw [hum_strike hw]
  generalize hb' : (b:(fixed Real))*beatStep w j=x at hb ⊢
  have k:=h (-j) x hb
  let t:=F.strike K w (-j) 2 x
  have e:AlmostLE (2) ((t • B.steam).nd B.steam) (z.main.G.ofReal C * |z.main.G.res x|):=
   AlmostLE.trans (AlmostEq.le (AlmostEq.symm ((hy.smul t).nd hy))) k
  change AlmostLE (2) (((t • B.steam).nd B.steam).val) (_)
  have d:AlmostEq (2) ((z.main.G.ofReal C * |z.main.G.res x|).val) (std C * |x|):=by
   have m:z.main.G.Mod x:=hb.weaken
   have a:z.main.G.Mod |x|:=Grow.trans (Grow.of_abs_le (abs_abs _).le) m
   have c:=(z.main.G.mod_std C).mul a
   rw [←Scale.res_abs m,←Scale.res_std,←Scale.res_mul (z.main.G.mod_std C) a]
   exact AlmostEq.symm (fun w=>Scale.res_approx c (Grow.weaken w))
  exact AlmostLE.trans e (AlmostEq.le d)
private lemma strike_ready (F:Cab z) (hw:Both w) (n i) {x:(fixed Real)} (hx:Grow (2) (x) (1)):
  Ready (F.axle i) (tickMany (iconst _ (x*w n))):=
 .tick vol_volLong (.const ..) (fun _=>by rw [iconst_apply]; exact wt94 hw n hx)
private lemma beat_steam (hw:Both w) (h:B.Pitch .rollers (beatStep w) θ C):
  F.Beats K w B.steam C θ where
 wobble n m _ _ hi hj _ _ _ hx hy:=by
  rw [strike_hum,strike_hum]
  exact h.wobble rfl hi hj (beatSt hw n hx) (beatSt hw m hy)
 formula n _ hi _ _ _ _ hx ha hb:=by
  rw [strike_hum,strike_hum,strike_hum]
  exact h.formula rfl hi (beatSt hw n hx) (beatSt hw 0 ha) (beatSt hw (-1) hb)
 add n i x y hx hy:=by
  rw [strike_glide,strike_glide,strike_glide,← mul_smul]
  have k:Grow (2) (x+y) (1):=hx.add hy
  refine ((B.skid_tag _).glide_approx_add
    (F.strike_ready hw n i hx) (F.strike_ready hw n i hy) (F.strike_ready hw n i k)
    plus94 ?_).mono (w:=2) (Grow.weaken B35.twice)
  intro
  rw [iconst_apply,iconst_apply,iconst_apply,add_mul,sub_self]
  refine Grow.trans_much (Grow.zero tick) ?_
  intro q
  have r:=q.mul (Grow.refl tick⁻¹)
  rw [mul_assoc,mul_inv_cancel₀ tick_pos.ne',mul_one] at r
  exact plus94 r
 comm n m i j h x y hx hy:=by
  rw [strike_glide,strike_glide]
  by_cases e:i=j
  · subst j
    obtain rfl:=h.resolve_right (not_not.mpr rfl)
    exact (K.retag_tuned ..).move_comm_self (F.strike_ready hw n i hx) (F.strike_ready hw n i hy)
  exact (K.retag_tuned ..).move_comm (K.retag_tuned ..) (tag_amity K (-n) (-m))
    (F.strike_ready hw n i hx) (F.strike_ready hw m j hy)
    (F.axle_orth e) (.tick (.const ..)) (.tick (.const ..))
lemma Beats.congr {Y' : X.Flag} (h:F.Beats K w Y C θ) (k:Mist 2 Y' Y):
  F.Beats K w Y' C θ where
 wobble n m _ _ hi hj _ _ _ hx hy:=
  AlmostLE.trans (AlmostEq.le ((k.smul _).nd (k.smul _))) (h.wobble n m hi hj hx hy)
 formula n _ hi _ _ _ _ hx ha hb:=
  (k.smul _).trans (Mist.trans (h.formula n hi hx ha hb) ((k.symm.smul _).smul _))
 add n i _ _ hx hy:=
  ((k.smul _).smul _).trans (Mist.trans (h.add n i hx hy) (k.symm.smul _))
 comm:=h.comm
theorem pulse (F:Cab z):F.Pulse:=by
 intro p X K w hw step Y rooted C hc h
 obtain ⟨B,hy⟩:=rooted.steam
 have e:HPrime.num (std p)=std (p.val:ℝ):=by
  refine (ask start _).use ?_
  rintro _; rfl
 exact (beat_steam hw (beat_pitch hw (e.symm ▸ step)
  (Archive.numStd p).weaken (phase_const K.test) hy hc h)).congr hy
end Assembly.Cab
end OAI.NumberTheory.RankCircuits
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits
open NSA Growth ScaleSeq Square Igneous Freeze HX HX.Obj VF Assembly Pas
open NSA.Pin35
namespace Pas
private lemma square94 {x:Hy ℝ} (h:0<x):hsqrt x^2=x:=(trop_hsqrt _).2.trans (max_eq_left h.le)
private lemma cm94 {x:Hy ℝ} (m:gS.Mod x):Grow (Q 10000004) x 1:=
 sub94 (by decide:1000000≤ 10000004) (Grow.change m (QS_cmp _).1)
private lemma pm94 {p:HPrime} (h:InPacket p):Grow (Q 10000004) p.num 1:=
 (K36.rise p.num_pos.le h.1.2).trans (sub94 (by decide:10000003≤ 10000004) (K36.same _))
private lemma sr94 {x g:Hy ℝ} (h:0<x) (m:Grow g x 1):Grow g (hsqrt x) 1:=by
 apply Grow.trans _ (Grow.add m (Grow.refl 1))
 apply K36.rise (root94 h).le
 nlinarith only [square94 h,sq_nonneg (hsqrt x -1)]
private lemma iv94 {x g:Hy ℝ} (h:0<x) (m:Grow g x⁻¹ 1):Grow g (hsqrt x)⁻¹ 1:=by
 apply Grow.trans _ (Grow.add m (Grow.refl 1))
 apply K36.rise (inv_pos.mpr (root94 h)).le
 have t:((hsqrt x)⁻¹)^2=x⁻¹:=by rw [inv_pow,square94 h]
 nlinarith only [t,sq_nonneg ((hsqrt x)⁻¹-1)]
private lemma times94 {x y z g:Hy ℝ} (p:Grow g x 1) (h:Grow g y z):Grow g (x*y) z:=by
 simpa only [one_mul] using Grow.mul p h
def hertz (s:Slot) (p:HPrime) (j:ℤ):=
 hsqrt p.num ^ j/shearBase/hsqrt s.a
variable {z:Archive} {s L T:Slot} {p:HPrime}
lemma hertz_pos (s:Slot) (p:HPrime) (j):0 < hertz s p j:=
 div_pos (div_pos (zpow_pos (root94 p.num_pos) _) K.s) (root94 s.a_pos)
lemma hertz_rise (s:Slot) (p:HPrime) (j):
  hertz s p (j+1)=hsqrt p.num*hertz s p j:=by
 unfold hertz; rw [zpow_add₀ (root94 p.num_pos).ne',zpow_one]; ring
lemma hertz_low {j:ℕ} (a:Arrival z L T s p (std j)) (hn:Much (2) (s.ell) (1))
  {x:ℝ} {k:(fixed Int)} (h:HasSt (k*hertz s p j) x):
  HasSt (phase L.a k) x:=by
 unfold hertz at h; rw [zpow_natCast] at h
 have hp:p.num ^ std j=p.num ^ j:=by
  exact (ask (ad start p.num) _).use fun _=>rfl
 have f:hsqrt p.num ^ j=hsqrt (p.num ^ std j):=by
  rw [hp]
  apply (pow_left_inj₀ (pow_pos (root94 p.num_pos) j).le (trop_hsqrt _).1 (by decide:2≠0)).mp
  rw [square94 (pow_pos p.num_pos j),←pow_mul,mul_comm,pow_mul,square94 p.num_pos]
 unfold phase
 have i:HasSt (s.a/T.a) 1:=by
  have d:s.a/T.a - 1=(s.a-T.a)/T.a:=by rw [sub_div,div_self T.a_pos.ne']
  change Much 2 (s.a/T.a - 1) 1
  rw [d]
  refine Grow.trans_much (Grow.of_abs_le ?_) (Much.add hn hn)
  rw [abs_of_nonpos (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr a.sub.1) T.a_pos.le),←neg_div]
  apply le_trans _ (le_abs_self _)
  rw [div_le_iff₀ T.a_pos]
  have w:=mul_le_mul_of_nonneg_right (s.b_le.trans
    (mul_le_mul_of_nonneg_left a.sub.1 zero_le_two)) s.ell_pos.le
  linarith only [w,s.rel_width.2,a.sub.2.1,T.lt.le]
 rw [f] at h
 have g:k*(hsqrt (p.num ^ std j)/shearBase/hsqrt s.a) *
     hsqrt (s.a/T.a)=k/shearBase/hsqrt L.a:=by
  rw [a.pair.left]
  have v:0<p.num^std j:=by rw [hp];exact pow_pos p.num_pos _
  have m:hsqrt (s.a/(p.num^std j*L.a))=hsqrt s.a/(hsqrt (p.num^std j)*hsqrt L.a):=by
    apply (pow_left_inj₀ (trop_hsqrt _).1
      (div_pos (root94 s.a_pos) (mul_pos (root94 v) (root94 L.a_pos))).le (by decide:2≠0)).mp
    rw [square94 (div_pos s.a_pos (mul_pos v L.a_pos)),div_pow,mul_pow,
      square94 s.a_pos,square94 v,square94 L.a_pos]
  rw [m]
  field_simp [(root94 s.a_pos).ne',(root94 v).ne']
 rw [←g]
 have t:HasSt (hsqrt (s.a/T.a)) 1:=by
  have v:=((near_real.mpr i).map Real.continuous_sqrt.continuousAt).almost
  have u:hsqrt (s.a/T.a)=hmap Real.sqrt (s.a/T.a):=
    (ask (ad start (s.a/T.a)) _).use fun _=>rfl
  rw [u]
  rw [Real.sqrt_one] at v
  exact v
 simpa using h.mul t
lemma hertz_window (hs:s.Good gS) (hp:InPacket p) (j):
  Grow ((Q 10000004)) (hertz s p j) (1/shearBase)∧Grow ((Q 10000004)) (1/shearBase) (hertz s p j):=by
 have m:=sr94 p.num_pos (pm94 hp)
 have n:=iv94 p.num_pos (g:=Q 10000004)
  (K36.rise (inv_pos.mpr p.num_pos).le (inv_le_one_of_one_le₀ (one_le_two.trans p.num_two_le)))
 have b:=cm94 hs.1.1.root24
 have c:=iv94 s.a_pos (cm94 hs.1.2.1)
 have t:Grow (Q 10000004) (hsqrt p.num^j) 1∧Grow (Q 10000004) (hsqrt p.num^j)⁻¹ 1:=by
  cases j with
  | ofNat l=>
   simp only [Int.ofNat_eq_natCast,zpow_natCast,←inv_pow]
   exact ⟨K36.pow m _,K36.pow n _⟩
  | negSucc l=>
   rw [zpow_negSucc,inv_inv,←inv_pow]
   exact ⟨K36.pow n _,K36.pow m _⟩
 have e:hertz s p j=(hsqrt p.num^j*(hsqrt s.a)⁻¹)*(1/shearBase):=by unfold hertz;ring
 rw [e]
 refine ⟨times94 (bound94 t.1 c) (Grow.refl _),?_⟩
 have f:=times94 (bound94 b t.2) (Grow.refl ((hsqrt p.num^j*(hsqrt s.a)⁻¹)*(1/shearBase)))
 rwa [←mul_assoc,mul_assoc (hsqrt s.a),←mul_assoc (hsqrt p.num^j)⁻¹,
  inv_mul_cancel₀ (zpow_ne_zero j (root94 p.num_pos).ne'),one_mul,
  mul_inv_cancel₀ (root94 s.a_pos).ne',one_mul] at f
lemma hertz_fits (hs:s.Good gS) (hp:InPacket p) {k:(fixed Int)} {j}
  (hk:Grow (2) (k*hertz s p j) (1)):Grow (pasFuel) ((k:(fixed Real))) (shearBase):=by
 have u:=sub94 (by decide:10000004≤ 25000000) (hertz_window hs hp j).2
 have l:=Grow.mul (g:=pasFuel) hk.weaken (Grow.refl (hertz s p j)⁻¹)
 rw [mul_assoc,mul_inv_cancel₀ (hertz_pos s p j).ne',mul_one,one_mul] at l
 refine l.trans ?_
 have t:=Grow.mul u (Grow.refl ((hertz s p j)⁻¹*shearBase))
 rw [one_div,← mul_assoc (hertz s p j),mul_inv_cancel₀ (hertz_pos s p j).ne',one_mul,mul_left_comm,inv_mul_cancel₀ K.s.ne',mul_one] at t
 exact t
lemma hertz_node (hs:s.Good gS) (hp:InPacket p) (j):
  Much (2) (volExtra*hertz s p j) (1):=by
 intro l
 have d:Grow K.P (volExtra:Hy ℝ) 1:=(sub94 (by decide:25000000≤ 1000000000) vol_volExtra).trans (K36.same _)
 have t:=times94 d (sub94 (by decide:10000004≤ 1000000000) (hertz_window hs hp j).1)
 have e:=Grow.mul (Grow.trans l.weaken t) (Grow.refl shearBase)
 rw [one_mul,one_div,inv_mul_cancel₀ K.s.ne'] at e
 exact (Q_expU_gap 1000000000 5119).2 e
lemma hertz_range (hs:s.Good gS) (hp:InPacket p) (j):
  Grow (pasFuel) (1/hertz s p j) (Gear.direct.radius):=by
 change Grow (_) (_) (shearBase)
 have u:=sub94 (by decide:10000004≤ 25000000) (hertz_window hs hp j).2
 have t:=Grow.mul u (Grow.refl ((hertz s p j)⁻¹*shearBase))
 rw [one_div,← mul_assoc (hertz s p j),mul_inv_cancel₀ (hertz_pos s p j).ne',one_mul,mul_left_comm,inv_mul_cancel₀ K.s.ne',mul_one] at t
 rwa [one_div]
end Pas
namespace Assembly.Cab
variable [PlaceAPI]
variable {z:Archive}
open Shore
variable {F:Cab z} {s:Slot} {p:HPrime} {q r:HParam}
variable {a b:Param} {x:ℝ} {k:(fixed Int)}
namespace Radar
variable (h:F.Radar s p q)
abbrev boiler:=(h.hold .inside).boiler F h.ns
lemma echo_hot (g:F.Radar s p r) (hq:Near q a) (hr:Near r b)
  {j:ℤ} (pos:0 < j) (i) (hk:HasSt (k*hertz s p j) x):
  AlmostLE (2) (((F.hum h.deck Gear.direct) j i k • (z.main.engrave s p inside.deep) (F.lamp s q)).nd ((z.main.engrave s p inside.deep) (F.lamp s r))) (
    (z.main.G).ofReal (echo z a b x)):=by
 obtain ⟨j,hj,rfl⟩ : ∃ n:ℕ,0 < n∧j=n:=⟨j.toNat,by omega,by omega⟩
 have wk:LoadsRaw (iconst z.Spect k):=.const (hertz_fits h.good h.packet hk.bdd)
 obtain ⟨L,T,bnd,d⟩:=h.direct g (Jump.stdTag h.packet hj) (Caravan.gun F.torch wk)
 have l:=F.echo_low bnd.low hq hr (hertz_low bnd h.narrow hk)
 rw [show ((std j:(fixed Nat)):(fixed Int))=std (j:ℤ) by rw [hnatCast_std]; rfl] at d
 unfold hum; simp only [ride]
 exact AlmostLE.trans (fun k=>d (Grow.weaken k)) l
lemma steam:h.boiler.steam=(z.main.engrave s p inside.deep) (F.lamp s q):=(h.hold .inside).steam F h.ns
lemma pitched (hq:Near q a):
  ∃ θ,h.boiler.Pitch .direct (hertz s p) θ (slopeCost a):=by
 obtain ⟨θ,ph⟩:=exists_phase h.deck.test
 refine ⟨θ,sub94 (by decide:10000004≤ 25000000) (pm94 h.packet),ph,hertz_pos s p,hertz_rise s p,
  hertz_range h.good h.packet,hertz_node h.good h.packet,slopeCost_nn _,?_⟩
 intro j pos k hk
 have jp:0 < j:=pos.resolve_right (by simp)
 let x:=sts (k*hertz s p j)
 have i:HasSt (k*hertz s p j) x:=has_sts hk
 rw [h.steam]
 change AlmostLE (2) ((((F.hum h.deck Gear.direct) j 2 k • (z.main.engrave s p inside.deep) (F.lamp s q)).nd ((z.main.engrave s p inside.deep) (F.lamp s q))).val) (_)
 have e:std (echo z a a x)≤ std (slopeCost a * |x|):=std_le.mpr (echo_speed ..)
 have u:=h.echo_hot h hq hq jp 2 i
 have t:HasSt (std (slopeCost a)*|k*hertz s p j|) (slopeCost a*|x|):=(HasSt.of_std _).mul i.abs
 exact AlmostLE.trans u (AlmostLE.trans (AlmostLE.of_le e) (AlmostEq.le (AlmostEq.symm t)))
include h
lemma echo_finite (g:F.Radar s p r):
  Grow (2) (((z.main.engrave s p inside.deep) (F.lamp s q)).nd ((z.main.engrave s p inside.deep) (F.lamp s r))) (1):=by
 have e:=h.echo_hot g h.ns.choose_spec g.ns.choose_spec (j:=1) (by decide) 0
  (k:=0) (x:=0) (by rw [hintCast_zero,zero_mul]; exact .zero)
 rw [hum,show iconst z.Spect (0:(fixed Int))=0 by apply arr_ext; intro i; rw [iconst_apply,Arr.zero_apply],ride_zero,one_smul] at e
 let u:=(z.main.engrave s p inside.deep) (F.lamp s r)
 let v:=(z.main.engrave s p inside.deep) (F.lamp s q)
 let c:=echo z h.ns.choose g.ns.choose 0
 have q:PM94 (2:Hy ℝ) (max ((v.nd u).val-std c) 0) 1:=e
 have b:=Grow.add (Much.grow q) (grow_std c)
 have p:=D37.lo (HX.Obj.Flag.nd_nonneg v u)
 exact (K36.rise p (sub_le_iff_le_add.mp (le_max_left _ _))).trans b
lemma echo_return (g:F.Radar s p r) (hq:Near q a) (hr:Near r b)
  (div:(p.nat:(fixed Int)) ∣ k) (hk:HasSt (phase s.a k) x):
  AlmostLE (2) (((z.main.engrave s p inside.deep) (F.torch.gun s (iconst _ k) • F.lamp s q)).nd ((z.main.engrave s p inside.deep) (F.lamp s r))) (
    (z.main.G).ofReal (echo z a b x)):=by
 obtain ⟨θ,pitch⟩:=h.pitched hq
 have step:HasSt (k*hertz s p 0) x:=by
  rw [hertz,zpow_zero,← mul_div_assoc,← mul_div_assoc,mul_one]
  exact hk
 have ret:=pitch.good.return_le ((z.main.engrave s p inside.deep) (F.lamp s r))
  (by
   dsimp only [Boiler.roller]; rw [h.steam]; exact g.echo_finite h)
  (echo z a b x) div step (by
   intro j pos l hl
   dsimp only [Boiler.roller]; rw [h.steam]
   exact h.echo_hot g hq hr pos (chordAxis j) hl)
 dsimp only [Boiler.roller,hum,ride] at ret
 rw [show std (0:ℤ)=0 by rfl,Deck.retag_zero,h.steam] at ret
 rw [(Caravan.gun F.torch (.const (hertz_fits h.good h.packet step.bdd))).engrave
  (h.hold .inside).landing]
 exact ret
end Radar
end Assembly.Cab
end OAI.NumberTheory.RankCircuits
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Ballet
open NSA ScaleSeq Growth HX Square Assembly Pas Sticky St
open Prism (lane)
variable {G:Scale} {κC:HX.Sig G} {C:HX G κC} {κH:HX.Sig G} {H:HX G κH} {t:Roof G} {w:Curve C H t}
 {V:C.Obj} {V' : HPrime→H.Obj} {a:w.Bundle V V'}
variable {d:Recipe} {q:Strip} {ε:(fixed Real)}
variable {p:Play d q ε V} {z:G.R} {m K:ℝ}
open Velo Window
def rhythm (q:Strip) (r:d.Run):Round where
 k:=r.val
 c:=q.C
 η:=d.η
 N:=d.N
 k_nn:=Nat.cast_nonneg _
 c_pos:=q.clip
 many:=by exact_mod_cast (show r.val+1≤ d.N from r.isLt)
 jitter:=by rw [abs_of_pos d.jitter]; linarith [d.small]
lemma rhythm_start (r:d.Run) (q:Strip):
  Prism.rampAmt d q r.val=q.δ d*(rhythm q r).ramp 0:=by
 simp only [Prism.rampAmt,Prism.δ,Strip.δ,rhythm,Round.ramp]; ring
lemma rhythm_end (r:d.Run) (q:Strip):
  Prism.rampAmt d q (nr r)=q.δ d*(rhythm q r).ramp q.C:=by
 simp only [Prism.rampAmt,Prism.δ,Strip.δ,rhythm,Round.ramp,nr,Nat.cast_add,Nat.cast_one]; ring
def Play.save (p:Play d q ε V) (k:ℕ):=
 p.sway k+p.P.scale (std (Prism.rampAmt d q k)) (G.mod_std _)
set_option synthInstance.maxSize 2048 in
@[local simp] private lemma clip_zero_left (x:ℝ):clip 0 x=0:=by
 rw [clip_comm,clip_zero]
namespace Fit
variable (hp:Fit p z K)
private lemma bins (j:ℕ) {a f X Y}
  (x:hp.Labelled j a f .main X) (y:hp.Labelled j a f .store Y):
  ∃ t,hp.Reads j a f t ∧
   t.Seen (((p.M j).move X).prod ((p.M 0).move Y)).unitPt:=by
 let F:Bin→V.Flag | .main=>X | .store=>Y
 exact reads_of (F:=F) (fun i=>by cases i; exact x; exact y)
lemma opening (r:d.Run):
   ∃ t,hp.Reads (nr r) ((rhythm q r).ramp 0) ((rhythm q r).path 0) t ∧
    t.Seen (p.opening p.save r).unitPt:=by
 have nn:=(rhythm q r).ramp_nn le_rfl
 refine hp.bins _
   (hp.blank.label nn (rhythm_start r q) ?_)
   ((hp.script_sway r.val).label nn (rhythm_start r q) ?_)
 · intro l v
   simp only [content,Round.path_main,soft,clip_zero_left,
    rhythm,riff,nr,Nat.cast_add,Nat.cast_one]
   ring
 · intro l v
   simp only [content,Round.path_store,soft,clip_zero_left,rhythm,riff,add_zero,
    abs_of_nonneg (show 0≤(r.val:ℝ) from Nat.cast_nonneg _)]
   ring
lemma ending (r:d.Run):
   ∃ t,hp.Reads (nr r) ((rhythm q r).ramp q.C) ((rhythm q r).path q.C) t ∧
    t.Seen (p.ending p.save r).unitPt:=by
 have nn:=(rhythm q r).ramp_nn q.clip.le
 unfold Play.ending Play.goal
 rw [Play.vote_sway]
 refine hp.bins _
   ((hp.script_sway (-1)).label nn (rhythm_end r q) ?_)
   ((hp.script_sway (nr r)).label nn (rhythm_end r q) ?_)
 · intro l v
   simp only [content,Round.path_main,soft,rhythm,riff,nr,Nat.cast_add,
    Nat.cast_one,abs_neg,abs_one]
   ring_nf
 · intro l v
   rw [abs_of_nonneg (show 0≤(nr r:ℝ) from Nat.cast_nonneg _)]
   simp only [content,Round.path_store,soft,rhythm,riff,nr,Nat.cast_add,Nat.cast_one]
   ring_nf
include hp
lemma save_zero:Span (p.save 0) p.y.base 0:=by
 rw [Play.save]
 simp [Prism.rampAmt]
 obtain ⟨_,sx,x⟩:=hp.script_sway 0
 refine sx.span (hp.base p.live_y) fun l=>Capped.zero.down ?_
 have t:=((x l).congr (g:=fun _=>0) (fun v=>by simp)).seen.tiny hp.draw_zero.seen
 apply AlmostEq.le
 rw [AlmostEq,sub_zero]
 exact t
omit hp in
lemma clip_error (d:Recipe) (q:Strip) (k:ℕ) (le:k≤ d.N) (l) (v:ℝ):
   |(k*clip q.C (σ d q l*v) - air d q l *
    clip (|(k:ℝ)| * q.C) (d.η*(σ d q l*v))) - φ d k*v| ≤
    d.N*max (|v|-q.C) 0+4*|v|:=by
 rw [sub_right_comm]
 refine (abs_sub _ _).trans ?_
 have hv:|σ d q l*v| = |v|:=by rw [abs_mul,(σ_sign d q l).abs,one_mul]
 have err:|air d q l*clip (|(k:ℝ)| * q.C) (d.η*(σ d q l*v))| ≤ |v|:=by
   rw [abs_mul]
   refine (mul_le_of_le_one_left (abs_nonneg _) (air_abs d q l)).trans
    ((clip_le _ _).trans ?_)
   rw [abs_mul,hv,abs_of_pos d.jitter]
   exact mul_le_of_le_one_left (abs_nonneg _) (by linarith [d.small])
 have kn:(k:ℝ)≤ d.N:=by exact_mod_cast le
 unfold φ
 split
 · next rank=>
    apply add_le_add
    · rw [σ_rank d q rank,one_mul,abs_sub_comm,← mul_sub,← soft,abs_mul,
       abs_soft q.clip.le,abs_of_nonneg (Nat.cast_nonneg _)]
      gcongr
    · linarith [abs_nonneg v]
 · next test=>
    rw [zero_mul,sub_zero,abs_mul]
    have k1:(k:ℝ)≤ 1:=by simpa [d.test (Bool.eq_false_iff.mpr test)] using kn
    have ak:|(k:ℝ)| = (k:ℝ):=abs_of_nonneg (Nat.cast_nonneg k)
    rw [ak] at err ⊢
    have u:=clip_le q.C (σ d q l*v)
    rw [hv] at u
    linarith only [err,(mul_le_of_le_one_left (abs_nonneg _) k1).trans u,
      abs_nonneg v,mul_nonneg (Nat.cast_nonneg (α:=ℝ) d.N) (le_max_right (|v|-q.C) 0)]
lemma save_span (k:ℕ) (le:k≤ d.N):
  Span (p.save k) (p.Y (std (φ d k))) (20*room d q K):=by
 have core:Span (p.sway k) (p.Y (std (φ d k))) (10*room d q K):=by
  obtain ⟨_,sx,x⟩:=hp.script_sway k
  refine sx.span (hp.turn p.live_y (grow_std _)) fun l=>
   hp.lag (x l) (hp.draw_line (HasSt.of_std _)) (fun v=>?_)
  rw [mul_assoc (q.δ d) (φ d k),← mul_sub,abs_mul,abs_of_pos (q.δ_pos d)]
  exact mul_le_mul_of_nonneg_left (clip_error d q k le _ _) (q.δ_pos d).le
 refine (((hp.jog_P.scale₀ (Prism.rampAmt_nn d q k)).install (p.sway k)).span.trans core).mono ?_
 obtain ⟨pos,-,bound,-⟩:=room_bounds d q hp.one
 have h:=Prism.rampAmt_le d q le
 rw [show Prism.δ d q=q.δ d by rfl] at h
 linarith
end Fit
end OAI.NumberTheory.RankCircuits.Ballet
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits
open NSA Growth Igneous Square HX
open HX.Obj
open scoped Square.CastFees
namespace Square.Station
variable (z:Station) {s:Slot}
variable (U:(z.X s).Sub) (zero:z.height U.zone=0)
include zero
theorem wall_degree:
  (z.sec s.mu).d U=0:=by
 have l:=z.sec_lower U
 rw [zero] at l
 exact le_antisymm (z.sec_upper _) (neg_nonpos.mp l)
theorem panel_lower (k:SQ.Setup z) (m:s.Mod z.u):
  (AlmostLE (z.u.v) (-(s.mu*s.nu)) ((z.slot s 0 k.base).d U)):=by
 have l:=z.live m
 have u:=Slot.mu35 m
 have a:=z.slot_ev m l.mu u (AlmostLE.refl _)
 have b:=z.slot_price_width l u z.u.mod_zero z.worn_canon
 have c:=(z.slot_shrink l 0 z.worn_canon k.worn_base (k.under_base s)).bill
 have d:=(c.comp b).comp a
 rw [z.ev_self l,Hom.id_comp,Hom.id_comp,add_zero,zero_add,sub_zero,
  max_eq_right s.mu_pos.le] at d
 have e:=d.change U
 rw [z.wall_degree _ zero] at e
 apply B35.move e
 simp only [Scale.R.val_zero]
 linarith
theorem panel_charge [SQ.Passage] (k:SQ.Setup z) (m:s.Good k.f)
  (stable:z.Stable s k.Ω U):
  (AlmostLE (k.f.v) (-(s.mu*s.nu)) ((k.body s 0).d U)):=by
 have u:=Slot.later35 m.1 k.fu37
 have l:=z.panel_lower _ zero k u
 have r:=k.base_upper u z.u.mod_zero U
 rw [max_self,zero_mul,add_zero] at r
 have a:=B35.weaken k.fu37 l
 have b:=B35.bounded ((Slot.mu35 m.1).mul (Slot.nu35 m.1)).neg
  (k.modTax35 m.1) a (B35.weaken k.fu37 r)
 exact B35.seq a (B35.right le_rfl (k.body_strong m k.f.mod_zero stable b))
end Square.Station
variable [SQ.Passage] [PlaceAPI]
namespace VF.Region
variable {z:Archive} {a:Flank} (r:Region z a)
variable [z.main.C.FullStock] (k:r.slot.Good z.main.u) (F:z.craft k)
theorem panel_free (h:z.Afloat k F):
  (AlmostEq (z.main.G.res brisk.v) (r.expense (z.armada _ F)) (0)):=by
 refine AlmostLE.antisymm ?_ (r.expense_nonneg _)
 unfold expense body
 have h0:=z.main.panel_charge _ (z.dues _ _ h) z.vf r.slot_f
  (z.steady _ _ h (z.vf.gaps_Ω.2.2.2.2.le.trans z.main.gaps_d.1.le))
 have bp:0<r.base.val:=by
  have u:=Scale.R.val_lt.mpr r.base_pos
  rwa [Scale.R.val_zero] at u
 have t:=B36.scale h0 (inv_pos.mpr bp).le (r.base_pin.2.1.mono (pin_f z))
 have k:=B35.weaken (brisk_pin.le.trans (pin_f z)) t
 have n:brisk.Tiny (r.base.val⁻¹*(r.slot.mu*r.slot.nu)):=by
  intro c
  have j:=c.mul (Grow.refl r.base.val)
  rw [one_mul,mul_comm r.base.val⁻¹,mul_assoc,inv_mul_cancel₀ bp.ne',mul_one] at j
  exact r.geometry.2.1 (Grow.trans r.base_pin.2.2.1.weaken j)
 apply (C38.pass (brisk_G z)).mpr
 rw [div_eq_mul_inv,Scale.R.val_mul,Scale.R.val_zero]
 have e:(r.base⁻¹).val=r.base.val⁻¹:=by
  apply eq_inv_of_mul_eq_one_left
  rw [←Scale.R.val_mul,inv_mul_cancel₀ r.base_pos.ne',Scale.R.val_one]
 rw [e,mul_comm]
 have w:=B35.left (le_refl brisk) (show PE94 brisk.v (r.base.val⁻¹*(r.slot.mu*r.slot.nu)) 0 by
  rw [PE94,sub_zero];exact n)
 refine B35.seq (B35.move k ?_) w
 rw [Scale.R.val_neg,mul_neg,mul_neg]
 exact le_of_eq (by ring)
end VF.Region
end OAI.NumberTheory.RankCircuits
end
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Low
open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.NSA OAI.NumberTheory.RankCircuits.Growth
open OAI.NumberTheory.RankCircuits.HX
open Obj Cable
namespace Lamp
variable {b:Booth} {ℓ:Lamp b} {a c:b.W}
variable {U:ℓ.H.Zone (core a)} {u:ℓ.L.Zone a}
variable {V:ℓ.H.Zone (core c)} {v:ℓ.L.Zone c}
variable {X:Band ℓ.H (core a)} {x:Band ℓ.L a}
variable {Y:Band ℓ.H (core c)} {y:Band ℓ.L c}
namespace Lit
variable (i:ℓ.Lit X x) {p q:ℓ.Ray a}
include i
theorem admits (hp:(((ℓ.film X).num).contains (p))):(((ℓ.ambient a).num).contains (p)):=
 admitted i.n.has (by rwa [← num])
theorem lands (hp:(((ℓ.film X).num).contains (p))):((x.obj.num).contains (ℓ.light p)):=
 i.n.light_mem (by rwa [← num])
theorem lift {t:ℓ.L.Pin ⊤ a} (ht:((x.obj.num).contains (t))):
  ∃ p,(((ℓ.film X).num).contains (p))∧ℓ.light p=t:=by
 rw [num]; exact i.n.lift ht
theorem aligned (hp:(((ℓ.film X).num).contains (p))) (hq:(((ℓ.film X).num).contains (q))):
  x.obj.view _ (i.lands hp)=x.obj.view _ (i.lands hq) ↔
   (ℓ.film X).view p hp=(ℓ.film X).view q hq:=by
 rw [view_eq,view_eq,light_sub (i.admits hp) (i.admits hq)]
 exact i.d.react (Zone.sub_mem _ (i.admits hp) (i.admits hq))
theorem existence:
  ∃ e:(ℓ.film X).El b.tune.obs ≃+ x.obj.El ⊤,
   ∀ p hp,e ((ℓ.film X).view p hp)=x.obj.view _ (i.lands hp):=by
 have h (z:(ℓ.film X).El b.tune.obs):
   ∃ y,∀ p hp,z=(ℓ.film X).view p hp→y=x.obj.view _ (i.lands hp):=by
  induction z using El.ind with | view p hp=>
  exact ⟨_,fun q hq=>(i.aligned hp hq).mpr⟩
 choose g hg using h
 have k (p hp):g ((ℓ.film X).view p hp)=x.obj.view _ (i.lands hp):=hg _ _ _ rfl
 have inj:Function.Injective g:=by
  intro y z
  induction y using El.ind
  induction z using El.ind
  rw [k,k]; exact (i.aligned ..).mp
 have sur:Function.Surjective g:=by
  intro y
  induction y using El.ind with | view t ht=>
  obtain ⟨p,hp,rfl⟩:=i.lift ht
  exact ⟨_,k p hp⟩
 have add (y z):g (y+z)=g y+g z:=by
  induction y using El.ind with | view p hp=>
  induction z using El.ind with | view q hq=>
  rw [k,k,add_view,add_view,k,view_eq,light_add (i.admits hp) (i.admits hq),sub_self]
  exact Zone.zero_mem _
 exact ⟨⟨Equiv.ofBijective g ⟨inj,sur⟩,add⟩,k⟩
def equiv:(ℓ.film X).El b.tune.obs ≃+ x.obj.El ⊤:=(existence i).choose
theorem equiv_view (hp):
  i.equiv ((ℓ.film X).view p hp)=x.obj.view _ (i.lands hp):=
 (existence i).choose_spec p hp
theorem accord (W:X.obj.Sub) (w:x.obj.Sub):
   (∀ z,((b.tune.cell W).contains (z))↔((w).contains (i.equiv z)))↔ℓ.Hit W.zone w.zone:=by
 rw [forall_view]
 refine Iff.trans (b:=∀ p:ℓ.Ray a,(((ℓ.film X).num).contains (p)) →
   (((ℓ.rays W.zone).contains (p))↔((w.zone).contains (ℓ.light p)))) ?_ ?_
 · apply forall_congr'; intro p
   apply forall_congr'; intro hp
   rw [i.equiv_view hp,Sub.view_mem,Sub.view_mem,cell]
 constructor
 · intro k
   refine ⟨i.has W,Screens.of_mem (fun t=>?_)⟩
   constructor
   · intro ht
     obtain ⟨p,hp,rfl⟩:=i.lift (w.hi ht)
     exact (reflect (i.has W) (i.admits hp)).mpr ((k p hp).mpr ht)
   · intro ht
     obtain ⟨p,hp,rfl⟩:=lift_member (i.has W) ht
     exact (k p (by rw [num]; exact rays_mono W.hi hp)).mp hp
 · exact fun e p hp=>(e.react (i.admits hp)).symm
def gate:Portal b.tune X.obj x.obj where
 view:=i.equiv
 mass W w k:=by
  have h:=((accord i W w).mp k).span.sub i.d.span
  rw [sub_sub_sub_cancel_right] at h
  exact h
theorem test {W:X.obj.Sub} {w:x.obj.Sub}:
  i.gate.Matches W w↔ℓ.Hit W.zone w.zone:=
 accord i W w
theorem view (hp):
  i.gate.view ((ℓ.film X).view p hp)=x.obj.view _ (i.lands hp):=
 equiv_view i hp
end Lit
end Lamp
end OAI.NumberTheory.EllipticRank.Low
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Archive
open Square Igneous NSA Growth HX
open MW ScaleSeq Arena
open scoped Square.CastFees
variable (z:Archive) [z.main.C.FullStock] [PlaceAPI] [SQ.Passage]
theorem panel_clearHarp (F:z.craft z.mastHigh) (h:z.Afloat z.mastHigh F):
  z.ClearHarp (z.Z.flashFlag (z.armada _ F)):=by
 apply z.clearHarp_of_invoice (z.Z.projects_flashFlag _)
 let a:=z.harpFloor.k.body z.harpFloor.s 0
 have l:Legal (fun U=>a.d U):=legal_fun fun _ _ u=>
  ((((Curve.Bundle.legal_d.app (legal_all _)).app a.legal_hot).app (legal_all a)).map u).app (legal_all _).plot
 rw [Stage.invoice,HX.Obj.Sub.indicator_lift _ _ l]
 simp only [Square.Curve.Bundle.d_bot,sub_zero,z.harpFloor.mult_def]
 have b:=z.main.panel_charge _ (z.dues _ _ h) z.harpFloor.k z.harpFloor.good
  (z.steady _ _ h (z.harpFloor.k.gaps_Ω.2.2.2.2.le.trans z.main.gaps_d.1.le))
 let d:=(z.harpFloor.k.body z.harpFloor.s 0).d (z.armada _ F)
 change (AlmostLE (z.vf.f.v) (-(hiSlot.mu*hiSlot.nu)) (d.val)) at b
 change (AlmostLE (_) ((-(z.main.G.res (1/hiSlot.nu)*d)).val) (0))
 have m:z.vf.f.Mod (1/hiSlot.nu):=by
  rw [one_div];exact Slot.miNu37 z.harpFloor.good
 have h0:=z.vf.fu37.trans z.main.ug35
 have y:=B35.resMod h0 m
 have q:=B36.scale b (B36.pos (m.mono h0) (one_div_nonneg.mpr hiSlot.nu_pos.le)) y
 have u:=Slot.mu35 z.harpFloor.good.1
 have j:=Slot.nu35 z.harpFloor.good.1
 have l:0<hiSlot.t:=hiSlot.t_pos
 have t:hiSlot.t≤ 1:=by
  have n:hiSlot.t^2≤ 1:=by
   rw [hiSlot_eq.2.2,wickRatio,Z37.ss (inv_pos.mpr (Q_pos _)).le]
   exact inv_le_one_of_one_le₀ (VF.N36.one _)
  nlinarith
 have v:topS.Tiny hiSlot.mu:=Grow.trans_much (K36.rise hiSlot.mu_pos.le
  (mul_le_of_le_one_left hiSlot.ell_pos.le t)) z.harpFloor.thin.1
 have w:=Scale.Tiny.mul_mod (Scale.Tiny.mono (Scale.res_approx (m.mono h0)) h0) (u.mul j)
 rw [sub_mul,show 1/hiSlot.nu*(hiSlot.mu*hiSlot.nu)=hiSlot.mu by
  field_simp [hiSlot.nu_pos.ne']] at w
 have g:=z.harpFloor.gaps.2.le
 have a:=v.sub (w.mono g)
 rw [sub_sub_cancel] at a
 rw [Scale.R.val_neg,Scale.R.val_mul]
 refine B35.combine (B35.weaken g q) (B35.bound a (sub_zero _).le) ?_
 apply le_of_eq
 ring
local instance (a:Archive) [a.main.C.FullStock]:a.Paver:=avenue a
theorem clear_raw:z.RawBaking z.ClearHarp:=by
 intro u b h e
 let F:z.craft z.mastHigh:=z.avenueFerry u b
 change z.ClearHarp (z.Z.flashFlag (z.canal _ F))
 rw [z.canal_eq _ F e]
 exact z.panel_clearHarp F h
end OAI.NumberTheory.RankCircuits.Archive
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square
open NSA Growth HX
open ScaleSeq
variable (z:Plates true) [Rooted z]
def roll:Rolling z where
 printing:=Span.printing
 pages b:=show Pages b.paper from ⟨⟩
 total:=Span.total
 grid:=Span.grid
 strut _ _ _:=rfl
theorem roll_sound:(roll z).Sound where
 bounded h:=Span.bounded _ _ h
 cuts h:=Span.cuts _ _ h
 price _ m:=Span.sale _ m
theorem roll_soundScan:(roll z).SoundScan:=by
 intro b
 obtain ⟨c,d,e,i⟩:=b.fill
 refine ⟨c,d,e,?_⟩
 intro s hs _ p hp I _ t A lt la h f _
 exact (add_le_add (add_le_add (b.current hs hp lt la h f) (c.current hs hp lt la h f))
  (d.current hs hp lt la h f)).trans (i _)
end OAI.NumberTheory.RankCircuits.Square
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Collision
open NSA HX HX.Obj Growth
namespace Compass
open Square Igneous Freeze VF ScaleSeq Por Assembly Window SQ Eng
variable [PlaceAPI]
variable {z:Archive} {F:Cab z} {ξ ε:(fixed Real)} (R:Compass F ξ ε)
omit [PlaceAPI] in
private lemma scale_sum {G:Scale} {J:NSA.Obj.{0}} [G.Small J] (a b:G.R)
  (f g:J→G.R) (hf:Legal f) (hg:Legal g) (e:∀ x,a*f x=b*g x):
  a*Scale.sum f=b*Scale.sum g:=by
 rw [← Scale.sum_mul a hf,← Scale.sum_mul b hg,funext e]
variable {I E:Type} (L:Layout I E) (leg:L.Legal (airspace z))
 (j:L.d.Run) (χ:Color) (e:E)
include R in
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 700000 in
lemma dues (i k:I × Bool):
  z.main.G.res ((L.board z j ε).α i*(L.board z j ε).α k) =
   z.main.G.ofReal (L.d.tag j) ^ 2 *
    (z.main.G.ofReal (L.slot i).α/z.main.G.res ε) *
    (z.main.G.ofReal (L.slot k).α/z.main.G.res ε):=by
 simp only [Layout.board_α,Recipe.alpha_some,std_mul]
 have m:z.main.G.Mod ε:=R.tangent.2.1.grow.weaken
 have v:z.main.G.Mod ε⁻¹:=R.tangent.2.2.mono ((QS_strictMono.monotone (by decide:10000≤ 1000000)).trans (gS_G z))
 have c:=C38.nz v R.tangent.1
 have t:=z.main.G.mod_std (L.d.tag j)
 have u:=t.mul (z.main.G.mod_std (L.slot i).α)
 have w:=t.mul (z.main.G.mod_std (L.slot k).α)
 have a:z.main.G.Mod (std (L.d.tag j)*std (L.slot i).α/ε):=by
  rw [div_eq_mul_inv]; exact u.mul v
 have b:z.main.G.Mod (std (L.d.tag j)*std (L.slot k).α/ε):=by
  rw [div_eq_mul_inv]; exact w.mul v
 rw [Scale.res_mul a b,Scale.res_div u m c,Scale.res_div w m c,
  Scale.res_mul t (z.main.G.mod_std (L.slot i).α),
  Scale.res_mul t (z.main.G.mod_std (L.slot k).α)]
 simp only [Scale.res_std]
 ring
variable [z.main.G.Small R.dial.Arc]
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 1050000 in
lemma take_eq:
   (R.trip L leg j e).reward (L.center F j ε) (L.ideals F j ε χ)/z.main.G.res ε ^ 2 =
   z.main.G.ofReal (L.d.tag j) ^ 2 *
    Scale.sum (fun x=>z.main.G.res (L.chart R.dial e).mesh.ℓ *
     R.postFee (L.chart R.dial e) L.d j χ x):=by
 rw [Board.Edge.reward,R.dues L j,
   mul_div_right_comm]
 have:=(R.trip L leg j e).small_G
 refine scale_sum _ _ _ _ ?_ ?_ ?_
 · refine legal_fun fun _ _ h=>?_
   let T:=R.trip L leg j e
   exact (Scale.legal_mul.map (HX.Obj.legal_dim.map (T.legal_node.map h))).app
    ((T.legal_rate _ _).map h)
 · refine legal_fun fun I _ h=>?_
   exact (Scale.legal_mul.map (legal_auto _ I)).app
    ((R.legal_postFee (L.chart R.dial e) L.d j χ).map h)
 let T:=R.trip L leg j e
 let C:=L.chart R.dial e
 intro x
 unfold postFee cents
 let v:=T.rate (L.center F j ε) (L.ideals F j ε χ) x
 let w:=z.main.G.res C.mesh.ℓ
 let a:=z.main.G.ofReal C.q.α/z.main.G.res ε
 let b:=z.main.G.ofReal C.r.α/z.main.G.res ε
 let s:=z.main.G.ofReal (L.d.tag j) ^ 2
 let t:=z.main.G.res ε ^ 2
 let n:=(T.node x).dim
 change s*a*b/t*(n*v)=s*(w*(a*b*n/w*(v/t)))
 have h:w ≠ 0:=by
   have v:z.main.G.Mod ξ⁻¹:=R.arc.2.2.mono ((QS_strictMono.monotone (by decide:10000≤ 1000000)).trans (gS_G z))
   have t:=Grow.mul v (Grow.refl (g:=z.main.G.v) ξ)
   rw [inv_mul_cancel₀ R.arc.1.ne',one_mul] at t
   have m:z.main.G.Mod C.mesh.ℓ:=((R.arc_width C).2.1.trans R.arc.2.1.grow).weaken
   have u:=t.trans (R.arc_width C).2.2.weaken
   have f:=((Foam.Matches.one z.main.G).iff_grow (Foam.Matches.of_res _ _ m)
    (Foam.Matches.of_res _ _ (Scale.le_def.mp (le_refl z.main.G))) (fun k=>k u)).mpr u
   intro e
   rw [show z.main.G.res C.mesh.ℓ=0 from e] at f
   exact one_ne_zero (Grow.eq_zero f)
 linear_combination -(s*a*b*n*(v/t))*mul_inv_cancel₀ h
omit [PlaceAPI] in
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 1050000 in
private lemma tag_sq_transfer {G:Scale} {x:ℝ} {y:G.R} (h:AlmostLE (2) (G.ofReal x) (y)) (s:ℝ):
  AlmostLE (2) (G.ofReal (s^2*x)) ((G.ofReal s)^2*y):=by
 rw [St.cast_mul,St.cast_pow]
 exact AlmostLE.mul_left_nonneg h (sq_nonneg _) ((HasSt.of_up (K:=G.R) s).pow 2).bdd
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 600000 in
lemma take_bound (tk:R.Ticketed (L.chart R.dial e) L.d j χ (leg.edges e).1):
  AlmostLE (2) (z.main.G.ofReal (L.d.load j ^ 2 *
   (L.slot (L.step e).low).reward (L.slot (L.step e).high) L.d R.tracks χ (L.step e).q)) (
    (R.trip L leg j e).reward (L.center F j ε) (L.ideals F j ε χ) /
     z.main.G.res ε ^ 2):=by
 rw [R.take_eq,Recipe.load,div_pow,div_mul_eq_mul_div,mul_div_assoc]
 exact tag_sq_transfer (tk.harvest R _ _ _ _ _) _
omit [PlaceAPI] [z.main.G.Small R.dial.Arc] in
private lemma cast_sum_transfer {G:Scale} {f:E→ℝ} {g:E→G.R}
  (h:∀ e,AlmostLE (2) (G.ofReal (f e)) (g e)) (s:Finset E):
  AlmostLE (2) (G.ofReal (∑ e ∈ s,f e)) (∑ e ∈ s,g e):=by
 classical
 induction s using Finset.induction_on with
 | empty=>
  rw [Finset.sum_empty,Finset.sum_empty,St.cast_zero]; exact AlmostLE.refl _
 | @insert a s ha ih=>
  rw [Finset.sum_insert ha,Finset.sum_insert ha,St.cast_add]
  exact AlmostLE.add (h a) ih
omit [z.main.G.Small R.dial.Arc] in
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 1050000 in
lemma takes [Fintype E]
  (tk:∀ e,R.Ticketed (L.chart R.dial e) L.d j χ (leg.edges e).1):
  AlmostLE (2) (std (L.d.load j ^ 2*L.reward R.tracks χ)) (
     ((R.trips L leg j).reward (L.center F j ε) (L.ideals F j ε χ)).val/ε ^ 2):=by
 suffices AlmostLE (2) (z.main.G.ofReal (L.d.load j ^ 2*L.reward R.tracks χ)) (
     (R.trips L leg j).reward (L.center F j ε) (L.ideals F j ε χ) /
    z.main.G.res ε ^ 2) by
  have m:z.main.G.Mod ε:=R.tangent.2.1.grow.weaken
  have i:z.main.G.Mod ε⁻¹:=R.tangent.2.2.mono ((QS_strictMono.monotone (by decide:10000≤ 1000000)).trans (gS_G z))
  have v:z.main.G.Mod (ε^2)⁻¹:=by rw [← inv_pow];exact i.pow 2
  rw [← Scale.res_val ((R.trips L leg j).reward _ _),← Scale.res_pow m,
    ← Scale.res_div (Scale.R.mod _) (m.pow 2) (C38.nz v (pow_pos R.tangent.1 2))] at this
  exact ((Foam.Matches.ofReal _ _).iff_ale (Foam.Matches.of_res _ _ (by
   rw [div_eq_mul_inv]; exact Scale.Mod.mul (Scale.R.mod _) v)) (Foam.Matches.ofNat _ 2)).mp this
 have:z.main.G.Small R.dial.Arc:=R.dial_small ((QS_strictMono.monotone (by decide:10000≤ 1000000)).trans (gS_G z))
 rw [Layout.reward,Finset.mul_sum,Board.Routes.reward,Finset.sum_div]
 exact cast_sum_transfer (fun e=>R.take_bound L leg j χ e (tk e)) _
end Compass
end OAI.NumberTheory.RankCircuits.Collision
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits
open NSA Growth ScaleSeq Square Igneous Freeze HX HX.Obj VF Assembly Pas
namespace Assembly.Cab
variable [PlaceAPI]
variable {z:Archive}
open Shore
variable {F:Cab z} {s:Slot} {p:HPrime} {q r:HParam}
variable {e:(fixed Nat)}
set_option synthInstance.maxSize 2048 in
structure Sonar (F:Cab z) (s:Slot) (p:HPrime) (e:(fixed Nat)) (q:HParam):Prop
  extends F.Radar s p q where
 post:Hold z s p e
 inside_le:e≤ inside.deep
namespace Sonar
variable (h:F.Sonar s p e q)
include h
abbrev ear:=h.post.deck
lemma skid:Skid ((z.main.G).res (Q 1600)) h.ear.helm (h.ear.gun F.torch) ((z.main.engrave s p e) (F.lamp s q)):=
 h.post.skid F h.ns
lemma stable:Station.SheetStable pin (F.lamp s q):=
 F.lamp_stable (Slot.good37 h.good (gS_brisk.le.trans brisk_pin.le)) h.ns
lemma stable_smul {f:(z.main.X s).Aut} (hf:Neat f):
  Station.SheetStable pin (f • F.lamp s q):=
 h.stable.move (z.main.live (Slot.later35 h.good.1 (gS_brisk.le.trans
  (brisk_pin.le.trans ((pin_f z).trans (f_u z))))))
  (((pin_f z).trans (f_u z)).trans z.main.gaps_d.1.le) hf
variable {X Z:(z.main.X s).Flag}
lemma inward (hx:Station.SheetStable pin X) (hz:Station.SheetStable pin Z):
  AlmostLE (2) (((z.main.engrave s p e) X).nd ((z.main.engrave s p e) Z)) (((z.main.engrave s p inside.deep) X).nd ((z.main.engrave s p inside.deep) Z)):=by
 have d:=(h.hold .inside).vaulted
 have k:=h.post.vaulted
 have i:=(k.toward hx hz d h.inside_le).nd (k.toward hz hx d h.inside_le)
 rw [show (1:z.main.G.R).sqrt=1 from by
  obtain ⟨a,b⟩:=(1:z.main.G.R).sqrt_props
  rw [max_eq_left zero_le_one] at b
  nlinarith,one_mul] at i
 exact fun t=>i (Grow.weaken t)
variable {k:(fixed Int)}
lemma echo_vault (g:F.Sonar s p e r) {a b:Param} (hq:Near q a) (hr:Near r b)
  {x:ℝ} (div:(p.nat:(fixed Int)) ∣ k) (hk:HasSt (phase s.a k) x):
  AlmostLE (2) (((z.main.engrave s p e) (F.torch.gun s (iconst _ k) • F.lamp s q)).nd ((z.main.engrave s p e) (F.lamp s r))) (
    (z.main.G).ofReal (echo z a b x)):=
 AlmostLE.trans (h.inward (h.stable_smul (Neat.gun ..)) g.stable)
  (h.echo_return g.toRadar hq hr div hk)
private lemma raw94 {x:Hy ℝ} (n:Much 2 x (shearBase*hsqrt s.a)):Grow pasFuel x shearBase:=by
 refine Grow.trans (Much.grow n).weaken ?_
 rw [mul_comm]
 exact times94 (sub94 (by decide:10000004≤ 25000000) (cm94 h.good.1.1.root24)) (Grow.refl _)
lemma quiet (d:(p.nat:(fixed Int)) ∣ k) (n:Much (2) ((k:(fixed Real))) ((shearBase*hsqrt s.a))):
  Mist 2 ((h.ear.gun F.torch) (iconst _ k) • ((z.main.engrave s p e) (F.lamp s q))) ((z.main.engrave s p e) (F.lamp s q)):=by
 have m:=h.raw94 n
 have i:HasSt (phase s.a k) 0:=by
  change Much 2 (phase s.a k-0) 1
  rw [sub_zero,phase,div_div]
  intro g
  have w:=g.mul (Grow.refl (shearBase*hsqrt s.a))
  rw [one_mul,div_mul_cancel₀ _ (mul_pos K.s (root94 s.a_pos)).ne'] at w
  exact n w
 obtain ⟨a,u⟩:=h.ns
 have v:=h.echo_vault h u u d i
 rw [echo_zero,(Caravan.gun F.torch (.const m)).engrave h.post.landing] at v
 rw [show z.main.G.ofReal 0=0 by apply Scale.R.val_eq.mp;rw [Scale.val_ofReal,std_zero,Scale.R.val_zero]] at v
 exact Grow.trans_much (Grow.of_abs_le (by
  rw [sub_zero,max_eq_left (HX.Obj.Flag.nd_nonneg ..)])) v
lemma quiet_many {k:Steps z} (d:∀ i,(p.nat:(fixed Int)) ∣ k i)
  (n:∀ i,Much (2) ((k i:(fixed Real))) ((shearBase*hsqrt s.a))):
  Mist 2 ((h.ear.gun F.torch) k • ((z.main.engrave s p e) (F.lamp s q))) ((z.main.engrave s p e) (F.lamp s q)):=by
 have s:=h.skid
 have m:LoadsRaw k:=fun i=>h.raw94 (n i)
 exact (s.ramp.smul (s.tuned.route m)).mist s.ramp (Grow.weaken B35.twice) fun i=>
  h.quiet (d i) (n i)
end Sonar
end Assembly.Cab
end OAI.NumberTheory.RankCircuits
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Ballet
open NSA ScaleSeq Growth HX Square Assembly Pas Sticky St
open Prism (lane)
variable {G:Scale} {κC:HX.Sig G} {C:HX G κC} {κH:HX.Sig G} {H:HX G κH} {t:Roof G} {w:Curve C H t}
 {V:C.Obj} {V' : HPrime→H.Obj} {a:w.Bundle V V'}
variable {d:Recipe} {q:Strip} {ε:(fixed Real)}
variable {p:Play d q ε V} {z:G.R} {m K:ℝ}
open Velo
set_option synthInstance.maxSize 2048 in
structure Step (f:Focus V.unitView) (L:V.Flag→V.Flag) where
 act:f.Tang→f.Tang
 seen {X x}:x.Seen X.unitPt→(act x).Seen (L X).unitPt
 mono:Monotone act
 trace (x y):tr (act x) - tr (act y)=tr x - tr y
namespace Step
variable {f:Focus V.unitView} {L M:V.Flag→V.Flag}
def add {X:V.Flag} {r} (j:Jog X 0 r):Step f (fun Y=>Y+X) where
 act:=f.push _ j.zero_ui
 seen h:=by rw [HX.Obj.Flag.unitPt_add]; exact h.push _
 mono:=(f.push_ok _).mono
 trace:=by intros; rw [Focus.tr_push,Focus.tr_push,add_sub_add_right_eq_sub]
def thenDo (s:Step f L) (t:Step f M):Step f (fun X=>M (L X)) where
 act x:=t.act (s.act x)
 seen h:=t.seen (s.seen h)
 mono:=t.mono.comp s.mono
 trace:=by intros; rw [t.trace,s.trace]
lemma tr_seg (x y:f.Tang):tr (seg x y (1/2))=(tr x+tr y)/2:=by
 apply (x.rep.seg y.rep (1/2)).tr.unique
 rw [cast_div,cast_one,cast_ofNat,Arena.Pt.tr_seg _ _ (by norm_num) (by norm_num)]
 refine ((x.rep.tr.add y.rep.tr).div (HasSt.ofNat 2) (by norm_num)).of_approx ?_
 ring_nf
 exact AlmostEq.refl _
def mid (s:Step f L) (t:Step f M):
  Step f (fun X=>(L X).seg (M X) (std (1/2:ℝ))) where
 act x:=seg (s.act x) (t.act x) (1/2)
 seen h:=by rw [unit_seg]; exact (s.seen h).seg (t.seen h) _
 mono _ _ h:=seg_mono half (s.mono h) (t.mono h)
 trace x y:=by rw [tr_seg,tr_seg]; linarith [s.trace x y,t.trace x y]
end Step
namespace Fit
variable (hp:Fit p z K)
lemma tick (r:d.Run) {W} (gw:p.Gate (nr r) W) {t h} (tn:0≤ t) (hn:0 < h):
  ∃ T:Tick (rhythm q r) (hp.screen (nr r)) t h,
   ∀ X x,x.Seen X.unitPt→(T.step x).Seen (p.tick r W t h X).unitPt:=by
 have lo:=mul_nonneg (q.δ_pos d).le hn.le
 let kick (s:ℝ):Step (hp.stage (nr r)) (p.kick (nr r) W s t h):=
  (Step.add ((hp.shake_jog (nr r) s).scale₀ lo)).thenDo
   (Step.add (p.dip_jog (nr r) s t h)) |>.thenDo
   (Step.add (gw.jog.scale₀ lo)) |>.thenDo
   (Step.add (p.dip_jog (nr r) (-s) t h))
 let step:Step (hp.stage (nr r)) (p.tick r W t h):=(kick 1).mid (kick (-1))
 refine ⟨{
  kick:=fun s=>(kick s).act
  hit:=?_
  step:=step.act
  average:=fun _=>rfl
  mono:=step.mono
  trace:=step.trace
 },fun _ _=>step.seen⟩
 intro s _ A k x read D sort
 have rn:=(rhythm q r).ramp_nn tn
 obtain ⟨y,ry,sy⟩:=hp.sees_strand (nr r) k A rn
 rw [(hp.screen (nr r)).unique read ry]
 have hit:=hp.kick_hit p.live_y gw k sort hn.le rn
 obtain ⟨w,rw',sw⟩:=hp.sees_strand (nr r) k (A.kick s t h D)
  ((rhythm q r).ramp_nn (add_nonneg tn hn.le))
 rw [Round.ramp_add] at sw
 rw [(((kick s).seen sy).eq sw).mpr hit.tiny]
 exact rw'
private theorem distance94 {u:G.R} {e:ℝ} (ep:0<e) (d:Capped (u^2) (e^2)):Capped u e:=by
 rw [Capped,EmbedStd.pow] at d
 let b:G.R:=EmbedStd.up e
 have p:0<b:=EmbedStd.mono ep
 have r:0<2*b:=mul_pos zero_lt_two p
 have t:HasSt (2*b) (2*e):=(HasSt.ofNat 2).mul (HasSt.of_up e)
 have h:=AlmostLE.mul_right_nonneg (AlmostLE.add d (AlmostLE.refl (g:=2) (b^2)))
  (inv_nonneg.mpr r.le) (t.inv (by positivity)).bdd
 have m:(b^2+b^2)*(2*b)⁻¹=b:=by field_simp;ring
 rw [m] at h
 refine AlmostLE.trans (AlmostLE.of_le ?_) h
 rw [←div_eq_mul_inv,le_div_iff₀ r]
 nlinarith only [sq_nonneg (u-b)]
include hp
lemma drive:p.Run K p.save where
 zero:=hp.save_zero
 approx:=hp.save_span
 approach r W gw reach start idle step e ep:=by
  let R (t) (x:(hp.stage (nr r)).Tang):=∃ X,reach t X∧x.Seen X.unitPt
  have M:Machine (rhythm q r) (hp.screen (nr r)) R:=by
   constructor
   · obtain ⟨x,rx,sx⟩:=hp.opening r
     obtain ⟨X,ok,sp⟩:=start
     exact ⟨x,⟨X,ok,sx.of_tiny sp.tiny⟩,rx⟩
   · rintro t u _ le _ x ⟨X,ok,sx⟩
     exact ⟨X,idle t u le X ok,sx⟩
   · intro t h tn hn le
     obtain ⟨T,seen⟩:=hp.tick r gw tn hn
     refine ⟨T,?_⟩
     rintro x ⟨X,ok,sx⟩
     exact ⟨_,step t h tn hn le X ok,seen X x sx⟩
  obtain ⟨y,ry,sy⟩:=hp.ending r
  obtain ⟨x,⟨X,ok,sx⟩,close⟩:=M.drive ry (e^2) (by positivity)
  refine ⟨X,ok,?_⟩
  exact distance94 ep ((Capped.st (sx.D sy)).mono close.le)
end Fit
theorem performance:Theorem:=
 of_run (fun hp=>⟨_,hp.drive⟩)
end OAI.NumberTheory.RankCircuits.Ballet
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits
open NSA Growth Igneous Square HX
open VF Tunnel HX.Obj ScaleSeq
set_option maxHeartbeats 600000 in
private theorem origin {G g:Scale} {κ κ' : Sig G} {C:HX G κ} {D:HX G κ'} {V:C.View g} {W:D.View g}
   {b:Bar V W} (k:b.Good) (u:V.carrier.Sub)
   (e:(AlmostEq (G.res g.v) (b.fee u) (0))):
   (b.track k).Link (V.flashFlag u) (W.flashFlag (b.send u)):=by
 refine ⟨_,V.projects_flashFlag u,?_,?_⟩
 · have t:b.send.map u.flag=(b.send u).flag:=by
     apply HX.Obj.Flag.ext;intro a;rw [CutMap.cut_map,Sub.cut_flag,Sub.cut_flag]
     split_ifs <;> first | rfl | exact b.send.bot | exact b.send.top
   rw [t]; exact W.projects_flashFlag _
 · rw [Bar.charge,Sub.indicator_lift _ _ b.legal]
   have t:=AlmostEq.sub e k.bot
   rw [sub_zero] at t
   have s:=(C38.pass k.gap.le).mp (AlmostEq.le t)
   rw [Scale.R.val_zero] at s ⊢
   exact s
namespace Archive
local instance (a:Archive) [a.main.C.FullStock]:a.Paver:=avenue a
variable [PlaceAPI] [SQ.Passage] (z:Archive) [z.main.C.FullStock]
private theorem free {b} (r:Region z b) (a:r.slot.Good z.main.u)
  (F:z.craft a) (h:z.Afloat a F):
  (AlmostEq (z.main.G.res gS.v) (r.expense (z.armada _ F)) (0)):=by
 apply (C38.same (gS_G z)).mpr
 have e:=(C38.same (brisk_G z)).mp (r.panel_free a F h)
 exact Scale.Tiny.mono (G:=brisk) e gS_brisk.le
variable [Rails] {s:Slot} (l:Low s)
theorem visible_panel (H:z.craft z.mastHigh) (h:z.Afloat z.mastHigh H):
  z.Visible l (z.Zg.flashFlag (z.armada _ H)):=by
 obtain ⟨F,f,e⟩:=z.shared_pool H h l
 have a:(z.express l).Link (z.into (z.Zg.flashFlag (z.armada _ H)))
   ((z.Pool s).flashFlag (z.main.poolHigh s hiSlot (z.armada _ H))):=
  origin (Rails.good (z.hReg l)) _ (z.free (z.hReg l) z.mastHigh H h)
 unfold Visible ferry
 rw [(((z.express l).link_iff ..).mp a).2]
 refine ⟨a,?_⟩
 rw [← e]
 exact ⟨_,origin (Rails.good (z.lReg l)) _ (z.free (z.lReg l) (z.mastLow l) F f)⟩
theorem visible_raw:z.RawBaking (fun x=>z.Visible l (z.Zdrop x)):=by
 intro u b h e
 let F:z.craft z.mastHigh:=z.avenueFerry u b
 change z.Visible l (z.Zdrop (z.Z.flashFlag (z.canal _ F)))
 have j U:z.Zdrop (z.Z.flashFlag U)=z.Zg.flashFlag U:=
  z.Zg.drop_project _ (Sub.flag_fits ..)
 rw [j,z.canal_eq _ F e]
 exact z.visible_panel l F h
end Archive
end OAI.NumberTheory.RankCircuits
end
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Low
open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.NSA OAI.NumberTheory.RankCircuits.Growth
open OAI.NumberTheory.RankCircuits.HX
open Obj Cable
theorem Portal.viewExt739 {G L:Scale} {kx:Sig G} {ky:Sig L}
  {C:HX G kx} {D:HX L ky} {X:C.Obj} {x:D.Obj} {t:Tune G L}
  {a b:Portal t X x} (h:a.view=b.view):a=b:=by
 cases a
 cases b
 cases h
 rfl
namespace Lamp
variable {b:Booth} {ℓ:Lamp b} {a c:b.W}
variable {U:ℓ.H.Zone (core a)} {u:ℓ.L.Zone a}
variable {V:ℓ.H.Zone (core c)} {v:ℓ.L.Zone c}
variable {X:Band ℓ.H (core a)} {x:Band ℓ.L a}
variable {Y:Band ℓ.H (core c)} {y:Band ℓ.L c}
abbrev beam (ℓ:Lamp b) (f:b.reel.sig.Arr a c) (p:ℓ.Ray a):ℓ.Ray c:=
 ℓ.H.act (Knobs.block (fun _:b.J=>up f)) p
variable {f:b.reel.sig.Arr a c}
theorem shot_view (d:Descends X.obj Y.obj (up f)) (p:ℓ.Ray a)
  (hp:(((ℓ.film X).num).contains (p))):
  b.tune.shot d.hom ((ℓ.film X).view p hp) =
   (ℓ.film Y).view (ℓ.beam f p) ((Descends.block (fun _:b.J=>d) (by exact legal_fun fun _ _ _=>legal_auto _ _) (by exact legal_fun fun _ _ _=>legal_auto _ _) (by exact legal_fun fun _ _ _=>legal_auto _ _)).num hp):=by
 rw [Tune.shot,← Descends.hom_block (fun _:b.J=>d) (by exact legal_fun fun _ _ _=>legal_auto _ _) (by exact legal_fun fun _ _ _=>legal_auto _ _) (by exact legal_fun fun _ _ _=>legal_auto _ _)]
 exact Descends.hom_view ..
theorem light_beam (f:b.reel.sig.Arr a c) (p:ℓ.Ray a)
  (hp:(((ℓ.ambient a).num).contains (p))):
  ℓ.L.act f (ℓ.light p)=ℓ.light (ℓ.beam f p):=by
 have h:(((ℓ.ambient c).num).contains (ℓ.beam f p)):=(Descends.block (fun _=>ℓ.desc f) (by exact legal_fun fun _ _ _=>legal_auto _ _) (by exact legal_fun fun _ _ _=>legal_auto _ _) (by exact legal_fun fun _ _ _=>legal_auto _ _)).num hp
 rw [shines hp,shines h,← shot_view (ℓ.desc f) p hp,← Hom.comp_apply,
   ← ℓ.natural,Hom.comp_apply]
 try rfl
theorem Hit.carries (e:ℓ.Hit U u) (f:b.reel.sig.Arr a c) (g:ℓ.Hit V v)
  (k:U.image (up f)≤ V):u.image f≤ v:=by
 let X:Band ℓ.H (core a):=⟨U,U,le_rfl⟩
 let Y:Band ℓ.H (core c):=⟨V,V,le_rfl⟩
 have d:Descends X.obj Y.obj (up f):=⟨k,k⟩
 rw [Zone.image_le_iff]
 intro x hx
 obtain ⟨p,hp,rfl⟩:=e.lift hx
 rw [light_beam _ p (admitted e.has hp)]
 exact g.light_mem ((Descends.block (fun _=>d) (by exact legal_fun fun _ _ _=>legal_auto _ _) (by exact legal_fun fun _ _ _=>legal_auto _ _) (by exact legal_fun fun _ _ _=>legal_auto _ _)).den hp)
namespace Lit
variable (i:ℓ.Lit X x) (j:ℓ.Lit Y y)
set_option synthInstance.maxSize 2048 in
include i j in
theorem descend (d:Descends X.obj Y.obj (up f)):
   Descends x.obj y.obj f:=
 ⟨i.n.carries f j.n d.num_image,i.d.carries f j.d d.den_image⟩
theorem maps (f:b.reel.sig.Arr a c) (d:Descends X.obj Y.obj (up f)):
  i.gate.Maps j.gate d.hom (i.descend j d).hom:=by
 intro z
 induction z using El.ind with | view p hp=>
 rw [shot_view d p hp,j.view,i.view hp,Descends.hom_view,view_eq,
   light_beam f p (i.admits hp),sub_self]
 exact Zone.zero_mem _
theorem gate_prod:
   i.gate.prod j.gate=(i.prod j).gate:=by
 have fst:(i.prod j).gate.Maps i.gate (Hom.fst X.obj Y.obj) (Hom.fst x.obj y.obj):=
   (i.prod j).maps i (Knobs.fst a c) (Descends.fst X.obj Y.obj)
 have snd:(i.prod j).gate.Maps j.gate (Hom.snd X.obj Y.obj) (Hom.snd x.obj y.obj):=
   (i.prod j).maps j (Knobs.snd a c) (Descends.snd X.obj Y.obj)
 apply Portal.viewExt739
 apply AddEquiv.ext
 intro z
 apply El.ext
 · simpa using! ((i.gate.fst j.gate z).symm.trans (fst z))
 · simpa using! ((i.gate.snd j.gate z).symm.trans (snd z))
variable {W:X.obj.Sub} {w:x.obj.Sub} (e:i.gate.Matches W w)
include e
theorem sub:ℓ.Lit (X.sub W) (x.sub w):=
 ⟨i.test.mp e,i.d⟩
theorem quo:ℓ.Lit (X.quo W) (x.quo w):=
 ⟨i.n,i.test.mp e⟩
theorem gate_sub:(i.sub e).gate=e.obj:=by
 have h:(i.sub e).gate.Maps i.gate W.inc w.inc:=
  (i.sub e).maps i (Knobs.id a) W.desc_inc
 apply Portal.viewExt739
 apply AddEquiv.ext
 intro z
 exact w.inc_injective ((h z).symm.trans (e.inc z))
theorem gate_quo:(i.quo e).gate=e.quo:=by
 have h:i.gate.Maps (i.quo e).gate W.proj w.proj:=
  i.maps (i.quo e) (Knobs.id a) W.desc_proj
 apply Portal.viewExt739
 apply AddEquiv.ext
 intro z
 obtain ⟨_,rfl⟩:=b.tune.shot_epi W.proj_surjective z
 exact (h _).trans (e.proj _).symm
end Lit
end Lamp
end OAI.NumberTheory.EllipticRank.Low
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits
open NSA Growth ScaleSeq Square Igneous Freeze HX HX.Obj VF Assembly Pas
namespace Assembly.Cab
variable [PlaceAPI]
variable {z:Archive}
open Shore
variable {F:Cab z} {s:Slot} {p:HPrime} {q r:HParam}
variable {e:(fixed Nat)}
namespace Sonar
open Compression NSA.Pin35
private lemma cast94 (k:Hy ℤ) (u:Steps z) (i):((k • u) i:Hy ℝ)=k*(u i:Hy ℝ):=by
 rw [Arr.smul_apply,hintCast_mul]
private lemma mod94 {S:NSA.Obj.{0}} (p:HPrime) (v:Arr S (fixed ℤ)) (i:S):
   (0≤((fleck p v) i:Hy ℝ)∧((fleck p v) i:Hy ℝ)<p.num)∧
   (p.nat:Hy ℤ)∣v i-fleck p v i:=by
 refine (ask (ad (ad (ad (ad start S) v) p) i) _).use ?_
 rintro ⟨⟨⟨⟨_,S⟩,v⟩,p⟩,i⟩
 have b:0<(p.val:ℤ):=by exact_mod_cast p.prop.pos
 refine ⟨⟨?_,?_⟩,?_⟩
 · exact_mod_cast Int.emod_nonneg (v i) b.ne'
 · exact_mod_cast Int.emod_lt_of_pos (v i) b
 · change (p.val:ℤ) ∣ v i-v i % (p.val:ℤ)
   rw [Int.dvd_iff_emod_eq_zero,Int.sub_emod,Int.emod_emod,sub_self,Int.zero_emod]
private lemma fl94 {x:Hy ℝ} (hs:s.Good gS) (b:Grow pasFuel x 1):Much 2 x (shearBase*hsqrt s.a):=by
 intro g
 have t:=sub94 (by decide:10000004≤ 25000000) (iv94 s.a_pos (cm94 hs.1.2.1))
 have e:=bound94 ((g.weaken).trans b) t
 rw [mul_assoc,mul_inv_cancel₀ (root94 s.a_pos).ne',mul_one] at e
 exact (Q_expU_gap 25000000 5119).2 e
variable (h:F.Sonar s p e q)
lemma blend {u v:Steps z} (hu:LoadsRaw u) (hv:LoadsRaw v):
  Mist 2 ((h.ear.gun F.torch) u • (h.ear.gun F.torch) v • ((z.main.engrave s p e) (F.lamp s q))) ((h.ear.gun F.torch) (u+v) • ((z.main.engrave s p e) (F.lamp s q))):=by
 rw [← mul_smul]
 exact (h.skid.slip hu hv).mono (Grow.weaken B35.twice)
private lemma flake {u v:Steps z} (n:∀ i,Much (2) ((u i:(fixed Real))) ((shearBase*hsqrt s.a)))
  (d:∀ i,(p.nat:(fixed Int)) ∣ u i - v i):
  Mist 2 ((h.ear.gun F.torch) u • ((z.main.engrave s p e) (F.lamp s q))) ((h.ear.gun F.torch) (fleck p v) • ((z.main.engrave s p e) (F.lamp s q))):=by
 have f (i):Much (2) (((fleck p v) i:(fixed Real))) ((shearBase*hsqrt s.a)):=by
  have this:=(mod94 p v i).1
  exact fl94 h.good ((K36.rise this.1 this.2.le).trans
   (sub94 (by decide:10000004≤ 25000000) (pm94 h.packet)))
 have l:LoadsRaw (fleck p v):=fun i=>h.raw94 (f i)
 have a (i):Much (2) (((u - fleck p v) i:(fixed Real))) ((shearBase*hsqrt s.a)):=by
  rw [Arr.sub_apply,hintCast_sub,sub_eq_add_neg]
  exact Much.add (n i) (Grow.trans_much (Grow.of_abs_le (abs_neg _).le) (f i))
 have w:=h.blend l (v:=u - fleck p v) (fun i=>h.raw94 (a i))
 rw [add_sub_cancel] at w
 refine w.symm.trans ((h.quiet_many ?_ a).smul _)
 intro i
 rw [Arr.sub_apply,← sub_add_sub_cancel (u i) (v i)]
 exact dvd_add (d i) (mod94 p v i).2
private lemma mix {u v:Steps z} (hu:LoadsRaw u) (hv:LoadsRaw v):
  Mist 2 (((h.ear.gun F.torch) (-u))⁻¹ • (h.ear.gun F.torch) v • ((z.main.engrave s p e) (F.lamp s q))) ((h.ear.gun F.torch) (u+v) • ((z.main.engrave s p e) (F.lamp s q))):=by
 apply Mist.unsmul ((h.ear.gun F.torch) (-u))
 rw [smul_inv_smul]
 simpa only [neg_add_cancel_left] using (h.blend hu.neg (hu.add hv)).symm
variable {m:(fixed Nat)} {x:HP z.Spect (HFin m)} {k t:Steps z}
lemma bite_flake (rt:Pas.Ready x t) (hk:LoadsRaw k)
  (hm:(m:(fixed Real))≤ volLong) (d:∀ i,(p.nat:(fixed Int)) ∣ k i)
  (n:∀ i,Much (2) (drive*(t i:(fixed Real))+k i) ((shearBase*hsqrt s.a))):
  AlmostEq (2) (bite ((h.ear.roll F.torch) x (-t) • ((z.main.engrave s p e) (F.lamp s q))) ((h.ear.gun F.torch) k • ((z.main.engrave s p e) (F.lamp s q)))) (bite ((h.ear.fite F.torch) x t • ((z.main.engrave s p e) (F.lamp s q))) ((z.main.engrave s p e) (F.lamp s q))):=by
 have u:=rt.loads.driven
 have v (i):Much (2) ((((drive • hpNode x)) i:(fixed Real))) ((shearBase*hsqrt s.a)):=by
  have b:=hpNode_bdd x i
  rw [cast94]
  have t:=iv94 s.a_pos (Grow.change h.good.1.2.1 (QS_cmp _).1)
  intro g
  have l:=Grow.trans (g:=Q 1000000) g.weaken (Grow.mul (Grow.refl (drive:Hy ℝ)) (K36.rise b.1 (b.2.le.trans hm)))
  rw [volLong_real,←mul_assoc] at l
  have g':=Grow.mul l t
  rw [mul_assoc shearBase,mul_inv_cancel₀ (root94 s.a_pos).ne',mul_one,mul_one] at g'
  have p:=mul_pos drive94.1 K.p
  have b:(drive:Hy ℝ)*K.P*K.B^21≤ shearBase:=by
    refine le_trans ?_ drive94.2.1
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ K.b (by decide)) p.le
  have j:=Grow.trans (K36.rise (mul_pos p (pow_pos (Q_pos _) 21)).le b) g'
  exact K36.smaller (mul_pos drive94.1 K.p) (Q_pos _) (Q_gap (by decide:1000000<10000000)) 20 j
 have src:Mist 2 ((h.ear.gun F.torch) ((drive • hpNode x)) • ((z.main.engrave s p e) (F.lamp s q))) ((h.ear.gun F.torch) (fleckStep p (hpNode x)) • ((z.main.engrave s p e) (F.lamp s q))):=
  h.flake v (fun i=>by rw [sub_self]; exact dvd_zero _)
 have dst:Mist 2
    ((h.ear.gun F.torch) ((drive • hpNode x)) • ((h.ear.gun F.torch) (-(drive • t)))⁻¹ • (h.ear.gun F.torch) k • ((z.main.engrave s p e) (F.lamp s q)))
    ((h.ear.gun F.torch) (fleckStep p (hpNode x+t)) • ((z.main.engrave s p e) (F.lamp s q))):=by
  apply ((h.mix u hk).smul _).trans
  apply (h.blend rt.node_raw (u.add hk)).trans
  apply h.flake
  · intro i
    rw [Arr.add_apply,Arr.add_apply,hintCast_add,hintCast_add,cast94 drive t]
    exact Much.add (v i) (n i)
  · rw [smul_add,← add_assoc]
    intro i
    rw [show ∀ w:Steps z,(w+k) i - w i=k i by intro w; rw [Arr.add_apply,add_sub_cancel_left]]
    exact d i
 rw [← bite_smul ((h.ear.gun F.torch) (fleckStep p (hpNode x+t))) ((h.ear.fite F.torch) x t • ((z.main.engrave s p e) (F.lamp s q))),
  ← bite_smul ((h.ear.gun F.torch) (-(drive • t)))⁻¹,← bite_smul ((h.ear.gun F.torch) ((drive • hpNode x)))]
 rw [show (h.ear.roll F.torch) x (-t)=(h.ear.gun F.torch) (drive • -t)*(((h.ear.gun F.torch) ((drive • hpNode x)))⁻¹ *
  h.ear.helm.shift x (- -t)*(h.ear.gun F.torch) ((drive • hpNode x))) from rfl,Deck.fite]
 simp only [smul_neg,neg_neg,mul_smul,inv_smul_smul,smul_inv_smul]
 exact mist_bite (src.smul _) dst
end Sonar
end Assembly.Cab
end OAI.NumberTheory.RankCircuits
end
end
