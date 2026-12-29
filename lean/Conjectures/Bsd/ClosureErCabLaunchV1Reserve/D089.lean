import Conjectures.Bsd.ClosureErCabLaunchV1Reserve.D088
section
-- SPDX-License-Identifier: Apache-2.0
-- openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2

-- OAI.NumberTheory.EllipticRank.LEX.Coin
-- OAI.NumberTheory.RankCircuits.Assembly.Sink
noncomputable section
section
namespace OAI.NumberTheory.RankCircuits.Assembly
open NSA Growth HX HX.Obj Square Igneous Freeze VF
variable [PlaceAPI] {z:Archive}
open SQ Eng Collision Filter
variable [Soundness] [Tight] [PassagePlus] [Engine]
set_option synthInstance.maxSize 2048 in
theorem Cab.airBudget (F:Cab z) (r:F.Lit) (c:F.Choreography)
    (b:Ballet.Theorem):
    AirBudget z:=by
  intro G
  have:Setup.Resonance:=Setup.resonance
  obtain ⟨ξ,w,por⟩:=(Strip.strut_slow.and (Por.motion (sharp_air z) r F.pulse)).exists
  obtain ⟨ε,v,⟨_,⟨t⟩⟩,fr,h,hv,flight,k,_,games⟩:=(Strip.strut_slow.and
    (por.and ((r.freight G).and ((r.hoard G 0).and ((r.hoard G G.v).and
      (r.flight.and (r.stadium G b c))))))).exists
  have light {x} (a:Strut x):Collision.Light x:=
    ⟨a.1.1,a.1.2.1,a.2.mono (ScaleSeq.QS_strictMono.monotone (by decide:1000≤10000))⟩
  have step {x} (a:Strut x):Por.Step x:=by
    refine ⟨a.1.1,Much.grow a.1.2.1,?_⟩
    have m:=Grow.change a.2 (ScaleSeq.QS_cmp 1000).1
    simpa only [inv_mul_cancel₀ a.1.1.ne',one_mul] using m.mul (Grow.refl x)
  let M:Compass F ξ ε:=⟨light w,light v,sharp_air z,t⟩
  have u:Por.Span F ξ ε:=⟨step w,step v⟩
  obtain ⟨K,l⟩:=Clutch.launch v.1 fr h (flight.tow v hv h) games
  exact ⟨M.tracks,1024*K,by linarith only [l.big],l.budget M _ u (Or.inl rfl),
    l.budget M _ u (Or.inr rfl)⟩
end OAI.NumberTheory.RankCircuits.Assembly
end
end
-- OAI.NumberTheory.EllipticRank.ANG.Inherit
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.ANG
open OAI.NumberTheory.RankCircuits Config DeskTheory DeskTheory.Proof Wind
variable {S:Scene} {K:Type} [Field K] [NumberField K] {C:Costs S K}
variable {α β A B:Type} {ι:Type} [Fintype ι]
variable {a:Chart S ι} {k:Sector ι} {x:Station C α} {y:Station C β}
lemma Hue.lower (f:α→β) {g:β→A} (h:Hue a x k (g ∘ f))
    (j:∀ T:Config S K β,T.Good →
      y.reel.price .cold T≤x.reel.price .cold (pull f T)):
    Hue a y k g:=by
  intro p hp
  apply le_antisymm _ (solo_nonneg ..)
  refine (j _ good_record).trans ?_
  rw [pull_record]
  exact (h p hp).le
lemma Typed.tint {E:Studio ι} {f:E.Ω→α} {g:α→A}
    {c:E.lex.Chart} {d:Station E.C α}
    (h:Typed k (g ∘ f)) (j:c.Colors f d):
    Hue E.a d k g:=
  Hue.lower (f ∘ c.emb) (h.every (j.uses.map g)) fun _=>j.cold
open Reel
variable {Ω:Type} [Finite Ω] [Nonempty Ω]
variable {u:Reel C Ω α} {v:Reel C Ω β} {f:α→β}
def Colder (u:Reel C Ω α) (v:Reel C Ω β) (f:α→β):Prop:=
  ∀ T:Config S K β,T.Good→v.price .cold T≤u.price .cold (pull f T)
lemma colder_script (hu:u.Stock) (hv:v.Stock) (b:Scripted u v f):Colder u v f:=by
  obtain ⟨T,m⟩:=b.zero
  intro U g
  refine (m.price b.port hu.roll hv.roll .cold g).trans ?_
  simp only [shift_zero,sub_zero]
  rw [add_comm,hu.roll.collapse hu.ported ((good_pull _).mpr g)]
lemma colder_attach (hu:u.Stock) {T:Config S K α} (g:T.Good):
    Colder u (u.attach T) id:=
  colder_script hu (hu.attach g) (attach_scripted _ g)
lemma colder_flight (hu:u.Stock) (hf:Function.Surjective f)
    {T:Config S K α} (g:T.Good):
    Colder u (u.flight f T) f:=
  colder_script hu (hu.flight hf g).toStock (flight_scripted _ f g)
lemma Hue.flight {g:β→A} (h:Hue a x k (g ∘ f)) (hf:Function.Surjective f)
    {T:Config S K α} (j:T.Good):
    Hue a (x.ready.flight hf j).box k g:=
  h.lower f (colder_flight x.ready.toStock hf j)
lemma Hue.residual (f:α→β) {g:α→A} (h:Hue a x k g):
    Hue a (x.ready.residual f).box k g:=
  Hue.lower id h (colder_attach x.ready.toStock good_send)
abbrev imageSt (x:Station C α) (f:α→β):Station C (Set.range f):=
  (x.ready.flight (Set.rangeFactorization_surjective (f:=f)) good_zero).box
lemma Hue.image (f:α→β) {g:Set.range f→A} (h:Hue a x k (g ∘ Set.rangeFactorization f)):
    Hue a (imageSt x f) k g:=
  h.flight Set.rangeFactorization_surjective good_zero
lemma imageSt_spec {kit:Kit C} (tr:kit.Traffic) (x:Station C α) (f:α→β):
    Image (kit.box x) f (kit.box (imageSt x f)):=by
  have s:Function.Surjective (Set.rangeFactorization f):=Set.rangeFactorization_surjective
  let r:=x.ready.flight s good_zero
  refine ⟨(tr.flight x.ready s good_zero).comp Subtype.val,
    (kit.dom_of_extension x.ready r (x.ready.flight_ext s good_zero)).comp Subtype.val,
    ?_,?_⟩
  · exact (kit.desk_e r).trans (((x.ready.flight_result s good_zero).2.trans
      (Reel.H_range f)).trans (kit.desk_H x.ready f).symm)
  · exact (kit.desk_ht r).le.trans ((x.ready.short_ht s).trans (kit.desk_ht x.ready).ge)
lemma Hue.output {A B} {n:ℕ} {f:α→A} (y:Station C β)
    (hf:Function.Surjective f)
    {T:Config S K ((Fin n→α) × β)} (hT:T.Good)
    {g:A→B} (q:Hue a x k (g ∘ f)) (i:Fin n):
    Hue a (x.ready.output_ready hf y.ready hT).box k (fun z=>g (z i)):=
  let copies:=piSt (fun _:Fin n=>x)
  Hue.flight (x:=prodSt copies y) (f:=senders n f) (g:=fun z=>g (z i))
    ((hue_fst a copies y (fun z=>(g ∘ f) (z i))).mpr ((hue_pi a _ i _).mpr q))
    (y.ready.senders_onto hf) hT
open Kit
lemma colored_block (a:Chart S ι) {kit:Kit C} (tr:kit.Traffic)
    {Ω:Type} [Finite Ω] [Nonempty Ω] {x:Reel C Ω α}
    (hx:x.Ready) (f:α→β) (ε:ℝ) (hε:0<ε):
    ∃ b:Block (kit.desk hx) f (hx.rate f) ε,
      ∀ (i:b.I) {A:Type} {k} (g:Set.range f→A),
      Hue a hx.box k (g ∘ Set.rangeFactorization f) →
      Hue a (st b.y) k (fun z=>g (z i)):=by
  have s:Function.Surjective (Set.rangeFactorization f):=Set.rangeFactorization_surjective
  obtain ⟨n,z,T,hT,hn,h⟩:=hx.factory s ε hε
  have:Nonempty (Fin n):=⟨⟨0,hn⟩⟩
  refine ⟨{
    I:=Fin n
    y:=kit.desk (hx.output_ready s z.st.ready hT)
    carry:=fun i=>(kit.output_carry hx s z.st.ready hT tr i).comp Subtype.val
    dom:=kit.output_dom hx s z.st.ready hT
    e:=?_
    ht:=?_ },(fun i _ _ _ q=>q.output z.st s hT i)⟩
  · rw [desk_e,desk_H,Fintype.card_fin,hx.output_e s z.st.ready hT,Reel.H_range]
  · rw [desk_ht,Fintype.card_fin,← hx.rate_range]
    exact h
lemma Hue.upgrade {T:Config S K α} {g:α→A}
    (h:Hue a x k g) (j:T.Good):
    Hue a (x.ready.upgrade j).box k g:=by
  refine Hue.lower id h fun U m=>?_
  rw [Config.pull_id]
  exact x.ready.upgrade_na (by constructor) j m
end OAI.NumberTheory.EllipticRank.ANG
end
end
-- OAI.NumberTheory.EllipticRank.LEX.Print
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.LEX
open OAI.NumberTheory.RankCircuits
open DeskTheory DeskTheory.Proof
open OAI.NumberTheory.RankCircuits.Flow (Test Read Ctx)
open Filter
open scoped Topology NumberField
namespace Env
variable {E:Env}
open Config
namespace Chart
variable (c:E.Chart)
lemma manifest_add (u) (X Y):
    c.manifestAt u (X+Y)=c.manifestAt u X+c.manifestAt u Y:=by simp [manifestAt]
lemma manifest_tap {A:Type} (u) (f:E.Ω→A) (a):
    c.manifestAt u (tap f a) =
      send (E.D*a+-(E.D*u)) (f ∘ c.emb):=by simp [manifestAt,tap]
lemma manifest_from {A:Type} (u) (f:E.Ω→A) (X:Exact A):
    c.manifestAt u (X.pull f) =
      pull (f ∘ c.emb) (shift (-(E.D*u)) (manifest E.S E.K (X.dil E.D))):=by
  rw [manifestAt,Test.pull_dil,Test.pull_pull,Test.pull_shift,manifest_pull,manifest_shift]
variable {n:ℕ} {u:Clock→ℝ} {X:Clock→Exact E.Ω}
lemma push (a:Linear n u) (h:Script n X) (s t):
    Push (c.manifestAt (u s) (X s)) (c.manifestAt (u t) (X t))
      (c.manifestAt (u (s+t)) (X (s+t))):=by
  induction h with
  | zero=>simpa [manifestAt] using (@Push.zero E.S E.K c.ctx.Ω inferInstance)
  | add _ _ l r=>
    simpa only [manifest_add] using l.add r
  | tap f d=>
    dsimp
    rw [manifest_tap,manifest_tap,manifest_tap,d.add_eq,a.add_eq,mul_add,mul_add,
      neg_add,add_add_add_comm]
    apply Push.core
lemma scaled (a:Linear n u) (h:Script n X) {r:ℝ} (hr:0≤r) (s):
    c.manifestAt (u (r • s)) (X (r • s)) =
      scale r (c.manifestAt (u s) (X s)):=by
  induction h with
  | zero=>simp [manifestAt]
  | add _ _ l d=>simp only [manifest_add,l,d,map_add]
  | tap f d=>
    dsimp
    rw [manifest_tap,manifest_tap,d.smul_eq,a.smul_eq,scale_send hr]
    ring_nf
end Chart
namespace Trace
variable {α:Type}
def back (τ:E.Trace) (s):=-(E.D*τ.origin s)
lemma back_lin (τ:E.Trace):Linear τ.n τ.back:=
  (τ.origin_lin.mul_left E.D).neg
def block (τ:E.Trace) (c:E.Chart) (X:Exact E.Ω) (f:E.Ω→α):
    Reel.Multi E.C c.ctx.Ω α where
  n:=τ.n
  cue s:=⟨c.manifestAt (τ.origin s) (τ.prolog c s+((X+tap f).stamp 0)),
    τ.offset c s*E.Z⟩
  depth:=τ.back
  out:=f ∘ c.emb
structure Mount (τ:E.Trace) (c d:E.Chart) (X:Exact E.Ω) (f:E.Ω→α):Prop where
  frame:τ.Good X
  live:τ.Live X f
  onto:Function.Surjective f
  holds:τ.Holds c
  within:c.Within τ.roots
  scoped_:Scoped c X
  uses:Uses c f
  sub:c ⊆ d
variable {τ:E.Trace} {c d:E.Chart} {X:Exact E.Ω} {f:E.Ω→α}
lemma Good.mount (g:τ.Good X) (l:τ.Live X f) (o:Function.Surjective f):
    ∀ᶠ d in E.charts,∃ c,τ.Mount c d X f:=by
  obtain ⟨c,h,⟨_,w⟩,p,u⟩:=
    ((g.supported.canvas (Set.Subset.refl _)).and
      (eventually_canvas.and (g.based.canvas.and (l.on g.based).canvas))).exists
  exact h.sound.charts.mono fun _ sub=>⟨c,g,l,o,h,w,p,u,sub⟩
lemma cue_script (τ:E.Trace) (c:E.Chart) (X:Exact E.Ω):
    Script τ.n (fun s=>τ.prolog c s+X.stamp 0):=by
  simpa using (τ.prolog_lin c).add (Script.fixed X Linear.zero)
namespace Mount
variable (h:τ.Mount c d X f)
include h
lemma echo:(c.mirror d).Echo c.reel:=Chart.echo h.sub
lemma good:τ.Good (X+tap f):=h.frame.add h.live
lemma small:Scoped c ((X+tap f).stamp 0):=
  Scoped.stamp_iff.mpr (h.scoped_.add (Scoped.exact_iff.mpr h.uses))
lemma price_limit (v:E.Mode) (Y:Exact E.Ω) {r} (t:Scoped c Y)
    (l:τ.Limit v (widen Y) r):
    Tendsto (fun s=>
      (c.mirror d).price (flavor v)
        (c.manifestAt (τ.origin s) (τ.prolog c s+Y))-τ.offset c s*E.Z)
      τ.far (𝓝 ((r-τ.credit v)*E.Z+(c.mirror d).price (flavor v) 0)):=by
  have a:=(h.holds.limit_iff (Scoped.widen_iff.mpr t)).mp l
  refine (((a.sub_const _).mul_const _).add_const _).congr fun s=>?_
  rw [bill_eq,← map_add,c.up,
      ← h.echo.up _ (show (c.manifestAt _ _).Good from good_manifest _ _ _),Reel.up,add_sub_cancel_right,
      sub_mul,div_mul_cancel₀ _ E.Z_pos.ne']
  ring
lemma baseline (v:E.Mode):
    Tendsto (fun s=>(c.mirror d).price (flavor v) ((τ.block c X f).cue s).cfg -
        ((τ.block c X f).cue s).q) τ.far
      (𝓝 ((c.mirror d).price (flavor v) 0-τ.credit v*E.Z)):=by
  have j:=h.price_limit _ _ h.small (h.good.base v)
  rw [zero_sub,neg_mul,add_comm (-_),← sub_eq_add_neg] at j
  exact j
lemma book:(τ.block c X f).Booked (c.mirror d) where
  stock:=h.echo.left.toStock
  cue:=by
    intro s t e
    apply Shot.ext
    · dsimp [block]
      rw [τ.origin_lin.cyl e,(τ.prolog_lin c).cyl e]
    · dsimp [block]; rw [(τ.offset_lin c).cyl e]
  depth:=τ.back_lin.cyl
  good _:=good_manifest _ _ _
  depth_pos {s} hs:=neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos E.D_pos.le
    (neg_nonpos.mpr (mul_nonneg (by norm_num) (hs _))))
  depth_add:=τ.back_lin.add_eq
  depth_smul:=τ.back_lin.smul_eq
  adv s t:=⟨c.push τ.origin_lin (cue_script τ c (X+tap f)) _ _,
    ((τ.offset_lin c).mul E.Z).add_eq ..⟩
  hom hr s:=Shot.ext (c.scaled τ.origin_lin (cue_script τ c (X+tap f)) hr s)
    (((τ.offset_lin c).mul E.Z).smul_eq ..)
  onto:=by
    intro x
    obtain ⟨y,rfl⟩:=h.onto x
    exact ⟨_,h.uses.emb y⟩
  held s:=by
    dsimp [block]
    rw [c.manifest_add,Test.add_stamp,c.manifest_add]
    apply Holds.add_left
    apply Holds.add_left
    change (c.manifestAt _ (tap f)).Holds _ _
    rw [c.manifest_tap,mul_zero,zero_add]
    exact holds_record
  capture a:=by
    have b:=h.baseline none
    simp only [flavor,h.echo.left.roll.cold_zero,credit_none,zero_mul,sub_self] at b
    exact (b.comp (τ.far_sub a)).mono_left (fast.horizon_le _)
end Mount
end Trace
end Env
end OAI.NumberTheory.EllipticRank.LEX
end
end
-- OAI.NumberTheory.EllipticRank.LEX.Tint
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.LEX
open OAI.NumberTheory.RankCircuits
open DeskTheory DeskTheory.Proof
open OAI.NumberTheory.RankCircuits.Flow (Test Read Ctx)
open Filter
open scoped Topology NumberField
namespace Env
variable {E:Env}
abbrev Chart.gallery (c:E.Chart):Desk E.P c.ctx.Ω:=
  E.kit.box (Kit.rig_ready c.ctx).box
def Chart.Casts (c:E.Chart) {α:Type} (f:E.Ω→α) (d:Station E.C α):Prop:=
  c.gallery.Carries (f ∘ c.emb) (E.kit.box d) id
namespace Chart
variable {α β:Type}
def Tints (c:E.Chart) (f:E.Ω→α) (ghost:E.Ω→β)
    (d:Station E.C α):Prop:=
  let pair:=fun x=>(f x,ghost x)
  ∃ j:Station E.C (Set.range pair),c.Casts (wrap pair) j ∧
    (E.kit.box j).Vanish (fun b=>b.val.2) ∧
    (E.kit.box j).Carries (fun b=>b.val.1) (E.kit.box d) id
end Chart
end Env
end OAI.NumberTheory.EllipticRank.LEX
end
end
-- OAI.NumberTheory.RankCircuits.Aero.Board
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Aero
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis ScoreSector Bose Device
open scoped Classical
namespace Inner
open Chip Spectrum Set Filter Topology
variable {S:Scene} {K L:Type} [Field K] [Field L]
  (d:Inner K L) (i:d.State S)
open Spool
variable {R α β:Type} (n:ℕ)
def prong (p:Pair S.Site) (z:Signal R L α):Rack (d.market i) R α:=
  port (d.price i) (d.heat i p) (route z)
def fork (r:R) (s:Split S.Site) (z:Signal R L α):Rack (d.market i) R α:=
  Spool.packet (d.price i) (d.heat i s.B.row) (d.web i s.B) {d.heat i s.lo} r (route z) +
    coin (-d.rentUp i s.B s.lo)
def solder:Extra S R L α→Rack (d.market i) R α
| .tap z p=>d.prong i (p n) z
| .split r z s=>d.fork i r (s n) z
def solders:Extras S R L α →+ Rack (d.market i) R α where
  toFun t:=(t.map (d.solder i n)).sum
  map_zero':=by simp
  map_add':=by simp
def board (c:Config S K α) (t:Extras S R L α):=
  plant (d.raw i c)+d.solders i n t
variable (c:Config S K α) (t:Extras S R L α)
lemma solders_one (e:Extra S R L α):d.solders i n {e}=d.solder i n e:=by
  change (Multiset.map (d.solder i n) {e}).sum=d.solder i n e
  simp
lemma board_empty:d.board (R:=R) i n c 0=plant (d.raw i c):=by simp [board]
lemma board_add (x:Config S K α) (w:Extras S R L α):
    d.board i n (c+x) (t+w)=d.board i n c t+d.board i n x w:=by
  simp [board]
  exact add_add_add_comm ..
lemma board_more (x:Config S K α):
    d.board i n (c+x) t=d.board i n c t+plant (d.raw i x):=by
  rw [board,map_add,map_add,board,add_right_comm]
lemma board_tap (z p):
    d.board i n c (t+{.tap z p})=d.board i n c t+d.prong i (p n) z:=by
  rw [board,map_add,solders_one,← add_assoc]
  rfl
lemma board_split (r z s):
    d.board i n c (t+{.split r z s})=d.board i n c t+d.fork i r (s n) z:=by
  rw [board,map_add,solders_one,← add_assoc]
  rfl
lemma solder_pull (f:β→α) (e:Extra S R L α):
    d.solder i n (e.pull f)=issue (link f) (d.solder i n e):=by
  cases e with
  | tap=>rw [Extra.pull,solder,solder,prong,prong,route_pull,issue_port]
  | split=>rw [Extra.pull,solder,solder,fork,fork,map_add,issue_coin,route_pull,link_packet]
lemma board_pull [Finite α] [Nonempty α] [Finite β] [Nonempty β] (f:β→α):
    d.board i n (Config.pull f c) (t.map (Extra.pull f))=issue (link f) (d.board i n c t):=by
  change plant (d.raw i (Config.pull f c))+(Multiset.map (d.solder i n) (t.map (Extra.pull f))).sum =
    issue (link f) (plant (d.raw i c)+(Multiset.map (d.solder i n) t).sum)
  simp [plant_pre,map_multiset_sum,solder_pull]
variable {t}
lemma solder_wound {e:Extra S R L α} {a} (h:e.vars ⊆ a):Wound a (d.solder i n e):=by
  cases e with
  | tap=>exact wound_port (uses_route h)
  | split=>
    rw [Extra.vars,insert_subset_iff] at h
    exact (wound_packet _ _ _ _ (uses_route h.2) h.1).add (wound_coin ..)
lemma board_wound {a} (h:used t ⊆ a):Wound a (d.board i n c t):=by
  refine (wound_plant ..).add ?_
  induction t using Multiset.induction_on with
  | empty=>rw [map_zero]; exact wound_zero _
  | cons e t ih=>
    simp [used] at h
    rw [← Multiset.singleton_add,map_add,solders_one]
    exact (d.solder_wound i n h.1).add (ih (by simpa [used] using h.2))
lemma board_fresh [Finite α] {z:Signal R L α} {r} (hr:r ∉ used t) (hz:r ∉ vars z)
    (s):
    Spool.play (d.board i n c (t+{.split r z s})) =
      Spool.play (d.board i n c t+d.fold i (s n) (route z)):=by
  rw [board_split,fork,fold,← add_assoc,← add_assoc,play_coin,play_coin,
    play_packet _ _ _ _ (d.board_wound i n c subset_union_left) (uses_route subset_union_right)
      (by simp [hr,hz])]
variable {z:Signal R L α} {p:Pair S.Site}
lemma stock_prong:Stock (d.prong i p z):=stock_port ..
lemma solder_has {e:Extra S R L α} (h:e.Has n z p):
    Hand (d.solder i n e) (d.prong i p z):=by
  cases e with
  | tap=>
    obtain ⟨rfl,hf⟩:=h
    exact (stock_port ..).hand.free (stock_port ..).pos (port_fit _ (d.heat_fits i hf) _)
  | split r w s=>
    rw [solder,fork,Spool.packet,bank_singleton,prong]
    rcases h with ⟨rfl,q,hq,hf⟩ | ⟨rfl,hf⟩
    · rw [route_variableAt,port_neg]
      refine (Stock.hand (stock_bank ..)).more.more.more.free (stock_port ..).pos ?_
      exact (port_fit _ (d.heat_fits i hf) _).trans (port_le_bank (Finset.mem_image_of_mem _ hq))
    · rw [map_sub,route_variableAt,sub_neg_eq_add]
      exact (stock_port ..).hand.before.more.more.free (stock_port ..).pos (port_fit _ (d.heat_fits i hf) _)
lemma board_has (h:Has t n z p):Hand (d.board i n c t) (d.prong i p z):=by
  obtain ⟨e,he,h⟩:=h
  obtain ⟨w,rfl⟩:=Multiset.exists_cons_of_mem he
  rw [board,← Multiset.singleton_add,map_add,solders_one]
  exact (d.solder_has i n h).more.before
lemma board_has_book {A:Book S.Site} (h:HasBook t n z A):
    Hand (d.board i n c t) (bank (d.price i) (d.web i A) (route z)):=by
  rw [bank_sum]
  refine hand_sum fun p _=>?_
  rcases p with ⟨p,hp⟩
  obtain ⟨q,hq,rfl⟩:=Finset.mem_image.mp hp
  exact d.board_has i n c (h q hq)
variable {m:Sensor K α}
lemma board_sensor:
    d.board i n (c+Config.sensor m) t =
      d.board i n c t +
      (scope (d.price i) (front S i.t m) (rear S i.t m) (route (reading d.σ m)) +
        coin (-d.trim i m)):=by
  rw [board_more,raw_sensor,lens,openSensor,map_add,plant_coin,plant,issue_scope,reading,route_ofFun]
  rfl
lemma board_free_sensor (hm:0 < m.size) (h:Has t n z (minus S m))
    (g:Has t n (reading d.σ m-z) (plus S m)):
    d.board i n (c+Config.sensor m) t=d.board i n c t:=by
  apply le_antisymm
  · rw [board_sensor]
    refine ((d.board_has i n c h).add (d.board_has i n c g)).take ?_
    rw [coin_move,neg_neg,prong,prong,heat_minus,heat_plus]
    convert! scope_supply (d.price i) (d.low i hm.le) (route z) (route (reading d.σ m-z)) using 2
    rw [map_sub,add_sub_cancel]
  · rw [board_more,raw_sensor]
    have hn:0≤plant (R:=R) (d.lens i m):=by simpa using plant_le_plant (R:=R) (d.lens_nn i hm.le)
    exact le_add_of_nonneg_right hn
end Inner
end Aero
end RankCircuits
end NumberTheory
end OAI
end
end
end
section
-- SPDX-License-Identifier: Apache-2.0
-- openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2
namespace WdB112
open OAI.NumberTheory.RankCircuits.NSA
noncomputable section
universe u v w
variable {A:Type u} {B:Type v} {C:Type w}
private def mh (s:Hy A) (f:A→B):Hy B:=
  (germEquiv _).symm (GermKit.G.map f (germEquiv _ s))
private theorem mr8 {j:ShelfModel.Stage} {s:Hy A} {a:ShelfModel.Sample→A}
    (h:Rep j s a) (f:A→B):Rep j (mh s f) (fun i=>f (a i)):=by
  apply rep_hy.mpr
  rw [mh,Equiv.apply_symm_apply,rep_hy.mp h]
  rfl
private theorem mc8 (s:Hy A) (f:A→B) (g:B→C):
    mh (mh s f) g = mh s (fun i=>g (f i)):=by
  obtain ⟨j,a,h⟩:=GermKit.g_surj _ (germEquiv _ s)
  have hs:Rep j s a:=rep_hy.mpr h.symm
  exact payload_inj ((mr8 (mr8 hs f) g).trans (mr8 hs (fun i=>g (f i))).symm)
private theorem mi8 (s:Hy A):mh s id = s:=by
  obtain ⟨j,a,h⟩:=GermKit.g_surj _ (germEquiv _ s)
  have hs:Rep j s a:=rep_hy.mpr h.symm
  exact payload_inj ((mr8 hs id).trans hs.symm)
private theorem mkc8 (s:Hy A) (b:B):mh s (fun _=>b) = std b:=by
  obtain ⟨j,a,h⟩:=GermKit.g_surj _ (germEquiv _ s)
  exact payload_inj ((mr8 (rep_hy.mpr h.symm) (fun _=>b)).trans (rep_std j b).symm)
private theorem pe8 (s:Hy A) (F:A→Type v) {I:Obj.{v}} (x:I)
    (e:I = mh s F) : ∃ z:Hy (Sigma F),mh z Sigma.fst = s ∧
      ∃ (j:ShelfModel.Stage) (a:ShelfModel.Sample→Sigma F),
        Rep j z a ∧ Rep j x (fun i=>(a i).2):=by
  obtain ⟨j,a,h⟩:=GermKit.g_surj _ (germEquiv _ s)
  have h₀:Rep j s a:=rep_hy.mpr h.symm
  have h₁:Rep j I (fun i=>F (a i)):=e.symm ▸ mr8 h₀ F
  obtain ⟨r,y,hy⟩:=h₁.exists_rep x
  let p:ShelfModel.Sample→Sigma F:=fun i=>⟨a (r i),y i⟩
  exact ⟨germ r.stage p,payload_inj ((mr8 (rep_germ r.stage p) Sigma.fst).trans (h₀.reidx r).symm),
    r.stage,p,rep_germ _ _,hy⟩
private def ph (s:Hy A) (F:A→Type v) {I:Obj.{v}} (x:I)
    (e:I = mh s F):Hy (Sigma F):=
  (pe8 s F x e).choose
private theorem mp8 (s:Hy A) (F:A→Type v) {I:Obj.{v}} (x:I)
    (e:I = mh s F) (g:A→C):
    mh (ph s F x e) (fun p=>g p.1) = mh s g:=by
  rw [← mc8 _ Sigma.fst g]
  exact congrArg (fun q=>mh q g) (pe8 s F x e).choose_spec.1
private def readH (s:Hy A) (F:A→Type v) (f:∀ a,F a)
    {I:Obj.{v}} (e:I = mh s F):I:=by
  have h : ∃ x:I,∃ (j:ShelfModel.Stage) (a:ShelfModel.Sample→A),
      Rep j s a ∧ Rep j x (fun i=>f (a i)):=by
    obtain ⟨j,a,h⟩:=GermKit.g_surj _ (germEquiv _ s)
    have h₀:Rep j s a:=rep_hy.mpr h.symm
    have h₁:Rep j I (fun i=>F (a i)):=e.symm ▸ mr8 h₀ F
    obtain ⟨x,hx⟩:=h₁.exists_represented (fun i=>f (a i))
    exact ⟨x,j,a,h₀,hx⟩
  exact h.choose
private def zipH (x:Hy A) (y:Hy B):Hy (A × B):=
  (germEquiv _).symm (GermKit.G.map₂ Prod.mk (germEquiv _ x) (germEquiv _ y))
private theorem mapH_fst (x:Hy A) (y:Hy B) (f:A→C):
    mh (zipH x y) (fun p=>f p.1) = mh x f:=by
  obtain ⟨j,a,b,h,k⟩:=GermKit.pair_surj (germEquiv _ x) (germEquiv _ y)
  unfold mh zipH
  rw [Equiv.apply_symm_apply,← h,← k]
  rfl
private def valH (s:Hy A) (f:A→GermKit.D.{v}) {I:Obj.{v}}
    (e:I = mh s (fun i=>(f i).type)):I:=
  readH s (fun i=>(f i).type) (fun i=>(f i).val) e
private def tyH (s:Hy A) (F:A→Type v):Obj.{v}:=mh s F
end
end WdB112
open WdB112
noncomputable section
namespace OAI.NumberTheory
-- OAI.NumberTheory.EllipticRank.Ambient.Choreography
namespace EllipticRank.Casting
open RankCircuits Square
open NSA Growth ScaleSeq
def runbits:=Ejbits 30 - 1
theorem runbits_succ:runbits+1=Ejbits 30:=by
  unfold runbits
  rw [Ejbits_def]
  obtain ⟨j,a,h⟩:=exists_rep_hy (Qbits 510000000)
  have u:=pnp (30+1) h
  apply ((pa (ps u (po j)) (po j)).eq_iff u).mpr
  filter_upwards [(plt (pz j) h).mp (Qbits_pos _)] with i hi
  exact Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ hi.ne'))
variable [Spectrum.WAPI]
def Choreography (P:Hy Program→Prop):Prop:=
  ∀ s:Hy Scenery,Premises s →
    ∃ q:Hy Program,(mh (q) (fun q=>q.toScenery))=s∧(mh (q) (fun q=>q.bits))=runbits∧P q
end EllipticRank.Casting
-- OAI.NumberTheory.EllipticRank.Ambient.Delivered
namespace EllipticRank.Casting
open RankCircuits Square
open NSA Growth
def Delivered:Prop:=
  ∃ K0:ℝ,10^12≤K0∧∀ s:Soundstage,
    s.K0=(std K0)→(Truth (mh (s.k) (fun k=>∃ i:k.K,i^2=-1))) →
    ∃ (z:Playhouse) (b:Showpiece z),
      z.sound=s∧b.Premiere∧Gauges (b.plates .mid .big)
end EllipticRank.Casting
-- OAI.NumberTheory.EllipticRank.Ambient.Fees
namespace EllipticRank.Casting
open RankCircuits DeskTheory Sharp Spectrum
theorem fees [PrismAPI] [WAPI] (host:Hospitality):
    (∃ K0,10^12≤K0∧Uniform K0)∧PNT.Effective:=by
  have hr:RebateStep:=by
    intro _ _ _ _ _ _ laws _
    exact WPrism.rebates
  have ha:AnalyticStep:=Analytic.analyticStep
  have hg:GateStep:=gates Tint.encoderLocal Encoder.digitSupply Encoder.layouts
  obtain ⟨C,c,g⟩:=hg
  obtain ⟨D,_,f⟩:=Protocols.propagate C c
  let K0:=max (D * 100000000) (10^12)
  have supply (K:Type) [Field K] [NumberField K] [IsGalois ℚ K]
      (i : ∃ x:K,x^2=-1) {d} (h:ConcertHost K d):
      Score h.desk.setup K0∧PNT.Effective:=by
    have l:Laws h.desk.setup:=
      @Laws.mk _ _ _ _ _ h.estate.probing h.estate.grading h.estate.angular h.estate.sensors
    have r:=DeskTheory.Proof.harvest Zeta.basic h.desk.setup
    obtain ⟨a,b⟩:=ha K _ _ l r (hr K _ _ l r)
    obtain ⟨pack,e⟩:=f K i _ _ l r a b (g K _ h.tripods _ l)
    exact ⟨⟨l,r,toll pack ((le_div_iff₀ (by norm_num)).2 (le_max_left ..))⟩,e⟩
  obtain ⟨K,_,_,_,i,_⟩:=Protocols.common_field
  obtain ⟨h⟩:=host K i 1
  exact ⟨⟨K0,le_max_right ..,fun F _ _ _ j _ x=>(supply F j x).1⟩,(supply K i h).2⟩
end EllipticRank.Casting
-- OAI.NumberTheory.EllipticRank.Ambient.Provisions
namespace EllipticRank.Casting
open RankCircuits Square
open NSA Growth ScaleSeq
variable [Spectrum.WAPI]
def pamphlet (p:Hy Production):Hy Program:=(mh (p) (fun p=>p.toProgram))
structure Provisions (p:Hy Production):Prop where
  premises:Premises (sceneOf p)
  bits:(mh (p) (fun p=>p.bits))+1 = Ejbits 30
  ink:(Truth (mh (p) (fun p=>p.Inked)))
namespace Provisions
variable {p:Hy Production} (h:Provisions p)
abbrev sound:Soundstage:=⟨_,h.premises.size⟩
include h
theorem privileges:(Truth (mh (p) (fun p=>p.toScenery.Privileges))):=by
  have a:=h.premises.privileges
  change Truth (mh (mh p (fun x=>x.toScenery)) (fun s=>s.Privileges)) at a
  rw [mc8] at a
  exact a
theorem pitch:Pitch.On (mh (p) (fun p=>p.dial)):=by
  have a:=h.premises.pitch
  change Pitch.On (mh (mh p (fun x=>x.toScenery)) (fun s=>s.dial)) at a
  rw [mc8] at a
  exact a
private theorem primeRep112 {j:ShelfModel.Stage} {t:ShelfModel.Sample→Production}
    (ht:Rep j p t):Rep j h.sound.primes (fun i=>(t i).primes):=by
  have r:=mr8 ht (fun t=>t.toScenery)
  have w:=Transfer.Prog.models_push Unit (fun _=>Scenery) (fixed Scenery)
    Transfer.Prog.empty (sceneOf p) _ _ (@Transfer.Prog.models_empty j) r
  exact Transfer.Prog.rep_read (Σ _:Unit,Scenery) (fun _=>Finset Nat.Primes)
    (fun q=>q.2.primes) _ (HFinset hPrimes) _ (fun i=>⟨(),(t i).toScenery⟩) w
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 900000 in
theorem runnable (ready:Oracle.Ready) (v:View):
    Runnable (frameOf p) v.level logHorizonCore:=by
  generalize e:frameOf p = f
  let d:=fun u:FQ.Frame=>u.s
  let c:=fun n:ℕ=>(n:ℝ)
  have a:Drum.On (mh f d):=by
    subst f
    have q:=h.pitch.drum
    change Drum.On (mh (mh p (fun x=>x.dial)) (fun d=>d.I)) at q
    rw [mc8] at q
    change Drum.On (mh (mh p (fun x=>x.frame)) (fun v=>v.s))
    rw [mc8]
    exact q
  constructor
  · exact ready
  · change 1 ≤ logHorizonCore ∧ Much 2 logHorizonCore (mh f fun u=>(u.s.J:ℝ))
    rw [← mc8 f d (fun s=>c s.J),← mc8 (mh f d) (Inv.Scale.J) (c)]
    have b:=Drum.age
    rw [←a.1] at b
    exact b
  · change Oracle.width ≤ mh f (fun u=>(u.s.M:ℝ))
    rw [← mc8 f d (fun s=>c s.M),← mc8 (mh f d) (Inv.Scale.M) (c)]
    have b:=Drum.width
    rw [←a.2.2.2.1] at b
    exact b
  · change Grow v.level.v (mh f fun u=>u.s.L) 1
    rw [← mc8 f d (fun s=>s.L)]
    have w:=Grow.trans_much (Grow.base_of_le le_rfl) (Ej_gap (show 16 < 17 by decide))
    have b:Grow v.level.v Drum.L 1:=
      ((Grow.base_of_le (Much.abs_lt w).le).change (EjS_cmp 17).2).change v.range.1
    rw [←a.2.2.2.2.2] at b
    exact b
  · change Much v.level.v 1 (mh f fun u=>(u.s.G:ℝ))
    rw [← mc8 f d (fun s=>c s.G),← mc8 (mh f d) (Inv.Scale.G) (c)]
    have b:Much v.level.v 1 (Drum.G:Hy ℝ):=
      fun m=>Ej_gap (show 50 < 55 by decide) ((m.change v.range.2).change (EjS_cmp 50).1)
    rw [←a.2.2.1] at b
    exact b
  · constructor
    have:=h.sound.light_raw v
    subst f
    obtain ⟨j,t,ht⟩:=exists_rep_hy p
    have ft:=mr8 ht Production.frame
    have mm:=Transfer.Prog.models_push Unit (fun _=>FQ.Frame) (fixed FQ.Frame)
      Transfer.Prog.empty (frameOf p) _ _ (@Transfer.Prog.models_empty j) ft
    have hp:=primeRep112 h ht
    convert v.level.light_mod h.sound.primes using 1
    have u:=Transfer.Prog.rep_readType _ (fun q=>q.2.Label) _ _ mm
    have y:=HFinset.rep_card (rep_std j Nat.Primes) hp
    refine Rep.unique ?_ (phnat y)
    refine phnat (HFinset.rep_card u (as:=fun i=>(t i).frame.labels) ?_)
    exact Transfer.Prog.rep_read _ _ _ _ _ _ _ mm
  · subst f
    obtain ⟨j,t,ht⟩:=exists_rep_hy p
    have ft:=mr8 ht Production.frame
    have m:=Transfer.Prog.models_push Unit (fun _=>FQ.Frame) (fixed FQ.Frame)
      Transfer.Prog.empty (frameOf p) _ _ (@Transfer.Prog.models_empty j) ft
    have hv:=Transfer.Prog.rep_readType _ (fun r=>r.2.K.V) _ _ m
    haveI:HFinite (Transfer.Prog.readType _ (fun r=>r.2.K.V)
        (Transfer.Prog.push Unit (fun _=>FQ.Frame) (fixed FQ.Frame) Transfer.Prog.empty (frameOf p))):=
      ⟨(rep_finite hv).mpr (Filter.Eventually.of_forall fun i=>by infer_instance)⟩
    rw [testable_iff_card]
    apply Grow.base_of_le
    rw [abs_of_nonneg (trop_hnatCast _),abs_of_pos horizon_inf.1]
    refine le_trans (le_of_eq ?_) (h.sound.place_capacity.trans ?_)
    · have mk:=Transfer.Prog.models_push Unit (fun _=>Scenery) (fixed Scenery)
        Transfer.Prog.empty (sceneOf p) _ _ (@Transfer.Prog.models_empty j)
        (mr8 ht (fun t=>t.toScenery))
      have hk:Rep j h.sound.k (fun i=>(t i).toStationField):=
        Transfer.Prog.rep_read _ _ _ _ _ _ _ mk
      have hd:Rep j h.sound.k.dg (fun i=>(Module.finrank ℚ (t i).K:ℝ)):=
        mr8 hk (fun k=>(Module.finrank ℚ k.K:ℝ))
      apply ((phnat (rep_hcard hv)).eq_iff
        (pm (phnat (HFinset.rep_card (rep_std j Nat.Primes) (primeRep112 h ht))) hd)).mpr
      refine Filter.Eventually.of_forall fun i=>?_
      change (Nat.card (t i).retain:ℝ) = _
      rw [Nat.card_eq_fintype_card,Fintype.card_coe]
      exact_mod_cast (t i).retain_card
    · have t:=Much.abs_lt (Grow.trans_much
        (Grow.base_of_le (x:=Cloud 630000000) le_rfl) (Cloud_below (show 0 < 630000000 by decide)))
      rw [abs_of_pos (Cloud_pos _),abs_of_pos horizon_inf.1] at t
      exact t.le
abbrev playhouse (ready:Oracle.Ready) (mill:FQ.Delivery):Playhouse where
  p:=p
  size:=h.premises.size
  runs:=h.runnable ready
  width:=((mc8 p (fun t=>t.dial) Gate.Dial.width).symm.trans h.pitch.width).le.trans Pitch.offset.2
  pad:=(mc8 p (fun t=>t.toScenery) Scenery.pad).symm.trans h.premises.pad
  bits:=h.bits
  l:=by
    have e:=h.pitch.drum.2.1
    change mh (mh (mh p (fun t=>t.dial)) Gate.Dial.I) Inv.Scale.l = _ at e
    rwa [mc8,mc8] at e
  L:=by
    have e:=h.pitch.drum.2.2.2.2.2
    change mh (mh (mh p (fun t=>t.dial)) Gate.Dial.I) Inv.Scale.L = _ at e
    rwa [mc8,mc8] at e
  mill:=mill
end Provisions
end EllipticRank.Casting
-- OAI.NumberTheory.EllipticRank.Ambient.Radio.Reception
namespace EllipticRank.Casting
open RankCircuits Square
open NumberField WPrism DeskTheory Gate Gems FQ Spectrum
open RankCircuits.Flow (Test)
namespace Production
abbrev finCtx {F:Flow} (c:Flow.Ctx F):Fintype c.Ω:=
 Fintype.ofFinite _
scoped instance floorFinite (P:Production) {R:P.Shape} (x:P.Ore R):
   Fintype (P.floor x).Ω:=finCtx (P.floor x)
variable (P:Production) {p:Nat.Primes} (A:P.Port p) {R:P.Shape}
structure Trial (x:P.Ore R) (T:Type) where
 c:A.Chip
 w:World P.scene p (P.floor x).Ω
 t:Sheet P.scene p (P.floor x).Ω
 att:Attest (P.floor x) c.v t w
 hue:(P.floor x).Ω→c.P.R
 mem:hue∈((P.horn A c.v).ray c.i).palette P.scanTime w
 seat:T
variable {P A} {x:P.Ore R} {I T:Type} {r:Voice R}
namespace Trial
variable (D:P.Trial A x T)
def Sees (a:P.frame.Cmd r):=
 ∀ q∈P.earshot x a D.c.v,q∈D.t
lemma sees_add (a b:P.frame.Cmd r):D.Sees (a+b) ↔ D.Sees a∧D.Sees b:=by
 simp only [Sees,earshot_add,Test.mem_add]; grind
def val (y:(P.floor x).Ω→T→I→𝓞 P.K):D.c.Vec I:=
 D.c.P.blend D.hue (fun i=>y i D.seat)
end Trial
local instance le112 {k:StationField} {p:Nat.Primes} {n:ℕ} {b:ℝ} {A:Atlas k p n b} {I:Type}:LE (A.Land I):=
 inferInstanceAs (LE (∀ c:A.Chip,c.P.Rack I))
variable [Fintype I] {X:A.Land I}
variable (P) in
lemma reads (h:A.sea I≤X) (y:(P.floor x).Ω→I→𝓞 P.K)
   (v:FinEmb P.K p) (w:World P.scene p (P.floor x).Ω):
   (P.horn A v).Reads P.scanTime w (P.kit.coord I ∘ y) (P.quay A X v) ↔
     ∀ i,∀ hue∈((P.horn A v).ray i).palette P.scanTime w,
       (A.P v).blend hue y∈X ⟨v,i⟩:=by
 refine forall_congr' fun i=>?_
 have hr:=Ray.hears_iff ((P.horn A v).ray i) (A.fits v P.wf i)
   (P.quay_floor A h v i) w (P.kit.coord I ∘ y)
 refine hr.trans (forall_congr' fun hue=>forall_congr' fun _=>?_)
 rw [show (P.kit.coord I ∘ y)=fun a=>stave P.kit.b (y a) by
   ext; simp [Kit.coord,stave]]
 rw [Scenery.quay,← (A.P v).ink_coord,xray_flat]
 rfl
variable [Finite T] {S:P.Shape} {s:Voice S}
   {g:R.Hom S} {a:P.frame.Cmd r} {f:P.BandRead T I s}
variable (P) in
abbrev audibleTapes (x:P.Ore R) (g:R.Hom S) (f:P.BandRead T I s):=
 fun i j=>(P.kit.coord I).symm (f (s.code (P.hear x g i)) j)
variable (hp:p∈P.primes)
include hp
lemma Relay.klaxon (e:P.Relay g a (P.siren A f X)) (x:P.Ore R) (v:FinEmb P.K p):
   P.earshot x a v=P.klaxon A X v P.scanTime
     (fun i j=>P.kit.coord I (P.audibleTapes x g f i j)):=by
 simp only [audibleTapes,AddEquiv.apply_symm_apply]
 rw [e.heard hp,siren_emb]
 change (((P.klaxon A X v 0 f).shift _).retime _).pull _=_
 rw [Scenery.klaxon_shift,zero_add,Scenery.klaxon_retime,mul_comm,
   Scenery.klaxon_pull]
 rfl
variable [Laws P.theater.P] (h:A.sea I≤X)
include h
lemma Relay.sees (e:P.Relay g a (P.siren A f X))
   (D:P.Trial A x T) (seen:D.Sees a):
   D.val (P.audibleTapes x g f)∈X D.c:=by
 rw [Trial.Sees,e.klaxon hp] at seen
 have hear:=(P.checks A (A.fits _ P.wf) _ _).forces D.att seen D.seat
 exact (P.reads h (P.audibleTapes x g f · D.seat) _ _).mp hear _ _ D.mem
lemma Relay.free (e:P.Relay g a (P.siren A f X))
   (b:P.frame.Cmd r)
   (read:∀ D:P.Trial A x T,D.Sees b→D.val (P.audibleTapes x g f)∈X D.c):
   P.Bonus x p b a:=by
 have:Probing P.script.P:=(‹Laws P.theater.P›).toProbing
 intro v
 obtain ⟨w,k⟩:=attest (P.floor x) v (P.earshot x b v)
 rw [e.klaxon hp]
 refine (P.checks A (A.fits v P.wf) _ _).free k (fun j =>
   (P.reads h (P.audibleTapes x g f · j) v w).mpr (fun i hue hm=>?_))
 exact read ⟨⟨v,i⟩,w,_,k,hue,hm,j⟩ (fun _=>id)
end Production
end EllipticRank.Casting
-- OAI.NumberTheory.EllipticRank.Arrow.Concert
namespace EllipticRank.Casting.Performance
open RankCircuits NSA Growth
open Gate Gems Arrow
open HX Obj
variable (z:Performance) [z.Airy] (m:FQ.Mill z.input)
abbrev Key:=Housing.Action.Key z.env z.stock
section
open Transfer.Prog Housing
private abbrev he112:=push Unit (fun _=>Housing.Env) _ empty z.env
private abbrev hs112:=push _ (fun q=>Stock q.2.d) _ (he112 z) z.stock
private theorem add112 (F:∀ {d},Stock d→Type) (P:∀ {d} (t:Stock d),F t→Prop)
    (g:∀ {d} (t:Stock d),F t→F t→F t)
    (a b:readType _ (fun q=>F q.2) (hs112 z))
    : let w:=push _ (fun q=>F q.1.2) _ (push _ (fun q=>F q.2) _ (hs112 z) a) b
      readProp _ (fun q=>P q.1.1.2 (g q.1.1.2 q.1.2 q.2)) w →
      ∀ {f:Fits _ (fun q=>F q.1.1.2) (fun q=>g q.1.1.2 q.1.2 q.2) w (readType _ (fun q=>F q.2) (hs112 z))},
      readProp _ (fun q=>P q.1.2 q.2) (push _ (fun q=>F q.2) _ (hs112 z) (read _ _ _ w _ f)):=by
  intro w h f
  obtain ⟨j,t,r⟩:=exists_rep_hy z.env
  have m:=models_push Unit (fun _=>Housing.Env) _ empty z.env _ _ (@models_empty j) r
  obtain ⟨k,u,p⟩:=(rep_readType _ (fun q=>Stock q.2.d) _ _ m).exists_rep z.stock
  have l:=models_push _ (fun q=>Stock q.2.d) _ _ z.stock _ _ (m.reidx k) p
  have e:=rep_readType _ (fun q=>F q.2) _ _ l
  obtain ⟨i,x,hx⟩:=e.exists_rep a
  obtain ⟨o,y,hy⟩:=(e.reidx i).exists_rep b
  have c:=(l.reidx i).reidx o
  have v:=models_push _ (fun q=>F q.1.2) _ _ b _ _ (models_push _ (fun q=>F q.2) _ _ a _ _ c (hx.reidx o)) hy
  exact (tr_readProp _ (fun q=>P q.1.2 q.2) _ _ (models_push _ (fun q=>F q.2) _ _ _ _ _ c
    (rep_read _ _ _ _ _ f _ v))).mpr ((tr_readProp _ _ _ _ v).mp h)
end
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 1200000 in
def concert:Housing.Action z.env z.stock (z.hall m):=
 ⟨z.button m,z.play m,z.legal_button m,z.legal_play m,z.button_id m,z.button_mul m,
  (fun {a b} ha hb h=>z.button_add m ha hb
   (add112 z (@Housing.Stock.Scalar) (@Housing.Scalar) (fun _ x y=>x+y) a b h)),
  (fun {a b} ha hb h=>z.play_sum m ha hb
   (add112 z (@Housing.Stock.Table) (@Housing.Gate) (fun _ x y=>x+y) a b h)),
  z.play_post m,z.play_pre m,z.play_missing m,z.play_square m⟩
abbrev strike:=(z.concert m).atKey
set_option synthInstance.maxSize 2048 in
theorem strike_lane (k:z.Key) (a):
    (z.channel m a).comp (z.strike m k) = (z.strike m k).comp (z.channel m a):=
  match k with
  | .inl u=>z.button_lane m u a
  | .inr t=>z.play_lane m t a
set_option synthInstance.maxSize 2048 in
theorem strike_keeps (k:z.Key) {u} (sharp:z.Sharp u):
    let X:=z.line m (z.mask u)
    ((z.strike m k).prod (z.strike m k)).image X ≤ X:=
  match k with
  | .inl s=>z.button_keeps m s sharp
  | .inr t=>z.play_keeps m t sharp
set_option synthInstance.maxSize 2048 in
private theorem wire_zero (i):
    m.ht ((z.hall m).byMap (z.hall m) i).graph.zone = 0:=by
  apply (m.ht_isWeight.nonneg _).antisymm'
  exact (Hom.weight_byMap i m.ht_isWeight).trans_eq (z.ht_hall m)
set_option synthInstance.maxSize 2048 in
theorem ht_strike (k:z.Key):
    m.ht (z.strike m k).graph.zone = 0:=by
  cases k with
  | inl u =>
    change m.ht (z.button m u).graph.zone = 0
    unfold button; split
    · exact z.wire_zero m _
    · exact z.wire_zero m 0
  | inr a =>
    change m.ht (z.play m a).graph.zone = 0
    by_cases ha:z.Valid a
    · rw [z.graph_play m ha]
      apply (m.ht_isWeight.nonneg _).antisymm'
      change m.ht (z.inscription m _) ≤ 0
      have u:=z.ht_inscription m (z.gate a)
      erw [z.cost_gate a] at u
      exact Scale.R.le_iff.mpr u
    · rw [z.play_invalid m ha]
      exact z.wire_zero m 0
end EllipticRank.Casting.Performance
-- OAI.NumberTheory.EllipticRank.Ambient.Lighthouse.Coriolis
namespace EllipticRank.Casting
open RankCircuits Square
open NumberField WPrism DeskTheory Gate Gems FQ Spectrum
open Atlas.Chip
namespace Production.Trial
variable {P:Production} {p:Nat.Primes} {A:P.Port p}
   {R:P.Shape} {x:P.Ore R} {T:Type}
   (D:P.Trial A x T)
abbrev ray:=(P.horn A D.c.v).ray D.c.i
set_option maxRecDepth 5000 in
lemma post [PrismAPI] {s:Stamp} (l:s.b≤P.bar)
   (safe:P.Safe s D.c)
   (i:(P.floor x).I)
   {σ:Gal(P.K/ℚ)} {f:((P.floor x).desk i).1→𝓞 P.K}
   (tag:∀ r,((P.floor x).desk i).2.Tagged (Frost.entry P.n (P.core s r) σ) f):
   (D.c.room s).Posted D.ray D.w σ (f ∘ (P.floor x).sym i):=by
 unfold Cabin.Posted Cabin.beta B
 by_cases t:D.c.Lit s
 · obtain ⟨r,y⟩:=safe t
   let j:=D.ray.c.scale (rho p (D.c.room s).j)
   have h:A.g.At (P.core s r).toBand D.c.i (D.c.room s).j:=by
     rw [slot_lap t l,lap_of_sub (P.core_le r) y]
     exact Mesh.lap_at y
   rw [room_on t,wave_tag]
   exact ((D.att.carry i).comp f).tag (D.ray.E.slab_cell j)
     ⟨j.a,j.b,subset_rfl⟩ (tag r ⟨p,D.c.v⟩ _ _ h)
 · simp [room_off t]
end Production.Trial
end EllipticRank.Casting
-- OAI.NumberTheory.EllipticRank.Ambient.Menu.Placard
namespace EllipticRank.Casting
open RankCircuits Square
namespace Placard
def set (b ε:ℝ):=Set.Icc ⌊-b / ε⌋ ⌊b / ε⌋
instance (b ε:ℝ):Finite (set b ε):=by unfold set; infer_instance
variable {b ε x y:ℝ}
def box (e:0 < ε) (h : |x|≤b):set b ε:=
 ⟨⌊x / ε⌋,Int.floor_mono (by gcongr; exact (abs_le.mp h).1),
  Int.floor_mono (by gcongr; exact (abs_le.mp h).2)⟩
theorem approx {bx : |x|≤b} {by_ : |y|≤b} {e:0 < ε}
   (h:box e bx=box e by_):x≤y+ε:=by
 rw [← div_le_div_iff_of_pos_right e,add_div,div_self e.ne']
 apply (Int.lt_floor_add_one _).le.trans
 rw [show ⌊x / ε⌋=⌊y / ε⌋ from congrArg Subtype.val h]
 gcongr
 exact Int.floor_le _
variable (z:Scenery)
abbrev R:=set ((z.n:ℝ)^2) z.tix
abbrev Lot:={a:z.Col | commonPrice a < (z.n:ℝ)^2}
instance:Finite (Lot z):=
 (baskets ..).to_subtype
abbrev Code:=(z.Lane→R z) × (R z × R z) × (R z × R z) ×
 (z.Pad→Lot z) × Fin (z.n^2+1)
structure Bid where
 f:Flyer z
 bound:f.Box
 i:z.Item
 print:f.Print i.sku 0
 e : |i.e|≤(z.n:ℝ)^2
 h : |i.h|≤(z.n:ℝ)^2
variable {z}
def code (x:Bid z):Code z:=
 (fun a=>box z.tix_pos (x.bound.width a),
  (box z.tix_pos x.bound.a,box z.tix_pos x.bound.b),
  (box z.tix_pos x.e,box z.tix_pos x.h),
  fun j=>⟨x.f.A j,x.bound.price j⟩,
  ⟨x.f.s.m z.n,Nat.lt_succ_of_le (by exact_mod_cast x.bound.order)⟩)
theorem cover {x y:Bid z} (h:code y=code x):
   x.f.Print y.i.sku z.tix∧x.i.e≤y.i.e+z.tix∧y.i.h≤x.i.h+z.tix:=by
 simp only [code,Prod.mk.injEq,Fin.mk.injEq] at h
 obtain ⟨w,⟨a,b⟩,⟨en,ht⟩,cols,m⟩:=h
 refine ⟨⟨fun i=>?_,?_⟩,approx en.symm,approx ht⟩
 · exact ((y.print.width i).trans_eq (add_zero _)).trans (approx (congrFun w i))
 obtain ⟨d,s,ok,u,l,stripes⟩:=y.print.tag
 rw [← m,← show y.f.A=x.f.A from
   funext fun j=>congrArg Subtype.val (congrFun cols j)]
 refine ⟨d,s,ok,?_,?_,stripes⟩
 · exact (u.trans_eq (add_zero _)).trans (approx a)
 · linarith [approx b.symm]
def program (z:Scenery) (b:ℕ):Program where
 toScenery:=z
 bits:=b
 U:=Set.range (@code z)
 item c:=c.property.choose.i
theorem works (z:Scenery) (b:ℕ):(program z b).Retail:=by
 intro f h i pf e t
 let x:Bid z:=⟨f,h,i,pf,e,t⟩
 let c:Set.range (@code z):=⟨code x,x,rfl⟩
 exact ⟨c,cover (x:=x) c.property.choose_spec⟩
end Placard
open NSA
theorem choreography [Spectrum.WAPI]:
   Choreography (fun z=>(Truth (mh (z) (fun z=>z.Retail)))):=by
 intro z _
 obtain ⟨j,S,B,u,v⟩:=pair_rep_hy z runbits
 let W:=fun i=>Placard.program (S i) (B i)
 have w:=rep_germ j W
 refine ⟨germ j W,(mr8 w Program.toScenery).unique u,(mr8 w Program.bits).unique v,?_⟩
 exact (rep_truth (mr8 w (fun q=>q.Retail))).mpr (Filter.Eventually.of_forall fun _=>Placard.works _ _)
end EllipticRank.Casting
-- OAI.NumberTheory.EllipticRank.Ambient.Offers.OffBook
namespace EllipticRank.Casting
open RankCircuits Square
open NSA Growth ScaleSeq
open scoped Performance
abbrev Ceiling:=View.high.level
namespace Playhouse
variable (z:Playhouse)
class OffBook:Prop where
  pitch:Pitch.On (mh (z.p) (fun P=>P.dial))
  score:(Truth (mh (z.p) (fun P=>Score P.theater.P P.K0)))
  retail:(Truth (mh (z.p) (fun P=>P.toProgram.Retail)))
  ink:(Truth (mh (z.p) (fun P=>P.Inked)))
set_option synthInstance.maxSize 2048 in
theorem off_book [Spectrum.WAPI] (h:Provisions z.p) (retail:(Truth (mh (z.p) (fun P=>P.toProgram.Retail)))):
    z.OffBook:=by
  refine ⟨h.pitch,?_,retail,h.ink⟩
  obtain ⟨j,a,w⟩:=exists_rep_hy z.p
  have t:=(rep_truth (mr8 w (fun P=>P.toScenery.Privileges))).mp h.privileges
  exact (rep_truth (mr8 w (fun P=>Score P.theater.P P.K0))).mpr
    (t.mono fun _ k=>k.score)
section
variable [z.OffBook]
theorem pitch:Pitch.On (mh (z.p) (fun P=>P.dial)):=OffBook.pitch
theorem score:(Truth (mh (z.p) (fun P=>Score P.theater.P P.K0))):=OffBook.score
theorem retail:(Truth (mh (z.p) (fun P=>P.toProgram.Retail))):=OffBook.retail
theorem ink:(Truth (mh (z.p) (fun P=>P.Inked))):=OffBook.ink
end
abbrev high:=z.raw .high
abbrev k:=z.high.k
abbrev kit:=z.high.kit
abbrev n:=z.high.n
abbrev bar:=z.high.bar
abbrev K0:=z.high.K0
abbrev primes:=z.high.primes
abbrev Col:=z.high.branch
abbrev Pod:=(z.showing .high).Pad
instance:HFinite z.Pod:=by let P:=z.p; infer_instance
theorem pods:(hcard z.Pod:(fixed Real)) = Ej 14:=
  by
    change (hcard (z.showing .high).Pad:(fixed Real)) = _
    rw [(z.showing .high).card_pad,← EjN_cast 14]
    exact congrArg (fun n:(fixed Nat)=>(n:(fixed Real))) z.pad
instance pod_small (v:View):v.level.Small z.Pod:=
  ⟨inferInstance,by
    rw [z.pods]
    have e:EjS 14 < EjS 17:=by
      intro t
      exact Ej_gap (show 14 < 17 by decide) (Grow.change (Grow.change (EjS_cmp 17).2 t) (EjS_cmp 14).1)
    exact Scale.Mod.mono (EjS_cmp 14).2 (e.le.trans v.range.1)⟩
instance pod_small_high:Ceiling.Small z.Pod:=z.pod_small .high
instance pod_small_mid:View.mid.level.Small z.Pod:=z.pod_small .mid
theorem facts:
    z.bar = StageSize.R.v ∧ (z.n:(fixed Real)) = Q 1000000000 ∧
    (hcard z.sound.L:(fixed Real)) ≤ Cloud 640000000 ∧
    10^12 ≤ z.K0 ∧ (OAI.NumberTheory.RankCircuits.Growth.Grow 2 z.K0 1):=
  ⟨z.sound.facts.1,z.sound.facts.2.1,z.sound.facts.2.2.1,z.size.bound_K0⟩
def master:=z.bar^2
end Playhouse
end EllipticRank.Casting
-- OAI.NumberTheory.EllipticRank.Ambient.Rehearsal
namespace EllipticRank.Casting
open RankCircuits Square
open NSA Growth ScaleSeq
variable [Spectrum.WAPI]
omit [Spectrum.WAPI] in
private theorem read112.{u,v} {A:Type u} {s:Hy A} (F:A→Type v) (f:∀ a,F a)
    {I:Obj.{v}} (e:I=mh s F)
    {j:ShelfModel.Stage} {a:ShelfModel.Sample→A} (h:Rep j s a):
    Rep j (readH s F f e) (fun i=>f (a i)):=by
  have d:∃ k,∃ b:ShelfModel.Sample→A,Rep k s b ∧
      Rep k (readH s F f e) (fun i=>f (b i)):=by
    have hex:∃ x:I,∃ k,∃ b:ShelfModel.Sample→A,Rep k s b ∧
        Rep k x (fun i=>f (b i)):=by
      have hi:Rep j I (fun i=>F (a i)):=e.symm ▸ mr8 h F
      obtain ⟨x,hx⟩:=hi.exists_represented (fun i=>f (a i))
      exact ⟨x,j,a,h,hx⟩
    exact hex.choose_spec
  obtain ⟨k,b,hb,hf⟩:=d
  refine Eq.trans hf ?_
  change GermKit.G.map (fun z=>GermKit.D.mk (F z) (f z)) (GermKit.g k b) =
    GermKit.G.map (fun z=>GermKit.D.mk (F z) (f z)) (GermKit.g j a)
  rw [← rep_hy.mp hb,← rep_hy.mp h]

open Transfer.Prog Housing in
set_option maxHeartbeats 680000 in
theorem playhouse_veto (z:Playhouse) (h:Provisions z.p):
    Geo.Veto (Ej 20) (z.showing .high).env (z.showing .high).stock:=by
  refine @veto_match _ _ _ _ _ (@h.premises.veto) ?_ ?_
  · exact mc8 z.p (fun x=>x.toScenery) (fun s=>s.dial.toEnv)
  obtain ⟨j,a,w⟩:=exists_rep_hy z.p
  have b:=mr8 w (fun P=>P.toScenery)
  have v:=@h.premises.veto
  generalize_proofs at v
  have q:=read112 (fun s:Scenery=>Stock s.dial.d) (fun s=>s.stock)
    (I:=Stencil.Stocks (mh (sceneOf z.p) (fun s=>s.dial.toEnv))) (by assumption) b
  have r:Rep j (z.showing .high).stock (fun i=>(a i).stock):=
    rep_read (Σ _:Unit,Production) (fun t=>Stock t.2.dial.d) (fun t=>t.2.stock)
      _ (Stencil.Stocks (z.showing .high).env) _ (fun i=>⟨(),a i⟩)
      (models_push Unit (fun _=>Production) (fixed Production) Transfer.Prog.empty z.p
        (fun _=>()) a models_empty w)
  apply (tr_readProp _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _
    (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ models_empty
      (mr8 b (fun s=>s.dial.toEnv))) q) (mr8 w (fun P=>P.dial.toEnv))) r)).mpr
  exact Filter.Eventually.of_forall fun i=>by rfl
def Virtuosity (P:Hy Program→Prop):Prop:=
  ∀ z:Playhouse,Provisions z.p→P (pamphlet z.p) →
    ∃ b:Showpiece z,b.Ready∧(∃ t,b.Signed t)∧Gauges (b.plates .mid .big)
set_option synthInstance.maxSize 2048 in
theorem premiere (geo:Geo.Goal) (gate:Gate.Audience) (host:Hospitality)
    (fees : ∃ K0,10^12≤K0∧Uniform K0)
    (ready:Oracle.Ready) (mill:FQ.Delivery)
    {P:Hy Program→Prop} (plan:Choreography P) (skill:Virtuosity P):
    Delivered:=by
  obtain ⟨K0,lo,uni⟩:=fees
  refine ⟨K0,lo,?_⟩
  intro a cost i
  obtain ⟨s,pre,h⟩:=premises geo host uni a cost i
  obtain ⟨q,rfl,bits,goods⟩:=plan s pre
  obtain ⟨p,e,ink⟩ : ∃ p,pamphlet p=q∧(Truth (mh (p) (fun p=>p.Inked))):=by
    obtain ⟨j,b,w⟩:=exists_rep_hy q
    have m:=mr8 w (fun q=>q.toScenery)
    have d:=(rep_truth (mr8 m (fun s=>s.Privileges))).mp pre.privileges
    obtain ⟨v,_,g⟩:=reindex_of_eventually d
    choose P hp hk using fun i=>booking gate (b (v i)) (g i).house
    have t:=rep_germ v.stage P
    refine ⟨germ v.stage P,?_,?_⟩
    · exact ((mr8 t (fun x=>x.toProgram)).eq_iff (w.reidx v)).mpr
        (Filter.Eventually.of_forall hp)
    exact (rep_truth (mr8 t (fun x=>x.Inked))).mpr (Filter.Eventually.of_forall hk)
  have scene:sceneOf p=(mh (q) (fun q=>q.toScenery)):=by
    subst q
    exact (mc8 p (fun x=>x.toProgram) (fun y=>y.toScenery)).symm
  have supplies:Provisions p:=by
    refine ⟨scene.symm ▸ pre,?_,ink⟩
    rw [←runbits_succ]
    have:(mh (p) (fun p=>p.bits))=(mh (q) (fun q=>q.bits)):=by
      subst q
      exact (mc8 p (fun x=>x.toProgram) (fun y=>y.bits)).symm
    rw [this,bits]
  let z:=supplies.playhouse ready mill
  obtain ⟨b,R,S,G⟩:=skill z supplies (show P (pamphlet p) by rwa [e])
  refine ⟨z,b,Soundstage.match_of_stage ?_,⟨R,S,playhouse_veto z supplies⟩,G⟩
  change snapshot (sceneOf p)=_
  rwa [scene]
end EllipticRank.Casting
-- OAI.NumberTheory.EllipticRank.Arrow.Recital
namespace EllipticRank.Casting.Performance
open RankCircuits NSA Growth
open Gate Gems Arrow
open HX Obj
variable (z:Performance) [z.Airy] (m:FQ.Mill z.input)
private theorem rect_lane (i j k):
  ((z.returnTo m i).comp (z.solo m j)).Links (z.strike m k) (z.strike m k):=by
 obtain ⟨a,e⟩:=z.proj_lane i j
 unfold returnTo solo
 erw [← byMap_comp (z.hall m) (z.booth m) (z.hall m) (z.pick j) (z.poke i),← e]
 exact z.strike_lane m k a
theorem stable_rect:
  (z.concert m).Stable (z.returnTo m 0).range:=by
 intro k
 rw [Hom.image_le_iff]
 intro x hx
 obtain ⟨x,rfl⟩:=Hom.mem_range.mp hx
 rw [Hom.mem_range]
 have h:=(z.rect_lane m 0 0 k).app (z.returnTo m 0 x)
 simp only [Hom.comp_apply,solo_return] at h
 exact ⟨_,h⟩
def recital:Housing.Action z.env z.stock (z.booth m):=
 (z.concert m).pullback _ (z.return_mono m 0) (z.stable_rect m)
abbrev act:=(z.recital m).atKey
private theorem link_zero (k):
  (z.returnTo m 0).Links (z.act m k) (z.strike m k):=by
 unfold Hom.Links
 apply Hom.ext;intro x
 simpa only [Hom.comp_apply,act,recital] using (z.concert m).apply_pullback _ (z.return_mono m 0) (z.stable_rect m) k x
theorem link_pick (i k):
  (z.solo m i).Links (z.strike m k) (z.act m k):=
 (z.link_zero m k).of_comp_mono (z.return_mono m 0) (z.rect_lane m 0 i k)
private theorem simplify {X:m.C.Obj} (f:(HX.Hom (z.booth m) (X))) (i):
  (f.comp (z.solo m i)).comp (z.returnTo m i)=f:=by apply Hom.ext;intro x;rw [Hom.comp_apply,Hom.comp_apply,solo_return]
theorem link_poke (i k):
  (z.returnTo m i).Links (z.act m k) (z.strike m k):=by
 rw [← z.simplify m (z.returnTo m i) 0]
 exact (z.rect_lane m i 0 k).comp (z.link_zero m k)
theorem link_strut (M k):
  ((z.booth m).byMap (z.booth m) (z.strut M)).Links (z.act m k) (z.act m k):=by
 rw [← z.simplify m ((z.booth m).byMap (z.booth m) (z.strut M)) 0]
 refine Hom.Links.comp ?_ (z.link_zero m k)
 apply (z.link_zero m k).of_comp_mono (z.return_mono m 0)
 obtain ⟨a,e⟩:=z.block_lane 0 0 M
 unfold returnTo solo
 erw [← byMap_comp (z.hall m) (z.booth m) (z.booth m) (z.pick 0) (z.strut M),
  ← byMap_comp (z.hall m) (z.booth m) (z.hall m) _ (z.poke 0),← e]
 exact z.strike_lane m k a
theorem ht_act (k):m.ht (z.act m k).graph.zone=0:=
 le_antisymm
  (((z.link_pick m 0 k).weight_epi (z.solo_epi m _) m.ht_isWeight).trans_eq (z.ht_strike m k))
  (m.ht_isWeight.nonneg _)
theorem recital_active {a tol} (h:z.Ready tol a) (nn:0≤tol) (mod:z.G.Mod tol):
  ((z.recital m).gate a).ker.dim≤z.G.res tol * (z.booth m).dim:=by
 have l:=Hom.Links.many_pi z.Pad (fun i=>z.link_pick m i (.inr a)) (z.legal_solo m)
 have e:=l.kernel (z.solos_bijective m)
 rw [Hom.kernel_many,card_pad] at e
 change (z.play m a).ker.dim=_ * ((z.recital m).gate a).ker.dim at e
 apply le_of_mul_le_mul_right _ z.pad_pos_res
 rw [mul_comm _ (z.G.res _),← e,mul_assoc,mul_comm _ (z.G.res _),dims_booth]
 exact z.play_active m h nn mod
end EllipticRank.Casting.Performance
-- OAI.NumberTheory.EllipticRank.Ambient.Offers.Advert
namespace EllipticRank.Casting
open RankCircuits Square
open NSA Growth ScaleSeq
open scoped Performance
def Playhouse.Adverts (z:Playhouse):Obj:=
 (tyH (z.p) (fun P=>Flyer P.toScenery))
abbrev Advert (z:Playhouse):=z.Adverts.El
namespace Advert
variable {z:Playhouse} (f:Advert z)
section
open ShelfModel
universe u v
variable {A:Type u}
private theorem some_inj {q r:GermKit.G A}
  (h:GermKit.G.map some q=GermKit.G.map some r):q=r:=by
  obtain ⟨j,x,y,ex,ey⟩:=GermKit.pair_surj q r
  rw [← ex, ← ey] at h ⊢
  have ht:GermKit.g j (fun i=>some (x i))=GermKit.g j (fun i=>some (y i)):=h
  exact GermKit.geq.mpr ((GermKit.geq.mp ht).mono fun _ e=>Option.some.inj e)

private theorem pr8 {s:Hy A} (F:A→Type v) {I:Obj.{v}} {x:I}
  (e:I=mh s F) {j:Stage} {a:Sample→A}
  {b:∀ i, F (a i)} (hs:Rep j s a) (hx:Rep j x b):
  Rep j (ph s F x e) (fun i=>(⟨a i,b i⟩:Sigma F)):=by
  obtain ⟨he,k,c,hc,hx'⟩:=(pe8 s F x e).choose_spec
  have hs':Rep k s (fun i=>(c i).1):=he ▸ mr8 hc Sigma.fst
  have hk:=Transfer.Prog.models_push A F I (mh s some) x _ _
   (rep_hy.mp (mr8 hs' some)) hx'
  have hj:=Transfer.Prog.models_push A F I (mh s some) x _ _
   (rep_hy.mp (mr8 hs some)) hx
  unfold Transfer.Prog.Models at hk hj
  refine rep_hy.mpr ((rep_hy.mp hc).trans ?_)
  exact some_inj (hk.symm.trans hj)

private theorem ds8 {s:Hy A} {F:A→Type v} {I:Obj.{v}} {x:I} {e:I=mh s F}
 {j:Stage} {a:Sample→Sigma F} (h:Rep j (ph s F x e) a):
 Rep j s (fun i=>(a i).1) ∧ Rep j x (fun i=>(a i).2):=by
 obtain ⟨u,k,b,r,w⟩:=(pe8 s F x e).choose_spec
 refine ⟨u ▸ mr8 h Sigma.fst,Eq.trans w ?_⟩
 exact congrArg (GermKit.G.map (fun q:Sigma F=>GermKit.D.mk _ q.2)) ((rep_hy.mp r).symm.trans (rep_hy.mp h))
private theorem zs8 {B:Type v} {x:Hy A} {y:Hy B} {j:Stage} {a:Sample→A×B}
 (h:Rep j (zipH x y) a):Rep j x (fun i=>(a i).1) ∧ Rep j y (fun i=>(a i).2):=by
 obtain ⟨k,t,u,r,w⟩:=GermKit.pair_surj (germEquiv _ x) (germEquiv _ y)
 have d:=rep_hy.mp h
 rw [zipH,Equiv.apply_symm_apply,←r,←w] at d
 exact ⟨rep_hy.mpr (r.symm.trans (congrArg (GermKit.G.map Prod.fst) d)),
  rep_hy.mpr (w.symm.trans (congrArg (GermKit.G.map Prod.snd) d))⟩
end
open Transfer.Prog ShelfModel
private theorem env8.{u} {A:Type u} {j:Stage} {x:Hy A} {a:Sample→A} (h:Rep j x a):
 Models j (push Unit (fun _=>A) (fixed A) empty x) (fun i=>⟨(),a i⟩):=
 models_push _ _ _ _ _ _ _ models_empty h
private theorem pod8 {j:Stage} {a:Sample→Production} (h:Rep j z.p a):
 Rep j z.Pod (fun i=>(a i).Pad):=mr8 h (fun p=>p.Pad)
private theorem x8:Arr z.Pod (fixed ℝ)=mh z.p (fun P=>P.Pad→ℝ):=by
 obtain ⟨j,t,h⟩:=exists_rep_hy z.p
 exact (rep_arr (pod8 (z:=z) h) (rep_std j ℝ)).unique (mr8 h _)
set_option maxHeartbeats 900000 in
private theorem col8 {j:Stage} {a:Sample→Production} (h:Rep j z.p a):
 Rep j z.Col (fun i=>((a i).K ≃ₐ[ℚ] (a i).K)→Matrix (a i).L (a i).L (a i).K):=by
 have e:=env8 (mr8 h (fun p=>p.toScenery))
 have k:Rep j z.k (fun i=>(a i).toStationField):=rep_read _ _ _ _ _ _ _ e
 have l:Rep j z.high.L (fun i=>(a i).L):=rep_readType _ _ _ _ e
 exact rep_arr (rep_readType _ _ _ _ (env8 k)) (rep_readType _ _ _ _
  (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (env8 k) l) l))
private theorem a8:Arr z.Pod z.Col=mh z.p (fun P=>P.toScenery.Cols):=by
 obtain ⟨j,t,h⟩:=exists_rep_hy z.p
 exact (rep_arr (pod8 (z:=z) h) (col8 (z:=z) h)).unique (mr8 h _)
def x:(NSA.Arr (z.Pod) ((fixed ℝ))):=(valH (ph z.p (fun P=>Flyer P.toScenery) f rfl) (fun ρ=>⟨_,ρ.2.x⟩) ((x8 (z:=z)).trans (mp8 z.p (fun P=>Flyer P.toScenery) f rfl (fun P=>P.Pad→ℝ)).symm))
def y:(fixed Real):=(mh (ph z.p (fun P=>Flyer P.toScenery) f rfl) (fun ρ=>ρ.2.y))
def s:Slot:=(mh (ph z.p (fun P=>Flyer P.toScenery) f rfl) (fun ρ=>ρ.2.s))
def A:(NSA.Arr (z.Pod) (z.Col)):=(valH (ph z.p (fun P=>Flyer P.toScenery) f rfl) (fun ρ=>⟨_,ρ.2.A⟩) ((a8 (z:=z)).trans (mp8 z.p (fun P=>Flyer P.toScenery) f rfl (fun P=>P.toScenery.Cols)).symm))
private abbrev xx (x:Arr z.Pod (fixed ℝ)):=ph z.p (fun P=>P.Pad→ℝ) x (x8 (z:=z))
private abbrev xy (x:Arr z.Pod (fixed ℝ)) (y:Hy ℝ) (s:Slot):=zipH (zipH (xx (z:=z) x) y) s
private lemma xy8 {B:Type 1} (x:Arr z.Pod (fixed ℝ)) (y:Hy ℝ) (s:Slot) (g:Production→B):
 mh (xy (z:=z) x y s) (fun q=>g q.1.1.1)=mh z.p g:=
 (mapH_fst (zipH (xx (z:=z) x) y) s (fun q=>g q.1.1)).trans ((mapH_fst (xx (z:=z) x) y (fun q=>g q.1)).trans (mp8 z.p (fun P=>P.Pad→ℝ) x (x8 (z:=z)) g))
private abbrev arg8 (s:Slot) (x:Arr z.Pod (fixed ℝ)) (y:Hy ℝ) (A:Arr z.Pod z.Col):=
 ph (xy (z:=z) x y s) (fun q=>q.1.1.1.toScenery.Cols) A
  ((a8 (z:=z)).trans (xy8 (z:=z) x y s (fun P=>P.toScenery.Cols)).symm)
def mk (s:Slot) (x:(NSA.Arr (z.Pod) ((fixed ℝ)))) (y:(fixed Real)) (A:(NSA.Arr (z.Pod) (z.Col))):
  Advert z:=
 readH (arg8 (z:=z) s x y A) (fun q=>Flyer q.1.1.1.1.toScenery) (fun q=>⟨q.1.1.1.2,q.1.1.2,q.1.2,q.2⟩)
  (by exact ((mp8 (xy (z:=z) x y s) (fun q=>q.1.1.1.toScenery.Cols) A ((a8 (z:=z)).trans (xy8 (z:=z) x y s (fun P=>P.toScenery.Cols)).symm) (fun q=>Flyer q.1.1.1.toScenery)).trans
   (xy8 (z:=z) x y s (fun P=>Flyer P.toScenery))).symm)
section
variable (s:Slot) (x:(NSA.Arr (z.Pod) ((fixed ℝ)))) (y:(fixed Real)) (A:(NSA.Arr (z.Pod) (z.Col)))
set_option maxHeartbeats 2000000 in
private lemma unpack8:(mk s x y A).x=x∧(mk s x y A).y=y∧(mk s x y A).s=s∧(mk s x y A).A=A:=by
 obtain ⟨j,t,h⟩:=exists_rep_hy (arg8 (z:=z) s x y A)
 have ⟨b,ha⟩:=ds8 h
 have ⟨c,hs⟩:=zs8 b
 have ⟨d,hy⟩:=zs8 c
 have ⟨p,hx⟩:=ds8 d
 have r:Rep j (mk s x y A) (fun i=>(⟨(t i).1.1.1.2,(t i).1.1.2,(t i).1.2,(t i).2⟩:Flyer (t i).1.1.1.1.toScenery)):=by
  unfold mk
  generalize_proofs
  exact read112 _ _ _ h
 have w:=pr8 (s:=z.p) (fun P=>Flyer P.toScenery) (I:=z.Adverts) (x:=mk s x y A) rfl p r
 refine ⟨?_,(mr8 w (fun q=>q.2.y)).unique hy,(mr8 w (fun q=>q.2.s)).unique hs,?_⟩
 · exact (read112 (s:=ph z.p (fun P=>Flyer P.toScenery) (mk s x y A) rfl) (fun q=>q.1.Pad→ℝ) (fun q=>q.2.x) (I:=Arr z.Pod (fixed ℝ))
    ((x8 (z:=z)).trans (mp8 z.p (fun P=>Flyer P.toScenery) (mk s x y A) rfl (fun P=>P.Pad→ℝ)).symm) w).unique hx
 · exact (read112 (s:=ph z.p (fun P=>Flyer P.toScenery) (mk s x y A) rfl) (fun q=>q.1.toScenery.Cols) (fun q=>q.2.A) (I:=Arr z.Pod z.Col)
    ((a8 (z:=z)).trans (mp8 z.p (fun P=>Flyer P.toScenery) (mk s x y A) rfl (fun P=>P.toScenery.Cols)).symm) w).unique ha
@[simp] theorem x_mk:(mk s x y A).x=x:=(unpack8 s x y A).1
@[simp] theorem y_mk:(mk s x y A).y=y:=(unpack8 s x y A).2.1
@[simp] theorem s_mk:(mk s x y A).s=s:=(unpack8 s x y A).2.2.1
@[simp] theorem A_mk:(mk s x y A).A=A:=(unpack8 s x y A).2.2.2
end
private abbrev aux8:=ph z.p (fun P=>Flyer P.toScenery) f rfl
private lemma rx8 {j:Stage} {a:Sample→Σ P:Production,Flyer P.toScenery} (w:Rep j f.aux8 a):
 Rep j f.x (fun i=>(a i).2.x):=
 read112 (s:=f.aux8) (fun q=>q.1.Pad→ℝ) (fun q=>q.2.x) (I:=Arr z.Pod (fixed ℝ))
  ((x8 (z:=z)).trans (mp8 z.p (fun P=>Flyer P.toScenery) f rfl (fun P=>P.Pad→ℝ)).symm) w
def Fit:=
 (∀ j,0≤f.x j∧f.x j≤z.master)∧
  0≤f.y∧f.y≤z.master∧
  f.s.t≤z.master∧f.s.b≤z.master∧f.s.a⁻¹≤z.master∧
  ∀ j,z.high.priceB (f.A j)≤z.master
def total:(fixed Real):=(mh (ph z.p (fun P=>Flyer P.toScenery) f rfl) (fun ρ=>∑ j,ρ.2.x j))
def earn:=f.total+f.y - f.s.mu
namespace Fit
variable {f} (h:f.Fit)
include h
theorem range (j):0≤f.x j∧f.x j≤z.master:=h.1 j
theorem span:
  0≤f.y∧f.y≤z.master∧
   f.s.t≤z.master∧f.s.b≤z.master∧f.s.a⁻¹≤z.master:=
 ⟨h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1,h.2.2.2.2.2.1⟩
theorem price (j):z.high.priceB (f.A j)≤z.master:=h.2.2.2.2.2.2 j
set_option maxHeartbeats 950000 in
theorem total:0≤f.total∧f.total≤hcard z.Pod * z.master:=by
 obtain ⟨j,a,w⟩:=exists_rep_hy f.aux8
 have p:Rep j z.p (fun i=>(a i).1):=(ds8 w).1
 have m:Rep j z.bar (fun i=>(a i).1.bar):=rep_read _ _ _ _ _ _ _ (env8 (mr8 p (fun t=>t.toScenery)))
 have d:=pod8 (z:=z) p
 have r:=f.rx8 w
 have u:Rep j z.master (fun i=>(a i).1.bar^2):=by
  simp only [Playhouse.master,pow_two]
  exact pm m m
 have l:=Transfer.tr_all z.Pod (fun i=>(a i).1.Pad) (fun x=>0≤f.x x∧f.x x≤z.master)
  (fun i x=>0≤(a i).2.x x∧(a i).2.x x≤(a i).1.bar^2) d (by
   intro x q y hy
   have e:=rep_ieval (d.reidx q) (rep_std _ ℝ) (r.reidx q) hy
   exact Transfer.tr_and _ _ _ _ (ple (pz _) e) (ple e (u.reidx q)))
 have t:=mr8 w (fun b=>∑ k,b.2.x k)
 apply (Transfer.tr_and _ _ _ _ (ple (pz _) t) (ple t (pm (phnat (rep_hcard d)) u))).mpr
 refine (l.mp h.1).mono fun i v=>⟨Finset.sum_nonneg fun k _=>(v k).1,?_⟩
 exact (Finset.sum_le_sum (fun k _=>(v k).2)).trans_eq (by simp [Nat.card_eq_fintype_card])
theorem earnings:
  View.mid.level.Mod f.total∧View.mid.level.Mod f.earn:=by
 have u:View.mid.level.Mod z.master:=by
  obtain ⟨_,_,_,r,t,g⟩:=(z.raw .mid).gaps
  exact (r.mono (t.trans g).le).pow 2
 have b:View.mid.level.Mod (hcard z.Pod):=by
  rw [z.pods]
  have e:EjS 14<EjS 17:=fun k=>Ej_gap (by decide:14<17) (((EjS_cmp 17).2.change k).change (EjS_cmp 14).1)
  exact Scale.Mod.mono (EjS_cmp 14).2 e.le
 have m:View.mid.level.Mod f.total:=(b.mul u).of_between h.total.1 h.total.2
 exact ⟨m,(m.add (u.of_between h.span.1 h.span.2.1)).sub
  ((u.of_between f.s.t_pos.le h.span.2.2.1).mul (View.mid.level.mod_one.of_between f.s.ell_pos.le f.s.ell_lt.le))⟩
end Fit
end Advert
end EllipticRank.Casting
-- OAI.NumberTheory.EllipticRank.Ambient.Offers.Almanac
namespace EllipticRank.Casting
open RankCircuits Square
open NSA Growth ScaleSeq
open scoped Performance
namespace Playhouse
variable (z:Playhouse)
def fader:(fixed Real):=(mh (z.p) (fun P=>(P.N:ℝ)))
def dialG:(fixed Real):=(mh (z.p) (fun P=>(P.dial.I.G:ℝ)))
def fold:(fixed Real):=(mh (z.p) (fun P=>P.fold))
def trim:(fixed Real):=(mh (z.p) (fun P=>P.trim))
def tix:(fixed Real):=(mh (z.p) (fun P=>P.tix))
def widthTape:(fixed Real):=(mh (z.p) (fun P=>P.dial.width))
def frost:(fixed Real):=(mh (z.p) (fun P=>P.dial.s))
variable [z.OffBook]
private lemma ip8 {j:ShelfModel.Stage} {x:Hy ℝ} {a:ShelfModel.Sample→ℝ}
 (h:Rep j x a) (k:ℕ):Rep j (x⁻¹^k) (fun i=>(a i)⁻¹^k):=by
 have g:Rep j x⁻¹ (fun i=>(a i)⁻¹):=by
  rw [←one_div];simpa only [one_div] using pd (po j) h
 induction k with
 | zero=>simp only [pow_zero];exact po j
 | succ k ih=>simp only [pow_succ];exact pm ih g
theorem fader_eq:z.fader=Ej 75:=by
 have e:mh z.p (fun p=>p.dial.N)=EjN 75:=
  (mc8 z.p (fun p=>p.dial) Gate.Dial.N).symm.trans z.pitch.N
 rw [←EjN_cast,←e]
 obtain ⟨j,t,h⟩:=exists_rep_hy z.p
 exact (mr8 h (fun p=>(p.N:ℝ))).unique (phnat (mr8 h (fun p=>p.dial.N)))
theorem dialG_eq:z.dialG=Ej 55:=by
 have e:=z.pitch.drum.2.2.1
 change mh (mh (mh z.p (fun p=>p.dial)) Gate.Dial.I) Inv.Scale.G=EjN 55 at e
 rw [mc8,mc8] at e
 rw [←EjN_cast,←e]
 obtain ⟨j,t,h⟩:=exists_rep_hy z.p
 exact (mr8 h (fun p=>(p.dial.I.G:ℝ))).unique (phnat (mr8 h (fun p=>p.dial.I.G)))
theorem tape:StageSize.rolls / 2≤z.widthTape∧z.widthTape≤StageSize.rolls:=by
 rw [show z.widthTape=Pitch.W from (mc8 z.p (fun p=>p.dial) Gate.Dial.width).symm.trans z.pitch.width]
 exact Pitch.offset
theorem weather:
  z.fader=Ej 75∧z.dialG=Ej 55∧
  z.fold=z.fader⁻¹ ^ 10∧z.trim=z.fader⁻¹ ^ 100∧
  z.tix=((z.n:(fixed Real))+1)⁻¹^2:=by
 obtain ⟨j,t,h⟩:=exists_rep_hy z.p
 have r:=mr8 h (fun p=>(p.N:ℝ))
 have hn:z.n=mh z.p (fun p=>p.dial.n):=
  z.size.n.trans ((mc8 z.p (fun p=>p.dial) Gate.Dial.n).symm.trans z.pitch.n).symm
 refine ⟨z.fader_eq,z.dialG_eq,(mr8 h (fun p=>p.fold)).unique (ip8 r 10),
  (mr8 h (fun p=>p.trim)).unique (ip8 r 100),?_⟩
 rw [hn]
 exact (mr8 h (fun p=>p.tix)).unique (ip8 (pa (phnat (mr8 h (fun p=>p.dial.n))) (po j)) 2)
private lemma fg8:2≤z.fader∧z.fader^10000≤(z.n:Hy ℝ):=by
 rw [z.fader_eq,z.facts.2.1]
 refine ⟨Ej_two_le _,?_⟩
 have l:Grow (Ej 75) (Ej 75) 1:=Grow.base_of_le le_rfl
 have b:=(l.pow 10000).trans_much (by rw [one_pow];exact (Ej_trigger 75).2.2)
 have k:=(le_abs_self _).trans_lt b.abs_lt
 rw [abs_of_pos (Q_pos _)] at k
 exact k.le.trans (Q_strictMono (by decide:510000001<1000000000)).le
private lemma bound8 (d:Gate.Dial):d.s≤(d.N:ℝ)⁻¹^1000:=by
 have t:1≤(d.N:ℝ):=le_trans (by norm_num) d.N_large
 have p:0<(d.N:ℝ):=zero_lt_one.trans_le t
 have g:1≤d.I.H:=le_trans (by norm_num) d.H_large
 rw [inv_pow,le_inv_comm₀ d.s_pos (pow_pos p _)]
 exact (pow_le_pow_right₀ t (by decide:1000≤10000)).trans (d.N_n.trans
  (d.n_H.trans ((le_self_pow₀ g (by decide:10000≠0)).trans d.H_s)))
theorem frost_small:0 < z.frost∧z.frost≤z.fader⁻¹ ^ 1000:=by
 obtain ⟨j,t,h⟩:=exists_rep_hy z.p
 have a:=mr8 h (fun p=>p.dial.s)
 exact ⟨(plt (pz j) a).mpr (Filter.Eventually.of_forall fun i=>(t i).dial.s_pos),
  (ple a (ip8 (mr8 h (fun p=>(p.N:ℝ))) 1000)).mpr (Filter.Eventually.of_forall fun i=>bound8 (t i).dial)⟩
private lemma ticket8:z.tix≤(z.fader^101)⁻¹∧z.tix≤1:=by
 have l:=z.fg8
 have f:1≤z.fader:=one_le_two.trans l.1
 have e:=one_le_pow₀ (n:=101) f
 have u:1≤(z.n:Hy ℝ)+1:=by
  have g:=l.2
  linarith only [g,one_le_pow₀ (n:=10000) f]
 rw [z.weather.2.2.2.2,inv_pow]
 have g:z.fader^101≤((z.n:Hy ℝ)+1)^2:=
  ((pow_le_pow_right₀ f (by decide:101≤10000)).trans l.2).trans
   ((le_add_of_nonneg_right zero_le_one).trans (le_self_pow₀ u (by decide:2≠0)))
 have r:=(inv_le_inv₀ (zero_lt_one.trans_le (e.trans g)) (zero_lt_one.trans_le e)).mpr g
 exact ⟨r,r.trans (inv_le_one_of_one_le₀ e)⟩
theorem trim_covers:z.tix+z.frost^5 < z.trim:=by
 obtain ⟨t,u⟩:=z.frost_small
 have e:2≤z.fader:=z.fg8.1
 have f:=one_le_two.trans e
 have p:=zero_lt_one.trans_le f
 have l:=(pow_le_pow_right₀ f (by decide:101≤1000))
 rw [inv_pow] at u
 have g:=u.trans ((inv_le_inv₀ (pow_pos p _) (pow_pos p _)).mpr l)
 have m:=(pow_le_one₀ t.le (g.trans (inv_le_one_of_one_le₀ (one_le_pow₀ f))) (n:=4))
 have w:z.frost^5≤(z.fader^101)⁻¹:=by
  rw [pow_succ];exact (mul_le_of_le_one_left t.le m).trans g
 have d:2<z.fader:=by
  rw [z.fader_eq]
  have h:=((Grow.base_of_le le_rfl).trans_much (Ej_gap (by decide:0<75))).abs_lt
  exact (Ej_two_le 0).trans_lt ((le_abs_self _).trans_lt (h.trans_eq (abs_of_pos (zero_lt_two.trans_le (Ej_two_le _)))))
 rw [z.weather.2.2.2.1,inv_pow]
 apply lt_of_le_of_lt (add_le_add z.ticket8.1 w)
 rw [←two_mul,←div_eq_mul_inv,div_lt_iff₀ (pow_pos p _),pow_succ z.fader 100,←mul_assoc,inv_mul_cancel₀ (pow_pos p _).ne',one_mul]
 exact d
theorem fold_covers:
  z.tix+z.fader^10≤z.n * z.fold:=by
 obtain ⟨e,l⟩:=z.fg8
 have f:=one_le_two.trans e
 have p:=zero_lt_one.trans_le f
 rw [z.weather.2.2.1,inv_pow,←div_eq_mul_inv,le_div_iff₀ (pow_pos p _)]
 have g:=add_le_add (z.ticket8.2.trans (one_le_pow₀ (n:=10) f)) (le_refl (z.fader^10))
 rw [←two_mul] at g
 have b:=g.trans (mul_le_mul_of_nonneg_right e (pow_pos p _).le)
 apply (mul_le_mul_of_nonneg_right b (pow_pos p _).le).trans
 rw [mul_assoc,←pow_add,←pow_succ']
 exact (pow_le_pow_right₀ f (by decide)).trans l
end Playhouse
end EllipticRank.Casting
-- OAI.NumberTheory.EllipticRank.Ambient.Offers.NilSale
namespace EllipticRank.Casting
open RankCircuits Square
open NSA Growth ScaleSeq
open scoped Performance
namespace Playhouse
variable (z:Playhouse)
def coupon (s:Slot) (p:HPrime) (r:(fixed Real)):Prop:=
 ∃ m:(fixed Nat),(Truth (mh (zipH (zipH (zipH (zipH (z.p) (s)) (p)) (m)) (r)) (fun ρ=>ρ.1.1.1.1.sale ρ.1.1.1.2 ρ.1.1.2 ρ.1.2 ρ.2))) ∧
   m≤z.high.booking ∧
   m * p.log≤z.n * z.high.floorWide
def NilSale:=
 ∀ s,z.high.Live s→z.high.Dyad s →
   ∃ save:(NSA.Arr (hPrimes) ((fixed ℝ))),
     (∀ p,z.high.Has p→z.coupon s p (save p)) ∧
       (OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE Ceiling.v (s.t*s.nu*(z.k.rd/2)) (hsumOn z.primes (fun p=>save p)))
end Playhouse
end EllipticRank.Casting
-- OAI.NumberTheory.EllipticRank.Arrow.Home
namespace EllipticRank.Casting.Playhouse
open RankCircuits NSA Growth
open Performance Arrow Square
open HX Obj
variable (z:Playhouse) (v:View) (r:Rack)
abbrev box:=(z.showing v).booth (z.fuel v).toMill
abbrev tower:=HX.Obj.pi (fun _:Chorus=>z.box v)
def home:(z.gauge v).C.Obj where
 wire:=z.wire v r
 num:=match r with
  | .solo=>(z.box v).num
  | .big=>(z.tower v).num
 den:=match r with
  | .solo=>(z.box v).den
  | .big=>(z.tower v).den
 le:=by cases r; exact (z.box v).le; exact (z.tower v).le
instance:
  @Whole (no_index v.level) (no_index (z.input v).sig) (no_index (z.gauge v).C) (z.box v):=
 instWholeBooth ..
instance:
  @Whole (no_index v.level) (no_index (z.input v).sig) (no_index (z.gauge v).C) (z.home v r):=by
 cases r
 ·exact inferInstanceAs (z.box v).Whole
 ·exact inferInstanceAs (z.tower v).Whole
example:(z.home v r).Whole:=inferInstance
example:(z.home .mid .solo).Whole:=inferInstance
example:(z.box .high).Whole:=inferInstance
abbrev roofZone:=(z.home v r).num
theorem roof_top (U:(z.gauge v).C.Zone (z.wire v r)):
  U≤z.roofZone v r:=Whole.le (z.home v r) U
theorem ht_roof:
  letI:(z.raw v).G.Light (z.raw v).primes:=(z.raw v).g_small
  (z.gauge v).ht (z.roofZone v r)=0:=by
 have:=(z.raw v).g_small
 have h:(z.gauge v).ht (z.box v).num=0:=
  (z.showing v).ht_booth (z.fuel v).toMill
 cases r
 ·exact h
 ·change (z.gauge v).ht (z.tower v).num=0
  rw [pi_num (X:=fun _:Chorus=>z.box v) (legal_fun fun J _ _=>legal_auto (z.box v) J),
   (z.gauge v).ht_isWeight.pi (fun _:Chorus=>(z.box v).num)
    (legal_fun fun J _ _=>legal_auto (z.box v).wire J)
    (legal_fun fun J _ _=>legal_auto (z.box v).num J)]
  rw [Scale.sum_const,h,mul_zero]
theorem dim_home:
  (z.home v r).dim=(z.chassis v r).unit * v.level.res (z.showing v).width:=by
 have h:(z.box v).dim=v.level.res (z.showing v).width:=
  (z.showing v).dim_booth (z.fuel v).toMill
 cases r
 ·change (z.box v).dim=1 * _
  rw [one_mul,h]
 ·change (z.tower v).dim=v.level.res (ScaleSeq.Ej 12) * _
  rw [HX.Obj.dim_pi (fun _:Chorus=>z.box v) (legal_fun fun J _ _=>legal_auto (z.box v) J),Scale.sum_const,h]
  simp [Chorus,ScaleSeq.EjN_cast]
theorem dim_roof:
  (z.roofZone v r).dim=(z.chassis v r).unit * v.level.res (z.showing v).width:=
 (Lucid.dim (z.home v r)).symm.trans (z.dim_home v r)
end EllipticRank.Casting.Playhouse
-- OAI.NumberTheory.EllipticRank.Ambient.Foyer.Refreshment
namespace EllipticRank.Casting
open RankCircuits Square NSA Growth HX ScaleSeq
open scoped Performance
namespace Showpiece
variable {z:Playhouse} (b:Showpiece z) (v:View) (r:Rack)
lemma restrict_roof (x):(b.plates v r).restrict (z.roofZone v r) x=⊤:=by
 rw [← Obj.Sub.zone_inj,Obj.Sub.zone_top]
 let X:=(b.plates v r).V x
 change z.roofZone v r ⊓ X.num ⊔ X.den=X.num
 exact le_antisymm (sup_le inf_le_right X.le) (le_sup_of_le_left (le_inf (z.roof_top ..) le_rfl))
private lemma d7 (z:Plates true) [Pages z] {x} (h:z.Width x):
 (z.V x).dim=(z.V 1).dim*z.G.res x:=by
 rw [z.dim_V_mass h,z.dim_V_mass (x:=1) ⟨zero_le_one,z.d.mod_one⟩,Scale.res_one,mul_one]
set_option maxHeartbeats 750000 in
theorem sync_roof:Sync (b.plates v r) (z.roofZone v r) where
 ht:=z.ht_roof ..
 track _:=z.roof_top ..
 dim_restrict hx:=by
  unfold Sheets.mass
  erw [restrict_roof,restrict_roof,Obj.Sub.dim_top,Obj.Sub.dim_top]
  exact @d7 _ (b.pages v r) _ hx
 ev _ _:=by rw [restrict_roof,restrict_roof]; exact le_top
 ev_extra _ _ _:=by rw [restrict_roof,restrict_roof]; exact le_top
 br _ _:=by rw [restrict_roof]; exact le_top
open NSA.Pin21
private lemma hc7 (S:NSA.Obj.{0}) [HFinite S] [Nonempty S] (y:Hy ℝ) (h:(hcard S:Hy ℝ)≤y):
 |hlog (hcard S)|≤hlog y:=by
 letI:=HIdx.classical S
 obtain ⟨s⟩:=‹Nonempty S›
 revert h
 refine (Pin21.ask (ad (ad (ad (ad start S) s) (HIdx.idxFin (I:=S))) y) _).use ?_
 rintro ⟨⟨⟨⟨_,S⟩,s⟩,f⟩,y⟩ h
 letI:=f
 letI:Nonempty S:=⟨s⟩
 have t:(1:ℝ)≤Nat.card S:=by exact_mod_cast Nat.card_pos
 change |Real.log (Nat.card S)|≤Real.log y
 rw [abs_of_nonneg (Real.log_nonneg t)]
 exact Real.log_le_log (zero_lt_one.trans_le t) h
private lemma g7 {x y:Hy ℝ} (h:Much x 1 y):Grow y x 1:=
 Grow.base_of_le ((Grow.base_of_le le_rfl).trans_much h).abs_lt.le
private lemma e7 (i):Grow (Q 700000000) (EjS i).v 1:=
 (EjS_cmp _).1.change ((g7 (Ej_trigger i).2.2).change (g7 (Q_gap (by decide:510000001<700000000))))
set_option maxHeartbeats 880000 in
theorem rooted (air:∃ a:Air (b.plates .mid r),AirPage a):
  Rooted (b.plates .mid r) where
 toPages:=b.pages ..
 toPlusPage:=b.plus ..
 mesh:=z.mesh _
 has_air:=air
 top:=⟨_,b.sync_roof _ _,z.roof_top _ _⟩
 prime_small {p} hp:=by
  have k:Grow 2 p.num (Q 100000000):=Grow.of_abs_le ((abs_of_pos p.num_pos).le.trans ((z.size.num p hp).trans (le_abs_self _)))
  exact Scale.Mod.mono (k.weaken.trans (QS_cmp _).2) (QS_strictMono.monotone (by decide:100000000≤200000000))
 mid:=rfl
 sharp:=rfl
 roomy:=rfl
 sharper:=le_of_lt (show EjS 17<EjS 54 from fun h=>Ej_gap (by decide:17<54) (((EjS_cmp 54).2.change h).change (EjS_cmp 17).1))
 large_n:=by
  change Much _ 1 (Q 700000000) ∧ Much _ (Q 700000000^4) (z.sound.n:Hy ℝ)
  rw [z.size.n]
  refine ⟨fun k=>Q_gap (by decide:510000001<700000000) (k.change ((EjS_cmp _).1.change (g7 (Ej_trigger _).2.2))),fun k=>?_⟩
  have h:Grow (Q 700000000) (Q 700000000) 1:=Grow.base_of_le le_rfl
  apply Q_gap (by decide:700000000<1000000000)
  have b:=(k.change (e7 54)).trans (h.pow 4)
  rw [one_pow] at b
  exact b
 lanes:=by
  change Much _ (hlog (hcard z.sound.L)) (z.sound.n:Hy ℝ)
  rw [z.size.n]
  have h:=hc7 _ _ z.size.lanes
  rw [hlog_Cloud] at h
  have t:Grow (Q 700000000) (Q 510000000) 1:=g7 (Q_gap (by decide))
  have u:=h.trans (Slack_growth _).2.2.1
  rw [Slack_zero] at u
  exact fun k=>Q_gap (by decide:700000000<1000000000) ((k.change (e7 54)).trans ((Grow.of_abs_le (u.trans (le_abs_self _))).trans t))
theorem watered_mid (air:∃ a:Air (b.plates .mid .big),AirPage a)
  (sale:(b.plates .mid .big).Sale):Watered (b.plates .mid .big) where
 rooted:=b.rooted _ air
 unit:=rfl
 rebate:=z.rebate _
 sale:=sale
end Showpiece
end EllipticRank.Casting
-- OAI.NumberTheory.EllipticRank.Ambient.Offers.FrontDesk
namespace EllipticRank.Casting
open RankCircuits Square
open NSA Growth ScaleSeq
open scoped Performance
namespace Advert
open Filter ShelfModel Transfer.Prog
variable {z:Playhouse} [z.OffBook] {f:Advert z}
variable (h:f.Fit)
include h
omit [z.OffBook] in
private lemma Fit.paths8 {j:Stage} {a:Sample→Σ P:Production,Flyer P.toScenery}
 (w:Rep j f.aux8 a):∀ᶠ i in base j,∀ x:(a i).1.Path,
  0≤(a i).2.span x∧(a i).2.span x≤(a i).1.bar^2:=by
 have p:Rep j z.p (fun i=>(a i).1):=(ds8 w).1
 have m:Rep j z.bar (fun i=>(a i).1.bar):=rep_read _ _ _ _ _ _ _ (env8 (mr8 p (fun t=>t.toScenery)))
 have d:=pod8 (z:=z) p
 have r:=f.rx8 w
 have u:Rep j z.master (fun i=>(a i).1.bar^2):=pnp 2 m
 have l:=Transfer.tr_all z.Pod (fun i=>(a i).1.Pad) (fun x=>0≤f.x x∧f.x x≤z.master)
  (fun i x=>0≤(a i).2.x x∧(a i).2.x x≤(a i).1.bar^2) d (by
   intro x q y hy
   have e:=rep_ieval (d.reidx q) (rep_std _ ℝ) (r.reidx q) hy
   exact Transfer.tr_and _ _ _ _ (ple (pz _) e) (ple e (u.reidx q)))
 have y:Rep j f.y (fun i=>(a i).2.y):=mr8 w (fun q=>q.2.y)
 refine ((l.mp h.1).and (((ple (pz _) y).mp h.span.1).and ((ple y u).mp h.span.2.1))).mono ?_
 rintro i ⟨r,t⟩ (x|x)
 · exact r x
 · simp only [Flyer.span,Scenery.format];split
   · exact t
   · exact ⟨le_rfl,sq_nonneg _⟩
omit [z.OffBook] in
theorem Fit.nominal:
  (∀ p:(tyH (z.p) (fun P=>P.Path)),0≤(mh (ph (ph z.p (fun P=>Flyer P.toScenery) f rfl) (fun ρ=>ρ.1.Path) (p) (by first|rfl|exact (mp8 z.p (fun P=>Flyer P.toScenery) f rfl (fun P=>P.Path)).symm)) (fun ρ=>ρ.1.2.span ρ.2))∧(mh (ph (ph z.p (fun P=>Flyer P.toScenery) f rfl) (fun ρ=>ρ.1.Path) (p) (by first|rfl|exact (mp8 z.p (fun P=>Flyer P.toScenery) f rfl (fun P=>P.Path)).symm)) (fun ρ=>ρ.1.2.span ρ.2))≤z.master):=by
 intro p
 obtain ⟨ax,j,a,g,_⟩:=(pe8 f.aux8 (fun q=>q.1.Path) p (mp8 z.p (fun P=>Flyer P.toScenery) f rfl (fun P=>P.Path)).symm).choose_spec
 have b:Rep j f.aux8 (fun i=>(a i).1):=ax ▸ mr8 g Sigma.fst
 have e:Rep j z.p (fun i=>(a i).1.1):=(ds8 b).1
 have m:Rep j z.bar (fun i=>(a i).1.1.bar):=rep_read _ _ _ _ _ _ _ (env8 (mr8 e (fun t=>t.toScenery)))
 have v:=mr8 g (fun q=>q.1.2.span q.2)
 exact (Transfer.tr_and _ _ _ _ (ple (pz j) v) (ple v (pnp 2 m))).mpr
  ((h.paths8 b).mono fun i r=>r (a i).2)
omit h [z.OffBook] in
private lemma bound8 (z:Playhouse):z.master+2≤(Q 500000000)/2∧Q 500000000≤(z.n:Hy ℝ):=by
 refine ⟨?_,by rw [z.facts.2.1];exact Q_strictMono.monotone (by decide)⟩
 have e:Grow (Q 300000000) z.bar 1:=by rw [z.facts.1];exact (QS_cmp _).1
 have m:Grow (Q 300000000) z.master 1:=by simpa only [Playhouse.master,one_pow] using e.pow 2
 have o:Grow (Q 300000000) 2 1:=by simpa only [one_add_one_eq_two] using (Grow.refl (g:=Q 300000000) (1:Hy ℝ)).add (Grow.refl 1)
 have l:=(((m.add o).add (m.add o)).trans_much (Q_gap (by decide:300000000<500000000))).abs_lt
 rw [abs_of_pos (Q_pos _)] at l
 linarith only [(le_abs_self _).trans l.le]
private lemma Fit.w8 {j:Stage} {a:Sample→Σ P:Production,Flyer P.toScenery} (w:Rep j f.aux8 a):
 ∀ᶠ i in base j,∀ k:(a i).1.Lane,|(a i).2.widths k|≤((a i).1.n:ℝ)^2∧
 (a i).2.widths k≤(a i).1.n*((a i).1.dial.width-(a i).1.trim):=by
 have e:Rep j z.p (fun i=>(a i).1):=(ds8 w).1
 have d:=env8 (mr8 e (fun t=>t.toScenery))
 have m:Rep j z.bar (fun i=>(a i).1.bar):=rep_read _ _ _ _ _ _ _ d
 have n:Rep j z.n (fun i=>(a i).1.n):=rep_read _ _ _ _ _ _ _ d
 have l:=mr8 e (fun p=>p.dial.width)
 have r:=mr8 e (fun p=>p.trim)
 have b:=mr8 e (fun p=>p.fold)
 have u:0≤z.fold:=by rw [z.weather.2.2.1];exact pow_nonneg (inv_nonneg.mpr (zero_le_two.trans z.fg8.1)) _
 have v:z.fold≤1:=by rw [z.weather.2.2.1];exact pow_le_one₀ (inv_nonneg.mpr (zero_le_two.trans z.fg8.1)) (inv_le_one_of_one_le₀ (one_le_two.trans z.fg8.1))
 have t:z.trim≤1:=by rw [z.weather.2.2.2.1];exact pow_le_one₀ (inv_nonneg.mpr (zero_le_two.trans z.fg8.1)) (inv_le_one_of_one_le₀ (one_le_two.trans z.fg8.1))
 have g:=bound8 z
 have x:z.master+2≤z.widthTape:=g.1.trans z.tape.1
 have y:z.master+2≤(z.n:Hy ℝ):=x.trans (z.tape.2.trans g.2)
 have c:=pa (pnp 2 m) (rep_std j (2:ℝ))
 filter_upwards [h.paths8 w,(ple (pz j) b).mp u,(ple b (po j)).mp v,(ple r (po j)).mp t,
   (ple c l).mp x,(ple c (phnat n)).mp y] with i q lo hi tr wd sz
 intro k
 obtain ⟨p,x,rfl⟩:=(a i).1.lane k
 rw [Flyer.widths_walk,Scenery.raw,abs_mul,abs_of_nonneg (Nat.cast_nonneg _),pow_two]
 have b:=q p
 constructor
 · apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
   rw [abs_le]
   constructor <;> linarith [b.1,b.2,sq_nonneg (a i).1.bar]
 · apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
   linarith [b.2]
theorem Fit.widths (a:(tyH (z.p) (fun P=>P.Lane))):
  |(mh (ph (ph z.p (fun P=>Flyer P.toScenery) f rfl) (fun ρ=>ρ.1.Lane) (a) (by first|rfl|exact (mp8 z.p (fun P=>Flyer P.toScenery) f rfl (fun P=>P.Lane)).symm)) (fun ρ=>ρ.1.2.widths ρ.2))|≤(z.n:(fixed Real))^2∧
   (mh (ph (ph z.p (fun P=>Flyer P.toScenery) f rfl) (fun ρ=>ρ.1.Lane) (a) (by first|rfl|exact (mp8 z.p (fun P=>Flyer P.toScenery) f rfl (fun P=>P.Lane)).symm)) (fun ρ=>ρ.1.2.widths ρ.2))≤z.n * (z.widthTape - z.trim):=by
 obtain ⟨ax,j,t,g,_⟩:=(pe8 f.aux8 (fun q=>q.1.Lane) a (mp8 z.p (fun P=>Flyer P.toScenery) f rfl (fun P=>P.Lane)).symm).choose_spec
 have w:Rep j f.aux8 (fun i=>(t i).1):=ax ▸ mr8 g Sigma.fst
 have e:Rep j z.p (fun i=>(t i).1.1):=(ds8 w).1
 have n:Rep j z.n (fun i=>(t i).1.1.n):=rep_read _ _ _ _ _ _ _ (env8 (mr8 e (fun t=>t.toScenery)))
 have v:=mr8 g (fun q=>q.1.2.widths q.2)
 have r:=mr8 e (fun p=>p.trim)
 have l:=mr8 e (fun p=>p.dial.width)
 rw [abs_le]
 exact (Transfer.tr_and _ _ _ _ (Transfer.tr_and _ _ _ _ (ple (pn (pnp 2 (phnat n))) v) (ple v (pnp 2 (phnat n))))
  (ple v (pm (phnat n) (ps l r)))).mpr ((h.w8 w).mono fun i k=>⟨abs_le.mp (k (t i).2).1,(k (t i).2).2⟩)
omit [z.OffBook] in
theorem Fit.logs:
  |hlog f.s.a|≤(z.n:(fixed Real))^2∧|hlog f.s.b|≤(z.n:(fixed Real))^2:=by
 have c:1≤(z.n:Hy ℝ) ∧ z.master≤(z.n:Hy ℝ):=by
  have t:=bound8 z
  have b:=t.1
  have d:=t.2
  have e:0≤z.master:=sq_nonneg _
  constructor <;> linarith
 have d:=c.2.trans (le_self_pow₀ c.1 (by decide:2≠0))
 have p (x:Hy ℝ) (r:0<x) (u:x≤z.master) (l:x⁻¹≤z.master):|hlog x|≤(z.n:Hy ℝ)^2:=by
  obtain ⟨j,a,w⟩:=exists_rep_hy x
  have e:=((plt (pz j) w).mp r)
  have g:=Lift.rep_map Real.log w
  have b:hlog x≤x:=(ple g w).mpr (e.mono fun _ h=>(Real.log_le_sub_one_of_pos h).trans (sub_le_self _ zero_le_one))
  have m:-hlog x≤x⁻¹:=by
   rw [←one_div]
   apply (ple (pn g) (pd (po j) w)).mpr
   exact e.mono fun _ h=>by rw [one_div,←Real.log_inv];exact (Real.log_le_sub_one_of_pos (inv_pos.mpr h)).trans (sub_le_self _ zero_le_one)
  exact abs_le.mpr ⟨neg_le.mp (m.trans (l.trans d)),b.trans (u.trans d)⟩
 obtain ⟨_,_,_,b,l⟩:=h.span
 exact ⟨p _ f.s.a_pos (f.s.lt.le.trans b) l,p _ f.s.b_pos b ((inv_anti₀ f.s.a_pos f.s.lt.le).trans l)⟩
set_option maxHeartbeats 1800000 in
theorem Fit.box:(Truth (mh (ph z.p (fun P=>Flyer P.toScenery) f rfl) (fun ρ=>ρ.2.Box))):=by
 have g:=bound8 z
 have b:z.master+2≤(z.n:Hy ℝ):=g.1.trans (z.tape.1.trans (z.tape.2.trans g.2))
 have np:1≤(z.n:Hy ℝ):=by linarith [show 0≤z.master from sq_nonneg _]
 have p0:=zero_lt_one.trans_le np
 have m:(f.s.m z.n:Hy ℝ)≤(z.n:Hy ℝ)^2:=by
  have u:=mul_le_mul_of_nonneg_left (h.span.2.2.1.trans (show z.master≤(z.n:Hy ℝ)-2 by linarith only [b])) p0.le
  linarith only [u,(f.s.m_bounds z.n).2,np]
 have price (x):NF.total (f.A x)<(z.n:Hy ℝ)^2:=by
  have l:=h.price x
  unfold Params.priceB at l
  rw [pow_two]
  exact ((div_le_iff₀ p0).mp l).trans_lt (mul_lt_mul_of_pos_right (by linarith only [b]) p0)
 obtain ⟨j,t,w⟩:=exists_rep_hy f.aux8
 have e:Rep j z.p (fun i=>(t i).1):=(ds8 w).1
 have d:=env8 (mr8 e (fun p=>p.toScenery))
 have n:Rep j z.n (fun i=>(t i).1.n):=rep_read _ _ _ _ _ _ _ d
 have k:Rep j z.k (fun i=>(t i).1.toStationField):=rep_read _ _ _ _ _ _ _ d
 have l:Rep j z.high.L (fun i=>(t i).1.L):=rep_readType _ _ _ _ d
 have pp:=pod8 (z:=z) e
 have ca:=col8 (z:=z) e
 have r:Rep j f.A (fun i=>(t i).2.A):=
  read112 (s:=f.aux8) (fun q=>q.1.toScenery.Cols) (fun q=>q.2.A) (I:=Arr z.Pod z.Col)
   ((a8 (z:=z)).trans (mp8 z.p (fun P=>Flyer P.toScenery) f rfl (fun P=>P.toScenery.Cols)).symm) w
 have u:=pnp 2 (phnat (α:=ℝ) n)
 have pr:=Transfer.tr_all z.Pod (fun i=>(t i).1.Pad) (fun x=>NF.total (f.A x)<(z.n:Hy ℝ)^2)
  (fun i x=>commonPrice ((t i).2.A x)<((t i).1.n:ℝ)^2) pp (by
   intro x q y hy
   have a:=rep_ieval (pp.reidx q) (ca.reidx q) (r.reidx q) hy
   exact plt (NF.rep_total (k.reidx q) (l.reidx q) (l.reidx q) (NF.rep_Gal (k.reidx q)) a) (u.reidx q))
 have hs:Rep j f.s (fun i=>(t i).2.s):=mr8 w (fun q=>q.2.s)
 have mm:=(ple (phnat (Lift.rep_map₂ Stamp.m hs n)) u).mp m
 have lg {x:Hy ℝ} {y:Sample→ℝ} (v:Rep j x y) (a:|hlog x|≤(z.n:Hy ℝ)^2):
   ∀ᶠ i in base j,|Real.log (y i)|≤((t i).1.n:ℝ)^2:=by
  have c:=Lift.rep_map Real.log v
  exact (((ple (pn u) c).mp (abs_le.mp a).1).and ((ple c u).mp (abs_le.mp a).2)).mono fun _ H=>abs_le.mpr H
 have i:=Lift.rep_map Stamp.toBand hs
 have aa:=lg (Lift.rep_map Band.a i) h.logs.1
 have bb:=lg (Lift.rep_map Band.b i) h.logs.2
 apply (rep_truth (mr8 w (fun q=>q.2.Box))).mpr
 filter_upwards [h.w8 w,aa,bb,mm,pr.mp price] with x b a d e p
 exact ⟨fun k=>(b k).1,a,d,e,p⟩
end Advert
end EllipticRank.Casting
-- OAI.NumberTheory.EllipticRank.Ambient.Offers.Payback
namespace EllipticRank.Casting
open RankCircuits Square
open NSA Growth ScaleSeq
open scoped Performance
open DeskTheory
set_option maxHeartbeats 1200000 in
private theorem fits (z:Params) {s:Slot} {p} (hp:z.Has p) (hs:z.Live s):
  z.sepBill s p≤z.booking∧z.sepBill s p * p.log≤z.n * z.floorWide:=by
 have l:=z.sepBill_le s p
 rw [Params.fare,hintCast_hnatCast] at l
 let G:=z.u.mid (z.u.mid z.basic)
 have inc:z.u≤G:=(show z.u<G from z.gaps_slotCap.2.1).le
 have t:G.Mod s.t:=(show G.Mod z.slotCap from Grow.base_of_le le_rfl).of_between s.t_pos.le hs.2.2
 have np:1≤(z.n:Hy ℝ):=by
  obtain ⟨j,a,h⟩:=exists_rep_hy z.n
  apply (ple (po j) (phnat h)).mpr
  exact ((plt (pz j) h).mp z.n_pos).mono fun i e=>by exact_mod_cast (show 1≤a i from e)
 have u:G.Mod (1/(z.n:Hy ℝ)):=G.mod_one.of_between (one_div_nonneg.mpr z.on_n.1.le) (div_le_self zero_le_one np)
 have two:G.Mod 2:=by
  rw [show (2:Hy ℝ)=1+1 by norm_num]
  exact G.mod_one.add G.mod_one
 have r:=(two.mul (t.add u)).mul (((z.mod_diff p).add (z.on_p p hp)).mono inc)
 have b:=Much.abs_lt (Grow.trans_much (r.add r) z.gaps_slotCap.2.2)
 rw [abs_of_pos (zero_lt_one.trans z.gaps_floorWide.1)] at b
 have e:(z.sepBill s p:Hy ℝ)*p.log+(z.sepBill s p:Hy ℝ)*p.log≤z.floorWide*z.n:=by
  apply (div_le_iff₀ z.on_n.1).mp
  rw [add_div]
  exact (add_le_add l.2 l.2).trans ((le_abs_self _).trans b.le)
 constructor
 ·apply (hnatCast_le (α:=ℝ)).mp
  refine le_trans (b:=z.floorWide*z.n) ?_ ?_
  ·linarith only [e,mul_le_mul_of_nonneg_left p.log_bounds.1 l.1]
  ·let x:Hy ℝ:=z.floorWide*z.n
   obtain ⟨j,a,h⟩:=exists_rep_hy x
   have m:Rep j (hnceil x) (fun i=>⌈a i⌉₊):=
    Transfer.Prog.rep_read _ _ _ _ _ _ _ (Transfer.Prog.models_push Unit (fun _=>ℝ) (fixed ℝ) Transfer.Prog.empty x _ a Transfer.Prog.models_empty h)
   exact (ple h (phnat m)).mpr (Filter.Eventually.of_forall fun _=>Nat.le_ceil _)
 ·rw [mul_comm (z.n:Hy ℝ)]
  exact (le_add_of_nonneg_right (mul_nonneg l.1 p.log_pos.le)).trans e
open ShelfModel Transfer Transfer.Prog
private theorem n8 {j:Stage} (f:hPrimes→fixed ℝ) (F:Sample→Nat.Primes→ℝ)
 (w:∀ (p:HPrime) (r:Reidx j) (y:Sample→Nat.Primes),Rep r.stage p y→Rep r.stage (f p) (fun i=>F (r i) (y i))):Native f:=by
 obtain ⟨x,h⟩:=(rep_arr (rep_std j Nat.Primes) (rep_std j ℝ)).exists_represented F
 refine ⟨x,fun p=>?_⟩
 obtain ⟨r,y,u⟩:=(rep_std j Nat.Primes).exists_rep p
 exact (w p r y u).unique (rep_ieval (rep_std _ Nat.Primes) (rep_std _ ℝ) (h.reidx r) u)
set_option maxHeartbeats 950000 in
private theorem cost8 (z:Params) (s:Slot):
 s.t*s.nu*(z.k.rd/2)=hsumOn z.primes (fun p=>s.t*s.nu*z.k.diff p/2) ∧
 Native (fun p=>s.t*s.nu*z.k.diff p/2):=by
 rw [←z.sum_diff]
 obtain ⟨j,K,F,b,c⟩:=pair_rep_hy z.k (s.t*s.nu)
 obtain ⟨r,S,u⟩:=(rep_hFinset (rep_std j Nat.Primes)).exists_rep z.primes
 have h:=b.reidx r
 have a:=c.reidx r
 have g:=rep_std r.stage Nat.Primes
 let G:=fun (i:Sample) (p:Nat.Primes)=>F (r i)*diffLog (K (r i)).K p/2
 have w (p:HPrime) (q:Reidx r.stage) (y:Sample→Nat.Primes) (v:Rep q.stage p y):
   Rep q.stage (s.t*s.nu*z.k.diff p/2) (fun i=>G (q i) (y i)):=
  pd (pm (a.reidx q) (NF.repD29 (h.reidx q) v)) (rep_std _ (2:ℝ))
 refine ⟨?_,n8 _ G w⟩
 apply ((pm a (pd (NF.repS29 h u) (rep_std _ (2:ℝ)))).eq_iff
  (rep_heval g (HMeasure.rep_count g u) (fun p=>s.t*s.nu*z.k.diff p/2) G w)).mpr
 exact Filter.Eventually.of_forall fun i=>by
  dsimp [G]
  rw [←Finset.sum_div,←Finset.mul_sum]
  ring

open WPrism
private theorem z8.{u,v} {A : Type u} {B : Type v} {j : Stage}
    {x : Hy A} {y : Hy B} {a : Sample → A} {b : Sample → B}
    (h : Rep j x a) (g : Rep j y b) : Rep j (zipH x y) (fun i => (a i,b i)) :=
  Lift.rep_map₂ Prod.mk h g

private theorem rr8.{u,v} {A : Type u} {j : Stage} {s : Hy A} {a : Sample → A}
    (h : Rep j s a) (F : A → Type v) (f : ∀ x, F x) {I : NSA.Obj.{v}}
    (e : Rep j I (fun i => F (a i))) :
    Rep j (readH s F f (e.unique (mr8 h F))) (fun i => f (a i)) :=
  read112 _ _ _ h

section
universe u v
variable {j:Stage} {G:Type u} {A:G→Type v} {I:NSA.Obj.{v}} {e:Prog.Env G}
 {s:Sample→G} {y:∀ i,A (s i)} {x:I} {f:∀ t,A t}
private abbrev p112:=@models_push j G A I e x s y
private abbrev r112 {h:Prog.Fits G A f e I}:=@rep_read j G A f e I h s
private abbrev w112 {P:G→Prop}:=@tr_readProp j G P e s
end
private abbrev ct8 [PrismAPI] (z : Params) (p : HPrime) :=
  Prog.push _ (fun q => ∀ p : Nat.Primes, Atlas q.1.1.1.2 p q.1.2 q.2) _ (
    Prog.push _ (fun _ => ℝ) _ (Prog.push _ (fun _ => ℕ) _ (Prog.push _ (fun _ => Nat.Primes) _
      (Prog.push Unit (fun _ => StationField) _ Prog.empty z.k) p) z.n) z.bar) z.maps

private def v8 {k:StationField} {n:ℕ} {b:ℝ} {p:Nat.Primes}
 (A:Atlas k p n b) (L:Type) (s:Stamp) (r:ℝ):ℝ:=
 A.measure.eval (fun c=>Atlas.len (A.berth (I:=L) s ⟨0,0⟩) (A.berth s ⟨1,0⟩) c / c.cell.b / r)
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 4096 in
set_option synthInstance.maxSize 2048 in
private theorem density10 [PrismAPI] {z:Params} {p:HPrime}
 {j:Stage} {K:Sample→StationField} {P:Sample→Nat.Primes} {N:Sample→ℕ} {B:Sample→ℝ}
 {M:∀ i,∀ q:Nat.Primes,Atlas (K i) q (N i) (B i)}
 {L:Sample→Type} {R:Sample→ℝ}
 {X Y:z.soil p} {U V:∀ i,(M i (P i)).Land (L i)}
 (q:Models j (ct8 z p) (fun i=>⟨⟨⟨⟨⟨(),K i⟩,P i⟩,N i⟩,B i⟩,M i⟩))
 (hl:Rep j z.L L) (x:Rep j X U) (y:Rep j Y V) (hr:Rep j z.area R)
 {c:z.Cell p} {C:∀ i,(M i (P i)).Chip} (e:Rep j c C):
 Rep j (z.density X Y c) (fun i=>Atlas.len (U i) (V i) (C i)/(C i).cell.b/R i):=by
 have ql:=models_push _ (fun _=>Type) _ _ z.L _ _ q hl
 have qa:=models_push _ (fun ρ=>Atlas.Chip (ρ.2 ρ.1.1.1.2)) _ _ c _ _ q e
 have u:=rep_read _ (fun _=>ℝ) (fun ρ=>ρ.2.cell.b) _ (fixed ℝ)
  (Transfer.Prog.fits _ _ _ _ _ _ qa (rep_std _ ℝ)) _ qa
 have b:=models_push _ (fun ρ=>Atlas.Chip (ρ.1.1.1.2 ρ.1.1.1.1.1.1.2)) _ _ c _ _
   (models_push _ (fun ρ=>Atlas.Land (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2) _ _ Y _ _
    (models_push _ (fun ρ=>Atlas.Land (ρ.1.2 ρ.1.1.1.1.2) ρ.2) _ _ X _ _ ql x) y) e
 have m8:=rep_read _ (fun _=>ℝ) (fun ρ=>Atlas.len ρ.1.1.2 ρ.1.2 ρ.2) _ (fixed ℝ)
  (Transfer.Prog.fits _ _ _ _ _ _ b (rep_std _ ℝ)) _ b
 unfold Params.density
 exact pd (pd m8 u) hr
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 4096 in
set_option synthInstance.maxSize 2048 in
private theorem integral10 [PrismAPI] {z:Params} {p:HPrime}
 {j:Stage} {K:Sample→StationField} {P:Sample→Nat.Primes} {N:Sample→ℕ} {B:Sample→ℝ}
 {M:∀ i,∀ q:Nat.Primes,Atlas (K i) q (N i) (B i)}
 {L:Sample→Type} {R:Sample→ℝ}
 {X Y:z.soil p} {U V:∀ i,(M i (P i)).Land (L i)}
 (q:Models j (ct8 z p) (fun i=>⟨⟨⟨⟨⟨(),K i⟩,P i⟩,N i⟩,B i⟩,M i⟩))
 (hl:Rep j z.L L) (x:Rep j X U) (y:Rep j Y V) (hr:Rep j z.area R):
 Rep j (z.vol X Y) (fun i=>(M i (P i)).measure.eval (fun c=>Atlas.len (U i) (V i) c/c.cell.b/R i)):=by
 have hc:Rep j (z.chip p) (fun i=>(M i (P i)).Chip):=rep_readType _ _ _ _ q
 have m:Rep j (z.cloud p) (fun i=>(M i (P i)).measure):=rep_read _ _ _ _ _ _ _ q
 apply rep_heval hc m (z.density X Y) (fun i c=>Atlas.len (U i) (V i) c/c.cell.b/R i)
 intro c r C e
 exact density10 (z:=z) (p:=p) (K:=fun i=>K (r i)) (P:=fun i=>P (r i))
  (N:=fun i=>N (r i)) (B:=fun i=>B (r i)) (M:=fun i=>M (r i))
  (q.reidx r) (hl.reidx r) (x.reidx r) (y.reidx r) (hr.reidx r) e
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 4096 in
set_option synthInstance.maxSize 2048 in
private theorem volume8 [PrismAPI] {z:Params} {s:Slot} {p:HPrime}
 {j:Stage} {K:Sample→StationField} {P:Sample→Nat.Primes} {N:Sample→ℕ} {B:Sample→ℝ}
 {M:∀ i,∀ q:Nat.Primes,Atlas (K i) q (N i) (B i)}
 {L:Sample→Type} {S:Sample→Stamp} {R:Sample→ℝ}
 (hk:Rep j z.k K) (hp:Rep j p P) (hn:Rep j z.n N) (hb:Rep j z.bar B)
 (hm:Rep j z.maps M) (hl:Rep j z.L L) (hs:Rep j s S) (hr:Rep j z.area R):
 Rep j (z.vol (z.plain (p:=p) s) (z.berth s .sep)) (fun i=>v8 (M i (P i)) (L i) (S i) (R i)):=by
 let A:=fun i=>M i (P i)
 have q:Models j (ct8 z p) (fun i=>⟨⟨⟨⟨⟨(),K i⟩,P i⟩,N i⟩,B i⟩,M i⟩):=
  models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _
    (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (Advert.env8 hk) hp) hn) hb) hm
 have ql:=models_push _ (fun _=>Type) _ _ z.L _ _ q hl
 have dock (b:Gauge):Rep j (z.berth (p:=p) s (std b)) (fun i=>(A i).berth (I:=L i) (S i) b):=
  r112 (p112 (p112 ql hs) (rep_std j b))
 exact integral10 (z:=z) (p:=p) (K:=K) (P:=P) (N:=N) (B:=B) (M:=M) q hl (dock ⟨0,0⟩) (dock ⟨1,0⟩) hr
set_option maxHeartbeats 1250000 in
private theorem bill8 {j:Stage} {z:Params} {s:Slot} {p:HPrime}
 {K:Sample→StationField} {P:Sample→Nat.Primes} {N:Sample→ℕ} {S:Sample→Stamp}
 (hk:Rep j z.k K) (hp:Rep j p P) (hn:Rep j z.n N) (hs:Rep j s S):
 Rep j (z.sepBill s p) (fun i=>2*(S i).m (N i)*⌈diffLog (K i).K (P i)/Real.log (P i).val⌉₊):=by
 have h:=pd (NF.repD29 hk hp) (Lift.rep_map Real.log (phnat (Lift.rep_map (fun p:Nat.Primes=>p.val) hp)))
 have u:Rep j (hnceil (z.k.diff p/p.log)) (fun i=>⌈diffLog (K i).K (P i)/Real.log (P i).val⌉₊):=
  rep_read _ _ _ _ _ _ _ (Advert.env8 h)
 exact pm (pm (rep_std j (2:ℕ)) (Lift.rep_map₂ Stamp.m hs hn)) u
set_option maxHeartbeats 1800000 in
set_option maxRecDepth 4096 in
private theorem native8 [PrismAPI] (z:Params) (s:Slot):Native (z.voucher s):=by
 obtain ⟨j,T,u⟩:=exists_rep_hy (zipH (zipH (zipH z.k z.n) z.bar) (zipH (zipH z.L s) (zipH z.area (z.k.dg*hexp (-z.n)))))
 obtain ⟨a,b⟩:=Advert.zs8 u
 obtain ⟨c,hb⟩:=Advert.zs8 a
 obtain ⟨hk,hn⟩:=Advert.zs8 c
 obtain ⟨d,e⟩:=Advert.zs8 b
 obtain ⟨hl,hs⟩:=Advert.zs8 d
 obtain ⟨ha,hd⟩:=Advert.zs8 e
 have ht:Rep j z.atlases (fun i=>∀ p:Nat.Primes,Atlas (T i).1.1.1 p (T i).1.1.2 (T i).1.2):=
  rep_readType _ _ _ _ (models_push _ (fun _=>ℝ) _ _ z.bar _ _
   (models_push _ (fun _=>ℕ) _ _ z.n _ _ (Advert.env8 hk) hn) hb)
 obtain ⟨r,M,hm⟩:=ht.exists_rep z.maps
 apply n8 (j:=r.stage) _ (fun i p=>
  let t:=T (r i)
  let n:=t.1.1.2
  let l:=Real.log p.val
  let w:=2*t.2.1.2.m n*⌈diffLog t.1.1.1.K p/l⌉₊
  v8 (M i p) t.2.1.1 t.2.1.2 t.2.2.1 - (w:ℝ)/n*(l*(2*t.1.2)+1/n)*t.2.2.2)
 intro p q y hp
 have k:=(hk.reidx r).reidx q
 have n:=(hn.reidx r).reidx q
 have b:=(hb.reidx r).reidx q
 have t:=(hs.reidx r).reidx q
 have v:=volume8 (z:=z) (s:=s) k hp n b (hm.reidx q) ((hl.reidx r).reidx q) t ((ha.reidx r).reidx q)
 have l:=Lift.rep_map Real.log (phnat (Lift.rep_map (fun p:Nat.Primes=>p.val) hp))
 have w:=bill8 (z:=z) (s:=s) k hp n t
 unfold Params.voucher Params.lint Params.load
 rw [hintCast_hnatCast]
 exact ps v (pm (pm (pd (phnat w) (phnat n)) (pa (pm l (pm (rep_std _ (2:ℝ)) b))
  (pd (po _) (phnat n)))) ((hd.reidx r).reidx q))
private theorem refund [PrismAPI] (z:Params) {s:Slot} (hs:z.Live s):
 (OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE z.G.v (s.t*s.nu*(z.k.rd/2)) (hsumOn z.primes (z.voucher s))):=by
 obtain ⟨e,b⟩:=cost8 z s
 rw [e]
 apply AlmostEq.le
 refine eval_aeqNative _ ?_ b (native8 z s) (fun p hp=>?_)
 ·rw [HMeasure.mass_count]
  exact z.G.light_mod _
 ·rw [HMeasure.supp_count] at hp
  exact AlmostEq.symm (z.voucher_est hp hs)

private theorem idx8 {j:Stage} {L:NSA.Obj} [HFinite L] {a:Sample→Type}
 (h:Rep j L a) (t:∀ i,Fintype (a i)):Rep j (HIdx.classical L).idxFin t:=by
 obtain ⟨u,e⟩:=(rep_FintObj h).exists_represented t
 obtain ⟨r,F,b⟩:=(rep_FintObj h).exists_rep (HIdx.classical L).idxFin
 have q: (HIdx.classical L).idxFin=u:=(b.eq_iff (e.reidx r)).mpr (Filter.Eventually.of_forall fun _=>Subsingleton.elim ..)
 exact q.symm ▸ e
set_option maxHeartbeats 2400000 in
set_option maxRecDepth 4096 in
set_option synthInstance.maxSize 2048 in
theorem Playhouse.nilSale (z:Playhouse) [z.OffBook] [PrismAPI]:z.NilSale:=by
 intro s hs _
 obtain ⟨save,h⟩:=(native8 z.high s).unpack
 refine ⟨save,?_⟩
 change (∀ p,z.high.Has p→z.coupon s p ((fun p=>save p) p))∧
  (OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE Ceiling.v (s.t*s.nu*(z.k.rd/2)) (hsumOn z.primes (fun p=>save p)))
 refine ⟨fun p hp=>?_,by rw [←h];exact refund z.high hs⟩
 change z.coupon s p (save p)
 rw [←show z.high.voucher s p=save p from congrFun h p]
 refine ⟨z.high.sepBill s p,?_,fits z.high hp hs⟩
 obtain ⟨j,T,w⟩:=exists_rep_hy (zipH (zipH (zipH (zipH z.p s) p) (z.high.sepBill s p)) (z.high.voucher s p))
 obtain ⟨u,hr⟩:=Advert.zs8 w
 obtain ⟨d,hm⟩:=Advert.zs8 u
 obtain ⟨b,hp'⟩:=Advert.zs8 d
 obtain ⟨a,hs'⟩:=Advert.zs8 b
 let P:=fun i=>(T i).1.1.1.1
 have e:=Advert.env8 (mr8 a (fun p=>p.toScenery))
 have k:Rep j z.k (fun i=>(P i).toStationField):=rep_read _ _ _ _ _ _ _ e
 have r:Rep j z.kit (fun i=>(P i).kit):=rep_read _ _ _ _ _ _ _ e
 have l:Rep j z.high.L (fun i=>(P i).L):=rep_readType _ _ _ _ e
 have f:=idx8 l (fun i=>Fintype.ofFinite (P i).L)
 have n:Rep j z.n (fun i=>(P i).n):=rep_read _ _ _ _ _ _ _ e
 have t:Rep j z.bar (fun i=>(P i).bar):=rep_read _ _ _ _ _ _ _ e
 have ar:Rep j z.high.area (fun i=>(P i).rent):=
  pm (pm (pm (Lift.rep_map (fun k:StationField=>(Module.finrank ℚ k.K:ℝ)) k) (phnat (rep_hcard l))) (phnat n)) (phnat n)
 let M (i:Sample) (q:Nat.Primes):Atlas (P i).toStationField q (P i).n (P i).bar:=Classical.ofNonempty
 have hm0:Rep j z.high.maps M:=r112 (p112 (p112 (Advert.env8 k) n) t)
 have q:Models j (ct8 z.high p)
    (fun i=>⟨⟨⟨⟨⟨(),(P i).toStationField⟩,(T i).1.1.2⟩,(P i).n⟩,(P i).bar⟩,M i⟩):=
  p112 (p112 (p112 (p112 (Advert.env8 k) hp') n) t) hm0
 have s0:=(rep_truth (mr8 a (fun P=>Score P.theater.P P.K0))).mp z.score
 have s1:=(w112 (p112 (p112 (p112 (p112 (p112 (p112 q l) hm) f) r) hs') (pm hr ar))).mp
  (z.high.sale_voucher hp hs)
 apply (rep_truth (mr8 w (fun ρ=>ρ.1.1.1.1.sale ρ.1.1.1.2 ρ.1.1.2 ρ.1.2 ρ.2))).mpr
 exact (s0.and s1).mono fun i u=>u.2 _ _ u.1.laws
end EllipticRank.Casting
-- OAI.NumberTheory.EllipticRank.Arrow.AtHome
namespace EllipticRank.Casting.Playhouse
open RankCircuits NSA Growth
open Performance Arrow Square
open HX Obj
variable (z:Playhouse) (v:View) (r:Rack)
def band:Housing.Action (z.showing v).env (z.showing v).stock (z.home v r):=
 let a:=(z.showing v).recital (z.fuel v).toMill
 match r with
 | .solo=>a
 | .big=>a.many Chorus
abbrev beat:=(z.band v r).atKey
abbrev boxBeat:=(z.showing v).act (z.fuel v).toMill
theorem beat_big (k):z.beat v .big k=Hom.many Chorus (z.boxBeat v k):=
 Housing.Action.atKey_many ((z.showing v).recital (z.fuel v).toMill) Chorus k
theorem ht_beat (k):
  letI:(z.raw v).G.Light (z.raw v).primes:=(z.raw v).g_small
  (z.gauge v).ht (z.beat v r k).graph.zone=0:=by
 have:=(z.raw v).g_small
 have h:(z.gauge v).ht (z.boxBeat v k).graph.zone=0:=
  (z.showing v).ht_act (z.fuel v).toMill k
 cases r
 ·exact h
 ·rw [beat_big]
  exact Hom.weight_many Chorus (z.boxBeat v k) (z.gauge v).ht_isWeight h
theorem beat_active {a tol} (h:(z.showing v).Ready tol a) (nn:0≤tol)
  (mod:v.level.Mod tol):
  (z.beat v r (.inr a)).ker.dim≤v.level.res tol * (z.home v r).dim:=by
 have k:(z.boxBeat v (.inr a)).ker.dim≤v.level.res tol * (z.box v).dim:=
  (z.showing v).recital_active (z.fuel v).toMill h nn mod
 cases r
 ·exact k
 ·rw [beat_big]
  change (Hom.many Chorus _).ker.dim≤v.level.res tol * (z.tower v).dim
  rw [Hom.kernel_many,HX.Obj.dim_pi (fun _:Chorus=>z.box v) (legal_fun fun J _ _=>legal_auto (z.box v) J),Scale.sum_const,
   mul_left_comm (v.level.res tol)]
  apply mul_le_mul_of_nonneg_left k
  change 0≤v.level.res (hcard Chorus)
  rw [← Scale.res_zero (G:=v.level),Scale.res_le_iff v.level.mod_zero (v.level.small_mod Chorus)]
  apply AlmostLE.of_le
  rw [Chorus,hcard_hFin,ScaleSeq.EjN_cast]
  exact zero_le_two.trans (ScaleSeq.Ej_two_le _)
theorem beat_bank (k M):
  ((z.home v r).byMap (z.home v r) (z.bank v r M)).Links (z.beat v r k) (z.beat v r k):=by
 have h:((z.box v).byMap (z.box v) (z.strut v M)).Links (z.boxBeat v k) (z.boxBeat v k):=
  (z.showing v).link_strut (z.fuel v).toMill (z.beam v M) k
 cases r
 ·exact h
 ·rw [beat_big]
  change ((z.tower v).byMap (z.tower v) (Knobs.block fun _=>z.strut v M)).Links _ _
  erw [Hom.byMap_many (I:=Chorus) (X:=z.box v) (Y:=z.box v) (z.strut v M)]
  exact h.many_maps Chorus
theorem beat_eval (k) (i:Chorus):
  (Hom.eval (fun _=>z.box v) i).Links (z.beat v .big k) (z.boxBeat v k):=by
 rw [beat_big]; unfold Hom.Links
 apply Hom.ext;intro x; simp
end EllipticRank.Casting.Playhouse
-- OAI.NumberTheory.EllipticRank.Desk.Roost
namespace EllipticRank.Desk
open RankCircuits NSA Growth ScaleSeq HX Casting Square
structure Roost extends Playhouse where
 piece:Showpiece toPlayhouse
 ready:piece.Ready
 t:Souvenirs toPlayhouse
 signed:piece.Signed t
abbrev notches:=SlackN 630000000
abbrev rowCount:=EjN 18
namespace Roost
variable (z:Roost)
abbrev H:=z.piece.plates .high .solo
abbrev M:=z.piece.plates .mid .big
abbrev marquee (v r):Marquee (z.piece.plates v r) where
 roomy:=rfl
 grid:=z.piece.grid v r
 W:=StageSize.rolls
 canopy:=z.ready.canopy v r
 hall:=z.roofZone v r
 top:=Obj.Whole.le (z.home v r)
 table _:=rfl
abbrev upper:=z.marquee .high .solo
abbrev lit:=z.marquee .mid .big
lemma log_volume:hlog (hcard z.M.L)≤Slack 640000000:=by
 have h:=Showpiece.hc7 _ _ z.size.lanes
 rw [hlog_Cloud] at h
 exact (le_abs_self _).trans h
private lemma g8 {x y:Hy ℝ} (h:Much x 1 y):Grow y x 1:=
 Grow.base_of_le ((Grow.base_of_le le_rfl).trans_much h).abs_lt.le
private lemma low {i} (h:i≤509999999):QS i≤SlackS 630000000:=
 (QS_strictMono.monotone h).trans ((QS_cmp _).1.change ((g8 (Q_Slack_gap _)).change (SlackS_cmp _).2))
private lemma ej8 (i):SlackS 630000000≤EjS i:=by
 have b:=((Slack_growth 630000000).2.2.1)
 rw [Slack_zero,←(Ej_trigger i).2.1] at b
 exact (SlackS_cmp _).1.change ((Grow.base_of_le (by rw [abs_of_pos (Slack_positive _)];exact (b.trans (Ej_trigger i).1).trans (le_abs_self _))).change (EjS_cmp _).2)
private lemma bound8 {x:Hy ℝ} (h:Grow (Q 509999999) x 1):x≤Slack 630000000*hlog 2:=by
 have e:=(h.add h).trans_much (Q_Slack_gap 630000000)
 have p:=Slack_positive 630000000
 have d:=(le_abs_self _).trans e.abs_lt.le
 rw [abs_of_pos p] at d
 linarith only [d,mul_le_mul_of_nonneg_left hlog_two.1 p.le]
lemma degree:hlog z.M.k.dg≤(notches:(fixed Real)) * hlog 2:=by
 have h:StageSize.U.Mod (hlog z.M.k.dg):=z.size.log_dg
 exact bound8 ((h.mono (QS_strictMono.monotone (by decide:200000000≤509999999))).change (QS_cmp _).1)
private lemma nn8 (n:Hy ℕ):0≤(n:Hy ℝ):=by
 obtain ⟨j,t,h⟩:=exists_rep_hy n
 exact (ple (pz _) (phnat h)).mpr (Filter.Eventually.of_forall fun _=>Nat.cast_nonneg _)
private lemma mul13 {q a d x y b:Hy ℝ}
 (l:d*q≤x+y) (h:y≤a*q) (v:x≤b) (e:b≤a)
 (p:0≤d) (r:0<a) (lo:1/2≤q) (hi:q≤1):d≤a+a+(a+a):=by
 linarith only [l,h,v,e,mul_le_mul_of_nonneg_left lo p,mul_le_mul_of_nonneg_left hi r.le]
lemma depth_mod:(SlackS 630000000).Mod z.M.depth:=by
 have m:(SlackS 630000000).Mod (Slack 630000000):=(SlackS_cmp 630000000).2
 have a:=Slack_positive 630000000
 have b:=(le_abs_self _).trans ((Grow.base_of_le le_rfl).trans_much (Slack_gap (by decide:630000000<640000000))).abs_lt.le
 rw [abs_of_pos a] at b
 have p:(0:Hy ℝ)≤z.M.depth:=nn8 _
 apply ((m.add m).add (m.add m)).of_between p
 have l:=z.M.toParams.depth_bound
 have d:hlog z.M.k.dg≤Slack 630000000*hlog 2:=z.degree
 exact mul13 l d z.log_volume b p a hlog_two.1 hlog_two.2
lemma slot_bound:z.M.slotCap < z.M.bar:=by
 have h:=z.M.gaps_slotCap.2.2
 have b:=z.M.gaps_floorWide.2.2
 have l:=z.M.gaps_d.2
 have d:=((Grow.base_of_le le_rfl).trans_much h).abs_lt
 have e:=((Grow.base_of_le le_rfl).trans_much b).abs_lt
 have g:=((Grow.base_of_le le_rfl).trans_much l).abs_lt
 have w:0<z.M.bar:=by
  rw [show z.M.bar=StageSize.R.v from z.size.bar]
  exact zero_lt_two.trans_le StageSize.R.two_le
 rw [abs_of_pos w] at g
 exact (le_abs_self _).trans_lt (d.trans (e.trans g))
lemma ports_mod:(EjS 14).Mod z.M.ports:=by
 have b:z.M.bar=StageSize.R.v:=z.size.bar
 have h:=g8 z.M.gaps_bigger.2
 rw [b] at h
 have d:(EjS 14).Mod z.M.loft:=
  (g8 (Scale.mid_gap z.M.gaps_bigger.1).2).change (h.change ((low (by decide:300000000≤509999999)).trans (ej8 14)))
 have t:=(EjS 14).mod_one
 have u:(EjS 14).Mod 2:=by simpa only [one_add_one_eq_two] using t.add t
 exact (((d.pow 2).add t).add u).of_between (nn8 _) z.M.toParams.ports_bounds.2
private lemma pocket:(SlackS 630000000).Pocket:=by
 constructor
 intro k
 apply Slack_horizon_gap (by decide:0<630000000)
 exact (ScaleSeq.log_horizon.2.1.weaken).trans (k.change (SlackS_cmp 630000000).1)
def ribbon:z.M.Ribbon:=(z.M.windup z.degree).choose
private lemma pos8 {a:Hy ℕ} (h:(0:Hy ℝ)<(a:Hy ℝ)):0<a:=by
 obtain ⟨j,t,u⟩:=exists_rep_hy a
 exact (plt (pz _) u).mpr (((plt (pz _) (phnat (α:=ℝ) u)).mp h).mono fun _ v=>Nat.cast_pos.mp v)
private lemma span12 (u:Params) (hn:u.n=QN 1000000000):
 logUnit u.n * StageSize.rolls ≤ 2^notches:=by
 apply u.notch_span (Q_pos 500000000)
 rw [hn]
 have m i:Grow (Q 509999999) (hlog (Q i)) 1:=
  (g8 (logQ_large i).2.2).change (g8 (Q_gap (by decide:0<509999999)))
 have m2:Grow (Q 509999999) (hlog 2) 1:=Grow.of_abs_le (by
  rw [abs_one,abs_of_nonneg (by linarith [hlog_two.1]:0≤hlog 2)]
  exact hlog_two.2)
 exact bound8 (((m 1000000000).add m2).add (m 500000000))
private lemma rig12 (u:Plates true) (m:Marquee u)
 (hn:u.n=QN 1000000000) (hw:m.W=StageSize.rolls) (hg:u.G=EjS 17)
 (d:(SlackS 630000000).Mod u.depth) (r:u.Ribbon) (h:r.Fit notches):m.Rig r notches rowCount:=by
 letI:=pocket
 have g:(SlackS 630000000)≤u.G:=hg.symm ▸ ej8 17
 have p:(0:Hy ℝ)<(notches:Hy ℝ):=Slack_positive 630000000
 have a:(SlackS 630000000).Mod (notches:Hy ℝ):=(SlackS_cmp 630000000).2
 refine ⟨pos8 p,⟨?_,Rigging.polar g a,Rigging.runner g d⟩,h,?_⟩
 · rw [hw]
   exact span12 u.toParams hn
 · rw [hg]
   exact fun k=>Ej_gap (by decide:17<18) (k.change (EjS_cmp 17).1)
lemma rig:z.lit.Rig z.ribbon notches rowCount:=
 rig12 z.M z.lit z.size.n rfl rfl z.depth_mod z.ribbon (z.M.windup z.degree).choose_spec
abbrev Guards:=z.H.Guards notches rowCount
private abbrev castGuard17 (s:Soundstage) (v w:View) (k n:Hy ℕ)
 (a:(s.raw v).Guards k n):(s.raw w).Guards k n:=a
private abbrev castRibbon17 (s:Soundstage) (v w:View)
 (u:(s.raw v).Ribbon):(s.raw w).Ribbon:=u
private lemma castSmall17 (s:Soundstage) (v w:View) (k n:Hy ℕ) {g:Scale}
 (h:g.Small ((s.raw v).Guards k n)):g.Small ((s.raw w).Guards k n):=h
lemma guards_small:(EjS 18).Small z.Guards:=
 castSmall17 z.sound .mid .high notches rowCount (z.M.guardTrim (Scale.Mod.mono (SlackS_cmp 630000000).2 (ej8 18)) (EjS_cmp 18).2
  (z.depth_mod.mono (ej8 18)) (z.ports_mod.mono (le_of_lt (show EjS 14<EjS 18 from
   fun k=>Ej_gap (by decide:14<18) (((EjS_cmp 18).2.change k).change (EjS_cmp 14).1)))))
set_option maxHeartbeats 1100000 in
def guard:z.Guards→((HX.Hom (z.H.V 1) (z.H.V 1))):=
 z.upper.alarm (castRibbon17 z.sound .mid .high z.ribbon) notches rowCount
set_option maxHeartbeats 1100000 in
def shadow:z.Guards→((HX.Hom (z.M.V 1) (z.M.V 1))):=
 fun a=>z.lit.alarm z.ribbon notches rowCount (castGuard17 z.sound .high .mid notches rowCount a)
set_option maxHeartbeats 1200000 in
lemma legal_guard:Legal z.guard:=
 z.upper.legal_alarm (castRibbon17 z.sound .mid .high z.ribbon) notches rowCount
set_option maxHeartbeats 1200000 in
lemma play (U:(z.M.V 1).Sub) (level:z.M.height U.zone=0)
  (cue:∀ a,(z.shadow a).image U≤U):z.lit.Attuned U:=
 by
  apply z.lit.play z.rig level
  intro b
  exact cue (castGuard17 z.sound .mid .high notches rowCount b)
end Roost
end EllipticRank.Desk
end OAI.NumberTheory
end
end
