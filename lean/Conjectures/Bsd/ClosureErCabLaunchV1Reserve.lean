import Conjectures.Bsd.ClosureErCabLaunchV1Reserve.F011
import Conjectures.Bsd.ClosureP03TowerExistence.Cohomology
section
-- SPDX-License-Identifier: Apache-2.0
-- openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2

open WdB122

-- OAI.NumberTheory.EllipticRank.Ambient.Blues.Louder
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Casting
open OAI.NumberTheory.RankCircuits Square Gate Gems FQ

open NSA HX Growth ScaleSeq
open scoped Performance

namespace Run
variable (z : Run)

open Filter HX.Obj
variable [PrismAPI] [z.toPlayhouse.OffBook]
variable {s t : Slot} {x y : (fixed Real)} {A : z.Col}

variable [z.Starry] [Spectrum.WAPI]

section
variable (hx : z.cfg.Strip x) (hy : z.cfg.Strip y) (le : x ≤ y)
include hx hy le

omit [Spectrum.WAPI] in

set_option synthInstance.maxSize 2048 in
def louder (hx : z.cfg.Strip x) (hy : z.cfg.Strip y) (le : x ≤ y) : (HX.Hom (z.V x) (z.V y)) :=
  (z.sheets.v x).map (z.sheets.v y) (Knobs.id _) (by
    rw [Zone.image_id,z.axis_strip hx,z.axis_strip hy]
    exact z.widen (z.fits hx) (z.fits hy) (AlmostLE.of_le le))

omit [Spectrum.WAPI] in
set_option synthInstance.maxSize 2048 in
lemma louder_note (p : (z.V x).El ⊤) :
    z.note (z.louder hx hy le p) = z.note p := by
  erw [louder,note,Zone.val_map,HX.act_id]; rfl

set_option synthInstance.maxSize 2048 in
lemma ev_louder (hs : z.Lamp s) (p : (z.V x).El ⊤) :
    z.ev s y (z.louder hx hy le p) = z.ev s x p := by
  apply z.marked_ext hs
  filter_upwards [z.ev_mark hs hy (z.louder hx hy le p), z.ev_mark hs hx p] with b h k
  rw [h,k]
  exact congrArg (b.echo s) (z.louder_note hx hy le p)

end

set_option synthInstance.maxSize 2048 in
lemma ev_epi (hs : z.Lamp s) (hy : z.cfg.Strip y) (le : s.mu ≤ y) :
    (z.ev s y).Surjective := by
  refine Hom.surjective_iff.mpr fun p => ⟨_, (z.ev_louder hs.mu hy le hs p).trans ?_⟩
  rw [z.ev_self hs,Hom.id_apply]

omit [z.Starry] [Spectrum.WAPI] in
set_option synthInstance.maxSize 2048 in
lemma desc_note {f} (d : Descends (z.V x) (z.V y) f) (p : (z.V x).El ⊤) :
    z.note (d.hom p) = z.C.act f (z.note p) := by
  induction p using El.ind
  rw [Descends.hom_view]; rfl

set_option synthInstance.maxSize 2048 in
lemma ev_vx (hs : z.Lamp s) {B} (ok : z.cfg.Pass x y B)
    (d : Descends (z.V x) (z.V y) (z.base.track B)) :
    (z.ev s y).comp d.hom = (z.br s (z.cfg.vert B)).comp (z.ev s x) := by
  have a : z.Handy (z.cfg.vert B) :=
    z.cheap_handy z.v ((z.cfg.cheapB_vert B).mpr ok.cheap)
  apply Hom.ext; intro p
  rw [Hom.comp_apply,Hom.comp_apply]
  apply z.marked_ext hs
  filter_upwards [z.ev_mark hs ok.right.strip (d.hom p), z.br_mark hs a (z.ev s x p),
    z.ev_mark hs ok.left.strip p,z.echo_track s ok (z.note_axis p ok.left.strip)] with b h k e l
  rw [h,k,e]
  exact (congrArg (b.echo s) (z.desc_note d p)).trans l
end Run
end Casting
end EllipticRank
end NumberTheory
end OAI
end
end

-- OAI.NumberTheory.EllipticRank.Ambient.Lighthouse.ChannelBuoy
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Casting
open OAI.NumberTheory.RankCircuits Square

open Gate Gems FQ NSA Growth HX ScaleSeq
open scoped Performance

open NSA.ShelfModel NSA.Transfer NSA.Transfer.Prog
namespace Run
open Filter
variable [PrismAPI] (z : Run)

set_option synthInstance.maxSize 2048 in
def deep (p o) : Filter (z.Dot p o) where
  sets := {U | ∃ f, z.cfg.Dry f ∧ ∀ᶠ ω in z.sonar p o, ω.cell ∉ f → ω ∈ U}
  univ_sets := by obtain ⟨f,h⟩ := z.cfg.dry_empty (p := p); exact ⟨f,h,by simp⟩
  sets_of_superset := by
    rintro _ _ ⟨f,h,a⟩ l; exact ⟨f,h,a.mono (fun _ m k => l (m k))⟩
  inter_sets := by
    rintro _ _ ⟨f,h,a⟩ ⟨g,k,b⟩
    obtain ⟨u,d,e⟩ := h.union k
    refine ⟨u,d,?_⟩
    filter_upwards [a,b] with ω s t no
    rw [e,not_or] at no
    exact ⟨s no.1,t no.2⟩

set_option synthInstance.maxSize 2048 in
lemma deep_sonar (p o) : z.deep p o ≤ z.sonar p o := by
  obtain ⟨f,h⟩ := z.cfg.dry_empty (p := p)
  exact fun _ m => ⟨f,h,Eventually.mono m (fun _ e _ => e)⟩

variable {p : HPrime}

open NSA.Transfer NSA.Transfer.Prog NSA.ShelfModel
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 16384 in
def Safe (s : Slot) (c : z.cfg.Cell p) :=
  Truth (mapH (pairH (zipH (z.portT122 p) s) (fun q => q.1.2.Chip) c (z.chip122 p s))
    (fun q => q.1.1.1.1.1.1.Safe q.1.2 q.2))

section
variable {z} {j : ShelfModel.Stage} {w : Sample → Boards122} {q : Sample → Nat.Primes}
    {R : z.feed.sig.Wire} {u : ∀ i, (w i).1.1.Shape} {x : z.Pool R}
    {y : ∀ i, (w i).1.1.Ore (u i)}
    (hw : Rep j (panelT z) w) (hq : Rep j p q) (hu : Rep j R.val u) (hy : Rep j x y)
include hw hq hu hy

set_option maxRecDepth 8192 in
set_option maxHeartbeats 900000 in
private theorem samples122 :
    Rep j (z.specimen p x) (fun i =>
      (w i).1.1.Trial (chosen122 (w i).1.1 (q i)) (y i) (w i).2.Seats) := by
  have hp : Rep j z.p (fun i => (w i).1.1) := (paneTail z) ▸ mapH_rep hw (fun t => t.1.1)
  have ha := (z.cloud122 hp hq).2.2.2.2
  have hr := attachRep (fun t => t.1.1.Shape) hw hu
  have hx := attachRep (fun t => t.1.1.1.Ore t.2) hr hy
  have he := attachRep (fun t => t.1.1.1.1.1.Port t.2) (Lift.rep_map₂ Prod.mk hx hq) ha
  exact mapH_rep he (fun t => t.1.1.1.1.1.1.Trial t.2 t.1.1.2 t.1.1.1.1.2.Seats)

variable {D : z.specimen p x} {d : ∀ i,
    (w i).1.1.Trial (chosen122 (w i).1.1 (q i)) (y i) (w i).2.Seats}
    (hd : Rep j D d)
include hd
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private theorem cellRep122 : Rep j (z.cell D) (fun i => (d i).c) := by
  have hp : Rep j z.p (fun i => (w i).1.1) := (paneTail z) ▸ mapH_rep hw (fun t => t.1.1)
  have hc := z.cloud122 hp hq
  have hr := attachRep (fun t => t.1.1.Shape) hw hu
  have hx := attachRep (fun t => t.1.1.1.Ore t.2) hr hy
  have he := attachRep (fun t => t.1.1.1.1.1.Port t.2) (Lift.rep_map₂ Prod.mk hx hq) hc.2.2.2.2
  have hv := attachRep (fun t => t.1.1.1.1.1.1.Trial t.2 t.1.1.2 t.1.1.1.1.2.Seats) he hd
  exact readH_rep (fun t => t.1.2.Chip) (fun t => t.2.c)
    (payload_inj (hc.1.trans (mapH_rep hv (fun t => t.1.2.Chip)).symm)) hv
set_option maxRecDepth 16384 in
set_option maxHeartbeats 1200000 in
private theorem waveRep122 {f : z.Wand R} {g : ∀ i, (u i).Hom (w i).1.2} (hf : Rep j f g) :
    Rep j (z.wave D f) (fun i => (w i).2.wave (d i) (g i)) := by
  have hp : Rep j z.p (fun i => (w i).1.1) := (paneTail z) ▸ mapH_rep hw (fun t => t.1.1)
  have hc := z.cloud122 hp hq
  have ha := attachRep (fun t => t.1.1.1.Port t.2) (Lift.rep_map₂ Prod.mk hw hq) hc.2.2.2.2
  have hr := attachRep (fun t => t.1.1.1.1.Shape) ha hu
  have hx := attachRep (fun t => t.1.1.1.1.1.Ore t.2) hr hy
  have hv := attachRep (fun t => t.1.1.1.1.1.1.Trial t.1.1.2 t.2 t.1.1.1.1.2.Seats) hx hd
  have hm := attachRep (fun t => t.1.1.2.Hom t.1.1.1.1.1.1.2) hv hf
  have hD := cellRep122 hw hq hu hy hd
  obtain ⟨ht,hL,_⟩ := z.basics122 hp hq
  have hV : Rep j (z.cfg.yarn (z.cell D)) (fun i => (d i).c.Vec (w i).1.1.L) := by
    apply typeTail
    · exact models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ ht hD) hL
    · rfl
  exact readH_rep (fun t => t.1.2.c.Vec t.1.1.1.1.1.1.1.1.L) (fun t => t.1.1.1.1.1.1.2.wave t.1.2 t.2)
    (payload_inj (hV.trans (mapH_rep hm (fun t => t.1.2.c.Vec t.1.1.1.1.1.1.1.1.L)).symm)) hm
end

section
variable {z} {j : ShelfModel.Stage} {w : Sample → Boards122}
    (hw : Rep j (panelT z) w)
include hw
private theorem boardRep122 :
    Rep j z.p (fun i => (w i).1.1) ∧ Rep j z.String.val (fun i => (w i).1.2) ∧
    Rep j z.Sock.val (fun i => (w i).2.Sock) := by
  have hp : Rep j z.p (fun i => (w i).1.1) := (paneTail z) ▸ mapH_rep hw (fun t => t.1.1)
  have a : Rep j (seatTail122 z) (fun i => (w i).1) :=
    (backTail (seatTail122 z) (fun t => t.1.Panel t.2)
      (I := mapH (seatTail122 z) (fun t => t.1.Panel t.2)) z.panel rfl) ▸ mapH_rep hw Sigma.fst
  have h := sndTail (s := z.p) (x := z.String.val) (fun P : Production => P.Shape) (shapeTail z) a
  have hS : Rep j z.feed.shapes (fun i => (w i).1.1.Shape) :=
    (shapeTail z) ▸ mapH_rep hp (fun P : Production => P.Shape)
  exact ⟨hp,h,readBy122 hw (fun t => t.1.1.Shape) (fun t => t.2.Sock) hS⟩

private theorem beamBoth123 :
    Rep j z.pull (fun i => (w i).2.spool (.inl 0)) ∧
    Rep j z.push (fun i => (w i).2.spool (.inr 0)) := by
  obtain ⟨hp,hs,hb⟩ := boardRep122 hw
  have hv := viaTail (R := z.Sock) (S := z.String) hp hb hs
  have h0 : Rep j (0 : z.Pod) (fun i => (0 : (w i).1.1.Pad)) :=
    readH_rep (s := z.p) (fun P : Production => P.Pad) (fun P => 0) rfl hp
  have h1 := attachRep (fun P : Production => P.Pad) hp h0
  have h2 : Rep j z.Path (fun i => (w i).1.1.Path) := mapH_rep hp (fun P : Production => P.Path)
  have a : Rep j z.here (fun i => (Sum.inl 0 : (w i).1.1.Path)) :=
    readBy122 h1 (fun d => d.1.Path) (fun d => .inl d.2) h2
  have b : Rep j z.there (fun i => (Sum.inr 0 : (w i).1.1.Path)) :=
    readBy122 h1 (fun d => d.1.Path) (fun d => .inr d.2) h2
  have left := attachRep (fun t => t.1.1.Path) hw a
  have right := attachRep (fun t => t.1.1.Path) hw b
  exact ⟨readBy122 left (fun d => d.1.2.Sock.Hom d.1.1.2) (fun d => d.1.2.spool d.2) hv,
    readBy122 right (fun d => d.1.2.Sock.Hom d.1.1.2) (fun d => d.1.2.spool d.2) hv⟩

variable {R : z.feed.sig.Wire} {u : ∀ i, (w i).1.1.Shape} {x : z.Pool R}
    {y : ∀ i, (w i).1.1.Ore (u i)}
    {g : z.Via R z.Sock} {f : ∀ i, (u i).Hom (w i).2.Sock}
    {k : z.Ticket} {K : ∀ i, (w i).1.1.U}
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem projects122 (hu : Rep j R.val u) (hy : Rep j x y)
    (hf : Rep j g f) (hk : Rep j k K) :
    Tr j (z.Projects x (z.lot k) g)
      (fun i => FQ.Projects (y i) ((w i).2.lot (K i)) (f i)) := by
  obtain ⟨hp,_,hs⟩ := boardRep122 hw
  have t := attachRep (fun d => d.1.1.U) hw hk
  have l : Rep j (z.lot k) (fun i => (w i).2.lot (K i)) :=
    readBy122 t (fun d => d.1.1.1.Ore d.1.2.Sock) (fun d => d.1.2.lot d.2)
      (poolTail (R := z.Sock) hp hs)
  have fr : Rep j z.feed.f (fun i => (w i).1.1.frame) := mapH_rep hp Production.frame
  exact NSA.Transfer.Prog.tr_readProp _ _ _ _
    (pM121 (pM121 (pM121 (pM121 (pM121 (pM121 NSA.Transfer.Prog.models_empty fr) hu) hs) hy) l) hf)
end

private theorem print122 {z : Run} {j : ShelfModel.Stage} {a : Sample → Production}
    {s : Slot} {u v : fixed ℝ} {A : z.Col} {k : z.Ticket}
    {w : Sample → Stamp} {U V : Sample → ℝ} {M : ∀ i, (a i).Col} {K : ∀ i, (a i).U}
    (hp : Rep j z.p a) (hs : Rep j s w) (hu : Rep j u U) (hv : Rep j v V)
    (hA : Rep j A M) (hk : Rep j k K) :
    Tr j ((z.card s u v A).Print k) (fun i =>
      (Flyer.single (a i).toScenery (w i) (U i) (V i) (M i)).Print ((a i).item (K i)).sku (a i).tix) := by
  have t := Lift.rep_map₂ Prod.mk (Lift.rep_map₂ Prod.mk (Lift.rep_map₂ Prod.mk hp hs) hu) hv
  have m := attachRep (fun d => d.1.1.1.Col) t hA
  have h : Rep j (z.card s u v A) (fun i => Flyer.single (a i).toScenery (w i) (U i) (V i) (M i)) :=
    readBy122 m (fun d => Flyer d.1.1.1.1.toScenery)
      (fun d => Flyer.single d.1.1.1.1.toScenery d.1.1.1.2 d.1.1.2 d.1.2 d.2)
      (mapH_rep hp (fun P : Production => Flyer P.toScenery))
  have b := attachRep (fun P : Production => Flyer P.toScenery) hp h
  have c := attachRep (fun d => d.1.U) b hk
  have out := rep_truth (mapH_rep c (fun d => d.1.2.Print (d.1.1.item d.2).sku d.1.1.tix))
  exact out

private theorem safeRep122 {z : Run} {j : ShelfModel.Stage}
    {w : Sample → Boards122} {q : Sample → Nat.Primes} {s : Slot} {t : Sample → Stamp}
    {c : z.cfg.Cell p} {C : ∀ i, (chosen122 (w i).1.1 (q i)).Chip}
    (hw : Rep j (panelT z) w) (hq : Rep j p q) (hs : Rep j s t) (hc : Rep j c C) :
    Tr j (z.Safe s c) (fun i => (w i).1.1.Safe (t i) (C i)) := by
  have k := (z.cloud122 (boardRep122 hw).1 hq).2.2.2.2
  have a := attachRep (fun d => d.1.1.1.Port d.2) (Lift.rep_map₂ Prod.mk hw hq) k
  have b := attachRep (fun d => d.1.2.Chip) (Lift.rep_map₂ Prod.mk a hs) hc
  have v := rep_truth (mapH_rep b (fun d => d.1.1.1.1.1.1.Safe d.1.2 d.2))
  exact v

set_option maxRecDepth 12288 in
set_option maxHeartbeats 1500000 in
private theorem withData122 {R : z.feed.sig.Wire} {x : z.Pool R} (D : z.specimen p x)
    (g : z.Via R z.Sock) (s : Slot) (u v : fixed ℝ) (A : z.Col)
    (e : fixed ℕ) (r : z.cfg.Pen p) (k : z.Ticket) {goal : Prop}
    (h : ∀ (j : ShelfModel.Stage) (w : Sample → Boards122) (q : Sample → Nat.Primes)
      (S : ∀ i, (w i).1.1.Shape) (y : ∀ i, (w i).1.1.Ore (S i))
      (d : ∀ i, (w i).1.1.Trial (chosen122 (w i).1.1 (q i)) (y i) (w i).2.Seats)
      (f : ∀ i, (S i).Hom (w i).2.Sock)
      (t : Sample → Stamp) (U V : Sample → ℝ) (M : ∀ i, (w i).1.1.Col) (N : Sample → ℕ)
      (B : ∀ i, (chosen122 (w i).1.1 (q i)).Rod (w i).1.1.L (w i).1.1.L)
      (K : ∀ i, (w i).1.1.U),
      Rep j (panelT z) w → Rep j p q → Rep j R.val S → Rep j x y → Rep j D d →
      Rep j g f → Rep j s t → Rep j u U → Rep j v V → Rep j A M → Rep j e N →
      Rep j r B → Rep j k K → goal) : goal := by
  obtain ⟨j,w,q,hw,hq⟩ := pair_rep_hy (panelT z) p
  have hp := (boardRep122 hw).1
  have hS : Rep j z.feed.shapes (fun i => (w i).1.1.Shape) :=
    (shapeTail z) ▸ mapH_rep hp (fun P : Production => P.Shape)
  obtain ⟨a,S,ha⟩ := hS.exists_rep R.val
  obtain ⟨b,y,hb⟩ := (poolTail (R := R) (hp.reidx a) ha).exists_rep x
  have hw₁ := (hw.reidx a).reidx b
  have hq₁ := (hq.reidx a).reidx b
  have hs₁ := ha.reidx b
  obtain ⟨c,d,hc⟩ := (samples122 hw₁ hq₁ hs₁ hb).exists_rep D
  obtain ⟨l,f,hl⟩ := ((viaTail (R := R) (S := z.Sock) (boardRep122 hw₁).1 hs₁
    (boardRep122 hw₁).2.2).reidx c).exists_rep g
  have hw₂ := (hw₁.reidx c).reidx l
  have hq₂ := (hq₁.reidx c).reidx l
  have hp₂ := (boardRep122 hw₂).1
  obtain ⟨_,lL,lK,_⟩ := z.basics122 hp₂ hq₂
  obtain ⟨m,M,hm⟩ := (rep_arr (NF.rep_Gal lK) (NF.rep_mat lK lL lL)).exists_rep A
  obtain ⟨n,B,hn⟩ := ((penType122 hp₂ hq₂).reidx m).exists_rep r
  have hk : Rep l.stage z.Tickets (fun i => (w (a (b (c (l i))))).1.1.U) :=
    mapH_rep hp₂ (fun P : Production => P.U)
  obtain ⟨o,K,ho⟩ := ((hk.reidx m).reidx n).exists_rep k
  obtain ⟨p₁,T,ht⟩ := (rep_std o.stage Stamp).exists_rep s
  obtain ⟨p₂,U,hu⟩ := (rep_std p₁.stage ℝ).exists_rep u
  obtain ⟨p₃,V,hv⟩ := (rep_std p₂.stage ℝ).exists_rep v
  obtain ⟨p₄,N,he⟩ := (rep_std p₃.stage ℕ).exists_rep e
  exact h p₄.stage _ _ _ _ _ _ _ _ _ _ _ _ _
    (((((((hw₂.reidx m).reidx n).reidx o).reidx p₁).reidx p₂).reidx p₃).reidx p₄)
    (((((((hq₂.reidx m).reidx n).reidx o).reidx p₁).reidx p₂).reidx p₃).reidx p₄)
    (((((((((hs₁.reidx c).reidx l).reidx m).reidx n).reidx o).reidx p₁).reidx p₂).reidx p₃).reidx p₄)
    (((((((((hb.reidx c).reidx l).reidx m).reidx n).reidx o).reidx p₁).reidx p₂).reidx p₃).reidx p₄)
    ((((((((hc.reidx l).reidx m).reidx n).reidx o).reidx p₁).reidx p₂).reidx p₃).reidx p₄)
    (((((((hl.reidx m).reidx n).reidx o).reidx p₁).reidx p₂).reidx p₃).reidx p₄)
    (((ht.reidx p₂).reidx p₃).reidx p₄)
    ((hu.reidx p₃).reidx p₄)
    (hv.reidx p₄)
    ((((((hm.reidx n).reidx o).reidx p₁).reidx p₂).reidx p₃).reidx p₄)
    he
    (((((hn.reidx o).reidx p₁).reidx p₂).reidx p₃).reidx p₄)
    ((((ho.reidx p₁).reidx p₂).reidx p₃).reidx p₄)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem covers122 (p : HPrime) (s : Slot) (c : z.cfg.Cell p)
    (no : c ∉ z.flag122 p s Not) : z.Safe s c := by
  obtain ⟨j,a,q,h,k⟩ := pair_rep_hy (panelT z) p
  have m : Rep j z.p (fun i => (a i).1.1) := (paneTail z) ▸ mapH_rep h (fun x => x.1.1)
  have u := z.cloud122 m k
  have v := pairH_rep (s := z.desk122 p) (fun q => q.1.1.1.Port q.2) (z.plates122 p)
    (Lift.rep_map₂ Prod.mk h k) u.2.2.2.2
  obtain ⟨r,w,hs⟩ := (rep_std j Stamp).exists_rep s
  obtain ⟨l,x,hx⟩ := (u.1.reidx r).exists_rep c
  have g := Lift.rep_map₂ Prod.mk (v.reidx r) hs
  have f := pairH_rep (s := zipH (z.portT122 p) s) (fun t => t.1.2.Chip) (z.chip122 p s)
    (g.reidx l) hx
  have b := rep_truth (rep_ieval ((u.1.reidx r).reidx l) (rep_std _ Prop)
    (z.flagRep122 ((m.reidx r).reidx l) ((k.reidx r).reidx l) (hs.reidx l) Not) hx)
  have e := rep_truth (mapH_rep f (fun t => t.1.1.1.1.1.1.Safe t.1.2 t.2))
  apply e.mpr
  exact ((tr_not _ _ b).mp no).mono fun _ hf => not_not.mp hf

set_option maxHeartbeats 1700000 in
private theorem bill122 (p : HPrime) (s : Slot) :
    heval (z.cfg.cloud p) (z.cfg.shade (z.flag122 p s Not)) ≤
      2*z.trim + 3*z.cfg.dust p := by
  classical
  obtain ⟨j,a,q,ha,hp⟩ := pair_rep_hy z.p p
  obtain ⟨r,w,hs⟩ := (rep_std j Stamp).exists_rep s
  have ⟨hi,hm,hd,_⟩ := z.cloud122 (ha.reidx r) (hp.reidx r)
  have h := z.flagRep122 (ha.reidx r) (hp.reidx r) hs Not
  have left := rep_heval hi hm (z.cfg.shade (z.flag122 p s Not))
    (fun i c => @ite ℝ (¬ (a (r i)).Safe (w i) c) (Classical.propDecidable _) 1 0) (by
      intro c k x hx
      rw [Params.shade,ite_internal]
      exact rep_icond (rep_std _ ℝ) (rep_truthData _ _
        (rep_truth (rep_ieval (hi.reidx k) (rep_std _ Prop) (h.reidx k) hx)))
        (rep_std _ (1 : ℝ)) (rep_std _ (0 : ℝ)))
  have ht : Rep r.stage z.trim (fun i => (a (r i)).trim) :=
    mapH_rep (ha.reidx r) (fun P : Production => P.trim)
  apply (ple left (pa (pm (rep_std _ (2 : ℝ)) ht) (pm (rep_std _ (3 : ℝ)) hd))).mpr
  refine Eventually.of_forall fun i => ?_
  have hq := (a (r i)).safe_charge (chosen122 (a (r i)) (q (r i))) (w i)
  refine le_trans (le_of_eq (congrArg (chosen122 (a (r i)) (q (r i))).measure.eval ?_)) hq
  funext c
  split_ifs <;> rfl

set_option maxHeartbeats 1150000 in
lemma deep_safe [z.toPlayhouse.OffBook] (p o) (s : Slot) :
    ∀ᶠ ω in z.deep p o, z.Safe s ω.cell := by
  refine ⟨z.flag122 p s Not,?_,Eventually.of_forall fun ω => z.covers122 p s ω.cell⟩
  unfold Params.Dry
  apply AlmostLE.trans (AlmostLE.of_le (z.bill122 p s))
  have d := z.cfg.dust_fine p
  have le : z.cfg.dust p ≤ (z.n : fixed Real)⁻¹ := d.2.1.trans d.2.2
  rw [z.facts.2.1] at le
  rw [z.weather.2.2.2.1,z.weather.1]
  exact limCharge122 _ z.v.range.2 d.1 le

end Run

end OAI.NumberTheory.EllipticRank.Casting
end
end

-- OAI.NumberTheory.EllipticRank.Ambient.Radio.DepthChart
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Casting
open OAI.NumberTheory.RankCircuits Square

open Gate Gems FQ NSA Growth HX ScaleSeq
open scoped Performance

namespace Run
open Filter
variable [PrismAPI] (z : Run) [z.toPlayhouse.OffBook]
    {p : HPrime} {o : Obs z.G} (hp : z.cfg.Has p)
include hp

set_option synthInstance.maxSize 2048 in
lemma sonar_sail {x} (hx : z.Size x)
    {m : z.H.Pin o z.Sock} (hm : ((z.flood p (z.sail x)).contains (m)))
    {X : z.cfg.soil p} (h : z.cfg.sea ≤ X) :
    ((z.lock (z.sail x) z.halyard X).contains (m)) ↔
      ∀ᶠ ω in z.sonar p o, (Square.Params.Land.Holds X (ω.color (z.H.act z.pull m))) := by
  apply z.sonar_lock (z.cued_sail hx) hm hp _ h (color := fun ω => ω.color (z.H.act z.pull m))
  intro b g k
  simp_rw [z.pigment_halyard]
  exact z.reading _ hm hp k (b.bench.short_cube hx k.projects)

variable [z.Starry] {i j : z.Bit o}

set_option synthInstance.maxSize 2048 in
lemma sonar_raft (m : ((z.fleet p).contains (i)))
    {X : z.cfg.soil p} (h : z.cfg.sea ≤ X) :
    ((z.raft X).contains (i)) ↔
      ∀ᶠ ω in z.sonar p o, (Square.Params.Land.Holds X (ω.color i)) := by
  obtain ⟨a,ha,rfl⟩ := (z.anchor p).lift m
  rw [raft,(z.anchor p).mem (z.lock_le z.aboard ..) ha]
  exact z.sonar_sail hp z.size_master ha h

set_option synthInstance.maxSize 2048 in
lemma sonar_raft₂ (m : ((z.fleet p).contains (i))) (n : ((z.fleet p).contains (j)))
    {X : z.cfg.ground p} (h : z.cfg.sea ≤ X) :
    ((z.raft₂ X).contains (i.pair j)) ↔
      ∀ᶠ ω in z.sonar p o, (Square.Params.Land.Holds X (z.cfg.zip (ω.color i) (ω.color j))) := by
  obtain ⟨a,ha,rfl⟩ := (z.anchor p).lift m
  obtain ⟨c,hc,rfl⟩ := (z.anchor p).lift n
  have ac : ((z.flood p z.masts).contains (a.pair c)) := by
    rw [masts,z.flood_combine p z.aboard.toFeed z.aboard.toFeed]
    simpa using And.intro ha hc
  have e : z.H.act z.draws (a.pair c) = (z.H.act z.pull a).pair (z.H.act z.pull c) := by
    simp [draws,HX.act_prod]
  erw [← e,raft₂,(z.anchors p).mem (z.lock_le z.together ..) ac]
  refine z.sonar_lock z.together ac hp _ h (color := fun ω => z.cfg.zip
    (ω.color (z.H.act z.pull a)) (ω.color (z.H.act z.pull c))) ?_
  intro b g k
  have l := b.bench.short_cube z.size_master
    (k.projects.trans (z.projects_fst z.mast z.mast))
  have r := b.bench.short_cube z.size_master
    (k.projects.trans (z.projects_snd z.mast z.mast))
  filter_upwards [b.spec hp (b.bench.mild l), b.spec hp (b.bench.mild r)] with D u v
  rw [Session.pointsTo,HX.act_comp,HX.act_comp,
    show z.H.act g b.pin = a.pair c from k.pin] at u v
  rw [pigment_braces]
  rw [HX.act_fst,Pin.fst_pair] at u
  rw [HX.act_snd,Pin.snd_pair] at v
  exact u.zip v

omit hp in
set_option synthInstance.maxSize 2048 in
lemma short_read (m : ((z.fleet p).contains (i))) :
    ∀ᶠ b : z.Session p o in atTop, ∃ f, b.bench.Short f ∧ b.pointsTo f = i := by
  obtain ⟨a,ha,rfl⟩ := (z.anchor p).lift m
  filter_upwards [z.reached z.aboard ha] with b e
  obtain ⟨g,k⟩ := e
  refine ⟨_,b.bench.short_cube z.size_master k.projects,?_⟩
  rw [Session.pointsTo,HX.act_comp,show z.H.act g b.pin = a from k.pin]

set_option synthInstance.maxSize 2048 in
lemma sonar_track (m : ((z.fleet p).contains (i))) {u v A} (ok : z.cfg.Pass u v A) :
    ∀ᶠ ω in z.sonar p o, Same z.cfg.sea
      ((z.cfg.nib A).hit (ω.color i))
      (ω.color (z.H.act (z.base.track A) i)) := by
  rw [sonar_iff]
  filter_upwards [z.short_read m] with b e
  obtain ⟨_,h,rfl⟩ := e; exact b.spec_track hp ok h

set_option synthInstance.maxSize 2048 in
lemma sonar_diff (m : ((z.fleet p).contains (i))) (n : ((z.fleet p).contains (j))) :
    ∀ᶠ ω in z.sonar p o, Same z.cfg.sea
      (ω.color (i-j)) (ω.color i - ω.color j) := by
  rw [sonar_iff]
  filter_upwards [z.short_read m,z.short_read n] with b a c
  obtain ⟨_,h,rfl⟩ := a; obtain ⟨_,k,rfl⟩ := c
  exact b.spec_diff hp h k

set_option synthInstance.maxSize 2048 in
lemma sonar_add (m : ((z.fleet p).contains (i))) (n : ((z.fleet p).contains (j))) :
    ∀ᶠ ω in z.sonar p o, Same z.cfg.sea
      (ω.color (i+j)) (ω.color i + ω.color j) := by
  filter_upwards [z.sonar_diff hp (Zone.add_mem _ m n) n] with ω e
  rw [add_sub_cancel_right] at e
  rw [Same,add_comm (ω.color i),← sub_sub]
  exact e.symm.diff

end Run

end OAI.NumberTheory.EllipticRank.Casting
end
end

-- OAI.NumberTheory.EllipticRank.Ambient.Blues.AllCast
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Casting
open OAI.NumberTheory.RankCircuits Square Gate Gems FQ

open NSA HX Growth ScaleSeq
open scoped Performance

namespace Run
variable (z : Run)

open Filter HX.Obj
variable [PrismAPI] [z.toPlayhouse.OffBook]
variable {s t : Slot} {x y : (fixed Real)} {A : z.Col}

variable [z.Starry] [Spectrum.WAPI]

variable {I : NSA.Obj.{0}} [z.G.Small I] {u : I → Slot}

omit [Spectrum.WAPI] in
set_option synthInstance.maxSize 2048 in
lemma x_dim_sum (lu : Legal u) (h : ∀ i, z.Lamp (u i)) :
    (HX.Obj.pi (fun i => z.X (u i))).dim = z.base.unit * Scale.sum (fun i => z.G.res (u i).mu) := by
  have hX : Legal (fun i => z.X (u i)) := legal_fun fun _ _ a => z.sheets.legal_X.map (lu.map a)
  rw [HX.Obj.dim_pi (fun i => z.X (u i)) hX, ←Scale.sum_mul _
    (Scale.legal_res_of_mod (WdB122.muLegal lu) (fun i => z.size_mod (z.size_mu (h i).1)))]
  exact congrArg _ (funext fun i => z.sheet_dim (h i).mu)

variable (lu : Legal u) (h : ∀ i, z.Lamp (u i))
    (sep : ∀ i j, i ≠ j → (u i).Apart (u j))
    (hx : z.cfg.Strip x)
include lu h sep hx

set_option synthInstance.maxSize 2048 in
lemma reach_only [HFinite I] (reach : x ≤ hsum (fun i => (u i).mu))
    (p : (z.V x).El ⊤) (kill : ∀ i, z.ev (u i) x p = 0) : p = 0 := by
  apply z.note_injective
  rw [note_zero]
  apply z.detect_all lu (fun i => (h i).1) sep (z.fits hx) (z.fits hx)
    reach (z.note_axis p hx)
  intro i
  have m := Hom.pair_mem_graph.mpr (kill i)
  rw [ev,z.pair_sub,z.cast_zone (h i) hx z.handy_one,note_zero] at m
  exact m

set_option synthInstance.maxSize 2048 in
lemma reach_rank [HFinite I] (hy : z.cfg.Strip y) (le : x ≤ y)
    (reach : x ≤ hsum (fun i => (u i).mu)) :
    z.base.unit * z.G.res x ≤ (Hom.pi (fun i => z.ev (u i) y)).rank := by
  let f := Hom.pi (fun i => z.ev (u i) y)
  let g := z.louder hx hy le
  have k : (f.comp g).Injective := by
    rw [Hom.injective_iff]
    intro p e
    apply z.reach_only lu h sep hx reach
    intro i
    have hX : Legal (fun i => z.X (u i)) := legal_fun fun _ _ a => z.sheets.legal_X.map (lu.map a)
    have he : Legal (fun i => z.ev (u i) y) :=
      legal_fun fun J _ a => Plot.app (z.legal_ev.map (lu.map a)) (legal_auto y J)
    rw [←z.ev_louder hx hy le (h i), ←Hom.eval_pi (f := fun i => z.ev (u i) y) hX he,
      ←Hom.comp_apply,e,El.eval_zero]
  rw [←z.sheet_dim hx,←k.rank,Hom.rank,Hom.range,Hom.image_comp]
  exact Sub.dim_mono (f.image_mono le_top)

set_option synthInstance.maxSize 2048 in
lemma concert :
    (Hom.pi (fun i => z.ev (u i) x)).range.dim =
      z.base.unit * min (z.G.res x) (Scale.sum (fun i => z.G.res (u i).mu)) := by
  rw [mul_min_of_nonneg _ _ z.unit_pos.le]
  apply le_antisymm
  · rw [←z.sheet_dim hx,←z.x_dim_sum lu h]
    exact le_min (Hom.rank_le_left _) (Hom.rank_le_right _)
  let := z.G.small_hFinite I
  rcases le_total x (hsum (fun i => (u i).mu)) with a|a
  · exact (min_le_left ..).trans (z.reach_rank lu h sep hx hx le_rfl a)
  apply (min_le_right ..).trans
  rw [Scale.sum_res (WdB122.muLegal lu) (fun i => z.size_mod (z.size_mu (h i).1))]
  refine z.reach_rank lu h sep ⟨?_,a.trans hx.2⟩ hx a le_rfl
  letI := Scale.Small.testable z.G I
  exact WdB122.muNonneg lu

omit lu h sep in
set_option synthInstance.maxSize 2048 in
lemma split_bijective (hs : z.Lamp s) (ht : z.Lamp t) (apart : s.Apart t)
    (e : x = s.mu + t.mu) :
    ((z.ev s x).pair (z.ev t x)).Bijective := by
  refine Hom.Injective.bijective ?_ (le_of_eq ?_)
  · rw [Hom.injective_iff]
    intro p eq
    rw [Hom.pair_apply,El.ext_iff] at eq
    simp only [El.fst_pair,El.snd_pair,El.fst_zero,El.snd_zero] at eq
    obtain ⟨u,lu',either,apart',sum⟩ := WdB122.slotPair apart
    apply z.reach_only (u := u) lu'
      (fun i => (either i).elim (fun h => h.symm ▸ hs) (fun h => h.symm ▸ ht))
      apart' hx (by rw [e,sum])
    intro i
    rcases either i with h|h
    · rw [h]; exact eq.1
    · rw [h]; exact eq.2
  · rw [HX.Obj.dim_prod,z.sheet_dim hs.mu,z.sheet_dim ht.mu,z.sheet_dim hx,e,
      Scale.res_add (z.size_mod (z.size_mu hs.1)) (z.size_mod (z.size_mu ht.1)),mul_add]
end Run
end Casting
end EllipticRank
end NumberTheory
end OAI
end
end

-- OAI.NumberTheory.EllipticRank.Ambient.Lighthouse.Beam
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Casting
open OAI.NumberTheory.RankCircuits Square

open Gate Gems FQ NSA Growth HX ScaleSeq
open scoped Performance

namespace Run
section
variable [PrismAPI] (z : Run) {p : HPrime}

set_option synthInstance.maxSize 2048 in
scoped instance : Mul (z.cfg.Pen p) := ⟨Params.Rod.comp⟩
set_option synthInstance.maxSize 2048 in
scoped instance : One (z.cfg.Pen p) := ⟨.id⟩
end
end Run

namespace Run.CardSound
open Filter
variable [PrismAPI] {z : Run} [z.toPlayhouse.OffBook]
    {p : HPrime} {o : Obs z.G}
    {s : Slot} {u w : (fixed Real)} {a : z.Col}
    (k : z.CardSound s u w a)
include k

set_option synthInstance.maxSize 2048 in
lemma cued : z.Cued (z.lot (z.cardKey s u w a)) z.bull :=
  z.horn_on (z.card_fit k.stamp k.left k.right k.player) k.code

variable (l : s.b ≤ z.bar)
    {r : z.cfg.Pen p} {e : (fixed Nat)}
    (n : z.cfg.Note s r (z.cfg.atPrime p a))
    (pay : ((z.cfg.stroke (p := p) e).pen * r).Sends (z.cfg.plain s) (z.cfg.plain s))
include l n pay

set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 16384 in
set_option maxHeartbeats 1800000 in
lemma letter {R : z.feed.sig.Wire} {x : z.Pool R} {g : z.Via R z.Sock}
    (pr : z.Projects x (z.lot (z.cardKey s u w a)) g)
    (D : z.specimen p x) (safe : z.Safe s (z.cell D)) :
    Same ((z.cfg.stroke e).pen.pull (z.cfg.ghost s ⊔ z.cfg.sea))
      (r.hit (z.wave D (z.pull.comp g))) (z.wave D (z.push.comp g)) := by
  refine z.withData122 D g s u w a e r (z.cardKey s u w a) ?_
  intro j W q S y d f t U V M N B K hw hq hS hy hd hf ht hU hV hM hN hB hK
  obtain ⟨hp,hs,hsock⟩ := boardRep122 hw
  obtain ⟨h₁,h₂⟩ := beamBoth123 hw
  have hc := cellRep122 hw hq hS hy hd
  have hleft := waveRep122 hw hq hS hy hd (comp120 hp hS hsock hs hf h₁)
  have hright := waveRep122 hw hq hS hy hd (comp120 hp hS hsock hs hf h₂)
  have hpr := (projects122 hw hS hy hf hK).mp pr
  have hprint := (print122 hp ht hU hV hM hK).mp k.code
  have hcur := (rep_truth (mapH_rep hp (fun P : Production => P.Curtained))).mp z.curtain
  have hb := (z.basics122 hp hq).2.2.2.2
  have hl := (ple (Lift.rep_map Band.b (Lift.rep_map Stamp.toBand ht)) hb).mp l
  have hsafe := (safeRep122 hw hq ht hc).mp safe
  have hnote := (noteRep122 hp hq ht hB hM).mp n
  have hpay := pay122 hp hq ht hN hc hB pay
  apply (result122 hp hq ht hN hc hB hleft hright).mpr
  filter_upwards [hpr,hprint,hcur,hl,hsafe,hnote,hpay] with i a₁ a₂ a₃ a₄ a₅ a₆ a₇
  exact (W i).2.letter (d i) a₁ a₂ a₃ a₄ a₅ (N i * (d i).c.beat) a₆ a₇

set_option synthInstance.maxSize 2048 in
lemma beam [z.Starry] (hp : z.cfg.Has p)
    {i j : z.Bit o} (m : ((z.base.red₂ p (z.pairzone s u w a)).contains (i.pair j)))
    {Y : z.cfg.soil p}
    (wide : (z.cfg.stroke e).pen.pull (z.cfg.ghost s ⊔ z.cfg.sea) ≤ Y)
    (send : r.Sends z.cfg.sea Y) (low : z.cfg.sea ≤ Y) :
    ∀ᶠ ω in z.deep p o, Same Y (r.hit (ω.color i)) (ω.color j) := by
  rw [pairzone,(z.tapped_pair k.stamp k.left k.right k.player).redImage] at m
  obtain ⟨_,mem,eq⟩ := Zone.mem_image.mp m
  rw [both,HX.act_pair] at eq
  have i' := congrArg Pin.fst eq
  have j' := congrArg Pin.snd eq
  rw [Pin.fst_pair,Pin.fst_pair] at i'
  rw [Pin.snd_pair,Pin.snd_pair] at j'
  subst i; subst j
  refine (z.deep_safe p o s).mp ((z.sonar_reach k.cued mem ?_).filter_mono (z.deep_sonar ..))
  intro b g a
  filter_upwards [z.reading k.cued mem hp a (k.short_pull a.projects),
    z.reading k.cued mem hp a (k.short_push a.projects)] with D x y safe
  exact (x.hit send).trans (((k.letter l n pay a.projects D safe).mono wide).trans
    (y.symm.mono low))

end Run.CardSound

end OAI.NumberTheory.EllipticRank.Casting
end
end

-- OAI.NumberTheory.EllipticRank.Ambient.Lighthouse.DeepChart
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Casting
open OAI.NumberTheory.RankCircuits Square

open Gate Gems FQ NSA Growth HX ScaleSeq
open scoped Performance

namespace Run
open Filter
variable [PrismAPI] (z : Run) {p : HPrime}

section
variable {I : NSA.Obj.{0}} [HFinite I] (mi : z.G.Mod (z.cfg.multiple I))
    {R : z.feed.sig.Wire} (M : z.H.Zone R)
    (hot : z.cfg.Land p I → z.H.Zone R)
    (color : ∀ {o}, z.H.Pin o R → ∀ ω : z.Dot p o, z.cfg.vec ω.cell I)
    (under : ∀ X, hot X ≤ M)
    (vol : ∀ X, z.cfg.sea ≤ X →
      (OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostEq z.G.v (((hot X).dim/z.base.unit).val) (z.cfg.vol z.cfg.sea (X ⊓ z.cfg.earth))))
    (truth : ∀ {o} {i : z.H.Pin o R}, ((M).contains (i)) → ∀ {X}, z.cfg.sea ≤ X →
      (((hot X).contains (i)) ↔ ∀ᶠ ω in z.sonar p o, (Square.Params.Land.Holds X (color i ω))))
include mi under vol truth

set_option synthInstance.maxSize 2048 in
private lemma sound_through (hp : z.cfg.Has p) {o} {i : z.H.Pin o R}
    (m : ((M).contains (i))) {X} (h : z.cfg.sea ≤ X) :
    ((hot X).contains (i)) ↔ ∀ᶠ ω in z.deep p o, (Square.Params.Land.Holds X (color i ω)) := by
  refine ⟨fun e => ((truth m h).mp e).filter_mono (z.deep_sonar ..),?_⟩
  rintro ⟨f,d,seen⟩
  let Y := z.cfg.widen X f
  have l : X ≤ Y := z.cfg.le_widen ..
  have h' := h.trans l

  have eq : hot X = hot Y := by
    apply Zone.eq_of_le_of_dim_ge
    · intro _ _ k
      have a := under X k
      exact (truth a h').mpr (((truth a h).mp k).mono (fun _ b => b.mono l))
    · apply (div_le_div_iff_of_pos_right z.unit_pos).mp
      have b : (OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE z.G.v (z.cfg.vol z.cfg.sea (Y ⊓ z.cfg.earth)) (z.cfg.vol z.cfg.sea (X ⊓ z.cfg.earth))) := z.cfg.dry_widen hp mi d X
      apply Scale.R.le_iff.mpr
      exact AlmostLE.trans (AlmostEq.le (vol Y h'))
        (AlmostLE.trans b (AlmostEq.le (AlmostEq.symm (vol X h))))
  rw [eq,truth m h']
  exact seen.mono (fun _ => z.cfg.holds_widen)

end

variable [z.toPlayhouse.OffBook] [z.Starry] [Spectrum.WAPI]
    (g : Provisions z.p) (hp : z.cfg.Has p) {o : Obs z.G} {i j : z.Bit o}
include g hp

set_option synthInstance.maxSize 2048 in
lemma deep_raft (m : ((z.fleet p).contains (i)))
    {X : z.cfg.soil p} (h : z.cfg.sea ≤ X) :
    ((z.raft X).contains (i)) ↔
      ∀ᶠ ω in z.deep p o, (Square.Params.Land.Holds X (ω.color i)) :=
  z.sound_through z.cfg.modL _ z.raft (fun i ω => ω.color i) z.raft_le
    (fun _ => z.raft_dim g hp) (fun n => z.sonar_raft hp n) hp m h

set_option synthInstance.maxSize 2048 in
lemma deep_raft₂ (m : ((z.fleet p).contains (i))) (n : ((z.fleet p).contains (j)))
    {X : z.cfg.ground p} (h : z.cfg.sea ≤ X) :
    ((z.raft₂ X).contains (i.pair j)) ↔
      ∀ᶠ ω in z.deep p o, (Square.Params.Land.Holds X (z.cfg.zip (ω.color i) (ω.color j))) := by
  have a : (((z.fleet p).prod (z.fleet p)).contains (i.pair j)) := by simp [m,n]
  have s := z.sound_through z.cfg.modTwin _ z.raft₂
    (fun k ω => z.cfg.zip (ω.color k.fst) (ω.color k.snd)) z.raft₂_le
    (fun _ => z.raft₂_dim g hp) (by
      intro _ k mk Y l
      obtain ⟨x,y⟩ := Zone.mem_prod.mp mk
      simpa using z.sonar_raft₂ hp x y l)
    hp a h
  simpa using s

end Run

end OAI.NumberTheory.EllipticRank.Casting
end
end

-- OAI.NumberTheory.EllipticRank.Ambient.Radio.Ration
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Casting
open OAI.NumberTheory.RankCircuits Square

open Gate Gems FQ NSA Growth HX ScaleSeq
open scoped Performance

namespace Run
open Filter
variable [PrismAPI] (z : Run) [z.toPlayhouse.OffBook]
    {p : HPrime} {o : Obs z.G} (hp : z.cfg.Has p)
include hp

set_option synthInstance.maxSize 2048 in
abbrev hood (p : HPrime) (m : z.Mask) := z.mute p z.mast (z.blind z.bull m)

set_option synthInstance.maxSize 2048 in
lemma sonar_blind {a : z.H.Pin o z.Sock} {m}
    (ha : ((z.flood p z.mast).contains (a))) (h : ((z.hood p m).contains (a))) :
    ∀ᶠ ω in z.sonar p o, z.morse hp ω.cell ∈ m →
      (Square.Params.Land.Holds z.cfg.sea (ω.color (z.H.act z.pull a))) := by
  refine z.sonar_reach z.aboard ha (fun b g k => ?_)
  filter_upwards [k.blind hp (m := m) h z.pull,
    z.reading z.aboard ha hp k (b.bench.short_cube z.size_master k.projects)] with D l e
  exact fun hm => e.holds.mpr (l hm)

omit hp [PrismAPI] [z.toPlayhouse.OffBook] in
set_option synthInstance.maxSize 2048 in
open NSA.Transfer NSA.Transfer.Prog in
set_option maxHeartbeats 1250000 in
private lemma flip (m : z.Mask) (l : z.feed.loc) (h : l ∉ m) : l ∈ z.feed.flip m := by
  obtain ⟨j,a,ha⟩ := exists_rep_hy z.feed.f
  have u := models_push Unit (fun _ => FQ.Frame) _ _ z.feed.f _ _ models_empty ha
  have t : Rep j z.feed.loc (fun i => (a i).K.V) := rep_readType _ _ _ _ u
  obtain ⟨k,b,hb⟩ := (rep_arr t (rep_std j Prop)).exists_rep m
  obtain ⟨r,c,hc⟩ := (t.reidx k).exists_rep l
  have v := models_push Unit (fun _ => FQ.Frame) _ _ z.feed.f _ _ models_empty ((ha.reidx k).reidx r)
  have hm := hb.reidx r
  have w := models_push _ (fun q => q.2.K.V → Prop) _ _ m _ _ v hm
  have hx : Rep r.stage (z.feed.flip m) (fun i => fun d => ¬ b (r i) d) :=
    rep_read _ _ _ _ _ _ _ w
  have rl := (t.reidx k).reidx r
  exact (rep_truth (rep_ieval rl (rep_std r.stage Prop) hx hc)).mpr
    ((tr_not _ _ (rep_truth (rep_ieval rl (rep_std r.stage Prop) hm hc))).mp h)

set_option synthInstance.maxSize 2048 in
lemma sonar_prune [z.Starry] {U : z.H.Zone z.String} {i : z.Bit o}
    (l : U ≤ z.fleet p) (hi : ((U).contains (i))) (f : IPred (z.cfg.k.fin p)) :
    ∃ j, (U).contains j ∧ ∀ᶠ ω in z.sonar p o, Same z.cfg.sea
      ((z.cfg.prune (z.cfg.placeFlag f)).hit (ω.color i)) (ω.color j) := by
  obtain ⟨m,e⟩ := z.morse_exists hp f
  obtain ⟨x,hx,rfl⟩ := (z.anchor p).lift (l hi)
  let W := (z.flood p z.mast).whereIn z.pull U
  have eq : (W ⊓ z.hood p m) ⊔ (W ⊓ z.hood p (z.feed.flip m)) = W :=
    z.press.mute_split _ z.aboard.listen m W (by intro _ _ h; exact (Zone.mem_whereIn.mp h).1)
  have h : ((W).contains (x)) := Zone.mem_whereIn.mpr ⟨hx,hi⟩
  rw [← eq,Zone.mem_sup] at h
  obtain ⟨a,ha,b,hb,rfl⟩ := h
  rw [Zone.mem_inf,Zone.mem_whereIn] at ha hb
  rw [HX.act_add]
  refine ⟨_,hb.1.2,?_⟩
  filter_upwards [z.sonar_add hp (l ha.1.2) (l hb.1.2),
    z.sonar_blind hp ha.1.1 ha.2, z.sonar_blind hp hb.1.1 hb.2]
    with ω add pa pb

  by_cases k : ω.cell ∈ z.cfg.placeFlag f
  · rw [z.cfg.prune_on k]
    apply add.trans
    rw [Same,add_sub_cancel_right]
    exact pa ((e _).mp k)
  · rw [z.cfg.prune_off k]
    apply Same.symm
    rw [Same,sub_zero]
    rw [e] at k
    exact pb (z.flip _ _ k)

end Run

end OAI.NumberTheory.EllipticRank.Casting
end
end

-- OAI.NumberTheory.EllipticRank.Ambient.Radio.Till
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Casting
open OAI.NumberTheory.RankCircuits Square

open Gate Gems FQ NSA Growth HX ScaleSeq
open scoped Performance

namespace Run
variable [PrismAPI] (z : Run) [z.toPlayhouse.OffBook] [z.Starry]
    {p : HPrime} (hp : z.cfg.Has p)
include hp

set_option synthInstance.maxSize 2048 in
lemma clears_exact {x} (hx : z.Size x) {j : (fixed Nat)} (hj : j ≤ z.cfg.countMaster p)
    (l : x ≤ z.cfg.fare p j) :
    z.base.red₂ p (z.axis x) ⊓ z.raft (z.cfg.crates (p := p) j) = ⊥ := by
  have low : z.cfg.sea ≤ (z.cfg.crates j : z.cfg.soil p) := by
    rw [← z.cfg.wall_8]; exact z.cfg.sea_wall hj le_rfl
  refine bot_unique ?_
  intro o i h
  obtain ⟨m,n⟩ := Zone.mem_inf.mp h
  rw [z.sonar_raft hp (z.aboard_fleet p hx m) low] at n
  obtain ⟨a,ha,rfl⟩ := (z.sail_iso p hx).lift m
  have b : z.rangeLog x + 2 ≤ z.n * z.cfg.fare p j := by
    have hn : 0 ≤ (z.n : fixed Real) := by rw [z.facts.2.1]; exact (Q_pos _).le
    apply le_trans _ (mul_le_mul_of_nonneg_left l hn)
    rw [rangeLog,mul_sub,sub_add_eq_add_sub,sub_le_iff_le_add,add_le_add_iff_left]
    rw [z.facts.2.1,z.weather.2.2.1,z.weather.1,inv_pow,← div_eq_mul_inv]
    have he := Ej_two_le 75
    have ep := zero_lt_two.trans_le he
    apply (le_div_iff₀ (pow_pos ep 10)).mpr
    apply le_trans _ (Q_strictMono.monotone (by decide : 510000001 ≤ 1000000000))
    apply le_trans (mul_le_mul_of_nonneg_right he (pow_pos ep 10).le)
    rw [← pow_succ']
    by_contra! h
    apply (Ej_trigger 75).2.2
    refine ⟨11,?_⟩
    rw [abs_one,mul_one,abs_of_pos (Q_pos _),abs_of_pos ep,max_eq_right he]
    exact h.le
  rw [← z.sonar_sail hp hx ha low,
    z.lock_digit hp (z.cued_sail hx) (z.focus_sail hx) hj b,
    Zone.mem_bot] at n
  simp [n]

set_option synthInstance.maxSize 2048 in
lemma clears {x} (hx : z.Size x) {j : (fixed Nat)} (hj : j ≤ z.cfg.countMaster p)
    (l : (OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE z.G.v x (z.cfg.fare p j))) :
    z.base.red₂ p (z.axis x) ⊓ z.raft (z.cfg.crates (p := p) j) = ⊥ := by
  rcases le_total x (z.cfg.fare p j) with h|h
  · exact z.clears_exact hp hx hj h
  have s : z.Size (z.cfg.fare p j) := ⟨z.cfg.fare_nonneg p j,h.trans hx.2⟩
  exact bot_unique ((inf_le_inf
    (z.base.Q.red_mono p (z.widen hx s l)) le_rfl).trans
      (z.clears_exact hp s hj le_rfl).le)

end Run

end OAI.NumberTheory.EllipticRank.Casting
end
end

-- OAI.NumberTheory.EllipticRank.Ambient.Blues.Jazz
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Casting
open OAI.NumberTheory.RankCircuits Square Gate Gems FQ

open NSA HX Growth ScaleSeq
open scoped Performance

namespace Run
variable (z : Run)

open Filter HX.Obj
variable [PrismAPI] [z.toPlayhouse.OffBook]
variable {s t : Slot} {x y : (fixed Real)} {A : z.Col}

variable [z.Starry] [Spectrum.WAPI]

set_option synthInstance.maxSize 2048 in
lemma wise : Frost.Wise z.cfg (X := z.X) z.res where
  legal_X := z.sheets.legal_X
  legal_r := z.legal_res
  self hs := z.ev_self (z.lamp_live hs)
  trans hs e p := z.res_ev ((z.lamp_live hs).mono e) p (z.lamp_live hs).mu
  split hs h :=
    let k := z.lamp_live hs
    z.split_bijective k.mu (k.mono (Frost.Wise.fore_le ..)) (k.mono (Frost.Wise.aft_le ..))
      h.apart h.sum

set_option synthInstance.maxSize 2048 in
def jazz (p : Printing z.sheets) : Printing z.sheets :=
  { p with
    ev := z.ev
    br := z.br
    res := z.res
    rad := z.wise.dial
    legal_ev := z.legal_ev
    legal_br := z.legal_br
    legal_res := z.legal_res
    legal_rad := z.wise.legal }

set_option synthInstance.maxSize 2048 in
abbrev club (p : Printing z.sheets) := z.plates (z.jazz p)

variable (p : Printing z.sheets) (sec : SectionPage (z.plates p))
include sec

set_option synthInstance.maxSize 2048 in
lemma kept_sections : SectionPage (z.club p) := by
  cases sec
  constructor <;> assumption

set_option synthInstance.maxSize 2048 in
lemma club_ev_vx (hs : z.Lamp s) {B} (ok : z.cfg.Pass x y B) :
    (z.ev s y).comp ((z.club p).vx x y B) =
      (z.br s (z.cfg.vert B)).comp (z.ev s x) := by
  let := z.kept_sections p sec
  obtain ⟨d,e⟩ := (z.club p).vx_desc ok
  rw [e]
  exact z.ev_vx hs ok d

set_option synthInstance.maxSize 2048 in
lemma club_cold : ColdPage (z.club p) where
  ev_self hs := z.ev_self (z.lamp_live hs)
  ev_pi_dim_mass hx lu h sep :=
    z.concert lu (fun i => z.lamp_live (h i)) sep hx.strip
  br_one hs := z.br_one (z.lamp_live hs)
  br_add hs a b := z.br_add (z.lamp_live hs)
    (z.cheap_handy z.v a) (z.cheap_handy z.v b) (z.cheap_handy z.v (a.add b))
  br_mul hs a b := z.br_mul (z.lamp_live hs)
    (z.cheap_handy z.v a) (z.cheap_handy z.v b) (z.cheap_handy z.v (a.mul b))
  br_full hs a f := z.br_full (z.lamp_live hs) (z.cheap_handy z.v a) f
  ev_vx hs ok := z.club_ev_vx p sec (z.lamp_live hs) ok
  res_ev hs e hx := z.res_ev (z.lamp_live hs) e hx.strip
  res_br hs e a := z.res_br (z.lamp_live hs) e (z.cheap_handy z.v a)
  rad_on hs := z.wise.dial_on hs
  rad_rank_mass hs c := z.wise.dial_rank hs _
    (fun _ e => z.sheet_dim ((z.lamp_live hs).mono e).mu) c
  res_rad hs e := z.wise.dial_res hs e

  rad_br {_ A} hs a := z.wise.dial_map z.wise hs (fun t => z.br t A)
    (fun _ e => z.res_br (z.lamp_live hs) e (z.cheap_handy z.v a))

set_option synthInstance.maxSize 2048 in
lemma club_plus : PlusPage (z.club p) where
  plus_ev_self hs := z.ev_self (z.lamp_extra hs)
  plus_res hs e hx := z.res_ev (z.lamp_extra hs) e hx.strip
  plus_ev_one hs ok := by
    have k := z.lamp_extra hs
    simpa only [z.cfg.vert_one,z.br_one k,Hom.id_comp] using! z.club_ev_vx p sec k ok
end Run
end Casting
end EllipticRank
end NumberTheory
end OAI
end
end

-- OAI.NumberTheory.EllipticRank.Ambient.Lighthouse.Beacon
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Casting
open OAI.NumberTheory.RankCircuits Square

open Gate Gems FQ NSA Growth HX ScaleSeq
open scoped Performance

namespace Run
open scoped OAI.NumberTheory.EllipticRank.Casting.Run
open Filter Params
variable [PrismAPI] (z : Run) [z.toPlayhouse.OffBook] [z.Starry]
    {t : Printing z.sheets} (col : z.Colored t)
    {p : HPrime} (hp : z.cfg.Has p) {s : Slot} {x : (fixed Real)}
include col hp

set_option synthInstance.maxSize 2048 in
lemma duplex {y a} {o} {i j : z.Bit o}
    (hs : z.cfg.Live s) (hx : z.cfg.Width x) (hy : z.cfg.Width y) (ha : z.cfg.CheapB a)
    (m : ((z.base.red₂ p ((z.plates t).MM s x y a)).contains (i.pair j)))
    {r : z.cfg.Pen p} {e}
    (n : z.cfg.Note s r (z.cfg.atPrime p a))
    (pay : ((z.cfg.stroke (p := p) e).pen * r).Sends (z.cfg.plain s) (z.cfg.plain s)) :
    ∀ᶠ ω in z.deep p o, Same ((z.cfg.stroke e).pen.pull ((Square.Params.Wind.blow (z.cfg.stroke 8) (z.cfg.plain s))))
      (r.hit (ω.color i)) (ω.color j) := by
  have low := z.cfg.sea_plain hp hs
  have b := z.lamp_live hs
  have hw : z.cfg.Strip (max y s.mu) :=
    ⟨hy.strip.1.trans (le_max_left ..), max_le hy.strip.2 b.mu.2⟩
  have k : z.CardSound s x (max y s.mu) a :=
    ⟨b.1,z.strip_fits hx.strip,z.strip_fits hw,z.cheap_handy z.v ha⟩
  have l : s.b ≤ z.cfg.bar := hs.1.trans (slotLimit122 z.cfg)
  refine k.beam l n pay hp (z.base.Q.red_mono _ (col.guard_MM hs hx hy ha) m) ?_ ?_ ?_
  · exact Rod.pull_mono _ (sup_le (z.cfg.ghost_wind_berth ..) low)
  · rw [← Rod.pull_iff,← Rod.mul_pull,Rod.pull_iff]
    exact ((Wind.sends ..).mpr pay).on low
  · rw [Rod.pull_iff,←Rod.send_iff,Wind.send]
    exact (z.cfg.gust_le ..).trans low

end Run

end OAI.NumberTheory.EllipticRank.Casting
end
end

-- OAI.NumberTheory.EllipticRank.Ambient.Lighthouse.Daymark
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Casting
open OAI.NumberTheory.RankCircuits Square

open Gate Gems FQ NSA Growth HX ScaleSeq
open scoped Performance

open HX.Obj in
set_option synthInstance.maxSize 2048 in
private lemma pair_zero (z : Chassis) (p) {X Y : z.C.Obj}
    (f : (HX.Hom (X) (Y))) {o} {i : z.H.Pin o X.wire} (m : ((z.red₂ p f.ker.zone).contains (i))) :
    ((z.red₂ p f.graph.zone).contains (i.pair 0)) := by
  have l : f.ker.prod ⊥ ≤ f.graph := by
    refine Sub.le_iff.mpr (fun x h => ?_)
    rw [Sub.mem_prod,Hom.mem_ker,Sub.mem_bot] at h
    exact Hom.mem_graph.mpr (h.1.trans h.2.symm)
  apply z.Q.red_mono p (show f.ker.zone.prod (⊥ : Y.Sub).zone ≤ _ from Sub.zone_le.mpr l)
  rw [QBar.red_prod]; simp [m]

open Params in
set_option synthInstance.maxSize 2048 in
private lemma calm [PrismAPI] (z : Params) (p) :
    (z.stroke (p := p) 0).pen = 1 := by
  rw [← Wind.pen_one]
  congr 1
  have h := z.stroke_add (p := p) 0 0
  simpa using h.symm

namespace Run
open scoped OAI.NumberTheory.EllipticRank.Casting.Run
open Filter Params
variable [PrismAPI] (z : Run) [z.toPlayhouse.OffBook] [z.Starry]
    {t : Printing z.sheets} (col : z.Colored t)
    {p : HPrime} (hp : z.cfg.Has p) {s : Slot} {x : (fixed Real)}
include col hp

set_option synthInstance.maxSize 2048 in
lemma monochrome [Spectrum.WAPI] (g : Provisions z.p)
    (hs : z.cfg.Live s ∨ z.cfg.Extra s) (hx : z.cfg.Width x) :
    z.base.red₂ p ((z.plates t).ev s x).ker.zone ≤
      z.raft (p := p) (z.cfg.ghost s ⊔ z.cfg.sea) := by
  intro o i m
  have mem := pair_zero z.base p _ m
  rw [col.ev_card hs hx] at mem
  have mx : ((z.base.red₂ p (z.sheets.v x)).contains (i)) :=
    z.base.Q.red_mono p ((z.plates t).ev s x).ker.hi m
  rw [z.axis_strip hx.strip] at mx

  let Y := z.cfg.ghost (p := p) s ⊔ z.cfg.sea
  have low : z.cfg.sea ≤ Y := le_sup_right
  have h := z.strip_fits hx.strip
  apply (z.deep_raft g hp (z.aboard_fleet p h mx) low).mpr

  have b := z.lamp hs
  have k : z.CardSound s x s.mu 1 :=
    ⟨b.1,h,z.strip_fits b.mu,z.handy_one⟩
  have l : s.b ≤ z.cfg.bar := by
    rcases hs with t|t
    · exact t.1.trans (slotLimit122 z.cfg)
    · exact t.2.2.trans (slotLimit122 z.cfg)

  have n : z.cfg.Note s 1 (z.cfg.atPrime p 1) := by
    rw [show z.cfg.atPrime p 1 = 1 by first | rfl | simp [std_add,std_mul,std_neg]]
    exact z.cfg.note_one _
  have h₀ : ∀ᶠ ω in z.deep p o, (Square.Params.Land.Holds Y (ω.color 0)) :=
    (z.deep_raft g hp (Zone.zero_mem _) low).mp (Zone.zero_mem _)
  have u := k.beam (e := 0) l n (by
    rw [calm]
    exact Rod.Sends.mul (Rod.sends_one.mpr le_rfl) (Rod.sends_one.mpr le_rfl))
    hp mem (by rw [calm,Rod.one_pull]) (Rod.sends_one.mpr low) low
  filter_upwards [u,h₀] with ω v a
  rw [Rod.one_hit] at v
  exact v.holds.mpr a

end Run

end OAI.NumberTheory.EllipticRank.Casting
end
end

-- OAI.NumberTheory.EllipticRank.Ambient.Blues.CoverCharge
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Casting
open OAI.NumberTheory.RankCircuits Square Gate Gems FQ

open NSA HX Growth ScaleSeq
open scoped Performance

namespace Run
variable (z : Run)

open Filter HX.Obj
variable [PrismAPI] [z.toPlayhouse.OffBook]
variable {s t : Slot} {x y : (fixed Real)} {A : z.Col}

variable [z.Starry] [Spectrum.WAPI]

set_option synthInstance.maxSize 2048 in
abbrev duetMask (s : Slot) (x y : (fixed Real)) (A : z.Col) : ((HX.Obj.prod (z.V x) (z.V y))).Sub :=
  ((z.ev s x).prod (z.ev s y)).preimage (z.br s A).graph

set_option synthInstance.maxSize 2048 in
lemma mem_duet {a : (z.V x).El ⊤} {b : (z.V y).El ⊤} :
    ((z.duetMask s x y A).contains (a.pair b)) ↔ z.br s A (z.ev s x a) = z.ev s y b := by
  simp [duetMask]

variable (hs : z.Lamp s) (hx : z.cfg.Strip x) (hy : z.cfg.Strip y) (ha : z.Handy A)
include hs hx hy ha

set_option synthInstance.maxSize 2048 in
lemma sold_one {a : (z.V x).El ⊤} {c : (z.V y).El ⊤}
    (play : ∀ᶠ b : z.Bench in atTop, b.mark s c = b.tint s A (b.mark s a)) :
    z.br s A (z.ev s x a) = z.ev s y c := by
  apply z.marked_ext hs
  filter_upwards [play,z.ev_mark hs hx a,z.ev_mark hs hy c,z.br_mark hs ha (z.ev s x a)]
    with b e x y t
  rw [t,x,y,e]

set_option synthInstance.maxSize 2048 in
lemma sold_duet (le : s.mu ≤ y) :
    z.ribbon s x y A = z.duetMask s x y A := by
  refine sold_out (sample := fun _ => True) trivial
    (fun U all => top_unique (Sub.le_iff.mpr (fun _ _ => all _ trivial))) ?_ ?_
  · exact fun _ m => z.mem_duet.mpr (z.sold_one hs hx hy ha (z.ribbon_play hs hx hy ha m))
  · apply mask_fee _ (z.ev_epi hs hy le) _ (z.ribbon_dim hs hx hy ha)
    apply Sub.ext; intro; rw [Sub.mem_vert,z.mem_duet,Hom.mem_ker,Hom.apply_zero,Hom.apply_zero,eq_comm]

omit hs hx ha in
set_option synthInstance.maxSize 2048 in
lemma duet_widen {w} (hs : z.Lamp s) (hw : z.cfg.Strip w) (le : y ≤ w) :
    (z.duetMask s x y A).zone ≤ (z.duetMask s x w A).zone := by
  let R := z.duetMask s x y A
  have step {v : ((HX.Obj.prod (z.V x) (z.V y))).El ⊤} (m : ((R).contains (v))) :
      (((z.duetMask s x w A).zone).contains ((z.note v.fst).pair (z.note v.snd))) := by
    rw [←z.louder_note hy hw le v.snd, ←z.pair_sub,z.mem_duet,
      z.ev_louder hy hw le hs, ←z.mem_duet,El.eta]
    exact m
  rw [Zone.le_iff]
  intro p m
  have h := step (v := ((HX.Obj.prod (z.V x) (z.V y))).view p (R.hi m)) (Sub.view_mem.mpr m)
  rw [←Pin.eta (z := p)]
  exact h

set_option synthInstance.maxSize 2048 in
lemma mm_guard (p : Printing z.sheets) :
    (z.club p).MM s x y A ≤ z.pairzone s x (max y s.mu) A := by
  have hw : z.cfg.Strip (max y s.mu) :=
    ⟨hy.1.trans (le_max_left ..), max_le hy.2 hs.mu.2⟩
  rw [←z.ribbon_zone hs hx hw ha, z.sold_duet hs hx hw ha (le_max_right ..)]
  exact z.duet_widen hy hs hw (le_max_left ..)
end Run
end Casting
end EllipticRank
end NumberTheory
end OAI
end
end

-- OAI.NumberTheory.EllipticRank.Ambient.Lighthouse.CastOff
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Casting
open OAI.NumberTheory.RankCircuits Square

open Gate Gems FQ NSA Growth HX ScaleSeq
open scoped Performance

namespace Run
variable [PrismAPI] (z : Run) [z.toPlayhouse.OffBook]

set_option synthInstance.maxSize 2048 in
abbrev flotilla : Buoyant z.base where
  master := z.fleet
  hot := z.raft
  hotPair := z.raft₂
  legal_master := z.legal_fleet
  legal_hot := z.legal_raft
  legal_hotPair := z.legal_raft₂
  germ := z.deep

variable [Spectrum.WAPI]

set_option synthInstance.maxSize 2048 in
lemma fair [z.Starry] (g : Provisions z.p)
    {t : Printing z.sheets} (col : z.Colored t) :
    Fair (z.boat t z.flotilla) where
  toSectionPage := col.toSectionPage
  toColdPage := col.toColdPage
  toPlusPage := col.toPlusPage
  sharp_eq := rfl
  space := rfl
  unit_pos := z.unit_pos
  dim_strip hx := Eq.trans (congrArg Zone.dim (z.axis_strip hx)) (z.dims (z.strip_fits hx))
  under hx _ := by
    exact Eq.trans_le (congrArg (z.base.red₂ _) (z.axis_strip hx))
      (z.aboard_fleet _ (z.strip_fits hx))
  hot_le := z.raft_le
  hotPair_le := z.raft₂_le
  dim_hot := z.raft_dim g
  dim_hotPair := z.raft₂_dim g
  hot_sea := z.raft_sea
  hot_earth := z.raft_earth g
  color_iff hp _ low m := z.deep_raft g hp m low
  pair_color_iff hp _ low m n := z.deep_raft₂ g hp m n low
  color_add hp m n := (z.sonar_add hp m n).filter_mono (z.deep_sonar ..)
  hot_roll hp k _ low m := z.raft_roll hp k low m
  clears {p x j} hp hx hj l := by
    change z.base.red₂ p (z.sheets.v x) ⊓ z.raft (z.cfg.crates (p := p) j) = ⊥
    rw [z.axis_strip hx]; exact z.clears hp (z.strip_fits hx) hj l
  color_track hp ok m _ := (z.sonar_track hp m ok).filter_mono (z.deep_sonar ..)
  color_prune hp l m f := by
    obtain ⟨j,u,h⟩ := z.sonar_prune hp l m f
    exact ⟨j,u,h.filter_mono (z.deep_sonar ..)⟩
  monochrome hp hs hx := z.monochrome col hp g hs hx
  duplex hp hs hx hy ha m _ _ n pay := z.duplex col hp hs hx hy ha m n pay

set_option synthInstance.maxSize 2048 in
theorem launch : z.Launch :=
  fun g _ _ col => ⟨_,z.fair g col⟩

end Run

end OAI.NumberTheory.EllipticRank.Casting
end
end
end
section
-- SPDX-License-Identifier: Apache-2.0
-- openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2


-- OAI.NumberTheory.EllipticRank.Ambient.Blues.InkCart
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Casting
open OAI.NumberTheory.RankCircuits Square Gate Gems FQ

open NSA HX Growth ScaleSeq
open scoped Performance

namespace Run
variable (z : Run)

open Filter HX.Obj
variable [PrismAPI] [z.toPlayhouse.OffBook]
variable {s t : Slot} {x y : (fixed Real)} {A : z.Col}

variable [z.Starry] [Spectrum.WAPI]

set_option synthInstance.maxSize 2048 in
local instance : (⊤ : Obs z.G).q.Small Quota := inferInstanceAs (z.G.Small Quota)

set_option synthInstance.maxSize 2048 in
abbrev castBox (x : (fixed Real)) := HX.Obj.pi (fun _ : Quota => z.V x)

set_option synthInstance.maxSize 2048 in
def castCart (c : Quote) (f : z.cfg.Cart) : ((HX.Obj.prod (z.castBox c.x) (z.V c.y))).Sub :=
  ((HX.Obj.prod (z.castBox c.x) (z.V c.y))).hull (z.cartzone c f)

omit [Spectrum.WAPI] [z.Starry] in
set_option synthInstance.maxSize 2048 in
lemma den_box (x y) : ((HX.Obj.prod (z.castBox x) (z.V y))).den = ⊥ := by
  apply den_prod _ rfl
  exact Zone.pi_bot

omit [Spectrum.WAPI] in
set_option synthInstance.maxSize 2048 in
lemma box_dim (h : z.cfg.Strip x) : (z.castBox x).dim =
    z.G.res (hcard Quota) * (z.base.unit * z.G.res x) := by
  rw [castBox,HX.Obj.dim_pi (fun _ : Quota => z.V x) (legal_fun fun J _ _ => legal_auto (z.V x) J),Scale.sum_const,z.sheet_dim h]

variable (sale : z.NilSale) {c : Quote} {f : z.cfg.Cart}
    (hc : z.cfg.Client c) (hf : z.cfg.Filled c f)
include sale hc hf

omit [Spectrum.WAPI] in
set_option synthInstance.maxSize 2048 in
lemma castCart_zone : (z.castCart c f).zone = z.cartzone c f := by
  obtain ⟨x,y⟩ := hc.wide rfl
  apply hull_eq (z.den_box ..)
  have en : (z.castBox c.x).num = Zone.pi (fun _ : Quota => z.sheets.v c.x) :=
    HX.Obj.pi_num (X := fun _ : Quota => z.V c.x) (legal_fun fun J _ _ => legal_auto (z.V c.x) J)
  refine (z.cartzone_le sale hc hf).trans (le_of_eq ?_)
  exact (congrArg₂ Zone.prod
    (en.trans (by rw [z.axis_width x.1]))
    (z.axis_width y.1)).symm

omit [Spectrum.WAPI] in
set_option synthInstance.maxSize 2048 in
lemma castCart_dim :
    (z.castBox c.x).dim + (z.V c.y).dim - (z.X c.s).dim ≤ (z.castCart c f).dim := by
  obtain ⟨x,y⟩ := hc.wide rfl
  rw [z.box_dim x.1.strip,z.sheet_dim y.1.strip,z.sheet_dim (z.lamp_live hc.live).mu,
    mul_left_comm, ←mul_add,←mul_sub,
    Sub.dim,z.castCart_zone sale hc hf,z.den_box,Zone.dim_bot,sub_zero]
  exact z.cartzone_dim sale hc hf

set_option synthInstance.maxSize 2048 in
lemma castCart_lane (a : (z.castBox c.x).El ⊤) (b : (z.V c.y).El ⊤)
    (m : ((z.castCart c f).contains (a.pair b)))
    (i : Quota) (mute : ∀ j, j ≠ i → a.eval j = 0) :
    z.br c.s (f i) (z.ev c.s c.x (a.eval i)) = z.ev c.s c.y b := by
  obtain ⟨x,y⟩ := hc.wide rfl
  apply z.sold_one (z.lamp_live hc.live) x.1.strip y.1.strip
    (z.cheap_handy z.v ((hf i).cheap hc y))
  induction a using El.ind with | view p h =>
  induction b using El.ind with | view q k =>
  rw [El.pair_view, Sub.view_mem,z.castCart_zone sale hc hf] at m
  have e j (ne : j ≠ i) : (p.pair q).fst.eval j = 0 := by
    have t := mute j ne
    rw [El.eval_view] at t
    rw [Pin.fst_pair]; exact congrArg (z.note (x := c.x)) t
  have r := z.cart_playback sale hc hf m i e
  simp only [Pin.fst_pair,Pin.snd_pair] at r
  simp only [El.eval_view]
  exact r
end Run
end Casting
end EllipticRank
end NumberTheory
end OAI
end
end

-- OAI.NumberTheory.EllipticRank.Ambient.Blues.ReturnTickets
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Casting
open OAI.NumberTheory.RankCircuits Square Gate Gems FQ

open NSA HX Growth ScaleSeq
open scoped Performance

namespace Run
variable (z : Run)

open Filter HX.Obj
variable [PrismAPI] [z.toPlayhouse.OffBook]
variable {s t : Slot} {x y : (fixed Real)} {A : z.Col}

variable [z.Starry] [Spectrum.WAPI]

set_option synthInstance.maxSize 2048 in
abbrev lane (x : (fixed Real)) (i : Quota) : (HX.Hom (z.V x) (z.castBox x)) :=
  Hom.single (fun _ => z.V x) i

set_option synthInstance.maxSize 2048 in
def samples (a : (z.castBox x).El ⊤) :=
  ∃ (i : Quota), ∃ p, a = z.lane x i p

set_option synthInstance.maxSize 2048 in
local instance : (⊤ : Obs z.G).q.Small Quota := inferInstanceAs (z.G.Small Quota)

omit [z.Starry] [Spectrum.WAPI] in
set_option synthInstance.maxSize 2048 in
lemma gen (U : (z.castBox x).Sub)
    (h : ∀ a, z.samples a → ((U).contains (a))) : U = ⊤ := by
  have hA : Legal (fun _ : Quota => z.V x) := legal_fun fun J _ _ => legal_auto (z.V x) J
  apply top_unique
  rw [Sub.le_iff]
  intro a _
  rw [← El.sum_single_eval a hA]
  refine U.sum_mem (fun i => h _ ⟨i,_,rfl⟩) ?_
  have he : Legal (fun i => a.eval i) := fun T =>
    Plot.app (Plot.app (Plot.app (Plot.app (El.legal_eval T)
      (legal_auto Quota T)) (plot_proof fun _ => inferInstanceAs (z.G.Small Quota))) (hA T)) (legal_auto a T)
  exact legal_fun fun J t ht =>
    Plot.app (Plot.app (Plot.app (Plot.app (Hom.legal_apply J)
      (Plot.app (hA J) ht)) (legal_auto (z.castBox x) J))
      (Plot.app (Plot.app (Plot.app (Plot.app (Hom.legal_single J)
        (legal_auto Quota J)) (plot_proof fun _ => inferInstanceAs (z.G.Small Quota))) (hA J)) ht))
      (Plot.app (he J) ht)

variable (p : Printing z.sheets)

set_option synthInstance.maxSize 2048 in
abbrev targetCart (c : Quote) (f : z.cfg.Cart) :=
  (z.club p).maskCols c.s c.x c.y f ⊥

set_option synthInstance.maxSize 2048 in
lemma target_lane {c : Quote} {f : z.cfg.Cart} (i : Quota)
    (a : (z.V c.x).El ⊤) (b : (z.V c.y).El ⊤) :
    ((z.targetCart p c f).contains ((z.lane c.x i a).pair b)) ↔
      z.br c.s (f i) (z.ev c.s c.x a) = z.ev c.s c.y b := by
  exact WdB123.maskLane (z.club p) (I := Quota) c.s c.x c.y f
    (legal_ieval_const f) i a b

set_option synthInstance.maxSize 2048 in
lemma target_vert (c : Quote) (f : z.cfg.Cart) :
    (z.targetCart p c f).vert = (z.ev c.s c.y).ker := by
  exact WdB123.maskVert (z.club p) (I := Quota) c.s c.x c.y f
    (legal_ieval_const f) (z.ticketNo 0)

variable (sale : z.NilSale)
include sale

set_option synthInstance.maxSize 2048 in
lemma sold_cart {c : Quote} {f : z.cfg.Cart}
    (hc : z.cfg.Client c) (hf : z.cfg.Filled c f) :
    z.castCart c f = z.targetCart p c f := by
  obtain ⟨_,y⟩ := hc.wide rfl
  refine sold_out (sample := z.samples)
    ⟨z.ticketNo 0,0,(Hom.apply_zero _).symm⟩ z.gen ?_ ?_
  · rintro a b ⟨i,t,rfl⟩ m
    have hA : Legal (fun _ : Quota => z.V c.x) := legal_fun fun J _ _ => legal_auto (z.V c.x) J
    have h := z.castCart_lane sale hc hf _ _ m i
      (fun j ne => Hom.eval_single_of_ne ne hA)
    rw [lane,Hom.eval_single_self hA] at h
    exact (z.target_lane ..).mpr h
  · exact mask_fee _
      (z.ev_epi (z.lamp_live hc.live) y.1.strip (hc.live.lt.le.trans y.2))
      (z.target_vert p c f) (z.castCart_dim sale hc hf)

set_option synthInstance.maxSize 2048 in
lemma cart_zone {c : Quote} {f : z.cfg.Cart}
    (hc : z.cfg.Client c) (hf : z.cfg.Filled c f) :
    (z.targetCart p c f).zone = z.cartzone c f := by
  rw [←z.sold_cart p sale hc hf, z.castCart_zone sale hc hf]
end Run
end Casting
end EllipticRank
end NumberTheory
end OAI
end
end

-- OAI.NumberTheory.EllipticRank.Ambient.Blues.Guard
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Casting
open OAI.NumberTheory.RankCircuits Square Gate Gems FQ

open NSA HX Growth ScaleSeq
open scoped Performance

namespace Run
variable (z : Run)

variable [PrismAPI] [Spectrum.WAPI] [z.toPlayhouse.OffBook]

section
variable [z.Starry] (sale : z.NilSale) (p : Printing z.sheets)
include sale

set_option synthInstance.maxSize 2048 in
lemma club_sale : (z.club p).Sale := by
  intro c f hc hf
  have e : ((z.club p).X c.s).hull ⊥ = ⊥ := by
    apply Obj.Sub.zone_injective
    simp [HX.Obj.hull]
  rw [Plates.costCart,Plates.bill,e]
  change z.base.height (z.targetCart p c f).zone ≤ _
  rw [z.cart_zone p sale hc hf]
  exact z.cartzone_price sale hc hf

set_option synthInstance.maxSize 2048 in
lemma colored_jazz (sec : SectionPage (z.plates p)) :
    z.Colored (z.jazz p) where
  toSectionPage := z.kept_sections p sec
  toColdPage := z.club_cold p sec
  toPlusPage := z.club_plus p sec
  sale := z.club_sale sale p
  ev_card hs hx := z.cast_zone (z.lamp hs) hx.strip z.handy_one
  br_card hs a := z.cast_zone (z.lamp_live hs) hs.mu.strip (z.cheap_handy z.v a)
  cart hc hf := z.cart_zone p sale hc hf
  guard_MM hs hx hy a := z.mm_guard (z.lamp_live hs) hx.strip hy.strip (z.cheap_handy z.v a) p

end

set_option synthInstance.maxSize 2048 in
theorem blues : z.Guard := by
  rintro ⟨stars,_,p,sec⟩ sale
  exact ⟨z.jazz p,z.colored_jazz sale p sec⟩
end Run
end Casting
end EllipticRank
end NumberTheory
end OAI
end
end

-- OAI.NumberTheory.EllipticRank.Ambient.Perform
section
namespace OAI.NumberTheory.EllipticRank.Casting
open OAI.NumberTheory.RankCircuits Square NSA

theorem perform [PrismAPI] [Spectrum.WAPI]
    (geo : Geo.Goal) (gate : Gate.Audience) (host : Hospitality)
    (fees : ∃ K0, 10^12 ≤ K0 ∧ Uniform K0)
    (ready : Oracle.Ready) (mill : FQ.Delivery) :
    Delivered := by
  exact schedule geo gate host fees ready mill {
    regatta := regatta
    span z := z.span
    guard z := z.blues
    launch z := z.launch }

end OAI.NumberTheory.EllipticRank.Casting
end
end
section
-- SPDX-License-Identifier: Apache-2.0
-- openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2

set_option maxRecDepth 4096 in
theorem Conjectures.Bsd.ClosureErCabLaunchV1Reserve :
    ∀ (n : ℕ), 739 ∣ n ^ 739 - n :=
  fun n =>
    have small : ∀ k : Fin 28, 2 ≤ k.val → ¬ k.val ∣ 739 := of_decide_eq_true rfl
    have bound : Nat.sqrt 739 < 28 := Nat.sqrt_lt.mpr (of_decide_eq_true rfl)
    letI : Fact (Nat.Prime 739) :=
      ⟨Nat.prime_def_le_sqrt.mpr ⟨of_decide_eq_true rfl, fun m hm h =>
        small ⟨m, lt_of_le_of_lt h bound⟩ hm⟩⟩
    Nat.ModEq.dvd' ((ZMod.natCast_eq_natCast_iff n (n ^ 739) 739).mp
      ((ZMod.pow_card (n : ZMod 739)).symm.trans (Nat.cast_pow n 739).symm))
end
section
-- SPDX-License-Identifier: Apache-2.0
-- openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2
end
