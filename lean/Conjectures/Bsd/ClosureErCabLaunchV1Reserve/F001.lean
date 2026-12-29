import Conjectures.Bsd.ClosureErCabLaunchV1Reserve.D092
section
-- SPDX-License-Identifier: Apache-2.0
-- openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2
open OAI_S2Pin.NumberTheory.RankCircuits.Growth renaming AlmostEq→qAE5,AlmostLE→qAL5,Much→qMU5
-- OAI.NumberTheory.EllipticRank.ANG.Shade
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.ANG
open Wind
variable {ι:Type} [Fintype ι] {E:Studio ι}
variable {A B D:Type}
open OAI.NumberTheory.RankCircuits DeskTheory DeskTheory.Proof
open LEX.Env Filter
variable {k:Sector ι} {f:Face ι} {m:ℕ} [NeZero m]
open Spectrum
open scoped NumberField
variable {S:Scene} {K:Type} [Field K] [NumberField K]
  {P:Setup K S} {α:Type}
def Lit (a:Chart S ι) (k:Sector ι) (T:SKU K A) (trim:ℝ)
    (d:Desk P α) (x:α→A→ℤ):Prop:=
  T.TrueOn trim d x∧∀ i,Haze a k d (fun u=>x u i)
structure Wash (a:Chart S ι) (k:Sector ι) (T:SKU K A) (trim:ℝ)
    (d:Desk P α) (x fog:α→A→ℤ):Prop where
  haze (i:A):Haze a k d (fun u=>x u i)
  dyed (v:FinPlace K) (c:Stripe K A) (mc:c ∈ T.stripes)
      (j:Band) (ij:SKU.In c trim j)
      (U:Set (Space ι)) (cell:IsCell U) (band:U ⊆ (frame a).slab j):
    ((∀ q ∈ U,mom ι q ∈ k.cone) →
      (d.world v).Tag (frame a) U (v.2.comp c.emb) c.m (c.form ∘ (x+fog))) ∧
    ((∀ q ∈ U,mom ι q ∉ k.cone) →
      (d.world v).Tag (frame a) U (v.2.comp c.emb) c.m (c.form ∘ x))
def Fits (T:SKU K A) (side:ℝ) (x:α→A→ℤ):Prop:=
  ∀ u i,|(x u i:ℝ)|≤ side * Real.exp (T.width i)
abbrev castLetter (m:ℕ) (x:α→A→ℤ):α→A→ZMod m:=
  fun u i=>x u i
structure Clear (k:Sector ι) (T:SKU E.K A) (trim side:ℝ)
    (x:E.Ω→A→ℤ):Prop where
  lit:∀ᶠ c in E.lex.charts,Lit E.a k T trim c.gallery (x ∘ c.emb)
  typed:Typed k x
  fits:Fits T side x
structure Shade (τ:E.lex.Trace) (X:Exact E.Ω) (k:Sector ι)
    (T:SKU E.K A) (trim side fee:ℝ)
    (ideal:E.Ω→A→ZMod m) (x fog:E.Ω→A→ℤ):Prop where
  typed:Typed k x
  fits:Fits T side x
  colorful:Colorful fog
  live:τ.Live X x
  ghost:τ.Live X fog
  price:τ.H X fog≤ fee
  wash:∀ᶠ c in E.lex.charts,Wash E.a k T trim c.gallery (x ∘ c.emb) (fog ∘ c.emb)
  tracks (i:A):Agree
      (fun u=>ideal u i - castLetter m x u i)
      (proj k (fun u=>castLetter m fog u i))
def Shaded (τ:E.lex.Trace) (X:Exact E.Ω) (k:Sector ι)
    (T:SKU E.K A) (trim side fee:ℝ)
    (ideal:E.Ω→A→ZMod m):Prop:=
  ∃ x fog,Shade τ X k T trim side fee ideal x fog
structure Flake (k:Sector ι) (y:E.Ω→ℤ):Prop where
  haze:∀ᶠ c in E.lex.charts,Haze E.a k c.gallery (y ∘ c.emb)
  typed:Typed k y
  fits:fits y 1
abbrev stroke (z:Sector ι) (m:ℕ) [NeZero m]
    (x:E.Ω→A→ℤ) (y:E.Ω→ℤ):E.Ω→A→ZMod m:=
  fun u i=>proj z (fun v=>(x v i:ZMod m) * (y v:ZMod m)) u
def Grazes (k l z:Sector ι) (b:ℝ):Prop:=
  ∀ p ∈ k.cone,∀ q ∈ l.cone,p+q ∈ z.cone→q none≤ b * (p+q) none
end OAI.NumberTheory.EllipticRank.ANG
end
end
-- OAI.NumberTheory.EllipticRank.Desk.Connection
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Desk
open OAI.NumberTheory.RankCircuits NSA Growth ScaleSeq HX Casting Square
namespace Roost
open FQ
variable (z:Roost) {x y:(fixed Real)} {s:Slot}
abbrev S:=z.piece.plates .mid .solo
abbrev W:=z.M.Width
section
variable (v w:View) (l:v.level≤ w.level)
private abbrev rz5 (l:v.level≤ w.level):Zoom (z.input v):=
  ⟨w.level,l,(z.input w).g_large⟩
private abbrev zc5 (l:v.level≤ w.level):Chute (rz5 z v w l) (z.fuel v).toMill (z.fuel w).toMill:=
  z.mill.chute _
private theorem pp1:(rz5 z v w l).up (z.showing v).pairWire=(z.showing w).pairWire:=by
  apply Subtype.ext
  unfold Zoom.up Performance.pairWire Input.pair Performance.padWire
  rfl
private theorem pp2:(rz5 z v w l).up (z.showing v).rawWire=(z.showing w).rawWire:=by
  apply Subtype.ext
  unfold Zoom.up Performance.rawWire
  rfl
private abbrev pp3 (a:(z.showing v).U):(z.fuel w).toMill.C.Zone ((rz5 z v w l).up (z.showing v).pairWire):=
  (pp1 z v w l).symm ▸ z.traceMask w a
private abbrev liftOre115 {u:Input} (r:Zoom u) {a:u.Reg} (x:u.Ore a):r.high.Ore (r.up a):=x
private theorem eqUse115 {u:Input} (m:Mill u) {a b:u.Reg} (p:a=b)
    (x:u.Ore a) (y:u.Ore b) (e:HEq x y):
    (p.symm ▸ m.ingot y:m.C.Zone a)=m.ingot x:=by
  subst b
  cases e
  rfl
private theorem me1 (a:(z.showing v).U):
    HEq ((z.showing v).mask a) ((z.showing w).mask a):=by
  unfold Performance.mask
  rfl
private abbrev chest (a:(z.showing v).U):
    (z.fuel w).toMill.C.Zone ((rz5 z v w l).up (z.showing v).pairWire):=
  z.traceMask w a
private abbrev box1 (a:(z.showing v).U):Prop:=
    (zc5 z v w l).drop (a:=(z.showing v).pairWire) (z.traceMask w a)=z.traceMask v a
private theorem ty115:
    (z.input v).Ore (z.showing v).pairWire=(z.input w).Ore (z.showing w).pairWire:=by
  unfold Input.Ore Performance.pairWire Input.pair Performance.padWire
  rfl
private lemma liftOreEq115 {u:Input} (r:Zoom u) {a:u.Reg} (x:u.Ore a):HEq (liftOre115 r x) x:=by
  unfold liftOre115
  rfl
open NSA.Transfer NSA.Transfer.Prog
private lemma hr115.{u1,u2} {Γ:Type u1} {F:Γ→Type u2} {f:∀ t,F t}
    {d:Env Γ} {A B:NSA.Obj.{u2}} (h:A=B) {p:Fits Γ F f d A} {q:Fits Γ F f d B}:
    HEq (Prog.read Γ F f d A p) (Prog.read Γ F f d B q):=by
  subst B
  rfl
private theorem nt115 (x:(z.showing v).Mark):
    HEq ((z.showing v).note x) ((z.showing w).note x):=by
  unfold Performance.note
  apply hr115
  exact ty115 z v w
private theorem nt215 (x:(z.showing v).Mark):
    HEq ((z.showing v).note x) ((z.showing w).note x):=by
  unfold Performance.note
  exact hr115 (ty115 z v w)
private theorem nt315 (a:(z.showing v).U):
    HEq (liftOre115 (rz5 z v w l) ((z.showing v).note ((z.showing v).mask a)))
      ((z.showing w).note ((z.showing w).mask a)):=by
  refine HEq.trans (b:=(z.showing v).note ((z.showing v).mask a)) ?_ ?_
  · exact liftOreEq115 (rz5 z v w l) _
  exact (nt115 z v w _).trans (congrArg (z.showing w).note (eq_of_heq (me1 z v w a))).heq
set_option maxHeartbeats 180000 in
private theorem dropUse115 {u:Input} {r:Zoom u} {m:Mill u} {n:Mill r.high} (c:Chute r m n)
    {a:u.Reg} {b:r.high.Reg} (p:r.up a=b) (x:u.Ore a) (y:r.high.Ore b)
    (e:HEq (liftOre115 r x) y) (h:u.Fine x):
    c.drop (a:=a) (p.symm ▸ n.ingot y)=m.ingot x:=by
  have E:=eqUse115 n p (liftOre115 r x) y e
  exact (congrArg (c.drop (a:=a)) E).trans (c.drop_ingot h)
private theorem pp4 (a:(z.showing v).U):
    (zc5 z v w l).drop (a:=(z.showing v).pairWire) (pp3 z v w l a)=z.traceMask v a:=by
  exact dropUse115 (zc5 z v w l) (pp1 z v w l)
    ((z.showing v).note ((z.showing v).mask a)) ((z.showing w).note ((z.showing w).mask a))
    (nt315 z v w l a) ((z.showing v).fine_note _)
private theorem pp5 (a:(z.showing v).U):box1 z v w l a:=by
  exact pp4 z v w l a
private abbrev pr115 (v:View):=(z.input v).pair (z.rawWire v) (z.rawWire v)
private abbrev pins115 (a:(z.showing v).U):=
  (zc5 z v w l).drop (a:=z.pr115 v) (z.pins w a)=z.pins v a
private abbrev pin115 (a:(z.showing v).U):=
  (zc5 z v w l).drop (a:=z.rawWire v) (z.pin w a)=z.pin v a
private theorem pad115:(rz5 z v w l).up (z.showing v).padWire=(z.showing w).padWire:=by
  apply Subtype.ext
  unfold Zoom.up Performance.padWire
  rfl
private theorem tm115:(z.input v).Map (z.showing v).padWire (z.rawWire v) =
    (z.input w).Map (z.showing w).padWire (z.rawWire w):=by
  unfold Input.Map Performance.padWire Playhouse.rawWire Performance.rawWire
  rfl
private theorem pk115:
    HEq ((z.showing v).pick 0) ((z.showing w).pick 0):=by
  unfold Performance.pick
  apply hr115
  exact tm115 z v w
private theorem pairEq115 {u:Input} (r:Zoom u) (a b:u.Reg)
    {c d:r.high.Reg} (pa:r.up a=c) (pb:r.up b=d):
    r.up (u.pair a b)=r.high.pair c d:=by
  subst c d
  apply Subtype.ext
  unfold Zoom.up Input.pair
  rfl
private theorem upEq115 {u:Input} (r:Zoom u) {a b:u.Reg} (f:u.Map a b):
    HEq (r.upMap (a:=a) (b:=b) f) f:=by
  unfold Zoom.upMap Input.Map Zoom.up
  rfl
private abbrev duo115 {u:Input} {a b:u.Reg} (f:u.Map a b):u.Map (u.pair a a) (u.pair b b):=
  @Knobs.Arr.prod u.knobs a b a b f f
private abbrev pickD115 (v:View):=
  duo115 (u:=z.input v) ((z.showing v).pick 0)
open NSA.ShelfModel Gems
private abbrev J117:=ShelfModel.Stage
private lemma pu5.{u,v}{j:J117}{Γ:Type u}{A:Γ→Type v}{I:NSA.Obj.{v}}
 {e:Transfer.Prog.Env Γ}{x:I}{s:ShelfModel.Sample→Γ}{y:∀ i,A (s i)}
 (t:Transfer.Prog.Models j e s)(h:Rep j x y):
 Transfer.Prog.Models j (Transfer.Prog.push Γ A I e x) (fun i=>⟨s i,y i⟩):=
 Transfer.Prog.models_push _ _ _ _ _ _ _ t h
private lemma rd5.{u,v}{J:J117}{Γ:Type u}{A:Γ→Type v}{f:∀ t,A t}
  {e:NSA.Transfer.Prog.Env Γ}{I:NSA.Obj.{v}}{h:NSA.Transfer.Prog.Fits Γ A f e I}
  {s:Sample→Γ}{T:Sample→Type v}{y:∀ i,T i}
  (t:Models J e s)(eq:GermKit.pay J (fun i=>f (s i))=GermKit.pay J y):
  Rep J (NSA.Transfer.Prog.read Γ A f e I h) y:=
 (rep_read _ _ _ _ _ h _ t).trans eq
private lemma tTL.{u,v}{J:J117}{Γ:Type u}{A:Γ→Type v}{e:NSA.Transfer.Prog.Env Γ}
  {s:Sample→Γ}{T:Sample→Type v}
  (t:Models J e s)(eq:(fun i=>A (s i))=T):Rep J (readType Γ A e) T:=by
 subst T
 exact rep_readType _ _ _ _ t
private theorem viaRep115 {j:ShelfModel.Stage} {P Q:NSA.Obj.{0}} {A:Sample→Type}
    {p:P} {q:Q} {f:∀i,A i} (x:Rep j p f) (y:Rep j q f):HEq p q:=by
  have h:P=Q:=x.type.unique y.type
  subst Q
  exact (x.unique y).heq
private theorem pv115 {j:ShelfModel.Stage} {P Q:NSA.Obj.{0}} {A:Sample→Type}
    {p:P} {q:Q} {f:∀i,A i} (t:P=Q) (e:HEq p q) (x:Rep j p f):Rep j q f:=by
  subst Q
  cases e
  exact x
section
variable {i:Input} {a b:i.Reg} {j:ShelfModel.Stage} {F:Sample→Frame}
  {A B:∀t,Shape (F t).g} {f:i.Map a b} {X:∀t,(A t).Hom (B t)}
private theorem pr5 (h:Rep j i.f F) (u:Rep j a.val A)
    (k:Rep j b.val B) (p:Rep j f X):
    Rep j (duo115 (u:=i) f) (fun t=>((X t).comp (LinearMap.fst (F t).g.𝕜 (A t).Sig (A t).Sig)).prod
      ((X t).comp (LinearMap.snd (F t).g.𝕜 (A t).Sig (A t).Sig))):=by
  have r:Rep j (i.pair a a).val (fun t=>(A t).prod (A t)):=by
    apply rd5
    · exact pu5 (pu5 (pu5 models_empty h) u) u
    · rfl
  have l:Rep j (@Knobs.fst i.knobs a a) (fun t=>LinearMap.fst (F t).g.𝕜 (A t).Sig (A t).Sig):=by
    apply rd5
    · exact pu5 (pu5 (pu5 models_empty h) u) u
    · rfl
  have d:Rep j (@Knobs.snd i.knobs a a) (fun t=>LinearMap.snd (F t).g.𝕜 (A t).Sig (A t).Sig):=by
    apply rd5
    · exact pu5 (pu5 (pu5 models_empty h) u) u
    · rfl
  have c:Rep j (@Knobs.Arr.comp i.knobs (i.pair a a) a b f (@Knobs.fst i.knobs a a))
      (fun t=>(X t).comp (LinearMap.fst (F t).g.𝕜 (A t).Sig (A t).Sig)):=by
    apply rd5
    · exact pu5 (pu5 (pu5 (pu5 (pu5 (pu5 models_empty h) r) u) k) p) l
    · rfl
  have o:Rep j (@Knobs.Arr.comp i.knobs (i.pair a a) a b f (@Knobs.snd i.knobs a a))
      (fun t=>(X t).comp (LinearMap.snd (F t).g.𝕜 (A t).Sig (A t).Sig)):=by
    apply rd5
    · exact pu5 (pu5 (pu5 (pu5 (pu5 (pu5 models_empty h) r) u) k) p) d
    · rfl
  apply rd5
  · exact pu5 (pu5 (pu5 (pu5 (pu5 (pu5 models_empty h) r) k) k) c) o
  · rfl
end
private theorem pdEq115:HEq (z.pickD115 v) (z.pickD115 w):=by
  obtain ⟨j,t,p⟩:=exists_rep_hy z.p
  have a (s:View):Rep j ((z.showing s).padWire).val (fun k=>(t k).Stereo (t k).shard):=by
    apply rd5
    · exact pu5 models_empty p
    · rfl
  have b (s:View):Rep j ((z.showing s).rawWire).val (fun k=>(t k).Raw (t k).shard):=by
    apply rd5
    · exact pu5 models_empty p
    · rfl
  have r:Rep j (z.input v).f (fun k=>(t k).frame):=Lift.rep_map Production.frame p
  have q:Rep j ((z.input v).Map (z.showing v).padWire (z.showing v).rawWire)
      (fun k=>((t k).Stereo (t k).shard).Hom ((t k).Raw (t k).shard)):=
    by
      apply tTL
      · exact pu5 (pu5 (pu5 models_empty r) (a v)) (b v)
      · rfl
  obtain ⟨s,X,h⟩:=q.exists_rep ((z.showing v).pick 0)
  have l:=pv115 (tm115 z v w) (pk115 z v w) h
  exact viaRep115 (pr5 (i:=z.input v) (a:=(z.showing v).padWire) (b:=(z.showing v).rawWire)
      (f:=(z.showing v).pick 0) (r.reidx s) ((a v).reidx s) ((b v).reidx s) h)
    (pr5 (i:=z.input w) (a:=(z.showing w).padWire) (b:=(z.showing w).rawWire)
      (f:=(z.showing w).pick 0) (r.reidx s) ((a w).reidx s) ((b w).reidx s) l)
private theorem di5 {u:Input} {r:Zoom u} {m:Mill u} {n:Mill r.high} (ch:Chute r m n)
    (a b:u.Reg) {c d:r.high.Reg} (pa:r.up a=c) (pb:r.up b=d)
    (f:u.Map a b) (g:r.high.Map c d) (h:HEq (r.upMap (a:=a) (b:=b) f) g)
    (U:n.C.Zone c) (V:m.C.Zone a) (e:ch.drop (a:=a) (pa.symm ▸ U)=V):
    ch.drop (a:=b) (pb.symm ▸ (U.image g))=V.image f:=by
  subst c d
  have E:=eq_of_heq h
  subst g V
  exact ch.drop_image (a:=a) (b:=b) _ _
private theorem ps5 (a:(z.showing v).U): z.pins115 v w l a:=by
  have p:=pad115 z v w l
  have q:=pp2 z v w l
  have e:=(upEq115 (rz5 z v w l) (z.pickD115 v)).trans (pdEq115 z v w)
  exact di5 (zc5 z v w l) (z.showing v).pairWire (z.pr115 v)
    (pp1 z v w l) (pairEq115 (rz5 z v w l) _ _ q q)
    (duo115 (u:=z.input v) ((z.showing v).pick 0)) (duo115 (u:=z.input w) ((z.showing w).pick 0)) e
    (z.traceMask w a) (z.traceMask v a) (pp4 z v w l a)
private abbrev fst115 (u:Input) (a:u.Reg):u.Map (u.pair a a) a:=
  @Knobs.fst u.knobs a a
private theorem fstEq115:
    HEq (fst115 (z.input v) (z.rawWire v)) (fst115 (z.input w) (z.rawWire w)):=by
  unfold fst115 Knobs.fst
  apply hr115
  unfold Input.Map Input.pair Playhouse.rawWire Performance.rawWire
  rfl
private theorem pn115 (a:(z.showing v).U): z.pin115 v w l a:=by
  have q:=pp2 z v w l
  exact di5 (zc5 z v w l) (z.pr115 v) (z.rawWire v)
    (pairEq115 (rz5 z v w l) _ _ q q) q
    (fst115 (z.input v) (z.rawWire v)) (fst115 (z.input w) (z.rawWire w))
    ((upEq115 (rz5 z v w l) _).trans (fstEq115 z v w)) (z.pins w a) (z.pins v a) (ps5 z v w l a)
private abbrev m5 (v:View):=z.piece.plates v .big
private abbrev h5 (v:View):=z.piece.plates v .solo
private abbrev u5 (v:View):=z.marquee v .solo
private abbrev x5 (v:View):=z.marquee v .big
private def sl5 (wx:(z.raw v).Width x)
    :
    Shuttle (zc5 z v w l) ((z.h5 w).V x) ((z.h5 v).V x) where
  toCable:=Cable.plain (zc5 z v w l) (z.rawWire v)
  num:=by
    change (Cable.plain (zc5 z v w l) (z.rawWire v)).zip ((z.h5 w).v x) =
      (z.h5 v).v x
    refine (Cable.zip_plain (c:=zc5 z v w l) (a:=z.rawWire v) ((z.h5 w).v x)).trans ?_
    rw [z.signed.solo v wx,z.signed.solo w wx]
    exact pn115 z v w l (z.t.cube x)
  den:=Cable.zip_bot _
end
theorem drop_trace (a:(z.showing .mid).U):box1 z .mid .high (View.range .mid).2 a:=
  pp5 z .mid .high (View.range .mid).2 a
theorem drop_pins (a:(z.showing .mid).U):z.pins115 .mid .high (View.range .mid).2 a:=
  ps5 z .mid .high (View.range .mid).2 a
theorem drop_pin (a:(z.showing .mid).U):z.pin115 .mid .high (View.range .mid).2 a:=
  pn115 z .mid .high (View.range .mid).2 a
def solo (wx:z.W x):Shuttle z.chute (z.H.V x) (z.S.V x):=
  z.sl5 .mid .high (View.range .mid).2 wx
local instance localH:(z.H.V x).Lucid:=⟨rfl⟩
local instance localS:(z.S.V x).Lucid:=⟨rfl⟩
local instance localM:(z.M.V x).Lucid:=⟨rfl⟩
def choir (wx:z.W x):Shuttle z.chute ((z.H.V x).pow Chorus) (z.M.V x) where
  toCable:=((z.solo wx).pow Chorus).toCable
  num:=((z.solo wx).pow Chorus).num.trans (by
    refine (Obj.pi_num (X:=fun _:Chorus=>z.S.V x) (legal_fun fun J _ _=>legal_auto (z.S.V x) J)).trans ?_
    exact (z.signed.chorus .mid wx).symm)
  den:=by
    exact ((z.solo wx).pow Chorus).den.trans (by
      letI h:(z.S.V x).Lucid:=⟨rfl⟩
      letI:=Obj.Lucid.pow (z.S.V x) Chorus
      exact Obj.Lucid.den (X:=(z.S.V x).pow Chorus))
def link (wx:z.W x):Relay z.chute Chorus (z.H.V x) (z.M.V x):=
  @Relay.lift (z.input .mid) z.zoom (z.fuel .mid).toMill (z.fuel .high).toMill
    z.chute (z.H.V x) (z.M.V x) Chorus _ ⟨rfl⟩ (z.choir wx)
set_option synthInstance.maxSize 2048 in
section
variable (v w:View) (l:v.level≤ w.level)
private abbrev an5 (wx:(z.raw v).Width x) (wy:(z.raw v).Width y)
    (R:(HX.Obj.prod ((z.h5 w).V x) ((z.h5 w).V y)).Sub):=
    (((z.sl5 v w l wx).prod (z.sl5 v w l wy)).send R).zone =
      (zc5 z v w l).drop (a:=z.pr115 v) R.zone
private theorem send115 (wx:(z.raw v).Width x) (wy:(z.raw v).Width y)
    (R:(HX.Obj.prod ((z.h5 w).V x) ((z.h5 w).V y)).Sub):
    z.an5 v w l wx wy R:=by
  refine congrArg (@Chute.drop _ _ _ _ (zc5 z v w l) (z.pr115 v)) ?_
  change R.zone.image (Knobs.Arr.prod (Knobs.id (z.h5 w).w) (Knobs.id (z.h5 w).w))=R.zone
  apply Zone.ext
  intro t
  simp [Zone.mem_image,act_prod]
end
theorem send_anchor (wx:z.W x) (wy:z.W y) (R:((HX.Obj.prod (z.H.V x) (z.H.V y))).Sub):
    z.an5 .mid .high (View.range .mid).2 wx wy R:=
  z.send115 .mid .high (View.range .mid).2 wx wy R
theorem ear_desc (wx:z.W x) (i:Chorus):
    Descends (z.M.V x) (z.S.V x) (z.ear .mid i):=by
  constructor
  · change (z.M.v x).image _≤(z.S.V x).num
    rw [z.signed.chorus .mid wx,Zone.image_le_iff]
    intro p hp
    have:z.M.G.Small Chorus:=inferInstance
    rw [Zone.mem_pi (U:=fun _:Chorus=>z.S.v x)
      (legal_fun fun J _ _=>legal_auto z.S.w J)
      (legal_fun fun J _ _=>legal_auto (z.S.v x) J)] at hp
    exact hp i
  · rw [Obj.Lucid.den,Zone.image_bot]
def listen (wx:z.W x) (i:Chorus):=(z.ear_desc wx i).hom
theorem listen_raw (wx:z.W x) (i:Chorus) (u:(z.M.V x).El ⊤):
    ((z.listen wx i) u).raw=u.raw.eval i:=
  Obj.El.raw_hom _ _
theorem listen_run (wx:z.W x) (i:Chorus):
    (z.choir wx).run (z.solo wx) (Hom.eval (fun _=>z.H.V x) i)=z.listen wx i:=by
  apply Shuttle.Knot.run
  exact ⟨Spell.eval _ i,Spell.ofDesc (z.ear_desc wx i),(z.solo wx).eval_square i⟩
section
variable (v w:View) (l:v.level≤ w.level)
private def chf5 (wx:(z.raw v).Width x):Shuttle (zc5 z v w l) (((z.h5 w).V x).pow Chorus) ((z.m5 v).V x) where
  toCable:=((z.sl5 v w l wx).pow Chorus).toCable
  num:=((z.sl5 v w l wx).pow Chorus).num.trans (by
    refine (Obj.pi_num (X:=fun _:Chorus=>(z.h5 v).V x) (legal_fun fun J _ _=>legal_auto ((z.h5 v).V x) J)).trans ?_
    exact (z.signed.chorus v wx).symm)
  den:=by
    exact ((z.sl5 v w l wx).pow Chorus).den.trans (by
      letI h:((z.h5 v).V x).Lucid:=⟨rfl⟩
      letI:=Obj.Lucid.pow ((z.h5 v).V x) Chorus
      exact Obj.Lucid.den (X:=((z.h5 v).V x).pow Chorus))
private def lk5 (wx:(z.raw v).Width x):Relay (zc5 z v w l) Chorus ((z.h5 w).V x) ((z.m5 v).V x):=
  @Relay.lift (z.input v) (rz5 z v w l) (z.fuel v).toMill (z.fuel w).toMill
    (zc5 z v w l) ((z.h5 w).V x) ((z.m5 v).V x) Chorus _ ⟨rfl⟩ (z.chf5 v w l wx)
private theorem ed115 (wx:(z.raw v).Width x) (i:Chorus):
    Descends ((z.m5 v).V x) ((z.h5 v).V x) (z.ear v i):=by
  constructor
  · change ((z.m5 v).v x).image _≤((z.h5 v).V x).num
    rw [z.signed.chorus v wx,Zone.image_le_iff]
    intro p hp
    have:(z.m5 v).G.Small Chorus:=inferInstance
    rw [Zone.mem_pi (U:=fun _:Chorus=>(z.h5 v).v x)
      (legal_fun fun J _ _=>legal_auto (z.h5 v).w J)
      (legal_fun fun J _ _=>legal_auto ((z.h5 v).v x) J)] at hp
    exact hp i
  · letI:((z.m5 v).V x).Lucid:=⟨rfl⟩
    rw [Obj.Lucid.den,Zone.image_bot]
private def lst115 (wx:(z.raw v).Width x) (i:Chorus):=(z.ed115 v wx i).hom
private local instance sLuc115:((z.h5 v).V x).Lucid:=⟨rfl⟩
private local instance mLuc115:((z.m5 v).V x).Lucid:=⟨rfl⟩
private theorem raw115 (wx:(z.raw v).Width x) (i:Chorus) (u:((z.m5 v).V x).El ⊤):
    ((z.lst115 v wx i) u).raw=u.raw.eval i:=
  Obj.El.raw_hom _ _
private theorem lr115 (wx:(z.raw v).Width x) (i:Chorus):
    (z.chf5 v w l wx).run (z.sl5 v w l wx) (Hom.eval (fun _=>(z.h5 w).V x) i)=z.lst115 v wx i:=by
  apply Shuttle.Knot.run
  exact ⟨Spell.eval _ i,Spell.ofDesc (z.ed115 v wx i),(z.sl5 v w l wx).eval_square i⟩
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 122000 in
private theorem hd115 (wx:(z.raw v).Width x) (wy:(z.raw v).Width y)
    {f:(HX.Hom ((z.h5 w).V x) ((z.h5 w).V y))} {g:(HX.Hom ((z.h5 v).V x) ((z.h5 v).V y))} {b:(HX.Hom ((z.m5 v).V x) ((z.m5 v).V y))}
    (fg:(z.sl5 v w l wx).run (z.sl5 v w l wy) f=g)
    (ears:∀ i,(z.lst115 v wy i).comp b=g.comp (z.lst115 v wx i)):
    (z.lk5 v w l wx).Runs (z.lk5 v w l wy) f b:=by
  have:(z.m5 v).G.Small Chorus:=inferInstance
  unfold Relay.Runs lk5
  letI h:((z.h5 w).V x).Lucid:=⟨rfl⟩
  letI k:((z.h5 w).V y).Lucid:=⟨rfl⟩
  refine (@Relay.lift_run (z.input v) (rz5 z v w l) (z.fuel v).toMill (z.fuel w).toMill (zc5 z v w l)
    ((z.h5 w).V x) ((z.h5 w).V y) ((z.m5 v).V x) ((z.m5 v).V y) Chorus _ h k (z.chf5 v w l wx) (z.chf5 v w l wy) f).trans ?_
  apply Hom.ext;intro u
  apply Obj.El.raw_inj.mp
  refine Pin.pi_ext (W:=fun _:Chorus=>(z.h5 v).w)
    (hW:=legal_fun fun J _ _=>legal_auto (z.h5 v).w J) fun i=>?_
  rw [←z.raw115 v wy,←z.raw115 v wy,←Hom.comp_apply,←Hom.comp_apply,ears,
    ←fg,←z.lr115 v w l wy,←z.lr115 v w l wx]
  have ev:(Hom.eval (fun _=>(z.h5 w).V y) i).comp (f.pow Chorus) =
      f.comp (Hom.eval _ i):=Hom.ext fun _=>by simp
  have q:=(z.chf5 v w l wx).run_comp (z.chf5 v w l wy) (z.sl5 v w l wy)
    (Hom.eval (fun _=>(z.h5 w).V y) i) (f.pow Chorus)
  have r:=(z.chf5 v w l wx).run_comp (z.sl5 v w l wx) (z.sl5 v w l wy)
    f (Hom.eval (fun _=>(z.h5 w).V x) i)
  have E:=q.symm.trans ((congrArg ((z.chf5 v w l wx).run (z.sl5 v w l wy)) ev).trans r)
  exact congrArg (fun k:HX.Hom ((z.m5 v).V x) ((z.h5 v).V y)=>(k u).raw) E
private theorem lp115 (wx:(z.raw v).Width x) (wy:(z.raw v).Width y)
    {f:(HX.Hom ((z.h5 w).V x) ((z.h5 w).V y))} {g:(HX.Hom ((z.h5 v).V x) ((z.h5 v).V y))} {b:(HX.Hom ((z.m5 v).V x) ((z.m5 v).V y))}
    (a:(z.showing v).U)
    (hf:f.graph.zone=z.pins w a)
    (hg:g.graph.zone=z.pins v a)
    (ears:∀ i,b.graph.zone.image ((z.ear v i).prod (z.ear v i))≤ g.graph.zone):
    (z.lk5 v w l wx).Runs (z.lk5 v w l wy) f b:=by
  apply z.hd115 v w l (g:=g)
  · apply Hom.graph_injective
    apply Obj.Sub.zone_injective
    refine (z.send115 v w l wx wy f.graph).trans ?_
    rw [hf,hg]
    exact z.ps5 v w l _
  · intro i;apply Hom.ext;intro u
    rw [Hom.comp_apply,Hom.comp_apply,eq_comm,←Hom.pair_mem_graph,←Obj.El.raw_sub_mem]
    apply ears i
    apply Zone.mem_image.mpr
    refine ⟨(u.pair (b u)).raw,by rw [Obj.El.raw_sub_mem];simp,?_⟩
    simp [act_prod,lst115]
private theorem le115 (hs:(z.m5 v).Extra s) (wx:(z.raw v).Width x):
    (z.lk5 v w l wx).Runs (z.lk5 v w l ((z.x5 v).matinee hs)) ((z.h5 w).ev s x) ((z.m5 v).ev s x):=by
  have p:=z.signed.ev w (s:=s) (Or.inr hs) wx
  have q:=z.signed.ev v (Or.inr hs) wx
  exact z.lp115 v w l (g:=(z.h5 v).ev s x) _ _ (z.t.card s x 1) p.solo q.solo q.ear
private theorem lb115 (hs:(z.m5 v).Live s) {A} (ha:(z.m5 v).CheapB A):
    (z.lk5 v w l hs.mu).Runs (z.lk5 v w l hs.mu) ((z.h5 w).br s A) ((z.m5 v).br s A):=by
  have p:=z.signed.br w (s:=s) hs ha
  have q:=z.signed.br v hs ha
  exact z.lp115 v w l (g:=(z.h5 v).br s A) _ _ (z.t.card s s.mu A) p.solo q.solo q.ear
private theorem swap115 {u:Input} (r:Zoom u) (M:Mill r.high)
    (a:u.Reg) {b:r.high.Reg} (p:r.up a=b) (f:u.Map a a) (g:r.high.Map b b)
    (h:HEq (r.upMap (a:=a) (b:=a) f) g) (t:M.C.Pin ⊤ (r.up a)):
    M.C.act (@Knobs.id r.high.knobs (r.up a)) (M.C.act (p.symm ▸ g:r.high.Map (r.up a) (r.up a)) t) =
    M.C.act (r.upMap (a:=a) (b:=a) f) (M.C.act (@Knobs.id r.high.knobs (r.up a)) t):=by
  subst b
  have e:=eq_of_heq h
  subst g
  exact (M.C.act_id _).trans (congrArg (M.C.act (r.upMap (a:=a) (b:=a) f)) (M.C.act_id _).symm)
private theorem se115 (A:(z.raw v).intGrid):HEq (z.strut v A) (z.strut w A):=by
  unfold Playhouse.strut Performance.strut
  apply hr115
  unfold Input.Map Performance.rawWire
  rfl
set_option synthInstance.maxSize 2048 in
private theorem ls115 (wx:(z.raw v).Width x) (wy:(z.raw v).Width y)
    (A:(z.m5 v).intGrid)
    (hf:Descends ((z.h5 w).V x) ((z.h5 w).V y) (z.strut w A))
    (hg:Descends ((z.h5 v).V x) ((z.h5 v).V y) (z.strut v A))
    (hb:Descends ((z.m5 v).V x) ((z.m5 v).V y) (z.bank v .big A)):
    (z.lk5 v w l wx).Runs (z.lk5 v w l wy) hf.hom hb.hom:=by
  apply z.hd115 v w l (g:=hg.hom)
  · apply Shuttle.Knot.run
    refine ⟨Spell.ofDesc hf,Spell.ofDesc hg,fun u=>?_⟩
    exact swap115 (rz5 z v w l) (z.fuel w).toMill (z.rawWire v) (pp2 z v w l)
      (z.strut v A) (z.strut w A) ((upEq115 (rz5 z v w l) _).trans (se115 z v w A)) u
  · intro i
    apply Hom.ext;intro u
    apply Obj.El.raw_inj.mp
    rw [Hom.comp_apply,Hom.comp_apply,z.raw115 v,Obj.El.raw_hom,Obj.El.raw_hom,z.raw115 v]
    exact Pin.eval_act_block (C:=(z.m5 v).C) (W:=fun _:Chorus=>(z.h5 v).w)
      (Z:=fun _=>(z.h5 v).w) (f:=fun _=>z.strut v A) (x:=u.raw) (i:=i)
      (legal_fun fun J _ _=>legal_auto (z.h5 v).w J)
      (legal_fun fun J _ _=>legal_auto (z.h5 v).w J)
      (legal_fun fun J _ _=>legal_auto (z.strut v A) J)
private theorem pa115 (l:v.level≤ w.level) {A} (h:(z.h5 w).Pass x y A):(z.m5 v).Pass x y A:=
  ⟨h.left,h.right,h.ok,by
    change (qAL5 ((z.m5 v).sharp.v) (x + (z.h5 w).ht A) (y))
    have e:(z.m5 v).sharp≤(z.h5 w).sharp:=l
    exact B35.weaken e h.covers⟩
private theorem lv115 {A} (p:(z.h5 w).Pass x y A):
    (z.lk5 v w l p.left).Runs (z.lk5 v w l p.right) ((z.h5 w).vx x y A) ((z.m5 v).vx x y A):=by
  obtain ⟨hf,ef⟩:=(z.h5 w).vx_desc p
  obtain ⟨hg,_⟩:=(z.h5 v).vx_desc (z.pa115 v w l p)
  obtain ⟨hb,eb⟩:=(z.m5 v).vx_desc (z.pa115 v w l p)
  rw [ef,eb]
  exact z.ls115 v w l _ _ ((z.m5 v).table A) hf hg hb
set_option synthInstance.maxSize 2048 in
private theorem la115 (i:(z.m5 v).paddles):
    (z.lk5 v w l (x:=1) ⟨zero_le_one,(z.m5 v).d.mod_one⟩).Runs (z.lk5 v w l (z.x5 v).stage) ((z.u5 w).ad i) ((z.x5 v).ad i):=
  z.ls115 v w l _ _ ((z.m5 v).paddle i) ((z.u5 w).paddle_desc i)
    ((z.marquee v .solo).paddle_desc i) ((z.x5 v).paddle_desc i)
end
private abbrev cu115 (p:Playhouse) (v w:View) (a:(p.showing v).U):(p.showing w).U:=a
private abbrev ci115 (p:Soundstage) (v w:View) (a:(p.raw v).intGrid):(p.raw w).intGrid:=a
theorem heard (wx:z.W x) (wy:z.W y)
    {f:(HX.Hom (z.H.V x) (z.H.V y))} {g:(HX.Hom (z.S.V x) (z.S.V y))} {b:(HX.Hom (z.M.V x) (z.M.V y))}
    (fg:(z.solo wx).run (z.solo wy) f=g)
    (ears:∀ i,(z.listen wy i).comp b=g.comp (z.listen wx i)):
    (z.link wx).Runs (z.link wy) f b:=
  z.hd115 .mid .high (View.range .mid).2 wx wy fg ears
theorem link_pin (wx:z.W x) (wy:z.W y)
    {f:(HX.Hom (z.H.V x) (z.H.V y))} {g:(HX.Hom (z.S.V x) (z.S.V y))} {b:(HX.Hom (z.M.V x) (z.M.V y))}
    (a:(z.showing .mid).U)
    (hf:f.graph.zone=z.pins .high (cu115 z.toPlayhouse .mid .high a))
    (hg:g.graph.zone=z.pins .mid a)
    (ears:∀ i,b.graph.zone.image ((z.ear .mid i).prod (z.ear .mid i))≤ g.graph.zone):
    (z.link wx).Runs (z.link wy) f b:=
  z.lp115 .mid .high (View.range .mid).2 wx wy a hf hg ears
theorem link_ev (hs:z.M.Extra s) (wx:z.W x):
    (z.link wx).Runs (z.link (z.lit.matinee hs)) (z.H.ev s x) (z.M.ev s x):=
  z.le115 .mid .high (View.range .mid).2 hs wx
theorem link_br (hs:z.M.Live s) {A} (ha:z.M.CheapB A):
    (z.link hs.mu).Runs (z.link hs.mu) (z.H.br s A) (z.M.br s A):=
  z.lb115 .mid .high (View.range .mid).2 hs ha
theorem link_strut (wx:z.W x) (wy:z.W y)
    (A:z.M.intGrid)
    (hf:Descends (z.H.V x) (z.H.V y) (z.strut .high (ci115 z.sound .mid .high A)))
    (hg:Descends (z.S.V x) (z.S.V y) (z.strut .mid A))
    (hb:Descends (z.M.V x) (z.M.V y) (z.bank .mid .big A)):
    (z.link wx).Runs (z.link wy) hf.hom hb.hom:=
  z.ls115 .mid .high (View.range .mid).2 wx wy A hf hg hb
private abbrev pmT115 (v w:View) (x y:fixed ℝ) (A:(z.h5 w).mat):Prop:=(z.m5 v).Pass x y A
private abbrev vxT115 (v w:View) (l:v.level≤ w.level) {A} (p:(z.h5 w).Pass x y A):Prop:=
    (z.lk5 v w l p.left).Runs (z.lk5 v w l p.right) ((z.h5 w).vx x y A) ((z.m5 v).vx x y A)
private abbrev adT115 (v w:View) (l:v.level≤ w.level) (i:(z.m5 v).paddles):Prop:=
    (z.lk5 v w l (x:=1) ⟨zero_le_one,(z.m5 v).d.mod_one⟩).Runs (z.lk5 v w l (z.x5 v).stage) ((z.u5 w).ad i) ((z.x5 v).ad i)
theorem passM {A} (h:z.H.Pass x y A):z.pmT115 .mid .high x y A:=
  z.pa115 .mid .high (View.range .mid).2 h
theorem link_vx {A} (p:z.H.Pass x y A):
    z.vxT115 .mid .high (View.range .mid).2 p:=
  z.lv115 .mid .high (View.range .mid).2 p
theorem one:z.W 1:=⟨zero_le_one,z.M.d.mod_one⟩
abbrev line:=z.link z.one
abbrev box:=z.link z.lit.stage
theorem link_ad (i:z.M.paddles):
    z.adT115 .mid .high (View.range .mid).2 i:=
  z.la115 .mid .high (View.range .mid).2 i
end Roost
end OAI.NumberTheory.EllipticRank.Desk
end
end
-- OAI.NumberTheory.RankCircuits.Torque.Relay.Packing
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits
open NSA ScaleSeq Growth Square HX HX.Obj Igneous Freeze Assembly Pas VF Prism
namespace Pas
variable {S:NSA.Obj.{0}}
lemma Bit.take_eq (p:Bit S) (i) {A:NSA.Obj.{0}} (f:(NSA.Arr (S) (A))):
    p.take i f=atPort p f (std i):=by
  apply arr_ext
  intro s
  rw [Bit.take_apply,atPort_apply]
abbrev pageBool:=fixed Bool
open NSA.Pin21 NSA.HMatrix
private def unitLeg (i j:Bool):zMat pageBool:=
  (im start _ (matImage ℤ constV constV)).pick (fun _=>Matrix.single i j (1:ℤ))
private lemma unitLeg_l (i j):
    Fits (unitLeg i j) (iid pageBool) (iconst _ (std j)):=by
  intro a b
  refine (ask (ad (ad start a) b) _).use ?_
  rintro ⟨⟨_,a⟩,b⟩ h
  change Matrix.single i j (1:ℤ) a b≠0 at h
  simp [Matrix.single] at h
  exact h.2.symm
private lemma unitLeg_r (i j):
    Fits (unitLeg i j) (iconst _ (std i)) (iid pageBool):=by
  intro a b
  refine (ask (ad (ad start a) b) _).use ?_
  rintro ⟨⟨_,a⟩,b⟩ h
  change Matrix.single i j (1:ℤ) a b≠0 at h
  simp [Matrix.single] at h
  exact h.1
private lemma unitLeg_height (i j):zHt (unitLeg i j)=0:=by
  refine (ask start _).use ?_
  intro u
  change zHeight (Matrix.single i j (1:ℤ))=0
  apply le_antisymm _ (zHeight_nonneg _)
  rw [zHeight_le]
  cases i <;> cases j <;> simp [Matrix.single]
variable {G:Scale} {κC:HX.Sig G} {C:HX G κC} {V:C.Obj} {p:Bit S}
variable {b:Board S V} {ok} [HIdx S]
omit [HIdx S] in
private lemma unitLeg_eq (p:Bit S) (b:Board S V) (i j):
    b.leg p i j=(b.focus p).seat (unitLeg i j):=by
  refine congrArg b.seat ?_
  refine (ask (ad (ad start S) p) _).use ?_
  rintro ⟨⟨_,S⟩,p⟩
  rfl
namespace Board.Covers
open scoped HX.Sizes
variable {X:V.Flag} {Y:pageBool→V.Flag}
variable (h:b.Covers ok)
include h
set_option synthInstance.maxSize 2048 in
private lemma relay_sm {z:G.R} {p:Bit S} (A B:Bool→V.Flag)
    (m:V.unitView.mass=1)
    (f:∀ i j,qMU5 (z) ((A i).unitPt.leak (b.leg p i j) (B j).unitPt) (1)):
    qMU5 (z) ((h.relay p • (A false).prod (A true)).over ((B false).prod (B true)) /
      ((HX.Obj.prod (V) (V))).volumeUnit) (1):=by
  obtain ⟨⟨i,j⟩,_,t⟩:=Finset.exists_max_image Finset.univ
    (fun x:Bool × Bool=>(A x.1).leak (b.leg p x.1 x.2) (B x.2))
    Finset.univ_nonempty
  have e:=h.relay_over p A B (fun k l=>t (k,l) (Finset.mem_univ _))
  have g:=f i j
  rw [unit_leak] at g
  rw [volume_pair m]
  have n:=(h.relay p • (A false).prod (A true)).over_nonneg ((B false).prod (B true))
  have q:0<2*V.volumeUnit:=mul_pos (by norm_num) V.volumeUnit_pos
  refine Grow.trans_much (Grow.of_abs_le ?_) (Much.add g g)
  rw [abs_of_nonneg (div_nonneg n q.le)]
  refine le_trans ?_ (le_abs_self _)
  rw [← add_div]
  apply (div_le_div_iff₀ q V.volumeUnit_pos).mpr
  linarith only [mul_le_mul_of_nonneg_right e V.volumeUnit_pos.le]
set_option synthInstance.maxSize 2048 in
lemma send_parcel {z}
    (m:V.unitView.mass=1)
    (c:Parcel z (b.focus p) X.unitPt (fun i=>(Y i).unitPt)):
    qMU5 (z) ((h.send p X).nd₁ ((Y (std false)).prod (Y (std true)))) (1):=by
  obtain ⟨P,w,x,y⟩:=c
  have Yeq (i):(Y i).unitPt=P (iconst _ i):=congrFun y i
  rw [Flag.nd₁_eq,Flag.d₁,add_div]
  have add {a c:G.R} (f:qMU5 (z) (a) (1)) (g:qMU5 (z) (c) (1)):qMU5 (z) (a+c) (1):=Much.add f g
  apply add
  · apply h.relay_sm (fun _=>X) (fun i=>Y (std i)) m
    intro i j
    rw [x,Yeq,unitLeg_eq]
    exact w.follows (unitLeg_height ..) (unitLeg_l _ _)
  · rw [← (h.relay p).over_move]
    change qMU5 (z) ((h.relay p • ((Y (std false)).prod (Y (std true)))).over (h.relay p • _) / _) (_)
    rw [h.return_send]
    apply h.relay_sm (fun i=>Y (std i)) (fun _=>X) m
    intro i j
    rw [x,Yeq,unitLeg_eq]
    exact w.follows (unitLeg_height ..) (unitLeg_r _ _)
set_option synthInstance.maxSize 2048 in
lemma send_ramp (c:Ramp (b.focus p) X Y)
    (l:Loft X) (r:∀ i,Loft (Y i)):
    Mist (G.res (Q 1000000)) ((Y (std false)).prod (Y (std true))) (h.send p X):=by
  have m:=V.mass_volView le_rfl l.eq
  have e:((HX.Obj.prod (V) (V))).volumeUnit=((HX.Obj.prod (V) (V))).dim:=by
    rw [volume_pair m,l.eq,dim_prod,two_mul]
  apply Mist.symm
  apply Mist.of_d₁ (Q_strictMono.monotone (by decide:1300≤1000000))
    (Scale.Mod.mono (G:=QS 1000000) (QS_cmp _).2 l.le)
    ⟨l.le,e,h.send_box _ l.box⟩ ⟨l.le,e,(r _).box.prod (r _).box⟩
  exact h.send_parcel m c
set_option synthInstance.maxSize 2048 in
lemma send_blur (c:Ramp (b.focus p) X Y)
    (l:Loft X) (r:∀ i,Loft (Y i)):
    Ink.Blur ((Y (std false)).prod (Y (std true))) (h.send p X):=by
  apply (h.send_ramp c l r).mono (w:=2)
  rw [← one_add_one_eq_two]
  exact Grow.add_of_abs_le le_rfl
end Board.Covers
end Pas
end OAI.NumberTheory.RankCircuits
end
end
-- OAI.NumberTheory.RankCircuits.Torque.Relay.Paid
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits
open NSA ScaleSeq Growth Square HX HX.Obj Igneous Freeze Assembly Pas VF Prism
open Square.Curve Bundle
open scoped Square.CastFees
set_option maxHeartbeats 700000 in
private lemma mix115 {g G:Scale} (u:g≤ G) {a r t:fixed ℝ} {X Y:G.R}
 (pa:0≤ a) (qa:a≤1/2) (pt:0≤ t) (tr:t≤ r)
 (x:qAL5 g.v (-r) X.val)
 (y:qAL5 g.v (-t) Y.val):
 qAL5 g.v (-r)
   (max (G.res a) 0*X+G.res (1/2)*Y).val:=by
 have b:g.Mod (1/2):=B35.unit _ (by norm_num) (by norm_num)
 have m:g.Mod a:=B35.down b pa qa
 have l:=B35.nonneg (m.mono u) pa
 rw [max_eq_left l,Scale.R.val_add,Scale.R.val_mul,Scale.R.val_mul]
 have l₁:=Scale.R.val_le.mpr l
 have l₂:=Scale.R.val_le.mpr (B35.nonneg (b.mono u) (by norm_num))
 rw [Scale.R.val_zero] at l₁ l₂
 have q:=Scale.R.val_le.mpr (B35.res (m.mono u) (b.mono u) qa)
 have e:=Scale.res_add (b.mono u) (b.mono u)
 rw [show (1/2:fixed ℝ)+1/2=1 by norm_num,Scale.res_one] at e
 have j:=congrArg (fun v:G.R=>v.val) e
 change (1:fixed ℝ)=(G.res (1/2)).val+(G.res (1/2)).val at j
 have d:(G.res a).val+(G.res (1/2)).val≤1:=(add_le_add q le_rfl).trans j.ge
 refine B35.combine (B35.width x (B35.resMod u m)) (B35.width y (B35.resMod u b)) ?_
 linarith only [mul_le_mul_of_nonneg_right (le_max_right 0 (-r-X.val)) l₁,
   mul_le_mul_of_nonneg_right (le_max_right 0 (-t-Y.val)) l₂,
   mul_le_mul_of_nonneg_right d (pt.trans tr),mul_le_mul_of_nonneg_left tr l₂]
namespace SQ.Fixture.Voucher
variable {z:Station} {s:Slot}
  {k:Fixture z} {F:(z.X s).Flag} {r:(fixed Real)}
set_option synthInstance.maxSize 2048 in
lemma wash (v:k.Voucher s F r) (h:s.Mod z.u) (a):
    k.Voucher s (F.wash a) r:=by
  have p:=(Flag.soap_range a).1
  have q:Flag.soap a≤1/2:=
    max_le (by norm_num) (sub_le_self _ (div_nonneg
      (le_min zero_le_one (le_max_left ..)) (by norm_num)))
  have m:=z.G.mod_one.of_between p (Flag.soap_range a).2
  refine ⟨v.nonneg,((v.box.scale _ m).shift (1/2)
    (z.G.mod_one.of_between (by norm_num) (by norm_num))).mono ?_,?_,?_⟩
  · rw [max_eq_left p,abs_of_pos (by norm_num:(0:fixed Real) < 1/2)]
    linarith
  · have w:=v.unruffled.scale _ m
    unfold Flag.wash
    exact ⟨fun t i=>by rw [Flag.cut_shift];exact w.rad t _,
      fun c hc i=>by rw [Flag.cut_shift];exact w.scalar c hc _⟩
  · rw [Flag.wash,dg_shift,dg_scale]
    have ht:0≤ k.tax s:=mul_nonneg (zero_le_one.trans k.K_bounds.1) s.self_pos.le
    apply mix115 z.ug35 p q ht _ v.price (k.vol_lower h)
    unfold debit
    linarith only [ht,mul_nonneg v.nonneg s.nu_pos.le]
end SQ.Fixture.Voucher
namespace Ink
variable [PlaceAPI]
variable {z:Archive} {s:Slot}
set_option synthInstance.maxSize 2048 in
lemma height_send (r:s.Good z.main.u) (l:z.main.Live s) (p:Bit z.Spect)
    {F:(z.main.X s).Flag} (w:F.box 2):
    let a:=z.torque.body s 0
    qAE5 (z.main.G.res z.main.u.v) ((OAI.NumberTheory.RankCircuits.Square.Curve.Bundle.prod (a) (a)).height ((z.wire l).send p F)) (a.height F):=by
  have d:=z.main.dim_X l
  have N:=Slot.miMu37 r
  have M:=Slot.mu35 r.1
  have U:=z.main.ug35
  have v:(z.main.X s).volumeUnit=(z.main.X s).dim:=by
    apply volumeUnit_eq
    rw [d]
    have lo:z.main.G.Mod z.main.G.v⁻¹:=B35.down z.main.G.mod_one
      (inv_pos.mpr z.main.G.v_pos).le (inv_le_one_of_one_le₀ (one_le_two.trans z.main.G.two_le))
    apply (Scale.res_le_iff lo (M.mono U)).mpr
    apply B35.le
    rw [inv_le_comm₀ z.main.G.v_pos s.mu_pos]
    have gap:z.main.u<z.main.G:=z.main.ur35.trans_lt z.main.rG
    exact (B35.far N (Scale.lt_def.mp gap) z.main.G.v_pos).le
  have m:=(z.main.X s).mass_volView le_rfl v
  intro a
  have h:qAE5 (z.main.G.res z.main.u.v) ((OAI.NumberTheory.RankCircuits.Square.Curve.Bundle.prod (a) (a)).dg ((z.wire l).send p F)) (2*a.dg F):=
    (z.wire l).dg_send p (fixed_leg p r.1) w
  rw [Bundle.height,Bundle.height,volume_pair m,v,d]
  have E:z.main.G.res s.mu⁻¹*z.main.G.res s.mu=1:=by
    rw [← Scale.res_mul (N.mono U) (M.mono U),inv_mul_cancel₀ s.mu_pos.ne',Scale.res_one]
  have Y:Grow (z.main.G.res z.main.u.v) (z.main.G.res s.mu)⁻¹ 1:=by
    rw [← eq_inv_of_mul_eq_one_left E]
    exact (C38.changeG U).mpr (B35.resMod U N)
  have H:Grow (z.main.G.res z.main.u.v) (-1/2:z.main.G.R) 1:=Grow.of_abs_le (by norm_num)
  have D:=AlmostEq.mul_right (AlmostEq.mul_right h Y) H
  rw [show ∀ X Y:z.main.G.R,X*Y⁻¹*(-1/2)=-X/(2*Y) from fun X Y=>by ring] at D
  rw [show ∀ X Y:z.main.G.R,2*X*Y⁻¹*(-1/2)=-X/Y from fun X Y=>by ring] at D
  exact D
private lemma log115:1≤ hsqrt packetLog∧gS.Mod (hsqrt packetLog):=by
  have l:=(logQ_large 10000003).1
  have h:=(logQ_large 10000003).2.1.abs_lt
  rw [abs_one,abs_of_pos l] at h
  have p:=trop_hsqrt packetLog
  refine ⟨by nlinarith only [p.1,p.2.trans (max_eq_left l.le),h],Scale.Mod.root24 ?_⟩
  have t:=Grow.trans_much (K36.same packetLog) (logQ_large 10000003).2.2
  exact Grow.trans (Grow.of_abs_le t.abs_lt.le) (N36.mq (by decide:0≤1000000))
set_option maxHeartbeats 650000 in
private lemma low115 (r:Ready s):
    Grow (z.main.G.res z.main.u.v) 1 (flood z s):=by
  have h:=Slot.good37 r.good (gS_u z)
  have v:=Slot.miMu37 h
  have mt:z.main.u.Mod (s.mu*hsqrt packetLog):=(Slot.mu35 h.1).mul (log115.2.mono (gS_u z))
  have vt:z.main.u.Mod (s.mu*hsqrt packetLog)⁻¹:=by
    rw [mul_inv]
    exact v.mul (B35.down z.main.u.mod_one (inv_pos.mpr (zero_lt_one.trans_le log115.1)).le
      (inv_le_one_of_one_le₀ log115.1))
  have ax:=Grow.mul (B35.resMod z.main.ug35 vt) (Grow.refl (flood z s).val)
  have j:z.main.G.res (s.mu*hsqrt packetLog)⁻¹*flood z s=1:=by
    rw [flood,← Scale.res_mul (vt.mono z.main.ug35) (mt.mono z.main.ug35),
      inv_mul_cancel₀ (mul_pos s.mu_pos (zero_lt_one.trans_le log115.1)).ne',Scale.res_one]
  apply (C38.changeG z.main.ug35).mpr
  rw [← Scale.R.val_mul,j,one_mul] at ax
  exact ax
private lemma lower115 {K:Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {x y g b:K} (w:qAE5 g x (2*y))
    (m:Much 2 (max (-y) 0) b) (h:Grow g 1 b):
    Much 2 (max (-x) 0) b:=by
  have a:Much 2 |x-2*y| b:=by
    intro i
    exact w (h.trans (i.weaken.trans (Grow.of_abs_le (abs_abs _).le)))
  apply Grow.trans_much _ (Much.add a (Much.add m m))
  apply Grow.of_abs_le
  rw [abs_of_nonneg (le_max_right _ _)]
  apply le_trans _ (le_abs_self _)
  exact max_le (by linarith only [neg_le_abs (x-2*y),le_max_left (-y) 0])
    (add_nonneg (abs_nonneg _) (add_nonneg (le_max_right _ _) (le_max_right _ _)))
namespace Fly
variable [Keeps z] {m} {D:Rotor z.Spect m} (f:Fly z s D) (T:Torch z)
include f
lemma voucher:
    z.fixture.Voucher s ((D.gate T s).wash D.a) D.bill:=
  (f.valid.voucher_gate _ f.ready.mod f.size T).wash f.ready.mod _
set_option synthInstance.maxSize 2048 in
lemma toll:Toll z s (f.packet T):=by
  have v:=f.voucher T
  refine ⟨f.within T,⟨⟨2,B35.twice,f.wire.send_box _ v.box⟩,?_⟩,
    fun _ t=>t.send _ f.ready.live (unruffled_test v.unruffled t)⟩
  unfold packet
  exact lower115 (f.wire.dg_send D.plug (raw_leg D.plug f.ready.mod) v.box)
    (voucher_paid v f.ready f.light).cheap.low (low115 (z:=z) f.ready)
variable [SQ.Passage] [SQ.PassagePlus]
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 1100000 in
lemma duty_free (l:qMU5 (2) (s.self) (s.mu)) (c:qMU5 (2) (D.bill) (s.a)):
    qMU5 (2) ((OAI.NumberTheory.RankCircuits.Square.Curve.Bundle.prod (z.torque.body s 0) (z.torque.body s 0)).height (f.packet T)) (1):=by
  have d:0≤ D.bill:=f.valid.bill_pos.le
  have v:=f.voucher T
  have g:s.Good z.torque.f:=Slot.good37 f.ready.1
    (QS_strictMono.monotone (by decide:200000≤500001))
  have fs:Much 2 (z.fixture.tax s) s.mu:=by
    refine Grow.trans_much ?_ l
    rw [SQ.Fixture.tax_eq]
    simpa only [one_mul] using z.fixture.K_bounds.2.mul (Grow.refl s.self)
  have nr:Much 2 (D.bill*s.nu) s.mu:=by
    intro i
    have j:=i.mul (Grow.refl s.nu⁻¹)
    rw [mul_inv_cancel_right₀ s.nu_pos.ne'] at j
    apply c
    refine (K36.rise s.a_pos.le ?_).trans j
    rw [←div_eq_mul_inv,le_div_iff₀ s.nu_pos,mul_comm]
    exact (le_div_iff₀ s.a_pos).mp s.nu_bounds.2
  have debit:Much 2 (z.fixture.debit s D.bill) s.mu:=by
    unfold SQ.Fixture.debit
    rw [mul_assoc 32]
    simpa only [nsmul_eq_mul,Nat.cast_ofNat] using
      Much.add ((Grow.nsmul _ 39).trans_much fs) ((Grow.nsmul _ 32).trans_much nr)
  have low:Much 2 (z.fixture.toll s D.bill) 1:=by
    intro i
    have j:=i.mul (Grow.refl s.mu)
    rw [one_mul,SQ.Fixture.toll,div_mul_cancel₀ _ s.mu_pos.ne'] at j
    exact debit j
  have t:=z.torque.ticket g v ((Grow.of_abs_le c.abs_lt.le).trans g.1.1)
  have w:=height_send (Slot.good37 g z.torque.fu37) f.ready.live D.plug v.box
  unfold packet
  refine Grow.trans_much ?_ (Much.add (show Much (2:z.main.G.R)
    (((z.torque.body s 0).prod (z.torque.body s 0)).height (f.wire.send D.plug ((D.gate T s).wash D.a))-
    (z.torque.body s 0).height ((D.gate T s).wash D.a)) 1 from fun i=>w i.weaken)
        (show Much (2:z.main.G.R) ((z.torque.body s 0).height ((D.gate T s).wash D.a)) 1 from ?_))
  · apply Grow.of_abs_le
    rw [sub_add_cancel]
  apply ((Foam.Matches.of_val z.main.G _).iff_much
    (Foam.Matches.one _) (Foam.Matches.ofNat _ 2) (fun p=>p (Grow.refl _))).mpr
  have u:Much 2 (max (|((z.torque.body s 0).height ((D.gate T s).wash D.a)).val|-
    z.fixture.toll s D.bill) 0) 1:=fun i=>t i.weaken
  apply Grow.trans_much _ (Much.add u low)
  apply Grow.of_abs_le
  exact le_trans (sub_le_iff_le_add.mp (le_max_left _ _)) (le_abs_self _)
end Fly
end Ink
end OAI.NumberTheory.RankCircuits
end
end
-- OAI.NumberTheory.EllipticRank.ANG.Dye
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.ANG
open OAI.NumberTheory.RankCircuits DeskTheory DeskTheory.Proof
open Wind Gate
variable [Spectrum.WAPI]
def Dye (d:Dial) (E:Studio (Housing.Axis d.d)):Prop:=
  ∀ {A:Type} [Finite A] {T:SKU E.K A}
    {trim side:ℝ} {τ:E.lex.Trace} {X:Exact E.Ω}
    {k l z:Sector (Housing.Axis d.d)}
    {x:E.Ω→A→ℤ} {y:E.Ω→ℤ},
    τ.Good X→τ.Live X x→τ.Live X y →
    Clear k T trim side x→Flake l y →
    (∃ c w,z.carrier=rect c w)→Grazes k l z d.eps →
    (Nat.card A:ℝ)≤ d.eps⁻¹ →
    0≤ side →
    (∀ i,side * Real.exp (T.width i)≤ Real.exp d.eps⁻¹) →
    ∀ m [NeZero m],
    Shaded τ X z T (trim + 2*d.eps) (side * Real.exp (d.N/2))
      (d.eps^100000 * (E.D / E.Z)) (stroke z m x y)
end OAI.NumberTheory.EllipticRank.ANG
end
end
-- OAI.NumberTheory.EllipticRank.ANG.Grazes
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.ANG
open Wind
variable {ι:Type} [Fintype ι]
lemma grazes_slice {k l z:Sector ι} {b:ℝ}
    (h:∀ p ∈ k.cone,∀ q ∈ l.cone,p+q ∈ z.cone→(p+q) none=1→q none≤ b):
    Grazes k l z b:=by
  intro p mk q ml mz
  rcases (Sector.nonneg mz).eq_or_lt with e|e
  · rw [←e,mul_zero]
    rw [Pi.add_apply] at e
    linarith only [e,Sector.nonneg mk]
  have r:=(inv_pos.mpr e).le
  apply (inv_mul_le_iff₀ e).mp ?_ |>.trans (mul_comm _ b).le
  exact h _ (Sector.smul r mk) _ (Sector.smul r ml) (by rw [←smul_add];exact Sector.smul r mz)
    (by rw [←smul_add];exact inv_mul_cancel₀ e.ne')
end OAI.NumberTheory.EllipticRank.ANG
end
end
-- OAI.NumberTheory.EllipticRank.ANG.Paint.Wash
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.ANG
open OAI.NumberTheory.RankCircuits Spectrum DeskTheory Wind
open scoped NumberField
variable {S:Scene} {K:Type} [Field K] [NumberField K] {P:Setup K S}
variable {α β A:Type} {p:Nat.Primes}
variable {ι:Type} [Fintype ι] {a:Chart S ι} {k:Sector ι}
variable {T:SKU K A} {r:ℝ} {d:Desk P α} {d':Desk P β}
lemma SKU.TrueOn.carry [WAPI] [IsGalois ℚ K] {x:α→A→ℤ} {y:β→A→ℤ}
    (h:T.TrueOn r d x) (j:d.Carries x d' y):
    T.TrueOn r d' y:=
  fun v c m F b i=>World.TagRules.carries_tag ((j.comp c.form) v)
    (F.slab_cell b) (slab_positive F Set.Subset.rfl).hBd (h v c m F b i)
lemma Haze.carry {x:α→ℤ} {y:β→ℤ}
    (h:Haze a k d x) (j:d.Carries x d' y):
    Haze a k d' y:=
  fun v U c b g=>(j v).zero (frame a) U c b Int.cast (h v U c b g)
variable {x s:α→A→ℤ} {y t:β→A→ℤ}
lemma Lit.carry [WAPI] [IsGalois ℚ K]
    (h:Lit a k T r d x) (j:d.Carries x d' y):
    Lit a k T r d' y:=
  ⟨h.1.carry j,fun i=>(h.2 i).carry (j.comp fun _f=>_f i)⟩
omit [NumberField K] in
lemma SKU.In.mono {c:Stripe K A} {b:Band} {r'} (h:In c r b) (e:r'≤ r):
    In c r' b:=
  ⟨(mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr e) c.band.pos.le).trans_lt h.1,h.2⟩
lemma Lit.mono {r'} (h:Lit a k T r d x) (e:r≤ r'):
    Lit a k T r' d x:=
  ⟨fun v c m F b i=>h.1 v c m F b (i.mono e),h.2⟩
lemma Lit.wash [PrismAPI] [IsGalois ℚ K]
    (h:Lit a k T r d x):Wash a k T r d x 0:=by
  refine ⟨h.2,?_⟩
  intro v c m b i U cell u
  have p:=(h.1 v c m (frame a) b i).subcell ((frame a).slab_cell _) cell u
  rw [add_zero]
  exact ⟨fun _=>p,fun _=>p⟩
namespace Wash
lemma mono {r'} (h:Wash a k T r d x s) (e:r≤ r'):
    Wash a k T r' d x s:=
  ⟨h.haze,fun v c m b i=>h.dyed v c m b (i.mono e)⟩
lemma carry [WAPI] [IsGalois ℚ K]
    (h:Wash a k T r d x s)
    (j:d.Carries (fun u=>(x u,s u)) d' (fun u=>(y u,t u))):
    Wash a k T r d' y t:=by
  refine ⟨fun i=>(h.haze i).carry (j.comp fun z=>z.1 i),?_⟩
  intro v c m b i U cell u
  obtain ⟨p,q⟩:=h.dyed v c m b i U cell u
  have hb:=(slab_positive (frame a) u).hBd
  exact ⟨fun g=>World.TagRules.carries_tag ((j.comp (fun z=>c.form (z.1 + z.2))) v)
    cell hb (p g),fun g=>World.TagRules.carries_tag ((j.comp (fun z=>c.form z.1)) v)
    cell hb (q g)⟩
lemma lit (h:Wash a k T r d x s) (j:d.Vanish s):
    Lit a k T r d x:=by
  refine ⟨?_,h.haze⟩
  intro v c m F b i
  apply tag_slab _ (frame a)
  apply or_cone ((frame a).slab_cell b) k (slab_away _ _)
    (fun U=>(d.world v).Tag (frame a) U (v.2.comp c.emb) c.m (c.form ∘ x))
  · exact fun _ _ _ _ h=>tag_cut _ (frame a) h
  · intro U u cell f mf pos
    exact (h.dyed v c m b i U cell u).2 fun q n mem=>
      (pos q n).not_ge (Sector.facets_le mem f mf)
  · intro U u cell mem
    have tag:=(h.dyed v c m b i U cell u).1 fun q n=>interior_subset (mem q n)
    have e:c.form ∘ (x+s)=c.form ∘ x + c.form ∘ s:=funext fun u=>map_add _ _ _
    have z:(d.world v).M.oe (frame a) U ((d.world v).signal (c.form ∘ s))=0:=by
      let B:=Module.Free.chooseBasis ℤ (𝓞 K)
      apply Over.ext B
      intro l
      erw [Model.coord_oe,World.coord_signal,map_zero]
      exact j v (frame a) U cell (slab_positive (frame a) u)
        (fun y=>(B.repr (c.form y) l:Ainf v.1))
    erw [e,World.Tag,map_add,map_add,z,add_zero] at tag
    exact tag
end Wash
lemma Haze.sub {x y:α→ℤ} (h:Haze a k d x) (j:Haze a k d y):
    Haze a k d (x - y):=by
  intro v U c b g
  rw [show (fun u=>((x - y) u:Ainf v.1))=(fun u=>(x u:Ainf v.1)) - (fun u=>(y u:Ainf v.1))
    from funext fun _=>Int.cast_sub ..,map_sub,h v U c b g,j v U c b g,sub_self]
lemma Haze.zero:Haze a k d 0:=by
  intro v U c b g
  rw [show (fun u=>((0:α→ℤ) u:Ainf v.1))=0 from funext fun _=>Int.cast_zero,map_zero]
namespace Wash
variable {y t:α→A→ℤ}
lemma sub (h:Wash a k T r d x s) (j:Wash a k T r d y t):
    Wash a k T r d (x-y) (s-t):=by
  refine ⟨fun i=>(h.haze i).sub (j.haze i),?_⟩
  intro v c m b i U cell u
  obtain ⟨p,q⟩:=h.dyed v c m b i U cell u
  obtain ⟨p',q'⟩:=j.dyed v c m b i U cell u
  have e (x y:α→A→ℤ):c.form ∘ (x-y)=c.form ∘ x - c.form ∘ y:=
    funext fun _=>map_sub _ _ _
  rw [sub_add_sub_comm,e,e]
  exact ⟨fun g=>(p g).sub (p' g),fun g=>(q g).sub (q' g)⟩
lemma zero:Wash a k T r d 0 0:=by
  refine ⟨fun i=>Haze.zero,?_⟩
  intro v c m b i U cell u
  rw [add_zero,show c.form ∘ (0:α→A→ℤ)=0 from funext fun _=>map_zero _]
  simp [World.Tag]
lemma neg (h:Wash a k T r d x s):
    Wash a k T r d (-x) (-s):=by
  simpa using zero.sub h
lemma add (h:Wash a k T r d x s) (j:Wash a k T r d y t):
    Wash a k T r d (x+y) (s+t):=by
  simpa using h.sub j.neg
end Wash
open LEX
lemma tint_lit [WAPI] {E:Studio ι} [IsGalois ℚ E.K]
    {T:SKU E.K A} {c:E.lex.Chart} {f:E.Ω→α} {g:E.Ω→β} {d:DeskTheory.Proof.Station E.C α}
    (h:c.Tints f g d)
    (x:α→A→ℤ) (s:β→A→ℤ)
    (j:Wash E.a k T r c.gallery (x ∘ f ∘ c.emb) (s ∘ g ∘ c.emb)):
    Lit E.a k T r (E.kit.box d) x:=by
  obtain ⟨u,p,q,n⟩:=h
  have w:Wash E.a k T r (E.kit.box u) (fun b=>x b.val.1) (fun b=>s b.val.2):=
    j.carry (p.comp fun b=>(x b.val.1,s b.val.2))
  exact (w.lit (fun v F U c b l=>q v F U c b (l ∘ s))).carry (n.comp x)
end OAI.NumberTheory.EllipticRank.ANG
end
end
-- OAI.NumberTheory.EllipticRank.Desk.Curtain
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Desk
open OAI.NumberTheory.RankCircuits NSA Growth ScaleSeq HX Casting Square
namespace Roost
open FQ
variable (z:Roost) {x y:(fixed Real)} {s:Slot}
open Flux
open Pool
open scoped Classical
private abbrev cs5 (s:Soundstage) (v w:View)
    (u:(s.raw v).Ribbon):(s.raw w).Ribbon:=u
private abbrev rb115:z.H.Ribbon:=cs5 z.sound .mid .high z.ribbon
abbrev DressH {X Y:z.H.C.Obj}:=@Dress _ (z.fuel .high).toMill X Y z.pool
def velvet {x} (w:z.H.Width x):
    Canvas (m:=(z.fuel .high).toMill) z.pool (z.H.V x):=
  ⟨⟨(z.paint (z.t.cube x)).map (Knobs.fst ..),by
      rw [Paint.read_map,z.toPlayhouse.read_paint];exact (z.signed.solo .high w).symm⟩,
    ⟨Paint.blank _ _,Paint.read_blank ..⟩⟩
private lemma ev5 {A B:NSA.Obj.{0}} {J:Probe}
    {f:J→Arr A B} {x:J→A} (p:Plot f) (q:Plot x):
    Plot (fun i=>f i (x i)):=
  (((legal_ieval.map (legal_auto A J)).app (legal_auto B J)).app p).app q
private lemma ch5 {J:Probe} {d:J→Slot} (s:Plot d):
    Plot (fun i=>(d i).mu):=
  Lift.plot_map₂ (fun x y:ℝ=>x*y) (Lift.plot_map Stamp.t s)
    (Lift.plot_map Band.ell (Lift.plot_map Stamp.toBand s))
theorem legal_velvet:Legal (@velvet z) :=by
  refine legal_fun fun _ x a=>plot_fun fun J r w _=>?_
  have c:=(z.toPlayhouse.legal_paint.map (ev5 (legal_auto z.t.cube J) (a.reindex r)))
  have m:=(((Paint.legal_map (r:=z.pool)).map (legal_auto (@Knobs.prod (z.input .high).knobs (z.rawWire .high) (z.rawWire .high)) J)).app
    (legal_auto (z.rawWire .high) J)).app c
  exact ⟨m.app (legal_auto (@Knobs.fst (z.input .high).knobs (z.rawWire .high) (z.rawWire .high)) J),
    legal_auto (Paint.blank z.pool (z.rawWire .high)) J⟩
def velvetEv (hs:z.H.Extra s) (w:z.H.Width x):z.DressH (z.H.ev s x):=
  ⟨z.velvet w,z.velvet (z.upper.matinee hs),
    ⟨z.paint (z.t.card s x 1),
      (z.toPlayhouse.read_paint _).trans (z.signed.ev .high (Or.inr hs) w).solo.symm⟩⟩
def velvetBr {A} (hs:z.H.Live s) (ha:z.H.CheapB A):z.DressH (z.H.br s A):=
  ⟨z.velvet hs.mu,z.velvet hs.mu,
    ⟨z.paint (z.t.card s s.mu A),
      (z.toPlayhouse.read_paint _).trans (z.signed.br .high hs ha).solo.symm⟩⟩
def velvetVx {A} (p:z.H.Pass x y A):z.DressH (z.H.vx x y A):=
  Dress.spell (z.velvet p.left) (z.velvet p.right) ⟨z.H.track A,by
    obtain ⟨h,e⟩:=z.H.vx_desc p
    exact ⟨h,e.symm⟩⟩
def velvetAd (i):z.DressH (z.upper.ad i):=
  Dress.spell (z.velvet (show z.H.Width 1 from ⟨zero_le_one,z.H.d.mod_one⟩)) (z.velvet z.upper.stage) (Spell.ofDesc (z.upper.paddle_desc i))
theorem legal_velvetEv:Legal (@velvetEv z) :=by
  refine legal_fun fun _ x a=>plot_fun fun _ j d b=>plot_fun fun _ k v _=>plot_fun fun J r w _=>?_
  have u:=((a.reindex j).reindex k).reindex r
  have t:=(b.reindex k).reindex r
  have e:=ev5 (ev5 (ev5 (legal_auto z.t.card J) t) u) (legal_auto (1:(z.raw .high).branch) J)
  exact ⟨(z.legal_velvet.map u).app (plot_proof w),
    (z.legal_velvet.map (ch5 t)).app
      (plot_proof fun i=>z.upper.matinee (v (r i))),z.toPlayhouse.legal_paint.map e⟩
theorem legal_velvetBr:Legal (@velvetBr z) :=by
  refine legal_fun fun _ d a=>plot_fun fun _ j A b=>plot_fun fun _ k v _=>plot_fun fun J r w _=>?_
  have u:=((a.reindex j).reindex k).reindex r
  have t:=(b.reindex k).reindex r
  have p:=ch5 u
  have c:=(z.legal_velvet.map p).app (plot_proof fun i=>(v (r i)).mu)
  have e:=ev5 (ev5 (ev5 (legal_auto z.t.card J) u) p) t
  exact ⟨c,c,z.toPlayhouse.legal_paint.map e⟩
theorem legal_velvetVx:Legal (@velvetVx z) :=by
  refine legal_fun fun _ x a=>plot_fun fun _ j y b=>plot_fun fun _ k A c=>plot_fun fun J r w _=>?_
  have u:=((a.reindex j).reindex k).reindex r
  have t:=(b.reindex k).reindex r
  have f:=((z.H.legal_vx.map u).app t).app (c.reindex r)
  have l:=(z.legal_velvet.map u).app (plot_proof fun i=>(w i).left)
  have m:=(z.legal_velvet.map t).app (plot_proof fun i=>(w i).right)
  have p:=(Sheets.legal_V z.H.toSheets).map u
  have q:=(Sheets.legal_V z.H.toSheets).map t
  refine ((((((Dress.legal_spell (m:=(z.fuel .high).toMill) (r:=z.pool)).map p).app q).app f).app l).app m).app ?_
  exact z.H.legal_track.map (c.reindex r)
theorem legal_velvetAd:Legal (@velvetAd z) :=by
  refine legal_fun fun J i h=>?_
  have p:Plot (fun j=>z.H.paddle (i j)):=by
    unfold Params.paddle
    exact Transfer.Prog.plot_read _ _ _ (Transfer.Prog.plot_push _ _ (legal_auto _ J) h)
  refine ((((((Dress.legal_spell (m:=(z.fuel .high).toMill) (r:=z.pool)).map
    (legal_auto (z.H.V 1) J)).app (legal_auto (z.H.V z.H.ports) J)).app
    (z.upper.legal_ad.map h)).app (legal_auto (z.velvet (show z.H.Width 1 from ⟨zero_le_one,z.H.d.mod_one⟩)) J)).app
    (legal_auto (z.velvet z.upper.stage) J)).app ?_
  exact z.upper.grid.legal_strut.map p
set_option synthInstance.maxSize 2048 in
def velvetChoice (hs:z.H.Extra s) (tag:Hy (Fin 4)) (j:(fixed Nat)):
    z.DressH (Marquee.branchChoice (z:=z.H) (z.rb115) s tag j):=
  let a:=z.velvetEv hs z.upper.stage
  if p:tag=std 3∧z.H.Live s then
    ((z.velvetBr p.2 ((show z.H.Ribbon from (z.rb115)).gate_cheap j)).comp a).move
      (by rw [Marquee.branchChoice,ite_eq_left p])
  else a.move (by rw [Marquee.branchChoice,ite_eq_right p])
def velvetJingle (i:z.H.Ports):z.DressH (z.H.jingle i):=
  z.velvetVx (z.H.parcel_pass z.upper.stage i)
section
variable (u:Plates true)
private lemma mt5 {W:Probe} {v:W→Hy ℕ} (hn:Plot v):
   Plot (fun i=>u.natMat (v i)):=by
 unfold Params.natMat
 exact (Transfer.Prog.plot_read ((ρ:(ρ:(_:(_:(_:PUnit.{1})×StationField)×Type)×Type)×ρ.1.1.2.K)×Matrix ρ.1.1.2 ρ.1.2 ρ.1.1.1.2.K) (fun ρ=>Matrix ρ.1.1.1.2 ρ.1.1.2 ρ.1.1.1.1.2.K) (fun ρ=>ρ.1.2•ρ.2)
 (Transfer.Prog.plot_push ((ρ:(_:(_:(_:PUnit.{1})×StationField)×Type)×Type)×ρ.1.1.2.K) (fun ρ=>Matrix ρ.1.1.2 ρ.1.2 ρ.1.1.1.2.K) (Transfer.Prog.plot_push ((_:(_:(_:PUnit.{1})×StationField)×Type)×Type)
 (fun ρ=>ρ.1.1.2.K) (legal_auto (Transfer.Prog.push ((_:(_:PUnit.{1})×StationField)×Type) (fun ρ=>Type) (GermKit.U.standard Type) (Transfer.Prog.push ((_:PUnit.{1})×StationField) (fun ρ=>Type) (GermKit.U.standard Type)
 (Transfer.Prog.push PUnit.{1} (fun ρ=>StationField) (fixed StationField) Transfer.Prog.empty u.k) u.L) u.L) W) (Transfer.Prog.plot_read ((_:(_:PUnit.{1})×StationField)×ℕ) (fun ρ=>ρ.1.2.K) (fun ρ=>↑ρ.2)
 (Transfer.Prog.plot_push ((_:PUnit.{1})×StationField) (fun ρ=>ℕ) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ=>StationField) (fixed StationField) Transfer.Prog.empty u.k) W) hn))) (legal_auto 1 W)))
end
private lemma slotLegal115 {J:Probe} {s:J→Slot} (h:Plot s) (a b c:Hy ℝ):
    Plot (fun i=>(s i).b≤ a∧(s i).a⁻¹≤ b∧(s i).t≤ c):=by
  have le {x:J→Hy ℝ} (p:Plot x) (t:Hy ℝ):Plot (fun i=>x i≤ t):=
    legal_truth.map (Lift.plot_map₂ (·≤·) p (legal_auto t J))
  have r:=Lift.plot_map Stamp.toBand h
  exact (legal_and.map (le (Lift.plot_map Band.b r) a)).app
    ((legal_and.map (le (Lift.plot_map Inv.inv (Lift.plot_map Band.a r)) b)).app (le (Lift.plot_map Stamp.t h) c))
private lemma tagLegal115 {J:Probe} {x:J→Hy (Fin 4)} (h:Plot x) (a:Fin 4):
    Plot (fun i=>x i=std a):=
  ((legal_internal_eq.map (legal_auto (fixed (Fin 4)) J)).app h).app (legal_auto (std a) J)
private lemma chairLegal115 (n:Hy ℕ):Legal (@Bench.chair n):=by
  refine legal_fun fun J _ a=>?_
  have st {x:J→Bench.Axis n} (h:Plot x):Plot (fun i=>Bench.step (x i)):=
    Lift.plot_map₂ (fun i j:ℝ=>i/j) (Lift.plot_map (fun i:ℕ=>(i:ℝ)) (NSA.P743Read.indexLeg.map h)) (legal_auto (n:Hy ℝ) J)
  have l:=st (legal_ifst.map a)
  have d:=legal_isnd.map a
  have u:=st (legal_ifst.map d)
  have v:=st (legal_isnd.map d)
  unfold Bench.chair Bench.shape
  exact Transfer.Prog.plot_read _ _ _ (Transfer.Prog.plot_push _ _
    (Transfer.Prog.plot_push _ _ (Transfer.Prog.plot_push _ _ (legal_auto _ J) l) u) v)
private theorem pm5 {u:Input} {m:Mill u} {r:Pool u} {P:Probe} {X Y:P→m.C.Obj}
    {f g:∀i,HX.Hom (X i) (Y i)} {a:∀i,Dress r (f i)}
    (p:Plot a) (e:∀i,f i=g i):Plot (fun i=>(a i).move (e i)):=p
private theorem compose115 {u:Input} {m:Mill u} {r:Pool u} {P:Probe} {X Y Z:P→m.C.Obj}
    {f:∀i,HX.Hom (X i) (Y i)} {g:∀i,HX.Hom (Y i) (Z i)}
    {a:∀i,Dress r (f i)} {b:∀i,Dress r (g i)}
    (x:Plot X) (y:Plot Y) (w:Plot Z) (hf:Plot f) (hg:Plot g) (pa:Plot a) (pb:Plot b):
    Plot (fun i=>(b i).comp (a i)):=
  (((((((Dress.legal_comp (r:=r) (m:=m)).map x).app y).app w).app hf).app hg).app pb).app pa
theorem legal_velvetChoice:Legal (@velvetChoice z) :=by
  refine legal_fun fun _ s a=>plot_fun fun _ t h _=>plot_fun fun _ r _ b=>plot_fun fun J u j c=>?_
  have x:=((a.reindex t).reindex r).reindex u
  have test:=(legal_and.map (tagLegal115 (b.reindex u) 3)).app (slotLegal115 x z.H.slotCap z.H.slotCap z.H.slotCap)
  have g:Plot (fun i=>(show z.H.Ribbon from (z.rb115)).gate (j i)):=by
    unfold Params.Ribbon.gate
    exact Transfer.Prog.plot_read _ _ _ (Transfer.Prog.plot_push _ _ (legal_auto _ J) c)
  have d:=legal_auto (z.H.ports:Hy ℝ) J
  have ev:=((z.legal_velvetEv.map d).app x).app (plot_proof fun i=>h (r (u i)))
  have v:=ev.app (plot_proof fun _=>z.upper.stage)
  have w:=z.H.toSheets.legal_X.map x
  unfold velvetChoice
  dsimp only
  refine plot_dite test ?_ ?_
  case refine_2=>
    refine plot_fun fun _ k _ _=>?_
    apply pm5
    exact v.reindex k
  refine plot_fun fun K k p _=>?_
  have br:=(((z.legal_velvetBr.map (x.reindex k)).app (g.reindex k)).app (plot_proof fun i=>(p i).2)).app
    (plot_proof fun i=>(show z.H.Ribbon from (z.rb115)).gate_cheap (j (k i)))
  apply pm5
  exact compose115 (m:=(z.fuel .high).toMill) (r:=z.pool) (legal_auto (z.H.V z.H.ports) K)
    (w.reindex k) (w.reindex k) (((z.H.legal_ev.map x).app d).reindex k)
    (((z.H.legal_br.map x).app g).reindex k) (v.reindex k) br
theorem legal_velvetJingle:Legal (@velvetJingle z) :=by
  refine legal_fun fun J i h=>?_
  have p:=mt5 z.H (Lift.plot_map₂ (fun x y:ℕ=>x^y) (legal_auto (base z.H.n) J) (NSA.P743Read.indexLeg.map h))
  exact (((z.legal_velvetVx.map (legal_auto 1 J)).app (legal_auto (z.H.ports:Hy ℝ) J)).app p).app
    (plot_proof fun k=>z.H.parcel_pass z.upper.stage (i k))
set_option synthInstance.maxSize 2048 in
def velvetPick (tag:Hy (Fin 4)) (pad:z.H.paddles) (j:(fixed Nat)) (s:Slot) (i:z.H.Ports):
    z.DressH (z.upper.pick (z.rb115) tag pad j s i):=
  if h:tag=std 0 then (z.velvetAd pad).move (by rw [Marquee.pick,ite_eq_left h])
  else if p:tag≠std 1∧z.H.Extra s then
    ((z.velvetVx (z.upper.session p.2)).comp
      ((z.velvetChoice p.2 tag j).comp (z.velvetJingle i))).move
      (by rw [Marquee.pick,ite_eq_right h,ite_eq_left p];rfl)
  else (z.velvetVx (z.H.notch_pass z.upper.stage (by exact (le_add_of_nonneg_left (sq_nonneg _)).trans z.H.toParams.ports_bounds.1) j)).move
    (by rw [Marquee.pick,ite_eq_right h,ite_eq_right p])
def velvetSelect (a:z.H.Selector notches rowCount):
    z.DressH (z.upper.select (z.rb115) notches rowCount a):=
  z.velvetPick (ifst a) (ifst (isnd a)) (hval (ifst (isnd (isnd a))))
    (Bench.chair (ifst (isnd (isnd (isnd a))))) (isnd (isnd (isnd (isnd a))))
theorem legal_velvetPick:Legal (@velvetPick z) :=by
  refine legal_fun fun _ _ a=>plot_fun fun _ k _ b=>plot_fun fun _ r _ c=>
    plot_fun fun _ t _ d=>plot_fun fun J u _ e=>?_
  have tag:=(((a.reindex k).reindex r).reindex t).reindex u
  have pad:=((b.reindex r).reindex t).reindex u
  have j:=(c.reindex t).reindex u
  have s:=d.reindex u
  have le {x:J→Hy ℝ} (p:Plot x) (v:Hy ℝ):Plot (fun i=>x i≤ v):=
    legal_truth.map (Lift.plot_map₂ (·≤·) p (legal_auto v J))
  have band:=Lift.plot_map Stamp.toBand s
  have extra:=(legal_and.map (le (Lift.plot_map Stamp.t s) z.H.loft)).app
    ((legal_and.map (le (Lift.plot_map Inv.inv (Lift.plot_map Band.a band)) (z.H.bar^2))).app
      (le (Lift.plot_map Band.b band) z.H.slotCap))
  have test:=(legal_and.map (legal_not.map (tagLegal115 tag 1))).app extra
  have choice:=(((Marquee.legal_branchChoice (z:=z.H) (z.rb115)).map s).app tag).app j
  have v:=legal_auto (2:Hy ℕ) J
  have w:=Lift.plot_map₂ (fun x y:ℕ=>x^y) v
    (Lift.plot_map₂ (fun x y:ℕ=>x % y) (Lift.plot_map₂ (fun x y:ℕ=>x^y) v j) (legal_auto (logUnit z.H.n) J))
  unfold velvetPick
  refine plot_dite (tagLegal115 tag 0) (plot_fun fun _ r _ _=>z.legal_velvetAd.map (pad.reindex r)) ?_
  refine plot_fun fun _ r _ _=>plot_dite (test.reindex r) ?_ ?_
  · refine plot_fun fun K u p _=>?_
    have d:=(s.reindex r).reindex u
    have h:=(e.reindex r).reindex u
    have l:=legal_auto (z.H.V 1) K
    have v:=legal_auto (z.H.V z.H.ports) K
    have x:=z.H.toSheets.legal_X.map d
    have m:=ch5 d
    have w:=z.H.toSheets.legal_V.map m
    have jingle:=z.H.legal_jingle.map h
    have sh:=(choice.reindex r).reindex u
    have combo:=((((Hom.legal_comp.map l).app v).app x).app sh).app jingle
    have g:=(((z.legal_velvetChoice.map d).app (plot_proof fun i=>(p i).2)).app
      ((tag.reindex r).reindex u)).app ((j.reindex r).reindex u)
    have f:=compose115 (m:=(z.fuel .high).toMill) (r:=z.pool) l v x jingle sh (z.legal_velvetJingle.map h) g
    have a:=legal_auto (z.H.ports:Hy ℝ) K
    have b:=((z.H.legal_vx.map m).app a).app (legal_auto 1 K)
    have c:=(((z.legal_velvetVx.map m).app a).app (legal_auto 1 K)).app (plot_proof fun i=>z.upper.session (p i).2)
    apply pm5
    exact compose115 (m:=(z.fuel .high).toMill) (r:=z.pool) l w v combo b f c
  · refine plot_fun fun K u p _=>?_
    have wide:2≤(z.H.ports:Hy ℝ):=(le_add_of_nonneg_left (sq_nonneg _)).trans z.H.toParams.ports_bounds.1
    have q:=mt5 z.H ((w.reindex r).reindex u)
    apply pm5
    exact (((z.legal_velvetVx.map (legal_auto 1 K)).app (legal_auto (z.H.ports:Hy ℝ) K)).app q).app
      (plot_proof fun i=>z.H.notch_pass z.upper.stage wide _)
theorem legal_velvetSelect:Legal (@velvetSelect z) :=by
  refine legal_fun fun _ _ a=>?_
  have b:=legal_isnd.map a
  have c:=legal_isnd.map b
  have d:=legal_isnd.map c
  exact ((((z.legal_velvetPick.map (legal_ifst.map a)).app (legal_ifst.map b)).app
    (NSA.P743Read.indexLeg.map (legal_ifst.map c))).app ((chairLegal115 rowCount).map (legal_ifst.map d))).app (legal_isnd.map d)
def velvetParcel:z.DressH (z.H.parcel z.H.ports):=by
  unfold Plates.parcel
  haveI:(z.input .high).G.Small z.H.Ports:=inferInstanceAs (z.H.G.Small z.H.Ports)
  exact Dress.copi (g:=fun i=>z.H.jingle i) (z.velvet z.upper.stage) z.velvetJingle z.H.legal_jingle z.legal_velvetJingle
def velvetUnsay:z.DressH z.upper.unsay:=
  z.velvetParcel.inverse (z.upper.parcel_fill z.upper.stage)
def velvetAlarm (a:z.Guards):z.DressH (z.guard a):=
  Dress.move ((Dress.spell z.velvetUnsay.dst (z.velvet (show z.H.Width 1 from ⟨zero_le_one,z.H.d.mod_one⟩))
    (Spell.eval (fun _=>z.H.V 1) (isnd a))).comp (z.velvetUnsay.comp (z.velvetSelect (ifst a)))) rfl
set_option synthInstance.maxSize 2048 in
theorem legal_velvetAlarm:Legal z.velvetAlarm :=by
  refine legal_fun fun J _ h=>?_
  have l:=legal_auto (z.H.V 1) J
  have w:=legal_auto (z.H.V z.H.ports) J
  have v:=legal_auto ((z.H.V 1).pow z.H.Ports) J
  have g:=(z.upper.legal_select (show z.H.Ribbon from (z.rb115)) notches rowCount).map (legal_ifst.map h)
  have q:=z.legal_velvetSelect.map (legal_ifst.map h)
  have t:=legal_auto z.upper.unsay J
  have d:=compose115 (m:=(z.fuel .high).toMill) (r:=z.pool) l w v g t q (legal_auto z.velvetUnsay J)
  have r:=((((Hom.legal_comp.map l).app w).app v).app t).app g
  have ii:=legal_auto z.H.Ports J
  have sm:=plot_proof (I:=J) (fun _=>(inferInstance:z.H.G.Small z.H.Ports))
  have ax:Plot (fun _:J=>fun _:z.H.Ports=>z.H.V 1):=plot_fun fun U _ _ _=>legal_auto _ U
  have e:=(((Hom.legal_eval.map ii).app sm).app ax).app (legal_isnd.map h)
  have a:=(((Spell.legal_eval.map ii).app sm).app ax).app (legal_isnd.map h)
  have g:=((((((Dress.legal_spell (m:=(z.fuel .high).toMill) (r:=z.pool)).map v).app l).app e).app
    (legal_auto z.velvetUnsay.dst J)).app (legal_auto (z.velvet (show z.H.Width 1 from ⟨zero_le_one,z.H.d.mod_one⟩)) J)).app a
  apply pm5
  exact compose115 (m:=(z.fuel .high).toMill) (r:=z.pool) l v l r e d g
end Roost
end OAI.NumberTheory.EllipticRank.Desk
end
end
-- OAI.NumberTheory.EllipticRank.Desk.Pair
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Desk
open OAI.NumberTheory.RankCircuits NSA Growth ScaleSeq HX Casting Square
namespace Roost
open FQ
variable (z:Roost) {x y:(fixed Real)} {s:Slot}
def K:=z.M.Ports
instance midK:View.mid.level.Small z.K:=
  by
    have u:EjS 14≤ EjS 17:=by
      apply le_of_lt
      intro e
      exact Ej_gap (show 14 < 17 by decide) (Grow.change (Grow.change (EjS_cmp 17).2 e) (EjS_cmp 14).1)
    exact Scale.small_hFin (Scale.Mod.mono z.ports_mod u)
instance highK:View.high.level.Small z.K:=midK z |>.mono (View.range .mid).2
section
variable (v w:View) (l:v.level≤ w.level)
private abbrev b5 (v:View):=(cs5 z.sound .mid v z.ribbon)
private abbrev ln5:=z.lk5 v w l (x:=1) ⟨zero_le_one,(z.m5 v).d.mod_one⟩
private abbrev bx5:=z.lk5 v w l (z.x5 v).stage
private local instance sk5 (v:View):v.level.Small z.K:=z.midK.mono v.range.1
private lemma leg5 {a:Bool} (p:Plates a) (s:Slot) (x:Hy ℝ) (f:p.Cart):
    Legal (fun i:Quota=>(p.br s (f i)).comp (p.ev s x)):=by
  refine legal_fun fun J _ g=>?_
  have b:=(p.legal_br.map (legal_auto s J)).app ((legal_ieval_const f).map g)
  exact ((((Hom.legal_comp.map (legal_auto (p.V x) J)).app (legal_auto (p.X s) J)).app
    (legal_auto (p.X s) J)).app b).app (legal_auto (p.ev s x) J)
private abbrev skts5:=(z.ln5 v w l).pow z.K
private theorem rj5 (i:z.K):
    (z.ln5 v w l).Runs (z.bx5 v w l) ((z.h5 w).jingle i) ((z.m5 v).jingle i):=
  z.lv115 v w l ((z.h5 w).parcel_pass (z.u5 w).stage i)
private theorem rp5:
    (z.skts5 v w l).Runs (z.bx5 v w l) ((z.h5 w).parcel (z.h5 w).ports) ((z.m5 v).parcel (z.m5 v).ports):=by
  unfold Plates.parcel
  exact Relay.Runs.copi (I:=z.K) (p:=(z.ln5 v w l)) (q:=(z.bx5 v w l))
    (a:=fun i=>(z.h5 w).jingle i) (b:=fun i=>(z.m5 v).jingle i) (z.rj5 v w l) (z.h5 w).legal_jingle (z.m5 v).legal_jingle
private lemma uv5 {p:Plates true} [SectionPage p] (m:Marquee p):
    (p.parcel p.ports).comp m.unsay=Hom.id _∧m.unsay.comp (p.parcel p.ports)=Hom.id _:=by
  constructor
  · refine Hom.ext fun i=>?_
    rw [Hom.comp_apply,Marquee.unsay,Hom.apply_inv,Hom.id_apply]
  · refine Hom.ext fun i=>?_
    rw [Hom.comp_apply,Marquee.unsay,Hom.inv_apply,Hom.id_apply]
private theorem ru5:(z.bx5 v w l).Runs (z.skts5 v w l) (z.u5 w).unsay (z.x5 v).unsay:=
  (z.rp5 v w l).inverse (uv5 (z.u5 w)).1 (uv5 (z.x5 v)).2
set_option synthInstance.maxSize 2048 in
private theorem rc5 (hs:(z.m5 v).Extra s) (tag:Hy (Fin 4)) (j:(fixed Nat)):
    (z.bx5 v w l).Runs (z.lk5 v w l ((z.x5 v).matinee hs))
      (Marquee.branchChoice (z:=(z.h5 w)) (z.b5 w) s tag j)
      (Marquee.branchChoice (z:=(z.m5 v)) (z.b5 v) s tag j):=by
  unfold Marquee.branchChoice
  have h:=z.le115 v w l hs (z.x5 v).stage
  by_cases e:tag=std 3∧(z.m5 v).Live s
  · rw [ite_eq_left (show tag=std 3∧(z.h5 w).Live s from e),ite_eq_left e]
    exact (z.lb115 v w l e.2 ((z.b5 v).gate_cheap j)).comp h
  · rw [ite_eq_right (show ¬(tag=std 3∧(z.h5 w).Live s) from e),ite_eq_right e]
    exact h
set_option synthInstance.maxSize 2048 in
private theorem rk5 (tag:Hy (Fin 4)) (pad:(z.m5 v).paddles) (j:(fixed Nat)) (s:Slot) (i:z.K):
    (z.ln5 v w l).Runs (z.bx5 v w l) ((z.u5 w).pick (z.b5 w) tag pad j s i) ((z.x5 v).pick (z.b5 v) tag pad j s i):=by
  unfold Marquee.pick
  by_cases h0:tag=std 0
  · rw [ite_eq_left h0,ite_eq_left h0]
    exact z.la115 v w l pad
  rw [ite_eq_right h0,ite_eq_right h0]
  by_cases h:tag≠std 1∧(z.m5 v).Extra s
  · rw [ite_eq_left (show tag≠std 1∧(z.h5 w).Extra s from h),ite_eq_left h]
    exact (z.lv115 v w l ((z.u5 w).session h.2)).comp ((z.rc5 v w l h.2 tag j).comp ((z.rj5 v w l) i))
  · rw [ite_eq_right (show ¬(tag≠std 1∧(z.h5 w).Extra s) from h),ite_eq_right h]
    exact z.lv115 v w l ((z.h5 w).notch_pass (z.u5 w).stage (by exact (le_add_of_nonneg_left (sq_nonneg _)).trans (z.h5 w).toParams.ports_bounds.1) j)
private theorem rs5 (a:(z.m5 v).Selector notches rowCount):
    (z.ln5 v w l).Runs (z.bx5 v w l)
      ((z.u5 w).select (z.b5 w) notches rowCount a)
      ((z.x5 v).select (z.b5 v) notches rowCount a):=
  z.rk5 v w l (ifst a) (ifst (isnd a)) (hval (ifst (isnd (isnd a))))
    (Bench.chair (ifst (isnd (isnd (isnd a))))) (isnd (isnd (isnd (isnd a))))
private theorem rg5 (a:(z.h5 w).Guards notches rowCount):(z.ln5 v w l).Runs (z.ln5 v w l) ((z.u5 w).alarm (z.b5 w) notches rowCount a) ((z.x5 v).alarm (z.b5 v) notches rowCount a):=
  (Relay.Runs.eval (z.ln5 v w l) (I:=z.K) (isnd a)).comp ((z.ru5 v w l).comp (z.rs5 v w l (ifst a)))
variable {c:Quote} (h:(z.m5 v).Client c)
private theorem up5:(z.m5 v).Client c→(z.h5 w).Client c:=id
private abbrev co5:=
  ((z.lk5 v w l (h.wide rfl).1.width).pow Quota).prod (z.lk5 v w l (h.wide rfl).2.width)
private abbrev ce5:=z.lk5 v w l h.live.mu
private abbrev ex5:=z.lk5 v w l ((z.x5 v).cuff_width h)
private abbrev lo5:Relay (zc5 z v w l) Chorus ((z.h5 w).Load c) ((z.m5 v).Load c):=
  (z.co5 v w l h).prod (z.ex5 v w l h)
set_option synthInstance.maxSize 2048 in
private theorem cl5:((z.ce5 v w l h).prod (z.ex5 v w l h)).Runs (z.bx5 v w l) ((z.h5 w).closeUp c) ((z.m5 v).closeUp c):=
  (z.lv115 v w l ((z.up5 v w h).live.mu.pass (z.u5 w).stage
    (AlmostLE.of_le ((le_add_of_nonneg_right zero_le_one).trans (z.up5 v w h).live.offstage.ports)))).copair
    (z.lv115 v w l ((z.h5 w).pass_cursor (z.up5 v w h).live.mu.1 ((z.u5 w).cuff_width (z.up5 v w h)) (z.u5 w).stage
      (show (qAL5 _ (c.s.mu + (z.h5 w).cuff c) _) from by unfold Params.cuff;rw [add_comm,sub_add_cancel];exact AlmostLE.refl _)))
set_option synthInstance.maxSize 2048 in
private theorem is5 {f:(z.m5 v).Cart} (hf:(z.m5 v).Filled c f):
    (z.co5 v w l h).Runs (z.ce5 v w l h) ((z.h5 w).issueCols c f) ((z.m5 v).issueCols c f):=by
  have nx:=z.le115 v w l h.live.offstage (h.wide rfl).1.width
  have ny:=z.le115 v w l h.live.offstage (h.wide rfl).2.width
  unfold Plates.issueCols Plates.emitCols
  refine (Relay.Runs.neg (Relay.Runs.copi (fun i=>?_) (leg5 (z.h5 w) c.s c.x f) (leg5 (z.m5 v) c.s c.x f))).copair ny
  exact (z.lb115 v w l h.live ((hf i).cheap h (h.wide rfl).2)).comp nx
set_option synthInstance.maxSize 2048 in
private theorem tu5 {f:(z.m5 v).Cart} (hf:(z.m5 v).Filled c f):
    (z.lo5 v w l h).Runs (z.skts5 v w l) ((z.u5 w).tube c f) ((z.x5 v).tube c f):=by
  unfold Marquee.tube
  exact (z.ru5 v w l).comp ((z.cl5 v w l h).comp ((z.is5 v w l h hf).prod
    (Relay.Runs.id (z.ex5 v w l h))))
private abbrev trj5 (i:z.K):Prop:=
  (z.ln5 v w l).Runs (z.bx5 v w l) ((z.h5 w).jingle i) ((z.m5 v).jingle i)
private abbrev trp5 :Prop:=
  (z.skts5 v w l).Runs (z.bx5 v w l) ((z.h5 w).parcel (z.h5 w).ports) ((z.m5 v).parcel (z.m5 v).ports)
private abbrev tru5 :Prop:=
  (z.bx5 v w l).Runs (z.skts5 v w l) (z.u5 w).unsay (z.x5 v).unsay
set_option synthInstance.maxSize 2048 in
private abbrev trc5 (hs:(z.m5 v).Extra s) (tag:Hy (Fin 4)) (j:(fixed Nat)):Prop:=
  (z.bx5 v w l).Runs (z.lk5 v w l ((z.x5 v).matinee hs))
      (Marquee.branchChoice (z:=(z.h5 w)) (z.b5 w) s tag j)
      (Marquee.branchChoice (z:=(z.m5 v)) (z.b5 v) s tag j)
private abbrev trk5 (tag:Hy (Fin 4)) (pad:(z.m5 v).paddles) (j:(fixed Nat)) (s:Slot) (i:z.K):Prop:=
  (z.ln5 v w l).Runs (z.bx5 v w l) ((z.u5 w).pick (z.b5 w) tag pad j s i) ((z.x5 v).pick (z.b5 v) tag pad j s i)
private abbrev trs5 (a:(z.m5 v).Selector notches rowCount):Prop:=
  (z.ln5 v w l).Runs (z.bx5 v w l)
      ((z.u5 w).select (z.b5 w) notches rowCount a)
      ((z.x5 v).select (z.b5 v) notches rowCount a)
private abbrev trg5 (a:(z.h5 w).Guards notches rowCount):Prop:=
  (z.ln5 v w l).Runs (z.ln5 v w l) ((z.u5 w).alarm (z.b5 w) notches rowCount a) ((z.x5 v).alarm (z.b5 v) notches rowCount a)
set_option synthInstance.maxSize 2048 in
private abbrev tcl5 :Prop:=
  ((z.ce5 v w l h).prod (z.ex5 v w l h)).Runs (z.bx5 v w l) ((z.h5 w).closeUp c) ((z.m5 v).closeUp c)
set_option synthInstance.maxSize 2048 in
private abbrev tis5 {f:(z.m5 v).Cart} (hf:(z.m5 v).Filled c f):Prop:=
  (z.co5 v w l h).Runs (z.ce5 v w l h) ((z.h5 w).issueCols c f) ((z.m5 v).issueCols c f)
set_option synthInstance.maxSize 2048 in
private abbrev ttu5 {f:(z.m5 v).Cart} (hf:(z.m5 v).Filled c f):Prop:=
  (z.lo5 v w l h).Runs (z.skts5 v w l) ((z.u5 w).tube c f) ((z.x5 v).tube c f)
end
abbrev sockets:=z.skts5 .mid .high (View.range .mid).2
theorem runs_jingle (i:z.K):z.trj5 .mid .high (View.range .mid).2 i:=
  z.rj5 .mid .high (View.range .mid).2 i
theorem runs_parcel :z.trp5 .mid .high (View.range .mid).2:=
  z.rp5 .mid .high (View.range .mid).2
theorem runs_unsay :z.tru5 .mid .high (View.range .mid).2:=
  z.ru5 .mid .high (View.range .mid).2
theorem runs_choice (hs:z.M.Extra s) (tag:Hy (Fin 4)) (j:(fixed Nat)):z.trc5 .mid .high (View.range .mid).2 hs tag j:=
  z.rc5 .mid .high (View.range .mid).2 hs tag j
theorem runs_pick (tag:Hy (Fin 4)) (pad:z.M.paddles) (j:(fixed Nat)) (s:Slot) (i:z.K):z.trk5 .mid .high (View.range .mid).2 tag pad j s i:=
  z.rk5 .mid .high (View.range .mid).2 tag pad j s i
theorem runs_select (a:z.M.Selector notches rowCount):z.trs5 .mid .high (View.range .mid).2 a:=
  z.rs5 .mid .high (View.range .mid).2 a
theorem runs_guard (a:z.Guards):z.trg5 .mid .high (View.range .mid).2 a:=
  z.rg5 .mid .high (View.range .mid).2 a
variable {c:Quote} (h:z.M.Client c)
theorem upstairs:z.M.Client c→z.H.Client c:=z.up5 .mid .high
abbrev columnRel:=z.co5 .mid .high (View.range .mid).2 h
abbrev center:=z.ce5 .mid .high (View.range .mid).2 h
abbrev extra:=z.ex5 .mid .high (View.range .mid).2 h
abbrev loadRel:=z.lo5 .mid .high (View.range .mid).2 h
theorem runs_close :z.tcl5 .mid .high (View.range .mid).2 h:=
  z.cl5 .mid .high (View.range .mid).2 h
theorem runs_issue {f:z.M.Cart} (hf:z.M.Filled c f):z.tis5 .mid .high (View.range .mid).2 h hf:=
  z.is5 .mid .high (View.range .mid).2 h hf
theorem runs_tube {f:z.M.Cart} (hf:z.M.Filled c f):z.ttu5 .mid .high (View.range .mid).2 h hf:=
  z.tu5 .mid .high (View.range .mid).2 h hf
end Roost
end OAI.NumberTheory.EllipticRank.Desk
end
end
-- OAI.NumberTheory.RankCircuits.Torque.Relay.Handoff
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits
open NSA ScaleSeq Growth Square HX HX.Obj Igneous Freeze Assembly Pas VF Prism
namespace Ink
open scoped HX.Sizes
set_option synthInstance.maxSize 2048 in
lemma Blur.err {G:Scale} {κC:HX.Sig G} {C:HX G κC} {V:C.Obj} {X Y:V.Flag} (b:Blur X Y):
    qMU5 (2) (X.d₁ Y / V.volumeUnit) (1):=by
  rw [← Flag.nd₁_eq]
  exact Grow.trans_much (Grow.of_abs_le ((abs_of_nonneg (X.nd₁_nonneg Y)).le.trans
    ((X.nd₁_le_nd Y).trans (le_abs_self _)))) b
section
variable {G:Scale} {κC:HX.Sig G} {C:HX G κC} {V:C.Obj}
variable (v:V.unitView.mass=1) (u:V.Aut) {Z:((HX.Obj.prod (V) (V))).Flag}
variable (b:Blur Z u.graph.flag)
variable (X Y:V.Flag) {k:G.R} (p:1≤ k) (m:OAI.NumberTheory.RankCircuits.Growth.Grow (2) (k) (1))
include v b p m
set_option synthInstance.maxSize 2048 in
lemma miss:
    qMU5 (2) ((Y.unitPt.grab (u.move X).unitPt k).d₁
      (Exchange.snd X Y Z k k.mod).unitPt) (1):=by
  have e:(Exchange.snd X Y u.graph.flag k k.mod).unitPt =
      Y.unitPt.grab (u.move X).unitPt k:=by
    have h:0<k.val:=by
      have j:=Scale.R.val_lt.mpr (zero_lt_one.trans_le p)
      rwa [Scale.R.val_zero] at j
    rw [Exchange.snd_eq X Y u h,Flag.unitPt_sup,Flag.unitPt_inf,
      Flag.unitPt_shift,Flag.unitPt_shift,Scale.res_neg,Scale.res_val]
    rfl
  rw [← e,Arena.Pt.d₁_comm,← Flag.nd₁_def,Flag.nd₁_eq]
  have l:=Exchange.distance X Y (X':=X) (Y':=Y) (Z:=Z) (Z':=u.graph.flag)
    (mk:=k.mod) (by
      have j:=Scale.R.val_le.mpr (zero_le_one.trans p)
      rwa [Scale.R.val_zero] at j)
  rw [Flag.d₁_self,Flag.d₁_self,zero_add,zero_add,Scale.res_val] at l
  have r:=b.err
  rw [volume_pair v] at r
  have n:=(Exchange.fst X Y Z k k.mod).d₁_nonneg (Exchange.fst X Y u.graph.flag k k.mod)
  have q:=(Exchange.snd X Y Z k k.mod).d₁_nonneg (Exchange.snd X Y u.graph.flag k k.mod)
  have u:=V.volumeUnit_pos
  have y:Grow 2 (4*k) 1:=by
    have a:=Grow.add (Grow.add m m) (Grow.add m m)
    rwa [show k+k+(k+k)=4*k by ring] at a
  apply Grow.trans_much _ (Much.mul_bounded r y)
  apply Grow.of_abs_le
  rw [abs_of_nonneg (div_nonneg q u.le)]
  refine le_trans ?_ (le_abs_self _)
  rw [div_mul_eq_mul_div]
  have z:= (le_add_of_nonneg_left n).trans l
  have d:=div_le_div_of_nonneg_right z u.le
  convert d using 1
  field_simp
  <;> ring
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 750000 in
lemma toss {T} (f:Fog 2 T (u.move X)):
    qAL5 (2) (k * T.nd₁ (Exchange.snd X Y Z k k.mod)) ((Y.nd T)^2):=by
  let H:=Y.unitPt.grab T.unitPt k
  let J:=Y.unitPt.grab (u.move X).unitPt k
  let E:=(Exchange.snd X Y Z k k.mod).unitPt
  have mH:qMU5 (2) (H.d₁ E) (1):=by
    have pos:=zero_le_one.trans p
    have w:=T.unitPt.gap_mul (u.move X).unitPt 1 (b:=2*k) (by linarith)
    rw [mul_one] at w
    have g:H.d₁ J≤ T.unitPt.gap (u.move X).unitPt (2*k):=
      T.unitPt.d₁_grab_gap (u.move X).unitPt Y.unitPt k pos
    have n:Grow 2 (2*k) 1:=by rw [two_mul]; exact Grow.add m m
    have a:Much 2 (T.unitPt.gap (u.move X).unitPt 1) 1:=f
    have y:=Much.mul_bounded a n
    have e:Much 2 (J.d₁ E) 1:=miss v u b X Y p m
    apply Grow.trans_much _ (Much.add y e)
    apply Grow.of_abs_le
    rw [abs_of_nonneg (H.d₁_nonneg E)]
    apply le_trans _ (le_abs_self _)
    rw [mul_comm _ (2*k)]
    exact (H.d₁_triangle J E).trans (add_le_add (g.trans w) le_rfl)
  have e:=Y.unitPt.miss₁_grab T.unitPt k (zero_le_one.trans p)
  have d:=T.unitPt.d₁_triangle H E
  rw [H.d₁_comm T.unitPt] at e
  have small:=Much.mul_bounded mH m
  refine Grow.trans_much ?_ small
  apply Grow.of_abs_le
  rw [abs_of_nonneg (le_max_right _ _)]
  refine le_trans ?_ (le_abs_self _)
  rw [mul_comm (H.d₁ E)]
  apply max_le
  · rw [Flag.nd₁_def,Flag.nd_def]
    exact (sub_le_iff_le_add.mpr (by
      rw [add_comm]
      have q:=mul_le_mul_of_nonneg_left d (zero_le_one.trans p)
      rw [mul_add] at q
      exact q.trans (add_le_add e le_rfl)))
  · exact mul_nonneg (zero_le_one.trans p) (H.d₁_nonneg E)
end
variable [PlaceAPI]
variable {z:Archive} {s:Slot}
set_option synthInstance.maxSize 2048 in
lemma Toll.catchUp (v:(z.main.X s).unitView.mass=1)
    {Z} (t:Toll z s Z) {u:(z.main.X s).Aut} (b:Blur Z u.graph.flag)
    {X Y T} (x:Floats z s X) (y:Floats z s Y)
    (j:Still z s T) (f:Fog 2 T (u.move X)) (d:OAI.NumberTheory.RankCircuits.Growth.Grow (2) (Y.nd T) (1)):
    Floats z s T:=by
  apply Floats.of_approx j
  intro e ep h
  let k:=1 + ((Y.nd T)^2 + 1)/e
  have p:1≤ k:=le_add_of_nonneg_right (div_nonneg (add_nonneg (sq_nonneg _) zero_le_one) ep.le)
  have m:Grow 2 k 1:=by
    have u:=Grow.mul d d
    rw [←sq,one_mul] at u
    have q:=Grow.mul (Grow.add u (Grow.refl 1)) h.inv_bounded
    rw [one_mul,←div_eq_mul_inv] at q
    exact Grow.add (Grow.refl 1) q
  have a:0≤ k.val:=by
    have n:=Scale.R.val_le.mpr (zero_le_one.trans p)
    rwa [Scale.R.val_zero] at n
  have g:Grow 2 k.val 1:=((Foam.Matches.of_val _ k).iff_grow (Foam.Matches.one _)
    (Foam.Matches.ofNat _ 2) (fun q=>q (Grow.refl _))).mp m
  refine ⟨_,x.exchange y t (k:=k.val) a g,?_⟩
  have eq:k*e=e+(Y.nd T)^2+1:=by dsimp [k];field_simp;ring
  have l:=Much.abs_lt (toss v u b X Y p m f)
  rw [abs_one,abs_of_nonneg (le_max_right _ _)] at l
  apply le_of_mul_le_mul_left _ (zero_lt_one.trans_le p)
  linarith only [(le_max_left _ _).trans_lt l,eq,ep]
set_option synthInstance.maxSize 2048 in
lemma Fly.handoff [Keeps z] {m} {D:Rotor z.Spect m} (g:Fly z s D) (T:Torch z)
    {X Y H} (x:Floats z s X) (y:Floats z s Y)
    (j:Still z s H) (f:Fog 2 H ((D.hook T s).move X)) (d:OAI.NumberTheory.RankCircuits.Growth.Grow (2) (Y.nd H) (1)):
    Floats z s H:=
  (g.toll T).catchUp (g.ready.mass z) (g.flies T) x y j f d
end Ink
end OAI.NumberTheory.RankCircuits
end
end
-- OAI.NumberTheory.EllipticRank.ANG.Paint.Seat
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.ANG
open Wind
variable {ι:Type} [Fintype ι] {E:Studio ι}
variable {A B D:Type}
open OAI.NumberTheory.RankCircuits DeskTheory DeskTheory.Proof
open LEX.Env Filter
variable {k:Sector ι} {f:Face ι} {m:ℕ} [NeZero m]
open Spectrum
section
variable {E:LEX.Env}
lemma spot_carries (tr:E.kit.Traffic) {p:E.Spot} {c:E.Chart} (m:p ∈ c):
    (E.kit.box p.st).Carries id c.gallery (p.sym ∘ c.emb):=by
  rw [show p.sym ∘ c.emb=c.ctx.sym ⟨p,m⟩ from funext (Chart.emb_at m)]
  exact tr.inlet p.st.ready _ (Kit.rig_zero_inlet c.ctx ⟨p,m⟩)
lemma seat_carries (tr:E.kit.Traffic) {d:Station E.C A} (s:E.Seat d):
    ∀ᶠ c in E.charts,(E.kit.box d).Carries id c.gallery (s.sym ∘ c.emb):=by
  filter_upwards [(LEX.Env.Chart.sound_roots {s.root}).charts] with c m
  have a:Spot.root s.root ∈ c:=m (by simp)
  exact (tr.inlet d.ready s.root.st.ready s.iso.inlet).trans ((spot_carries tr a).comp s.read)
end
variable {d:Station E.C B}
lemma Clear.seat [WAPI] [IsGalois ℚ E.K] (tr:E.kit.Traffic) (z:E.lex.Seat d)
    {T:SKU E.K A} {r s:ℝ} {x:B→A→ℤ}
    (h:Hue E.a d k x)
    (j:Lit E.a k T r (E.kit.box d) x)
    (b:Fits T s x):
    Clear k T r s (x ∘ z.sym) where
  typed:=h.seat z
  lit:=(seat_carries (E:=E.lex) tr z).mono fun _ m=>j.carry (m.comp x)
  fits _:=b _
lemma Flake.seat (tr:E.kit.Traffic) (z:E.lex.Seat d)
    {y:B→ℤ}
    (h:Hue E.a d k y)
    (j:Haze E.a k (E.kit.box d) y)
    (b:ANG.fits y 1):
    Flake k (y ∘ z.sym) where
  typed:=h.seat z
  haze:=(seat_carries (E:=E.lex) tr z).mono fun _ m=>j.carry (m.comp y)
  fits _:=b _
end OAI.NumberTheory.EllipticRank.ANG
end
end
-- OAI.NumberTheory.EllipticRank.ANG.Paint.Trim
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.ANG
open OAI.NumberTheory.RankCircuits Spectrum DeskTheory Wind
open scoped NumberField
variable {S:Scene} {K:Type} [Field K] [NumberField K] {P:Setup K S}
variable {α β A:Type} {p:Nat.Primes}
variable {ι:Type} [Fintype ι] {a:Chart S ι} {k:Sector ι}
open scoped Pointwise RealInnerProductSpace
open Set
section
variable {l z:Sector ι} {j i:Band} {δ:ℝ}
structure Shim (δ:ℝ) (i j:Band):Prop where
  ok:δ≤1
  lo:i.a < (1-δ) * j.a
  hi:j.b < i.b
private def cap (k:Sector ι) (r:ℝ):={p ∈ k.cone | p none≤ r}
private lemma zero_cap {r:ℝ} (h:0≤ r):(0:Mom ι) ∈ cap k r:=
  ⟨Sector.cone_faces.mpr (by simp),h⟩
private lemma cap_convex (k:Sector ι) (r:ℝ):Convex ℝ (cap k r):=
  k.cone_convex.inter (convex_halfSpace_le (coord none).isLinear _)
private lemma separate (h:Grazes k l z δ) (s:Shim δ i j):
    ∃ (f:Face ι) (u v:ℝ),
      (∀ p ∈ cap k i.a,f p < u)∧(∀ p ∈ cap l i.b,f p < v) ∧
      ∀ p ∈ z.cone,j.a≤ p none→u+v < f p:=by
  let D:={p ∈ z.cone | j.a≤ p none}
  have d:Disjoint (cap k i.a + cap l i.b) D:=by
    rw [Set.disjoint_left]
    rintro _ ⟨p,hp,q,hq,rfl⟩ ⟨r,m⟩
    apply lt_irrefl i.a
    calc i.a < (1-δ) * (p+q) none:=s.lo.trans_le (by gcongr;exact sub_nonneg.mpr s.ok)
         _≤ p none:=by
           rw [sub_mul,one_mul,sub_le_iff_le_add]
           exact add_le_add le_rfl (h p hp.1 q hq.1 r)
         _≤ i.a:=hp.2
  obtain ⟨f,u,v,low,m,high⟩:=geometric_hahn_banach_compact_closed
    ((cap_convex k _).add (cap_convex l _))
    ((k.cone_slice_compact _).add (l.cone_slice_compact _))
    (z.cone_convex.inter (convex_halfSpace_ge (coord none).isLinear _))
    (z.cone_closed.inter (isClosed_le continuous_const (coord none).continuous))
    d
  obtain ⟨p,hp,hmax⟩:=(k.cone_slice_compact i.a).exists_isMaxOn
    ⟨0,zero_cap i.pos.le⟩ f.continuous.continuousOn
  refine ⟨f,f p + (v-u),u - f p,fun q h=>(hmax h).trans_lt (by linarith),
    fun q h=>?_,fun q h l=>?_⟩
  · specialize low (p+q) ⟨_,hp,_,h,rfl⟩
    rw [map_add] at low
    linarith
  specialize high q ⟨h,l⟩
  linarith
end
abbrev sig (w:World S p α) (x:α→ℤ):=w.x.wval (fun u=>(x u:Ainf p))
variable {w:World S p α} {x y:α→ℤ} {l z:Sector ι} {j i:Band} {δ:ℝ}
variable {U:Set (Space ι)}
private lemma bound_pos {b:ℝ} (hb:0 < b) {f:Face ι} {r:ℝ}
    (low:∀ q ∈ cap k b,f q < r):
    0 < r:=by simpa using low _ (zero_cap hb.le)
private lemma truncate_half (hw:w.Forward) (hx:HazeAt a k w x)
    {b:ℝ} (hb:0 < b) {f:Face ι} {r:ℝ}
    (low:∀ q ∈ cap k b,f q < r):
    (w.M.wact.e (Frame.mk _ a)) (half (dual ι f) r) ((w.M.wact.e (Frame.mk _ a)) (((Frame.mk _ a)).below b) (sig w x)) =
      (w.M.wact.e (Frame.mk _ a)) (((Frame.mk _ a)).below b) (sig w x):=by
  have rp:=bound_pos hb low
  by_cases nz:dual ι f=0
  · rw [nz,show half 0 r=(univ:Set (Space ι)) by ext;simp [rp],Action.univ]
  rw [show (w.M.wact.e (Frame.mk _ a)) (((Frame.mk _ a)).below b) (sig w x)=(w.M.wact.e (Frame.mk _ a)) (strip (-1) b) (sig w x) from by
    change _=(w.M.wact.e (Frame.mk _ a)) (((Frame.mk _ a)).above (-1) ∩ ((Frame.mk _ a)).below b) _
    rw [inter_comm,← Action.inter _ _ (((Frame.mk _ a)).below_cell hb.ne')
      (((Frame.mk _ a)).above_cell (by norm_num)),hw.wval (Frame.mk _ a) _ _ (by norm_num)]]
  have cut:IsCut (strip (-1) b) (dual ι f) r:=
    ⟨Frame.strip_cell (Frame.mk _ a) (by norm_num) hb.ne',nz,fun _=>rp.ne'⟩
  rw [Action.inter _ _ (isCell_half _ rp.ne') cut.cell,inter_comm]
  conv_rhs=>rw [← w.M.wact.cut (Frame.mk _ a) cut]
  apply (add_eq_left.mpr _).symm
  apply hx _ cut.flip.left ⟨_,_,inter_subset_left⟩
  intro q h c
  have qb:mom ι q none≤ b:=by
    apply (isClosed_le ((continuous_apply none).comp (mom ι).continuous) continuous_const).closure_subset_iff.mpr
      _ h
    intro _ m
    exact m.1.2.le
  apply (low _ ⟨c,qb⟩).not_ge
  apply (isClosed_le continuous_const (f.continuous.comp (mom ι).continuous)).closure_subset_iff.mpr
    _ h
  intro q m
  change r≤ f (mom ι q)
  rw [← dual_inner]
  exact le_of_lt (by simpa only [mem_half,inner_neg_left,neg_lt_neg_iff] using m.2)
lemma trim_signal (hw:w.Forward)
    (hx:HazeAt a k w x) (hy:HazeAt a l w y)
    (h:Grazes k l z δ) (s:Shim δ i j)
    (cell:IsCell U) (band:U ⊆ ((Frame.mk _ a)).slab j)
    (inCone:∀ q ∈ U,mom ι q ∈ z.cone):
    (w.M.wact.e (Frame.mk _ a)) U (sig w x * sig w y) =
      (w.M.wact.e (Frame.mk _ a)) U ((w.M.wact.e (Frame.mk _ a)) (((Frame.mk _ a)).slab i) (sig w x) * sig w y):=by
  have jp:=j.pos.trans j.lt
  have ip:=i.pos.trans i.lt
  have ub:U ⊆ ((Frame.mk _ a)).below j.b:=fun _ m=>(band m).2
  rw [← Action.trunc_left (hw.wval _ _) cell jp ub s.hi]
  rw [← Action.hcut _ _ (((Frame.mk _ a)).below_cell ip.ne') i.pos.ne',
      inter_eq_right.mpr (show ((Frame.mk _ a)).below i.a ⊆ ((Frame.mk _ a)).below i.b
        from fun q h=>(show q.fst < i.a from h).trans i.lt),inter_comm,
      (add_mul),map_add]
  apply add_eq_right.mpr
  rw [mul_comm,← Action.trunc_left ((hw.wval _ _).project (((Frame.mk _ a)).below_cell i.pos.ne'))
    cell jp ub s.hi,mul_comm]
  obtain ⟨f,u,v,lo,hi,gt⟩:=separate h s
  have up:=bound_pos i.pos lo
  have vp:=bound_pos ip hi
  have cell':=isCell_half (dual ι f) (add_pos up vp).ne'
  apply Action.disjoint_range _ _ cell cell'
  · rw [Set.disjoint_left]
    intro q m
    rw [mem_half,dual_inner]
    exact (gt _ (inCone q m) (band m).1.le).asymm
  · refine Action.mul _ _ (isCell_half (dual ι f) up.ne') (isCell_half (dual ι f) vp.ne')
      cell' ?_ (truncate_half hw hx i.pos lo) (truncate_half hw hy ip hi)
    rintro _ ⟨p,hp,q,hq,rfl⟩
    rw [mem_half,inner_add_right]
    exact add_lt_add hp hq
end OAI.NumberTheory.EllipticRank.ANG
end
end
-- OAI.NumberTheory.EllipticRank.Desk.Charge
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Desk
open OAI.NumberTheory.RankCircuits NSA Growth ScaleSeq HX Casting Square
open FQ Flux
private theorem probe_floor {z:Input} {m:Mill z} {V Z:m.C.Obj}
    {I K:NSA.Obj.{0}} [z.G.Small I] [z.G.Small K] (t:(HX.Hom (Z) (V.pow K))):
    probe (I:=I) t ⊥=t.ker.pow I:=by
  rw [probe,Obj.Sub.pow,Obj.Sub.pi_bot,tubePow,Hom.preimage_comp,Obj.Iso.preimage_eq,
    Hom.image_bot,Hom.preimage_bot,Hom.pow_ker]
namespace Roost
@[simp] theorem card_chorus:(hcard Chorus:(fixed Real))=Ej 12:=by
  unfold Ej Chorus;simp
variable (z:Roost)
section
variable (v w:View) (l:v.level≤ w.level) {c:Quote} {f:(z.m5 v).Cart}
private local instance sk6 (v:View):v.level.Small z.K:=z.midK.mono v.range.1
private abbrev tot5:=((z.h5 w).V 1).pow Chorus
private abbrev du5 (c) (f:(z.h5 w).Cart):HX.Hom ((z.h5 w).Load c) (((z.h5 w).V 1).pow z.K):=
  (z.u5 w).tube c f
private abbrev tol5 (c) (f:(z.h5 w).Cart) (Y:(z.tot5 w).Sub):=
  charge (z.fuel w).toMill (probe (z.du5 w c f) Y)
private theorem tf5 (h:(z.m5 v).Client c) (f):
    z.tol5 w c f ⊥=(z.h5 w).G.res (Ej 12) * (z.h5 w).costCart c f ⊥:=by
  rw [tol5,probe_floor,charge_pow,card_chorus]
  exact congrArg (_ * ·) ((z.u5 w).probe_zero (z.up5 v w h) f)
private abbrev et5 (Y:(z.tot5 w).Sub):((z.m5 v).V 1).Sub:=(z.ln5 v w l).send Y
set_option synthInstance.maxSize 2048 in
private theorem cr5 (h:(z.m5 v).Client c) (hf:(z.m5 v).Filled c f) (Y):
    (qAE5 ((z.m5 v).G.v) ((z.tol5 w c f Y).val) ((charge (z.fuel v).toMill (((z.x5 v).tube c f).preimage ((z.et5 v w l Y).pow z.K))).val)):=by
  have e:=(z.lo5 v w l h).send_probe (z.ln5 v w l) (z.du5 w c f) Y
  have t:=z.tu5 v w l h hf
  unfold Relay.Runs at t
  erw [t] at e
  erw [et5,←e]
  exact (z.lo5 v w l h).ht_send _
include l
private theorem tc5 (h:(z.m5 v).Client c) (hf:(z.m5 v).Filled c f):
    (qAE5 ((z.m5 v).G.v) ((z.tol5 w c f ⊥).val) (((z.m5 v).costCart c f ⊥).val)):=by
  have a:=z.cr5 v w l h hf ⊥
  erw [et5,Relay.send_bot,Obj.Sub.pow,Obj.Sub.pi_bot,Hom.preimage_bot] at a
  erw [← (z.x5 v).probe_zero h f]
  exact a
set_option synthInstance.maxSize 2048 in
private theorem tr5 (h:(z.m5 v).Client c) (hf:(z.m5 v).Filled c f):
    (qAE5 ((z.m5 v).G.v) (Ej 12 * ((z.h5 w).costCart c f ⊥).val) (((z.m5 v).costCart c f ⊥).val)):=by
  have a:=z.tc5 v w l h hf
  erw [z.tf5 v w h f,Scale.R.val_mul] at a
  have b:(qAE5 ((z.m5 v).G.v) (Ej 12 * ((z.h5 w).costCart c f ⊥).val) (((z.h5 w).G.res (Ej 12)).val * ((z.h5 w).costCart c f ⊥).val)):=by
    change (qMU5 (_) (_ - _) (1))
    rw [←sub_mul]
    have u:EjS 12≤ EjS 17:=le_of_lt (fun e=>Ej_gap (by decide:12<17)
      (((EjS_cmp 17).2.change e).change (EjS_cmp 12).1))
    have m:w.level.Mod (Ej 12):=Scale.Mod.mono (EjS_cmp 12).2 (u.trans w.range.1)
    exact Scale.Tiny.mono (Scale.Tiny.mul_mod (Scale.res_approx m) ((z.h5 w).costCart c f ⊥).mod) l
  exact AlmostEq.trans b a
private abbrev Tcr5 (f:(z.m5 v).Cart) (Y:(z.tot5 w).Sub):Prop:=(qAE5 ((z.m5 v).G.v) ((z.tol5 w c f Y).val) ((charge (z.fuel v).toMill (((z.x5 v).tube c f).preimage ((z.et5 v w l Y).pow z.K))).val))
private abbrev Ttc5 (f:(z.m5 v).Cart) :Prop:=(qAE5 ((z.m5 v).G.v) ((z.tol5 w c f ⊥).val) (((z.m5 v).costCart c f ⊥).val))
private abbrev Ttr5 (f:(z.m5 v).Cart) :Prop:=(qAE5 ((z.m5 v).G.v) (Ej 12 * ((z.h5 w).costCart c f ⊥).val) (((z.m5 v).costCart c f ⊥).val))
end
variable {c:Quote} {f:z.M.Cart}
abbrev high:=(z.fuel .high).toMill
abbrev mid:=(z.fuel .mid).toMill
abbrev total:=z.tot5 .high
abbrev duct:=z.du5 .high
abbrev toll:=z.tol5 .high
abbrev enter:=z.et5 .mid .high (View.range .mid).2
theorem toll_floor (h:z.M.Client c) (f):
    z.toll c f ⊥=z.H.G.res (Ej 12) * z.H.costCart c f ⊥:=
  z.tf5 .mid .high h f
theorem toll_corr (h:z.M.Client c) (hf:z.M.Filled c f) (Y):
    z.Tcr5 (c:=c) .mid .high (View.range .mid).2 f Y:=
  z.cr5 .mid .high (View.range .mid).2 h hf Y
theorem toll_cash (h:z.M.Client c) (hf:z.M.Filled c f):
    z.Ttc5 (c:=c) .mid .high f:=
  z.tc5 .mid .high (View.range .mid).2 h hf
theorem transfer_cash (h:z.M.Client c) (hf:z.M.Filled c f):
    z.Ttr5 (c:=c) .mid .high f:=
  z.tr5 .mid .high (View.range .mid).2 h hf
end Roost
end OAI.NumberTheory.EllipticRank.Desk
end
end
-- OAI.NumberTheory.RankCircuits.Torque.Spar.Fan
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits
open NSA ScaleSeq Growth Square HX HX.Obj Igneous Freeze Assembly Pas VF Prism
namespace Pas.Bit
variable {S A:NSA.Obj.{0}}
open NSA.Pin21 NSA.ShelfModel NSA.Transfer NSA.Transfer.Prog
set_option synthInstance.maxSize 2048 in
def join (b:Bit S) (f g:(NSA.Arr (S) (A))):(NSA.Arr (S) (A)):=by
  refine (im (ad (ad (ad (ad (ad start S) b) A) f) g) _).pick ?_
  exact fun t i=>if t.1.1.1.2.get i then t.2 i else t.1.2 i
variable {b:Bit S} {f g:(NSA.Arr (S) (A))}
set_option maxHeartbeats 1350000 in
lemma join_cases (b:Bit S) (f g:(NSA.Arr (S) (A))) (i:S):
    (b i=std false∧b.join f g i=f i) ∨
      (b i=std true∧b.join f g i=g i):=by
  let C:=ad (ad (ad (ad (ad start S) b) A) f) g
  let D:=ad (ad (ad start S) (fixed Bool)) b
  have get:Val D (hpGet b)
      (a:=fun t=>t.1.1.2→t.1.2) (fun t=>t.2.get):=by
    unfold hpGet
    apply picked23
  have choice:Val C (b.join f g)
      (a:=fun t=>t.1.1.1.1.2→t.1.1.2)
      (fun t s=>if t.1.1.1.2.get s then t.2 s else t.1.2 s):=by
    unfold join
    apply picked23
  obtain ⟨j,d,h⟩:=C.ok
  obtain ⟨r,x,hx⟩:=h.1.1.1.1.2.exists_rep i
  have hs:=h.1.1.1.1.2.reidx r
  have ha:=h.1.1.2.reidx r
  have v:=get.get (j:=j) (s:=fun k=>⟨⟨(d k).1.1.1.1,Bool⟩,(d k).1.1.1.2⟩)
    ⟨⟨h.1.1.1.1,rep_std j Bool⟩,h.1.1.1.2⟩
  have hv:=rep_ieval hs (rep_std _ Bool) (v.reidx r) hx
  have hf:=rep_ieval hs ha (h.1.2.reidx r) hx
  have hg:=rep_ieval hs ha (h.2.reidx r) hx
  have hu:=rep_ieval hs ha ((choice.get h).reidx r) hx
  apply (tr_or _ _ _ _
    (tr_and _ _ _ _ (hv.eq_iff (rep_std _ false)) (hu.eq_iff hf))
    (tr_and _ _ _ _ (hv.eq_iff (rep_std _ true)) (hu.eq_iff hg))).mpr
  have step {T:Type} (z:Bool) (a b:T):
      (z=false∧(if z then b else a)=a) ∨
      (z=true∧(if z then b else a)=b):=by cases z <;> simp
  exact Filter.Eventually.of_forall fun k=>step ((d (r k)).1.1.1.2.get (x k))
    ((d (r k)).1.2 (x k)) ((d (r k)).2 (x k))
variable {I:NSA.Obj.{0}}
set_option maxHeartbeats 400000 in
private theorem freeAt (p:HP S I) (f:NSA.Arr S A):
    hpFree p f↔∀ s a,f (hpPut p s a)=f s:=by
  let C:=ad (ad (ad (ad (ad start S) I) A) p) f
  obtain ⟨j,d,h⟩:=C.ok
  have t:Tr j (hpFree p f) (fun i=>(d i).1.2.Free (d i).2):=by
    unfold hpFree pred
    exact tr_readProp _ _ _ _ (C.sound h)
  refine Iff.trans t (Iff.symm ?_)
  refine tr_all S _ _ (fun i x=>∀ a,(d i).2 ((d i).1.2.put x a)=(d i).2 x)
    h.1.1.1.1.2 ?_
  intro s r x hx
  refine tr_all I _ _ (fun i a=>(d (r i)).2 ((d (r i)).1.2.put (x i) a) =
    (d (r i)).2 (x i)) (h.1.1.1.2.reidx r) ?_
  intro a q y hy
  let K:=ad (ad (ad (ad (ad start S) I) p) s) a
  have put:Val K (hpPut p s a) (a:=fun t=>t.1.1.1.1.2)
      (fun t=>t.1.1.2.put t.1.2 t.2):=by
    unfold hpPut
    apply picked23
  have w:=C.ext (C.ext h r) q
  have hw:K.valid q.stage (fun i=>
      ⟨⟨⟨(d (r (q i))).1.1.1,(d (r (q i))).1.2⟩,x (q i)⟩,y i⟩):=
    ⟨⟨⟨w.1.1.1,w.1.2⟩,hx.reidx q⟩,hy⟩
  exact (rep_ieval w.1.1.1.1.2 w.1.1.2 w.2 (put.get hw)).eq_iff
    (rep_ieval w.1.1.1.1.2 w.1.1.2 w.2 (hx.reidx q))
set_option maxHeartbeats 400000 in
private theorem fixedBy (p:HP S I) (b:Bit S) (o:hpOrth p b):hpFree p (hpGet b):=by
  revert o
  refine (ask (ad (ad (ad (ad start S) I) p) b) _).use ?_
  rintro ⟨⟨⟨⟨_,S⟩,I⟩,p⟩,b⟩ o
  exact o.free
private theorem readPut (b:Bit S) (s:S) (i:Bool):b (hpPut b s (std i))=std i:=by
  refine (ask (ad (ad (ad start S) b) s) _).use ?_
  rintro ⟨⟨⟨_,S⟩,b⟩,s⟩
  simp
private theorem distinguish:(std true:fixed Bool)≠std false:=by
  rw [Ne,std_inj]
  decide
lemma take_left (h:hpFree b f) (g:(NSA.Arr (S) (A))):b.take false (b.join f g)=f:=by
  apply arr_ext
  intro s
  rw [take_apply]
  rcases b.join_cases f g (hpPut b s (std false)) with k|k
  · exact k.2.trans ((freeAt b f).mp h s _)
  · exact (distinguish (k.1.symm.trans (b.readPut s false))).elim
lemma take_right (f:(NSA.Arr (S) (A))) (h:hpFree b g):b.take true (b.join f g)=g:=by
  apply arr_ext
  intro s
  rw [take_apply]
  rcases b.join_cases f g (hpPut b s (std true)) with k|k
  · exact (distinguish ((b.readPut s true).symm.trans k.1)).elim
  · exact k.2.trans ((freeAt b g).mp h s _)
lemma free_join {A':NSA.Obj.{0}} {p:HP S A'} (o:hpOrth p b)
    (h:hpFree p f) (j:hpFree p g):hpFree p (b.join f g):=by
  apply (freeAt ..).mpr
  intro s a
  have e:b (hpPut p s a)=b s:=(freeAt ..).mp (fixedBy p b o) s a
  rcases b.join_cases f g (hpPut p s a) with u|u <;> rcases b.join_cases f g s with v|v
  · rw [u.2,v.2]
    exact (freeAt ..).mp h s a
  · exact (distinguish (v.1.symm.trans (e.symm.trans u.1))).elim
  · exact (distinguish (u.1.symm.trans (e.trans v.1))).elim
  · rw [u.2,v.2]
    exact (freeAt ..).mp j s a
end Pas.Bit
namespace Ink
set_option synthInstance.maxSize 2048 in
structure Blade (s:Slot) (m:(fixed Nat)) where
  ready:Ready s
  dyad:TwoSize m
  teeth:comb ∣ m
  vol:Vol m
  w:(fixed Real)
  θ:(fixed Real)
  one:1≤ w
  capacity:OAI.NumberTheory.RankCircuits.Growth.Grow (pasFuel) (hexp w) (1)
  slim:qMU5 (2) (θ) (1)
  pos:0 < θ
  inv:θ⁻¹≤ Q 100000
  slope:s.t * pencilWidth≤θ * m * θ
  wide:qMU5 (2) (pencilWidth * s.a / hsqrt (hsqrt packetLog)) (m * θ)
  light:qMU5 (2) (m / pencilWidth * w) (s.a * hsqrt packetLog)
set_option synthInstance.maxSize 2048 in
structure Fan (z:Archive) (s:Slot) (m:(fixed Nat)) extends Blade s m where
  b:Bit z.Spect
  y:HP z.Spect (HFin m)
  orth:hpOrth b y
  h:Steps z
  fb:hpFree b h
  fy:hpFree y h
  space (i):(m:(fixed Real))≤ |(h i:(fixed Real))| ∧ |(h i:(fixed Real))|≤ m * hexp w
  l:(fixed Int)
  d:(fixed Int)
namespace Fan
variable {z:Archive} {s:Slot} {m:(fixed Nat)}
variable (f:Fan z s m)
abbrev span:=hpPair f.b f.y f.orth
abbrev right:=iconst _ f.l + f.d • hpNode f.y
abbrev left:=f.right + f.d • f.h
abbrev line:=f.b.join f.left f.right
open NSA.Pin21 NSA.Transfer NSA.Transfer.Prog NSA.ShelfModel
section
variable {S I J K:NSA.Obj.{0}}
variable {j:Stage} {U V W A:Sample→Type}
variable {p:HP S I} {q:HP S J} {P:∀ i,Port (U i) (V i)} {R:∀ i,Port (U i) (W i)}
set_option maxHeartbeats 360000 in
private theorem pairRep115 (o:hpOrth p q) (s:Rep j S U) (v:Rep j I V) (w:Rep j J W)
    (a:Rep j p P) (b:Rep j q R) (g:∀ i,(P i).Orth (R i)):
    Rep j (hpPair p q o) (fun i=>(P i).pair (R i) (g i)):=by
  let C:=ad (ad (ad (ad (ad start S) I) J) p) q
  let D:=(ask C (hpOrth p q)).keep o
  have h:D.valid j (fun i=>⟨⟨⟨⟨⟨⟨(),U i⟩,V i⟩,W i⟩,P i⟩,R i⟩,g i⟩):=
    ⟨⟨⟨⟨⟨rfl,s⟩,v⟩,w⟩,a⟩,b⟩
  unfold hpPair Image.pick
  exact rep_read _ _ _ _ _ _ _ (D.sound h)
private theorem trFree115 {f:NSA.Arr S K} {F:∀ i,U i→A i}
    (s:Rep j S U) (v:Rep j I V) (k:Rep j K A) (a:Rep j p P) (c:Rep j f F):
    Tr j (hpFree p f) (fun i=>(P i).Free (F i)):=by
  let C:=ad (ad (ad (ad (ad start S) I) K) p) f
  have h:C.valid j (fun i=>⟨⟨⟨⟨⟨(),U i⟩,V i⟩,A i⟩,P i⟩,F i⟩):=
    ⟨⟨⟨⟨⟨rfl,s⟩,v⟩,k⟩,a⟩,c⟩
  unfold hpFree pred
  exact tr_readProp _ _ _ _ (C.sound h)
set_option maxHeartbeats 510000 in
private theorem fp5 {f:NSA.Arr S K} (o:hpOrth p q)
    (l:hpFree p f) (r:hpFree q f):hpFree (hpPair p q o) f:=by
  let C:=ad (ad (ad (ad (ad (ad (ad start S) I) J) K) p) q) f
  obtain ⟨j,x,h⟩:=((ask C (hpOrth p q)).keep o).ok
  have s:=h.1.1.1.1.1.1.2
  have v:=h.1.1.1.1.1.2
  have w:=h.1.1.1.1.2
  have a:=h.1.1.1.2
  have m:=pairRep115 o s v w h.1.1.2 h.1.2 (fun i=>(x i).2)
  have t:=(trFree115 s v a h.1.1.2 h.2).mp l
  have u:=(trFree115 s w a h.1.2 h.2).mp r
  refine (trFree115 s (rep_prod v w) a m h.2).mpr ?_
  exact (t.and u).mono fun i e=>e.1.pair e.2 (x i).2
end
open NSA.Pin21 NSA.Transfer NSA.Transfer.Prog NSA.ShelfModel
section
variable {S I J:NSA.Obj.{0}} {m:fixed ℕ}
variable {j:Stage} {U:Sample→Type} {n:Sample→ℕ} {P:∀ i,Port (U i) (Twin (n i))}
variable {G K:∀ i,U i→ℤ} {T W:Sample→ℝ}
set_option maxHeartbeats 430000 in
private lemma ft5 {p:HP S (Pages m)} {g k:Shift S} {t w:fixed ℝ}
    (s:Rep j S U) (v:Rep j m n) (a:Rep j p P) (c:Rep j g G)
    (d:Rep j k K) (e:Rep j t T) (q:Rep j w W) (r:∀ i,(P i).Free (G i)):
    ∃ D:Rotor S m,D.strip=p∧D.gap=g∧D.k=k∧D.θ=t∧D.a=t∧D.w=w:=by
  have hd:Rep j (deck S m) (fun i=>Badge (U i) (n i)):=
    rep_readType _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ models_empty s) v)
  let D0:∀ i,Badge (U i) (n i):=fun i=>⟨⟨P i,G i,r i⟩,K i,T i,T i,W i⟩
  obtain ⟨D,h⟩:=hd.exists_represented D0
  have mh:=models_push (Σ t:(Σ _:Unit,Type),ℕ) (fun t=>Badge t.1.2 t.2) (deck S m)
    _ D (fun i=>⟨⟨(),U i⟩,n i⟩) D0
    (models_push (Σ _:Unit,Type) (fun _=>ℕ) (fixed ℕ) _ m (fun i=>⟨(),U i⟩) n
      (models_push Unit (fun _=>Type) (fixed Type) Prog.empty S (fun _=>()) U models_empty s) v) h
  have hs:Rep j (Rotor.strip D) P:=
    rep_read (Σ t:(Σ t:(Σ _:Unit,Type),ℕ),Badge t.1.2 t.2) (fun t=>Port t.1.1.2 (Twin t.1.2)) (fun t=>t.2.rail.strip) _ _ _ _ mh
  have hg:Rep j (Rotor.gap D) G:=
    rep_read (Σ t:(Σ t:(Σ _:Unit,Type),ℕ),Badge t.1.2 t.2) (fun t=>t.1.1.2→ℤ) (fun t=>t.2.rail.gap) _ _ _ _ mh
  have hk:Rep j (Rotor.k D) K:=
    rep_read (Σ t:(Σ t:(Σ _:Unit,Type),ℕ),Badge t.1.2 t.2) (fun t=>t.1.1.2→ℤ) (fun t=>t.2.k) _ _ _ _ mh
  have ht:Rep j (Rotor.θ D) T:=
    rep_read (Σ t:(Σ t:(Σ _:Unit,Type),ℕ),Badge t.1.2 t.2) (fun t=>ℝ) (fun t=>t.2.θ) _ _ _ _ mh
  have ha:Rep j (Rotor.a D) T:=
    rep_read (Σ t:(Σ t:(Σ _:Unit,Type),ℕ),Badge t.1.2 t.2) (fun t=>ℝ) (fun t=>t.2.a) _ _ _ _ mh
  have hw:Rep j (Rotor.w D) W:=
    rep_read (Σ t:(Σ t:(Σ _:Unit,Type),ℕ),Badge t.1.2 t.2) (fun t=>ℝ) (fun t=>t.2.w) _ _ _ _ mh
  exact ⟨D,payload_inj (hs.trans a.symm),payload_inj (hg.trans c.symm),
    payload_inj (hk.trans d.symm),payload_inj (ht.trans e.symm),
    payload_inj (ha.trans e.symm),payload_inj (hw.trans q.symm)⟩
end
set_option maxHeartbeats 470000 in
private lemma exists115 {S:NSA.Obj.{0}} {m:fixed ℕ} (p:HP S (Pages m)) (g k:Shift S) (t w:fixed ℝ)
    (a:hpFree p g):
    ∃ D:Rotor S m,D.strip=p∧D.gap=g∧D.k=k∧D.θ=t∧D.a=t∧D.w=w:=by
  let C:=ad (ad (ad (ad (ad (ad (ad start S) m) p) g) k) t) w
  obtain ⟨j,x,h⟩:=C.ok
  have v:=h.1.1.1.1.1.2
  have s:=h.1.1.1.1.1.1.2
  have p':=h.1.1.1.1.2
  have g':=h.1.1.1.2
  have q:=(trFree115 s (rep_prod (rep_std j Bool) (rep_hfin v)) (rep_std j ℤ) p' g').mp a
  obtain ⟨r,_,d⟩:=reindex_of_eventually q
  exact ft5 (s.reidx r) (v.reidx r) (p'.reidx r) (g'.reidx r)
    (h.1.1.2.reidx r) (h.1.2.reidx r) (h.2.reidx r) d
section
variable {S:NSA.Obj.{0}} {m:fixed ℕ} {j:Stage} {U:Sample→Type} {n:Sample→ℕ}
    {D:Rotor S m} {D0:∀ i,Badge (U i) (n i)}
private theorem bt5 (s:Rep j S U) (v:Rep j m n) (h:Rep j D D0):
    Rep j (D.bit) (fun i=>(D0 i).rail.bit):=by
  have mh:=models_push (Σ t:(Σ _:Unit,Type),ℕ) (fun t=>Badge t.1.2 t.2) (deck S m)
    _ D (fun i=>⟨⟨(),U i⟩,n i⟩) D0
    (models_push (Σ _:Unit,Type) (fun _=>ℕ) (fixed ℕ) _ m (fun i=>⟨(),U i⟩) n
      (models_push Unit (fun _=>Type) (fixed Type) Prog.empty S (fun _=>()) U models_empty s) v) h
  exact rep_read (Σ t:(Σ t:(Σ _:Unit,Type),ℕ),Badge t.1.2 t.2) (fun t=>Port t.1.1.2 Bool)
    (fun t=>t.2.rail.bit) _ _ _ _ mh
private theorem pageR115 (s:Rep j S U) (v:Rep j m n) (h:Rep j D D0):
    Rep j (D.page) (fun i=>(D0 i).rail.page):=by
  have mh:=models_push (Σ t:(Σ _:Unit,Type),ℕ) (fun t=>Badge t.1.2 t.2) (deck S m)
    _ D (fun i=>⟨⟨(),U i⟩,n i⟩) D0
    (models_push (Σ _:Unit,Type) (fun _=>ℕ) (fixed ℕ) _ m (fun i=>⟨(),U i⟩) n
      (models_push Unit (fun _=>Type) (fixed Type) Prog.empty S (fun _=>()) U models_empty s) v) h
  exact rep_read (Σ t:(Σ t:(Σ _:Unit,Type),ℕ),Badge t.1.2 t.2) (fun t=>Port t.1.1.2 (Fin t.1.2))
    (fun t=>t.2.rail.page) _ _ _ _ mh
private theorem sr5 (s:Rep j S U) (v:Rep j m n) (h:Rep j D D0):
    Rep j (D.strip) (fun i=>(D0 i).rail.strip):=by
  have mh:=models_push (Σ t:(Σ _:Unit,Type),ℕ) (fun t=>Badge t.1.2 t.2) (deck S m)
    _ D (fun i=>⟨⟨(),U i⟩,n i⟩) D0
    (models_push (Σ _:Unit,Type) (fun _=>ℕ) (fixed ℕ) _ m (fun i=>⟨(),U i⟩) n
      (models_push Unit (fun _=>Type) (fixed Type) Prog.empty S (fun _=>()) U models_empty s) v) h
  exact rep_read (Σ t:(Σ t:(Σ _:Unit,Type),ℕ),Badge t.1.2 t.2) (fun t=>Port t.1.1.2 (Twin t.1.2))
    (fun t=>t.2.rail.strip) _ _ _ _ mh
private theorem gapR115 (s:Rep j S U) (v:Rep j m n) (h:Rep j D D0):
    Rep j (D.gap) (fun i=>(D0 i).rail.gap):=by
  have mh:=models_push (Σ t:(Σ _:Unit,Type),ℕ) (fun t=>Badge t.1.2 t.2) (deck S m)
    _ D (fun i=>⟨⟨(),U i⟩,n i⟩) D0
    (models_push (Σ _:Unit,Type) (fun _=>ℕ) (fixed ℕ) _ m (fun i=>⟨(),U i⟩) n
      (models_push Unit (fun _=>Type) (fixed Type) Prog.empty S (fun _=>()) U models_empty s) v) h
  exact rep_read (Σ t:(Σ t:(Σ _:Unit,Type),ℕ),Badge t.1.2 t.2) (fun t=>t.1.1.2→ℤ)
    (fun t=>t.2.rail.gap) _ _ _ _ mh
private theorem kR115 (s:Rep j S U) (v:Rep j m n) (h:Rep j D D0):
    Rep j (D.k) (fun i=>(D0 i).k):=by
  have mh:=models_push (Σ t:(Σ _:Unit,Type),ℕ) (fun t=>Badge t.1.2 t.2) (deck S m)
    _ D (fun i=>⟨⟨(),U i⟩,n i⟩) D0
    (models_push (Σ _:Unit,Type) (fun _=>ℕ) (fixed ℕ) _ m (fun i=>⟨(),U i⟩) n
      (models_push Unit (fun _=>Type) (fixed Type) Prog.empty S (fun _=>()) U models_empty s) v) h
  exact rep_read (Σ t:(Σ t:(Σ _:Unit,Type),ℕ),Badge t.1.2 t.2) (fun t=>t.1.1.2→ℤ)
    (fun t=>t.2.k) _ _ _ _ mh
private theorem affR115 (s:Rep j S U) (v:Rep j m n) (h:Rep j D D0):
    Tr j (Prog.readProp _ (fun ρ =>Prism.Rail.Affine (Prism.Badge.rail ρ.2) (Prism.Badge.k ρ.2)) (Prog.push _ (fun ρ =>Prism.Badge ρ.1.2 ρ.2) _ (Prog.push _ (fun ρ =>ℕ) _ (Prog.push Unit (fun ρ =>Type) _ Prog.empty S) m) D)) (fun i=>(D0 i).rail.Affine (D0 i).k):=by
  have mh:=models_push (Σ t:(Σ _:Unit,Type),ℕ) (fun t=>Badge t.1.2 t.2) (deck S m)
    _ D (fun i=>⟨⟨(),U i⟩,n i⟩) D0
    (models_push (Σ _:Unit,Type) (fun _=>ℕ) (fixed ℕ) _ m (fun i=>⟨(),U i⟩) n
      (models_push Unit (fun _=>Type) (fixed Type) Prog.empty S (fun _=>()) U models_empty s) v) h
  exact tr_readProp _ _ _ _ mh
end
section
variable {S:NSA.Obj.{0}} {m:fixed ℕ} {j:Stage} {U:Sample→Type} {n:Sample→ℕ}
    {D:Rotor S m} {D0:∀ i,Badge (U i) (n i)} {b:Bit S} {y:HP S (HFin m)}
    {B:∀ i,Port (U i) Bool} {Y:∀ i,Port (U i) (Fin (n i))}
private theorem splitRep115 (s:Rep j S U) (v:Rep j m n) (r:Rep j D D0)
    (l:Rep j b B) (w:Rep j y Y) (o:hpOrth b y) (a:∀ i,(B i).Orth (Y i))
    (h:D.strip=hpPair b y o):D.bit=b∧D.page=y:=by
  have p:=pairRep115 o s (rep_std j Bool) (rep_hfin v) l w a
  have e:=((sr5 s v r).eq_iff p).mp h
  constructor
  · refine ((bt5 s v r).eq_iff l).mpr (e.mono ?_)
    intro i hi
    change (D0 i).rail.strip=(B i).pair (Y i) (a i) at hi
    change (D0 i).rail.bit=B i
    rw [Rail.bit,hi,Port.pair_sub_fst]
  · refine ((pageR115 s v r).eq_iff w).mpr (e.mono ?_)
    intro i hi
    change (D0 i).rail.strip=(B i).pair (Y i) (a i) at hi
    change (D0 i).rail.page=Y i
    rw [Rail.page,hi,Port.pair_sub_snd]
private lemma d115 (s:Rep j S U) (v:Rep j m n):
    Rep j (deck S m) (fun i=>Badge (U i) (n i)):=
  rep_readType _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ models_empty s) v)
end
private theorem split115 {S:NSA.Obj.{0}} {m:fixed ℕ} (D:Rotor S m)
    (b:Bit S) (y:HP S (HFin m)) (o:hpOrth b y)
    (h:D.strip=hpPair b y o):D.bit=b∧D.page=y:=by
  let C:=ad (ad (ad (ad start S) m) b) y
  obtain ⟨j,x,a⟩:=((ask C (hpOrth b y)).keep o).ok
  have s:=a.1.1.1.2
  have v:=a.1.1.2
  obtain ⟨p,L,q⟩:=(d115 s v).exists_rep D
  exact splitRep115 (s.reidx p) (v.reidx p) q (a.1.2.reidx p) (a.2.reidx p) o
    (fun i=>(x (p i)).2) h
lemma span_free:hpFree f.span (-f.h):=
  hpFree.neg (fp5 f.orth f.fb f.fy)
set_option synthInstance.maxSize 2048 in
def rotor:Rotor z.Spect m:=
  (exists115 f.span (-f.h) f.line f.θ f.w f.span_free).choose
private def rotor_fields:=(exists115 f.span (-f.h) f.line f.θ f.w f.span_free).choose_spec
lemma rotor_strip:f.rotor.strip=f.span:=f.rotor_fields.1
lemma rotor_gap:f.rotor.gap=-f.h:=f.rotor_fields.2.1
lemma rotor_k:f.rotor.k=f.line:=f.rotor_fields.2.2.1
lemma rotor_θ:f.rotor.θ=f.θ:=f.rotor_fields.2.2.2.1
lemma rotor_a:f.rotor.a=f.θ:=f.rotor_fields.2.2.2.2.1
lemma rotor_w:f.rotor.w=f.w:=f.rotor_fields.2.2.2.2.2
lemma rotor_bit:f.rotor.plug=f.b:=
  (split115 f.rotor f.b f.y f.orth f.rotor_strip).1
lemma rotor_page:f.rotor.page=f.y:=
  (split115 f.rotor f.b f.y f.orth f.rotor_strip).2
set_option synthInstance.maxSize 2048 in
private lemma rail_affine {S:Type} {m:ℕ}
    (b:Port S Bool) (y:Port S (Fin m)) (o:b.Orth y)
    (h:S→ℤ) (e:(b.pair y o).Free (-h))
    (fb:b.Free h) (fy:y.Free h) (l d:ℤ):
    let r:Rail S m:=⟨b.pair y o,-h,e⟩
    let right:=(fun _=>l) + d • fun i=>((y.get i:ℕ):ℤ)
    r.Affine (fun i=>if b.get i then right i else (right + d • h) i):=by
  intro r right i
  refine ⟨d,l+d*h i,?_⟩
  rintro ⟨(_|_),j⟩ <;> rw [Rail.node_put] <;>
    simp [right,r,Port.pair_put,o.free _ _,fb _ _,fy _ _] <;> ring
section
variable {S:NSA.Obj.{0}} {m:fixed ℕ} {j:Stage} {U:Sample→Type} {n:Sample→ℕ}
    {D:Rotor S m} {D0:∀ i,Badge (U i) (n i)} {b:Bit S} {y:HP S (HFin m)}
    {B:∀ i,Port (U i) Bool} {Y:∀ i,Port (U i) (Fin (n i))}
variable {h:Shift S} {H:∀ i,U i→ℤ} {l d:fixed ℤ} {L E:Sample→ℤ}
private theorem j115 {f g:Shift S} {F G:∀ i,U i→ℤ} (s:Rep j S U)
    (a:Rep j b B) (x:Rep j f F) (z:Rep j g G):
    Rep j (b.join f g) (fun i t=>if (B i).get t then G i t else F i t):=by
  let C:=ad (ad (ad (ad (ad start S) b) (fixed ℤ)) f) g
  have h1:C.valid j (fun i=>⟨⟨⟨⟨⟨(),U i⟩,B i⟩,ℤ⟩,F i⟩,G i⟩):=
    ⟨⟨⟨⟨⟨rfl,s⟩,a⟩,rep_std j ℤ⟩,x⟩,z⟩
  unfold Bit.join Image.pick
  exact rep_read _ _ _ _ _ _ _ (C.sound h1)
private theorem node115 (s:Rep j S U) (v:Rep j m n) (w:Rep j y Y):
    Rep j (hpNode y) (fun i (t:U i)=>((Y i).get t:ℤ)):=by
  let C:=ad (ad (ad start S) m) y
  have h1:C.valid j (fun i=>⟨⟨⟨(),U i⟩,n i⟩,Y i⟩):=⟨⟨⟨rfl,s⟩,v⟩,w⟩
  unfold hpNode Image.pick
  exact rep_read _ _ _ _ _ _ _ (C.sound h1)
private theorem hl5 (s:Rep j S U) (v:Rep j m n) (a:Rep j b B)
    (w:Rep j y Y) (r:Rep j h H) (ll:Rep j l L) (dd:Rep j d E):
    Rep j (b.join (iconst _ l + d • hpNode y + d • h) (iconst _ l + d • hpNode y))
      (fun i=>
       let right:=(fun _:U i=>L i) + E i • fun t=>((Y i).get t:ℤ)
       fun t=>if (B i).get t then right t else (right + E i • H i) t):=by
  have dc:=rep_iconst s (rep_std j ℤ) dd
  have nw:=rep_arrLift s (fun x z:ℤ=>x • z) dc (node115 s v w)
  have right:=rep_arrLift s (fun x z:ℤ=>x+z) (rep_iconst s (rep_std j ℤ) ll) nw
  have left:=rep_arrLift s (fun x z:ℤ=>x+z) right (rep_arrLift s (fun x z:ℤ=>x • z) dc r)
  exact j115 s a left right
private lemma standard115 {S:Type} {m:ℕ} (D:Badge S m) (b:Port S Bool)
    (y:Port S (Fin m)) (h:S→ℤ) (l d:ℤ) (o:b.Orth y)
    (fb:b.Free h) (fy:y.Free h) (a:D.rail.strip=b.pair y o)
    (g:D.rail.gap=-h)
    (k:D.k =
      let right:=(fun _:S=>l) + d • fun t=>(y.get t:ℤ)
      fun t=>if b.get t then right t else (right + d • h) t):
    D.rail.Affine D.k:=by
  rcases D with ⟨⟨p,z,e⟩,v,t,u,w⟩
  change p=b.pair y o at a
  change z=-h at g
  change v=_ at k
  subst p
  subst z
  subst v
  exact rail_affine b y o h e fb fy l d
set_option maxHeartbeats 480000 in
private lemma affRep115 (s:Rep j S U) (v:Rep j m n) (r:Rep j D D0)
    (ab:Rep j b B) (w:Rep j y Y) (rh:Rep j h H) (ll:Rep j l L) (dd:Rep j d E)
    (o:hpOrth b y) (oc:∀ i,(B i).Orth (Y i))
    (a:D.strip=hpPair b y o) (g:D.gap=-h)
    (fb:hpFree b h) (fy:hpFree y h)
    (k:D.k=b.join (iconst _ l + d • hpNode y + d • h) (iconst _ l + d • hpNode y)):
    (Prog.readProp _ (fun ρ =>Prism.Rail.Affine (Prism.Badge.rail ρ.2) (Prism.Badge.k ρ.2)) (Prog.push _ (fun ρ =>Prism.Badge ρ.1.2 ρ.2) _ (Prog.push _ (fun ρ =>ℕ) _ (Prog.push Unit (fun ρ =>Type) _ Prog.empty S) m) D)):=by
  have p:=pairRep115 o s (rep_std j Bool) (rep_hfin v) ab w oc
  have t:=(trFree115 s (rep_std j Bool) (rep_std j ℤ) ab rh).mp fb
  have z:=(trFree115 s (rep_hfin v) (rep_std j ℤ) w rh).mp fy
  have x:=((sr5 s v r).eq_iff p).mp a
  have y1:=((gapR115 s v r).eq_iff (rep_arrLift s (fun i _:ℤ=>-i) rh rh)).mp g
  have z1:=((kR115 s v r).eq_iff (hl5 s v ab w rh ll dd)).mp k
  refine (affR115 s v r).mpr ((t.and (z.and (x.and (y1.and z1)))).mono ?_)
  rintro i ⟨u,e,c,g1,k1⟩
  exact standard115 (D0 i) (B i) (Y i) (H i) (L i) (E i) (oc i) u e c g1 k1
end
set_option maxHeartbeats 540000 in
private lemma aff115 {S:NSA.Obj.{0}} {m:fixed ℕ} (D:Rotor S m)
    (b:Bit S) (y:HP S (HFin m)) (h:Shift S) (l d:fixed ℤ)
    (o:hpOrth b y) (a:D.strip=hpPair b y o) (g:D.gap=-h)
    (fb:hpFree b h) (fy:hpFree y h)
    (k:D.k=b.join (iconst _ l + d • hpNode y + d • h) (iconst _ l + d • hpNode y)):
    (Prog.readProp _ (fun ρ =>Prism.Rail.Affine (Prism.Badge.rail ρ.2) (Prism.Badge.k ρ.2)) (Prog.push _ (fun ρ =>Prism.Badge ρ.1.2 ρ.2) _ (Prog.push _ (fun ρ =>ℕ) _ (Prog.push Unit (fun ρ =>Type) _ Prog.empty S) m) D)):=by
  let C:=ad (ad (ad (ad (ad (ad (ad start S) m) b) y) h) l) d
  obtain ⟨j,x,z⟩:=((ask C (hpOrth b y)).keep o).ok
  have s:=z.1.1.1.1.1.1.2
  have v:=z.1.1.1.1.1.2
  obtain ⟨p,L,q⟩:=(d115 s v).exists_rep D
  exact affRep115 (s.reidx p) (v.reidx p) q (z.1.1.1.1.2.reidx p) (z.1.1.1.2.reidx p)
    (z.1.1.2.reidx p) (z.1.2.reidx p) (z.2.reidx p) o
    (fun i=>(x (p i)).2) a g fb fy k
lemma affine:(Prog.readProp _ (fun ρ =>Prism.Rail.Affine (Prism.Badge.rail ρ.2) (Prism.Badge.k ρ.2)) (Prog.push _ (fun ρ =>Prism.Badge ρ.1.2 ρ.2) _ (Prog.push _ (fun ρ =>ℕ) _ (Prog.push Unit (fun ρ =>Type) _ Prog.empty z.Spect) m) f.rotor)):=
  aff115 f.rotor f.b f.y f.h f.l f.d f.orth f.rotor_strip f.rotor_gap f.fb f.fy f.rotor_k
lemma right_free:hpFree f.b f.right:=by
  apply hpFree.add
  · exact hpFree.const _ _
  · exact f.orth.node.smul _
lemma left_free:hpFree f.b f.left:=f.right_free.add (f.fb.smul _)
private theorem teeth115 {m:fixed ℕ} (g:0 < m) (d:(QN 400000) ∣ m):
    (Prog.readProp _ (fun ρ =>Prism.Teeth ρ.1.2 ρ.2) (Prog.push _ (fun ρ =>ℕ) _ (Prog.push Unit (fun ρ =>ℕ) _ Prog.empty m) (ScaleSeq.QN 400000))):=by
  revert g d
  refine (ask (ad (ad start m) (QN 400000)) _).use ?_
  rintro ⟨⟨_,m⟩,r⟩ g d
  exact ⟨g,d⟩
private theorem tg5 {S:NSA.Obj.{0}} {m:fixed ℕ} (D:Rotor S m)
    (g:0 < m) (d:(QN 400000) ∣ m) (a:(Prog.readProp _ (fun ρ =>Prism.Rail.Affine (Prism.Badge.rail ρ.2) (Prism.Badge.k ρ.2)) (Prog.push _ (fun ρ =>Prism.Badge ρ.1.2 ρ.2) _ (Prog.push _ (fun ρ =>ℕ) _ (Prog.push Unit (fun ρ =>Type) _ Prog.empty S) m) D))):
    (Prog.readProp _ (fun ρ =>(Prism.Teeth ρ.1.1.1.2 ρ.1.1.2)∧(Prism.Rail.Affine (Prism.Badge.rail ρ.2) (Prism.Badge.k ρ.2))) (Prog.push _ (fun ρ =>Prism.Badge ρ.2 ρ.1.1.2) _ (Prog.push _ (fun ρ =>Type) _ (Prog.push _ (fun ρ =>ℕ) _ (Prog.push Unit (fun ρ =>ℕ) _ Prog.empty m) (ScaleSeq.QN 400000)) S) D)):=by
  obtain ⟨j,n,c,v,r⟩:=pair_rep_hy m (QN 400000)
  obtain ⟨p,U,s⟩:=(rep_std j Type).exists_rep S
  obtain ⟨q,B,h⟩:=(d115 s (v.reidx p)).exists_rep D
  have a1:=(affR115 (s.reidx q) ((v.reidx p).reidx q) h).mp a
  have t:Tr q.stage ((Prog.readProp _ (fun ρ =>Prism.Teeth ρ.1.2 ρ.2) (Prog.push _ (fun ρ =>ℕ) _ (Prog.push Unit (fun ρ =>ℕ) _ Prog.empty m) (ScaleSeq.QN 400000)))) (fun i=>Teeth (n (p (q i))) (c (p (q i)))):=
    tr_readProp _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ models_empty ((v.reidx p).reidx q)) ((r.reidx p).reidx q))
  have b1:=(t.mp (teeth115 g d))
  have w:Tr q.stage ((Prog.readProp _ (fun ρ =>(Prism.Teeth ρ.1.1.1.2 ρ.1.1.2)∧(Prism.Rail.Affine (Prism.Badge.rail ρ.2) (Prism.Badge.k ρ.2))) (Prog.push _ (fun ρ =>Prism.Badge ρ.2 ρ.1.1.2) _ (Prog.push _ (fun ρ =>Type) _ (Prog.push _ (fun ρ =>ℕ) _ (Prog.push Unit (fun ρ =>ℕ) _ Prog.empty m) (ScaleSeq.QN 400000)) S) D))) (fun i=>
      Teeth (n (p (q i))) (c (p (q i)))∧(B i).rail.Affine (B i).k):=
    tr_readProp _ _ _ _ (models_push _ _ _ _ _ _ _
      (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _
        (models_push _ _ _ _ _ _ _ models_empty ((v.reidx p).reidx q))
        ((r.reidx p).reidx q)) (s.reidx q)) h)
  exact w.mpr (b1.and a1)
lemma left_eq:f.rotor.tail false=f.left:=by
  rw [Rotor.tail,f.rotor_bit,f.rotor_k]
  exact Bit.take_left f.left_free _
lemma right_eq:f.rotor.tail true=f.right:=by
  rw [Rotor.tail,f.rotor_bit,f.rotor_k]
  exact Bit.take_right _ f.right_free
set_option maxHeartbeats 980000 in
set_option synthInstance.maxSize 2048 in
lemma valid:f.rotor.Valid s.t:=by
  rw [Rotor.Valid,f.rotor_θ,f.rotor_a,f.rotor_w,f.rotor_gap]
  have t:f.θ≤1:=by
    have j:|f.θ| < |(1:fixed ℝ)|:=Much.abs_lt f.slim
    rw [abs_one] at j
    exact (le_abs_self _).trans j.le
  refine ⟨⟨f.pos,t,f.inv⟩,⟨f.pos,t⟩,f.slope,⟨f.one,fun i=>?_⟩,?_⟩
  · rw [Arr.neg_apply,hintCast_neg,abs_neg]
    exact f.space _
  · exact tg5 f.rotor f.dyad.pos f.teeth f.affine
lemma bill:f.rotor.bill=m / pencilWidth * f.w:=by rw [Rotor.bill,f.rotor_w]
lemma fly (a:LoadsRaw f.line):Fly z s f.rotor where
  ready:=f.ready
  valid:=f.valid
  size:=⟨f.vol,by rw [f.rotor_w];exact f.capacity,by rw [f.rotor_k];exact a⟩
  wide:=by rw [f.rotor_θ];exact f.wide
  light:=by rw [f.bill];exact f.light
  step:=by rw [f.rotor_a];exact f.slim
  slim:=by rw [f.rotor_θ];exact f.slim
end Fan
end Ink
end OAI.NumberTheory.RankCircuits
end
end
-- OAI.NumberTheory.RankCircuits.Torque.Spar.Splice
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits
open NSA ScaleSeq Growth Square HX HX.Obj Igneous Freeze Assembly Pas VF Prism
namespace Ink
variable [PlaceAPI] {z:Archive}
  {s:Slot} {F:Cab z} {q:HParam} {k l:Steps z} {x y w:Paint z.Spect}
lemma loft_tack (F:Cab z) (g:s.Good gS) (n:NS q) (k x):
    Loft (tack F s q k x):=
  ((F.lamp_linen (Slot.good37 g (QS_strictMono.monotone (by decide:1000000≤30000000))) n).toLoft.move _).move _
variable [Keeps z] {m:(fixed Nat)} {D:Rotor z.Spect m}
set_option synthInstance.maxSize 2048 in
lemma Fly.splice (r:Fly z s D) (port:F.PortEnd)
    (o:hpOrth F.air.home D.plug)
    (n:NS q) (a:Rig F s D.k) (b:Breeze F s x) (h:Agree s D.k x w)
    (f:hpFree F.air.home w) (g:hpFree D.strip w)
    (zipped:Floats z s (tack F s q D.k x)):
    Fog 2
      (D.hook F.torch s • tack F s q (D.tail false) (D.plug.take false x))
      (tack F s q (D.tail true) (D.plug.take true x)):=by
  have e:=r.wire.send_blur (tack_ramp a b n o) (loft_tack F a.good n _ _)
    (fun _=>loft_tack F a.good n _ _)
  have u:=r.hit (fun p _=>spool_per g p) (fun _=>tack_cargo port r.ready n a b h f zipped _) e
  simp only [Rotor.tail,Bit.take_eq,Flag.smul_eq]
  exact u
end Ink
end OAI.NumberTheory.RankCircuits
end
end
-- OAI.NumberTheory.EllipticRank.Gate.Tag.Preserve
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Gate
open ANG Wind OAI.NumberTheory.RankCircuits Spectrum DeskTheory
variable {K A:Type} [Field K] [NumberField K] {S:Scene} {P:Setup K S}
variable {α β:Type} {x:Desk P α} {y:Desk P β}
variable {T:SKU K A} {f:α→A→ℤ} {g:β→A→ℤ}
variable {b b' w w':ℝ}
variable {ι:Type} [Fintype ι] {a:Chart S ι} {k:Sector ι}
structure Costume (a:Chart S ι) (k:Sector ι) (T:SKU K A) (w b:ℝ)
    (x:Desk P α) (f:α→A→ℤ):Prop where
  lit:Lit a k T b x f
  fits:Fits T (Real.exp w) f
lemma Costume.mono (h:Costume a k T w b x f) (wi:w≤w') (tr:b≤b'):
    Costume a k T w' b' x f:=
  ⟨h.lit.mono tr,fun u i=>(h.fits u i).trans (by gcongr)⟩
lemma Costume.carry [WAPI] [IsGalois ℚ K] (h:Costume a k T w b x f) (z:β→α)
    (p:x.Carries id y z):Costume a k T w b y (f ∘ z):=
  ⟨h.lit.carry (p.comp f),fun u i=>h.fits (z u) i⟩
lemma Costume.fit (h:Costume a k T w b x f):T.Fit w b x f:=by
  refine ⟨fun u i=>?_,h.lit.1⟩
  rw [Real.exp_add,mul_comm]
  exact h.fits u i
end Gate
end EllipticRank
end NumberTheory
end OAI
end
end
-- OAI.NumberTheory.EllipticRank.Gate.Tag.Start
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Gate
open OAI.NumberTheory.RankCircuits DeskTheory DeskTheory.Proof
open OAI.NumberTheory.RankCircuits.Flow (Deck)
open Gems
variable {t:Theater} {r s:Shard}
variable {a:Shape (t.g r)}
namespace Theater.Item
variable (A:t.Item)
structure Starts (x:Pile t r (t.Pair r)):Prop where
  cost:x.ht≤A.h + (t.N:ℝ)⁻¹ / 4
  rate:A.e≤x.e + (t.N:ℝ)⁻¹ / 4
  tag (i l):Costume t.frame (t.site i.2 (t.stock.color l)) A.sku
     ((t.N:ℝ)^10 / 4) (t.s^5 / 4) x.packet.desk.2
    (t.lineLift r i l ∘ x.packet.signal)
def Initial:Prop:=∃ (r:Shard) (x:Pile t r (t.Pair r)),A.Starts x
end Item
end Theater
end Gate
end EllipticRank
end NumberTheory
end OAI
end
end
end
