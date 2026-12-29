import Conjectures.Bsd.ClosureErCabLaunchV1Reserve.D081
section
-- SPDX-License-Identifier: Apache-2.0
-- openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Casting
open OAI.NumberTheory.RankCircuits Square
open Gate Gems
namespace Production
abbrev Shape (z : Production) := Gems.Shape z.frame.g
abbrev Rim (z : Production) := z.Raw z.shard
abbrev Satchel (z : Production) := z.Duo z.shard
abbrev Ore (z : Production) := Bundle z.frame.C
local instance (z : Production) : AddCommMonoid z.Rim.Sig := z.Rim.add.toAddCommMonoid
local instance (z : Production) : Module z.frame.g.𝕜 z.Rim.Sig := z.Rim.mod
local instance (z : Production) : AddCommMonoid z.Satchel.Sig := z.Satchel.add.toAddCommMonoid
local instance (z : Production) : Module z.frame.g.𝕜 z.Satchel.Sig := z.Satchel.mod
structure Panel (z : Production) (S : z.Shape) where
  T : Type
  [finite : Finite T]
  read : S.Sig ≃ₗ[z.frame.g.𝕜] (T → z.Rim.Sig)
instance cabLaunchInst0502x1 : (fun {t : Sort _} (_ : t) => t) (@Panel.finite) := @Panel.finite
abbrev soloPanel (z : Production) : z.Panel z.Rim where
  T := Unit
  read := {
    toFun := fun a _ => a
    invFun := fun f => f ()
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }
abbrev piPanel (z : Production) (T : Type) [Finite T] :
    z.Panel (Gems.Shape.pi (fun _ : T => z.Rim)) where
  T := T
  read := LinearEquiv.refl _ _
namespace Panel
variable {z : Production} {S : z.Shape} (p : z.Panel S)
abbrev Line := p.T → z.Song z.shard
def ear (i : p.T) : S.Hom z.Rim :=
  (LinearMap.proj i).comp p.read.toLinearMap
lemma ext {a b} (h : ∀ i, p.ear i a = p.ear i b) : a = b :=
  p.read.injective (funext h)
def record : p.Line →+ S.Label where
  toFun s i := p.read.symm (fun j => z.record (s j) i)
  map_zero' := by funext; apply p.read.injective; simp <;> rfl
  map_add' _ _ := by funext; apply p.read.injective; simp <;> rfl
@[simp] lemma record_ear (j s i) :
    p.ear j (p.record s i) = z.record (s j) i :=
  congrFun (p.read.apply_symm_apply _) j
def replay (a : S.Label) : p.Line :=
  fun j => z.replay (fun i => p.ear j (a i))
@[simp] lemma record_replay (a) : p.record (p.replay a) = a := by
  funext; apply p.ext; simp [replay]
def strut (m : z.Beam) : S.Hom S :=
  p.read.symm.toLinearMap.comp
    (LinearMap.pi fun j => (show z.Rim.Sig →ₗ[z.frame.g.𝕜] z.Rim.Sig from z.strut z.shard m).comp (p.ear j))
@[simp] lemma strut_ear (m i a) :
    p.ear i (p.strut m a) = z.strut z.shard m (p.ear i a) :=
  congrFun (p.read.apply_symm_apply _) i
abbrev Sock : z.Shape := Gems.Shape.pi fun _ : p.T => z.Satchel
local instance : AddCommMonoid p.Sock.Sig := p.Sock.add.toAddCommMonoid
local instance : Module z.frame.g.𝕜 p.Sock.Sig := p.Sock.mod
local instance : AddCommMonoid (Gems.Shape.pi fun _ : z.Pad => z.Raw z.shard).Sig :=
  (Gems.Shape.pi fun _ : z.Pad => z.Raw z.shard).add.toAddCommMonoid
abbrev pocket (j : p.T) : p.Sock.Hom z.Satchel := LinearMap.proj j
def spool (a : z.Path) : p.Sock.Hom S :=
  p.read.symm.toLinearMap.comp (LinearMap.pi fun j => (show z.Satchel.Sig →ₗ[z.frame.g.𝕜] z.Rim.Sig from z.channel a).comp (p.pocket j))
lemma spool_ear (a j u) :
    p.ear j (p.spool a u) = z.channel a (p.pocket j u) :=
  congrFun (p.read.apply_symm_apply _) j
lemma spool_ext {c d} (h : ∀ a, p.spool a c = p.spool a d) : c = d := by
  funext j
  apply z.channel_ext
  intro a
  have e := congrArg (p.ear j) (h a)
  rw [spool_ear, spool_ear] at e
  exact e
def rewind (u : z.Path → S.Sig) : p.Sock.Sig := fun j =>
  ((z.pack _).symm (fun a => p.ear j (u (.inl a))),
   (z.pack _).symm (fun a => p.ear j (u (.inr a))))
lemma spool_rewind (a u) : p.spool a (p.rewind u) = u a := by
  apply p.ext
  intro j
  rw [spool_ear]
  cases a <;> rfl
def tape : p.Sock.Sig ≃ₗ[z.frame.g.𝕜] (z.Path → S.Sig) where
  toFun v a := p.spool a v
  invFun := p.rewind
  left_inv _ := p.spool_ext (fun a => p.spool_rewind a _)
  right_inv _ := funext (fun a => p.spool_rewind a _)
  map_add' _ _ := funext fun _ => map_add _ _ _
  map_smul' _ _ := funext fun _ => map_smul _ _ _
lemma replay_spool (a) (b : p.Sock.Label) (j) :
    p.replay (fun i => p.spool a (b i)) j =
      z.album (fun i => p.pocket j (b i)) a :=
  congrArg z.replay (funext fun _ => p.spool_ear ..)
end Panel
end Production
end OAI.NumberTheory.EllipticRank.Casting
end
end
end
section
-- SPDX-License-Identifier:Apache-2.0
-- openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2
noncomputable section
namespace OAI.NumberTheory
open Filter.Eventually (of_forall)
open Fintype (ofFinite)
namespace EllipticRank.ANG
open RankCircuits DeskTheory DeskTheory.Proof Wind
open Filter
structure Studio (ι:Type)[Fintype ι] where
 K:Type
 [field:Field K]
 [num:NumberField K]
 S:Scene
 C:Config.Costs S K
 kit:Kit C
 a:Chart S ι
 D:ℝ
 D_pos:0<D
 Z:ℝ
 Z_pos:0<Z
instance cabLaunchInst0112x1:(λ{t:Sort _}(_:t)=>t) (@Studio.field):=@Studio.field
instance cabLaunchInst0112x2:(λ{t:Sort _}(_:t)=>t) (@Studio.num):=@Studio.num
variable {ι:Type}[Fintype ι]
namespace Studio
structure Kind (ι:Type)[Fintype ι] where
 m:ℕ
 [ne:NeZero m]
 l:Sector ι
 r:Sector ι
instance cabLaunchInst0112x3:(λ{t:Sort _}(_:t)=>t) (@Kind.ne):=@Kind.ne
variable (E:Studio ι)
abbrev lex:LEX.Env where
 K:=E.K
 S:=E.S
 C:=E.C
 kit:=E.kit
 D:=E.D
 D_pos:=E.D_pos
 Z:=E.Z
 Z_pos:=E.Z_pos
 Kind:=Kind ι
 Arg k:=ZMod k.m
 Pad k:=ZMod k.m×ZMod k.m
 pad k:=((sectorReady E.C E.a k.l (ZMod k.m)).prod (sectorReady E.C E.a k.r (ZMod k.m))).box
 Out k:=ZMod k.m
 residual _ x p:=x-p.1-p.2
abbrev Ω:=E.lex.Ω
end Studio
abbrev gallery{E:LEX.Env}(c:E.Chart):Station E.C c.ctx.Ω:=(Kit.rig_ready c.ctx).box
structure Typed{E:Studio ι}{A:Type}(K:Sector ι)(f:E.Ω->A):Prop where
 on_:LEX.Env.On Set.univ f
 hue: ∀ᶠ c in E.lex.charts,Hue E.a (gallery c) K (f∘c.emb)
end EllipticRank.ANG
namespace EllipticRank.Casting.Production
open RankCircuits NSA Growth
open Gate Gems Arrow
variable (P:Production)
abbrev db (w:Oracle.World):=P.script.lyr P.shard (P.reader.table w)
theorem voice{w}(hw:P.frame.Good w):P.script.Voice P.shard (P.reader.table w):=(Cast.unwrap (m:=P.cast.meets) hw).2
theorem on_rate (w x):(P.db w).rate x≤ P.frame.rate (.key (.mark x)) + (P.dial.I.M:ℝ)⁻¹:=sub_le_iff_le_add'.mp <| (abs_le.mp ((P.reader.blanket w).fresh (.key (.mark x)))).2
theorem on_chorus (w x y a b c d)(L:Lyric (P.stage.S P.shard)):P.frame.feeMap (P.script.chorus P.shard x y a b c d) L.chord w = L.ent (P.db w) (Lyric.Col.tuple x y a b c d):=P.script.chorus_ent _ (P.reader.blanket w).toInvariant L x y a b c d
theorem on_plain (w u s):
   let n:=P.script.note P.shard (.mask (some u))
   P.frame.feeMap (n.prod n) (P.script.gong P.shard s) w =
     P.script.PlainSum P.shard (P.reader.table w) u s:=
 P.script.gong_ent _ (P.reader.blanket w).toInvariant u s
end EllipticRank.Casting.Production
namespace EllipticRank.LEX
open RankCircuits
open DeskTheory DeskTheory.Proof
open RankCircuits.Flow (Test Read Ctx)
open Filter
open scoped Topology NumberField
namespace Env
variable{E:Env}
def Cylinder (n:ℕ){A:Type*}(f:Clock->A):=∀⦃κ κ' :Clock⦄,(∀i<n,κ i=κ' i)->f κ=f κ'
structure Linear (n:ℕ)(f:Clock→ℝ):Prop where
 cyl:Cylinder n f
 (add_eq (κ y):f (κ+y)=f κ+f y)
 smul_eq (r:ℝ) (κ):f (r•κ)=r*f κ
namespace Linear
variable{n:ℕ}{f g:Clock→ℝ}
lemma coord{i}(h:i<n):Linear n (· i):=⟨λ _ _ k=>k _ h,λ _ _=>rfl,λ _ _=>rfl⟩
lemma now:Linear (n+1) Clock.now:=coord (Nat.zero_lt_succ _)
lemma rest (h:Linear n f):Linear (n+1) (λ κ=>f κ.rest):=⟨λ _ _ k=>h.cyl (λ _ l=>k _ (Nat.succ_lt_succ l)),λ _ _=>h.add_eq _ _,λ _ _=>h.smul_eq ..⟩
lemma zero:Linear n (λ _=>0):=⟨λ _ _ _=>rfl,λ _ _=>(add_zero _).symm,λ _ _=>(mul_zero _).symm⟩
lemma add (h:Linear n f)(j:Linear n g):Linear n (λ κ=>f κ+g κ):={
 cyl:=λ _ _ k=>congrArg₂ _ (h.cyl k) (j.cyl k)
,add_eq _ _:=by rw [h.add_eq,j.add_eq,add_add_add_comm]
 smul_eq _ _:=by rw [h.smul_eq,j.smul_eq,mul_add] }
lemma neg (h:Linear n f):Linear n (λ κ=>-f κ):={
 cyl:=λ _ _ k=>congrArg _ (h.cyl k)
,add_eq _ _:=by rw [h.add_eq,neg_add]
 smul_eq _ _:=by rw [h.smul_eq,mul_neg] }
lemma mul (h:Linear n f)(r:ℝ):Linear n (λ κ=>f κ*r):={
 cyl:=λ _ _ k=>congrArg (· * r) (h.cyl k)
,add_eq _ _:=by rw [h.add_eq,add_mul]
 smul_eq _ _:=by rw [h.smul_eq,mul_assoc] }
lemma mul_left (h:Linear n f)(r:ℝ):Linear n (λ κ=>r*f κ):=by
 simpa only [mul_comm _ r] using h.mul r
lemma sum {ι:Type*}{s:Finset ι}{f:ι->Clock→ℝ} (h: ∀i∈s,Linear n (f i)):Linear n (λ κ=>∑ i∈s,f i κ):=by
 simpa [←Finset.sum_apply] using (Finset.sum_induction _ _ (λ _ _=>add) zero h:Linear n (∑ i∈s,f i))
end Linear
inductive Script (n:ℕ){Ω:Type}:(Clock->Exact Ω)->Prop
 | zero:Script n (λ _=>0)
 | add{X Y}:Script n X->Script n Y->Script n (λ κ=>X κ+Y κ)
 | tap{d}{A:Type}(f:Ω->A):Linear n d->Script n (λ κ=>Test.exact (d κ) f)
namespace Script
variable{n:ℕ}{Ω:Type}{X:Clock->Exact Ω}
lemma rest (h:Script n X):Script (n+1) (λ κ=>X κ.rest):=by
 induction h with
 | zero=>exact .zero
 | add _ _ i j=>exact i.add j
 | tap _ l=>exact .tap _ l.rest
lemma sum {ι:Type*}{s:Finset ι}{X:ι->Clock->Exact Ω} (h: ∀i∈s,Script n (X i)):Script n (λ κ=>∑ i∈s,X i κ):=by
 simpa [←Finset.sum_apply] using (Finset.sum_induction _ _ (λ _ _=>add) zero h:Script n (∑ i∈s,X i))
lemma fixed (X:Exact Ω){d}(l:Linear n d):Script n (λ κ=>X.dil (d κ)):=by
 induction X using Test.plain_induction with
 | zero=>exact .zero
 | exact=>exact .tap _ (l.mul _)
 | add _ _ i j=>simp only [Test.add_dil];exact i.add j
lemma cyl (h:Script n X):Cylinder n X:=by
 intro κ y l
 induction h with
 | zero=>rfl
 | add _ _ i j=>exact congrArg₂ _ i j
 | tap _ d=>simp only [d.cyl l]
lemma stitch (h:Script n X){P}(κ y):Test.Stitch (widen (J:=P) (X κ)) (X y) (widen (X (κ+y))):=by
 induction h with
 | zero=>exact .down .zero (by simp)
 | add _ _ i j=>rw [map_add,map_add];exact i.pair j
 | tap _ d=>
   rw [widen_exact,widen_exact,d.add_eq]
   exact .tap _ _ le_rfl le_rfl le_rfl
lemma smul_eq (h:Script n X)(r:ℝ) (κ):X (r•κ)=(X κ).dil r:=by
 induction h with
 | zero=>rfl
 | add _ _ i j=>simp only [Test.add_dil,i,j]
 | tap _ d=>simp only [d.smul_eq,Test.exact_dil]
end Script
lemma tapsAt_script (rs:List E.Row):Script (rs.length+2) (tapsAt rs):=by
 induction rs with
 | nil=>exact .zero
 | cons r l ih=>exact ih.rest.add (.fixed _ .now)
lemma feesAt_linear (rs:List E.Row):Linear (rs.length+2) (feesAt rs):=by
 induction rs with
 | nil=>exact .zero
 | cons r l ih=>exact ih.rest.add (Linear.now.mul _)
namespace Trace
variable (τ:E.Trace)(c:E.Chart)
abbrev n:=τ.rows.length+2
lemma w_lin:Linear τ.n τ.w:=.coord (by unfold n;omega)
lemma z_lin:Linear τ.n τ.z:=.coord (by unfold n;omega)
def origin (κ:Clock):=-(2*τ.w κ)
def prolog (κ:Clock):=c.lead (τ.w κ) (τ.z κ) + τ.frozen κ
def offset (κ:Clock):=c.tax (τ.w κ) (τ.z κ) + τ.fee κ
lemma origin_lin:Linear τ.n τ.origin:=(τ.w_lin.mul_left 2).neg
lemma prolog_lin:Script τ.n (τ.prolog c):=by
 refine Script.add (Script.sum ?_) (tapsAt_script _)
 rintro (r|a) -
 · exact .tap _ τ.w_lin.neg
 · exact .tap _ τ.z_lin
lemma offset_lin:Linear τ.n (τ.offset c):=by
 refine Linear.add (Linear.sum ?_) ((τ.w_lin.mul _).add (feesAt_linear _))
 rintro (r|a) -
 · exact τ.w_lin.mul _
 · exact (τ.z_lin.add (τ.w_lin.mul_left _)).mul _
lemma bill_eq (v T κ):τ.bill c v T κ = c.q v (τ.origin κ) (widen (τ.prolog c κ) + T)-τ.offset c κ+τ.credit v:=by
 unfold bill Chart.inc origin prolog offset
 rw [map_add,add_assoc,←sub_sub]
@[simp] lemma credit_none:τ.credit none=0:=rfl
@[simp] lemma credit_some (v):τ.credit (some v)=τ.earned v:=rfl
lemma bill_cold (T:Exact E.Ω) (κ):τ.bill c none T κ = c.q none (τ.origin κ) (τ.prolog c κ+T)-τ.offset c κ:=by
 refine (τ.bill_eq c none T κ).trans ?_
 rw [credit_none,add_zero]
 exact congrArg (λ Z:Exact E.Ω=>c.q none (τ.origin κ) (Z+T)-τ.offset c κ) (Test.widen_plain (τ.prolog c κ))
lemma bill_stitch (v){X T:Test (E.port v) E.Ω}{Y:Exact E.Ω} (h:X.Stitch Y T) (κ y):τ.bill c v T (κ+y)≤ τ.bill c v X κ+τ.bill c none Y y:=by
 rw [bill_eq,bill_eq,bill_cold,τ.origin_lin.add_eq,(τ.offset_lin c).add_eq]
 have:=c.stitch v (τ.origin κ) (τ.origin y) (((τ.prolog_lin c).stitch κ y).pair h)
 linarith only [this]
lemma bill_dil (T:Exact E.Ω){r}(hr:0≤ r) (κ):τ.bill c none (T.dil r) (r•κ)=r*τ.bill c none T κ:=by
 refine (τ.bill_cold c (T.dil r) (r•κ)).trans ?_
 refine Eq.trans ?_ (congrArg (r* ·) (τ.bill_cold c T κ).symm)
 rw [τ.origin_lin.smul_eq,(τ.offset_lin c).smul_eq,(τ.prolog_lin c).smul_eq,←Test.add_dil,c.dil _ _ hr,mul_sub]
lemma bill_mono (v){T U:Test (E.port v) E.Ω}(h:T≤ U) (κ):τ.bill c v T κ≤ τ.bill c v U κ:=by
 rw [bill_eq,bill_eq]
 exact add_le_add (sub_le_sub (c.mono _ _ (add_le_add le_rfl h)) le_rfl) le_rfl
end Trace
end Env
end EllipticRank.LEX
namespace EllipticRank.ANG
section
open RankCircuits DeskTheory Wind
open Filter
abbrev Temp (ι:Type)[Fintype ι]:=ℝ->Face ι
variable {ι:Type}[Fintype ι]
def vert (d:ℝ):Temp ι:=λ _=>d•coord none
@[simp] lemma vert_dir (d r:ℝ)(s:Slope ι):vert d r (dir s)=d:=by simp [vert]
structure Realm (E:Studio ι) where
 Holds{A:Type}:(E.Ω->A)->Temp ι->Prop
 ground{A:Type}(x:E.Ω->A):Holds x (λ d=>vert d d)
 move{A:Type}{x:E.Ω->A}{p q:Temp ι}{k:Sector ι}:Holds x p->Typed k x->(∀d s,s∈k->q d (dir s)≤ p d (dir s))->Holds x q
 down{A:Type}{x:E.Ω->A}{a b:ℝ}:Holds x (vert a)->b≤ a->Holds x (vert b)
 read{A:Type}{x:E.Ω->A}{p:Temp ι} {I:Type}[Finite I]{B:I->Type}(y: ∀i,E.Ω->B i):(∀i,Holds (y i) p)→ (∀u v,(∀i,y i u=y i v)->x u=x v)->Holds x p
 pivot{A:Type}[AddCommGroup A]{x y:E.Ω->A}{p:Temp ι}{k l:Sector ι} (f:Face ι)(ne:f ≠ 0):Typed k x->Typed l y→ (∀s∈k,f (dir s)≤ 0)->(∀s∈l,0≤ f (dir s))→ Holds (x+y) p->Holds x p
 key (a:E.lex.Key)(mem: ∀ᶠ c in E.lex.charts,LEX.Env.Spot.key a∈c)(d:ℝ→ℝ):Holds a.res (λ s=>vert (d s) s)
variable{E:Studio ι}{R:Realm E}{A B D:Type}{x:E.Ω->A}{p q:Temp ι}
def Black (x:E.Ω->A):Prop:=∀(R:Realm E)(p:Temp ι),R.Holds x p
def Agree [Sub A] (x y:E.Ω->A):Prop:=Black (x-y)
namespace Realm
abbrev Held (R:Realm E)(x:E.Ω->A)(d:ℝ):=R.Holds x (vert d)
def Has (R:Realm E)(X:Exact E.Ω):Prop:=∀r∈X,R.Held r.fn r.depth
namespace Holds
lemma move{k:Sector ι}(h:R.Holds x p)(t:Typed k x) (le: ∀d s,s∈k->q d (dir s)≤ p d (dir s)):R.Holds x q:=R.move h t le
lemma down{a b:ℝ}(h:R.Held x a)(le:b≤ a):R.Held x b:=R.down h le
lemma const (e: ∀u v,x u=x v):R.Holds x p:=R.read (B:=λ _:Empty=>Unit) (λ _ _=>()) (·.elim) λ u v _=>e u v
lemma constant (a:A):R.Holds (λ _=>a) p:=const λ _ _=>rfl
lemma zero [Zero A]:R.Holds (0:E.Ω->A) p:=constant 0
variable{y:E.Ω->B}
lemma by_eq (h:R.Holds x p)(e: ∀u v,x u=x v->y u=y v):R.Holds y p:=R.read (B:=λ _:Unit=>A) (λ _=>x) (λ _=>h) λ u v t=>e u v (t ())
lemma map (h:R.Holds x p)(f:A->B):R.Holds (λ u=>f (x u)) p:=h.by_eq λ _ _=>congrArg f
lemma by_pair{z:E.Ω->D}(h:R.Holds x p)(j:R.Holds y p) (e: ∀u v,x u=x v->y u=y v->z u=z v):R.Holds z p:=R.read (B:=λ | false=>A | true=>B) (λ | false=>x | true=>y) (λ | false=>h | true=>j) λ u v t=>e u v (t false) (t true)
lemma pair (h:R.Holds x p)(j:R.Holds y p):R.Holds (λ u=>(x u,y u)) p:=h.by_pair j λ _ _=>congrArg₂ Prod.mk
lemma neg [Neg A] (h:R.Holds x p):R.Holds (-x) p:=h.map _
lemma add [Add A]{y:E.Ω->A}(h:R.Holds x p)(j:R.Holds y p):R.Holds (x+y) p:=h.by_pair j λ _ _=>congrArg₂ (·+·)
lemma sub [Sub A]{y:E.Ω->A}(h:R.Holds x p)(j:R.Holds y p):R.Holds (x-y) p:=h.by_pair j λ _ _=>congrArg₂ (·-·)
lemma mul [Mul A]{y:E.Ω->A}(h:R.Holds x p)(j:R.Holds y p):R.Holds (x*y) p:=h.by_pair j λ _ _=>congrArg₂ (·*·)
lemma pi{I:Type}[Finite I]{V:I->Type}{z:E.Ω->∀i,V i} (h: ∀i,R.Holds (λ u=>z u i) p):R.Holds z p:=R.read _ h λ _ _=>funext
lemma sum{I:Type}[AddCommMonoid A]{s:Finset I}{z:I->E.Ω->A} (h: ∀i∈s,R.Holds (z i) p):R.Holds (∑ i∈s,z i) p:=Finset.sum_induction z (R.Holds · p) (λ _ _=>add) zero h
end Holds
variable{X Y:Exact E.Ω}
@[simp] lemma has_tap (d):R.Has (.exact d x)↔R.Held x d:=by simp [Has,Flow.Read.exact] <;> rfl
@[simp] lemma has_add:R.Has (X+Y)↔R.Has X∧R.Has Y:=by simp [Has,or_imp,forall_and]
@[simp] lemma has_zero:R.Has 0:=by simp [Has]
@[simp] lemma has_sum{I:Type}{s:Finset I}{z:I->Exact E.Ω}:R.Has (∑ i∈s,z i)↔∀i∈s,R.Has (z i):=by
 classical induction s using Finset.induction_on <;> simp [*]
end Realm
namespace Black
lemma const (e: ∀u v,x u=x v):Black x:=λ _ _=>.const e
lemma zero [Zero A]:Black (0:E.Ω->A):=const λ _ _=>rfl
lemma map (h:Black x)(f:A->B):Black (λ u=>f (x u)):=λ _ _=>(h ..).map _
lemma add [Add A]{y:E.Ω->A}(h:Black x)(j:Black y):Black (x+y):=λ _ _=>(h ..).add (j ..)
lemma sub [Sub A]{y:E.Ω->A}(h:Black x)(j:Black y):Black (x-y):=λ _ _=>(h ..).sub (j ..)
end Black
namespace Agree
variable [AddCommGroup A]{y z:E.Ω->A}
@[simp] lemma refl (x:E.Ω->A):Agree x x:=by simp [Agree,Black.zero]
lemma of_eq (h:x=y):Agree x y:=by rw [h];exact refl y
lemma symm (h:Agree x y):Agree y x:=λ _ _=>by
 simpa using (h ..).neg
lemma trans (h:Agree x y)(j:Agree y z):Agree x z:=λ _ _=>by
 simpa using (h ..).add (j ..)
instance:Trans Agree Agree (Agree (E:=E) (A:=A)):=⟨trans⟩
lemma holds (h:Agree x y)(j:R.Holds x p):R.Holds y p:=by
 simpa using j.sub (h R p)
lemma black (h:Agree x y)(j:Black x):Black y:=λ _ _=>h.holds (j ..)
lemma neg (h:Agree x y):Agree (-x) (-y):=λ _ _=>by
 simpa [sub_eq_add_neg,add_comm] using h.symm ..
lemma add{w:E.Ω->A}(h:Agree x y)(j:Agree z w):Agree (x+z) (y+w):=λ _ _=>by
 rw [add_sub_add_comm]
 exact (h ..).add (j ..)
lemma sub{w:E.Ω->A}(h:Agree x y)(j:Agree z w):Agree (x-z) (y-w):=by simpa [sub_eq_add_neg] using h.add j.neg
lemma map [AddCommGroup B]{F:Type*}[FunLike F A B][AddMonoidHomClass F A B] (h:Agree x y)(f:F):Agree (λ u=>f (x u)) (λ u=>f (y u)):=λ _ _=>(h ..).by_eq λ u v e=>by simpa using congrArg f e
lemma sum{I:Type}{s:Finset I}{x y:I->E.Ω->A} (h: ∀i∈s,Agree (x i) (y i)):Agree (∑ i∈s,x i) (∑ i∈s,y i):=λ _ _=>by
 rw [←Finset.sum_sub_distrib]
 exact .sum λ i hi=>h i hi _ _
end Agree
@[simp] lemma agree_zero [AddCommGroup A]:Agree x 0↔Black x:=by simp [Agree]
end
section
open Wind
variable {ι:Type}[Fintype ι]{E:Studio ι}
variable{A B D:Type}
open LEX.Env Filter
variable{x:E.Ω->A}{y:E.Ω->B}{k l:Sector ι}
namespace Typed
lemma mono (h:Typed k x)(le:k≤ l):Typed l x:=⟨h.on_,h.hue.mono λ _ m=>m.mono le⟩
lemma by_eq (h:Typed k x)(e: ∀u v,x u=x v->y u=y v):Typed k y:=⟨h.on_.of e,h.hue.mono λ _ m=>m.by_eq (λ _ _=>e _ _)⟩
lemma map (h:Typed k x)(f:A->B):Typed k (λ u=>f (x u)):=h.by_eq λ _ _=>congrArg f
lemma constant (a:A):Typed k (λ _:E.Ω=>a):=⟨.const _,.of_forall λ _=>.const λ _ _=>rfl⟩
lemma const (e: ∀u v,x u=x v):Typed k x:=(constant ()).by_eq λ u v _=>e u v
lemma pair (h:Typed k x)(j:Typed k y):Typed k (λ u=>(x u,y u)):=by
 refine⟨h.on_.map₂ j.on_ Prod.mk,?_⟩
 filter_upwards [h.hue,j.hue] with c h j
 exact h.by_pair j λ _ _=>congrArg₂ Prod.mk
lemma by_pair{z:E.Ω->D}(h:Typed k x)(j:Typed k y) (e: ∀u v,x u=x v->y u=y v->z u=z v):Typed k z:=(h.pair j).by_eq λ _ _ g=>e _ _ (congrArg Prod.fst g) (congrArg Prod.snd g)
lemma zero [Zero A]:Typed k (0:E.Ω->A):=constant 0
lemma neg [Neg A] (h:Typed k x):Typed k (-x):=h.map _
lemma add [Add A]{y:E.Ω->A}(h:Typed k x)(j:Typed k y):Typed k (x+y):=h.by_pair j λ _ _=>congrArg₂ (·+·)
lemma sub [Sub A]{y:E.Ω->A}(h:Typed k x)(j:Typed k y):Typed k (x-y):=h.by_pair j λ _ _=>congrArg₂ (·-·)
lemma mul [Mul A]{y:E.Ω->A}(h:Typed k x)(j:Typed k y):Typed k (x*y):=h.by_pair j λ _ _=>congrArg₂ (·*·)
lemma sum{I:Type}[AddCommMonoid A]{s:Finset I}{x:I->E.Ω->A} (h: ∀i∈s,Typed k (x i)):Typed k (∑ i∈s,x i):=Finset.sum_induction _ _ (λ _ _=>add) zero h
lemma tuple{I:Type}[Finite I]{V:I->Type}(x: ∀i,E.Ω->V i) (h: ∀i,Typed k (x i)):Typed k (λ u i=>x i u):=by
 refine⟨On.pi (λ i=>(h i).on_),?_⟩
 filter_upwards [eventually_all.mpr (λ i=>(h i).hue)] with c g
 exact Hue.pi g
lemma pi{I:Type}[Finite I]{V:I->Type}{x:E.Ω->∀i,V i} (h: ∀i,Typed k (λ u=>x u i)):Typed k x:=tuple (λ i u=>x u i) h
end Typed
section Transfer
variable{F:LEX.Env}{c d:F.Chart}
private lemma hue_union [DecidableEq F.Spot] (a:Wind.Chart F.S ι) {x:F.Ω->A}(g:Disjoint c d)(m:Uses c x):Hue a (gallery (c∪d)) k (x∘ LEX.Env.Chart.emb (c∪d))↔Hue a (gallery c) k (x∘c.emb):=by
 have e:(x∘ LEX.Env.Chart.emb (c∪d))∘(LEX.Env.Chart.join g).send = (x∘c.emb)∘Prod.fst:=by
   rw [←LEX.Env.Chart.join_fst g]
   exact funext λ z=>(m.emb _).symm
 apply ((hue_rename a (c.ctx.prod d.ctx) (LEX.Env.Chart.ctx (c∪d)) (LEX.Env.Chart.join g) (x∘ LEX.Env.Chart.emb (c∪d))).symm).trans
 rw [e]
 exact (hue_prod a c.ctx d.ctx ((x∘c.emb)∘Prod.fst)).trans (hue_fst a (gallery c) (gallery d) (x∘c.emb))
lemma hue_superset (a:Wind.Chart F.S ι) {x:F.Ω->A}(m:Uses c x)(s:c ⊆ d):Hue a (gallery d) k (x∘d.emb)↔Hue a (gallery c) k (x∘c.emb):=by
 classical
 rw [←Finset.union_sdiff_of_subset s]
 exact hue_union a Finset.disjoint_sdiff m
end Transfer
lemma Typed.every{c:E.lex.Chart}(h:Typed k x)(m:Uses c x):Hue E.a (gallery c) k (x∘c.emb):=by
 classical
 obtain⟨d,m',j⟩:=(h.on_.charts.and h.hue).exists
 exact (hue_superset _ m (Finset.subset_union_left (s₂:=d))).mp ((hue_superset _ m' Finset.subset_union_right).mpr j)
lemma hue_spot{F:LEX.Env}{c:F.Chart}{p:F.Spot} (a:Wind.Chart F.S ι)(m:p∈c)(f:p.Sym->A):Hue a (gallery c) k ((f∘p.sym)∘c.emb)↔Hue a p.st k f:=by
 rw [show (f∘p.sym)∘c.emb=f∘c.ctx.sym ⟨p,m⟩ from
   funext λ z=>congrArg f (LEX.Env.Chart.emb_at m z)]
 exact hue_sym a c.ctx ⟨p,m⟩ f
lemma Typed.spot{p:E.lex.Spot}(g: ∀ᶠ c in E.lex.charts,p∈c) {f:p.Sym->A}(h:Hue E.a p.st k f):Typed k (f∘p.sym):=by
 refine⟨On.iff_canvas.mpr ?_,g.mono (λ _ m=>(hue_spot _ m f).mpr h)⟩
 rw [canvas_univ]
 exact g.mono λ _ m=>(Uses.spot m).map f
end
end EllipticRank.ANG
namespace EllipticRank.Gate
open RankCircuits DeskTheory
open ANG Housing
namespace Theater
variable (t:Theater)
abbrev spaceAt{D Z:ℝ}(h:0<D)(k:0<Z):Studio (Axis t.d) where
 K:=t.K
 S:=t.scene
 C:=t.C
 kit:=t.kit
 a:=t.frame
 D:=D
 D_pos:=h
 Z:=Z
 Z_pos:=k
variable (r:Shard)
abbrev space:=t.spaceAt t.n_pos (t.Z_pos r)
abbrev Ω:=(t.space r).Ω
abbrev lab:=(t.space r).lex
theorem DZ:(t.space r).D/(t.space r).Z=(t.E r)⁻¹:=by
 change (t.n:ℝ)/ (t.E r*t.n)=_
 field_simp [t.n_pos.ne']
end Theater
end EllipticRank.Gate
namespace EllipticRank.LEX
open RankCircuits
open DeskTheory DeskTheory.Proof
open RankCircuits.Flow (Test Read Ctx)
open Filter
open scoped Topology NumberField
namespace Env
variable{E:Env}
namespace Trace
variable {τ:E.Trace}{c d:E.Chart}{v:E.Mode}{T:Test (E.port v) E.Ω} {a:ℝ}
structure Holds (τ:E.Trace)(c:E.Chart):Prop where
 sound:c.Sound
 rows: ∀r∈τ.rows,Scoped c r.taps
lemma Holds.frozen (h:τ.Holds c) (κ):Scoped c (τ.frozen κ):=by
 have g:=h.rows
 unfold Trace.frozen
 revert g
 induction τ.rows generalizing κ with
 | nil=>intro;exact .zero
 | cons r l ih=>
   intro g
   exact (ih _ (λ _ m=>g _ (List.mem_cons_of_mem _ m))).add (Scoped.dil_iff.mpr (g _ List.mem_cons_self))
lemma Supported.canvas (h:τ.Supported){s:Set E.Root}(l: ↑τ.roots ⊆ s):∀ᶠ c in Env.canvas s,τ.Holds c:=by
 filter_upwards [eventually_canvas,(τ.rows.finite_toSet.eventually_all).mpr (λ _ m=>((h _ m).mono l).canvas)]
   with c hc rows using ⟨hc.1,rows⟩
lemma Supported.charts (h:τ.Supported):∀ᶠ c in E.charts,τ.Holds c:=by
 simpa using h.canvas (Set.subset_univ _)
lemma Holds.bill_stable (h:τ.Holds c)(t:Scoped c T):∀ᶠ d in E.charts,τ.bill d v T =ᶠ[τ.far] τ.bill c v T:=by
 filter_upwards [h.sound.charts,eventually_sound] with d sub g
 filter_upwards [τ.far_pos] with κ pos
 unfold bill
 rw [Chart.inc_sub sub h.sound g pos.1 pos.2 v ((Scoped.widen_iff.mpr (h.frozen κ)).add t)]
lemma Holds.limit_iff (h:τ.Holds c)(t:Scoped c T):τ.Limit v T a↔Tendsto (τ.bill c v T) τ.far (𝓝 a):=by
 constructor
 · intro g
   obtain⟨_,s,l⟩:=((h.bill_stable t).and g).exists
   exact l.congr' s
 · exact λ g=>(h.bill_stable t).mono λ _ s=>g.congr' s.symm
lemma Limit.unique (h:τ.Limit v T a){b}(g:τ.Limit v T b):a=b:=by
 obtain⟨_,l,r⟩:=(Eventually.and h g).exists
 exact tendsto_nhds_unique l r
lemma Limit.q_eq (h:τ.Limit v T a):τ.q v T=a:=h.unique (Classical.epsilon_spec ⟨a,h⟩) |>.symm
private lemma converge {ι:Type*}{l:Filter ι}[l.NeBot]{f:ι→ℝ}{b} (low: ∀ᶠ i in l,b≤ f i) (up: ∀i a,f i<a->∀ᶠ j in l,f j<a):Tendsto f l (𝓝 (⨅ i,f i))∧∀i,(⨅ j,f j)≤ f i:=by
 have:Nonempty ι:=l.nonempty_of_neBot
 have bd:BddBelow (Set.range f):=by
   refine⟨b,?_⟩
   rintro _ ⟨i,rfl⟩
   by_contra! h
   obtain⟨_,t,g⟩:=(low.and (up i b h)).exists
   exact not_lt_of_ge t g
 refine⟨tendsto_order.2 ⟨?_,?_⟩,ciInf_le bd⟩
 · exact λ _ h=>.of_forall λ i=>h.trans_le (ciInf_le bd i)
 · intro a h
   obtain⟨i,t⟩:=exists_lt_of_ciInf_lt h
   exact up i a t
namespace Valid
lemma converge_bill (V:τ.Valid v T)(h:τ.Holds c)(t:Scoped c T):Tendsto (τ.bill c v T) τ.far (𝓝 (τ.q v T))∧ ∀κ,τ.q v T≤ τ.bill c v T κ:=by
 let b:=τ.bill c none (T.solid.dil (-1)) 0
 have low: ∀ᶠ κ in τ.far,-1-b≤ τ.bill c v T κ:=by
   have g:=(h.limit_iff (Scoped.stamp_iff.mpr t)).mp V.base
   filter_upwards [g.eventually (le_mem_nhds (show (-1:ℝ)<0 by norm_num))]
     with κ l
   have s:=τ.bill_stitch c v (T.stitch_dil 1 (-1)) κ 0
   rw [add_zero,add_neg_cancel,Test.dil_zero,Test.dil_one] at s
   exact sub_le_iff_le_add.mpr (le_trans l s)
 have up y a (lt:τ.bill c v T y<a):∀ᶠ κ in τ.far,τ.bill c v T κ<a:=by
   have g:=(h.limit_iff (Scoped.stamp_iff.mpr (Scoped.solid_iff.mpr t))).mp V.solid
   filter_upwards [(g.comp (τ.far_sub y)).eventually (gt_mem_nhds (sub_pos.mpr lt))]
     with κ j
   have s:=τ.bill_stitch c v (T.stitch_dil 1 0) y (κ-y)
   rw [add_sub_cancel,add_zero,Test.dil_zero,Test.dil_one] at s
   exact s.trans_lt (by rw [add_comm];exact (lt_sub_iff_add_lt.mp j))
 obtain⟨l,d⟩:=converge low up
 rw [((h.limit_iff t).mpr l).q_eq]
 exact⟨l,d⟩
lemma limit (V:τ.Valid v T):τ.Limit v T (τ.q v T):=(V.supported.charts.and V.based.charts).mono λ _ g=>(V.converge_bill g.1 g.2).1
lemma tendsto (V:τ.Valid v T)(h:τ.Holds c)(t:Scoped c T):Tendsto (τ.bill c v T) τ.far (𝓝 (τ.q v T)):=(V.converge_bill h t).1
lemma le_bill (V:τ.Valid v T)(h:τ.Holds c)(t:Scoped c T) (κ):τ.q v T≤ τ.bill c v T κ:=(V.converge_bill h t).2 κ
lemma retime (V:τ.Valid v T) (f):τ.Valid v (T.retime f) where
 supported:=V.supported
 based:=Based.retime_iff.mpr V.based
 base:=by simpa using V.base
 solid:=by simpa using V.solid
lemma dil (V:τ.Valid v T) (r):τ.Valid v (T.dil r):=V.retime _
lemma shift (V:τ.Valid v T) (r):τ.Valid v (T.shift r):=V.retime _
lemma stamp (V:τ.Valid v T) (r):τ.Valid v (T.stamp r):=V.retime _
lemma at_zero (V:τ.Valid v T):τ.q v (T.stamp 0)=0:=V.base.q_eq
lemma scale{X:Exact E.Ω}(V:τ.Valid none X){r:ℝ}(h:0≤ r):τ.p (X.dil r)=r*τ.p X:=by
 rcases h.eq_or_lt with e | h
 · rw [←e,Test.dil_zero,zero_mul]
   exact V.at_zero
 obtain⟨c,l,m⟩:=(Eventually.and V.limit (V.dil r).limit).exists
 refine tendsto_nhds_unique (m.comp (τ.far_smul h)) ?_
 exact (l.const_mul r).congr λ _=>(τ.bill_dil _ _ h.le _).symm
end Valid
namespace Good
variable{X:Exact E.Ω}
lemma valid (g:τ.Good X) (v):τ.Valid v (widen X) where
 supported:=g.supported
 based:=Based.widen_iff.mpr g.based
 base:=by simpa using g.base v
 solid:=by
   rw [Test.widen_solid]
   have k:=g.base none
   erw [Test.widen_plain] at k
   exact k
lemma cold (g:τ.Good X):τ.Valid none X:=by
 have k:=g.valid none
 erw [Test.widen_plain] at k
 exact k
lemma retime (g:τ.Good X) (f):τ.Good (X.retime f) where
 supported:=g.supported
 based:=Based.retime_iff.mpr g.based
 base v:=by simpa using g.base v
lemma dil (g:τ.Good X) (r):τ.Good (X.dil r):=g.retime _
lemma shift (g:τ.Good X) (r):τ.Good (X.shift r):=g.retime _
lemma stamp (g:τ.Good X) (r):τ.Good (X.stamp r):=g.retime _
lemma at_zero (g:τ.Good X) (v):τ.q v (widen (X.stamp 0))=0:=by simpa only [Test.widen_retime,Test.stamp] using (g.base v).q_eq
lemma scale (g:τ.Good X){r}(h:0≤ r):τ.p (X.dil r)=r*τ.p X:=g.cold.scale h
end Good
end Trace
end Env
end EllipticRank.LEX
namespace EllipticRank.ANG
section
open Wind
variable {ι:Type}[Fintype ι]{E:Studio ι}
variable{A B D:Type}
open RankCircuits DeskTheory DeskTheory.Proof
open RankCircuits.Flow (Test Read)
open LEX.Env Filter
namespace Sound
def LocalHas{c:E.lex.Chart}(b:Booth E.C c.ctx.Ω)(u:Config E.S E.K c.ctx.Ω) (s:ℝ)(X:Exact E.Ω):Prop:=∀r∈X,ANG.Knows b u E.a (r.fn∘c.emb) ((E.D*(r.depth-s))•coord none)
variable{Y:Exact E.Ω}
def shift (E:Studio ι)(s:ℝ)(p:Temp ι):Face ι:=E.D•(p s-vert s s)
lemma shift_vert (s d):shift E s (vert d)=(E.D*(d-s))•coord none:=by
 rw [shift,vert,vert,mul_smul,sub_smul d s (coord (ι:=ι) none)]
def Holds (Y:Exact E.Ω)(x:E.Ω->A)(p:Temp ι):Prop:=∀ᶠ c in E.lex.charts,∀w:ℝ,∀ᶠ z:ℝ in atTop,∀b:Booth E.C c.ctx.Ω,b.x=gallery c->∀u,LocalHas b u (-(2*w)) (c.lead w z+Y)→ ANG.Knows b u E.a (x∘c.emb) (shift E (-(2*w)) p)
lemma move{x:E.Ω->A}{p q:Temp ι}{k:Sector ι} (h:Holds Y x p)(t:Typed k x)(le: ∀d s,s∈k->q d (dir s)≤ p d (dir s)):Holds Y x q:=by
 filter_upwards [h,t.hue] with c h e w
 filter_upwards [h w] with z h b he u g
 rw [←he] at e
 apply (h b he u g).move e
 intro s m
 simp only [shift,smul_apply,sub_apply,smul_eq_mul]
 exact mul_le_mul_of_nonneg_left (sub_le_sub_right (le _ s m) _) E.D_pos.le
lemma read{x:E.Ω->A}{p:Temp ι} {I:Type}[Finite I]{B:I->Type}(y: ∀i,E.Ω->B i) (h: ∀i,Holds Y (y i) p) (r: ∀u v,(∀i,y i u=y i v)->x u=x v):Holds Y x p:=by
 filter_upwards [eventually_all.mpr h] with c h w
 filter_upwards [eventually_all.mpr (λ i=>h i w)] with z h b he u g
 let:=ofFinite I
 have f:=Offer.sum Finset.univ (λ i=>ANG.tap E.a (y i∘c.emb) (shift E (-(2*w)) p)) (λ _=>0) (λ i _=>h i b he u g)
 rw [Finset.sum_const_zero] at f
 exact f.fetch λ p q j=>r _ _ λ i=>
   show (y i∘c.emb) p=(y i∘c.emb) q from
   Config.holds_sum (Finset.mem_univ i) Config.holds_record j
lemma key (a:E.lex.Key) (mem: ∀ᶠ c in E.lex.charts,Spot.key a∈c)(d:ℝ→ℝ):Holds Y a.res (λ s=>vert (d s) s):=by
 filter_upwards [mem] with c mem w
 filter_upwards [eventually_ge_atTop (d (-(2*w)))] with z le b he u g
 change ANG.Knows _ _ _ _ (shift E (-(2*w)) (vert (d (-(2*w)))))
 rw [shift_vert]
 exact (g (.exact z a.res) (by
   simp only [Test.mem_add,LEX.Env.Chart.lead,Test.mem_sum]
   exact .inl ⟨_,mem,by simp [Spot.lead]⟩)).down (mul_le_mul_of_nonneg_left (sub_le_sub_right le _) E.D_pos.le)
def realm (Y:Exact E.Ω):Realm E where
 Holds:=Holds Y
 move:=move
 read:=read
 key:=key
 ground _:=by
   refine .of_forall λ c w=>.of_forall λ z b _ u _=>?_
   rw [shift,sub_self,smul_zero]
   exact Offer.base
 down h le:=by
   filter_upwards [h] with c h w
   filter_upwards [h w] with z h b he u g
   have j:=h b he u g
   rw [shift_vert] at j ⊢
   exact j.down (mul_le_mul_of_nonneg_left (sub_le_sub_right le _) E.D_pos.le)
 pivot f ne tx ty low high h:=by
   filter_upwards [h,tx.hue,ty.hue] with c h m n w
   filter_upwards [h w] with z h b he u g
   rw [←he] at m n
   exact Offer.pivot m n f ne low high (h b he u g)
lemma has (Y:Exact E.Ω):(realm Y).Has Y:=by
 intro r m
 change Holds ..
 refine .of_forall λ c w=>.of_forall λ z b _ u g=>?_
 rw [shift_vert]
 exact g r (Test.mem_add.mpr (.inr m))
lemma valid{X:Exact E.Ω}(h:(realm Y).Has X):∀ᶠ c in E.lex.charts,∀w:ℝ,∀ᶠ z:ℝ in atTop,∀b:Booth E.C c.ctx.Ω,b.x=gallery c->∀u,LocalHas b u (-(2*w)) (c.lead w z+Y)->LocalHas b u (-(2*w)) X:=by
 classical
 have:Finite {r // r∈X}:=by
   change Finite {r // r∈X.reads}
   simpa using (inferInstance:Finite {r // r∈X.reads.toFinset})
 have h' : ∀r: {r // r∈X},Holds Y r.val.fn (vert r.val.depth):=λ r=>h r.val r.property
 filter_upwards [eventually_all.mpr h'] with c h' w
 filter_upwards [eventually_all.mpr (λ i=>h' i w)] with z j b he u g r m
 simpa only [shift_vert] using j ⟨r,m⟩ b he u g
lemma localHas_raw{c:E.lex.Chart}(b:Booth E.C c.ctx.Ω) (u:Config E.S E.K c.ctx.Ω)(s:ℝ)(X:Exact E.Ω):LocalHas b u s X↔∀r∈(X.dil E.D).pull c.emb,ANG.Knows b u E.a r.fn ((r.depth-E.D*s)•coord none):=by
 simp [LocalHas,Test.dil,Read.pull,Read.retime,mul_sub]
lemma compare{c:E.lex.Chart}(s:ℝ)(v:E.lex.Mode)(X Y:Exact E.Ω) (h: ∀b:Booth E.C c.ctx.Ω,b.x=gallery c->∀u,LocalHas b u s Y->LocalHas b u s X)(T:Test (E.lex.port v) E.Ω):c.q v s (widen (Y+X) + T)≤ c.q v s (widen Y+T):=by
 apply div_le_div_of_nonneg_right _ E.Z_pos.le
 rw [Test.add_dil,Test.widen_dil,Test.add_dil Y,Test.add_pull,Test.widen_pull,Test.add_pull,Test.add_dil,Test.widen_dil,Test.add_pull,Test.widen_pull]
 exact vertical c.ctx E.a (E.D*s) v _ _ (λ b he u=>(localHas_raw b u s X).mp∘h b he u∘(localHas_raw b u s Y).mpr) _
private lemma fast_pair{P:ℝ→ℝ->Prop}(h: ∀w,∀ᶠ z in atTop,P w z)(n:ℕ):∀ᶠ κ in fast (n+2),P (κ n) (κ (n+1)):=by
 induction n with
 | zero=>
   rw [fast,eventually_bind]
   refine .of_forall λ w=>?_
   rw [eventually_map,fast,eventually_bind]
   filter_upwards [h w] with z hz
   rw [eventually_map]
   exact .of_forall λ _=>hz
 | succ n ih=>
   rw [show n.succ+2=(n+2)+1 by rfl,fast,eventually_bind]
   exact .of_forall λ _=>eventually_map.mpr ih
private lemma reorder{F:LEX.Env}{τ:F.Trace}{X Y:Exact F.Ω} (c:F.Chart)(κ:Clock)(v:F.Mode) (h: ∀T,c.q v (-(2*τ.w κ)) (widen (c.lead (τ.w κ) (τ.z κ) + Y+X) + T) ≤ c.q v (-(2*τ.w κ)) (widen (c.lead (τ.w κ) (τ.z κ) + Y) + T)) (T):τ.bill c v (widen (Y+X) + T) κ≤ τ.bill c v (widen Y+T) κ:=by
 unfold Trace.bill LEX.Env.Chart.inc
 apply add_le_add_left
 apply sub_le_sub_right
 apply sub_le_sub_right
 have swap (z:Test (F.port v) F.Ω):widen (τ.frozen κ) + (z+T)=z+(widen (τ.frozen κ) + T):=add_left_comm ..
 rw [swap (widen (Y+X)),swap (widen Y),←add_assoc _ (widen (Y+X)),←add_assoc _ (widen Y),←map_add,←map_add,←add_assoc _ Y X]
 exact h _
end Sound
open Sound
theorem may {τ:E.lex.Trace}{X Y:Exact E.Ω} (h: ∀R:Realm E,R.Has Y->R.Has X):τ.May X Y:=by
 intro v δ d
 filter_upwards [valid (Y:=Y) (X:=X) (h _ (Sound.has Y))] with c j
 have k: ∀ᶠ κ in τ.far,∀b:Booth E.C c.ctx.Ω,b.x=gallery c->∀u,LocalHas b u (-(2*τ.w κ)) (c.lead (τ.w κ) (τ.z κ) + Y)→ LocalHas b u (-(2*τ.w κ)) X:=fast_pair (P:=λ w z=>∀b:Booth E.C c.ctx.Ω,b.x=gallery c->∀u,LocalHas b u (-(2*w)) (c.lead w z+Y)->LocalHas b u (-(2*w)) X) j τ.rows.length
 filter_upwards [k] with κ hk T
 apply le_trans _ (le_add_of_nonneg_right d.le)
 exact reorder c κ v (Sound.compare (c:=c) (-(2*τ.w κ)) v X (c.lead (τ.w κ) (τ.z κ) + Y) hk) T
end
section
open Wind
variable {ι:Type}[Fintype ι]{E:Studio ι}
variable{A B D:Type}
def Half [Zero A] (f:Face ι)(x:E.Ω->A):Prop:=x=0 ∨ ∃k,Typed k x∧k.carrier ⊆ side f
variable [AddCommGroup A][AddCommGroup B] {x y z:E.Ω->A}{f:Face ι} {b:Realm E}{p:Temp ι}
namespace Half
lemma add (h:Half f x)(j:Half f y):Half f (x+y):=by
 rcases h with rfl|⟨k,h,m⟩
 · simpa
 rcases j with rfl|⟨l,j,n⟩
 · rw [add_zero];exact .inr ⟨_,h,m⟩
 exact .inr ⟨hull k l,(h.mono (hull_left ..)).add (j.mono (hull_right ..)),hull_side m n⟩
lemma neg (h:Half f x):Half f (-x):=by
 rcases h with rfl|⟨k,h,m⟩
 · exact .inl (neg_zero)
 exact .inr ⟨_,h.neg,m⟩
lemma map (h:Half f x)(g:A→+ B):Half f (λ u=>g (x u)):=by
 rcases h with rfl|⟨k,h,m⟩
 · exact .inl (funext λ _=>map_zero g)
 exact .inr ⟨_,h.map g,m⟩
end Half
def Piece (f:Face ι)(x y:E.Ω->A):Prop:=Half f y∧∃z,Half (-f) z∧(f=0->z=0)∧Agree x (y+z)
namespace Piece
lemma low (h:Half f x):Piece f x x:=⟨h,0,.inl rfl,λ _=>rfl,by simp⟩
lemma high (h:Half (-f) x)(ne:f ≠ 0):Piece f x 0:=⟨.inl rfl,x,h,λ e=>(ne e).elim,by simp⟩
lemma add{w:E.Ω->A}(h:Piece f x y)(j:Piece f z w):Piece f (x+z) (y+w):=by
 obtain⟨hy,u,hu,du,au⟩:=h
 obtain⟨hw,v,hv,dv,av⟩:=j
 exact⟨hy.add hw,u+v,hu.add hv,λ e=>by rw [du e,dv e,add_zero],(au.add av).trans (.of_eq (add_add_add_comm ..))⟩
lemma neg (h:Piece f x y):Piece f (-x) (-y):=by
 obtain⟨hy,u,hu,du,au⟩:=h
 exact⟨hy.neg,-u,hu.neg,λ e=>by rw [du e,neg_zero],au.neg.trans (.of_eq (neg_add ..))⟩
lemma map (h:Piece f x y)(g:A→+ B):Piece f (λ u=>g (x u)) (λ u=>g (y u)):=by
 obtain⟨hy,u,hu,du,au⟩:=h
 exact⟨hy.map g,_,hu.map g,λ e=>by rw [du e];exact funext λ _=>map_zero g,(au.map g).trans (.of_eq (funext λ _=>map_add g _ _))⟩
lemma holds (h:Piece f x y)(j:b.Holds x p):b.Holds y p:=by
 obtain⟨hy,z,hz,t,a⟩:=h
 have m:=a.holds j
 by_cases e:f=0
 · simpa [t e] using m
 rcases hy with rfl|⟨k,hy,hk⟩
 · exact .zero
 rcases hz with rfl|⟨l,hz,hl⟩
 · simpa using m
 exact b.pivot f e hy hz (λ _ s=>hk s) (λ _ s=>by simpa [side] using hl s) m
end Piece
def Path:List (Face ι)->(E.Ω->A)->(E.Ω->A)->Prop
 | [],x,y=>Agree x y
 | f::t,x,y=>∃z,Piece f x z∧Path t z y
namespace Path
variable{t:List (Face ι)}
lemma holds (h:Path t x y)(j:b.Holds x p):b.Holds y p:=by
 induction t generalizing x with
 | nil=>exact Agree.holds h j
 | cons _ _ ih=>
   obtain⟨_,a,h⟩:=h
   exact ih h (a.holds j)
lemma add{w:E.Ω->A}(h:Path t x y)(j:Path t z w):Path t (x+z) (y+w):=by
 induction t generalizing x z with
 | nil=>exact Agree.add h j
 | cons _ _ ih=>
   obtain⟨_,a,h⟩:=h
   obtain⟨_,b,j⟩:=j
   exact⟨_,a.add b,ih h j⟩
lemma neg (h:Path t x y):Path t (-x) (-y):=by
 induction t generalizing x with
 | nil=>exact Agree.neg h
 | cons _ _ ih=>
   obtain⟨_,a,h⟩:=h
   exact⟨_,a.neg,ih h⟩
lemma agree{w:E.Ω->A}(h:Path t x y)(j:Path t z w)(e:Agree x z):Agree y w:=by
 intro b p
 have n:=e b p
 rw [sub_eq_add_neg] at n ⊢
 exact (h.add j.neg).holds n
lemma map (h:Path t x y)(g:A→+ B):Path t (λ u=>g (x u)) (λ u=>g (y u)):=by
 induction t generalizing x with
 | nil=>exact Agree.map h g
 | cons _ _ ih=>
   obtain⟨_,a,h⟩:=h
   exact⟨_,a.map g,ih h⟩
lemma low (h: ∀f∈t,Half f x):Path t x x:=by
 induction t with
 | nil=>exact Agree.refl x
 | cons f _ ih=>
   exact⟨x,.low (h f List.mem_cons_self),ih λ _ m=>h _ (List.mem_cons_of_mem _ m)⟩
end Path
end
section
open Wind
variable {ι:Type}[Fintype ι]{E:Studio ι}
variable{m:ℕ}[NeZero m]
def Colorful{A:Type}(x:E.Ω->A):Prop:=∃k,Typed k x
namespace Split
variable{k:Sector ι}{f:Face ι}(s:Split k f)
abbrev kind (m:ℕ) [NeZero m]:Studio.Kind ι:={ m:=m,l:=s.l,r:=s.r }
def pad (x:E.Ω->ZMod m):E.Ω->ZMod m×ZMod m:=E.lex.split (s.kind m) x
def L (x:E.Ω->ZMod m):E.Ω->ZMod m:=Prod.fst∘s.pad x
def R (x:E.Ω->ZMod m):E.Ω->ZMod m:=Prod.snd∘s.pad x
end Split
def trim:List (Face ι)->Sector ι->(E.Ω->ZMod m)->(E.Ω->ZMod m)
 | [],_,x=>x
 | f::t,k,x=>match slice k f with
   | .all ..=>trim t k x
   | .none ..=>0
   | .split s=>trim t s.l (s.L x)
def origin{A:Type}(x:E.Ω->A):Sector ι:=Classical.epsilon (Typed · x)
def proj (k:Sector ι)(x:E.Ω->ZMod m):E.Ω->ZMod m:=trim k.faces.toList (origin x) x
end
end EllipticRank.ANG
namespace EllipticRank.LEX
open RankCircuits
open DeskTheory DeskTheory.Proof
open RankCircuits.Flow (Test Read Ctx)
open Filter
open scoped Topology NumberField
namespace Env
variable{E:Env}
namespace Trace
def Bid (τ:E.Trace)(v:E.Mode)(T:Test (E.port v) E.Ω)(x:ℝ):Prop:=∀b,x<b->∀ᶠ c in E.charts,∀ᶠ κ in τ.far,τ.bill c v T κ≤ b
variable {τ:E.Trace}{v:E.Mode}{X Y Z T U:Test (E.port v) E.Ω}{x y:ℝ} {A B C:Exact E.Ω}
lemma split_add{z:ℝ}(h:x+y<z): ∃a b,x<a∧y<b∧a+b≤ z:=by
 obtain⟨a,x,lt⟩:=exists_between (lt_sub_iff_add_lt.mpr h)
 exact⟨a,z-a,x,by linarith only [lt],by linarith only⟩
lemma Valid.bid (V:τ.Valid v T):τ.Bid v T (τ.q v T):=λ _ l=>Eventually.mono V.limit λ _ h=>h.eventually (ge_mem_nhds l)
lemma Good.bid (g:τ.Good A):τ.Bid none A (τ.p A):=g.cold.bid
lemma Good.bidW (g:τ.Good A) (v):τ.Bid v (widen A) (τ.q v (widen A)):=(g.valid v).bid
namespace Bid
lemma mono (h:τ.Bid v T x)(l:x≤ y):τ.Bid v T y:=λ _ b=>h _ (l.trans_lt b)
lemma bound (h:τ.Bid v T x)(V:τ.Valid v T):τ.q v T≤ x:=by
 refine le_of_forall_gt_imp_ge_of_dense λ b l=>?_
 obtain⟨_,i,j⟩:=((h b l).and V.limit).exists
 exact le_of_tendsto j i
lemma cold (h:τ.Bid none A x)(g:τ.Good A):τ.p A≤ x:=h.bound g.cold
lemma down (h:τ.Bid v T x)(l:U≤ T):τ.Bid v U x:=λ _ b=>(h _ b).mono λ _ j=>j.mono λ _ k=>(τ.bill_mono _ _ l _).trans k
lemma stitch (h:τ.Bid v X x)(k:τ.Bid none A y)(s:X.Stitch A T):τ.Bid v T (x+y):=by
 intro _ l
 obtain⟨a,b,i,j,t⟩:=split_add l
 filter_upwards [h a i,k b j] with c g p
 let half (κ:Clock):=(2:ℝ)⁻¹•κ
 have z:Tendsto half τ.far τ.far:=τ.far_smul (by positivity)
 filter_upwards [z.eventually g,z.eventually p] with κ r m
 rw [show κ=half κ+half κ by simp [half,←add_smul];norm_num]
 exact (τ.bill_stitch _ _ s _ _).trans ((add_le_add r m).trans t)
lemma discount (h:τ.Bid v X x)(k:τ.Discount v Y X y):τ.Bid v Y (x+y):=by
 intro _ l
 obtain⟨a,b,i,j,t⟩:=split_add l
 filter_upwards [h a i,k b j] with c g p
 filter_upwards [g,p] with κ r m
 specialize m 0
 rw [add_zero,add_zero] at m
 exact m.trans ((add_le_add r le_rfl).trans t)
end Bid
namespace Discount
lemma mono (h:τ.Discount v X Y x)(l:x≤ y):τ.Discount v X Y y:=λ _ b=>h _ (l.trans_lt b)
lemma le (l:X≤ Y):τ.Discount v X Y 0:=λ _ b=>.of_forall λ _=>.of_forall λ _ _=>(τ.bill_mono _ _ (add_le_add l le_rfl) _).trans (le_add_of_nonneg_right b.le)
lemma trans (h:τ.Discount v X Y x)(k:τ.Discount v Y Z y):τ.Discount v X Z (x+y):=by
 intro _ l
 obtain⟨a,b,i,j,t⟩:=split_add l
 filter_upwards [h a i,k b j] with c g p
 filter_upwards [g,p] with κ r m
 intro T
 linarith only [t,r T,m T]
lemma down (h:τ.Discount v X Y x)(l:Z≤ X):τ.Discount v Z Y x:=by
 simpa using! (le l).trans h
lemma up (h:τ.Discount v X Y x)(l:Y≤ Z):τ.Discount v X Z x:=by
 simpa using! h.trans (le l)
lemma right (h:τ.Discount v X Y x) (Z):τ.Discount v (X+Z) (Y+Z) x:=λ _ b=>(h _ b).mono λ _ j=>j.mono λ _ k T=>by rw [add_assoc,add_assoc];exact k _
lemma left (h:τ.Discount v X Y x) (Z):τ.Discount v (Z+X) (Z+Y) x:=by
 rw [add_comm Z X,add_comm Z Y]
 exact h.right _
lemma append (h:τ.Discount v X Y x)(l:Y≤ T):τ.Discount v (T+X) T x:=(h.left _).up (Test.add_le.mpr ⟨le_rfl,l⟩)
lemma add (h:τ.Discount v X Z x)(k:τ.Discount v Y Z y):τ.Discount v (X+Y) Z (x+y):=(h.right _).trans (k.append le_rfl)
lemma sum {ι:Type*}{s:Finset ι}{X:ι->Test (E.port v) E.Ω}{x:ι→ℝ} (h: ∀i∈s,τ.Discount v (X i) Z (x i)):τ.Discount v (∑ i∈s,X i) Z (∑ i∈s,x i):=by
 classical
 induction s using Finset.induction_on with
 | empty=>rw [Finset.sum_empty,Finset.sum_empty];exact .le Test.nonneg
 | @insert i s n ih=>
   rw [Finset.sum_insert n,Finset.sum_insert n]
   exact (h i (by simp)).add (ih λ _ m=>h _ (Finset.mem_insert_of_mem m))
lemma bound (h:τ.Discount v X Y x)(g:τ.Valid v X)(k:τ.Valid v Y):τ.q v X≤ τ.q v Y+x:=(k.bid.discount h).bound g
end Discount
namespace May
lemma discount (h:τ.May A B x) (v):τ.Discount v (widen A) (widen B) x:=(h v).down (Test.widen_mono Test.snd_le)
lemma cold (h:τ.May A B x):τ.Discount none A B x:=by
 have k:=h.discount none
 erw [Test.widen_plain,Test.widen_plain] at k
 exact k
lemma of_discount (h: ∀v,τ.Discount v (widen A) (widen B) x):τ.May A B x:=by
 intro v
 rw [map_add]
 exact (h v).append le_rfl
lemma mono (h:τ.May A B x)(l:x≤ y):τ.May A B y:=λ v=>(h v).mono l
lemma le (l:A≤ B):τ.May A B:=of_discount λ _=>.le (Test.widen_mono l)
lemma down (h:τ.May A B x)(l:C≤ A):τ.May C B x:=of_discount λ _=>(h.discount _).down (Test.widen_mono l)
lemma up (h:τ.May A B x)(l:B≤ C):τ.May A C x:=of_discount λ _=>(h.discount _).up (Test.widen_mono l)
lemma keep (h:τ.May A B x):τ.May (B+A) B x:=of_discount h
lemma trans (h:τ.May A B x)(k:τ.May B C y):τ.May A C (x+y):=of_discount λ _=>(h.discount _).trans (k.discount _)
lemma bind (h:τ.May A B x)(k:τ.May C (B+A) y):τ.May C B (x+y):=by
 rw [add_comm]
 exact k.trans h.keep
lemma add (h:τ.May A C x)(k:τ.May B C y):τ.May (A+B) C (x+y):=of_discount λ _=>by rw [map_add];exact (h.discount _).add (k.discount _)
lemma sum {ι:Type*}{s:Finset ι}{A:ι->Exact E.Ω}{x:ι→ℝ} (h: ∀i∈s,τ.May (A i) C (x i)):τ.May (∑ i∈s,A i) C (∑ i∈s,x i):=of_discount λ _=>by rw [map_sum];exact .sum λ i m=>(h i m).discount _
end May
namespace Bid
lemma useW (h:τ.Bid v T x)(k:τ.May A B y)(l:widen B≤ T):τ.Bid v (T+widen A) (x+y):=h.discount ((k.discount _).append l)
lemma use (h:τ.Bid none C x)(k:τ.May A B y)(l:B≤ C):τ.Bid none (C+A) (x+y):=h.discount (k.cold.append l)
lemma freeW (h:τ.Bid v T x)(k:τ.May A B)(l:widen B≤ T):τ.Bid v (T+widen A) x:=by simpa using! h.useW k l
lemma free (h:τ.Bid none C x)(k:τ.May A B)(l:B≤ C):τ.Bid none (C+A) x:=by simpa using! h.use k l
end Bid
end Trace
end Env
end EllipticRank.LEX
namespace EllipticRank.ANG
section
open Wind
variable {ι:Type}[Fintype ι]{E:Studio ι}
variable{A B D:Type}
open RankCircuits DeskTheory DeskTheory.Proof
section Fresh
variable{S:Scene}{K:Type}[Field K][NumberField K] (C:Config.Costs S K)(a:Chart S ι)(k:Sector ι) (A:Type) [Finite A][Nonempty A]
lemma fresh_hue:Hue a (sectorStation C a k A) k id:=Hue.of_faces λ _ m=>(Aperture.stock A (frame a) C _ k.zero_notMem_normals).promote_ray (Aperture.free _ _ _ _ k.zero_notMem_normals (Finset.mem_image_of_mem (dual ι) m))
lemma fresh_e:(sectorStation C a k A).reel.e=k.mass*Real.log (Nat.card A):=by
 rw [←weight_eq_mass a]
 exact (Aperture.stock A (frame a) C _ k.zero_notMem_normals).promote_e.trans (Aperture.entropy _ _ _ _ k.zero_notMem_normals)
lemma fresh_ht:(sectorStation C a k A).ready.ht=0:=Aperture.height A (frame a) C _ k.zero_notMem_normals
end Fresh
section Pads
variable (E:Studio ι)(j:Studio.Kind ι)
lemma pad_l:Hue E.a (E.lex.pad j) j.l Prod.fst:=(hue_fst E.a (sectorStation E.C E.a j.l (ZMod j.m)) (sectorStation E.C E.a j.r (ZMod j.m)) id).mpr (fresh_hue _ _ _ _)
lemma pad_r:Hue E.a (E.lex.pad j) j.r Prod.snd:=(hue_snd E.a (sectorStation E.C E.a j.l (ZMod j.m)) (sectorStation E.C E.a j.r (ZMod j.m)) id).mpr (fresh_hue _ _ _ _)
lemma pad_ht:(E.lex.pad j).ready.ht=0:=by
 apply le_antisymm _ (E.lex.pad j).ready.ht_nonneg
 apply (((sectorStation E.C E.a j.l (ZMod j.m))).ready.ht_prod ((sectorStation E.C E.a j.r (ZMod j.m))).ready).trans
 rw [fresh_ht,fresh_ht,add_zero]
lemma pad_e:(E.lex.pad j).reel.e=(j.l.mass+j.r.mass) * Real.log j.m:=by
 apply (((sectorStation E.C E.a j.l (ZMod j.m))).ready.roll.e_prod ((sectorStation E.C E.a j.r (ZMod j.m))).ready.roll).trans
 rw [fresh_e,fresh_e,add_mul,Nat.card_eq_fintype_card,ZMod.card]
end Pads
namespace Split
open MeasureTheory
variable{k:Sector ι}{f:Face ι}(s:Split k f)
lemma mass_le:k.mass≤ s.l.mass+s.r.mass:=by
 have sub:k.carrier ⊆ s.l.carrier∪s.r.carrier:=by
   intro x mx
   rcases le_total (f (dir x)) 0 with h|h
   · exact Or.inl (s.left.symm.subset ⟨mx,h⟩)
   · exact Or.inr (s.right.symm.subset ⟨mx,(mem_side_neg _).mpr h⟩)
 exact (measureReal_mono sub).trans (measureReal_union_le _ _)
lemma budget (E:Studio ι)(m:ℕ) [NeZero m]:k.mass*Real.log m≤ (E.lex.pad (s.kind m)).reel.e:=by
 rw [pad_e]
 exact mul_le_mul_of_nonneg_right s.mass_le (Real.log_nonneg (by exact_mod_cast Nat.pos_of_neZero m))
end Split
end
section
open Wind
variable {ι:Type}[Fintype ι]{E:Studio ι}
variable{A B D:Type}
open LEX.Env Filter
open RankCircuits DeskTheory DeskTheory.Proof
variable{k:Sector ι}{x:E.Ω->A}
lemma Typed.root{r:E.lex.Root}{g:r.Sym->A}(h:Hue E.a r.st k g):Typed k (g∘r.sym):=by
 apply Typed.spot (E:=E) (p:=.root r) (f:=g) _ h
 filter_upwards [(LEX.Env.Chart.sound_roots {r}).charts] with c m
 exact m (by simp)
lemma Hue.seat{d:Station E.C A}(s:E.lex.Seat d){x:A->B} (h:Hue E.a d k x):Typed k (x∘s.sym):=Typed.root (E:=E) (r:=s.root) (g:=x∘s.read) ((hue_iso E.a s.root.st d s.iso x).mpr h)
lemma Typed.perm (h:Typed k x)(π:E.lex.Perm):Typed k (x∘π.act):=by
 refine⟨(h.on_.perm π).mono (Set.subset_univ _),π.eventually_chart.mp ?_⟩
 filter_upwards [h.hue] with c h
 apply (hue_rename E.a c.ctx (π.chart c).ctx (π.rename c) _).mp
 have e:(((x∘π.act)∘(π.chart c).emb)∘(π.rename c).send)=x∘c.emb:=by
   rw [Function.comp_assoc x,π.act_emb]
   simp [Function.comp_assoc]
 rwa [e]
lemma typed_perm (π:E.lex.Perm):Typed k (x∘π.act)↔Typed k x:=⟨λ h=>by simpa [Function.comp_assoc] using h.perm π⁻¹,λ h=>h.perm _⟩
lemma origin_perm (π:E.lex.Perm)(x:E.Ω->A):origin (x∘π.act)=origin x:=by
 simp [origin,typed_perm]
variable{m:ℕ}[NeZero m]
lemma Split.L_perm{f:Face ι}(s:Split k f)(x:E.Ω->ZMod m)(π:E.lex.Perm):s.L x∘π.act=s.L (x∘π.act):=by
 unfold L pad
 rw [Function.comp_assoc,π.split]
lemma trim_perm (π:E.lex.Perm)(t:List (Face ι))(k:Sector ι)(x:E.Ω->ZMod m):trim t k x∘π.act=trim t k (x∘π.act):=by
 induction t generalizing k x with
 | nil=>rw [trim,trim]
 | cons f t ih=>
   rw [trim,trim]
   cases slice k f with
   | all=>exact ih ..
   | none=>rfl
   | split s=>
     exact (ih ..).trans (congrArg (trim t s.l) (s.L_perm x π))
lemma proj_perm (k:Sector ι)(x:E.Ω->ZMod m)(π:E.lex.Perm):proj k x∘π.act=proj k (x∘π.act):=by
 rw [proj,trim_perm,proj,origin_perm]
end
end EllipticRank.ANG
namespace EllipticRank.Apex
open scoped Classical
open RankCircuits DeskTheory
open ANG Wind
abbrev Dig:=ZMod 2
abbrev Bits (k:ℕ):=ZMod (2 ^ k:ℕ)
variable {ι:Type}[Fintype ι]
variable{E:Studio ι}{k:ℕ}
def Problem.slot (A:Problem ι)(f:A.X->E.Ω->Bits k) (g:A.Y->E.Ω->Dig)(z:A.Z):E.Ω->Bits k:=∑ᶠ x,∑ᶠ y,if A.edge x y z then proj (A.sz z) (λ t=>f x t*(g y t).val) else 0
namespace Drum
variable{R I:Type}
abbrev X (A:Problem ι)(R I:Type)(k:ℕ):=R->I->A.X->Bits k
abbrev Y (A:Problem ι)(R:Type):=R->A.Y->Dig
abbrev Z (A:Problem ι)(R I:Type)(k:ℕ):=R->I->A.Z->Bits k
def output (A:Problem ι)(f:E.Ω->X A R I k)(g:E.Ω->Y A R):E.Ω->Z A R I k:=λ t r i z=>A.slot (λ x s=>f s r i x) (λ y s=>g s r y) z t
def xCap (E:Studio ι)(A:Problem ι)(R I:Type)(k:ℕ):ℝ:=Nat.card R*Nat.card I*k*Real.log 2*(∑ᶠ x,(A.sx x).mass) * (E.D/E.Z)
def yCap (E:Studio ι)(A:Problem ι)(R:Type):ℝ:=Nat.card R*Real.log 2*(∑ᶠ y,(A.sy y).mass) * (E.D/E.Z)
structure Ready (A:Problem ι)(k:ℕ)(a b M claim:ℝ):Prop where
 cert:ACT.Activates A M claim ∨ Hop.Activates A M claim
 range:A.Range a b
 a_pos:0<a
 a_le:a≤ b
 b_le:b≤ 1/2
 narrow:(b-a)*(2*k)≤ 1
 k_pos:0<k
def val (E:Studio ι)(R I:Type)(k:ℕ)(a b claim:ℝ):ℝ:=(1-(b-a)*(2*k)) * (Nat.card R*Nat.card I*k*claim) * (E.D/E.Z)
end Drum
open Drum
structure Spirit (E:Studio ι):Prop where
 lower{A:Problem ι}{k:ℕ}{a b M claim:ℝ}{R I:Type}[Finite R][Finite I] {τ:E.lex.Trace}{G:Exact E.Ω} {f:E.Ω->X A R I k}{g:E.Ω->Y A R}:Drum.Ready A k a b M claim→ Nat.card I*k≤ M→ τ.Good G→ τ.Live G f→ τ.Live G g→ (∀r i x,Typed (A.sx x) (λ t=>f t r i x))→ (∀r y,Typed (A.sy y) (λ t=>g t r y))→
   Drum.val E R I k a b claim≤ τ.H G (output A f g) + (2*k+1/a) * (xCap E A R I k+yCap E A R-τ.H G (λ t=>(f t,g t)))
end EllipticRank.Apex
namespace EllipticRank.LEX
open RankCircuits
open DeskTheory DeskTheory.Proof
open RankCircuits.Flow (Test Read Ctx)
open Filter
open scoped Topology NumberField
namespace Env
variable{E:Env}
namespace Trace
variable {τ:E.Trace}{v:E.Mode}{X Y:Test (E.port v) E.Ω} {A B C:Exact E.Ω}{a:ℝ}
lemma limit_of_eventually (g:τ.Supported)(x:Based τ.roots X) (h: ∀S∈𝓝 a,∀ᶠ c in E.charts,∀ᶠ κ in τ.far,τ.bill c v X κ∈S):τ.Limit v X a:=by
 filter_upwards [g.charts,x.charts] with c p t
 intro S hs
 obtain⟨_,s,b⟩:=((p.bill_stable t).and (h S hs)).exists
 exact (s.and b).mono λ κ k=>show τ.bill c v X κ∈S by rw [←k.1];exact k.2
lemma Limit.discount (h:τ.Limit v Y a) (g:τ.Supported)(x:Based τ.roots X) (l:τ.Discount v X Y 0)(r:τ.Discount v Y X 0):τ.Limit v X a:=by
 refine limit_of_eventually g x λ S hs=>?_
 obtain⟨ε,pos,ball⟩:=Metric.mem_nhds_iff.mp hs
 filter_upwards [h,l _ (half_pos pos),r _ (half_pos pos)] with c t u b
 filter_upwards [t.eventually (Metric.ball_mem_nhds a (half_pos pos)),u,b] with κ p i j
 specialize i 0
 specialize j 0
 simp only [add_zero] at i j
 apply ball
 simp only [Metric.mem_ball,Real.dist_eq,abs_lt] at p ⊢
 constructor <;> linarith only [i,j,p.1,p.2]
namespace Knows
lemma may (h:τ.Knows A B) (d):τ.May (A.stamp d) (B.stamp d):=by
 intro v
 rw [add_comm]
 exact h.free d v
lemma mk' (b: ∀{s:Set E.Root},↑τ.roots ⊆ s->Based s B->Based s A) (f: ∀d,τ.May (A.stamp d) (B.stamp d)):τ.Knows A B where
 based:=b
 free d v:=by rw [add_comm];exact f d v
lemma blind (l:A.stamp 0≤ B.stamp 0):τ.Knows A B:=by
 refine mk' (λ _ b=>Based.stamp_iff.mp ((Based.stamp_iff.mpr b).down l)) λ d=>?_
 exact .le (by simpa using! Test.stamp_mono d l)
lemma le (l:A≤ B):τ.Knows A B:=blind (Test.stamp_mono _ l)
lemma refl:τ.Knows A A:=le le_rfl
lemma trans (h:τ.Knows A B)(k:τ.Knows B C):τ.Knows A C:=mk' (λ l b=>h.based l (k.based l b)) (λ d=>by simpa using! (h.may d).trans (k.may d))
lemma down (h:τ.Knows A B)(l:C≤ A):τ.Knows C B:=(le l).trans h
lemma up (h:τ.Knows A B)(l:B≤ C):τ.Knows A C:=h.trans (le l)
lemma add (h:τ.Knows A C)(k:τ.Knows B C):τ.Knows (A+B) C:=mk' (λ l b=>(h.based l b).add (k.based l b)) (λ d=>by simpa using! (h.may d).add (k.may d))
lemma bind (h:τ.Knows A B)(k:τ.Knows C (B+A)):τ.Knows C B:=k.trans (refl.add h)
lemma zero:τ.Knows 0 A:=le Test.nonneg
lemma sum {ι:Type*}{s:Finset ι}{A:ι->Exact E.Ω} (h: ∀i∈s,τ.Knows (A i) B):τ.Knows (∑ i∈s,A i) B:=Finset.sum_induction _ (λ x=>τ.Knows x B) (λ _ _=>add) zero h
lemma add_iff:τ.Knows (A+B) C↔τ.Knows A C∧τ.Knows B C:=⟨λ h=>⟨h.down Test.fst_le,h.down Test.snd_le⟩,λ h=>h.1.add h.2⟩
lemma sum_iff {ι:Type*}{s:Finset ι}{A:ι->Exact E.Ω}:τ.Knows (∑ i∈s,A i) B↔∀i∈s,τ.Knows (A i) B:=⟨λ h _ m=>h.down (Test.le_sum m),sum⟩
lemma congr{A' B'}(l:A.stamp 0=A'.stamp 0)(r:B.stamp 0=B'.stamp 0):τ.Knows A B↔τ.Knows A' B':=⟨λ h=>((blind l.ge).trans h).trans (blind r.le),λ h=>((blind l.le).trans h).trans (blind r.ge)⟩
@[simp] lemma stamp_l{d}:τ.Knows (A.stamp d) B↔τ.Knows A B:=congr (by simp) rfl
@[simp] lemma stamp_r{d}:τ.Knows A (B.stamp d)↔τ.Knows A B:=congr rfl (by simp)
@[simp] lemma shift_l{d}:τ.Knows (A.shift d) B↔τ.Knows A B:=congr (by simp) rfl
@[simp] lemma shift_r{d}:τ.Knows A (B.shift d)↔τ.Knows A B:=congr rfl (by simp)
@[simp] lemma dil_l{d}:τ.Knows (A.dil d) B↔τ.Knows A B:=congr (by simp) rfl
@[simp] lemma dil_r{d}:τ.Knows A (B.dil d)↔τ.Knows A B:=congr rfl (by simp)
@[simp] lemma retime_l{d}:τ.Knows (A.retime d) B↔τ.Knows A B:=congr (by simp) rfl
@[simp] lemma retime_r{d}:τ.Knows A (B.retime d)↔τ.Knows A B:=congr rfl (by simp)
lemma on_trace (h:τ.Knows A B):Based τ.roots B->Based τ.roots A:=h.based (Set.Subset.refl _)
end Knows
variable{F G H:Type}{f:E.Ω->F}{g:E.Ω->G}
lemma knows_tap{d}:τ.Knows (tap f d) B↔τ.Live B f:=Knows.congr rfl rfl
namespace Live
lemma tap (h:τ.Live B f) (d):τ.Knows (Env.tap f d) B:=knows_tap.mpr h
lemma at_depth (h:τ.Live B f) (d):τ.May (Env.tap f d) (B.stamp d):=h.may d
lemma of (h:τ.Live B f)(k: ∀x y,f x=f y->g x=g y):τ.Live B g:=h.down (Test.exact_le.mpr λ _ _ a=>k _ _ (a.eq le_rfl))
lemma map (h:τ.Live B f)(k:F->G):τ.Live B (k∘f):=h.of λ _ _=>congrArg k
lemma map₂ (h:τ.Live B f)(j:τ.Live B g)(k:F->G->H):τ.Live B (λ x=>k (f x) (g x)):=(h.add j).down (Test.exact_le.mpr λ _ _ a=>congrArg₂ k (a.eq Test.fst_le) (a.eq Test.snd_le))
lemma pair (h:τ.Live B f)(j:τ.Live B g):τ.Live B (λ x=>(f x,g x)):=h.map₂ j _
lemma pi {ι:Type}[Finite ι]{F:ι->Type}{f:E.Ω->∀i,F i} (h: ∀i,τ.Live B (λ x=>f x i)):τ.Live B f:=by
 let:=ofFinite ι
 let t (i:ι):=Env.tap (λ x=>f x i)
 have s:τ.Knows (∑ i,t i) B:=.sum λ i _=>h i
 exact s.down (Test.exact_le.mpr λ _ _ a=>
   funext λ i=>a.eq (Test.le_sum (T:=t) (Finset.mem_univ i)))
lemma pull (h:τ.Live B f)(T:Exact F):τ.Knows (T.pull f) B:=by
 induction T using Test.plain_induction with
 | zero=>exact .zero
 | exact=>exact tap (h.map _) _
 | add _ _ i j=>rw [Test.add_pull];exact i.add j
lemma on (h:τ.Live B f)(b:Based τ.roots B):On τ.roots f:=Based.exact_iff.mp (h.on_trace b)
end Live
namespace Good
lemma transfer (g:τ.Good A)(l:τ.Knows B A)(r:τ.Knows A B):τ.Good B where
 supported:=g.supported
 based:=l.on_trace g.based
 base v:=(g.base v).discount g.supported (Based.widen_iff.mpr (Based.stamp_iff.mpr (l.on_trace g.based))) ((l.may _).discount _) ((r.may _).discount _)
lemma add (g:τ.Good A)(l:τ.Knows B A):τ.Good (A+B):=g.transfer (.add .refl l) (.le Test.fst_le)
lemma tap (g:τ.Good A)(l:τ.Live A f) (d):τ.Good (A+Env.tap f d):=g.add (l.tap d)
lemma sandwich (g:τ.Good A)(h:τ.Knows X.solid A) (r:τ.Knows A X.solid) (low:τ.Discount v (widen (A.stamp 0)) (X.stamp 0) 0):τ.Valid v X where
 supported:=g.supported
 based:=Based.solid_iff.mp (h.on_trace g.based)
 base:=(g.base v).discount g.supported (Based.stamp_iff.mpr (Based.solid_iff.mp (h.on_trace g.based))) (((h.may _).discount _).down (by simpa using! Test.le_solid (X.stamp 0)))
   low
 solid:=(g.transfer h r).cold.base
lemma contains (g:τ.Good A)(h:τ.Knows X.solid A) (low:widen (A.stamp 0)≤ X.stamp 0):τ.Valid v X:=g.sandwich h (.blind (by simpa using! Test.solid_mono low)) (.le low)
lemma valid_add (g:τ.Good A)(h:τ.Knows X.solid A):τ.Valid v (widen A+X):=g.contains (by simpa using! Knows.refl.add h) (by simp)
lemma valid_pull (g:τ.Good A)(h:τ.Live A f)(T:Test (E.port v) F):τ.Valid v (widen A+T.pull f):=g.valid_add (by rw [Test.pull_solid];exact h.pull _)
end Good
namespace Valid
lemma solid_valid (V:τ.Valid v X):τ.Valid none X.solid where
 supported:=V.supported
 based:=Based.solid_iff.mpr V.based
 base:=V.solid
 solid:=by erw [Test.solid_plain];exact V.solid
lemma transfer (V:τ.Valid v X) (h:τ.Knows Y.solid X.solid) (r:τ.Knows X.solid Y.solid) (l:τ.Discount v (Y.stamp 0) (X.stamp 0) 0) (k:τ.Discount v (X.stamp 0) (Y.stamp 0) 0):τ.Valid v Y:=by
 have y:=h.on_trace V.solid_valid.based
 exact⟨V.supported,Based.solid_iff.mp y,V.base.discount V.supported (Based.stamp_iff.mpr (Based.solid_iff.mp y)) l k,V.solid.discount V.supported (Based.stamp_iff.mpr y) (h.may _).cold (r.may _).cold⟩
lemma equivalent (V:τ.Valid v X) (l:Y.stamp 0≤ X.stamp 0)(r:X.stamp 0≤ Y.stamp 0):τ.Valid v Y:=V.transfer (.blind (by simpa using! Test.solid_mono l)) (.blind (by simpa using! Test.solid_mono r)) (.le l) (.le r)
lemma add (V:τ.Valid v X) (h:τ.Knows Y.solid A) (l:widen (A.stamp 0)≤ X.stamp 0):τ.Valid v (X+Y):=by
 have k:τ.Knows A X.solid:=.blind (by simpa using! Test.solid_mono l)
 apply V.transfer
 · rw [Test.add_solid];exact .add .refl (h.trans k)
 · rw [Test.add_solid];exact .le Test.fst_le
 · rw [Test.add_stamp]
   exact (((h.may _).discount _).down (by simpa using! Test.le_solid (Y.stamp 0))).append l
 · rw [Test.add_stamp];exact .le Test.fst_le
lemma stitch (V:τ.Valid v X) (W:τ.Valid v Y)(U:τ.Valid none A)(s:Y.Stitch A X):τ.q v X≤ τ.q v Y+τ.p A:=(W.bid.stitch U.bid s).bound V
lemma mono (V:τ.Valid v X)(W:τ.Valid v Y)(l:X≤ Y):τ.q v X≤ τ.q v Y:=(W.bid.down l).bound V
end Valid
end Trace
end Env
end EllipticRank.LEX
end OAI.NumberTheory
end
end
section
-- SPDX-License-Identifier:Apache-2.0
-- openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2
namespace WdB103
open OAI.NumberTheory.RankCircuits NSA Growth
noncomputable section
variable{G:Scale}
private theorem gapDiff{a b:G.R}{x y:fixed Real} (t:AlmostEq G.v a.val (x+y)) (d:AlmostEq G.v b.val x):AlmostEq G.v (a-b).val y:=by
 have sum:=AlmostEq.add t (AlmostEq.symm d)
 rw [Scale.R.val_sub]
 unfold AlmostEq at sum ⊢
 rw [show a.val-b.val-y=a.val+x-(x+y+b.val) by ring]
 exact sum
private theorem projectDim{k i t d h:G.R}{x y:fixed Real} (e:k+i=t)(b:k≤ d) (ht:AlmostEq G.v t.val (x+y)) (hd:AlmostEq G.v d.val x) (hh:AlmostEq G.v h.val y):h≤ i:=by
 have r:t=d+h:=by
   apply Scale.R.eq_iff.mpr
   rw [Scale.R.val_add]
   exact AlmostEq.trans ht (AlmostEq.symm (AlmostEq.add hd hh))
 have v:k+h≤ k+i:=by
   rw [e,r]
   exact add_le_add b le_rfl
 exact le_of_add_le_add_left v
end
end WdB103
open WdB103
noncomputable section
namespace OAI.NumberTheory
open Filter.Eventually (of_forall)
open Fintype (ofFinite)
namespace RankCircuits.Square
open NSA Growth NumberField WPrism
section
section
variable{k₀:StationField}{p:Nat.Primes}{n:ℕ}{b:ℝ}
namespace Atlas
variable (A:Atlas k₀ p n b)
variable{I:Type}[Fintype I]
abbrev Msg (k₀:StationField)(p:Nat.Primes)(I:Type):=FinEmb k₀.K p->Gal(k₀.K/ℚ)->Matrix I I k₀.K
def Note (s:Stamp)(r:A.Rod I I)(M:Msg k₀ p I):=∀c:A.Chip,(c.room s).Letter (r c) (M c.v)
def poem (s:Stamp)(M:Msg k₀ p I):A.Rod I I:=λ c=>(c.room s).poem (M c.v)
end Atlas
end
namespace Params
variable [PrismAPI] (z:Params){p:HPrime}
open ShelfModel Transfer Transfer.Prog
section
universe u v
variable{j b:Stage}{q₀:Prop}{G:Type u}{A:G->Type v}{I:Obj.{v}}{e:Prog.Env G}
variable{s:Sample->G}{y: ∀i,A (s i)}{x:I}{f: ∀t,A t}
private abbrev jp{A:Type u}{B:Type v}{x:Hy A}{y:Hy B}{a:Sample->A}{b:Sample->B} (p:Rep j x a)(q:Rep j y b):=Lift.rep_map₂ Prod.mk p q
private abbrev zm:=@models_empty j
private abbrev zp:=@models_push j G A I e x s y
private abbrev zt:=@rep_readType j G A e s
private abbrev zf:=@Prog.fits j G A f e I s
private abbrev zd (w:I)(a:Sample->Type v):=@discharge j b q₀ I w a
private abbrev zx (w:I)(a:Type v):=@dischargeFixed j b q₀ I w a
private abbrev zb:=doneBase j q₀
private abbrev zc:=doneClose b q₀
private abbrev zs{C:Type u}:=@rep_std j C
private abbrev zi{C:Sample->Type v}{w: ∀i,C i}:=@Rep.reidx j I C x w
private abbrev zu (u:Prog.Env G)(F:G->Type v){J:Obj.{v}}(w:J):=Prog.push G F J u w
private abbrev zv (u:Prog.Env G)(A:G->Type v)(f: ∀t,A t)(I:Obj.{v}) (h:Prog.Fits G A f u I):=Prog.read G A f u I h
private abbrev za103 (e:Prog.Env G)(P:G->Prop){q:Prop}(h:q):=Prog.assumeProof G P q e h
private abbrev zw (u:Prog.Env G)(P:G->Prop):=Prog.readProp G P u
private abbrev zr{h:Prog.Fits G A f e I}:=@rep_read j G A f e I h s
private abbrev zwp{P:G->Prop}:=@tr_readProp j G P e s
end
private abbrev ua103:=Σ e:((StationField×Nat.Primes)×ℕ)×ℝ,Atlas e.1.1.1 e.1.1.2 e.1.2 e.2
private abbrev zAh (z:Params)(p:HPrime):=(zu (zu (zu (zu (zu Prog.empty (λ ρ=>StationField) z.k) (λ ρ=>Nat.Primes) p) (λ ρ=>ℕ) z.n) (λ ρ=>ℝ) z.bar) (λ ρ=>∀p₀:Nat.Primes,Atlas ρ.1.1.1.2 p₀ ρ.1.2 ρ.2) z.maps)
private theorem zBh (z:Params)(p:HPrime){b:Stage}{q:Prop} (k: ∀{j s},Models j (zAh z p) s→ Rep j z.k (λ i=>(s i).1.1.1.1.2)->Rep j p (λ i=>(s i).1.1.1.2)→ Rep j z.n (λ i=>(s i).1.1.2)->Rep j z.bar (λ i=>(s i).1.2)->Rep j z.maps (λ i=>(s i).2)->Need j b q):q:=
 zc (λ _=>zx z.k _ (zs StationField) (λ _ a=>zx p _ (zs Nat.Primes) (λ _ c=>zx z.n _ (zs ℕ) (λ _ d=>zx z.bar _ (zs ℝ) (λ _ e=>zd z.maps _ (zt (zp (zp (zp zm a) d) e)) (λ r _ f=>k (zp (zp (zp (zp (zp zm (zi a r)) (zi c r)) (zi d r)) (zi e r)) f) (zi a r) (zi c r) (zi d r) (zi e r) f))))))
private abbrev zCh (s:Slot)(M:z.localMat p):=zu (zu (zu (zAh z p) (λ _=>Type) z.L) (λ _=>Stamp) s) (λ ρ=>let e:=ρ.1.1;Atlas.Msg e.1.1.1.1.2 e.1.1.1.2 ρ.1.2) M
private abbrev zDh (s:Slot)(M:z.localMat p):=za103 (z.zCh s M) (λ ρ=>Finite ρ.1.1.2) z.finite.out
set_option maxHeartbeats 1700000 in
private theorem zEh (s:Slot)(M:z.localMat p){P:Prop} (k: ∀{j t},Models j (z.zDh s M) t→ Rep j (z.rods p z.L z.L) (λ i=>
       let e:=(t i).val.1.1.1
       let L:=(t i).val.1.1.2
       Atlas.Rod (e.2 e.1.1.1.2) L L)->P):P:=by
 refine zBh z p λ {_ W} m g q _ _ _=>zx z.L _ (zs Type) λ L l=>zx s _ (zs Stamp) λ S h=>zd M _ (rep_arr (NF.rep_fin g q) (rep_arr (NF.rep_Gal g) (NF.rep_mat g l l))) λ r A u=>zb ?_
 obtain⟨t,_,w⟩:=reindex_of_eventually ((rep_finite (zi l r)).mp z.finite.out)
 have mm:=(m.reidx r).reidx t
 have ll:=(zi l r).reidx t
 have ro:Rep t.stage (z.rods p z.L z.L) (λ i=>let a:=W (r (t i));Atlas.Rod (a.2 a.1.1.1.2) (L (r (t i))) (L (r (t i)))):=zt (zp (zp mm ll) ll)
 exact @k t.stage (λ i=>⟨⟨⟨⟨W (r (t i)),L (r (t i))⟩,S (r (t i))⟩,A (t i)⟩,w i⟩) (models_assumeProof _ (λ ρ=>Finite ρ.1.1.2) _ (z.zCh s M) z.finite.out _ w (zp (zp (zp mm ll) ((zi h r).reidx t)) (zi u t))) ro
def Note (s:Slot)(r:z.Pen p)(M:z.localMat p):=zw (zu (z.zDh s M) (λ ρ=>
   let e:=ρ.val.1.1.1
   let L:=ρ.val.1.1.2
   Atlas.Rod (e.2 e.1.1.1.2) L L) r) (λ ρ=>
     let t:=ρ.1.val
     let e:=t.1.1.1
     letI:=ρ.1.property
     letI:=ofFinite t.1.1.2
     Atlas.Note (e.2 e.1.1.1.2) t.1.2 ρ.2 t.2)
set_option maxHeartbeats 1000000 in
def poem (s:Slot)(M:z.localMat p):z.Pen p:=zv (z.zDh s M) (λ ρ=>
   let e:=ρ.val.1.1.1
   let L:=ρ.val.1.1.2
   Atlas.Rod (e.2 e.1.1.1.2) L L) (λ ρ=>
     let t:=ρ.val
     let e:=t.1.1.1
     letI:=ρ.property
     letI:=ofFinite t.1.1.2
     Atlas.poem (e.2 e.1.1.1.2) t.1.2 t.2) (z.rods p z.L z.L)
   (z.zEh s M λ m d=>zf m d)
set_option maxHeartbeats 1200000 in
lemma note_poem (s)(A:z.localMat p):z.Note s (z.poem s A) A:=by
 refine z.zEh s A λ {_ w} m _=>?_
 have h:Rep _ (z.poem s A) _:=zr m
 have t:Tr _ (z.Note s (z.poem s A) A) _:=zwp (zp m h)
 refine t.mpr (of_forall λ i c=>?_)
 letI:=(w i).property
 letI:=ofFinite (w i).val.1.1.2
 exact Cabin.letter_poem ..
open GermKit in
omit [PrismAPI] in
private lemma zFh.{w103}{U:Type 1}{F:U->Type w103}{s:Hy U}{I:NSA.Obj.{w103}}{x:I} (p:∃t:Hy (Sigma F),Lift.map Sigma.fst t=s∧∃(k:Stage)(a:Sample->Sigma F),Rep k t a∧Rep k x (λ i=>(a i).2)) {j:Stage}{a:Sample->U}{b:∀i,F (a i)}(l:Rep j s a)(q:Rep j x b):
 Rep j p.choose (λ i=>(⟨a i,b i⟩:Sigma F)):=by
 obtain⟨e,k,u,v,w⟩:=p.choose_spec
 have y:Rep k s (λ i=>(u i).1):=e ▸ Lift.rep_map Sigma.fst v
 let fn (t:Sigma F):=(t.1,D.mk _ t.2)
 have inj:Function.Injective fn:=by
   rintro⟨a,i⟩ ⟨b,n⟩ h
   have w:a=b:=congrArg Prod.fst h
   subst b
   exact congrArg (Sigma.mk a) (dyn_inj (congrArg Prod.snd h))
 apply rep_hy.mpr
 rw [rep_hy.mp v]
 have m:G.map fn (g k u)=G.map fn (g j (λ i=>(⟨a i,b i⟩:Sigma F))):=by
   have d:=congrArg₂ (G.map₂ Prod.mk) ((rep_hy.mp y).symm.trans (rep_hy.mp l))
    (show pay k (λ i=>(u i).2)=pay j b from w.symm.trans q)
   exact d
 obtain⟨r,u',v',e1,e2⟩:=pair_surj (g k u) (g j (λ i=>(⟨a i,b i⟩:Sigma F):Sample->Sigma F))
 rw [←e1,←e2] at m ⊢
 change g r (λ i=>fn (u' i))=g r (λ i=>fn (v' i)) at m
 exact geq.mpr ((geq.mp m).mono λ _ h=>inj h)
set_option maxHeartbeats 1400000 in
lemma note_nib (s)(A:z.mat):z.Note s (z.nib A) (z.vertical p A):=by
 refine zBh z p λ {_ W} m g q nn bb ff=>zx z.L _ (zs Type) λ L l=>zx s _ (zs Stamp) λ S v=>zd A _ (NF.rep_mat g l l) λ r X x=>zb ?_
 obtain⟨t,_,w⟩:=reindex_of_eventually ((rep_finite (zi l r)).mp z.finite.out)
 have mm:=(m.reidx r).reidx t
 have ll:=(zi l r).reidx t
 have h:=(zi g r).reidx t
 have d:=(zi q r).reidx t
 have c:=NF.rep_Gal h
 have u:=NF.rep_mat h ll ll
 have b:=rep_iconst (NF.rep_fin h d) (rep_arr c u) (rep_iconst c u (zi x t))
 have n:=models_assumeProof _ (λ ρ=>Finite ρ.1.1.2) _ (z.zCh s (z.vertical p A))
   z.finite.out _ w (zp (zp (zp mm ll) ((zi v r).reidx t)) b)
 have f:Rep t.stage (z.nib (p:=p) A) (λ i=>
     let e:=W (r (t i))
     letI:=w i
     letI:=ofFinite (L (r (t i)))
     (e.2 e.1.1.1.2).nib (X (t i))):=by
   exact zr (models_assumeProof
     ((e:(Σ _:(Σ t:(Σ _:(Σ _:(Σ _:(Σ _:Unit,StationField),Nat.Primes),ℕ),ℝ),
      ∀ p:Nat.Primes,Atlas t.1.1.1.2 p t.1.2 t.2),Type))×Matrix e.2 e.2 e.1.1.1.1.1.2.K)
     (fun v=>Finite v.1.2) _
     (zu (zu (zAh z p) (fun _=>Type) z.L) (fun e=>Matrix e.2 e.2 e.1.1.1.1.1.2.K) A)
     z.finite.out (fun i=>⟨⟨W (r (t i)),L (r (t i))⟩,X (t i)⟩) w (zp (zp mm ll) (zi x t)))
 have e:Tr _ (z.Note s (z.nib A) (z.vertical p A)) _:=zwp (zp n f)
 refine e.mpr (of_forall λ i c=>?_)
 letI:=w i
 letI:=ofFinite (L (r (t i)))
 exact Cabin.letter_float ..
open NSA.Pin21
private abbrev zGh (z:Params)(p:HPrime):=extend (extend (extend (extend (extend (extend start z.k constV) p constV) z.n constV) z.bar constV) z.maps (a:=λ t=>∀p:Nat.Primes,Atlas t.1.1.1.2 p t.1.2 t.2) ⟨λ g=>NSA.Transfer.Prog.rep_readType _ _ _ _ (NSA.Transfer.Prog.models_push _ _ _ _ _ _ _
    (NSA.Transfer.Prog.models_push _ _ _ _ _ _ _
    (NSA.Transfer.Prog.models_push _ _ _ _ _ _ _ NSA.Transfer.Prog.models_empty g.1.1.1.2) g.1.2) g.2)⟩) z.L constV
set_option maxHeartbeats 1500000 in
lemma note_zero (s):z.Note (p:=p) s 0 0:=by
 refine zBh z p λ {_ W} m g q _ _ _=>zx z.L _ (zs Type) λ L l=>zx s _ (zs Stamp) λ S v=>zb ?_
 obtain⟨r,_,w⟩:=reindex_of_eventually ((rep_finite l).mp z.finite.out)
 have a:=NF.rep_Gal g
 have d:=NF.rep_mat g l l
 have b:=rep_iconst (NF.rep_fin g q) (rep_arr a d) (rep_iconst a d (NF.rep_matrixZero g l l))
 have n:=models_assumeProof _ (λ ρ=>Finite ρ.1.1.2) _ (z.zCh s (0:z.localMat p))
   z.finite.out _ w (zp (zp (zp (m.reidx r) (zi l r)) (zi v r)) (zi b r))
 have f:Rep _ (0:z.Pen p) _:=zr (zp (zp (m.reidx r) (zi l r)) (zi l r))
 have t:Tr _ (z.Note (p:=p) s 0 0) _:=zwp (zp n f)
 refine t.mpr (of_forall λ i c=>?_)
 letI:=w i
 letI:=ofFinite (L (r i))
 exact Cabin.letter_zero _
lemma note_one (s):z.Note (p:=p) s 1 1:=by
 simpa only [nib_one,z.vertical_one] using z.note_nib (p:=p) s 1
open GermKit in
omit [PrismAPI] in
private lemma zHh{U:Type 1}{F:U->Type}{f:∀i,F i}{s:Hy U}{I:NSA.Obj.{0}} (p:∃x:I,∃(k:Stage)(a:Sample->U),Rep k s a∧Rep k x (λ i=>f (a i))) {j:Stage}{a:Sample->U}(h:Rep j s a):Rep j p.choose (λ i=>f (a i)):=by
 obtain⟨k,b,l,u⟩:=p.choose_spec
 exact u.trans (congrArg (G.map (λ i=>D.mk _ (f i))) ((rep_hy.mp l).symm.trans (rep_hy.mp h)))
namespace Note
variable{z}
variable{s t:Slot}{A B:z.localMat p}{r q:z.Pen p}
variable (h:z.Note s r A)
include h
set_option maxHeartbeats 2600000 in
private lemma zIh (k:z.Note s q B):z.Note s (r+q) (A+B)∧z.Note s (r-q) (A-B)∧z.Note s (r*q) (A*B):=by
 refine zBh z p λ {_ W} m g f _ _ _=>zx z.L _ (zs Type) λ L l=>zx s _ (zs Stamp) λ S v=>
   have a:=rep_arr (NF.rep_fin g f) (rep_arr (NF.rep_Gal g) (NF.rep_mat g l l))
   have b:Rep _ (z.rods p z.L z.L) _:=zt (zp (zp m l) l)
   zd A _ a λ d a₀ i=>zd B _ (zi a d) λ e b₀ j=>zd r _ ((zi b d).reidx e) λ u _ o=>zd q _ (((zi b d).reidx e).reidx u) λ it _ y=>zb ?_
 obtain⟨w,_,fin⟩:=reindex_of_eventually ((rep_finite ((((zi l d).reidx e).reidx u).reidx it)).mp z.finite.out)
 let ρ (i:Sample):=d (e (u (it (w i))))
 have C:=((((m.reidx d).reidx e).reidx u).reidx it).reidx w
 have D:=((((zi l d).reidx e).reidx u).reidx it).reidx w
 have E:=((((zi v d).reidx e).reidx u).reidx it).reidx w
 have G:=((((zi g d).reidx e).reidx u).reidx it).reidx w
 have F:=((((zi f d).reidx e).reidx u).reidx it).reidx w
 have U:=(((zi i e).reidx u).reidx it).reidx w
 have V:=((zi j u).reidx it).reidx w
 have R:=(zi o it).reidx w
 have Q:=zi y w
 let T (i:Sample):=(W (ρ i)).2 (W (ρ i)).1.1.1.2
 have note{X:z.localMat p}{Y:z.Pen p} {x:∀i,Atlas.Msg (W (ρ i)).1.1.1.1.2 (W (ρ i)).1.1.1.2 (L (ρ i))} {y:∀i,(T i).Rod (L (ρ i)) (L (ρ i))}(M:Rep w.stage X x)(N:Rep w.stage Y y):Tr w.stage (z.Note s Y X) (λ i=>letI:=fin i;letI:=ofFinite (L (ρ i));(T i).Note (S (ρ i)) (y i) (x i)):=by
     have n:=models_assumeProof _ (λ r=>Finite r.1.1.2) _ (z.zCh s X)
       z.finite.out _ fin (zp (zp (zp C D) E) M)
     have u:Tr _ (z.Note s Y X) _:=zwp (zp n N)
     exact u
 have h₁:=(note U R).mp h
 have h₂:=(note V Q).mp k
 have ap:Rep _ (A+B) _:=zr (zp (zp (zp (zp (zp (zp zm G) (NF.rep_fin G F)) (NF.rep_Gal G)) D) U) V)
 have am:Rep _ (A-B) _:=zr (zp (zp (zp (zp (zp (zp zm G) (NF.rep_fin G F)) (NF.rep_Gal G)) D) U) V)
 have ax:Rep _ (A*B) _:=zr (models_assumeProof ((ρ:((ρ:((_:((_:((_:((_:PUnit.{1})×(StationField)))×(Type 0)))×(Type 0)))×(Type 0)))×(ρ.1.1.2→ρ.1.2->Matrix ρ.2 ρ.2 ρ.1.1.1.2.K)))×(ρ.1.1.1.2→ρ.1.1.2->Matrix ρ.1.2 ρ.1.2 ρ.1.1.1.1.2.K)) (λ d=>Finite d.1.1.2) _ _ z.finite.out _ fin
   (zp (zp (zp (zp (zp (zp zm G) (NF.rep_fin G F)) (NF.rep_Gal G)) D) U) V))
 have rp:Rep _ (r+q) _:=zr (zp (zp (zp (zp C D) D) R) Q)
 have rm:Rep _ (r-q) _:=zr (zp (zp (zp (zp C D) D) R) Q)
 have rx:Rep _ (r*q) _:=zr (zp (zp (zp (zp (zp C D) D) D) R) Q)
 refine⟨(note ap rp).mpr ((h₁.and h₂).mono λ i x c=>?_),(note am rm).mpr ((h₁.and h₂).mono λ i x c=>?_),(note ax rx).mpr ((h₁.and h₂).mono λ i x c=>?_)⟩
 all_goals
   letI:=fin i
   letI:=ofFinite (L (ρ i))
 · exact (x.1 c).add (x.2 c)
 · exact (x.1 c).sub (x.2 c)
 · exact (x.1 c).mul (x.2 c)
lemma add (k:z.Note s q B):z.Note s (r+q) (A+B):=(zIh h k).1
lemma sub (k:z.Note s q B):z.Note s (r-q) (A-B):=(zIh h k).2.1
lemma mul (k:z.Note s q B):z.Note s (r*q) (A*B):=(zIh h k).2.2
set_option maxHeartbeats 3500000 in
private lemma zJh (t:Slot)(q:z.Pen p)(K:z.soil p)(a:Mode):(t≤ s->z.Note t r A)∧(z.Note s q A->(r-q).Sends K (z.ghost s))∧ (z.OkLocal A->(a.IsSep ∨ z.Coherent A)->r.Sends (z.berth s a) (z.berth s a)):=by
 refine zBh z p λ {_ W} m g f nn bb ff=>zx z.L _ (zs Type) λ L l=>zx s _ (zs Stamp) λ S v=>zx t _ (zs Stamp) λ H et=>zx a _ (zs Gauge) λ J ej=>
   have ma:=rep_arr (NF.rep_fin g f) (rep_arr (NF.rep_Gal g) (NF.rep_mat g l l))
   have b:Rep _ (z.rods p z.L z.L) _:=zt (zp (zp m l) l)
   have dK:Rep _ (z.parcel p z.L) _:=zt (zp m l)
   have atx:Rep _ (z.atlas p) _:=zr (zp (zp (zp (zp (zp zm g) nn) bb) ff) f)
   have atp:=jp (jp (jp g f) nn) bb
   zd A _ ma λ d _ i=>zd K _ (dK.reidx d) λ e _ j=>zd r _ ((zi b d).reidx e) λ u _ o=>zd q _ (((zi b d).reidx e).reidx u) λ it _ y=>zb ?_
 obtain⟨w,_,fin⟩:=reindex_of_eventually ((rep_finite ((((zi l d).reidx e).reidx u).reidx it)).mp z.finite.out)
 let ρ (i:Sample):=d (e (u (it (w i))))
 have C:=((((m.reidx d).reidx e).reidx u).reidx it).reidx w
 have D:=((((zi l d).reidx e).reidx u).reidx it).reidx w
 have E:=((((zi v d).reidx e).reidx u).reidx it).reidx w
 have G:=((((zi g d).reidx e).reidx u).reidx it).reidx w
 have F:=((((zi f d).reidx e).reidx u).reidx it).reidx w
 have U:=(((zi i e).reidx u).reidx it).reidx w
 have V:=((zi j u).reidx it).reidx w
 have R:=(zi o it).reidx w
 have Q:=zi y w
 let T (i:Sample):=(W (ρ i)).2 (W (ρ i)).1.1.1.2
 have Y:=((((zi et d).reidx e).reidx u).reidx it).reidx w
 have Z:=((((zi ej d).reidx e).reidx u).reidx it).reidx w
 have X:=((((zi atx d).reidx e).reidx u).reidx it).reidx w
 have P:=((((zi atp d).reidx e).reidx u).reidx it).reidx w
 let B:=ua103
 let ψ (i:Sample):(B×Type)×Stamp:=
   let e:=W (ρ i)
   ((⟨(((e.1.1.1.1.2,e.1.1.1.2),e.1.1.2),e.1.2),e.2 e.1.1.1.2⟩,L (ρ i)),S (ρ i))
 have ms:=models_assumeProof _ (λ d=>Finite d.1.1.2) _ (z.zCh s A) z.finite.out _ fin (zp (zp (zp C D) E) U)
 have h₁:=(show Tr _ (z.Note s r A) _ from zwp (zp ms R)).mp h
 refine⟨λ l=>?_,λ k=>?_,λ int co=>?_⟩
 · have h₂:=(rep_truth (Lift.rep_map₂ (λ x y:Stamp=>x≤ y) Y E)).mp l
   have mt:=models_assumeProof _ (λ d=>Finite d.1.1.2) _ (z.zCh t A) z.finite.out _ fin (zp (zp (zp C D) Y) U)
   have n:Tr _ (z.Note t r A) _:=zwp (zp mt R)
   refine n.mpr ((h₁.and h₂).mono λ i d c=>?_)
   letI:=fin i
   letI:=ofFinite (L (ρ i))
   exact (d.1 c).mono (c.room_part d.2)
 · rw [←Rod.pull_iff]
   have h₂:=(show Tr _ (z.Note s q A) _ from zwp (zp ms Q)).mp k
   have u:Rep _ (r-q) _:=zr (zp (zp (zp (zp C D) D) R) Q)
   have g:Rep w.stage (z.ghost (p:=p) s) (λ i=>(T i).ghost (I:=L (ρ i)) (S (ρ i))):=by
     first
     | exact zr (zp (zp C D) E)
     | refine zHh (a:=ψ) (F:=λ e=>e.1.1.2.Land e.1.2) (f:=λ e=>e.1.1.2.ghost e.2) _ ?_
       exact jp (jp (zFh _ P X) D) E
   have n:Tr _ (K≤(r-q).pull (z.ghost s)) _:=zwp (zp (zp (zp C D) V) (zr (zp (zp (zp (zp C D) D) u) g)))
   refine n.mpr ((h₁.and h₂).mono λ i d c x _=>?_)
   letI:=fin i
   letI:=ofFinite (L (ρ i))
   exact (d.1 c).agree (d.2 c) x
 · rw [←Rod.pull_iff]
   have it:Tr _ (z.OkLocal A) _:=zwp (zp (zp (zp (zp zm G) F) D) U)
   have ct:Tr _ (z.Coherent A) _:=zwp (zp (zp (zp (zp zm G) F) D) U)
   have sp:=rep_truth (Lift.rep_map₂ (λ x y:Fin 3=>x≤ y) (Lift.rep_map Gauge.shape (rep_std w.stage (⟨1,0⟩:Gauge))) (Lift.rep_map Gauge.shape Z))
   have h₂:=(it.mp int).and ((tr_or _ _ _ _ sp ct).mp co)
   have b:Rep w.stage (z.berth (p:=p) s a) (λ i=>(T i).berth (I:=L (ρ i)) (S (ρ i)) (J (ρ i))):=by
     first
     | exact zr (zp (zp (zp C D) E) Z)
     | refine zHh (a:=λ i=>(ψ i,J (ρ i))) (F:=λ e=>e.1.1.1.2.Land e.1.1.2) (f:=λ e=>e.1.1.1.2.berth e.1.2 e.2) _ ?_
       exact jp (jp (jp (zFh _ P X) D) E) Z
   have n:Tr _ (z.berth s a≤ r.pull (z.berth s a)) _:=zwp (zp (zp (zp C D) b) (zr (zp (zp (zp (zp C D) D) R) b)))
   refine n.mpr ((h₁.and h₂).mono λ i d c=>?_)
   letI:=fin i
   letI:=ofFinite (L (ρ i))
   exact (d.1 c).stable _ (d.2.1 _) (d.2.2.imp_right λ t=>t _)
lemma mono (l:t≤ s):z.Note t r A:=(zJh h t r z.earth .canon).1 l
lemma agree (k:z.Note s q A) (K):(r-q).Sends K (z.ghost s):=(zJh h s q K .canon).2.1 k
lemma stable (a:Mode)(int:z.OkLocal A)(co:a.IsSep ∨ z.Coherent A):r.Sends (z.berth s a) (z.berth s a):=(zJh h s r z.earth a).2.2 int co
end Note
end Params
end
section
section
variable{k₀:StationField}{p:Nat.Primes}{n:ℕ}{b:ℝ}
namespace Atlas
variable (A:Atlas k₀ p n b)
def polaris{I:Type}(s t:Stamp):A.Rod I I:=λ c:A.Chip=>(c.room s).polar (c.room t)•(LinearMap.id:(I->c.P.F)→ₗ[c.P.T] (I->c.P.F))
lemma polaris_comm{I:Type}(s t:Stamp)(r:A.Rod I I):Rod.comp (A.polaris s t) r=Rod.comp r (A.polaris s t):=by
 funext c
 let U:=(I->c.P.F)
 let g:U→ₗ[c.P.T] U:=r c
 let k:=(c.room s).polar (c.room t)
 change (k•(LinearMap.id:U→ₗ[c.P.T] U)).comp g=g.comp (k•LinearMap.id)
 apply LinearMap.ext
 intro x
 exact ((IsLocalization.linearMap_compatibleSMul (.powers c.P.pivot) c.P.F (I->c.P.F) (I->c.P.F)).map_smul g k x).symm
variable{A}{I:Type}{s t:Stamp}
private lemma zKh (h:A.SplitJoint s t)(c:A.Chip)(x:I->c.P.F):
   let k:=(c.room s).polar (c.room t)
   (x-k•x)∈lanes I (c.room s).ghost∧k•x∈lanes I (c.room t).ghost:=by
 refine⟨mem_lanes.mpr (λ i=>c.P.mem_I.mpr ?_),mem_lanes.mpr (λ i=>c.P.mem_I.mpr ?_)⟩
 · change c.P.atX (c.room s).code (x i-c.P.focusOn (c.room s).code (c.room t).code*x i)=0
   rw [map_sub,map_mul,(Fork.focus (h c)).1,one_mul,sub_self]
 change c.P.atX (c.room t).code (c.P.focusOn (c.room s).code (c.room t).code*x i)=0
 rw [map_mul,(Fork.focus (h c)).2,zero_mul]
private lemma zLh (h:A.SplitJoint s t):(A.polaris (I:=I) s t).pull (A.joint s t)=A.slit s t:=by
 funext c
 apply Submodule.ext
 intro x
 change ((c.room s).polar (c.room t)•(x:I->c.P.F))∈lanes I ((c.room s).lock (c.room t))↔(x:I->c.P.F)∈lanes I ((c.room s).slit (c.room t))
 rw [mem_lanes,mem_lanes]
 exact forall_congr' λ i=>Fork.lands (a:=x i) (h c)
end Atlas
end
namespace Params
variable [PrismAPI] (z:Params){p:HPrime}
open NSA.Pin21
open Transfer Transfer.Prog ShelfModel
private abbrev pc103 (p:HPrime)(s t:Slot):=extend (extend (zGh z p) s constV) t constV
def polaris (s t:Slot):z.Pen p:=(Image.mk (C:=z.pc103 p s t) (I:=z.rods p z.L z.L) (λ e=>let L:=e.1.1.2;(e.1.1.1.2 e.1.1.1.1.1.1.2).Rod L L) ⟨λ g=>zt (zp ((zGh z p).sound g.1.1) g.1.1.2)⟩).pick (λ e=>(e.1.1.1.2 e.1.1.1.1.1.1.2).polaris e.1.2 e.2)
lemma polaris_comm (s t)(r:z.Pen p):z.polaris s t*r=r*z.polaris s t:=by
 obtain⟨j,W,g⟩:=(z.pc103 p s t).ok
 have m:=(zGh z p).sound g.1.1
 have l:=g.1.1.2
 have u:Rep j (z.polaris (p:=p) s t) _:=zr ((z.pc103 p s t).sound g)
 have d:Rep j (z.rods p z.L z.L) _:=zt (zp m l)
 obtain⟨a,K,h⟩:=d.exists_rep r
 have X:Rep _ (z.polaris s t*r) _:=zr (zp (zp (zp (zp (m.reidx a) (zi l a)) (zi l a)) (zi u a)) h)
 have Y:Rep _ (r*z.polaris s t) _:=zr (zp (zp (zp (zp (m.reidx a) (zi l a)) (zi l a)) h) (zi u a))
 exact (X.eq_iff Y).mpr (of_forall λ i=>Atlas.polaris_comm _ (W (a i)).1.2 (W (a i)).2 (K i))
variable{z}{s t:Slot}
namespace SplitJoint
open Land
variable (h:z.SplitJoint s t p){c:z.Cell p}
include h
set_option maxHeartbeats 2800000 in
private lemma zMh:(∀{c:z.Cell p}(x:z.yarn c),Params.Land.Holds (z.ghost s) (x-(z.polaris s t).hit x)∧ Params.Land.Holds (z.ghost t) ((z.polaris s t).hit x))∧ (z.polaris s t).pull (z.joint (p:=p) s t)=z.slit s t:=by
 obtain⟨j,W,g⟩:=(z.pc103 p s t).ok
 have m:=(zGh z p).sound g.1.1
 have l:=g.1.1.2
 have d:=g.1.1.1
 have C:Models _ (zAh z p) _:=zp (zp (zp (zp (zp zm d.1.1.1.1.2) d.1.1.1.2) d.1.1.2) d.1.2) d.2
 have S:=g.1.2
 have H:=g.2
 have u:Rep j (z.polaris (p:=p) s t) _:=zr ((z.pc103 p s t).sound g)
 have E:Tr j (z.SplitJoint s t p) _:=zwp (zp (zp C S) H)
 have Ga:Rep j (z.ghost (p:=p) s) _:=zr (zp m S)
 have Gb:Rep j (z.ghost (p:=p) t) _:=zr (zp m H)
 have joint:Rep j (z.joint (p:=p) s t) _:=zr ((z.pc103 p s t).sound g)
 have slit:Rep j (z.slit (p:=p) s t) _:=zr ((z.pc103 p s t).sound g)
 refine⟨λ{c} x=>?_,?_⟩
 · have v:Rep _ (z.chip p) _:=zt C
   obtain⟨r,Y,y⟩:=v.exists_rep c
   have b:Rep _ (z.vec c z.L) _:=zt (zp (zp (C.reidx r) y) (zi l r))
   obtain⟨rt,X,k⟩:=b.exists_rep x
   have M:=(m.reidx r).reidx rt
   have D:=(zi l r).reidx rt
   have A:=y.reidx rt
   have Z:Rep _ ((z.polaris s t).hit x) _:=zr (zp (zp (zp (zp M D) ((zi u r).reidx rt)) A) k)
   have R:Rep _ (x-(z.polaris s t).hit x) _:=zr (zp (zp (zp M A) k) Z)
   have T:Tr _ (Params.Land.Holds (z.ghost s) (x-(z.polaris s t).hit x)) _:=zwp (zp (zp (zp M A) ((Ga.reidx r).reidx rt)) R)
   have U:Tr _ (Params.Land.Holds (z.ghost t) ((z.polaris s t).hit x)) _:=zwp (zp (zp (zp M A) ((Gb.reidx r).reidx rt)) Z)
   have re{j:Stage}{p:Sample->Prop}(r:Reidx j)(v:Filter.Eventually p (NSA.base j)):Filter.Eventually (λ i=>p (r i)) (NSA.base r.stage):=(Filter.eventually_congr (r.eqv.mono λ _ e=>iff_of_eq (congrArg p e))).mpr v
   have j:=re rt (re r (E.mp h))
   exact⟨T.mpr (j.mono λ i l=>(Atlas.zKh l (Y (rt i)) (X i)).1),U.mpr (j.mono λ i l=>(Atlas.zKh l (Y (rt i)) (X i)).2)⟩
 · have M:Rep _ ((z.polaris s t).pull (z.joint (p:=p) s t)) _:=zr (zp (zp (zp m l) u) joint)
   exact (M.eq_iff slit).mpr ((E.mp h).mono λ i e=>Atlas.zLh (I:=(W i).1.1.2) e)
lemma residue (x:z.yarn c):Params.Land.Holds (z.ghost s) (x-(z.polaris s t).hit x):=((zMh h).1 x).1
lemma residue' (x:z.yarn c):Params.Land.Holds (z.ghost t) ((z.polaris s t).hit x):=((zMh h).1 x).2
lemma pull_polaris:(z.polaris s t).pull (z.joint (p:=p) s t)=z.slit s t:=(zMh h).2
lemma sends_polaris:(z.polaris (p:=p) s t).Sends (z.plain s) (z.freejoint s t):=by
 intro _ x hx
 refine holds_inf.mpr ⟨?_,(h.residue' x).mono (z.ghost_le ..)⟩
 simpa using hx.sub ((h.residue x).mono (z.ghost_le ..))
lemma sends_sum:(z.polaris (p:=p) s t+z.polaris t s).Sends (z.joint s t) (z.joint s t):=by
 intro _ x hx;rw [Rod.add_hit]
 have d:(Params.Land.Holds (z.ghost s ⊓z.ghost t) (x-((z.polaris s t).hit x+(z.polaris t s).hit x))):=by
   rw [holds_inf]
   constructor
   · rw [←sub_sub];exact (h.residue x).sub (h.swap.residue' x)
   · rw [add_comm,←sub_sub];exact (h.swap.residue x).sub (h.residue' x)
 simpa using hx.sub (d.mono (by rw [h.joint_eq];exact le_sup_right))
lemma slit_fill:z.slit (p:=p) s t≤ z.ghost s ⊔(z.joint s t ⊓z.ghost t):=by
 rw [←h.pull_polaris,le_iff]
 intro _ x hx
 exact holds_sup.mpr ⟨_,_,h.residue x,holds_inf.mpr ⟨(z.polaris s t).from_pull _ hx,h.residue' x⟩,sub_add_cancel ..⟩
lemma polaris_onto:z.freejoint (p:=p) s t≤ z.joint s t ⊔(z.polaris s t).send (z.plain s):=by
 rw [le_iff]
 intro _ x hx
 obtain⟨xs,xt⟩:=holds_inf.mp hx
 rw [z.plain_eq,holds_sup] at xt
 obtain⟨a,b,ea,tb,rfl⟩:=xt
 have ja:=ea.mono (z.earth_joint s t)
 have bs:(Params.Land.Holds (z.plain s) b):=by simpa using xs.sub (ja.mono (z.joint_plain ..))
 have jb:=holds_inf.mpr ⟨h.residue b,tb.sub (h.residue' b)⟩
 exact holds_sup.mpr ⟨_,_,ja.add (jb.mono (by rw [h.joint_eq];exact le_sup_right)),(z.polaris s t).into _ bs,by abel⟩
lemma polaris_mono{a b}(l:a≤ s)(m:b≤ t)(g:z.SplitJoint a b p) (K):(z.polaris (p:=p) s t-z.polaris a b).Sends K (z.joint a b):=by
 intro _ x _;rw [Rod.sub_hit,g.joint_eq]
 refine Holds.mono (holds_inf.mpr ⟨?_,?_⟩) le_sup_right
 · convert (g.residue x).sub ((h.residue x).mono (z.ghost_mono l)) using 1
   abel
 · exact ((h.residue' x).mono (z.ghost_mono m)).sub (g.residue' x)
end SplitJoint
end Params
end
end RankCircuits.Square
namespace RankCircuits.Square
open NSA Growth NumberField WPrism
open HX Filter Params
variable [PrismAPI]
class Fair (z:Boat):Prop extends
   SectionPage z.toPlates,ColdPage z.toPlates,PlusPage z.toPlates where
 sharp_eq:z.sharp=z.G
 space:z.roomy=true
 unit_pos:0<z.unit
 dim_strip{x}:z.Strip x->(z.v x).dim=z.unit*z.G.res x
 under{x}:z.Strip x->∀{p},z.red₂ p (z.v x)≤ z.master p
 hot_le{p}(X:z.soil p):z.hot X≤ z.master p
 hotPair_le{p}(X:z.ground p):z.hotPair X≤ (z.master p).prod (z.master p)
 dim_hot{p}:z.Has p->∀{X:z.soil p},z.sea≤ X→ (AlmostEq z.G.v (((z.hot X).dim/z.unit).val) (z.vol z.sea (X ⊓z.earth)))
 dim_hotPair{p}:z.Has p->∀{X:z.ground p},z.sea≤ X→ (AlmostEq z.G.v (((z.hotPair X).dim/z.unit).val) (z.vol z.sea (X ⊓z.earth)))
 hot_sea{p}:z.Has p->z.hot (p:=p) z.sea= ⊥
 hot_earth{p}:z.Has p->z.hot (p:=p) z.earth=z.master p
 color_iff{p o}{x:z.Bit o}:z.Has p->∀{X:z.soil p},z.sea≤ X→ ((z.master p).contains (x))→ (((z.hot X).contains (x))↔∀ᶠ ω in z.germ p o,(Square.Params.Land.Holds X (ω.color x)))
 pair_color_iff{p o}{x y:z.Bit o}:z.Has p->∀{X:z.ground p},z.sea≤ X→ ((z.master p).contains (x))->((z.master p).contains (y))→ (((z.hotPair X).contains (x.pair y))↔∀ᶠ ω in z.germ p o,(Square.Params.Land.Holds X (z.zip (ω.color x) (ω.color y))))
 color_add{p o}{x y:z.Bit o}:z.Has p→ ((z.master p).contains (x))->((z.master p).contains (y))→ ∀ᶠ ω in z.germ p o,(Square.Params.Land.Holds z.sea (ω.color (x+y)-(ω.color x+ω.color y)))
 hot_roll{p o}{x:z.Bit o}{d:z.Pulse p}{t}:z.Has p->z.Plays d t->∀{X:z.soil p},z.sea≤ X->((z.master p).contains (x))→ (((z.hot X).contains (x.roll t))↔((z.hot ((z.time d).pull X)).contains (x)))
 clears{p x}{j:(fixed Nat)}:z.Has p->z.Strip x->j≤ z.countMaster p->(AlmostLE z.G.v x (z.fare p j))→ z.red₂ p (z.v x) ⊓z.hot (p:=p) (z.crates j)= ⊥
 color_track{p x y A o}{i:z.Bit o}:z.Has p->z.Pass x y A→ ((z.master p).contains (i))->((z.master p).contains (z.H.act (z.track A) i))→ ∀ᶠ ω in z.germ p o,(Square.Params.Land.Holds z.sea ((z.nib A).hit (ω.color i)-ω.color (z.H.act (z.track A) i)))
 color_prune{p o}{U:z.H.Zone z.w}{i:z.Bit o}:z.Has p->U≤ z.master p->((U).contains (i))→ ∀f:IPred (z.k.fin p),∃j,(U).contains j∧ ∀ᶠ ω in z.germ p o,(Square.Params.Land.Holds z.sea ((z.prune (z.placeFlag f)).hit (ω.color i)-ω.color j))
 monochrome{p s x}:z.Has p->(z.Live s ∨ z.Extra s)->z.Width x→ z.red₂ p (z.ev s x).ker.zone≤ z.hot (p:=p) (z.ghost s ⊔z.sea)
 duplex{p s x y A o}{i j:z.Bit o}:z.Has p->z.Live s->z.Width x->z.Width y->z.CheapB A→ ((z.red₂ p (z.MM s x y A)).contains (i.pair j))→ ∀{r:z.Pen p}{e},z.Note s r (z.atPrime p A)→ ((z.stroke e).pen*r).Sends (z.plain s) (z.plain s)→
     ∀ᶠ ω in z.germ p o,(Square.Params.Land.Holds ((z.stroke e).pen.pull ((Square.Params.Wind.blow (z.stroke 8) (z.plain s)))) (r.hit (ω.color i)-ω.color j))
namespace Boat
export Fair (sharp_eq space unit_pos dim_strip under hot_le hotPair_le dim_hot dim_hotPair
 hot_sea hot_earth color_iff pair_color_iff color_add hot_roll clears color_track color_prune
 monochrome duplex)
variable (z:Boat) [Fair z]
example:SectionPage z.toPlates:=inferInstance
example:z.roomy=true:=z.space
variable{p:HPrime}
lemma color_zero{o}(hp:z.Has p):∀ᶠ ω in z.germ p o,(Square.Params.Land.Holds z.sea (ω.color 0)):=(z.color_iff hp le_rfl (Zone.zero_mem _)).mp (Zone.zero_mem _)
lemma color_sub{o}{x y:z.Bit o}(hp:z.Has p) (m:((z.master p).contains (x)))(n:((z.master p).contains (y))):∀ᶠ ω in z.germ p o,(Square.Params.Land.Holds z.sea (ω.color (x-y)-(ω.color x-ω.color y))):=by
 filter_upwards [z.color_add hp (Zone.sub_mem _ m n) n] with ω h
 rw [sub_add_cancel] at h
 rw [sub_sub_eq_add_sub]
 simpa using z.sea.holds_zero.sub h
lemma hot_mono (hp:z.Has p){X Y:z.soil p}(h:z.sea≤ X)(l:X≤ Y):z.hot X≤ z.hot Y:=by
 intro _ x hx
 have m:=z.hot_le _ hx
 exact (z.color_iff hp (h.trans l) m).mpr (((z.color_iff hp h m).mp hx).mono (λ _ hm=>hm.mono l))
lemma hot_inf (hp:z.Has p){X Y:z.soil p}(h:z.sea≤ X)(k:z.sea≤ Y):z.hot (X ⊓Y)=z.hot X ⊓z.hot Y:=by
 have l:=le_inf h k
 refine le_antisymm (le_inf (z.hot_mono hp l inf_le_left) (z.hot_mono hp l inf_le_right)) ?_
 intro _ x hx
 rw [Zone.mem_inf] at hx
 have m:=z.hot_le _ hx.1
 simpa [z.color_iff hp l m,z.color_iff hp h m,z.color_iff hp k m,eventually_and] using hx
lemma gap_hot (hp:z.Has p){X Y:z.soil p} (h:z.sea≤ X)(l:X≤ Y)(k:Y≤ X ⊔z.earth):(AlmostEq z.G.v ((((z.hot Y).dim-(z.hot X).dim)/z.unit).val) (z.vol X Y)):=by
 rw [sub_div]
 have t:=z.dim_hot hp (h.trans l)
 rw [←z.vol_add (link_ground le_rfl (le_inf (h.trans l) Land.sea_earth) (inf_le_right.trans le_sup_right)) (le_inf h Land.sea_earth) (inf_le_inf_right _ l),vol_trim l k] at t
 exact WdB103.gapDiff t (z.dim_hot hp h)
end Boat
end RankCircuits.Square
namespace RankCircuits.Square
open NSA Growth NumberField WPrism
section
section
variable{k₀:StationField}{p:Nat.Primes}{n:ℕ}{b:ℝ}
namespace Atlas
variable (A:Atlas k₀ p n b)
lemma spring_chip (s:Stamp)(q:ℕ) (e:(s.notch n q).m n=min (s.m n) (max q 1))(c:A.Chip):(c.room (s.notch n q)).ghost=(c.room s).spring q:=by
 rw [Cabin.ghost,Cabin.code,Cabin.spring]
 have j:(c.room (s.notch n q)).j=(c.room s).j:=rfl
 rw [j]
 by_cases l:c.Lit s
 · rw [Chip.room_on (s:=s.notch n q) l,e,Chip.room_on l]
 · rw [Chip.room_off (s:=s.notch n q) l,Chip.room_off l,Nat.zero_min]
def trim{I J:Type}[Fintype I] (s:Stamp)(f:J->Gal(k₀.K/ℚ)->k₀.K) (l:I->J)(k:I→ℤ):A.Rod I I:=λ c=>(c.room s).trimNib f l k
set_option maxHeartbeats 820000 in
private lemma zNh [PrismAPI]{I J:Type}[Fintype I]{s:Stamp} {f:J->Gal(k₀.K/ℚ)->k₀.K}{l:I->J}{k:I→ℤ} {M N:Matrix I I ℤ}{h q:ℕ}{r:A.Rod I I} (u:UniversalOrder M N l k h)(v:∀a,TensorUnit p (f a)) (w:∀c:A.Chip,(c.room s).Letter (r c) (Cabin.whirl f l k)) (y:(s.notch n q).m n=min (s.m n) (max q 1))
 (t:(s.notch n (q+h)).m n=min (s.m n) (max (q+h) 1)):
 landLe (A.ghost (s.notch n q)) (Rod.pull (Rod.comp (A.nib (M.map (Int.castRingHom k₀.K))) (Rod.comp (A.trim s f l k) (Rod.comp r (A.nib (N.map (Int.castRingHom k₀.K)))))) (A.ghost (s.notch n (q+h)))):=by
 intro c
 simp only [ghost,Rod.pull,spring_chip A s q y c,spring_chip A s _ t c]
 exact Cabin.boost_ghost _ u v q (w c)
end Atlas
end
namespace Params
variable [PrismAPI] (z:Params){p:HPrime}
open NSA.Pin21 ShelfModel Transfer Transfer.Prog NF Filter
variable{J:Obj.{0}}(f:Arr J (Arr z.k.Gal z.k.K))(l:Arr z.L J)(k:Arr z.L (fixed ℤ))
private abbrev cx (s:Slot)(p:HPrime):=extend (extend (extend (hold (extend (zGh z p) J constV) z.finite.out (q:=λ t=>Finite t.1.2) ⟨λ g=>rep_finite g.1.2⟩) f (a:=λ t=>let K:=t.val.1.1.1.1.1.1.2.K;t.val.2->Gal(K/ℚ)->K) ⟨λ g=>let a:=g.1.1.1.1.1.1.2;rep_arr g.2 (rep_arr (rep_Gal a) (rep_K a))⟩)
   l (a:=λ e=>e.1.val.1.2->e.1.val.2) ⟨λ g=>rep_arr g.1.1.2 g.1.2⟩) s constV
private abbrev cy (s:Slot)(p:HPrime):=extend (cx z f l s p) k (a:=λ e=>e.1.1.1.val.1.2→ℤ) ⟨λ g=>rep_arr g.1.1.1.1.2 (zs ℤ)⟩
def trim (s:Slot)(p:HPrime)(f:Arr J (Arr z.k.Gal z.k.K))(l:Arr z.L J)(k:Arr z.L (fixed ℤ)):z.Pen p:=(Image.mk (C:=cy z f l k s p) (I:=z.rods p z.L z.L) (λ e=>let t:=e.1.1.1.1.val.1;(t.1.2 t.1.1.1.1.2).Rod t.2 t.2)
   ⟨λ g=>let a:=g.1.1.1.1.1;zt (zp (I:=fixed Type) (A:=λ _=>Type) ((zGh z p).sound a) a.2)⟩).pick
   (λ e=>let u:=e.1.1.1.1;let t:=u.val.1;letI:=u.property;letI:=ofFinite t.2;(t.1.2 t.1.1.1.1.2).trim e.1.2 e.1.1.1.2 e.1.1.2 e.2)
def antiskew (k:Arr z.L (fixed ℤ)):Arr z.L (fixed ℤ):=-k
set_option maxHeartbeats 2900000 in
private lemma zOh (s p t a):z.trim s p f l k*z.trim s p f l (z.antiskew k)=1∧ (z.trim s p f l k).Sends (z.berth t a) (z.berth t a):=by
 obtain⟨j,W,h⟩:=(extend (extend (z.cy f l k s p) t constV) a constV).ok
 have u:=h.1.1
 have d:=u.1.1.1.1.1
 have l':=d.2
 have m:=(zGh z p).sound d
 have x:Rep _ (z.trim s p f l k) _:=zr ((z.cy f l k s p).sound u)
 have y:Rep _ (z.trim s p f l (z.antiskew k)) _:=zr (zp ((z.cx f l s p).sound u.1) (rep_arrLift l' (λ a b:ℤ=>-a) u.2 u.2))
 have o:Rep _ (1:z.Pen p) _:=zr m
 have v:Rep _ (z.trim s p f l k*z.trim s p f l (z.antiskew k)) _:=zr (zp (zp (zp (zp m l') l') x) y)
 refine⟨(v.eq_iff o).mpr (of_forall λ i=>?_ ),?_⟩
 · letI:=(W i).1.1.1.1.1.1.property
   letI:=ofFinite (W i).1.1.1.1.1.1.val.1.2
   funext c
   exact Cabin.trim_cancel ..
 rw [←Rod.pull_iff]
 let E i:=(W i).1.1.1.1.1.1.val.1
 have B:Rep j (z.berth (p:=p) t a) (λ i=>((E i).1.2 (E i).1.1.1.1.2).berth (I:=(E i).2) (W i).1.2 (W i).2):=by
   first
   | exact zr (zp (zp m h.1.2) h.2)
   | have g:=d.1.1.1.1.1.2
     have q:=d.1.1.1.1.2
     have n:=d.1.1.1.2
     have b:=d.1.1.2
     have k:Rep _ (z.atlas p) _:=zr (zp (zp (zp (zp (zp zm g) n) b) d.1.2) q)
     let Y:=ua103
     let A (i):Y:=let t:=(E i).1;⟨(((t.1.1.1.1.2,t.1.1.1.2),t.1.1.2),t.1.2),t.2 t.1.1.1.2⟩
     refine zHh (a:=λ i=>(((A i,(E i).2),(W i).1.2),(W i).2)) (F:=λ e=>e.1.1.1.2.Land e.1.1.2) (f:=λ e=>e.1.1.1.2.berth e.1.2 e.2) _ ?_
     exact jp (jp (jp (zFh _ (jp (jp (jp g q) n) b) k) l') h.1.2) h.2
 have c:Tr _ (z.berth t a≤(z.trim s p f l k).pull (z.berth t a)) _:=zwp (zp (zp m B) (zr (zp (zp (zp m l') x) B)))
 refine c.mpr (of_forall λ i c=>?_)
 letI:=(W i).1.1.1.1.1.1.property
 letI:=ofFinite (E i).2
 exact Cabin.trim_preserves ..
lemma trim_cancel (s p):z.trim s p f l k*z.trim s p f l (z.antiskew k)=1:=(z.zOh f l k s p s .canon).1
lemma trim_preserves (s p t a):(z.trim s p f l k).Sends (z.berth t a) (z.berth t a):=(z.zOh f l k s p t a).2
variable{f}(hu:∀j,z.k.TensorUnit p (f j))
include hu
omit [PrismAPI] in
set_option maxHeartbeats 1450000 in
lemma whirl_ok:z.OkLocal (z.atPrime p (z.spin f l k)):=by
 let c:=extend (extend (extend (extend start z.k constV) p constV) z.L constV) J constV
 let e:=extend c f (a:=λ t=>let K:=t.1.1.1.2.K;t.2->Gal(K/ℚ)->K) ⟨λ g=>rep_arr g.2 (rep_arr (rep_Gal g.1.1.1.2) (rep_K g.1.1.1.2))⟩
 let h:=extend e l (a:=λ t=>t.1.1.2->t.1.2) ⟨λ g=>rep_arr g.1.1.2 g.1.2⟩
 obtain⟨j,W,u⟩:=(extend h k (a:=λ t=>t.1.1.1.2→ℤ) ⟨λ g=>rep_arr g.1.1.1.2 (zs ℤ)⟩).ok
 let F0 i:=(W i).1.1.2
 have G:=u.1.1.1.1.1.1.2
 have Q:=u.1.1.1.1.1.2
 have L:=u.1.1.1.1.2
 have N:=u.1.1.1.2
 have F:=u.1.1.2
 have T:=u.1.2
 have D:=u.2
 have A:=rep_arr (rep_Gal G) (rep_K G)
 have Y:Rep _ (z.spin f l k) _:=zr (zp (zp (zp (zp (zp (zp zm G) L) N) F) T) D)
 have V:=rep_iconst (rep_fin G Q) (rep_arr (rep_Gal G) (rep_mat G L L)) Y
 have J':=(tr_all _ _ (λ i=>z.k.TensorUnit p (f i)) (λ i a=>TensorUnit ((W i).1.1.1.1.1.2) (F0 i a)) N (λ _ w _ g=>zwp (zp (zp (zp zm (zi G w)) (zi Q w)) (rep_ieval (N.reidx w) (A.reidx w) (F.reidx w) g)))).mp hu
 have x:Tr _ (z.OkLocal (z.atPrime p (z.spin f l k))) _:=zwp (zp (zp (zp (zp zm G) Q) L) V)
 exact x.mpr (J'.mono λ i a v σ b c=>Cabin.whirl_ok _ _ a σ b c v)
set_option maxHeartbeats 4000000 in
lemma boost_ghost{A B h}(uh:z.HasOrder A B l k h) (s){r} (w:z.Note s r (z.atPrime p (z.spin f l k))) (q):(z.nib (z.fromInt A) * (z.trim s p f l k*(r*z.nib (z.fromInt B)))).Sends (z.ghost (z.notch s q)) (z.ghost (z.notch s (q+h))):=by
 rw [←Rod.pull_iff]
 let e:=z.cy f l k s p
 obtain⟨j,W,g⟩:=(extend (extend e h constV) q constV).ok
 have b:=g.1.1.1.1.1.1.1
 have m:=(zGh z p).sound b
 have c:Rep j z.intSquare _:=zt (zp zm b.2)
 have a:Rep j (z.rods p z.L z.L) _:=zt (zp m b.2)
 obtain⟨i,X,x⟩:=c.exists_rep A
 obtain⟨o,Y,y⟩:=(c.reidx i).exists_rep B
 obtain⟨v,R,r'⟩:=(a.reidx (i.comp o)).exists_rep r
 let ι:=i.comp (o.comp v)
 have u:=e.ext g.1.1 ι
 have d:=u.1.1.1.1.1
 let Z i:=(W (ι i)).1.1
 let E i:=(Z i).1.1.1.1.val.1
 let F0 i:=(Z i).1.1.1.2
 have G:=d.1.1.1.1.1.2
 have Q:=d.1.1.1.1.2
 have L:=d.2
 have N:=u.1.1.1.1.2
 have F:=u.1.1.1.2
 have T:=u.1.1.2
 have D:=u.2
 have Ga:=rep_arr (rep_Gal G) (rep_K G)
 have Y:Rep _ (z.spin f l k) _:=zr (zp (zp (zp (zp (zp (zp zm G) L) N) F) T) D)
 have V:=rep_iconst (rep_fin G Q) (rep_arr (rep_Gal G) (rep_mat G L L)) Y
 have J':=(tr_all _ _ (λ i=>z.k.TensorUnit p (f i)) (λ i a=>TensorUnit ((E i).1.1.1.1.2) (F0 i a)) N (λ _ w _ g=>zwp (zp (zp (zp zm (zi G w)) (zi Q w)) (rep_ieval (N.reidx w) (Ga.reidx w) (F.reidx w) g)))).mp hu
 have S:=u.1.2
 have M:=(zGh z p).sound d
 have ν:=d.1.1.1.2
 have β:=d.1.1.2
 have μ:=d.1.2
 have α:Rep _ (z.atlas p) _:=zr (zp (zp (zp (zp (zp zm G) ν) β) μ) Q)
 have δ:=jp (jp (jp G Q) ν) β
 let U:=ua103
 let P (i):U:=let t:=(E i).1;⟨(((t.1.1.1.1.2,t.1.1.1.2),t.1.1.2),t.1.2),t.2 t.1.1.1.2⟩
 have fin:=λ i=>(Z i).1.1.1.1.property
 have H:=g.1.2.reidx ι
 have K:=g.2.reidx ι
 have x':=x.reidx (o.comp v)
 have y':=zi y v
 have h':Tr _ (z.HasOrder A B l k h) _:=zwp (zp (zp (zp (zp (zp (models_assumeProof (Σ _:(Σ _:Unit,Type),Type) (λ t=>Finite t.1.2) _ _ z.finite.out (λ i=>⟨⟨(),(E i).2⟩,(Z i).1.1.1.1.val.2⟩) fin (zp (zp zm L) N)) x') y') T) D) H)
 have w':Tr _ (z.Note s r (z.atPrime p (z.spin f l k))) _:=zwp (zp (models_assumeProof _ (λ t=>Finite t.1.1.2) _ (z.zCh s (z.atPrime p (z.spin f l k))) z.finite.out _
   fin (zp (zp M S) V)) r')
 have nib' {a:z.mat}{X:∀i,Matrix (E i).2 (E i).2 (P i).1.1.1.1.K}(t:Rep v.stage a X):Rep v.stage (z.nib (p:=p) a) (λ i=>letI:=fin i;letI:=ofFinite (E i).2;(P i).2.nib (X i)):=by
   exact zr (models_assumeProof
     ((e:(Σ _:(Σ t:(Σ _:(Σ _:(Σ _:(Σ _:Unit,StationField),Nat.Primes),ℕ),ℝ),
      ∀ p:Nat.Primes,Atlas t.1.1.1.2 p t.1.2 t.2),Type))×Matrix e.2 e.2 e.1.1.1.1.1.2.K)
     (fun v=>Finite v.1.2) _
     (zu (zu (zAh z p) (fun _=>Type) z.L) (fun e=>Matrix e.2 e.2 e.1.1.1.1.1.2.K) a)
     z.finite.out (fun i=>⟨E i,X i⟩) fin (zp M t))
 have ghost' {a:fixed ℕ}{X:Sample→ℕ}(t:Rep v.stage a X):Rep v.stage (z.ghost (p:=p) (z.notch s a)) (λ i=>(P i).2.ghost (I:=(E i).2) ((Z i).1.2.notch (E i).1.1.1.2 (X i))):=by
   have n:=Lift.rep_map₂ (λ p:Stamp×ℕ=>p.1.notch p.2) (jp S ν) t
   first
   | exact zr (zp M n)
   | refine zHh (a:=λ i=>((P i,(E i).2),(Z i).1.2.notch (E i).1.1.1.2 (X i))) (F:=λ e=>e.1.1.2.Land e.1.2) (f:=λ e=>e.1.1.2.ghost e.2) _ ?_
     exact jp (jp (zFh _ δ α) L) n
 have l₁:Rep _ (z.fromInt A) _:=zr (zp (zp (zp zm L) G) x')
 have l₂:Rep _ (z.fromInt B) _:=zr (zp (zp (zp zm L) G) y')
 have a₁:=nib' l₁
 have a₂:=nib' l₂
 have t:Rep _ (z.trim s p f l k) _:=zr (e.sound u)
 have b:Rep _ (r*z.nib (z.fromInt B)) _:=zr (zp (zp (zp (zp M L) L) r') a₂)
 have d:Rep _ (z.trim s p f l k*(r*z.nib (z.fromInt B))) _:=zr (zp (zp (zp (zp M L) L) t) b)
 have a:Rep _ (z.nib (z.fromInt A)*(z.trim s p f l k*(r*z.nib (z.fromInt B)))) _:=zr (zp (zp (zp (zp M L) L) a₁) d)
 have pp:Rep v.stage ((z.nib (z.fromInt A)*(z.trim s p f l k*(r*z.nib (z.fromInt B)))).pull (z.ghost (z.notch s (q+h)))) _:=zr (zp (zp (zp M L) a) (ghost' (pa K H)))
 have m:Tr _ (z.ghost (z.notch s q)≤(z.nib (z.fromInt A)*(z.trim s p f l k*(r*z.nib (z.fromInt B)))).pull (z.ghost (z.notch s (q+h)))) _:=zwp (zp (zp M (ghost' K)) pp)
 have nm{a:fixed ℕ}{X:Sample→ℕ}(t:Rep v.stage a X):=((Lift.rep_map₂ Stamp.m (Lift.rep_map₂ (λ p:Stamp×ℕ=>p.1.notch p.2) (jp S ν) t) ν).eq_iff (pmin (Lift.rep_map₂ Stamp.m S ν) (pmax t (po _)))).mp (z.notch_m s a)
 exact m.mpr (((((h'.mp uh).and J').and (w'.mp w)).and (nm K)).and (nm (pa K H)) |>.mono λ i r=>letI:=fin i;letI:=ofFinite (E i).2
            Atlas.zNh (P i).2 (I:=(E i).2) (s:=(Z i).1.2) (f:=F0 i) (r:=R i) r.1.1.1.1 r.1.1.1.2 r.1.1.2 r.1.2 r.2)
end Params
end
section
namespace Params
variable (z:Params){p:HPrime}
def Tax (a b:Mode)(A:z.localMat p):=z.OkLocal (z.vertical p (z.powMat p (a.shift-b.shift)) * A)
lemma OK.integralMsg{z A}(h:OK z A) (p):z.OkLocal (z.vertical p A):=z.okLocal_vertical.mpr (h.integralAt p)
lemma integralMsg_one (p):z.OkLocal (p:=p) 1:=OkLocal.one
variable{a b d:Mode}{A B:z.localMat p}
open NF FlightRep Filter ShelfModel Pin27
lemma integralMsg_add (h:z.OkLocal A)(k:z.OkLocal B):z.OkLocal (A+B):=OkLocal.add h k
lemma integralMsg_mul (h:z.OkLocal A)(k:z.OkLocal B):z.OkLocal (A*B):=OkLocal.mul h k
lemma mulmsg_assoc (A B C:z.localMat p):(A*B)*C=A*(B*C):=table_assoc A B C
set_option maxHeartbeats 1400000 in
private lemma zPh (A:z.localMat p):A*0=0:=by
 obtain⟨j,K,N,q,X,_,_,h,l,m,u,_,_,d⟩:=getL z p A A A
 have t:=rep_matrixZero h l l
 have o:=rep_iconst (rep_fin h m) (rep_arr (rep_Gal h) (rep_mat h l l)) (rep_iconst (rep_Gal h) (rep_mat h l l) t)
 apply ((loc h l m u o z.finite.out d).eq_iff o).mpr
 apply of_forall
 intro i
 letI:=d i
 letI:=ofFinite (N i)
 exact mul_zero (X i)
lemma tax_zero (a b):z.Tax (p:=p) a b 0:=by
 rw [Tax,z.zPh]
 exact OkLocal.zero
lemma tax_ok (h:z.OkLocal A)(l:b.shift≤ a.shift):z.Tax a b A:=by
 obtain⟨j,F,r⟩:=exists_rep_hy (a.shift-b.shift)
 have k:=phnat (α:=ℤ) (Lift.rep_map Int.toNat r)
 have t:a.shift-b.shift=(hnatCast (Lift.map Int.toNat (a.shift-b.shift)):fixed ℤ):=by
   apply (r.eq_iff k).mpr
   exact ((ple (rep_std j (0:ℤ)) r).mp (sub_nonneg.mpr l)).mono λ i hi=>(Int.toNat_of_nonneg hi).symm
 rw [Tax,t]
 exact OkLocal.mul (OkLocal.depth _) h
lemma tax_twist (a e):z.Tax a (a.twist e) (z.vertical p (z.powMat p e)):=by
 rw [Tax,←vertical_mul,←z.powMat_add,Mode.shift_twist,
   show a.shift-(a.shift+e) + e=0 by abel,powMat_zero,vertical_one]
 exact z.integralMsg_one p
variable{z}
set_option maxHeartbeats 1400000 in
private lemma zQh (X A B:z.localMat p):X*(A+B)=X*A+X*B:=by
 obtain⟨j,K,N,q,P,Q,R,h,l,m,u,v,w,d⟩:=getL z p X A B
 have a:=loc h l m u v z.finite.out d
 have b:=loc h l m u w z.finite.out d
 apply ((loc h l m u (addL h l m v w) z.finite.out d).eq_iff (addL h l m a b)).mpr
 apply of_forall
 intro i
 letI:=d i
 letI:=ofFinite (N i)
 exact mul_add (P i) (Q i) (R i)
lemma Tax.add (h:z.Tax a b A)(k:z.Tax a b B):z.Tax a b (A+B):=by
 rw [Tax,zQh]
 exact OkLocal.add h k
set_option maxHeartbeats 1400000 in
private lemma zRh (X A:z.localMat p):X*(-A)= -(X*A):=by
 obtain⟨j,K,N,q,P,Q,_,h,l,m,u,v,_,d⟩:=getL z p X A A
 have a:=loc h l m u v z.finite.out d
 apply ((loc h l m u (negL h l m v) z.finite.out d).eq_iff (negL h l m a)).mpr
 apply of_forall
 intro i
 letI:=d i
 letI:=ofFinite (N i)
 exact mul_neg (P i) (Q i)
lemma Tax.neg (h:z.Tax a b A):z.Tax a b (-A):=by
 rw [Tax,zRh]
 exact OkLocal.neg h
lemma Tax.mul (h:z.Tax b d A)(k:z.Tax a b B):z.Tax a d (A*B):=by
 rw [Tax,show a.shift-d.shift=b.shift-d.shift+(a.shift-b.shift) by abel,powMat_add,vertical_mul,z.mulmsg_assoc,←z.mulmsg_assoc _ A _,z.powComm _ A,z.mulmsg_assoc A,←z.mulmsg_assoc]
 exact z.integralMsg_mul h k
end Params
end
section
open Flow HX DeskTheory
variable{k₀:StationField}{p:Nat.Primes}{n:ℕ}{b:ℝ}
namespace Atlas
variable (A:Atlas k₀ p n b)
variable{S:Scene}{g:Setup k₀.K S}{W:Type}
open Spectrum Sharp in
lemma Chip.tag_div{A:Atlas k₀ p n b}(c:A.Chip){s:Stamp}(l:s.b≤ b) {α:Type}{d:Desk g α}{σ:Gal(k₀.K/ℚ)}{f:α→𝓞 k₀.K} (h:PowerTag σ.toAlgHom.toRingHom s.toBand (s.m n) d f)(E:Frame S):c.P.overMap _ ((c.room s).beta σ) ∣ wave (d.world ⟨p,c.v⟩) E c.cell f:=by
 unfold Cabin.beta B
 by_cases t:c.Lit s
 · rw [room_on t,wave_tag]
   exact h ⟨p,c.v⟩ E _ (at_slot t l)
 · simp [room_off t]
open Module
variable{L:Type}[Fintype L]
def lanesSale (k₀:StationField)(L:Type):ℝ:=(finrank ℚ k₀.K:ℝ)^2*Nat.card L
def lint (_:Atlas k₀ p n b) (L)(m:ℕ):=lanesSale k₀ L*m*(ell p*(2*b*n) + 1) * Real.exp (-n)
omit[Fintype L] in
lemma card_sale:(Nat.card ((Gal(k₀.K/ℚ)×L)×Arch k₀.K):ℝ)=lanesSale k₀ L:=by
 rw [Nat.card_prod,Nat.card_prod,IsGalois.card_aut_eq_finrank]
 have e:Nat.card (Arch k₀.K)=finrank ℚ k₀.K:=by
   simp [Arch,Nat.card_eq_fintype_card,Embeddings.card]
 rw [e,lanesSale]
 push_cast;ring
omit[Fintype L] in
lemma lint_covers (hb:0≤ b)(m:ℕ) (v):lanesSale k₀ L*m*(ell p*(2*b*n*(1+A.g.err)) + (A.P v).μ) ≤ 2*b*n*(m*ell p*lanesSale k₀ L) + A.lint L m:=by
 have e:=ell_pos p
 have pos:0≤ lanesSale k₀ L:=by unfold lanesSale;positivity
 calc
   _≤ lanesSale k₀ L*m*(ell p*(2*b*n*(1+Real.exp (-n))) + Real.exp (-n)):=by
     gcongr
     · exact A.fine
     · exact A.tiny v
   _=_:=by rw [lint];ring
def wrap (z:Gal(k₀.K/ℚ)->L→𝓞 k₀.K):=λ i:(Gal(k₀.K/ℚ)×L)=>z i.1 i.2
omit[Fintype L] in
lemma test_read{t:Kit k₀.K}{α:Type}(z:α->Gal(k₀.K/ℚ)->L→𝓞 k₀.K){h m} {P:Flow.Ports}:Test.exact (P:=P) h (Sale.read t p m∘z) ≤ Test.exact h (digit p m∘(stave t.b∘(wrap∘z))):=by
 refine Test.exact_le.mpr (λ a a' ag=>?_)
 ext σ i
 have:=congrFun (ag.eq le_rfl) ((σ,i.1),i.2)
 simpa [Sale.read,Kit.coord,stave,digit,wrap] using this
abbrev dusk:A.Chip→ℕ:=λ c=>A.g.depth c.P (2*b*n) c.i
omit[Fintype L] in
lemma dusk_long (hb:0≤ b)(c:A.Chip):c.beat≤ A.dusk c:=ceilDepth_le.mpr ((mul_le_mul_of_nonneg_left (by gcongr;linarith) c.cell.pos'.le).trans (A.g.depth_fit c.P (2*b*n) c.i))
variable{s:Stamp}
local instance (I:Type):LE (A.Land I):=inferInstanceAs (LE (∀c:A.Chip,c.P.Rack I))
variable{M:Gal(k₀.K/ℚ)->Matrix L L k₀.K}{r:A.Rod L L}
 {X:A.Land L}{m:ℕ}[DeskTheory.Laws g]
lemma discount (hb:0≤ b)(l:s.b≤ b)(t:Kit k₀.K) (int: ∀σ,Integral (M σ)) (note:A.Note s r (λ _=>M)) (base:(A.berth (I:=L) s ⟨0,0⟩)≤ X)(maps:(A.berth (I:=L) s ⟨0,0⟩)≤ r.pull X) (pk:(A.berth (I:=L) s ⟨1,0⟩)≤ (ballast (m:ℤ)).pen.pull X) (ud:(A.berth (I:=L) s ⟨1,0⟩)≤ (gust A.dusk).pen.pull X)
   {saving:ℝ}(le:saving≤ (∑ v,wt k₀.K*A.fee X (A.berth (I:=L) s ⟨1,0⟩) v)-A.lint L m):
   Sale.Discount g t s.toBand (s.m n) p M (2*b*n) m saving:=by
 refine⟨λ v=>A.fee X (A.berth (I:=L) s ⟨1,0⟩) v-A.lint L m,le.trans ?_,?_⟩
 · simp only [mul_sub,Finset.sum_sub_distrib]
   rw [←Finset.sum_mul,wt_total,one_mul]
 intro v α d z mask q
 obtain⟨x,y,tag⟩:=mask
 have cp:A.g.Coupon (A.P v) (d.world ⟨p,v⟩) m (2*b*n) (wrap∘z) (A.fee X (A.berth (I:=L) s ⟨1,0⟩) v):=by
   let E:Spectrum.Frame S:=Classical.ofNonempty
   refine⟨E,λ i=>len X (A.berth (I:=L) s ⟨1,0⟩) ⟨v,i⟩,λ i=>?_,le_rfl⟩
   let c:A.Chip:=⟨v,i⟩
   have el:(A.berth (I:=L) s ⟨0,0⟩) c=lanes L (c.room s).lat:=by
     rw [Atlas.berth,Cabin.berth_zero];rfl
   have es:(A.berth (I:=L) s ⟨1,0⟩) c=lanes L (c.room s).sep:=by
     rw [Atlas.berth,Cabin.berth_zero];rfl
   change Value _ _ _ _ _ (c.P.len (X c) ((A.berth (I:=L) s ⟨1,0⟩) c))
   rw [es]
   let:Finite α:=(show ∀C:Ctx g.flow,Finite C.Ω from λ C=>inferInstance) d.ctx
   refine (note c).value int ⟨m,A.dusk c⟩ (el.ge.trans (base c)) (el.ge.trans (maps c))
     ?_ (λ _ m=>ud c (es.ge m)) _ _ _ _ x y
     (λ σ j=>c.tag_div l (tag σ j) E)
   introv hy
   change (↑(c.P.pp ^ m):c.P.F)•_∈_
   rw [←zpow_natCast];exact pk c (es.ge hy)
 have h:=((A.g.price t.b d (by positivity) cp).smaller (test_read z)) q
 erw [zero_add (show Sheet S p d.ctx.Ω from q),card_sale] at h
 rw [←Nat.card_eq_fintype_card]
 change _≤ _+(2*b*n*(m*ell p*lanesSale k₀ L)-(A.fee X (A.berth (I:=L) s ⟨1,0⟩) v-A.lint L m))
 exact h.trans (add_le_add le_rfl (by linarith [A.lint_covers (L:=L) hb m v]))
end Atlas
end
end RankCircuits.Square
namespace RankCircuits.Square
open NSA Growth NumberField WPrism
def Regatta [PrismAPI]:Prop:=∀z:Boat,Fair z→ ∃h:Printing z.toSheets,Pages (z.hoist h)∧Gauges (z.hoist h)∧ ∃a:Air (z.hoist h),AirPage a
end RankCircuits.Square
namespace RankCircuits.Square
open NSA Growth NumberField WPrism
section
namespace Params
variable [PrismAPI] (z:Params){p:HPrime}
def Visa (s:Slot)(a b:Mode)(A:z.localMat p):Prop:=z.Tax a b A∧∃r,z.Note s r A∧r.Sends (z.berth s a) (z.berth s b)
open Transfer Transfer.Prog ShelfModel FlightRep NF
set_option maxHeartbeats 3600000 in
theorem permits_exist:∃F:z.Passports,∀(s:Slot) (p)(a b:Mode)(A:z.localMat p),Plates.fliesCore z.k z.L F s p a b A↔z.Visa s a b A:=by
 classical
 obtain⟨j,W,h⟩:=(zGh z (std (⟨2,Nat.prime_two⟩:Nat.Primes))).ok
 obtain⟨r,_,d⟩:=reindex_of_eventually ((rep_finite h.2).mp z.finite.out)
 let L i:=(W (r i)).2
 let K i:=(W (r i)).1.1.1.1.1.2
 have g:=h.1.1.1.1.1.2.reidx r
 have l:=h.2.reidx r
 let D i:Book (K i) (L i):=λ s p a b A=>
   letI:=d i
   letI:=ofFinite (L i)
   let T:=(W (r i)).1.2 p
   let X:=λ (_:FinEmb (K i).K p)(_:((K i).K ≃ₐ[ℚ] (K i).K))=>((p.val:(K i).K)^(a.shift-b.shift))•(1:Matrix (L i) (L i) (K i).K)
   (∀(v:FinEmb (K i).K p)(σ:(K i).K ≃ₐ[ℚ] (K i).K) t u,‖v (σ (FlightRep.prod _ _ _ (d i) X A v σ t u))‖≤1)∧
    ∃R:T.Rod (L i) (L i),T.Note s R A∧Atlas.landLe (T.berth s a) (R.pull (T.berth s b))
 obtain⟨P,w⟩:=(rep_passportsCore g l).exists_represented D
 refine⟨P,λ s p a b A=>?_⟩
 obtain⟨u,S,e⟩:=(rep_std r.stage Stamp).exists_rep s
 obtain⟨v,Q,m⟩:=(rep_std u.stage Nat.Primes).exists_rep p
 obtain⟨y,M,n⟩:=(rep_std v.stage Gauge).exists_rep a
 obtain⟨t,N,o⟩:=(rep_std y.stage Gauge).exists_rep b
 let f:=u.comp (v.comp (y.comp t))
 have ma:=rep_arr (rep_fin (zi g f) (m.reidx (y.comp t))) (rep_arr (rep_Gal (zi g f)) (rep_mat (zi g f) (zi l f) (zi l f)))
 obtain⟨i,X,zx⟩:=ma.exists_rep A
 let h':=f.comp i
 have G:=zi g h'
 have J:=zi l h'
 have S':=e.reidx (v.comp (y.comp (t.comp i)))
 have Q':=m.reidx (y.comp (t.comp i))
 have M':=n.reidx (t.comp i)
 have N':=zi o i
 have x:Tr i.stage (Plates.fliesCore z.k z.L P s p a b A) _:=zwp (zp (zp (zp (zp (zp (zp (zp (zp zm G) J) (w.reidx h')) S') Q') M') N') zx)
 apply x.trans
 symm
 have a':Rep _ (z.k.primePow p (a.shift-b.shift)) _:=zr (zp (zp (zp zm G) Q') (Lift.rep_map₂ (λ x y:ℤ=>x-y) (Lift.rep_map Gauge.shift M') (Lift.rep_map Gauge.shift N')))
 have b':=rep_iconst (rep_fin G Q') (rep_arr (rep_Gal G) (rep_mat G J J)) (rep_iconst (rep_Gal G) (rep_mat G J J) (rep_matrixSMul G J J a' (rep_matrixOne G J)))
 refine tr_and _ _ _ _ (ol G J Q' (loc G J Q' b' zx z.finite.out (λ j=>d (h' j)))) ?_
 have ν:=h.1.1.1.2.reidx (r.comp h')
 have β:=h.1.1.2.reidx (r.comp h')
 have μ:=h.1.2.reidx (r.comp h')
 have C:Models _ (zAh z p) _:=zp (zp (zp (zp (zp zm G) Q') ν) β) μ
 have E:=zp (I:=fixed Type) (A:=λ _=>Type) C J
 have I:Rep _ (z.rods p z.L z.L) _:=zt (zp E J)
 have B₁:Rep i.stage (z.berth (p:=p) s a) _:=zr (zp (zp E S') M')
 have B₂:Rep i.stage (z.berth (p:=p) s b) _:=zr (zp (zp E S') N')
 refine tr_ex _ _ _ _ I ?_
 intro R j _ hx
 rw [←Rod.pull_iff]
 have H:=models_assumeProof _ (λ w=>Finite w.1.1.2) _ (z.zCh s A)
   z.finite.out _ (λ k=>d (h' k)) (zp (zp E S') zx)
 have U:Tr _ (z.Note s R A) _:=zwp (zp (H.reidx j) hx)
 have F:=E.reidx j
 have Q₁:Rep j.stage ((show z.Pen p from R).pull (z.berth s b)) _:=zr (zp (zp (zp F (J.reidx j)) hx) (B₂.reidx j))
 have V:Tr _ (z.berth s a≤(show z.Pen p from R).pull (z.berth s b)) _:=zwp (zp (zp F (B₁.reidx j)) Q₁)
 exact tr_and _ _ _ _ U V
def permits:=Classical.choose z.permits_exist
lemma permits_spec (s:Slot) (p)(a b:Mode)(A:z.localMat p):Plates.fliesCore z.k z.L z.permits s p a b A↔z.Visa s a b A:=Classical.choose_spec z.permits_exist s p a b A
variable{s t:Slot}{A B:z.localMat p}{r q:z.Pen p}
variable{a b d:Mode}{z}
lemma Visa.sends (h:z.Visa s a b A)(n:z.Note s r A):r.Sends (z.berth s a) (z.berth s b):=by
 obtain⟨q,m,k⟩:=h.2
 intro c x hx
 have e:=(n.agree m (z.berth s a)).to (z.ghost_le s b) hx
 rw [Rod.sub_hit] at e
 simpa only [sub_add_cancel] using e.add (k hx)
lemma Visa.le (h:z.Visa (p:=p) s a b 1):z.berth (p:=p) s a≤ z.berth s b:=Rod.sends_one.mp (h.sends (z.note_one s))
lemma zero_sends (K L:z.soil p):(0:z.Pen p).Sends K L:=by
 intro _ _ _;rw [Rod.zero_hit];simp
lemma Visa.add (h:z.Visa s a b A)(k:z.Visa s a b B):z.Visa s a b (A+B):=
 let ⟨u,_,n,r⟩:=h
 let ⟨v,_,m,t⟩:=k
 ⟨u.add v,_,n.add m,r.add t⟩
lemma Visa.mul (h:z.Visa s b d A)(k:z.Visa s a b B):z.Visa s a d (A*B):=
 let ⟨u,_,n,r⟩:=h
 let ⟨v,_,m,t⟩:=k
 ⟨u.mul v,_,n.mul m,r.mul t⟩
open Transfer Transfer.Prog ShelfModel in
set_option maxHeartbeats 900000 in
lemma Visa.neg (h:z.Visa s a b A):z.Visa s a b (-A):=by
 obtain⟨u,r,n,k⟩:=h
 refine⟨u.neg,0-r,?_,(zero_sends ..).sub k⟩
 have e:-A=0-A:=by
   obtain⟨j,K,N,q,X,_,_,g,l,m,u,_,_,d⟩:=FlightRep.getL z p A A A
   have o:=rep_iconst (NF.rep_fin g m) (rep_arr (NF.rep_Gal g) (NF.rep_mat g l l)) (rep_iconst (NF.rep_Gal g) (NF.rep_mat g l l) (NF.rep_matrixZero g l l))
   have a:Rep j (0-A) _:=zr (zp (zp (zp (zp (zp (zp zm g) (NF.rep_fin g m)) (NF.rep_Gal g)) l) o) u)
   exact ((FlightRep.negL g l m u).eq_iff a).mpr (of_forall λ i=>(zero_sub (X i)).symm)
 rw [e]
 exact (z.note_zero s).sub n
lemma Visa.mono (h:z.Visa s a b A)(l:t≤ s):z.Visa t a b A:=by
 obtain⟨u,r,n,k⟩:=h
 refine⟨u,r,n.mono l,?_⟩
 rw [←z.berth_pad l,←z.berth_pad l]
 exact (k.to le_sup_left).sup ((z.ghost_sends r t).to le_sup_right)
variable (z)
lemma visa_zero (s p a b):z.Visa (p:=p) s a b 0:=⟨z.tax_zero ..,0,z.note_zero s,zero_sends ..⟩
lemma visa_one (l:b.shift≤ a.shift)(le:z.berth (p:=p) s a≤ z.berth s b):z.Visa (p:=p) s a b 1:=⟨z.tax_ok (z.integralMsg_one p) l,1,z.note_one s,Rod.sends_one.mpr le⟩
lemma visa_ok (int:z.OkLocal A)(co:b.IsSep ∨ z.Coherent A) (e:a.shape≤ b.shape)(l:b.shift≤ a.shift) (s):z.Visa s a b A:=by
 have n:=z.note_poem s A
 refine⟨z.tax_ok int l,_,n,?_⟩
 rw [←Rod.pull_iff]
 exact (z.berth_shape e l s).trans (n.stable b int co).pull
lemma visa_twist (s p a e):z.Visa s a (a.twist e) (z.vertical p (z.powMat p e)):=by
 refine⟨z.tax_twist ..,_,z.note_nib ..,?_⟩
 rw [berth_twist,nib_p]
 exact Rod.into ..
lemma visa_shape (e:a.shape≤ b.shape)(l:b.shift≤ a.shift) (s p):z.Visa (p:=p) s a b 1:=z.visa_one l (z.berth_shape e l s)
open ShelfModel in
private lemma nn103 (n:fixed ℕ):0≤(hnatCast n:fixed ℤ):=by
 obtain⟨j,a,h⟩:=exists_rep_hy n
 exact (ple (rep_std j (0:ℤ)) (phnat (α:=ℤ) h)).mpr (of_forall λ _=>Nat.cast_nonneg _)
lemma visa_sep (s p):z.Visa (p:=p) s (Mode.sep.twist (z.sepBill s p)) .canon 1:=z.visa_one (by
   simp only [Mode.shift_twist,Mode.shift_canon,Mode.shift_sep,Mode.shift_ratio,zero_add]
   exact nn103 _) (z.berth_sep s)
lemma visa_ratio (s p):z.Visa (p:=p) s (Mode.ratio.twist (z.ratioBill s)) .sep 1:=z.visa_one (by
   simp only [Mode.shift_twist,Mode.shift_canon,Mode.shift_sep,Mode.shift_ratio,zero_add]
   exact nn103 _) (z.berth_ratio s)
end Params
end
section
open HX DeskTheory
section
open Boat
open Params
variable [PrismAPI] (z:Boat){p:HPrime}
open Filter
variable{o:Obs z.G}{x y:z.Bit o}
abbrev Boat.Dye (p) (o):=∀ω:z.Sample p o,z.yarn ω.cell
def Boat.dyeHot (p)(x:z.Bit o):z.Dye p o:=λ ω=>ω.color x
variable{z}{K L:z.soil p}{a b c:z.Dye p o}
def Params.Rod.paint (r:z.Pen p)(a:z.Dye p o):z.Dye p o:=λ ω=>r.hit (a ω)
def Boat.Hue (a:z.Dye p o)(L:z.soil p):=∀ᶠ ω in z.germ p o,(Params.Land.Holds L (a ω))
lemma Boat.Hue.mono (h:Hue a K)(l:K≤ L):Hue a L:=Filter.Eventually.mono h (λ _ m=>m.mono l)
lemma Boat.Hue.add (h:Hue a K)(k:Hue b K):Hue (a+b) K:=Filter.Eventually.mono (Filter.Eventually.and h k) (λ _ m=>m.1.add m.2)
lemma Boat.Hue.sub (h:Hue a K)(k:Hue b K):Hue (a-b) K:=Filter.Eventually.mono (Filter.Eventually.and h k) (λ _ m=>m.1.sub m.2)
lemma Boat.hue_zero:Hue (0:z.Dye p o) K:=of_forall (λ _=>Land.holds_zero)
lemma Boat.hue_inf:Hue a (K ⊓L)↔Hue a K∧Hue a L:=by simp [Hue,eventually_and]
lemma Boat.hue_pull (r:z.Pen p):Hue a (r.pull L)↔Hue (r.paint a) L:=by
 simp [Hue,Rod.paint]
def Boat.Tint (K:z.soil p)(a b:z.Dye p o):=Hue (a-b) K
lemma Boat.Tint.mono (h:Tint K a b)(l:K≤ L):Tint L a b:=Hue.mono h l
lemma Boat.tint_zero:Tint K a 0↔Hue a K:=by rw [Tint,sub_zero]
lemma Boat.tint_refl:Tint K a a:=by rw [Tint,sub_self];exact hue_zero
lemma Boat.Tint.symm (h:Tint K a b):Tint K b a:=by
 simpa [Tint] using hue_zero.sub h
lemma Boat.Tint.trans (h:Tint K a b)(g:Tint K b c):Tint K a c:=by
 simpa [Tint] using Hue.add h g
lemma Boat.Tint.iff (h:Tint K a b):Hue a K↔Hue b K:=tint_zero.symm.trans ((Iff.intro h.symm.trans h.trans).trans tint_zero)
lemma Boat.Tint.iff_right (h:Tint K a b) (c):Tint K c a↔Tint K c b:=⟨λ t=>t.trans h,λ t=>t.trans h.symm⟩
lemma Boat.Tint.add{d}(h:Tint K a b)(g:Tint K c d):Tint K (a+c) (b+d):=by
 rw [Tint,add_sub_add_comm];exact Hue.add h g
lemma Boat.Tint.sub{d}(h:Tint K a b)(g:Tint K c d):Tint K (a-c) (b-d):=by
 rw [Tint,sub_sub_sub_comm];exact Hue.sub h g
section
open Rod
variable (r t:z.Pen p)
section
lemma Params.Rod.paint_zero:r.paint (0:z.Dye p o)=0:=funext (λ _=>r.hit_zero)
lemma Params.Rod.paint_add (a b:z.Dye p o):r.paint (a+b)=r.paint a+r.paint b:=
 funext (λ _=>r.hit_add ..)
variable (a b)
lemma Params.Rod.paint_sub:r.paint (a-b)=r.paint a-r.paint b:=
 funext (λ _=>r.hit_sub ..)
lemma Params.Rod.comp_paint:(t.comp r).paint a=t.paint (r.paint a):=
 funext (λ _=>r.comp_hit ..)
lemma Params.Rod.id_paint:id.paint a=a:=funext (λ _=>id_hit ..)
lemma Params.Rod.zero_paint:(0:z.Pen p).paint a=0:=funext (λ _=>zero_hit ..)
lemma Params.Rod.add_paint:(r+t).paint a=r.paint a+t.paint a:=funext (λ _=>r.add_hit ..)
lemma Params.Rod.sub_paint:(r-t).paint a=r.paint a-t.paint a:=funext (λ _=>r.sub_hit ..)
end
variable{r}
lemma Params.Rod.Sends.hue (h:r.Sends K L)(m:Hue a K):Hue (r.paint a) L:=(hue_pull _).mp (m.mono h.pull)
lemma Params.Rod.Sends.tint (h:r.Sends K L)(e:Tint K a b):Tint L (r.paint a) (r.paint b):=by
 rw [Tint,←paint_sub];exact h.hue e
end
variable (z) [Fair z]
lemma Boat.dyeHot_truth (hp:z.Has p)(h:z.sea≤ L)(m:((z.master p).contains (x))):((z.hot L).contains (x))↔Hue (z.dyeHot p x) L:=z.color_iff hp h m
lemma Boat.dyeHot_member (hp:z.Has p)(h:z.sea≤ L)(m:((z.hot L).contains (x))):Hue (z.dyeHot p x) L:=(z.dyeHot_truth hp h (z.hot_le _ m)).mp m
lemma Boat.dyeHot_zero (hp:z.Has p):Tint z.sea (z.dyeHot p (0:z.Bit o)) 0:=tint_zero.mpr (z.color_zero hp)
lemma Boat.dyeHot_sub (hp:z.Has p)(m:((z.master p).contains (x)))(n:((z.master p).contains (y))):Tint z.sea (z.dyeHot p (x-y)) (z.dyeHot p x-z.dyeHot p y):=z.color_sub hp m n
lemma Boat.dyeHot_add (hp:z.Has p)(m:((z.master p).contains (x)))(n:((z.master p).contains (y))):Tint z.sea (z.dyeHot p (x+y)) (z.dyeHot p x+z.dyeHot p y):=z.color_add hp m n
lemma Boat.dyeHot_tint (hp:z.Has p)(h:z.sea≤ L)(m:((z.master p).contains (x)))(n:((z.master p).contains (y))):Tint L (z.dyeHot p x) (z.dyeHot p y)↔((z.hot L).contains (x-y)):=(((z.dyeHot_sub hp m n).mono h).iff.symm).trans (z.dyeHot_truth hp h (Zone.sub_mem _ m n)).symm
end
end
end RankCircuits.Square
namespace RankCircuits.Square
open NSA Growth NumberField WPrism
section
open HX DeskTheory
section
variable{k₀:StationField}{p:Nat.Primes}{n:ℕ}{b:ℝ}
namespace Atlas
variable (A:Atlas k₀ p n b)
variable{A}{I:Type}
def left:A.Rod (I ⊕ I) I:=λ c=>show ((I⊕I)->c.P.F)→ₗ[c.P.T] (I->c.P.F) from {
 toFun:=λ x=>x∘Sum.inl
 map_add':=λ _ _=>rfl
 map_smul':=λ _ _=>rfl
}
def right:A.Rod (I ⊕ I) I:=λ c=>show ((I⊕I)->c.P.F)→ₗ[c.P.T] (I->c.P.F) from {
 toFun:=λ x=>x∘Sum.inr
 map_add':=λ _ _=>rfl
 map_smul':=λ _ _=>rfl
}
private lemma send103 (A:Atlas k₀ p n b)(I:Type):landLe (A.sea (I⊕I)) (left.pull (A.sea I))∧landLe (A.earth (I⊕I)) (left.pull (A.earth I))∧ landLe (A.sea (I⊕I)) (right.pull (A.sea I))∧landLe (A.earth (I⊕I)) (right.pull (A.earth I)):=by
 refine⟨?_,?_,?_,?_⟩
 · exact λ c x h=>mem_lanes.mpr λ i=>mem_lanes.mp h (.inl i)
 · exact λ c x h=>mem_lanes.mpr λ i=>mem_lanes.mp h (.inl i)
 · exact λ c x h=>mem_lanes.mpr λ i=>mem_lanes.mp h (.inr i)
 · exact λ c x h=>mem_lanes.mpr λ i=>mem_lanes.mp h (.inr i)
private lemma earth103{c:A.Chip}{x y:c.Vec I} (h:landHas (A.earth I) x)(k:landHas (A.earth I) y):landHas (A.earth (I⊕I)) (zip x y):=by
 apply mem_lanes.mpr
 rintro (i|i)
 · exact mem_lanes.mp h i
 · exact mem_lanes.mp k i
end Atlas
end
namespace Boat
open Params
variable [PrismAPI] (z:Boat) [Fair z]{p:HPrime}
variable{c:z.Cell p}
open NSA.Pin21 NSA.Transfer NSA.Transfer.Prog
private abbrev zSh (p:HPrime):=Params.zGh z.toParams p
private abbrev zTh (p:HPrime):Image (zSh z p) (z.rods p z.twin z.L):=⟨λ e=>let L:=e.2;let T:=e.1.2 e.1.1.1.1.2;T.Rod (L⊕L) L,⟨by
    intro j W g
    have b:=g.1
    have s:Models j (zAh z.toParams p) _:=zp (zp (zp (zp (zp zm b.1.1.1.1.2) b.1.1.1.2) b.1.1.2) b.1.2) b.2
    have l:Rep j z.twin _:=zt (zp zm g.2)
    have R:Rep j (z.rods p z.twin z.L) _:=zt (zp (zp s l) g.2)
    exact R⟩⟩
def left:z.Rod p z.twin z.L:=(z.zTh p).pick (λ e=>Atlas.left (A:=e.1.2 e.1.1.1.1.2) (I:=e.2))
def right:z.Rod p z.twin z.L:=(z.zTh p).pick (λ e=>Atlas.right (A:=e.1.2 e.1.1.1.1.2) (I:=e.2))
set_option maxHeartbeats 790000 in
private lemma send103:(z.left (p:=p)).Sends z.sea z.sea∧(z.left (p:=p)).Sends z.earth z.earth∧ (z.right (p:=p)).Sends z.sea z.sea∧(z.right (p:=p)).Sends z.earth z.earth:=by
 obtain⟨j,W,g⟩:=(z.zSh p).ok
 have m:=(z.zSh p).sound g
 have l:=g.2
 have d:Rep j z.twin _:=zt (zp zm l)
 have u:Rep j (z.left (p:=p)) _:=zr m
 have v:Rep j (z.right (p:=p)) _:=zr m
 have b:=g.1
 have s:Models j (zAh z.toParams p) _:=zp (zp (zp (zp (zp zm b.1.1.1.1.2) b.1.1.1.2) b.1.1.2) b.1.2) b.2
 have y:Rep j (z.sea (p:=p) (I:=z.L)) _:=zr m
 have x:Rep j (z.earth (p:=p) (I:=z.L)) _:=zr m
 have Y:Rep j (z.sea (p:=p) (I:=z.twin)) _:=zr (zp s d)
 have X:Rep j (z.earth (p:=p) (I:=z.twin)) _:=zr (zp s d)
 have n0:Tr j (z.sea≤(z.left (p:=p)).pull z.sea) _:=zwp (zp (zp (zp s d) Y) (zr (zp (zp (zp (zp s d) l) u) y)))
 have n1:Tr j (z.earth≤(z.left (p:=p)).pull z.earth) _:=zwp (zp (zp (zp s d) X) (zr (zp (zp (zp (zp s d) l) u) x)))
 have n2:Tr j (z.sea≤(z.right (p:=p)).pull z.sea) _:=zwp (zp (zp (zp s d) Y) (zr (zp (zp (zp (zp s d) l) v) y)))
 have n3:Tr j (z.earth≤(z.right (p:=p)).pull z.earth) _:=zwp (zp (zp (zp s d) X) (zr (zp (zp (zp (zp s d) l) v) x)))
 have e (i):=Atlas.send103 ((W i).1.2 (W i).1.1.1.1.2) (W i).2
 exact⟨z.left.pull_iff.mp (n0.mpr (of_forall λ i=>(e i).1)),z.left.pull_iff.mp (n1.mpr (of_forall λ i=>(e i).2.1)),z.right.pull_iff.mp (n2.mpr (of_forall λ i=>(e i).2.2.1)),z.right.pull_iff.mp (n3.mpr (of_forall λ i=>(e i).2.2.2))⟩
set_option maxHeartbeats 750000 in
private lemma zUh (x y:z.yarn c):z.left.hit (z.zip x y)=x∧z.right.hit (z.zip x y)=y∧ (Params.Land.Holds z.earth x->Params.Land.Holds z.earth y->Params.Land.Holds z.earth (z.zip x y)):=by
 refine zBh z.toParams p λ {_ W} m _ _ _ _ _=>zx z.L _ (zs Type) λ L l=>zd c _ (zt m) λ r _ a=>
   have i:Rep _ (z.vec c z.L) _:=zt (zp (zp (m.reidx r) a) (zi l r))
   zd x _ i λ u _ j=>zd y _ (zi i u) λ w _ k=>zb ?_
 have b:=((m.reidx r).reidx u).reidx w
 have t:=((zi l r).reidx u).reidx w
 have d:Rep _ z.twin _:=zt (zp zm t)
 have e:=(zi a u).reidx w
 have h:=zi j w
 have f:Rep _ (z.zip x y) _:=zr (zp (zp (zp (zp b t) e) h) k)
 have U:Rep _ (z.left (p:=p)) _:=zr (zp b t)
 have V:Rep _ (z.right (p:=p)) _:=zr (zp b t)
 have X:Rep _ (z.left.hit (z.zip x y)) _:=zr (zp (zp (zp (zp (zp b d) t) U) e) f)
 have Y:Rep _ (z.right.hit (z.zip x y)) _:=zr (zp (zp (zp (zp (zp b d) t) V) e) f)
 have r:Rep _ (z.earth (p:=p) (I:=z.L)) _:=zr (zp b t)
 have s:Rep _ (z.earth (p:=p) (I:=z.twin)) _:=zr (zp b d)
 have i:Tr _ (Params.Land.Holds z.earth x) _:=zwp (zp (zp (zp (zp b t) e) r) h)
 have o:Tr _ (Params.Land.Holds z.earth y) _:=zwp (zp (zp (zp (zp b t) e) r) k)
 have n:Tr _ (Params.Land.Holds z.earth (z.zip x y)) _:=zwp (zp (zp (zp (zp b d) e) s) f)
 refine⟨(X.eq_iff h).mpr (of_forall λ _=>funext λ _=>rfl),(Y.eq_iff k).mpr (of_forall λ _=>funext λ _=>rfl),λ g d=>n.mpr (((i.mp g).and (o.mp d)).mono λ j w=>?_)⟩
 exact Atlas.earth103 w.1 w.2
@[simp] lemma left_zip (x y:z.yarn c):z.left.hit (z.zip x y)=x:=(z.zUh x y).1
lemma left_sea:(z.left (p:=p)).Sends z.sea z.sea:=(z.send103 (p:=p)).1
lemma left_earth:(z.left (p:=p)).Sends z.earth z.earth:=(z.send103 (p:=p)).2.1
@[simp] lemma right_zip (x y:z.yarn c):z.right.hit (z.zip x y)=y:=(z.zUh x y).2.1
lemma right_sea:(z.right (p:=p)).Sends z.sea z.sea:=(z.send103 (p:=p)).2.2.1
lemma right_earth:(z.right (p:=p)).Sends z.earth z.earth:=(z.send103 (p:=p)).2.2.2
lemma zip_earth{x y:z.yarn c}(h:Params.Land.Holds z.earth x)(k:Params.Land.Holds z.earth y):Params.Land.Holds z.earth (z.zip x y):=(z.zUh x y).2.2 h k
variable{X:z.ground p}
open Filter
lemma proj_ker (hp:z.Has p)(low:z.sea≤ X):(z.hotPair X).ker (Knobs.fst ..)≤ z.hotPair (z.left.pull z.sea ⊓X):=by
 intro o u hu
 obtain⟨h,e⟩:=Zone.mem_ker.mp hu
 obtain⟨m,n⟩:=Zone.mem_prod.mp (z.hotPair_le _ h)
 rw [←Pin.eta (z:=u)] at h ⊢
 rw [z.pair_color_iff hp low m n] at h
 rw [z.pair_color_iff hp (le_inf z.left_sea.pull low) m n]
 filter_upwards [h,z.color_zero (o:=o) hp] with ω hx zero
 simp [hx]
 rwa [show u.fst=0 from e]
lemma project (hp:z.Has p)(low:z.sea≤ X) {L:z.soil p}(l:z.sea≤ L) (full:z.left.send (X ⊓z.earth)=L ⊓z.earth):(z.hotPair X).image (Knobs.fst ..)=z.hot L:=by
 apply Zone.eq_of_le_of_dim_ge
 · intro o x hx
   obtain⟨u,h,rfl⟩:=Zone.mem_image.mp hx
   obtain⟨m,n⟩:=Zone.mem_prod.mp (z.hotPair_le _ h)
   rw [act_fst,z.color_iff hp l m]
   rw [←Pin.eta (z:=u),z.pair_color_iff hp low m n] at h
   filter_upwards [h] with ω h
   have t:=z.left.into _ (Land.holds_inf.mpr ⟨h,z.zip_earth (z.color_earth ..) (z.color_earth ..)⟩)
   rw [full,left_zip,Land.holds_inf] at t;exact t.1
 · have h:=le_inf low Land.sea_earth
   have k:=(z.proj_ker hp low)
   have d:=z.dim_hotPair hp (le_inf z.left_sea.pull low)
   rw [inf_assoc] at d
   have t:=z.dim_hotPair hp low
   rw [←z.vol_add (link_ground le_rfl h (inf_le_right.trans le_sup_right)) (le_inf z.left_sea.pull h) inf_le_right,z.vol_inf,z.left.vol,full] at t
   have e:=congrArg (· / z.unit) (Zone.dim_ker_add_image (z.hotPair X) (Knobs.fst ..))
   rw [add_div] at e
   have b:=(div_le_div_iff_of_pos_right z.unit_pos).mpr (Zone.dim_mono k)
   apply (div_le_div_iff_of_pos_right z.unit_pos).mp
   exact WdB103.projectDim e b t d (z.dim_hot hp l)
end Boat
end
section
open HX DeskTheory
namespace Boat
open Params
variable [PrismAPI] (z:Boat)
structure Stage where
 num:z.H.Zone z.w
 den:z.H.Zone z.w
 le:den≤ num
namespace Stage
variable{z}
instance:Law z.Stage (z.H.zoneSpace.prod z.H.zoneSpace):=
 Law.pull (λ X=>(X.num,X.den))
instance:AllLegal z.Stage:=⟨λ X I=>⟨legal_all X.num I,legal_all X.den I⟩⟩
lemma legal_mk:Legal (mk (z:=z)):=by
 apply legal_fun;intro I₀ x hx;apply plot_fun;intro J3 ρ3 y hy;apply plot_fun;intro I ρ5 l hl;have hx:=((hx.reindex ρ3).reindex ρ5);have hy:=(hy.reindex ρ5);exact⟨hx,hy⟩
lemma legal_num:Legal (num (z:=z)):=legal_fun (λ _ _ h=>h.1)
lemma legal_den:Legal (den (z:=z)):=legal_fun (λ _ _ h=>h.2)
def obj (X:z.Stage):z.H.Obj:=⟨z.w,X.num,X.den,X.le⟩
abbrev Sub (X:z.Stage):=X.obj.Sub
abbrev El (X:z.Stage):=X.obj.El
abbrev view (X:z.Stage){o}:=X.obj.view (s:=o)
abbrev dim (X:z.Stage):=X.obj.dim
lemma legal_obj:Legal (obj (z:=z)):=legal_fun λ J x h=>Plot.app (Plot.app (Plot.app (Plot.app (HX.Obj.legal_mk J) (legal_auto z.w J)) (legal_num.map h)) (legal_den.map h)) (plot_proof λ i=>(x i).le)
def sub (X:z.Stage)(U:X.Sub):z.Stage:=⟨U.zone,X.den,U.lo⟩
def quo (X:z.Stage)(U:X.Sub):z.Stage:=⟨X.num,U.zone,U.hi⟩
lemma legal_sub:Legal (sub (z:=z)):=legal_fun λ _ _ h=>plot_fun λ J r u k=>Plot.app (Plot.app (Plot.app (legal_mk J) (Plot.app (HX.Obj.Sub.legal_zone.map (legal_obj.map (h.reindex r))) k)) (legal_den.map (h.reindex r))) (plot_proof λ i=>(u i).lo)
lemma legal_quo:Legal (quo (z:=z)):=legal_fun λ _ _ h=>plot_fun λ J r u k=>Plot.app (Plot.app (Plot.app (legal_mk J) (legal_num.map (h.reindex r))) (Plot.app (HX.Obj.Sub.legal_zone.map (legal_obj.map (h.reindex r))) k)) (plot_proof λ i=>(u i).hi)
end Stage
variable{z}[Fair z]{p:HPrime}
structure Fits (X:z.Stage)(K L:z.soil p):Prop where
 hp:z.Has p
 low:z.sea≤ K
 le:K≤ L
 cover:L≤ K ⊔z.earth
 num:X.num≤ z.hot L
 den:X.num ⊓z.hot K=X.den
structure Model (X:z.Stage)(K L:z.soil p):Prop extends Fits X K L where
 fills:X.num ⊔z.hot K=z.hot L
variable (z)
def theater (K L:z.soil p):z.Stage:=⟨z.hot L,z.hot L ⊓z.hot K,inf_le_left⟩
lemma legal_theater:Legal (λ p=>z.theater (p:=p)):=by
 refine legal_fun λ _ _ hp=>plot_fun λ _ r _ hk=>plot_fun λ J q _ hl=>?_
 have f:=z.legal_hot.map ((hp.reindex r).reindex q)
 have a:=f.app hl
 have b:=f.app (hk.reindex q)
 exact Plot.app (Plot.app (Plot.app (Stage.legal_mk J) a) (Plot.app (Plot.app (Plot.app (Zone.legal_inf J) (legal_auto z.w J)) a) b)) (plot_proof λ _=>inf_le_left)
variable{K L:z.soil p}
lemma theater_model (hp:z.Has p)(low:z.sea≤ K)(le:K≤ L)(cover:L≤ K ⊔z.earth):Model (z.theater K L) K L where
 hp:=hp
 low:=low
 le:=le
 cover:=cover
 num:=le_rfl
 den:=rfl
 fills:=sup_of_le_left (z.hot_mono hp low le)
variable{z}{X:z.Stage}
namespace Fits
variable (h:Fits X K L)
include h
lemma high:z.sea≤ L:=h.low.trans h.le
lemma master:X.num≤ z.master p:=h.num.trans (z.hot_le _)
lemma hue{o}{x:z.Bit o}(hx:((X.num).contains (x))):Hue (z.dyeHot p x) L:=z.dyeHot_member h.hp h.high (h.num hx)
lemma tint{o}{x y:z.Bit o}(hx:((X.num).contains (x)))(hy:((X.num).contains (y))):Tint K (z.dyeHot p x) (z.dyeHot p y)↔X.view x hx=X.view y hy:=by
 erw [z.dyeHot_tint h.hp h.low (h.master hx) (h.master hy),HX.Obj.view_eq]
 change _↔((X.den).contains (x-y))
 rw [←h.den,Zone.mem_inf,and_iff_right (X.num.sub_mem hx hy)]
lemma link:z.Link K L:=link_ground h.low h.le h.cover
lemma amount:X.dim=(X.num ⊔z.hot K).dim-(z.hot K).dim:=by
 change X.num.dim-X.den.dim=_
 rw [←h.den];linarith [Zone.dim_inf_add_sup X.num (z.hot K)]
lemma model (large:(AlmostLE z.G.v (z.vol K L) ((X.dim/z.unit).val))):Model X K L:=by
 refine⟨h,Zone.eq_of_le_of_dim_ge (sup_le h.num (z.hot_mono h.hp h.low h.le)) ?_⟩
 rw [h.amount] at large
 apply sub_le_sub_iff_right (z.hot K).dim |>.mp
 apply (div_le_div_iff_of_pos_right z.unit_pos).mp
 exact Scale.R.le_iff.mpr (AlmostLE.trans (AlmostEq.le (z.gap_hot h.hp h.low h.le h.cover)) large)
end Fits
namespace Model
variable (h:Model X K L)
include h
abbrev fits:Fits X K L:=h.toFits
lemma size:(AlmostEq z.G.v ((X.dim/z.unit).val) (z.vol K L)):=by
 rw [h.amount,h.fills];exact z.gap_hot h.hp h.low h.le h.cover
lemma lift{o}{x:z.Bit o}(hx:((z.hot L).contains (x))):∃y,(X.num).contains y∧Tint K (z.dyeHot p x) (z.dyeHot p y):=by
 obtain⟨y,hy,u,hu,eq⟩:=Zone.mem_sup.mp (h.fills ▸ hx:((X.num ⊔z.hot K).contains (x)))
 exact⟨y,hy,(z.dyeHot_tint h.hp h.low (z.hot_le _ hx) (h.master hy)).mpr (by rwa [←eq,add_sub_cancel_left])⟩
end Model
end Boat
end
end RankCircuits.Square
end OAI.NumberTheory
end
end
