import Conjectures.Bsd.ClosureApexGateW28Reserve.AGHost
import Conjectures.Bsd.ClosureApexGateW28Reserve.AGMass
import Conjectures.Bsd.ClosureOaiPort02.OAI_NumberTheory_RankCircuits_Analytic_Alphabet
import Conjectures.Bsd.ClosureOaiPort02.OAI_NumberTheory_RankCircuits_Analytic_Box
import Conjectures.Bsd.ClosureOaiPort02.OAI_NumberTheory_RankCircuits_Analytic_PNT
import Conjectures.Bsd.ClosureOaiPort02.OAI_NumberTheory_RankCircuits_Analytic_Zeta_FreeEuler
import Conjectures.Bsd.ClosureOaiPort02.OAI_NumberTheory_RankCircuits_DeskTheory_InverseSum
import Conjectures.Bsd.ClosureOaiPort03.OAI_NumberTheory_EllipticRank_FQ_ShelfSpace
import Conjectures.Bsd.ClosureOaiPort04.OAI_NumberTheory_RankCircuits_Rectangle_Local_Coat
import Conjectures.CenterManuscripts.HilbertRationalRankAlgorithm.P012
import Conjectures.CenterManuscripts.HilbertRationalRankAlgorithm.P014
import Conjectures.CenterManuscripts.HilbertRationalRankAlgorithm.P015
import Conjectures.CenterManuscripts.HilbertRationalRankAlgorithm.P016
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.CharZero.Infinite
import Mathlib.Algebra.Field.Subfield.Basic
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.AlgebraicGeometry.EllipticCurve.NormalForms
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Data.DFinsupp.BigOperators
import Mathlib.Data.Finset.Empty
import Mathlib.Data.Finset.Lattice.Basic
import Mathlib.Data.Rat.Cast.CharZero
import Mathlib.Data.ZMod.ValMinAbs
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Logic.Function.DependsOn
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.NumberTheory.NumberField.Discriminant.Different
import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
import Mathlib.NumberTheory.RamificationInertia.Galois
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.SetTheory.Cardinal.Arithmetic
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.Bound
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Rify
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Instances.Real.Lemmas
/- SPDX-License-Identifier: Apache-2.0
Modified for this proof from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2,
CGandGameEngineLearner/goldbach-proofs@e1d01966a06688ad52742408695dc1c57c922722
and cadamcat/tate-shafarevich-finiteness-lean4@7f684fc5d47bc2c0db67b59a84d9485c237994bf.
https://www.apache.org/licenses/LICENSE-2.0 -/
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Casting
open OAI.NumberTheory.RankCircuits Square
open NumberField
open scoped Classical
structure Scenery extends StationField where
  kit:Square.Kit K
  L:Type
  [finite:Finite L]
  [nonempty:Nonempty L]
  primes:Finset Nat.Primes
  q:Nat.Primes
  q_mem:q∈primes
  pad:ℕ
  [pad_pos:NeZero pad]
  bar:ℝ
  K0:ℝ
  dial:Gate.Dial
  stock:Housing.Stock dial.d
  fits:Housing.Fits dial.toEnv stock
  lane_fit:(Nat.card (Fin pad×(L×Arch K)):ℝ)≤dial.s⁻¹
  pad_fit:pad≤dial.I.G
  prime_fit:primes.card≤dial.I.l
  depth_fit:0≤bar∧2*bar≤dial.I.B
  scene:Scene
  costs:Config.Costs scene K
  desk:DeskTheory.Proof.Kit costs
  chart:Wind.Chart scene (Housing.Axis dial.d)
instance rinstcd920068:rankInstanceType (@Scenery.finite) := @Scenery.finite
instance rinst86039c06:rankInstanceType (@Scenery.nonempty) := @Scenery.nonempty
instance rinst27aaa740:rankInstanceType (@Scenery.pad_pos) := @Scenery.pad_pos
namespace Scenery
variable (s:Scenery)
abbrev Rows:=s.L×Arch s.K
abbrev Pad:=Fin s.pad
def stage:Gate.Stage where
  toDial:=s.dial
  stock:=s.stock
  fits:=s.fits
  D:=s.Pad×s.Rows
  card:=s.lane_fit
  ratio:=s.pad
  ratio_ge:=by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne s.pad)
  ratio_le:=by exact_mod_cast s.pad_fit
def retain:Finset (FinPlace s.K):=s.primes.sigma fun _=>Finset.univ
@[simp] theorem retain_card :
    s.retain.card=s.primes.card*Module.finrank ℚ s.K:=by
  simp [retain,FinEmb,Embeddings.card]
@[simp] theorem mem_retain (x:FinPlace s.K) :
    x∈s.retain↔x.1∈s.primes:=by simp [retain]
def theater:Gate.Theater where
  toStage:=s.stage
  K:=s.K
  scene:=s.scene
  C:=s.costs
  kit:=s.desk
  frame:=s.chart
  retain:=s.retain
  wt_le:=by
    simp only [retain_card,Nat.cast_mul,DeskTheory.wt]
    rw [mul_assoc,mul_inv_cancel₀,mul_one]
    · exact_mod_cast s.prime_fit
    · exact_mod_cast Module.finrank_pos (R:=ℚ) (M:=s.K) |>.ne'
def emb {p} (hp:p∈s.primes) :
    FinEmb s.K p ↪ s.retain where
  toFun v:=⟨⟨p,v⟩,(s.mem_retain _).mpr hp⟩
  inj':=fun _ _ h=>sigma_mk_injective (congr_arg Subtype.val h)
def group (p:Nat.Primes):Finset s.retain :=
  if hp:p∈s.primes then Finset.univ.map (s.emb hp) else ∅
lemma group_eq {p} (hp:p∈s.primes) :
    s.group p=Finset.univ.map (s.emb hp):=dite_eq_left hp
lemma group_mass {p} (hp:p∈s.primes) :
    ∑ _v∈s.group p,DeskTheory.wt s.K=1:=by
  simp [group_eq _ hp,DeskTheory.wt,FinEmb,Embeddings.card,Module.finrank_pos.ne']
lemma group_disjoint {p q} (hp:p∈s.primes) (hq:q∈s.primes) (h:p≠q) :
    Disjoint (s.group p) (s.group q):=by
  rw [s.group_eq hp,s.group_eq hq,Finset.disjoint_left]
  rintro v hp' hq'
  obtain ⟨x,_,e⟩:=Finset.mem_map.mp hp'
  obtain ⟨y,_,f⟩:=Finset.mem_map.mp hq'
  exact h (congrArg (fun z:s.retain=>z.val.fst) (e.trans f.symm))
end Scenery
end OAI.NumberTheory.EllipticRank.Casting
end
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Casting
open OAI.NumberTheory.RankCircuits Square
namespace Scenery
variable (z:Scenery)
open NumberField
instance:Fintype z.L:=Fintype.ofFinite _
abbrev Col:=Gal(z.K/ℚ)→Matrix z.L z.L z.K
abbrev Cols:=Usher.Cols z.K z.L z.Pad
abbrev Rod:=z.L→𝓞 z.K
abbrev Letter:=Usher.Letter z.K z.L z.Pad
abbrev Lane:=z.stage.D ⊕ z.stage.D
abbrev Numeral:=z.Rows→ℤ
abbrev Line:=z.Lane→ℤ
abbrev Path:=z.Pad ⊕ z.Pad
def walk:z.Path→z.Rows→z.Lane
  | .inl j=>fun i => .inl (j,i)
  | .inr j=>fun i => .inr (j,i)
def spread {α:Type*} (f:z.Path→z.Rows→α):z.Lane→α
  | .inl (j,i)=>f (.inl j) i
  | .inr (j,i)=>f (.inr j) i
@[simp] theorem spread_walk {α:Type*} (f:z.Path→z.Rows→α) (i j) :
    z.spread f (z.walk i j)=f i j:=by cases i <;> rfl
lemma lane (a:z.Lane):∃ i j,a=z.walk i j:=by
  cases a
  · exact ⟨.inl _,_,rfl⟩
  · exact ⟨.inr _,_,rfl⟩
def format {α:Type*} [Zero α] (x:z.Pad→α) (y:α):z.Path→α
  | .inl j=>x j
  | .inr j=>if j=0 then y else 0
abbrev encode:=z.kit.coord z.L
abbrev decode:=z.encode.symm
def unpack (p:z.Path):z.Line →+ z.Rod where
  toFun l:=z.decode (fun i=>l (z.walk p i))
  map_zero':=map_zero z.decode
  map_add' _ _:=map_add z.decode _ _
def place (m:z.Letter):z.Line :=
  z.spread (fun p=>z.encode (z.format m.1 m.2 p))
@[simp] theorem place_walk (m:z.Letter) (p i) :
    z.place m (z.walk p i)=z.encode (z.format m.1 m.2 p) i :=
  z.spread_walk ..
@[simp] theorem unpack_place (m:z.Letter) (p) :
    z.unpack p (z.place m)=z.format m.1 m.2 p:=by
  change z.decode _=_
  simp_rw [place_walk]
  exact z.encode.symm_apply_apply _
def read:z.Line →+ z.Letter where
  toFun l:=(fun j=>z.unpack (.inl j) l,z.unpack (.inr 0) l)
  map_zero':=Prod.ext (funext fun _=>map_zero _) (map_zero _)
  map_add' _ _:=Prod.ext (funext fun _=>map_add _ _ _) (map_add _ _ _)
@[simp] theorem read_place (m:z.Letter):z.read (z.place m)=m:=by
  simp [read,format]
lemma place_injective:Function.Injective z.place :=
  Function.LeftInverse.injective z.read_place
end Scenery
end OAI.NumberTheory.EllipticRank.Casting
end
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Casting
open OAI.NumberTheory.RankCircuits Square
open ANG NumberField
structure Flyer (z:Scenery) where
  x:z.Pad→ℝ
  y:ℝ
  s:Stamp
  A:z.Cols
namespace Scenery
variable (z:Scenery)
abbrev n:=z.dial.n
abbrev N:=z.dial.N
def fold:=(z.N:ℝ)⁻¹^10
def trim:=(z.N:ℝ)⁻¹^100
def tix:=((z.n:ℝ)+1)⁻¹^2
lemma tix_pos:0<z.tix:=by unfold tix;positivity
def raw (x:ℝ):=z.n*(x - 2*z.fold)
abbrev Item:=z.theater.Item
abbrev SKU:=ANG.SKU z.K z.Lane
def stripe (A:z.Cols) (d:𝓞 z.K) (b:Band) (m:ℕ)
    (σ:Gal(z.K/ℚ)) (i:z.L):Stripe z.K z.Lane where
  form:={
    toFun:=fun l=>Usher.form A d σ (z.read l) i
    map_zero':=by simp
    map_add':=by intros;simp }
  emb:=σ.toAlgHom.toRingHom
  band:=b
  m:=m
end Scenery
namespace Flyer
variable {z:Scenery} (f:Flyer z)
def span:z.Path→ℝ:=z.format f.x f.y
def widths:z.Lane→ℝ:=z.spread (fun p _=>z.raw (f.span p))
@[simp] theorem widths_walk (p i) :
    f.widths (z.walk p i)=z.raw (f.span p) :=
  z.spread_walk ..
def sku (d:𝓞 z.K):z.SKU where
  width:=f.widths
  stripes:={c | ∃ σ i,z.stripe f.A d f.s.toBand (f.s.m z.n) σ i=c}
lemma sku_band (d:𝓞 z.K) :
    ∀ c∈(f.sku d).stripes,c.band.b≤2*c.band.a:=by
  rintro _ ⟨σ,i,rfl⟩
  exact f.s.b_le
structure Print (sku:z.SKU) (ε:ℝ):Prop where
  width (a):sku.width a≤f.widths a+ε
  tag:∃ (d:𝓞 z.K) (b:Band),Usher.Coherent f.A d ∧
    Real.log b.a≤Real.log f.s.a+ε ∧
    Real.log f.s.b≤Real.log b.b+ε ∧
    ∀ σ i,z.stripe f.A d b (f.s.m z.n) σ i∈sku.stripes
lemma print_sku {d} (hd:Usher.Coherent f.A d) :
    f.Print (f.sku d) 0 where
  width _:=by rw [add_zero];exact le_rfl
  tag:=⟨d,f.s.toBand,hd,(add_zero _).ge,(add_zero _).ge,fun σ i=>⟨σ,i,rfl⟩⟩
end Flyer
end OAI.NumberTheory.EllipticRank.Casting
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Frost
open DeskTheory
open scoped NumberField
variable {K:Type} [Field K] [NumberField K] {S:Scene}
variable {P:Setup K S} {α β A B:Type}
structure Mark (P:Setup K S) (A:Type) [AddCommGroup A] where
  check {α:Type}:Desk P α→(α→A)→Prop
  sub {α:Type} {x:Desk P α} {f g} :
    check x f→check x g→check x (f-g)
  carry {α β:Type} {x:Desk P α} {y:Desk P β} {f g} :
    check x f→x.Carries f y g→check y g
  vanish {α:Type} {x:Desk P α} {f}:x.Vanish f→check x f
  zero {α:Type} {x:Desk P α}:check x 0
variable [AddCommGroup A] [AddCommGroup B]
namespace Mark
variable (m:Mark P A)
def accepts (p:Flow.Packet P.flow A):Prop :=
  m.check p.desk.2 p.signal
variable {x:Desk P α} {f g:α→A}
lemma neg (h:m.check x f):m.check x (-f):=by
  simpa using m.sub m.zero h
lemma add (h:m.check x f) (k:m.check x g):m.check x (f+g):=by
  simpa using m.sub h (m.neg k)
variable {I:Type}
lemma sum (s:Finset I) (F:I→α→A) (h:∀ i,m.check x (F i)) :
    m.check x (∑ i∈s,F i):=by
  classical
  induction s using Finset.induction_on with
  | empty=>simpa using (m.zero (x:=x))
  | @insert i s hi ih =>
      rw [Finset.sum_insert hi]
      exact m.add (h i) ih
def pull (l:B →+ A):Mark P B where
  check x f:=m.check x (l ∘ f)
  sub hf hg:=by
    convert m.sub hf hg using 1
    ext
    simp
  carry h hc:=m.carry h (hc.comp _)
  vanish h:=m.vanish (h.comp _)
  zero {α} {x}:=by
    convert m.zero (x:=x) using 1
    ext
    simp
def all (M:I→Mark P A):Mark P A where
  check x f:=∀ i,(M i).check x f
  sub hf hg i:=(M i).sub (hf i) (hg i)
  carry hf hc i:=(M i).carry (hf i) hc
  vanish h i:=(M i).vanish h
  zero i:=(M i).zero
def both (m':Mark P A):Mark P A where
  check x f:=m.check x f∧m'.check x f
  sub hf hg:=⟨m.sub hf.1 hg.1,m'.sub hf.2 hg.2⟩
  carry hf h:=⟨m.carry hf.1 h,m'.carry hf.2 h⟩
  vanish h:=⟨m.vanish h,m'.vanish h⟩
  zero:=⟨m.zero,m'.zero⟩
def Stronger (n:Mark P A):Prop :=
  ∀ {α:Type} {x:Desk P α} {f:α→A},m.check x f→n.check x f
def any:Mark P A where
  check _ _:=True
  sub _ _:=trivial
  carry _ _:=trivial
  vanish _:=trivial
  zero:=trivial
end Mark
end OAI.NumberTheory.RankCircuits.Frost
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Frost
open DeskTheory
open scoped NumberField
variable {K:Type} [Field K] [NumberField K] {S:Scene}
variable {P:Setup K S} {α β A B:Type}
open NumberField
structure Shade (P:Setup K S) extends Mark P K where
  smul {α:Type} {x:Desk P α} {f}:check x f → ∀ c:K,check x (fun a=>c*f a)
structure Dye (P:Setup K S) extends Mark P (𝓞 K) where
  mul {α:Type} {x:Desk P α} {f} {c:𝓞 K} (hc:c≠0) :
    check x (fun a=>c*f a)↔check x f
section
variable {x:Desk P α}
def Clears (f:α→K) (d:𝓞 K) (g:α→𝓞 K) :=
  d≠0 ∧ ∀ i,g i=(d:K)*f i
open Classical in
def recast (d:𝓞 K) (v:K):𝓞 K :=
  if h:∃ u:𝓞 K,(u:K)=(d:K)*v then h.choose else 0
omit [NumberField K] in
lemma recast_some {d:𝓞 K} {v:K} (h:∃ u:𝓞 K,(u:K)=(d:K)*v) :
    (recast d v:K)=(d:K)*v:=by
  rw [recast,dite_eq_left h];exact h.choose_spec
lemma exists_recast [Finite α] (f:α→K) :
    ∃ d,Clears f d (recast d ∘ f):=by
  obtain ⟨⟨d,hd⟩,h⟩:=IsLocalization.exist_integer_multiples_of_finite
    (nonZeroDivisors (𝓞 K)) f
  exact ⟨d,nonZeroDivisors.ne_zero hd,fun i=>recast_some (h i)⟩
lemma exists_recast₂ [Finite α] [Finite β] (f:α→K) (g:β→K) :
    ∃ d,Clears f d (recast d ∘ f)∧Clears g d (recast d ∘ g):=by
  obtain ⟨d,hd,h⟩:=exists_recast (Sum.elim f g)
  exact ⟨d,⟨hd,fun i=>h (.inl i)⟩,hd,fun i=>h (.inr i)⟩
lemma clears_one (g:α→𝓞 K):Clears (fun a=>(g a:K)) 1 g :=
  ⟨one_ne_zero,by simp⟩
end
namespace Dye
variable (m:Dye P)
def Pass (x:Desk P α) (f:α→K) :=
  ∃ d g,Clears f d g∧m.check x g
variable {x:Desk P α} {f g:α→K}
lemma pass_iff {d} {h:α→𝓞 K} (c:Clears f d h) :
    m.Pass x f↔m.check x h:=by
  refine ⟨?_,fun a=>⟨_,_,c,a⟩⟩
  rintro ⟨e,k,C,H⟩
  have eq:(fun a=>e*h a)=fun a=>d*k a:=by
    ext a;simp [c.2,C.2,mul_left_comm]
  rw [← m.mul C.1,eq]
  exact (m.mul c.1).mpr H
lemma pass_zero:m.Pass x 0 :=
  ⟨1,0,clears_one _,m.zero⟩
lemma pass_mul (p:m.Pass x f) (c:K) :
    m.Pass x (fun a=>c*f a):=by
  by_cases hc:c=0
  · subst c
    simpa [Pi.zero_def] using (m.pass_zero (x:=x))
  obtain ⟨e,he,E⟩:=exists_recast (fun _:Unit=>c)
  have hC:(recast e c:K)=(e:K)*c:=E ()
  have ne:recast e c≠0:=by
    intro h
    rw [h] at hC
    simp [hc,he] at hC
  obtain ⟨d,F,D,H⟩:=p
  refine ⟨e*d,_,⟨mul_ne_zero he D.1,?_⟩,(m.mul ne).mpr H⟩
  intro i
  simp [D.2,hC];ring
def shade:Shade P where
  check:=m.Pass
  zero:=m.pass_zero
  sub {α} {x} {f} {g} p q:=by
    have:=x.finite
    obtain ⟨d,c₁,c₂⟩:=exists_recast₂ f g
    refine ⟨d,_,⟨c₁.1,?_⟩,m.sub ((m.pass_iff c₁).mp p) ((m.pass_iff c₂).mp q)⟩
    intro i
    rw [Pi.sub_apply,Pi.sub_apply,mul_sub, ← c₁.2 i, ← c₂.2 i];rfl
  carry {α} {β} {x} {y} {f} {g} p h:=by
    have:=x.finite;have:=y.finite
    obtain ⟨d,c₁,c₂⟩:=exists_recast₂ f g
    exact ⟨_,_,c₂,m.carry ((m.pass_iff c₁).mp p) (h.comp _)⟩
  vanish {α} {x} {f} h:=by
    have:=x.finite
    obtain ⟨_,c⟩:=exists_recast f
    exact ⟨_,_,c,m.vanish (h.comp _)⟩
  smul:=m.pass_mul
lemma shade_iff (f:α→𝓞 K) :
    m.shade.check x (fun a=>(f a:K))↔m.check x f :=
  m.pass_iff (clears_one f)
end Dye
end OAI.NumberTheory.RankCircuits.Frost
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.DeskTheory
open Spectrum Filter
open Flow (Ctx Ports Test Read Request)
open scoped NumberField RealInnerProductSpace Topology
variable {K:Type} [Field K] [NumberField K] {S:Scene}
structure Entry (K:Type) [Field K] [NumberField K] where
  color:K ≃ₐ[ℚ] K
  band:Band
  order:ℕ
variable {P:Setup K S} {α I J:Type}
def Desk.Tagged (x:Desk P α) (e:Entry K) (f:α→𝓞 K):Prop :=
  ∀ (v:FinPlace K) (F:Frame S) (j:Band),j.Inside e.band →
    (x.world v).Tag F (F.slab j) (v.2.comp e.color.toAlgHom.toRingHom) e.order f
def Desk.SubTagged {L:Type} [Field L] [NumberField L]
    (x:Desk P α) (ι:L →+* K) (e:Entry L) (f:α→𝓞 L):Prop :=
  ∀ (v:FinPlace K) (F:Frame S) (j:Band),j.Inside e.band →
    (x.world v).Tag F (F.slab j) ((v.2.comp ι).comp e.color.toAlgHom.toRingHom) e.order f
def Separate (e:I→Entry K):Prop :=
  Pairwise fun i j=>(e i).color=(e j).color →
    Disjoint (e i).band.region (e j).band.region
variable [Fintype I]
def breadth (e:I→Entry K):ℝ :=
  wt K * ∑ i,((e i).order:ℝ)
def ell (e:I→Entry K):ℝ :=
  wt K * ∑ i,(e i).order*(e i).band.ell
def mu (e:I→Entry K):ℝ :=
  wt K * ∑ i,(e i).order*(e i).band.mu
class Harvest (P:Setup K S):Prop where
  high {I J α:Type} [Fintype I] [Fintype J] (x:Desk P α)
    (e:I→Entry K) (sep:Separate e) (f:α→J→𝓞 K)
    (tag:∀ i j,x.Tagged (e i) fun a=>f a j) :
    mu e*x.H f≤x.ht
  highSub {L:Type} [Field L] [NumberField L] [IsGalois ℚ L]
    {I J α:Type} [Fintype I] [Fintype J] (x:Desk P α)
    (ι:L →+* K) (e:I→Entry L) (sep:Separate e) (f:α→J→𝓞 L)
    (tag:∀ i j,x.SubTagged ι (e i) fun a=>f a j) :
    mu e*x.H f≤x.ht
  low {I J α:Type} [Fintype I] [Fintype J] (x:Desk P α)
    (e:I→Entry K) (sep:Separate e) (f:α→J→𝓞 K)
    (tag:∀ i j,x.Tagged (e i) fun a=>f a j)
    (B:ℝ) (hB:0≤B) (hf:∀ j,Width (fun a=>f a j) B) :
    wt K*x.H f≤Fintype.card J *
      (max 0 (B - ell e)+100*Real.log (4+B+breadth e+ell e))
end OAI.NumberTheory.RankCircuits.DeskTheory
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits
open DeskTheory
open scoped NumberField
variable {F:Type} [Field F] [NumberField F] {S:Scene} {P:Setup F S}
open Spectrum
open Sharp
variable {K L:Type} [Field K] [NumberField K] [Field L] [NumberField L]
variable {α β:Type}
variable {x:Desk P α} {y:Desk P β} {f g:α→𝓞 K}
variable {ι:K →+* F} {b c:Band} {m:ℕ}
namespace DeskTheory.Desk
lemma Vanish.powerTag (h:x.Vanish f):PowerTag ι b m x f:=by
  intro v G j _
  have hz:(x.world v).M.oe G (G.slab j) ((x.world v).signal f)=0:=by
    let basis:=Module.Free.chooseBasis ℤ (𝓞 K)
    apply Over.ext basis
    intro i
    rw [map_zero,Model.coord_oe,World.coord_signal]
    exact h v G _ (G.slab_cell _) ⟨_,_,j.pos,subset_rfl⟩
      (fun a=>(basis.repr a i:Ainf v.1))
  rw [World.Tag,hz]
  exact Ideal.zero_mem _
end DeskTheory.Desk
namespace Sharp.PowerTag
lemma carry [WAPI] [IsGalois ℚ K] (h:PowerTag ι b m x f) {g:β→𝓞 K}
    (hy:x.Carries f y g):PowerTag ι b m y g:=fun v G j hj =>
  World.TagRules.carries_tag (hy v) (G.slab_cell j) ⟨j.a,j.b,subset_rfl⟩ (h v G j hj)
lemma narrow (h:PowerTag ι b m x f) (s:c ⊆ b):PowerTag ι c m x f :=
  fun v G j hj=>h v G j (hj.trans_superset s)
lemma const (x:Desk P α) (a:𝓞 K):PowerTag ι b m x (fun _=>a) :=
  (x.vanish_const a).powerTag
lemma add (hf:PowerTag ι b m x f) (hg:PowerTag ι b m x g):PowerTag ι b m x (f+g) :=
  fun v G j hj=>(hf v G j hj).add (hg v G j hj)
lemma sub (hf:PowerTag ι b m x f) (hg:PowerTag ι b m x g):PowerTag ι b m x (f-g) :=
  fun v G j hj=>(hf v G j hj).sub (hg v G j hj)
lemma of_vanish_sub (hf:PowerTag ι b m x f) (h:x.Vanish (g-f)):PowerTag ι b m x g:=by
  simpa only [sub_add_cancel] using h.powerTag.add hf
lemma mul_const (h:PowerTag ι b m x f) (c:𝓞 K):PowerTag ι b m x (fun a=>f a*c) :=
  have:=x.finite
  fun v G j hj=>(h v G j hj).mul_const c
lemma sum {I:Type} {s:Finset I} {f:I→α→𝓞 K}
    (h:∀ i∈s,PowerTag ι b m x (f i)):PowerTag ι b m x (fun a => ∑ i∈s,f i a):=by
  classical
  induction s using Finset.induction with
  | empty=>simp only [Finset.sum_empty];exact const x 0
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self ..)).add (ih fun k hk=>h k (Finset.mem_insert_of_mem hk))
lemma map (h:PowerTag ι b m x f) (j:K →+* L) (ι':L →+* F) (hj:ι'.comp j=ι) :
    PowerTag ι' b m x (NumberField.RingOfIntegers.mapRingHom j ∘ f):=by
  have:=x.finite
  subst ι
  intro v G k hk
  exact (h v G k hk).map _ _ rfl
lemma one_iff:PowerTag ι b 1 x f↔x.Tag b (NumberField.RingOfIntegers.mapRingHom ι ∘ f):=by
  unfold PowerTag Desk.Tag
  simp only [World.tag_one _ _ (Frame.slab_cell ..)]
  rfl
end Sharp.PowerTag
end OAI.NumberTheory.RankCircuits
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Frost
open DeskTheory
open scoped NumberField
variable {K:Type} [Field K] [NumberField K] {S:Scene}
variable {P:Setup K S} {α β A B:Type}
open NumberField Spectrum Square
variable [PrismAPI] [IsGalois ℚ K]
def entry (n:ℕ) (s:Stamp) (σ:Gal(K/ℚ)):Entry K :=
  ⟨σ,s.toBand,s.m n⟩
variable (P)
def hue (n:ℕ) (s:Stamp) (σ:Gal(K/ℚ)):Dye P where
  check x f:=x.Tagged (entry n s σ) f
  sub hf hg v F j hj:=(hf v F j hj).sub (hg v F j hj)
  carry h c v F j hj :=
    (c v).tag (F.slab_cell j) ⟨j.a,j.b,subset_rfl⟩ (h v F j hj)
  vanish h:=h.powerTag
  zero:=Sharp.PowerTag.const _ _
  mul hc :=
    ⟨fun h v F j hj=>(World.tag_mul_cancel hc _ _).mp (h v F j hj),
     fun h v F j hj=>(World.tag_mul_cancel hc _ _).mpr (h v F j hj)⟩
lemma hue_mono (n:ℕ) {s t:Stamp} (h:t ≤ s) (σ:Gal(K/ℚ)) :
    (hue P n s σ).shade.toMark.Stronger (hue P n t σ).shade.toMark:=by
  have le:t.m n ≤ s.m n :=
    Nat.ceil_mono (mul_le_mul_of_nonneg_left h.2 (by positivity))
  rintro α x f ⟨d,g,c,hg⟩
  exact ⟨_,_,c,fun v F j hj =>
    Ideal.pow_le_pow_right le (hg v F j (hj.trans_superset h.1))⟩
abbrev SpectrumWire (K L:Type) [Field K] [NumberField K]:=Gal(K/ℚ)→L→K
variable {P} {L:Type}
def palette (shades:Gal(K/ℚ)→L→Shade P) :
    Mark P (SpectrumWire K L) :=
  Mark.all fun σ=>Mark.all fun i =>
    (shades σ i).toMark.pull {
      toFun v:=v σ i
      map_zero':=rfl
      map_add' _ _:=rfl }
variable (P) in
def crayon (L:Type) (n:ℕ) (s:Stamp) :
    Mark P (SpectrumWire K L) :=
  palette fun σ _=>(hue P n s σ).shade
lemma crayon_mono (n:ℕ) {s t:Stamp} (h:t ≤ s) :
    (crayon P L n s).Stronger (crayon P L n t) :=
  fun h' σ i=>hue_mono P n h σ (h' σ i)
def spray:(L→𝓞 K) →+ SpectrumWire K L where
  toFun v _ i:=v i
  map_zero':=rfl
  map_add' _ _:=rfl
lemma spray_iff (n:ℕ) (s:Stamp) (x:Desk P α) (f:α→L→𝓞 K) :
    (crayon P L n s).check x (spray ∘ f) ↔
    ∀ σ i,x.Tagged (entry n s σ) (fun a=>f a i) :=
  forall_congr' fun σ=>forall_congr' fun _=>(hue P n s σ).shade_iff _
variable [Fintype L]
def act (A:Gal(K/ℚ)→Matrix L L K) :
    SpectrumWire K L →+ SpectrumWire K L where
  toFun v σ:=(A σ).mulVec (v σ)
  map_zero':=funext fun _=>Matrix.mulVec_zero _
  map_add' _ _:=funext fun _=>Matrix.mulVec_add ..
def maskMap (A:Gal(K/ℚ)→Matrix L L K) :
    (L→𝓞 K)×(L→𝓞 K) →+ SpectrumWire K L :=
  spray.comp (.snd ..) - (act A).comp (spray.comp (.fst ..))
variable (P) in
def dyeMask (n:ℕ) (s:Stamp) (A:Gal(K/ℚ)→Matrix L L K) :
    Mark P ((L→𝓞 K)×(L→𝓞 K)) :=
  (crayon P L n s).pull (maskMap A)
omit [PrismAPI] [IsGalois ℚ K] in
lemma act_palette {shades:Gal(K/ℚ)→L→Shade P}
    {A:Gal(K/ℚ)→Matrix L L K}
    (ha:∀ σ i j,A σ i j≠0→shades σ i=shades σ j) :
    (palette shades).Stronger ((palette shades).pull (act A)):=by
  intro α x f h σ i
  change (shades σ i).check x (fun a => ∑ j,A σ i j*f a σ j)
  rw [show (fun a => ∑ j,A σ i j*f a σ j) =
      ∑ j,fun a=>A σ i j*f a σ j by ext;simp]
  apply Mark.sum
  intro j
  by_cases ne:A σ i j=0
  · simp only [ne,zero_mul];exact (shades σ i).zero
  rw [ha σ i j ne]
  exact (shades σ j).smul (h σ j) _
lemma act_crayon (A:Gal(K/ℚ)→Matrix L L K) (n:ℕ) (s:Stamp) :
    (crayon P L n s).Stronger ((crayon P L n s).pull (act A)) :=
  act_palette fun _ _ _ _=>rfl
variable {A:Gal(K/ℚ)→Matrix L L K} {n:ℕ} {s:Stamp} {x:Desk P α}
end OAI.NumberTheory.RankCircuits.Frost
end
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Casting
open OAI.NumberTheory.RankCircuits Square
namespace Scenery
open Real NumberField DeskTheory
variable (z:Scenery)
set_option maxRecDepth 4096 in
def Rings (s:Stamp):Prop:=2*z.trim<s.ell
set_option maxRecDepth 4096 in
lemma trim_nn:0≤z.trim:=by unfold trim;positivity
set_option maxRecDepth 4096 in
lemma rings_mono {s t:Stamp} (l:s≤t) (r:z.Rings s):z.Rings t:=by
  obtain ⟨a,b⟩:=Band.subset_iff.mp l.1
  apply r.trans_le
  rw [Band.ell_eq,Band.ell_eq]
  exact sub_le_sub (log_le_log s.pos' b) (log_le_log t.pos a)
set_option maxRecDepth 4096 in
def core (s:Stamp) (h:z.Rings s):Stamp where
  a:=s.a*exp z.trim
  b:=s.b/exp z.trim
  pos:=mul_pos s.pos (exp_pos _)
  lt:=by
    rw [← log_lt_log_iff (mul_pos s.pos (exp_pos _)) (div_pos s.pos' (exp_pos _)),
      log_mul s.pos.ne' (exp_pos _).ne',log_div s.pos'.ne' (exp_pos _).ne',log_exp]
    rw [Rings,Band.ell_eq] at h;linarith
  t:=s.t
  t_pos:=s.t_pos
  b_le:=by
    have e:=one_le_exp z.trim_nn
    refine (div_le_self s.pos'.le e).trans (s.b_le.trans ?_)
    rw [← mul_assoc]
    exact le_mul_of_one_le_right (mul_nonneg (by norm_num) s.pos.le) e
set_option maxRecDepth 4096 in
lemma core_le {s} (h:z.Rings s):z.core s h ≤ s :=
  ⟨Band.subset_iff.mpr
    ⟨le_mul_of_one_le_right s.pos.le (one_le_exp z.trim_nn),
     div_le_self s.pos'.le (one_le_exp z.trim_nn)⟩,le_rfl⟩
set_option maxRecDepth 4096 in
lemma core_mono {s t hs ht} (l:s≤t):z.core s hs≤z.core t ht :=
  let ⟨a,b⟩:=Band.subset_iff.mp l.1
  ⟨Band.subset_iff.mpr
    ⟨mul_le_mul_of_nonneg_right a (exp_pos _).le,
     div_le_div_of_nonneg_right b (exp_pos _).le⟩,l.2⟩
set_option maxRecDepth 4096 in
lemma core_ell {s} (h:z.Rings s):(z.core s h).ell=s.ell - 2*z.trim:=by
  rw [Band.ell_eq,Band.ell_eq]
  unfold core
  rw [log_div s.pos'.ne' (exp_pos _).ne',log_mul s.pos.ne' (exp_pos _).ne',log_exp]
  ring
set_option maxRecDepth 4096 in
def Hears {α:Type} (d:Desk z.theater.P α) (s:Stamp) (f:α→z.Rod):Prop :=
  ∀ h σ i,d.Tagged (Frost.entry z.n (z.core s h) σ) (fun a=>f a i)
set_option maxRecDepth 4096 in
def Soft (x:ℝ) (r:z.Rod):Prop :=
  ∀ i, |(z.encode r i:ℝ)| ≤ exp (z.n*(x - z.fold))
set_option maxRecDepth 4096 in
lemma soft_zero {x} (hx:x<z.fold) {r} (t:z.Soft x r):r=0:=by
  apply z.encode.injective
  rw [map_zero];funext i
  have u:=(t i).trans_lt (exp_lt_one_iff.mpr
    (mul_neg_of_pos_of_neg z.stage.n_pos (sub_neg.mpr hx)))
  norm_cast at u
  rw [abs_lt] at u
  exact (show z.encode r i=0 by omega)
end Scenery
end OAI.NumberTheory.EllipticRank.Casting
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Sharp
open DeskTheory Real Module
open scoped NumberField
variable {F:Type} [Field F] [NumberField F] {S:Scene}
open scoped Classical in
def discFactor (m:ℕ):ℝ :=
  if ∃ k:ℕ,m=2^k then 1 else 4
structure Packets (P:Setup F S) (C:ℝ):Prop where
  branch
      (ι:F →+* F) (b:Band) (ratio:b.b≤2*b.a) (m:ℕ) (hm:0 < m)
      (w:ℝ) (hw:HR.rad F≤exp w) (B:Finset (𝓞 F)) (hne:B.Nonempty)
      (size:∀ a∈B, ∀ σ:Arch F, ‖σ a‖ ≤ exp w)
      (g:ℝ) (hg:1≤g) :
    ∃ x:Batch P F,x.Tagged ι b m∧(∀ a i,x.signal a i∈B) ∧
      log B.card - m*b.ell - finrank ℚ F*m*exp (-g)≤x.e ∧
      x.h ≤ m*b.mu *
        (w+m*(discFactor m*(rdLog F/2)+C*log (2/b.ell)) +
          C*g^6/b.ell)
  allColors
      (b:Band) (ratio:b.b≤2*b.a) (m:ℕ) (hm:0 < m)
      {I:Type} [Fintype I] (v:Basis I ℤ (𝓞 F))
      (w:ℝ) (hw:0≤w) (B:Finset ℤ) (hne:B.Nonempty)
      (size:∀ a∈B, |(a:ℝ)| ≤ exp w)
      (g:ℝ) (hg:1≤g) :
    ∃ x:Batch P F,(∀ ι:F →+* F,x.Tagged ι b m) ∧
      (∀ a i j,v.repr (x.signal a i) j∈B) ∧
      finrank ℚ F*(log B.card - m*b.ell - m*exp (-g))≤x.e ∧
      x.h≤finrank ℚ F*(m*b.mu) *
        (w+m*(C*log (2/b.ell))+C*g^6/b.ell)
end OAI.NumberTheory.RankCircuits.Sharp
end
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Casting
open OAI.NumberTheory.RankCircuits DeskTheory
structure Score {K:Type} [Field K] [NumberField K] {S}
    (P:Setup K S) (K0:ℝ):Prop where
  laws:Laws P
  harvest:Harvest P
  packets:Sharp.Packets P (K0/100000000)
variable [Spectrum.WAPI]
def Uniform (K0:ℝ):Prop :=
  ∀ (K:Type) [Field K] [NumberField K] [IsGalois ℚ K],(∃ i:K,i^2 = -1) →
    ∀ {d} (h:ConcertHost K d),Score h.desk.setup K0
end OAI.NumberTheory.EllipticRank.Casting
end
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Casting
open OAI.NumberTheory.RankCircuits Square
namespace Rect
open Usher NumberField
variable {K L J:Type} [Field K]
def Blurred (A:Matrix L L K) (m:ℕ) :=
  ∃ B,Integral B∧A=(m:K)•B
lemma blurred_zero (m:ℕ):Blurred (0:Matrix L L K) m :=
  ⟨0,integral_zero,by rw [smul_zero]⟩
lemma blurred_multiple {A:Matrix L L K} (h:Integral A)
    {m n:ℕ} (dv:m ∣ n):Blurred ((n:K)•A) m:=by
  obtain ⟨l,rfl⟩:=dv
  rw [Nat.cast_mul,mul_smul]
  exact ⟨_,h.smul (isIntegral_natCast _),rfl⟩
variable [Fintype L]
lemma Blurred.act {A:Matrix L L K} {m:ℕ} (h:Blurred A m)
    (x:L→𝓞 K):∃ y,Track.act A x=m•y:=by
  obtain ⟨B,h,rfl⟩:=h
  refine ⟨Track.act B x, ?_⟩
  have e:=Track.coe_act (h.smul (isIntegral_natCast m)) x
  rw [Matrix.smul_mulVec, ← Track.coe_act h x] at e
  funext i
  rw [Pi.smul_apply,nsmul_eq_mul]
  ext
  push_cast
  exact congrFun e i
variable [NumberField K] [Fintype J]
lemma blurred_coord {a:Cols K L J} {m:ℕ} (h:∀ j σ,Blurred (a j σ) m)
    (k:Kit K) (σ) (x) (i) :
    (k.coord L (columns a 1 σ x) i:ZMod m)=0:=by
  obtain ⟨y,hy⟩:∃ y,columns a 1 σ x=m•y:=by
    choose y hy using fun j=>(h j σ).act (x j)
    exact ⟨∑ j,y j,by simp [columns,hy,Finset.smul_sum]⟩
  rw [hy,map_nsmul,Pi.smul_apply,nsmul_eq_mul]
  simp
end Rect
end OAI.NumberTheory.EllipticRank.Casting
end
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Casting
open OAI.NumberTheory.RankCircuits DeskTheory Sharp
variable {K:Type} [Field K] [NumberField K] {S:Scene} {P:Setup K S} {c d:ℝ}
lemma toll_log (b:Band) (r:b.b≤2*b.a):0≤Real.log (2/b.ell):=by
  apply Real.log_nonneg
  rw [le_div_iff₀ b.ell_pos,one_mul]
  exact (Real.log_le_self (div_pos b.pos' b.pos).le).trans ((div_le_iff₀ b.pos).mpr r)
lemma toll (p:Packets P c) (h:c≤d):Packets P d where
  branch i b r m pm w pw B n s g pg:=by
    obtain ⟨x,u,v,t,k⟩:=p.branch i b r m pm w pw B n s g pg
    refine ⟨x,u,v,t,k.trans ?_⟩
    have:=b.mu_pos;have:=b.ell_pos
    gcongr;exact toll_log b r
  allColors b r m pm _ _ base w pw B n s g pg:=by
    obtain ⟨x,u,v,t,k⟩:=p.allColors b r m pm base w pw B n s g pg
    refine ⟨x,u,v,t,k.trans ?_⟩
    have:=b.mu_pos;have:=b.ell_pos
    gcongr;exact toll_log b r
end OAI.NumberTheory.EllipticRank.Casting
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits
open NumberField Real DeskTheory
namespace Band
variable (b:Band) (K:Type) [Field K] [NumberField K]
def edge :=
  (b.a⁻¹*log b.a⁻¹ - b.b⁻¹*log b.b⁻¹ - b.mu*log b.mu)/2
def feeG (w:ℝ) :=
  b.mu*(w+(1 - eulerMascheroniConstant)/2)+b.edge
def target :=
  b.mu*((rdLog K - log (2*π) - eulerMascheroniConstant)/2+wt K*b.ell)+b.edge
lemma feeG_eq (w:ℝ) :
    b.feeG w=b.target K+wt K*b.mu*(HR.vol K w - b.ell):=by
  unfold feeG target HR.vol HR.gaussianVol wt
  have:=deg_cast_pos K
  field_simp
  ring
end Band
namespace DeskTheory
namespace Coupon
def Forecast {M U:Type} (b:Band) (w g:ℝ) (center:M→ℂ) (d:ℝ)
    (cue:M→U):Prop :=
  ∃ c:U→ℂ, ∀ m,
    ‖center m - c (cue m)‖ ≤ exp (w-g) ∧
    ‖c (cue m)‖ ≤ exp (w+d*b.a - 3*g)
variable {K F:Type} [Field K] [Field F] {I L:Type}
abbrev Symbols (s:I→Finset (L→𝓞 K)) (M:Type) :=
  M × ∀ i, ↥(s i)
variable {s:I→Finset (L→𝓞 K)} {M:Type}
def reading (z:I→L→M→𝓞 K) (i:I) (l:L) (x:Symbols s M):𝓞 K :=
  z i l x.1+(x.2 i).val l
def ticket (ι:K →+* F) (d:ℝ) {U:Arch K→Type}
    (q:∀ σ,M→U σ):Ticket F (Symbols s M) :=
  fun σ↦Flow.Test.exact d (fun x↦q (σ.comp ι) x.1)
variable [NumberField K] [NumberField F] {S:Scene} {P:Setup F S}
variable [Fintype I] [Fintype L]
structure DeskOK (ι:K →+* F) (b:I→Band) (w:I→ℝ) (g:I→Arch K→ℝ)
    (z:I→L→M→𝓞 K) (x:Desk P (Symbols s M)):Prop where
  tag (i l):x.Tag (b i) (fun a↦RingOfIntegers.mapRingHom ι (reading z i l a))
  e:x.e=log (Nat.card M) +
    ∑ i,(log (s i).card - Fintype.card L*(b i).ell)
  liquid (d:ℝ) (hd:0<d) {U:Arch K→Type} (q:∀ σ,M→U σ)
      (h:∀ i l σ,Forecast (b i) (w i) (g i σ)
        (fun m↦σ (z i l m)) d (q σ)) :
    x.liquid (ticket ι d q) ≤
      wt K*d*(∑ σ,Config.rangeLog (q σ)) +
      Fintype.card L * ∑ i,((b i).feeG (w i) +
        100/(b i).a*(wt K * ∑ σ,exp (-g i σ)))
end Coupon
class Gaussian {F:Type} [Field F] [NumberField F] {S:Scene} (P:Setup F S):Prop where
  coupon {K:Type} [Field K] [NumberField K] (ι:K →+* F) :
    ∃ B:ℝ,0≤B ∧
    ∀ {I L:Type} [Fintype I] [Fintype L]
      (b:I→Band) (w:I→ℝ) (g:I→Arch K→ℝ),
      (∀ i,(b i).b≤2*(b i).a) →
      (∀ i σ,10≤g i σ) →
      (∀ i σ,g i (star σ)=g i σ) →
      (∀ i σ,HR.spanN (g i σ) ∣ Fintype.card L) →
      (∀ i σ,B+g i σ≤w i) →
      ∃ s:I→Finset (L→𝓞 K),
        (∀ i,HR.Alphabet (w i) (g i) (s i)) ∧
        ∀ {M:Type} [Nonempty M] [Finite M] (z:I→L→M→𝓞 K),
          ∃ x:Desk P (Coupon.Symbols s M),Coupon.DeskOK ι b w g z x
end DeskTheory
end OAI.NumberTheory.RankCircuits
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Analytic
open DeskTheory Sharp Real NumberField Module Filter
variable {F K:Type} [Field F] [NumberField F] [Field K] [NumberField K] {S:Scene}
structure Caps (P:Setup F S) (ι:K →+* F) (m:ℕ) (T:ℝ):Prop where
  cube (x:Batch P K) (b:Band) (ratio:b.b≤2*b.a)
      (tag:x.Tagged ι b m) (w:ℝ) (hw:x.Cube w) :
    x.e≤finrank ℚ K*(w+T*exp (-w) - rdLog K/2) - m*b.ell
  rms (x:Batch P K) (b:Band) (ratio:b.b≤2*b.a)
      (tag:x.Tagged ι b m) (w:Arch K→ℝ)
      (hw:∀ a σ,RMS (fun i↦har σ (x.signal a i)) (exp (w σ))) :
    x.e≤(∑ σ,(w σ+T*exp (-w σ)+HR.gaussianVol - rdLog K/2)) - m*b.ell
def Coarse (P:Setup F S) (ι:K →+* F):Prop :=
  ∃ C:ℝ, ∀ᶠ t:ℝ in atTop, ∀ m:ℕ,(∃ k:ℕ,m=2^k) →
    exp (0.4*t) ≤ m→(m:ℝ)≤2*exp (t/2) →
    ∀ᶠ w:ℝ in atTop,
      ∃ b:Band, ∃ x:Batch P K,
        |b.a - exp t| ≤ exp (-2*t) ∧
        |b.b - 1.5*exp t| ≤ exp (-2*t) ∧
        x.Cube w∧x.Tagged ι b m ∧
        finrank ℚ K*(w - rdLog K/2) - m*b.ell - exp (-t)≤x.e ∧
        x.excess b m≤C*m^2*exp (-t)*t
def Calibrated (P:Setup F S) (ι:K →+* F):Prop :=
  ∀ (m:ℕ) (δ B ε:ℝ),0 < m→0<δ→0<ε →
    ∀ᶠ w:ℝ in atTop,
      ∀ (b:Band),δ≤b.a→b.a≤B→b.b≤2*b.a→δ≤b.b - b.a →
      ∀ (x:Batch P K),x.Cube w→x.Tagged ι b m →
        m^2*b.target K - ε*(1 + |x.e - finrank ℚ K*w|)≤x.excess b m
class Destruction (P:Setup F S):Prop where
  caps {K:Type} [Field K] [NumberField K] [IsGalois ℚ K]
    (ι:K →+* F) (m:ℕ):∃ T:ℝ,0≤T∧Caps P ι m T
  eliminate {K:Type} [Field K] [NumberField K] [IsGalois ℚ K] [IsTotallyComplex K]
    (ι:K →+* F) :
    Coarse P ι→Calibrated P ι∧PNT.Effective
end OAI.NumberTheory.RankCircuits.Analytic
end
noncomputable section
open scoped Classical
namespace OAI.NumberTheory.RankCircuits.Leaf
structure Prob (A:Type*) where
  avg:(A→ℝ)→ℝ
  avg_const:∀ c,avg (fun _=>c)=c
  avg_add (f g:A→ℝ):avg (fun x=>f x+g x)=avg f+avg g
  mul_avg (c:ℝ) (f:A→ℝ):c*avg f=avg (fun x=>c*f x)
  avg_mono {f g:A→ℝ}:(∀ x,f x≤g x)→avg f≤avg g
namespace Prob
@[simp] theorem avg_const_eq {A:Type*} (p:Prob A) (c:ℝ):p.avg (fun _=>c)=c:=p.avg_const c
variable {A B C D:Type*} (p:Prob A)
lemma ext {p q:Prob A} (h:∀ f,p.avg f=q.avg f):p=q:=by
  cases p;cases q;congr;exact funext h
lemma avg_congr {f g:A→ℝ} (h:∀ x,f x=g x):p.avg f=p.avg g :=
  congrArg _ (funext h)
lemma avg_mul (f:A→ℝ) (c:ℝ):p.avg f*c=p.avg (fun x=>f x*c):=by
  rw [mul_comm,mul_avg]
  exact p.avg_congr fun _=>mul_comm ..
lemma avg_neg (f:A→ℝ):p.avg (fun x => - f x) = -p.avg f:=by
  simpa using (p.mul_avg (-1) f).symm
lemma avg_sub (f g:A→ℝ) :
    p.avg (fun x=>f x - g x)=p.avg f - p.avg g:=by
  simp only [sub_eq_add_neg,avg_add,avg_neg]
lemma avg_le {f:A→ℝ} {c:ℝ} (h:∀ x,f x≤c):p.avg f≤c :=
  (p.avg_mono h).trans (p.avg_const _).le
lemma le_avg {f:A→ℝ} {c:ℝ} (h:∀ x,c≤f x):c≤p.avg f :=
  (p.avg_const _).symm.le.trans (p.avg_mono h)
lemma avg_sum (s:Finset B) (f:A→B→ℝ) :
    p.avg (fun x => ∑ i∈s,f x i) = ∑ i∈s,p.avg (fun x=>f x i):=by
  induction s using Finset.induction_on with
  | empty=>simp
  | @insert i s hi ih=>simp only [Finset.sum_insert hi,avg_add,ih]
lemma nonempty (p:Prob A):Nonempty A:=by
  by_contra! h
  simpa using p.avg_congr (f:=fun _=>0) (g:=fun _=>1) (fun a=>isEmptyElim a)
def event (s:A→Prop):ℝ :=
  p.avg fun x=>if s x then 1 else 0
lemma event_eq (s:A→Prop) [DecidablePred s] :
    p.event s=p.avg (fun x=>if s x then 1 else 0):=by
  unfold event
  apply p.avg_congr
  intro x
  split_ifs <;> rfl
lemma event_nonneg (s:A→Prop):0≤p.event s:=by
  unfold event
  exact p.le_avg fun x=>by split <;> norm_num
lemma event_le_one (s:A→Prop):p.event s≤1:=by
  unfold event
  exact p.avg_le fun x=>by split <;> norm_num
lemma event_mono {s t:A→Prop} (h:∀ x,s x→t x):p.event s≤p.event t:=by
  unfold event
  apply p.avg_mono
  intro x
  split
  · rename_i hx
    rw [ite_eq_left (h x hx)]
  · split <;> norm_num
def mass (x:A):ℝ :=
  p.event (· = x)
lemma mass_nonneg (x:A):0≤p.mass x:=p.event_nonneg _
lemma mass_le_one (x:A):p.mass x≤1:=p.event_le_one _
lemma avg_ite (x:A) [DecidableEq A] (f:A→ℝ) :
    p.avg (fun y=>if y=x then f y else 0)=p.mass x*f x:=by
  rw [mass,event_eq,avg_mul]
  apply p.avg_congr
  intro y
  split_ifs with h
  · subst y;rw [one_mul]
  · rw [zero_mul]
lemma avg_eq_sum [Fintype A] (f:A→ℝ) :
    p.avg f = ∑ x,p.mass x*f x:=by
  have h:=p.avg_sum Finset.univ fun y x=>if y=x then f y else 0
  simpa [avg_ite] using h
@[simp] theorem sum_mass [Fintype A] : ∑ x,p.mass x=1:=by
  simpa using (p.avg_eq_sum (fun _=>1)).symm
lemma mass_ext [Finite A] {p q:Prob A} (h:∀ x,p.mass x=q.mass x):p=q:=by
  let:=Fintype.ofFinite A
  exact ext fun f=>by rw [p.avg_eq_sum,q.avg_eq_sum,funext h]
lemma avg_mono_support [Finite A] {f g:A→ℝ}
    (h:∀ x,0<p.mass x→f x≤g x):p.avg f≤p.avg g:=by
  let:=Fintype.ofFinite A
  rw [avg_eq_sum,avg_eq_sum]
  apply Finset.sum_le_sum
  intro x _
  rcases (p.mass_nonneg x).eq_or_lt with hx|hx
  · rw [← hx,zero_mul,zero_mul]
  exact mul_le_mul_of_nonneg_left (h x hx) hx.le
lemma avg_comm [Finite A] (q:Prob B) (f:A→B→ℝ) :
    p.avg (fun x=>q.avg (f x))=q.avg (fun y=>p.avg (f · y)):=by
  let:=Fintype.ofFinite A
  simp only [p.avg_eq_sum,q.avg_sum,q.mul_avg]
def ofMass [Finite A] (m:A→ℝ) (h:∀ x,0 ≤ m x) (hs : ∑ᶠ x,m x=1) :
    Prob A where
  avg f := ∑ᶠ x,m x*f x
  avg_const c:=by
    let:=Fintype.ofFinite A
    rw [finsum_eq_sum_of_fintype] at hs ⊢
    rw [← Finset.sum_mul,hs,one_mul]
  avg_add f g:=by
    let:=Fintype.ofFinite A
    simp only [finsum_eq_sum_of_fintype,mul_add,Finset.sum_add_distrib]
  mul_avg c f:=by
    let:=Fintype.ofFinite A
    simp only [finsum_eq_sum_of_fintype,Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _=>mul_left_comm ..
  avg_mono hh:=by
    let:=Fintype.ofFinite A
    simp only [finsum_eq_sum_of_fintype]
    exact Finset.sum_le_sum fun x _=>mul_le_mul_of_nonneg_left (hh x) (h x)
@[simp] theorem mass_ofMass [Finite A] (m:A→ℝ) (h hs) (x:A) :
    (ofMass m h hs).mass x=m x:=by
  let:=Fintype.ofFinite A
  simp [mass,event,ofMass,finsum_eq_sum_of_fintype]
def point (x:A):Prob A where
  avg f:=f x
  avg_const _:=rfl
  avg_add _ _:=rfl
  mul_avg _ _:=rfl
  avg_mono h:=h x
@[simp] theorem avg_point (x:A) (f:A→ℝ):(point x).avg f=f x:=rfl
lemma mass_point [DecidableEq A] (x y:A):(point x).mass y=if x=y then 1 else 0:=by
  rw [mass,event_eq,avg_point]
def bind (q:A→Prob B):Prob B where
  avg f:=p.avg fun x=>(q x).avg f
  avg_const c:=by simp
  avg_add f g:=by simp only [avg_add]
  mul_avg c f:=by simp only [mul_avg]
  avg_mono h:=p.avg_mono fun x=>(q x).avg_mono h
def map (f:A→B):Prob B:=p.bind (point <| f ·)
def prod (q:Prob B):Prob (A×B) :=
  p.bind fun x=>q.map (x, ·)
@[simp] theorem avg_map (f:A→B) (g:B→ℝ) :
    (p.map f).avg g=p.avg (fun x=>g (f x)):=rfl
@[simp] theorem avg_prod (q:Prob B) (f:A×B→ℝ) :
    (p.prod q).avg f=p.avg (fun x=>q.avg (fun y=>f (x,y))):=rfl
@[simp] theorem map_id:p.map (fun x=>x)=p:=rfl
@[simp] theorem map_map (f:A→B) (g:B→C) :
    (p.map f).map g=p.map (fun x=>g (f x)):=rfl
lemma event_map (f:A→B) (s:B→Prop) :
    (p.map f).event s=p.event (fun x=>s (f x)):=by
  unfold event
  rw [avg_map]
lemma mass_map (f:A→B) (b:B) :
    (p.map f).mass b=p.event (fun x=>f x=b) :=
  p.event_map f _
lemma mass_map_ge (f:A→B) (a:A):p.mass a≤(p.map f).mass (f a):=by
  rw [mass_map,mass]
  exact p.event_mono fun _=>congrArg f
lemma mass_map_inj {f:A→B} (hf:Function.Injective f) (a:A) :
    (p.map f).mass (f a)=p.mass a:=by
  simp only [mass_map,hf.eq_iff]
  rfl
@[simp] theorem mass_prod (q:Prob B) (z:A×B) :
    (p.prod q).mass z=p.mass z.1*q.mass z.2:=by
  rcases z with ⟨a,b⟩
  unfold mass event
  rw [avg_prod,p.avg_mul]
  apply p.avg_congr
  intro x
  rw [q.mul_avg]
  apply q.avg_congr
  intro y
  simp only [Prod.mk.injEq]
  split_ifs with h h₁ h₂ <;> simp_all
@[simp] theorem map_fst (q:Prob B) :
    (p.prod q).map Prod.fst=p:=ext fun _=>by simp
@[simp] theorem map_snd (q:Prob B) :
    (p.prod q).map Prod.snd=q:=ext fun _=>by simp
lemma map_prod (q:Prob B) (f:A→C) (g:B→D) :
    (p.prod q).map (fun z=>(f z.1,g z.2))=(p.map f).prod (q.map g):=rfl
lemma map_swap [Finite A] (q:Prob B) :
    (p.prod q).map Prod.swap=q.prod p :=
  ext fun f=>p.avg_comm q (fun x y=>f (y,x))
def tv (q:Prob A):ℝ :=
  p.event (fun x=>p.mass x≥q.mass x) - q.event (fun x=>p.mass x≥q.mass x)
def entropy:ℝ :=
  p.avg (fun x => -Real.log (p.mass x))
end Prob
def unif (A:Type*) [Finite A] [Nonempty A]:Prob A :=
  Prob.ofMass (fun _=>(Nat.card A:ℝ)⁻¹)
    (fun _=>by positivity) (by
      let:=Fintype.ofFinite A
      rw [finsum_eq_sum_of_fintype]
      simp [Nat.card_eq_fintype_card,Fintype.card_ne_zero])
variable {A B:Type*} [Finite A] [Nonempty A] [Finite B] [Nonempty B]
@[simp] theorem mass_unif (x:A):(unif A).mass x=(Nat.card A:ℝ)⁻¹ :=
  Prob.mass_ofMass ..
@[simp] theorem prod_unif:(unif A).prod (unif B)=unif (A×B):=by
  apply Prob.mass_ext
  intro z
  rw [Prob.mass_prod,mass_unif,mass_unif,mass_unif,
    Nat.card_prod,Nat.cast_mul,mul_inv]
lemma map_unif (e:A ≃ B) :
    (unif A).map e=unif B:=by
  apply Prob.mass_ext
  intro y
  obtain ⟨x,rfl⟩:=e.surjective y
  rw [Prob.mass_map_inj _ e.injective,mass_unif,mass_unif,
    Nat.card_congr e]
end OAI.NumberTheory.RankCircuits.Leaf
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.DES
open Leaf Tally
def pairs (t:Finset ℝ):=(t ×ˢ t).filter fun p=>p.1<p.2
lemma mem_pairs {t:Finset ℝ} {p} :
    p∈pairs t↔p.1∈t∧p.2∈t∧p.1<p.2:=by simp [pairs,and_assoc]
lemma pairs_empty:pairs ∅ = ∅ := by simp [pairs]
lemma pairs_singleton (a):pairs {a} = ∅ := by simp [pairs]
lemma pairs_add {t:Finset ℝ} {a} (ha:∀ i∈t,i<a)
    {A:Type*} [AddCommMonoid A] (f:ℝ×ℝ→A) :
    ∑ p∈pairs (insert a t),f p =
      (∑ i∈t,f (i,a)) + ∑ p∈pairs t,f p:=by
  have han:a∉t:=fun h=>(ha a h).false
  have u:pairs (insert a t)=(t ×ˢ {a}) ∪ pairs t:=by
    ext ⟨i,j⟩
    simp only [mem_pairs,Finset.mem_insert,Finset.mem_union,Finset.mem_product,
      Finset.mem_singleton]
    grind
  rw [u,Finset.sum_union (by
    simp only [Finset.disjoint_left,Finset.mem_product,Finset.mem_singleton,mem_pairs]
    grind),Finset.sum_product]
  simp
lemma pairs_expand (t:Finset ℝ) {A:Type*} [AddCommMonoid A] (f:ℝ→ℝ→A) :
    (∑ p∈pairs t,(f p.1 p.2+f p.2 p.1)) + ∑ i∈t,f i i =
      ∑ i∈t, ∑ j∈t,f i j:=by
  induction t using Finset.induction_on_max with
  | empty=>simp [pairs_empty]
  | insert a t ha ih =>
    have han:a∉t:=fun h=>(ha a h).false
    rw [pairs_add ha]
    simp only [Finset.sum_insert han]
    rw [Finset.sum_add_distrib,Finset.sum_add_distrib (s:=t), ← ih]
    abel
lemma pairs_cross (t:Finset ℝ) (a b:ℝ→ℝ) :
    (∑ p∈pairs t,(a p.1*b p.2+a p.2*b p.1)) =
      ∑ i∈t,a i*((∑ j∈t,b j) - b i):=by
  simp_rw [mul_sub,Finset.mul_sum]
  rw [Finset.sum_sub_distrib,eq_sub_iff_add_eq]
  exact pairs_expand t (fun i j=>a i*b j)
lemma pairs_cost (t:Finset ℝ) (a:ℝ→ℝ) (ha:∀ i∈t,0≤a i) :
    (∑ p∈pairs t,a p.1*a p.2)≤(∑ i∈t,a i)^2:=by
  rw [sq,Finset.sum_mul_sum, ← Finset.sum_product']
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset ..) fun p hp _ =>
    mul_nonneg (ha _ (Finset.mem_product.mp hp).1) (ha _ (Finset.mem_product.mp hp).2)
private lemma realization {A:Type*} (t:Finset ℝ) (q:ℝ→Prob A) :
    ∃ P:Prob (ℝ→A),
      (∀ i∈t, ∀ f:A→ℝ,P.avg (fun x=>f (x i))=(q i).avg f) ∧
      (∀ i∈t, ∀ j∈t,i<j → ∀ f:A→A→ℝ,
        P.avg (fun x=>f (x i) (x j))=(q i).avg (fun a=>(q j).avg (f a))):=by
  induction t using Finset.induction_on_max with
  | empty=>exact ⟨(q 0).map fun a _=>a,by simp⟩
  | insert a t ha ih =>
    obtain ⟨P,h,g⟩:=ih
    refine ⟨(P.prod (q a)).map (fun z j=>if j=a then z.2 else z.1 j), ?_, ?_⟩
    · intro i hi f
      rw [Prob.avg_map,Prob.avg_prod]
      rcases Finset.mem_insert.mp hi with rfl | hi
      · simp [Prob.avg_const]
      · simpa [(ha _ hi).ne,Prob.avg_const] using h _ hi f
    · intro i hi j hj lt f
      have hi':i∈t:=(Finset.mem_insert.mp hi).resolve_left
        (lt.trans_le ((Finset.mem_insert.mp hj).elim Eq.le (fun h=>(ha _ h).le))).ne
      rw [Prob.avg_map,Prob.avg_prod]
      rcases Finset.mem_insert.mp hj with rfl | hj
      · simpa [(ha _ hi').ne] using h _ hi' (fun x=>(q j).avg (f x))
      · simpa [(ha _ hi').ne,(ha _ hj).ne,Prob.avg_const] using g _ hi' _ hj lt f
lemma mix_pairs {A:Type*} (t:Finset ℝ) (q:ℝ→Prob A)
    (f:ℝ→ℝ→A→A→ℝ) {c:ℝ}
    (h:∀ x:ℝ→A,c ≤ ∑ p∈pairs t,f p.1 p.2 (x p.1) (x p.2)) :
    c ≤ ∑ p∈pairs t,(q p.1).avg (fun a=>(q p.2).avg (f p.1 p.2 a)):=by
  obtain ⟨P,_,g⟩:=realization t q
  refine (P.le_avg h).trans_eq ((P.avg_sum _ _).trans ?_)
  refine Finset.sum_congr rfl fun p hp => ?_
  obtain ⟨hi,hj,lt⟩:=mem_pairs.mp hp
  exact g _ hi _ hj lt _
end OAI.NumberTheory.RankCircuits.DES
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits
open NumberField Module Real DeskTheory Sharp
def Band.overlapMu (A B:Band) (r:ℝ):ℝ :=
  max 0 ((max (r*A.a) B.a)⁻¹ - (min (r*A.b) B.b)⁻¹)
namespace Analytic
variable {F K:Type} [Field F] [NumberField F] [Field K] [NumberField K] {S:Scene}
namespace Local
def mod (q:ℕ) (x:𝓞 K) (i:Free.ChooseBasisIndex ℤ (𝓞 K)):ZMod q :=
  (RingOfIntegers.basis K).repr x i
def AddBound {α:Type} {P:Setup F S} (x:Desk P α)
    (v:FinPlace F) (k:ℕ) (s:ℝ) (f:α→𝓞 K) (b:ℝ):Prop :=
  ∀ t,x.ctx.Q (some v) 0 (t+Flow.Test.exact s (mod (v.1.val^k) ∘ f)) ≤
    x.ctx.Q (some v) 0 t+b
end Local
structure RebatesAt (P:Setup F S) (K:Type) [Field K] [NumberField K]
    (p:Nat.Primes) (v:FinEmb F p):Prop where
  tag {α:Type} (x:Desk P α) (A:Band) (hA:A.b≤2*A.a)
      (m:ℕ) (ι:K →+* F) (f:α→𝓞 K) (tag:PowerTag ι A m x f)
      (s:ℝ) (h:0<s) (hs:s*A.b<log p.val) :
    Local.AddBound x ⟨p,v⟩ m s f
      (s*(finrank ℚ K*m*log p.val - m*A.ell))
  multi {I α:Type} [Fintype I] (x:Desk P α)
      (A:I→Band) (B:Band)
      (hA:∀ i,(A i).b≤2*(A i).a)
      (hB:B.b≤2*B.a)
      (sep:Pairwise (fun i j↦(A i).b<(A j).a∨(A j).b<(A i).a))
      (lt:∀ i,(A i).b<B.a)
      (m:I→ℕ) (n:ℕ)
      (ι:I→K →+* F) (κ:K →+* F)
      (f g:α→𝓞 K)
      (hf:∀ i,PowerTag (ι i) (A i) (m i) x f)
      (hg:PowerTag κ B n x g)
      (k:ℕ) (hk:k=n + ∑ i,m i)
      (s:ℝ) (h:0<s) (hs:k*log p.val<s*B.a)
      (J:I→Finset ℕ) (pos:∀ i, ∀ j∈J i,0<j)
      (hit:∀ i, ∀ j∈J i, ∀ a:𝓞 K,
        ‖v (κ a) - v (ι i a)^(p.val^j)‖ < 1) :
    Local.AddBound x ⟨p,v⟩ k s (f-g)
      (s*(finrank ℚ K*k*log p.val) -
        n*log p.val * ∑ i,(m i:ℝ) * ∑ j∈J i,(A i).overlapMu B ((p.val:ℝ)^j))
class Rebates (P:Setup F S):Prop where
  rebate (K:Type) [Field K] [NumberField K] [IsGalois ℚ K]
    (p:Nat.Primes) (hp:¬ (p.val:ℤ) ∣ discr K)
    (v:FinEmb F p):RebatesAt P K p v
end Analytic
end OAI.NumberTheory.RankCircuits
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.DeskTheory.Proof
open NumberField Filter Spectrum
open scoped Topology
variable {K:Type} [Field K] [NumberField K] {S:Scene} {α β:Type}
variable {p:Nat.Primes}
variable {P:Setup K S} {I J:Type}
namespace Fieldwork
def Vineyard (e:I→Entry K) (x:Desk P α) (f:J→α→𝓞 K) :=
  ∀ i j,x.Tagged (e i) (f j)
def Separates (f:J→α→β):=Function.Injective (fun a j=>f j a)
def hue (σ:Gal(K/ℚ)):𝓞 K →+* 𝓞 K:=RingOfIntegers.mapRingHom σ.toAlgHom.toRingHom
lemma hue_inj (σ:Gal(K/ℚ)):Function.Injective (hue σ):=by
  intro a b h
  exact Subtype.ext (σ.injective (congrArg (fun x:𝓞 K=>(x:K)) h))
lemma width_hue {f:α→𝓞 K} {B} (hf:Width f B) (σ:Gal(K/ℚ)) :
    Width (hue σ ∘ f) B:=fun τ=>hf (τ.comp σ.toAlgHom.toRingHom)
def Offer (P:Setup K S) (e:I→Entry K) (b:Band) (σ:Gal(K/ℚ)) (r:ℝ) :=
  ∀ {α:Type} (x:Desk P α) (f:α→𝓞 K),
    (∀ i,x.Tagged (e i) f) →
    ∃ (s:Finset (FinPlace K)) (m:FinPlace K→ℝ),
      (∀ v∈s,Reward x b (hue σ ∘ f) v (m v))∧r≤wt K * ∑ v∈s,m v
variable {x y z:Desk P α} {e:I→Entry K} {f:J→α→𝓞 K}
variable {b:Band} {σ:Gal(K/ℚ)} {B r d g g' h h':ℝ}
structure Move (x y:Desk P α) (d g h:ℝ):Prop where
  carry:x.Carries id y id
  nonneg:y.e≤x.e
  loss:x.e - y.e≤h
  ht:y.ht - x.ht+d*(x.e - y.e)≤g
lemma Move.refl (x:Desk P α) (d:ℝ):Move x x d 0 0 :=
  ⟨.refl _ _,le_rfl,by simp,by simp⟩
lemma Move.mono (m:Move x y d g h) (gg:g≤g') (hh:h≤h') :
    Move x y d g' h' :=
  ⟨m.carry,m.nonneg,m.loss.trans hh,m.ht.trans gg⟩
lemma Move.trans (m:Move x y d g h) (n:Move y z d g' h') :
    Move x z d (g+g') (h+h') :=
  ⟨m.carry.trans n.carry,n.nonneg.trans m.nonneg,
    by linarith [m.loss,n.loss],by linarith [m.ht,n.ht]⟩
variable [IsGalois ℚ K] [WAPI]
lemma carry_tagged {y:Desk P β} {f:α→𝓞 K} {g:β→𝓞 K} {p}
    (h:x.Carries f y g) (t:x.Tagged p f):y.Tagged p g :=
  fun v F j hj=>World.TagRules.carries_tag (h v) (F.slab_cell j)
    ⟨j.a,j.b,subset_rfl⟩ (t v F j hj)
lemma Move.tag {f:α→𝓞 K} (m:Move x y d g h) (t:x.Tag b f):y.Tag b f :=
  fun v F j hj=>World.TagRules.carries_tag ((m.carry.comp f) v) (F.slab_cell j)
    ⟨j.a,j.b,subset_rfl⟩ (t v F j hj)
lemma Move.keep (m:Move x y d g h) (t:Vineyard e x f):Vineyard e y f :=
  fun i j=>carry_tagged (m.carry.comp (f j)) (t i j)
variable [DeskTheory.Laws P]
omit [IsGalois ℚ K] [WAPI] in
lemma Offer.move (q:Offer P e b σ r) {f:α→𝓞 K} (tag:∀ i,x.Tagged (e i) f)
    {w} (hB:0≤B) (hw:Width f B) (wg:1≤w) (rate:d≤r - (B+w)/b.a) :
    ∃ y:Desk P α,y.Tag b (hue σ ∘ f) ∧
      Move x y d (100*Real.exp (-w)/b.a) b.ell:=by
  obtain ⟨s,m,hm,le⟩:=q x f tag
  obtain ⟨y,step⟩:=Sensors.sensor x b (hue σ ∘ f)
  have nn:y.e≤x.e:=step.dom.le_ent
  refine ⟨y,step.tag,step.carry,nn,step.loss,?_⟩
  have diff:=step.ht B w hB (width_hue hw σ) wg s m hm
  rw [← le_sub_iff_add_le]
  refine diff.trans ?_
  have rat:(B+w)/b.a - wt K * ∑ v∈s,m v ≤ -d:=by linarith
  linarith only [mul_le_mul_of_nonneg_left rat (sub_nonneg.mpr nn)]
lemma Offer.collection [Fintype J] (q:Offer P e b σ r)
    (vine:Vineyard e x f) {w} (hB:0≤B)
    (hw:∀ j,Width (f j) B) (wg:1≤w) (rate:d≤r - (B+w)/b.a) :
    ∃ y:Desk P α,
      Move x y d (Fintype.card J*(100*Real.exp (-w)/b.a)) (Fintype.card J*b.ell) ∧
      ∀ j,y.Tag b (hue σ ∘ f j):=by
  classical
  suffices ∀ s:Finset J, ∃ y,
      Move x y d (s.card*(100*Real.exp (-w)/b.a)) (s.card*b.ell) ∧
      ∀ j∈s,y.Tag b (hue σ ∘ f j) by simpa using this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty=>exact ⟨x,by simpa using Move.refl x d,by simp⟩
  | @insert j s hj ih =>
    obtain ⟨y,m,t⟩:=ih
    obtain ⟨z,tj,n⟩:=q.move (fun i=>m.keep vine i j) hB (hw j) wg rate
    rw [Finset.card_insert_of_notMem hj,Nat.cast_add,Nat.cast_one,add_mul,add_mul,
      one_mul,one_mul]
    refine ⟨z,m.trans n,?_⟩
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl|h
    · exact tj
    · exact n.tag (t i h)
end Fieldwork
end OAI.NumberTheory.RankCircuits.DeskTheory.Proof
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits
open DeskTheory
open scoped NumberField
variable {F:Type} [Field F] [NumberField F] {S:Scene} {P:Setup F S}
namespace DeskTheory
variable {α β A:Type}
structure Reveal (x:Desk P α) (f:α→A) where
  k:Desk P α
  r:ℝ
  kernel:Kernel x f k r
  block:∀ (ε:ℝ),0<ε→Block x f r ε
namespace Desk
variable [Grading P] (x:Desk P α) (y:Desk P β)
def reveal (f:α→A):Reveal x f :=
  Classical.choice (show Nonempty _ from by
    obtain ⟨k,r,h,b⟩:=Grading.reveal x f
    exact ⟨⟨k,r,h,fun ε h=>Classical.choice (b ε h)⟩⟩)
section Pair
def pair:Desk P (α×β):=(Grading.merge (x.ctx.prod y.ctx)).choose
lemma merge_pair:Merge (x.ctx.prod y.ctx) (x.pair y) :=
  (Grading.merge _).choose_spec
lemma carry_fst:x.Carries id (x.pair y) Prod.fst:=(x.merge_pair y).carry (.inl ())
lemma carry_snd:y.Carries id (x.pair y) Prod.snd:=(x.merge_pair y).carry (.inr ())
lemma e_pair:(x.pair y).e=x.e+y.e :=
  ((x.merge_pair y).H id).trans (x.ctx.ent_prod y.ctx id id)
lemma H_fst (f:α→A):(x.pair y).H (f ∘ Prod.fst)=x.H f :=
  ((x.merge_pair y).H _).trans (x.ctx.ent_prod_fst y.ctx f)
lemma H_snd (f:β→A):(x.pair y).H (f ∘ Prod.snd)=y.H f :=
  ((x.merge_pair y).H _).trans (x.ctx.ent_prod_snd y.ctx f)
lemma liquid_pair (t:Ticket F α) (u:Ticket F β) :
    (x.pair y).liquid (fun w=>(t w).pull Prod.fst+(u w).pull Prod.snd)
      ≤ x.liquid t+y.liquid u:=by
  have h:=(x.merge_pair y).liquid (fun
    | .inl _=>t
    | .inr _=>u)
  simp only [ctx,Flow.Ctx.prod,Flow.Ctx.single,Fintype.sum_sum_type,Fintype.sum_unique] at h
  exact h
lemma ht_pair:(x.pair y).ht≤x.ht+y.ht:=by
  simpa [ht] using! x.liquid_pair y 0 0
end Pair
section Pi
variable {I:Type} [Fintype I] {A:I→Type} (z:∀ i,Desk P (A i))
def pi:Desk P (∀ i,A i) :=
  (Grading.merge (.ofFamily fun i=>(z i).bundle)).choose
lemma merge_pi:Merge (.ofFamily fun i=>(z i).bundle) (pi z) :=
  (Grading.merge _).choose_spec
lemma carry_pi (i:I):(z i).Carries id (pi z) (fun f=>f i) :=
  (merge_pi z).carry i
lemma ht_pi:(pi z).ht ≤ ∑ i,(z i).ht :=
  (merge_pi z).ht
lemma e_pi:(pi z).e = ∑ i,(z i).e :=
  ((merge_pi z).H id).trans (Flow.Ctx.ent_inj _ Function.injective_id)
end Pi
end Desk
end DeskTheory
end OAI.NumberTheory.RankCircuits
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Frost
open DeskTheory
open scoped NumberField
variable {K:Type} [Field K] [NumberField K] {S:Scene}
variable {P:Setup K S} {α β A B:Type}
open Flow (Deck Packet Ctx)
section
variable {F:Flow} [Flow.Laws F] {I:Type} [Fintype I]
lemma subarray (c:Ctx F) (f:c.Ω→I→A) :
    c.ent f ≤ ∑ i,c.ent (fun a=>f a i):=by
  classical
  have go (s:Finset I) :
      c.ent (fun a (i:s)=>f a i) ≤ ∑ i∈s,c.ent (fun a=>f a i):=by
    induction s using Finset.induction_on with
    | empty =>
      rw [Finset.sum_empty]
      exact (c.ent_mono (g:=fun _=>()) (fun _ _ _=>funext (by simp))).trans_eq
        (c.ent_const ())
    | @insert i s hi ih =>
      rw [Finset.sum_insert hi]
      apply le_trans _ (add_le_add le_rfl ih)
      apply le_trans _ (c.ent_pair_le ..)
      refine c.ent_mono fun a b h=>funext ?_
      rintro ⟨j,hj⟩
      rcases Finset.mem_insert.mp hj with rfl|hj
      · exact congrArg Prod.fst h
      · exact congrFun (congrArg Prod.snd h) ⟨j,hj⟩
  apply le_trans _ (go Finset.univ)
  exact c.ent_mono fun _ _ h=>funext fun i=>congrFun h ⟨i,Finset.mem_univ _⟩
end
variable [AddCommGroup A] {r:Mark P A} {R:A→Prop} {M:ℕ} {u:ℝ}
structure Load (r:Mark P A) (R:A→Prop) where
  I:Type
  [finite:Fintype I]
  [nonempty:Nonempty I]
  α:Type
  x:Desk P α
  f:α→I→A
  tag:∀ i,r.check x (fun a=>f a i)
  bound:∀ i a,R (f a i)
namespace Load
instance rinstcfa034bf:rankInstanceType (@finite) := @finite
instance rinst2aa98837:rankInstanceType (@nonempty) := @nonempty
variable (b:Load r R)
def floor:ℝ:=b.x.H b.f/Nat.card b.I
def price:ℝ:=b.x.ht/Nat.card b.I
end Load
end OAI.NumberTheory.RankCircuits.Frost
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square
namespace Tin
open Real
def side (x:ℝ):ℕ := ⌈exp x⌉₊
lemma side_pos (x:ℝ):0<side x:=by unfold side;positivity
instance (x:ℝ):NeZero (side x):=⟨(side_pos x).ne'⟩
lemma side_lo (x:ℝ):exp x ≤ side x:=Nat.le_ceil _
lemma side_hi (x:ℝ):(side x:ℝ)<exp x+1 :=
  Nat.ceil_lt_add_one (exp_pos _).le
lemma log_side_lo (x:ℝ):x≤log (side x):=by
  simpa using log_le_log (exp_pos _) (side_lo x)
lemma log_side_hi {x:ℝ} (hx:0≤x):log (side x)≤x+1:=by
  apply (log_le_iff_le_exp (Nat.cast_pos.mpr (side_pos _))).mpr
  rw [exp_add]
  nlinarith [side_hi x,add_one_le_exp 1,add_one_le_exp x]
abbrev X (x:ℝ):=Fin (side x)
def put {x} (i:X x):ℤ:=i.val
def In (x:ℝ) (n:ℤ):=0≤n∧(n:ℝ)<exp x
lemma in_put {x} (i:X x):In x (put i) :=
  ⟨Int.natCast_nonneg _,by simpa [put] using Nat.lt_ceil.mp i.isLt⟩
lemma inj_put (x:ℝ):Function.Injective (@put x) :=
  fun _ _ h=>Fin.ext (Int.ofNat_inj.mp h)
lemma In.surj {x n} (h:In x n):∃ i:X x,put i=n :=
  ⟨⟨n.toNat,Nat.lt_ceil.mpr (by rw [← Int.cast_natCast,Int.toNat_of_nonneg h.1];exact h.2)⟩,
    Int.toNat_of_nonneg h.1⟩
lemma In.abs {x n} (h:In x n) : |(n:ℝ)| < exp x :=
  (abs_of_nonneg (show (0:ℝ)≤n by exact_mod_cast h.1)).symm ▸ h.2
lemma In.diam {x m n} (h:In x m) (k:In x n) :
    |(m:ℝ) - n| < exp x:=by
  obtain ⟨a,b⟩:=h
  obtain ⟨c,d⟩:=k
  have:(0:ℝ)≤n:=by positivity
  have:(0:ℝ) ≤ m:=by positivity
  rw [abs_lt];constructor <;> linarith
lemma mod_inj {m n:ℤ} {d:ℕ} (h : |(m:ℝ) - n| < d)
    (k:(m:ZMod d)=n):m=n:=by
  have r : |m - n| < (d:ℤ):=by exact_mod_cast h
  have dvd:(d:ℤ) ∣ m - n :=
    Int.modEq_iff_dvd.mp ((ZMod.intCast_eq_intCast_iff ..).mp k.symm)
  by_contra g
  exact r.not_ge (Int.le_of_dvd (abs_pos.mpr (sub_ne_zero.mpr g)) (by simpa using dvd))
variable {α I:Type} [Finite I] [Finite α] [Nonempty α]
lemma log_card {x:ℝ} {f:α→I→ℤ} (hf:Function.Injective f)
    (h:∀ a b i, |(f a i:ℝ) - f b i| < exp x) :
    log (Nat.card α)≤Nat.card I*log (side x):=by
  have c:=Nat.card_le_card_of_injective (fun a i=>(f a i:ZMod (side x)))
    (fun _ _ e=>hf (funext fun i =>
      mod_inj ((h _ _ i).trans_le (side_lo _)) (congrFun e i)))
  rw [Nat.card_fun,Nat.card_zmod] at c
  simpa [log_pow] using log_le_log (Nat.cast_pos.mpr Nat.card_pos) (Nat.cast_le.mpr c)
lemma log_card_le {x:ℝ} (hx:0≤x) {f:α→I→ℤ} (hf:Function.Injective f)
    (h:∀ a i, |(f a i:ℝ)| ≤ exp x) :
    log (Nat.card α)≤Nat.card I*(x+2):=by
  refine le_trans (log_card (x:=x+1) hf (fun a b i => ?_))
    (mul_le_mul_of_nonneg_left
      ((log_side_hi (by positivity)).trans_eq (by ring)) (by positivity))
  rw [exp_add]
  apply lt_of_le_of_lt ((abs_sub _ _).trans (add_le_add (h _ i) (h _ i)))
  nlinarith [add_one_lt_exp (one_ne_zero:(1:ℝ)≠0),exp_pos x]
end Tin
end OAI.NumberTheory.RankCircuits.Square
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Frost
open DeskTheory
open scoped NumberField
variable {K:Type} [Field K] [NumberField K] {S:Scene}
variable {P:Setup K S} {α β A B:Type}
open Real Square
def chunk (m:ℕ) (b:ℝ) (n:ℤ):ZMod (Tin.side (b-log m)) :=
  (n/(m:ℤ):ℤ)
lemma chunk_sep {m:ℕ} (hm:0 < m) {b:ℝ} {i j:ℤ}
    (d : |(i:ℝ) - j| < exp b) (e:chunk m b i=chunk m b j)
    (h:(i:ZMod m)=j):i=j:=by
  have p:(0:ℝ) < m:=Nat.cast_pos.mpr hm
  have eq:i % m=j % m:=(ZMod.intCast_eq_intCast_iff ..).mp h
  have step:i - j=(i/m - j/m)*(m:ℤ):=by
    linarith [Int.emod_add_mul_ediv i m,Int.emod_add_mul_ediv j m]
  have dv : |((i/m:ℤ):ℝ) - (j/m:ℤ)| < exp (b-log m):=by
    rw [exp_sub,exp_log p,lt_div_iff₀ p, ← abs_of_pos p, ← abs_mul]
    have this:=congrArg (fun n:ℤ=>(n:ℝ)) step
    push_cast at this
    rwa [← this]
  rw [Tin.mod_inj (dv.trans_le (Tin.side_lo _)) e] at step
  simpa [sub_eq_zero] using step
lemma log_side_fine {w g:ℝ} (h:g≤w):log (Tin.side w)≤w+exp (-g):=by
  rw [log_le_iff_le_exp (Nat.cast_pos.mpr (Tin.side_pos _)),exp_add]
  apply (Tin.side_hi w).le.trans
  apply le_trans _ (mul_le_mul_of_nonneg_left (add_one_le_exp _) (exp_pos w).le)
  rw [mul_add,mul_one,add_comm _ (exp w),← exp_add]
  gcongr
  exact one_le_exp_iff.mpr (by linarith)
variable [Grading P]
lemma range_size [Finite A] (x:Desk P α) (f:α→A):x.H f≤log (Nat.card A):=by
  have:=x.finite
  have:=x.nonempty
  exact (x.H_le f).trans (log_le_log (Nat.cast_pos.mpr Nat.card_pos)
    (Nat.cast_le.mpr (Nat.card_le_card_of_injective _ Subtype.val_injective)))
lemma chunk_cost [Finite β] (x:Desk P α) {w g:ℝ} (m:ℕ) (h:g≤w-log m)
    (f:α→β→ℤ) :
    x.H (fun a i=>chunk m (w+exp (-g)) (f a i))
      ≤ Nat.card β*(w-log m+2*exp (-g)):=by
  apply (range_size ..).trans
  rw [Nat.card_fun,Nat.card_zmod,Nat.cast_pow,log_pow]
  gcongr
  exact (log_side_fine (g:=g) (by linarith [exp_pos (-g)])).trans_eq (by ring)
open Flow (Test)
lemma exact_sequence (x:Desk P α) (v:Option P.flow.V)
    {h:ℝ} (hh:0≤h)
    {I:Type} [Fintype I] (f:α→A) (g:α→B) (r:I→α→β) {q:ℝ}
    (det:∀ a b,g a=g b→(∀ i,r i a=r i b)→f a=f b)
    (cost:∀ i t,
      x.ctx.Q v 0 (t+Test.exact h (r i))≤x.ctx.Q v 0 t+q) :
    x.ctx.Q v 0 (Test.exact h f)≤h*x.H g+Nat.card I*q:=by
  classical
  have series (s:Finset I) :
      x.ctx.Q v 0 (Test.exact h g + ∑ i∈s,Test.exact h (r i))≤h*x.H g+s.card*q:=by
    induction s using Finset.induction_on with
    | empty=>simpa using Flow.Laws.aligned x.ctx v h hh g
    | @insert i s hi ih =>
      rw [Finset.sum_insert hi,add_comm _ (∑ _∈s,_), ← add_assoc,
        Finset.card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one,add_mul,one_mul,
        ← add_assoc _ (_*q)]
      exact (cost ..).trans (add_le_add ih le_rfl)
  rw [Nat.card_eq_fintype_card,← Finset.card_univ]
  refine (x.ctx.Q_mono _ _ (Test.exact_le.mpr ?_)).trans (series _)
  intro a b e
  refine det a b ?_ ?_
  · exact Test.exact_le.mp Test.fst_le e
  · intro i
    exact Test.exact_le.mp ((Test.le_sum (T:=fun i=>Test.exact h (r i)) (Finset.mem_univ i)).trans Test.snd_le) e
end OAI.NumberTheory.RankCircuits.Frost
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Leaf
variable {P A B C D I:Type*}
def Factors (X:P→A) (Y:P→B):Prop :=
  ∀ ⦃x y⦄, Y x=Y y→X x=X y
lemma Factors.refl (X:P→A):Factors X X:=fun _ _ h=>h
lemma Factors.trans {X:P→A} {Y:P→B} {Z:P→C}
    (hX:Factors X Y) (hY:Factors Y Z):Factors X Z :=
  fun _ _ h=>hX (hY h)
lemma Factors.extract [Nonempty P] {X:P→A} {Y:P→B}
    (h:Factors X Y):∃ f:B→A,X=fun p=>f (Y p):=by
  refine ⟨X ∘ Function.invFun Y,funext fun p => ?_⟩
  exact h (Function.invFun_eq ⟨p,rfl⟩).symm
def Same (X:P→A) (Y:P→B):Prop :=
  Factors X Y∧Factors Y X
lemma Factors.comp {X:P→A} {Y:P→B} (h:Factors X Y) (f:A→C) :
    Factors (fun p=>f (X p)) Y :=
  fun _ _ h'=>congrArg f (h h')
lemma Factors.pair {X:P→A} {Y:P→B} {Z:P→C}
    (hX:Factors X Z) (hY:Factors Y Z):Factors (fun p=>(X p,Y p)) Z :=
  fun _ _ h=>Prod.ext (hX h) (hY h)
lemma Factors.pi {T:I→Type*} {X:(i:I)→P→T i} {Y:P→A}
    (h:∀ i,Factors (X i) Y):Factors (fun p i=>X i p) Y :=
  fun _ _ h'=>funext fun i=>h i h'
variable [Finite P] [Nonempty P]
def law (X:P→A):Prob A:=(unif P).map X
def H (X:P→A):ℝ:=(law X).entropy
def Indep (X:P→A) (Y:P→B):Prop :=
  law (fun p=>(X p,Y p))=(law X).prod (law Y)
def Uniform [Finite A] [Nonempty A] (X:P→A):Prop :=
  law X=unif A
lemma Uniform.equiv (e:P ≃ A) [Finite A] [Nonempty A]:Uniform (e:P→A) :=
  map_unif e
lemma Uniform.comp [Finite A] [Nonempty A] [Finite B] [Nonempty B]
    {X:P→A} (hx:Uniform X) {f:A→B} (hf:Uniform f) :
    Uniform (fun p=>f (X p)):=by
  change (law X).map f=unif B
  rw [show law X=_ from hx]
  exact hf
lemma Uniform.fst [Finite A] [Nonempty A] [Finite B] [Nonempty B] :
    Uniform (@Prod.fst A B):=by
  rw [Uniform,law, ← prod_unif,Prob.map_fst]
lemma Uniform.snd [Finite A] [Nonempty A] [Finite B] [Nonempty B] :
    Uniform (@Prod.snd A B):=by
  rw [Uniform,law, ← prod_unif,Prob.map_snd]
lemma Uniform.map [Finite A] [Nonempty A]
    {X:P→A} (h:Uniform X) (Y:A→B) :
    law (fun p=>Y (X p))=law Y:=by
  change (law X).map Y=(unif A).map Y
  exact congrArg (·.map Y) h
lemma Indep.symm {X:P→A} {Y:P→B}
    (h:Indep X Y):Indep Y X:=by
  change (law (fun p=>(X p,Y p))).map Prod.swap=_
  rw [show law _=_ from h]
  apply Prob.ext
  intro f
  exact (unif P).avg_comm (unif P) (fun p q=>f (Y q,X p))
lemma Indep.of {X:P→A} {Y:P→B} (h:Indep X Y)
    {Z:P→C} {W:P→D}
    (hz:Factors Z X) (hw:Factors W Y):Indep Z W:=by
  obtain ⟨f,rfl⟩:=hz.extract
  obtain ⟨g,rfl⟩:=hw.extract
  change (law (fun p=>(X p,Y p))).map (fun z=>(f z.1,g z.2))=_
  rw [show law _=_ from h]
  rfl
lemma Indep.pull {X:P→A} {Y:P→B} (h:Indep X Y)
    {S:C→P} [Finite C] [Nonempty C] (hs:Uniform S) :
    Indep (fun p=>X (S p)) (fun p=>Y (S p)):=by
  rw [Indep,hs.map,hs.map,hs.map (fun p=>(X p,Y p))]
  exact h
lemma Indep.of_uniform [Finite A] [Nonempty A] [Finite B] [Nonempty B]
    {X:P→A} {Y:P→B} (h:Uniform (fun p=>(X p,Y p))) :
    Indep X Y:=by
  have hx:Uniform X:=h.comp Uniform.fst
  have hy:Uniform Y:=h.comp Uniform.snd
  rw [Indep,show law _=_ from h,show law X=_ from hx,show law Y=_ from hy,prod_unif]
variable {T:I→Type*}
omit [Finite P] [Nonempty P] in
def join (X:∀ i,P→T i) (s:Set I) (p:P) (i:s):T i:=X i p
def Mutual (X:∀ i,P→T i):Prop :=
  ∀ s,Indep (join X s) (join X sᶜ)
lemma Mutual.pull {X:∀ i,P→T i} (h:Mutual X)
    {S:C→P} [Finite C] [Nonempty C] (hs:Uniform S) :
    Mutual (fun i p=>X i (S p)) :=
  fun s=>(h s).pull hs
lemma Mutual.of {X:∀ i,P→T i} (h:Mutual X)
    {U:I→Type*} {Y:∀ i,P→U i} (hy:∀ i,Factors (Y i) (X i)) :
    Mutual Y:=by
  have a (s):Factors (join Y s) (join X s) :=
    fun _ _ h'=>funext fun i=>hy i (congrFun h' i)
  exact fun s=>(h s).of (a s) (a sᶜ)
variable [Finite I] [∀ i,Finite (T i)] [∀ i,Nonempty (T i)]
lemma Mutual.pi:Mutual (fun i (p:∀ i,T i)=>p i):=by
  classical
  intro s
  apply Indep.of_uniform
  exact Uniform.equiv (Equiv.piEquivPiSubtypeProd (· ∈ s) T)
lemma Mutual.of_uniform {X:∀ i,P→T i} (h:Uniform (fun p i=>X i p)) :
    Mutual X :=
  .pull Mutual.pi h
end OAI.NumberTheory.RankCircuits.Leaf
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Leaf
open scoped BigOperators Classical
open Finset
variable {P A B C I:Type*}
section ProbEntropy
namespace Prob
lemma entropy_nonneg (p:Prob A):0≤p.entropy :=
  p.le_avg (fun x =>
    neg_nonneg.mpr (Real.log_nonpos (p.mass_nonneg x) (p.mass_le_one x)))
variable [Finite A]
lemma entropy_map_le (p:Prob A) (f:A→B) :
    (p.map f).entropy≤p.entropy:=by
  rw [entropy,entropy,avg_map]
  exact p.avg_mono_support fun x hx =>
    neg_le_neg (Real.log_le_log hx (p.mass_map_ge f x))
lemma entropy_le_cross (p q:Prob A)
    (h:∀ x,0<p.mass x→0<q.mass x) :
    p.entropy≤p.avg (fun x => -Real.log (q.mass x)):=by
  let:=Fintype.ofFinite A
  have key (x:A) :
      p.mass x * -Real.log (p.mass x) ≤
      p.mass x * -Real.log (q.mass x)+(q.mass x - p.mass x):=by
    rcases (p.mass_nonneg x).eq_or_lt with h0|hx
    · simpa [← h0] using q.mass_nonneg x
    have t:=Real.log_le_sub_one_of_pos (div_pos (h x hx) hx)
    rw [Real.log_div (h x hx).ne' hx.ne',le_sub_iff_add_le,le_div_iff₀ hx] at t
    linarith only [t]
  have sum:=sum_le_sum (fun x (_:x∈univ)=>key x)
  simpa only [entropy,avg_eq_sum,sum_add_distrib,sum_sub_distrib,sum_mass,
    sub_self,add_zero] using sum
lemma entropy_le_log_card (p:Prob A):p.entropy≤Real.log (Nat.card A):=by
  let:=p.nonempty
  simpa [Real.log_inv] using p.entropy_le_cross (unif A)
    (fun x _=>by rw [mass_unif];exact inv_pos.mpr (Nat.cast_pos.mpr Nat.card_pos))
variable [Finite B]
omit [Finite A] [Finite B] in
private lemma marg_pos (p:Prob (A×B)) (z:A×B) (hz:0<p.mass z) :
    0<(p.map Prod.fst).mass z.1∧0<(p.map Prod.snd).mass z.2 :=
  ⟨hz.trans_le (p.mass_map_ge ..),hz.trans_le (p.mass_map_ge ..)⟩
private lemma marg (p:Prob (A×B)) :
    (p.map Prod.fst).entropy+(p.map Prod.snd).entropy =
    p.avg (fun z => -Real.log (((p.map Prod.fst).prod (p.map Prod.snd)).mass z)):=by
  rw [entropy,entropy,avg_map,avg_map, ← avg_add]
  refine le_antisymm (p.avg_mono_support (fun z hz => ?_)) (p.avg_mono_support (fun z hz => ?_)) <;>
    rw [mass_prod,Real.log_mul (marg_pos p z hz).1.ne' (marg_pos p z hz).2.ne',neg_add]
lemma entropy_subadd (p:Prob (A×B)) :
    p.entropy≤(p.map Prod.fst).entropy+(p.map Prod.snd).entropy:=by
  rw [marg]
  exact p.entropy_le_cross _ fun z hz=>by
    rw [mass_prod]
    exact mul_pos (marg_pos p z hz).1 (marg_pos p z hz).2
lemma entropy_prod (p:Prob A) (q:Prob B) :
    (p.prod q).entropy=p.entropy+q.entropy:=by
  have h:=marg (p.prod q)
  rw [map_fst,map_snd] at h
  exact h.symm
end Prob
lemma entropy_unif (A:Type*) [Finite A] [Nonempty A] :
    (unif A).entropy=Real.log (Nat.card A):=by
  simp [Prob.entropy,Real.log_inv]
end ProbEntropy
variable [Finite P] [Nonempty P]
lemma H_nonneg (X:P→A):0≤H X:=Prob.entropy_nonneg _
lemma H_le_log_card [Finite A] (X:P→A) :
    H X≤Real.log (Nat.card A):=Prob.entropy_le_log_card _
lemma Factors.H_le {X:P→A} {Y:P→B} (h:Factors X Y) :
    H X≤H Y:=by
  rw [H,H,Prob.entropy,Prob.entropy,law,law,Prob.avg_map,Prob.avg_map]
  refine (unif P).avg_mono_support fun p hp=>neg_le_neg
    (Real.log_le_log (hp.trans_le ((unif P).mass_map_ge Y p)) ?_)
  rw [Prob.mass_map,Prob.mass_map]
  exact (unif P).event_mono (fun _ e=>h e)
lemma Same.H_eq {X:P→A} {Y:P→B} (h:Same X Y) :
    H X=H Y:=le_antisymm h.1.H_le h.2.H_le
lemma H_of_subsingleton [Subsingleton A] (X:P→A):H X=0:=by
  have:Nonempty A:=Nonempty.map X inferInstance
  exact le_antisymm (by simpa using H_le_log_card X) (H_nonneg X)
lemma Uniform.H_eq [Finite A] [Nonempty A] {X:P→A} (h:Uniform X) :
    H X=Real.log (Nat.card A):=(congrArg Prob.entropy h).trans (entropy_unif A)
lemma Uniform.H_comp [Finite A] [Nonempty A] {X:P→A} (h:Uniform X)
    (f:A→B):H (fun p=>f (X p))=H f :=
  congrArg Prob.entropy (h.map f)
private def shrink (X:P→A) (p:P):Set.range X:=⟨X p,p,rfl⟩
omit [Finite P] [Nonempty P] in
private lemma same_shrink (X:P→A):Same X (shrink X) :=
  ⟨fun _ _ h=>congrArg Subtype.val h,fun _ _ h=>Subtype.ext h⟩
omit [Finite P] [Nonempty P] in
private lemma same_pair (X:P→A) (Y:P→B) :
    Same (fun p=>(X p,Y p)) (fun p=>(shrink X p,shrink Y p)) :=
  ⟨fun _ _ h=>Prod.ext ((same_shrink X).1 (congrArg Prod.fst h))
    ((same_shrink Y).1 (congrArg Prod.snd h)),
   fun _ _ h=>Prod.ext ((same_shrink X).2 (congrArg Prod.fst h))
    ((same_shrink Y).2 (congrArg Prod.snd h))⟩
lemma H_pair_le (X:P→A) (Y:P→B) :
    H (fun p=>(X p,Y p))≤H X+H Y:=by
  rw [(same_shrink X).H_eq,(same_shrink Y).H_eq,(same_pair X Y).H_eq]
  exact Prob.entropy_subadd (law (fun p=>(shrink X p,shrink Y p)))
lemma Indep.H_pair {X:P→A} {Y:P→B} (h:Indep X Y) :
    H (fun p=>(X p,Y p))=H X+H Y:=by
  rw [(same_shrink X).H_eq,(same_shrink Y).H_eq,(same_pair X Y).H_eq]
  exact (congrArg Prob.entropy (h.of (same_shrink X).2 (same_shrink Y).2)).trans
    (Prob.entropy_prod ..)
section Family
variable {T:I→Type*} (X:∀ i,P→T i)
omit [Finite P] [Nonempty P] in
private lemma same_insert (s:Set I) (i:I) :
    Same (join X (insert i s)) (fun p=>(X i p,join X s p)):=by
  constructor
  · intro a b h;funext ⟨j,hj⟩
    rcases hj with rfl|hj
    · exact congrArg Prod.fst h
    exact congrFun (congrArg Prod.snd h) ⟨j,hj⟩
  · intro a b h
    exact Prod.ext (congrFun h ⟨i,Set.mem_insert ..⟩)
      (funext fun j=>congrFun h ⟨j,.inr j.property⟩)
lemma H_join_le (s:Finset I):H (join X s) ≤ ∑ i∈s,H (X i):=by
  induction s using Finset.induction_on with
  | empty=>rw [coe_empty,H_of_subsingleton,sum_empty]
  | insert i s hi ih =>
    rw [coe_insert,sum_insert hi,(same_insert ..).H_eq]
    exact (H_pair_le ..).trans (add_le_add le_rfl ih)
lemma Mutual.H_join {X:∀ i,P→T i} (h:Mutual X) (s:Finset I) :
    H (join X s) = ∑ i∈s,H (X i):=by
  induction s using Finset.induction_on with
  | empty=>rw [coe_empty,H_of_subsingleton,sum_empty]
  | insert i s hi ih =>
    rw [coe_insert,sum_insert hi,(same_insert ..).H_eq, ← ih]
    apply Indep.H_pair
    exact (h s).symm.of (fun _ _ e=>congrFun e ⟨i,hi⟩) (Factors.refl _)
variable [Fintype I]
omit [Finite P] [Nonempty P] in
private lemma same_univ :
    Same (fun p i=>X i p) (join X (univ:Finset I)) :=
  ⟨fun _ _ e=>funext fun i=>congrFun e ⟨i,mem_univ _⟩,
   fun _ _ e=>funext fun i=>congrFun e i.1⟩
lemma H_pi_le:H (fun p i=>X i p) ≤ ∑ i,H (X i):=by
  rw [(same_univ X).H_eq]
  exact H_join_le ..
lemma Mutual.H_pi {X:∀ i,P→T i} (h:Mutual X) :
    H (fun p i=>X i p) = ∑ i,H (X i):=by
  rw [(same_univ X).H_eq]
  exact h.H_join _
end Family
lemma uniform_coordinate {T:I→Type*} [Finite I]
    [∀ i,Finite (T i)] [∀ i,Nonempty (T i)] (i:I) :
    Uniform (fun p:∀ i,T i=>p i) :=
  (Uniform.equiv (Equiv.piSplitAt i T)).comp Uniform.fst
lemma H_iid (X:P→A) (I:Type*) [Fintype I] :
    H (fun p:I→P=>fun i=>X (p i))=Fintype.card I*H X:=by
  have h:Mutual (fun i (p:I→P)=>X (p i)) :=
    Mutual.pi.of (fun _ _ _=>congrArg X)
  rw [h.H_pi]
  simp_rw [fun i=>(uniform_coordinate (T:=fun _=>P) (I:=I) i).H_comp X]
  simp
end OAI.NumberTheory.RankCircuits.Leaf
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Leaf
open Finset
open scoped BigOperators
open scoped Classical
variable {A B C D:Type*}
lemma avg_unif [Fintype A] [Nonempty A] (f:A→ℝ) :
    (unif A).avg f=𝔼 a,f a:=by
  simp only [Prob.avg_eq_sum,mass_unif,Nat.card_eq_fintype_card, ← mul_sum,
    expect_eq_sum_div_card,div_eq_inv_mul,card_univ]
namespace Prob
lemma avg_bind (p:Prob A) (q:A→Prob B) (f:B→ℝ) :
    (p.bind q).avg f=p.avg fun x=>(q x).avg f:=rfl
lemma mass_bind (p:Prob A) (q:A→Prob B) (b:B) :
    (p.bind q).mass b=p.avg fun x=>(q x).mass b:=rfl
lemma bind_bind (p:Prob A) (q:A→Prob B) (r:B→Prob C) :
    (p.bind q).bind r=p.bind fun x=>(q x).bind r:=rfl
lemma map_bind (p:Prob A) (q:A→Prob B) (f:B→C) :
    (p.bind q).map f=p.bind fun x=>(q x).map f:=rfl
lemma bind_map (p:Prob A) (f:A→B) (q:B→Prob C) :
    (p.map f).bind q=p.bind fun x=>q (f x):=rfl
lemma map_congr (p:Prob A) {f g:A→B} (h:∀ x,f x=g x) :
    p.map f=p.map g:=congrArg _ (funext h)
lemma bind_congr (p:Prob A) {f g:A→Prob B} (h:∀ x,f x=g x) :
    p.bind f=p.bind g:=congrArg _ (funext h)
lemma avg_pull {p:Prob A} {g:A→B} {q:Prob B}
    (h:p.map g=q) (f:B→ℝ):p.avg (fun x=>f (g x))=q.avg f:=by
  cases h;rfl
lemma bind_prod [Finite B] (p:Prob A) (q:Prob B)
    (r:A→Prob C) (s:B→Prob D) :
    ((p.prod q).bind fun z=>(r z.1).prod (s z.2))=(p.bind r).prod (q.bind s):=by
  apply ext
  intro f
  simp only [avg_bind,avg_prod]
  exact p.avg_congr fun x=>q.avg_comm (r x) _
section
variable {ι:Type*} {α β:ι→Type*} [∀ i,Finite (α i)] [∀ i,Finite (β i)]
variable (p:∀ i,Prob (α i))
def pi [Finite ι]:Prob (∀ i,α i) :=
  ofMass (fun x => ∏ᶠ i,(p i).mass (x i)) (by
    intro x
    cases nonempty_fintype ι
    rw [finprod_eq_prod_of_fintype]
    exact prod_nonneg fun i _=>(p i).mass_nonneg _) (by
    cases nonempty_fintype ι
    let (i:ι):=Fintype.ofFinite (α i)
    simp only [finsum_eq_sum_of_fintype,finprod_eq_prod_of_fintype,
      ← Fintype.prod_sum (fun i=>(p i).mass),sum_mass,prod_const_one])
@[simp] theorem mass_pi [Fintype ι] (x:∀ i,α i) :
    (pi p).mass x = ∏ i,(p i).mass (x i):=by
  rw [pi,mass_ofMass,finprod_eq_prod_of_fintype]
lemma avg_pi [Fintype ι] (f:∀ i,α i→ℝ) :
    (pi p).avg (fun x => ∏ i,f i (x i)) = ∏ i,(p i).avg (f i):=by
  let (i:ι):=Fintype.ofFinite (α i)
  simp only [avg_eq_sum,Fintype.prod_sum,mass_pi,prod_mul_distrib]
lemma bind_pi [Finite ι] (q:∀ i,α i→Prob (β i)) :
    ((pi p).bind fun x=>pi (fun i=>q i (x i)))=pi fun i=>(p i).bind (q i):=by
  cases nonempty_fintype ι
  apply mass_ext
  intro y
  simp only [mass_bind,mass_pi]
  exact avg_pi p fun i x=>(q i x).mass (y i)
lemma pi_point [Finite ι] (a:∀ i,α i):(pi fun i=>point (a i))=point a:=by
  cases nonempty_fintype ι
  apply mass_ext
  intro x
  simp [mass_point,prod_ite_zero,funext_iff]
lemma map_pi [Finite ι] (f:∀ i,α i→β i) :
    ((pi p).map fun x i=>f i (x i))=pi fun i=>(p i).map (f i):=by
  simpa only [map,pi_point] using bind_pi p (fun i x=>point (f i x))
lemma pi_unif [Finite ι] [∀ i,Nonempty (α i)] :
    (pi fun i=>unif (α i))=unif (∀ i,α i):=by
  cases nonempty_fintype ι
  apply mass_ext
  intro x
  simp [Nat.card_pi,prod_inv_distrib]
lemma pi_single [Finite ι] [DecidableEq ι] (x:∀ i,α i) (i:ι)
    (h:∀ j,j≠i→p j=point (x j)) :
    pi p=(p i).map (Function.update x i):=by
  cases nonempty_fintype ι
  apply mass_ext
  intro y
  rw [mass_pi, ← mul_prod_erase _ _ (mem_univ i)]
  by_cases hy:∀ j,j≠i→x j=y j
  · rw [prod_eq_one,mul_one]
    · have he:Function.update x i (y i)=y:=by
        ext j
        by_cases hj:j=i
        · subst j;simp
        · simpa [hj] using hy _ hj
      rw [← mass_map_inj _ (Function.update_injective x i) (y i),he]
    · intro j hj
      rw [h _ (mem_erase.mp hj).1,mass_point,ite_eq_left (hy _ (mem_erase.mp hj).1)]
  · push Not at hy
    obtain ⟨j,hj,hne⟩:=hy
    rw [prod_eq_zero (mem_erase.mpr ⟨hj,mem_univ _⟩),mul_zero,mass_map]
    · have hh (z):Function.update x i z≠y:=fun he =>
        hne (by simpa [hj] using congrFun he j)
      simp [event,hh]
    · rw [h _ hj,mass_point,ite_eq_right hne]
lemma update_pi [Finite ι] [DecidableEq ι] (i:ι) (q:Prob (α i)) :
    ((pi p).bind fun x=>q.map (Function.update x i)) =
      pi (Function.update p i q):=by
  let r:∀ j,α j→Prob (α j) :=
    Function.update (fun j=>point) i (fun _=>q)
  have h (x:∀ j,α j):q.map (Function.update x i)=pi (fun j=>r j (x j)):=by
    rw [pi_single _ x i]
    · simp [r]
    · intro j hj
      simp [r,hj]
  simp_rw [h]
  rw [bind_pi]
  congr 1
  funext j
  by_cases hj:j=i
  · subst j
    simp only [r,Function.update_self]
    exact ext fun f=>by rw [avg_bind,avg_const]
  · simp only [r,Function.update_of_ne hj]
    rfl
lemma resample_pi [Finite ι] [DecidableEq ι] (i:ι) :
    ((pi p).bind fun x=>(p i).map (Function.update x i))=pi p:=by
  rw [update_pi,Function.update_eq_self]
lemma eval_pi [Finite ι] (i:ι):(pi p).map (· i)=p i:=by
  conv=>lhs;arg 1;rw [← resample_pi p i]
  apply ext
  intro f
  simp [avg_bind]
lemma zip_pi [Finite ι] (q:∀ i,Prob (β i)) :
    (((pi p).prod (pi q)).map fun z i=>(z.1 i,z.2 i)) =
      pi (fun i=>(p i).prod (q i)):=by
  change ((pi p).bind fun x=>(pi q).map (fun y i=>(x i,y i)))=_
  refine (bind_congr _ (fun x=>map_pi q (fun i=>Prod.mk (x i)))).trans ?_
  exact bind_pi p (fun i x=>(q i).map (Prod.mk x))
end
end Prob
end OAI.NumberTheory.RankCircuits.Leaf
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Leaf
open Finset Real
open scoped BigOperators
variable {P A B I:Type*} [Fintype P] [Nonempty P]
lemma Uniform.expect [Fintype A] [Nonempty A] {x:P→A} (h:Uniform x) (f:A→ℝ) :
    (𝔼 p,f (x p))=𝔼 a,f a:=by
  rw [← avg_unif, ← avg_unif, ← show law x=_ from h]
  rfl
lemma Indep.expect_mul {x:P→A} {y:P→B} (h:Indep x y) (f:A→ℝ) (g:B→ℝ) :
    (𝔼 p,f (x p)*g (y p))=(𝔼 p,f (x p))*(𝔼 p,g (y p)):=by
  rw [← avg_unif, ← avg_unif, ← avg_unif]
  change (law (fun p=>(x p,y p))).avg (fun z=>f z.1*g z.2)=_
  rw [show law _=_ from h,Prob.avg_prod]
  simp only [← Prob.mul_avg, ← Prob.avg_mul]
  rfl
variable (I) [Fintype I] [Nonempty I] [DecidableEq I]
end OAI.NumberTheory.RankCircuits.Leaf
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.WPrism
open NumberField DeskTheory Spectrum
open Flow (Ctx Ports Read Test)
open Real
variable {p:Nat.Primes}
def ell (p:Nat.Primes):=log p.val
def rho (p:Nat.Primes) (j:ℤ):=(p.val:ℝ)^j
lemma prime_gt (p:Nat.Primes):1<(p.val:ℝ):=by exact_mod_cast p.prop.one_lt
lemma prime_pos (p:Nat.Primes):0<(p.val:ℝ):=zero_lt_one.trans (prime_gt p)
lemma rho_pos (p:Nat.Primes) (j):0<rho p j:=zpow_pos (prime_pos p) _
lemma rho_add (p:Nat.Primes) (i j):rho p (i+j)=rho p i*rho p j :=
  zpow_add₀ (prime_pos p).ne' ..
lemma rho_one (p:Nat.Primes):rho p 1=p.val:=zpow_one _
lemma rho_strict (p:Nat.Primes):StrictMono (rho p) :=
  zpow_right_strictMono₀ (prime_gt p)
lemma rho_high (p:Nat.Primes) (b:ℝ):∃ j,b≤rho p j:=by
  obtain ⟨n,h⟩:=pow_unbounded_of_one_lt b (prime_gt p)
  exact ⟨n,by simpa [rho] using h.le⟩
lemma ell_pos (p:Nat.Primes):0<ell p:=log_pos (prime_gt p)
def Slim (p:Nat.Primes) (I:Band):=I.b≤p.val*I.a
lemma slim_two (p:Nat.Primes) {I:Band} (h:I.b≤2*I.a):Slim p I :=
  h.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast p.prop.two_le) I.pos.le)
structure Mesh (p:Nat.Primes) where
  N:ℕ
  pos:0<N
namespace Mesh
variable (g:Mesh p)
abbrev Tile:=Fin g.N
def δ:=ell p/g.N
def step:=exp g.δ
def err:=g.step - 1
lemma npos:0<(g.N:ℝ):=by exact_mod_cast g.pos
lemma δ_pos:0<g.δ:=div_pos (ell_pos _) g.npos
lemma δ_all:g.δ*g.N=ell p:=div_mul_cancel₀ _ g.npos.ne'
lemma step_pos:0<g.step:=exp_pos _
lemma δ_err:g.δ≤g.err:=le_sub_iff_add_le.mpr (add_one_le_exp _)
lemma err_pos:0<g.err:=g.δ_pos.trans_le g.δ_err
lemma fine (p:Nat.Primes) {e:ℝ} (he:0<e):∃ g:Mesh p,g.err≤e:=by
  have h:0<log (e+1):=log_pos (by linarith)
  obtain ⟨n,hn⟩:=exists_nat_gt (ell p/log (e+1))
  have pn:=(div_pos (ell_pos p) h).trans hn
  refine ⟨⟨n,by exact_mod_cast pn⟩,sub_le_iff_le_add.mpr ?_⟩
  exact (le_log_iff_exp_le (by linarith)).mp ((div_le_iff₀ pn).mpr
    (by rw [mul_comm];exact ((div_lt_iff₀ h).mp hn).le))
def pt (z:ℤ):=exp (z*g.δ)
lemma pt_pos (z):0<g.pt z:=exp_pos _
lemma pt_strict:StrictMono g.pt :=
  fun _ _ h=>exp_lt_exp.mpr (mul_lt_mul_of_pos_right (by exact_mod_cast h) g.δ_pos)
lemma pt_zero:g.pt 0=1:=by simp [pt]
lemma pt_next (z):g.pt (z+1)=g.step*g.pt z:=by
  simp [pt,step,add_mul,exp_add,mul_comm]
lemma log_pt (z):log (g.pt z)=z*g.δ:=log_exp _
lemma pt_wrap (z j):g.pt (z+g.N*j)=rho p j*g.pt z:=by
  apply log_injOn_pos (g.pt_pos _) (mul_pos (rho_pos ..) (g.pt_pos _))
  change log (g.pt (z+g.N*j))=log (rho p j*g.pt z)
  rw [log_mul (rho_pos ..).ne' (g.pt_pos _).ne',g.log_pt,g.log_pt,rho,log_zpow,
    ← ell, ← g.δ_all]
  push_cast
  ring
lemma pt_N:g.pt g.N=p.val:=by simpa [g.pt_zero,rho_one] using g.pt_wrap 0 1
def atom (z:ℤ):Band :=
  ⟨g.pt z,g.pt (z+1),g.pt_pos _,g.pt_strict (by omega)⟩
lemma atom_wrap (z j) :
    g.atom (z+g.N*j)=(g.atom z).scale (rho p j):=by
  apply Band.ext
  · rw [Band.a_scale _ (rho_pos ..)]
    exact g.pt_wrap ..
  · rw [Band.b_scale _ (rho_pos ..)]
    simp only [atom];rw [add_right_comm,g.pt_wrap]
lemma atom_ell (z):(g.atom z).ell=g.δ:=by
  rw [Band.ell_eq];simp [atom,g.log_pt,add_mul]
def code (i:g.Tile) (j:ℤ):ℤ:=i.val+g.N*j
lemma decode (z:ℤ):∃ i j,g.code i j=z:=by
  have hn:0<(g.N:ℤ):=by exact_mod_cast g.pos
  have lo:=Int.emod_nonneg z hn.ne'
  have hi:=Int.emod_lt_of_pos z hn
  exact ⟨⟨(z % g.N).toNat,by omega⟩,z/g.N,
    by simpa [code,Int.toNat_of_nonneg lo] using Int.emod_add_mul_ediv z (g.N:ℤ)⟩
lemma code_mod (i:g.Tile) (j):g.code i j % g.N=i.val:=by
  rw [code,Int.add_mul_emod_self_left,Int.emod_eq_of_lt (by positivity) (by omega)]
def cell (i:g.Tile):=g.atom i.val
lemma cell_a (i):1≤(g.cell i).a:=g.pt_zero ▸ g.pt_strict.monotone (by positivity)
lemma cell_step (i):(g.cell i).b=g.step*(g.cell i).a:=g.pt_next _
def layer (i:g.Tile) (j:ℤ):=(g.cell i).scale (rho p j)
lemma atom_code (i j):g.atom (g.code i j)=g.layer i j:=g.atom_wrap ..
end Mesh
end OAI.NumberTheory.RankCircuits.WPrism
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.WPrism
open NumberField DeskTheory Spectrum
open Flow (Ctx Ports Read Test)
open Real
variable {p:Nat.Primes}
namespace Mesh
variable (g:Mesh p)
def At (I:Band) (i:g.Tile) (j:ℤ):=(g.layer i j).Inside I
variable {g} {I L:Band} {i:g.Tile} {j k:ℤ}
lemma At.left (h:g.At I i j):I.a<rho p j*(g.cell i).a :=
  Band.a_scale _ (rho_pos ..) ▸ h.1
lemma At.right (h:g.At I i j):rho p j*(g.cell i).b<I.b :=
  Band.b_scale _ (rho_pos ..) ▸ h.2
lemma At.sep (h:g.At I i j) (h':g.At L i k) (b:I.b≤L.a):j<k:=by
  apply (rho_strict p).lt_iff_lt.mp
  apply lt_of_mul_lt_mul_right _ (g.cell i).pos.le
  exact lt_trans (mul_lt_mul_of_pos_left (g.cell i).lt (rho_pos ..))
    (h.right.trans (b.trans_lt h'.left))
lemma at_scale (g:Mesh p) (I i j k) :
    g.At (I.scale (rho p k)) i (j+k)↔g.At I i j:=by
  rw [At,layer,add_comm,rho_add,Band.scale_mul _ (rho_pos ..) (rho_pos ..),
    Band.scale_inside_scale (rho_pos ..)]
  rfl
lemma At.unique (h:g.At I i j) (h':g.At I i k) (s:Slim p I):j=k:=by
  have sep:I.b≤(I.scale (rho p 1)).a:=by rw [Band.a_scale _ (rho_pos ..),rho_one];exact s
  have:=h.sep ((g.at_scale ..).mpr h') sep
  have:=h'.sep ((g.at_scale ..).mpr h) sep
  omega
lemma At.mono (h:g.At I i j) (b:I ⊆ L):g.At L i j :=
  Band.Inside.trans_superset h b
lemma At.bound (h:g.At I i j) (b:I.b≤rho p k):j≤k :=
  (rho_strict p).le_iff_le.mp ((le_mul_of_one_le_right (rho_pos ..).le
    ((g.cell_a i).trans (g.cell i).lt.le)).trans (h.right.le.trans b))
variable (g)
open Classical in
def active (I:Band):Finset g.Tile :=
  Finset.univ.filter (fun i=>∃ j,g.At I i j)
lemma mem_active:i∈g.active I ↔ ∃ j,g.At I i j:=by simp [active]
def lap (I:Band) (i:g.Tile):ℤ:=Classical.epsilon (g.At I i)
variable {g}
lemma lap_at (h:i∈g.active I):g.At I i (g.lap I i) :=
  Classical.epsilon_spec (g.mem_active.mp h)
lemma At.active (h:g.At I i j):i∈g.active I:=g.mem_active.mpr ⟨_,h⟩
lemma At.lap (h:g.At I i j) (s:Slim p I):g.lap I i=j :=
  (lap_at h.active).unique h s
variable (g)
lemma active_mono (b:I ⊆ L):g.active I ⊆ g.active L :=
  fun _ h=>((lap_at h).mono b).active
lemma active_scale (I k):g.active (I.scale (rho p k))=g.active I:=by
  ext i;rw [mem_active,mem_active]
  exact ⟨fun ⟨j,h⟩=>⟨j-k,(g.at_scale _ _ _ k).mp (by rwa [sub_add_cancel])⟩,
    fun ⟨_,h⟩=>⟨_,(g.at_scale ..).mpr h⟩⟩
end Mesh
end OAI.NumberTheory.RankCircuits.WPrism
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.WPrism
open NumberField DeskTheory Spectrum
open Flow (Ctx Ports Read Test)
open Real
variable {p:Nat.Primes}
namespace Mesh
variable (g:Mesh p)
private lemma cutpoints (I:Band):∃ a b:ℤ,
    (∀ z,(g.atom z).Inside I↔z∈Finset.Ico a b) ∧
    I.a<g.pt a∧g.pt b<I.b∧g.pt (a-1)≤I.a∧I.b≤g.pt (b+1):=by
  let a := ⌊log I.a/g.δ⌋ + 1
  let b := ⌈log I.b/g.δ⌉ - 1
  have L (z):I.a<g.pt z↔a≤z:=by
    rw [← log_lt_log_iff I.pos (g.pt_pos _),g.log_pt, ← div_lt_iff₀ g.δ_pos,
      ← Int.floor_lt]
    omega
  have R (z):g.pt z<I.b↔z≤b:=by
    rw [← log_lt_log_iff (g.pt_pos _) I.pos',g.log_pt, ← lt_div_iff₀ g.δ_pos,
      ← Int.lt_ceil]
    omega
  refine ⟨a,b,fun z => ?_,(L _).mpr le_rfl,(R _).mpr le_rfl, ?_, ?_⟩
  · change (I.a<g.pt z∧g.pt (z+1)<I.b)↔_
    rw [L,R,Finset.mem_Ico];omega
  · rw [← not_lt,L];omega
  · rw [← not_lt,R];omega
private lemma telescopes (f:ℤ→ℝ) {a b:ℤ} (h:a≤b) :
    ∑ z∈Finset.Ico a b,(f (z+1) - f z)=f b - f a:=by
  induction b,h using Int.leInduction with
  | base=>simp
  | succ b h ih =>
    rw [← Order.succ_eq_add_one, ← Finset.insert_Ico_right_eq_Ico_succ h,
      Finset.sum_insert (by simp),ih,Order.succ_eq_add_one];ring
lemma clip {I} (s:Slim p I) (f:ℝ→ℝ) {e:ℝ}
    (mono:∀ {a b:ℝ},0<a→a≤b→f a≤f b)
    (rate:∀ z,I.a≤g.pt (z+1)→f (g.pt (z+1)) - f (g.pt z)≤e)
    (cost:g.Tile→ℝ)
    (eq:∀ i∈g.active I,cost i =
      f (g.layer i (g.lap I i)).b - f (g.layer i (g.lap I i)).a) :
    f I.b - f I.a - ∑ i∈g.active I,cost i∈Set.Icc 0 (2*e):=by
  obtain ⟨a,b,iff,l,r,k,m⟩:=g.cutpoints I
  have sum : ∑ i∈g.active I,cost i =
      ∑ z∈Finset.Ico a b,(f (g.pt (z+1)) - f (g.pt z)):=by
    apply Finset.sum_bij (fun i _=>g.code i (g.lap I i))
    · intro i hi
      rw [← iff,g.atom_code];exact lap_at hi
    · intro i _ i' _ h
      have t:=congrArg (· % (g.N:ℤ)) h
      simp only [g.code_mod] at t
      exact Fin.ext (by exact_mod_cast t)
    · intro z hz
      obtain ⟨i,j,rfl⟩:=g.decode z
      rw [← iff,g.atom_code] at hz
      have h:g.At I i j:=hz
      exact ⟨i,h.active,by rw [h.lap s]⟩
    · intro i hi;rw [eq i hi, ← g.atom_code];rfl
  have upper:f I.b - f I.a - (f (g.pt b) - f (g.pt a))≤2*e:=by
    have A:=rate (a-1) (by simpa using l.le)
    rw [sub_add_cancel] at A
    linarith only [A,rate b (I.lt.le.trans m),mono (g.pt_pos _) k,mono I.pos' m]
  rw [sum]
  rcases le_total a b with h|h
  · rw [telescopes (fun z=>f (g.pt z)) h]
    exact ⟨sub_nonneg.mpr (sub_le_sub (mono (g.pt_pos _) r.le) (mono I.pos l.le)),upper⟩
  · rw [Finset.Ico_eq_empty (not_lt.mpr h),Finset.sum_empty,sub_zero]
    exact ⟨sub_nonneg.mpr (mono I.pos I.lt.le),by
        linarith only [upper,mono (g.pt_pos _) (g.pt_strict.monotone h)]⟩
lemma clip_ell {I} (s:Slim p I) :
    I.ell - ∑ i∈g.active I,(g.cell i).ell∈Set.Icc 0 (2*g.δ):=by
  rw [I.ell_eq]
  refine g.clip s log log_le_log ?_ _ ?_
  · intro z _
    simp [g.log_pt,add_mul]
  · intro i _
    rw [← Band.ell_eq,layer,Band.ell_scale _ (rho_pos ..)]
lemma atom_weight (z):(g.atom z).b*(g.atom z).mu=g.err:=by
  rw [Band.mu,mul_sub,mul_inv_cancel₀ (g.atom z).pos'.ne']
  simp only [atom,err]
  rw [g.pt_next,mul_assoc,mul_inv_cancel₀ (g.pt_pos _).ne',mul_one]
lemma clip_mu {I} (s:Slim p I) :
    I.mu - ∑ i∈g.active I,(g.cell i).mu/rho p (g.lap I i) ∈
      Set.Icc 0 (2*(g.err/I.a)):=by
  rw [Band.mu, ← neg_sub_neg I.b⁻¹ I.a⁻¹]
  refine g.clip s (fun r => -r⁻¹) (fun a h=>neg_le_neg (inv_anti₀ a h)) ?_ _ ?_
  · intro z hz
    rw [neg_sub_neg,le_div_iff₀ I.pos,mul_comm]
    exact (mul_le_mul_of_nonneg_right hz (g.atom z).mu_pos.le).trans (g.atom_weight z).le
  · intro i _
    rw [neg_sub_neg, ← Band.mu,layer,Band.mu_scale _ (rho_pos ..)]
lemma cell_ell (i):(g.cell i).ell=g.δ:=g.atom_ell _
lemma cell_lower (i):(g.cell i).a*(g.cell i).mu≤(g.cell i).ell:=by
  let c:=g.cell i
  change c.a*c.mu≤log (c.b/c.a)
  rw [Band.mu,mul_sub,mul_inv_cancel₀ c.pos.ne', ← div_eq_mul_inv]
  simpa using one_sub_inv_le_log_of_pos (div_pos c.pos' c.pos)
lemma cell_upper (i):(g.cell i).ell≤(g.cell i).b*(g.cell i).mu :=
  (g.cell_ell i).le.trans (g.δ_err.trans (g.atom_weight _).ge)
lemma cell_over (i):(g.cell i).b*(g.cell i).mu≤(1+g.err)*(g.cell i).ell:=by
  rw [g.cell_step,mul_assoc,err,add_sub_cancel]
  exact mul_le_mul_of_nonneg_left (g.cell_lower _) g.step_pos.le
lemma shell_ell : ∑ i,(g.cell i).ell=ell p:=by
  simp_rw [g.cell_ell]
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_comm,g.δ_all]
lemma shell_mu : ∑ i,(g.cell i).mu≤1:=by
  let f (n:ℕ):=(g.pt n)⁻¹
  calc
    _ = ∑ i:Fin g.N,(f i - f (i.val+1)):=by simp [cell,Band.mu,atom,f,Tile]
    _=f 0 - f g.N:=by
      rw [Fin.sum_univ_eq_sum_range (fun i=>f i - f (i+1)),Finset.sum_range_sub' f]
    _≤_:=by simpa [f,g.pt_zero] using sub_le_self (1:ℝ) (inv_nonneg.mpr (g.pt_pos g.N).le)
end Mesh
end OAI.NumberTheory.RankCircuits.WPrism
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.WPrism
open NumberField DeskTheory Spectrum
open Flow (Ctx Ports Read Test)
variable {p:Nat.Primes} {S:Scene} {α:Type}
variable {F:Type} [Field F] [NumberField F] {G:Setup F S}
  {C:Ctx G.flow} {v:FinEmb F p}
abbrev port (S:Scene) (p:Nat.Primes):Flow.Ports:=⟨WLabel S,fun _=>Ainf p⟩
abbrev Sheet (S:Scene) (p:Nat.Primes):=Test (port S p)
abbrev rate (C:Ctx G.flow) (v:FinEmb F p) (t:Sheet S p C.Ω) :=
  C.Q (some ⟨p,v⟩) 0 t
def Pays (C:Ctx G.flow) (v:FinEmb F p) (t u:Sheet S p C.Ω) (r:ℝ):Prop :=
  ∀ z,rate C v (t+z+u)≤rate C v (t+z)+r
namespace Pays
variable [Flow.Laws G.flow] {t u a b:Sheet S p C.Ω} {r s:ℝ}
omit [Flow.Laws G.flow] in
lemma relax (h:Pays C v t u r) (le:r ≤ s):Pays C v t u s :=
  fun z=>(h z).trans (by gcongr)
private lemma mono (le:t≤u):rate C v t≤rate C v u:=C.Q_mono _ _ le
lemma free (le:u≤t):Pays C v t u 0:=by
  intro z
  rw [add_zero]
  exact mono (Test.add_le.mpr ⟨le_rfl,le.trans Test.fst_le⟩)
lemma smaller (h:Pays C v t u r) (le:a≤u):Pays C v t a r :=
  fun z=>(mono (by gcongr)).trans (h z)
lemma enlarge (h:Pays C v t u r) (le:t≤a):Pays C v a u r:=by
  intro z
  refine (mono ?_).trans ((h (a+z)).trans ?_)
  · exact add_le_add Test.snd_le le_rfl
  · exact add_le_add (mono (Test.add_le.mpr ⟨le.trans Test.fst_le,le_rfl⟩)) le_rfl
omit [Flow.Laws G.flow] in
lemma add (h:Pays C v t a r) (k:Pays C v t b s):Pays C v t (a+b) (r+s):=by
  intro z
  rw [← add_assoc,add_assoc t z a]
  refine (k (z+a)).trans ?_
  rw [← add_assoc, ← add_assoc]
  exact add_le_add (h _) le_rfl
lemma step (h:Pays C v t a r) (k:Pays C v (t+a) b s):Pays C v t b (r+s):=by
  intro z
  refine (mono ?_).trans ((k z).trans ?_)
  · exact add_le_add (add_le_add Test.fst_le le_rfl) le_rfl
  · rw [add_right_comm t a z, ← add_assoc]
    exact add_le_add (h _) le_rfl
lemma chain (h:Pays C v t a r) (k:Pays C v a b s):Pays C v t b (r+s) :=
  h.step (k.enlarge Test.snd_le)
lemma then_free (h:Pays C v t a r) (k:Pays C v a b 0):Pays C v t b r:=by
  rw [← add_zero r];exact h.chain k
lemma after_free (h:Pays C v t a 0) (k:Pays C v a b s):Pays C v t b s:=by
  rw [← zero_add s];exact h.chain k
lemma sum {ι:Type*} {f:ι→Sheet S p C.Ω} {g:ι→ℝ}
    (h:∀ i,Pays C v t (f i) (g i)) (s:Finset ι) :
    Pays C v t (∑ i∈s,f i) (∑ i∈s,g i):=by
  classical
  induction s using Finset.induction_on with
  | empty=>simp only [Finset.sum_empty];exact free Test.nonneg
  | insert _ _ hi ih=>rw [Finset.sum_insert hi,Finset.sum_insert hi];exact (h _).add ih
lemma gratis {ι:Type*} {f:ι→Sheet S p C.Ω}
    (h:∀ i,Pays C v t (f i) 0) (s:Finset ι) :
    Pays C v t (∑ i∈s,f i) 0:=by simpa using sum h s
end Pays
abbrev Attest (C:Ctx G.flow) (v:FinEmb F p) (t:Sheet S p C.Ω) (w:World S p C.Ω) :=
  Sound C ⟨p,v⟩ 0 t 0 w
lemma attest [Probing G] (C:Ctx G.flow) (v:FinEmb F p) (t):∃ w,Attest C v t w :=
  Probing.sound C ⟨p,v⟩ 0 t 0 fun _=>le_rfl
structure Checks (C:Ctx G.flow) (v:FinEmb F p)
    (u:Sheet S p C.Ω) (R:World S p C.Ω→Prop):Prop where
  forces {t w}:Attest C v t w→(∀ r∈u,r∈t)→R w
  free {t w}:Attest C v t w→R w→Pays C v t u 0
namespace Checks
variable {a b:Sheet S p C.Ω} {R T:World S p C.Ω→Prop}
lemma iff (h:Checks C v a R) (e:∀ w,R w↔T w):Checks C v a T :=
  (funext (fun w=>propext (e w))) ▸ h
lemma forces_self (h:Checks C v a R) {w} (att:Attest C v a w):R w :=
  h.forces att fun _=>id
lemma implies [Probing G] (h:Checks C v a R) (k:Checks C v b T)
    (l:∀ w,R w→T w):Pays C v a b 0:=by
  obtain ⟨w,att⟩:=attest C v a
  exact k.free att (l w (h.forces_self att))
lemma add (h:Checks C v a R) (k:Checks C v b T) :
    Checks C v (a+b) (fun w=>R w∧T w) where
  forces att sub :=
    ⟨h.forces att (fun r m=>sub r (Test.mem_add.mpr (.inl m))),
     k.forces att (fun r m=>sub r (Test.mem_add.mpr (.inr m)))⟩
  free att p:=(add_zero (0:ℝ)) ▸ (h.free att p.1).add (k.free att p.2)
lemma sum [Flow.Laws G.flow] {ι:Type*} [Fintype ι]
    {f:ι→Sheet S p C.Ω} {r:ι→World S p C.Ω→Prop}
    (h:∀ i,Checks C v (f i) (r i)) :
    Checks C v (∑ i,f i) (fun w=>∀ i,r i w) where
  forces att sub i :=
    (h i).forces att (fun a m=>sub a (Test.mem_sum.mpr ⟨i,Finset.mem_univ _,m⟩))
  free att k:=Pays.gratis (fun i=>(h i).free att (k i)) _
lemma probe {l:WLabel S} {d} {f:C.Ω→Ainf p} :
    Checks C v (.probe d l f) (fun w=>w.Hit l 0 d f) where
  forces att sub:=by
    simpa only [sub_zero] using att.probe (sub _ (Test.mem_probe.mpr rfl))
  free att k z:=by
    simpa only [Nat.sub_self,Nat.cast_zero,zero_mul] using
      att.add_probe z d l f 0 0 l.k le_rfl (by simp) (by rw [sub_zero];exact k)
        (by simpa only [neg_zero,sub_zero])
end Checks
end OAI.NumberTheory.RankCircuits.WPrism
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.WPrism
open NumberField DeskTheory Spectrum
open Flow (Ctx Ports Read Test)
variable {p:Nat.Primes} {S:Scene} {α:Type}
variable {w:World S p α} {l:WLabel S} {a h:ℝ} {f:α→Ainf p}
lemma hit_def:w.Hit l a h f ↔
    ∀ V:Set l.F.M,IsCell V→V ⊆ l.U → ∀ b,
      (∀ q∈V,b≤a+q.fst*h)→W.Deep l.k b (w.proj l.F V f) :=
  Iff.rfl
lemma proj_smul (w:World S p α) (E:Frame S) (V:Set E.M)
    (t:Ainf p) (f:α→Ainf p) :
    w.proj E V (t•f)=W.scalar w.M.A t*w.proj E V f:=by
  rw [map_smul,Algebra.smul_def]
  rfl
lemma hit_smul (hf:w.Hit l a h f) (t:Ainf p):w.Hit l a h (t•f):=by
  rw [hit_def] at *
  intro V c s b d
  rw [proj_smul]
  exact (hf V c s b d).mul_left _
lemma hit_zero:w.Hit l a h 0:=by
  rw [hit_def]
  intro _ _ _ _ _
  rw [map_zero]
  exact W.deep_zero
lemma hit_empty (hz:l.k=0):w.Hit l a h f:=by
  rw [hit_def,hz]
  exact fun _ _ _ _ _=>W.deep_empty
lemma hit_p:w.Hit l a h ((p.val:Ainf p)•f)↔w.Hit {l with k:=l.k-1} a h f:=by
  rcases l with ⟨_,_,_,_,(_|_)⟩
  · exact iff_of_true (hit_empty rfl) (hit_empty rfl)
  · simp only [hit_def,proj_smul,map_natCast,W.deep_p_mul,Nat.add_sub_cancel]
lemma hit_p_pow (n:ℕ) :
    w.Hit l a h ((p.val:Ainf p)^n•f)↔w.Hit {l with k:=l.k-n} a h f:=by
  induction n generalizing l with
  | zero=>simp
  | succ n ih=>rw [pow_succ',mul_smul,hit_p,ih];simp [Nat.sub_sub,add_comm]
lemma hit_teich {t:Ainf p} {g:ℝ} (ht:W.IsTeich t)
    (e : ‖W.ghost 0 t‖ = Real.exp (-g)) :
    w.Hit l a h (t•f)↔w.Hit l (a-g) h f:=by
  simp only [hit_def,proj_smul,W.deep_scalar_mul ht e]
  constructor
  · intro d V c s b k
    simpa using d V c s (b+g) (fun q m=>by linarith [k q m])
  · intro d V c s b k
    exact d V c s _ (fun q m=>by linarith [k q m])
end OAI.NumberTheory.RankCircuits.WPrism
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.WPrism
open NumberField DeskTheory Spectrum
open Flow (Ctx Ports Read Test)
variable {p:Nat.Primes} {S:Scene} {α:Type}
namespace Mesh
variable (g:Mesh p)
def shell (p:Nat.Primes):Band:=⟨1,p.val,zero_lt_one,prime_gt p⟩
lemma hit_shell {w:World S p α} {E:Frame S} {f:α→Ainf p} {k:ℕ} {h:ℝ}
    (hit:∀ i,w.Hit (bandLabel E (g.cell i) k) 0 h f) :
    w.Hit (bandLabel E (shell p) k) 0 h f:=by
  have deep (n:ℕ) (hn:n≤g.N) {U:Set E.M} (cell:IsCell U)
      (radial:U ⊆ strip 1 (g.pt n)) (b:ℝ) (d:∀ q∈U,b≤0+q.fst*h) :
      W.Deep k b (w.M.wact.e E U (w.x.wval f)):=by
    induction n generalizing U with
    | zero =>
      have e:U = ∅ := by
        rw [Nat.cast_zero,g.pt_zero] at radial
        exact Set.eq_empty_of_forall_notMem fun q h=>lt_asymm (radial h).1 (radial h).2
      rw [e,Action.empty]
      exact W.deep_zero
    | succ n ih =>
      have ne:=(g.pt_pos n).ne'
      rw [← w.M.wact.hcut E cell ne]
      rw [Nat.cast_succ] at radial
      exact W.Deep.add
        (ih (by omega) (cell.inter (E.below_cell ne))
          (fun _ m=>⟨(radial m.1).1,m.2⟩) (fun _ m=>d _ m.1))
        (hit ⟨n,hn⟩ _ (cell.inter (E.above_cell ne))
          (fun _ m=>⟨m.2,(radial m.1).2⟩) b (fun _ m=>d _ m.1))
  exact fun _ cell sub=>deep g.N le_rfl cell (by rw [g.pt_N];exact sub)
end Mesh
end OAI.NumberTheory.RankCircuits.WPrism
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.WPrism
open NumberField DeskTheory Spectrum
open Flow (Ctx Ports Read Test)
open Real
variable {p:Nat.Primes}
namespace Mesh
variable (g:Mesh p)
variable {A B:Band}
def dropWeight (B:Band) (i):=(g.cell i).mu/rho p (g.lap B i)
lemma dropWeight_pos (B i):0<g.dropWeight B i :=
  div_pos (g.cell i).mu_pos (rho_pos ..)
open Classical
def lag (B A:Band) (n:ℕ) :=
  (g.active B).filter (fun i=>g.At A i (g.lap B i - n))
lemma in_lag {n i}:i∈g.lag B A n↔i∈g.active B∧g.At A i (g.lap B i - n) :=
  Finset.mem_filter
lemma lag_disjoint (s:Slim p A) {n m} (ne:n≠m) :
    Disjoint (g.lag B A n) (g.lag B A m):=by
  refine Finset.disjoint_left.mpr (fun _ h k => ?_)
  have:=(g.in_lag.mp h).2.unique (g.in_lag.mp k).2 s
  omega
lemma overlap (A:Band) (s:Slim p B) (n:ℕ) :
    A.overlapMu B ((p.val:ℝ)^n) - g.err*(2/B.a) ≤
      ∑ i∈g.lag B A n,g.dropWeight B i:=by
  let a:=max (rho p n*A.a) B.a
  let b:=min (rho p n*A.b) B.b
  rw [← zpow_natCast]
  change max 0 (a⁻¹ - b⁻¹) - _≤_
  rcases lt_or_ge a b with h|h
  · have lo:B.a≤a:=le_max_right ..
    let I:Band:=⟨a,b,B.pos.trans_le lo,h⟩
    have si:Slim p I :=
      (min_le_right ..).trans (s.trans (mul_le_mul_of_nonneg_left lo (prime_pos p).le))
    have r:I ⊆ B:=Band.subset_iff.mpr ⟨lo,min_le_right ..⟩
    have l:I ⊆ A.scale (rho p n):=Band.subset_iff.mpr (by
      rw [Band.a_scale _ (rho_pos ..),Band.b_scale _ (rho_pos ..)]
      exact ⟨le_max_left ..,min_le_left ..⟩)
    have sub:g.active I ⊆ g.lag B A n:=by
      intro i m
      have d:=(lap_at m).mono r
      refine g.in_lag.mpr ⟨d.active,?_⟩
      rw [d.lap s, ← g.at_scale _ _ _ n,sub_add_cancel]
      exact (lap_at m).mono l
    change max 0 I.mu - _≤_
    rw [max_eq_right I.mu_pos.le]
    calc
      _≤I.mu - 2*(g.err/I.a):=by
        rw [show g.err*(2/B.a)=2*(g.err/B.a) by ring]
        exact sub_le_sub_left (by have:=g.err_pos;have:=B.pos;gcongr) _
      _ ≤ ∑ i∈g.active I,g.dropWeight I i:=sub_le_comm.mp (g.clip_mu si).2
      _≤_:=by
        refine (Finset.sum_le_sum (fun i m => ?_)).trans
          (Finset.sum_le_sum_of_subset_of_nonneg sub (fun _ _ _=>(g.dropWeight_pos ..).le))
        rw [dropWeight,dropWeight,((lap_at m).mono r).lap s]
  · have bp:0<b:=lt_min (mul_pos (rho_pos ..) A.pos') B.pos'
    rw [max_eq_left (sub_nonpos.mpr (inv_anti₀ bp h))]
    have:=B.pos
    have:=g.err_pos
    exact (sub_nonpos.mpr (by positivity)).trans
      (Finset.sum_nonneg (fun _ _=>(g.dropWeight_pos ..).le))
def catchTiles (B A:Band) (s:Finset ℕ):=s.biUnion (g.lag B A)
lemma in_catch {s i}:i∈g.catchTiles B A s↔i∈g.active B ∧
    ∃ n∈s,g.At A i (g.lap B i - n):=by
  simp only [catchTiles,Finset.mem_biUnion,g.in_lag];grind
lemma caught (u:Slim p A) (v:Slim p B) (s:Finset ℕ) :
    ∑ n∈s,(A.overlapMu B ((p.val:ℝ)^n) - g.err*(2/B.a)) ≤
      ∑ i∈g.catchTiles B A s,g.dropWeight B i:=by
  rw [catchTiles,Finset.sum_biUnion (fun _ _ _ _ ne=>g.lag_disjoint u ne)]
  exact Finset.sum_le_sum (fun _ _=>g.overlap A v _)
variable {L:Type} [Fintype L]
def hooks (B:Band) (A:L→Band) (s:L→Finset ℕ) (i:g.Tile) :=
  Finset.univ.filter (fun j=>i∈g.catchTiles B (A j) (s j))
lemma hooked {A:L→Band} {s i j} (m:j∈g.hooks B A s i) :
    ∃ n∈s j,g.At (A j) i (g.lap B i - n) :=
  (g.in_catch.mp (Finset.mem_filter.mp m).2).2
lemma gathered (A:L→Band) (u:∀ j,Slim p (A j)) (v:Slim p B)
    (s:L→Finset ℕ) (m:L→ℕ) :
    (∑ j,(m j:ℝ) * ∑ n∈s j,(A j).overlapMu B ((p.val:ℝ)^n)) -
      g.err*(∑ j,(m j:ℝ) * ∑ _n∈s j,(2/B.a)) ≤
      ∑ i∈g.active B,g.dropWeight B i * ∑ j∈g.hooks B A s i,(m j:ℝ):=by
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  conv_rhs =>
    simp only [hooks,Finset.sum_filter,Finset.mul_sum,mul_ite,mul_zero]
    rw [Finset.sum_comm]
  refine Finset.sum_le_sum (fun j _ => ?_)
  have e:((g.active B).filter (fun i=>i∈g.catchTiles B (A j) (s j))) =
      g.catchTiles B (A j) (s j):=by
    ext;rw [Finset.mem_filter,g.in_catch];simp
  rw [mul_left_comm g.err, ← mul_sub,Finset.mul_sum (a:=g.err),
    ← Finset.sum_sub_distrib, ← Finset.sum_filter,e, ← Finset.sum_mul]
  exact (mul_le_mul_of_nonneg_left (g.caught (u j) v (s j)) (by positivity)).trans
    (mul_comm ..).le
end Mesh
end OAI.NumberTheory.RankCircuits.WPrism
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Sharp
namespace Encoder
open DeskTheory Real Module NumberField Filter
open Flow (Test)
variable {F K:Type} [Field F] [NumberField F] [Field K] [NumberField K]
         {S:Scene} {P:Setup F S}
         {α β N:Type}
structure Upgrade (x:Desk P α) (y:Desk P β) (prev:β→α) (cost:ℝ):Prop where
  dom:y.Dom prev x id
  carry:x.Carries id y prev
  liquid (t:Ticket F α):y.liquid (fun σ↦(t σ).pull prev)≤x.liquid t
  loss:x.e - y.e≤cost
  clear {γ:Type} (z:Desk P γ) (f:γ→β) :
    y.Carries id z f→z.Vanish (prev ∘ f)→z.Vanish f
def Cube (w:ℝ) (y:𝓞 K):Prop :=
  ∀ σ:Arch K, |har σ y| ≤ exp w/2
structure Scale (m L:ℕ) (a:ℝ):Prop where
  pos:0 < m
  dyadic:∃ k:ℕ,L=2^k
  lower:m≤L
  upper:L≤2*m
  freq:0<a
structure Fit (a:ℝ) (b:Band):Prop where
  lower:a/2≤b.a
  upper:b.b≤2*a
  ratio:b.b≤(17/10)*b.a
def Free {A:Type} (y:Desk P β) (t:Exact β) (Y:β→A) (d:ℝ):Prop :=
  ∀ {γ:Type} (z:Desk P γ) (f:γ→β),y.Carries id z f →
    ∀ u:Exact γ,t.pull f≤u →
      z.ctx.Q none 0 (u+Test.exact d (Y ∘ f))≤z.ctx.Q none 0 u
def rate (m L:ℕ) (a:ℝ) (b:Band):ℝ :=
  (m/(L:ℝ))*(a*b.mu)
def SeedGate (P:Setup F S) (ι:K →+* F) (D:ℝ):Prop :=
  ∀ (m L:ℕ) (a:ℝ),Scale m L a →
    ∀ (b c:Band),Fit a b→Fit a c →
      ∀ ε:ℝ,0<ε→ε≤1→c.a+ε*a≤b.a→b.b+ε*a≤c.b →
        ∀ {α N:Type} [Fintype N] (x:Desk P α)
          (X R:α→N→Fin L→𝓞 K),
          Function.Injective (fun s↦(X s,R s)) →
          (∀ l i,PowerTag ι c 1 x (fun s↦X s l i)) →
          ∀ w:ℝ,0≤w →
          (∀ s l i,Cube w (X s l i))→(∀ s l i,Cube w (R s l i)) →
          ∃ (β:Type) (y:Desk P β) (prev:β→α) (Y:β→N→𝓞 K),
            Upgrade x y prev (Fintype.card N*(L*ε)) ∧
            (∀ l,PowerTag ι (b.scale L) m y (fun s↦Y s l)) ∧
            (∀ s l,Cube (L*w+L*(D*log (2*L/ε))) (Y s l)) ∧
            Free y
              (Test.exact (10 - a*c.mu) (X ∘ prev)+Test.exact 10 (R ∘ prev))
              Y (10 - (rate m L a c+ε)) ∧
            (∀ z:Desk P β,y.Carries id z id →
              z.Vanish ((X - R) ∘ prev)→z.Vanish Y→z.e=0)
structure Owners (K:Type) [Field K] where
  J:Type
  [fin:Fintype J]
  owner:Arch K→J
  pair j:Nat.card {σ // owner σ=j}=2
  M:Type
  [finite:Finite M]
  [ne:Nonempty M]
  Message:J→Type
  post:∀ j,M→Message j
  equiv:Function.Bijective (fun y j↦post j y)
instance rinstbaec9ecf:rankInstanceType (@Owners.fin) := @Owners.fin
instance rinstb8ac6b99:rankInstanceType (@Owners.finite) := @Owners.finite
instance rinstcb4de8c4:rankInstanceType (@Owners.ne) := @Owners.ne
structure Design (K:Type) [Field K] extends Owners K where
  v:ℝ
  I:Type
  [finiteI:Fintype I]
  band:I→Band
  w:I→ℝ
  prec:I→Arch K→ℝ
  fee:ℝ
  center:I→M→𝓞 K
  goal:I→M→𝓞 K
  pad:Finset I
instance rinst8ba1b244:rankInstanceType (@Design.finiteI) := @Design.finiteI
namespace Design
variable (d:Design K)
open scoped Classical in
def unpad:=Finset.univ \ d.pad
structure Good (soft:Bool) (m L:ℕ) (a:ℝ) (b:Band) (g C D B:ℝ):Prop where
  entropy :
    finrank ℚ K*(d.v - rdLog K/2 - L*exp (-g)) - m*b.ell ≤
    log (Nat.card d.M) - ((∑ i∈d.unpad,(d.band i).ell)+d.pad.card*log 2)
  count:(Fintype.card d.I:ℝ)≤B
  hard (h:soft=false) :
    (Fintype.card d.I:ℝ)≤D*L*(g+log L)
  lower i:a/C≤(d.band i).a
  upper i:(d.band i).a≤C*a
  ratio i:(d.band i).b≤2*(d.band i).a
  gap i:1/B≤(d.band i).b - (d.band i).a
  lo i σ:10≤d.prec i σ
  hi i σ:d.prec i σ≤B
  symm i σ:d.prec i (star σ)=d.prec i σ
  errors :
    (∑ i, ∑ σ,exp (-d.prec i σ))≤finrank ℚ K*L*exp (-g)
  fee_pos:0<d.fee
  fee_le:d.fee ≤ if soft then exp (-g) else C*g^2
  forecast i σ :
    Coupon.Forecast (d.band i) (d.w i) (d.prec i σ)
      (fun m↦σ (d.center i m)) (d.fee/a) (d.post (d.owner σ))
  tiny (h:soft=true) i σ s :
    ‖σ (d.center i s)‖ ≤ exp (d.w i - d.prec i σ)
  close i (σ:Arch K) s : ‖σ ((d.goal - d.center) i s)‖ ≤ 1
def sends (a D:ℝ) (msg:α→N→d.M) (X:d.I→α→N→𝓞 K):Exact α :=
  Test.exact D msg + ∑ i,Test.exact (D - a*(d.band i).mu) (X i)
variable {d}
structure Runs [Fintype N] (ι:K →+* F)
    (soft:Bool) (m L:ℕ) (a:ℝ) (b:Band) (g C:ℝ)
    (x:Desk P α) (msg:α→N→d.M) (X:d.I→α→N→𝓞 K)
    (y:Desk P β) (prev:β→α) (Y Z:β→N→𝓞 K):Prop where
  upgrade:Upgrade x y prev (Fintype.card N*(finrank ℚ K*L*exp (-g)))
  tag (l:N):PowerTag ι (b.scale L) m y (fun s↦Y s l)
  size s l:Cube (d.v+L*if soft then C*g else exp (-g)) (Y s l)
  slim s l:Cube (d.v+L*exp (-g)) (Z s l)
  free (h:soft=true) :
    Free y ((d.sends a (C+10) msg X).pull prev) Y
      (C+10 - (rate m L a b+exp (-g)))
  specialize (z:Desk P β) (hz:y.Carries id z id)
      (gone:∀ i,z.Vanish (fun s l↦X i (prev s) l - d.goal i (msg (prev s) l)))
      (installed:∀ i∈d.pad, ∀ l:N,
        ∃ c:Band,2*c.a<c.b∧PowerTag ι c 1 z (fun s↦d.goal i (msg (prev s) l))) :
    z.Vanish (Y-Z)∧(z.Vanish Z→z.e=0)
def Works (d:Design K) (P:Setup F S) (ι:K →+* F)
    (soft:Bool) (m L:ℕ) (a:ℝ) (b:Band) (g C:ℝ):Prop :=
  ∀ {α N:Type} [Fintype N] (x:Desk P α) (msg:α→N→d.M)
    (X:d.I→α→N→𝓞 K),
    Function.Injective (fun s↦(msg s,fun i↦X i s)) →
    (∀ i l,PowerTag ι (d.band i) 1 x (fun s↦X i s l)) →
    (∀ i s l (σ:Arch K),
      ‖σ (↑(X i s l - d.center i (msg s l)):K)‖ ≤ exp (d.w i+d.prec i σ)) →
      ∃ β:Type, ∃ (y:Desk P β), ∃ prev Y Z,
        Runs ι soft m L a b g C x msg X y prev Y Z
end Design
structure Gates (P:Setup F S) (ι:K →+* F) (C D:ℝ):Prop where
  seed:SeedGate P ι D
  perturb (soft:Bool) (m L:ℕ) (a:ℝ) (hs:Scale m L a) (g:ℝ) (hg:C≤g) :
    ∃ B:ℝ,1≤B ∧
      ∀ T:ℝ, ∀ᶠ v in atTop,
        ∀ b:Band,Fit a b →
          ∃ d:Design K,
            d.Good soft m L a b g C D B∧d.Works P ι soft m L a b g C ∧
            v≤d.v∧d.v≤v+1∧(∀ i,T≤d.w i)
def Engines (P:Setup F S) (C:ℝ):Prop :=
  ∀ {K:Type} [Field K] [NumberField K] [IsGalois ℚ K] [IsTotallyComplex K]
    (ι:K →+* F), ∃ D:ℝ,1≤D∧Gates P ι C D
end Encoder
end OAI.NumberTheory.RankCircuits.Sharp
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.HX
open NSA
variable {G:Scale} {kx:Sig G} {C:HX G kx} {I:NSA.Obj.{0}} [G.Small I]
namespace Zone
variable {W:I→kx.Wire}
private lemma law_inf {U V:∀ i,C.Zone (W i)} (hW:Legal W) (hU:Legal U) (hV:Legal V) :
    Legal (fun i=>U i⊓V i) :=
  legal_fun fun _ _ h=>((legal_inf.map (hW.map h)).app (hU.map h)).app (hV.map h)
lemma pi_inf (U V:∀ i,C.Zone (W i)) (hW:Legal W) (hU:Legal U) (hV:Legal V) :
    pi (fun i=>U i⊓V i)=pi U⊓pi V:=by
  apply Zone.ext
  intro x
  rw [mem_pi hW (law_inf hW hU hV),mem_inf,mem_pi hW hU,mem_pi hW hV]
  simp only [mem_inf,forall_and]
lemma leak_pi (U V:∀ i,C.Zone (W i)) (hW:Legal W) (hU:Legal U) (hV:Legal V) :
    (pi U).leak (pi V)=Scale.sum (fun i=>(U i).leak (V i)):=by
  have a:=law_inf hW hU hV
  unfold leak
  rw [← pi_inf U V hW hU hV,dim_pi U hW hU,dim_pi (fun i=>U i⊓V i) hW a]
  exact (Scale.sum_sub (I:=I) (G:=G)
    (legal_fun fun _ _ h=>(legal_dim.map (hW.map h)).app (hU.map h))
    (legal_fun fun _ _ h=>(legal_dim.map (hW.map h)).app (a.map h))).symm
end Zone
namespace Obj
variable {A:I→C.Obj}
namespace Sub
lemma leak_pi (U V:∀ i,(A i).Sub) (hA:Legal A) (hU:Legal U) (hV:Legal V) :
    (pi U).leak (pi V)=Scale.sum (fun i=>(U i).leak (V i)):=by
  rw [← leak_zone,zone_pi hA hU,zone_pi hA hV]
  simpa only [leak_zone] using Zone.leak_pi (fun i=>(U i).zone) (fun i=>(V i).zone)
    (legal_fun fun _ _ h=>legal_wire.map (hA.map h))
    (legal_fun fun _ _ h=>(legal_zone.map (hA.map h)).app (hU.map h))
    (legal_fun fun _ _ h=>(legal_zone.map (hA.map h)).app (hV.map h))
lemma dim_pi (U:∀ i,(A i).Sub) (hA:Legal A) (hU:Legal U) :
    (pi U).dim=Scale.sum (fun i=>(U i).dim):=by
  simpa using leak_pi U (fun _=>⊥) hA hU (legal_fun fun _ _ h=>legal_bot.map (hA.map h))
variable {X:C.Obj}
lemma leak_meet_le (U V:I→X.Sub) (hU:Legal U) (hV:Legal V) :
    (meet U).leak (meet V)≤Scale.sum (fun i=>(U i).leak (V i)):=by
  rw [← leak_pi U V (legal_fun fun J _ _=>legal_auto X J) hU hV]
  exact Hom.leak_preimage_le ..
lemma leak_join_le (U V:I→X.Sub) (hU:Legal U) (hV:Legal V) :
    (join U).leak (join V)≤Scale.sum (fun i=>(U i).leak (V i)):=by
  rw [join_eq hU,join_eq hV,← leak_pi U V (legal_fun fun J _ _=>legal_auto X J) hU hV]
  exact Hom.leak_image_le ..
lemma leak_meet (W:X.Sub) (U:I→X.Sub) (hU:Legal U) :
    W.leak (meet U)≤Scale.sum (fun i=>W.leak (U i)):=by
  have k:Legal (fun _:I=>W):=legal_fun fun J _ _=>legal_auto W J
  exact (leak_mono_left (le_meet (fun _=>le_refl W) k) _).trans (leak_meet_le (fun _=>W) U k hU)
lemma join_leak (U:I→X.Sub) (W:X.Sub) (hU:Legal U) :
    (join U).leak W≤Scale.sum (fun i=>(U i).leak W):=by
  have k:Legal (fun _:I=>W):=legal_fun fun J _ _=>legal_auto W J
  exact (leak_anti_right _ (join_le (fun _=>le_refl W) k)).trans (leak_join_le U (fun _=>W) hU k)
end Sub
lemma dim_pi (A:I→C.Obj) (hA:Legal A) :
    (Obj.pi A).dim=Scale.sum (fun i=>(A i).dim):=by
  unfold dim
  rw [← Sub.pi_top hA,Sub.dim_pi (fun i=>(⊤ : (A i).Sub)) hA
    (legal_fun fun _ _ h=>Sub.legal_top.map (hA.map h))]
end Obj
end OAI.NumberTheory.RankCircuits.HX
end
noncomputable section
namespace OAI.NumberTheory.RFS
abbrev TapeBits:=ℕ→Bool
def Agree (I:Set ℕ) (x y:TapeBits):Prop:=∀ i∈I,x i=y i
structure Based (f:TapeBits→TapeBits) (I:Set ℕ):Prop where
  out (w) {i}:i∉I→f w i=w i
  agree ⦃x y⦄ : Agree I x y→Agree I (f x) (f y)
variable {I J:Set ℕ}
lemma Based.mono {f:TapeBits→TapeBits} (h:Based f I) (hij:I ⊆ J):Based f J where
  out w _ hi:=h.out w (fun hi'=>hi (hij hi'))
  agree _ _ e i hi:=by
    by_cases hm:i∈I
    · exact h.agree (fun _ hj=>e _ (hij hj)) _ hm
    · rw [h.out _ hm,h.out _ hm];exact e i hi
lemma Based.id (I:Set ℕ):Based id I where
  out _ _ _:=rfl
  agree _ _ h:=h
lemma Based.comp {f g:TapeBits→TapeBits} (h:Based f I) (k:Based g I) :
    Based (f ∘ g) I where
  out w _ hi:=(h.out _ hi).trans (k.out w hi)
  agree _ _ e:=h.agree (k.agree e)
lemma Based.symm {f:Equiv.Perm TapeBits} (h:Based f I):Based f.symm I where
  out w i hi:=by simpa using (h.out (f.symm w) hi).symm
  agree x y e:=by
    classical
    let z:TapeBits:=fun i=>if i∈I then f.symm x i else y i
    have zx:Agree I z (f.symm x):=fun _ hi=>ite_eq_left hi
    have fy:f z=y:=by
      funext i
      by_cases hi:i∈I
      · rw [h.agree zx i hi,f.apply_symm_apply,e i hi]
      · rw [h.out z hi]
        exact ite_eq_right hi
    rw [← fy,f.symm_apply_apply]
    exact fun _ hi=>(zx _ hi).symm
structure Gate where
  perm:Equiv.Perm TapeBits
  finite:∃ I:Finset ℕ,Based perm I
namespace Gate
instance:CoeFun Gate (fun _=>TapeBits→TapeBits):=⟨fun g=>g.perm⟩
abbrev On (g:Gate) (I:Set ℕ):Prop:=Based g I
variable {g h:Gate}
lemma ext (e:∀ w,g w=h w):g=h:=by
  cases g;cases h;congr;exact Equiv.ext e
instance:One Gate:=⟨⟨1, ∅, Based.id _⟩⟩
instance:Mul Gate where
  mul g h:=⟨g.perm*h.perm,by
    obtain ⟨A,ha⟩:=g.finite
    obtain ⟨B,hb⟩:=h.finite
    refine ⟨A ∪ B, ?_⟩
    rw [Finset.coe_union]
    exact (ha.mono Set.subset_union_left).comp (hb.mono Set.subset_union_right)⟩
instance:Inv Gate where
  inv g:=⟨g.perm⁻¹,by obtain ⟨I,h⟩:=g.finite;exact ⟨I,h.symm⟩⟩
instance:Group Gate where
  one_mul _:=ext fun _=>rfl
  mul_one _:=ext fun _=>rfl
  mul_assoc _ _ _:=ext fun _=>rfl
  inv_mul_cancel g:=ext fun w=>g.perm.symm_apply_apply w
@[simp] theorem one_apply (w:TapeBits):(1:Gate) w=w:=rfl
@[simp] theorem mul_apply (g h:Gate) (w:TapeBits):(g*h) w=g (h w):=rfl
@[simp] theorem inv_apply_apply (g:Gate) (w:TapeBits):g⁻¹ (g w)=w :=
  g.perm.symm_apply_apply w
@[simp] theorem apply_inv_apply (g:Gate) (w:TapeBits):g (g⁻¹ w)=w :=
  g.perm.apply_symm_apply w
@[simp] lemma on_one (I:Set ℕ):(1:Gate).On I:=Based.id I
lemma On.mul (hg:g.On I) (hh:h.On I):(g*h).On I:=hg.comp hh
lemma On.inv (hg:g.On I):g⁻¹.On I:=hg.symm
end Gate
end OAI.NumberTheory.RFS
end
section
section
section
namespace OAI.NumberTheory.RankCircuits.NSA
namespace ShadowPart
open EmbedStd (up)
variable {K:Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [EmbedStd K]
variable {x y:K} {a b:ℝ}
def Sharp (x:K) (a:ℝ):Prop:=x=up a
namespace Sharp
lemma weaken (h:Sharp x a):HasSt x a:=by
  rw [h]
  exact HasSt.of_up a
lemma std_atom (a:ℝ):Sharp (std a) a:=rfl
lemma residue_atom (g:Scale) (a:ℝ):Sharp (g.ofReal a) a:=rfl
variable (K) in
lemma atom (a:ℝ):Sharp (up a:K) a:=rfl
variable (K) in
lemma zero (_:True):Sharp (0:K) (0):=by
  rw [Sharp,EmbedStd.zero]
variable (K) in
lemma one (_:True):Sharp (1:K) (1):=by
  rw [Sharp,EmbedStd.one]
variable (K) in
lemma ofNat (n:ℕ) [n.AtLeastTwo] (_:True):Sharp (ofNat(n):K) (ofNat(n)):=by
  rw [Sharp,EmbedStd.ofNat]
variable (K) in
lemma natCast (n:ℕ):Sharp (↑n:K) (↑n):=by
  rw [Sharp,EmbedStd.natCast]
variable (K) in
lemma intCast (n:ℤ):Sharp (↑n:K) (↑n):=by
  rw [Sharp,EmbedStd.intCast]
variable (K) in
lemma ratCast (n:ℚ):Sharp (↑n:K) (↑n):=by
  rw [Sharp,EmbedStd.ratCast]
lemma neg (h:Sharp x a):Sharp (-x) (-a):=by
  rw [Sharp,EmbedStd.neg,h]
lemma inv (h:Sharp x a):Sharp (x⁻¹) (a⁻¹):=by
  rw [Sharp,EmbedStd.inv,h]
lemma abs (h:Sharp x a):Sharp (|x|) (|a|):=by
  rw [Sharp,EmbedStd.abs,h]
lemma add (h:Sharp x a) (k:Sharp y b):Sharp (x+y) (a+b):=by
  rw [Sharp,EmbedStd.add,h,k]
lemma mul (h:Sharp x a) (k:Sharp y b):Sharp (x*y) (a*b):=by
  rw [Sharp,EmbedStd.mul,h,k]
lemma sub (h:Sharp x a) (k:Sharp y b):Sharp (x-y) (a-b):=by
  rw [Sharp,EmbedStd.sub,h,k]
lemma div (h:Sharp x a) (k:Sharp y b):Sharp (x/y) (a/b):=by
  rw [Sharp,EmbedStd.div,h,k]
lemma pow (h:Sharp x a) (n:ℕ):Sharp (x^n) (a^n):=by
  rw [Sharp,EmbedStd.pow,h]
lemma min (h:Sharp x a) (k:Sharp y b):Sharp (min x y) (min a b):=by
  rw [Sharp,EmbedStd.min,h,k]
lemma max (h:Sharp x a) (k:Sharp y b):Sharp (max x y) (max a b):=by
  rw [Sharp,EmbedStd.max,h,k]
lemma eq (h:Sharp x a) (k:Sharp y b):a=b↔x=y:=by rw [h,k,EmbedStd.eq]
lemma le (h:Sharp x a) (k:Sharp y b):a≤b↔x≤y:=by rw [h,k,EmbedStd.le]
lemma lt (h:Sharp x a) (k:Sharp y b):a<b↔x<y:=by rw [h,k,EmbedStd.lt]
end Sharp
lemma div (h:HasSt x a) (k:Sharp y b):HasSt (x/y) (a/b):=by
  simp_rw [div_eq_mul_inv]
  exact h.mul k.inv.weaken
lemma imp {p p' q q':Prop} (h:p↔p') (k:q↔q'):(p→q)↔(p'→q') :=
  imp_congr h k
end ShadowPart
end OAI.NumberTheory.RankCircuits.NSA
end
end
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.EC.Geo
variable (E:Geo) (w:World)
def polarN (P):=(E.quad w).diff P
lemma polarN_def (P Q) :
    E.polarN w P Q=E.logN w (P+Q) - E.logN w P - E.logN w Q:=rfl
lemma polarN_swap (P Q):E.polarN w P Q=E.polarN w Q P:=(E.quad w).symm P Q
def weight (d:ℤ) (z x:Z):=Real.exp (d*E.logN w (pr x)+E.polarN w (pr x) (pr z))
lemma weight_pos (d z x):0<E.weight w d z x:=Real.exp_pos _
lemma weight_add (d e z t x) :
    E.weight w (d+e) (z+t) x=E.weight w d z x*E.weight w e t x:=by
  simp only [weight,Int.cast_add,map_add,←Real.exp_add];congr 1;ring
lemma weight_zero (d x):E.weight w d 0 x=Real.exp (d*E.logN w (pr x)):=by simp [weight]
@[simp] lemma weight_zero_zero (x):E.weight w 0 0 x=1:=by simp [weight_zero]
lemma weight_relabel {z t} (h:pr z=pr t) (d x) :
    E.weight w d z x=E.weight w d t x:=by rw [weight,weight,h]
lemma weight_pull (m:ℤ) (d z x) :
    E.weight w d z (m•x)=E.weight w (m^2*d) (m•z) x:=by
  simp only [weight,map_zsmul,(E.quad w).zsmul]
  rw [polarN_swap,map_zsmul,polarN_swap];push_cast;ring_nf
lemma cost_psi (z x) :
    w.v (E.T.psi z x)/E.weight w 1 z x =
    Real.exp (E.logN w (pr z))*E.delta w (pr x+pr z):=by
  rw [E.v_psi,weight,polarN_def,Int.cast_one];rw [mul_div_assoc,←Real.exp_sub,mul_comm];congr 2;ring
lemma weight_prod_psi {n} (a:Fin n→Z) (x) :
    E.weight w n (∑ i,a i) x = ∏ i,E.weight w 1 (a i) x:=by
  simp [weight,map_sum, ←Real.exp_sum,Finset.sum_add_distrib]
lemma cost_factor {d z f} (hf:E.T.Sec d z f) (ne:f≠0) :
    ∃ (n:ℕ) (P:Fin n→Pt) (c:ℝ),d=n∧0<c ∧
      ∀ x,w.v (f x)/E.weight w d z x=c * ∏ i,E.delta w (pr x - P i):=by
  obtain ⟨n,a,l,c,rfl,h,rfl,hc,e⟩:=hf.factor ne
  refine ⟨n,fun i ↦ -pr (a i),w.v c * ∏ i,Real.exp (E.logN w (pr (a i))),rfl,
    mul_pos (w.v.pos hc) (Finset.prod_pos fun _ _↦Real.exp_pos _),fun x ↦ ?_⟩
  rw [E.weight_relabel w (show pr (l + ∑ i,a i)=pr (∑ i,a i) by rw [map_add,h,zero_add]),
    weight_prod_psi,e,map_mul,map_mul,map_pow,World.v_phase,one_pow,mul_one,map_prod,
    mul_div_assoc,←Finset.prod_div_distrib]
  simp only [cost_psi,Finset.prod_mul_distrib,sub_neg_eq_add,mul_assoc]
end OAI.NumberTheory.RankCircuits.EC.Geo
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.EC.Geo
variable (E:Geo) (w:World)
section
variable {ι:Type*} [Fintype ι] {L:ℝ}
lemma avoidance (X:ι→Pt) (hL:1≤L)
    (sep:∀ i j,i≠j→1≤E.rho w (X i - X j)*L)
    {κ:Type*} [Fintype κ] (P:κ→Pt) (n:Fintype.card κ<Fintype.card ι) :
    ∃ i, ∀ k,1≤E.delta w (X i - P k)*(E.slack w^2*L):=by
  by_contra! h
  choose k hk using h
  obtain ⟨i,j,ne,eq⟩:=Fintype.exists_ne_map_eq_of_card_lt k n
  have hi:=hk i;rw [eq] at hi
  have s:=sep i j ne
  rw [show X i - X j=(X i - P (k j)) - (X j - P (k j)) by abel] at s
  have hs:=zero_le_one.trans (E.one_le_slack w)
  have hl:=zero_le_one.trans hL
  have t:=(E.rho_sub_rules w (X i-P (k j)) (X j-P (k j))).1
  have b (Y) (u:E.delta w Y*(E.slack w^2*L)<1) :
      E.rho w Y*(E.slack w*L)<1:=by
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right (E.delta_compare w Y).2 (mul_nonneg hs hl))
    convert u using 1
    ring
  refine s.not_gt (lt_of_le_of_lt (mul_le_mul_of_nonneg_right
    (t.trans (mul_le_mul_of_nonneg_right (E.slack_basic w).2
      ((E.rho_nonneg ..).trans (le_max_left _ _)))) hl) ?_)
  rw [mul_comm (E.slack w),mul_assoc,max_mul_of_nonneg _ _ (mul_nonneg hs hl)]
  exact max_lt (b _ hi) (b _ (hk j))
variable {d:ℤ} {z:Z} {f:Z→ℂ}
end
variable {d:ℤ} {z:Z} {f:Z→ℂ}
lemma grid_sep [Mist.Ultra w.v] {n:ℕ} (hn:w.v (n:ℂ)=1)
    (i j:Grid n) (ne:i≠j) :
    E.rho w ((i:Pt) - j)=1 :=
  E.rho_grid_unit w hn ((grid n).sub_mem i.property j.property)
    (sub_ne_zero.mpr (mt Subtype.ext ne))
lemma packing (n:ℕ) :
    ∃ k:ℕ,n<k^2 ∧ ∀ i j:Grid k,i≠j →
      1≤E.rho w ((i:Pt)-j)*w.loss (n+1):=by
  cases w with
  | inf g =>
    refine ⟨n+1,by nlinarith,fun i j ne ↦ ?_⟩
    rw [World.loss_inf,mul_comm,←Nat.cast_add_one]
    exact E.rho_grid _ (Nat.succ_pos _) ((grid _).sub_mem i.property j.property)
      (sub_ne_zero.mpr (mt Subtype.ext ne))
  | @fin p e =>
    obtain ⟨q,l,qpr⟩:=Nat.exists_infinite_primes (max (n+1) (p.val+1))
    have unit:=(World.v_nat_unit e q).mpr
      (mt (Nat.prime_dvd_prime_iff_eq p.prop qpr).mp (by omega))
    refine ⟨q,lt_of_lt_of_le (show n<q by omega) (by nlinarith),fun i j ne ↦ ?_⟩
    rw [E.grid_sep _ unit i j ne];simp
lemma avoid_points {ι:Type*} [Fintype ι] (P:ι→Pt) :
    ∃ Q, ∀ i,1≤E.delta w (Q-P i)*(E.slack w^2*w.loss (Fintype.card ι+1)):=by
  obtain ⟨k,l,h⟩:=E.packing w (Fintype.card ι)
  have:NeZero k:=⟨by rintro rfl;simp at l⟩
  obtain ⟨i,b⟩:=E.avoidance w _ (by cases w <;> simp) h P (by rw [Grid.card];exact l)
  exact ⟨_,b⟩
section
variable [Mist.Ultra w.v] (good:E.slack w=1)
include good
end
structure Flat (d:ℤ) (z:Z) (f:Z→ℂ):Prop where
  sec:E.T.Sec d z f
  bound:∀ x,w.v (f x)/E.weight w d z x≤1
def Fills {ι:Type*} (X:ι→Z) (d:ℤ) (z:Z):Prop :=
  ∃ f,E.Flat w d z f ∧ ∀ i,w.v (f (X i))/E.weight w d z (X i)=1
end OAI.NumberTheory.RankCircuits.EC.Geo
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.EC
open Filter Topology
lemma World.exists_between (w:World) {a b:ℝ} (ha:0<a) (h:a<b) :
    ∃ z,a<w.v z∧w.v z<b:=by
  obtain ⟨c,u⟩:∃ c,1<w.v c:=by
    cases w with
    | inf g=>exact ⟨2,by rw [World.inf_num];norm_num⟩
    | @fin p e=>exact ⟨(p.val:ℂ)⁻¹,by rw [map_inv₀,World.v_p,inv_inv];exact_mod_cast p.prop.one_lt⟩
  obtain ⟨n,hn⟩:=pow_unbounded_of_one_lt (w.v c) (one_lt_div ha |>.mpr h)
  have n0:0<n:=Nat.pos_of_ne_zero (by rintro rfl;rw [pow_zero] at hn;exact u.not_gt hn)
  rw [div_pow,lt_div_iff₀ (pow_pos ha _)] at hn
  obtain ⟨m,l,r⟩:=exists_mem_Ico_zpow (pow_pos ha n) u
  obtain ⟨z,hz⟩:=IsAlgClosed.exists_pow_nat_eq (c^(m+1)) n0
  refine ⟨z,?_⟩
  rw [←pow_lt_pow_iff_left₀ ha.le (w.v.nonneg _) n0.ne',
    ←pow_lt_pow_iff_left₀ (w.v.nonneg _) (ha.trans h).le n0.ne',←map_pow,hz,map_zpow₀]
  refine ⟨r,?_⟩
  rw [zpow_add_one₀ (zero_lt_one.trans u).ne']
  exact (mul_le_mul_of_nonneg_right l (w.v.nonneg _)).trans_lt (by rwa [mul_comm])
lemma Model.exists_between (E:Model) (w:World) [Mist.Ultra w.v]
    {a b:ℝ} (hb:0<b) (hb1:b≤1) (h:a<b) :
    ∃ P,a<E.rho w P∧E.rho w P<b:=by
  obtain ⟨z,l,r⟩:=w.exists_between (a:=max a (b/2)) (b:=b)
    (by exact lt_max_of_lt_right (by positivity)) (by exact max_lt h (by linarith))
  obtain ⟨P,np,x⟩:=E.T.x_surj (z⁻¹^2)
  have m:=E.rho_x w np
  rw [x] at m
  exact ⟨P,by
      have hz:0<w.v z:=(lt_max_of_lt_right (by positivity:0<b/2)).trans l
      have hu:1≤(w.v z)⁻¹:=one_le_inv₀ hz |>.mpr (r.le.trans hb1)
      rw [map_pow,map_inv₀,max_eq_right (one_le_pow₀ hu),inv_pow,←div_eq_mul_inv,
        div_eq_one_iff_eq (pow_pos hz 2).ne'] at m
      have hq:E.rho w P=w.v z:=by nlinarith [E.rho_nonneg w P]
      rw [hq];exact ⟨(le_max_left _ _).trans_lt l,r⟩⟩
namespace Geo
variable (E:Geo) (w:World)
def rim (r:ℝ):Filter Z:=comap (fun x↦E.rho w (pr x)) (𝓝[<] r)
variable [Mist.Ultra w.v] {r:ℝ}
lemma rim_neBot (hr:0<r) (hr1:r≤1):(E.rim w r).NeBot:=by
  apply comap_neBot_iff.mpr
  intro s hs
  obtain ⟨a,l,h⟩:=mem_nhdsLT_iff_exists_Ioo_subset.mp hs
  obtain ⟨P,b⟩:=E.exists_between w hr hr1 l
  exact ⟨P.up,h (by simpa only [pr_up,Set.mem_Ioo] using b)⟩
variable {d:ℤ} {z:Z} {f:Z→ℂ}
end Geo
namespace Geo
variable (E:Geo) (w:World) [Mist.Ultra w.v]
  (good:E.slack w=1) {r:ℝ} (hr:0<r) (hr1:r≤1)
  {d:ℤ} {z:Z} {f:Z→ℂ}
include good hr hr1
end Geo
end OAI.NumberTheory.RankCircuits.EC
end
section
namespace OAI.NumberTheory.RankCircuits.Tropic.X
section
namespace NF
open Cash.Proof
variable (k:Kit)
local instance setup:Setup k.K where
  toField:=k.field
  toLinearOrder:=k.order
  h:=k.strict
lemma one:(1:k.K)=leaf ⟨1,0,0⟩ eps:=by simp [leaf,val,eps]
lemma atom (x:k.K):x=leaf ⟨1,0,0⟩ (pre x 1 eps):=by simp [leaf,val,pre,eps]
lemma add (x y z a b c:k.K)
    (eq:x+y=z) (hx:x=a) (hy:y=b) (h:AddOK a b c):z=c:=by
  rw [← eq,hx,hy];exact h
lemma sub (x y z a b c:k.K)
    (eq:z+y=x) (hx:x=a) (hy:y=b) (h:AddOK c b a):z=c:=by
  apply add_right_cancel (b:=y)
  rw [eq,hx,hy];exact Eq.symm h
lemma mul (x y z a b c:k.K)
    (eq:x*y=z) (hx:x=a) (hy:y=b) (h:MulOK a b c):z=c:=by
  rw [← eq,hx,hy];exact h
lemma scale (x y a b:k.K) (n m i j:Nat)
    (check:((n+1)*(i+1) == m*(j+1))=true)
    (eq:(n+1)•y=m•x) (hx:x=a)
    (h:MulOK (leaf ⟨i+1,0,j⟩ eps) a b):y=b:=by
  have c:=congrArg (fun z:Nat=>(z:k.K)) (eq_of_beq check)
  simp only [nsmul_eq_mul,Nat.cast_add,Nat.cast_one,hx] at eq
  push_cast at c
  simp [MulOK,leaf,val,eps] at h
  rw [← h]
  apply mul_left_cancel₀ (show (n:k.K)+1≠0 from (add_pos_of_nonneg_of_pos
      (Nat.cast_nonneg _) one_pos).ne')
  rw [eq,← mul_assoc,← mul_div_assoc,c,mul_div_cancel_right₀]
  exact (add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) one_pos).ne'
lemma scaleZero (x y:k.K) (n:Nat)
    (eq:(n+1)•y=(0:Nat)•x):y=0:=by
  simp only [nsmul_eq_mul,Nat.cast_zero,zero_mul] at eq
  exact (mul_eq_zero.mp eq).resolve_left (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n))
lemma powFirst (x:k.K):x^(1:Nat)=x:=pow_one _
lemma powDouble (x:k.K) (n:Nat) (u v:k.K)
    (e:x^n=u) (h:MulOK u u v):x^(n+n)=v:=by
  rw [pow_add,e];exact h
lemma powStep (x:k.K) (n:Nat) (u v:k.K)
    (e:x^n=u) (h:MulOK u x v):x^(n+1)=v:=by
  rw [pow_succ,e];exact h
lemma powEnd (x y:k.K) (n:Nat) (a b:k.K)
    (h:x^n=y) (hx:x=a) (p:a^n=b):y=b:=by rw [← h,hx,p]
end NF
end
end OAI.NumberTheory.RankCircuits.Tropic.X
end
section
namespace OAI.NumberTheory.RankCircuits.Tropic.X
section
namespace Map
universe u v
variable (k:Kit.{u}) (X:Type v) (e:Cash.Embedding X k.K)
abbrev le:X→X→Prop:=letI:=e.order;(· ≤ ·)
abbrev lt:X→X→Prop:=letI:=e.order;(· < ·)
abbrev ge:X→X→Prop:=letI:=e.order;(· ≥ ·)
abbrev gt:X→X→Prop:=letI:=e.order;(· > ·)
variable (x y:X)
lemma eq:(x=y)↔e.send x - e.send y=0 :=
  letI:=e.order
  (sub_eq_zero.trans e.mono.injective.eq_iff).symm
lemma weak:le k X e x y↔e.send x - e.send y≤0 :=
  letI:=e.order
  (sub_nonpos.trans e.mono.le_iff_le).symm
lemma strict:lt k X e y x ↔ ¬ e.send x - e.send y≤0 :=
  letI:=e.order
  not_le.symm.trans (not_congr (weak k X e x y))
lemma gap (hd:e.discrete=true):Gap k (e.send x - e.send y):=by
  let:=e.order
  constructor
  · intro h
    exact le_sub_iff_add_le'.mpr (e.gap hd y x (e.mono.lt_iff_lt.mp (sub_pos.mp h)))
  · intro h
    rw [le_neg,neg_sub]
    exact le_sub_iff_add_le'.mpr (e.gap hd x y (e.mono.lt_iff_lt.mp (sub_neg.mp h)))
end Map
end
end OAI.NumberTheory.RankCircuits.Tropic.X
end
