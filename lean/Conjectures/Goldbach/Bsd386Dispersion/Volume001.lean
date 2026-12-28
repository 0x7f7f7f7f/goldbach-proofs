import Conjectures.Goldbach.Bsd386Dispersion.Volume000
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Data.Fintype.Prod
import Mathlib.Basic.Finite.Sigma
import Mathlib.Basic.Finite.Sum
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Topology.Order.WithTop
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Gamma.Deligne
import Mathlib.Analysis.Calculus.LogDeriv
/- Adapted openai/math@0364b3e06d1c3b91010358658966a9ae79491f15 BSD, Apache-2.0.
Revised proofs, terms, names and dependencies. Source and licence in Bsd386Dispersion.
-/
noncomputable section
namespace CurveBSD.BSD.Flat
section
open BSD.H
variable {P Q K L M:Type}
structure Box (P:Type) where
 I:Type
 [finite:Finite I]
 fmt:Format P I
noncomputable instance projection721L44p1:BsdAux.TypeOf (@Box.finite) := @Box.finite
structure Ten (P K:Type) extends Box P where
 val:I → K
def full (P:Type) [Finite P]:Finset P:=(Set.finite_univ:(Set.univ:Set P).Finite).toFinset
@[simp] theorem mem_full [Finite P] (p:P):p∈full P:=by simp [full]
lemma full_eq_univ [Fintype P]:full P=Finset.univ:=by ext; simp
lemma full_nonempty (P:Type) [Finite P] [Nonempty P]:(full P).Nonempty:=
 ⟨Classical.ofNonempty,mem_full _⟩
namespace Box
abbrev of {I:Type} [Finite I] (f:Format P I):Box P:=⟨I,f⟩
abbrev tensor (b:Box P) (u:b.I → K):Ten P K:=⟨b,u⟩
abbrev On (b:Box P) (s:Finset P):Prop:=b.fmt.On (s:Set P)
def support (b:Box P):Finset P:=b.fmt.finite_support.toFinset
lemma on_iff (b:Box P) {s:Finset P}:b.On s ↔ b.support⊆s:=by
 simp [On,Format.on_iff,support,← Finset.coe_subset]
lemma on_support (b:Box P):b.On b.support:=b.on_iff.mpr le_rfl
lemma On.mono {b:Box P} {s r:Finset P} (h:b.On s) (e:s⊆r):b.On r:=
 Format.On.mono h e
@[simp] theorem on_full [Finite P] (b:Box P):b.On (full P):=
 b.on_iff.mpr (fun _ _ => mem_full _)
abbrev push (b:Box P) (f:P → Q):Box Q:=
 ⟨b.I,b.fmt.map f⟩
abbrev unit (P:Type):Box P:=⟨Unit,Format.tiny P Unit⟩
@[simp] theorem unit_on (s:Finset P):(unit P).On s:=fun _ _ _ _ => trivial
abbrev prod (b c:Box P):Box P:=⟨_,b.fmt.prod c.fmt⟩
instance:Mul (Box P):=⟨prod⟩
lemma On.prod {b c:Box P} {s} (hb:b.On s) (hc:c.On s):(b.prod c).On s:=
 Format.On.prod hb hc
abbrev pi [Finite L] (b:L → Box P):Box P:=
 ⟨_,Format.pi fun l => (b l).fmt⟩
instance:Pow (Box P) ℕ:=⟨fun b n => pi (fun _:Fin n => b)⟩
lemma pi_on [Finite L] {b:L → Box P} {s} (h : ∀ l,(b l).On s):(pi b).On s:=
 Format.pi_on h
lemma On.pow {b:Box P} {s} (h:b.On s) (n:ℕ):(b^n).On s:=
 pi_on fun (_:Fin n) => h
abbrev leg (p:P) (I:Type) [Finite I]:Box P:=of (Format.leg p I)
abbrev legs [Finite L] (x:L → P) (ι:L → Type)
  [∀ l,Finite (ι l)]:Box P:=of (Format.legs (ι:=ι) x)
end Box
namespace Ten
abbrev of {I:Type} [Finite I] (f:Format P I) (u:I → K):Ten P K:=
 (Box.of f).tensor u
def NZ [Zero K] (t:Ten P K):Prop:=t.val≠0
lemma nz_iff [Zero K] (t:Ten P K):t.NZ ↔ ∃ i,t.val i≠0:=by
 simp [NZ,funext_iff]
abbrev push (t:Ten P K) (f:P → Q):Ten Q K:=
 ⟨t.toBox.push f,t.val⟩
@[simp] theorem push_val (t:Ten P K) (f:P → Q) (i):
  (t.push f).val i=t.val i:=rfl
@[simp] theorem push_nz [Zero K] (t:Ten P K) (f:P → Q):
  (t.push f).NZ ↔ t.NZ:=Iff.rfl
abbrev mapCoeff (t:Ten P K) (f:K → L):Ten P L:=
 ⟨t.toBox,fun i => f (t.val i)⟩
@[simp] theorem mapCoeff_val (t:Ten P K) (f:K → L) (i):
  (t.mapCoeff f).val i=f (t.val i):=rfl
instance [Mul K]:SMul K (Ten P K):=
 ⟨fun r t => t.mapCoeff (r * ·)⟩
@[simp] theorem smul_val [Mul K] (r:K) (t:Ten P K) (i):
  (r•t).val i=r*t.val i:=rfl
abbrev scalar (x:K):Ten P K:=
 (Box.unit P).tensor (fun _ => x)
@[simp] theorem scalar_val (x:K) (i):(scalar (P:=P) x).val i=x:=rfl
instance [Zero K]:Zero (Ten P K):=⟨scalar 0⟩
instance [One K]:One (Ten P K):=⟨scalar 1⟩
@[simp] theorem scalar_nz [Zero K] (x:K):
  (scalar (P:=P) x).NZ ↔ x≠0:=(nz_iff _).trans ⟨Exists.choose_spec,fun h => ⟨(),h⟩⟩
@[simp] theorem not_zero_nz [Zero K] : ¬(0:Ten P K).NZ:=fun h => h rfl
@[simp] theorem one_nz [MulZeroOneClass K] [Nontrivial K]:
  (1:Ten P K).NZ:=(scalar_nz _).mpr one_ne_zero
abbrev prod [Mul K] (t u:Ten P K):Ten P K:=
 ⟨t.toBox.prod u.toBox,fun i => t.val i.1*u.val i.2⟩
instance [Mul K]:Mul (Ten P K):=⟨prod⟩
@[simp] theorem mul_val [Mul K] (t u:Ten P K) (i):
  (t*u).val i=t.val i.1*u.val i.2:=rfl
abbrev pi [CommMonoid K] [Finite L] (t:L → Ten P K):Ten P K:=
 ⟨Box.pi (fun l => (t l).toBox),fun i => ∏ᶠ l,(t l).val (i l)⟩
@[simp] theorem pi_val [CommMonoid K] [Finite L] (t:L → Ten P K) (i):
  (pi t).val i = ∏ᶠ l,(t l).val (i l):=rfl
instance [CommMonoid K]:Pow (Ten P K) ℕ:=⟨fun t n => pi (fun _:Fin n => t)⟩
@[simp] theorem pow_val [CommMonoid K] (t:Ten P K) (n:ℕ) (i):
  (t^n).val i = ∏ l,t.val (i l):=
 finprod_eq_prod_of_fintype _
section
variable [CommMonoidWithZero K] [NoZeroDivisors K]
@[simp] theorem mul_nz (t u:Ten P K):(t*u).NZ ↔ t.NZ∧u.NZ:=by
 simp only [nz_iff,mul_val,mul_ne_zero_iff]
 exact ⟨fun ⟨i,a,b⟩ => ⟨⟨_,a⟩,⟨_,b⟩⟩,fun ⟨⟨i,a⟩,⟨j,b⟩⟩ => ⟨(i,j),a,b⟩⟩
lemma NZ.mul {t u:Ten P K} (ht:t.NZ) (hu:u.NZ):(t*u).NZ:=
 (mul_nz ..).mpr ⟨ht,hu⟩
variable [Nontrivial K]
@[simp] theorem pi_nz [Finite L] (t:L → Ten P K):(pi t).NZ ↔ ∀ l,(t l).NZ:=by
 let:=Fintype.ofFinite L
 simp only [nz_iff,pi_val,finprod_eq_prod_of_fintype,Finset.prod_ne_zero_iff,
  Finset.mem_univ,true_implies]
 exact ⟨fun ⟨_,h⟩ l => ⟨_,h l⟩,fun h => ⟨fun l => (h l).choose,fun l => (h l).choose_spec⟩⟩
@[simp] theorem pow_nz (t:Ten P K) (n:ℕ):
  (t^n).NZ ↔ n≠0 → t.NZ:=
 (pi_nz (fun _:Fin n => t)).trans ⟨fun h e => h ⟨0,Nat.pos_of_ne_zero e⟩,by
  rintro h ⟨i,hi⟩; exact h (by omega)⟩
lemma NZ.pow {t:Ten P K} (ht:t.NZ) (n:ℕ):(t^n).NZ:=
 (pow_nz ..).mpr fun _ => ht
end
end Ten
structure Ker (b c:Box P) (K:Type) [CommMonoid K] where
 val:b.I → c.I → K
 sep:(b.fmt.prod c.fmt).Sep (fun z => val z.1 z.2)
lemma Ker.ext {b c:Box P} {K:Type} [CommMonoid K] {a₁ a₂:Ker b c K}
  (h1:a₁.val=a₂.val):a₁=a₂:=by
 cases a₁
 cases a₂
 simp only [Ker.mk.injEq]
 exact h1
def Ker.act {b c:Box P} [CommSemiring K] (k:Ker b c K) (u:b.I → K):
  c.I → K:=fun j => ∑ᶠ i,u i*k.val i j
def Ten.Res [CommSemiring K] (t u:Ten P K):Prop:=
 ∃ k:Ker u.toBox t.toBox K,k.act u.val=t.val
instance [CommSemiring K]:LE (Ten P K):=⟨Ten.Res⟩
open Classical in
abbrev Ten.diag (K:Type) [Zero K] [One K]
  (s:Finset P) (I:Type) [Finite I]:Ten P K:=
 (Box.legs ((↑):s → P) (fun _ => I)).tensor fun x =>
  if ∃ i,x=fun _ => i then (1:K) else 0
open Classical in
abbrev Ten.wire (K:Type) [Zero K] [One K]
  (p q:P) (I:Type) [Finite I]:Ten P K:=
 ((Box.leg p I).prod (Box.leg q I)).tensor fun x => if x.1=x.2 then 1 else 0
lemma Ten.wire_val [Zero K] [One K] (p q:P) (I:Type) [Finite I] [DecidableEq I] (x):
  (wire K p q I).val x=if x.1=x.2 then 1 else 0:=by
 unfold wire Box.tensor
 dsimp only
 split <;> simp_all
end
section
open BSD.H
variable {P Q K L M:Type}
namespace Box
structure Emb (b c:Box P) where
 toFun:b.I → c.I
 agrees_iff {p i j}:c.fmt.agrees p (toFun i) (toFun j) ↔ b.fmt.agrees p i j
variable {a b c d:Box P}
instance:CoeFun (Emb b c) (fun _ => b.I → c.I):=⟨Emb.toFun⟩
namespace Emb
variable (e:Emb b c)
@[simp] theorem rewrite734L45p1:BsdAux.TypeOf (@agrees_iff) := @agrees_iff
lemma ext {e f:Emb b c} (h : ∀ i,e i=f i):e=f:=by
 cases e; cases f; cases funext h; rfl
lemma morph:b.fmt.Morph c.fmt e:=fun _ _ _ => e.agrees_iff.mpr
lemma injective:Function.Injective e:=fun _ _ h =>
 b.fmt.sep fun _ => e.agrees_iff.mp (h ▸ c.fmt.refl ..)
include e in
lemma on {s} (hc:c.On s):b.On s:=fun _ hp _ _ => e.agrees_iff.mp (hc _ hp ..)
def id (b:Box P):Emb b b:=⟨fun i => i,Iff.rfl⟩
def trans (f:Emb c d):Emb b d:=
 ⟨fun i => f (e i),f.agrees_iff.trans e.agrees_iff⟩
def prod (f:Emb a d):Emb (b.prod a) (c.prod d):=
 ⟨fun z => (e z.1,f z.2),and_congr e.agrees_iff f.agrees_iff⟩
def pi [Finite L] {b c:L → Box P} (e : ∀ l,Emb (b l) (c l)):
  Emb (Box.pi b) (Box.pi c):=
 ⟨fun i l => e l (i l),forall_congr' fun l => (e l).agrees_iff⟩
def point (i:b.I):Emb (unit P) b:=
 ⟨fun _ => i,iff_of_true (b.fmt.refl ..) trivial⟩
def push (f:P → Q):Emb (b.push f) (c.push f):=
 ⟨e,forall_congr' fun _ => forall_congr' fun _ => e.agrees_iff⟩
variable [Zero K]
def extend (u:b.I → K):c.I → K:=Function.extend e u 0
@[simp] theorem extend_apply (u:b.I → K) (i):
  e.extend u (e i)=u i:=e.injective.extend_apply ..
lemma extend_of_not_mem (u:b.I → K) {j} (hj:j∉Set.range e):
  e.extend u j=0:=Function.extend_apply' _ _ _ hj
end Emb
structure Blocks (s:Finset P) (b:L → Box P) (c:Box P) where
 ne:s.Nonempty
 on:c.On s
 emb : ∀ l,Emb (b l) c
 disjoint {l l' i j p}:p∈s → c.fmt.agrees p (emb l i) (emb l' j) → l=l'
namespace Blocks
variable {s:Finset P} {b:L → Box P} (B:Blocks s b c)
include B in
lemma on_src (l):(b l).On s:=(B.emb l).on B.on
def index (x:Σ l,(b l).I):c.I:=B.emb x.1 x.2
lemma index_injective:Function.Injective B.index:=by
 obtain ⟨p,hp⟩:=B.ne
 rintro ⟨l,i⟩ ⟨m,j⟩ h
 change B.emb l i=B.emb m j at h
 have e:l=m:=B.disjoint (i:=i) (j:=j) hp (h ▸ c.fmt.refl p (B.emb m j))
 subst m
 rw [(B.emb l).injective h]
variable [Zero K]
def stack (u : ∀ l,(b l).I → K):c.I → K:=
 Function.extend B.index (fun x => u x.1 x.2) 0
@[simp] theorem stack_index (u : ∀ l,(b l).I → K) (x):
  B.stack u (B.index x)=u x.1 x.2:=B.index_injective.extend_apply ..
@[simp] theorem stack_apply (u : ∀ l,(b l).I → K) (l i):
  B.stack u (B.emb l i)=u l i:=B.stack_index u ⟨_,_⟩
lemma stack_of_not_mem (u : ∀ l,(b l).I → K) {j} (hj:j∉Set.range B.index):
  B.stack u j=0:=Function.extend_apply' _ _ _ hj
lemma eq_stack {u : ∀ l,(b l).I → K} {v:c.I → K}
  (h : ∀ l i,v (B.emb l i)=u l i) (h' : ∀ j∉Set.range B.index,v j=0):
  v=B.stack u:=by
 funext j
 by_cases hj:j∈Set.range B.index
 · obtain ⟨x,rfl⟩:=hj
   rw [stack_index]
   exact h ..
 · rw [h' j hj,B.stack_of_not_mem u hj]
@[simp] theorem stack_zero:B.stack (fun _ _ => (0:K))=0:=
 (B.eq_stack (fun _ _ => rfl) (fun _ _ => rfl)).symm
end Blocks
abbrev dsum [Finite L] (s:Finset P) (b:L → Box P):Box P:=
 legs ((↑):s → P) (fun p => Σ l,(b l).fmt.Class p)
def dsumIndex [Finite L] (s:Finset P) (b:L → Box P)
  (x:Σ l,(b l).I):(dsum s b).I:=
 fun p => ⟨x.1,(b x.1).fmt.coord p x.2⟩
def dsumBlocks [Finite L] {s:Finset P} (hs:s.Nonempty) (b:L → Box P)
  (h : ∀ l,(b l).On s):Blocks s b (dsum s b) where
 ne:=hs
 on:=Format.legs_on (fun p => p.property)
 emb l:={
  toFun i:=dsumIndex s b ⟨l,i⟩
  agrees_iff:=by
   intro p i j
   constructor
   · intro he
     by_cases hp:p∈s
     · have e:=sigma_mk_injective (he ⟨p,hp⟩ rfl)
       exact (b l).fmt.coord_eq.mp e
     · exact h l p hp ..
   · rintro he q rfl
     exact congrArg _ ((b l).fmt.coord_eq.mpr he)
 }
 disjoint:=by
  intro l l' i j p hp he
  exact congrArg Sigma.fst (he ⟨p,hp⟩ rfl)
end Box
namespace Ten
abbrev dsum [Zero K] [Finite L] (s:Finset P)
  (t:L → Ten P K):Ten P K:=
 (Box.dsum s (fun l => (t l).toBox)).tensor (
  Function.extend (Box.dsumIndex s (fun l => (t l).toBox))
   (fun x => (t x.1).val x.2) 0)
variable [Zero K]
lemma dsum_val [Finite L] {s:Finset P} (hs:s.Nonempty)
  (t:L → Ten P K) (h : ∀ l,(t l).On s):
  (dsum s t).val =
   (Box.dsumBlocks hs _ h).stack (fun l => (t l).val):=rfl
def IsStack (s:Finset P) (t:L → Ten P K) (u:Ten P K):Prop:=
 ∃ B:Box.Blocks s (fun l => (t l).toBox) u.toBox,
  u.val=B.stack (fun l => (t l).val)
lemma isStack_dsum [Finite L] {s:Finset P} (hs:s.Nonempty)
  (t:L → Ten P K) (h : ∀ l,(t l).On s):IsStack s t (dsum s t):=
 ⟨_,dsum_val hs t h⟩
lemma IsStack.nz_iff {s:Finset P} {t:L → Ten P K} {u:Ten P K}
  (hu:IsStack s t u):u.NZ ↔ ∃ l,(t l).NZ:=by
 obtain ⟨B,h⟩:=hu
 simp only [Ten.nz_iff,h]
 constructor
 · rintro ⟨i,hi⟩
   obtain ⟨⟨l,j⟩,rfl⟩:i∈Set.range B.index:=by
    by_contra hn
    exact hi (B.stack_of_not_mem _ hn)
   rw [Box.Blocks.stack_index] at hi
   exact ⟨l,j,hi⟩
 · rintro ⟨l,i,h⟩
   exact ⟨B.emb l i,by simpa⟩
variable [Finite P]
instance:Add (Ten P K):=
 ⟨fun t u => dsum (full P) (fun i:Bool => cond i t u)⟩
lemma isStack_add [Nonempty P] (t u:Ten P K):
  IsStack (full P) (fun i:Bool => cond i t u) (t+u):=
 isStack_dsum (full_nonempty P) _ (fun _ => Box.on_full _)
@[simp] theorem add_nz [Nonempty P] (t u:Ten P K):
  (t+u).NZ ↔ t.NZ∨u.NZ:=by
 rw [(isStack_add t u).nz_iff]
 simp [or_comm]
end Ten
end
section
open BSD.H
variable {P Q K L M:Type}
structure Box.Iso (b c:Box P) extends b.I ≃ c.I where
 agrees_iff {p i j}:c.fmt.agrees p (toFun i) (toFun j) ↔ b.fmt.agrees p i j
instance {b c:Box P}:CoeFun (Box.Iso b c) (fun _ => b.I → c.I):=⟨fun e => e.toEquiv⟩
namespace Box.Iso
variable {a b c d:Box P}
def refl (b:Box P):Iso b b:=⟨Equiv.refl _,Iff.rfl⟩
def symm (e:Iso b c):Iso c b where
 toEquiv:=e.toEquiv.symm
 agrees_iff:=by
  intro p i j
  change b.fmt.agrees p (e.toEquiv.symm _) (e.toEquiv.symm _) ↔ _
  rw [← e.agrees_iff]
  simp
def trans (e:Iso b c) (f:Iso c d):Iso b d:=
 ⟨e.toEquiv.trans f.toEquiv,f.agrees_iff.trans e.agrees_iff⟩
@[simp] theorem symm_apply_apply (e:Iso b c) (i):e.symm (e i)=i:=
 e.left_inv i
@[simp] theorem apply_symm_apply (e:Iso b c) (j):e (e.symm j)=j:=
 e.right_inv j
@[simp] theorem trans_apply (e:Iso b c) (f:Iso c d) (i):
  e.trans f i=f (e i):=rfl
@[simp] theorem refl_apply (i:b.I):refl b i=i:=rfl
@[simp] theorem agrees_apply (e:Iso b c) (p i j):
  c.fmt.agrees p (e i) (e j) ↔ b.fmt.agrees p i j:=e.agrees_iff
lemma surjective (e:Iso b c):Function.Surjective e:=e.toEquiv.surjective
def toEmb (e:Iso b c):Emb b c:=⟨e,e.agrees_iff⟩
@[simp] theorem toEmb_apply (e:Iso b c) (i):e.toEmb i=e i:=rfl
lemma on_iff (e:Iso b c) (s):b.On s ↔ c.On s:=
 ⟨fun h => e.symm.toEmb.on h,fun h => e.toEmb.on h⟩
def prod (e:Iso a b) (f:Iso c d):Iso (a.prod c) (b.prod d):=
 ⟨.prodCongr e.toEquiv f.toEquiv,and_congr e.agrees_iff f.agrees_iff⟩
def pi [Finite L] {b c:L → Box P} (e : ∀ l,Iso (b l) (c l)):
  Iso (Box.pi b) (Box.pi c):=
 ⟨.piCongrRight (fun l => (e l).toEquiv),
  forall_congr' fun l => (e l).agrees_iff⟩
def prodAssoc (a b c:Box P):
  Iso ((a.prod b).prod c) (a.prod (b.prod c)):=
 ⟨.prodAssoc .., and_assoc.symm⟩
def prodComm (a b:Box P):Iso (a.prod b) (b.prod a):=
 ⟨.prodComm .., and_comm⟩
def prodUnit (a:Box P):Iso (a.prod (unit P)) a:=
 ⟨.prodPUnit .., ⟨fun h => ⟨h,trivial⟩,And.left⟩⟩
def push (e:Iso b c) (f:P → Q):Iso (b.push f) (c.push f):=
 ⟨e.toEquiv,forall_congr' fun _ => forall_congr' fun _ => e.agrees_iff⟩
variable [Finite L] [Finite M]
def piReindex (b:L → Box P) (e:M ≃ L):
  Iso (Box.pi b) (Box.pi fun m => b (e m)):=
 ⟨Equiv.piCongrLeft' (fun l => (b l).I) e.symm,
  fun {p i j} =>
   (e.surjective.forall (p:=fun l => (b l).fmt.agrees p (i l) (j l))).symm⟩
def piSum (b:L⊕M → Box P):
  Iso (Box.pi b)
   ((Box.pi fun l => b (.inl l)).prod (Box.pi fun m => b (.inr m))):=
 ⟨.sumPiEquivProdPi (fun x => (b x).I),fun {p i j} =>
  (Sum.forall (p:=fun x => (b x).fmt.agrees p (i x) (j x))).symm⟩
def piOption (b:Option L → Box P):
  Iso (Box.pi b) ((b none).prod (Box.pi fun l => b (some l))):=
 ⟨.piOptionEquivProd,fun {p i j} =>
  (Option.forall (p:=fun x => (b x).fmt.agrees p (i x) (j x))).symm⟩
def piSigma {A:L → Type} [∀ l,Finite (A l)] (b:(Σ l,A l) → Box P):
  Iso (Box.pi b) (Box.pi fun l => Box.pi fun a => b ⟨l,a⟩):=
 ⟨.piCurry (fun l a => (b ⟨l,a⟩).I),fun {p i j} =>
  (Sigma.forall (p:=fun x => (b x).fmt.agrees p (i x) (j x))).symm⟩
def piProd (b c:L → Box P):
  Iso (Box.pi fun l => (b l).prod (c l)) ((Box.pi b).prod (Box.pi c)):=
 ⟨.arrowProdEquivProdArrow .., forall_and.symm⟩
def piEmpty [IsEmpty L] (b:L → Box P):Iso (Box.pi b) (unit P):=
 ⟨Equiv.ofUnique (α := ∀ l,(b l).I) (β:=Unit),
  iff_of_true trivial (fun l => isEmptyElim l)⟩
def piUnique [Unique L] (b:L → Box P):Iso (Box.pi b) (b default):=
 ⟨.piUnique .., ⟨fun h l => by cases Subsingleton.elim default l; exact h,
  fun h => h default⟩⟩
end Box.Iso
namespace Ten
structure Iso (t u:Ten P K) extends Box.Iso t.toBox u.toBox where
 val_eq (i):u.val (toEquiv i)=t.val i
variable {t u v w:Ten P K}
instance:CoeFun (Iso t u) (fun _ => t.I → u.I):=⟨fun e => e.toEquiv⟩
namespace Iso
@[simp] theorem rewrite735L142p1:BsdAux.TypeOf (@val_eq) := @val_eq
def refl (t:Ten P K):Iso t t:=⟨.refl _,fun _ => rfl⟩
def symm (e:Iso t u):Iso u t:=
 ⟨e.toIso.symm,fun i => (e.val_eq _).symm.trans (congrArg _ (e.right_inv i))⟩
def trans (e:Iso t u) (f:Iso u v):Iso t v:=
 ⟨e.toIso.trans f.toIso,fun i => (f.val_eq _).trans (e.val_eq i)⟩
def push (e:Iso t u) (f:P → Q):Iso (t.push f) (u.push f):=
 ⟨e.toIso.push f,e.val_eq⟩
def mapCoeff (e:Iso t u) (f:K → L):Iso (t.mapCoeff f) (u.mapCoeff f):=
 ⟨e.toIso,fun i => congrArg _ (e.val_eq i)⟩
variable [CommMonoid K]
def mul (e:Iso t u) (f:Iso v w):Iso (t*v) (u*w):=
 ⟨e.toIso.prod f.toIso,fun i => congrArg₂ _ (e.val_eq i.1) (f.val_eq i.2)⟩
def mulComm (t u:Ten P K):Iso (t*u) (u*t):=
 ⟨.prodComm .., fun _ => mul_comm ..⟩
def mulAssoc (t u v:Ten P K):Iso (t*u*v) (t*(u*v)):=
 ⟨.prodAssoc .., fun _ => (mul_assoc ..).symm⟩
def mulOne (t:Ten P K):Iso (t*1) t:=
 ⟨.prodUnit .., fun _ => (mul_one ..).symm⟩
def oneMul (t:Ten P K):Iso (1*t) t:=(mulComm ..).trans (mulOne t)
def scalarMul (x:K) (t:Ten P K):Iso (scalar x*t) (x•t):=
 ⟨(oneMul t).toIso,fun _ => rfl⟩
variable [Finite L] [Finite M]
def pi {t u:L → Ten P K} (e : ∀ l,Iso (t l) (u l)):
  Iso (Ten.pi t) (Ten.pi u):=
 ⟨.pi (fun l => (e l).toIso),fun i => finprod_congr (fun l => (e l).val_eq (i l))⟩
def pow (e:Iso t u) (n:ℕ):Iso (t^n) (u^n):=
 pi fun _:Fin n => e
def piReindex (t:L → Ten P K) (e:M ≃ L):
  Iso (Ten.pi t) (Ten.pi fun m => t (e m)):=
 ⟨.piReindex _ e,fun i => finprod_comp_equiv e (f:=fun l => (t l).val (i l))⟩
def piSum (t:L⊕M → Ten P K):
  Iso (Ten.pi t)
   (Ten.pi (fun l => t (.inl l))*Ten.pi fun m => t (.inr m)):=
 ⟨.piSum (fun l => (t l).toBox),fun i => by
  let:=Fintype.ofFinite L
  let:=Fintype.ofFinite M
  simp only [mul_val,pi_val,finprod_eq_prod_of_fintype]
  exact (Fintype.prod_sum_type (fun l => (t l).val (i l))).symm⟩
def piOption (t:Option L → Ten P K):
  Iso (Ten.pi t) (t none*Ten.pi fun l => t (some l)):=
 ⟨.piOption (fun l => (t l).toBox),fun i => by
  let:=Fintype.ofFinite L
  simp only [mul_val,pi_val,finprod_eq_prod_of_fintype]
  exact (Fintype.prod_option (fun l => (t l).val (i l))).symm⟩
def piSigma {A:L → Type} [∀ l,Finite (A l)] (t:(Σ l,A l) → Ten P K):
  Iso (Ten.pi t) (Ten.pi fun l => Ten.pi fun a => t ⟨l,a⟩):=
 ⟨.piSigma (fun l => (t l).toBox),fun i => by
  let:=Fintype.ofFinite L
  let : ∀ l,Fintype (A l):=fun _ => Fintype.ofFinite _
  simp only [pi_val,finprod_eq_prod_of_fintype]
  exact (Fintype.prod_sigma (fun l => (t l).val (i l))).symm⟩
def piMul (t u:L → Ten P K):
  Iso (Ten.pi fun l => t l*u l) (Ten.pi t*Ten.pi u):=
 ⟨.piProd _ _,fun _ => by
  let:=Fintype.ofFinite L
  simp only [mul_val,pi_val,finprod_eq_prod_of_fintype, ← Finset.prod_mul_distrib]
  rfl⟩
def piEmpty [IsEmpty L] (t:L → Ten P K):Iso (Ten.pi t) 1:=
 ⟨.piEmpty _,fun i => by
  change 1=(Ten.pi t).val i
  let:=Fintype.ofFinite L
  simp [finprod_eq_prod_of_fintype]⟩
def piUnique [Unique L] (t:L → Ten P K):Iso (Ten.pi t) (t default):=
 ⟨.piUnique (fun l => (t l).toBox),fun i => by
  let:=Fintype.ofFinite L
  change (t default).val (i default)=_
  simp [finprod_eq_prod_of_fintype]⟩
def powZero (t:Ten P K):Iso (t^(0:ℕ)) 1:=
 piEmpty fun _:Fin 0 => t
def powOne (t:Ten P K):Iso (t^(1:ℕ)) t:=
 piUnique fun _:Fin 1 => t
def powAdd (t:Ten P K) (m n:ℕ):Iso (t^(m+n)) (t^m*t^n):=
 (piReindex (fun _ => t) (@finSumFinEquiv m n)).trans (piSum _)
def powMul (t:Ten P K) (m n:ℕ):Iso (t^(m*n)) ((t^m)^n):=
 (piReindex (fun _ => t) ((Equiv.sigmaEquivProd (Fin n) (Fin m)).trans
  ((Equiv.prodComm ..).trans finProdFinEquiv))).trans (piSigma _)
def mulPow (t u:Ten P K) (n:ℕ):Iso ((t*u)^n) (t^n*u^n):=
 piMul (fun _:Fin n => t) (fun _ => u)
def powSucc (t:Ten P K) (n:ℕ):Iso (t^(n+1)) (t^n*t):=
 (powAdd t n 1).trans (mul (.refl _) (powOne t))
end Iso
section push
lemma of_fmt_eq {I:Type} [Finite I] {f g:Format P I} (e:f=g)
  (u:I → K):of f u=of g u:=by cases e; rfl
lemma push_congr (t:Ten P K) {f g:P → Q}
  (h : ∀ p∈t.support,f p=g p):t.push f=t.push g:=by
 change of (t.fmt.map f) t.val=of (t.fmt.map g) t.val
 apply of_fmt_eq
 apply Format.ext; funext q i j; apply propext
 simp only [Format.map_agrees]
 refine forall_congr' fun p => ?_
 by_cases hp:p∈t.support
 · rw [h p hp]
 · simp [t.on_support p hp i j]
@[simp] theorem push_id (t:Ten P K):t.push id=t:=
 of_fmt_eq t.fmt.map_id _
@[simp] theorem push_push {R:Type} (t:Ten P K) (f:P → Q) (g:Q → R):
  (t.push f).push g=t.push (fun p => g (f p)):=
 of_fmt_eq (t.fmt.map_map f g) _
@[simp] theorem push_mul [Mul K] (t u:Ten P K) (f:P → Q):
  (t*u).push f=t.push f*u.push f:=
 of_fmt_eq (Format.map_prod f) _
@[simp] theorem push_pi [CommMonoid K] [Finite L] (t:L → Ten P K) (f:P → Q):
  (pi t).push f=pi (fun l => (t l).push f):=
 of_fmt_eq (Format.map_pi _ f) _
@[simp] theorem push_pow [CommMonoid K] (t:Ten P K) (n:ℕ) (f:P → Q):
  (t^n).push f=t.push f^n:=
 push_pi (fun _:Fin n => t) f
@[simp] theorem push_scalar (x:K) (f:P → Q):
  (scalar x).push f=scalar x:=
 of_fmt_eq (I:=Unit) (Subsingleton.elim ..) _
@[simp] theorem push_one [One K] (f:P → Q):
  (1:Ten P K).push f=1:=push_scalar 1 f
@[simp] theorem push_wire [Zero K] [One K] (p q:P) (I:Type) [Finite I] (f:P → Q):
  (wire K p q I).push f=wire K (f p) (f q) I:=
 of_fmt_eq (show ((Format.leg p I).prod (Format.leg q I)).map f =
  (Format.leg (f p) I).prod (Format.leg (f q) I) by simp) _
end push
end Ten
end
section
open BSD.H
variable {P Q K L M:Type}
namespace Ker
variable {a b c d:Box P}
section Matrix
variable [CommMonoid K]
def const (b c:Box P) (x:K):Ker b c K where
 val _ _:=x
 sep:=Format.Sep.const x
@[simp] theorem const_val (x:K) (i j):(const b c x).val i j=x:=rfl
def push (k:Ker b c K) (f:P → Q):Ker (b.push f) (c.push f) K where
 val:=k.val
 sep:=by
  change ((b.fmt.map f).prod (c.fmt.map f)).Sep _
  rw [← Format.map_prod]
  exact k.sep.map _
@[simp] theorem push_val (k:Ker b c K) (f:P → Q) (i j):
  (k.push f).val i j=k.val i j:=rfl
def transpose (k:Ker b c K):Ker c b K where
 val i j:=k.val j i
 sep:=k.sep.comp Prod.swap fun _ _ _ h => ⟨h.2,h.1⟩
@[simp] theorem transpose_val (k:Ker b c K) (i j):
  k.transpose.val i j=k.val j i:=rfl
instance:SMul K (Ker b c K):=⟨fun x k => ⟨fun i j => x*k.val i j,
 (Format.Sep.const x).mul k.sep⟩⟩
@[simp] theorem smul_val (x:K) (k:Ker b c K) (i j):
  (x•k).val i j=x*k.val i j:=rfl
def prod (k:Ker a b K) (l:Ker c d K):Ker (a.prod c) (b.prod d) K where
 val i j:=k.val i.1 j.1*l.val i.2 j.2
 sep:=
  (k.sep.comp (F:=(a.prod c).fmt.prod (b.prod d).fmt)
   (fun z => (z.1.1,z.2.1)) (fun _ _ _ h => ⟨h.1.1,h.2.1⟩)).mul
  (l.sep.comp (F:=(a.prod c).fmt.prod (b.prod d).fmt)
   (fun z => (z.1.2,z.2.2)) (fun _ _ _ h => ⟨h.1.2,h.2.2⟩))
@[simp] theorem prod_val (k:Ker a b K) (l:Ker c d K) (i j):
  (k.prod l).val i j=k.val i.1 j.1*l.val i.2 j.2:=rfl
def pi [Finite L] {b c:L → Box P} (k : ∀ l,Ker (b l) (c l) K):
  Ker (Box.pi b) (Box.pi c) K where
 val i j := ∏ᶠ l,(k l).val (i l) (j l)
 sep:=by
  let:=Fintype.ofFinite L
  simp only [finprod_eq_prod_of_fintype]
  exact Format.Sep.prod fun l _ =>
   (k l).sep.comp (F:=(Box.pi b).fmt.prod (Box.pi c).fmt)
    (fun z => (z.1 l,z.2 l)) (fun _ _ _ h => ⟨h.1 l,h.2 l⟩)
@[simp] theorem pi_val [Finite L] {b c:L → Box P}
  (k : ∀ l,Ker (b l) (c l) K) (i j):
  (pi k).val i j = ∏ᶠ l,(k l).val (i l) (j l):=rfl
def pow (k:Ker b c K) (n:ℕ):Ker (b^n) (c^n) K:=
 pi (fun _:Fin n => k)
end Matrix
variable [CommSemiring K]
instance:Zero (Ker b c K):=⟨const _ _ 0⟩
@[simp] theorem zero_val (i j):(0:Ker b c K).val i j=0:=rfl
open Classical in
def delta (K:Type) [CommSemiring K] (f:b.I → c.I) (hf:b.fmt.Morph c.fmt f):
  Ker b c K where
 val i j:=if f i=j then 1 else 0
 sep:=Format.Sep.delta (F:=b.fmt.prod c.fmt) (fun z => f z.1) Prod.snd (fun _ _ _ h => hf h.1) Format.morph_snd
lemma delta_val [DecidableEq c.I] (f:b.I → c.I) (hf:b.fmt.Morph c.fmt f) (i j):
  (delta K f hf).val i j=if f i=j then 1 else 0:=by
 dsimp [delta]
 split <;> simp_all
def id (b:Box P) (K:Type) [CommSemiring K]:Ker b b K:=
 delta K (fun i => i) fun _ _ _ h => h
def trans (k:Ker a b K) (l:Ker b c K):Ker a c K where
 val i j:=l.act (k.val i) j
 sep:=by
  let:=Fintype.ofFinite b.I
  let f:=(a.fmt.prod c.fmt).prod b.fmt
  simp only [act,finsum_eq_sum_of_fintype]
  exact ((k.sep.comp (F:=f) (fun z => (z.1.1,z.2)) (fun _ _ _ h => ⟨h.1.1,h.2⟩)).mul
   (l.sep.comp (F:=f) (fun z => (z.2,z.1.2)) (fun _ _ _ h => ⟨h.2,h.1.2⟩))).sum_right
lemma act_apply (k:Ker b c K) (u:b.I → K) (j):
  k.act u j = ∑ᶠ i,u i*k.val i j:=rfl
@[simp] theorem act_trans (k:Ker a b K) (l:Ker b c K) (u:a.I → K):
  (k.trans l).act u=l.act (k.act u):=by
 let:=Fintype.ofFinite a.I
 let:=Fintype.ofFinite b.I
 funext j
 simp only [act,trans,finsum_eq_sum_of_fintype,Finset.sum_mul,Finset.mul_sum,mul_assoc]
 exact Finset.sum_comm
@[simp] theorem act_zero (k:Ker b c K):k.act 0=0:=by funext; simp [act]
@[simp] theorem zero_act (u:b.I → K):(0:Ker b c K).act u=0:=by
 funext; simp [act]
@[simp] theorem act_id (u:b.I → K):(id b K).act u=u:=by
 classical
 let:=Fintype.ofFinite b.I
 funext j
 simp [act,id,delta,finsum_eq_sum_of_fintype]
@[simp] theorem transpose_delta_act (f:b.I → c.I) (hf:b.fmt.Morph c.fmt f)
  (v:c.I → K) (i):(delta K f hf).transpose.act v i=v (f i):=by
 classical
 let:=Fintype.ofFinite c.I
 simp [act,delta_val,finsum_eq_sum_of_fintype]
@[simp] theorem act_add (k:Ker b c K) (u v:b.I → K):
  k.act (u+v)=k.act u+k.act v:=by
 let:=Fintype.ofFinite b.I
 funext
 simp [act,add_mul,finsum_eq_sum_of_fintype,Finset.sum_add_distrib]
@[simp] theorem act_smul (k:Ker b c K) (x:K) (u:b.I → K):
  k.act (x•u)=x•k.act u:=by
 let:=Fintype.ofFinite b.I
 funext
 simp [act,finsum_eq_sum_of_fintype,mul_assoc,Finset.mul_sum]
@[simp] theorem smul_act (x:K) (k:Ker b c K) (u:b.I → K):
  (x•k).act u=x•k.act u:=by
 let:=Fintype.ofFinite b.I
 funext
 simp [act,finsum_eq_sum_of_fintype,Finset.mul_sum,mul_left_comm x]
lemma act_sum (k:Ker b c K) (s:Finset L) (u:L → b.I → K):
  k.act (∑ l∈s,u l) = ∑ l∈s,k.act (u l):=by
 classical
 induction s using Finset.induction with
 | empty => simp
 | @insert l s hl ih => simp [hl,ih]
lemma act_finsum [Finite L] (k:Ker b c K) (u:L → b.I → K):
  k.act (∑ᶠ l,u l) = ∑ᶠ l,k.act (u l):=by
 let:=Fintype.ofFinite L
 simp [finsum_eq_sum_of_fintype,act_sum]
@[simp] theorem push_act (k:Ker b c K) (f:P → Q) (u:b.I → K):
  (k.push f).act u=k.act u:=rfl
lemma prod_act (k:Ker a b K) (l:Ker c d K) (u:a.I → K) (v:c.I → K) (j):
  (k.prod l).act (fun i => u i.1*v i.2) j=k.act u j.1*l.act v j.2:=by
 let:=Fintype.ofFinite a.I
 let:=Fintype.ofFinite c.I
 change ∑ᶠ i:a.I×c.I,u i.1*v i.2*(k.val i.1 j.1*l.val i.2 j.2)=_
 simp only [act,finsum_eq_sum_of_fintype]
 rw [Fintype.sum_prod_type,Finset.sum_mul]
 simp only [Finset.mul_sum]
 exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_mul_mul_comm ..
lemma pi_act [Finite L] {b c:L → Box P} (k : ∀ l,Ker (b l) (c l) K)
  (u : ∀ l,(b l).I → K) (j):
  (pi k).act (fun i => ∏ᶠ l,u l (i l)) j = ∏ᶠ l,(k l).act (u l) (j l):=by
 classical
 let:=Fintype.ofFinite L
 let : ∀ l,Fintype (b l).I:=fun _ => Fintype.ofFinite _
 change ∑ᶠ i : ∀ l,(b l).I,(∏ᶠ l,u l (i l)) * ∏ᶠ l,(k l).val (i l) (j l)=_
 simp only [act,finsum_eq_sum_of_fintype,finprod_eq_prod_of_fintype,
  ← Finset.prod_mul_distrib]
 exact (Fintype.prod_sum (fun l i => u l i*(k l).val i (j l))).symm
lemma prod_act_val (t v:Ten P K) (k:Ker t.toBox b K) (l:Ker v.toBox d K) (j):
  (k.prod l).act (t*v).val j=k.act t.val j.1*l.act v.val j.2:=
 k.prod_act l _ _ _
lemma pi_act_val [Finite L] {c:L → Box P} (t:L → Ten P K)
  (k : ∀ l,Ker (t l).toBox (c l) K) (j):
  (pi k).act (Ten.pi t).val j = ∏ᶠ l,(k l).act (t l).val (j l):=
 pi_act k (fun l => (t l).val) _
lemma pow_act_val (t:Ten P K) (k:Ker t.toBox c K) (n:ℕ) (j):
  (k.pow n).act (t^n).val j = ∏ l,k.act t.val (j l):=
 (pi_act_val (fun _:Fin n => t) (fun _ => k) _).trans (finprod_eq_prod_of_fintype _)
section Map
variable [CommSemiring M]
def map (k:Ker b c K) (f:K →+* M):Ker b c M where
 val i j:=f (k.val i j)
 sep:=fun s i j => by rw [← map_mul, ← map_mul]; exact congrArg f (k.sep s i j)
@[simp] theorem map_val (k:Ker b c K) (f:K →+* M) (i j):
  (k.map f).val i j=f (k.val i j):=rfl
lemma map_act (k:Ker b c K) (f:K →+* M) (u:b.I → K) (j):
  (k.map f).act (fun i => f (u i)) j=f (k.act u j):=by
 let:=Fintype.ofFinite b.I
 simp [act,finsum_eq_sum_of_fintype]
end Map
end Ker
namespace Box.Emb
variable [CommSemiring K] {a b c:Box P} (e:Emb b c)
def ker (e:Emb b c) (K:Type) [CommSemiring K]:Ker b c K:=Ker.delta K e e.morph
lemma ker_val [DecidableEq c.I] (i j):
  (e.ker K).val i j=if e i=j then 1 else 0:=Ker.delta_val ..
@[simp] theorem ker_act (u:b.I → K):(e.ker K).act u=e.extend u:=by
 classical
 let:=Fintype.ofFinite b.I
 funext j
 simp only [Ker.act,finsum_eq_sum_of_fintype,ker_val]
 by_cases hj:j∈Set.range e
 · obtain ⟨i,rfl⟩:=hj
   simp [e.injective.eq_iff]
 · rw [extend_of_not_mem _ _ hj]
   exact Finset.sum_eq_zero fun i _ => by simp [show e i≠j from fun h => hj ⟨i,h⟩]
@[simp] theorem transpose_ker_act (v:c.I → K) (i):
  (e.ker K).transpose.act v i=v (e i):=Ker.transpose_delta_act ..
lemma trans_ker_val (k:Ker a b K) (i j):
  (k.trans (e.ker K)).val i j=e.extend (k.val i) j:=congrFun (e.ker_act _) j
@[simp] theorem ker_trans_val (k:Ker c a K) (i j):
  ((e.ker K).trans k).val i j=k.val (e i) j:=by
 classical
 let:=Fintype.ofFinite c.I
 simp [Ker.trans,Ker.act,ker_val,finsum_eq_sum_of_fintype]
lemma act_extend (k:Ker c a K) (u:b.I → K):
  k.act (e.extend u)=((e.ker K).trans k).act u:=by simp
end Box.Emb
namespace Ten
variable [CommSemiring K]
instance:Preorder (Ten P K) where
 le_refl t:=⟨Ker.id _ _,Ker.act_id _⟩
 le_trans _ _ _:=by
  rintro ⟨k,hk⟩ ⟨l,hl⟩
  exact ⟨l.trans k,by rw [Ker.act_trans,hl,hk]⟩
lemma le_of_not_nz {t:Ten P K} (ht : ¬ t.NZ) (u:Ten P K):t≤u:=
 ⟨0,(Ker.zero_act _).trans (not_not.mp ht).symm⟩
lemma zero_le (t:Ten P K):0≤t:=le_of_not_nz not_zero_nz t
lemma NZ.of_le {t u:Ten P K} (h:t≤u) (ht:t.NZ):u.NZ:=by
 obtain ⟨k,hk⟩:=h
 intro hu
 exact ht (by rw [← hk,hu,Ker.act_zero])
lemma mul_le {t u v w:Ten P K} (h:t≤u) (h':v≤w):t*v≤u*w:=by
 obtain ⟨k,hk⟩:=h
 obtain ⟨l,hl⟩:=h'
 exact ⟨k.prod l,funext fun j => (Ker.prod_act_val ..).trans (by rw [hk,hl]; rfl)⟩
lemma push_le {t u:Ten P K} (h:t≤u) (f:P → Q):t.push f≤u.push f:=by
 obtain ⟨k,hk⟩:=h
 exact ⟨k.push f,hk⟩
lemma Iso.act {t u:Ten P K} (e:Iso t u):
  (e.toEmb.ker K).transpose.act u.val=t.val:=by
 funext i
 simp
lemma Iso.le {t u:Ten P K} (e:Iso t u):t≤u:=⟨_,e.act⟩
lemma Iso.ge {t u:Ten P K} (e:Iso t u):u≤t:=e.symm.le
lemma smul_le (x:K) (t:Ten P K):x•t≤t:=
 ⟨x•Ker.id _ _,by rw [Ker.smul_act,Ker.act_id]; rfl⟩
end Ten
end
section
open BSD.H
variable {P Q K L M:Type}
namespace Box
variable {b c:Box P}
abbrev alphabet (b:Box P) (p:P):Type:=b.fmt.Class p
abbrev coord (b:Box P) (p:P) (i:b.I):b.alphabet p:=b.fmt.coord p i
@[simp] theorem coord_eq {p i j}:
  b.coord p i=b.coord p j ↔ b.fmt.agrees p i j:=b.fmt.coord_eq
def idxEquiv [Finite P] [Nonempty P] (b:Box P):b.I ≃ (∀ p,b.alphabet p):=
 Equiv.ofBijective (fun i p => b.coord p i) (by
  constructor
  · intro i j h
    exact b.fmt.sep (fun p => coord_eq.mp (congrFun h p))
  · intro x
    have p:=Classical.ofNonempty (α:=P)
    have:Nonempty b.I:=⟨(b.fmt.coord_surjective p (x p)).choose⟩
    obtain ⟨i,hi⟩:=b.fmt.surject Set.finite_univ (fun p => x p)
    exact ⟨i,funext fun q => congrFun hi ⟨q,trivial⟩⟩)
@[simp] theorem idxEquiv_apply [Finite P] [Nonempty P] (b:Box P) (i p):
  b.idxEquiv i p=b.coord p i:=rfl
end Box
structure Gate (K:Type) [CommGroupWithZero K] where
 has:K → Prop
 zero_mem:has 0
 one_mem:has 1
 mul_mem {x y}:has x → has y → has (x*y)
 ratio_mem {x y}:has x → has y → has (x⁻¹*y)∨has (y⁻¹*x)
variable [CommGroupWithZero K]
instance:Membership K (Gate K):=⟨Gate.has⟩
namespace Gate
variable (S:Gate K)
@[simp] theorem zero:(0:K)∈S:=S.zero_mem
@[simp] theorem one:(1:K)∈S:=S.one_mem
lemma mul {x y}:x∈S → y∈S → x*y∈S:=S.mul_mem
lemma prod {s:Finset L} {f:L → K} (h : ∀ l∈s,f l∈S):
  ∏ l∈s,f l∈S:=
 Finset.prod_induction _ _ (fun _ _ => S.mul) S.one h
instance:Top (Gate K):=
 ⟨⟨fun _ => True,trivial,trivial,fun _ _ => trivial,fun _ _ => Or.inl trivial⟩⟩
@[simp] theorem mem_top (x:K):x∈(⊤:Gate K):=trivial
def digital (K:Type) [Field K]:Gate K where
 has x:=x=0∨x=1∨x = -1
 zero_mem:=Or.inl rfl
 one_mem:=Or.inr (Or.inl rfl)
 mul_mem:=by rintro _ _ (rfl|rfl|rfl) (rfl|rfl|rfl) <;> simp
 ratio_mem:=by rintro _ _ (rfl|rfl|rfl) (rfl|rfl|rfl) <;> simp
lemma exists_anchor [Finite L] {f:L → K} (hf : ∀ i,f i∈S)
  (hn : ∃ i,f i≠0) : ∃ i,f i≠0 ∧ ∀ j,(f i)⁻¹*f j∈S:=by
 suffices ∀ s:Finset L, ∃ i,f i≠0 ∧ ∀ j∈s,(f i)⁻¹*f j∈S by
  simpa using this (full L)
 classical
 intro s
 induction s using Finset.induction with
 | empty => simpa
 | @insert j s _ ih =>
   obtain ⟨i,hi,h⟩:=ih
   simp only [Finset.forall_mem_insert]
   by_cases e:(f i)⁻¹*f j∈S
   · exact ⟨i,hi,e,h⟩
   have hj:f j≠0:=by rintro hz; exact e (by simp [hz])
   refine ⟨j,hj,by simp [hj],fun k hk => ?_⟩
   have hm:=S.mul ((S.ratio_mem (hf i) (hf j)).resolve_left e) (h k hk)
   rwa [mul_assoc,mul_inv_cancel_left₀ hi] at hm
end Gate
namespace Ker
variable {b c:Box P}
abbrev Factor (b c:Box P) (K:Type):=
 ∀ p,b.alphabet p → c.alphabet p → K
def ofFactorsOn (s:Finset P) (f:Factor b c K):Ker b c K where
 val i j := ∏ p∈s,f p (b.coord p i) (c.coord p j)
 sep:=Format.Sep.prod fun p _ =>
  Format.Local.sep (p:=p) fun _ _ h =>
   congrArg₂ _ (Box.coord_eq.mpr h.1) (Box.coord_eq.mpr h.2)
def ofFactors [Finite P] (f:Factor b c K):Ker b c K:=
 ofFactorsOn (full P) f
@[simp] theorem ofFactorsOn_val (s:Finset P) (f:Factor b c K) (i j):
  (ofFactorsOn s f).val i j = ∏ p∈s,f p (b.coord p i) (c.coord p j):=rfl
@[simp] theorem ofFactors_val [Fintype P] (f:Factor b c K) (i j):
  (ofFactors f).val i j = ∏ p,f p (b.coord p i) (c.coord p j):=by
 rw [ofFactors,ofFactorsOn_val,full_eq_univ]
def In (k:Ker b c K) (S:Gate K):Prop := ∀ i j,k.val i j∈S
lemma ofFactorsOn_in (s:Finset P) {f:Factor b c K} {S:Gate K}
  (hf : ∀ p x y,f p x y∈S):(ofFactorsOn s f).In S:=
 fun _ _ => S.prod (fun _ _ => hf ..)
lemma In.factorOn {k:Ker b c K} {S:Gate K} (hk:k.In S)
  {s:Finset P} (hs:s.Nonempty) (hb:b.On s) (hc:c.On s):
  ∃ f:Factor b c K,(∀ p x y,f p x y∈S)∧ofFactorsOn s f=k:=by
 classical
 obtain ⟨p₀,hp₀⟩:=hs
 let v:b.I×c.I → K:=fun z => k.val z.1 z.2
 by_cases hn : ∃ z,v z≠0
 · obtain ⟨z,hz,h⟩:=S.exists_anchor (fun _ => hk ..) hn
   let d:=b.fmt.prod c.fmt
   refine ⟨fun p x y => (if p=p₀ then v z else 1) *
    ((v z)⁻¹*v (d.mix {p}
     ((b.fmt.coord_surjective p x).choose,(c.fmt.coord_surjective p y).choose) z)),
    fun p x y => S.mul (by split; exact hk ..; exact S.one) (h _), ?_⟩
   apply Ker.ext; funext i j
   rw [ofFactorsOn_val,Finset.prod_mul_distrib]
   simp only [Finset.prod_ite_eq',hp₀,ite_true]
   have hd:d.Sep v:=k.sep
   refine Eq.trans ?_ (hd.factor z hz s (i,j) (fun p hp => ⟨hb _ hp ..,hc _ hp ..⟩)).symm
   refine congrArg _ (Finset.prod_congr rfl fun p _ => ?_)
   exact congrArg _ (congrArg v (d.local_shot p z ⟨
    b.fmt.coord_eq.mp (b.fmt.coord_surjective p _).choose_spec,
    c.fmt.coord_eq.mp (c.fmt.coord_surjective p _).choose_spec⟩))
 · push Not at hn
   refine ⟨fun _ _ _ => 0,fun _ _ _ => S.zero,?_⟩
   apply Ker.ext; funext i j
   exact (Finset.prod_eq_zero hp₀ rfl).trans (hn (i,j)).symm
lemma In.factor [Finite P] [Nonempty P] {k:Ker b c K} {S:Gate K}
  (hk:k.In S):
  ∃ f:Factor b c K,(∀ p x y,f p x y∈S)∧ofFactors f=k:=
 hk.factorOn (full_nonempty P) b.on_full c.on_full
end Ker
end
end CurveBSD.BSD.Flat
section
open Filter
namespace CurveBSD.BSD.Flat
open BSD.H
variable {P Q K L M:Type}
open Filter Topology
structure LogVal (K : Type) [Field K] where
  toFun : K → WithBot ℝ
  map_zero : toFun 0 = ⊥
  map_one : toFun 1 = 0
  map_mul (x y) : toFun (x*y) = toFun x + toFun y
  map_add_le_max (x y) : toFun (x+y) ≤ max (toFun x) (toFun y)
variable [Field K]
instance:CoeFun (LogVal K) (fun _ => K → WithBot ℝ):=⟨LogVal.toFun⟩
namespace LogVal
lemma ext {v w:LogVal K} (h : ∀ x,v x=w x):v=w:=by
 cases v; cases w; cases funext h; rfl
@[simp] theorem rewrite722L40p1:BsdAux.TypeOf (@map_zero) := @map_zero
@[simp] theorem rewrite722L40p2:BsdAux.TypeOf (@map_one) := @map_one
@[simp] theorem rewrite722L40p3:BsdAux.TypeOf (@map_mul) := @map_mul
@[simp] theorem eq_bot_iff (v:LogVal K) (x:K):v x=⊥ ↔ x=0:=by
 refine ⟨fun h => by_contra fun hne => ?_,fun e => by rw [e,map_zero]⟩
 have h':=v.map_mul x (x⁻¹)
 simp [hne,h] at h'
open Classical in
def trivial (K:Type) [Field K]:LogVal K where
 toFun x:=if x=0 then ⊥ else 0
 map_zero:=by simp
 map_one:=by simp
 map_mul x y:=by
  by_cases hx:x=0
  · simp [hx]
  by_cases hy:y=0 <;> simp [hx,hy]
 map_add_le_max x y:=by
  by_cases hx:x=0
  · simp [hx]
  simp only [ite_eq_right hx]
  apply le_trans _ (le_max_left ..)
  split <;> simp
lemma trivial_of_ne {x:K} (hx:x≠0):
  trivial K x=0:=by simp [trivial,hx]
instance:TopologicalSpace (LogVal K) := .induced toFun inferInstance
lemma isEmbedding:
  IsEmbedding (toFun:LogVal K → K → WithBot ℝ):=
 ⟨⟨rfl⟩,fun _ _ h => ext (congrFun h)⟩
instance:T2Space (LogVal K):=isEmbedding.t2Space
lemma tendsto_iff {α:Type*} {l:Filter α} {f:α → LogVal K} {v}:
  Tendsto f l (𝓝 v) ↔ ∀ x,Tendsto (fun a => f a x) l (𝓝 (v x)):=
 isEmbedding.tendsto_nhds_iff.trans tendsto_pi_nhds
lemma continuous_iff {α:Type*} [TopologicalSpace α] {f:α → LogVal K}:
  Continuous f ↔ ∀ x,Continuous (fun a => f a x):=
 isEmbedding.continuous_iff.trans continuous_pi_iff
lemma continuous_apply (x:K):
  Continuous (fun v:LogVal K => v x):=continuous_iff.mp continuous_id x
end LogVal
structure TF (P K : Type) [Field K] where
  toFun : Ten P K → WithBot ℝ
  logVal : LogVal K
  ne_bot_iff (t) : toFun t ≠ ⊥ ↔ t.NZ
  scalar (x) : toFun (Ten.scalar x) = logVal x
  mul (t u) : toFun (t * u) = toFun t + toFun u
  act_le {b c : Box P} (k : Ker b c K) (h : ∀ i j, logVal (k.val i j) ≤ 0) (u : b.I → K) :
    toFun (c.tensor (k.act u)) ≤ toFun (b.tensor u)
  sumControl (s : Finset P) : ∃ C : ℝ, ∀ (b : Box P), b.On s → ∀ u v : b.I → K,
    toFun (b.tensor (u+v)) ≤ max (toFun (b.tensor u)) (toFun (b.tensor v)) + C
instance:CoeFun (TF P K) (fun _ => Ten P K → WithBot ℝ):=⟨TF.toFun⟩
namespace TF
@[simp] theorem rewrite722L103p1:BsdAux.TypeOf (@scalar) := @scalar
@[simp] theorem rewrite722L103p2:BsdAux.TypeOf (@mul) := @mul
lemma ext {F G:TF P K} (h : ∀ t,F t=G t):F=G:=by
 have hv:F.logVal=G.logVal:=LogVal.ext fun x => by rw [← F.scalar,← G.scalar,h]
 cases F; cases G; cases hv; cases funext h; rfl
abbrev on (F:TF P K) {I:Type} [Finite I] (f:Format P I) (u:I → K):WithBot ℝ:=
 F (Ten.of f u)
def real (F:TF P K) (t:Ten P K):ℝ:=(F t).unbotD 0
def width (F:TF P K) (s:Finset P):ℝ:=
 F.real (Ten.diag K s Bool)/Real.log 2
def dist (F:TF P K) (p q:P):ℝ:=
 F.real (Ten.wire K p q Bool)/Real.log 2
def Triv (F:TF P K):Prop:=F.logVal=LogVal.trivial K
def Normalized [Finite P] (F:TF P K):Prop:=F.Triv∧F.width (full P)=1
@[simp] theorem eq_bot_iff (F:TF P K) (t):F t=⊥ ↔ ¬ t.NZ:=by
 rw [← F.ne_bot_iff,not_not]
lemma coe_real (F:TF P K) {t:Ten P K} (h:t.NZ):(F.real t:WithBot ℝ)=F t:=by
 unfold real
 have:=(F.ne_bot_iff t).mpr h
 generalize F t=x at *
 induction x <;> simp_all
lemma real_eq_zero (F:TF P K) {t:Ten P K} (h : ¬ t.NZ):F.real t=0:=by
 simp [real,(F.eq_bot_iff t).mpr h]
instance:TopologicalSpace (TF P K) := .induced toFun inferInstance
lemma isEmbedding:
  IsEmbedding (toFun:TF P K → Ten P K → WithBot ℝ):=
 ⟨⟨rfl⟩,fun _ _ h => ext (congrFun h)⟩
instance:T2Space (TF P K):=isEmbedding.t2Space
lemma tendsto_iff {α:Type*} {l:Filter α} {f:α → TF P K} {F}:
  Tendsto f l (𝓝 F) ↔ ∀ t,Tendsto (fun a => f a t) l (𝓝 (F t)):=
 isEmbedding.tendsto_nhds_iff.trans tendsto_pi_nhds
lemma continuous_iff {α:Type*} [TopologicalSpace α] {f:α → TF P K}:
  Continuous f ↔ ∀ t,Continuous (fun a => f a t):=
 isEmbedding.continuous_iff.trans continuous_pi_iff
lemma continuous_apply (t:Ten P K):
  Continuous (fun F:TF P K => F t):=continuous_iff.mp continuous_id t
lemma continuous_real (t:Ten P K):
  Continuous (fun F:TF P K => F.real t):=by
 by_cases h:t.NZ
 · exact (WithBot.continuousOn_unbotD 0).comp_continuous (continuous_apply t)
    (fun F => (F.ne_bot_iff t).mpr h)
 · simpa only [fun F => real_eq_zero F h] using continuous_const
lemma continuous_logVal:Continuous (logVal:TF P K → LogVal K):=
 LogVal.continuous_iff.mpr fun x => by simpa using continuous_apply (P:=P) (Ten.scalar x)
lemma continuous_width (s:Finset P):
  Continuous (fun F:TF P K => F.width s):=(continuous_real _).div_const _
lemma continuous_dist (p q:P):
  Continuous (fun F:TF P K => F.dist p q):=(continuous_real _).div_const _
end TF
end CurveBSD.BSD.Flat
end
namespace CurveBSD.BSD.Flat.TF
variable {P Q K:Type}
section
variable [Field K]
def Realizes [Dist P] (p:TF P K):Prop:=
 ∀ x y,p.dist x y=Dist.dist x y
def Invariant (p:TF P K) (g:P → P):Prop:=
 ∀ a:Ten P K,p (a.push g)=p a
def Homogeneous (p:TF P K) (dil:ℝ → P → P):Prop:=
 ∀ {t:ℝ},0<t → ∀ a:Ten P K,p.real (a.push (dil t))=t*p.real a
def Large (p:TF P K):Prop:=
 ∃ s:ℕ → K,(∀ i,p.logVal (s i)≤0) ∧
  (∀ i j,i≠j → p.logVal (s i-s j)=0)
end
section
variable [NormedField K]
def AtTemp (p:TF P K) (t:ℝ):Prop:=
 ∀ x:K,x≠0 → p.logVal x=(↑(Real.log ‖x‖ / t):WithBot ℝ)
lemma AtTemp.le_iff {p:TF P K} {t:ℝ} (h:p.AtTemp t) (ht:0<t)
  {x:K} {c:ℝ}:
  p.logVal x ≤ ↑c ↔ ‖x‖ ≤ Real.exp (c*t):=by
 by_cases hx:x=0
 · simp [hx,(Real.exp_pos _).le]
 · rw [h x hx,WithBot.coe_le_coe,div_le_iff₀ ht,
    Real.log_le_iff_le_exp (norm_pos_iff.mpr hx)]
lemma AtTemp.nonpos_iff {p:TF P K} {t:ℝ} (h:p.AtTemp t) (ht:0<t)
  {x:K}:
  p.logVal x≤0 ↔ ‖x‖ ≤ 1:=by
 simpa using @AtTemp.le_iff _ _ _ _ _ h ht x 0
end
lemma large_of_triv [Field K] [Infinite K] {p:TF P K} (h:p.Triv):
  p.Large:=by
 unfold Large
 rw [h]
 refine ⟨Infinite.natEmbedding K,?_,fun i j e =>
  LogVal.trivial_of_ne (sub_ne_zero.mpr ((Infinite.natEmbedding K).injective.ne e))⟩
 intro i
 simp only [LogVal.trivial]
 split <;> simp
end TF
section
open BSD.H
variable {P Q K L M:Type}
variable {s:Finset P}
namespace Box.Blocks
variable {b:L → Box P} {c:Box P}
def reindex (B:Blocks s b c) (f:M → L) (hf:Function.Injective f):
  Blocks s (fun m => b (f m)) c where
 ne:=B.ne
 on:=B.on
 emb m:=B.emb (f m)
 disjoint hp h:=hf (B.disjoint hp h)
def transSigma {M:L → Type} {a : ∀ l,M l → Box P}
  (B:Blocks s b c) (A : ∀ l,Blocks s (a l) (b l)):
  Blocks s (fun x:Σ l,M l => a x.1 x.2) c where
 ne:=B.ne
 on:=B.on
 emb x:=((A x.1).emb x.2).trans (B.emb x.1)
 disjoint:=by
  rintro ⟨l,m⟩ ⟨l',m'⟩ i j p hp h
  change c.fmt.agrees p (B.emb l ((A l).emb m i)) (B.emb l' ((A l').emb m' j)) at h
  have e:=B.disjoint hp h
  subst l'
  rw [(A l).disjoint hp ((B.emb l).agrees_iff.mp h)]
def pre {a:L → Box P} (B:Blocks s b c) (e : ∀ l,Emb (a l) (b l)):
  Blocks s a c where
 ne:=B.ne
 on:=B.on
 emb l:=(e l).trans (B.emb l)
 disjoint hp h:=B.disjoint hp h
def post {d:Box P} (B:Blocks s b c) (e:Emb c d) (hd:d.On s):
  Blocks s b d where
 ne:=B.ne
 on:=hd
 emb l:=(B.emb l).trans e
 disjoint hp h:=B.disjoint hp (e.agrees_iff.mp h)
def prodRight (B:Blocks s b c) {d:Box P} (hd:d.On s):
  Blocks s (fun l => (b l).prod d) (c.prod d) where
 ne:=B.ne
 on:=B.on.prod hd
 emb l:=(B.emb l).prod (.id _)
 disjoint hp h:=B.disjoint hp h.1
def pi [Finite L] {M:L → Type} {a : ∀ l,M l → Box P}
  (hs:s.Nonempty) (A : ∀ l,Blocks s (a l) (b l)):
  Blocks s (fun m : ∀ l,M l => Box.pi fun l => a l (m l)) (Box.pi b) where
 ne:=hs
 on:=pi_on fun l => (A l).on
 emb m := .pi fun l => (A l).emb (m l)
 disjoint hp h:=funext fun l => (A l).disjoint hp (h l)
def push (B:Blocks s b c) [DecidableEq Q] (f:P → Q):
  Blocks (s.image f) (fun l => (b l).push f) (c.push f) where
 ne:=B.ne.image _
 on:=Format.On.map B.on fun _ h => Finset.mem_image_of_mem _ h
 emb l:=(B.emb l).push f
 disjoint hp h:=by
  obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp hp
  exact B.disjoint hx (h _ rfl)
end Box.Blocks
namespace Ten.IsStack
section
variable [Zero K] {t:L → Ten P K} {u:Ten P K}
private lemma index_of_ne
  {B:Box.Blocks s (fun l => (t l).toBox) u.toBox}
  (hu:u.val=B.stack (fun l => (t l).val))
  {j} (h:u.val j≠0) : ∃ l i,B.emb l i=j:=by
 rw [hu] at h
 obtain ⟨⟨l,i⟩,e⟩:j∈Set.range B.index:=
  by_contra fun hj => h (B.stack_of_not_mem _ hj)
 exact ⟨l,i,e⟩
lemma mk (B:Box.Blocks s (fun l => (t l).toBox) u.toBox)
  (h : ∀ l i,u.val (B.emb l i)=(t l).val i)
  (hs : ∀ j,u.val j≠0 → ∃ l i,B.emb l i=j):
  IsStack s t u:=
 ⟨B,B.eq_stack h fun j hj => by
  by_contra hn
  obtain ⟨l,i,e⟩:=hs j hn
  exact hj ⟨⟨l,i⟩,e⟩⟩
lemma ne (hu:IsStack s t u):s.Nonempty:=hu.choose.ne
lemma on (hu:IsStack s t u):u.On s:=hu.choose.on
lemma on_src (hu:IsStack s t u) (l):(t l).On s:=hu.choose.on_src _
lemma unit (hs:s.Nonempty) (hu:u.On s):
  IsStack s (fun _:Unit => u) u:=
 mk ⟨hs,hu,fun _ => .id _,fun _ _ => rfl⟩ (fun _ _ => rfl) (fun j _ => ⟨(),j,rfl⟩)
lemma reindex (hu:IsStack s t u) (f:M → L) (hf:Function.Injective f)
  (hc : ∀ l,(t l).NZ → l∈Set.range f):
  IsStack s (fun m => t (f m)) u:=by
 obtain ⟨B,e⟩:=hu
 refine mk (B.reindex f hf) (fun m i => ?_) ?_
 · rw [e]
   exact B.stack_apply _ (f m) i
 intro j hj
 obtain ⟨l,i,rfl⟩:=index_of_ne e hj
 rw [e,Box.Blocks.stack_apply] at hj
 obtain ⟨m,rfl⟩:=hc l ((t l).nz_iff.mpr ⟨i,hj⟩)
 exact ⟨m,i,rfl⟩
lemma equiv (hu:IsStack s t u) (e:M ≃ L):
  IsStack s (fun m => t (e m)) u:=
 hu.reindex e e.injective fun l _ => e.surjective l
lemma ofIso {v:L → Ten P K} (hu:IsStack s t u) (e : ∀ l,Iso (t l) (v l)):
  IsStack s v u:=by
 obtain ⟨B,h⟩:=hu
 refine mk (B.pre fun l => (e l).symm.toEmb) (fun l i => ?_) ?_
 · rw [h]
   exact (B.stack_apply ..).trans ((e l).symm.val_eq i)
 intro j hj
 obtain ⟨l,i,rfl⟩:=index_of_ne h hj
 obtain ⟨x,rfl⟩:=(e l).symm.surjective i
 exact ⟨l,x,rfl⟩
lemma iso {v} (hu:IsStack s t u) (e:Iso u v):IsStack s t v:=by
 obtain ⟨B,h⟩:=hu
 refine mk (B.post e.toEmb ((e.on_iff _).mp B.on)) (fun l i => ?_) ?_
 · exact (e.val_eq (B.emb l i)).trans (by rw [h,Box.Blocks.stack_apply])
 intro j hj
 obtain ⟨x,rfl⟩:=e.surjective j
 rw [e.val_eq] at hj
 obtain ⟨l,i,rfl⟩:=index_of_ne h hj
 exact ⟨l,i,rfl⟩
lemma transSigma {A:L → Type} {v : ∀ l,A l → Ten P K}
  (hu:IsStack s t u) (ht : ∀ l,IsStack s (v l) (t l)):
  IsStack s (fun x:Σ l,A l => v x.1 x.2) u:=by
 obtain ⟨B,h⟩:=hu
 choose D hd using ht
 refine mk (B.transSigma D) ?_ ?_
 · rintro ⟨l,m⟩ i
   change u.val (B.emb l ((D l).emb m i))=_
   rw [h,Box.Blocks.stack_apply,hd,Box.Blocks.stack_apply]
 intro j hj
 obtain ⟨l,i,rfl⟩:=index_of_ne h hj
 rw [h,Box.Blocks.stack_apply] at hj
 obtain ⟨m,k,rfl⟩:=index_of_ne (hd l) hj
 exact ⟨⟨l,m⟩,k,rfl⟩
lemma push [DecidableEq Q] (hu:IsStack s t u) (f:P → Q):
  IsStack (s.image f) (fun l => (t l).push f) (u.push f):=by
 obtain ⟨B,h⟩:=hu
 exact ⟨B.push f,h⟩
end
variable [CommMonoidWithZero K] {t:L → Ten P K} {u:Ten P K}
lemma mul_right (hu:IsStack s t u) {v:Ten P K} (hv:v.On s):
  IsStack s (fun l => t l*v) (u*v):=by
 obtain ⟨B,h⟩:=hu
 refine mk (B.prodRight hv) ?_ ?_
 · rintro l ⟨i,j⟩
   change u.val (B.emb l i)*v.val j=(t l).val i*v.val j
   rw [h,Box.Blocks.stack_apply]
 rintro ⟨x,j⟩ hx
 obtain ⟨l,i,rfl⟩:=index_of_ne h (left_ne_zero_of_mul hx)
 exact ⟨l,(i,j),rfl⟩
lemma mul_left (hu:IsStack s t u) {v:Ten P K} (hv:v.On s):
  IsStack s (fun l => v*t l) (v*u):=
 ((hu.mul_right hv).iso (.mulComm ..)).ofIso fun _ => .mulComm ..
lemma mul {v:M → Ten P K} {w:Ten P K} (hu:IsStack s t u) (hw:IsStack s v w):
  IsStack s (fun x:L×M => t x.1*v x.2) (u*w):=
 ((hu.mul_right hw.on).transSigma (fun l => hw.mul_left (hu.on_src l))).equiv
  (Equiv.sigmaEquivProd L M).symm
lemma pi [Finite L] {A:L → Type} {v : ∀ l,A l → Ten P K}
  (hs:s.Nonempty) (ht : ∀ l,IsStack s (v l) (t l)):
  IsStack s (fun m : ∀ l,A l => Ten.pi fun l => v l (m l)) (Ten.pi t):=by
 choose D hd using ht
 refine mk (Box.Blocks.pi hs D) ?_ ?_
 · intro m i
   refine finprod_congr fun l => ?_
   change (t l).val ((D l).emb (m l) (i l))=_
   rw [hd,Box.Blocks.stack_apply]
 intro x hx
 have : ∀ l,(t l).val (x l)≠0:=by
  let:=Fintype.ofFinite L
  rw [pi_val,finprod_eq_prod_of_fintype] at hx
  exact fun _ e => hx (Finset.prod_eq_zero (Finset.mem_univ _) e)
 choose m i h using fun l => index_of_ne (hd l) (this l)
 exact ⟨m,i,funext h⟩
lemma pow (hu:IsStack s t u) (n:ℕ):
  IsStack s (fun x:Fin n → L => Ten.pi fun i => t (x i)) (u^n):=
 pi hu.ne fun _:Fin n => hu
end Ten.IsStack
namespace Ten
variable [Zero K] [One K]
lemma diag_val (s:Finset P) (I:Type) [Finite I] (x)
  [Decidable (∃ i,x=(fun _:s => (i:I)))]:
  (diag K s I).val x=if ∃ i,x=fun _ => i then 1 else 0:=by
 dsimp [diag,Box.tensor]
 split <;> simp_all
lemma isStack_diag (K:Type) [Zero K] [One K] (hs:s.Nonempty) (I:Type) [Finite I]:
  IsStack s (fun _:I => 1) (diag K s I):=by
 classical
 let B:Box.Blocks s (fun _:I => Box.unit P) (diag K s I).toBox:={
  ne:=hs
  on:=Format.legs_on (fun q => q.property)
  emb i:=Box.Emb.point (fun _ => i)
  disjoint:=fun hp h => h ⟨_,hp⟩ rfl
 }
 refine IsStack.mk B ?_ ?_
 · intro i _
   rw [diag_val,ite_eq_left ⟨i,rfl⟩]
   rfl
 intro x hx
 rw [diag_val] at hx
 split at hx
 · rename_i h
   obtain ⟨i,rfl⟩:=h
   exact ⟨i,(),rfl⟩
 · exact (hx rfl).elim
lemma isStack_wire (K:Type) [Zero K] [One K] [DecidableEq P]
  (p q:P) (I:Type) [Finite I]:
  IsStack {p,q} (fun _:I => 1) (wire K p q I):=by
 classical
 let B:Box.Blocks {p,q} (fun _:I => Box.unit P) (wire K p q I).toBox:={
  ne:=by simp
  on:=Format.On.prod (Format.leg_on (by simp) _) (Format.leg_on (by simp) _)
  emb i:=Box.Emb.point (i,i)
  disjoint:=by
   intro _ _ _ _ x hx h
   simp only [Finset.mem_insert,Finset.mem_singleton] at hx
   rcases hx with rfl | rfl
   · exact h.1 rfl
   · exact h.2 rfl
 }
 refine IsStack.mk B ?_ ?_
 · intro i _
   rw [wire_val]
   change (if i=i then (1:K) else 0)=1
   rw [ite_eq_left rfl]
 rintro ⟨i,j⟩ h
 rw [wire_val] at h
 by_cases e:i=j
 · subst j; exact ⟨i,(),rfl⟩
 · exact (h (ite_eq_right e)).elim
end Ten
end
section
open BSD.H
variable {P Q K L M:Type}
variable {a b c d:Box P}
namespace Box.Blocks
variable {b:L → Box P} {s:Finset P}
variable (B:Blocks s b c)
private def atBlocks (p:P) (fallback:K)
  (u : ∀ l,(b l).alphabet p → K):c.alphabet p → K:=
 Function.extend (fun x:Σ l,(b l).I => c.coord p (B.index x))
  (fun x => u x.1 ((b x.1).coord p x.2)) (fun _ => fallback)
private lemma atBlocks_coord {p} (hp:p∈s) (fallback:K)
  (u : ∀ l,(b l).alphabet p → K) (l i):
  B.atBlocks p fallback u (c.coord p (B.emb l i))=u l ((b l).coord p i):=by
 unfold atBlocks
 refine Function.FactorsThrough.extend_apply
  (f:=fun x:Σ l,(b l).I => c.coord p (B.index x))
  (g:=fun x => u x.1 ((b x.1).coord p x.2)) ?_ _ ⟨l,i⟩
 rintro ⟨l₁,i₁⟩ ⟨l₂,i₂⟩ e
 have he:=coord_eq.mp e
 have ee:l₁=l₂:=B.disjoint hp he
 subst l₂
 exact congrArg (u l₁) (coord_eq.mpr ((B.emb l₁).agrees_iff.mp he))
lemma extend_ker [CommGroupWithZero K] (hd:d.On s) (G:Gate K)
  (k : ∀ l,Ker (b l) d K) (hk : ∀ l,(k l).In G):
  ∃ f:Ker c d K,f.In G ∧ ∀ l i j,f.val (B.emb l i) j=(k l).val i j:=by
 choose v hv ev using fun l => (hk l).factorOn B.ne (B.on_src l) hd
 let w (p:P) (x:c.alphabet p) (y:d.alphabet p):{z:K // z∈G}:=
  B.atBlocks p ⟨0,G.zero⟩ (fun l x => ⟨v l p x y,hv l p x y⟩) x
 refine ⟨Ker.ofFactorsOn s (fun p x y => (w p x y).val),
  Ker.ofFactorsOn_in s (fun p x y => (w p x y).property),fun l i j => ?_⟩
 rw [← ev l,Ker.ofFactorsOn_val,Ker.ofFactorsOn_val]
 exact Finset.prod_congr rfl fun _ hp => congrArg Subtype.val (B.atBlocks_coord hp ..)
variable [Finite L]
lemma stack_sum [AddCommMonoid K] (u : ∀ l,(b l).I → K):
  B.stack u = ∑ᶠ l,(B.emb l).extend (u l):=by
 classical
 let:=Fintype.ofFinite L
 rw [finsum_eq_sum_of_fintype]
 symm
 apply B.eq_stack
 · intro l i
   rw [Finset.sum_apply,Finset.sum_eq_single_of_mem l (Finset.mem_univ l)]
   · exact (B.emb l).extend_apply ..
   intro m _ hm
   refine (B.emb m).extend_of_not_mem _ ?_
   rintro ⟨j,h⟩
   exact hm (congrArg Sigma.fst
    (B.index_injective (a₁:=⟨m,j⟩) (a₂:=⟨l,i⟩) h))
 · intro j hj
   rw [Finset.sum_apply]
   exact Finset.sum_eq_zero fun l _ => (B.emb l).extend_of_not_mem _
    (by rintro ⟨i,h⟩; exact hj ⟨⟨l,i⟩,h⟩)
lemma act_stack [CommSemiring K] (f:Ker c d K) (k : ∀ l,Ker (b l) d K)
  (h : ∀ l i j,f.val (B.emb l i) j=(k l).val i j)
  (u : ∀ l,(b l).I → K):
  f.act (B.stack u) = ∑ᶠ l,(k l).act (u l):=by
 rw [stack_sum,Ker.act_finsum]
 apply finsum_congr
 intro l
 have e:((B.emb l).ker K).trans f=k l:=by apply Ker.ext; funext i j; rw [Emb.ker_trans_val,h]
 rw [Emb.act_extend,e]
lemma exists_ker_stack [Field K] (hd:d.On s) (G:Gate K)
  (k : ∀ l,Ker (b l) d K) (hk : ∀ l,(k l).In G):
  ∃ f:Ker c d K,f.In G ∧ ∀ u,f.act (B.stack u) = ∑ᶠ l,(k l).act (u l):=by
 obtain ⟨f,hf,h⟩:=B.extend_ker hd G k hk
 exact ⟨f,hf,B.act_stack f k h⟩
end Box.Blocks
variable [Field K]
namespace Ker.In
variable {G:Gate K}
lemma top (k:Ker a b K):k.In ⊤:=fun _ _ => trivial
lemma zero:(0:Ker a b K).In G:=fun _ _ => G.zero
lemma delta (f:b.I → c.I) (hf:b.fmt.Morph c.fmt f) (G:Gate K):
  (Ker.delta K f hf).In G:=by
 classical
 intro i j
 rw [delta_val]
 split <;> simp
lemma id (G:Gate K) (b:Box P):(Ker.id b K).In G:=delta _ _ _
lemma emb (e:Box.Emb b c) (G:Gate K):(e.ker K).In G:=delta _ _ _
lemma transpose {k:Ker a b K} (h:k.In G):k.transpose.In G:=fun i j => h j i
lemma prod {k:Ker a b K} {l:Ker c d K} (h:k.In G) (h':l.In G):
  (k.prod l).In G:=fun _ _ => G.mul (h ..) (h' ..)
lemma pi [Finite L] {b c:L → Box P} {k : ∀ l,Ker (b l) (c l) K}
  (h : ∀ l,(k l).In G):(Ker.pi k).In G:=by
 intro i j
 let:=Fintype.ofFinite L
 rw [pi_val,finprod_eq_prod_of_fintype]
 exact G.prod (fun l _ => h l ..)
lemma trans_emb {k:Ker a b K} (h:k.In G) (e:Box.Emb b c):
  (k.trans (e.ker K)).In G:=by
 intro i j
 rw [Box.Emb.trans_ker_val]
 by_cases hj:j∈Set.range e
 · obtain ⟨j,rfl⟩:=hj
   rw [Box.Emb.extend_apply]
   exact h ..
 · rw [e.extend_of_not_mem _ hj]
   exact G.zero
lemma emb_trans {k:Ker b c K} (h:k.In G) (e:Box.Emb a b):
  ((e.ker K).trans k).In G:=by
 intro i j
 rw [Box.Emb.ker_trans_val]
 exact h ..
end Ker.In
namespace Box.Blocks
variable {b d:L → Box P} {s:Finset P}
variable [Finite L]
lemma exists_ker_stack_stack (B:Blocks s b a) (D:Blocks s d c)
  (G:Gate K) (k : ∀ l,Ker (b l) (d l) K) (hk : ∀ l,(k l).In G):
  ∃ f:Ker a c K,f.In G ∧ ∀ u,f.act (B.stack u) =
   D.stack (fun l => (k l).act (u l)):=by
 obtain ⟨f,hf,h⟩:=B.exists_ker_stack D.on G
  (fun l => (k l).trans ((D.emb l).ker K))
  (fun l => (hk l).trans_emb _)
 refine ⟨f,hf,fun u => ?_⟩
 rw [h,D.stack_sum]
 simp
end Box.Blocks
namespace Ten.IsStack
variable [Finite L] {s:Finset P} {t v:L → Ten P K} {u w:Ten P K}
lemma exists_ker (hu:IsStack s t u) (hw:IsStack s v w)
  (G:Gate K)
  (h : ∀ l, ∃ k:Ker (t l).toBox (v l).toBox K,
   k.In G∧k.act (t l).val=(v l).val):
  ∃ f:Ker u.toBox w.toBox K,f.In G∧f.act u.val=w.val:=by
 choose k hk ek using h
 obtain ⟨B,eu⟩:=hu
 obtain ⟨D,ew⟩:=hw
 obtain ⟨f,hf,H⟩:=B.exists_ker_stack_stack D G k hk
 exact ⟨f,hf,by rw [eu,ew,H,funext ek]⟩
lemma mono (hu:IsStack s t u) (hw:IsStack s v w) (h : ∀ l,t l≤v l):u≤w:=by
 obtain ⟨k,_,hk⟩:=hw.exists_ker hu ⊤ fun l => by
  obtain ⟨k,hk⟩:=h l
  exact ⟨k,Ker.In.top k,hk⟩
 exact ⟨k,hk⟩
lemma le (hu:IsStack s t u) (hw:IsStack s t w):u≤w:=
 hu.mono hw fun _ => le_rfl
omit [Finite L] in
lemma select (hu:IsStack s t u) (l:L) (G:Gate K):
  ∃ f:Ker u.toBox (t l).toBox K,f.In G∧f.act u.val=(t l).val:=by
 obtain ⟨B,h⟩:=hu
 refine ⟨((B.emb l).ker K).transpose,(Ker.In.emb _ G).transpose, ?_⟩
 funext i
 simp [h]
omit [Finite L] in
lemma le_block_sum (hu:IsStack s t u) (l:L):t l≤u:=by
 obtain ⟨k,_,hk⟩:=hu.select l ⊤
 exact ⟨k,hk⟩
end Ten.IsStack
namespace Ten
variable [Finite P] [Nonempty P]
lemma add_le {t u v w:Ten P K} (h:t≤u) (h':v≤w):t+v≤u+w:=
 (isStack_add ..).mono (isStack_add ..) (by rintro (_|_); exact h'; exact h)
lemma le_add_left (t u:Ten P K):t≤t+u:=
 (isStack_add ..).le_block_sum true
lemma le_add_right (t u:Ten P K):u≤t+u:=
 (isStack_add ..).le_block_sum false
end Ten
end
section
open BSD.H
variable {P Q K L M:Type}
variable {n:ℕ}
def hist (x:Fin n → L) (l:L):Fin (n+1):=
 ⟨Nat.card {i // x i=l},Nat.lt_succ_of_le <|
  (Nat.card_le_card_of_injective _ Subtype.val_injective).trans (Nat.card_fin n).le⟩
def histSort (x:Fin n → L) (m:L → Fin (n+1)) (hm:hist x=m):
  (Σ l,Fin (m l)) ≃ Fin n:=
 (Equiv.sigmaCongrRight (fun l =>
  (Finite.equivFinOfCardEq (congrArg Fin.val (congrFun hm l))).symm)).trans
   (Equiv.sigmaFiberEquiv x)
lemma histSort_ok (x:Fin n → L) (m:L → Fin (n+1)) (hm:hist x=m)
  (l i):x (histSort x m hm ⟨l,i⟩)=l:=
 ((Finite.equivFinOfCardEq (α:={i // x i=l}) _).symm i).property
lemma hist_sum (x:Fin n → L) [Fintype L] : ∑ l,(hist x l:ℕ)=n:=by
 simpa [Nat.card_sigma] using Nat.card_congr (histSort x _ rfl)
namespace Ten
def Iso.ofEq {t u:Ten P K} (h:t=u):Iso t u:=h ▸ Iso.refl t
def Iso.piCongr [CommMonoid K] [Finite L] [Finite M] (t:L → Ten P K) (u:M → Ten P K)
  (e:M ≃ L) (h : ∀ m,t (e m)=u m):
  Iso (Ten.pi t) (Ten.pi u):=
 (piReindex t e).trans (.ofEq (congrArg _ (funext h)))
def Iso.histogram [CommMonoid K] [Finite L] (t:L → Ten P K)
  (x:Fin n → L) (m:L → Fin (n+1)) (hm:hist x=m):
  Iso (Ten.pi fun i => t (x i)) (Ten.pi fun l => t l^(m l:ℕ)):=
 let v:=fun j:Σ l,Fin (m l) => t j.1
 (piCongr _ v (histSort x m hm) (by rintro ⟨l,i⟩; exact congrArg _ (histSort_ok ..))).trans
  (piSigma v)
abbrev WordsOf (m:L → Fin (n+1)):={x:Fin n → L // hist x=m}
lemma IsStack.histogram [CommMonoidWithZero K] [Finite L]
  {t:L → Ten P K} {s} {u} (hu:IsStack s t u) (n:ℕ):
  IsStack s (fun x:Σ m:L → Fin (n+1),WordsOf m =>
   Ten.pi fun l => t l^(x.1 l:ℕ)) (u^n):=
 ((hu.pow n).equiv (Equiv.sigmaFiberEquiv hist)).ofIso
  fun x => .histogram t x.2.1 x.1 x.2.2
def Iso.piBool [CommMonoid K] (t:Bool → Ten P K):
  Iso (Ten.pi t) (t true*t false):=
 let e:Unit⊕Unit ≃ Bool:=
  (Equiv.sumComm ..).trans Equiv.boolEquivPUnitSumPUnit.symm
 (piReindex t e).trans ((piSum _).trans (mul (piUnique _) (piUnique _)))
def Iso.histBin [CommMonoid K] (t:Bool → Ten P K)
  (x:Fin n → Bool) (j:Fin (n+1)) (hj:hist x true=j):
  Iso (Ten.pi fun i => t (x i)) (t true^(j:ℕ)*t false^(n-j)):=
 have h:(hist x false:ℕ)=n-j:=by
  have:=hist_sum x
  rw [Fintype.sum_bool,hj] at this
  omega
 (histogram t x _ rfl).trans ((piBool _).trans (.ofEq (by rw [hj,h])))
abbrev BinWord (j:Fin (n+1)):={x:Fin n → Bool // hist x true=j}
abbrev BinWords (n:ℕ):=Σ j:Fin (n+1),BinWord j
lemma isStack_add_pow [CommMonoidWithZero K] [Finite P] [Nonempty P]
  (t u:Ten P K) (n:ℕ):
  IsStack (full P) (fun x:BinWords n => t^(x.1:ℕ)*u^(n-x.1)) ((t+u)^n):=
 (((isStack_add t u).pow n).equiv (Equiv.sigmaFiberEquiv fun x => hist x true)).ofIso
  fun x => Iso.histBin (fun i => cond i t u) x.2.1 x.1 x.2.2
end Ten
namespace Box.Blocks
variable {s:Finset P} {A:L → Type} {b:(Σ l,A l) → Box P} {c:Box P}
variable (B:Blocks s b c)
def fiber (l):Blocks s (fun x => b ⟨l,x⟩) c:=
 B.reindex _ sigma_mk_injective
lemma stack_sum_fiber [AddCommMonoid K] [Finite L] [∀ l,Finite (A l)]
  (u : ∀ x,(b x).I → K):
  B.stack u = ∑ᶠ l,(B.fiber l).stack (fun a => u ⟨l,a⟩):=by
 let:=Fintype.ofFinite L
 let : ∀ l,Fintype (A l):=fun _ => Fintype.ofFinite _
 simp only [stack_sum,finsum_eq_sum_of_fintype]
 exact Fintype.sum_sigma _
end Box.Blocks
namespace Box.Blocks
variable {s:Finset P} {b:L → Box P} {c:Box P} (B:Blocks s b c)
lemma stack_reindex [Zero K] (f:M → L) (hf:Function.Injective f)
  (u : ∀ l,(b l).I → K) (h : ∀ l∉Set.range f,u l=0):
  B.stack u=(B.reindex f hf).stack (fun m => u (f m)):=by
 apply eq_stack
 · exact fun _ _ => B.stack_apply ..
 intro j hj
 by_cases hn:j∈Set.range B.index
 · obtain ⟨⟨l,i⟩,rfl⟩:=hn
   have hl:l∉Set.range f:=by
    rintro ⟨m,rfl⟩
    exact hj ⟨⟨m,i⟩,rfl⟩
   exact (B.stack_apply ..).trans (congrFun (h l hl) i)
 exact B.stack_of_not_mem _ hn
lemma exists_ker_reindex [Field K] [Finite L] (f:M → L) (hf:Function.Injective f)
  (G:Gate K):
  ∃ k:Ker c c K,k.In G ∧ ∀ u,k.act (B.stack u) =
   (B.reindex f hf).stack (fun m => u (f m)):=by
 classical
 let k:=fun l => if l∈Set.range f then Ker.id (b l) K else 0
 obtain ⟨g,hg,h⟩:=B.exists_ker_stack_stack B G k (by
  intro l; unfold k; split
  · exact Ker.In.id G _
  · exact Ker.In.zero)
 refine ⟨g,hg,fun u => ?_⟩
 rw [h,B.stack_reindex f hf]
 · refine congrArg _ (funext fun m => ?_)
   rw [show k (f m)=_ from ite_eq_left (Set.mem_range_self m),Ker.act_id]
 · intro l hl
   simp only [k,ite_eq_right hl,Ker.zero_act]
end Box.Blocks
namespace Ten.IsStack
variable [Field K] {s:Finset P} [Finite L] {t:L → Ten P K} {u w:Ten P K}
lemma exists_substack (hu:IsStack s t u) (G:Gate K)
  (f:M → L) (hf:Function.Injective f):
  ∃ k:Ker u.toBox u.toBox K,k.In G ∧
   IsStack s (fun m => t (f m)) (u.toBox.tensor (k.act u.val)):=by
 obtain ⟨B,e⟩:=hu
 obtain ⟨k,hk,h⟩:=B.exists_ker_reindex f hf G
 refine ⟨k,hk,B.reindex f hf,?_⟩
 change k.act u.val=_
 rw [e,h]
lemma mono_of_injection {v:M → Ten P K}
  (hw:IsStack s v w) (hu:IsStack s t u)
  (f:M → L) (hf:Function.Injective f) (h : ∀ m,v m≤t (f m)):w≤u:=by
 have:Finite M:=Finite.of_injective _ hf
 obtain ⟨k,_,hk⟩:=hu.exists_substack ⊤ f hf
 exact (hw.mono hk h).trans ⟨k,rfl⟩
lemma partition {A:L → Type} [∀ l,Finite (A l)]
  {t:(Σ l,A l) → Ten P K} (hu:IsStack s t u) (G:Gate K):
  ∃ k:L → Ker u.toBox u.toBox K,(∀ l,(k l).In G) ∧
   (∀ l,IsStack s (fun a => t ⟨l,a⟩)
    (u.toBox.tensor ((k l).act u.val))) ∧
   u.val = ∑ᶠ l,(k l).act u.val:=by
 obtain ⟨B,e⟩:=hu
 choose k hk ek using (fun l:L => B.exists_ker_reindex (Sigma.mk l) sigma_mk_injective G)
 refine ⟨k,hk,fun l => ⟨B.fiber l,?_⟩,?_⟩
 · change (k l).act u.val=_
   rw [e]
   exact ek l _
 · rw [e]
   exact (B.stack_sum_fiber _).trans (finsum_congr fun l => (ek l (fun i => (t i).val)).symm)
end Ten.IsStack
lemma Ten.isStack_repeat [CommMonoidWithZero K]
  {s:Finset P} (hs:s.Nonempty) (t:Ten P K) (ht:t.On s)
  (L:Type) [Finite L]:
  IsStack s (fun _:L => t) (t*diag K s L):=
 ((isStack_diag K hs L).mul_left ht).ofIso fun _ => .mulOne t
end
section
open BSD.H
variable {P Q K L M:Type}
variable [Field K]
namespace Capacity
abbrev tensor {U C J:Type} [Finite U] [Finite C] [Finite J]
  (o:P) (u:U → P) (v:U → C → J → K):Ten P K:=
 ((Box.leg o C).prod (Box.legs u fun _ => J)).tensor fun x => ∏ᶠ i,v i x.1 (x.2 i)
end Capacity
structure Capacity {P K:Type} [NormedAddCommGroup P] [Field K] (F:TF P K) (ε:ℝ) where
 U:Type
 C:Type
 J:Type
 [finU:Finite U]
 [finC:Finite C]
 [finJ:Finite J]
 [neU:Nonempty U]
 [neC:Nonempty C]
 [neJ:Nonempty J]
 L:ℕ
 u:U → P
 v:U → C → J → K
 norm (i) : ‖u i‖ = 1
 L_pos:0<L
 logL:Nat.card U*Real.log (1+L)≤ε*L
 logC:Real.log (Nat.card C)≤ε*Nat.card U*L
 cardJ:2*Nat.card J≤2^L
 high:(↑((1-ε)*Nat.card U*L*Real.log 2):WithBot ℝ)≤F (Capacity.tensor 0 u v)
namespace Capacity
noncomputable instance projection792L54p1:BsdAux.TypeOf (@finU) := @finU
noncomputable instance projection792L54p2:BsdAux.TypeOf (@finC) := @finC
noncomputable instance projection792L54p3:BsdAux.TypeOf (@finJ) := @finJ
noncomputable instance projection792L54p4:BsdAux.TypeOf (@neU) := @neU
noncomputable instance projection792L54p5:BsdAux.TypeOf (@neC) := @neC
noncomputable instance projection792L54p6:BsdAux.TypeOf (@neJ) := @neJ
variable [NormedAddCommGroup P] {F:TF P K} {ε:ℝ}
abbrev V (a:Capacity F ε):Ten P K:=tensor 0 a.u a.v
end Capacity
end
end CurveBSD.BSD.Flat
end
section
section
noncomputable section
open Filter
namespace CurveBSD.BSD.Flat
open scoped NNReal
open Filter Topology
def wbScale (r:ℝ):WithBot ℝ → WithBot ℝ:=WithBot.map (r * ·)
@[simp] theorem wbScale_bot (r):wbScale r ⊥=⊥:=rfl
@[simp] theorem wbScale_coe (r x:ℝ):wbScale r x=(↑(r*x)):=rfl
@[simp] theorem wbScale_zero (r):wbScale r 0=0:=
 (wbScale_coe r 0).trans (by simp [← WithBot.coe_mul, ← WithBot.coe_add])
@[simp] theorem wbScale_eq_bot (r x):wbScale r x=⊥ ↔ x=⊥:=by
 induction x <;> simp [← WithBot.coe_mul, ← WithBot.coe_add]
lemma wbScale_add (r x y):wbScale r (x+y)=wbScale r x+wbScale r y:=by
 induction x <;> induction y <;> simp [← WithBot.coe_mul, ← WithBot.coe_add,mul_add]
lemma wbScale_mul (r s x):wbScale (r*s) x=wbScale r (wbScale s x):=by
 induction x <;> simp [← WithBot.coe_mul, ← WithBot.coe_add,mul_assoc]
@[simp] theorem wbScale_one (x):wbScale 1 x=x:=by induction x <;> simp [← WithBot.coe_mul, ← WithBot.coe_add]
lemma wbScale_mono {r} (hr:0≤r):Monotone (wbScale r):=by
 intro x y
 induction x <;> induction y <;> simp [← WithBot.coe_mul, ← WithBot.coe_add]
 exact fun h => mul_le_mul_of_nonneg_left h hr
lemma wbScale_le {r} (hr:0<r) (x y):wbScale r x≤wbScale r y ↔ x≤y:=by
 induction x <;> induction y <;> simp [← WithBot.coe_mul, ← WithBot.coe_add,hr]
def wbScaleIso (r:ℝ) (hr:0<r):WithBot ℝ ≃o WithBot ℝ where
 toFun:=wbScale r
 invFun:=wbScale r⁻¹
 left_inv x:=by simp [← WithBot.coe_mul, ← WithBot.coe_add, ← wbScale_mul,hr.ne']
 right_inv x:=by simp [← WithBot.coe_mul, ← WithBot.coe_add, ← wbScale_mul,hr.ne']
 map_rel_iff':=wbScale_le hr ..
lemma continuous_wbScale {r} (hr:0<r):Continuous (wbScale r):=
 (wbScaleIso r hr).continuous
def wbExpFun (x:WithBot ℝ):ℝ≥0:=x.recBotCoe 0 (fun a => ⟨Real.exp a,(Real.exp_pos a).le⟩)
@[simp] lemma wbExpFun_bot:wbExpFun ⊥=0:=rfl
@[simp] lemma wbExpFun_coe (a:ℝ):wbExpFun (↑a)=⟨Real.exp a,(Real.exp_pos a).le⟩:=rfl
def wbExp:WithBot ℝ ≃o ℝ≥0 where
 toFun:=wbExpFun
 invFun y:=if y=0 then ⊥ else (Real.log y:WithBot ℝ)
 left_inv x:=by
  induction x with
  | bot => simp [← WithBot.coe_mul, ← WithBot.coe_add]
  | coe x =>
    have hx:wbExpFun (x:WithBot ℝ)≠0:=(show 0<wbExpFun (x:WithBot ℝ) from Real.exp_pos x).ne'
    simp only [if_neg hx]
    exact congrArg (fun r:ℝ => (r:WithBot ℝ)) (Real.log_exp x)
 right_inv y:=by
  by_cases hy:y=0
  · subst y; simp [← WithBot.coe_mul, ← WithBot.coe_add]
  · simp [← WithBot.coe_mul, ← WithBot.coe_add,hy,Real.exp_log (show 0<(y:ℝ) by positivity)]
    rfl
 map_rel_iff':=by
  intro x y
  induction x <;> induction y
  · exact iff_of_true le_rfl le_rfl
  · rename_i y
    exact iff_of_true (show 0≤wbExpFun (y:WithBot ℝ) from (Real.exp_pos y).le) bot_le
  · rename_i x
    exact iff_of_false (not_le.mpr (show 0<wbExpFun (x:WithBot ℝ) from Real.exp_pos x)) (not_le.mpr (WithBot.bot_lt_coe x))
  · rename_i x y
    exact Real.exp_le_exp.trans WithBot.coe_le_coe.symm
@[simp] theorem wbExp_bot:wbExp ⊥=0:=rfl
@[simp] theorem wbExp_coe (x:ℝ):(wbExp x:ℝ)=Real.exp x:=rfl
@[simp] theorem wbExp_zero:wbExp 0=1:=NNReal.eq Real.exp_zero
@[simp] theorem wbExp_add (x y):wbExp (x+y)=wbExp x*wbExp y:=by
 induction x <;> induction y <;> simp [← WithBot.coe_mul, ← WithBot.coe_add]
 exact NNReal.eq (Real.exp_add ..)
@[simp] theorem wbExp_eq_zero (x):wbExp x=0 ↔ x=⊥:=by rw [← wbExp_bot,wbExp.injective.eq_iff]
lemma wbExp_log {y:ℝ} (hy:0<y):
  (wbExp (Real.log y):ℝ)=y:=Real.exp_log hy
scoped instance:ContinuousAdd (WithBot ℝ) where
 continuous_add:=by
  have h:Continuous (fun p:WithBot ℝ×WithBot ℝ => wbExp.symm (wbExp p.1*wbExp p.2)):=
   wbExp.symm.continuous.comp ((wbExp.continuous.comp continuous_fst).mul
    (wbExp.continuous.comp continuous_snd))
  simpa only [← wbExp_add,OrderIso.symm_apply_apply] using h
def lse {L:Type*} [Finite L] (w:ℝ) (f:L → WithBot ℝ):WithBot ℝ:=
 letI:=Fintype.ofFinite L
 if 0<w then wbScale w (wbExp.symm (∑ᶠ l,wbExp (wbScale w⁻¹ (f l))))
 else Finset.univ.sup f
variable {L:Type*} [Finite L] {w:ℝ}
def wbExpScaled (w:ℝ) (hw:0<w):WithBot ℝ ≃o ℝ≥0:=
 (wbScaleIso w hw).symm.trans wbExp
@[simp] theorem wbExpScaled_bot (hw:0<w):wbExpScaled w hw ⊥=0:=rfl
@[simp] theorem wbExpScaled_zero (hw:0<w):wbExpScaled w hw 0=1:=by
 change wbExp (wbScale w⁻¹ 0)=_
 simp [← WithBot.coe_mul, ← WithBot.coe_add]
lemma wbExpScaled_add (hw:0<w) (x y):wbExpScaled w hw (x+y) =
  wbExpScaled w hw x*wbExpScaled w hw y:=by
 change wbExp (wbScale _ _)=_
 rw [wbScale_add,wbExp_add]
 rfl
lemma wbExpScaled_lse (hw:0<w) (f:L → WithBot ℝ):
  wbExpScaled w hw (lse w f) = ∑ᶠ l,wbExpScaled w hw (f l):=by
 rw [lse,ite_eq_left hw]
 exact (wbExpScaled w hw).apply_symm_apply _
lemma lse_nonpos_le (hw:w≤0) (f:L → WithBot ℝ) (x):
  lse w f≤x ↔ ∀ l,f l≤x:=by simp [← WithBot.coe_mul, ← WithBot.coe_add,lse,hw.not_gt]
@[simp] theorem lse_zero_le (f:L → WithBot ℝ) (x):
  lse 0 f≤x ↔ ∀ l,f l≤x:=lse_nonpos_le le_rfl f x
lemma le_lse (w) (f:L → WithBot ℝ) (l):f l≤lse w f:=by
 by_cases hw:0<w
 · let:=Fintype.ofFinite L
   rw [← (wbExpScaled w hw).le_iff_le,wbExpScaled_lse,finsum_eq_sum_of_fintype]
   exact Finset.single_le_sum (f:=fun i => wbExpScaled w hw (f i)) (by simp [← WithBot.coe_mul, ← WithBot.coe_add])
    (Finset.mem_univ l)
 · exact (lse_nonpos_le (not_lt.mp hw) _ _).mp le_rfl l
lemma lse_mono (w) {f g:L → WithBot ℝ} (h : ∀ l,f l≤g l):
  lse w f≤lse w g:=by
 by_cases hw:0<w
 · let:=Fintype.ofFinite L
   rw [← (wbExpScaled w hw).le_iff_le,wbExpScaled_lse,wbExpScaled_lse,
    finsum_eq_sum_of_fintype,finsum_eq_sum_of_fintype]
   exact Finset.sum_le_sum fun l _ => (wbExpScaled w hw).monotone (h l)
 · exact (lse_nonpos_le (not_lt.mp hw) _ _).mpr fun l => (h l).trans (le_lse _ _ l)
lemma wbExpScaled_log_nat (hw:0<w) {n:ℕ} (hn:n≠0):
  wbExpScaled w hw (↑(w*Real.log n))=n:=by
 change wbExp (wbScale w⁻¹ (↑(w*Real.log n)))=_
 rw [wbScale_coe,inv_mul_cancel_left₀ hw.ne']
 exact NNReal.eq ((wbExp_log (by positivity)).trans (NNReal.coe_natCast n).symm)
lemma lse_const (L:Type*) [Finite L] [Nonempty L] (hw:0≤w) (x):
  lse w (fun _:L => x)=x + ↑(w*Real.log (Nat.card L)):=by
 rcases hw.eq_or_lt with h | h
 · subst w
   simp only [zero_mul,WithBot.coe_zero,add_zero]
   exact le_antisymm ((lse_zero_le ..).mpr fun _ => le_rfl) (le_lse _ (fun _:L => x) Classical.ofNonempty)
 let:=Fintype.ofFinite L
 apply (wbExpScaled w h).injective
 rw [wbExpScaled_lse,wbExpScaled_add,wbExpScaled_log_nat h Nat.card_pos.ne',
  finsum_eq_sum_of_fintype]
 simp [← WithBot.coe_mul, ← WithBot.coe_add,Nat.card_eq_fintype_card,mul_comm]
lemma lse_le (hw:0≤w) {f:L → WithBot ℝ} {x} (h : ∀ l,f l≤x):
  lse w f≤x + ↑(w*Real.log (Nat.card L)):=by
 cases isEmpty_or_nonempty L
 · by_cases hw:0<w
   · let:=Fintype.ofFinite L
     rw [← (wbExpScaled w hw).le_iff_le,wbExpScaled_lse,finsum_eq_sum_of_fintype]
     simp [← WithBot.coe_mul, ← WithBot.coe_add]
   · exact (lse_nonpos_le (not_lt.mp hw) _ _).mpr isEmptyElim
 · rw [← lse_const _ hw]
   exact lse_mono _ h
end CurveBSD.BSD.Flat
end
end
end
noncomputable section
section
open Filter
namespace CurveBSD.BSD.Flat
open BSD.H
variable {P Q K L M:Type}
open Filter Topology
variable [Field K]
namespace LogVal
variable (v:LogVal K)
def pull [Field L] (f:L →+* K):LogVal L where
 toFun x:=v (f x)
 map_zero:=by simp
 map_one:=by simp
 map_mul:=by simp
 map_add_le_max x y:=by simp only [map_add]; exact v.map_add_le_max _ _
@[simp] theorem pull_apply [Field L] (f:L →+* K) (x):
  v.pull f x=v (f x):=rfl
def scale (r:ℝ) (hr:0<r):LogVal K where
 toFun x:=wbScale r (v x)
 map_zero:=by simp
 map_one:=by simp
 map_mul:=by simp [wbScale_add]
 map_add_le_max x y:=by
  rw [← (wbScale_mono hr.le).map_max]
  exact wbScale_mono hr.le (v.map_add_le_max x y)
@[simp] theorem scale_apply (r:ℝ) (hr:0<r) (x):
  v.scale r hr x=wbScale r (v x):=rfl
lemma ratio_le {x y:K} (h:v x≤v y):v (y⁻¹*x)≤0:=
 calc
  _=v y⁻¹+v x:=v.map_mul ..
  _≤v y⁻¹+v y:=by gcongr
  _≤0:=by
   by_cases hy:y=0
   · simp [hy]
   · rw [← v.map_mul,inv_mul_cancel₀ hy,v.map_one]
def gate:Gate K where
 has x:=v x≤0
 zero_mem:=by simp
 one_mem:=by simp
 mul_mem hx hy:=by rw [map_mul]; exact add_nonpos hx hy
 ratio_mem _ _:=(le_total ..).imp v.ratio_le v.ratio_le
@[simp] theorem mem_gate (x:K):x∈v.gate ↔ v x≤0:=Iff.rfl
lemma trivial_le (x:K):trivial K x≤0:=by
 by_cases h:x=0
 · simp [h]
 · exact (trivial_of_ne h).le
@[simp] theorem scale_trivial (r:ℝ) (hr:0<r):
  (trivial K).scale r hr=trivial K:=
 ext fun x => by
  by_cases h:x=0
  · simp [h]
  · simp [trivial_of_ne h]
end LogVal
namespace Ten
section
variable [Field L] (f:K →+* L)
@[simp] theorem mapCoeff_nz (t:Ten P K):(t.mapCoeff f).NZ ↔ t.NZ:=by
 rw [nz_iff,nz_iff]
 exact exists_congr fun i => show f (t.val i)≠0 ↔ _ by simp
@[simp] theorem mapCoeff_mul (t u:Ten P K):
  (t*u).mapCoeff f=t.mapCoeff f*u.mapCoeff f:=
 congrArg (t*u).tensor (funext fun _ => f.map_mul ..)
@[simp] theorem mapCoeff_wire (p q:P) (I:Type) [Finite I]:
  (wire K p q I).mapCoeff f=wire L p q I:=by
 classical
 apply congrArg (wire K p q I).tensor (show
  (fun i => f ((wire K p q I).val i))=(wire L p q I).val from _)
 funext
 rw [wire_val,wire_val]
 split <;> simp
end
end Ten
namespace TF
variable (F:TF P K)
def pull (f:Q → P):TF Q K where
 toFun t:=F (t.push f)
 logVal:=F.logVal
 ne_bot_iff _:=F.ne_bot_iff _
 scalar:=by simp
 mul:=by simp
 act_le k h u:=F.act_le (k.push f) h u
 sumControl s:=by
  classical
  obtain ⟨C,h⟩:=F.sumControl (s.image f)
  refine ⟨C,fun b hb => h (b.push f) ?_⟩
  exact Format.On.map hb fun _ hx => Finset.mem_image_of_mem f hx
@[simp] theorem pull_apply (f:Q → P) (t):F.pull f t=F (t.push f):=rfl
@[simp] theorem pull_real (f:Q → P) (t):(F.pull f).real t=F.real (t.push f):=rfl
@[simp] theorem pull_logVal (f:Q → P):(F.pull f).logVal=F.logVal:=rfl
@[simp] theorem pull_dist (f:Q → P) (x y):
  (F.pull f).dist x y=F.dist (f x) (f y):=by simp [dist]
@[simp] theorem pull_id:F.pull id=F:=by apply TF.ext; intro t; simp
@[simp] theorem pull_pull {R:Type} (f:Q → P) (g:R → Q):
  (F.pull f).pull g=F.pull (fun x => f (g x)):=by apply TF.ext; intro t; simp
lemma continuous_pull (f:Q → P):
  Continuous (fun F:TF P K => F.pull f):=
 continuous_iff.mpr fun _ => continuous_apply _
section
variable [Field L]
def pullCoeff (f:L →+* K):TF P L where
 toFun t:=F (t.mapCoeff f)
 logVal:=F.logVal.pull f
 ne_bot_iff t:=(F.ne_bot_iff _).trans (t.mapCoeff_nz f)
 scalar x:=F.scalar (f x)
 mul:=by simp
 act_le {b c} k h u:=by
  rw [show ((c.tensor (k.act u)).mapCoeff f) =
   c.tensor ((k.map f).act (fun i => f (u i))) from
    congrArg _ (funext fun j => (k.map_act f u j).symm)]
  exact F.act_le _ h _
 sumControl s:=by
  obtain ⟨C,h⟩:=F.sumControl s
  refine ⟨C,fun b hb u v => ?_⟩
  rw [show (b.tensor (u+v)).mapCoeff f =
   b.tensor ((fun i => f (u i))+fun i => f (v i)) from
    congrArg _ (funext fun i => f.map_add (u i) (v i))]
  exact h b hb _ _
@[simp] theorem pullCoeff_apply (f:L →+* K) (t):
  F.pullCoeff f t=F (t.mapCoeff f):=rfl
@[simp] theorem pullCoeff_real (f:L →+* K) (t):
  (F.pullCoeff f).real t=F.real (t.mapCoeff f):=rfl
@[simp] theorem pullCoeff_logVal (f:L →+* K):
  (F.pullCoeff f).logVal=F.logVal.pull f:=rfl
@[simp] theorem pullCoeff_dist (f:L →+* K) (x y):
  (F.pullCoeff f).dist x y=F.dist x y:=by simp [dist]
lemma continuous_pullCoeff (f:L →+* K):
  Continuous (fun F:TF P K => F.pullCoeff f):=
 continuous_iff.mpr fun _ => continuous_apply _
end
def scale (r:ℝ) (hr:0<r):TF P K where
 toFun t:=wbScale r (F t)
 logVal:=F.logVal.scale r hr
 ne_bot_iff t:=by rw [Ne,wbScale_eq_bot]; exact F.ne_bot_iff _
 scalar x:=congrArg _ (F.scalar x)
 mul:=by simp [wbScale_add]
 act_le k h u:=wbScale_mono hr.le <| F.act_le k (fun i j =>
  (wbScale_le hr ..).mp (by rw [wbScale_zero]; exact h i j)) u
 sumControl s:=by
  obtain ⟨C,h⟩:=F.sumControl s
  refine ⟨r*C,fun b hb u v => ?_⟩
  rw [← (wbScale_mono hr.le).map_max,← wbScale_coe,← wbScale_add]
  exact wbScale_mono hr.le (h _ hb u v)
section
variable (r:ℝ) (hr:0<r)
@[simp] theorem scale_apply (t):F.scale r hr t=wbScale r (F t):=rfl
@[simp] theorem scale_logVal:(F.scale r hr).logVal=F.logVal.scale r hr:=rfl
@[simp] theorem scale_real (t):(F.scale r hr).real t=r*F.real t:=by
 unfold real
 rw [scale_apply]
 cases F t <;> simp [-WithBot.coe_mul]
@[simp] theorem scale_dist (x y):(F.scale r hr).dist x y=r*F.dist x y:=by
 simp [dist,mul_div_assoc]
@[simp] theorem scale_width (s):(F.scale r hr).width s=r*F.width s:=by
 simp [width,mul_div_assoc]
lemma continuous_scale:Continuous (fun F:TF P K => F.scale r hr):=
 continuous_iff.mpr fun _ => (continuous_wbScale hr).comp (continuous_apply _)
end
@[simp] theorem scale_one:F.scale 1 zero_lt_one=F:=by apply TF.ext; intro t; simp
lemma scale_scale {r s:ℝ} (hr:0<r) (hs:0<s):
  (F.scale s hs).scale r hr=F.scale (r*s) (mul_pos hr hs):=by
 apply TF.ext; intro t; simp [wbScale_mul]
@[simp] theorem pull_triv (f:Q → P):(F.pull f).Triv ↔ F.Triv := .rfl
lemma Triv.scale {F:TF P K} (h:F.Triv) (r) (hr:0<r):
  (F.scale r hr).Triv:=by unfold Triv at *; simp [h]
lemma Triv.monotone {F:TF P K} (h:F.Triv):Monotone F:=by
 rintro t u ⟨k,hk⟩
 change F (t.toBox.tensor t.val)≤_
 rw [← hk]
 exact F.act_le k (fun _ _ => by rw [h]; exact LogVal.trivial_le _) _
lemma apply_mk_congr {b:Box P} {u v:b.I → K} (h:u=v):
  F (b.tensor u)=F (b.tensor v):=by rw [h]
@[simp] theorem apply_zero:F 0=⊥:=F.eq_bot_iff _ |>.mpr Ten.not_zero_nz
@[simp] theorem apply_one:F 1=0:=(F.scalar 1).trans F.logVal.map_one
lemma real_one:F.real 1=0:=by simp [real, ← WithBot.coe_zero]
lemma real_mul {t u:Ten P K} (ht:t.NZ) (hu:u.NZ):
  F.real (t*u)=F.real t+F.real u:=by
 apply WithBot.coe_eq_coe.mp
 rw [F.coe_real (ht.mul hu),WithBot.coe_add,F.coe_real ht,F.coe_real hu,F.mul]
section
variable {a b c:Box P}
lemma emb_ker_mem (e:Box.Emb b c) (i j):
  F.logVal ((e.ker K).val i j)≤0:=by
 classical
 rw [Box.Emb.ker_val]
 split <;> simp
lemma apply_extend (e:Box.Emb b c) (u:b.I → K):
  F (c.tensor (e.extend u))=F (b.tensor u):=by
 apply le_antisymm
 · rw [← e.ker_act]
   exact F.act_le _ (F.emb_ker_mem e) _
 · have:=F.act_le (e.ker K).transpose (fun i j => F.emb_ker_mem e j i) (e.extend u)
   rwa [show (e.ker K).transpose.act (e.extend u)=u by funext; simp] at this
lemma read_le (v:c.I → K) (f:b.I → c.I) (hf:b.fmt.Morph c.fmt f):
  F (b.tensor fun i => v (f i))≤F (c.tensor v):=by
 classical
 rw [show (fun i => v (f i))=(Ker.delta K f hf).transpose.act v by funext; simp]
 exact F.act_le _ (fun i j => by rw [Ker.transpose_val,Ker.delta_val]; split <;> simp) _
lemma entry_le (t:Ten P K) (i:t.I):F.logVal (t.val i)≤F t:=by
 rw [← F.scalar]
 exact F.read_le (b:=Box.unit P) t.val (fun _ => i) (fun _ _ _ _ => t.fmt.refl ..)
end
lemma Triv.nonneg {F:TF P K} (h:F.Triv) {t:Ten P K} (ht:t.NZ):0≤F t:=by
 obtain ⟨i,hi⟩:=t.nz_iff.mp ht
 have:=F.entry_le t i
 rwa [h,LogVal.trivial_of_ne hi] at this
lemma iso_le {t u:Ten P K} (e:Ten.Iso t u):F t≤F u:=by
 change F (t.toBox.tensor t.val)≤_
 rw [← e.act]
 exact F.act_le _ (fun i j => F.emb_ker_mem e.toEmb j i) _
lemma iso {t u:Ten P K} (e:Ten.Iso t u):F t=F u:=
 le_antisymm (F.iso_le e) (F.iso_le e.symm)
@[simp] theorem apply_smul (x:K) (t:Ten P K):
  F (x•t)=F.logVal x+F t:=
 (F.iso (Ten.Iso.scalarMul x t).symm).trans (by simp)
lemma pi [Finite L] (t:L → Ten P K):F (Ten.pi t) = ∑ᶠ l,F (t l):=by
 revert t
 suffices ∀ (_:Finite L) (t:L → Ten P K),F (Ten.pi t) = ∑ᶠ l,F (t l) from this _
 induction L using Finite.induction_empty_option with
 | @of_equiv A B e ih =>
   intro h t
   have:Finite A:=Finite.of_equiv B e.symm
   rw [F.iso (Ten.Iso.piReindex t e),ih]
   exact finsum_comp_equiv e (f:=fun l => F (t l))
 | h_empty =>
   intro _ t
   rw [F.iso (Ten.Iso.piEmpty t)]
   simp [finsum_eq_sum_of_fintype]
 | h_option ih =>
   intro _ t
   rw [F.iso (Ten.Iso.piOption t),F.mul,ih]
   simp only [finsum_eq_sum_of_fintype,Fintype.sum_option]
lemma real_pi [Finite L] (t:L → Ten P K) (ht : ∀ l,(t l).NZ):
  F.real (Ten.pi t) = ∑ᶠ l,F.real (t l):=by
 let:=Fintype.ofFinite L
 apply WithBot.coe_eq_coe.mp
 simp only [finsum_eq_sum_of_fintype,WithBot.coe_sum,F.coe_real ((Ten.pi_nz t).mpr ht),
  F.pi,fun l => F.coe_real (ht l)]
lemma pow (t:Ten P K) (n:ℕ):F (t^n)=n•F t:=
 (F.pi (fun _:Fin n => t)).trans (by simp [finsum_eq_sum_of_fintype])
lemma real_pow (t:Ten P K) (n:ℕ):F.real (t^n)=n*F.real t:=by
 by_cases ht:t.NZ
 · exact (F.real_pi (fun _:Fin n => t) (fun _ => ht)).trans
    (by simp [finsum_eq_sum_of_fintype])
 by_cases hn:n=0
 · simp [hn,real,F.pow, ← WithBot.coe_zero]
 · rw [F.real_eq_zero ht,F.real_eq_zero (t:=t^n) (by simp [ht,hn]),mul_zero]
end TF
end CurveBSD.BSD.Flat
end
namespace CurveBSD.BSD.Flat
section
open BSD.H
variable {P Q K L M:Type}
variable {s:Finset P}
lemma log_two_pos:0<Real.log 2:=Real.log_pos (by norm_num)
lemma log_card_nonneg (L:Type*):0≤Real.log (Nat.card L):=by
 rcases Nat.eq_zero_or_pos (Nat.card L) with e|h
 · simp [e]
 · exact Real.log_nonneg (by exact_mod_cast h)
namespace Ten
section
variable [CommMonoidWithZero K]
def Iso.piOne (P K L:Type) [CommMonoidWithZero K] [Finite L]:
  Iso (Ten.pi (fun _:L => (1:Ten P K))) 1:=
 ⟨⟨Equiv.ofUnique (α:=L → Unit) (β:=Unit),iff_of_true trivial (fun _ => trivial)⟩,
  fun _ => (finprod_one (M:=K) (α:=L)).symm⟩
@[simp] theorem diag_const (s:Finset P) (L:Type) [Finite L] (l):
  (diag K s L).val (fun _ => l)=1:=by classical rw [diag_val,ite_eq_left ⟨l,rfl⟩]
variable [Nontrivial K]
@[simp] theorem diag_nz (s:Finset P) (L:Type) [Finite L] [Nonempty L]:
  (diag K s L).NZ:=(nz_iff _).mpr ⟨fun _ => Classical.ofNonempty,by rw [diag_const]; exact one_ne_zero⟩
lemma diag_nz_iff (s:Finset P) (L:Type) [Finite L]:
  (diag K s L).NZ ↔ Nonempty L:=by
 classical
 refine ⟨fun h => ?_,fun _ => diag_nz _ _⟩
 obtain ⟨i,h⟩:=(nz_iff _).mp h
 rw [diag_val] at h
 split at h
 · exact ⟨‹∃ _,_›.choose⟩
 · contradiction
lemma wire_nz_iff (p q:P) (L:Type) [Finite L]:
  (wire K p q L).NZ ↔ Nonempty L:=by
 classical
 rw [(isStack_wire K p q L).nz_iff]
 simp
@[simp] theorem wire_nz (p q:P) (L:Type) [Finite L] [Nonempty L]:(wire K p q L).NZ:=
 (wire_nz_iff ..).mpr inferInstance
end
end Ten
namespace TF
variable [Field K] (F:TF P K)
lemma real_le {t u:Ten P K} (ht:t.NZ) (h:F t≤F u):F.real t≤F.real u:=by
 have hu:=(F.ne_bot_iff u).mp (ne_bot_of_le_ne_bot ((F.ne_bot_iff t).mpr ht) h)
 rwa [← WithBot.coe_le_coe,F.coe_real ht,F.coe_real hu]
lemma gate_le {t u:Ten P K}
  (h : ∃ f:Ker u.toBox t.toBox K,f.In F.logVal.gate∧f.act u.val=t.val):
  F t≤F u:=by
 obtain ⟨f,hf,e⟩:=h
 change F (t.tensor t.val)≤_
 rw [← e]
 exact F.act_le _ hf _
section
variable [Finite L] {t:L → Ten P K} {u v:Ten P K}
lemma stack_le (hu:Ten.IsStack s t u) (hv:Ten.IsStack s t v):F u≤F v:=
 F.gate_le (hv.exists_ker hu _ fun _ => ⟨_,Ker.In.id _ _,by simp⟩)
lemma stack_eq (hu:Ten.IsStack s t u) (hv:Ten.IsStack s t v):F u=F v:=
 le_antisymm (F.stack_le hu hv) (F.stack_le hv hu)
lemma stack_le_of_subset {s':Finset P} (hu:Ten.IsStack s t u)
  (hv:Ten.IsStack s' t v) (e:s⊆s'):F u≤F v:=by
 apply F.gate_le
 obtain ⟨B,eu⟩:=hu
 obtain ⟨D,ev⟩:=hv
 obtain ⟨k,hk,h⟩:=D.exists_ker_stack (B.on.mono e) F.logVal.gate
  (fun l => (B.emb l).ker K) (fun _ => Ker.In.emb _ _)
 refine ⟨k,hk,?_⟩
 rw [ev,h,eu,B.stack_sum]
 simp
lemma substack_le (hv:Ten.IsStack s t v) (f:M ↪ L)
  (hu:Ten.IsStack s (fun m => t (f m)) u):F u≤F v:=by
 have:Finite M:=Finite.of_injective _ f.injective
 obtain ⟨k,hk,h⟩:=hv.exists_substack F.logVal.gate f f.injective
 exact (F.stack_le hu h).trans (F.act_le _ hk _)
end
section
variable (s:Finset P) (L:Type) [Finite L] [Nonempty L]
lemma diag_nonneg:0≤F (Ten.diag K s L):=by
 let u:L:=Classical.ofNonempty
 have h:=F.entry_le (Ten.diag K s L) (fun _ => u)
 rw [Ten.diag_const (K:=K) s L u,F.logVal.map_one] at h
 exact h
lemma diag_small (hs:(s:Set P).Subsingleton):
  F (Ten.diag K s L)=0:=by
 classical
 refine le_antisymm ?_ (F.diag_nonneg ..)
 rw [← F.apply_one]
 change F ((Ten.diag K s L).tensor (Ten.diag K s L).val)≤_
 have e:(Ten.diag K s L).val=fun _ => 1:=by
  funext x
  rw [Ten.diag_val,ite_eq_left]
  have:Subsingleton s:=hs.coe_sort
  cases isEmpty_or_nonempty s
  · exact ⟨Classical.ofNonempty,funext isEmptyElim⟩
  · exact ⟨x Classical.ofNonempty,funext fun _ => congrArg x (Subsingleton.elim ..)⟩
 rw [e]
 exact F.read_le (1:Ten P K).val (fun _ => ()) (fun _ _ _ _ => trivial)
lemma real_diag_small (hs:(s:Set P).Subsingleton):
  F.real (Ten.diag K s L)=0:=
 WithBot.coe_eq_coe.mp ((F.coe_real (Ten.diag_nz _ _)).trans (F.diag_small s L hs))
lemma width_nonneg:0≤F.width s:=by
 refine div_nonneg ?_ log_two_pos.le
 rw [← WithBot.coe_le_coe,F.coe_real (Ten.diag_nz _ _)]
 exact F.diag_nonneg ..
lemma width_small (hs:(s:Set P).Subsingleton):F.width s=0:=by
 rw [width,real_diag_small _ _ _ hs,zero_div]
end
@[simp] theorem width_empty:F.width ∅ = 0:=F.width_small _ (by simp)
@[simp] theorem width_singleton (p:P):F.width {p}=0:=F.width_small _ (by simp)
lemma width_mono:Monotone F.width:=by
 intro s t h
 rcases s.eq_empty_or_nonempty with rfl|hs
 · simpa using F.width_nonneg t
 exact div_le_div_of_nonneg_right (F.real_le (Ten.diag_nz _ _)
  (F.stack_le_of_subset (Ten.isStack_diag K hs Bool)
   (Ten.isStack_diag K (hs.mono h) Bool) h)) log_two_pos.le
end TF
lemma embedding_of_card_le {α β:Type*} [Finite α] [Finite β]
  (h:Nat.card α≤Nat.card β):Nonempty (α ↪ β):=by
 let:=Fintype.ofFinite α
 let:=Fintype.ofFinite β
 exact Function.Embedding.nonempty_of_card_le (by simpa [Nat.card_eq_fintype_card] using h)
lemma eq_zero_of_nat_bound {x b:ℝ} (h : ∀ n:ℕ, |n*x| ≤ b):x=0:=by
 by_contra hx
 obtain ⟨n,hn⟩:=exists_nat_gt (b / |x|)
 have he:=h n
 rw [abs_mul,abs_of_nonneg (by positivity:(0:ℝ)≤n)] at he
 exact ((div_lt_iff₀ (by positivity)).mp hn).not_ge he
private theorem sandwich {x y t w : ℝ} (hy : 0 ≤ y) (ht : 0 < t) (hw : 0 ≤ w)
    (lo : ∀ m n : ℕ, m * t ≤ n * y → m * (w*t) ≤ n * x)
    (hi : ∀ m n : ℕ, n * y ≤ m * t → n * x ≤ m * (w*t)) :
    x = w*y := by
  apply sub_eq_zero.mp
  refine eq_zero_of_nat_bound (b := w*t) fun n => ?_
  let m := ⌊n*y/t⌋₊
  have ha : (m:ℝ) * t ≤ n*y := (le_div_iff₀ ht).mp (Nat.floor_le (by positivity))
  have hb : n*y ≤ ((m:ℝ)+1)*t := (div_le_iff₀ ht).mp (Nat.lt_floor_add_one _).le
  have hlo := lo _ _ ha
  have hhi := hi (m+1) n (by simpa)
  push_cast at hhi
  exact abs_le.mpr ⟨by linarith only [hlo,mul_le_mul_of_nonneg_left hb hw],
    by linarith only [hhi,mul_le_mul_of_nonneg_left ha hw]⟩
namespace TF
variable [Field K] (F:TF P K)
private lemma diag_sandwich (hs:s.Nonempty)
  (L M:Type) [Finite L] [Finite M] [Nonempty L] [Nonempty M] (m n:ℕ)
  (h:m*Real.log (Nat.card L)≤n*Real.log (Nat.card M)):
  m*F.real (Ten.diag K s L)≤n*F.real (Ten.diag K s M):=by
 rw [← real_pow,← real_pow]
 have hL:=Nat.card_pos (α:=L)
 have hM:=Nat.card_pos (α:=M)
 have e:(Nat.card L:ℝ)^m≤(Nat.card M:ℝ)^n:=by
  rwa [← Real.log_le_log_iff (by positivity) (by positivity),Real.log_pow,Real.log_pow]
 have ec:Nat.card (Fin m → L)≤Nat.card (Fin n → M):=by
  simp only [Nat.card_fun,Nat.card_fin]
  exact_mod_cast e
 obtain ⟨f⟩:=embedding_of_card_le ec
 exact F.real_le ((Ten.diag_nz _ _).pow m) <|
  F.substack_le (((Ten.isStack_diag K hs M).pow n).ofIso (fun _ => .piOne P K _)) f
   (((Ten.isStack_diag K hs L).pow m).ofIso (fun _ => .piOne P K _))
lemma real_diag (s:Finset P) (L:Type) [Finite L]:
  F.real (Ten.diag K s L)=F.width s*Real.log (Nat.card L):=by
 cases isEmpty_or_nonempty L
 · rw [real_eq_zero _ (by simp [Ten.diag_nz_iff]; assumption)]
   simp
 rcases s.eq_empty_or_nonempty with rfl|hs
 · rw [width_empty,zero_mul]
   exact F.real_diag_small _ _ (by simp)
 have h2:Real.log (Nat.card Bool)=Real.log 2:=by simp [Nat.card_eq_fintype_card]
 have he:F.width s*Real.log 2=F.real (Ten.diag K s Bool):=
  div_mul_cancel₀ _ log_two_pos.ne'
 apply sandwich (log_card_nonneg _) log_two_pos (F.width_nonneg s)
 · intro m n h; rw [he]
   exact F.diag_sandwich hs _ _ _ _ (by rwa [h2])
 · intro m n h; rw [he]
   exact F.diag_sandwich hs _ _ _ _ (by rwa [h2])
lemma diag (s:Finset P) (L:Type) [Finite L] [Nonempty L]:
  F (Ten.diag K s L) = ↑(F.width s*Real.log (Nat.card L)):=by
 rw [← real_diag,F.coe_real (Ten.diag_nz _ _)]
lemma width_pair [DecidableEq P] (p q:P):F.width {p,q}=F.dist p q:=by
 unfold width dist real
 rw [F.stack_eq (Ten.isStack_diag K (by simp:({p,q}:Finset P).Nonempty) Bool)
  (Ten.isStack_wire K p q Bool)]
lemma real_wire (p q:P) (L:Type) [Finite L]:
  F.real (Ten.wire K p q L)=F.dist p q*Real.log (Nat.card L):=by
 classical
 rw [← width_pair, ← real_diag]
 unfold real
 rw [F.stack_eq (Ten.isStack_wire K p q L) (Ten.isStack_diag K (by simp) L)]
lemma wire (p q:P) (L:Type) [Finite L] [Nonempty L]:
  F (Ten.wire K p q L) = ↑(F.dist p q*Real.log (Nat.card L)):=by
 rw [← real_wire,F.coe_real (Ten.wire_nz _ _ _)]
lemma dist_nonneg (p q:P):0≤F.dist p q:=by
 classical rw [← width_pair]; exact F.width_nonneg _
@[simp] theorem dist_self (p:P):F.dist p p=0:=by
 classical rw [← width_pair]; simp
lemma dist_comm (p q:P):F.dist p q=F.dist q p:=by
 classical rw [← width_pair,← width_pair,Finset.pair_comm]
lemma dist_le_width {p q:P} (hp:p∈s) (hq:q∈s):F.dist p q≤F.width s:=by
 classical
 rw [← width_pair]
 exact F.width_mono (Finset.insert_subset hp (Finset.singleton_subset_iff.mpr hq))
lemma dist_le_full [Finite P] (p q:P):F.dist p q≤F.width (full P):=
 F.dist_le_width (mem_full _) (mem_full _)
lemma pull_width [DecidableEq P] (f:Q → P) (s:Finset Q):
  (F.pull f).width s=F.width (s.image f):=by
 rcases s.eq_empty_or_nonempty with rfl|hs
 · simp
 have h:=(Ten.isStack_diag K hs Bool).push f
 simp only [Ten.push_one] at h
 unfold width real
 rw [pull_apply,F.stack_eq h (Ten.isStack_diag K (hs.image _) Bool)]
end TF
section
variable [Field K] [Field L]
@[simp] theorem Ten.mapCoeff_diag (f:K →+* L) (s:Finset P) (M:Type) [Finite M]:
  (diag K s M).mapCoeff f=diag L s M:=by
 classical
 refine congrArg (diag K s M).tensor
  (show (fun i => f ((diag K s M).val i))=(diag L s M).val from ?_)
 funext
 rw [diag_val,diag_val]
 split <;> simp
@[simp] theorem TF.pullCoeff_width (F:TF P K) (f:L →+* K) (s:Finset P):
  (F.pullCoeff f).width s=F.width s:=by simp [width]
end
end
section
open BSD.H
variable {P Q K L M:Type}
section LSE
variable {α β:Type*} [Finite α] [Finite β] (w:ℝ)
@[simp] theorem lse_eq_bot (f:α → WithBot ℝ):lse w f=⊥ ↔ ∀ i,f i=⊥:=by
 constructor
 · intro h i
   exact le_bot_iff.mp ((le_lse w f i).trans_eq h)
 intro h
 rcases le_or_gt w 0 with hw|hw
 · exact le_bot_iff.mp ((lse_nonpos_le hw ..).mpr (fun i => (h i).le))
 exact le_bot_iff.mp ((lse_le hw.le (fun i => (h i).le)).trans (by simp))
@[simp] theorem lse_empty [IsEmpty α] (f:α → WithBot ℝ):lse w f=⊥:=
 (lse_eq_bot ..).mpr isEmptyElim
lemma lse_singleton [Subsingleton α] (f:α → WithBot ℝ) (i:α):
  lse w f=f i:=by
 rcases le_or_gt w 0 with hw|hw
 · exact le_antisymm ((lse_nonpos_le hw ..).mpr fun j => by rw [Subsingleton.elim j i])
    (le_lse ..)
 let:Unique α:=⟨⟨i⟩,fun _ => Subsingleton.elim ..⟩
 apply (wbExpScaled w hw).injective
 simp [wbExpScaled_lse,finsum_eq_sum_of_fintype,Subsingleton.elim default i]
lemma lse_equiv (f:α → WithBot ℝ) (g:β → WithBot ℝ)
  (e:α ≃ β) (h : ∀ i,f i=g (e i)):
  lse w f=lse w g:=by
 rcases le_or_gt w 0 with hw|hw
 · exact le_antisymm
    ((lse_nonpos_le hw ..).mpr fun i => (h i).trans_le (le_lse ..))
    ((lse_nonpos_le hw ..).mpr fun j => by obtain ⟨i,rfl⟩:=e.surjective j; rw [← h]; exact le_lse ..)
 apply (wbExpScaled w hw).injective
 rw [wbExpScaled_lse,wbExpScaled_lse, ← finsum_comp_equiv e (f:=fun j => wbExpScaled w hw (g j))]
 exact finsum_congr fun i => congrArg _ (h i)
lemma lse_sigma {γ:α → Type*} [∀ i,Finite (γ i)] (f:(Σ i,γ i) → WithBot ℝ):
  lse w f=lse w (fun i => lse w (fun j => f ⟨i,j⟩)):=by
 rcases le_or_gt w 0 with hw|hw
 · exact eq_of_forall_ge_iff (fun x => by simp [lse_nonpos_le hw,Sigma.forall])
 let:=Fintype.ofFinite α
 let : ∀ i,Fintype (γ i):=fun _ => Fintype.ofFinite _
 apply (wbExpScaled w hw).injective
 simp [wbExpScaled_lse,finsum_eq_sum_of_fintype,Fintype.sum_sigma]
lemma lse_prod (f:α×β → WithBot ℝ):
  lse w f=lse w (fun i => lse w (fun j => f (i,j))):=
 (lse_equiv w f (fun x:Σ _:α,β => f (x.1,x.2))
  (Equiv.sigmaEquivProd ..).symm (fun _ => rfl)).trans (lse_sigma ..)
lemma exists_lse_nonpos [Nonempty α] {w:ℝ} (hw:w≤0) (f:α → WithBot ℝ):
  ∃ i,lse w f=f i:=by
 let:=Fintype.ofFinite α
 obtain ⟨i,_,h⟩:=Finset.exists_max_image Finset.univ f Finset.univ_nonempty
 exact ⟨i,le_antisymm ((lse_nonpos_le hw ..).mpr fun j => h j (Finset.mem_univ _)) (le_lse ..)⟩
lemma lse_add (f:α → WithBot ℝ) (x):
  lse w (fun i => f i+x)=lse w f+x:=by
 cases isEmpty_or_nonempty α
 · simp
 rcases le_or_gt w 0 with hw|hw
 · obtain ⟨i,hi⟩:=exists_lse_nonpos hw f
   refine le_antisymm ((lse_nonpos_le hw ..).mpr fun j => ?_) ?_
   · exact add_le_add (le_lse ..) le_rfl
   rw [hi]; exact le_lse w (fun i => f i+x) i
 let:=Fintype.ofFinite α
 apply (wbExpScaled w hw).injective
 simp [wbExpScaled_lse,wbExpScaled_add,finsum_eq_sum_of_fintype,Finset.sum_mul]
lemma add_lse (f:α → WithBot ℝ) (x):
  lse w (fun i => x+f i)=x+lse w f:=by simpa [add_comm x] using lse_add w f x
lemma lse_words (f:α → WithBot ℝ) (n:ℕ):
  lse w (fun x:Fin n → α => ∑ i,f (x i))=n•lse w f:=by
 induction n with
 | zero => rw [lse_singleton _ _ (fun i => Fin.elim0 i)]; simp
 | succ n ih =>
   rw [lse_equiv w _ (fun z:α×(Fin n → α) => f z.1 + ∑ i,f (z.2 i))
    (Fin.consEquiv _).symm (fun x => Fin.sum_univ_succ (fun i => f (x i))),lse_prod]
   simp only [add_lse,ih,lse_add,succ_nsmul']
end LSE
theorem binary_loss {G : Type*} [AddCommMonoid G]
    (f : G → WithBot ℝ) (C : ℝ)
    (h : ∀ x y, f (x+y) ≤ max (f x) (f y) + C)
    {L : Type*} [Finite L] (n : ℕ) (hn : Nat.card L = 2^n)
    {x : L → G} {A} (hx : ∀ i, f (x i) ≤ A) :
    f (∑ᶠ i, x i) ≤ A + ↑(n * C) := by
  suffices base : ∀ k : ℕ, ∀ v : Fin (2^k) → G, (∀ i, f (v i) ≤ A) →
      f (∑ i, v i) ≤ A + ↑(k * C) by
    rw [← finsum_comp_equiv (Finite.equivFinOfCardEq hn).symm,
      finsum_eq_sum_of_fintype]
    exact base n _ (fun _ => hx _)
  intro k
  induction k with
  | zero =>
    rw [pow_zero]
    intro v hv
    simpa using hv 0
  | succ k ih =>
    rw [pow_succ,mul_two]
    intro v hv
    rw [Fin.sum_univ_add,Nat.cast_succ,add_one_mul,WithBot.coe_add,← add_assoc]
    exact (h ..).trans (add_le_add (max_le (ih _ (fun _ => hv _)) (ih _ (fun _ => hv _))) le_rfl)
lemma le_of_binary_loss {x y:WithBot ℝ} (C:ℝ)
  (h : ∀ k n:ℕ,n+1=2^k → n•x≤n•y + ↑(k*C)):
  x≤y:=by
 induction y with
 | bot => simpa using h 1 1 (by decide)
 | coe y =>
   induction x with
   | bot => exact bot_le
   | coe x =>
     rw [WithBot.coe_le_coe]
     by_contra! e
     obtain ⟨j,hj⟩:=exists_nat_gt (max 0 (2*C/(x-y)))
     have ⟨hj,hj'⟩:=max_lt_iff.mp hj
     let n:=2^(j+j)-1
     have hn:n+1=2^(j+j):=Nat.sub_add_cancel (Nat.one_le_pow _ _ (by decide))
     have jn:(j:ℝ)^2≤n:=by
      have he:j+1≤2^j:=Nat.lt_two_pow_self
      rw [pow_add] at hn
      exact_mod_cast show j^2≤n by nlinarith only [hn,Nat.mul_le_mul he he]
     have a:=h (j+j) n hn
     rw [← WithBot.coe_nsmul,← WithBot.coe_nsmul,← WithBot.coe_add,
      WithBot.coe_le_coe,nsmul_eq_mul,nsmul_eq_mul,Nat.cast_add] at a
     have b:=mul_le_mul_of_nonneg_right jn (sub_nonneg.mpr e.le)
     have c:=mul_lt_mul_of_pos_left ((div_lt_iff₀ (sub_pos.mpr e)).mp hj') hj
     linarith only [a,b,c]
namespace TF
variable [Field K] (F:TF P K) [Finite L] {s:Finset P} {u:Ten P K}
lemma repeat_stack {v:Ten P K} (hu:Ten.IsStack s (fun _:L => v) u):
  F u=lse (F.width s) (fun _:L => F v):=by
 cases isEmpty_or_nonempty L
 · rw [lse_empty,eq_bot_iff,hu.nz_iff]
   simp
 rw [F.stack_eq hu (Ten.isStack_repeat hu.ne v (hu.on_src Classical.ofNonempty) _),
  F.mul,F.diag,lse_const L (F.width_nonneg s)]
private theorem grouped {M : L → Type} [∀ l, Finite (M l)]
    (t : L → Ten P K) (hu : Ten.IsStack s (fun z : Σ l, M l => t z.1) u)
    (n : ℕ) (hn : Nat.card L = 2^n)
    (C : ℝ) (hC : ∀ b : Box P, b.On s → ∀ x y : b.I → K,
      F (b.tensor (x+y)) ≤ max (F (b.tensor x)) (F (b.tensor y)) + C) :
    let z := lse (F.width s) (fun x : Σ l, M l => F (t x.1))
    F u ≤ z + ↑(n*C) ∧ z ≤ F u + ↑(F.width s * (n * Real.log 2)) := by
  obtain ⟨k,hk,hs,he⟩ := hu.partition F.logVal.gate
  dsimp only
  rw [lse_sigma]
  simp only [← show ∀ l, F (u.tensor ((k l).act u.val)) =
    lse (F.width s) (fun _ : M l => F (t l)) from fun l => F.repeat_stack (hs l)]
  constructor
  · change F (u.tensor u.val) ≤ _
    exact (F.apply_mk_congr he).trans_le <|
      binary_loss (fun x => F (u.tensor x)) C (hC _ hu.on) n hn
        (fun l => le_lse _ (fun i => F (u.tensor ((k i).act u.val))) l)
  · have := lse_le (F.width_nonneg s) (fun l => F.act_le _ (hk l) u.val)
    rwa [hn,Nat.cast_pow,Nat.cast_ofNat,Real.log_pow] at this
private lemma histogram_price (t:L → Ten P K) (w:ℝ) (n:ℕ):
  lse w (fun x:Σ m:L → Fin (n+1),Ten.WordsOf m =>
   F (Ten.pi fun l => t l^(x.1 l:ℕ))) =
   n•lse w (fun l => F (t l)):=by
 rw [← lse_words]
 refine lse_equiv _ _ _ (Equiv.sigmaFiberEquiv hist) (fun z => ?_)
 rw [← F.iso (Ten.Iso.histogram t z.2.1 z.1 z.2.2),F.pi,finsum_eq_sum_of_fintype]
 rfl
lemma stack {t:L → Ten P K} (hu:Ten.IsStack s t u):
  F u=lse (F.width s) (fun l => F (t l)):=by
 obtain ⟨C,hC⟩:=F.sumControl s
 let z:=lse (F.width s) (fun l => F (t l))
 have both (k n:ℕ) (h:n+1=2^k):
   n•F u≤n•z + ↑(k*(Nat.card L*C)) ∧
   n•z≤n•F u + ↑(k*(F.width s*(Nat.card L*Real.log 2))):=by
  have e:Nat.card (L → Fin (n+1))=2^(k*Nat.card L):=by
   rw [Nat.card_fun,Nat.card_fin,h,pow_mul]
  have H:=F.grouped (fun m => Ten.pi fun l => t l^(m l:ℕ))
   (hu.histogram n) _ e C hC
  dsimp only at H
  rw [F.pow,F.histogram_price,Nat.cast_mul,mul_assoc,mul_assoc,mul_left_comm (F.width s)] at H
  exact H
 exact le_antisymm (le_of_binary_loss _ fun _ _ h => (both _ _ h).1)
  (le_of_binary_loss _ fun _ _ h => (both _ _ h).2)
lemma dsum (hs:s.Nonempty) (t:L → Ten P K) (ht : ∀ l,(t l).On s):
  F (Ten.dsum s t)=lse (F.width s) (fun l => F (t l)):=
 F.stack (Ten.isStack_dsum hs t ht)
variable [Finite P] [Nonempty P]
lemma add (t u:Ten P K):
  F (t+u)=lse (F.width (full P)) (fun i:Bool => cond i (F t) (F u)):=by
 rw [F.stack (Ten.isStack_add ..)]
 exact congrArg _ (funext (by rintro (_|_) <;> rfl))
end TF
namespace TF.Normalized
variable [Field K] [Finite P] {F:TF P K} (h:F.Normalized)
include h
end TF.Normalized
end
section
open BSD.H
variable {P Q K L M:Type}
variable [Field K] {b:Box P} {s:Finset P}
lemma LogVal.sum_le {α:Type*} (v:LogVal K) (s:Finset α) (f:α → K)
  {x} (h : ∀ i∈s,v (f i)≤x):v (∑ i∈s,f i)≤x:=by
 classical
 induction s using Finset.induction_on with
 | empty => simp
 | @insert i s hi ih =>
   rw [Finset.sum_insert hi]
   exact (v.map_add_le_max ..).trans <| max_le (h i (by simp)) (ih (fun j hj => h j (by simp [hj])))
lemma Ten.IsStack.collapse [Finite L] {u:L → b.I → K} {v:Ten P K}
  (hs:IsStack s (fun l => b.tensor (u l)) v)
  (hb:b.On s) (G:Gate K):
  ∃ k:Ker v.toBox b K,k.In G∧k.act v.val = ∑ᶠ l,u l:=by
 obtain ⟨B,e⟩:=hs
 obtain ⟨k,hk,h⟩:=B.exists_ker_stack hb G _ (fun _ => Ker.In.id G b)
 exact ⟨k,hk,by rw [e,h]; simp⟩
variable [Finite L]
namespace TF
variable (F:TF P K)
@[simp] theorem tensor_zero (b:Box P):F (b.tensor 0)=⊥:=
 (F.eq_bot_iff _).mpr fun h => h rfl
lemma finsum_le_lse (hb:b.On s) (u:L → b.I → K):
  F (b.tensor (∑ᶠ l,u l))≤lse (F.width s) (fun l => F (b.tensor (u l))):=by
 rcases s.eq_empty_or_nonempty with rfl|hs
 · cases isEmpty_or_nonempty b.I
   · rw [Subsingleton.elim (∑ᶠ l,u l) 0,F.tensor_zero]
     exact bot_le
   let i:b.I:=Classical.ofNonempty
   have e (j):j=i:=b.fmt.sep fun _ => hb _ (by simp) ..
   let:=Fintype.ofFinite L
   rw [finsum_eq_sum_of_fintype]
   have h : ∑ l,u l=fun _ => ∑ l,u l i:=by funext j; rw [Finset.sum_apply,e j]
   rw [h]
   apply le_trans (F.read_le (Ten.scalar (∑ l,u l i)).val (fun _ => ()) (fun _ _ _ _ => trivial))
   rw [F.scalar]
   exact F.logVal.sum_le _ _ fun l _ => (F.entry_le (b.tensor (u l)) i).trans
    (le_lse _ (fun l => F (b.tensor (u l))) l)
 have hu:=Ten.isStack_dsum hs (fun l => b.tensor (u l)) (fun _ => hb)
 rw [← F.stack hu]
 exact F.gate_le (hu.collapse hb _)
lemma finsum_le (hb:b.On s) (u:L → b.I → K)
  {x} (h : ∀ l,F (b.tensor (u l))≤x):
  F (b.tensor (∑ᶠ l,u l))≤x + ↑(F.width s*Real.log (Nat.card L)):=
 (F.finsum_le_lse hb u).trans <| lse_le (F.width_nonneg s) h
lemma exists_finsum_le [Nonempty L] (hb:b.On s) (u:L → b.I → K):
  ∃ i,F (b.tensor (∑ᶠ l,u l))≤F (b.tensor (u i)) + ↑(F.width s*Real.log (Nat.card L)):=by
 let:=Fintype.ofFinite L
 obtain ⟨i,_,h⟩:=Finset.exists_max_image Finset.univ (fun i => F (b.tensor (u i))) Finset.univ_nonempty
 exact ⟨i,F.finsum_le hb u (fun l => h l (Finset.mem_univ _))⟩
lemma sum_le (hb:b.On s) {A:Type} (a:Finset A) (u:A → b.I → K)
  {x} (h : ∀ i∈a,F (b.tensor (u i))≤x):
  F (b.tensor (∑ i∈a,u i))≤x + ↑(F.width s*Real.log a.card):=by
 simpa [finsum_eq_sum_of_fintype,Finset.sum_attach] using
  F.finsum_le hb (fun i:a => u i) (fun i => h i i.property)
lemma add_le_lse (hb:b.On s) (u v:b.I → K):
  F (b.tensor (u+v))≤lse (F.width s)
   (fun i:Bool => cond i (F (b.tensor u)) (F (b.tensor v))):=by
 have:=F.finsum_le_lse hb (fun i:Bool => cond i u v)
 rw [finsum_eq_sum_of_fintype,Fintype.sum_bool] at this
 exact this.trans_eq (congrArg _ (funext (by rintro (_|_) <;> rfl)))
theorem add_le (hb : b.On s) (u v : b.I → K) :
    F (b.tensor (u+v)) ≤ max (F (b.tensor u)) (F (b.tensor v)) + ↑(F.width s * Real.log 2) := by
  let x := max (F (b.tensor u)) (F (b.tensor v))
  have := F.finsum_le hb (fun i : Bool => cond i u v) (x := x) (by
    rintro (_|_)
    · exact le_max_right ..
    · exact le_max_left ..)
  simpa [finsum_eq_sum_of_fintype,Fintype.sum_bool,Nat.card_eq_fintype_card] using this
end TF
lemma Box.exists_lift_dsum (hs:s.Nonempty) (hb:b.On s)
  (u:L → b.I → K)
  (hd : ∀ p∈s, ∀ l m i j,u l i≠0 → u m j≠0 → b.fmt.agrees p i j → l=m)
  (G:Gate K):
  ∃ k:Ker b (Box.dsum s (fun _:L => b)) K,k.In G ∧
   k.act (∑ᶠ l,u l)=(Ten.dsum s (fun l => b.tensor (u l))).val:=by
 classical
 let B:=Box.dsumBlocks hs (fun _:L => b) (fun _ => hb)
 change ∃ k,Ker.In k G∧k.act (∑ᶠ l,u l)=B.stack u
 rw [B.stack_sum]
 cases isEmpty_or_nonempty L
 · let:=Fintype.ofFinite L
   exact ⟨0,Ker.In.zero,by simp [finsum_eq_sum_of_fintype]⟩
 have hx (p:s) (x:b.alphabet p):
   ∃ m, ∀ l i,u l i≠0 → b.coord p i=x → m=l:=by
  by_cases h : ∃ l i,u l i≠0∧b.coord p i=x
  · obtain ⟨m,j,hj,rfl⟩:=h
    exact ⟨m,fun l i hi e => hd _ p.property m l j i hj hi (Box.coord_eq.mp e.symm)⟩
  · exact ⟨Classical.ofNonempty,fun l i hi e => (h ⟨l,i,hi,e⟩).elim⟩
 choose label hl using hx
 let c:=Box.dsum s (fun _:L => b)
 let f (i:b.I):c.I:=fun p => ⟨label p (b.coord p i),b.coord p i⟩
 have hf:b.fmt.Morph c.fmt f:=by
  rintro _ i j h p rfl
  dsimp only [f]
  rw [Box.coord_eq.mpr h]
 refine ⟨Ker.delta K f hf,Ker.In.delta _ _ _, ?_⟩
 rw [Ker.act_finsum]
 refine finsum_congr fun l => ?_
 rw [← Box.Emb.ker_act]
 funext j
 refine finsum_congr fun i => ?_
 by_cases h:u l i=0
 · simp [h]
 have e:f i=B.emb l i:=by
  funext p
  dsimp only [f]
  rw [hl _ _ l i h rfl]
  rfl
 rw [Ker.delta_val,Box.Emb.ker_val,e] <;> split_ifs <;> rfl
lemma TF.finsum_eq_lse (F:TF P K) (hs:s.Nonempty) (hb:b.On s)
  (u:L → b.I → K)
  (hd : ∀ p∈s, ∀ l m i j,u l i≠0 → u m j≠0 → b.fmt.agrees p i j → l=m):
  F (b.tensor (∑ᶠ l,u l))=lse (F.width s) (fun l => F (b.tensor (u l))):=by
 refine le_antisymm (F.finsum_le_lse hb u) ?_
 rw [← F.dsum hs _ (fun _ => hb)]
 exact F.gate_le (Box.exists_lift_dsum hs hb u hd _)
namespace Ten
def entryPart (t:Ten P K) (i:t.I):t.I → K:=
 (Box.Emb.point i).extend (scalar (t.val i)).val
lemma entryPart_val (t:Ten P K) [DecidableEq t.I] (i j):
  t.entryPart i j=if i=j then t.val i else 0:=by
 unfold entryPart
 split
 · subst j
   exact Box.Emb.extend_apply _ _ ()
 · rename_i h
   exact Box.Emb.extend_of_not_mem _ _ fun ⟨_,e⟩ => h e
lemma entry_sum (t:Ten P K):t.val = ∑ᶠ i,t.entryPart i:=by
 classical
 let:=Fintype.ofFinite t.I
 funext j
 simp [finsum_eq_sum_of_fintype,entryPart_val]
lemma from_diag (hs:s.Nonempty) (t:Ten P K) (ht:t.On s)
  (G:Gate K) (h : ∀ i,t.val i∈G):
  ∃ k:Ker (diag K s t.I).toBox t.toBox K,k.In G∧k.act (diag K s t.I).val=t.val:=by
 obtain ⟨B,e⟩:=isStack_diag K hs t.I
 obtain ⟨k,hk,h'⟩:=B.exists_ker_stack ht G
  (fun i => t.val i•(Box.Emb.point i).ker K)
  (fun i _ _ => G.mul (h i) (Ker.In.emb _ _ _ _))
 refine ⟨k,hk,?_⟩
 rw [e,h']
 refine Eq.trans ?_ t.entry_sum.symm
 apply finsum_congr
 intro i
 rw [Ker.smul_act,← Ker.act_smul,Box.Emb.ker_act]
 apply congrArg
 funext
 exact mul_one _
lemma le_diag (hs:s.Nonempty) (t:Ten P K) (ht:t.On s):
  t≤diag K s t.I:=by
 obtain ⟨k,_,h⟩:=from_diag hs t ht ⊤ (fun _ => trivial)
 exact ⟨k,h⟩
lemma scalar_entry_le (t:Ten P K) (i:t.I):scalar (t.val i)≤t:=
 ⟨((Box.Emb.point i).ker K).transpose,funext fun j => by simp; rfl⟩
lemma NZ.one_le {t:Ten P K} (ht:t.NZ):1≤t:=by
 obtain ⟨i,hi⟩:=t.nz_iff.mp ht
 rw [show (1:Ten P K)=(t.val i)⁻¹•scalar (t.val i) from
  congrArg scalar (inv_mul_cancel₀ hi).symm]
 exact (smul_le ..).trans (scalar_entry_le t i)
end Ten
namespace TF
variable (F:TF P K)
lemma entry_lse (t:Ten P K) (ht:t.On s):
  F t≤lse (F.width s) (fun i => F.logVal (t.val i)):=
 (F.apply_mk_congr t.entry_sum).trans_le <|
  (F.finsum_le_lse ht t.entryPart).trans (lse_mono _ fun i => by
   rw [Ten.entryPart,F.apply_extend]
   exact (F.scalar _).le)
lemma entry_bound (t:Ten P K) (ht:t.On s)
  {x} (h : ∀ i,F.logVal (t.val i)≤x):
  F t≤x + ↑(F.width s*Real.log (Nat.card t.I)):=
 (F.entry_lse t ht).trans (lse_le (F.width_nonneg s) h)
lemma act_bound {c:Box P} (k:Ker b c K) (u:b.I → K)
  {x} (h : ∀ i j,F.logVal (k.val i j)≤x):
  F (c.tensor (k.act u))≤F (b.tensor u)+x:=by
 classical
 by_cases hz : ∀ i j,k.val i j=0
 · have:k=0:=Ker.ext (funext (fun i => funext (hz i)))
   simp [this]
 push Not at hz
 obtain ⟨i,j,hij⟩:=hz
 let:=Fintype.ofFinite b.I
 let:=Fintype.ofFinite c.I
 obtain ⟨⟨p,q⟩,_,hm⟩:=Finset.exists_max_image Finset.univ
  (fun z => F.logVal (k.val z.1 z.2)) ⟨(i,j),Finset.mem_univ _⟩
 let a:=k.val p q
 have ha (i j):F.logVal (k.val i j)≤F.logVal a:=hm (i,j) (Finset.mem_univ _)
 have hne:a≠0:=fun h0 => hij ((F.logVal.eq_bot_iff _).mp
  (le_bot_iff.mp (by simpa only [h0,LogVal.map_zero] using ha i j)))
 have e:c.tensor (k.act u)=a•c.tensor ((a⁻¹•k).act u):=by
  rw [Ker.smul_act]
  exact congrArg c.tensor (funext fun _ => (mul_inv_cancel_left₀ hne _).symm)
 rw [e,F.apply_smul,add_comm]
 exact add_le_add (F.act_le _ (fun i j => F.logVal.ratio_le (ha i j)) _) (h p q)
namespace Triv
variable {F:TF P K}
lemma real_nonneg (h:F.Triv) (t:Ten P K):0≤F.real t:=by
 by_cases ht:t.NZ
 · rw [← WithBot.coe_le_coe,F.coe_real ht]
   exact h.nonneg ht
 exact (F.real_eq_zero ht).symm.le
lemma real_bound (h:F.Triv) (t:Ten P K) (ht:t.On s):
  F.real t≤F.width s*Real.log (Nat.card t.I):=by
 by_cases hz:t.NZ
 · have:=F.entry_bound t ht (x:=0) (fun i => by rw [h]; exact LogVal.trivial_le _)
   rwa [zero_add, ← F.coe_real hz,WithBot.coe_le_coe] at this
 rw [F.real_eq_zero hz]
 exact mul_nonneg (F.width_nonneg s) (log_card_nonneg _)
end Triv
end TF
end
end CurveBSD.BSD.Flat
section
open Filter
namespace CurveBSD.BSD.Flat
open BSD.H
variable {P Q K L M:Type}
namespace Ten
variable [CommMonoidWithZero K] [Finite L]
abbrev wires (K:Type) [CommMonoidWithZero K]
  (x y:L → P) (A:L → Type) [∀ l,Finite (A l)]:Ten P K:=
 pi (fun l => wire K (x l) (y l) (A l))
variable (x y:L → P) (A:L → Type) [∀ l,Finite (A l)]
lemma wires_diagonal (f : ∀ l,A l):
  (wires K x y A).val (fun l => (f l,f l))=1:=by
 classical
 simp [wires,wire_val]
lemma wires_diagonal_of_ne (i) (h:(wires K x y A).val i≠0):
  ∀ l,(i l).1=(i l).2:=by
 classical
 let:=Fintype.ofFinite L
 intro l
 by_contra hn
 apply h
 unfold wires
 rw [pi_val,finprod_eq_prod_of_fintype]
 exact Finset.prod_eq_zero (Finset.mem_univ l) (by rw [wire_val,ite_eq_right hn])
end Ten
section
variable [Finite L] {I:Type} [Finite I] {f g:Format P I}
  {A:L → Type} [∀ l,Finite (A l)] {x y:L → P}
namespace Ten
lemma teleport [CommSemiring K]
  (a:I → ∀ l,A l) (ha:Function.Injective a)
  (hx:f.Morph (Format.legs x) a)
  (hy:g.Morph (Format.legs y) a):
  let w:=wires K x y A
  ∃ k:Ker ((Box.of f).prod w.toBox) (Box.of g) K,
   (∀ i j,k.val i j=0∨k.val i j=1) ∧
   ∀ u,k.act (of f u*w).val=u:=by
 classical
 intro w
 let test (i j:I):w.I:=fun l => (a i l,a j l)
 refine ⟨⟨fun i j => if i.2=test i.1 j then 1 else 0, ?_⟩, ?_, ?_⟩
 · exact Format.Sep.delta (G:=w.fmt) _ _
    (fun _ _ _ h => h.1.2) (fun _ _ _ h l => ⟨hx h.1.1 l,hy h.2 l⟩)
 · intro i j; dsimp; split <;> simp
 · intro u
   funext j
   let:=Fintype.ofFinite ((Box.of f).prod w.toBox).I
   rw [Ker.act_apply,finsum_eq_sum_of_fintype,
    Finset.sum_eq_single_of_mem (ι:=((Box.of f).prod w.toBox).I)
     (j,test j j) (Finset.mem_univ _)]
   · rw [mul_val]
     change u j*w.val (test j j)*(if test j j=test j j then 1 else 0)=_
     rw [ite_eq_left rfl,show w.val (test j j)=1 from wires_diagonal .., mul_one,mul_one]
   rintro ⟨i,l⟩ _ h
   rw [mul_val]
   change u i*w.val l*(if l=test i j then 1 else 0)=_
   split
   · subst l
     suffices w.val (test i j)=0 by simp [this]
     by_contra hn
     have:i=j:=ha (funext (wires_diagonal_of_ne _ _ _ _ hn))
     subst i; exact h rfl
   · rw [mul_zero]
end Ten
namespace TF
variable [Field K] (F:TF P K)
lemma teleport
  (a:I → ∀ l,A l) (ha:Function.Injective a)
  (hx:f.Morph (Format.legs x) a)
  (hy:g.Morph (Format.legs y) a)
  (u:I → K):
  F.on g u≤F.on f u + ↑(∑ᶠ l,F.dist (x l) (y l)*Real.log (Nat.card (A l))):=by
 let:=Fintype.ofFinite L
 obtain ⟨k,hk,h⟩:=Ten.teleport (K:=K) a ha hx hy
 apply le_trans (F.gate_le (u:=Ten.of f u*Ten.wires K x y A) ⟨k,?_,h u⟩)
 · rw [F.mul,Ten.wires,F.pi]
   refine add_le_add le_rfl ?_
   rw [finsum_eq_sum_of_fintype,finsum_eq_sum_of_fintype,WithBot.coe_sum]
   refine Finset.sum_le_sum fun l _ => ?_
   cases isEmpty_or_nonempty (A l)
   · rw [(F.eq_bot_iff _).mpr (by rwa [Ten.wire_nz_iff,not_nonempty_iff])]
     exact bot_le
   · exact (F.wire ..).le
 · intro i j
   rcases hk i j with e|e <;> simp [e]
lemma real_teleport
  (a:I → ∀ l,A l) (ha:Function.Injective a)
  (hx:f.Morph (Format.legs x) a)
  (hy:g.Morph (Format.legs y) a)
  (u:I → K):
  F.real (Ten.of g u)≤F.real (Ten.of f u) +
   ∑ᶠ l,F.dist (x l) (y l)*Real.log (Nat.card (A l)):=by
 by_cases h:u≠0
 · rw [← WithBot.coe_le_coe,WithBot.coe_add,
    F.coe_real (t:=Ten.of g u) h,F.coe_real (t:=Ten.of f u) h]
   exact F.teleport a ha hx hy u
 rw [
   F.real_eq_zero (t:=Ten.of g u) h,F.real_eq_zero (t:=Ten.of f u) h,zero_add]
 let:=Fintype.ofFinite L
 rw [finsum_eq_sum_of_fintype]
 exact Finset.sum_nonneg fun _ _ => mul_nonneg (F.dist_nonneg ..) (log_card_nonneg _)
lemma real_legs_le (x y:L → P) (u:(∀ l,A l) → K):
  F.real ((Box.legs y A).tensor u)≤F.real ((Box.legs x A).tensor u) +
   ∑ᶠ l,F.dist (x l) (y l)*Real.log (Nat.card (A l)):=
 F.real_teleport id Function.injective_id (fun _ _ _ h => h) (fun _ _ _ h => h) u
end TF
end
lemma Ten.push_legs [Finite L] (x:L → P) (A:L → Type) [∀ l,Finite (A l)]
  (u:(∀ l,A l) → K) (f:P → Q):
  ((Box.legs x A).tensor u).push f=(Box.legs (fun l => f (x l)) A).tensor u:=
 of_fmt_eq (Format.map_legs x f) _
namespace TF
variable [Field K] (F:TF P K)
lemma width_image_le [DecidableEq P] (s:Finset Q) (x y:Q → P):
  F.width (s.image y)≤F.width (s.image x) + ∑ q∈s,F.dist (x q) (y q):=by
 rw [← pull_width, ← pull_width]
 unfold width
 rw [div_le_iff₀ log_two_pos,add_mul,div_mul_cancel₀ _ log_two_pos.ne',pull_real,pull_real]
 unfold Ten.diag
 rw [Ten.push_legs,Ten.push_legs]
 apply le_trans (F.real_legs_le (fun q:s => x q) (fun q => y q) _)
 rw [finsum_eq_sum_of_fintype,← Finset.sum_mul]
 simp [Nat.card_eq_fintype_card,Finset.sum_attach s (fun q => F.dist (x q) (y q))]
lemma width_le_sum (s:Finset P) (p:P):
  F.width s ≤ ∑ q∈s,F.dist p q:=by
 classical
 have h:F.width (s.image (fun _ => p))≤0:=by
  rw [← F.width_singleton p]
  exact F.width_mono (Finset.image_subset_iff.mpr fun _ _ => by simp)
 have:=F.width_image_le s (fun _ => p) id
 rw [Finset.image_id] at this
 exact this.trans (add_le_of_nonpos_left h)
lemma dist_triangle (p q r:P):F.dist p r≤F.dist p q+F.dist q r:=by
 classical
 by_cases h:p=r
 · rw [h,dist_self]
   exact add_nonneg (F.dist_nonneg ..) (F.dist_nonneg ..)
 simpa [h,width_pair,F.dist_comm q p] using F.width_le_sum {p,r} q
abbrev pseudoMetricSpace:PseudoMetricSpace P where
 dist:=F.dist
 dist_self:=F.dist_self
 dist_comm:=F.dist_comm
 dist_triangle:=F.dist_triangle
end TF
def Box.rate (b:Box P) (p:P):ℝ:=Real.log (Nat.card (b.alphabet p))
lemma Box.rate_nonneg (b:Box P) (p:P):0≤b.rate p:=log_card_nonneg _
lemma Box.coord_morph (b:Box Q) (s:Finset Q) (x:Q → P):
  (b.push x).fmt.Morph (Format.legs (fun q:s => x q))
   (fun i q => b.coord q i):=
 fun _ _ _ h _ e => coord_eq.mpr (h _ e)
variable [Field K]
namespace TF
variable (F:TF P K)
lemma real_push_le (t:Ten Q K) {s} (ht:t.On s) (x y:Q → P):
  F.real (t.push y)≤F.real (t.push x) + ∑ q∈s,F.dist (x q) (y q)*t.rate q:=by
 rw [← Finset.sum_attach,Finset.attach_eq_univ,← finsum_eq_sum_of_fintype]
 exact F.real_teleport _ (Format.On.inject ht) (t.coord_morph s x) (t.coord_morph s y) t.val
lemma abs_real_push_sub (t:Ten Q K) {s} (ht:t.On s) (x y:Q → P):
  |F.real (t.push x)-F.real (t.push y)| ≤ ∑ q∈s,F.dist (x q) (y q)*t.rate q:=by
 rw [abs_sub_le_iff,sub_le_iff_le_add',sub_le_iff_le_add']
 refine ⟨?_,F.real_push_le t ht x y⟩
 simpa only [fun q => F.dist_comm (y q) (x q)] using F.real_push_le t ht y x
lemma push_le (t:Ten Q K) {s} (ht:t.On s) (x y:Q → P):
  F (t.push y)≤F (t.push x) + ↑(∑ q∈s,F.dist (x q) (y q)*t.rate q):=by
 rw [← Finset.sum_attach,Finset.attach_eq_univ,← finsum_eq_sum_of_fintype]
 exact F.teleport _ (Format.On.inject ht) (t.coord_morph s x) (t.coord_morph s y) t.val
lemma pull_eq (x y:Q → P) (h : ∀ q,F.dist (x q) (y q)=0):
  F.pull x=F.pull y:=by
 apply TF.ext; intro t
 rw [pull_apply,pull_apply]
 exact le_antisymm
  (by simpa [fun q => F.dist_comm (y q) (x q),h] using F.push_le t t.on_support y x)
  (by simpa [h] using F.push_le t t.on_support x y)
open Filter Topology
variable {α:Type*} {l:Filter α}
lemma tendsto_real_iff {F:TF P K} {f:α → TF P K}:
  Tendsto f l (𝓝 F) ↔ ∀ t,Tendsto (fun i => (f i).real t) l (𝓝 (F.real t)):=by
 refine ⟨fun h t => ((continuous_real t).tendsto _).comp h,fun h => tendsto_iff.mpr fun t => ?_⟩
 by_cases ht:t.NZ
 · simpa only [Function.comp_def,fun F => coe_real F ht] using
    (WithBot.continuous_coe.tendsto _).comp (h t)
 · simp_rw [fun F => (eq_bot_iff F t).mpr ht]
   exact tendsto_const_nhds
lemma tendsto_of_close {f:α → TF P K} {x y:α → Q → P}
  {H:TF Q K} (h:Tendsto (fun i => (f i).pull (x i)) l (𝓝 H))
  (hd : ∀ q,Tendsto (fun i => (f i).dist (x i q) (y i q)) l (𝓝 0)):
  Tendsto (fun i => (f i).pull (y i)) l (𝓝 H):=by
 rw [tendsto_real_iff] at *
 simp only [pull_real] at *
 intro t
 have ht:Tendsto (fun i => (f i).real (t.push (x i))-(f i).real (t.push (y i))) l (𝓝 0):=by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simp only [Real.norm_eq_abs]
  apply squeeze_zero (fun _ => abs_nonneg _) (fun i => (f i).abs_real_push_sub t t.on_support ..)
  simpa using tendsto_finsetSum t.support (fun q _ => (hd q).mul_const (t.rate q))
 simpa using (h t).sub ht
lemma tendsto_pull {F:TF P K} {f:α → TF P K}
  (h:Tendsto f l (𝓝 F)) {x:α → Q → P} {y:Q → P}
  (hd : ∀ q,Tendsto (fun i => (f i).dist (x i q) (y q)) l (𝓝 0)):
  Tendsto (fun i => (f i).pull (x i)) l (𝓝 (F.pull y)):=by
 apply tendsto_of_close (x:=fun _ => y) (((continuous_pull y).tendsto _).comp h)
 intro q
 simpa only [fun i => (f i).dist_comm (x i q) (y q)] using hd q
end TF
end CurveBSD.BSD.Flat
end
section
open Filter
namespace CurveBSD.BSD.Flat
open Filter Topology
variable {P K L:Type} [Field K] [NormedField L]
structure WeakLift (f:K →+* L) where
 u:Ultrafilter ℕ
 R:L → (ℕ → K) → Prop
 surj x : ∃ a,R x a
 base x:R (f x) (fun _ => x)
 add {x y a b}:R x a → R y b → R (x+y) (fun n => a n+b n)
 mul {x y a b}:R x a → R y b → R (x*y) (fun n => a n*b n)
 norm_lim {x a}:R x a → Tendsto (fun n => ‖f (a n)‖) u (𝓝 ‖x‖)
namespace WeakLift
variable {f:K →+* L}
def dense (hd:DenseRange f):WeakLift f where
 u:=Ultrafilter.of atTop
 R x a:=Tendsto (fun n => f (a n)) atTop (𝓝 x)
 surj x:=by
  obtain ⟨a,h,g⟩:=mem_closure_iff_seq_limit.mp (hd x)
  choose b hb using h
  exact ⟨b,(funext hb).symm ▸ g⟩
 base _:=tendsto_const_nhds
 add h g:=by simpa using h.add g
 mul h g:=by simpa using h.mul g
 norm_lim h:=h.norm.mono_left (Ultrafilter.of_le _)
variable (l:WeakLift f)
lemma zero:l.R 0 (fun _ => 0):=by simpa using l.base 0
lemma one:l.R 1 (fun _ => 1):=by simpa using l.base 1
lemma sub {x y a b} (h:l.R x a) (g:l.R y b):
  l.R (x-y) (fun n => a n-b n):=by
 simpa [sub_eq_add_neg] using l.add h (l.mul (l.base (-1)) g)
lemma sum {I:Type} (s:Finset I) {x:I → L} {a:I → ℕ → K}
  (h : ∀ i,l.R (x i) (a i)):
  l.R (∑ i∈s,x i) (fun n => ∑ i∈s,a i n):=by
 classical
 induction s using Finset.induction with
 | empty => simpa using l.zero
 | insert i s hi ih => simp only [Finset.sum_insert hi]; exact l.add (h i) ih
lemma prod {I:Type} (s:Finset I) {x:I → L} {a:I → ℕ → K}
  (h : ∀ i,l.R (x i) (a i)):
  l.R (∏ i∈s,x i) (fun n => ∏ i∈s,a i n):=by
 classical
 induction s using Finset.induction with
 | empty => simpa using l.one
 | insert i s hi ih => simp only [Finset.prod_insert hi]; exact l.mul (h i) ih
variable {b c:Box P}
lemma kernel (k:Ker b c L):
  ∃ m:ℕ → Ker b c K, ∀ i j,l.R (k.val i j) (fun n => (m n).val i j):=by
 classical
 choose z hz using l.surj
 cases isEmpty_or_nonempty P
 · refine ⟨fun n => ⟨fun i j => z (k.val i j) n, ?_⟩,fun _ _ => hz _⟩
   intro s i j
   have hh a b':(b.fmt.prod c.fmt).mix s a b'=a:=
    (b.fmt.prod c.fmt).sep (fun p => isEmptyElim p)
   rw [hh,hh]
 · rename_i h
   obtain ⟨p⟩:=h
   let s:=insert p (b.support∪c.support)
   have g:k.In ⊤:=fun _ _ => trivial
   obtain ⟨a,_,e⟩:=g.factorOn (s:=s) (by simp [s])
    (b.on_support.mono (by simp [s]; grind)) (c.on_support.mono (by simp [s]; grind))
   refine ⟨fun n => Ker.ofFactorsOn s (fun q i j => z (a q i j) n),?_⟩
   intro i j
   simp only [←e,Ker.ofFactorsOn_val]
   exact l.prod s (fun q => hz _)
lemma act {k:Ker b c L} {m:ℕ → Ker b c K}
  (h : ∀ i j,l.R (k.val i j) (fun n => (m n).val i j))
  {x:b.I → L} {a:ℕ → b.I → K} (g : ∀ i,l.R (x i) (fun n => a n i)) (j):
  l.R (k.act x j) (fun n => (m n).act (a n) j):=by
 let:=Fintype.ofFinite b.I
 simp only [Ker.act,finsum_eq_sum_of_fintype]
 exact l.sum _ (fun i => l.mul (g i) (h i j))
lemma cont {I:Type} [Finite I] (w:ℝ):
  Continuous (lse (L:=I) w):=by
 let:=Fintype.ofFinite I
 unfold lse
 by_cases h:0<w
 · simp only [h,ite_true,finsum_eq_sum_of_fintype]
   exact (continuous_wbScale h).comp (wbExp.symm.continuous.comp
    (continuous_finsetSum _ (fun i _ => wbExp.continuous.comp
     ((continuous_wbScale (inv_pos.mpr h)).comp (continuous_apply i)))))
 · simp only [h,ite_false]
   exact Continuous.finset_sup_apply (fun i _ => continuous_apply i)
lemma tendsto {I:Type} [Finite I] {w:ℝ} {x:I → WithBot ℝ}
  {a:ℕ → I → WithBot ℝ} {u:Filter ℕ}
  (h : ∀ i,Tendsto (fun n => a n i) u (𝓝 (x i))):
  Tendsto (fun n => lse w (a n)) u (𝓝 (lse w x)):=
 ((cont w).tendsto x).comp (tendsto_pi_nhds.mpr h)
lemma reduce (w:ℝ) (x:WithBot ℝ):
  lse w (fun i:Bool => cond i x ⊥)≤x:=by
 rcases le_or_gt w 0 with hw|hw
 · rw [lse_nonpos_le hw]
   rintro (_|_) <;> simp
 rw [←(wbExpScaled w hw).le_iff_le,wbExpScaled_lse,finsum_eq_sum_of_fintype]
 simp
def Lim (F:TF P K) (G:Ten P L → WithBot ℝ):Prop:=
 ∀ (b:Box P) (x:b.I → L) (a:ℕ → b.I → K),
  (∀ i,l.R (x i) (fun n => a n i)) →
   Tendsto (fun n => F (b.tensor (a n))) l.u (𝓝 (G (b.tensor x)))
variable (F:TF P K) (v:L → WithBot ℝ)
def Scalars:Prop:=
 ∀ ⦃x a⦄,l.R x a → Tendsto (fun n => F.logVal (a n)) l.u (𝓝 (v x))
variable (h:l.Scalars F v)
include h
lemma vz:v 0=⊥:=tendsto_nhds_unique (h l.zero) (by simp)
lemma cap {x:b.I → L} {a:ℕ → b.I → K} (ha : ∀ i,l.R (x i) (fun n => a n i)):
  ∃ r≤lse (F.width b.support) (fun i => v (x i)),
   Tendsto (fun n => F (b.tensor (a n))) l.u (𝓝 r):=by
 let w:=F.width b.support
 let c:=lse w (fun i => v (x i))
 let d n:=lse w (fun i => F.logVal (a n i))
 have t:Tendsto d l.u (𝓝 c):=tendsto (fun i => h (ha i))
 have g n:F (b.tensor (a n))≤d n:=F.entry_lse _ b.on_support
 obtain ⟨k,hk⟩:=exists_gt c
 obtain ⟨r,_,tr⟩:=(isCompact_Icc (a:=⊥) (b:=k)).ultrafilter_le_nhds'
  (l.u.map fun n => F (b.tensor (a n))) ((t.eventually (ge_mem_nhds hk)).mono
   (fun i hi => ⟨bot_le,(g i).trans hi⟩))
 exact ⟨r,le_of_tendsto_of_tendsto' tr t g,tr⟩
lemma tiny {a:ℕ → b.I → K} (ha : ∀ i,l.R 0 (fun n => a n i)):
  Tendsto (fun n => F (b.tensor (a n))) l.u (𝓝 ⊥):=by
 obtain ⟨r,hr,t⟩:=cap l F v h (x:=fun _ => 0) ha
 have le:=hr.trans (lse_le (F.width_nonneg _) (x:=⊥) (by simp [vz l F v h]))
 simp at le
 rwa [←le]
lemma compare {x : b.I → L} {a d : ℕ → b.I → K}
    (ha : ∀ i, l.R (x i) (fun n => a n i)) (hd : ∀ i, l.R (x i) (fun n => d n i))
    {r s} (ta : Tendsto (fun n => F (b.tensor (a n))) l.u (𝓝 r))
    (td : Tendsto (fun n => F (b.tensor (d n))) l.u (𝓝 s)) :
    r ≤ s := by
  have t := tiny l F v h (b:=b) (a:=fun n => a n - d n)
    (fun i => by simpa using l.sub (ha i) (hd i))
  refine le_trans ?_ (reduce (F.width b.support) s)
  refine le_of_tendsto_of_tendsto' ta (tendsto (a:=fun n i =>
    cond i (F (b.tensor (d n))) (F (b.tensor (a n-d n)))) (by rintro (_|_); exact t; exact td)) (fun n => ?_)
  · simpa only [add_sub_cancel] using F.add_le_lse b.on_support (d n) (a n-d n)
omit h in
lemma entries (b:Box P) (x:b.I → L):
  ∃ a:ℕ → b.I → K, ∀ i,l.R (x i) (fun n => a n i):=by
 choose z hz using fun i => l.surj (x i)
 exact ⟨fun n i => z i n,hz⟩
lemma existsLim : ∃ G,l.Lim F G:=by
 choose z hz using l.entries (P:=P)
 choose r _ t using fun b x => cap l F v h (a:=z b x) (hz b x)
 refine ⟨fun u => r u.toBox u.val,fun b x a ha => ?_⟩
 obtain ⟨s,_,ts⟩:=cap l F v h ha
 have e:=le_antisymm (compare l F v h ha (hz b x) ts (t b x))
  (compare l F v h (hz b x) ha (t b x) ts)
 subst s
 exact ts
lemma isVal : ∃ v':LogVal L,v'.toFun=v:=by
 refine ⟨⟨v,vz l F v h,tendsto_nhds_unique (h l.one) (by simp),?_,?_⟩,rfl⟩
 · intro x y
   obtain ⟨a,ha⟩:=l.surj x
   obtain ⟨b,hb⟩:=l.surj y
   exact tendsto_nhds_unique (h (l.mul ha hb)) (by simpa using (h ha).add (h hb))
 · intro x y
   obtain ⟨a,ha⟩:=l.surj x
   obtain ⟨b,hb⟩:=l.surj y
   exact le_of_tendsto_of_tendsto' (h (l.add ha hb)) ((h ha).max (h hb))
    (fun _ => F.logVal.map_add_le_max ..)
lemma action {G} (g:l.Lim F G) (k:Ker b c L) (hk : ∀ i j,v (k.val i j)≤0)
  (x:b.I → L):
  G (c.tensor (k.act x))≤G (b.tensor x):=by
 obtain ⟨a,ha⟩:=l.entries _ x
 obtain ⟨m,hm⟩:=l.kernel k
 let:=Fintype.ofFinite (b.I×c.I)
 let maxCost (z:b.I×c.I → WithBot ℝ):=Finset.univ.sup z
 have co:Continuous maxCost:=Continuous.finset_sup_apply (fun i _ => continuous_apply i)
 have t:Tendsto (fun n => maxCost (fun i => F.logVal ((m n).val i.1 i.2)))
   l.u (𝓝 (maxCost (fun i => v (k.val i.1 i.2)))):=
  (co.tendsto _).comp (tendsto_pi_nhds.mpr fun i => h (hm _ _))
 refine le_trans (le_of_tendsto_of_tendsto'
  (g c _ (fun n => (m n).act (a n)) (l.act hm ha))
  ((g b _ a ha).add t) (fun n =>
   F.act_bound _ _ (fun i j => Finset.le_sup (b:=(i,j))
    (f:=fun z => F.logVal ((m n).val z.1 z.2)) (Finset.mem_univ _)))) ?_
 exact add_le_of_nonpos_right (Finset.sup_le fun _ _ => hk _ _)
lemma extend : ∃ G:TF P L,G.pullCoeff f=F∧G.logVal.toFun=v:=by
 obtain ⟨G,g⟩:=existsLim l F v h
 obtain ⟨v,rfl⟩:=isVal l F v h
 refine ⟨⟨G,v,?_,?_,?_,action l F _ h g,?_⟩,?_,rfl⟩
 · intro t
   rw [t.nz_iff]
   obtain ⟨a,ha⟩:=l.entries t.toBox t.val
   constructor
   · contrapose!
     intro h0
     exact tendsto_nhds_unique (g _ _ a ha) (tiny l F _ h (fun i => h0 i ▸ ha i))
   · rintro ⟨i,hi⟩
     have le:=le_of_tendsto_of_tendsto' (h (ha i)) (g _ _ a ha)
      (fun n => F.entry_le (t.toBox.tensor (a n)) i)
     exact ne_bot_of_le_ne_bot ((v.eq_bot_iff _).not.mpr hi) le
 · intro x
   obtain ⟨a,ha⟩:=l.surj x
   have t:Tendsto (fun n => F (Ten.scalar (a n))) l.u (𝓝 (G (Ten.scalar x))):=
    g _ _ (fun n _ => a n) (fun _ => ha)
   simp only [F.scalar] at t
   exact tendsto_nhds_unique t (h ha)
 · intro t u
   obtain ⟨a,ha⟩:=l.entries _ t.val
   obtain ⟨b,hb⟩:=l.entries _ u.val
   have T:Tendsto (fun n => F (t.toBox.tensor (a n)*u.toBox.tensor (b n)))
     l.u (𝓝 (G (t*u))):=
    g (t*u).toBox (t*u).val (fun n i => a n i.1*b n i.2)
     (fun i => l.mul (ha _) (hb _))
   simp only [F.mul] at T
   exact tendsto_nhds_unique T ((g _ _ a ha).add (g _ _ b hb))
 · intro s
   obtain ⟨C,hC⟩:=F.sumControl s
   refine ⟨C,fun b hb x y => ?_⟩
   obtain ⟨a,ha⟩:=l.entries b x
   obtain ⟨d,hd⟩:=l.entries b y
   exact le_of_tendsto_of_tendsto'
    (g b _ (fun n => a n+d n) (fun i => l.add (ha i) (hd i)))
    (((g b _ a ha).max (g b _ d hd)).add_const _)
    (fun _ => hC b hb _ _)
 · refine TF.ext fun t => tendsto_nhds_unique
    (g t.toBox _ (fun _ => t.val) (fun i => l.base (t.val i))) tendsto_const_nhds
omit h in
include l in
lemma temp (t:ℝ) (ht:0<t)
  (H : ∀ x,x≠0 → F.logVal x = ↑(Real.log ‖f x‖ / t)):
  ∃ G:TF P L,G.pullCoeff f=F∧G.AtTemp t:=by
 let q (r:ℝ):=wbScale t⁻¹ (wbExp.symm r.toNNReal)
 have c:Continuous q:=(continuous_wbScale (inv_pos.mpr ht)).comp
  (wbExp.symm.continuous.comp continuous_real_toNNReal)
 have e {r:ℝ} (hr:0<r):q r = ↑(Real.log r/t):=by
  have r1:wbExp.symm r.toNNReal = ↑(Real.log r):=by
   apply wbExp.injective
   apply NNReal.eq
   simp [hr.le,Real.exp_log hr]
  unfold q; rw [r1,wbScale_coe,div_eq_inv_mul]
 have z:wbExp.symm 0=⊥:=by rw [←wbExp_bot,wbExp.symm_apply_apply]
 have hf x:F.logVal x=q ‖f x‖ := by
  by_cases x0:x=0
  · simp [x0,q,z]
  · rw [H x x0,e (norm_pos_iff.mpr ((map_ne_zero f).mpr x0))]
 have sc:l.Scalars F (fun x => q ‖x‖):=by
  intro x a ha
  simp only [hf]
  exact (c.tendsto _).comp (l.norm_lim ha)
 obtain ⟨G,hg,r⟩:=l.extend F _ sc
 exact ⟨G,hg,fun x hx => (congrFun r x).trans (e (norm_pos_iff.mpr hx))⟩
end WeakLift
end CurveBSD.BSD.Flat
end
namespace CurveBSD.BSD.Flat
variable {P K L:Type} [Field K] [NormedField L]
lemma TF.extend_dense (F:TF P K) (f:K →+* L) (hd:DenseRange f)
  (t:ℝ) (ht:0<t) (h : ∀ x,x≠0 → F.logVal x = ↑(Real.log ‖f x‖ / t)):
  ∃ G:TF P L,G.pullCoeff f=F∧G.AtTemp t:=by
 exact (WeakLift.dense hd).temp F t ht h
end Flat
namespace P1
open Complex
def arch (p q:ℕ) (c:ℝ) (s:ℂ):ℂ:=
 exp (s*c/2)*Gammaℝ s^p*Gammaℝ (s+1)^q
def archLD (p q:ℕ) (c:ℝ) (s:ℂ):ℂ:=
 c/2+p*logDeriv Gammaℝ s+q*logDeriv Gammaℝ (s+1)
end CurveBSD.BSD.P1
end
