import Mathlib.CategoryTheory.Category.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Field.Defs
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Data.Set.Finite.Range
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Group.Hom.End
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Algebra.MvPolynomial.Variables
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Topology.Algebra.Star.Unitary
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Data.Nat.Prime.Defs
/- Adapted openai/math@0364b3e06d1c3b91010358658966a9ae79491f15 BSD, Apache-2.0.
Revised proofs, terms, names and dependencies. Source and licence in Bsd386Dispersion.
-/
abbrev BsdAux.TypeOf.{u} {T : Sort u} (_ : T) : Sort u := T
namespace BX.Follow
open CategoryTheory
universe u v
variable {C : Type u} [Category.{v} C] {P Q R S T : C}

theorem one {a : P ⟶ Q} {b : Q ⟶ R} {f : P ⟶ R}
    (e : a ≫ b = f) {Z : C} (w : R ⟶ Z) : a ≫ b ≫ w = f ≫ w := by
  rw [← Category.assoc, e]

theorem two {a : P ⟶ Q} {b : Q ⟶ S} {c : P ⟶ R} {d : R ⟶ S}
    (e : a ≫ b = c ≫ d) {Z : C} (w : S ⟶ Z) : a ≫ b ≫ w = c ≫ d ≫ w := by
  rw [← Category.assoc, e, Category.assoc]

theorem cancel {a : P ⟶ Q} {b : Q ⟶ P}
    (e : a ≫ b = 𝟙 P) {Z : C} (w : P ⟶ Z) : a ≫ b ≫ w = w := by
  rw [← Category.assoc, e, Category.id_comp]

theorem threeTwo {a : P ⟶ Q} {b : Q ⟶ R} {c : R ⟶ T} {d : P ⟶ S} {f : S ⟶ T}
    (e : a ≫ b ≫ c = d ≫ f) {Z : C} (w : T ⟶ Z) :
    a ≫ b ≫ c ≫ w = d ≫ f ≫ w := by
  simpa only [Category.assoc] using eq_whisker e w

end BX.Follow
noncomputable section
namespace CurveBSD.BSD.H
section
structure Format (P I:Type*) where
 agrees:P → I → I → Prop
 equivalence (p:P):Equivalence (agrees p)
 sep {i j}:(∀ p,agrees p i j) → i=j
 exists_mix (s:Set P) (i j):
  ∃ k,(∀ p∈s,agrees p k i)∧(∀ p∉s,agrees p k j)
 finite (i j):{p | ¬ agrees p i j}.Finite
lemma Format.ext {P I:Type*} {a₁ a₂:Format P I}
  (h1:a₁.agrees=a₂.agrees):a₁=a₂:=by
 cases a₁
 cases a₂
 simp only [Format.mk.injEq]
 exact h1
namespace Format
lemma agree_all {P I:Type*} {F G:Format P I}
  (h : ∀ p i j,F.agrees p i j ↔ G.agrees p i j):F=G:=by
 have eq:F.agrees=G.agrees:=funext fun p => funext fun i => funext fun j => propext (h p i j)
 cases F
 cases G
 cases eq
 rfl
variable {P Q I J K:Type*}
section
variable (F:Format P I)
lemma refl (p:P) (i:I):F.agrees p i i:=(F.equivalence p).refl i
lemma symm {p:P} {i j} (h:F.agrees p i j):F.agrees p j i:=
 (F.equivalence p).symm h
lemma trans {p:P} {i j k} (h:F.agrees p i j) (h':F.agrees p j k):
  F.agrees p i k:=(F.equivalence p).trans h h'
def On (t:Set P):Prop := ∀ p∉t, ∀ i j,F.agrees p i j
def support:Set P:={p | ¬ ∀ i j,F.agrees p i j}
lemma on_iff {t}:F.On t ↔ F.support⊆t:=by
 simp only [Set.subset_def,support,Set.mem_ofPred_eq,On]
 exact forall_congr' fun _ => not_imp_comm
lemma on_support:F.On F.support:=F.on_iff.mpr le_rfl
lemma finite_support [Finite I]:F.support.Finite:=by
 simpa [support, ← Set.ofPred_exists] using
  (Set.finite_iUnion fun i => Set.finite_iUnion fun j => F.finite i j)
def mix (s:Set P) (i j:I):I:=(F.exists_mix s i j).choose
lemma mix_in {s} {p} (h:p∈s) {i j}:F.agrees p (F.mix s i j) i:=
 (F.exists_mix s i j).choose_spec.1 p h
lemma mix_out {s} {p} (h:p∉s) {i j}:F.agrees p (F.mix s i j) j:=
 (F.exists_mix s i j).choose_spec.2 p h
lemma eq_mix {s i j k} (h : ∀ p∈s,F.agrees p k i)
  (g : ∀ p∉s,F.agrees p k j):k=F.mix s i j:=by
 refine F.sep fun p => ?_
 by_cases hp:p∈s
 · exact F.trans (h p hp) (F.symm (F.mix_in hp))
 · exact F.trans (g p hp) (F.symm (F.mix_out hp))
@[simp]
lemma mix_self (s i):F.mix s i i=i:=
 (F.eq_mix (fun _ _ => F.refl ..) (fun _ _ => F.refl ..)).symm
@[simp]
lemma mix_mix (s i j):
  F.mix s (F.mix s i j) (F.mix s j i)=i:=
 (F.eq_mix (fun _ h => F.symm (F.mix_in h))
  (fun _ h => F.symm (F.mix_out h))).symm
def Class (p:P):Type _:=Quotient (⟨_,F.equivalence p⟩:Setoid I)
instance [Finite I] (p:P):Finite (F.Class p):=by unfold Class; infer_instance
def coord (p:P):I → F.Class p:=Quotient.mk _
instance [h:Nonempty I] (p:P):Nonempty (F.Class p):=h.map (F.coord p)
lemma coord_surjective (p:P):Function.Surjective (F.coord p):=
 Quotient.mk_surjective
@[simp]
lemma coord_eq {p i j}:F.coord p i=F.coord p j ↔ F.agrees p i j:=
 ⟨Quotient.exact,fun h => Quotient.sound h⟩
def Local (p:P) {A:Sort*} (f:I → A):Prop:=
 ∀ ⦃i j⦄,F.agrees p i j → f i=f j
def Morph (G:Format P J) (f:I → J):Prop:=
 ∀ ⦃p i j⦄,F.agrees p i j → G.agrees p (f i) (f j)
lemma coord_local (p):F.Local p (F.coord p):=fun _ _ h => F.coord_eq.mpr h
end
variable {F:Format P I} {G:Format P J}
lemma Local.mix_in {p} {A:Sort*} {f} (h:F.Local p (A:=A) f)
  {s} (hp:p∈s) {i j}:f (F.mix s i j)=f i:=
 h (F.mix_in hp)
lemma Local.mix_out {p} {A:Sort*} {f} (h:F.Local p (A:=A) f)
  {s} (hp:p∉s) {i j}:f (F.mix s i j)=f j:=
 h (F.mix_out hp)
lemma Morph.mix {f} (h:F.Morph G f) (s i j):
  f (F.mix s i j)=G.mix s (f i) (f j):=
 G.eq_mix (fun _ hp => h (F.mix_in hp)) (fun _ hp => h (F.mix_out hp))
lemma On.mono {t t'} (h:F.On t) (g:t⊆t'):F.On t':=
 fun p hp => h p (mt (@g p) hp)
namespace On
lemma inject {t} (h:F.On t):
  Function.Injective (fun i (p:t) => F.coord p i):=by
 intro i j he
 exact F.sep fun p => by
  by_cases hp:p∈t
  · exact F.coord_eq.mp (congrFun he ⟨p,hp⟩)
  · exact h p hp i j
end On
lemma surject (F:Format P I) {t:Set P} [Nonempty I] (ht:t.Finite):
  Function.Surjective (fun i (p:t) => F.coord p i):=by
 induction t,ht using Set.Finite.induction_on with
 | empty => exact fun _ => ⟨Classical.ofNonempty,funext fun p => p.2.elim⟩
 | @insert p t hp _ ih =>
   intro g
   obtain ⟨i,hi⟩:=ih (fun q => g ⟨q,Set.mem_insert_of_mem p q.2⟩)
   obtain ⟨j,hj⟩:=F.coord_surjective p (g ⟨p,Set.mem_insert _ _⟩)
   refine ⟨F.mix t i j,funext ?_⟩
   rintro ⟨q,rfl|hq⟩
   · exact (F.coord_local q |>.mix_out hp).trans hj
   · exact (F.coord_local q |>.mix_in hq).trans (congrFun hi ⟨q,hq⟩)
def On.equiv [Nonempty I] {t} (h:F.On t) (ht:t.Finite):
  I ≃ ((p:t) → F.Class p):=
 Equiv.ofBijective _ ⟨h.inject,F.surject ht⟩
@[simp]
lemma On.equiv_apply [Nonempty I] {t} (h:F.On t) (ht) (i p):
  h.equiv ht i p=F.coord p i:=rfl
def leg (p:P) (I:Type*):Format P I where
 agrees q i j:=p=q → i=j
 equivalence _:=
  ⟨fun _ _ => rfl,fun h e => (h e).symm,fun h g e => (h e).trans (g e)⟩
 sep h:=h p rfl
 exists_mix s i j:=by
  by_cases hp:p∈s
  · exact ⟨i,fun _ _ _ => rfl,by rintro _ h rfl; exact (h hp).elim⟩
  · exact ⟨j,by rintro _ h rfl; exact (hp h).elim,fun _ _ _ => rfl⟩
 finite _ _:=(Set.finite_singleton p).subset fun q h =>
  (of_not_not fun hp => h (fun e => (hp e.symm).elim))
@[simp]
lemma leg_agrees {p q:P} {i j:I}:
  (leg p I).agrees q i j ↔ (p=q → i=j):=Iff.rfl
lemma leg_on {p:P} {t} (hp:p∈t) (I:Type*):(leg p I).On t:=by
 rintro q h _ _ rfl; exact (h hp).elim
def tiny (P I:Type*) [Subsingleton I]:Format P I where
 agrees _ _ _:=True
 equivalence _:=⟨fun _ => True.intro,fun _ => True.intro,fun _ _ => True.intro⟩
 sep _:=Subsingleton.elim ..
 exists_mix _ i _:=⟨i,by simp⟩
 finite _ _:=by simp
@[simp]
lemma tiny_agrees [Subsingleton I] (p:P) (i j:I):(tiny P I).agrees p i j:=trivial
instance [Subsingleton I]:Subsingleton (Format P I):=by
 constructor; intro F G; apply agree_all; intro p i j; cases Subsingleton.elim i j
 exact iff_of_true (F.refl ..) (G.refl ..)
def prod (F:Format P I) (G:Format P J):Format P (I×J) where
 agrees p a b:=F.agrees p a.1 b.1∧G.agrees p a.2 b.2
 equivalence _:=
  ⟨fun _ => ⟨F.refl .., G.refl ..⟩,
   fun h => ⟨F.symm h.1,G.symm h.2⟩,
   fun h k => ⟨F.trans h.1 k.1,G.trans h.2 k.2⟩⟩
 sep h:=Prod.ext (F.sep fun p => (h p).1) (G.sep fun p => (h p).2)
 exists_mix s a b:=
  ⟨(F.mix s a.1 b.1,G.mix s a.2 b.2),
   fun _ hp => ⟨F.mix_in hp,G.mix_in hp⟩,
   fun _ hp => ⟨F.mix_out hp,G.mix_out hp⟩⟩
 finite i j:=
  ((F.finite i.1 j.1).union (G.finite i.2 j.2)).subset fun _ h => not_and_or.mp h
@[simp]
lemma prod_agrees {p a b}:
  (F.prod G).agrees p a b ↔ F.agrees p a.1 b.1∧G.agrees p a.2 b.2:=Iff.rfl
lemma morph_fst:(F.prod G).Morph F Prod.fst:=fun _ _ _ h => h.1
lemma morph_snd:(F.prod G).Morph G Prod.snd:=fun _ _ _ h => h.2
@[simp]
lemma prod_mix (s a b):
  (F.prod G).mix s a b=(F.mix s a.1 b.1,G.mix s a.2 b.2):=
 Prod.ext (morph_fst.mix s a b) (morph_snd.mix s a b)
lemma On.prod {t} (h:F.On t) (g:G.On t):(F.prod G).On t:=
 fun _ hp _ _ => ⟨h _ hp ..,g _ hp ..⟩
section
variable {L:Type*} [Finite L] {ι:L → Type*}
def pi (F : ∀ l,Format P (ι l)):Format P (∀ l,ι l) where
 agrees p a b := ∀ l,(F l).agrees p (a l) (b l)
 equivalence _:=
  ⟨fun _ l => (F l).refl ..,
   fun h l => (F l).symm (h l),
   fun h g l => (F l).trans (h l) (g l)⟩
 sep h:=funext fun l => (F l).sep fun p => h p l
 exists_mix s a b:=
  ⟨fun l => (F l).mix s (a l) (b l),
   fun _ hp l => (F l).mix_in hp,
   fun _ hp l => (F l).mix_out hp⟩
 finite a b:=by
  simpa only [not_forall,Set.ofPred_exists] using
   Set.finite_iUnion fun l => (F l).finite (a l) (b l)
@[simp]
lemma pi_agrees {F : ∀ l,Format P (ι l)} {p a b}:
  (pi F).agrees p a b ↔ ∀ l,(F l).agrees p (a l) (b l):=Iff.rfl
lemma morph_apply {F : ∀ l,Format P (ι l)} (l):
  (pi F).Morph (F l) (fun a => a l):=fun _ _ _ h => h l
@[simp]
lemma pi_mix {F : ∀ l,Format P (ι l)} (s a b l):
  (pi F).mix s a b l=(F l).mix s (a l) (b l):=
 (morph_apply l).mix ..
lemma pi_on {F : ∀ l,Format P (ι l)} {t} (h : ∀ l,(F l).On t):
  (pi F).On t:=fun _ hp _ _ l => h l _ hp ..
def legs (x:L → P):Format P (∀ l,ι l):=pi (fun l => leg (x l) (ι l))
@[simp]
lemma legs_agrees {x:L → P} {a b : ∀ l,ι l} {p}:
  (legs x).agrees p a b ↔ ∀ l,x l=p → a l=b l:=Iff.rfl
lemma legs_on {x:L → P} {t} (h : ∀ l,x l∈t):
  (legs (ι:=ι) x).On t:=pi_on fun l => leg_on (h l) _
end
def map (F:Format P I) (f:P → Q):Format Q I where
 agrees q i j := ∀ p,f p=q → F.agrees p i j
 equivalence _:=
  ⟨fun _ _ _ => F.refl ..,
   fun h _ e => F.symm (h _ e),
   fun h g _ e => F.trans (h _ e) (g _ e)⟩
 sep h:=F.sep fun _ => h _ _ rfl
 exists_mix s i j:=
  ⟨F.mix (f ⁻¹' s) i j,
   by rintro _ hp p rfl; exact F.mix_in hp,
   by rintro _ hp p rfl; exact F.mix_out hp⟩
 finite i j:=by
  apply ((F.finite i j).image f).subset
  intro q h
  obtain ⟨p,h⟩:=not_forall.mp h
  exact ⟨p,(Classical.not_imp.mp h).2,(Classical.not_imp.mp h).1⟩
@[simp]
lemma map_agrees {f:P → Q} {q i j}:
  (F.map f).agrees q i j ↔ ∀ p,f p=q → F.agrees p i j:=Iff.rfl
@[simp]
lemma map_mix (f:P → Q) (s i j):
  (F.map f).mix s i j=F.mix (f ⁻¹' s) i j:=by
 symm
 apply eq_mix
 · rintro _ hp _ rfl; exact F.mix_in hp
 · rintro _ hp _ rfl; exact F.mix_out hp
@[simp]
lemma map_id (F:Format P I):F.map id=F:=by apply agree_all; intro p₀ i₀ j₀; simp
@[simp]
lemma map_map {R:Type*} (f:P → Q) (g:Q → R):
  (F.map f).map g=F.map (fun p => g (f p)):=by
 apply agree_all; intro p₀ i₀ j₀
 exact ⟨fun h p e => h _ e p rfl,by rintro h _ e p rfl; exact h p e⟩
@[simp]
lemma map_prod (f:P → Q):
  (F.prod G).map f=(F.map f).prod (G.map f):=by apply agree_all; intro p₀ i₀ j₀; simp [forall_and]
@[simp]
lemma map_leg (p:P) (I:Type*) (f:P → Q):
  (leg p I).map f=leg (f p) I:=by
 apply agree_all; intro p₀ i₀ j₀
 exact ⟨fun h e => h p e rfl,by rintro h _ e rfl; exact h e⟩
@[simp]
lemma map_pi {L:Type*} [Finite L] {ι:L → Type*}
  (F : ∀ l,Format P (ι l)) (f:P → Q):
  (pi F).map f=pi (fun l => (F l).map f):=by
 apply agree_all; intro p₀ i₀ j₀
 exact ⟨fun h l p e => h p e l,fun h p e l => h l p e⟩
@[simp]
lemma map_legs {L:Type*} [Finite L] {ι:L → Type*}
  (x:L → P) (f:P → Q):
  (legs (ι:=ι) x).map f=legs (fun l => f (x l)):=by simp [legs]
lemma On.map {t s} {f:P → Q} (h:F.On t) (hf:Set.MapsTo f t s):
  (F.map f).On s:=by
 rintro _ hp _ _ p rfl; exact h p (mt (@hf p) hp) ..
lemma Morph.map {u} (h:F.Morph G u) (f:P → Q):
  (F.map f).Morph (G.map f) u:=fun _ _ _ e _ g => h (e _ g)
def Sep (F:Format P I) {R:Type*} [CommMonoid R] (u:I → R):Prop:=
 ∀ s i j,u (F.mix s i j)*u (F.mix s j i)=u i*u j
section
variable {R:Type*} [CommMonoid R]
lemma Sep.mul {u v:I → R} (h:F.Sep u) (g:F.Sep v):
  F.Sep (fun i => u i*v i):=by
 intro s i j
 rw [mul_mul_mul_comm,h,g,mul_mul_mul_comm]
lemma Local.sep {p} {u:I → R} (h:F.Local p u):F.Sep u:=by
 intro s i j
 by_cases hp:p∈s
 · rw [h.mix_in hp,h.mix_in hp]
 · rw [h.mix_out hp,h.mix_out hp,mul_comm]
lemma Sep.const (a:R):F.Sep (fun _ => a):=fun _ _ _ => rfl
lemma Sep.comp {u:J → R} (h:G.Sep u) (f) (hf:F.Morph G f):
  F.Sep (fun i => u (f i)):=by
 intro s i j; dsimp only; rw [hf.mix,hf.mix,h]
lemma Sep.map {u:I → R} (h:F.Sep u) (f:P → Q):(F.map f).Sep u:=by
 intro s i j; rw [map_mix,map_mix,h]
lemma Sep.prod {α:Type*} {s:Finset α} {u:α → I → R}
  (h : ∀ a∈s,F.Sep (u a)):
  F.Sep (fun i => ∏ a∈s,u a i):=by
 intro t i j
 simpa only [← Finset.prod_mul_distrib] using Finset.prod_congr
  (s₁:=s) rfl (fun a ha => h a ha t i j)
lemma Sep.congr {u v:I → R} (h:F.Sep u) (e : ∀ i,u i=v i):
  F.Sep v:=funext e ▸ h
lemma Sep.fst {u:I → R} (h:F.Sep u):
  (F.prod G).Sep (fun z => u z.1):=h.comp _ morph_fst
lemma Sep.snd {u:J → R} (h:G.Sep u):
  (F.prod G).Sep (fun z => u z.2):=h.comp _ morph_snd
end
def ASep (F:Format P I) {R:Type*} [AddCommMonoid R] (u:I → R):Prop:=
 ∀ s i j,u (F.mix s i j)+u (F.mix s j i)=u i+u j
section
variable {R:Type*} [AddCommMonoid R]
lemma ASep.add {u v:I → R} (h:F.ASep u) (g:F.ASep v):
  F.ASep (fun i => u i+v i):=by
 intro s i j
 rw [add_add_add_comm,h,g,add_add_add_comm]
lemma Local.asep {p} {u:I → R} (h:F.Local p u):F.ASep u:=by
 intro s i j
 by_cases hp:p∈s
 · rw [h.mix_in hp,h.mix_in hp]
 · rw [h.mix_out hp,h.mix_out hp,add_comm]
lemma ASep.const (a:R):F.ASep (fun _ => a):=fun _ _ _ => rfl
lemma ASep.comp {u:J → R} (h:G.ASep u) (f) (hf:F.Morph G f):
  F.ASep (fun i => u (f i)):=by
 intro s i j; dsimp only; rw [hf.mix,hf.mix,h]
lemma ASep.map {u:I → R} (h:F.ASep u) (f:P → Q):(F.map f).ASep u:=by
 intro s i j; rw [map_mix,map_mix,h]
lemma ASep.sum {α:Type*} {s:Finset α} {u:α → I → R}
  (h : ∀ a∈s,F.ASep (u a)):
  F.ASep (fun i => ∑ a∈s,u a i):=by
 intro t i j
 simpa only [← Finset.sum_add_distrib] using Finset.sum_congr
  (s₁:=s) rfl (fun a ha => h a ha t i j)
lemma ASep.congr {u v:I → R} (h:F.ASep u) (e : ∀ i,u i=v i):
  F.ASep v:=funext e ▸ h
lemma ASep.fst {u:I → R} (h:F.ASep u):
  (F.prod G).ASep (fun z => u z.1):=h.comp _ morph_fst
lemma ASep.snd {u:J → R} (h:G.ASep u):
  (F.prod G).ASep (fun z => u z.2):=h.comp _ morph_snd
end
lemma Sep.delta {R:Type*} [CommMonoidWithZero R] [DecidableEq J]
  (f g) (hf:F.Morph G f) (hg:F.Morph G g):
  F.Sep (fun i => if f i=g i then (1:R) else 0):=by
 intro s i j
 dsimp only
 rw [hf.mix,hf.mix,hg.mix,hg.mix]
 simp only [ite_mul,one_mul,zero_mul, ← ite_and]
 congr 1
 apply propext
 constructor
 · rintro ⟨h,e⟩
   exact ⟨by simpa using congrArg₂ (G.mix s) h e,by simpa using congrArg₂ (G.mix s) e h⟩
 · rintro ⟨h,e⟩; rw [h,e]; exact ⟨rfl,rfl⟩
lemma Sep.sum_right {R:Type*} [CommSemiring R] [Fintype J]
  {u:I×J → R} (h:(F.prod G).Sep u):
  F.Sep (fun i => ∑ j,u (i,j)):=by
 intro s i i'
 simp only [Finset.sum_mul,Finset.mul_sum, ← Fintype.sum_prod_type']
 let e:J×J ≃ J×J:=
  { toFun:=fun a => (G.mix s a.1 a.2,G.mix s a.2 a.1)
    invFun:=fun a => (G.mix s a.1 a.2,G.mix s a.2 a.1)
    left_inv:=by intro a; simp
    right_inv:=by intro a; simp }
 exact Eq.symm (Fintype.sum_equiv e _ _ fun a => by
  simpa [e] using (h s (i,a.2) (i',a.1)).symm)
lemma local_shot (F:Format P I) (p:P) (b:I):
  F.Local p (fun i => F.mix {p} i b):=by
 rintro i j h
 apply eq_mix
 · rintro _ rfl
   exact F.trans (F.mix_in (Set.mem_singleton _)) h
 · exact fun _ h => F.mix_out h
lemma Sep.normalized {R:Type*} [CommMonoid R] {u:I → R} (h:F.Sep u)
  (b) (hb:u b=1) (s:Finset P) (i)
  (hi : ∀ p∉s,F.agrees p i b):
  u i = ∏ p∈s,u (F.mix {p} i b):=by
 classical
 induction s using Finset.induction_on generalizing i with
 | empty =>
   rw [F.sep (fun p => hi p (by simp)),hb,Finset.prod_empty]
 | @insert p s hp ih =>
   rw [Finset.prod_insert hp]
   have H:=h {p} i b
   rw [hb,mul_one] at H
   rw [← H,ih (F.mix _ b i)]
   · apply congrArg
     refine Finset.prod_congr rfl fun q hq => ?_
     have he:q∉({p}:Set P):=fun e => hp ((Set.mem_singleton_iff.mp e) ▸ hq)
     exact congrArg u (F.local_shot _ _ (F.mix_out he))
   · intro q hq
     by_cases he:q=p
     · exact F.mix_in (Set.mem_singleton_iff.mpr he)
     · exact F.trans (F.mix_out (mt Set.mem_singleton_iff.mp he)) (hi _ (by simp [he,hq]))
lemma ASep.normalized {R:Type*} [AddCommMonoid R] {u:I → R} (h:F.ASep u)
  (b) (hb:u b=0) (s:Finset P) (i)
  (hi : ∀ p∉s,F.agrees p i b):
  u i = ∑ p∈s,u (F.mix {p} i b):=by
 classical
 induction s using Finset.induction_on generalizing i with
 | empty =>
   rw [F.sep (fun p => hi p (by simp)),hb,Finset.sum_empty]
 | @insert p s hp ih =>
   rw [Finset.sum_insert hp]
   have H:=h {p} i b
   rw [hb,add_zero] at H
   rw [← H,ih (F.mix _ b i)]
   · apply congrArg
     refine Finset.sum_congr rfl fun q hq => ?_
     have he:q∉({p}:Set P):=fun e => hp ((Set.mem_singleton_iff.mp e) ▸ hq)
     exact congrArg u (F.local_shot _ _ (F.mix_out he))
   · intro q hq
     by_cases he:q=p
     · exact F.mix_in (Set.mem_singleton_iff.mpr he)
     · exact F.trans (F.mix_out (mt Set.mem_singleton_iff.mp he)) (hi _ (by simp [he,hq]))
lemma Sep.factor {R:Type*} [CommGroupWithZero R] {u:I → R} (h:F.Sep u)
  (b) (hb:u b≠0) (s:Finset P) (i)
  (hi : ∀ p∉s,F.agrees p i b):
  u i=u b * ∏ p∈s,((u b)⁻¹*u (F.mix {p} i b)):=by
 have e:=((Sep.const (u b)⁻¹).mul h).normalized b (inv_mul_cancel₀ hb) s i hi
 rw [← e,mul_inv_cancel_left₀ hb]
lemma ASep.factor {R:Type*} [AddCommGroup R] {u:I → R} (h:F.ASep u)
  (b) (s:Finset P) (i)
  (hi : ∀ p∉s,F.agrees p i b):
  u i=u b + ∑ p∈s,(-u b+u (F.mix {p} i b)):=by
 have e:=((ASep.const (-u b)).add h).normalized b (neg_add_cancel _) s i hi
 rw [← e,add_neg_cancel_left]
end Format
end
section
variable {P Q I J K:Type}
namespace Format
variable {F:Format P I} {G:Format P J}
lemma morph_id (F:Format P I):F.Morph F id:=
 fun _ _ _ => id
lemma Morph.comp {H:Format P K} {g f} (hg:G.Morph H g) (hf:F.Morph G f):
  F.Morph H (fun i => g (f i)):=
 fun _ _ _ e => hg (hf e)
lemma morph_const (j:J):F.Morph G (fun _ => j):=
 fun _ _ _ _ => G.refl ..
lemma Morph.prod {H:Format P K} {f g}
  (hf:F.Morph G f) (hg:F.Morph H g):
  F.Morph (G.prod H) (fun i => (f i,g i)):=
 fun _ _ _ e => ⟨hf e,hg e⟩
def Rect (F:Format P I) (s:Set I):Prop:=
 ∀ t, ∀ ⦃i j⦄,i∈s → j∈s → F.mix t i j∈s
lemma rect_univ (F:Format P I):F.Rect Set.univ:=
 fun _ _ _ _ _ => True.intro
lemma rect_singleton (F:Format P I) (i:I):F.Rect {i}:=by
 rintro t x y (hx:x=i) (hy:y=i)
 simp [hx,hy]
lemma Rect.image {s} (hs:F.Rect s) {f} (hf:F.Morph G f):
  G.Rect (f '' s):=by
 rintro t _ _ ⟨i,hi,rfl⟩ ⟨j,hj,rfl⟩
 exact ⟨_,hs t hi hj,hf.mix ..⟩
def sub (F:Format P I) {s} (hs:F.Rect s):Format P s where
 agrees p i j:=F.agrees p i j
 equivalence _:=⟨fun _ => F.refl ..,fun h => F.symm h,fun h g => F.trans h g⟩
 sep h:=Subtype.ext (F.sep h)
 exists_mix t i j:=
  ⟨⟨_,hs t i.2 j.2⟩,fun _ h => F.mix_in h,fun _ h => F.mix_out h⟩
 finite i j:=F.finite i j
@[simp] theorem sub_agrees {s} {hs:F.Rect s} (p i j):
  (F.sub hs).agrees p i j ↔ F.agrees p i j:=Iff.rfl
lemma morph_sub {s} (hs:F.Rect s):(F.sub hs).Morph F Subtype.val:=
 fun _ _ _ => id
def hull (F:Format P I) (s:Set I):Set I:=
 {i | s.Nonempty ∧ ∀ p, ∃ j∈s,F.agrees p i j}
lemma subset_hull (F:Format P I) (s):s⊆F.hull s:=
 fun _ h => ⟨⟨_,h⟩,fun _ => ⟨_,h,F.refl ..⟩⟩
lemma rect_hull (F:Format P I) (s):F.Rect (F.hull s):=by
 intro t i j a b
 refine ⟨a.1,fun p => ?_⟩
 by_cases hp:p∈t
 · obtain ⟨k,hk,h⟩:=a.2 p
   exact ⟨k,hk,F.trans (F.mix_in hp) h⟩
 · obtain ⟨k,hk,h⟩:=b.2 p
   exact ⟨k,hk,F.trans (F.mix_out hp) h⟩
lemma finite_hull (F:Format P I) {s:Set I} (hs:s.Finite):
  (F.hull s).Finite:=by
 have:=hs.to_subtype
 let t := ⋃ i:s, ⋃ j:s,{p | ¬F.agrees p i j}
 have:Finite t:=(Set.finite_iUnion fun (i:s) =>
  Set.finite_iUnion fun (j:s) => F.finite i j).to_subtype
 choose w hw hw' using fun i:F.hull s => i.2.2
 let f (i:F.hull s) (p:t):s:=⟨w i p,hw i p⟩
 refine Set.finite_coe_iff.mp (Finite.of_injective f ?_)
 intro i j h
 refine Subtype.ext (F.sep fun p => F.trans (hw' i p) (F.trans ?_ (F.symm (hw' j p))))
 by_cases hp:p∈t
 · have:w i p=w j p:=congrArg Subtype.val (congrFun h ⟨p,hp⟩)
   rw [this]
   exact F.refl ..
 · exact not_not.mp fun h => hp (Set.mem_iUnion.mpr ⟨⟨_,hw i p⟩,
    Set.mem_iUnion.mpr ⟨⟨_,hw j p⟩,h⟩⟩)
end Format
structure Layout (P I:Type) where
 fmt:Format P I
 score:I → ℝ
 sep:fmt.ASep score
lemma Layout.ext {P I:Type} {a₁ a₂:Layout P I}
  (h1:a₁.fmt=a₂.fmt) (h2:a₁.score=a₂.score):a₁=a₂:=by
 cases a₁
 cases a₂
 simp only [Layout.mk.injEq]
 exact ⟨h1,h2⟩
def Format.layout (F:Format P I) (c:ℝ:=0):Layout P I:=
 ⟨F,fun _ => c,Format.ASep.const c⟩
@[simp] lemma Format.layout_fmt (F:Format P I) (c):(F.layout c).fmt=F:=rfl
@[simp] lemma Format.layout_score (F:Format P I) (c i):(F.layout c).score i=c:=rfl
namespace Layout
def tiny (P I:Type) [Subsingleton I] (c:ℝ:=0):Layout P I:=
 (Format.tiny P I).layout c
@[simp] lemma tiny_fmt [Subsingleton I] (c):(tiny P I c).fmt=Format.tiny P I:=rfl
@[simp] lemma tiny_score [Subsingleton I] (c i):(tiny P I c).score i=c:=rfl
def leg (p:P) (w:I → ℝ):Layout P I:=
 ⟨Format.leg p _,w,Format.Local.asep (p:=p) (fun _ _ h => congrArg w (h rfl))⟩
@[simp] lemma leg_fmt (p:P) (w:I → ℝ):(leg p w).fmt=Format.leg p I:=rfl
@[simp] lemma leg_score (p:P) (w:I → ℝ):(leg p w).score=w:=rfl
section
variable (L:Layout P I) (M:Layout P J)
def prod:Layout P (I×J):=
 ⟨L.fmt.prod M.fmt,fun x => L.score x.1+M.score x.2,L.sep.fst.add M.sep.snd⟩
@[simp] lemma prod_fmt:(L.prod M).fmt=L.fmt.prod M.fmt:=rfl
@[simp] lemma prod_score (x):(L.prod M).score x=L.score x.1+M.score x.2:=rfl
def map (f:P → Q):Layout Q I:=
 ⟨L.fmt.map f,L.score,L.sep.map f⟩
@[simp] lemma map_fmt (f:P → Q):(L.map f).fmt=L.fmt.map f:=rfl
@[simp] lemma map_score (f:P → Q):(L.map f).score=L.score:=rfl
def scale (t:ℝ):Layout P I:=
 ⟨L.fmt,fun x => t*L.score x,
  by intro s i j; rw [←mul_add,←mul_add,L.sep]⟩
@[simp] lemma scale_fmt (t):(L.scale t).fmt=L.fmt:=rfl
@[simp] lemma scale_score (t i):(L.scale t).score i=t*L.score i:=rfl
def shift (c:ℝ):Layout P I:=
 ⟨L.fmt,fun x => L.score x+c,L.sep.add (Format.ASep.const _)⟩
@[simp] lemma shift_fmt (c):(L.shift c).fmt=L.fmt:=rfl
@[simp] lemma shift_score (c i):(L.shift c).score i=L.score i+c:=rfl
def pull {F:Format P J} {f} (h:F.Morph L.fmt f):Layout P J:=
 ⟨F,fun j => L.score (f j),L.sep.comp f h⟩
@[simp] lemma pull_fmt {F:Format P J} {f} (h:F.Morph L.fmt f):
  (L.pull h).fmt=F:=rfl
@[simp] lemma pull_score {F:Format P J} {f} (h:F.Morph L.fmt f) (j):
  (L.pull h).score j=L.score (f j):=rfl
def sub {s} (hs:L.fmt.Rect s):Layout P s:=
 L.pull (Format.morph_sub hs)
@[simp] lemma sub_fmt {s} (hs:L.fmt.Rect s):
  (L.sub hs).fmt=L.fmt.sub hs:=rfl
@[simp] lemma sub_score {s} (hs:L.fmt.Rect s) (i):
  (L.sub hs).score i=L.score i:=rfl
end
section
variable {A:Type} [Fintype A] {ι:A → Type}
def pi (L : ∀ a,Layout P (ι a)):Layout P (∀ a,ι a):=
 ⟨Format.pi (fun a => (L a).fmt),fun x => ∑ a,(L a).score (x a),
  Format.ASep.sum (fun a _ => (L a).sep.comp _ (Format.morph_apply a))⟩
@[simp] lemma pi_fmt (L : ∀ a,Layout P (ι a)):
  (pi L).fmt=Format.pi (fun a => (L a).fmt):=rfl
@[simp] lemma pi_score (L : ∀ a,Layout P (ι a)) (x):
  (pi L).score x = ∑ a,(L a).score (x a):=rfl
def legs (p:A → P) (w : ∀ a,ι a → ℝ):Layout P (∀ a,ι a):=
 pi (fun a => leg (p a) (w a))
@[simp] lemma legs_fmt (p:A → P) (w : ∀ a,ι a → ℝ):
  (legs p w).fmt=Format.legs p:=rfl
@[simp] lemma legs_score (p:A → P) (w : ∀ a,ι a → ℝ) (x):
  (legs p w).score x = ∑ a,w a (x a):=rfl
end
@[simp] lemma map_id (L:Layout P I):L.map id=L:=
 Layout.ext (by simp) rfl
@[simp] lemma map_map (L:Layout P I) {R:Type} (f:P → Q) (g:Q → R):
  (L.map f).map g=L.map (fun p => g (f p)):=
 Layout.ext (by simp) rfl
@[simp] lemma map_prod (L:Layout P I) (M:Layout P J) (f:P → Q):
  (L.prod M).map f=(L.map f).prod (M.map f):=
 Layout.ext (by simp) rfl
@[simp] lemma map_leg (p:P) (w:I → ℝ) (f:P → Q):
  (leg p w).map f=leg (f p) w:=
 Layout.ext (by simp) rfl
@[simp] lemma map_pi {A:Type} [Fintype A] {ι:A → Type}
  (L : ∀ a,Layout P (ι a)) (f:P → Q):
  (pi L).map f=pi (fun a => (L a).map f):=
 Layout.ext (by simp) rfl
end Layout
def Step [Dist P] (t:ℝ) (x y z:P):Prop:=
 dist x z=t*dist x y∧dist y z=(1-t)*dist x y
lemma Step.refl [PseudoMetricSpace P] (t:ℝ) (x:P):Step t x x x:=by
 simp [Step]
structure Ride (P:Type) [Dist P] (t:ℝ) where
 x:P
 y:P
 z:P
 step:Step t x y z
namespace Layout
variable [PseudoMetricSpace P] {t:ℝ}
def Interp (t:ℝ) (L M N:Layout P I):Prop:=
 (∃ H:Format (Ride P t) I,
  L.fmt=H.map Ride.x∧M.fmt=H.map Ride.y∧N.fmt=H.map Ride.z ∧
  H.ASep L.score∧H.ASep M.score∧H.ASep N.score) ∧
 ∀ i,N.score i=(1-t)*L.score i+t*M.score i
lemma interp_map {L M N:Layout Q I}
  (hm:M.fmt=L.fmt) (hn:N.fmt=L.fmt)
  {x y z:Q → P} (h : ∀ i,Step t (x i) (y i) (z i))
  (hs : ∀ i,N.score i=(1-t)*L.score i+t*M.score i):
  Interp t (L.map x) (M.map y) (N.map z):=by
 let f (i:Q):Ride P t:=⟨x i,y i,z i,h i⟩
 refine ⟨⟨L.fmt.map f, ?_,?_,?_,L.sep.map _,(hm ▸ M.sep).map _,(hn ▸ N.sep).map _⟩,hs⟩ <;>
  simp [hm,hn,f]
lemma Interp.refl (t:ℝ) (L:Layout P I):Interp t L L L:=by
 rw [← map_id L]
 exact interp_map rfl rfl (fun _ => Step.refl ..) (by simp [sub_mul])
lemma Interp.leg {x y z:P} (h:Step t x y z) {a b c:I → ℝ}
  (hs : ∀ i,c i=(1-t)*a i+t*b i):
  Interp t (leg x a) (leg y b) (leg z c):=by
 have:=interp_map (L:=Layout.leg () a) (M:=Layout.leg () b) (N:=Layout.leg () c) rfl rfl
  (x:=fun _ => x) (y:=fun _ => y) (z:=fun _ => z) (fun _ => h) hs
 simpa using this
lemma Interp.prod {L M N:Layout P I} {L' M' N':Layout P J}
  (h:Interp t L M N) (g:Interp t L' M' N'):
  Interp t (L.prod L') (M.prod M') (N.prod N'):=by
 obtain ⟨⟨H,h₁,h₂,h₃,h₄,h₅,h₆⟩,hs⟩:=h
 obtain ⟨⟨G,g₁,g₂,g₃,g₄,g₅,g₆⟩,gs⟩:=g
 refine ⟨⟨H.prod G,by simp [h₁,g₁],by simp [h₂,g₂],by simp [h₃,g₃],
  h₄.fst.add g₄.snd,h₅.fst.add g₅.snd,h₆.fst.add g₆.snd⟩,fun i => ?_⟩
 simp only [prod_score,hs,gs,mul_add]
 exact add_add_add_comm ..
end Layout
end
section
variable {P Q K R Λ Γ I J:Type}
structure Match [Zero K] (L:Layout P I) (a:Λ → I → K)
  (M:Layout P J) (b:Λ → J → K) (r:I → J → Prop):Prop where
 left {l i} (h:a l i≠0) : ∃ j,r i j
 right {l j} (h:b l j≠0) : ∃ i,r i j
 agrees {i j i' j'} (h:r i j) (h':r i' j') (p:P):
  L.fmt.agrees p i i' ↔ M.fmt.agrees p j j'
 score {i j} (h:r i j):L.score i=M.score j
 entry {i j} (h:r i j) (l:Λ):a l i=b l j
namespace Match
section
variable [Zero K]
 {L:Layout P I} {a:Λ → I → K}
 {M:Layout P J} {b:Λ → J → K}
 {r:I → J → Prop}
lemma refl (L:Layout P I) (a:Λ → I → K):Match L a L a Eq where
 left _:=⟨_,rfl⟩
 right _:=⟨_,rfl⟩
 agrees h g _:=by rw [h,g]
 score h:=congrArg _ h
 entry h _:=congrArg _ h
lemma symm (h:Match L a M b r):Match M b L a (fun j i => r i j) where
 left:=h.right
 right:=h.left
 agrees g g' p:=(h.agrees g g' p).symm
 score g:=(h.score g).symm
 entry g l:=(h.entry g l).symm
lemma trans {I':Type} {N:Layout P I'} {c:Λ → I' → K} {s}
  (h:Match L a M b r) (g:Match M b N c s):
  Match L a N c (fun i k => ∃ j,r i j∧s j k) where
 left ha:=by
  obtain ⟨_,hr⟩:=h.left ha
  obtain ⟨_,hs⟩:=g.left ((h.entry hr _).symm.trans_ne ha)
  exact ⟨_,_,hr,hs⟩
 right hc:=by
  obtain ⟨_,hs⟩:=g.right hc
  obtain ⟨_,hr⟩:=h.right ((g.entry hs _).trans_ne hc)
  exact ⟨_,_,hr,hs⟩
 agrees:=by
  rintro _ _ _ _ ⟨_,a,b⟩ ⟨_,a',b'⟩ p
  exact (h.agrees a a' p).trans (g.agrees b b' p)
 score:=by
  rintro _ _ ⟨_,a,b⟩
  exact (h.score a).trans (g.score b)
 entry:=by
  rintro _ _ ⟨_,a,b⟩ l
  exact (h.entry a l).trans (g.entry b l)
lemma pull (h:Match L a M b r) (f:Γ → Λ):
  Match L (fun l => a (f l)) M (fun l => b (f l)) r where
 left ha:=h.left ha
 right hb:=h.right hb
 agrees:=h.agrees
 score:=h.score
 entry hr l:=h.entry hr (f l)
lemma mapCoeff [Zero R] (h:Match L a M b r) (f:K → R) (hf:f 0=0):
  Match L (fun l i => f (a l i)) M (fun l j => f (b l j)) r where
 left {l} _ ha:=h.left (l:=l) fun e => ha ((congrArg f e).trans hf)
 right {l} _ hb:=h.right (l:=l) fun e => hb ((congrArg f e).trans hf)
 agrees:=h.agrees
 score:=h.score
 entry hr l:=congrArg f (h.entry hr l)
lemma map (h:Match L a M b r) (f:P → Q):
  Match (L.map f) a (M.map f) b r where
 left:=h.left
 right:=h.right
 agrees hr hr' _:=forall_congr' fun p => imp_congr_right fun _ => h.agrees hr hr' p
 score:=h.score
 entry:=h.entry
lemma scale (h:Match L a M b r) (t:ℝ):
  Match (L.scale t) a (M.scale t) b r where
 left:=h.left
 right:=h.right
 agrees:=h.agrees
 score hr:=congrArg (t * ·) (h.score hr)
 entry:=h.entry
end
lemma prod [CommMonoidWithZero K] {L:Layout P I} {a:Λ → I → K}
  {M:Layout P J} {b:Λ → J → K} {r}
  {I' J':Type} {L':Layout P I'} {a':Λ → I' → K}
  {M':Layout P J'} {b':Λ → J' → K} {r'}
  (h:Match L a M b r) (g:Match L' a' M' b' r'):
  Match (L.prod L') (fun l i => a l i.1*a' l i.2)
   (M.prod M') (fun l i => b l i.1*b' l i.2)
   (fun i j => r i.1 j.1∧r' i.2 j.2) where
 left hh:=by
  obtain ⟨j,hj⟩:=h.left (left_ne_zero_of_mul hh)
  obtain ⟨k,hk⟩:=g.left (right_ne_zero_of_mul hh)
  exact ⟨(j,k),hj,hk⟩
 right hh:=by
  obtain ⟨j,hj⟩:=h.right (left_ne_zero_of_mul hh)
  obtain ⟨k,hk⟩:=g.right (right_ne_zero_of_mul hh)
  exact ⟨(j,k),hj,hk⟩
 agrees x y p:=and_congr (h.agrees x.1 y.1 p) (g.agrees x.2 y.2 p)
 score x:=congrArg₂ (· + ·) (h.score x.1) (g.score x.2)
 entry x l:=congrArg₂ (· * ·) (h.entry x.1 l) (g.entry x.2 l)
end Match
structure RawFactor (P K Λ:Type) where
 I:Type
 layout:Layout P I
 entry:Λ → I → K
instance [Zero K]:Setoid (RawFactor P K Λ) where
 r a b := ∃ r,Match a.layout a.entry b.layout b.entry r
 iseqv:=by
  constructor
  · exact fun _ => ⟨_,Match.refl ..⟩
  · rintro _ _ ⟨_,h⟩; exact ⟨_,h.symm⟩
  · rintro _ _ _ ⟨_,h⟩ ⟨_,g⟩; exact ⟨_,h.trans g⟩
def Factor (P K Λ:Type) [Zero K]:=
 Quotient (inferInstance:Setoid (RawFactor P K Λ))
def RawFactor.cls [Zero K] (a:RawFactor P K Λ):Factor P K Λ:=
 Quotient.mk _ a
namespace Factor
section
variable [Zero K]
def of (L:Layout P I) (a:Λ → I → K):Factor P K Λ:=
 RawFactor.cls ⟨_,L,a⟩
lemma of_eq {L:Layout P I} {a:Λ → I → K} {M:Layout P J} {b:Λ → J → K}:
  of L a=of M b ↔ ∃ r,Match L a M b r:=
 ⟨Quotient.exact,fun h => Quotient.sound h⟩
lemma of_congr {L M:Layout P I} {a b:Λ → I → K}
  (h:L=M) (e : ∀ l i,a l i=b l i):
  of L a=of M b:=
 congrArg₂ of h (funext fun l => funext <| e l)
lemma of_equiv {L:Layout P I} {a:Λ → I → K} {M:Layout P J} {b:Λ → J → K}
  (e:I ≃ J)
  (hf : ∀ p i j,L.fmt.agrees p i j ↔ M.fmt.agrees p (e i) (e j))
  (hs : ∀ i,L.score i=M.score (e i))
  (ha : ∀ l i,a l i=b l (e i)):
  of L a=of M b:=by
 apply of_eq.mpr
 exact ⟨fun i j => e i=j,{
  left _:=⟨_,rfl⟩
  right _:=e.surjective _
  agrees h h' _:=by subst_vars; exact hf ..
  score h:=by subst_vars; exact hs ..
  entry h _:=by subst_vars; exact ha ..
 }⟩
lemma induction {motive:Factor P K Λ → Prop} (a:Factor P K Λ)
  (of : ∀ I (L:Layout P I) (b:Λ → I → K),motive (of L b)):
  motive a:=
 Quotient.inductionOn a (fun _ => of ..)
def lift {α:Sort*} (f : ∀ {I},Layout P I → (Λ → I → K) → α)
  (h : ∀ {I J} {L:Layout P I} {a} {M:Layout P J} {b} {r},
   Match L a M b r → f L a=f M b):
  Factor P K Λ → α:=
 Quotient.lift (fun x:RawFactor P K Λ => f x.layout x.entry)
  (by rintro _ _ ⟨_,g⟩; exact h g)
def repr (A:Factor P K Λ):RawFactor P K Λ:=Quotient.out A
@[simp] lemma repr_cls (A:Factor P K Λ):A.repr.cls=A:=Quotient.out_eq _
@[simp] lemma of_repr (A:Factor P K Λ):of A.repr.layout A.repr.entry=A:=repr_cls A
end
variable [CommMonoidWithZero K]
instance:One (Factor P K Λ):=
 ⟨of (Layout.tiny P Unit) (fun _ _ => 1)⟩
lemma one_def:(1:Factor P K Λ) =
  of (Layout.tiny P Unit) (fun _ _ => 1):=rfl
instance:Mul (Factor P K Λ) where
 mul:=Quotient.lift₂
  (fun a b:RawFactor P K Λ => of (a.layout.prod b.layout)
   (fun l i => a.entry l i.1*b.entry l i.2))
  (by
   rintro _ _ _ _ ⟨_,h⟩ ⟨_,g⟩
   exact of_eq.mpr ⟨_,h.prod g⟩)
@[simp] theorem of_mul (L:Layout P I) (a:Λ → I → K)
  (M:Layout P J) (b:Λ → J → K):
  of L a*of M b=of (L.prod M) (fun l i => a l i.1*b l i.2):=rfl
instance:CommMonoid (Factor P K Λ) where
 mul_comm x y:=by
  cases x using Factor.induction; cases y using Factor.induction
  rw [of_mul,of_mul]
  apply of_equiv (Equiv.prodComm _ _)
  · intros; exact and_comm
  · intros; exact add_comm ..
  · intros; exact mul_comm ..
 one_mul x:=by
  cases x using Factor.induction
  rw [one_def,of_mul]
  apply of_equiv (Equiv.punitProd _)
  · intros; exact iff_of_eq (true_and _)
  · intros; exact zero_add _
  · intros; exact one_mul _
 mul_one x:=by
  cases x using Factor.induction
  rw [one_def,of_mul]
  apply of_equiv (Equiv.prodPUnit _)
  · intros; exact iff_of_eq (and_true _)
  · intros; exact add_zero _
  · intros; exact mul_one _
 mul_assoc x y z:=by
  cases x using Factor.induction; cases y using Factor.induction; cases z using Factor.induction
  simp only [of_mul]
  apply of_equiv (Equiv.prodAssoc ..)
  · intros; exact and_assoc
  · intros; exact add_assoc ..
  · intros; exact mul_assoc ..
lemma prod_of {A:Type} [Fintype A] {ι:A → Type}
  (L : ∀ u,Layout P (ι u)) (a : ∀ u,Λ → ι u → K):
  ∏ u,of (L u) (a u) =
   of (Layout.pi L) (fun l i => ∏ u,a u l (i u)):=by
 classical
 induction h:Fintype.card A using Nat.strong_induction_on generalizing A with
 | ind _ ih =>
 cases isEmpty_or_nonempty A
 · rw [Fintype.prod_empty,one_def]
   exact of_equiv (Equiv.ofUnique _ _) (by simp) (by simp) (by simp)
 · let x:A:=Classical.ofNonempty
   have lt:=Fintype.card_subtype_lt (p:=(· ≠ x)) (x:=x) (not_not.mpr rfl)
   rw [Fintype.prod_eq_mul_prod_subtype_ne _ x,ih _ (h ▸ lt)
     (fun i:{i // i≠x} => L i) (fun i => a i) rfl,of_mul]
   symm
   apply of_equiv (Equiv.piSplitAt x ι)
   · intro p i j
     constructor
     · exact fun h => ⟨h x,fun y => h y⟩
     · rintro ⟨hx,hr⟩ y
       by_cases hy:y=x
       · subst y; exact hx
       · exact hr ⟨y,hy⟩
   · intro i; exact Fintype.sum_eq_add_sum_subtype_ne _ x
   · intro l i; exact Fintype.prod_eq_mul_prod_subtype_ne _ x
def pull (f:Γ → Λ):Factor P K Λ →* Factor P K Γ where
 toFun:=lift (fun L a => of L (fun l => a (f l)))
  (fun h => of_eq.mpr ⟨_,h.pull _⟩)
 map_one':=rfl
 map_mul' x y:=by cases x using Factor.induction; cases y using Factor.induction; rfl
def map (f:P → Q):Factor P K Λ →* Factor Q K Λ where
 toFun:=lift (fun L a => of (L.map f) a)
  (fun h => of_eq.mpr ⟨_,h.map _⟩)
 map_one':=of_equiv (Equiv.refl Unit) (by simp) (by simp) (by simp)
 map_mul' x y:=by
  cases x using Factor.induction; cases y using Factor.induction
  exact of_congr (Layout.map_prod ..) (fun _ _ => rfl)
def scale (t:ℝ):Factor P K Λ →* Factor P K Λ where
 toFun:=lift (fun L a => of (L.scale t) a)
  (fun h => of_eq.mpr ⟨_,h.scale _⟩)
 map_one':=of_equiv (Equiv.refl Unit) (by simp) (by simp) (by simp)
 map_mul' x y:=by
  cases x using Factor.induction; cases y using Factor.induction
  exact of_congr (Layout.ext rfl (funext fun _ => mul_add ..)) (fun _ _ => rfl)
variable [CommMonoidWithZero R] {H:Type*} [FunLike H K R] [MonoidWithZeroHomClass H K R]
def mapCoeff (h:H):Factor P K Λ →* Factor P R Λ where
 toFun:=lift (fun L a => of L (fun l i => h (a l i)))
  (fun g => of_eq.mpr ⟨_,g.mapCoeff _ (map_zero h)⟩)
 map_one':=of_congr rfl (fun _ _ => map_one _)
 map_mul' x y:=by
  cases x using Factor.induction; cases y using Factor.induction
  exact of_congr rfl (fun _ _ => map_mul ..)
section
variable (L:Layout P I) (a:Λ → I → K)
@[simp] lemma pull_of (f:Γ → Λ):
  pull f (of L a)=of L (fun l => a (f l)):=rfl
@[simp] lemma map_of (f:P → Q):map f (of L a)=of (L.map f) a:=rfl
@[simp] lemma scale_of (t):scale t (of L a)=of (L.scale t) a:=rfl
@[simp] lemma mapCoeff_of (h:H):
  mapCoeff h (of L a)=of L (fun l i => h (a l i)):=rfl
end
variable (A:Factor P K Λ)
@[simp] lemma pull_id:pull id A=A:=by cases A using Factor.induction; rfl
@[simp] lemma map_id:map id A=A:=by cases A using Factor.induction; simp
@[simp] lemma scale_one:scale 1 A=A:=by
 cases A using Factor.induction
 exact of_congr (Layout.ext rfl (funext fun _ => one_mul _)) (fun _ _ => rfl)
@[simp] lemma pull_pull {Δ:Type} (f:Γ → Λ) (g:Δ → Γ):
  pull g (pull f A)=pull (fun l => f (g l)) A:=by cases A using Factor.induction; rfl
@[simp] lemma map_map {S:Type} (f:P → Q) (g:Q → S):
  map g (map f A)=map (fun p => g (f p)) A:=by cases A using Factor.induction; simp
@[simp] lemma scale_scale (x y:ℝ):
  scale x (scale y A)=scale (x*y) A:=by
 cases A using Factor.induction
 exact of_congr (Layout.ext rfl (funext fun _ => (mul_assoc ..).symm)) (fun _ _ => rfl)
lemma pull_map (f:Γ → Λ) (g:P → Q):pull f (map g A)=map g (pull f A):=by
 cases A using Factor.induction; rfl
lemma pull_scale (f:Γ → Λ) (t):pull f (scale t A)=scale t (pull f A):=by
 cases A using Factor.induction; rfl
lemma scale_map (g:P → Q) (t):scale t (map g A)=map g (scale t A):=by
 cases A using Factor.induction; rfl
lemma mapCoeff_pull (h:H) (f:Γ → Λ):
  mapCoeff h (pull f A)=pull f (mapCoeff h A):=by cases A using Factor.induction; rfl
lemma mapCoeff_map (h:H) (g:P → Q):
  mapCoeff h (map g A)=map g (mapCoeff h A):=by cases A using Factor.induction; rfl
def cash (c:ℝ):Factor P K Λ:=
 of (Layout.tiny P Unit c) (fun _ _ => 1)
@[simp] lemma cash_zero:cash 0=(1:Factor P K Λ):=rfl
lemma cash_add (a b:ℝ):
  cash (a+b)=(cash a*cash b:Factor P K Λ):=by
 rw [cash,cash,cash,of_mul]
 exact of_equiv (Equiv.prodPUnit _).symm (by simp) (by simp) (by simp)
@[simp] lemma pull_cash (c) (f:Γ → Λ):
  pull f (cash c:Factor P K Λ)=cash c:=rfl
@[simp] lemma map_cash (c) (g:P → Q):
  map g (cash c:Factor P K Λ)=cash c:=
 of_congr (Layout.ext (Subsingleton.elim ..) rfl) (fun _ _ => rfl)
@[simp] lemma scale_cash (t c):
  scale t (cash c:Factor P K Λ)=cash (t*c):=rfl
@[simp] lemma mapCoeff_cash (c) (h:H):
  mapCoeff h (cash c:Factor P K Λ)=cash c:=
 of_congr rfl (fun _ _ => map_one _)
lemma of_mul_cash (L:Layout P I) (a:Λ → I → K) (c):
  of L a*cash c=of (L.shift c) a:=by
 rw [cash,of_mul]
 exact of_equiv (Equiv.prodPUnit _) (fun _ _ _ => iff_of_eq (and_true _))
  (fun _ => rfl) (fun _ _ => mul_one _)
open Classical in
def record (p:P) (f:Λ → I):Factor P K Λ:=
 of (Layout.leg p 0) (fun l i => if f l=i then 1 else 0)
lemma record_def [DecidableEq I] (p:P) (f:Λ → I):
  (record p f:Factor P K Λ) =
   of (Layout.leg p 0) (fun l i => if f l=i then 1 else 0):=by
 unfold record
 exact of_congr rfl (fun _ _ => by split <;> simp_all)
@[simp] lemma pull_record (p:P) (f:Λ → I) (g:Γ → Λ):
  pull g (record p f:Factor P K Λ)=record p (fun l => f (g l)):=rfl
@[simp] lemma map_record (p:P) (f:Λ → I) (g:P → Q):
  map g (record p f:Factor P K Λ)=record (g p) f:=
 of_congr (Layout.map_leg ..) (fun _ _ => rfl)
@[simp] lemma scale_record (p:P) (f:Λ → I) (t):
  scale t (record p f:Factor P K Λ)=record p f:=
 of_congr (Layout.ext rfl (funext fun _ => mul_zero _)) (fun _ _ => rfl)
@[simp] lemma mapCoeff_record (p:P) (f:Λ → I) (h:H):
  mapCoeff h (record p f:Factor P K Λ)=record p f:=by
 unfold record
 rw [mapCoeff_of]
 exact of_congr rfl (fun _ _ => by split <;> simp_all)
def Blur (A:Factor P K Λ) (p:P) (l m:Λ):Prop:=
 lift (fun L a => ∃ i j,a l i≠0∧a m j≠0∧L.fmt.agrees p i j)
  (by
   intro _ _ _ _ _ _ _ h
   apply propext
   constructor
   · rintro ⟨i,j,hi,hj,hij⟩
     obtain ⟨_,x⟩:=h.left hi
     obtain ⟨_,y⟩:=h.left hj
     exact ⟨_,_,(h.entry x _).symm.trans_ne hi,(h.entry y _).symm.trans_ne hj,
      (h.agrees x y p).mp hij⟩
   · rintro ⟨i,j,hi,hj,hij⟩
     obtain ⟨_,x⟩:=h.right hi
     obtain ⟨_,y⟩:=h.right hj
     exact ⟨_,_,(h.entry x _).trans_ne hi,(h.entry y _).trans_ne hj,
      (h.agrees x y p).mpr hij⟩)
  A
def Holds (A:Factor P K Λ) (p:P) {D:Sort*} (f:Λ → D):Prop:=
 ∀ ⦃l m⦄,A.Blur p l m → f l=f m
variable {D:Sort*} {f:Λ → D} {p:P}
lemma holds_of (L:Layout P I) (a:Λ → I → K):
  (of L a).Holds p f ↔
   ∀ ⦃l m i j⦄,a l i≠0 → a m j≠0 → L.fmt.agrees p i j → f l=f m:=
 ⟨fun h _ _ _ _ hi hj e => h ⟨_,_,hi,hj,e⟩,
  fun h _ _ g => by obtain ⟨_,_,hi,hj,e⟩:=g; exact h hi hj e⟩
lemma holds_record (p:P) (f:Λ → I):
  (record p f:Factor P K Λ).Holds p f:=by
 classical
 rw [record_def,holds_of]
 intro l m i j hi hj h
 split at hi <;> [subst i; contradiction]
 split at hj <;> [subst j; contradiction]
 exact h rfl
variable {A} {B:Factor P K Λ}
lemma Holds.mul (h:A.Holds p f) (B):
  (A*B).Holds p f:=by
 cases A using Factor.induction; cases B using Factor.induction
 rw [holds_of] at h
 rw [of_mul,holds_of]
 exact fun _ _ _ _ hi hj e => h (left_ne_zero_of_mul hi) (left_ne_zero_of_mul hj) e.1
lemma Holds.dvd (h:A.Holds p f) (e:A∣B):B.Holds p f:=by
 obtain ⟨_,rfl⟩:=e
 exact h.mul _
lemma Holds.pull (h:A.Holds p f) (g:Γ → Λ):
  (pull g A).Holds p (fun l => f (g l)):=by
 cases A using Factor.induction
 rw [holds_of] at h
 rw [pull_of,holds_of]
 exact fun _ _ _ _ hi => h hi
lemma Holds.map (h:A.Holds p f) (g:P → Q):
  (map g A).Holds (g p) f:=by
 cases A using Factor.induction
 rw [holds_of] at h
 rw [map_of,holds_of]
 exact fun _ _ _ _ hi hj e => h hi hj (e _ rfl)
lemma Holds.mapCoeff (h:A.Holds p f) (g:H):
  (mapCoeff g A).Holds p f:=by
 cases A using Factor.induction
 rw [holds_of] at h
 rw [mapCoeff_of,holds_of]
 exact fun _ _ _ _ hi hj e =>
  h (fun hh => hi (by rw [hh,map_zero])) (fun hh => hj (by rw [hh,map_zero])) e
lemma Holds.mul_record {g:Λ → I} (h:A.Holds p g):
  A*record p g=A:=by
 classical
 cases A using Factor.induction with | of J L a =>
 rw [holds_of] at h
 rw [record_def,of_mul,of_eq]
 refine ⟨fun x j => ∃ l,a l j≠0∧x=(j,g l), ?_⟩
 constructor
 · intro l x hh
   obtain ⟨j,i⟩:=x
   change a l j*(if g l=i then 1 else 0)≠0 at hh
   rw [mul_ite,mul_one,mul_zero] at hh
   split at hh
   · subst i; exact ⟨_,l,hh,rfl⟩
   · contradiction
 · exact fun hj => ⟨_,_,hj,rfl⟩
 · rintro _ j _ k ⟨_,hj,rfl⟩ ⟨_,hk,rfl⟩ q
   exact ⟨And.left,fun e => ⟨e,by rintro rfl; exact h hj hk e⟩⟩
 · rintro _ _ ⟨_,_,rfl⟩; exact add_zero _
 · rintro _ j ⟨_,hj,rfl⟩ l
   rw [mul_ite,mul_one,mul_zero]
   split
   · rfl
   · exact Eq.symm (not_not.mp fun hn => by
      have:=h hn hj (L.fmt.refl ..)
      contradiction)
lemma record_dvd_iff {f:Λ → I}:
  record p f∣A ↔ A.Holds p f:=
 ⟨(holds_record ..).dvd,fun h => ⟨_,(mul_comm .. |>.trans h.mul_record).symm⟩⟩
@[simp] theorem record_const (p:P) (x:I):
  (record p (fun _ => x):Factor P K Λ)=1:=by
 rw [←one_mul (record p _)]
 exact Holds.mul_record (fun _ _ _ => rfl)
lemma record_congr (p:P) {f:Λ → I} {g:Λ → J}
  (h : ∀ l m,f l=f m ↔ g l=g m):
  (record p f:Factor P K Λ)=record p g:=by
 let x:Factor P K Λ:=record p f
 let y:Factor P K Λ:=record p g
 have hx:x.Holds p g:=fun _ _ b => (h ..).mp (holds_record p f b)
 have hy:y.Holds p f:=fun _ _ b => (h ..).mpr (holds_record p g b)
 exact hx.mul_record.symm.trans ((mul_comm x y).trans hy.mul_record)
section
variable [PseudoMetricSpace P]
def Interp (t:ℝ) (A B C:Factor P K Λ):Prop:=
 ∃ (I:Type) (L M N:Layout P I) (a:Λ → I → K),
  L.Interp t M N∧A=of L a∧B=of M a∧C=of N a
variable {t:ℝ} {C A' B' C':Factor P K Λ}
lemma Interp.of {L M N:Layout P I} (h:Layout.Interp t L M N) (a:Λ → I → K):
  Interp t (of L a) (of M a) (of N a):=
 ⟨_,_,_,_,_,h,rfl,rfl,rfl⟩
lemma Interp.refl (t:ℝ) (A:Factor P K Λ):Interp t A A A:=by
 cases A using Factor.induction
 exact .of (.refl ..) _
lemma Interp.mul (h:Interp t A B C) (g:Interp t A' B' C'):
  Interp t (A*A') (B*B') (C*C'):=by
 obtain ⟨_,_,_,_,_,h,rfl,rfl,rfl⟩:=h
 obtain ⟨_,_,_,_,_,g,rfl,rfl,rfl⟩:=g
 exact .of (h.prod g) _
lemma Interp.mapCoeff (h:Interp t A B C) (f:H):
  Interp t (mapCoeff f A) (mapCoeff f B) (mapCoeff f C):=by
 obtain ⟨_,_,_,_,_,h,rfl,rfl,rfl⟩:=h
 exact .of h _
lemma Interp.cash {x y z:ℝ} (h:z=(1-t)*x+t*y):
  Interp t (cash x:Factor P K Λ) (cash y) (cash z):=
 .of ⟨⟨Format.tiny (Ride P t) Unit,Subsingleton.elim ..,Subsingleton.elim ..,
  Subsingleton.elim ..,.const _,.const _,.const _⟩,fun _ => h⟩ _
lemma Interp.record {x y z:P} (h:Step t x y z) (f:Λ → I):
  Interp t (record x f:Factor P K Λ) (record y f) (record z f):=
 .of (.leg h (by simp)) _
end
def support (A:Factor P K Λ):Set P:=
 lift (fun L a => {p | ∃ l m i j,a l i≠0∧a m j≠0 ∧ ¬L.fmt.agrees p i j})
  (by
   intro _ _ _ _ _ _ _ h
   ext p
   constructor
   · rintro ⟨_,_,_,_,hi,hj,e⟩
     obtain ⟨_,x⟩:=h.left hi
     obtain ⟨_,y⟩:=h.left hj
     exact ⟨_,_,_,_,(h.entry x _).symm.trans_ne hi,(h.entry y _).symm.trans_ne hj,
      mt (h.agrees x y p).mpr e⟩
   · rintro ⟨_,_,_,_,hi,hj,e⟩
     obtain ⟨_,x⟩:=h.right hi
     obtain ⟨_,y⟩:=h.right hj
     exact ⟨_,_,_,_,(h.entry x _).trans_ne hi,(h.entry y _).trans_ne hj,
      mt (h.agrees x y p).mp e⟩)
  A
def On (A:Factor P K Λ) (s:Set P):Prop:=A.support⊆s
lemma on_support (A:Factor P K Λ):A.On A.support:=Set.Subset.rfl
variable {s:Set P}
lemma On.mono {s'} (h:A.On s) (g:s⊆s'):A.On s':=
 Set.Subset.trans h g
lemma on_of {L:Layout P I} {a:Λ → I → K}:
  (of L a).On s ↔
   ∀ p∉s, ∀ ⦃l m i j⦄,a l i≠0 → a m j≠0 → L.fmt.agrees p i j:=
 ⟨fun h _ hp _ _ _ _ hi hj => of_not_not fun e => hp (h ⟨_,_,_,_,hi,hj,e⟩),
  by
   rintro h _ ⟨_,_,_,_,hi,hj,e⟩
   exact of_not_not fun hp => e (h _ hp hi hj)⟩
lemma On.of {L:Layout P I} (h:L.fmt.On s) (a:Λ → I → K):
  (of L a).On s:=
 on_of.mpr fun _ hp _ _ _ _ _ _ => h _ hp ..
lemma of_sub {L:Layout P I} {a:Λ → I → K} {t} (ht:L.fmt.Rect t)
  (ha : ∀ l i,a l i≠0 → i∈t):
  of (L.sub ht) (fun l i => a l i)=of L a:=
 of_eq.mpr ⟨fun i j => i.1=j,{
  left _:=⟨_,rfl⟩
  right h:=⟨⟨_,ha _ _ h⟩,rfl⟩
  agrees h g _:=by subst_vars; exact Iff.rfl
  score h:=by subst_vars; rfl
  entry h _:=by subst_vars; rfl
 }⟩
lemma On.exists_of (h:A.On s):
  ∃ (I:Type) (L:Layout P I) (a:Λ → I → K),
   L.fmt.On s∧A=Factor.of L a:=by
 cases A using Factor.induction with | of I L a =>
 rw [on_of] at h
 let t:={i | ∃ l,a l i≠0}
 refine ⟨_,_,_,?_,(of_sub (L.fmt.rect_hull t)
  (fun _ _ hi => L.fmt.subset_hull t ⟨_,hi⟩)).symm⟩
 intro p hp i j
 obtain ⟨_,⟨_,hi⟩,ei⟩:=i.2.2 p
 obtain ⟨_,⟨_,hj⟩,ej⟩:=j.2.2 p
 exact L.fmt.trans ei (L.fmt.trans (h _ hp hi hj) (L.fmt.symm ej))
lemma on_cash (x:ℝ):(cash x:Factor P K Λ).On s:=
 .of (fun _ _ _ _ => trivial) _
lemma on_one:(1:Factor P K Λ).On s:=on_cash 0
lemma on_record (hp:p∈s) (f:Λ → I):
  (record p f:Factor P K Λ).On s:=
 .of (Format.leg_on hp _) _
lemma On.mul (h:A.On s) (g:B.On s):(A*B).On s:=by
 obtain ⟨_,_,_,hh,rfl⟩:=h.exists_of
 obtain ⟨_,_,_,gg,rfl⟩:=g.exists_of
 exact .of (hh.prod gg) _
lemma On.pull (h:A.On s) (f:Γ → Λ):(pull f A).On s:=by
 obtain ⟨_,_,_,hh,rfl⟩:=h.exists_of; exact .of hh _
lemma On.map_eq (h:A.On s) {f g:P → Q} (e:s.EqOn f g):
  Factor.map f A=Factor.map g A:=by
 obtain ⟨_,_,_,hh,rfl⟩:=h.exists_of
 rw [map_of,map_of]
 apply of_congr _ (fun _ _ => rfl)
 refine Layout.ext ?_ rfl
 apply Format.ext; funext q i j; apply propext
 apply forall_congr' fun p => ?_
 by_cases hp:p∈s
 · rw [e hp]
 · exact iff_of_true (fun _ => hh _ hp ..) (fun _ => hh _ hp ..)
end Factor
end
section
structure Tripod where
 leg:Fin 3
 rad:ℝ
 nonneg:0≤rad
 canon:rad=0 → leg=0
lemma Tripod.ext {a₁ a₂:Tripod}
  (h1:a₁.leg=a₂.leg) (h2:a₁.rad=a₂.rad):a₁=a₂:=by
 cases a₁
 cases a₂
 simp only [Tripod.mk.injEq]
 exact ⟨h1,h2⟩
namespace Tripod
instance:Zero Tripod:=⟨⟨0,0,le_rfl,fun _ => rfl⟩⟩
def ray (i:Fin 3) (r:ℝ):Tripod:=
 if h:0<r then ⟨i,r,h.le,fun e => (h.ne' e).elim⟩ else 0
@[simp] theorem rad_zero:rad 0=0:=rfl
@[simp] theorem ray_zero (i):ray i 0=0:=by simp [ray]
@[simp] theorem ray_leg_rad (x:Tripod):ray x.leg x.rad=x:=by
 rcases x.nonneg.eq_or_lt with h | h
 · rw [← h,ray_zero]
   exact Tripod.ext (x.canon h.symm).symm h
 · rw [ray,dite_eq_left h]
lemma rad_ray (i) {r} (hr:0≤r):(ray i r).rad=r:=by
 rcases hr.eq_or_lt with rfl | h
 · simp
 · rw [ray,dite_eq_left h]
instance:MetricSpace Tripod where
 dist x y:=if x.leg=y.leg then |x.rad-y.rad| else x.rad+y.rad
 dist_self _:=by simp
 dist_comm x y:=by rw [abs_sub_comm,add_comm]; simp [eq_comm]
 dist_triangle x y z:=by
  split_ifs <;> grind [Tripod.nonneg,abs_eq_max_neg]
 eq_of_dist_eq_zero {x y} h:=by
  have hx:=x.nonneg
  have hy:=y.nonneg
  split at h
  · exact Tripod.ext ‹_› (sub_eq_zero.mp (abs_eq_zero.mp h))
  · exact Tripod.ext ((x.canon (by linarith)).trans (y.canon (by linarith)).symm)
     (by linarith)
lemma dist_def (x y:Tripod):
  dist x y=if x.leg=y.leg then |x.rad-y.rad| else x.rad+y.rad:=rfl
@[simp] theorem dist_zero (x:Tripod):dist x 0=x.rad:=by
 simp [dist_def,abs_of_nonneg x.nonneg]
lemma dist_ray (i j) {a b} (ha:0≤a) (hb:0≤b):
  dist (ray i a) (ray j b)=if i=j then |a-b| else a+b:=by
 rcases ha.eq_or_lt with rfl | ha
 · rw [ray_zero,dist_comm]
   simp [rad_ray j hb,abs_of_nonneg hb]
 rcases hb.eq_or_lt with rfl | hb
 · simp [rad_ray i ha.le,abs_of_pos ha]
 rw [ray,ray,dite_eq_left ha,dite_eq_left hb]; rfl
def dilate (t:ℝ) (x:Tripod):Tripod:=ray x.leg (t*x.rad)
@[simp] theorem dilate_zero (t):dilate t 0=0:=by simp [dilate]
lemma dilate_ray (t i) {r} (hr:0≤r):dilate t (ray i r)=ray i (t*r):=by
 rcases hr.eq_or_lt with rfl | h
 · simp
 · rw [ray,dite_eq_left h]; rfl
end Tripod
structure TLine where
 pos:Fin 3
 neg:Fin 3
 ne:pos≠neg
lemma TLine.ext {a₁ a₂:TLine}
  (h1:a₁.pos=a₂.pos) (h2:a₁.neg=a₂.neg):a₁=a₂:=by
 cases a₁
 cases a₂
 simp only [TLine.mk.injEq]
 exact ⟨h1,h2⟩
namespace TLine
instance:Inhabited TLine:=⟨⟨0,1,by decide⟩⟩
def place (L:TLine) (x:ℝ):Tripod:=
 if 0≤x then .ray L.pos x else .ray L.neg (-x)
lemma place_pos (L:TLine) {x} (hx:0≤x):
  L.place x = .ray L.pos x:=ite_eq_left hx
@[simp] theorem place_zero (L:TLine):L.place 0=0:=by simp [place]
lemma place_neg (L:TLine) {x} (hx:x≤0):
  L.place x = .ray L.neg (-x):=by
 rcases hx.eq_or_lt with rfl | h
 · simp
 · exact ite_eq_right h.not_ge
def rev (L:TLine):TLine:=⟨L.neg,L.pos,L.ne.symm⟩
@[simp] theorem rev_place (L:TLine) (x:ℝ):L.rev.place x=L.place (-x):=by
 rcases le_total 0 x with h | h
 · rw [place_pos _ h,place_neg _ (neg_nonpos.mpr h),neg_neg]; rfl
 · rw [place_neg _ h,place_pos _ (neg_nonneg.mpr h)]; rfl
@[simp] theorem dist_place (L:TLine) (x y:ℝ):
  dist (L.place x) (L.place y)=dist x y:=by
 rw [Real.dist_eq]
 rcases le_total 0 x with hx | hx <;> rcases le_total 0 y with hy | hy
 · rw [place_pos _ hx,place_pos _ hy,Tripod.dist_ray _ _ hx hy]; simp
 · rw [place_pos _ hx,place_neg _ hy,Tripod.dist_ray _ _ hx (neg_nonneg.mpr hy),
    ite_eq_right L.ne,abs_of_nonneg (sub_nonneg.mpr (hy.trans hx))]
   rfl
 · rw [place_neg _ hx,place_pos _ hy,Tripod.dist_ray _ _ (neg_nonneg.mpr hx) hy,
    ite_eq_right L.ne.symm,abs_of_nonpos (sub_nonpos.mpr (hx.trans hy))]
   ring
 · rw [place_neg _ hx,place_neg _ hy,
    Tripod.dist_ray _ _ (neg_nonneg.mpr hx) (neg_nonneg.mpr hy),ite_eq_left rfl,
    show -x - -y = -(x-y) by ring,abs_neg]
lemma dilate_place (L:TLine) {t} (ht:0≤t) (x:ℝ):
  Tripod.dilate t (L.place x)=L.place (t*x):=by
 rcases le_total 0 x with h | h
 · rw [place_pos _ h,place_pos _ (mul_nonneg ht h),Tripod.dilate_ray _ _ h]
 · rw [place_neg _ h,place_neg _ (mul_nonpos_of_nonneg_of_nonpos ht h),
    Tripod.dilate_ray _ _ (neg_nonneg.mpr h),mul_neg]
lemma two (x y:Tripod):
  ∃ L:TLine,x∈Set.range L.place∧y∈Set.range L.place:=by
 by_cases h:x.leg=y.leg
 · obtain ⟨i,hi⟩:=exists_ne x.leg
   refine ⟨⟨_,_,hi.symm⟩,⟨x.rad,?_⟩,⟨y.rad,?_⟩⟩
   · rw [place_pos _ x.nonneg]; simp
   · rw [place_pos _ y.nonneg]; simp [h]
 · refine ⟨⟨_,_,h⟩,⟨x.rad,?_⟩,⟨-y.rad,?_⟩⟩
   · rw [place_pos _ x.nonneg]; simp
   · rw [place_neg _ (neg_nonpos.mpr y.nonneg)]; simp
end TLine
abbrev Space (B d:Type*):=WithLp 2 (B×PiLp 2 (fun _:d => Tripod))
abbrev Span (B d:Type*):=WithLp 2 (B×EuclideanSpace ℝ d)
def Pages (d:Type*):=d → TLine
 deriving Inhabited
variable {B d:Type*}
instance:CoeFun (Pages d) (fun _ => d → TLine):=⟨id⟩
open WithLp
def Pages.place (P:Pages d) (x:Span B d):Space B d:=
 toLp 2 (x.fst,toLp 2 fun i => (P i).place (x.snd i))
def Space.dilate [SMul ℝ B] (t:ℝ) (x:Space B d):Space B d:=
 toLp 2 (t•x.fst,toLp 2 fun i => Tripod.dilate t (x.snd i))
instance:Zero (PiLp 2 (fun _:d => Tripod)):=⟨toLp 2 fun _ => 0⟩
instance [Zero B]:Zero (Space B d):=⟨toLp 2 (0,0)⟩
@[simp] theorem Space.zero_fst [Zero B]:(0:Space B d).fst=0:=rfl
@[simp] theorem Space.zero_snd [Zero B]:(0:Space B d).snd=0:=rfl
@[simp] theorem Space.zero_snd_apply (i:d):
  (0:PiLp 2 (fun _:d => Tripod)) i=0:=rfl
lemma Space.ext {x y:Space B d} (h:x.fst=y.fst) (g:x.snd=y.snd):
  x=y:=ofLp_injective _ (Prod.ext h g)
lemma Span.ext {x y:Span B d} (h:x.fst=y.fst) (g:x.snd=y.snd):
  x=y:=ofLp_injective _ (Prod.ext h g)
namespace Pages
@[simp]
lemma place_fst (P:Pages d) (x:Span B d):(P.place x).fst=x.fst:=rfl
@[simp]
lemma place_snd (P:Pages d) (x:Span B d) (i:d):
  (P.place x).snd i=(P i).place (x.snd i):=rfl
@[simp]
lemma place_zero [AddCommGroup B] (P:Pages d):
  P.place (0:Span B d)=0:=by refine Space.ext ?_ (PiLp.ext fun i => ?_) <;> simp
lemma dilate_place [AddCommGroup B] [Module ℝ B] (P:Pages d) {t} (ht:0≤t) (x:Span B d):
  Space.dilate t (P.place x)=P.place (t•x):=by
 refine Space.ext ?_ (PiLp.ext fun i => ?_) <;> simp [Space.dilate,TLine.dilate_place _ ht]
@[simp]
lemma dist_place [Fintype d] [PseudoMetricSpace B] (P:Pages d) (x y:Span B d):
  dist (P.place x) (P.place y)=dist x y:=by
 simp only [WithLp.prod_dist_eq_add (p:=2) (by norm_num),PiLp.dist_eq_sum (p:=2) (by norm_num),
  place_fst,place_snd,TLine.dist_place]
lemma isometry [Fintype d] [PseudoMetricSpace B] (P:Pages d):
  Isometry (P.place (B:=B)):=Isometry.of_dist_eq P.dist_place
lemma two (x y:Space B d):
  ∃ P:Pages d,x∈Set.range P.place∧y∈Set.range P.place:=by
 choose L a b ha hb using show
  ∀ i, ∃ L:TLine, ∃ a b,L.place a=x.snd i∧L.place b=y.snd i from by
   intro i
   obtain ⟨L,⟨a,ha⟩,⟨b,hb⟩⟩:=TLine.two (x.snd i) (y.snd i)
   exact ⟨L,a,b,ha,hb⟩
 let P:Pages d:=L
 refine ⟨P,⟨toLp 2 (x.fst,toLp 2 a), ?_⟩,⟨toLp 2 (y.fst,toLp 2 b), ?_⟩⟩
 · change ∀ i,(P i).place _=_ at ha
   refine Space.ext ?_ (PiLp.ext fun i => ?_) <;> simp [ha]
 · change ∀ i,(P i).place _=_ at hb
   refine Space.ext ?_ (PiLp.ext fun i => ?_) <;> simp [hb]
def set (P:Pages d) (i:d) (L:TLine):Pages d:=
 open scoped Classical in fun j => if j=i then L else P j
end Pages
namespace Space
def ofBase (d:Type*) (x:B):Space B d:=toLp 2 (x,0)
@[simp] theorem ofBase_fst (x:B):(ofBase d x).fst=x:=rfl
@[simp] theorem ofBase_snd (x:B):(ofBase d x).snd=0:=rfl
@[simp] theorem ofBase_zero [Zero B]:ofBase d (0:B)=0:=rfl
def map {B':Type*} (f:B → B') (x:Space B d):Space B' d:=
 toLp 2 (f x.fst,x.snd)
section
variable {B':Type*}
@[simp] theorem map_fst (f:B → B') (x:Space B d):
  (map f x).fst=f x.fst:=rfl
@[simp] theorem map_snd (f:B → B') (x:Space B d):
  (map f x).snd=x.snd:=rfl
@[simp] theorem map_ofBase (f:B → B') (x:B):
  map f (ofBase d x)=ofBase d (f x):=rfl
@[simp] theorem map_id (x:Space B d):map id x=x:=rfl
lemma isometry_map [Fintype d] [PseudoMetricSpace B] [PseudoMetricSpace B']
  {f:B → B'} (hf:Isometry f):
  Isometry (map (d:=d) f):=by
 apply Isometry.of_dist_eq
 simp only [prod_dist_eq_add (p:=2) (by norm_num),map_fst,map_snd,hf.dist_eq]
 intros; trivial
end
@[simp] theorem dilate_fst [SMul ℝ B] (t) (x:Space B d):
  (dilate t x).fst=t•x.fst:=rfl
@[simp] theorem dilate_snd [SMul ℝ B] (t) (x:Space B d) (i:d):
  (dilate t x).snd i=Tripod.dilate t (x.snd i):=rfl
@[simp] theorem dilate_ofBase [SMul ℝ B] (t) (x:B):
  dilate t (ofBase d x)=ofBase d (t•x):=by refine Space.ext ?_ (PiLp.ext fun i => ?_) <;> simp
end Space
section Base
variable [Fintype d] [NormedAddCommGroup B] [NormedSpace ℝ B]
def Span.ofBase (d:Type*) [Fintype d]:B →ₗᵢ[ℝ] Span B d where
 toFun x:=toLp 2 (x,0)
 map_add' x y:=by apply Span.ext <;> simp
 map_smul' t x:=by apply Span.ext <;> simp
 norm_map' x:=by
  rw [prod_norm_eq_of_L2]
  simp
@[simp] theorem Span.ofBase_fst (x:B):(ofBase d x).fst=x:=rfl
@[simp] theorem Span.ofBase_snd (x:B):(ofBase d x).snd=0:=rfl
@[simp]
lemma Pages.place_ofBase (P:Pages d) (x:B):
  P.place (Span.ofBase d x)=Space.ofBase d x:=by
 refine Space.ext ?_ (PiLp.ext fun i => ?_) <;> simp
lemma Pages.place_add_ofBase (P:Pages d) (x:B) (y):
  P.place (y+Span.ofBase d x)=Space.map (·+x) (P.place y):=by
 refine Space.ext ?_ (PiLp.ext fun i => ?_) <;> simp
lemma Space.isometry_ofBase:Isometry (Space.ofBase (B:=B) d):=by
 simpa [Function.comp_def] using
  (Pages.isometry default).comp (Span.ofBase d (B:=B)).isometry
variable {B':Type*} [NormedAddCommGroup B'] [NormedSpace ℝ B']
def Span.map (f:B →ₗᵢ[ℝ] B'):Span B d →ₗᵢ[ℝ] Span B' d where
 toFun x:=toLp 2 (f x.fst,x.snd)
 map_add' x y:=by apply Span.ext <;> simp
 map_smul' t x:=by apply Span.ext <;> simp
 norm_map' x:=by
  simp only [prod_norm_eq_of_L2]
  simp
@[simp] theorem Span.map_fst (f:B →ₗᵢ[ℝ] B') (x:Span B d):
  (map f x).fst=f x.fst:=rfl
@[simp] theorem Span.map_snd (f:B →ₗᵢ[ℝ] B') (x:Span B d):
  (map f x).snd=x.snd:=rfl
end Base
abbrev Base:=EuclideanSpace ℝ (Fin 4)
abbrev Point:=Space Base (Fin 7)
abbrev Plane:=Span Base (Fin 7)
abbrev Page:=Pages (Fin 7)
abbrev Base.place (x:Base):Point:=Space.ofBase _ x
abbrev Base.plane:Base →ₗᵢ[ℝ] Plane:=Span.ofBase _
abbrev Axis:={e:Base // ‖e‖ = 1}
def horizontal (e:Axis):Plane →L[ℝ] ℝ:=
 innerSL ℝ (Base.plane e)
open scoped RealInnerProductSpace
lemma horizontal_apply (e:Axis) (x):horizontal e x=⟪Base.plane e,x⟫:=rfl
lemma horizontal_fst (e:Axis) (x):horizontal e x=⟪(e:Base),x.fst⟫:=by
 rw [horizontal_apply,prod_inner_apply]
 simp
abbrev Pair (P:Type*):=P×ℝ
namespace Pair
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
def eval (A:Pair E) (x:E):ℝ:=⟪A.1,x⟫+A.2
@[simp] theorem eval_zero (A:Pair E):A.eval 0=A.2:=by simp [eval]
@[simp] theorem zero_eval (x:E):(0:Pair E).eval x=0:=by simp [eval]
@[simp] theorem add_eval (A B:Pair E) (x:E):
  eval (A+B) x=eval A x+eval B x:=by
 simp only [eval,Prod.fst_add,Prod.snd_add,inner_add_left]
 ring
@[simp] theorem neg_eval (A:Pair E) (x:E):
  eval (-A) x = -eval A x:=by
 simp only [eval,Prod.fst_neg,Prod.snd_neg,inner_neg_left]
 ring
@[simp] theorem sub_eval (A B:Pair E) (x:E):
  eval (A-B) x=eval A x-eval B x:=by simp [sub_eq_add_neg]
@[simp] theorem smul_eval (t:ℝ) (A:Pair E) (x:E):
  eval (t•A) x=t*eval A x:=by
 simp [eval,real_inner_smul_left,mul_add]
lemma continuous_eval (A:Pair E):Continuous A.eval:=by unfold eval; fun_prop
def mapX {P Q:Type*} (f:P → Q) (a:Pair P):Pair Q:=(f a.1,a.2)
@[simp] theorem mapX_fst {P Q:Type*} (f:P → Q) (a:Pair P):
  (a.mapX f).1=f a.1:=rfl
@[simp] theorem mapX_snd {P Q:Type*} (f:P → Q) (a:Pair P):
  (a.mapX f).2=a.2:=rfl
end Pair
end
end CurveBSD.BSD.H
section
open Filter
namespace CurveBSD.BSD.H
open Filter
open scoped RealInnerProductSpace
abbrev Signal (R K Λ:Type) [CommSemiring K]:=Λ → MvPolynomial R K
abbrev Tap (P R K Λ:Type) [CommSemiring K]:=Signal R K Λ×Pair P
abbrev Bose (P R K Λ:Type) [CommSemiring K]:=List (Tap P R K Λ)
variable {R S K Λ Γ P Q:Type}
section
variable [CommSemiring K]
namespace Signal
def X (r:R):Signal R K Λ:=fun _ => MvPolynomial.X r
def C:(Λ → K) →+* Signal R K Λ where
 toFun a l:=MvPolynomial.C (a l)
 map_zero':=by ext l:1; simp
 map_one':=by ext l:1; simp
 map_add' a b:=by ext l:1; simp
 map_mul' a b:=by ext l:1; simp
@[simp] lemma X_apply (r:R) (l:Λ):
  (X r:Signal R K Λ) l=MvPolynomial.X r:=rfl
@[simp] lemma C_apply (a:Λ → K) (l:Λ):
  (C a:Signal R K Λ) l=MvPolynomial.C (a l):=rfl
def rename (f:R → S):Signal R K Λ →+* Signal S K Λ:=
 RingHom.pi fun l => (MvPolynomial.rename f).toRingHom.comp (Pi.evalRingHom _ l)
def pull (g:Γ → Λ):Signal R K Λ →+* Signal R K Γ:=
 RingHom.pi fun l => Pi.evalRingHom _ (g l)
def mapCoeff {L:Type} [CommSemiring L] (f:K →+* L):
  Signal R K Λ →+* Signal R L Λ:=
 RingHom.pi fun l => (MvPolynomial.map f).comp (Pi.evalRingHom _ l)
variable (z w:Signal R K Λ)
@[simp] lemma rename_apply (f:R → S) (l):
  rename f z l=MvPolynomial.rename f (z l):=rfl
@[simp] lemma pull_apply (g:Γ → Λ) (l):pull g z l=z (g l):=rfl
@[simp] lemma mapCoeff_apply {L:Type} [CommSemiring L] (f:K →+* L) (l):
  mapCoeff f z l=MvPolynomial.map f (z l):=rfl
@[simp] lemma rename_X (f:R → S) (r):
  rename f (X r)=(X (f r):Signal S K Λ):=by ext l:1; simp
@[simp] lemma rename_C (f:R → S) (a:Λ → K):
  rename f (C a)=C a:=by ext l:1; simp
@[simp] lemma pull_X (g:Γ → Λ) (r:R):
  pull g (X r)=(X r:Signal R K Γ):=rfl
@[simp] lemma pull_C (g:Γ → Λ) (a:Λ → K):
  pull g (C a)=(C (fun l => a (g l)):Signal R K Γ):=rfl
@[simp] lemma mapCoeff_X {L:Type} [CommSemiring L] (f:K →+* L) (r):
  mapCoeff f (X r)=(X r:Signal R L Λ):=by ext l:1; simp
@[simp] lemma mapCoeff_C {L:Type} [CommSemiring L] (f:K →+* L) (a:Λ → K):
  mapCoeff f (C a)=(C (fun l => f (a l)):Signal R L Λ):=by ext l:1; simp
def vars:Set R:={r | ∃ l,r∈(z l).vars}
lemma finite_vars [Finite Λ]:(vars z).Finite:=by
 refine (Set.finite_iUnion (fun l => (z l).vars.finite_toSet)).subset ?_
 rintro _ h; exact Set.mem_iUnion.mpr h
lemma vars_X [Nontrivial K] (r):
  vars (X r:Signal R K Λ)⊆{r}:=by
 simp [vars,MvPolynomial.vars_X,Set.subset_def]
@[simp] lemma vars_C (a:Λ → K):
  vars (C a:Signal R K Λ) = ∅ := by
 simp [vars,MvPolynomial.vars_C]
@[simp] lemma vars_zero:vars (0:Signal R K Λ) = ∅ := by
 rw [←map_zero C,vars_C]
lemma vars_add:vars (z+w)⊆vars z∪vars w:=by
 classical
 rintro r ⟨l,h⟩
 rcases Finset.mem_union.mp (MvPolynomial.vars_add_subset (z l) (w l) h) with h|h
 · exact .inl ⟨l,h⟩
 · exact .inr ⟨l,h⟩
lemma vars_mul:vars (z*w)⊆vars z∪vars w:=by
 classical
 rintro r ⟨l,h⟩
 rcases Finset.mem_union.mp (MvPolynomial.vars_mul (z l) (w l) h) with h|h
 · exact .inl ⟨l,h⟩
 · exact .inr ⟨l,h⟩
lemma vars_sum {ι:Type*} {a:Finset ι} {x:ι → Signal R K Λ}
  {s} (h : ∀ i∈a,vars (x i)⊆s):vars (∑ i∈a,x i)⊆s:=by
 classical
 induction a using Finset.induction_on with
 | empty => simp
 | @insert i a hi ih =>
   rw [Finset.sum_insert hi]
   exact (vars_add ..).trans (Set.union_subset
    (h _ (Finset.mem_insert_self ..))
    (ih fun _ hj => h _ (Finset.mem_insert_of_mem hj)))
lemma vars_pull (g:Γ → Λ):vars (pull g z)⊆vars z:=by
 rintro r ⟨l,h⟩; exact ⟨g l,h⟩
lemma vars_rename (f:R → S):vars (rename f z)⊆f '' vars z:=by
 rintro r ⟨l,h⟩
 obtain ⟨i,hi,rfl⟩:=MvPolynomial.mem_vars_rename f (z l) h
 exact ⟨i,⟨l,hi⟩,rfl⟩
end Signal
namespace Bose
variable (s:Bose P R K Λ)
def vars (s:Bose P R K Λ):Set R:={r | ∃ a∈s,r∈a.1.vars}
lemma mem_vars (r):r∈vars s ↔ ∃ a∈s,r∈a.1.vars:=Iff.rfl
@[simp] lemma vars_nil:vars ([]:Bose P R K Λ) = ∅ := by simp [vars]
@[simp] lemma vars_cons (a):vars (a :: s)=a.1.vars∪vars s:=by ext; simp [mem_vars]
@[simp] lemma vars_append (s'):vars (s ++ s')=vars s∪vars s':=by
 ext; simp [mem_vars,or_and_right,exists_or]
lemma finite_vars [Finite Λ]:(vars s).Finite:=by
 induction s with
 | nil => simp
 | cons a _ ih => simpa using a.1.finite_vars.union ih
def rename (f:R → S) (s:Bose P R K Λ):Bose P S K Λ:=
 s.map fun a => (Signal.rename f a.1,a.2)
def pull (g:Γ → Λ) (s:Bose P R K Λ):Bose P R K Γ:=
 s.map fun a => (Signal.pull g a.1,a.2)
def mapCoeff {L:Type} [CommSemiring L] (f:K →+* L) (s:Bose P R K Λ):
  Bose P R L Λ:=
 s.map fun a => (Signal.mapCoeff f a.1,a.2)
def move (f:Pair P → Pair Q) (s:Bose P R K Λ):Bose Q R K Λ:=
 s.map fun a => (a.1,f a.2)
lemma vars_rename (f:R → S):vars (rename f s)⊆f '' vars s:=by
 rintro r ⟨a,ha',h⟩
 obtain ⟨a,ha,rfl⟩:=List.mem_map.mp ha'
 obtain ⟨i,hi,rfl⟩:=a.1.vars_rename f h
 exact ⟨i,⟨a,ha,hi⟩,rfl⟩
lemma vars_pull (g:Γ → Λ):vars (pull g s)⊆vars s:=by
 rintro r ⟨a,ha',h⟩
 obtain ⟨a,ha,rfl⟩:=List.mem_map.mp ha'
 exact ⟨a,ha,a.1.vars_pull g h⟩
@[simp] lemma vars_move (f:Pair P → Pair Q):
 vars (move f s)=vars s:=by simp [vars,move]
end Bose
end
namespace Format
def degrees (x:R → P):Format P (R →₀ ℕ) where
 agrees p a b := ∀ r,x r=p → a r=b r
 equivalence _:=⟨fun _ _ _ => rfl,fun h _ e => (h _ e).symm,
            fun h g _ e => (h _ e).trans (g _ e)⟩
 sep h:=Finsupp.ext fun r => h _ _ rfl
 finite a b:=by
  classical
  refine ((a.support∪b.support).finite_toSet.image x).subset ?_
  intro p hp
  by_contra e
  refine hp (fun r hr => ?_)
  have:r∉a.support∪b.support:=fun h => e ⟨r,h,hr⟩
  simp at this
  exact this.1.trans this.2.symm
 exists_mix s a b:=by
  classical
  refine ⟨a.filter (fun r => x r∈s)+b.filter (fun r => x r∉s), ?_, ?_⟩ <;>
   rintro _ h r rfl <;> simp [h]
@[simp] lemma degrees_agrees (x:R → P) (p a b):
  (degrees x).agrees p a b ↔ ∀ r,x r=p → a r=b r:=Iff.rfl
@[simp] lemma map_degrees (x:R → P) (f:P → Q):
  (degrees x).map f=degrees (fun r => f (x r)):=by
 apply Format.ext; funext p i j; apply propext
 simp only [map_agrees,degrees_agrees]
 exact ⟨fun h _ e => h _ e _ rfl,fun h _ e _ e' => h _ (e' ▸ e)⟩
lemma degrees_asep (x:R → P) {A:Type*} [AddCommMonoid A]
  (f:(R →₀ ℕ) → A) (hf : ∀ a b,f (a+b)=f a+f b):
  (degrees x).ASep f:=by
 intro s a b
 rw [←hf,←hf]; congr 1
 ext r
 simp only [Finsupp.add_apply]
 by_cases h:x r∈s
 · rw [(degrees x).mix_in h r rfl,(degrees x).mix_in h r rfl]
 · rw [(degrees x).mix_out h r rfl,(degrees x).mix_out h r rfl,add_comm]
end Format
namespace Bose
def rows (t:ℝ) (ρ:R → Pair P):Layout P (R →₀ ℕ) where
 fmt:=Format.degrees (fun r => (ρ r).1)
 score n:=n.sum fun r k => -(ρ r).2/t*k
 sep:=Format.degrees_asep _ _ fun _ _ =>
  Finsupp.sum_add_index' (by simp) (by simp [mul_add])
@[simp] lemma rows_fmt (t:ℝ) (ρ:R → Pair P):
  (rows t ρ).fmt=Format.degrees (fun r => (ρ r).1):=rfl
@[simp] lemma rows_score (t:ℝ) (ρ:R → Pair P) (n):
  (rows t ρ).score n=n.sum fun r k => -(ρ r).2/t*k:=rfl
section
variable {I:Type} [Fintype I]
def taps (t:ℝ) (τ:I → Pair P):Layout P (I → ℕ):=
 Layout.legs (fun i => (τ i).1) (fun i k => (τ i).2/t*k)
@[simp] lemma taps_fmt (t:ℝ) (τ:I → Pair P):
  (taps t τ).fmt=Format.legs (fun i => (τ i).1):=rfl
@[simp] lemma taps_score (t:ℝ) (τ:I → Pair P) (m):
  (taps t τ).score m = ∑ i,(τ i).2/t*m i:=rfl
variable [CommSemiring K]
def entry (z:I → Signal R K Λ) (l:Λ) (w:(I → ℕ)×(R →₀ ℕ)):K:=
 AddMonoidAlgebra.coeff (∏ i,z i l^w.1 i) w.2
def family (t:ℝ) (ρ:R → Pair P) (z:I → Signal R K Λ) (τ:I → Pair P):
  Factor P K Λ:=
 Factor.of ((taps t τ).prod (rows t ρ)) (entry z)
end
variable [CommSemiring K]
def fac (t:ℝ) (ρ:R → Pair P) (s:Bose P R K Λ):Factor P K Λ:=
 family t ρ (fun i => (s.get i).1) (fun i => (s.get i).2)
end Bose
@[simp] lemma Signal.vars_neg [CommRing K] (z:Signal R K Λ):
  vars (-z)=vars z:=by simp [vars]
inductive Zip3 {A B C:Type*} (r:A → B → C → Prop):
  List A → List B → List C → Prop
 | nil:Zip3 r [] [] []
 | cons {a b c l m n}:r a b c → Zip3 r l m n → Zip3 r (a::l) (b::m) (c::n)
namespace Zip3
variable {A B C:Type*} {r:A → B → C → Prop} {l m n}
lemma append (h:Zip3 r l m n) {l' m' n'} (h':Zip3 r l' m' n'):
  Zip3 r (l++l') (m++m') (n++n'):=by
 induction h with
 | nil => exact h'
 | cons g _ ih => exact .cons g ih
lemma of_map {D:Type*} {a b c} {w:List D}
  (h : ∀ d∈w,r (a d) (b d) (c d)):
  Zip3 r (w.map a) (w.map b) (w.map c):=by
 induction w with
 | nil => exact .nil
 | cons d w ih =>
   exact .cons (h d (by simp)) (ih (fun _ hd => h _ (List.mem_cons_of_mem _ hd)))
lemma of_refl {s:A → A → A → Prop} (h : ∀ a∈l,s a a a):
  Zip3 s l l l:=by
 simpa using (of_map (a:=id) (b:=id) (c:=id) h)
end Zip3
section
variable [PseudoMetricSpace P]
def Pair.Interp (u:ℝ) (a b c:Pair P):Prop:=
 Step u a.1 b.1 c.1∧c.2=(1-u)*a.2+u*b.2
lemma Pair.Interp.refl (u:ℝ) (a:Pair P):Pair.Interp u a a a:=
 ⟨Step.refl ..,by simp [sub_mul]⟩
variable [CommSemiring K]
def Tap.Interp (u:ℝ) (a b c:Tap P R K Λ):Prop:=
 a.1=b.1∧a.1=c.1∧Pair.Interp u a.2 b.2 c.2
lemma Tap.Interp.refl (u:ℝ) (a:Tap P R K Λ):
  Tap.Interp u a a a:=⟨rfl,rfl,.refl ..⟩
end
def Bose.span {E:Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CommRing K] (s:Bose P R K Λ) (f:E → P) (q:E) (h:ℝ):
  AddSubgroup (Signal R K Λ):=
 AddSubgroup.closure {z | ∃ a:Pair E,(z,a.mapX f)∈s∧h≤a.eval q}
end CurveBSD.BSD.H
end
namespace CurveBSD.BSD.H.Bose
open MvPolynomial hiding vars rename
open scoped Classical
variable {P Q K R S Λ Γ I J:Type} [Field K]
variable (t:ℝ) (ρ:R → Pair P)
def pack:Factor P (MvPolynomial R K) Λ → Factor P K Λ:=
 Factor.lift (fun L a => Factor.of (L.prod (rows t ρ))
   (fun l i => AddMonoidAlgebra.coeff (a l i.1) i.2)) (by
  intro I J L a M b r h
  refine Factor.of_eq.mpr ⟨fun i j => r i.1 j.1∧i.2=j.2, ?_,?_,?_,?_,?_⟩
  · rintro l ⟨i,n⟩ e
    obtain ⟨j,g⟩:=h.left (l:=l) (i:=i) (by intro f; apply e; simp [f])
    exact ⟨(j,n),g,rfl⟩
  · rintro l ⟨j,n⟩ e
    obtain ⟨i,g⟩:=h.right (l:=l) (j:=j) (by intro f; apply e; simp [f])
    exact ⟨(i,n),g,rfl⟩
  · intro _ _ _ _ e f _
    simp [e.2,f.2,h.agrees e.1 f.1]
  · intro _ _ e; simp [e.2,h.score e.1]
  · intro _ _ e _; rw [e.2,h.entry e.1])
lemma pack_of (L:Layout P I) (a:Λ → I → MvPolynomial R K):
  pack t ρ (Factor.of L a)=Factor.of (L.prod (rows t ρ))
   (fun l i => AddMonoidAlgebra.coeff (a l i.1) i.2):=rfl
def leg (τ:Pair P):=Layout.leg τ.1 (fun m:ℕ => τ.2/t*m)
def tap (a:Tap P R K Λ):Factor P (MvPolynomial R K) Λ:=
 Factor.of (leg t a.2) (fun l m => a.1 l^m)
def pf (s:Bose P R K Λ):=(s.map (tap t)).prod
variable {s s':Bose P R K Λ}
lemma pf_nil:pf t ([]:Bose P R K Λ)=1:=rfl
lemma pf_cons (a):pf t (a :: s)=tap t a*pf t s:=rfl
lemma pf_append:pf t (s ++ s')=pf t s*pf t s':=by simp [pf]
lemma pf_all [Fintype I] (a:I → Tap P R K Λ):
  pf t (Finset.univ.toList.map a) =
   Factor.of (taps t (fun i => (a i).2)) (fun l m => ∏ i,(a i).1 l^m i):=by
 rw [pf,List.map_map,Finset.prod_map_toList]
 exact Factor.prod_of (fun i => leg t (a i).2) (fun i l m => (a i).1 l^m)
lemma pf_get (s:Bose P R K Λ):
  pf t s=Factor.of (taps t (fun i => (s.get i).2))
   (fun l m => ∏ i,(s.get i).1 l^m i):=by
 unfold pf
 conv_lhs => rw [← List.ofFn_get s,List.map_ofFn,List.prod_ofFn]
 simp only [Function.comp,tap,Factor.prod_of]
 rfl
lemma fac_pf (s:Bose P R K Λ):
  fac t ρ s=pack t ρ (pf t s):=by rw [pf_get]; rfl
lemma pack_C (A:Factor P K Λ):
  pack t ρ (Factor.mapCoeff C A)=A:=by
 cases A using Factor.induction with | of I L a =>
 rw [Factor.mapCoeff_of,pack_of]
 refine Factor.of_eq.mpr ⟨fun i j => i=(j,0),?_,?_,?_,?_,?_⟩
 · rintro l ⟨i,n⟩ h; simp [coeff_C] at h
   exact ⟨i,by rw [← h.1]⟩
 · intros; exact ⟨_,rfl⟩
 · rintro _ _ _ _ rfl rfl _; simp
 · rintro _ _ rfl; simp
 · rintro _ _ rfl _; simp
lemma pack_one:pack t ρ (1:Factor P (MvPolynomial R K) Λ)=1:=by
 simpa using pack_C t ρ (1:Factor P K Λ)
lemma fac_nil_impl:fac t ρ ([]:Bose P R K Λ)=1:=by
 rw [fac_pf,pf_nil,pack_one]
lemma fac_perm_impl (h:s.Perm s'):fac t ρ s=fac t ρ s':=by
 rw [fac_pf,fac_pf,pf,pf,(h.map _).prod_eq]
lemma fac_pull_impl (g:Γ → Λ) (s:Bose P R K Λ):
  fac t ρ (pull g s)=Factor.pull g (fac t ρ s):=by
 have e:pf t (pull g s)=Factor.pull g (pf t s):=by
  simp [pf,pull,map_list_prod,Function.comp_def,tap]
 rw [fac_pf,e,fac_pf]
 cases pf t s using Factor.induction; rfl
lemma fac_mapCoeff_impl {L:Type} [Field L] (g:K →+* L) (s:Bose P R K Λ):
  fac t ρ (mapCoeff g s)=Factor.mapCoeff g (fac t ρ s):=by
 have e:pf t (mapCoeff g s)=Factor.mapCoeff (map g) (pf t s):=by
  simp [pf,mapCoeff,map_list_prod,Function.comp_def,tap]
 rw [fac_pf,e,fac_pf]
 cases pf t s using Factor.induction
 simp [pack_of,coeff_map]
lemma fac_move_impl (f:P → Q) (s:Bose P R K Λ):
  fac t (fun r => (ρ r).mapX f) (move (Pair.mapX f) s) =
   Factor.map f (fac t ρ s):=by
 have e:pf t (move (Pair.mapX f) s)=Factor.map f (pf t s):=by
  simp [pf,move,map_list_prod,Function.comp_def,tap,leg,Pair.mapX]
 rw [fac_pf,e,fac_pf]
 cases pf t s using Factor.induction
 rw [Factor.map_of,pack_of,pack_of,Factor.map_of,Layout.map_prod]
 congr 2
 exact Layout.ext (by simp [Pair.mapX]) rfl
lemma pf_rename (f:R → S) (s:Bose P R K Λ):
  pf t (rename f s)=Factor.mapCoeff (MvPolynomial.rename f) (pf t s):=by
 simp [pf,rename,map_list_prod,Function.comp_def,tap]
lemma pack_rename (A:Factor P (MvPolynomial R K) Λ)
  {ρ':S → Pair P} {f:R → S} (hi:Function.Injective f)
  (hr : ∀ r,ρ' (f r)=ρ r):
  pack t ρ' (Factor.mapCoeff (MvPolynomial.rename f) A)=pack t ρ A:=by
 cases A using Factor.induction with | of I L a =>
 rw [Factor.mapCoeff_of,pack_of,pack_of]
 symm
 refine Factor.of_eq.mpr ⟨fun i j => j=(i.1,i.2.mapDomain f), ?_,?_,?_,?_,?_⟩
 · intros; exact ⟨_,rfl⟩
 · rintro l ⟨i,d⟩ h
   by_contra h'
   apply h
   refine coeff_rename_eq_zero _ _ _ (fun m e => False.elim ?_)
   exact h' ⟨(i,m),Prod.ext rfl e.symm⟩
 · rintro i _ j _ rfl rfl x
   apply and_congr Iff.rfl
   constructor
   · intro h s hs
     by_cases e:s∈Set.range f
     · obtain ⟨r,rfl⟩:=e
       simp only [Finsupp.mapDomain_apply_of_injective hi]
       exact h _ (by beta_reduce; rwa [←hr])
     · rw [Finsupp.mapDomain_of_notMem_range _ _ e,Finsupp.mapDomain_of_notMem_range _ _ e]
   · intro h r hr'
     simpa [Finsupp.mapDomain_apply_of_injective hi] using h (f r) (by beta_reduce; rwa [hr])
 · rintro _ _ rfl
   simp only [Layout.prod_score,rows_score]
   rw [Finsupp.sum_mapDomain_index (by simp) (by simp [mul_add])]
   simp [hr]
 · rintro _ _ rfl l; exact (coeff_rename_mapDomain f hi _ _).symm
lemma pf_vars (s:Bose P R K Λ) (l) (m:Fin s.length → ℕ):
  ↑(∏ i,(s.get i).1 l^m i).vars⊆vars s:=by
 intro r h
 obtain ⟨i,-,g⟩:=Finset.mem_biUnion.mp (vars_prod _ h)
 exact ⟨_,List.get_mem _ i,l,vars_pow _ _ g⟩
lemma pf_restrict (s:Bose P R K Λ) : ∃ A,
  Factor.mapCoeff (MvPolynomial.rename ((↑):vars s → R)) A=pf t s:=by
 rw [pf_get]
 choose a e using fun l m => exists_rename_eq_of_vars_subset_range _
  ((↑):vars s → R) Subtype.val_injective
  ((pf_vars s l m).trans (by simp))
 exact ⟨Factor.of _ a,Factor.of_congr rfl e⟩
lemma fac_rename_impl {ρ':S → Pair P} {f:R → S}
  (hi:Set.InjOn f (vars s)) (hr : ∀ r∈vars s,ρ' (f r)=ρ r):
  fac t ρ' (rename f s)=fac t ρ s:=by
 obtain ⟨A,e⟩:=pf_restrict t s
 have h:=pack_rename t (fun r:vars s => ρ r) A
  (f:=f∘Subtype.val) hi.injective (ρ':=ρ') (fun r => hr _ r.property)
 rw [fac_pf,fac_pf,pf_rename,←e,pack_rename t (fun r:vars s => ρ r) A
   Subtype.val_injective (fun _ => rfl),←h]
 cases A using Factor.induction; simp [rename_rename]
lemma fac_congr_impl {ρ':R → Pair P} (hr : ∀ r∈vars s,ρ r=ρ' r):
  fac t ρ s=fac t ρ' s:=by
 obtain ⟨A,e⟩:=pf_restrict t s
 rw [fac_pf,fac_pf,←e]
 exact (pack_rename t (ρ'∘Subtype.val) _ Subtype.val_injective (ρ':=ρ)
  (fun r => hr _ r.property)).trans
  (pack_rename t _ _ Subtype.val_injective (fun _ => rfl)).symm
def Off (D:Set R) (n:R →₀ ℕ) := ∀ r∉D,n r=0
lemma off_vars {D:Set R} {a:MvPolynomial R K} (ha : ↑a.vars⊆D)
  {n} (h:AddMonoidAlgebra.coeff a n≠0):Off D n:=
 fun r hr => by
  by_contra h'
  exact hr (ha ((mem_vars_iff_mem_support r).mpr
   ⟨n,mem_support_iff.mpr h,Finsupp.mem_support_iff.mpr h'⟩))
lemma rows_add (m n):
  (rows t ρ).score (m+n)=(rows t ρ).score m+(rows t ρ).score n:=by
 simp only [rows_score]
 exact Finsupp.sum_add_index' (by simp) (by simp [mul_add])
lemma Off.split {D F:Set R} (hd:Disjoint D F)
  {m m' n n'} (hm:Off D m) (hn:Off F n) (hm':Off D m') (hn':Off F n')
  {r} (e:(m+n) r=(m'+n') r):m r=m' r∧n r=n' r:=by
 by_cases h:r∈D
 · have g:=hd.notMem_of_mem_left h
   simpa [hn _ g,hn' _ g] using e
 · simpa [hm _ h,hm' _ h] using e
lemma pack_mul (L:Layout P I) (M:Layout P J)
  {a:Λ → I → MvPolynomial R K} {b:Λ → J → MvPolynomial R K}
  {D F:Set R} (hd:Disjoint D F)
  (ha : ∀ l i, ↑(a l i).vars⊆D) (hb : ∀ l j, ↑(b l j).vars⊆F):
  pack t ρ (Factor.of L a*Factor.of M b) =
   pack t ρ (Factor.of L a)*pack t ρ (Factor.of M b):=by
 simp only [Factor.of_mul,pack_of]
 refine Factor.of_eq.mpr ⟨fun i j =>
  i=((j.1.1,j.2.1),j.1.2+j.2.2)∧Off D j.1.2∧Off F j.2.2, ?_,?_,?_,?_,?_⟩
 · rintro l ⟨⟨i,j⟩,k⟩ h
   rw [coeff_mul] at h
   obtain ⟨⟨m,n⟩,e,g⟩:=Finset.exists_ne_zero_of_sum_ne_zero h
   obtain ⟨x,y⟩:=mul_ne_zero_iff.mp g
   exact ⟨((i,m),(j,n)),Prod.ext rfl (Finset.HasAntidiagonal.mem_antidiagonal.mp e).symm,
    off_vars (ha ..) x,off_vars (hb ..) y⟩
 · intro l j h
   obtain ⟨x,y⟩:=mul_ne_zero_iff.mp h
   exact ⟨_,rfl,off_vars (ha ..) x,off_vars (hb ..) y⟩
 · rintro _ _ _ _ ⟨rfl,x,y⟩ ⟨rfl,x',y'⟩ p
   constructor
   · rintro ⟨⟨e,g⟩,h⟩
     exact ⟨⟨e,fun r hr => (x.split hd y x' y' (h r hr)).1⟩,
      g,fun r hr => (x.split hd y x' y' (h r hr)).2⟩
   · rintro ⟨⟨e,h⟩,g,h'⟩
     exact ⟨⟨e,g⟩,fun r hr => congrArg₂ Nat.add (h r hr) (h' r hr)⟩
 · rintro _ _ ⟨rfl,-⟩
   simp only [Layout.prod_score,rows_add]
   exact add_add_add_comm ..
 · rintro _ j ⟨rfl,x,y⟩ l
   rw [coeff_mul]
   refine Finset.sum_eq_single_of_mem (j.1.2,j.2.2) (Finset.HasAntidiagonal.mem_antidiagonal.mpr rfl) ?_
   intro k hk e
   by_contra h
   obtain ⟨x',y'⟩:=mul_ne_zero_iff.mp h
   have g r:=Off.split hd (off_vars (ha ..) x') (off_vars (hb ..) y') x y
    (DFunLike.congr_fun (Finset.HasAntidiagonal.mem_antidiagonal.mp hk) r)
   exact e (Prod.ext (Finsupp.ext fun r => (g r).1) (Finsupp.ext fun r => (g r).2))
lemma fac_append_impl (h:Disjoint (vars s) (vars s')):
  fac t ρ (s ++ s')=fac t ρ s*fac t ρ s':=by
 rw [fac_pf,fac_pf,fac_pf,pf_append,pf_get,pf_get]
 exact pack_mul t ρ _ _ h (pf_vars s) (pf_vars s')
lemma fac_on_impl {U:Set P} (hr : ∀ r∈vars s,(ρ r).1∈U)
  (hs : ∀ a∈s,a.2.1∈U):(fac t ρ s).On U:=by
 rw [fac_pf,pf_get,pack_of]
 refine Factor.on_of.mpr ?_
 intro p hp _ _ _ _ hi hj
 constructor
 · rintro i rfl; exact (hp (hs _ (List.get_mem _ i))).elim
 · rintro r rfl
   have e:r∉vars s:=fun g => hp (hr _ g)
   exact (off_vars (pf_vars ..) hi _ e).trans (off_vars (pf_vars ..) hj _ e).symm
variable [PseudoMetricSpace P] {u:ℝ}
  {ρ₁ ρ₂ ρ₃:R → Pair P} {a b c:Bose P R K Λ}
lemma rows_interp (h : ∀ r,Pair.Interp u (ρ₁ r) (ρ₂ r) (ρ₃ r)):
  Layout.Interp u (rows t ρ₁) (rows t ρ₂) (rows t ρ₃):=by
 constructor
 · refine ⟨Format.degrees (fun r => ⟨_,_,_,(h r).1⟩),by simp,by simp,by simp,
    Format.degrees_asep _ _ (rows_add t _),Format.degrees_asep _ _ (rows_add t _),
    Format.degrees_asep _ _ (rows_add t _)⟩
 · intro i
   simp only [rows_score,Finsupp.sum,Finset.mul_sum,←Finset.sum_add_distrib]
   refine Finset.sum_congr rfl fun r _ => ?_
   rw [(h r).2]; ring
lemma pf_interp (hs:Zip3 (Tap.Interp u) a b c):
  Factor.Interp u (pf t a) (pf t b) (pf t c)∧vars b=vars a∧vars c=vars a:=by
 induction hs with
 | nil => exact ⟨.refl ..,rfl,rfl⟩
 | cons h _ ih =>
   obtain ⟨f,g,p,q⟩:=h
   obtain ⟨hi,e,d⟩:=ih
   simp only [pf_cons,vars_cons,e,d,←f,←g]
   refine ⟨Factor.Interp.mul ?_ hi,trivial,trivial⟩
   rw [tap,tap,tap,←f,←g]
   refine Factor.Interp.of ?_ _
   exact Layout.Interp.leg p (by intro i; rw [q]; ring)
lemma fac_interp_impl (hs:Zip3 (Tap.Interp u) a b c)
  (hr : ∀ r∈vars a,Pair.Interp u (ρ₁ r) (ρ₂ r) (ρ₃ r)):
  Factor.Interp u (fac t ρ₁ a) (fac t ρ₂ b) (fac t ρ₃ c):=by
 obtain ⟨⟨_,_,_,_,_,h,e,f,g⟩,x,y⟩:=pf_interp t hs
 rw [fac_congr_impl t ρ₂ (ρ':=(vars a).piecewise ρ₂ ρ₁) (s:=b)
    (by rw [x]; intro r hr; simp [hr]),
   fac_congr_impl t ρ₃ (ρ':=(vars a).piecewise ρ₃ ρ₁) (s:=c)
    (by rw [y]; intro r hr; simp [hr]),
   fac_pf,fac_pf,fac_pf,e,f,g,pack_of,pack_of,pack_of]
 refine Factor.Interp.of (h.prod (rows_interp t ?_)) _
 intro r
 by_cases hr':r∈vars a
 · simpa [hr'] using hr r hr'
 · simp [hr',Pair.Interp.refl]
end CurveBSD.BSD.H.Bose
section
open Filter
namespace CurveBSD.BSD.H
open MeasureTheory ProbabilityTheory Filter
open scoped RealInnerProductSpace NNReal ENNReal Topology
variable {E F:Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
 [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
 [NormedAddCommGroup F] [InnerProductSpace ℝ F]
 [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
namespace Frequency
def mapOrZero {X Y:Type} [MeasurableSpace X] [MeasurableSpace Y]
  (μ:Measure X) (f:X → Y):Measure Y:=
 open scoped Classical in
 if h:AEMeasurable f μ then Measure.mapₗ (h.mk f) μ else 0
lemma mapOrZero_eq {X Y:Type} [MeasurableSpace X] [MeasurableSpace Y]
  (μ:Measure X) (f:X → Y) (h:AEMeasurable f μ):
  mapOrZero μ f=μ.map f:=by
 rw [mapOrZero,dite_eq_left h,Measure.mapₗ_mk_apply_of_aemeasurable h]
def coordinateGaussian:Measure E:=
 mapOrZero (Measure.pi (fun _:Fin (Module.finrank ℝ E) ↦ gaussianReal 0 1))
  (fun x ↦ ∑ i,x i•stdOrthonormalBasis ℝ E i)
lemma coordinateGaussian_eq:coordinateGaussian=stdGaussian E:=by
 unfold coordinateGaussian stdGaussian
 apply mapOrZero_eq
 apply Continuous.aemeasurable
 fun_prop
omit [BorelSpace E] in
instance:IsFiniteMeasure (coordinateGaussian:Measure E):=by
 unfold coordinateGaussian mapOrZero
 split
 next h =>
  rw [Measure.mapₗ_mk_apply_of_aemeasurable h]
  infer_instance
 next => infer_instance
instance:IsProbabilityMeasure (coordinateGaussian:Measure E):=by
 rw [coordinateGaussian_eq]
 infer_instance
def ray:Measure ℝ:=
 (volume.restrict (Set.Ioi (0:ℝ))).withDensity
  (fun r => ENNReal.ofReal (r*Real.exp (-(r^2/2))))
def packet:Measure E:=
 mapOrZero (ray.prod coordinateGaussian) (fun p => p.1•p.2)
lemma packet_eq_map:
  (packet:Measure E)=(ray.prod (stdGaussian E)).map (fun p => p.1•p.2):=by
 rw [packet,coordinateGaussian_eq,mapOrZero_eq _ _ (by fun_prop)]
end Frequency
def nu (t:ℝ):Measure E:=
 (ENNReal.ofReal (2/t)•Measure.sum fun n:ℕ =>
  Frequency.mapOrZero Frequency.packet fun x => (t/(n+1:ℝ))•x
 ).restrict {(0:E)}ᶜ
def Lam:Measure E:=
 (ENNReal.ofReal (Real.sqrt (2*Real.pi)) •
  Frequency.mapOrZero ((volume.restrict (Set.Ioi (0:ℝ))).prod Frequency.coordinateGaussian)
   (fun p => p.1⁻¹•p.2)
 ).restrict {(0:E)}ᶜ
lemma Lam_eq_restrict:(Lam:Measure E) =
  (ENNReal.ofReal (Real.sqrt (2*Real.pi)) •
   ((volume.restrict (Set.Ioi (0:ℝ))).prod (stdGaussian E)).map
    (fun p => p.1⁻¹•p.2)).restrict {(0:E)}ᶜ:=by
 rw [Lam,Frequency.coordinateGaussian_eq,Frequency.mapOrZero_eq _ _ (by fun_prop)]
def gwidth (s:Finset E):ℝ:=
 if h:s.Nonempty then
  Real.sqrt (2*Real.pi) *
   ∫ q:E,s.sup' h (⟪·,q⟫) ∂Frequency.coordinateGaussian
 else 0
lemma gwidth_eq (s:Finset E):
  gwidth s=if h:s.Nonempty then
   Real.sqrt (2*Real.pi) * ∫ q,s.sup' h (⟪·,q⟫) ∂stdGaussian E
  else 0:=by
 rw [gwidth,Frequency.coordinateGaussian_eq]
def adj (f:E →ₗᵢ[ℝ] F):F →L[ℝ] E:=
 f.toContinuousLinearMap.adjoint
omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace F] [BorelSpace F]
lemma inner_adj (f:E →ₗᵢ[ℝ] F) (x y):
  ⟪x,adj f y⟫=⟪f x,y⟫:=
 ContinuousLinearMap.adjoint_inner_right _ _ _
@[simp] lemma adj_apply (f:E →ₗᵢ[ℝ] F) (x):
  adj f (f x)=x:=by
 refine ext_inner_left ℝ ?_
 simp [inner_adj]
lemma Pair.eval_adj (a:Pair E) (f:E →ₗᵢ[ℝ] F) (q:F):
  a.eval (adj f q)=(a.mapX f).eval q:=
 congrArg (· + a.2) (inner_adj _ _ _)
@[simp] lemma adj_equiv (e:E ≃ₗᵢ[ℝ] F) (y):
  adj e.toLinearIsometry y=e.symm y:=
 DFunLike.congr_fun e.adjoint_eq_symm y
@[simp] lemma adj_plane (x:Plane):
  adj Base.plane x=x.fst:=by
 refine ext_inner_left ℝ ?_
 simp [inner_adj,WithLp.prod_inner_apply]
def rayIso {e:E} (he : ‖e‖ = 1):ℝ →ₗᵢ[ℝ] E where
 toFun t:=t•e
 map_add' _ _:=add_smul ..
 map_smul' _ _:=mul_smul ..
 norm_map' t:=by simp [norm_smul,he]
@[simp] lemma adj_rayIso {e:E} (he : ‖e‖ = 1) (q):
  adj (rayIso he) q=⟪e,q⟫:=by
 simpa [rayIso] using inner_adj (rayIso he) 1 q
end CurveBSD.BSD.H
end
end
section
section
noncomputable section
open Filter
namespace CurveBSD.BSD.H.Frequency
open MeasureTheory ProbabilityTheory Filter
open scoped RealInnerProductSpace NNReal ENNReal Topology
variable {E F:Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
 [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
 [NormedAddCommGroup F] [InnerProductSpace ℝ F]
 [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
 {t:ℝ}
lemma map_adj (f:E →ₗᵢ[ℝ] F):
  (stdGaussian F).map (adj f)=stdGaussian E:=by
 apply Measure.ext_of_charFun
 ext u
 rw [charFun_apply,integral_map (by fun_prop) (by fun_prop)]
 simp_rw [real_inner_comm _ (adj f _),inner_adj,real_inner_comm _ (f u), ← charFun_apply]
 rw [charFun_stdGaussian,charFun_stdGaussian,LinearIsometry.norm_map]
section
variable {X Y:Type} [MeasurableSpace X] {μ:Measure X}
lemma int_of_ne [NormedAddCommGroup Y] [NormedSpace ℝ Y] {f:X → Y}
  (h : ∫ x,f x ∂μ≠0):Integrable f μ:=
 by_contra fun hh => h (integral_undef hh)
lemma density_int [NormedAddCommGroup Y] [NormedSpace ℝ Y] {d:X → ℝ}
  (hd:Measurable d) (hd0:0 ≤ᵐ[μ] d) (f:X → Y):
  (∫ x,f x ∂μ.withDensity fun x => ENNReal.ofReal (d x)) = ∫ x,d x•f x ∂μ:=by
 rw [integral_withDensity_eq_integral_toReal_smul hd.ennreal_ofReal
  (.of_forall fun _ => ENNReal.ofReal_lt_top)]
 apply integral_congr_ae
 filter_upwards [hd0] with x hx
 simp [ENNReal.toReal_ofReal hx]
lemma density_ae {d:X → ℝ} (hd:Measurable d)
  (hd0 : ∀ᵐ x ∂μ,0<d x):
  ae (μ.withDensity fun x => ENNReal.ofReal (d x))=ae μ:=by
 refine Filter.ext fun s => (ae_withDensity_iff hd.ennreal_ofReal
  (p:=(· ∈ s))).trans ?_
 refine eventually_congr ?_
 filter_upwards [hd0] with x hx
 simp [hx]
end
variable (E) in
def zed:ℝ:=(Real.pi/(1/2))^((Module.finrank ℝ E:ℝ)/2)
omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma zed_pos:0<zed E:=by unfold zed; positivity
lemma zed_real:zed ℝ=Real.sqrt (2*Real.pi):=by
 simp [zed,Real.sqrt_eq_rpow,mul_comm]
lemma gaussian:
  stdGaussian E=volume.withDensity (fun x => ENNReal.ofReal
   ((zed E)⁻¹*Real.exp (-(1/2) * ‖x‖^2))):=by
 have hz:0<zed E:=zed_pos
 have h:Integrable (fun x:E => Real.exp (-(1/2) * ‖x‖^2)) volume:=by
  apply int_of_ne
  rw [GaussianFourier.integral_rexp_neg_mul_sq_norm (by norm_num)]
  exact hz.ne'
 have:=isFiniteMeasure_withDensity_ofReal (h.const_mul (zed E)⁻¹).2
 symm
 apply Measure.ext_of_charFun
 funext u
 rw [charFun_apply,density_int (by fun_prop)
  (.of_forall fun x => by change (0:ℝ)≤_; positivity),charFun_stdGaussian]
 simp_rw [Complex.real_smul,Complex.ofReal_mul,Complex.ofReal_inv,mul_assoc,
  Complex.ofReal_exp, ← Complex.exp_add,real_inner_comm u,integral_const_mul]
 push_cast
 simp_rw [mul_comm _ Complex.I]
 have hz':(zed E:ℂ)=_:=Complex.ofReal_cpow
  (show 0≤Real.pi/(1/2) by positivity) ((Module.finrank ℝ E:ℝ)/2)
 push_cast at hz'
 rw [GaussianFourier.integral_cexp_neg_mul_sq_norm_add (by norm_num),
  ← hz',inv_mul_cancel_left₀ (by exact_mod_cast hz.ne'),Complex.I_sq]
 congr 1
 ring
lemma gauss_ae:ae (stdGaussian E)=ae volume:=by
 rw [gaussian]
 have hz:0<zed E:=zed_pos
 exact density_ae (by fun_prop) (.of_forall fun _ => by positivity)
lemma gauss_sq:Integrable (fun x:E => ‖x‖^2) (stdGaussian E):=
 MemLp.integrable_norm_pow (by push_cast; exact IsGaussian.memLp_two_id) (by decide)
lemma gauss_norm:Integrable (‖·‖) (stdGaussian E):=IsGaussian.integrable_fun_id.norm
omit [MeasurableSpace E] [BorelSpace E] in
lemma bound_hom {f:E → ℝ} (hf:Continuous f)
  (hh : ∀ (c:ℝ) x,0≤c → f (c•x)=c*f x):
  ∃ C:ℝ, ∀ x, ‖f x‖ ≤ C * ‖x‖ := by
 obtain ⟨C,hC⟩:=(isCompact_sphere (0:E) 1).exists_bound_of_continuousOn hf.continuousOn
 refine ⟨C,fun x => ?_⟩
 by_cases hx:x=0
 · subst x
   simp [show f 0=0 by simpa using hh 0 0 le_rfl]
 have hx':=norm_pos_iff.mpr hx
 have H:=hC (‖x‖⁻¹•x) (by simp [norm_smul,hx'.ne'])
 rw [hh _ _ (by positivity),norm_mul,norm_inv,norm_norm] at H
 rwa [inv_mul_le_iff₀ hx',mul_comm _ C] at H
lemma int_hom {f:E → ℝ} (hf:Continuous f)
  (hh : ∀ (c:ℝ) x,0≤c → f (c•x)=c*f x):
  Integrable f (stdGaussian E):=by
 obtain ⟨C,hC⟩:=bound_hom hf hh
 exact (gauss_norm.const_mul C).mono' hf.aestronglyMeasurable (.of_forall hC)
lemma int_lin (x:E):Integrable (fun q => ⟪x,q⟫) (stdGaussian E):=
 int_hom (by fun_prop) (fun _ _ _ => real_inner_smul_right ..)
lemma lin_mean (x:E):(∫ q,⟪x,q⟫ ∂stdGaussian E)=0:=by
 rw [integral_inner IsGaussian.integrable_fun_id,integral_id_stdGaussian,inner_zero_right]
lemma int_support {s:Finset E} (hs:s.Nonempty):
  Integrable (fun q => s.sup' hs (⟪·,q⟫)) (stdGaussian E):=by
 refine int_hom (by fun_prop) fun c x hc => ?_
 simp_rw [real_inner_smul_right]
 exact (Finset.apply_sup'_eq_sup'_comp hs (c * ·) (fun _ _ => mul_max_of_nonneg _ _ hc)).symm
lemma gwidth_nonneg_impl (s:Finset E):0≤gwidth s:=by
 rw [gwidth_eq]
 split
 case isTrue hs =>
  obtain ⟨x,hx⟩:=hs
  apply mul_nonneg (by positivity)
  rw [← lin_mean x]
  exact integral_mono (int_lin x) (int_support _) (fun q => Finset.le_sup' (⟪·,q⟫) hx)
 exact le_rfl
lemma gwidth_image_impl [DecidableEq F] (s:Finset E) (f:E →ₗᵢ[ℝ] F):
  gwidth (s.image f)=gwidth s:=by
 simp_rw [gwidth_eq]
 simp only [Finset.image_nonempty]
 split
 · simp_rw [Finset.sup'_image,Function.comp_def, ← inner_adj]
   rw [← map_adj f,integral_map (by fun_prop) (Continuous.aestronglyMeasurable (by fun_prop))]
 exact rfl
lemma rg_int {b:ℝ} (hb:0<b):
  (∫ r:ℝ in Set.Ioi 0,r*Real.exp (-b*r^2))=(2*b)⁻¹:=by
 apply Complex.ofReal_injective
 rw [← integral_complex_ofReal]
 push_cast
 exact integral_mul_cexp_neg_mul_sq (by simpa)
lemma real_part:(∫ r:ℝ,max r 0 ∂stdGaussian ℝ)=(zed ℝ)⁻¹:=by
 have hz:0<zed ℝ:=zed_pos
 rw [gaussian,density_int (by fun_prop)
  (.of_forall fun _ => by change (0:ℝ)≤_; positivity)]
 simp_rw [smul_eq_mul,mul_assoc,Real.norm_eq_abs,sq_abs]
 rw [integral_const_mul]
 refine (congrArg ((zed ℝ)⁻¹ * ·) ?_).trans (mul_one _)
 convert! rg_int (show 0<(1/2:ℝ) by norm_num) using 1
 · rw [← integral_indicator measurableSet_Ioi]
   congr 1
   ext r
   cases lt_or_ge 0 r <;> simp [*, mul_comm]
   exact le_of_lt (by assumption)
 norm_num
omit [MeasurableSpace E] [BorelSpace E] in
lemma project_vec {x:E} (hx:x≠0):
  ∃ f:ℝ →ₗᵢ[ℝ] E, ∀ q,⟪x,q⟫ = ‖x‖ * adj f q:=by
 refine ⟨rayIso (e := ‖x‖⁻¹•x) (by simp [norm_smul,hx]),fun q => ?_⟩
 simp [real_inner_smul_left,hx]
lemma pos_part (x:E):
  (∫ q,max ⟪x,q⟫ 0 ∂stdGaussian E) = ‖x‖ * (zed ℝ)⁻¹:=by
 by_cases hx:x=0
 · simp [hx]
 obtain ⟨f,hf⟩:=project_vec hx
 rw [← real_part, ← map_adj f,integral_map (by fun_prop) (by fun_prop), ← integral_const_mul]
 simp_rw [hf,mul_max_of_nonneg _ _ (norm_nonneg _),mul_zero]
lemma gauss_ae_ne {x:E} (hx:x≠0) : ∀ᵐ q ∂stdGaussian E,⟪x,q⟫≠0:=by
 obtain ⟨f,hf⟩:=project_vec hx
 have : ∀ᵐ q ∂(stdGaussian E).map (adj f),q≠0:=by
  rw [map_adj,gauss_ae]
  simp [ae_iff]
 filter_upwards [ae_of_ae_map (by fun_prop) this] with q hq
 exact hf q ▸ mul_ne_zero (norm_ne_zero_iff.mpr hx) hq
lemma gwidth_pair_impl [DecidableEq E] (x y:E):
  gwidth {x,y}=dist x y:=by
 have H (q:E):max ⟪x,q⟫ ⟪y,q⟫=max ⟪x-y,q⟫ 0+⟪y,q⟫:=by
  simp [inner_sub_left, ← max_add_add_right]
 rw [gwidth_eq,dite_eq_left (by simp)]
 simp only [Finset.sup'_insert (Finset.singleton_nonempty y),Finset.sup'_singleton,H]
 rw [integral_add _ (int_lin _),pos_part,
  lin_mean,add_zero,dist_eq_norm, ← zed_real]
 field_simp [zed_pos.ne']
 exact (int_lin _).sup (integrable_zero ..)
lemma gauss_pos_int (n:ℕ):
  IntegrableOn (fun r:ℝ => r^n*Real.exp (-(1/2)*r^2)) (Set.Ioi 0):=by
 simpa using integrableOn_rpow_mul_exp_neg_mul_sq (show 0<(1/2:ℝ) by norm_num)
  (show -(1:ℝ)<n by exact (by norm_num:(-1:ℝ)<0).trans_le (by positivity))
lemma rg_mean:
  (∫ r:ℝ in Set.Ioi 0,r^2*Real.exp (-(1/2)*r^2))=zed ℝ/2:=by
 rw [eq_div_iff (by norm_num),mul_comm, ← integral_comp_abs]
 simp_rw [sq_abs]
 have h:(∫ r:ℝ,r^2 ∂stdGaussian ℝ)=1:=by
  have:=variance_dual_stdGaussian (ContinuousLinearMap.id ℝ ℝ)
  rw [variance_eq_integral (by fun_prop),integral_strongDual_stdGaussian] at this
  simpa using this
 have hz:0<zed ℝ:=zed_pos
 rw [gaussian,density_int (by fun_prop)
  (.of_forall fun _ => by change (0:ℝ)≤_; positivity)] at h
 simp_rw [smul_eq_mul,mul_assoc,Real.norm_eq_abs,sq_abs,mul_comm (Real.exp _),
  integral_const_mul,inv_mul_eq_one₀ hz.ne'] at h
 exact h.symm
abbrev posVol:Measure ℝ:=volume.restrict (Set.Ioi 0)
lemma posVol_ae : ∀ᵐ r ∂posVol,0<r:=ae_restrict_mem measurableSet_Ioi
lemma ray_eq:ray=posVol.withDensity (fun r =>
  ENNReal.ofReal (r*Real.exp (-(1/2)*r^2))):=by
 simp_rw [ray,show ∀ r:ℝ, -(r^2/2) = -(1/2)*r^2 from fun _ => by ring]
instance ray_prob:IsProbabilityMeasure ray:=by
 constructor
 rw [ray_eq,withDensity_apply _ MeasurableSet.univ,setLIntegral_univ,
  ← ofReal_integral_eq_lintegral_ofReal
   (integrable_mul_exp_neg_mul_sq (by norm_num)).integrableOn
   (posVol_ae.mono fun r hr => mul_nonneg hr.le (Real.exp_pos _).le)]
 rw [rg_int (by norm_num)]
 norm_num
lemma ray_ae : ∀ᵐ r ∂ray,0<r:=
 (withDensity_absolutelyContinuous _ _).ae_le posVol_ae
lemma ray_int {V:Type} [NormedAddCommGroup V] [NormedSpace ℝ V] (f:ℝ → V):
  (∫ r,f r ∂ray) = ∫ r:ℝ in Set.Ioi 0,(r*Real.exp (-(1/2)*r^2))•f r:=by
 rw [ray_eq]
 exact density_int (by fun_prop) (posVol_ae.mono fun r hr =>
  mul_nonneg hr.le (Real.exp_pos _).le) _
lemma ray_mean:(∫ r,r ∂ray)=zed ℝ/2:=by
 rw [ray_int, ← rg_mean]
 congr 1
 ext r
 rw [smul_eq_mul]
 ring
lemma ray_sq:Integrable (fun r => r^2) ray:=by
 rw [ray_eq,integrable_withDensity_iff_integrable_smul₀' (by fun_prop)
  (.of_forall fun _ => ENNReal.ofReal_lt_top)]
 refine Integrable.congr (gauss_pos_int 3) ?_
 filter_upwards [posVol_ae] with r hr
 rw [ENNReal.toReal_ofReal (by positivity),smul_eq_mul]
 ring
instance packet_prob:IsProbabilityMeasure (packet:Measure E):=by
 rw [packet_eq_map]
 exact (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance
lemma packet_sq:Integrable (fun x:E => ‖x‖^2) packet:=by
 rw [packet_eq_map,integrable_map_measure (by fun_prop) (by fun_prop)]
 simp_rw [Function.comp_def,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
 exact ray_sq.mul_prod gauss_sq
lemma packet_hom {f:E → ℝ} (hf:Continuous f)
  (hh : ∀ (c:ℝ) x,0≤c → f (c•x)=c*f x):
  (∫ q,f q ∂packet)=zed ℝ/2 * ∫ q,f q ∂stdGaussian E:=by
 rw [packet_eq_map,integral_map (by fun_prop) (by fun_prop),
  ← ray_mean, ← integral_prod_mul]
 apply integral_congr_ae
 filter_upwards [Measure.quasiMeasurePreserving_fst.ae ray_ae] with z hz
 exact hh _ _ hz.le
set_option maxHeartbeats 340000 in
lemma packet_char (u:E):
  charFun packet u=(1+(‖u‖:ℂ)^2)⁻¹:=by
 rw [charFun_apply,packet_eq_map,integral_map (by fun_prop) (by fun_prop),
  integral_prod _ ((integrable_const (1:ℝ)).mono' (by fun_prop)
   (.of_forall fun _ => (Complex.norm_exp_ofReal_mul_I _).le))]
 simp_rw [real_inner_smul_left, ← real_inner_smul_right, ← charFun_apply,
  charFun_stdGaussian,norm_smul,Complex.ofReal_mul,mul_pow,
  ← Complex.ofReal_pow,Real.norm_eq_abs,sq_abs]
 rw [ray_int]
 let b:=(1+‖u‖^2)/2
 have hx:=integral_mul_cexp_neg_mul_sq
  (show 0<(b:ℂ).re by rw [Complex.ofReal_re]; unfold b; positivity)
 refine Eq.trans ?_ (hx.trans ?_)
 · apply integral_congr_ae
   filter_upwards with r
   simp only [Complex.real_smul,Complex.ofReal_mul,Complex.ofReal_exp,
    mul_assoc, ← Complex.exp_add]
   congr 2
   unfold b
   push_cast
   ring
 · unfold b
   push_cast
   ring
set_option maxHeartbeats 340000 in
lemma packet_real:(packet:Measure ℝ) =
  volume.withDensity (fun x => ENNReal.ofReal (Real.exp (-|x|)/2)):=by
 have hi:Integrable (fun x:ℝ => Real.exp (-|x|)) volume:=by
  apply int_of_ne
  rw [integral_comp_abs (f:=fun x => Real.exp (-x)),integral_exp_neg_Ioi]
  positivity
 have:=isFiniteMeasure_withDensity_ofReal (hi.div_const 2).2
 apply Measure.ext_of_charFun
 funext u
 rw [packet_char,Real.norm_eq_abs, ← Complex.ofReal_pow,sq_abs,Complex.ofReal_pow,
  charFun_apply,density_int (by fun_prop)
   (.of_forall fun _ => by change (0:ℝ)≤_; positivity)]
 simp_rw [Complex.real_smul,Complex.ofReal_div,Complex.ofReal_ofNat,
  div_mul_eq_mul_div,integral_div]
 rw [← integral_add_compl (measurableSet_Ioi (a:=0)) (hi.mono' (by fun_prop)
  (.of_forall fun x => by simp [Complex.norm_exp])),
  Set.compl_Ioi]
 simp_rw [Complex.ofReal_exp, ← Complex.exp_add,Real.inner_apply]
 let a := -1+u*Complex.I
 let b:=1+u*Complex.I
 have ha:a.re<0:=by simp [a]
 have hb:0<b.re:=by simp [b]
 symm
 trans ((∫ x:ℝ in Set.Ioi 0,Complex.exp (a*x)) +
  (∫ x:ℝ in Set.Iic 0,Complex.exp (b*x)))/2
 · refine congrArg (fun z:ℂ => z/2) (congrArg₂ (fun z w:ℂ => z+w) ?_ ?_)
   · apply setIntegral_congr_fun measurableSet_Ioi
     intro x hx
     simp only [abs_of_pos (show 0<x from hx)]
     unfold a
     push_cast
     ring_nf
   · apply setIntegral_congr_fun measurableSet_Iic
     intro x hx
     simp only [abs_of_nonpos (show x≤0 from hx)]
     unfold b
     push_cast
     ring_nf
 rw [integral_exp_mul_complex_Ioi ha,integral_exp_mul_complex_Iic hb,
  Complex.ofReal_zero,mul_zero,mul_zero,Complex.exp_zero]
 have ha0:a≠0:=by intro h; simp [h] at ha
 have hb0:b≠0:=by intro h; simp [h] at hb
 rw [show 1+(u:ℂ)^2 = -(a*b) by
  unfold a b; linear_combination (u:ℂ)^2*Complex.I_sq]
 field_simp
 unfold a b
 ring
lemma map_packet (f:E →ₗᵢ[ℝ] F):packet.map (adj f)=packet:=by
 apply Measure.ext_of_charFun
 ext u
 rw [charFun_apply,integral_map (by fun_prop) (by fun_prop)]
 simp_rw [real_inner_comm _ (adj f _),inner_adj,real_inner_comm _ (f u), ← charFun_apply]
 rw [packet_char,packet_char,LinearIsometry.norm_map]
lemma packet_tail {a:ℝ} (ha:0≤a):
  (∫ x,max (x-a) 0 ∂packet)=Real.exp (-a)/2:=by
 trans Real.exp (-a) * ∫ x:ℝ,max x 0 ∂packet
 · have hp := @density_int ℝ ℝ _ volume _ _ (fun x => Real.exp (-|x|)/2)
    (by fun_prop) (.of_forall fun _ => by change (0:ℝ)≤_; positivity)
   rw [packet_real,hp,hp, ← integral_add_right_eq_self _ a, ← integral_const_mul]
   simp only [smul_eq_mul,add_sub_cancel_right]
   congr 1
   ext x
   rcases le_total x 0 with h|h
   · simp [h]
   rw [abs_of_nonneg h,abs_of_nonneg (add_nonneg h ha),neg_add,Real.exp_add]
   ring
 · rw [packet_hom (by fun_prop) (fun c x hc => by
    rw [mul_max_of_nonneg _ _ hc,mul_zero,smul_eq_mul]),real_part]
   field_simp [zed_pos.ne']
lemma gauss_ae_nonzero [Nontrivial E] : ∀ᵐ x ∂stdGaussian E,x≠0:=by
 rw [gauss_ae]
 simp [ae_iff]
lemma packet_nonzero [Nontrivial E] : ∀ᵐ x:E ∂packet,x≠0:=by
 rw [packet_eq_map,ae_map_iff (by fun_prop) (by exact (measurableSet_singleton 0).compl)]
 filter_upwards [Measure.quasiMeasurePreserving_fst.ae ray_ae,
  Measure.quasiMeasurePreserving_snd.ae gauss_ae_nonzero] with z hf hs
 exact smul_ne_zero hf.ne' hs
end CurveBSD.BSD.H.Frequency
end
end
end
noncomputable section
section
open Filter
namespace CurveBSD.BSD.H.Frequency
open MeasureTheory ProbabilityTheory Filter
open scoped RealInnerProductSpace NNReal ENNReal Topology
variable {E F:Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
 [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
 [NormedAddCommGroup F] [InnerProductSpace ℝ F]
 [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
 {t:ℝ}
abbrev space:Measure (ℝ×E):=posVol.prod coordinateGaussian
lemma space_eq:(space:Measure (ℝ×E))=posVol.prod (stdGaussian E):=
 congrArg posVol.prod coordinateGaussian_eq
abbrev emit (p:ℝ×E):E:=p.1⁻¹•p.2
omit [BorelSpace E] in
lemma Lam_zero [Subsingleton E]:(Lam:Measure E)=0:=by
 rw [Lam,show {(0:E)}=Set.univ by ext; simp [Subsingleton.elim _ (0:E)],Set.compl_univ,Measure.restrict_empty]
lemma Lam_eq [Nontrivial E]:(Lam:Measure E) =
  ENNReal.ofReal (zed ℝ)•space.map emit:=by
 rw [Lam_eq_restrict,space_eq,zed_real,Measure.restrict_smul,Measure.restrict_eq_self_of_ae_mem]
 apply (mem_ae_map_iff (by fun_prop) (measurableSet_singleton 0).compl).mpr
 filter_upwards [Measure.quasiMeasurePreserving_fst.ae posVol_ae,
  Measure.quasiMeasurePreserving_snd.ae gauss_ae_nonzero] with z hf hs
 exact smul_ne_zero (inv_ne_zero hf.ne') hs
lemma mp_Lam_impl [Nontrivial E] (f:E →ₗᵢ[ℝ] F):
  MeasurePreserving (adj f) Lam Lam:=by
 have:Nontrivial F:=f.injective.nontrivial
 refine ⟨by fun_prop, ?_⟩
 rw [Lam_eq,Lam_eq,Measure.map_smul _ (by fun_prop),
  Measure.map_map (by fun_prop) (by fun_prop)]
 have H:space.map (Prod.map id (adj f))=space:=by
  simp only [space_eq]
  rw [← Measure.map_prod_map _ _ (by fun_prop) (by fun_prop),map_adj,Measure.map_id]
 rw [← H,Measure.map_map (by fun_prop) (by fun_prop)]
 simp [Function.comp_def,emit]
lemma density_scale {d:E → ℝ} (hd:Measurable d) {a:ℝ} (ha:0<a):
  (volume.withDensity (fun x => ENNReal.ofReal (d x))).map (a • ·) =
   volume.withDensity (fun x => ENNReal.ofReal ((a⁻¹)^Module.finrank ℝ E*d (a⁻¹•x))):=by
 ext s hs
 rw [Measure.map_apply (by fun_prop) hs,
  withDensity_apply _ (hs.preimage (by fun_prop)),withDensity_apply _ hs]
 have H:=setLIntegral_map (μ:=volume) (g:=(a • ·)) hs
  (f:=fun x => ENNReal.ofReal (d (a⁻¹•x))) (by fun_prop) (by fun_prop)
 simp only [inv_smul_smul₀ ha.ne'] at H
 rw [← H,Measure.map_addHaar_smul _ ha.ne',setLIntegral_smul_measure,
  smul_eq_mul, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,abs_of_pos (by positivity)]
 simp_rw [ENNReal.ofReal_mul (pow_nonneg (inv_nonneg.mpr ha.le) _),inv_pow]
variable (E) in
def rho:ℝ:=
 zed ℝ * ((zed E)⁻¹ * ∫ r:ℝ in Set.Ioi 0,
  r^Module.finrank ℝ E*Real.exp (-(1/2)*r^2))
omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma rho_pos:0<rho E:=by
 unfold rho
 refine mul_pos zed_pos (mul_pos (inv_pos.mpr zed_pos)
  ((integral_pos_iff_support_of_nonneg_ae ?_ (gauss_pos_int _)).mpr ?_))
 · filter_upwards [posVol_ae] with r hr
   exact mul_nonneg (by positivity) (Real.exp_pos _).le
 · refine lt_of_lt_of_le (b:=(volume.restrict (Set.Ioi 0)) (Set.Ioi (0:ℝ))) (by simp)
    (measure_mono fun r hr => ?_)
   have:0<r:=hr
   exact Function.mem_support.mpr (by positivity)
lemma posVol_scale {c:ℝ} (hc:0<c):
  posVol.map (c * ·)=ENNReal.ofReal c⁻¹•posVol:=by
 have he:(c * ·) ⁻¹' Set.Ioi 0=Set.Ioi 0:=by ext; simp [hc]
 have H:=Measure.restrict_map (μ:=volume) (f:=(c * ·)) (by fun_prop)
  (measurableSet_Ioi (a:=0))
 rw [he] at H
 rw [posVol, ← H,show (c * ·)=(c • ·) from rfl,Measure.map_addHaar_smul _ hc.ne',
  Measure.restrict_smul]
 simp [abs_of_pos hc]
lemma scale_pos {c:ℝ} (hc:0<c) {f:ℝ → ℝ≥0∞} (hf:Measurable f):
  (∫⁻ r,f r ∂posVol)=ENNReal.ofReal c * ∫⁻ r,f (c*r) ∂posVol:=by
 symm
 rw [← lintegral_map hf (by fun_prop),posVol_scale hc,lintegral_smul_measure,
  smul_eq_mul, ← mul_assoc, ← ENNReal.ofReal_mul hc.le,mul_inv_cancel₀ hc.ne',
  ENNReal.ofReal_one,one_mul]
lemma Lam_density_eq:
  Lam=volume.withDensity (fun x:E =>
   ENNReal.ofReal (rho E / ‖x‖^(Module.finrank ℝ E+1))):=by
 cases subsingleton_or_nontrivial E
 · rw [Lam_zero]
   simp [Subsingleton.elim _ (0:E)]
 ext s hs
 rw [Lam_eq,space_eq,Measure.smul_apply,Measure.map_apply (by fun_prop) hs,
  Measure.prod_apply (hs.preimage (by fun_prop)),withDensity_apply _ hs,smul_eq_mul]
 let d:=Module.finrank ℝ E
 let g (y:ℝ) (x:E):=y^d*((zed E)⁻¹*Real.exp (-(1/2)*‖y•x‖^2))
 trans ENNReal.ofReal (zed ℝ) * ∫⁻ y, ∫⁻ x in s,ENNReal.ofReal (g y x) ∂volume ∂posVol
 · congr 1
   apply lintegral_congr_ae
   filter_upwards [posVol_ae] with y hy
   change stdGaussian E ((y⁻¹ • ·) ⁻¹' s)=_
   rw [← Measure.map_apply (by fun_prop) hs,gaussian,
    density_scale (by fun_prop) (inv_pos.mpr hy),inv_inv,withDensity_apply _ hs]
 rw [lintegral_lintegral_swap (by unfold Function.uncurry g; fun_prop),
  ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
 apply lintegral_congr_ae
 apply ae_restrict_of_ae
 have hz:0<zed E:=zed_pos
 have hz':0<zed ℝ:=zed_pos
 filter_upwards [show ∀ᵐ x:E,x≠0 by simp [ae_iff]] with x hx
 have hp:=norm_pos_iff.mpr hx
 rw [scale_pos (inv_pos.mpr hp) (by unfold g; fun_prop)]
 have hg (r:ℝ):g (‖x‖⁻¹*r) x =
   (‖x‖⁻¹^d*(zed E)⁻¹)*(r^d*Real.exp (-(1/2)*r^2)):=by
  unfold g
  rw [norm_smul,mul_pow _ ‖x‖, Real.norm_eq_abs,sq_abs, ← mul_pow,
   show ‖x‖⁻¹*r * ‖x‖ = r by field_simp]
  ring
 simp_rw [hg,ENNReal.ofReal_mul (show 0 ≤ ‖x‖⁻¹^d*(zed E)⁻¹ by positivity)]
 rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
  ← ofReal_integral_eq_lintegral_ofReal (gauss_pos_int d)
   (posVol_ae.mono fun r hr => mul_nonneg (pow_nonneg hr.le _) (Real.exp_pos _).le),
  ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
  ← ENNReal.ofReal_mul hz'.le,rho]
 dsimp [d]
 ring_nf
lemma Lam_density_impl:
  ∃ c:ℝ,0<c ∧
   Lam=volume.withDensity (fun x:E =>
    ENNReal.ofReal (c / ‖x‖ ^ (Module.finrank ℝ E+1))):=
 ⟨_,rho_pos,Lam_density_eq⟩
lemma Lam_real_impl:
  (Lam:Measure ℝ)=volume.withDensity (fun x => ENNReal.ofReal (1/x^2)):=by
 have h:rho ℝ=1:=by
  simp [rho,zed_pos.ne']
  simpa using rg_int (show 0<(1/2:ℝ) by norm_num)
 rw [Lam_density_eq]
 simp [h]
lemma ae_Lam_impl [Nontrivial E]:ae (Lam:Measure E)=ae volume:=by
 rw [Lam_density_eq]
 apply density_ae (by fun_prop)
 filter_upwards [show ∀ᵐ x:E,x≠0 by simp [ae_iff]] with x hx
 exact div_pos rho_pos (by positivity)
lemma Lam_dilate_impl {c:ℝ} (hc:0<c):
  MeasurePreserving (fun x:E => c•x) Lam (ENNReal.ofReal c•Lam):=by
 refine ⟨by fun_prop, ?_⟩
 rw [Lam_density_eq,density_scale (by fun_prop) hc]
 ext s hs
 rw [Measure.smul_apply,withDensity_apply _ hs,withDensity_apply _ hs,
  smul_eq_mul, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
 congr 1
 ext x
 rw [← ENNReal.ofReal_mul hc.le,norm_smul,Real.norm_eq_abs,
  abs_of_pos (inv_pos.mpr hc),mul_pow,inv_pow]
 congr 1
 rw [inv_pow,pow_succ c]
 field_simp
lemma Lam_finite_impl {s:Set E} (h:sᶜ∈𝓝 0):Lam s < ∞ := by
 cases subsingleton_or_nontrivial E
 · simp [Lam_zero]
 obtain ⟨ε,hε,he⟩:=Metric.mem_nhds_iff.mp h
 refine lt_of_le_of_lt (measure_mono (Set.subset_compl_comm.mp he)) ?_
 have ms:=(measurableSet_ball (x:=(0:E)) (ε:=ε)).compl
 rw [Lam_eq,space_eq,Measure.smul_apply,Measure.map_apply (by fun_prop) ms,
  Measure.prod_apply_symm (ms.preimage (by fun_prop)),smul_eq_mul]
 refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_
 apply lt_of_le_of_lt _ ((gauss_norm (E:=E)).div_const ε).lintegral_lt_top
 apply lintegral_mono
 intro x
 dsimp [posVol]
 rw [Measure.restrict_apply' measurableSet_Ioi]
 apply le_trans (b:=volume (Set.Ioc 0 (‖x‖/ε))) (measure_mono ?_)
 · simp
 rintro r ⟨hr,hr0:0<r⟩
 simp [emit,norm_smul,abs_of_pos hr0] at hr
 refine ⟨hr0,(le_div_iff₀ hε).mpr ?_⟩
 exact (le_inv_mul_iff₀ hr0).mp hr
abbrev shell (a b:ℝ) (e:E):Set E:=
 {q | |⟪e,q⟫| ∈ Set.Ioc a b}
omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
lemma shell_slice {a b:ℝ} (ha:0<a) (hab:a≤b)
  {e q:E} (hq:⟪e,q⟫≠0)
  {f:E → ℝ} (hh : ∀ (c:ℝ) x,0≤c → f (c•x)=c*f x):
  let g:=fun y => (shell a b e).indicator f (emit (y,q))
  Integrable g posVol ∧
   (∫ y,g y ∂posVol)=Real.log (b/a)*f q:=by
 intro g
 have hb:=ha.trans_le hab
 let w := |⟪e,q⟫|
 have hw:0<w:=abs_pos.mpr hq
 let s:=Set.Ico (w/b) (w/a)
 have hp:=div_pos hw hb
 have hs:s⊆Set.Ioi 0:=fun _ hy => hp.trans_le hy.1
 have hg:g =ᵐ[posVol] s.indicator (fun y => y⁻¹*f q):=by
  filter_upwards [posVol_ae] with y hy
  have h:emit (y,q)∈shell a b e ↔ y∈s:=by
   simp [shell,s,emit,w,real_inner_smul_right,abs_mul,abs_of_pos hy,
    div_le_iff₀ hb,lt_div_iff₀ ha,lt_inv_mul_iff₀ hy,inv_mul_le_iff₀ hy,and_comm]
  simp only [g,Set.indicator,h,emit]
  rw [hh _ _ (by positivity)]
 constructor
 · apply Integrable.congr _ hg.symm
   apply Integrable.restrict
   rw [integrable_indicator_iff measurableSet_Ico]
   apply IntegrableOn.mono_set _ Set.Ico_subset_Icc_self
   exact (((continuousOn_id:ContinuousOn id (Set.Icc (w/b) (w/a))).inv₀ (fun _ hy => (hp.trans_le hy.1).ne')).mul_const (f q)
    ).integrableOn_Icc
 rw [integral_congr_ae hg,integral_indicator measurableSet_Ico,posVol,
  Measure.restrict_restrict measurableSet_Ico,Set.inter_eq_self_of_subset_left hs,
  integral_mul_const,integral_Ico_eq_integral_Ioc,
  ← intervalIntegral.integral_of_le (div_le_div_of_nonneg_left hw.le ha hab),
  integral_inv_of_pos hp (div_pos hw ha),
  show w/a/(w/b)=b/a by field_simp]
lemma shell_result {a b:ℝ} (ha:0<a) (hab:a≤b)
  {e:E} (he:e≠0) {f:E → ℝ} (hf:Continuous f)
  (hh : ∀ (c:ℝ) x,0≤c → f (c•x)=c*f x):
  IntegrableOn f (shell a b e) Lam ∧
  (∫ q in shell a b e,f q ∂Lam) =
   Real.log (b/a)*Real.sqrt (2*Real.pi) * ∫ q,f q ∂stdGaussian E:=by
 have:Nontrivial E:=⟨_,_,he⟩
 let g:=(shell a b e).indicator f
 have ms:MeasurableSet (shell a b e):=
  measurableSet_Ioc.preimage (by fun_prop)
 have mg:=hf.measurable.indicator ms
 have hi:Integrable (g∘emit) space:=by
  rw [space_eq,integrable_prod_iff' ((mg.comp (by fun_prop)).aestronglyMeasurable)]
  constructor
  · exact (gauss_ae_ne he).mono fun q hq => (shell_slice ha hab hq hh).1
  refine ((int_hom hf hh).norm.const_mul (Real.log (b/a))).congr ?_
  filter_upwards [gauss_ae_ne he] with q hq
  simpa only [Function.comp_apply,norm_indicator_eq_indicator_norm] using
   (shell_slice ha hab hq (f:=fun x => ‖f x‖) (fun c x hc => by
    rw [hh _ _ hc,norm_mul,Real.norm_eq_abs,abs_of_nonneg hc])).2.symm
 constructor
 · rw [← integrable_indicator_iff ms,Lam_eq]
   exact ((integrable_map_measure mg.aestronglyMeasurable (by fun_prop)).mpr hi
    ).smul_measure ENNReal.ofReal_ne_top
 rw [← integral_indicator ms,Lam_eq,integral_smul_measure,
  integral_map (by fun_prop) mg.aestronglyMeasurable]
 have H:(∫ z,g (emit z) ∂space)=Real.log (b/a) * ∫ q,f q ∂stdGaussian E:=by
  rw [space_eq] at hi ⊢
  rw [integral_prod_symm _ (by exact hi), ← integral_const_mul]
  exact integral_congr_ae ((gauss_ae_ne he).mono fun q hq => (shell_slice ha hab hq hh).2)
 rw [H,ENNReal.toReal_ofReal zed_pos.le,zed_real,smul_eq_mul]
 ring
lemma shell_integrable_impl {a b:ℝ} (ha:0<a) (e:E):
  IntegrableOn (‖·‖) {q | |⟪e,q⟫| ∈ Set.Icc a b} Lam:=by
 by_cases he:e=0
 · simp [he,not_le.mpr ha]
 have hab:=(half_le_self ha.le).trans (le_max_left a b)
 exact (shell_result (half_pos ha) hab he continuous_norm (fun c x hc => by
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hc])).1.mono_set
   (fun _ h => ⟨(half_lt_self ha).trans_le h.1,h.2.trans (le_max_right _ _)⟩)
end CurveBSD.BSD.H.Frequency
end
section
open Filter
namespace CurveBSD.BSD.H.Frequency
open MeasureTheory ProbabilityTheory Filter
open scoped RealInnerProductSpace NNReal ENNReal Topology
variable {E F:Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
 [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
 [NormedAddCommGroup F] [InnerProductSpace ℝ F]
 [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
 {t:ℝ}
namespace CW
open scoped ComplexConjugate
def e (x:ℝ):=Complex.exp ((x:ℂ)*Complex.I)
def k (x:ℝ):=e x-1-(x:ℂ)*Complex.I
lemma e_cont:Continuous e:=by unfold e; fun_prop
@[simp] lemma norm_e (x) : ‖e x‖ = 1:=by simp [e]
@[simp] lemma k_zero:k 0=0:=by simp [k,e]
@[simp] lemma e_zero:e 0=1:=by simp [e]
lemma e_add (x y):e (x+y)=e x*e y:=by simp [e,add_mul,Complex.exp_add]
lemma e_neg (x):e (-x)=conj (e x):=by simp [e, ← Complex.exp_conj]
lemma k_neg (x):k (-x)=conj (k x):=by simp [k,e_neg]
lemma e_deriv (x:ℝ):HasDerivAt e (e x*Complex.I) x:=by
 simpa [e] using! (((hasDerivAt_id' x).ofReal_comp).mul_const Complex.I).cexp
def ker (x b:ℝ):=max (x-b) 0•(-e b)
abbrev vol:Measure ℝ:=volume.restrict (Set.Ioi 0)
@[simp] lemma ker_norm (x b) : ‖ker x b‖ = max (x-b) 0:=by
 simp [ker,abs_of_nonneg (le_max_right (x-b) 0)]
lemma ker_int (x:ℝ):
  (∫ b,ker x b ∂vol)=k (max x 0):=by
 rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (s:=Set.Ioc 0 x)
  measurableSet_Ioi Set.Ioc_subset_Ioi_self]
 swap
 · rintro b ⟨hb,hn⟩
   have:x<b:=not_le.mp fun h => hn ⟨hb,h⟩
   simp [ker,this.le]
 rcases le_total x 0 with hx|hx
 · simp [hx]
 have d (b) (hb:b∈Set.uIcc 0 x):
   HasDerivAt (fun r:ℝ => (1+((x:ℂ)-r)*Complex.I)*e r) (ker x b) b:=by
  rw [Set.uIcc_of_le hx] at hb
  convert! (((((hasDerivAt_id' b).ofReal_comp.const_sub (x:ℂ)).mul_const
   Complex.I).const_add 1).mul (e_deriv b)) using 1
  rw [ker,max_eq_left (by linarith [hb.2]),Complex.real_smul]
  push_cast
  linear_combination -((x:ℂ)-b)*e b*Complex.I_sq
 rw [← intervalIntegral.integral_of_le hx,
  intervalIntegral.integral_eq_sub_of_hasDerivAt d
   (Continuous.intervalIntegrable (by unfold ker e; fun_prop) ..)]
 simp [hx,k]; ring
lemma ker_bound (x:ℝ):
  Integrable (ker x) vol ∧ ‖∫ b, ‖ker x b‖ ∂vol‖ ≤ x^2:=by
 let s:=Set.Ioc 0 |x|
 let f:=s.indicator (fun _ => |x|)
 have h : ∀ᵐ b ∂vol, ‖ker x b‖ ≤ f b:=by
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with b (hb:0<b)
  rw [ker_norm]
  rcases le_or_gt b |x| with h|h
  · rw [show f b = |x| from Set.indicator_of_mem (show b∈s from ⟨hb,h⟩) (fun _ => |x|)]
    exact max_le (by linarith [le_abs_self x]) (abs_nonneg _)
  rw [max_eq_right (by linarith [le_abs_self x])]
  exact Set.indicator_nonneg (fun _ _ => abs_nonneg _) _
 have hi:Integrable f vol:=
  ((integrable_indicator_iff measurableSet_Ioc).mpr
   (integrableOn_const (by simp))).restrict
 refine ⟨hi.mono' (by unfold ker e; fun_prop) h,
  (norm_integral_le_of_norm_le hi (by simpa only [norm_norm] using h)).trans ?_⟩
 unfold f s vol
 rw [integral_indicator measurableSet_Ioc,Measure.restrict_restrict measurableSet_Ioc,
  Set.inter_eq_self_of_subset_left Set.Ioc_subset_Ioi_self]
 simp [Real.volume_real_Ioc, ← pow_two]
variable {μ ν:Measure E}
def Same (μ ν:Measure E) (f:E → ℂ):Prop:=
 Integrable f μ∧Integrable f ν ∧ ∫ x,f x ∂μ = ∫ x,f x ∂ν
section
omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E]
lemma Same.add {f g} (h:Same μ ν f) (k:Same μ ν g):
  Same μ ν (fun x => f x+g x):=
 ⟨h.1.add k.1,h.2.1.add k.2.1,by rw [integral_add h.1 k.1,integral_add h.2.1 k.2.1,h.2.2,k.2.2]⟩
lemma Same.sub {f g} (h:Same μ ν f) (k:Same μ ν g):
  Same μ ν (fun x => f x-g x):=
 ⟨h.1.sub k.1,h.2.1.sub k.2.1,by rw [integral_sub h.1 k.1,integral_sub h.2.1 k.2.1,h.2.2,k.2.2]⟩
lemma Same.conj' {f} (h:Same μ ν f):
  Same μ ν (fun x => conj (f x)):=
 ⟨Complex.conjCLE.toContinuousLinearMap.integrable_comp h.1,
  Complex.conjCLE.toContinuousLinearMap.integrable_comp h.2.1,
  by rw [integral_conj,integral_conj,h.2.2]⟩
end
omit [FiniteDimensional ℝ E] in
lemma same_of_hinge [SFinite μ] [SFinite ν]
  (hm:Integrable (fun x => ‖x‖^2) μ)
  (h : ∀ (a:E) (b:ℝ),0<b →
   Integrable (fun x => max (⟪x,a⟫-b) 0) ν ∧
   ∫ x,max (⟪x,a⟫-b) 0 ∂μ = ∫ x,max (⟪x,a⟫-b) 0 ∂ν)
  (a:E):
  Same μ ν (fun x => k ⟪x,a⟫):=by
 suffices ∀ a,Same μ ν (fun x => k (max ⟪x,a⟫ 0)) by
  convert (this a).add (this (-a)).conj' using 1
  ext1 x
  rw [inner_neg_right]
  rcases le_total 0 ⟪x,a⟫ with hs|hs
  · simp [hs]
  rw [max_eq_right hs,max_eq_left (neg_nonneg.mpr hs),k_neg]
  simp
 intro a
 let f (x:E) (b):=ker ⟪x,a⟫ b
 have hf:Continuous (Function.uncurry f):=by unfold Function.uncurry f ker e; fun_prop
 have hi:Integrable (Function.uncurry f) (μ.prod vol):=by
  rw [integrable_prod_iff hf.aestronglyMeasurable]
  refine ⟨.of_forall fun x => (ker_bound ⟪x,a⟫).1,(hm.mul_const (‖a‖^2)).mono' ?_ ?_⟩
  · exact hf.norm.aestronglyMeasurable.integral_prod_right'
  refine .of_forall fun x => (ker_bound ⟪x,a⟫).2.trans ?_
  rw [← mul_pow]; exact sq_le_sq.mpr ((abs_real_inner_le_norm ..).trans (le_abs_self _))
 have hp : ∀ᵐ b ∂vol,0<b:=ae_restrict_mem measurableSet_Ioi
 have hj:Integrable (Function.uncurry f) (ν.prod vol):=by
  rw [integrable_prod_iff' hf.aestronglyMeasurable]
  constructor
  · filter_upwards [hp] with b hb
    exact (h a b hb).1.smul_const (-e b)
  refine hi.norm.integral_prod_right.congr ?_
  filter_upwards [hp] with b hb
  simpa [Function.uncurry,f] using (h a b hb).2
 simp_rw [← ker_int]
 change Same μ ν (fun x => ∫ b,f x b ∂vol)
 refine ⟨hi.integral_prod_left,hj.integral_prod_left, ?_⟩
 rw [integral_integral_swap hi,integral_integral_swap hj]
 apply integral_congr_ae
 filter_upwards [hp] with b hb
 simp only [f,ker,integral_smul_const,(h a b hb).2]
def d (a x:E):ℝ:=2-2*Real.cos ⟪x,a⟫
omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma d_nonneg (a x:E):0≤d a x:=by unfold d; linarith [Real.cos_le_one ⟪x,a⟫]
omit [FiniteDimensional ℝ E] [BorelSpace E] in
lemma same_diff (h : ∀ a,Same μ ν (fun x => k ⟪x,a⟫)) (a b:E):
  Same μ ν (fun x => d a x•e ⟪x,b⟫):=by
 convert (((h b).add (h b)).sub (h (b+a))).sub (h (b + -a)) using 1
 ext1 x
 rw [inner_add_right,inner_add_right,inner_neg_right]
 unfold d k
 rw [e_add,e_add,Complex.real_smul]
 push_cast
 rw [Complex.cos,neg_mul]
 unfold e
 push_cast
 ring_nf
lemma restrict_d (h : ∀ a,Same μ ν (fun x => k ⟪x,a⟫)) (a:E):
  μ.restrict {x | 0<d a x}=ν.restrict {x | 0<d a x}:=by
 let f (x):=ENNReal.ofReal (d a x)
 have hf:Measurable f:=by unfold f d; fun_prop
 have fin (ρ:Measure E) (hi:Integrable (fun x => d a x•e ⟪x,0⟫) ρ):
   IsFiniteMeasure (ρ.withDensity f):=by
  constructor
  rw [withDensity_apply _ MeasurableSet.univ,setLIntegral_univ]
  simpa only [hasFiniteIntegral_iff_norm,norm_smul,norm_e,mul_one,Real.norm_eq_abs,
   abs_of_nonneg (d_nonneg a _)] using hi.2
 have:=fin μ (same_diff h a 0).1
 have:=fin ν (same_diff h a 0).2.1
 have eq:μ.withDensity f=ν.withDensity f:=by
  apply Measure.ext_of_charFun
  ext1 b
  simp_rw [charFun,integral_withDensity_eq_integral_toReal_smul hf
   (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp_rw [f,ENNReal.toReal_ofReal (d_nonneg ..)]
  exact (same_diff h a b).2.2
 have hs:MeasurableSet {x | 0<d a x}:=
  measurableSet_lt measurable_const (by unfold d; fun_prop)
 have he:({x | 0<d a x}:Set E).indicator 1=f*f⁻¹:=by
  ext1 x
  rw [Pi.mul_apply,Pi.inv_apply]
  by_cases hx:0<d a x
  · rw [ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr hx).ne' ENNReal.ofReal_ne_top]
    simp [hx]
  simp [hx,f,ENNReal.ofReal_of_nonpos (not_lt.mp hx)]
 simp_rw [← withDensity_indicator_one hs,he,withDensity_mul _ hf hf.inv,eq]
open TopologicalSpace in
lemma restrict_ne_zero (h : ∀ a,Same μ ν (fun x => k ⟪x,a⟫)):
  μ.restrict {0}ᶜ=ν.restrict {0}ᶜ:=by
 have hu:{(0:E)}ᶜ = ⋃ n:ℕ,{x | 0<d (denseSeq E n) x}:=by
  ext x
  simp only [Set.mem_compl_iff,Set.mem_singleton_iff,Set.mem_iUnion,Set.mem_ofPred_eq]
  constructor
  · intro hx
    have ho:IsOpen {a | 0<d a x}:=isOpen_lt continuous_const (by unfold d; fun_prop)
    refine (denseRange_denseSeq E).exists_mem_open ho ⟨(Real.pi / ‖x‖^2)•x, ?_⟩
    have : ‖x‖^2≠0:=by positivity
    simp [d,real_inner_smul_right,div_mul_cancel₀ _ this]
  · rintro ⟨_,hx⟩ rfl
    simp [d] at hx
 rw [hu,Measure.restrict_iUnion_congr]
 exact fun n => restrict_d h _
end CurveBSD.BSD.H.Frequency.CW
end
section
open Filter
namespace CurveBSD
open Filter Topology
namespace BSD.H
open scoped RealInnerProductSpace
def IsRoof (g:Plane → ℝ):Prop:=
 ∃ s:Set (Pair Base),s.Finite ∧
  (∀ q p,p∈s → g q≤p.eval q.fst)∧(∀ q, ∃ p∈s,g q=p.eval q.fst)
def IsProfile (f:Plane → ℝ):Prop:=
 (∃ g:Plane → ℝ,IsRoof g∧g 0<0 ∧ ∀ q,f q=max 0 (g q)) ∧
  ∃ C, ∀ q,f q≤C
namespace IsRoof
variable {f g:Plane → ℝ}
lemma congr (hf:IsRoof f) (e : ∀ q,f q=g q):IsRoof g:=(funext e) ▸ hf
lemma pair (p:Pair Base):IsRoof (fun q ↦ p.eval q.fst):=
 ⟨{p},Set.finite_singleton p,by simp,by simp⟩
lemma const (b:ℝ):IsRoof (fun _ ↦ b):=
 (pair (0,b)).congr fun _ ↦ by simp [Pair.eval]
lemma inner (x:Base):IsRoof (fun q ↦ ⟪x,q.fst⟫):=
 (pair (x,0)).congr fun _ ↦ by simp [Pair.eval]
lemma slope (e:Axis) (a:ℝ):IsRoof (fun q ↦ a*horizontal e q):=
 (inner (a•(e:Base))).congr fun _ ↦ by rw [real_inner_smul_left,horizontal_fst]
lemma axis (e:Axis):IsRoof (horizontal e):=
 (slope e 1).congr fun _ ↦ one_mul _
lemma min (hf:IsRoof f) (hg:IsRoof g):IsRoof (fun q ↦ min (f q) (g q)):=by
 rcases hf with ⟨s,hs,lo,has⟩
 rcases hg with ⟨t,ht,lo',has'⟩
 refine ⟨s∪t,hs.union ht,fun q p hp ↦ hp.elim (fun h ↦ min_le_of_left_le (lo q p h))
  (fun h ↦ min_le_of_right_le (lo' q p h)),fun q ↦ ?_⟩
 rcases le_total (f q) (g q) with h | h
 · obtain ⟨p,hp,e⟩:=has q
   exact ⟨p,.inl hp,(min_eq_left h).trans e⟩
 · obtain ⟨p,hp,e⟩:=has' q
   exact ⟨p,.inr hp,(min_eq_right h).trans e⟩
lemma add (hf:IsRoof f) (hg:IsRoof g):IsRoof (fun q ↦ f q+g q):=by
 rcases hf with ⟨s,hs,lo,has⟩
 rcases hg with ⟨t,ht,lo',has'⟩
 refine ⟨(fun p ↦ p.1+p.2) '' (s ×ˢ t),(hs.prod ht).image _, ?_,fun q ↦ ?_⟩
 · rintro q _ ⟨⟨a,b⟩,⟨ha,hb⟩,rfl⟩
   simpa using add_le_add (lo q a ha) (lo' q b hb)
 · obtain ⟨a,ha,e⟩:=has q
   obtain ⟨b,hb,e'⟩:=has' q
   exact ⟨a+b,⟨(a,b),⟨ha,hb⟩,rfl⟩,by simp [e,e']⟩
lemma sub_const (hf:IsRoof f) (c:ℝ):IsRoof (fun q ↦ f q-c):=
 hf.add (const (-c))
lemma mul (hf:IsRoof f) {a:ℝ} (ha:0≤a):IsRoof (fun q ↦ a*f q):=by
 rcases hf with ⟨s,hs,lo,has⟩
 refine ⟨(a • ·) '' s,hs.image _, ?_,fun q ↦ ?_⟩
 · rintro q _ ⟨x,hx,rfl⟩
   simpa using mul_le_mul_of_nonneg_left (lo q x hx) ha
 · obtain ⟨x,hx,e⟩:=has q
   exact ⟨_,⟨x,hx,rfl⟩,by simp [e]⟩
lemma continuous (hf:IsRoof f):Continuous f:=by
 rcases hf with ⟨s,hs,lo,has⟩
 have hn:hs.toFinset.Nonempty:=by
  obtain ⟨p,hp,_⟩:=has 0
  exact ⟨p,by simpa⟩
 refine (Continuous.finset_inf'_apply (f:=fun p q ↦ p.eval (WithLp.fst q)) hn
  (fun p _ ↦ p.continuous_eval.comp (by fun_prop))).congr (fun q ↦ le_antisymm ?_ ?_)
 · obtain ⟨p,hp,h⟩:=has q
   exact (Finset.inf'_le _ (hs.mem_toFinset.mpr hp)).trans h.ge
 · exact Finset.le_inf' _ _ (fun p hp ↦ lo q p (hs.mem_toFinset.mp hp))
lemma rotate (hf:IsRoof f) (R:Base ≃ₗᵢ[ℝ] Base):
  IsRoof (fun q ↦ f (Span.map R.symm.toLinearIsometry q)):=by
 rcases hf with ⟨s,hs,lo,has⟩
 refine ⟨(Pair.mapX R) '' s,hs.image _, ?_,fun q ↦ ?_⟩
 · rintro q _ ⟨p,hp,rfl⟩
   simpa [Pair.eval,R.inner_map_eq_flip]
    using lo (Span.map R.symm.toLinearIsometry q) p hp
 · obtain ⟨p,hp,e⟩:=has (Span.map R.symm.toLinearIsometry q)
   exact ⟨_,⟨p,hp,rfl⟩,by simp [Pair.eval,R.inner_map_eq_flip,e]⟩
end IsRoof
namespace IsProfile
variable {f g:Plane → ℝ}
lemma congr (hf:IsProfile f) (e : ∀ q,f q=g q):IsProfile g:=(funext e) ▸ hf
lemma of_roof (hf:IsRoof f) (h:f 0<0) (c:ℝ) (hc : ∀ q,f q≤c):
  IsProfile (fun q ↦ max 0 (f q)):=
 ⟨⟨_,hf,h,fun _ ↦ rfl⟩,max 0 c,fun q ↦ max_le_max_left _ (hc q)⟩
lemma zero:IsProfile (fun _ ↦ 0):=
 (of_roof (.const (-1)) (by norm_num) (-1) fun _ ↦ le_rfl).congr (fun _ ↦ by norm_num)
lemma nonneg (hf:IsProfile f) (q):0≤f q:=by
 obtain ⟨_,_,_,e⟩:=hf.1
 rw [e]; exact le_max_left ..
lemma continuous (hf:IsProfile f):Continuous f:=by
 obtain ⟨_,hr,_,e⟩:=hf.1
 rw [funext e]
 exact continuous_const.max hr.continuous
lemma away (hf:IsProfile f) : ∀ᶠ q in 𝓝 0,f q=0:=by
 obtain ⟨_,hr,h,e⟩:=hf.1
 filter_upwards [hr.continuous.continuousAt.eventually (gt_mem_nhds h)] with q hq
 exact (e q).trans (max_eq_left hq.le)
lemma bounded (hf:IsProfile f) : ∃ C, ∀ q,f q≤C:=hf.2
lemma rotate (hf:IsProfile f) (R:Base ≃ₗᵢ[ℝ] Base):
  IsProfile (fun q ↦ f (Span.map R.symm.toLinearIsometry q)):=by
 obtain ⟨⟨g,hg,h,e⟩,C,hC⟩:=hf
 exact ⟨⟨_,hg.rotate R,by simpa,fun _ ↦ e _⟩,C,fun _ ↦ hC _⟩
lemma mul (hf:IsProfile f) {a:ℝ} (ha:0≤a):IsProfile (fun q ↦ a*f q):=by
 obtain ⟨⟨g,hg,h,e⟩,C,hC⟩:=hf
 rcases ha.eq_or_lt with rfl | ha'
 · simpa using zero
 refine ⟨⟨_,hg.mul ha,mul_neg_of_pos_of_neg ha' h,fun q ↦ ?_⟩,a*C,
  fun q ↦ mul_le_mul_of_nonneg_left (hC q) ha⟩
 simpa [e] using mul_max_of_nonneg (0:ℝ) (g q) ha
end IsProfile
end BSD.H
end CurveBSD
end
end
section
section
noncomputable section
namespace CurveBSD.BSD.H.Packet
abbrev Frame:=Base ≃ₗᵢ[ℝ] Base
def Frame.operator:Frame ≃* unitary (Base →L[ℝ] Base):=
 Unitary.linearIsometryEquiv.symm
scoped instance:TopologicalSpace Frame := .induced Frame.operator inferInstance
open CurveBSD.BSD.H.Packet.Frame (operator)
open Topology
private lemma inducing:IsInducing operator:=⟨rfl⟩
scoped instance:SecondCountableTopology Frame:=inducing.secondCountableTopology
scoped instance:T2Space Frame:=
 (show IsEmbedding operator from ⟨inducing,operator.injective⟩).t2Space
private local instance:ContinuousStar (Base →L[ℝ] Base):=
 ⟨ContinuousLinearMap.adjoint.continuous⟩
scoped instance:IsTopologicalGroup Frame where
 continuous_mul:=by
  apply inducing.continuous_iff.2
  simp only [Function.comp_def,map_mul]
  exact (inducing.continuous.comp continuous_fst).mul (inducing.continuous.comp continuous_snd)
 continuous_inv:=by
  apply inducing.continuous_iff.2
  simp only [Function.comp_def,map_inv]
  exact inducing.continuous.inv
scoped instance:CompactSpace Frame:=by
 constructor
 rw [inducing.isCompact_iff,Set.image_univ,operator.surjective.range_eq]
 rw [isCompact_univ_iff]
 apply isCompact_iff_compactSpace.1
 refine (isCompact_sphere 0 1).of_isClosed_subset isClosed_unitary ?_
 intro x hx
 rw [Metric.mem_sphere,dist_zero_right]
 exact CStarRing.norm_coe_unitary ⟨x,hx⟩
scoped instance:MeasurableSpace Frame:=borel Frame
scoped instance:BorelSpace Frame:=⟨rfl⟩
scoped instance:ContinuousEval Frame Base Base where
 continuous_eval:=by
  have:Continuous (fun p:Frame×Base ↦ (operator p.1).val):=
   continuous_subtype_val.comp (inducing.continuous.comp continuous_fst)
  exact this.clm_apply continuous_snd
open MeasureTheory
def haar:Measure Frame:=
 (Measure.haarMeasure ⟨⟨Set.univ,isCompact_univ⟩,by simp⟩).inv
instance:IsProbabilityMeasure haar where
 measure_univ:=by
  rw [haar,Measure.inv_apply]
  exact Measure.haarMeasure_self
instance:haar.IsMulRightInvariant:=by unfold haar; infer_instance
def Frame.turn (u:Frame) (e:Axis):Axis:=
 ⟨u e.val,(u.norm_map _).trans e.prop⟩
@[simp] lemma Frame.turn_val (u:Frame) (e:Axis):(u.turn e).val=u e.val:=rfl
@[simp] lemma Frame.turn_mul (u v:Frame) (e:Axis):
  (u*v).turn e=u.turn (v.turn e):=rfl
lemma Frame.continuous_turn (e:Axis):Continuous (fun u:Frame => u.turn e):=
 (continuous_id.eval continuous_const).subtype_mk _
end CurveBSD.BSD.H.Packet
end
end
end
noncomputable section
namespace CurveBSD.BSD.Flat
def Crosses (ι κ:Type*) (p q:ℕ):Prop:=by
 classical
 exact ∃ (a b:ι → κ → Fin p → ℤ) (c d:ι → κ → Fin q → ℤ),
  ∀ i i' j j',
   (if i=i'∧j=j' then 1 else 0) =
    (∑ k,a i j k*b i' j' k)+(∑ k,c i j' k*d i' j k)
lemma Crosses.embedding {ι ι' κ κ':Type*} {p q:ℕ} (h:Crosses ι κ p q)
  (f:ι' ↪ ι) (g:κ' ↪ κ):Crosses ι' κ' p q:=by
 classical
 obtain ⟨a,b,c,d,h⟩:=h
 exact ⟨(fun i j => a (f i) (g j)),(fun i j => b (f i) (g j)),
  (fun i j => c (f i) (g j)),(fun i j => d (f i) (g j)),fun i i' j j' => by
   simpa using h (f i) (f i') (g j) (g j')⟩
end CurveBSD.BSD.Flat
end
namespace CurveBSD
instance BSD.Common.primesFact (p:Nat.Primes):Fact (p:ℕ).Prime:=⟨p.2⟩
end CurveBSD
