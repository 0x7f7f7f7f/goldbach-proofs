import Conjectures.Goldbach.Bsd386Dispersion.Volume000
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
import Mathlib.RingTheory.Finiteness.Subalgebra
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.CategoryTheory.Preadditive.FreydCategory.RightFreyd
import Mathlib.CategoryTheory.Preadditive.Projective.Basic
import Mathlib.CategoryTheory.Abelian.Basic
import Mathlib.CategoryTheory.Limits.Comma
import Mathlib.CategoryTheory.Preadditive.LeftExact
import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
import Mathlib.CategoryTheory.Abelian.Refinements
import Mathlib.Algebra.Module.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Order.Module.Basic
import Mathlib.Algebra.Order.Monoid.Unbundled.WithTop
import Mathlib.Basic.NNReal.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.Field.Rat
import Mathlib.CategoryTheory.Linear.Basic
import Mathlib.CategoryTheory.Center.Linear
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.CategoryTheory.Abelian.SerreClass.Localization
import Mathlib.RingTheory.PicardGroup
import Mathlib.Algebra.Module.FinitePresentation
import Mathlib.RingTheory.LocalProperties.Exactness
import Mathlib.FieldTheory.PurelyInseparable.Exponent
import Mathlib.RingTheory.DedekindDomain.IntegralClosure
import Mathlib.RingTheory.NoetherNormalization
import Mathlib.RingTheory.Valuation.ValuationSubring
import Mathlib.RingTheory.Valuation.LocalSubring
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.Topology.MetricSpace.Isometry
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Topology.Order.Lattice
import Mathlib.Tactic.Positivity
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Basic
/- Adapted openai/math@0364b3e06d1c3b91010358658966a9ae79491f15 BSD, Apache-2.0.
Revised proofs, terms, names and dependencies. Source and licence in Bsd386Dispersion.
-/
noncomputable section
namespace CurveBSD.BSD.Common.Intersection
structure LinSys (K F:Type) [Field K] [Field F] [Algebra K F] where
 space:Submodule K F
 fg:space.FG
 ne:space≠⊥
lemma LinSys.ext {K F:Type} [Field K] [Field F] [Algebra K F] {a₁ a₂:LinSys K F}
  (h1:a₁.space=a₂.space):a₁=a₂:=by
 cases a₁
 cases a₂
 simp only [LinSys.mk.injEq]
 exact h1
namespace LinSys
variable {K F:Type} [Field K] [Field F] [Algebra K F]
lemma space_injective:Function.Injective (space:LinSys K F → _):=
 fun _ _ => LinSys.ext
variable (V W:LinSys K F)
instance:Module.Finite K V.space:=Module.Finite.iff_fg.mpr V.fg
lemma exists_ne : ∃ x∈V.space,x≠0:=
 Submodule.exists_mem_ne_zero_of_ne_bot V.ne
instance:One (LinSys K F):=
 ⟨⟨1,(by rw [Submodule.one_eq_span]; exact Submodule.fg_span (Set.finite_singleton _)),one_ne_zero⟩⟩
instance:Mul (LinSys K F):=
 ⟨fun V W => ⟨V.space*W.space,V.fg.mul W.fg,mul_ne_zero V.ne W.ne⟩⟩
instance:Pow (LinSys K F) ℕ:=
 ⟨fun V n => ⟨V.space^n,V.fg.pow n,pow_ne_zero _ V.ne⟩⟩
@[simp] lemma space_one:(1:LinSys K F).space=1:=rfl
@[simp] lemma space_mul:(V*W).space=V.space*W.space:=rfl
@[simp] lemma space_pow (n:ℕ):(V^n).space=V.space^n:=rfl
instance:CommMonoid (LinSys K F):=
 Function.Injective.commMonoid space space_injective space_one space_mul space_pow
@[simp]
lemma space_prod {ι:Type*} (s:Finset ι) (f:ι → LinSys K F):
  (∏ i∈s,f i).space = ∏ i∈s,(f i).space:=
 map_prod (⟨⟨space,space_one⟩,space_mul⟩:LinSys K F →* _) f s
instance:PartialOrder (LinSys K F):=
 PartialOrder.lift space space_injective
lemma le_def:V≤W ↔ V.space≤W.space:=Iff.rfl
instance:IsOrderedMonoid (LinSys K F) where
 mul_le_mul_left X Y h Z:=by
  rw [le_def] at *
  rw [space_mul,space_mul]
  exact Submodule.mul_le.mpr fun x hx y hy => Submodule.mul_mem_mul (h hx) hy
instance:Max (LinSys K F):=
 ⟨fun X Y => ⟨X.space⊔Y.space,X.fg.sup Y.fg,ne_bot_of_le_ne_bot X.ne le_sup_left⟩⟩
instance:SemilatticeSup (LinSys K F):=
 Function.Injective.semilatticeSup space space_injective .rfl .rfl fun _ _ => rfl
@[simp] lemma space_sup:(V⊔W).space=V.space⊔W.space:=rfl
def dim:ℕ:=Module.finrank K V.space
lemma dim_mono:Monotone (dim:LinSys K F → ℕ):=
 fun _ _ h => Submodule.finrank_mono ((le_def ..).mp h)
def line (K:Type) [Field K] [Algebra K F]:Fˣ →* LinSys K F where
 toFun a:=⟨K ∙ (a:F),Submodule.fg_span (Set.finite_singleton _),
  mt Submodule.span_singleton_eq_bot.mp a.ne_zero⟩
 map_one':=space_injective Submodule.one_eq_span.symm
 map_mul' a b:=by
  apply space_injective
  simpa using (Submodule.span_mul_span K {(a:F)} {(b:F)}).symm
@[simp]
lemma space_line (a:Fˣ):(line K a).space=K ∙ (a:F):=rfl
lemma mem_line_mul (a:Fˣ) (x:F):
  x∈(line K a*V).space ↔ ∃ y∈V.space,(a:F)*y=x:=by
 rw [space_mul,space_line,Submodule.span_singleton_mul,Submodule.pointwise_smul_def]
 exact Iff.rfl
lemma line_mul_le (a:Fˣ):
  line K a*V≤W ↔ ∀ y∈V.space,(a:F)*y∈W.space:=by
 rw [le_def]
 simp_rw [SetLike.le_def,mem_line_mul]
 simp only [forall_exists_index,and_imp]
 exact ⟨fun h _ hy => h _ hy rfl,by rintro h _ y hy rfl; exact h _ hy⟩
@[simp]
lemma dim_line_mul (a:Fˣ):(line K a*V).dim=V.dim:=by
 have h (a:Fˣ) (X:LinSys K F):(line K a*X).dim≤X.dim:=by
  unfold dim
  rw [space_mul,space_line,Submodule.span_singleton_mul,Submodule.pointwise_smul_def]
  exact Submodule.finrank_map_le _ _
 refine le_antisymm (h ..) ?_
 simpa [← mul_assoc, ← map_mul] using h a⁻¹ (line K a*V)
def ratios:Set F:=
 {x | ∃ a∈V.space,a≠0∧a*x∈V.space}
def Full:Prop:=IntermediateField.adjoin K V.ratios=⊤
variable {V W}
lemma Full.of_ratios (hV:V.Full) (h:V.ratios⊆W.ratios):W.Full:=
 top_unique (le_trans (le_of_eq hV.symm) <| IntermediateField.adjoin.mono K _ _ h)
lemma Full.mono (hV:V.Full) (h:V≤W):W.Full:=by
 rw [le_def] at h
 apply hV.of_ratios
 rintro x ⟨a,ha,hn,hx⟩
 exact ⟨a,h ha,hn,h hx⟩
lemma Full.mul_right (hV:V.Full) (W:LinSys K F):(V*W).Full:=by
 apply hV.of_ratios
 obtain ⟨b,hb,hb'⟩:=W.exists_ne
 rintro x ⟨a,ha,hn,hx⟩
 refine ⟨a*b,Submodule.mul_mem_mul ha hb,mul_ne_zero hn hb', ?_⟩
 rw [mul_right_comm]
 exact Submodule.mul_mem_mul hx hb
lemma Full.mul_left (hV:V.Full) (W:LinSys K F):(W*V).Full:=
 mul_comm V W ▸ hV.mul_right W
lemma Full.of_dvd (hV:V.Full) (h:V∣W):W.Full:=by
 obtain ⟨_,rfl⟩:=h
 exact hV.mul_right _
lemma Full.pow (hV:V.Full) (n:ℕ) (hn:n≠0):(V^n).Full:=
 hV.of_dvd (dvd_pow_self _ hn)
variable (K F) in
lemma exists_full [Algebra.EssFiniteType K F] : ∃ V:LinSys K F,V.Full:=by
 obtain ⟨s,hs⟩:=IntermediateField.fg_top_iff.mpr ‹Algebra.EssFiniteType K F›
 let t:=insert (1:F) (s:Set F)
 have one:(1:F)∈Submodule.span K t:=Submodule.subset_span (Set.mem_insert ..)
 let A:LinSys K F:=⟨Submodule.span K t,
  Submodule.fg_span (s.finite_toSet.insert _),
  fun h => by simp [h] at one⟩
 refine ⟨A,top_unique ?_⟩
 rw [← hs]
 apply IntermediateField.adjoin.mono
 intro x hx
 refine ⟨1,one,one_ne_zero,?_⟩
 rw [one_mul]
 exact Submodule.subset_span (Set.mem_insert_of_mem _ hx)
lemma Full.exists_den (hV:V.Full) (x:F) : ∃ n:ℕ,x∈(V^n).ratios:=by
 have h:x∈IntermediateField.adjoin K V.ratios:=hV.symm ▸ trivial
 induction h using IntermediateField.adjoin_induction with
 | mem x hx => exact ⟨1,by simpa⟩
 | algebraMap r =>
   use 0
   rw [pow_zero]
   exact ⟨1,Submodule.one_le.mp le_rfl,one_ne_zero,Submodule.mem_one.mpr ⟨r,by simp⟩⟩
 | add x y _ _ hx hy =>
   obtain ⟨m,a,ha,na,xa⟩:=hx
   obtain ⟨n,b,hb,nb,yb⟩:=hy
   use m+n
   rw [pow_add]
   refine ⟨a*b,Submodule.mul_mem_mul ha hb,mul_ne_zero na nb, ?_⟩
   rw [mul_add,mul_right_comm a b x,mul_assoc a b y]
   exact add_mem (Submodule.mul_mem_mul xa hb) (Submodule.mul_mem_mul ha yb)
 | inv x _ hx =>
   by_cases hx0:x=0
   · simpa [hx0] using hx
   obtain ⟨m,a,ha,na,xa⟩:=hx
   exact ⟨m,a*x,xa,mul_ne_zero na hx0,by rwa [mul_inv_cancel_right₀ hx0]⟩
 | mul x y _ _ hx hy =>
   obtain ⟨m,a,ha,na,xa⟩:=hx
   obtain ⟨n,b,hb,nb,yb⟩:=hy
   use m+n
   rw [pow_add]
   refine ⟨a*b,Submodule.mul_mem_mul ha hb,mul_ne_zero na nb, ?_⟩
   rw [mul_mul_mul_comm]
   exact Submodule.mul_mem_mul xa yb
lemma Full.exists_den_many (hV:V.Full) (s:Finset F):
  ∃ n:ℕ, ∃ a∈(V^n).space,a≠0 ∧ ∀ x∈s,a*x∈(V^n).space:=by
 classical
 induction s using Finset.induction with
 | empty =>
   obtain ⟨a,ha,na⟩:=(V^(0:ℕ)).exists_ne
   exact ⟨0,a,ha,na,by simp⟩
 | @insert x s _ hs =>
   obtain ⟨m,a,ha,na,sa⟩:=hs
   obtain ⟨n,b,hb,nb,xb⟩:=hV.exists_den x
   use m+n
   rw [pow_add]
   refine ⟨a*b,Submodule.mul_mem_mul ha hb,mul_ne_zero na nb, ?_⟩
   intro y hy
   rcases Finset.mem_insert.mp hy with rfl|hy
   · rw [mul_assoc]
     exact Submodule.mul_mem_mul ha xb
   rw [mul_right_comm]
   exact Submodule.mul_mem_mul (sa _ hy) hb
lemma Full.cofinal (hV:V.Full) (W:LinSys K F):
  ∃ n:ℕ, ∃ a:Fˣ,line K a*W≤V^n:=by
 obtain ⟨s,hs⟩:=W.fg
 obtain ⟨n,a,-,na,h⟩:=hV.exists_den_many s
 refine ⟨n,Units.mk0 a na,(line_mul_le ..).mpr ?_⟩
 change W.space≤Submodule.comap (LinearMap.mulLeft K a) (V^n).space
 rw [← hs]
 exact Submodule.span_le.mpr fun x hx => h x hx
end LinSys
end CurveBSD.BSD.Common.Intersection
section
open CategoryTheory
namespace CurveBSD
open CategoryTheory Limits Preadditive RightFreyd
universe u v u' v'
namespace BSD.SharedCat
abbrev FP (E:Type u) [Category.{v} E] [Preadditive E]:=RightFreyd E
namespace FP
variable {E:Type u} [Category.{v} E] [Preadditive E] [HasFiniteBiproducts E]
def y (E:Type u) [Category.{v} E] [Preadditive E] [HasFiniteBiproducts E]:
  E ⥤ FP E:=
 functor E
instance:(y E).Additive:=inferInstanceAs (functor E).Additive
instance:(y E).Full:=inferInstanceAs (functor E).Full
instance:(y E).Faithful:=inferInstanceAs (functor E).Faithful
omit [HasFiniteBiproducts E] in
abbrev arr (X:FP E):Arrow E:=X.as
instance instBiprod:HasFiniteBiproducts (FP E):=by
 constructor
 intro J
 have:HasFiniteProducts (Arrow E):=⟨fun _ => inferInstance⟩
 have:HasFiniteBiproducts (Arrow E) := .of_hasFiniteProducts
 constructor
 intro F
 exact inferInstanceAs (HasBiproduct ((quotient E).obj∘(arr∘F)))
noncomputable local instance projection1678L64p1:BsdAux.TypeOf (@HasBinaryBiproducts.of_hasBinaryProducts) := @HasBinaryBiproducts.of_hasBinaryProducts
instance instColimits:HasFiniteColimits (FP E):=
 have:HasCoequalizers (FP E):=hasCoequalizers_of_hasCokernels
 hasFiniteColimits_of_hasCoequalizers_and_finite_coproducts
abbrev gen (X:FP E):=X.arr.right
abbrev rel (X:FP E):=X.arr.left
abbrev d (X:FP E):X.rel ⟶ X.gen:=X.arr.hom
variable {X Y Z:FP E} {P Q:E}
section
abbrev pArrow (X:FP E) (f:P ⟶ X.gen):(rightFunctor E).obj P ⟶ X.arr:=
 Arrow.homMk 0 f (by exact (CategoryTheory.Limits.HasZeroMorphisms.zero_comp _ X.arr.hom).trans (CategoryTheory.Limits.HasZeroMorphisms.zero_comp _ f).symm)
def π (X:FP E):(y E).obj X.gen ⟶ X:=
 (quotient E).map (pArrow X (𝟙 X.gen))
instance (X:FP E):Epi (π X):=
 have:IsIso (pArrow X (𝟙 X.gen)).right:=inferInstanceAs (IsIso (𝟙 X.gen))
 epi_of_isIso_right (pArrow X (𝟙 X.gen))
lemma map_π (f:(rightFunctor E).obj P ⟶ X.arr):
  (y E).map f.right ≫ π X=(quotient E).map f:=by
 refine ((quotient E).map_comp ((rightFunctor E).map f.right) (pArrow X (𝟙 _))).symm.trans ?_
 apply eq_of_rightHomotopy
 refine ⟨0, ?_⟩
 rw [Arrow.comp_right]
 change f.right ≫ 𝟙 _-f.right=_
 rw [Category.comp_id,sub_self,zero_comp] <;> rfl
lemma surj_π (f:(y E).obj P ⟶ X):
  ∃ a,(y E).map a ≫ π X=f:=by
 obtain ⟨f,rfl⟩:=(quotient E).map_surjective f
 exact ⟨_,map_π f⟩
lemma map_π_zero (a:P ⟶ X.gen):
  (y E).map a ≫ π X=0 ↔ ∃ b,b ≫ X.d=a:=by
 have h:(y E).map a ≫ π X=(quotient E).map (pArrow X a):=map_π (pArrow X a)
 rw [h]
 refine (quotient_map_eq_zero_iff (pArrow X a)).trans ?_
 constructor
 · rintro ⟨⟨b,hb⟩⟩
   exact ⟨b,hb.symm.trans (sub_zero a)⟩
 · rintro ⟨b,hb⟩
   exact ⟨⟨b,(sub_zero a).trans hb.symm⟩⟩
lemma π_quot (f:X.arr ⟶ Y.arr):
  π X ≫ (quotient E).map f=(y E).map f.right ≫ π Y:=by
 refine ((quotient E).map_comp (pArrow X (𝟙 X.gen)) f).symm.trans ?_
 refine (map_π (X:=Y) (pArrow X (𝟙 X.gen) ≫ f)).symm.trans ?_
 exact congrArg (fun b:X.gen ⟶ Y.gen => (y E).map b ≫ π Y) (Category.id_comp f.right)
lemma π_quot_assoc (f:X.arr ⟶ Y.arr)
  {BXZ} (BXw:_ ⟶ BXZ):
  π X ≫ (quotient E).map f ≫ BXw=(y E).map f.right ≫ π Y ≫ BXw:=by
 apply BX.Follow.two
 apply π_quot <;> assumption
@[simp] lemma d_π (X:FP E):(y E).map X.d ≫ π X=0:=
 (map_π_zero _).2 ⟨𝟙 _,Category.id_comp _⟩
@[simp] lemma d_π_assoc (X:FP E)
  {BXZ} (BXw:_ ⟶ BXZ):
  (y E).map X.d ≫ π X ≫ BXw=0 ≫ BXw:=by
 apply BX.Follow.one
 apply d_π <;> assumption
lemma desc_π (X:FP E) {Y:FP E} (g:(y E).obj X.gen ⟶ Y) (h:(y E).map X.d ≫ g=0):
  ∃ f,π X ≫ f=g:=by
 obtain ⟨a,rfl⟩:=surj_π g
 rw [← Functor.map_comp_assoc,map_π_zero] at h
 obtain ⟨b,h⟩:=h
 exact ⟨_,π_quot (X:=X) (Y:=Y) (Arrow.homMk b a h)⟩
end
def presentation (X:FP E):
  IsColimit (CokernelCofork.ofπ (π X) (d_π X)):=
 CokernelCofork.IsColimit.ofπ' _ _ fun g h => ⟨_,(X.desc_π g h).choose_spec⟩
private lemma nonempty_isLimit {J:Type u'} [Category.{v'} J]
  {F:J ⥤ FP E} (c:Cone F)
  (exist : ∀ (P:E) (s:(j:J) → ((y E).obj P ⟶ F.obj j)),
   (∀ ⦃i j⦄ (f:i ⟶ j),s i ≫ F.map f=s j) →
   ∃ m, ∀ j,m ≫ c.π.app j=s j)
  (uniq : ∀ (P:E) (f g:(y E).obj P ⟶ c.pt),
   (∀ j,f ≫ c.π.app j=g ≫ c.π.app j) → f=g):
  Nonempty (IsLimit c):=by
 have (s:Cone F) : ∃ m, ∀ j,m ≫ c.π.app j=s.π.app j:=by
  obtain ⟨m,hm⟩:=exist _ (fun j ↦ π s.pt ≫ s.π.app j) (by intros; simp)
  obtain ⟨f,hf⟩:=s.pt.desc_π m (by apply uniq; intro j; simp [hm])
  exact ⟨f,fun j ↦ by rw [← cancel_epi (π s.pt), ← Category.assoc,hf,hm]⟩
 choose m hm using this
 refine ⟨⟨m,hm,fun s f hf ↦ ?_⟩⟩
 rw [← cancel_epi (π s.pt)]
 apply uniq
 intro j
 simp [hm,hf]
instance:PreservesLimitsOfSize.{v',u'} (y E) where
 preservesLimitsOfShape {J _}:=⟨fun {F} ↦ ⟨fun {c} hc ↦ by
  apply nonempty_isLimit
  · intro P s hs
    change ∀ ⦃i j⦄ (f:i ⟶ j),s i ≫ (y E).map (F.map f)=s j at hs
    let t:Cone F:=⟨P,fun j => (y E).preimage (s j),fun i j f => by
     erw [Functor.const_obj_map,Category.id_comp]
     apply (y E).map_injective
     simp [hs]⟩
    refine ⟨(y E).map (hc.lift t),fun j ↦ ?_⟩
    rw [Functor.mapCone_π_app, ← Functor.map_comp,hc.fac]
    exact Functor.map_preimage _ _
  · intro P f g h
    obtain ⟨f,rfl⟩:=(y E).map_surjective f
    obtain ⟨g,rfl⟩:=(y E).map_surjective g
    refine (y E).congr_map (hc.hom_ext fun j ↦ (y E).map_injective ?_)
    simpa using h j ⟩⟩
def isKernel (i:X ⟶ Y) (f:Y ⟶ Z) (h:i ≫ f=0) [Mono i]
  (exist : ∀ (P:E) (k:(y E).obj P ⟶ Y),k ≫ f=0 → ∃ m,m ≫ i=k):
  IsLimit (KernelFork.ofι i h):=by
 refine KernelFork.IsLimit.ofι' _ _ fun {A} k hk => Nonempty.some ?_
 obtain ⟨m,hm⟩:=exist _ (π A ≫ k) (by simp [hk])
 obtain ⟨l,hl⟩:=A.desc_π m (by rw [← cancel_mono i]; simp [hm])
 exact ⟨l,by rw [← cancel_epi (π A), ← Category.assoc,hl,hm]⟩
lemma πCandidate (f:X.arr ⟶ Y.arr):
  π Y ≫ (quotient E).map (Candidate.π f)=π ((quotient E).obj (Candidate.cokernel f)):=by
 erw [π_quot (X:=Y) (Y:=(quotient E).obj (Candidate.cokernel f)) (Candidate.π f)]
 erw [show (Candidate.π f).right=𝟙 _ from rfl,(y E).map_id,Category.id_comp]
lemma lift_image (f:X ⟶ Y) (k:(y E).obj P ⟶ Y)
  (h:k ≫ cokernel.π f=0) : ∃ t,t ≫ f=k:=by
 obtain ⟨f,rfl⟩:=(quotient E).map_surjective f
 obtain ⟨a,rfl⟩:=surj_π k
 let Z:FP E:=(quotient E).obj (Candidate.cokernel f)
 let q:Y ⟶ Z:=(quotient E).map (Candidate.π f)
 have hd:(quotient E).map f ≫ q=0:=(Candidate.cokernelCofork f).condition
 have hq:π Y ≫ q=π Z:=πCandidate f
 have:(y E).map a ≫ π Z=0:=by
  erw [← hq, ← cokernel.π_desc _ _ hd, ← Category.assoc, ← Category.assoc,h,zero_comp]
 obtain ⟨b,rfl⟩:=(map_π_zero (X:=Z) _).mp this
 change P ⟶ Y.rel ⊞ X.gen at b
 refine ⟨(y E).map (b ≫ biprod.snd) ≫ π X, ?_⟩
 erw [Category.assoc,π_quot f]
 have:b ≫ Z.d=(b ≫ biprod.fst) ≫ Y.d+(b ≫ biprod.snd) ≫ f.right:=by
  rw [Category.assoc,Category.assoc, ← comp_add]
  congr 1
  exact biprod.desc_eq
 erw [this,Functor.map_add,add_comp,(y E).map_comp_assoc _ Y.d,d_π,comp_zero,zero_add,
  ← Functor.map_comp_assoc]
instance (P:E):Projective ((y E).obj P) where
 factors f e _:=lift_image _ _ (by rw [cokernel.π_of_epi,comp_zero])
instance:IsNormalMonoCategory (FP E) where
 normalMonoOfMono f _:=
  ⟨_,_,cokernel.condition f,isKernel _ _ _ fun _ => lift_image f⟩
variable [HasFiniteLimits E]
private lemma weakKer (f:X ⟶ Y):
  ∃ (P:E) (g:(y E).obj P ⟶ X),g ≫ f=0 ∧
   ∀ (S:E) (k:(y E).obj S ⟶ X),k ≫ f=0 → ∃ m,m ≫ g=k:=by
 obtain ⟨a,ha⟩:=surj_π (π X ≫ f)
 refine ⟨pullback a Y.d,(y E).map (pullback.fst ..) ≫ π X, ?_,fun S k hk => ?_⟩
 · rw [Category.assoc, ← ha, ← Functor.map_comp_assoc,pullback.condition]
   simp
 · obtain ⟨b,rfl⟩:=surj_π k
   rw [Category.assoc, ← ha, ← Functor.map_comp_assoc,map_π_zero] at hk
   obtain ⟨t,ht⟩:=hk
   exact ⟨(y E).map (pullback.lift _ _ ht.symm),by rw
    [← Functor.map_comp_assoc,pullback.lift_fst]⟩
instance:HasKernels (FP E) where
 has_limit {X Y} f:=⟨by
  obtain ⟨P,g,hg,hg'⟩:=weakKer f
  obtain ⟨Q,a,ha,ha'⟩:=weakKer g
  let i:=cokernel.desc a g ha
  have hi:cokernel.π a ≫ i=g:=cokernel.π_desc _ _ _
  have:Mono i:=by
   refine mono_of_cancel_zero _ fun {Z} k hk => ?_
   obtain ⟨t,ht⟩:=Projective.factors (π Z ≫ k) (cokernel.π a)
   obtain ⟨m,rfl⟩:=ha' _ t (by rw [← hi, ← Category.assoc,ht,Category.assoc,hk,comp_zero])
   rw [← cancel_epi (π Z), ← ht]
   simp
  have h:i ≫ f=0:=by rw [← cancel_epi (cokernel.π a), ← Category.assoc,hi,hg,comp_zero]
  refine ⟨_,isKernel i f h fun S k hk => ?_⟩
  obtain ⟨m,rfl⟩:=hg' S k hk
  exact ⟨m ≫ cokernel.π a,by rw [Category.assoc,hi]⟩⟩
instance:IsNormalEpiCategory (FP E) where
 normalEpiOfEpi {X Y} f _:=by
  refine ⟨_,_,kernel.condition f,CokernelCofork.IsColimit.ofπ' _ _ fun {Z} k hk =>
   Nonempty.some ?_⟩
  have h {T:FP E} (a:T ⟶ X) (ha:a ≫ f=0):a ≫ k=0:=by
   rw [← kernel.lift_ι f _ ha,Category.assoc,hk,comp_zero]
  obtain ⟨t,ht⟩:=Projective.factors (π Y) f
  obtain ⟨d,hd⟩:=Y.desc_π (t ≫ k) (by rw [← Category.assoc,h]; simp [ht])
  obtain ⟨b,hb⟩:=Projective.factors (π X ≫ f) (π Y)
  refine ⟨d, ?_⟩
  rw [← cancel_epi (π X), ← Category.assoc, ← hb,Category.assoc,hd,
   ← Category.assoc, ← sub_eq_zero, ← sub_comp]
  exact h _ (by simp [ht,hb])
instance:Abelian (FP E) where
end FP
end BSD.SharedCat
end CurveBSD
end
section
open CategoryTheory
namespace CurveBSD
open CategoryTheory Limits Preadditive RightFreyd
universe u v u' v'
namespace BSD.SharedCat.FP
variable {E:Type u} [Category.{v} E] [Preadditive E] [HasFiniteBiproducts E]
variable {D:Type u'} [Category.{v'} D]
section Extend
variable [Preadditive D] [HasCokernels D] (F:E ⥤ D) [F.Additive]
  {X Y Z:FP E}
lemma mateExists (f:X ⟶ Y):
  ∃ g:cokernel (F.map X.d) ⟶ cokernel (F.map Y.d),
   ∀ a,(y E).map a ≫ π Y=π X ≫ f →
    cokernel.π _ ≫ g=F.map a ≫ cokernel.π _:=by
 obtain ⟨a,ha⟩:=surj_π (π X ≫ f)
 obtain ⟨b,hb⟩:=(map_π_zero (X.d ≫ a)).mp (by rw [Functor.map_comp_assoc,ha]; simp)
 refine ⟨cokernel.desc _ (F.map a ≫ cokernel.π _) ?_,fun c hc => ?_⟩
 · rw [← Functor.map_comp_assoc, ← hb]
   simp
 · obtain ⟨t,ht⟩:=(map_π_zero (a-c)).mp (by simp [ha,hc])
   rw [cokernel.π_desc, ← sub_eq_zero, ← sub_comp, ← F.map_sub, ← ht]
   simp
def extend:FP E ⥤ D where
 obj X:=cokernel (F.map X.d)
 map f:=(mateExists F f).choose
 map_id X:=by
  rw [← cancel_epi (cokernel.π _),
   (mateExists F (𝟙 X)).choose_spec (𝟙 X.gen) (by simp)]
  simp
 map_comp {X Y Z} f g:=by
  obtain ⟨a,ha⟩:=surj_π (π X ≫ f)
  obtain ⟨b,hb⟩:=surj_π (π Y ≫ g)
  rw [← cancel_epi (cokernel.π _),
   (mateExists F (f ≫ g)).choose_spec (a ≫ b) (by rw
    [Functor.map_comp_assoc,hb, ← Category.assoc,ha,Category.assoc]),
   ← Category.assoc _ (mateExists F f).choose,
   (mateExists F f).choose_spec a ha,Category.assoc,
   (mateExists F g).choose_spec b hb,Functor.map_comp_assoc]
def proj (X:FP E):F.obj X.gen ⟶ (extend F).obj X:=cokernel.π _
instance (X:FP E):Epi (proj F X):=
 inferInstanceAs (Epi (cokernel.π (F.map X.d)))
lemma proj_map (f:X ⟶ Y) (a:X.gen ⟶ Y.gen)
  (ha:(y E).map a ≫ π Y=π X ≫ f):
  proj F X ≫ (extend F).map f=F.map a ≫ proj F Y:=
 (mateExists F f).choose_spec a ha
lemma proj_map_assoc (f:X ⟶ Y) (a:X.gen ⟶ Y.gen) (ha:(y E).map a ≫ π Y=π X ≫ f)
  {BXZ} (BXw:_ ⟶ BXZ):
  proj F X ≫ (extend F).map f ≫ BXw=F.map a ≫ proj F Y ≫ BXw:=by
 apply BX.Follow.two
 apply proj_map <;> assumption
@[simp] lemma d_proj (X:FP E):
  F.map X.d ≫ proj F X=0:=cokernel.condition _
@[simp] lemma d_proj_assoc (X:FP E)
  {BXZ} (BXw:_ ⟶ BXZ):
  F.map X.d ≫ proj F X ≫ BXw=0 ≫ BXw:=by
 apply BX.Follow.one
 apply d_proj <;> assumption
instance:(extend F).Additive where
 map_add {X Y} f g:=by
  obtain ⟨a,ha⟩:=surj_π (π X ≫ f)
  obtain ⟨b,hb⟩:=surj_π (π X ≫ g)
  rw [← cancel_epi (proj F X),proj_map F (f+g) (a+b) (by simp [ha,hb]),
   comp_add,proj_map F f a ha,proj_map F g b hb,F.map_add,add_comp]
lemma π_y (P:E):π ((y E).obj P)=𝟙 _:=by
 change _=(quotient E).map (𝟙 ((rightFunctor E).obj P))
 apply eq_of_rightHomotopy
 refine ⟨0, ?_⟩
 change 𝟙 _-𝟙 _=_
 erw [zero_comp,sub_self]
 rfl
instance (P:E):IsIso (proj F ((y E).obj P)):=by
 change IsIso (cokernel.π (F.map 0))
 exact coequalizer.π_of_eq (F.map_zero _ _)
def extendIso:y E ⋙ extend F ≅ F:=
 (NatIso.ofComponents (fun P ↦ @asIso _ _ _ _ (proj F ((y E).obj P)) (inferInstanceAs (IsIso (proj F ((y E).obj P))))) (fun {P Q} f => by
  exact (proj_map F ((y E).map f) f (by erw [π_y,π_y,Category.id_comp,
   Category.comp_id] <;> rfl)).symm)).symm
noncomputable local instance projection1679L120p1:BsdAux.TypeOf (@HasBinaryBiproducts.of_hasBinaryProducts) := @HasBinaryBiproducts.of_hasBinaryProducts
lemma desc_proj (X:FP E) {T:D} (k:F.obj X.gen ⟶ T) (h:F.map X.d ≫ k=0):
  ∃ t,proj F X ≫ t=k:=⟨_,cokernel.π_desc _ _ h⟩
private lemma preservesAux (f:X.arr ⟶ Y.arr):
  PreservesColimit (parallelPair ((quotient E).map f) 0) (extend F):=by
 let g:X ⟶ Y:=(quotient E).map f
 let Z:FP E:=(quotient E).obj (Candidate.cokernel f)
 let q:Y ⟶ Z:=(quotient E).map (Candidate.π f)
 have h:g ≫ q=0:=(Candidate.cokernelCofork f).condition
 have hq:proj F Y ≫ (extend F).map q=proj F Z:=by
  erw [proj_map F q (𝟙 _) (by erw [show π Y ≫ q=π Z from πCandidate f,
   (y E).map_id,Category.id_comp]),F.map_id,Category.id_comp]
 have:Epi ((extend F).map q) := @epi_of_epi_fac _ _ _ _ _ _ _ _ (inferInstanceAs (Epi (proj F Z))) hq
 apply preservesColimit_of_preserves_colimit_cocone (Candidate.isColimitCokernelCofork f)
 refine (isColimitMapCoconeCoforkEquiv' (extend F) h).symm ?_
 refine CokernelCofork.IsColimit.ofπ' _ _ fun k hk => Nonempty.some ?_
 have hh:F.map f.right ≫ proj F Y ≫ k=0:=by
  rw [← proj_map_assoc F g _ (π_quot f).symm,hk,comp_zero]
 have hk':F.map Z.d ≫ proj F Y ≫ k=0:=by
  erw [show Z.d=biprod.desc Y.d f.right from rfl,biprod.desc_eq,F.map_add, add_comp,F.map_comp_assoc,F.map_comp_assoc,d_proj_assoc,hh]

  simp
 obtain ⟨t,ht⟩:=desc_proj F Z _ hk'
 exact ⟨t,by erw [← cancel_epi (proj F Y), ← Category.assoc,hq,ht] <;> rfl⟩
instance [HasZeroObject D]:PreservesFiniteColimits (extend F):=by
 have {X Y:FP E} (f:X ⟶ Y):PreservesColimit (parallelPair f 0) (extend F):=by
  obtain ⟨f,rfl⟩:=(quotient E).map_surjective f
  exact preservesAux F f
 exact Functor.preservesFiniteColimits_of_preservesCokernels _
end Extend
section Transformations
variable (F G:FP E ⥤ D) [PreservesFiniteColimits F]
lemma bijective:
  Function.Bijective (fun f:F ⟶ G => Functor.whiskerLeft (y E) f):=by
 let L (X:FP E):=isColimitCoforkMapOfIsColimit F _ (presentation X)
 constructor
 · intro f g h
   have H (P:E):f.app ((y E).obj P)=g.app ((y E).obj P):=NatTrans.congr_app h _
   ext X
   refine Cofork.IsColimit.hom_ext (L X) ?_
   change F.map (π X) ≫ _=F.map (π X) ≫ _
   rw [f.naturality,g.naturality,H]
 · intro f
   have hn {P Q:E} (a:P ⟶ Q):
     F.map ((y E).map a) ≫ f.app Q=f.app P ≫ G.map ((y E).map a):=
    f.naturality a
   have (X:FP E) : ∃ t,F.map (π X) ≫ t=f.app X.gen ≫ G.map (π X):=by
    refine ⟨_,(Cofork.IsColimit.desc' (L X) _ ?_).property⟩
    erw [← (y E).map_zero X.rel X.gen, ← Category.assoc,hn,
     ← Category.assoc (F.map _),hn,Category.assoc,Category.assoc,
     ← G.map_comp, ← G.map_comp,d_π,(y E).map_zero,zero_comp]
   choose g hg using this
   refine ⟨⟨g, ?_⟩, ?_⟩
   · intro X Y k
     obtain ⟨a,ha⟩:=surj_π (π X ≫ k)
     refine Cofork.IsColimit.hom_ext (L X) ?_
     change F.map (π X) ≫ _=F.map (π X) ≫ _
     rw [← F.map_comp_assoc, ← ha,F.map_comp_assoc,hg, ← Category.assoc,hn,
      ← Category.assoc (F.map _),hg,Category.assoc,Category.assoc,
      ← G.map_comp, ← G.map_comp,ha]
   · ext P
     have h:=hg ((y E).obj P)
     erw [π_y,F.map_id,G.map_id,Category.id_comp,Category.comp_id] at h
     exact h
end Transformations
section Lex
variable [Abelian D] [HasFiniteLimits E]
  (F:FP E ⥤ D) [F.Additive] [PreservesFiniteColimits F]
  [PreservesFiniteLimits (y E ⋙ F)]
private lemma mono {X Y:FP E} (f:X ⟶ Y) [Mono f]:Mono (F.map f):=by
 apply mono_of_cancel_zero
 intro T k hk
 obtain ⟨T₁,p,_,x,hx⟩:=surjective_up_to_refinements_of_epi (F.map (π X)) k
 obtain ⟨a,ha⟩:=surj_π (π X ≫ f)
 have h:(x ≫ F.map ((y E).map a)) ≫ F.map (π Y)=0:=by
  rw [Category.assoc, ← F.map_comp,ha,F.map_comp, ← Category.assoc, ← hx,
   Category.assoc,hk,comp_zero]
 obtain ⟨T₂,q,_,t,ht⟩:=
  (CokernelCofork.IsColimit.comp_π_eq_zero_iff_up_to_refinements
   (isColimitCoforkMapOfIsColimit' F _ (presentation Y)) _).mp h
 obtain ⟨z,hz, -⟩:=((IsPullback.of_hasPullback a Y.d).map (y E ⋙ F)).exists_lift
  (q ≫ x) t (by rw [Category.assoc]; exact ht)
 have w:(y E).map (pullback.fst a Y.d) ≫ π X=0:=by
  rw [← cancel_mono f,Category.assoc, ← ha, ← Functor.map_comp_assoc,pullback.condition]
  simp
 rw [Functor.comp_map] at hz
 rw [← cancel_epi p,hx, ← cancel_epi q, ← Category.assoc, ← hz,
  Category.assoc, ← F.map_comp,w]
 simp
lemma lex:PreservesFiniteLimits F:=
 ((Functor.preservesFiniteLimits_tfae F).out 1 4 :).mp fun S h =>
  have:=h.mono_f
  ⟨(((Functor.preservesFiniteColimits_tfae F).out 4 1 :).mp inferInstance S h).1,
   mono F S.f⟩
instance (G:E ⥤ D) [G.Additive] [PreservesFiniteLimits G]:
  PreservesFiniteLimits (extend G):=
 have:=preservesFiniteLimits_of_natIso (extendIso G).symm
 lex (extend G)
end Lex
section
variable {F G:FP E ⥤ D} [PreservesFiniteColimits F]
lemma hom_ext {f g:F ⟶ G} (h : ∀ P,f.app ((y E).obj P)=g.app ((y E).obj P)):
  f=g:=by
 apply (bijective F G).1
 ext P
 exact h P
def lift (f:y E ⋙ F ⟶ y E ⋙ G):F ⟶ G:=
 ((bijective F G).2 f).choose
@[simp]
lemma whisker_lift (f:y E ⋙ F ⟶ y E ⋙ G):
  Functor.whiskerLeft (y E) (lift f)=f:=
 ((bijective F G).2 f).choose_spec
@[simp]
lemma lift_app (f:y E ⋙ F ⟶ y E ⋙ G) (P:E):
  (lift f).app ((y E).obj P)=f.app P:=NatTrans.congr_app (whisker_lift f) P
variable [PreservesFiniteColimits G]
def liftIso (f:y E ⋙ F ≅ y E ⋙ G):F ≅ G where
 hom:=lift f.hom
 inv:=lift f.inv
 hom_inv_id:=hom_ext fun P ↦ by
  rw [NatTrans.comp_app,lift_app,lift_app]
  exact (f.app P).hom_inv_id
 inv_hom_id:=hom_ext fun P ↦ by
  rw [NatTrans.comp_app,lift_app,lift_app]
  exact (f.app P).inv_hom_id
@[simp] lemma liftIso_hom_app (f:y E ⋙ F ≅ y E ⋙ G) (P:E):
  (liftIso f).hom.app ((y E).obj P)=f.hom.app P:=lift_app _ _
@[simp] lemma liftIso_inv_app (f:y E ⋙ F ≅ y E ⋙ G) (P:E):
  (liftIso f).inv.app ((y E).obj P)=f.inv.app P:=lift_app _ _
end
end BSD.SharedCat.FP
end CurveBSD
end
namespace CurveBSD.BSD.Common
namespace FrameGrid
structure Side {E I J:Type} [AddCommGroup J] (idx:E → I) (proj:E → J) where
 add:E → E → E
 zero:I → E
 neg:E → E
 idx_add {x y}:idx x=idx y → idx (add x y)=idx x
 idx_zero i:idx (zero i)=i
 idx_neg x:idx (neg x)=idx x
 assoc {x y z}:idx x=idx y → idx y=idx z → add (add x y) z=add x (add y z)
 comm {x y}:idx x=idx y → add x y=add y x
 rightIdentity x:add x (zero (idx x))=x
 rightInverse x:add x (neg x)=zero (idx x)
 proj_add {x y}:idx x=idx y → proj (add x y)=proj x+proj y
end FrameGrid
structure FrameGrid (R A B:Type) [CommRing R] [AddCommGroup A] [AddCommGroup B] where
 E:Type
 fst:E → A
 snd:E → B
 [action:MulAction Rˣ E]
 h:FrameGrid.Side snd fst
 v:FrameGrid.Side fst snd
 interchange {x y z w}:snd x=snd y → snd z=snd w → fst x=fst z → fst y=fst w →
  v.add (h.add x y) (h.add z w)=h.add (v.add x z) (v.add y w)
 fst_smul (r:Rˣ) x:fst (r•x)=fst x
 snd_smul (r:Rˣ) x:snd (r•x)=snd x
 torsor {x y}:fst x=fst y → snd x=snd y → ∃! r:Rˣ,r•y=x
 smul_h (r:Rˣ) {x y}:snd x=snd y → r•h.add x y=h.add (r•x) y
 smul_v (r:Rˣ) {x y}:fst x=fst y → r•v.add x y=v.add (r•x) y
noncomputable instance projection445L58p1:BsdAux.TypeOf (@FrameGrid.action) := @FrameGrid.action
namespace FrameGrid
variable {R S:Type} [CommRing R] [CommRing S]
 {A B A' B':Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup A'] [AddCommGroup B']
abbrev flip (P:FrameGrid R A B):FrameGrid R B A where
 E:=P.E
 fst:=P.snd
 snd:=P.fst
 h:=P.v
 v:=P.h
 interchange h1 h2 h3 h4:=(P.interchange h3 h4 h1 h2).symm
 fst_smul:=P.snd_smul
 snd_smul:=P.fst_smul
 torsor h1 h2:=P.torsor h2 h1
 smul_h:=P.smul_v
 smul_v:=P.smul_h
namespace Side
variable {E I J:Type} [AddCommGroup J] {idx:E → I} {proj:E → J}
 (s:Side idx proj)
structure Slice (_s:Side idx proj) (i:I) where
 val:E
 eq:idx val=i
lemma Slice.ext {_s:Side idx proj} {i:I} {a₁ a₂:Slice _s i}
  (h1:a₁.val=a₂.val):a₁=a₂:=by
 cases a₁
 cases a₂
 simp only [Slice.mk.injEq]
 exact h1
instance {i}:Zero (s.Slice i):=⟨⟨s.zero i,s.idx_zero i⟩⟩
instance {i}:Add (s.Slice i):=⟨fun x y =>
 ⟨s.add x.val y.val,(s.idx_add (x.eq.trans y.eq.symm)).trans x.eq⟩⟩
instance {i}:Neg (s.Slice i):=⟨fun x => ⟨s.neg x.val,(s.idx_neg x.val).trans x.eq⟩⟩
variable {i:I}
@[simp] theorem val_zero:(0:s.Slice i).val=s.zero i:=rfl
@[simp] theorem val_add (x y:s.Slice i):(x+y).val=s.add x.val y.val:=rfl
@[simp] theorem val_neg (x:s.Slice i):(-x).val=s.neg x.val:=rfl
instance:AddCommGroup (s.Slice i) :=
 { add_assoc x y z:=Slice.ext (s.assoc (x.eq.trans y.eq.symm) (y.eq.trans z.eq.symm))
 , add_comm x y:=Slice.ext (s.comm (x.eq.trans y.eq.symm))
 , add_zero x:=Slice.ext (by simpa [x.eq] using s.rightIdentity x.val)
 , zero_add x:=Slice.ext (by
    rw [val_add,s.comm ((0:s.Slice i).eq.trans x.eq.symm)]
    simpa [x.eq] using s.rightIdentity x.val)
 , neg_add_cancel x:=Slice.ext (by
    rw [val_add,s.comm ((-x).eq.trans x.eq.symm)]
    simpa [x.eq] using s.rightInverse x.val)
 , nsmul:=nsmulRec
 , zsmul:=zsmulRec }
def coord (i:I) (x:E):s.Slice i:=
 open Classical in if h:idx x=i then ⟨x,h⟩ else 0
def mul (n:ℤ) (x:E):E:=(n•s.coord (idx x) x).val
def sum {ι:Type} [Fintype ι] (i:I) (x:ι → E):E:=
 (∑ j,s.coord i (x j)).val
end Side
open Classical in
def ratio (P:FrameGrid R A B) (x y:P.E):Rˣ:=
 if h:P.fst x=P.fst y∧P.snd x=P.snd y then
  (P.torsor h.1 h.2).exists.choose else 1
structure Graph (P:FrameGrid R A B) (Q:FrameGrid R A' B')
  (f:A →+ A') (g:B' →+ B) where
 rel:P.E → Q.E → Prop
 fst {x y}:rel x y → Q.fst y=f (P.fst x)
 snd {x y}:rel x y → P.snd x=g (Q.snd y)
 forth (x) (b):P.snd x=g b → ∃! y,Q.snd y=b∧rel x y
 back (y) (a):Q.fst y=f a → ∃! x,P.fst x=a∧rel x y
 smul (r:Rˣ) {x y}:rel x y → rel (r•x) (r•y)
 horizontalSum {x y x' y'}:rel x y → rel x' y' → Q.snd y=Q.snd y' →
  rel (P.h.add x x') (Q.h.add y y')
 verticalSum {x y x' y'}:rel x y → rel x' y' → P.fst x=P.fst x' →
  rel (P.v.add x x') (Q.v.add y y')
end FrameGrid
end CurveBSD.BSD.Common
end
section
noncomputable section
namespace CurveBSD.BSD.H2
open scoped NNReal
scoped instance:SMul ℝ≥0 (WithTop ℝ) where
 smul a:=WithTop.recTopCoe (if a=0 then 0 else ⊤) (fun x => ↑((a:ℝ)*x))
lemma Cost.smul_coe (a:ℝ≥0) (x:ℝ):
  a•(x:WithTop ℝ) = ↑((a:ℝ)*x):=rfl
variable {a:ℝ≥0}
lemma Cost.smul_top (ha:a≠0):
  a•(⊤:WithTop ℝ)=⊤:=ite_eq_right ha
lemma zero_smul_cost (x:WithTop ℝ):(0:ℝ≥0)•x=0:=by
 cases x
 · exact ite_eq_left rfl
 simp [Cost.smul_coe]
scoped instance:Module ℝ≥0 (WithTop ℝ) :=
 { zero_smul:=zero_smul_cost
 , one_smul x:=by
    cases x
    · exact Cost.smul_top one_ne_zero
    simp [Cost.smul_coe]
 , smul_zero a:=by
    change a•((0:ℝ):WithTop ℝ)=0
    rw [Cost.smul_coe,mul_zero,WithTop.coe_zero]
 , smul_add a x y:=by
    by_cases ha:a=0
    · simp [ha,zero_smul_cost]
    cases x
    · simp [Cost.smul_top ha]
    cases y
    · simp [Cost.smul_top ha]
    rw [← WithTop.coe_add,Cost.smul_coe,Cost.smul_coe,Cost.smul_coe,mul_add,WithTop.coe_add]
 , add_smul a b x:=by
    by_cases ha:a=0
    · simp [ha,zero_smul_cost]
    cases x
    · rw [Cost.smul_top ha,Cost.smul_top (by simp [ha]),WithTop.top_add]
    rw [Cost.smul_coe,Cost.smul_coe,Cost.smul_coe,NNReal.coe_add,add_mul,WithTop.coe_add]
 , mul_smul a b x:=by
    cases x
    · by_cases hb:b=0
      · rw [hb,mul_zero,zero_smul_cost]
        change _=a•((0:ℝ):WithTop ℝ)
        rw [Cost.smul_coe,mul_zero,WithTop.coe_zero]
      rw [Cost.smul_top hb]
      by_cases ha:a=0
      · rw [ha,zero_mul]
      rw [Cost.smul_top ha,Cost.smul_top (mul_ne_zero ha hb)]
    rw [Cost.smul_coe,Cost.smul_coe,Cost.smul_coe,NNReal.coe_mul,mul_assoc] }
scoped instance:PosSMulStrictMono ℝ≥0 (WithTop ℝ) where
 smul_lt_smul_of_pos_left:=by
  intro a ha x y h
  cases x
  · exact (not_top_lt h).elim
  cases y
  · rw [Cost.smul_top ha.ne',Cost.smul_coe]
    exact WithTop.coe_lt_top _
  rw [Cost.smul_coe,Cost.smul_coe,WithTop.coe_lt_coe]
  exact mul_lt_mul_of_pos_left (WithTop.coe_lt_coe.mp h) ha
scoped instance:SMulPosMono ℝ≥0 (WithTop ℝ) where
 smul_le_smul_of_nonneg_right:=by
  intro x hx a b hab
  obtain ⟨c,rfl⟩:=exists_add_of_le hab
  rw [add_smul]
  exact le_add_of_nonneg_right (smul_nonneg c.coe_nonneg hx)
namespace Cost
variable {x y z:WithTop ℝ} {r s:ℝ}
lemma smul_eq_top:
  a•x=⊤ ↔ a≠0∧x=⊤:=by
 by_cases ha:a=0
 · rw [ha,zero_smul]
   simp
 cases x
 · simp [ha,smul_top]
 simp only [Cost.smul_coe,WithTop.coe_ne_top,and_false]
lemma smul_le (h:x≤y) (a:ℝ≥0):a•x≤a•y:=
 smul_le_smul_of_nonneg_left h zero_le
lemma smul_le_iff (ha:a≠0):a•x≤a•y ↔ x≤y:=
 smul_le_smul_iff_of_pos_left (pos_iff_ne_zero.2 ha)
lemma nn_smul_coe (hr:0≤r) (s:ℝ):
  r.toNNReal•(s:WithTop ℝ) = ↑(r*s):=by
 rw [smul_coe,Real.coe_toNNReal _ hr]
lemma get (hx:x≠⊤) : ∃ r:ℝ,x = ↑r:=by cases x <;> simp_all
lemma between (h:x<y) : ∃ r:ℝ,x < ↑r ∧ ↑r<y:=by
 obtain ⟨z,h₁,h₂⟩:=exists_between h
 obtain ⟨r,rfl,_⟩:=WithTop.lt_iff_exists_coe.mp h₂
 exact ⟨r,h₁,h₂⟩
lemma below (x:WithTop ℝ) : ∃ r:ℝ, ↑r<x:=by
 cases x
 · exact ⟨0,WithTop.coe_lt_top _⟩
 simpa using exists_lt (_:ℝ)
lemma lower (h : ∀ r:ℝ, ↑r<x → ↑r≤y):x≤y:=by
 by_contra! e
 obtain ⟨r,h₁,h₂⟩:=between e
 exact h₁.not_ge (h r h₂)
lemma upper (h : ∀ r:ℝ,y = ↑r → x ≤ ↑r):x≤y:=by
 cases y
 · exact le_top
 exact h _ rfl
lemma coe_lt_add (h : ↑r<x+y):
  ∃ t u:ℝ, ↑t<x ∧ ↑u<y∧r<t+u:=by
 cases x
 · obtain ⟨u,hu⟩:=below y
   exact ⟨r-u+1,u,WithTop.coe_lt_top _,hu,by linarith⟩
 case coe s =>
  rw [← WithTop.add_lt_add_iff_left (WithTop.coe_ne_top (a := -s)),
   ← add_assoc, ← WithTop.coe_add, ← WithTop.coe_add,
   neg_add_cancel,WithTop.coe_zero,zero_add] at h
  obtain ⟨u,h₁,h₂⟩:=between h
  rw [WithTop.coe_lt_coe] at h₁
  exact ⟨(s+r-u)/2,u,WithTop.coe_lt_coe.mpr (by linarith),h₂,by linarith⟩
lemma coe_lt_smul (h : ↑r<a•x):
  ∃ t:ℝ, ↑t<x∧r<(a:ℝ)*t:=by
 by_cases ha:a=0
 · obtain ⟨t,ht⟩:=below x
   refine ⟨t,ht, ?_⟩
   simpa [ha] using h
 have ha':0<(a:ℝ):=(pos_iff_ne_zero.2 ha:0<a)
 have h' : ↑(r/(a:ℝ))<x:=by
  by_contra! hx
  have h'':=smul_le hx a
  rw [smul_coe,mul_div_cancel₀ _ ha'.ne'] at h''
  exact h.not_ge h''
 obtain ⟨t,h₁,h₂⟩:=between h'
 exact ⟨t,h₂,(div_lt_iff₀' ha').mp (WithTop.coe_lt_coe.mp h₁)⟩
lemma lower_add (h : ∀ t u:ℝ, ↑t<x → ↑u<y → ↑(t+u)≤z):
  x+y≤z:=by
 refine lower fun r hr => ?_
 obtain ⟨t,u,ht,hu,h'⟩:=coe_lt_add hr
 exact (WithTop.coe_le_coe.mpr h'.le).trans (h t u ht hu)
lemma upper_add (h : ∀ t u:ℝ,x = ↑t → y = ↑u → z ≤ ↑(t+u)):
  z≤x+y:=by
 cases x
 · simp
 cases y
 · simp
 exact h _ _ rfl rfl
lemma lower_lin {b:ℝ≥0}
  (h : ∀ t u:ℝ, ↑t<x → ↑u<y → ↑((a:ℝ)*t+(b:ℝ)*u)≤z):
  a•x+b•y≤z:=by
 refine lower_add fun t u ht hu => ?_
 obtain ⟨t',ht',ht''⟩:=coe_lt_smul ht
 obtain ⟨u',hu',hu''⟩:=coe_lt_smul hu
 exact (WithTop.coe_le_coe.mpr (add_lt_add ht'' hu'').le).trans (h t' u' ht' hu')
lemma upper_lin {b:ℝ≥0} (ha:a≠0) (hb:b≠0)
  (h : ∀ t u:ℝ,x = ↑t → y = ↑u → z ≤ ↑((a:ℝ)*t+(b:ℝ)*u)):
  z≤a•x+b•y:=by
 cases x
 · simp [smul_top ha]
 cases y
 · simp [smul_top hb]
 exact h _ _ rfl rfl
end Cost
end CurveBSD.BSD.H2
end
end
section
open CategoryTheory
namespace CurveBSD
open CategoryTheory
namespace BSD.SharedCat
variable {C:Type*} [Category* C] [Preadditive C]
open scoped IsMulCommutative
noncomputable abbrev ratLinear
  (h : ∀ n:ℕ,n≠0 → ∀ X:C,IsIso (n•𝟙 X)):
  Linear ℚ C:=by
 have hn (n:ℕ) (h0:n≠0):IsUnit (n:CatCenter C):=by
  have app (X:C):IsIso ((n:CatCenter C).app X):=by
   rw [← nsmul_one]
   exact h n h0 X
  exact (isUnit_iff_isIso _).mpr (@NatIso.isIso_of_isIso_app _ _ _ _ _ _ _ app)
 refine Linear.ofRingMorphism
  (IsLocalization.lift (M:=nonZeroDivisors ℤ) (S:=ℚ) (g:=Int.castRingHom (CatCenter C)) ?_)
 rintro ⟨z,hz⟩
 have hz':=mem_nonZeroDivisors_iff_ne_zero.mp hz
 change IsUnit (z:CatCenter C)
 cases z with
 | ofNat n =>
   simpa using hn n (by rintro rfl; exact hz' rfl)
 | negSucc n =>
   simpa using (hn (n+1) (by omega)).neg
lemma isIso_nsmul_id [Linear ℚ C] (n:ℕ) (h:n≠0) (X:C):
  IsIso (n•𝟙 X):=by
 rw [← Nat.cast_smul_eq_nsmul ℚ]
 have h':(n:ℚ)≠0:=Nat.cast_ne_zero.mpr h
 exact ⟨⟨(n:ℚ)⁻¹•𝟙 X,
  by rw [Linear.smul_comp,Category.id_comp,smul_smul,mul_inv_cancel₀ h',one_smul],
  by rw [Linear.smul_comp,Category.id_comp,smul_smul,inv_mul_cancel₀ h',one_smul]⟩⟩
end BSD.SharedCat
end CurveBSD
end
noncomputable section
section
universe v v' u u'
open CategoryTheory
namespace CurveBSD
open CategoryTheory Limits
namespace BSD.SharedCat.Serre
variable {C:Type u} [Category.{v} C] [Abelian C]
variable (P:ObjectProperty C) [P.IsSerreClass]
instance:Abelian (P.isoModSerre.Localization):=ObjectProperty.SerreClassLocalization.abelian (P.isoModSerre.Q) P
instance:PreservesFiniteLimits (P.isoModSerre.Q):=
 ObjectProperty.SerreClassLocalization.preservesFiniteLimits (P.isoModSerre.Q) P
instance:PreservesFiniteColimits (P.isoModSerre.Q):=
 ObjectProperty.SerreClassLocalization.preservesFiniteColimits (P.isoModSerre.Q) P
def ind {motive:(P.isoModSerre.Localization) → Sort*} (obj : ∀ X:C,motive ((P.isoModSerre.Q).obj X))
  (A:(P.isoModSerre.Localization)):motive A:=
 obj ((Localization.Construction.objEquiv (P.isoModSerre)).symm A)
variable {X Y Z:C}
lemma exists_roof (f:(P.isoModSerre.Q).obj X ⟶ (P.isoModSerre.Q).obj Y):
  ∃ (Z:C) (s:Z ⟶ X) (g:Z ⟶ Y),(P.isoModSerre) s∧(P.isoModSerre.Q).map s ≫ f=(P.isoModSerre.Q).map g:=by
 obtain ⟨φ,rfl⟩:=Localization.exists_rightFraction (P.isoModSerre.Q) (P.isoModSerre) f
 exact ⟨_,φ.s,φ.f,φ.hs,φ.map_s_comp_map _ _⟩
open Localization.Construction
variable {D:Type u'} [Category.{v'} D] (F:C ⥤ D)
section
variable [Abelian D]
lemma inverts_of_kills [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  (h : ∀ X,P X → IsZero (F.obj X)):(P.isoModSerre).IsInvertedBy F:=by
 intro X Y f hf
 rw [ObjectProperty.isoModSerre_iff,ObjectProperty.monoModSerre_iff,
  ObjectProperty.epiModSerre_iff] at hf
 rw [isIso_iff_mono_and_epi,Preadditive.mono_iff_isZero_kernel,
  Preadditive.epi_iff_isZero_cokernel]
 exact ⟨(h _ hf.1).of_iso (PreservesKernel.iso F f).symm,
  (h _ hf.2).of_iso (PreservesCokernel.iso F f).symm⟩
instance [PreservesFiniteLimits F] (h:(P.isoModSerre).IsInvertedBy F):
  PreservesFiniteLimits (lift F h):=by
 rw [← ObjectProperty.SerreClassLocalization.preservesFiniteLimits_comp_iff (P.isoModSerre.Q) P,fac]
 infer_instance
instance [PreservesFiniteColimits F] (h:(P.isoModSerre).IsInvertedBy F):
  PreservesFiniteColimits (lift F h):=by
 rw [← ObjectProperty.SerreClassLocalization.preservesFiniteColimits_comp_iff (P.isoModSerre.Q) P,fac]
 infer_instance
end
variable (h:P.isoModSerre.IsInvertedBy F)
def onHom (f:(P.isoModSerre.Q).obj X ⟶ (P.isoModSerre.Q).obj Y):F.obj X ⟶ F.obj Y:=(lift F h).map f
@[simp] theorem onHom_map (f:X ⟶ Y):onHom P F h ((P.isoModSerre.Q).map f)=F.map f:=by
 have e:=Functor.congr_hom (fac F h) f
 change onHom P F h ((P.isoModSerre.Q).map f)=𝟙 _ ≫ F.map f ≫ 𝟙 _ at e
 simpa using e
lemma lift_map (f:X ⟶ Y):(lift F h).map ((P.isoModSerre.Q).map f)=F.map f:=
 onHom_map P F h f
@[simp] theorem onHom_id (X:C):onHom P F h (𝟙 ((P.isoModSerre.Q).obj X))=𝟙 (F.obj X):=
 (lift F h).map_id _
lemma onHom_comp (f:(P.isoModSerre.Q).obj X ⟶ (P.isoModSerre.Q).obj Y) (g:(P.isoModSerre.Q).obj Y ⟶ (P.isoModSerre.Q).obj Z):
  onHom P F h (f ≫ g)=onHom P F h f ≫ onHom P F h g:=(lift F h).map_comp ..
lemma onHom_naturality (G:C ⥤ D) (hG:(P.isoModSerre).IsInvertedBy G)
  (τ:F ⟶ G) (f:(P.isoModSerre.Q).obj X ⟶ (P.isoModSerre.Q).obj Y):
  onHom P F h f ≫ τ.app Y=τ.app X ≫ onHom P G hG f:=by
 obtain ⟨Z,s,g,hs,he⟩:=exists_roof P f
 have:=h s hs
 rw [← cancel_epi (F.map s), ← Category.assoc,
  ← onHom_map P F h s, ← onHom_comp,he,onHom_map,τ.naturality,
  onHom_map, ← Category.assoc,τ.naturality,Category.assoc,
  ← onHom_map P G hG s, ← onHom_comp,he,onHom_map]
end BSD.SharedCat.Serre
end CurveBSD
end
section
universe v v' v'' u u' u''
open CategoryTheory
namespace CurveBSD
open CategoryTheory Limits Localization.Construction
namespace BSD.SharedCat.Serre
variable {C:Type u} [Category.{v} C] [Abelian C]
variable (P:ObjectProperty C) [P.IsSerreClass]
variable {D:Type u'} [Category.{v'} D]
lemma naturality (F G:(P.isoModSerre.Localization) ⥤ D)
  (α : ∀ X:C,F.obj ((P.isoModSerre.Q).obj X) ⟶ G.obj ((P.isoModSerre.Q).obj X))
  (h : ∀ {X Y:C} (f:X ⟶ Y),
   F.map ((P.isoModSerre.Q).map f) ≫ α Y=α X ≫ G.map ((P.isoModSerre.Q).map f))
  {X Y:C} (f:(P.isoModSerre.Q).obj X ⟶ (P.isoModSerre.Q).obj Y):
  F.map f ≫ α Y=α X ≫ G.map f:=by
 obtain ⟨_,s,g,hs,he⟩:=exists_roof P f
 have:=Localization.inverts (P.isoModSerre.Q) (P.isoModSerre) s hs
 rw [← cancel_epi (F.map ((P.isoModSerre.Q).map s)), ← Category.assoc, ← F.map_comp,he,h,
  ← Category.assoc,h,Category.assoc, ← G.map_comp,he]
def natTrans (F G:(P.isoModSerre.Localization) ⥤ D)
  (α : ∀ X:C,F.obj ((P.isoModSerre.Q).obj X) ⟶ G.obj ((P.isoModSerre.Q).obj X))
  (h : ∀ {X Y:C} (f:X ⟶ Y),
   F.map ((P.isoModSerre.Q).map f) ≫ α Y=α X ≫ G.map ((P.isoModSerre.Q).map f)):
  F ⟶ G where
 app:=ind P α
 naturality X Y f:=by
  induction X using Serre.ind
  induction Y using Serre.ind
  exact naturality P F G α h f
@[simp] theorem natTrans_app (F G:(P.isoModSerre.Localization) ⥤ D) (α h) (X:C):
  (natTrans P F G α h).app ((P.isoModSerre.Q).obj X)=α X:=rfl
def natIso (F G:(P.isoModSerre.Localization) ⥤ D)
  (α : ∀ X:C,F.obj ((P.isoModSerre.Q).obj X) ≅ G.obj ((P.isoModSerre.Q).obj X))
  (h : ∀ {X Y:C} (f:X ⟶ Y),
   F.map ((P.isoModSerre.Q).map f) ≫ (α Y).hom=(α X).hom ≫ G.map ((P.isoModSerre.Q).map f)):
  F ≅ G:=
 NatIso.ofComponents (ind P α) (by
  intro X Y f
  induction X using Serre.ind
  induction Y using Serre.ind
  exact naturality P F G (fun X => (α X).hom) h f)
@[simp] theorem natIso_hom_app (F G:(P.isoModSerre.Localization) ⥤ D) (α h) (X:C):
  (natIso P F G α h).hom.app ((P.isoModSerre.Q).obj X)=(α X).hom:=rfl
@[simp] theorem natIso_inv_app (F G:(P.isoModSerre.Localization) ⥤ D) (α h) (X:C):
  (natIso P F G α h).inv.app ((P.isoModSerre.Q).obj X)=(α X).inv:=rfl
section
variable {F G:C ⥤ D}
variable (hF:P.isoModSerre.IsInvertedBy F) (hG:P.isoModSerre.IsInvertedBy G)
def liftNatTrans (α:F ⟶ G):lift F hF ⟶ lift G hG where
 app:=ind P α.app
 naturality X Y f:=by
  induction X using Serre.ind
  induction Y using Serre.ind
  exact onHom_naturality P F hF G hG α f
def liftNatIso (α:F ≅ G):lift F hF ≅ lift G hG where
 hom:=liftNatTrans P hF hG α.hom
 inv:=liftNatTrans P hG hF α.inv
 hom_inv_id:=by
  ext X
  induction X using Serre.ind with | obj X =>
   exact (α.app X).hom_inv_id
 inv_hom_id:=by
  ext X
  induction X using Serre.ind with | obj X =>
   exact (α.app X).inv_hom_id
def facIso:(P.isoModSerre.Q) ⋙ lift F hF ≅ F:=
 NatIso.ofComponents (fun X => Iso.refl (F.obj X)) (by
  intro _ _ f
  change onHom P F hF ((P.isoModSerre.Q).map f) ≫ 𝟙 _=𝟙 _ ≫ F.map f
  simp)
end
variable [Abelian D] (P':ObjectProperty D) [P'.IsSerreClass]
open ObjectProperty.SerreClassLocalization
abbrev Descends (F:C ⥤ D):Prop:=(P.isoModSerre).IsInvertedBy (F ⋙ (P'.isoModSerre.Q))
lemma descends_iff (F:C ⥤ D):Descends P P' F ↔
  ∀ {X Y:C} (f:X ⟶ Y),(P.isoModSerre) f → (P'.isoModSerre) (F.map f):=
 ⟨fun h _ _ f hf => (isIso_map_iff (P'.isoModSerre.Q) P' _).mp (h f hf),
  fun h _ _ f hf => (isIso_map_iff (P'.isoModSerre.Q) P' _).mpr (h f hf)⟩
noncomputable local instance projection1630L145p1:BsdAux.TypeOf (@comp_preservesFiniteLimits) := @comp_preservesFiniteLimits
noncomputable local instance projection1630L145p2:BsdAux.TypeOf (@comp_preservesFiniteColimits) := @comp_preservesFiniteColimits
lemma descends_of_exact (F:C ⥤ D)
  [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  (h : ∀ X:C,P X → P' (F.obj X)):Descends P P' F:=
 inverts_of_kills P (F ⋙ (P'.isoModSerre.Q)) fun X hX => (isZero_obj_iff (P'.isoModSerre.Q) P' _).mpr (h X hX)
namespace Descends
variable {P P'} {F:C ⥤ D} (h:Descends P P' F)
abbrev lower:(P.isoModSerre.Localization) ⥤ (P'.isoModSerre.Localization):=lift (F ⋙ (P'.isoModSerre.Q)) h
lemma lower_map {X Y:C} (f:X ⟶ Y):
  h.lower.map ((P.isoModSerre.Q).map f)=(P'.isoModSerre.Q).map (F.map f):=
 lift_map P _ h f
instance [PreservesFiniteLimits F]:PreservesFiniteLimits h.lower:=by
 unfold lower; infer_instance
instance [PreservesFiniteColimits F]:PreservesFiniteColimits h.lower:=by
 unfold lower; infer_instance
abbrev iso:(P.isoModSerre.Q) ⋙ h.lower ≅ F ⋙ (P'.isoModSerre.Q):=facIso P h
variable {X Y Z:C}
def hom (f:(P.isoModSerre.Q).obj X ⟶ (P.isoModSerre.Q).obj Y):
  (P'.isoModSerre.Q).obj (F.obj X) ⟶ (P'.isoModSerre.Q).obj (F.obj Y):=
 h.lower.map f
@[simp] theorem hom_map (f:X ⟶ Y):h.hom ((P.isoModSerre.Q).map f)=(P'.isoModSerre.Q).map (F.map f):=
 h.lower_map f
@[simp] theorem hom_id (X:C):h.hom (𝟙 ((P.isoModSerre.Q).obj X))=𝟙 _:=
 h.lower.map_id _
variable {G:C ⥤ D}
variable {E:Type u''} [Category.{v''} E] [Abelian E]
  {P'':ObjectProperty E} [P''.IsSerreClass]
  {K:D ⥤ E} (h':Descends P' P'' K)
end Descends
variable {P P'} {F:C ⥤ D} {G:D ⥤ C}
variable (hF:Descends P P' F) (hG:Descends P' P G) (adj:F ⊣ G)
end BSD.SharedCat.Serre
end CurveBSD
end
section
universe v v' v'' u u' u''
open CategoryTheory
namespace CurveBSD.BSD.SharedCat
open CategoryTheory Limits
variable {C:Type u} [Category.{v} C] {D:Type u'} [Category.{v'} D]
variable {E:Type u''} [Category.{v''} E]
structure MapPart (obj:C → D) where
 map {X Y}:(X ⟶ Y) → (obj X ⟶ obj Y)
 map_id (X):map (𝟙 X)=𝟙 _
 map_comp {X Y Z} (f:X ⟶ Y) (g:Y ⟶ Z):map (f ≫ g)=map f ≫ map g
def MapPart.functor {obj:C → D} (m:MapPart obj):C ⥤ D:=
 { m with obj }
private def part (F:C ⥤ D):MapPart F.obj:=
 ⟨F.map,F.map_id,F.map_comp⟩
namespace StrictLocalization
variable (Q:C ⥤ D) {W:MorphismProperty C} [Q.IsLocalization W]
variable (hQ:Function.Bijective Q.obj)
variable (F:C ⥤ E) (hF:W.IsInvertedBy F)
variable (obj:D → E) (e : ∀ X,obj (Q.obj X)=F.obj X)
include hF hQ e
lemma exists_lift : ∃ m:MapPart obj,Q ⋙ m.functor=F:=by
 let G:=Localization.lift F hF Q
 let α:Q ⋙ G ≅ F:=Localization.fac F hF Q
 obtain ⟨i,hi⟩:=(Equiv.piCongrLeft' (fun Y => G.obj Y ≅ obj Y)
  (Equiv.ofBijective Q.obj hQ).symm).surjective
   (fun X => α.app X ≪≫ eqToIso (e X).symm)
 have hi' (X):i (Q.obj X)=α.app X ≪≫ eqToIso (e X).symm:=congrFun hi X
 refine ⟨part (G.copyObj obj i),CategoryTheory.Functor.ext e ?_⟩
 intro X Y f
 change (i (Q.obj X)).inv ≫ G.map (Q.map f) ≫ (i (Q.obj Y)).hom =
  eqToHom (e X) ≫ F.map f ≫ eqToHom (e Y).symm
 rw [hi',hi']
 change (eqToHom (e X) ≫ α.inv.app X) ≫ (Q ⋙ G).map f ≫ α.hom.app Y ≫
  eqToHom (e Y).symm=_
 rw [Category.assoc,α.hom.naturality_assoc,Iso.inv_hom_id_app_assoc]
def lift:D ⥤ E:=
 (exists_lift Q hQ F hF obj e).choose.functor
lemma fac:Q ⋙ lift Q hQ F hF obj e=F:=
 (exists_lift Q hQ F hF obj e).choose_spec
lemma lift_map {X Y:C} (f:X ⟶ Y):
  (lift Q hQ F hF obj e).map (Q.map f)=eqToHom (e X) ≫ F.map f ≫ eqToHom (e Y).symm:=
 Functor.congr_hom (fac Q hQ F hF obj e) f
def facIso:Q ⋙ lift Q hQ F hF obj e ≅ F:=
 NatIso.ofComponents (fun X => eqToIso (e X)) (by
  intro X Y f
  change (lift Q hQ F hF obj e).map (Q.map f) ≫ eqToHom (e Y)=eqToHom (e X) ≫ F.map f
  erw [lift_map,Category.assoc,Category.assoc,eqToHom_trans,eqToHom_refl,Category.comp_id]
  rfl)
omit hF hQ e
variable (W)
include W
lemma naturality (G H:D ⥤ E) (α : ∀ X:C,G.obj (Q.obj X) ⟶ H.obj (Q.obj X))
  (h : ∀ {X Y:C} (f:X ⟶ Y),G.map (Q.map f) ≫ α Y=α X ≫ H.map (Q.map f))
  {X Y:C} (f:Q.obj X ⟶ Q.obj Y):
  G.map f ≫ α Y=α X ≫ H.map f:=by
 let a:Q ⋙ G ⟶ Q ⋙ H:=⟨α,fun _ _ f => h f⟩
 let ff:=Localization.fullyFaithfulWhiskeringLeft Q W E
 let b:G ⟶ H:=ff.preimage a
 have hb (X):b.app (Q.obj X)=α X:=
  NatTrans.congr_app (ff.map_preimage a) X
 rw [← hb, ← hb]
 exact b.naturality _
end StrictLocalization
namespace Serre
variable [Abelian C]
structure Model (P:ObjectProperty C) [P.IsSerreClass] {A:Type u'} (e:C ≃ A) where
 cat:Category.{max u v} A
 ab:Abelian A
 maps:MapPart e
 isLocalization:maps.functor.IsLocalization P.isoModSerre
 additive:maps.functor.Additive
variable (P:ObjectProperty C) [P.IsSerreClass]
private lemma nonempty_model_aux {A:Type u'} [cat:Category.{max u v} A]
  (e:C ≃ A) (s:A ≌ (P.isoModSerre.Localization)) (i : ∀ X,(P.isoModSerre.Q).obj X ≅ s.functor.obj (e X)):
  Nonempty (Model P e):=by
 let t (X):((P.isoModSerre.Q) ⋙ s.inverse).obj X ≅ e X:=
  s.inverse.mapIso (i X) ≪≫ s.unitIso.symm.app _
 let F:=((P.isoModSerre.Q) ⋙ s.inverse).copyObj e t
 have h:F.IsLocalization (P.isoModSerre):=
  .of_equivalence_target (P.isoModSerre.Q) (P.isoModSerre) F s.symm (((P.isoModSerre.Q) ⋙ s.inverse).isoCopyObj e t)
 let:=Localization.preadditive F (P.isoModSerre)
 have ha:=Localization.functor_additive F (P.isoModSerre)
 exact ⟨⟨cat,ObjectProperty.SerreClassLocalization.abelian F P,part F,h,ha⟩⟩
lemma nonempty_model {A:Type u'} (e:C ≃ A):Nonempty (Model P e):=by
 let f:=e.symm.trans (Localization.Construction.objEquiv (P.isoModSerre))
 have:(inducedFunctor f).IsEquivalence:=by
  have:(inducedFunctor f).EssSurj:=
   ⟨fun Y => ⟨f.symm Y,⟨eqToIso (f.apply_symm_apply Y)⟩⟩⟩
  exact {}
 exact nonempty_model_aux P (A:=InducedCategory (P.isoModSerre.Localization) f) e (inducedFunctor f).asEquivalence
  fun X => (P.isoModSerre.Q).mapIso (eqToIso (e.symm_apply_apply X).symm)
noncomputable def model {A:Type u'} (e:C ≃ A):Model P e:=
 Classical.choice (nonempty_model P e)
end Serre
namespace StrictLocalization
section
variable [Preadditive C] [Preadditive D] [Preadditive E]
instance (Q:C ⥤ D) {W:MorphismProperty C} [Q.IsLocalization W]
  [W.HasLeftCalculusOfFractions] [Q.Additive] (hQ:Function.Bijective Q.obj)
  (F:C ⥤ E) [F.Additive] (hF:W.IsInvertedBy F)
  (obj:D → E) (e : ∀ X,obj (Q.obj X)=F.obj X):
  (lift Q hQ F hF obj e).Additive:=by
 rw [Localization.functor_additive_iff Q W,fac]
 infer_instance
instance {W:MorphismProperty C} [W.HasLeftCalculusOfFractions]
  (F:C ⥤ E) [F.Additive] (hF:W.IsInvertedBy F):
  (Localization.Construction.lift F hF).Additive:=by
 rw [Localization.functor_additive_iff W.Q W,Localization.Construction.fac]
 infer_instance
end
variable [Abelian C] [Preadditive D] [Abelian E]
variable (Q:C ⥤ D) [Q.Additive] {P:ObjectProperty C} [P.IsSerreClass]
  [Q.IsLocalization P.isoModSerre] (hQ:Function.Bijective Q.obj)
  (F:C ⥤ E) (hF:P.isoModSerre.IsInvertedBy F)
  (obj:D → E) (e : ∀ X,obj (Q.obj X)=F.obj X)
open ObjectProperty.SerreClassLocalization
instance [PreservesFiniteLimits F]:PreservesFiniteLimits (lift Q hQ F hF obj e):=by
 rw [← preservesFiniteLimits_comp_iff Q P,fac]
 infer_instance
instance [PreservesFiniteColimits F]:PreservesFiniteColimits (lift Q hQ F hF obj e):=by
 rw [← preservesFiniteColimits_comp_iff Q P,fac]
 infer_instance
end StrictLocalization
end CurveBSD.BSD.SharedCat
end
end
namespace CurveBSD.BSD.Common.Regular
variable (R M:Type) [CommRing R] [AddCommGroup M] [Module R M] [Module.FinitePresentation R M]
open TensorProduct
private lemma locContract (s:Submonoid R) (S:Type) [CommRing S] [Algebra R S]
  [IsLocalization s S] [Module.Invertible S (S ⊗[R] M)]:
  Function.Bijective (IsLocalizedModule.map s (mk R S _ 1) (Algebra.linearMap R S)
   (contractLeft R M)):=by
 let f:Module.Dual R M →ₗ[R] Module.Dual S (S ⊗[R] M):=
  IsLocalizedModule.mapExtendScalars s (mk R S M 1) (Algebra.linearMap R S) S
 have hf:IsBaseChange S f:=
  (isLocalizedModule_iff_isBaseChange s S f).mp
   (Module.FinitePresentation.isLocalizedModule_mapExtendScalars ..)
 let e:=(AlgebraTensorModule.distribBaseChange R S (Module.Dual R M) M).trans
  (TensorProduct.congr hf.equiv (.refl ..))
 suffices IsLocalizedModule.map s (mk R S _ 1) (Algebra.linearMap R S)
   (contractLeft R M)=((contractLeft S _) ∘ₗ e.toLinearMap).restrictScalars R by
  rw [this]
  exact Module.Invertible.bijective.comp e.bijective
 apply IsLocalizedModule.linearMap_ext s (mk R S _ 1) (Algebra.linearMap R S)
 apply TensorProduct.ext
 ext φ x
 simp only [LinearMap.compr₂ₛₗ_apply]
 rw [LinearMap.comp_apply,IsLocalizedModule.map_apply]
 simp [e,AlgebraTensorModule.distribBaseChange_tmul,hf.equiv_tmul]
 exact (IsLocalizedModule.map_apply s (mk R S M 1) (Algebra.linearMap R S) φ x).symm
lemma invertible_of_maximal
  (h : ∀ (p:Ideal R) [p.IsMaximal],
   Module.Invertible (Localization.AtPrime p) (Localization.AtPrime p ⊗[R] M)):
  Module.Invertible R M:=by
 constructor
 exact bijective_of_isLocalized_maximal _
  (fun p _ => mk R (Localization.AtPrime p) _ 1)
  _ (fun p _ => Algebra.linearMap R (Localization.AtPrime p))
  _ (fun p _ => locContract ..)
end CurveBSD.BSD.Common.Regular
noncomputable section
namespace CurveBSD.BSD.Common.Intersection
section
namespace Normalization
variable {K:Type} [Field K]
variable (K) in
lemma split_field_aux {L:Type} [Field L] [Algebra K L]:
  ∃ c:L →+ K,c 1=1 ∧ ∀ a b,c (algebraMap K L a*b)=a*c b:=by
 obtain ⟨c,h⟩:=(Algebra.linearMap K L).exists_leftInverse_of_injective
  (LinearMap.ker_eq_bot.mpr (algebraMap K L).injective)
 refine ⟨c.toAddMonoidHom, ?_, ?_⟩
 · simpa using LinearMap.congr_fun h 1
 · intro a b
   exact Algebra.smul_def a b ▸ c.map_smul a b
variable (K) in
lemma split_field (p n:ℕ) [ExpChar K p]:
  ∃ c:K →+ K,c 1=1 ∧ ∀ a b,c (a^p^n*b)=a*c b:=
 @split_field_aux K _ K _ (iterateFrobenius K p n).toAlgebra
variable (K) in
open MvPolynomial in
lemma split_mvp (σ:Type) (p n:ℕ) [ExpChar K p]:
  ∃ c:MvPolynomial σ K →+ MvPolynomial σ K,c 1=1 ∧
   ∀ a b,c (a^p^n*b)=a*c b:=by
 classical
 have pos:=expChar_pow_pos K p n
 have le (x y:σ →₀ ℕ):p^n•x≤p^n•y ↔ x≤y:=by
  simp [Finsupp.le_def,Nat.mul_le_mul_left_iff pos]
 have inj:Function.Injective (fun x:σ →₀ ℕ => p^n•x):=by
  intro x y h
  exact le_antisymm ((le ..).mp h.le) ((le ..).mp h.ge)
 obtain ⟨f,one,mul⟩:=split_field K p n
 let g (a:MvPolynomial σ K):MvPolynomial σ K:=AddMonoidAlgebra.ofCoeff
  (Finsupp.mapRange f (map_zero _) <| Finsupp.comapDomain _ (AddMonoidAlgebra.coeff a) inj.injOn)
 have hg (a) (x):AddMonoidAlgebra.coeff (g a) x=f (AddMonoidAlgebra.coeff a (p^n•x)):=by rfl
 let c:MvPolynomial σ K →+ MvPolynomial σ K:=
  { toFun:=g
    map_zero':=by ext; simp [hg]
    map_add':=by intros; ext; simp [hg] }
 have hc (a) (x):AddMonoidAlgebra.coeff (c a) x=f (AddMonoidAlgebra.coeff a (p^n•x)):=hg a x
 refine ⟨c, ?_, ?_⟩
 · ext x
   have:0=p^n•x ↔ 0=x:=by simpa using (inj.eq_iff (a:=0) (b:=x))
   simp [hc,coeff_one,this,apply_ite f,one]
 intro a b
 induction a using MvPolynomial.induction_on' with
 | add a a' ha ha' =>
   rw [add_pow_expChar_pow,add_mul,map_add,ha,ha',add_mul]
 | monomial x a =>
   ext y
   have sub:p^n•y-p^n•x=p^n•(y-x):=by
    ext; simp [Nat.mul_sub]
   rw [monomial_pow,hc,coeff_monomial_mul',coeff_monomial_mul',hc]
   simp [le,apply_ite f,sub,mul]
section Field
variable (R E L:Type) [CommRing R] [IsDomain R]
 [Field E] [Field L] [Algebra R E] [IsFractionRing R E]
 [Algebra R L] [Algebra E L] [IsScalarTower R E L] [FiniteDimensional E L]
include E
lemma exists_functional [IsIntegrallyClosed R] (p:ℕ) [ExpChar R p]
  (split : ∀ n:ℕ, ∃ c:R →+ R,c 1=1 ∧ ∀ a b,c (a^p^n*b)=a*c b):
  ∃ f:integralClosure R L →ₗ[R] R,f 1≠0:=by
 let S:=separableClosure E L
 have:IsScalarTower R S L:=IsScalarTower.of_algebraMap_eq (by
  intro x
  rw [IsScalarTower.algebraMap_apply R E L,IsScalarTower.algebraMap_apply R E S,
   IsScalarTower.algebraMap_apply E S L])
 have inj:=IsFractionRing.injective R E
 have:=expChar_of_injective_ringHom inj p
 have:ExpChar S p:=expChar_of_injective_ringHom (algebraMap E S).injective p
 let n:=IsPurelyInseparable.exponent S L
 let g:=IsPurelyInseparable.iterateFrobenius S L p (n:=n) le_rfl
 let tr:=Algebra.trace E S
 obtain ⟨x,hx:tr x=1⟩:=Algebra.trace_surjective E S 1
 obtain ⟨d,hne,hd⟩:=exists_integral_multiples R E {x}
 let b:=d^p^n•x
 have hb:IsIntegral R b:=by
  unfold b
  obtain ⟨k,hk⟩:=Nat.exists_eq_succ_of_ne_zero (expChar_pow_pos R p n).ne'
  rw [hk,pow_succ,mul_smul]
  exact (hd x (by simp)).smul _
 let C:=integralClosure R L
 have hint (y:C):IsIntegral R (g (y:L)):=by
  apply (isIntegral_algebraMap_iff (A:=S) (B:=L)).mp
  unfold g
  rw [IsPurelyInseparable.algebraMap_iterateFrobenius]
  exact (show IsIntegral R (y:L) from y.property).pow _
 have (y:C) : ∃ z,algebraMap R E z=tr (g y*b):=
  IsIntegrallyClosed.isIntegral_iff.mp <| Algebra.isIntegral_trace <| (hint y).mul hb
 choose val hval using this
 have smul (r:R) (y:C):val (r•y)=r^p^n*val y:=by
  have aux:g (algebraMap R L r)=algebraMap R S (r^p^n):=by
   rw [IsScalarTower.algebraMap_apply R S L,map_pow]
   exact IsPurelyInseparable.iterateFrobenius_algebraMap ..
  apply inj
  rw [hval,map_mul (algebraMap R E),hval]
  change tr (g (r•(y:L))*b)=_
  rw [Algebra.smul_def,map_mul g,aux,mul_assoc, ← Algebra.smul_def,
   tr.map_smul_of_tower,Algebra.smul_def]
 obtain ⟨c,onec,mulc⟩:=split n
 let f:C →ₗ[R] R:=
  { toFun:=fun y => c (val y)
    map_add':=by
     intro x y
     rw [← map_add]
     congr 1
     apply inj
     simp [hval,add_mul]
    map_smul':=by
     intro r y
     rw [smul,mulc]
     rfl }
 refine ⟨f, ?_⟩
 have e:val 1=d^p^n*1:=by
  apply inj
  rw [hval]
  change tr (g 1*(d^p^n•x))=_
  rw [map_one,one_mul,tr.map_smul_of_tower,hx]
  simp [Algebra.smul_def]
 change c (val 1)≠0
 rwa [e,mulc,onec,mul_one]
lemma finite_of_functional [IsNoetherianRing R]
  (h : ∃ f:integralClosure R L →ₗ[R] R,f 1≠0):
  Module.Finite R (integralClosure R L):=by
 obtain ⟨f,hf⟩:=h
 obtain ⟨s,b,hb⟩:=FiniteDimensional.exists_is_basis_integral R E L
 let c (i:s):integralClosure R L:=⟨b i,hb i⟩
 apply Module.Finite.of_injective (LinearMap.pi fun i => f ∘ₗ LinearMap.mulRight R (c i))
 refine (injective_iff_map_eq_zero _).mpr fun x hx => ?_
 have hz (i):f (x*c i)=0:=congrFun hx i
 apply Subtype.ext
 change (x:L)=0
 by_contra hn
 let y:=(x:L)⁻¹
 obtain ⟨d,hd⟩:=IsLocalization.exist_integer_multiples_of_finite
  (nonZeroDivisors R) (b.repr y)
 choose a ha using hd
 have sy:(d:R)•y = ∑ i,a i•b i:=by
  calc (d:R)•y
   _=(d:R)•(∑ i,(b.repr y) i•b i):=by rw [b.sum_repr]
   _=_:=by
    rw [Finset.smul_sum]
    simp_rw [← smul_assoc, ← ha,algebraMap_smul]
 have e:(d:R)•1=x * ∑ i,a i•c i:=by
  apply Subtype.ext
  simpa [c] using (show (d:R)•(1:L)=(x:L) * ∑ i,a i•b i from by
   rw [← sy,mul_smul_comm,mul_inv_cancel₀ hn])
 apply mul_ne_zero (nonZeroDivisors.ne_zero d.prop) hf
 rw [← smul_eq_mul, ← map_smul,e]
 simp [Finset.mul_sum,hz]
end Field
lemma finite_of_tower (R A L:Type) [CommRing R] [CommRing A] [Field L]
  [Algebra R A] [Algebra A L] [Algebra R L] [IsScalarTower R A L]
  [Algebra.IsIntegral R A] (h:Module.Finite R (integralClosure R L)):
  Module.Finite A (integralClosure A L):=by
 let f:integralClosure R L →ₗ[R] integralClosure A L:=
  { toFun:=fun x => ⟨x,IsIntegral.tower_top (show IsIntegral R (x:L) from x.property)⟩
    map_add':=by intros; rfl
    map_smul':=by intros; rfl }
 have surj:Function.Surjective f:=by
  intro x
  exact ⟨⟨x,isIntegral_trans _ (show IsIntegral A (x:L) from x.property)⟩,rfl⟩
 have:=Module.Finite.of_surjective f surj
 exact .of_restrictScalars_finite R _ _
variable (K)
lemma finite_standard (A:Type) [CommRing A] [IsDomain A] [Algebra K A]
  [Algebra.FiniteType K A]:
  Module.Finite A (integralClosure A (FractionRing A)):=by
 obtain ⟨n,g,inj,hg⟩:=exists_finite_inj_algHom_of_fg K A
 let R:=MvPolynomial (Fin n) K
 let:Algebra R A:=g.toRingHom.toAlgebra
 have:FaithfulSMul R A:=(faithfulSMul_iff_algebraMap_injective ..).mpr inj
 have:Module.Finite R A:=hg
 apply finite_of_tower R
 let:=FractionRing.liftAlgebra R (FractionRing A)
 obtain ⟨p,_⟩:=ExpChar.exists K
 apply finite_of_functional R (FractionRing R)
 exact exists_functional R (FractionRing R) _ p (fun m => split_mvp K (Fin n) p m)
end Normalization
lemma finite_normalization (K A L:Type) [Field K] [CommRing A] [Field L]
  [Algebra K A] [Algebra.FiniteType K A] [Algebra A L] [IsFractionRing A L]:
  Module.Finite A (integralClosure A L):=by
 have:IsDomain A:=Function.Injective.isDomain _ (IsFractionRing.injective A L)
 have:=Normalization.finite_standard K A
 have:IsNoetherianRing A:=Algebra.FiniteType.isNoetherianRing K A
 let e:=IsLocalization.algEquiv (nonZeroDivisors A) L (FractionRing A)
 exact Module.Finite.of_injective
  (show integralClosure A L →ₗ[A] integralClosure A (FractionRing A) from
   { toFun:=fun x => ⟨e x,IsIntegral.map e
      (show IsIntegral A (x:L) from x.property)⟩
     map_add':=fun x y => Subtype.ext (e.map_add x y)
     map_smul':=fun a x => Subtype.ext (map_smul e a (x:L)) })
  (fun x y h => Subtype.ext <| e.injective (congrArg Subtype.val h))
end
section
namespace LinSys
variable {K F:Type} [Field K] [Field F] [Algebra K F]
def Dominated (V:LinSys K F) (x:F):Prop:=
 ∀ v:ValuationSubring F,(∀ z:K,algebraMap K F z∈v) →
  ∃ y∈V.space,v.valuation x≤v.valuation y
open Polynomial
def reesRing (V:LinSys K F):Subalgebra K F[X]:=
 Algebra.adjoin K ↑(V.space.map ((monomial 1).restrictScalars K))
instance (V:LinSys K F):Algebra.FiniteType K V.reesRing:=by
 rw [← Subalgebra.fg_iff_finiteType]
 obtain ⟨s,hs⟩:=V.fg.map ((monomial 1).restrictScalars K)
 exact ⟨s,by rw [reesRing, ← hs,Algebra.adjoin_span]⟩
variable {V:LinSys K F}
lemma monomial_mem_reesRing {n:ℕ} {x:F} (hx:x∈(V^n).space):
  monomial n x∈V.reesRing:=by
 induction n generalizing x with
 | zero =>
   rw [pow_zero] at hx
   obtain ⟨z,rfl⟩:=Submodule.mem_one.mp hx
   simpa [Polynomial.algebraMap_apply] using V.reesRing.algebraMap_mem z
 | succ n ih =>
   rw [pow_succ,space_mul] at hx
   refine Submodule.mul_induction_on (C:=fun x => monomial (n+1) x∈V.reesRing) hx ?_ ?_
   · intro x hx y hy
     rw [← monomial_mul_monomial]
     exact mul_mem (ih hx) (Algebra.subset_adjoin ⟨y,hy,rfl⟩)
   · intro x y hx hy; rw [map_add]; exact add_mem hx hy
lemma coeff_mem_of_mem_reesRing {f:F[X]} (hf:f∈V.reesRing) (n:ℕ):
  f.coeff n∈(V^n).space:=by
 unfold reesRing at hf
 induction hf using Algebra.adjoin_induction generalizing n with
 | mem x hx =>
   obtain ⟨y,hy,rfl⟩:=hx
   change (monomial 1 y).coeff n∈_
   rw [coeff_monomial,Finsupp.single_apply]
   split
   · subst n; rwa [pow_one]
   · exact zero_mem _
 | algebraMap r =>
   rw [Polynomial.algebraMap_apply,coeff_C]
   split
   · subst n
     rw [pow_zero]
     exact Submodule.mem_one.mpr ⟨r,rfl⟩
   · exact zero_mem _
 | add x y _ _ hx hy =>
   rw [coeff_add]
   exact add_mem (hx _) (hy _)
 | mul x y _ _ hx hy =>
   rw [coeff_mul]
   apply Submodule.sum_mem
   intro ij hij
   rw [← Finset.mem_antidiagonal.mp hij,pow_add]
   exact Submodule.mul_mem_mul (hx _) (hy _)
lemma Full.isFractionRing (h:V.Full):
  IsFractionRing V.reesRing (FractionRing F[X]):=by
 let R:=V.reesRing
 let L:=FractionRing F[X]
 let i:=algebraMap F[X] L
 have inj:Function.Injective (algebraMap R L):=by
  rw [IsScalarTower.algebraMap_eq R F[X] L]
  exact (IsFractionRing.injective F[X] L).comp Subtype.val_injective
 let j:FractionRing R →+* L:=IsFractionRing.lift inj
 let S:=j.fieldRange
 have mem (n:ℕ) (x:F) (hx:x∈(V^n).space):i (monomial n x)∈S:=by
  let t:R:=⟨_,monomial_mem_reesRing hx⟩
  refine ⟨algebraMap R (FractionRing R) t, ?_⟩
  unfold j
  rw [IsFractionRing.lift_algebraMap,IsScalarTower.algebraMap_apply R F[X] L]
  rfl
 have mem' (f:F[X]):i f∈S:=by
  induction f using Polynomial.induction_on' with
  | add f g hf hg => rw [map_add]; exact S.add_mem hf hg
  | monomial n x =>
    obtain ⟨b,hb,hb0⟩:=(V^n).exists_ne
    obtain ⟨m,a,ha,ha0,hax⟩:=h.exists_den (x/b)
    have nz:i (monomial m a)≠0:=
     (map_ne_zero_iff i (IsFractionRing.injective F[X] L)).mpr
      (mt (monomial_eq_zero_iff ..).mp ha0)
    rw [← mul_div_cancel_right₀ (i (monomial n x)) nz, ← map_mul,monomial_mul_monomial]
    refine S.div_mem (mem _ _ ?_) (mem m a ha)
    rw [show x*a=b*(a*(x/b)) from by field_simp,pow_add]
    exact Submodule.mul_mem_mul hb hax
 let j':FractionRing R →ₐ[R] L:={ j with commutes':=IsFractionRing.lift_algebraMap inj }
 refine IsFractionRing.of_algEquiv (AlgEquiv.ofBijective j' ⟨j'.injective,fun z => ?_⟩)
 change z∈S
 obtain ⟨f,g,_,rfl⟩:=IsFractionRing.div_surjective F[X] z
 exact S.div_mem (mem' f) (mem' g)
lemma integral_of_valuations {R L:Type} [CommRing R] [Field L] [Algebra R L] (x:L)
  (h : ∀ v:ValuationSubring L,(∀ r:R,algebraMap R L r∈v) → x∈v):
  IsIntegral R x:=by
 change x∈(integralClosure R L).toSubring
 by_contra hx
 obtain ⟨v,hv,hn⟩:=Subring.exists_le_valuationSubring_of_isIntegrallyClosedIn hx
 exact hn (h v fun r => hv ((integralClosure R L).algebraMap_mem r))
lemma integral_monomial (n:ℕ) (x:F) (hx:(V^n).Dominated x):
  IsIntegral V.reesRing (algebraMap F[X] (FractionRing F[X]) (monomial n x)):=by
 let R:=V.reesRing
 let L:=FractionRing F[X]
 let i:=algebraMap F[X] L
 apply integral_of_valuations
 intro v hv
 have h (f:F[X]) (hf:f∈R):i f∈v:=by
  have:=hv ⟨f,hf⟩
  rwa [IsScalarTower.algebraMap_apply V.reesRing F[X] L] at this
 let w:=v.comap (i.comp C)
 have hw (z:K):algebraMap K F z∈w:=h _
  (by simpa [Polynomial.algebraMap_apply] using R.algebraMap_mem z)
 obtain ⟨y,hy,hle⟩:=hx w hw
 obtain ⟨a,rfl⟩:=(w.valuation_le_iff ..).mp hle
 rw [← C_mul_monomial,map_mul]
 exact v.mul_mem _ _ a.property (h _ (monomial_mem_reesRing hy))
lemma exists_conductor (R L:Type) [CommRing R] [Field L] [Algebra R L]
  [IsFractionRing R L] [Module.Finite R (integralClosure R L)]:
  ∃ a:R,a≠0 ∧ ∀ x:L,IsIntegral R x → IsLocalization.IsInteger R (a•x):=by
 have fg:(integralClosure R L).toSubmodule.FG:=Module.Finite.iff_fg.mp
  (inferInstanceAs (Module.Finite R (integralClosure R L)))
 obtain ⟨s,hs⟩:=fg
 obtain ⟨a,ha⟩:=IsLocalization.exist_integer_multiples_of_finset (nonZeroDivisors R) s
 refine ⟨a, ?_, ?_⟩
 · have:IsDomain R:=Function.Injective.isDomain _ (IsFractionRing.injective R L)
   exact nonZeroDivisors.ne_zero a.prop
 intro x hx
 change x∈(integralClosure R L).toSubmodule at hx
 rw [← hs] at hx
 induction hx using Submodule.span_induction with
 | mem x hx => exact ha x hx
 | zero => exact ⟨0,by simp⟩
 | add x y _ _ hx hy =>
   rw [smul_add]
   exact IsLocalization.isInteger_add hx hy
 | smul r y _ hy =>
   rw [smul_comm]
   exact IsLocalization.isInteger_smul hy
lemma Full.exists_bound (h:V.Full):
  ∃ a:Fˣ, ∃ m:ℕ, ∀ n:ℕ, ∀ x,(V^n).Dominated x →
   (a:F)*x∈(V^(m+n)).space:=by
 have:=h.isFractionRing
 let R:=V.reesRing
 let L:=FractionRing F[X]
 have:=finite_normalization K R L
 obtain ⟨p,hp,cond⟩:=exists_conductor R L
 have hp':(p:F[X])≠0:=fun h => hp (Subtype.ext h)
 let m:=(p:F[X]).natDegree
 refine ⟨Units.mk0 (p.val.coeff m) (leadingCoeff_ne_zero.mpr hp'),m,?_⟩
 intro n x hx
 obtain ⟨q,hq⟩:=cond _ (integral_monomial n x hx)
 have e:(q:F[X])=p.val*monomial n x:=by
  apply IsFractionRing.injective F[X] L
  rw [map_mul]
  simpa only [Algebra.smul_def,IsScalarTower.algebraMap_apply R F[X] L] using! hq
 change p.val.coeff m*x∈_
 rw [← coeff_mul_monomial p.val n, ← e]
 exact coeff_mem_of_mem_reesRing q.prop _
end LinSys
open LinSys
lemma rr_finite_impl (K F:Type) [Field K] [Field F] [Algebra K F] [Algebra.EssFiniteType K F]
  (V:Submodule K F) [Module.Finite K V]:
  ∃ W:Submodule K F,Module.Finite K W ∧
   ∀ x,(∀ v:ValuationSubring F,(∀ z:K,algebraMap K F z∈v) →
    ∃ y∈V,v.valuation x≤v.valuation y) → x∈W:=by
 obtain ⟨U,hU⟩:=exists_full K F
 let W:LinSys K F:=
  ⟨U.space⊔V,U.fg.sup (Module.Finite.iff_fg.mp inferInstance),
   ne_bot_of_le_ne_bot U.ne le_sup_left⟩
 have hw:W.Full:=hU.mono (show U.space≤U.space⊔V from le_sup_left)
 have le:V≤W.space:=le_sup_right
 obtain ⟨a,m,h⟩:=hw.exists_bound
 refine ⟨(line K a⁻¹*W^(m+1)).space,inferInstance, ?_⟩
 intro x hx
 rw [mem_line_mul]
 refine ⟨a.val*x,h 1 x ?_,by simp⟩
 rw [pow_one]
 intro v hv
 obtain ⟨y,hy,hxy⟩:=hx v hv
 exact ⟨y,le hy,hxy⟩
end
section
lemma rr_finite (K F:Type) [Field K] [Field F] [Algebra K F] [Algebra.EssFiniteType K F]
  (V:Submodule K F) [Module.Finite K V]:
  ∃ W:Submodule K F,Module.Finite K W ∧
   ∀ x,(∀ v:ValuationSubring F,(∀ z:K,algebraMap K F z∈v) →
    ∃ y∈V,v.valuation x≤v.valuation y) → x∈W:=by
 exact rr_finite_impl K F V
end
end Intersection
namespace FrameGrid
namespace Side
variable {E I J:Type} [AddCommGroup J] {idx:E → I} {proj:E → J}
 (s:Side idx proj) {x y:E} {i:I}
variable {ι:Type} [Fintype ι]
@[simp] theorem val_coord (h:idx x=i):(s.coord i x).val=x:=by
 rw [coord,dite_eq_left h]
@[simp] theorem coord_val (u:s.Slice i):s.coord i u.val=u:=
 Slice.ext (s.val_coord u.eq)
lemma coord_of_ne (h:idx x≠i):s.coord i x=0:=by rw [coord,dite_eq_right h]
lemma ext (h:idx x=idx y) (e : ∀ i,s.coord i x=s.coord i y):x=y:=by
 rw [← s.val_coord h,e,s.val_coord rfl]
lemma ext_at (i) (hx:idx x=i) (hy:idx y=i) (e:s.coord i x=s.coord i y):x=y:=by
 rw [← s.val_coord hx,e,s.val_coord hy]
@[simp] theorem coord_zero (i j):s.coord i (s.zero j)=0:=by
 by_cases h:j=i
 · subst j; exact s.coord_val 0
 · exact s.coord_of_ne (by rwa [s.idx_zero])
@[simp] theorem coord_add (i) (h:idx x=idx y):
  s.coord i (s.add x y)=s.coord i x+s.coord i y:=by
 by_cases e:idx x=i
 · apply Side.Slice.ext
   rw [s.val_coord ((s.idx_add h).trans e),val_add,s.val_coord e,s.val_coord (h.symm.trans e)]
 · simp [s.coord_of_ne,idx_add,h,show idx y≠i by rwa [← h]]
@[simp] theorem coord_neg (i x):s.coord i (s.neg x) = -s.coord i x:=by
 by_cases e:idx x=i
 · apply Side.Slice.ext
   rw [s.val_coord ((s.idx_neg x).trans e),val_neg,s.val_coord e]
 · simp [s.coord_of_ne,idx_neg,e]
lemma idx_mul (n x):idx (s.mul n x)=idx x:=Slice.eq _
lemma idx_sum (i) (x:ι → E):idx (s.sum i x)=i:=Slice.eq _
@[simp] theorem coord_mul (i n x):s.coord i (s.mul n x)=n•s.coord i x:=by
 by_cases e:idx x=i
 · subst i; exact s.coord_val _
 · simp [s.coord_of_ne,idx_mul,e]
lemma coord_sum_at (i) (x:ι → E):s.coord i (s.sum i x) = ∑ j,s.coord i (x j):=s.coord_val _
@[simp] theorem coord_sum (i) {i'} {x:ι → E} (h : ∀ j,idx (x j)=i'):
  s.coord i (s.sum i' x) = ∑ j,s.coord i (x j):=by
 by_cases e:i'=i
 · subst i; exact s.coord_sum_at _ _
 · simp [s.coord_of_ne,idx_sum,h,e]
@[simp] theorem val_zsmul (n:ℤ) (u:s.Slice i):(n•u).val=s.mul n u.val:=by
 refine s.ext_at i (Slice.eq _) ((s.idx_mul ..).trans u.eq) ?_
 rw [coord_mul,coord_val,coord_val]
@[simp] theorem val_sum (u:ι → s.Slice i):(∑ j,u j).val=s.sum i (fun j => (u j).val):=by
 simp [sum]
@[simp] theorem val_nsmul (n:ℕ) (u:s.Slice i):(n•u).val=s.mul n u.val:=by
 rw [← val_zsmul,natCast_zsmul]
@[simp] theorem add_zero_of (h:idx x=i):s.add x (s.zero i)=x:=h ▸ s.rightIdentity x
@[simp] theorem zero_add_of (h:idx x=i):s.add (s.zero i) x=x:=by
 rw [s.comm ((s.idx_zero i).trans h.symm),s.add_zero_of h]
lemma add_self_eq (x) (h:s.add x x=x):x=s.zero (idx x):=by
 refine s.ext (s.idx_zero _).symm (fun i => ?_)
 have:=congrArg (s.coord i) h
 rw [coord_add _ _ rfl] at this
 exact (add_right_cancel (this.trans (zero_add _).symm)).trans (s.coord_zero ..).symm
lemma proj_zero (i):proj (s.zero i)=0:=by
 apply add_right_cancel (b:=proj (s.zero i))
 rw [← s.proj_add rfl,add_zero_of _ (s.idx_zero i),zero_add]
def projHom (i):s.Slice i →+ J where
 toFun u:=proj u.val
 map_zero':=s.proj_zero i
 map_add' u v:=s.proj_add (u.eq.trans v.eq.symm)
@[simp] theorem projHom_apply (u:s.Slice i):s.projHom i u=proj u.val:=rfl
lemma proj_neg (x):proj (s.neg x) = -proj x:=
 map_neg (s.projHom (idx x)) ⟨x,rfl⟩
lemma proj_mul (n x):proj (s.mul n x)=n•proj x:=by
 simpa only [projHom_apply,val_zsmul] using map_zsmul (s.projHom (idx x)) n ⟨x,rfl⟩
lemma proj_sum {x:ι → E} (h : ∀ j,idx (x j)=i):
  proj (s.sum i x) = ∑ j,proj (x j):=by
 simpa only [projHom_apply,val_sum] using map_sum (s.projHom i) (fun j => ⟨x j,h j⟩) Finset.univ
@[simp] theorem mul_zero (n i):s.mul n (s.zero i)=s.zero i:=by
 apply s.ext <;> simp [idx_mul]
@[simp] theorem zero_mul (x):s.mul 0 x=s.zero (idx x):=by
 apply s.ext <;> simp [idx_mul,idx_zero]
@[simp] theorem one_mul (x):s.mul 1 x=x:=by apply s.ext <;> simp [idx_mul]
lemma mul_add (n) (h:idx x=idx y):
  s.mul n (s.add x y)=s.add (s.mul n x) (s.mul n y):=by
 apply s.ext <;> simp [idx_mul,idx_add,h,zsmul_add]
@[simp] theorem neg_mul (n x):s.mul (-n) x=s.neg (s.mul n x):=by
 apply s.ext <;> simp [idx_mul,idx_neg]
end Side
variable {R A B:Type} [CommRing R] [AddCommGroup A] [AddCommGroup B]
 (P:FrameGrid R A B) {x y:P.E} {a:A} {b:B} {ι:Type} [Fintype ι]
@[simp] theorem fst_h_zero (b):P.fst (P.h.zero b)=0:=P.h.proj_zero b
@[simp] theorem snd_h_zero (b):P.snd (P.h.zero b)=b:=P.h.idx_zero b
@[simp] theorem fst_h_add (e:P.snd x=P.snd y):
  P.fst (P.h.add x y)=P.fst x+P.fst y:=P.h.proj_add e
@[simp] theorem snd_h_add (e:P.snd x=P.snd y):
  P.snd (P.h.add x y)=P.snd x:=P.h.idx_add e
@[simp] theorem fst_h_neg (x):P.fst (P.h.neg x) = -P.fst x:=P.h.proj_neg x
@[simp] theorem snd_h_neg (x):P.snd (P.h.neg x)=P.snd x:=P.h.idx_neg x
@[simp] theorem fst_h_mul (n x):P.fst (P.h.mul n x)=n•P.fst x:=P.h.proj_mul n x
@[simp] theorem snd_h_mul (n x):P.snd (P.h.mul n x)=P.snd x:=P.h.idx_mul n x
@[simp] theorem snd_h_val (u:P.h.Slice b):P.snd u.val=b:=u.eq
@[simp] theorem snd_v_zero (a):P.snd (P.v.zero a)=0:=P.v.proj_zero a
@[simp] theorem fst_v_zero (a):P.fst (P.v.zero a)=a:=P.v.idx_zero a
@[simp] theorem snd_v_add (e:P.fst x=P.fst y):
  P.snd (P.v.add x y)=P.snd x+P.snd y:=P.v.proj_add e
@[simp] theorem fst_v_add (e:P.fst x=P.fst y):
  P.fst (P.v.add x y)=P.fst x:=P.v.idx_add e
@[simp] theorem snd_v_neg (x):P.snd (P.v.neg x) = -P.snd x:=P.v.proj_neg x
@[simp] theorem fst_v_neg (x):P.fst (P.v.neg x)=P.fst x:=P.v.idx_neg x
@[simp] theorem snd_v_mul (n x):P.snd (P.v.mul n x)=n•P.snd x:=P.v.proj_mul n x
@[simp] theorem fst_v_mul (n x):P.fst (P.v.mul n x)=P.fst x:=P.v.idx_mul n x
@[simp] theorem fst_v_val (u:P.v.Slice a):P.fst u.val=a:=u.eq
@[simp] theorem fst_h_sum {x:ι → P.E} (e : ∀ i,P.snd (x i)=b):
  P.fst (P.h.sum b x) = ∑ i,P.fst (x i):=P.h.proj_sum e
@[simp] theorem snd_h_sum (b) (x:ι → P.E):P.snd (P.h.sum b x)=b:=P.h.idx_sum ..
@[simp] theorem fst_smul_eq (r:Rˣ) (x):P.fst (r•x)=P.fst x:=P.fst_smul r x
@[simp] theorem snd_v_sum {x:ι → P.E} (e : ∀ i,P.fst (x i)=a):
  P.snd (P.v.sum a x) = ∑ i,P.snd (x i):=P.v.proj_sum e
@[simp] theorem fst_v_sum (a) (x:ι → P.E):P.fst (P.v.sum a x)=a:=P.v.idx_sum ..
@[simp] theorem snd_smul_eq (r:Rˣ) (x):P.snd (r•x)=P.snd x:=P.snd_smul r x
@[simp] theorem ratio_smul (h:P.fst x=P.fst y) (h':P.snd x=P.snd y):
  P.ratio x y•y=x:=by
 rw [ratio,dite_eq_left ⟨h,h'⟩]; exact (P.torsor h h').exists.choose_spec
lemma eq_ratio (r:Rˣ) (h:r•y=x):r=P.ratio x y:=by
 subst x
 exact (P.torsor (P.fst_smul ..) (P.snd_smul ..)).unique rfl (P.ratio_smul (by simp) (by simp))
@[simp] theorem ratio_smul_self (r:Rˣ) (x):P.ratio (r•x) x=r:=(P.eq_ratio r rfl).symm
@[simp] theorem ratio_self (x):P.ratio x x=1:=(P.eq_ratio _ (one_smul ..)).symm
lemma smul_injective (x):Function.Injective (fun r:Rˣ => r•(x:P.E)):=fun _ _ h => by
 simpa using congrArg (P.ratio · x) h
lemma smul_h_right (r:Rˣ) (e:P.snd x=P.snd y):
  r•P.h.add x y=P.h.add x (r•y):=by
 rw [P.h.comm e,P.smul_h _ e.symm]; exact P.h.comm (by simp [e])
lemma h_add_smul (r s:Rˣ) (e:P.snd x=P.snd y):
  P.h.add (r•x) (s•y)=(r*s)•P.h.add x y:=by
 rw [mul_smul,P.smul_h_right s e,P.smul_h _ (by simp [e])]
def h_torus (b:B):Additive Rˣ →+ P.h.Slice b where
 toFun r:=⟨r.toMul•P.h.zero b,by simp only [P.snd_smul_eq,P.snd_h_zero]⟩
 map_zero':=Side.Slice.ext (one_smul ..)
 map_add' r s:=by
  apply Side.Slice.ext
  change (r.toMul*s.toMul)•P.h.zero b=P.h.add _ _
  rw [P.h_add_smul _ _ rfl,P.h.add_zero_of (P.h.idx_zero _)]
@[simp] theorem h_torus_val (b r):(P.h_torus b r).val=r.toMul•P.h.zero b:=rfl
lemma h_coord_smul (r:Rˣ) (e:P.snd x=b):
  P.h.coord b (r•x)=P.h_torus b (.ofMul r)+P.h.coord b x:=by
 apply Side.Slice.ext
 simp [e, ← P.smul_h]
@[simp] theorem h_mul_smul (n) (r:Rˣ) (x):
  P.h.mul n (r•x)=(r^n)•P.h.mul n x:=by
 apply P.h.ext_at (P.snd x) (by simp) (by simp)
 simp [P.h_coord_smul,zsmul_add,← map_zsmul]
lemma smul_v_right (r:Rˣ) (e:P.fst x=P.fst y):
  r•P.v.add x y=P.v.add x (r•y):=by
 rw [P.v.comm e,P.smul_v _ e.symm]; exact P.v.comm (by simp [e])
lemma v_add_smul (r s:Rˣ) (e:P.fst x=P.fst y):
  P.v.add (r•x) (s•y)=(r*s)•P.v.add x y:=by
 rw [mul_smul,P.smul_v_right s e,P.smul_v _ (by simp [e])]
def v_torus (a:A):Additive Rˣ →+ P.v.Slice a where
 toFun r:=⟨r.toMul•P.v.zero a,by simp only [P.fst_smul_eq,P.fst_v_zero]⟩
 map_zero':=Side.Slice.ext (one_smul ..)
 map_add' r s:=by
  apply Side.Slice.ext
  change (r.toMul*s.toMul)•P.v.zero a=P.v.add _ _
  rw [P.v_add_smul _ _ rfl,P.v.add_zero_of (P.v.idx_zero _)]
@[simp] theorem v_torus_val (a r):(P.v_torus a r).val=r.toMul•P.v.zero a:=rfl
lemma v_coord_smul (r:Rˣ) (e:P.fst x=a):
  P.v.coord a (r•x)=P.v_torus a (.ofMul r)+P.v.coord a x:=by
 apply Side.Slice.ext
 simp [e, ← P.smul_v]
@[simp] theorem v_mul_smul (n) (r:Rˣ) (x):
  P.v.mul n (r•x)=(r^n)•P.v.mul n x:=by
 apply P.v.ext_at (P.fst x) (by simp) (by simp)
 simp [P.v_coord_smul,zsmul_add,← map_zsmul]
end CurveBSD.BSD.Common.FrameGrid
section
open CategoryTheory
namespace CurveBSD
open CategoryTheory MonoidalCategory
namespace BSD.H2
universe u v w
structure Device (C:Type u) [Category.{v} C] [MonoidalCategory C]
  [SymmetricCategory C] where
 pt:C → Type w
 [metric (A:C):MetricSpace (pt A)]
 act {A B:C} (e:A ≅ B):pt A → pt B
 ten {A B:C}:pt A → pt B → pt (A ⊗ B)
 act_refl {A:C} (x:pt A):act (Iso.refl _) x=x
 act_trans {A B D:C} (e:A ≅ B) (f:B ≅ D) (x:pt A):
  act (e ≪≫ f) x=act f (act e x)
 dist_act {A B:C} (e:A ≅ B) (x y:pt A):
  dist (act e x) (act e y)=dist x y
 dist_ten_left {A B:C} (x:pt A) (y y':pt B):
  dist (ten x y) (ten x y')=dist y y'
 dist_ten_right {A B:C} (x x':pt A) (y:pt B):
  dist (ten x y) (ten x' y)=dist x x'
 act_tensor {A B A' B':C} (e:A ≅ A') (f:B ≅ B') (x:pt A) (y:pt B):
  act (e ⊗ᵢ f) (ten x y)=ten (act e x) (act f y)
 act_assoc {A B D:C} (x:pt A) (y:pt B) (z:pt D):
  act (α_ A B D) (ten (ten x y) z)=ten x (ten y z)
 act_braid {A B:C} (x:pt A) (y:pt B):
  act (β_ A B) (ten x y)=ten y x
namespace Device
noncomputable instance projection2161L54p1:BsdAux.TypeOf (@metric) := @metric
@[simp] theorem rewrite2161L55p1:BsdAux.TypeOf (@act_refl) := @act_refl
@[simp] theorem rewrite2161L55p2:BsdAux.TypeOf (@act_trans) := @act_trans
@[simp] theorem rewrite2161L55p3:BsdAux.TypeOf (@dist_act) := @dist_act
@[simp] theorem rewrite2161L55p4:BsdAux.TypeOf (@dist_ten_left) := @dist_ten_left
@[simp] theorem rewrite2161L55p5:BsdAux.TypeOf (@dist_ten_right) := @dist_ten_right
@[simp] theorem rewrite2161L55p6:BsdAux.TypeOf (@act_tensor) := @act_tensor
@[simp] theorem rewrite2161L55p7:BsdAux.TypeOf (@act_assoc) := @act_assoc
@[simp] theorem rewrite2161L55p8:BsdAux.TypeOf (@act_braid) := @act_braid
variable {C:Type*} [Category C] [MonoidalCategory C] [SymmetricCategory C]
variable {A B A' B' D:C} {X:Device C}
@[simp] theorem symm_act_act (e:A ≅ B) (x:X.pt A):(Device.act _ e.symm (Device.act _ e x))=x:=by
 rw [← act_trans]; simp
@[simp] theorem act_symm_act (e:A ≅ B) (x:X.pt B):(Device.act _ e (Device.act _ e.symm x))=x:=
 symm_act_act e.symm x
def iso (X:Device C) (e:A ≅ B):X.pt A ≃ᵢ X.pt B where
 toFun:=X.act e
 invFun:=X.act e.symm
 left_inv x:=symm_act_act e x
 right_inv x:=act_symm_act e x
 isometry_toFun:=Isometry.of_dist_eq (X.dist_act e)
lemma act_injective (X:Device C) (e:A ≅ B):Function.Injective (X.act e):=
 (X.iso e).injective
@[simp] theorem act_inj (e:A ≅ B) (x y:X.pt A):(Device.act _ e x)=(Device.act _ e y) ↔ x=y:=
 (X.act_injective e).eq_iff
lemma act_eq_iff (e:A ≅ B) (x:X.pt A) (y:X.pt B):(Device.act _ e x)=y ↔ x=(Device.act _ e.symm y):=by
 rw [← act_inj e x,act_symm_act]
lemma act_congr {e f:A ≅ B} (h:e.hom=f.hom) (x:X.pt A):
  (Device.act _ e x)=(Device.act _ f x):=by
 rw [show e=f from Iso.ext h]
@[simp] theorem act_assoc_symm (x:X.pt A) (y:X.pt B) (z:X.pt D):
  (Device.act _ ((α_ A B D).symm) (((Device.ten _ x (Device.ten _ y z)))))=(Device.ten _ (((Device.ten _ x y))) z):=by
 rw [act_eq_iff]; simp
@[simp] theorem act_braid_symm (x:X.pt A) (y:X.pt B):
  (Device.act _ ((β_ B A).symm) (((Device.ten _ x y))))=(Device.ten _ y x):=by
 rw [act_eq_iff]; simp
@[simp] theorem act_whiskerLeft (f:B ≅ B') (x:X.pt A) (y:X.pt B):
  (Device.act _ (whiskerLeftIso A f) (((Device.ten _ x y))))=(Device.ten _ x (Device.act _ f y)):=by
 rw [show whiskerLeftIso A f=Iso.refl A ⊗ᵢ f by ext; simp]
 rw [act_tensor,act_refl]
@[simp] theorem act_whiskerRight (e:A ≅ A') (x:X.pt A) (y:X.pt B):
  (Device.act _ (whiskerRightIso e B) (((Device.ten _ x y))))=(Device.ten _ (Device.act _ e x) y):=by
 rw [show whiskerRightIso e B=e ⊗ᵢ Iso.refl B by ext; simp]
 rw [act_tensor,act_refl]
lemma isometry_act (X:Device C) (e:A ≅ B):Isometry (X.act e):=
 (X.iso e).isometry
lemma continuous_act (X:Device C) (e:A ≅ B):Continuous (X.act e):=
 (X.isometry_act e).continuous
lemma isometry_ten_left (x:X.pt A) (B:C):
  Isometry (fun y:X.pt B => (Device.ten _ x y)):=
 Isometry.of_dist_eq (X.dist_ten_left x)
lemma isometry_ten_right (A:C) (y:X.pt B):
  Isometry (fun x:X.pt A => (Device.ten _ x y)):=
 Isometry.of_dist_eq (fun _ _ => X.dist_ten_right ..)
@[simp] theorem ten_left_inj (x:X.pt A) (y y':X.pt B):
  (Device.ten _ x y)=(Device.ten _ x y') ↔ y=y':=
 (isometry_ten_left x B).injective.eq_iff
@[simp] theorem ten_right_inj (x x':X.pt A) (y:X.pt B):
  (Device.ten _ x y)=(Device.ten _ x' y) ↔ x=x':=
 (isometry_ten_right A y).injective.eq_iff
lemma dist_ten_le (x x':X.pt A) (y y':X.pt B):
  dist ((Device.ten _ x y)) ((Device.ten _ x' y'))≤dist x x'+dist y y':=by
 simpa using dist_triangle ((Device.ten _ x y)) ((Device.ten _ x' y)) ((Device.ten _ x' y'))
lemma lipschitz_ten (X:Device C) (A B:C):
  LipschitzWith 2 (fun p:X.pt A×X.pt B => (Device.ten _ p.1 p.2)):=by
 refine LipschitzWith.of_dist_le_mul (fun p q => (dist_ten_le ..).trans ?_)
 rw [NNReal.coe_ofNat,two_mul]
 exact add_le_add (le_max_left ..) (le_max_right ..)
lemma continuous_ten (X:Device C) (A B:C):
  Continuous (fun p:X.pt A×X.pt B => (Device.ten _ p.1 p.2)):=
 (X.lipschitz_ten A B).continuous
variable {R:Type*} [Category R] [MonoidalCategory R] [SymmetricCategory R]
open Functor.LaxMonoidal Functor.Monoidal
def pull (X:Device R) (F:C ⥤ R) [F.Braided]:Device C where
 pt A:=X.pt (F.obj A)
 act e x:=(Device.act _ (F.mapIso e) x)
 ten x y:=(Device.act _ (μIso F _ _) (((Device.ten _ x y))))
 act_refl _:=by simp
 act_trans _ _ _:=by rw [Functor.mapIso_trans,act_trans]
 dist_act _ _ _:=dist_act ..
 dist_ten_left _ _ _:=by simp
 dist_ten_right _ _ _:=by simp
 act_tensor e f x y:=by
  rw [← act_tensor, ← act_trans, ← act_trans]
  exact act_congr (μ_natural F e.hom f.hom).symm _
 act_braid {A B} x y:=by
  rw [← act_braid _ x y, ← act_trans, ← act_trans]
  exact act_congr (Functor.LaxBraided.braided (F:=F) A B) _
 act_assoc {A B D} x y z:=by
  rw [← act_whiskerRight, ← act_whiskerLeft, ← act_assoc _ x y z]
  simp only [← act_trans,Iso.trans_assoc]
  exact act_congr (Functor.LaxMonoidal.associativity F A B D) _
abbrev Family (X:Device C) := ∀ A,X.pt A
structure Coherent {X:Device C} (c:X.Family):Prop where
 act {A B:C} (e:A ≅ B):(Device.act _ e (c A))=c B
 tensor (A B:C):c (A ⊗ B)=(Device.ten _ (c A) (c B))
def Family.pull {X:Device R} (c:X.Family) (F:C ⥤ R) [F.Braided]:
  (X.pull F).Family:=fun A => c (F.obj A)
lemma Coherent.pull {X:Device R} {c:X.Family} (h:Coherent c)
  (F:C ⥤ R) [F.Braided]:Coherent (c.pull F) where
 act e:=h.act (F.mapIso e)
 tensor A B:=
  (h.act (μIso F A B)).symm.trans (congrArg (X.act _) (h.tensor _ _))
section Comp
variable {R':Type*} [Category R'] [MonoidalCategory R'] [SymmetricCategory R']
 (Y:Device R') (F:C ⥤ R) [F.Braided] (G:R ⥤ R') [G.Braided]
lemma pull_comp_ten (x:Y.pt (G.obj (F.obj A))) (y:Y.pt (G.obj (F.obj B))):
  (Y.pull (F ⋙ G)).ten x y=((Y.pull G).pull F).ten x y:=by
 change Y.act (μIso (F ⋙ G) A B) (Y.ten x y) =
  (Device.act _ (G.mapIso (μIso F A B)) ((Device.act _ (μIso G _ _) (((Device.ten _ x y))))))
 rw [← act_trans]
 exact act_congr rfl _
end Comp
end Device
section Shuffle
open BraidedCategory
variable {C:Type*} [Category C] [MonoidalCategory C] [SymmetricCategory C]
def shuffle4 (A B D E:C):(A ⊗ B) ⊗ D ⊗ E ≅ (A ⊗ D) ⊗ B ⊗ E:=
 α_ _ _ _ ≪≫
 (A ◁ᵢ (α_ _ _ _).symm) ≪≫
 (A ◁ᵢ ((β_ B D) ▷ᵢ E)) ≪≫
 (A ◁ᵢ (α_ _ _ _)) ≪≫
 (α_ _ _ _).symm
def flipSnd (A B:C):
  (A ⊗ B) ⊗ A ⊗ B ≅ (A ⊗ B) ⊗ A ⊗ B:=
 shuffle4 A B A B ≪≫ ((A ⊗ A) ◁ᵢ (β_ B B)) ≪≫ shuffle4 A A B B
open Functor.Monoidal Functor.LaxMonoidal
variable {R:Type*} [Category R] [MonoidalCategory R] [SymmetricCategory R]
variable (F:C ⥤ R) [F.Braided]
def mapFour (A B D E:C):
  (F.obj A ⊗ F.obj B) ⊗ F.obj D ⊗ F.obj E ≅ F.obj ((A ⊗ B) ⊗ D ⊗ E):=
 (μIso F _ _ ⊗ᵢ μIso F _ _) ≪≫ μIso F _ _
lemma mapFour_shuffle4 (A B D E:C):
  mapFour F A B D E ≪≫ F.mapIso (shuffle4 A B D E) =
   shuffle4 .. ≪≫ mapFour F A D B E:=by
 ext
 simp only [mapFour,Iso.trans_hom,Category.assoc]
 exact (tensorμ_comp_μ_tensorHom_μ_comp_μ F A B D E).symm
private lemma mapFour_braid (A B:C):
  mapFour F A A B B ≪≫ F.mapIso ((A ⊗ A) ◁ᵢ (β_ B B)) =
   (_ ◁ᵢ (β_ (F.obj B) (F.obj B))) ≪≫ mapFour F A A B B:=by
 ext
 simp only [mapFour,Iso.trans_hom,Functor.mapIso_hom,whiskerLeftIso_hom,
  tensorIso_hom,μIso_hom,Category.assoc]
 rw [← μ_natural_right,tensorHom_comp_whiskerLeft_assoc,
  whiskerLeft_comp_tensorHom_assoc,Functor.LaxBraided.braided]
lemma mapFour_flipSnd (A B:C):
  mapFour F A B A B ≪≫ F.mapIso (flipSnd A B) =
   flipSnd .. ≪≫ mapFour F A B A B:=by
 unfold flipSnd
 rw [Functor.mapIso_trans, ← Iso.trans_assoc,mapFour_shuffle4,Iso.trans_assoc,
   Iso.trans_assoc]
 congr 1
 rw [Functor.mapIso_trans, ← Iso.trans_assoc,mapFour_braid,Iso.trans_assoc,
   mapFour_shuffle4,Iso.trans_assoc]
namespace Device
variable {A B D E:C} {X:Device C} {Y:Device R}
@[simp] theorem act_shuffle4 (a:X.pt A) (b:X.pt B) (d:X.pt D) (e:X.pt E):
  (Device.act _ (shuffle4 ..) (((Device.ten _ (((Device.ten _ a b))) (Device.ten _ d e)))))=(Device.ten _ (((Device.ten _ a d))) (Device.ten _ b e)):=by
 simp [shuffle4]
@[simp] theorem act_flipSnd (a a':X.pt A) (b b':X.pt B):
  (Device.act _ (flipSnd ..) (((Device.ten _ (((Device.ten _ a b))) (Device.ten _ a' b')))))=(Device.ten _ (((Device.ten _ a b'))) (Device.ten _ a' b)):=by
 simp [flipSnd]
def Swap (x:X.pt (A ⊗ B)):Prop:=
 (Device.act _ (flipSnd ..) (((Device.ten _ x x))))=(Device.ten _ x x)
lemma pull_swap (x:Y.pt (F.obj A ⊗ F.obj B)):
  Swap (A:=A) (B:=B) (X:=Y.pull F) (Y.act (μIso F A B) x) ↔ Swap x:=by
 change (Device.act _ ((F.mapIso (flipSnd A B)))
  ((Device.act _ (μIso F _ _) (((Device.ten _ ((Device.act _ (μIso F A B) x)) ((Device.act _ (μIso F A B) x)))))))) =
  (Device.act _ (μIso F _ _) (((Device.ten _ ((Device.act _ (μIso F A B) x)) ((Device.act _ (μIso F A B) x)))))) ↔ _
 rw [← act_tensor, ← act_trans, ← act_trans, ← act_trans, ← Iso.trans_assoc]
 change (Device.act _ (mapFour F A B A B ≪≫ _) _)=(Device.act _ (mapFour F A B A B) _) ↔ _
 rw [mapFour_flipSnd,act_trans,act_inj]
 rfl
end Device
end Shuffle
end BSD.H2
end CurveBSD
end
end
section
section
noncomputable section
namespace CurveBSD.BSD.H2
class Shifted (X:Type*) [Lattice X] where
 mass:ℝ
 vol:X → ℝ
 shift:ℝ → X → X
 mass_nonneg : 0 ≤ mass
 vol_mono:Monotone vol
 vol_modular (x y:X):vol (x⊓y)+vol (x⊔y)=vol x+vol y
 shift_zero (x:X):shift 0 x=x
 shift_shift (s t:ℝ) (x:X):shift s (shift t x)=shift (s+t) x
 vol_shift (t:ℝ) (x:X):vol (shift t x)=vol x+t*mass
 shift_mono {s t : ℝ} {x y : X} : s ≤ t → x ≤ y → shift s x ≤ shift t y
export Shifted (mass vol shift mass_nonneg vol_mono vol_modular shift_zero shift_shift
 vol_shift shift_mono)
@[simp] theorem rewrite2131L43p1:BsdAux.TypeOf (@shift_zero) := @shift_zero
@[simp] theorem rewrite2131L43p2:BsdAux.TypeOf (@shift_shift) := @shift_shift
@[simp] theorem rewrite2131L43p3:BsdAux.TypeOf (@vol_shift) := @vol_shift
variable {X:Type*} [Lattice X] [Shifted X]
class Based (X:Type*) [Lattice X] [Shifted X] [Zero X]:Prop where
 vol_zero:vol (0:X)=0
export Based (vol_zero)
@[simp] theorem rewrite2131L52p1:BsdAux.TypeOf (@vol_zero) := @vol_zero
def gap (x y:X):=vol (x⊔y)-vol y
def Bound (x y : X) := ∃ R, 0 ≤ R ∧ shift (-R) x ≤ y ∧ y ≤ shift R x
def crop (x:X) (R:ℝ) (y:X):=(y⊔shift (-R) x)⊓shift R x
class Loose (X:Type*) [Lattice X] [Shifted X] [MetricSpace X]:Prop where
 dist_sq_sort (x y z w:X):
  dist (x⊓y) (z⊓w)^2+dist (x⊔y) (z⊔w)^2 ≤
  dist x z^2+dist y w^2
 dist_sq_shift (t:ℝ) (x y:X):
  dist (shift t x) y^2=dist x y^2+2*t*(vol x-vol y)+t^2*mass X
export Loose (dist_sq_sort dist_sq_shift)
variable [MetricSpace X]
def Near (x y:X):=y∈closure {z | Bound x z}
class Tight (X:Type*) [Lattice X] [Shifted X] [MetricSpace X]:Prop where
 near : ∀ x y:X,Near x y
export Tight (near)
structure IsInd [Zero X] (x:X):Prop where
 nonneg:0≤x
 le : x ≤ shift 1 0
 dist_sq:dist 0 x^2=vol x
structure Inds (X:Type*) [Lattice X] [Shifted X] [MetricSpace X] [Zero X] where
 val:X
 isInd:IsInd val
lemma Inds.ext {X:Type*} [Lattice X] [Shifted X] [MetricSpace X] [Zero X] {a₁ a₂:Inds X}
  (h1:a₁.val=a₂.val):a₁=a₂:=by
 cases a₁
 cases a₂
 simp only [Inds.mk.injEq]
 exact h1
instance [Zero X]:CoeOut (Inds X) X:=⟨Inds.val⟩
end CurveBSD.BSD.H2
end
end
end
noncomputable section
section
open Filter
namespace CurveBSD.BSD.H2
open Set Filter Topology
variable {X:Type*} [Lattice X] [Shifted X]
variable {x y z w:X} {r s t:ℝ}
lemma monotone_shift (t:ℝ):Monotone (shift t:X → X):=fun _ _ => shift_mono le_rfl
lemma monotone_shift_left (x:X):Monotone fun t => shift t x:=
 fun _ _ h => shift_mono h le_rfl
lemma le_shift_self (ht : 0 ≤ t) (x : X) : x ≤ shift t x := by
 simpa using monotone_shift_left x ht
lemma shift_le_self (ht:t≤0) (x:X):shift t x≤x:=by
 simpa using monotone_shift_left x ht
@[simp] lemma shift_le_shift_iff : shift t x ≤ shift t y ↔ x ≤ y :=
 ⟨fun h => by simpa using monotone_shift (-t) h,fun h => monotone_shift _ h⟩
lemma shift_le_iff : shift t x ≤ y ↔ x ≤ shift (-t) y := by
 rw [← shift_le_shift_iff (t := -t)]
 simp
lemma le_shift_iff : x ≤ shift t y ↔ shift (-t) x ≤ y := by rw [shift_le_iff, neg_neg]
def shiftIso (t:ℝ):X ≃o X where
 toFun:=shift t
 invFun:=shift (-t)
 left_inv _:=by simp
 right_inv _:=by simp
 map_rel_iff':=shift_le_shift_iff
@[simp] lemma shift_sup (t:ℝ) (x y:X):shift t (x⊔y)=shift t x⊔shift t y:=
 (shiftIso t).map_sup ..
@[simp] lemma shift_inf (t:ℝ) (x y:X):shift t (x⊓y)=shift t x⊓shift t y:=
 (shiftIso t).map_inf ..
@[simp] lemma shift_eq_shift_iff:shift t x=shift t y ↔ x=y:=
 (shiftIso t).injective.eq_iff
lemma gap_inf (x y:X):gap x y=vol x-vol (x⊓y):=by
 unfold gap; linarith only [vol_modular x y]
lemma gap_nonneg (x y:X):0≤gap x y:=
 sub_nonneg.mpr (vol_mono le_sup_right)
lemma gap_of_le (h:x≤y):gap x y=0:=by simp [gap,h]
lemma gap_of_ge (h:y≤x):gap x y=vol x-vol y:=by simp [gap,h]
@[simp] lemma gap_self (x:X):gap x x=0:=gap_of_le le_rfl
@[simp] lemma gap_sup_left (x y:X):gap (x⊔y) y=gap x y:=by
 simp [gap]
@[simp] lemma gap_inf_right (x y:X):gap x (x⊓y)=gap x y:=by
 simp [gap_inf]
lemma gap_sub_gap (x y:X):gap x y-gap y x=vol x-vol y:=by
 rw [gap,gap,sup_comm y]; ring
lemma gap_mono (hx:x≤z) (hy:w≤y):gap x y≤gap z w:=calc
 _≤gap z y:=sub_le_sub_right (vol_mono (sup_le_sup_right hx y)) _
 _≤_:=by rw [gap_inf,gap_inf]; exact sub_le_sub_left (vol_mono (inf_le_inf_left z hy)) _
lemma gap_triangle (x y z:X):gap x z≤gap x y+gap y z:=by
 calc
  _≤gap (x⊔y) z:=gap_mono le_sup_left le_rfl
  _≤_:=by
   rw [gap_inf,gap,gap_inf]
   linarith only [vol_mono (inf_le_inf_right z (le_sup_right (a:=x) (b:=y)))]
lemma gap_sort (x y z w:X):
  gap (x⊓y) (z⊓w)+gap (x⊔y) (z⊔w)≤gap x z+gap y w:=by
 have h:(x⊓y)⊔(z⊓w)≤(x⊔z)⊓(y⊔w):=
  le_inf (sup_le_sup inf_le_left inf_le_left) (sup_le_sup inf_le_right inf_le_right)
 have e:(x⊔y)⊔(z⊔w)=(x⊔z)⊔(y⊔w):=by ac_rfl
 unfold gap; rw [e]
 linarith only [vol_modular z w,vol_modular (x⊔z) (y⊔w),vol_mono h]
lemma gap_rect (hx:x≤z) (hy:y≤w):
  gap x y+gap z w≤gap x w+gap z y:=by
 simpa [hx,hy] using gap_sort x z w y
lemma gap_sup_le (x y z:X):gap (x⊔z) (y⊔z)≤gap x y:=by
 simpa using (le_add_of_nonneg_left (gap_nonneg _ _)).trans (gap_sort x z y z)
lemma gap_inf_le (x y z:X):gap (x⊓z) (y⊓z)≤gap x y:=by
 simpa using (le_add_of_nonneg_right (gap_nonneg _ _)).trans (gap_sort x z y z)
lemma gap_sort_corner (hx:x≤z) (hy:y≤w):
  gap (x⊔y) (z⊓w)=gap x w+gap y z:=by
 have h:x⊔(z⊓w)≤z:=sup_le hx inf_le_left
 calc
  _=gap x (z⊓w)+gap y (x⊔(z⊓w)):=by
   unfold gap; rw [sup_comm x y,sup_assoc]; ring
  _=_:=by
   simp only [gap_inf, ← inf_assoc,inf_eq_left.mpr hx]
   rw [show y⊓(x⊔(z⊓w))=y⊓z from le_antisymm
    (inf_le_inf le_rfl h)
    (le_inf inf_le_left ((le_inf inf_le_right (inf_le_left.trans hy)).trans le_sup_right))]
@[simp] lemma gap_shift_shift (t:ℝ) (x y:X):
  gap (shift t x) (shift t y)=gap x y:=by
 simp only [gap, ← shift_sup,vol_shift,add_sub_add_right_eq_sub]
lemma gap_shift_left (t:ℝ) (x y:X):gap (shift t x) y=gap x (shift (-t) y):=by
 rw [← gap_shift_shift (-t)]
 simp
lemma gap_shift_right_aux (x y:X) (hst:s≤t):
  0≤gap y (shift s x)-gap y (shift t x) ∧
   gap y (shift s x)-gap y (shift t x)≤(t-s)*mass X:=by
 have h:=monotone_shift_left x hst
 refine ⟨sub_nonneg.mpr (gap_mono le_rfl h), ?_⟩
 have hz:=gap_triangle y (shift t x) (shift s x)
 rw [gap_of_ge h,vol_shift,vol_shift] at hz
 linarith only [hz]
lemma gap_shift_decr (x y:X) {s t d:ℝ} (hst:s≤t) (hd:0≤d):
  gap y (shift t x)-gap y (shift (t+d) x) ≤
   gap y (shift s x)-gap y (shift (s+d) x):=by
 have h:=gap_rect (shift_le_self (neg_nonpos.mpr hd) y) (monotone_shift_left x hst)
 rw [gap_shift_left,gap_shift_left] at h
 simp only [neg_neg,shift_shift,add_comm d] at h
 linarith only [h]
open OrderDual
instance:Shifted Xᵒᵈ where
 mass:=mass X
 mass_nonneg:=mass_nonneg
 vol x := -vol (ofDual x)
 shift t x:=toDual (shift (-t) (ofDual x))
 vol_mono _ _ h:=neg_le_neg (vol_mono h)
 vol_modular x y:=by simp; linarith only [vol_modular (ofDual x) (ofDual y)]
 shift_zero x:=by simp
 shift_shift s t x:=by simp [add_comm]
 vol_shift t x:=by simp; ring
 shift_mono h k:=shift_mono (neg_le_neg h) k
@[simp] lemma mass_dual:mass Xᵒᵈ=mass X:=rfl
@[simp] lemma vol_toDual (x:X):vol (toDual x) = -vol x:=rfl
@[simp] lemma shift_toDual (t:ℝ) (x:X):shift t (toDual x)=toDual (shift (-t) x):=rfl
@[simp] lemma gap_toDual (x y:X):gap (toDual x) (toDual y)=gap y x:=by
 rw [gap_inf y,inf_comm,gap]
 change -vol (x⊓y) - -vol y=_
 ring
instance [Zero X] [Based X]:Based Xᵒᵈ where
 vol_zero:=by change -vol (0:X)=0; simp
lemma crop_bounds (x y:X) (ht:0≤t):
  shift (-t) x ≤ crop x t y ∧ crop x t y ≤ shift t x :=
 ⟨le_inf le_sup_right (shift_mono (neg_le_self ht) le_rfl),inf_le_right⟩
lemma crop_self (x:X) (ht:0≤t):crop x t x=x:=by
 simp [crop,le_shift_self ht,shift_le_self (neg_nonpos.mpr ht)]
namespace Bound
lemma refl (x:X):Bound x x:=⟨0,le_rfl,by simp⟩
lemma symm (h:Bound x y):Bound y x:=by
 obtain ⟨r,r0,h,k⟩:=h
 exact ⟨r,r0,le_shift_iff.mp k,le_shift_iff.mpr h⟩
lemma trans (h:Bound x y) (k:Bound y z):Bound x z:=by
 obtain ⟨r,r0,h,h'⟩:=h
 obtain ⟨s,s0,k,k'⟩:=k
 refine ⟨s+r,add_nonneg s0 r0, ?_, ?_⟩
 · simpa [add_comm] using (monotone_shift (-s) h).trans k
 · simpa using k'.trans (monotone_shift s h')
lemma eventually (h:Bound x y):
  ∀ᶠ t : ℝ in atTop, shift (-t) x ≤ y ∧ y ≤ shift t x := by
 obtain ⟨r,-,l,u⟩:=h
 filter_upwards [eventually_ge_atTop r] with t ht
 exact ⟨(monotone_shift_left x (neg_le_neg ht)).trans l,
  u.trans (monotone_shift_left x ht)⟩
lemma crop_eventually (h:Bound x y) : ∀ᶠ t:ℝ in atTop,crop x t y=y:=by
 filter_upwards [h.eventually] with t ht
 simp [crop,ht]
lemma of_window {a b : ℝ} (ha : shift a x ≤ y) (hb : y ≤ shift b x) : Bound x y := by
 obtain ⟨r,hr,ra,rb⟩:=((eventually_ge_atTop (0:ℝ)).and
  ((eventually_ge_atTop (-a)).and (eventually_ge_atTop b))).exists
 exact ⟨r,hr,(monotone_shift_left x (neg_le.mp ra)).trans ha,
  hb.trans (monotone_shift_left x rb)⟩
lemma sup_pair (h:Bound x y) (k:Bound z w):Bound (x⊔z) (y⊔w):=by
 obtain ⟨r,r0,⟨hl,hu⟩,⟨kl,ku⟩⟩:=
  ((eventually_ge_atTop 0).and (h.eventually.and k.eventually)).exists
 refine ⟨r,r0,?_,?_⟩ <;> rw [shift_sup]
 · exact sup_le_sup hl kl
 · exact sup_le_sup hu ku
lemma inf_pair (h:Bound x y) (k:Bound z w):Bound (x⊓z) (y⊓w):=by
 obtain ⟨r,r0,⟨hl,hu⟩,⟨kl,ku⟩⟩:=
  ((eventually_ge_atTop 0).and (h.eventually.and k.eventually)).exists
 refine ⟨r,r0,?_,?_⟩ <;> rw [shift_inf]
 · exact inf_le_inf hl kl
 · exact inf_le_inf hu ku
lemma sup (h:Bound x y) (k:Bound x z):Bound x (y⊔z):=by
 simpa using h.sup_pair k
lemma inf (h:Bound x y) (k:Bound x z):Bound x (y⊓z):=by
 simpa using h.inf_pair k
lemma map {Y:Type*} [Lattice Y] [Shifted Y] (f:X → Y) (mf:Monotone f)
  (sf : ∀ t x,f (shift t x)=shift t (f x)) (h:Bound x y):Bound (f x) (f y):=by
 obtain ⟨r,hr,l,u⟩:=h
 refine ⟨r,hr,?_,?_⟩ <;> rw [← sf]
 · exact mf l
 · exact mf u
end Bound
lemma bound_shift (x:X) (t:ℝ):Bound x (shift t x):=
 Bound.of_window le_rfl le_rfl
lemma bound_crop (x y:X) (t:ℝ):Bound x (crop x t y):=by
 refine Bound.of_window (a:=min t (-t)) ?_ inf_le_right
 exact le_inf ((monotone_shift_left x (min_le_right ..)).trans le_sup_right)
  (monotone_shift_left x (min_le_left ..))
@[simp] lemma bound_toDual_iff:Bound (toDual x) (toDual y) ↔ Bound x y:=by
 simp [Bound,and_comm]
lemma bound_ind [MetricSpace X] [Zero X] (hx:IsInd x):Bound (0:X) x:=
 Bound.of_window (a:=0) (by simpa using hx.nonneg) hx.le
lemma crop_mono (t:ℝ) (h:x≤z) (k:y≤w):crop x t y≤crop z t w:=
 inf_le_inf (sup_le_sup k (monotone_shift _ h)) (monotone_shift _ h)
end CurveBSD.BSD.H2
end
section
open Filter
open CurveBSD
namespace CurveBSD.BSD.H2
open CurveBSD
open Set Filter Topology
variable {X:Type*} [Lattice X] [Shifted X] [MetricSpace X] [Loose X]
variable {x y z w:X} {r s t:ℝ}
lemma dist_sq_shift_right (t:ℝ) (x y:X):
  dist x (shift t y)^2=dist x y^2+2*t*(vol y-vol x)+t^2*mass X:=by
 rw [dist_comm,dist_sq_shift,dist_comm]
@[simp] lemma dist_shift_shift (t:ℝ) (x y:X):
  dist (shift t x) (shift t y)=dist x y:=by
 rw [← sq_eq_sq₀ dist_nonneg dist_nonneg,dist_sq_shift,dist_sq_shift_right,vol_shift]
 ring
lemma dist_shift_self (t:ℝ) (x:X):
  dist (shift t x) x = |t| * √(mass X):=by
 rw [← sq_eq_sq₀ dist_nonneg (by positivity),dist_sq_shift,mul_pow,sq_abs,
  Real.sq_sqrt mass_nonneg]
 simp
lemma dist_shift_line (x:X) (s t:ℝ):
  dist (shift s x) (shift t x) = |s-t| * √(mass X):=by
 rw [← dist_shift_shift (-t)]
 simp [dist_shift_self,neg_add_eq_sub]
lemma vol_sq_le (x y : X) : (vol x - vol y)^2 ≤ mass X * dist x y ^ 2 := by
 have h:discrim (mass X) (2*(vol x-vol y)) (dist x y^2)≤0:=by
  refine discrim_le_zero fun t => ?_
  linarith only [sq_nonneg (dist (shift t x) y),dist_sq_shift t x y]
 unfold discrim at h
 linarith only [h]
lemma abs_vol_sub_le (x y:X):
  |vol x-vol y| ≤ √(mass X)*dist x y:=by
 rw [← sq_le_sq₀ (abs_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) dist_nonneg),sq_abs,
  mul_pow,Real.sq_sqrt mass_nonneg]
 exact vol_sq_le ..
lemma lipschitz_vol:LipschitzWith (√(mass X)).toNNReal (vol:X → ℝ):=
 LipschitzWith.of_dist_le' (abs_vol_sub_le (X:=X))
lemma continuous_vol:Continuous (vol:X → ℝ):=lipschitz_vol.continuous
end H2
end BSD
section
open CurveBSD.BSD
open CurveBSD.BSD.H2
open CurveBSD
open Set Filter Topology
variable {X:Type*} [Lattice X] [Shifted X] [MetricSpace X] [Loose X]
variable {x y z w:X} {r s t:ℝ}
lemma Filter.Tendsto.h2Vol {ι:Type*} {l:Filter ι} {f:ι → X}
  (hf:Tendsto f l (𝓝 x)):
  Tendsto (fun i => vol (f i)) l (𝓝 (vol x)):=
 (continuous_vol.tendsto x).comp hf
end
namespace BSD
namespace H2
open CurveBSD
open Set Filter Topology
variable {X:Type*} [Lattice X] [Shifted X] [MetricSpace X] [Loose X]
variable {x y z w:X} {r s t:ℝ}
lemma dist_shift_le (s t:ℝ) (x y:X):
  dist (shift s x) (shift t y)≤dist x y + |s-t| * √(mass X):=by
 simpa [dist_shift_line] using dist_triangle (shift s x) (shift s y) (shift t y)
end H2
end BSD
section
open CurveBSD.BSD
open CurveBSD.BSD.H2
open CurveBSD
open Set Filter Topology
variable {X:Type*} [Lattice X] [Shifted X] [MetricSpace X] [Loose X]
variable {x y z w:X} {r s t:ℝ}
lemma Filter.Tendsto.h2Shift {ι:Type*} {l:Filter ι} {f:ι → X} {g:ι → ℝ}
  (hf:Tendsto f l (𝓝 x)) (hg:Tendsto g l (𝓝 t)):
  Tendsto (fun i => shift (g i) (f i)) l (𝓝 (shift t x)):=by
 rw [tendsto_iff_dist_tendsto_zero]
 refine squeeze_zero (fun _ => dist_nonneg) (fun i => dist_shift_le (g i) t (f i) x) ?_
 simpa using (hf.dist (tendsto_const_nhds (x:=x))).add ((hg.sub_const t).abs.mul_const √(mass X))
end
namespace BSD
namespace H2
open CurveBSD
open Set Filter Topology
variable {X:Type*} [Lattice X] [Shifted X] [MetricSpace X] [Loose X]
variable {x y z w:X} {r s t:ℝ}
end H2
end BSD
section
open CurveBSD.BSD
open CurveBSD.BSD.H2
open CurveBSD
open Set Filter Topology
variable {X:Type*} [Lattice X] [Shifted X] [MetricSpace X] [Loose X]
variable {x y z w:X} {r s t:ℝ}
lemma Continuous.h2Shift {ι:Type*} [TopologicalSpace ι]
  {f:ι → X} {g:ι → ℝ} (hf:Continuous f) (hg:Continuous g):
  Continuous (fun i => shift (g i) (f i)):=
 continuous_iff_continuousAt.mpr fun i => (hf.tendsto i).h2Shift (hg.tendsto i)
end
namespace BSD
namespace H2
open CurveBSD
open Set Filter Topology
variable {X:Type*} [Lattice X] [Shifted X] [MetricSpace X] [Loose X]
variable {x y z w:X} {r s t:ℝ}
lemma dist_sq_clip_le (x y z:X):
  dist (x⊓z) (y⊓z)^2+dist (x⊔z) (y⊔z)^2≤dist x y^2:=by
 simpa using dist_sq_sort x z y z
lemma dist_sq_sort_self_le (x y:X):
  dist x (x⊓y)^2+dist x (x⊔y)^2≤dist x y^2:=by
 simpa [inf_comm y,sup_comm y] using dist_sq_clip_le x y x
lemma dist_sup_right_le (x y z:X):dist (x⊔z) (y⊔z)≤dist x y:=
 (sq_le_sq₀ dist_nonneg dist_nonneg).mp <|
  (le_add_of_nonneg_left (sq_nonneg _)).trans (dist_sq_clip_le x y z)
lemma dist_inf_right_le (x y z:X):dist (x⊓z) (y⊓z)≤dist x y:=
 (sq_le_sq₀ dist_nonneg dist_nonneg).mp <|
  (le_add_of_nonneg_right (sq_nonneg _)).trans (dist_sq_clip_le x y z)
lemma dist_sup_left_le (z x y:X):dist (z⊔x) (z⊔y)≤dist x y:=by
 rw [sup_comm z x,sup_comm z y]
 exact dist_sup_right_le ..
lemma dist_inf_left_le (z x y:X):dist (z⊓x) (z⊓y)≤dist x y:=by
 rw [inf_comm z x,inf_comm z y]
 exact dist_inf_right_le ..
lemma dist_sup_le (x y z w:X):
  dist (x⊔y) (z⊔w)≤dist x z+dist y w:=
 (dist_triangle _ _ _).trans (add_le_add (dist_sup_right_le x z y) (dist_sup_left_le ..))
lemma dist_inf_le (x y z w:X):
  dist (x⊓y) (z⊓w)≤dist x z+dist y w:=
 (dist_triangle _ _ _).trans (add_le_add (dist_inf_right_le x z y) (dist_inf_left_le ..))
lemma lipschitz_sup:LipschitzWith 2 fun p:X×X => p.1⊔p.2:=by
 refine LipschitzWith.of_dist_le_mul fun p q => (dist_sup_le ..).trans ?_
 rw [NNReal.coe_ofNat,two_mul,Prod.dist_eq]
 exact add_le_add (le_max_left ..) (le_max_right ..)
lemma lipschitz_inf:LipschitzWith 2 fun p:X×X => p.1⊓p.2:=by
 refine LipschitzWith.of_dist_le_mul fun p q => (dist_inf_le ..).trans ?_
 rw [NNReal.coe_ofNat,two_mul,Prod.dist_eq]
 exact add_le_add (le_max_left ..) (le_max_right ..)
instance (priority:=80) Loose.topologicalLattice:TopologicalLattice X where
 continuous_sup:=lipschitz_sup.continuous
 continuous_inf:=lipschitz_inf.continuous
instance (priority:=80) Loose.orderClosedTopology:OrderClosedTopology X where
 isClosed_le':=by simpa only [inf_eq_left] using (isClosed_eq
  (continuous_inf:Continuous fun p:X×X => p.1⊓p.2) continuous_fst)
lemma dist_sq_add_of_le (h:x≤y) (k:y≤z):
  dist x y^2+dist y z^2≤dist x z^2:=by
 simpa [h,k] using dist_sq_clip_le x z y
lemma dist_le_of_le (h:x≤y) (k:y≤z):dist x y≤dist x z:=by
 simpa [h,k] using dist_inf_right_le x z y
lemma dist_le_of_le' (h:x≤y) (k:y≤z):dist y z≤dist x z:=by
 simpa [h,k] using dist_sup_right_le x z y
lemma dist_sup_self_le (x y:X):dist x (x⊔y)≤dist x y:=by
 simpa using dist_sup_left_le x x y
lemma dist_inf_self_le (x y:X):dist x (x⊓y)≤dist x y:=by
 simpa using dist_inf_left_le x x y
lemma dist_sup_nearest (x:X) (h:y≤z):dist x (x⊔y)≤dist x z:=
 (dist_le_of_le le_sup_left (sup_le_sup le_rfl h)).trans (dist_sup_self_le ..)
lemma dist_inf_nearest (x:X) (h:z≤y):dist x (x⊓y)≤dist x z:=by
 rw [dist_comm]
 refine (dist_le_of_le' (inf_le_inf le_rfl h) inf_le_left).trans ?_
 rw [dist_comm]
 exact dist_inf_self_le ..
lemma gap_le_dist (x y:X):gap x y ≤ √(mass X)*dist x y:=by
 rw [gap_inf]
 exact (le_abs_self _).trans ((abs_vol_sub_le ..).trans <|
  mul_le_mul_of_nonneg_left (dist_inf_self_le ..) (Real.sqrt_nonneg _))
lemma dist_sq_le_vol (h : x ≤ y) (k : y ≤ shift t x) :
  dist x y^2≤t*(vol y-vol x):=by
 have hz:=dist_sq_add_of_le h k
 rw [dist_comm y,dist_sq_shift,dist_sq_shift_right,dist_self] at hz
 linarith only [hz]
lemma Bound.eq_of_vol (h:Bound x y) (hle:x≤y) (hv:vol x=vol y):x=y:=by
 obtain ⟨r,-,-,k⟩:=h
 have e:dist x y^2=0:=
  le_antisymm (by simpa [hv] using dist_sq_le_vol hle k) (sq_nonneg _)
 simpa using e
lemma dist_le_shift (ht : 0 ≤ t) (h : x ≤ y) (k : y ≤ shift t x) :
  dist x y≤t * √(mass X):=by
 refine (dist_le_of_le h k).trans_eq ?_
 rw [dist_comm,dist_shift_self,abs_of_nonneg ht]
instance:Loose Xᵒᵈ where
 dist_sq_sort x y z w:=by
  rw [add_comm]
  exact dist_sq_sort (X:=X) x y z w
 dist_sq_shift t x y:=by
  change dist (shift (-t) (OrderDual.ofDual x)) (OrderDual.ofDual y)^2=_
  rw [dist_sq_shift]
  change _=dist (OrderDual.ofDual x) (OrderDual.ofDual y)^2 +
   2*t*(-vol (OrderDual.ofDual x) - -vol (OrderDual.ofDual y))+t^2*mass X
  ring
end H2
end BSD
section
open CurveBSD.BSD
open CurveBSD.BSD.H2
open CurveBSD
open Set Filter Topology
variable {X:Type*} [Lattice X] [Shifted X] [MetricSpace X] [Loose X]
variable {x y z w:X} {r s t:ℝ}
lemma Filter.Tendsto.h2Gap {ι:Type*} {l:Filter ι} {f g:ι → X}
  (hf:Tendsto f l (𝓝 x)) (hg:Tendsto g l (𝓝 y)):
  Tendsto (fun i => gap (f i) (g i)) l (𝓝 (gap x y)):=
 (hf.sup_nhds hg).h2Vol.sub hg.h2Vol
end
namespace BSD
namespace H2
open CurveBSD
open Set Filter Topology
variable {X:Type*} [Lattice X] [Shifted X] [MetricSpace X] [Loose X]
variable {x y z w:X} {r s t:ℝ}
end H2
end BSD
section
open CurveBSD.BSD
open CurveBSD.BSD.H2
open CurveBSD
open Set Filter Topology
variable {X:Type*} [Lattice X] [Shifted X] [MetricSpace X] [Loose X]
variable {x y z w:X} {r s t:ℝ}
lemma Continuous.h2Gap {ι:Type*} [TopologicalSpace ι]
  {f g:ι → X} (hf:Continuous f) (hg:Continuous g):
  Continuous (fun i => gap (f i) (g i)):=
 continuous_iff_continuousAt.mpr fun i => (hf.tendsto i).h2Gap (hg.tendsto i)
end
namespace BSD
namespace H2
open CurveBSD
open Set Filter Topology
variable {X:Type*} [Lattice X] [Shifted X] [MetricSpace X] [Loose X]
variable {x y z w:X} {r s t:ℝ}
end H2
end BSD
section
open CurveBSD.BSD
open CurveBSD.BSD.H2
open CurveBSD
open Set Filter Topology
variable {X:Type*} [Lattice X] [Shifted X] [MetricSpace X] [Loose X]
variable {x y z w:X} {r s t:ℝ}
lemma Filter.Tendsto.h2Crop {ι:Type*} {l:Filter ι} {f g:ι → X} {r:ι → ℝ}
  (hf:Tendsto f l (𝓝 x)) (hr:Tendsto r l (𝓝 t)) (hg:Tendsto g l (𝓝 y)):
  Tendsto (fun i => crop (f i) (r i) (g i)) l (𝓝 (crop x t y)):=
 (hg.sup_nhds (hf.h2Shift hr.neg)).inf_nhds (hf.h2Shift hr)
end
namespace BSD
namespace H2
open CurveBSD
open Set Filter Topology
variable {X:Type*} [Lattice X] [Shifted X] [MetricSpace X] [Loose X]
variable {x y z w:X} {r s t:ℝ}
end H2
end BSD
section
open CurveBSD.BSD
open CurveBSD.BSD.H2
open CurveBSD
open Set Filter Topology
variable {X:Type*} [Lattice X] [Shifted X] [MetricSpace X] [Loose X]
variable {x y z w:X} {r s t:ℝ}
lemma Continuous.h2Crop {ι:Type*} [TopologicalSpace ι]
  {f g:ι → X} {r:ι → ℝ} (hf:Continuous f) (hr:Continuous r) (hg:Continuous g):
  Continuous (fun i => crop (f i) (r i) (g i)):=by
 unfold crop; exact (hg.sup (Continuous.h2Shift hf hr.neg)).inf (Continuous.h2Shift hf hr)
end
namespace BSD
namespace H2
open CurveBSD
open Set Filter Topology
variable {X:Type*} [Lattice X] [Shifted X] [MetricSpace X] [Loose X]
variable {x y z w:X} {r s t:ℝ}
lemma dist_crop_right (x:X) (t:ℝ) (y z:X):
  dist (crop x t y) (crop x t z)≤dist y z:=
 (dist_inf_right_le ..).trans (dist_sup_right_le ..)
lemma dist_crop_le (x y z w:X) (t:ℝ):
  dist (crop x t y) (crop z t w)≤dist y w+2*dist x z:=by
 refine (dist_inf_le ..).trans ((add_le_add (dist_sup_le ..) le_rfl).trans_eq ?_)
 rw [dist_shift_shift,dist_shift_shift]
 ring
lemma dist_crop_left (x z:X) (t:ℝ) (y:X):
  dist (crop x t y) (crop z t y)≤2*dist x z:=by
 simpa using dist_crop_le x y z y t
lemma le_reflect {Y:Type*} [Lattice Y] [Shifted Y] [MetricSpace Y] [Loose Y]
  {f:X → Y} (mf:Monotone f) {c:ℝ} (hc:0<c)
  (df : ∀ x y,dist (f x) (f y)≤c*dist x y)
  (dxy:dist (f x) (f y)=c*dist x y)
  (h:f x≤f y):x≤y:=by
 have K:dist x y≤dist x (x⊔y):=
  (mul_le_mul_iff_right₀ hc).mp <| dxy.symm.trans_le <|
   (dist_le_of_le h (mf le_sup_right)).trans (df ..)
 have e:dist x (x⊓y)^2=0:=
  le_antisymm (by linarith only [dist_sq_sort_self_le x y,
   (sq_le_sq₀ dist_nonneg dist_nonneg).mpr K]) (sq_nonneg _)
 have:x=x⊓y:=by simpa using e
 exact inf_eq_left.mp this.symm
section Based
variable [Zero X] [Based X]
lemma dist_sq_le_vol_unit (h : 0 ≤ x) (k : x ≤ shift 1 0) : dist 0 x ^ 2 ≤ vol x := by
 simpa using dist_sq_le_vol h k
omit [Loose X] in
lemma isInd_zero:IsInd (0:X):=
 ⟨le_rfl,le_shift_self zero_le_one _,by simp⟩
lemma isInd_top:IsInd (shift 1 (0:X)):=
 ⟨le_shift_self zero_le_one _,le_rfl,by rw [dist_comm,dist_sq_shift]; simp⟩
end Based
end CurveBSD.BSD.H2
end
section
open Filter
namespace CurveBSD.BSD.H2
open Set Filter Filter Topology
variable {X:Type*} [Lattice X] [Shifted X] [MetricSpace X] [Loose X]
variable {x y z w:X} {r s t:ℝ}
omit [Loose X] in
lemma Bound.near (h:Bound x y):Near x y:=
 subset_closure (show y∈{z | Bound x z} from h)
omit [Loose X] in
lemma Near.approx (h:Near x y) {ε:ℝ} (hε:0<ε) : ∃ z,Bound x z∧dist y z<ε:=
 Metric.mem_closure_iff.mp h ε hε
lemma Near.tendsto_crop (h:Near x y):Tendsto (fun t => crop x t y) atTop (𝓝 y):=by
 refine Metric.tendsto_nhds.mpr fun ε hε => ?_
 obtain ⟨z,hz,hz'⟩:=h.approx (half_pos hε)
 filter_upwards [hz.crop_eventually] with t ht
 have h₁:=dist_crop_right x t y z
 rw [ht] at h₁
 exact (dist_triangle _ z _).trans_lt (by rw [dist_comm z]; linarith only [h₁,hz'])
lemma near_iff_tendsto_crop:Near x y ↔ Tendsto (fun t => crop x t y) atTop (𝓝 y):=
 ⟨Near.tendsto_crop,fun h =>
  mem_closure_of_tendsto h <| Eventually.of_forall fun _ => bound_crop ..⟩
lemma near_iff_closure:Near x y ↔ (x,y)∈closure {p:X×X | Bound p.1 p.2}:=by
 constructor
 · intro h
   exact mem_closure_of_tendsto (tendsto_const_nhds.prodMk_nhds h.tendsto_crop)
    (Eventually.of_forall fun _ => bound_crop ..)
 intro h
 rw [Near,Metric.mem_closure_iff]
 intro ε hε
 obtain ⟨⟨z,w⟩,hb,hzw⟩:=Metric.mem_closure_iff.mp h (ε/3) (by positivity)
 rw [Prod.dist_eq,max_lt_iff] at hzw
 change dist x z<_∧dist y w<_ at hzw
 change Bound z w at hb
 obtain ⟨t,ht⟩:=hb.crop_eventually.exists
 refine ⟨crop x t w,bound_crop .., (dist_triangle _ w _).trans_lt ?_⟩
 have hh:=dist_crop_left x z t w
 rw [ht,dist_comm] at hh
 linarith only [hh,hzw.1,hzw.2]
lemma isClosed_near:IsClosed {p:X×X | Near p.1 p.2}:=by
 simp_rw [near_iff_closure]
 exact isClosed_closure
omit [Loose X] in
lemma isClosed_near_right (x:X):IsClosed {y | Near x y}:=isClosed_closure
lemma Near.of_tendsto {ι:Type*} {l:Filter ι} [l.NeBot] {f g:ι → X}
  (hf:Tendsto f l (𝓝 x)) (hg:Tendsto g l (𝓝 y))
  (h : ∀ᶠ i in l,Near (f i) (g i)):Near x y:=
 isClosed_near.mem_of_tendsto (hf.prodMk_nhds hg) h
omit [Loose X] in
lemma Near.refl (x:X):Near x x:=(Bound.refl x).near
lemma Near.symm (h:Near x y):Near y x:=
 Near.of_tendsto h.tendsto_crop tendsto_const_nhds
  (Eventually.of_forall fun _ => (bound_crop ..).symm.near)
omit [Loose X] in
lemma Bound.trans_near (h:Bound x y) (k:Near y z):Near x z:=
 closure_mono (s:={w | Bound y w}) (t:={w | Bound x w})
  (fun _ hw => h.trans hw) k
lemma Near.trans (h:Near x y) (k:Near y z):Near x z:=
 Near.of_tendsto h.symm.tendsto_crop tendsto_const_nhds
  (Eventually.of_forall fun _ => (bound_crop ..).symm.trans_near k)
lemma Near.shift_right (h:Near x y) (t:ℝ):Near x (shift t y):=
 h.trans (bound_shift _ _).near
lemma Near.sup_pair (h:Near x y) (k:Near z w):Near (x⊔z) (y⊔w):=
 mem_closure_of_tendsto (h.tendsto_crop.sup_nhds k.tendsto_crop) <|
  Eventually.of_forall fun _ => (bound_crop ..).sup_pair (bound_crop ..)
lemma Near.inf_pair (h:Near x y) (k:Near z w):Near (x⊓z) (y⊓w):=
 mem_closure_of_tendsto (h.tendsto_crop.inf_nhds k.tendsto_crop) <|
  Eventually.of_forall fun _ => (bound_crop ..).inf_pair (bound_crop ..)
lemma Near.sup (h:Near x y) (k:Near x z):Near x (y⊔z):=by simpa using h.sup_pair k
lemma Near.inf (h:Near x y) (k:Near x z):Near x (y⊓z):=by simpa using h.inf_pair k
lemma Near.of_between (h:Near w x) (k:Near w z) (l:x≤y) (u:y≤z):Near w y:=by
 refine h.trans ?_
 simpa [l,u] using (h.symm.trans k).inf_pair (Near.refl y)
lemma Tight.of_point (x:X) (h : ∀ y,Near x y):Tight X:=
 ⟨fun y z => (h y).symm.trans (h z)⟩
open OrderDual
omit [Loose X] in
@[simp] lemma near_toDual_iff:Near (toDual x) (toDual y) ↔ Near x y:=by
 rw [Near,Near,Metric.mem_closure_iff,Metric.mem_closure_iff]
 simp only [Set.mem_ofPred_eq, ← toDual.exists_congr_right,bound_toDual_iff]
 rfl
omit [Loose X] in
instance [Tight X]:Tight Xᵒᵈ where
 near x y:=(near_toDual_iff (x:=ofDual x) (y:=ofDual y)).mpr (near _ _)
lemma Near.map_of_bound {Y:Type*} [Lattice Y] [Shifted Y] [MetricSpace Y]
  (f:X → Y) (cf:Continuous f)
  (bf : ∀ ⦃a b⦄,Bound a b → Bound (f a) (f b))
  (h:Near x y):Near (f x) (f y):=
 mem_closure_of_tendsto ((cf.tendsto _).comp h.tendsto_crop)
  (Eventually.of_forall fun _ => bf (bound_crop ..))
lemma Near.map {Y:Type*} [Lattice Y] [Shifted Y] [MetricSpace Y]
  (f:X → Y) (cf:Continuous f) (mf:Monotone f)
  (sf : ∀ t x,f (shift t x)=shift t (f x))
  (h:Near x y):Near (f x) (f y):=
 h.map_of_bound f cf (fun _ _ => Bound.map f mf sf)
lemma Near.tendsto_inf (h:Near x y):
  Tendsto (fun t => y⊓shift t x) atTop (𝓝 y):=by
 rw [tendsto_iff_dist_tendsto_zero]
 refine squeeze_zero (fun _ => dist_nonneg) (fun t => ?_)
  (tendsto_iff_dist_tendsto_zero.mp h.tendsto_crop)
 rw [dist_comm,dist_comm (crop ..)]
 exact dist_inf_nearest y inf_le_right
lemma Near.tendsto_sup (h:Near x y):
  Tendsto (fun t => y⊔shift (-t) x) atTop (𝓝 y):=
 (near_toDual_iff.mpr h).tendsto_inf
lemma near_of_edges (hs:Tendsto (fun t => y⊔shift (-t) x) atTop (𝓝 y))
  (hi:Tendsto (fun t => y⊓shift t x) atTop (𝓝 y)):Near x y:=by
 rw [near_iff_tendsto_crop,tendsto_iff_dist_tendsto_zero]
 rw [tendsto_iff_dist_tendsto_zero] at hs hi
 refine squeeze_zero (fun _ => dist_nonneg)
  (g:=fun t => dist (y⊔shift (-t) x) y+dist (y⊓shift t x) y)
  (fun t => ?_) (by simpa using hs.add hi)
 exact (dist_triangle _ (y⊓shift t x) _).trans (add_le_add (dist_inf_right_le ..) le_rfl)
lemma Near.eq_of_vol (h:Near x y) (hle:x≤y) (hv:vol x=vol y):x=y:=by
 refine tendsto_nhds_unique ?_ h.tendsto_inf
 refine tendsto_const_nhds.congr' ?_
 filter_upwards [eventually_ge_atTop 0] with t ht
 have l:x≤y⊓shift t x:=le_inf hle (le_shift_self ht x)
 refine Bound.eq_of_vol ?_ l (le_antisymm (vol_mono l) ((vol_mono inf_le_left).trans_eq hv.symm))
 exact Bound.of_window (show shift 0 x≤_ by simpa using l) inf_le_right
lemma vol_strictMono [Tight X]:StrictMono (vol:X → ℝ):=
 fun _ _ h => lt_of_le_of_ne (vol_mono h.le) fun e => h.ne ((near _ _).eq_of_vol h.le e)
lemma Near.modular (h:Near x y) (l:x≤y) (z:X):
  (x⊔z)⊓y=x⊔(z⊓y):=by
 have k:x⊔(z⊓y)≤(x⊔z)⊓y:=
  sup_le (le_inf le_sup_left l) (inf_le_inf le_sup_right le_rfl)
 have a:Near x (x⊔(z⊓y)):=
  (Near.refl x).of_between h le_sup_left (k.trans inf_le_right)
 have b:Near x ((x⊔z)⊓y):=
  (Near.refl x).of_between h (le_inf le_sup_left l) inf_le_right
 refine ((a.symm.trans b).eq_of_vol k ?_).symm
 have u:=vol_modular (x⊔z) y
 have v:=vol_modular x (z⊓y)
 rw [sup_right_comm x z y,sup_eq_right.mpr l,sup_comm y] at u
 rw [← inf_assoc,inf_right_comm x z y,inf_eq_left.mpr l] at v
 linarith only [u,v,vol_modular z y,vol_modular x z]
lemma crop_inf_sup (x y:X) (ht:0≤t):
  crop x t y=(y⊓shift t x)⊔shift (-t) x:=by
 have h:Near (shift (-t) x) (shift t x):=
  (bound_shift _ _).near.symm.trans (bound_shift _ _).near
 rw [crop,sup_comm,h.modular (monotone_shift_left _ (neg_le_self ht)),sup_comm]
variable [CompleteSpace X]
lemma exists_isLUB_mono {ι:Type*} [Preorder ι] [IsDirectedOrder ι] [Nonempty ι]
  {f:ι → X} (hf:Monotone f) (hb:BddAbove (range f)):
  ∃ x,IsLUB (range f) x∧Tendsto f atTop (𝓝 x):=by
 obtain ⟨y,hy⟩:=hb
 have h:Cauchy (map f atTop):=by
  refine Metric.cauchy_iff.mpr ⟨inferInstance,fun ε hε => ?_⟩
  let g i:=dist (f i) y^2
  have gb:BddBelow (range g):=⟨0,by rintro _ ⟨i,rfl⟩; exact sq_nonneg _⟩
  obtain ⟨i,hi⟩:=exists_lt_of_ciInf_lt
   (show iInf g < iInf g + (ε/2)^2 from lt_add_of_pos_right _ (by positivity))
  refine ⟨Metric.ball (f i) (ε/2), ?_, ?_⟩
  · refine mem_map.mpr ((eventually_ge_atTop i).mono fun j hij => ?_)
    change dist (f j) (f i)<ε/2
    rw [dist_comm, ← sq_lt_sq₀ dist_nonneg (by positivity)]
    have p:dist (f i) (f j)^2+g j≤g i:=
     dist_sq_add_of_le (hf hij) (hy (mem_range_self j))
    linarith only [p,hi,ciInf_le gb j]
  · intro a ha b hb
    exact (dist_triangle _ (f i) _).trans_lt
     ((add_lt_add (Metric.mem_ball.mp ha) (by rw [dist_comm]; exact hb)).trans_eq
      (add_halves ε))
 obtain ⟨x,hx⟩:=CompleteSpace.complete h
 change Tendsto f atTop (𝓝 x) at hx
 refine ⟨x,⟨?_,?_⟩,hx⟩
 · rintro _ ⟨i,rfl⟩
   exact ge_of_tendsto hx ((eventually_ge_atTop i).mono fun _ hij => hf hij)
 · intro a ha
   exact le_of_tendsto' hx fun i => ha (mem_range_self i)
lemma exists_isGLB_anti {ι:Type*} [Preorder ι] [IsDirectedOrder ι] [Nonempty ι]
  {f:ι → X} (hf:Antitone f) (hb:BddBelow (range f)):
  ∃ x,IsGLB (range f) x∧Tendsto f atTop (𝓝 x):=
 letI:CompleteSpace Xᵒᵈ:=(inferInstance:CompleteSpace X)
 exists_isLUB_mono (X:=Xᵒᵈ) (f:=fun i => toDual (f i)) hf hb
end CurveBSD.BSD.H2
end
section
open Filter
namespace CurveBSD.BSD.H2
open Set Filter Filter Topology MeasureTheory OrderDual
variable {X:Type*} [Lattice X] [Shifted X]
variable {x y z w:X} {r s t:ℝ}
def area (x y:X):=2 * ∫ t in Ioi (0:ℝ),gap x (shift t y)
lemma area_nonneg (x y:X):0≤area x y:=
 mul_nonneg (by norm_num) (integral_nonneg fun _ => gap_nonneg _ _)
lemma area_of_le (h:x≤y):area x y=0:=by
 have hz:=setIntegral_congr_fun measurableSet_Ioi (μ:=volume)
  (show EqOn (fun t => gap x (shift t y)) (fun _ => 0) (Ioi (0:ℝ)) from
   fun t ht => gap_of_le (h.trans (le_shift_self (le_of_lt ht) _)))
 simp [area,hz]
@[simp] lemma area_self (x:X):area x x=0:=area_of_le le_rfl
@[simp] lemma area_toDual (x y:X):area (toDual x) (toDual y)=area y x:=by
 simp [area,gap_shift_left]
variable [MetricSpace X] [Loose X]
lemma deriv_of_quadratic_upper {f g:ℝ → ℝ} {c:ℝ}
  (hg:Monotone g)
  (hub : ∀ s t,f t≤f s+(t-s)*g s+(t-s)^2*c)
  (s:ℝ):HasDerivAt f (g s) s:=by
 rw [hasDerivAt_iff_isLittleO,Asymptotics.isLittleO_iff]
 intro ε hε
 have hl:Tendsto (fun t => |t-s| * c) (𝓝 s) (𝓝 0):=by
  simpa using ((tendsto_id:Tendsto id (𝓝 s) (𝓝 s)).sub_const s).abs.mul_const c
 filter_upwards [hl.eventually (gt_mem_nhds hε)] with t ht
 rw [smul_eq_mul,Real.norm_eq_abs,Real.norm_eq_abs]
 calc
  _≤(t-s)^2*c:=by
   refine abs_le.mpr ⟨?_,by linarith only [hub s t]⟩
   have hs:0≤(t-s)*(g t-g s):=by
    rcases le_total s t with l|l
    · exact mul_nonneg (sub_nonneg.mpr l) (sub_nonneg.mpr (hg l))
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr l) (sub_nonpos.mpr (hg l))
   linarith only [hs,hub t s]
  _ = |t-s| * c*|t-s| := by rw [← sq_abs]; ring
  _≤_:=mul_le_mul_of_nonneg_right ht.le (abs_nonneg _)
lemma deriv_dist_sq_sup (x y:X) (s:ℝ):
  HasDerivAt (fun t => dist (shift t x) (shift t x⊔y)^2)
   (-2*gap y (shift s x)) s:=by
 refine deriv_of_quadratic_upper (c:=mass X) (g:=fun t => -2*gap y (shift t x)) ?_ ?_ s
 · exact fun _ _ h => mul_le_mul_of_nonpos_left (gap_mono le_rfl (monotone_shift_left x h))
    (by norm_num)
 intro a b
 calc
  _≤dist (shift b x) (shift a x⊔y)^2:=by
   gcongr; exact dist_sup_nearest _ le_sup_right
  _=_:=by
   rw [show shift b x=shift (b-a) (shift a x) by simp,dist_sq_shift,gap,
    sup_comm y]
   ring
lemma deriv_dist_sq_inf (x y:X) (s:ℝ):
  HasDerivAt (fun t => dist (shift t x) (shift t x⊓y)^2)
   (2*gap (shift s x) y) s:=by
 simpa [Function.comp_def] using!
  (deriv_dist_sq_sup (toDual x) (toDual y) (-s)).comp s (hasDerivAt_id' s).neg
lemma deriv_dist_sq_shift (x y:X) (s:ℝ):
  HasDerivAt (fun t => dist (shift t x) y^2)
   (2*(vol (shift s x)-vol y)) s:=by
 simp only [dist_sq_shift,vol_shift]
 have h:=hasDerivAt_id' s
 convert! ((hasDerivAt_const _ (dist x y^2)).add ((h.const_mul 2).mul_const (vol x-vol y))).add
  ((h.pow 2).mul_const (mass X)) using 1
 ring
lemma pyth_of_bound (h:Bound x y):
  dist x (x⊓y)^2+dist x (x⊔y)^2=dist x y^2:=by
 let f:=fun t => dist (shift t x) (shift t x⊓y)^2 +
  dist (shift t x) (shift t x⊔y)^2-dist (shift t x) y^2
 have hd (s):HasDerivAt f 0 s:=by
  convert! ((deriv_dist_sq_inf x y s).add (deriv_dist_sq_sup x y s)).sub
   (deriv_dist_sq_shift x y s) using 1
  linarith only [gap_sub_gap (shift s x) y]
 obtain ⟨R,-,-,k⟩:=h
 simpa [f,k,sub_eq_zero] using
  is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt) (fun s => (hd s).deriv) 0 R
lemma Near.pyth (h:Near x y):
  dist x (x⊓y)^2+dist x (x⊔y)^2=dist x y^2:=
 isClosed_eq (f:=fun y => dist x (x⊓y)^2+dist x (x⊔y)^2)
  (g:=fun y => dist x y^2) (by fun_prop) (by fun_prop)
 |>.closure_subset_iff.mpr (fun _ => pyth_of_bound) h
private lemma trap_aux (x y:X):
  IntegrableOn (fun t => gap y (shift t x)) (Ioi 0) ∧
  Tendsto (fun t => dist (x⊔shift (-t) y) x^2) atTop
   (𝓝 (dist x (x⊔y)^2-area y x)):=by
 let f:=fun t => - (dist (shift t x) (shift t x⊔y)^2)/2
 have hd (s):HasDerivAt f (gap y (shift s x)) s:=by
  convert! (deriv_dist_sq_sup x y s).neg.div_const 2 using 1
  ring
 have hm:Monotone f:=monotone_of_hasDerivAt_nonneg hd fun s => gap_nonneg ..
 have hl:=tendsto_atTop_ciSup hm ⟨0,by
  rintro _ ⟨t,rfl⟩
  exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by norm_num)⟩
 have hi:IntegrableOn (fun t => gap y (shift t x)) (Ioi 0):=
  integrableOn_Ioi_deriv_of_nonneg' (fun s _ => hd s) (fun _ _ => gap_nonneg ..) hl
 rw [area,integral_Ioi_of_hasDerivAt_of_tendsto' (fun s _ => hd s) hi hl]
 refine ⟨hi, ?_⟩
 rw [show f 0 = - (dist x (x⊔y)^2)/2 by simp [f]]
 convert hl.const_mul (-2) using 1
 · ext t
   rw [dist_comm, ← dist_shift_shift t]
   simp [f]; ring
 · congr 1
   ring
lemma integrableOn_gap (x y:X):
  IntegrableOn (fun t => gap y (shift t x)) (Ioi 0):=(trap_aux x y).1
lemma tendsto_dist_sq_tail_sup (x y:X):
  Tendsto (fun t => dist (x⊔shift (-t) y) x^2) atTop
   (𝓝 (dist x (x⊔y)^2-area y x)):=(trap_aux x y).2
lemma tendsto_dist_sq_tail_inf (x y:X):
  Tendsto (fun t => dist (x⊓shift t y) x^2) atTop
   (𝓝 (dist x (x⊓y)^2-area x y)):=by
 simpa using! tendsto_dist_sq_tail_sup (toDual x) (toDual y)
lemma area_le_sup (x y:X):area y x≤dist x (x⊔y)^2:=
 sub_nonneg.mp (ge_of_tendsto' (tendsto_dist_sq_tail_sup x y) (fun _ => sq_nonneg _))
lemma area_le_inf (x y:X):area x y≤dist x (x⊓y)^2:=
 sub_nonneg.mp (ge_of_tendsto' (tendsto_dist_sq_tail_inf x y) (fun _ => sq_nonneg _))
lemma area_sum_le (x y:X):area x y+area y x≤dist x y^2:=
 (add_le_add (area_le_inf ..) (area_le_sup ..)).trans (dist_sq_sort_self_le ..)
lemma Near.area_sup (h:Near x y):area y x=dist x (x⊔y)^2:=by
 have l:=(h.symm.tendsto_sup.dist (tendsto_const_nhds (x:=x))).pow 2
 symm
 simpa [sub_eq_zero] using tendsto_nhds_unique (tendsto_dist_sq_tail_sup ..) l
lemma Near.area_inf (h:Near x y):area x y=dist x (x⊓y)^2:=by
 simpa using! (near_toDual_iff.mpr h).area_sup
lemma Near.area_sum (h:Near x y):area x y+area y x=dist x y^2:=by
 rw [h.area_inf,h.area_sup,h.pyth]
lemma near_iff_area_sum:Near x y ↔ area x y+area y x=dist x y^2:=by
 refine ⟨Near.area_sum,fun h => ?_⟩
 have e₁:dist x (x⊔y)^2-area y x=0:=by
  linarith only [area_le_inf x y,area_le_sup x y,dist_sq_sort_self_le x y,h]
 have e₂:dist x (x⊓y)^2-area x y=0:=by
  linarith only [area_le_inf x y,dist_sq_sort_self_le x y,h,e₁]
 apply Near.symm; apply near_of_edges
 · rw [tendsto_iff_dist_tendsto_zero]
   simpa [Real.sqrt_sq dist_nonneg,e₁] using (tendsto_dist_sq_tail_sup x y).sqrt
 · rw [tendsto_iff_dist_tendsto_zero]
   simpa [Real.sqrt_sq dist_nonneg,e₂] using (tendsto_dist_sq_tail_inf x y).sqrt
lemma area_corner (x y:X):area (x⊔y) (x⊓y)=area x y+area y x:=by
 unfold area
 rw [← mul_add, ← integral_add (integrableOn_gap ..) (integrableOn_gap ..)]
 congr 1
 refine setIntegral_congr_fun measurableSet_Ioi (fun t ht => ?_)
 simp only [shift_inf]
 exact gap_sort_corner (le_shift_self (le_of_lt ht) _) (le_shift_self (le_of_lt ht) _)
lemma Near.dist_sup_inf (h:Near x y):dist (x⊔y) (x⊓y)=dist x y:=by
 have k:=((Near.refl x).sup h).symm.trans ((Near.refl x).inf h)
 apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
 rw [← k.area_sum,area_corner,
  area_of_le (inf_le_left.trans le_sup_left),add_zero,h.area_sum]
end CurveBSD.BSD.H2
end
namespace CurveBSD.BSD.Bound
def ell (x:ℝ):ℝ:=Real.log (1 + |x|)
lemma ell_nonneg (x:ℝ):0≤ell x:=
 Real.log_nonneg (by simp)
@[simp] theorem exp_ell (x:ℝ):Real.exp (ell x)=1 + |x| :=
 Real.exp_log (by positivity)
structure Growth where
 toFun:ℝ → ℝ
 nonneg' : ∀ x,0≤toFun x
 mono':Monotone toFun
 power' : ∃ n:ℕ, ∀ x,0≤x → toFun x≤(2+x)^n
def Growth.eval (P:Growth):ℝ → ℝ:=P.toFun
instance:CoeFun Growth (fun _ => ℝ → ℝ):=⟨Growth.eval⟩
namespace Growth
variable (P:Growth)
lemma nonneg (x:ℝ):0≤P x:=P.nonneg' x
lemma mono:Monotone P:=P.mono'
lemma mono_apply {x y:ℝ} (h:x≤y):P x≤P y:=P.mono h
lemma power : ∃ n:ℕ, ∀ x,0≤x → P x≤(2+x)^n:=P.power'
end Growth
variable {α:Type*}
def Lin (u f:α → ℝ):Prop:=
 ∃ C:ℝ,0≤C ∧ ∀ i, |f i| ≤ C*(1 + |u i|)
def Poly (u f:α → ℝ):Prop:=
 ∃ P:Growth, ∀ i, |f i| ≤ P |u i|
def ExpLin (u f:α → ℝ):Prop:=
 Lin u (fun i => ell (f i))
def Moderate (u f:α → ℝ):Prop:=
 Poly u (fun i => ell (f i))
lemma boundPos (P:Growth) (x:ℝ):0≤ell x∧0≤P x:=
 ⟨ell_nonneg x,P.nonneg x⟩
end CurveBSD.BSD.Bound
end
