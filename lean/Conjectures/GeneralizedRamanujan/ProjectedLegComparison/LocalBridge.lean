import Conjectures.GeneralizedRamanujan.ExcursionMinimalQuotient
import Conjectures.GeneralizedRamanujan.NeutralHeckeEmbedding
import Conjectures.GeneralizedRamanujan.LeviParameterTransport.LocalInductionSteps



namespace ResearchSupport.Defs.Ramanujan.C3
noncomputable section
open Field
variable {F : Type} [Field F] {m : ℕ} {B : MatrixFrame F m}
  {ℓ : ℕ} [Fact ℓ.Prime] {ι : PadicAlgCl ℓ ≃+* ℂ}
  {v : Place F} (p : PlaceLift v)

def globalizeWord (i : ExcursionWord p.weil B.G B.J) :
    ExcursionWord (absoluteGaloisGroup F) B.G B.J where
  arity := i.arity
  legs := p.toGlobal ∘ i.legs
  test := i.test
  invariant := i.invariant

theorem restrictWord (s : GlobalLabel F ℓ ι B) (i : ExcursionWord p.weil B.G B.J) :
    jointValue s.σ (globalizeWord (B := B) p i) =
      jointValue (s.σ.comp p.toGlobal) i := rfl

variable {U M : Type} [AddCommGroup U] [Module ℂ U] [AddCommGroup M] [Module ℂ M]
  {T : ExcursionWord (absoluteGaloisGroup F) B.G B.J → Module.End ℂ U}
  {j : M →ₗ[ℂ] U} {s : GlobalLabel F ℓ ι B}
  {A : Type} [Group A] [TopologicalSpace A] (Y : SmoothModule A)
  (Z : ExcursionWord p.weil B.G B.J → BernsteinOperator A)
local instance {H : Type} [Group H] [TopologicalSpace H] (M : SmoothModule H) : AddCommGroup M.V := M.add
local instance {H : Type} [Group H] [TopologicalSpace H] (M : SmoothModule H) : Module ℂ M.V := M.linear

/-- Only use local action on the projected copy. The neutral summand need
not be stable under arbitrary excursion operators. -/
theorem projectionWordComparison (ho : CompatibleAtLevel T j s)
    (Q : LocalWD p.frame (localDual B p)) (ht : LocalWordTest Z Y Q)
    (f : M →ₗ[ℂ] Y.V)
    (bridge : ∀ P : Module.End ℂ U, JointProjection T (jointValue s.σ) P →
      ∃ L : Y.V →ₗ[ℂ] U, (∀ x, L (f x) = P (j x)) ∧
        ∀ i x, T (globalizeWord (B := B) p i) (P (j x)) = L ((Z i).op Y (f x))) :
    jointValue (J := B.J) Q.r = jointValue (s.σ.comp p.toGlobal) := by
  funext i
  rw [← restrictWord (B := B) p s i]
  apply readAtOccurrence ho
  intro P hp x
  obtain ⟨L,hL,hZ⟩ := bridge P hp
  refine (hZ i x).trans ?_
  rw [ht i (f x),map_smul,hL]
  rfl

end
end ResearchSupport.Defs.Ramanujan.C3



namespace ResearchSupport.Defs.Ramanujan.C3
noncomputable section
open WordComparison Field
local instance {H : Type} [Group H] [TopologicalSpace H] (M : SmoothModule H) : AddCommGroup M.V := M.add
local instance {H : Type} [Group H] [TopologicalSpace H] (M : SmoothModule H) : Module ℂ M.V := M.linear
variable {A : Type} [Ring A] [Algebra ℂ A] {G J : Subgroup Aˣ} {n : ℕ}
  {U V Γ Δ : Type} [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V] [Group Γ] [Group Δ]
local instance (L : LegMaps U Γ G J n) (C : Coefficient G J n) : AddCommGroup (L.M C) := L.add C
local instance (L : LegMaps U Γ G J n) (C : Coefficient G J n) : Module ℂ (L.M C) := L.linear C

def LegComparison (φ : Γ →* Δ) (f : V →ₗ[ℂ] U) (S : LegMaps V Γ G J n)
    (T : LegMaps U Δ G J n) : Prop :=
  ∀ C, ∃ t : S.M C →ₗ[ℂ] T.M C,
    (∀ x, t (S.create C x) = T.create C (f x)) ∧
    (∀ g y, t (S.act C g y) = T.act C (φ ∘ g) (t y)) ∧
    ∀ y, T.annihilate C (t y) = f (S.annihilate C y)

theorem transport_three_steps {φ : Γ →* Δ} {f : V →ₗ[ℂ] U} {S : LegMaps V Γ G J n}
    {T : LegMaps U Δ G J n} (h : LegComparison φ f S T)
    (C : Coefficient G J n) (g : Fin n → Γ) (x : V) :
    threeSteps T (φ ∘ g) C (f x) = f (threeSteps S g C x) := by
  obtain ⟨t,hc,ha,hd⟩ := h C
  change T.annihilate C (T.act C (φ ∘ g) (T.create C (f x))) =
    f (S.annihilate C (S.act C g (S.create C x)))
  rw [← hc,← ha,hd]

variable {F : Type} [Field F] {m : ℕ} {B : MatrixFrame F m}
  {ℓ : ℕ} [Fact ℓ.Prime] {ι : PadicAlgCl ℓ ≃+* ℂ}
  {v : Place F} (p : PlaceLift v) {M : Type} [AddCommGroup M] [Module ℂ M]
  {j : M →ₗ[ℂ] U} {s : GlobalLabel F ℓ ι B}
  {H : Type} [Group H] [TopologicalSpace H] (Y : SmoothModule H)
  (Z : ExcursionWord p.weil B.G B.J → BernsteinOperator H)

theorem joint_from_legs
    (S : ∀ n, LegMaps Y.V p.weil B.G B.J n)
    (T : ∀ n, LegMaps U (absoluteGaloisGroup F) B.G B.J n)
    (hz : ∀ i, (Z i).op Y = wordOperator S i)
    (ho : CompatibleAtLevel (wordOperator T) j s)
    (Q : LocalWD p.frame (localDual B p)) (ht : LocalWordTest Z Y Q)
    (f : M →ₗ[ℂ] Y.V)
    (comparison : ∀ P : Module.End ℂ U, JointProjection (wordOperator T) (jointValue s.σ) P →
      ∃ L : Y.V →ₗ[ℂ] U, (∀ x, L (f x) = P (j x)) ∧
        ∀ n, LegComparison p.toGlobal L (S n) (T n)) :
    jointValue (J := B.J) Q.r = jointValue (s.σ.comp p.toGlobal) := by
  apply projectionWordComparison p Y Z ho Q ht f
  intro P hp
  obtain ⟨L,hl,h⟩ := comparison P hp
  refine ⟨L,hl,?_⟩
  intro i x
  rw [← hl,hz]
  exact transport_three_steps (h i.arity) (canonical i) i.legs (f x)

end
end ResearchSupport.Defs.Ramanujan.C3


namespace ResearchSupport.Defs.Ramanujan.C3
noncomputable section
open WordComparison
local instance {H : Type} [Group H] [TopologicalSpace H] (M : SmoothModule H) : AddCommGroup M.V := M.add
local instance {H : Type} [Group H] [TopologicalSpace H] (M : SmoothModule H) : Module ℂ M.V := M.linear
variable {A : Type} [Ring A] [Algebra ℂ A] {G J : Subgroup Aˣ} {Γ : Type} [Group Γ]
  {H : Type} [Group H] [TopologicalSpace H]

/-- Linear data needed for the action on the category of smooth representations.
Its geometric source is a separate requirement. -/
structure SmoothLegs (H : Type) [Group H] [TopologicalSpace H] (Γ : Type) [Group Γ]
    (G J : Subgroup Aˣ) where
  legs : ∀ M : SmoothModule H, ∀ n, LegMaps M.V Γ G J n
  action : ∀ M a n, LegComparison (MonoidHom.id Γ) (M.π a) (legs M n) (legs M n)
  maps : ∀ (M N : SmoothModule H) (f : M.V →ₗ[ℂ] N.V),
    (∀ a x, f (M.π a x) = N.π a (f x)) →
    ∀ n, LegComparison (MonoidHom.id Γ) f (legs M n) (legs N n)

variable [Module.Finite ℂ A]
def SmoothLegs.center (S : SmoothLegs H Γ G J) (i : ExcursionWord Γ G J) :
    BernsteinOperator H where
  op M := wordOperator (S.legs M) i
  equivariant M a x := transport_three_steps (S.action M a i.arity) (canonical i) i.legs x
  naturality M N f hf x :=
    (transport_three_steps (S.maps M N f hf i.arity) (canonical i) i.legs x).symm

theorem SmoothLegs.commute (S : SmoothLegs H Γ G J) (M : SmoothModule H)
    (i j : ExcursionWord Γ G J) :
    Commute (wordOperator (S.legs M) i) (wordOperator (S.legs M) j) :=
  bernstein_commute (S.center i) (S.center j) M

end
end ResearchSupport.Defs.Ramanujan.C3


/-! II V1. Resolve the tempered inducing representation on a standard Levi
by unitary induction from a square integrable representation on a smaller Levi.
The two Levi groups live inside the same ambient local matrix group. -/
namespace ResearchSupport.Defs.Ramanujan.C3
noncomputable section
open GroupModel
variable {F : Type} [Field F] {n m r : ℕ} {v : Ramanujan.Place F}
  {G : QuasiSplitModel F n} {B : MatrixFrame F m} {D : BasedDual G B r}
  {C : PinnedAction D} {p : PlaceLift v}
  {S R : StandardLevi (G.group.localPoints v) r}
  (L : DualLeviAt C p S) (K : DualLeviAt C p R)

structure NestedLevi where
  samePlace : K.embedding.i = L.embedding.i
  smaller : R.L.geom ≤ S.L.geom
  lower : LeviDecomposition S.analytic.L
  parabolic : lower.P = R.analytic.P.comap S.analytic.L.subtype
  unipotent : lower.U = R.analytic.U.comap S.analytic.L.subtype
  levi : lower.L.map S.analytic.L.subtype = R.analytic.L
  inc : FrameInclusion K.frame L.frame

namespace NestedLevi
variable {K L} (N : NestedLevi L K)

def forget : N.lower.L →* R.analytic.L :=
  (S.analytic.L.subtype.comp N.lower.L.subtype).codRestrict _ (fun x => by
    rw [← N.levi]
    exact ⟨x.val,x.property,rfl⟩)

theorem forget_bijective : Function.Bijective N.forget := by
  constructor
  · intro x y he
    exact Subtype.ext (Subtype.ext (congrArg (fun z : R.analytic.L => z.val) he))
  · intro x
    have hx : x.val ∈ N.lower.L.map S.analytic.L.subtype := (le_of_eq N.levi.symm) x.property
    obtain ⟨y,hy,he⟩ := hx
    exact ⟨⟨y,hy⟩,Subtype.ext he⟩

theorem push_weil (P : LocalWD p.frame K.frame) (w : p.weil) :
    (L.inc.push (N.inc.push P)).r w = (K.inc.push P).r w := rfl

theorem push_monodromy (P : LocalWD p.frame K.frame) :
    (L.inc.push (N.inc.push P)).N = (K.inc.push P).N := rfl

end NestedLevi
end
end ResearchSupport.Defs.Ramanujan.C3


/-! II V1. The square integrable datum in the inner Levi is selected by
the local word test there. The outer standard quotient has a tempered
inducing representation obtained from that square integrable datum. -/
namespace ResearchSupport.Defs.Ramanujan.C3
noncomputable section
open GroupModel
variable {F : Type} [Field F] {n m r : ℕ} {v : Ramanujan.Place F}
  {G : QuasiSplitModel F n} {B : MatrixFrame F m} {D : BasedDual G B r}
  {C : PinnedAction D} {p : PlaceLift v}
  {S R : StandardLevi (G.group.localPoints v) r}
  {L : DualLeviAt C p S} {K : DualLeviAt C p R}
  {V W X : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W]
  [NormedAddCommGroup X] [InnerProductSpace ℂ X]
  (N : NestedLevi L K)
  (π : G.group.localPoints v →* Module.End ℂ V)
  (σ : S.analytic.L →* Module.End ℂ W)
  (τ : R.analytic.L →* Module.End ℂ X)
  (T : ExcursionWord p.weil K.frame.G K.frame.J → BernsteinOperator R.analytic.L)
  (P : LocalWD p.frame K.frame)

def TemperedDatum : Prop :=
  UnitaryConstituent N.lower σ (τ.comp N.forget) ∧ SquareCompletion K τ T P

def StandardDatum (o : NormalizedOrders F) (e : RealExponent S)
    (Q : LocalWD p.frame (localDual B p)) : Prop :=
  TemperedDatum N σ τ T P ∧ StandardStep L π σ (N.inc.push P) o e Q

theorem temperedDatum_pure (h : TemperedDatum N σ τ T P) :
    TemperedUnitary τ ∧ PureZero (N.inc.push P) ∧ PureZero (K.inc.push P) := by
  obtain ⟨_,hs,hp,_⟩ := h
  exact ⟨squareToTempered hs,N.inc.preservesPureZero hp,K.inc.preservesPureZero hp⟩

theorem standardDatum_inertia {o : NormalizedOrders F} {e : RealExponent S}
    {Q : LocalWD p.frame (localDual B p)} (h : StandardDatum N π σ τ T P o e Q) :
    ∃ U : LocalWD p.frame (localDual B p), Matches U Q ∧
      U.N = (K.inc.push P).N ∧ ∀ w : p.frame.degree.ker,
        U.r w.val = (K.inc.push P).r w.val := by
  obtain ⟨_,_,Y,hy,hm⟩ := h
  refine ⟨L.inc.push Y,hm,hy.1,fun w => ?_⟩
  exact congrArg (Subgroup.inclusion L.inc.group) (IsRealParameterTwist.inertia L e hy w)

theorem standardDatum_formula {o : NormalizedOrders F} {e : RealExponent S}
    {Q : LocalWD p.frame (localDual B p)} (h : StandardDatum N π σ τ T P o e Q) :
    ∃ g : B.G, g.val ∈ B.J ∧
      (∀ w, g.val * (exponentElement e D p ^ (p.frame.degree w).toAdd * (P.r w).val) *
        g.val⁻¹ = (Q.r w).val) ∧ Integration.conjMap g.val P.N = Q.N := by
  obtain ⟨_,_,Y,hy,g,hg,hw,hn⟩ := h
  refine ⟨g,hg,fun w => ?_,?_⟩
  · have he := congrArg (fun u : B.G => u.val) (hw w)
    change g.val * (Y.r w).val * g.val⁻¹ = (Q.r w).val at he
    rw [hy.2 w] at he
    exact he
  · change Integration.conjMap g.val Y.N = Q.N at hn
    rw [hy.1] at hn
    exact hn

end
end ResearchSupport.Defs.Ramanujan.C3



namespace ResearchSupport.Defs.Ramanujan.C3
noncomputable section
open GroupModel
variable {F : Type} [Field F] {n m r : ℕ} {v : Ramanujan.Place F}
  {G : QuasiSplitModel F n} {B : MatrixFrame F m} {D : BasedDual G B r}
  (C : PinnedAction D) (p : PlaceLift v)

/-- V1 relative to a fixed family of local leg functors.
Identifying this family with geometric local shtuka cohomology is separate. -/
abbrev LeviLegFamily :=
  ∀ (R : StandardLevi (G.group.localPoints v) r) (K : DualLeviAt C p R),
    SmoothLegs R.analytic.L p.weil K.frame.G K.frame.J

variable {C p} (legs : LeviLegFamily C p) (o : NormalizedOrders F)
  {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  (π : G.group.localPoints v →* Module.End ℂ V)
  (Q : LocalWD p.frame (localDual B p))

def LocalInductionGraph : Prop :=
  ∃ (S R : StandardLevi (G.group.localPoints v) r)
    (L : DualLeviAt C p S) (K : DualLeviAt C p R)
    (N : NestedLevi L K) (e : RealExponent S)
    (W X : Type) (_ : NormedAddCommGroup W) (_ : InnerProductSpace ℂ W)
    (_ : NormedAddCommGroup X) (_ : InnerProductSpace ℂ X)
    (σ : S.analytic.L →* Module.End ℂ W) (τ : R.analytic.L →* Module.End ℂ X)
    (P : LocalWD p.frame K.frame),
    StandardDatum N π σ τ (legs R K).center P o e Q

theorem LocalInductionGraph.formula (h : LocalInductionGraph legs o π Q) :
    ∃ (S R : StandardLevi (G.group.localPoints v) r)
      (K : DualLeviAt C p R) (e : RealExponent S) (P : LocalWD p.frame K.frame),
      e.dominant ∧ PureZero P ∧ ∃ g : B.G, g.val ∈ B.J ∧
        (∀ w, g.val * (exponentElement e D p ^ (p.frame.degree w).toAdd * (P.r w).val) *
          g.val⁻¹ = (Q.r w).val) ∧ Integration.conjMap g.val P.N = Q.N := by
  obtain ⟨S,R,L,K,N,e,W,X,a,b,c,d,σ,τ,P,h⟩ := h
  obtain ⟨_,hp,_⟩ := h.1.2
  exact ⟨S,R,K,e,P,h.2.1.1,hp,standardDatum_formula N π σ τ _ P h⟩

end
end ResearchSupport.Defs.Ramanujan.C3
