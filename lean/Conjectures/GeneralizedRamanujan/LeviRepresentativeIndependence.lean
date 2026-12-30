import Mathlib
import Conjectures.GeneralizedRamanujan.StandardQuotientMatching
import Conjectures.GeneralizedRamanujan.LeviParameterTransport.LocalInductionSteps
namespace ResearchSupport.Defs.Ramanujan.C3
open GroupModel Field Module Integration
noncomputable section
variable {F : Type} [Field F] {n m r : ℕ} {v : Ramanujan.Place F}
  {G : QuasiSplitModel F n} {B : MatrixFrame F m} {D : BasedDual G B r}
  (C : PinnedAction D) (p : PlaceLift v)
abbrev LeviFSAt :=
  ∀ (R : StandardLevi (G.group.localPoints v) r) (K : DualLeviAt C p R)
    (X : Type) [NormedAddCommGroup X] [InnerProductSpace ℂ X]
    (τ : R.analytic.L →* End ℂ X), SquareIntegrableModCenter τ → p.weil →* K.frame.G

variable {C p} (fs : LeviFSAt C p)
variable {R : StandardLevi (G.group.localPoints v) r} (K : DualLeviAt C p R)
    {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℂ X]
    (τ : R.analytic.L →* End ℂ X) (P : LocalWD p.frame K.frame)

def FSSquare : Prop :=
  ∃ h : SquareIntegrableModCenter τ, PureZero P ∧
    ∃ g : K.frame.G, g.val ∈ K.frame.J ∧
      ∀ w, g * fs R K X τ h w * g⁻¹ = P.r w


variable (o : NormalizedOrders F)
  {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  (π : G.group.localPoints v →* End ℂ V)
  (Q : LocalWD p.frame (localDual B p))

def FSGraph : Prop :=
  ∃ (S R : StandardLevi (G.group.localPoints v) r)
    (L : DualLeviAt C p S) (K : DualLeviAt C p R)
    (N : NestedLevi L K) (e : RealExponent S)
    (W X : Type) (_ : NormedAddCommGroup W) (_ : InnerProductSpace ℂ W)
    (_ : NormedAddCommGroup X) (_ : InnerProductSpace ℂ X)
    (σ : S.analytic.L →* End ℂ W) (τ : R.analytic.L →* End ℂ X)
    (P : LocalWD p.frame K.frame),
    UnitaryConstituent N.lower σ (τ.comp N.forget) ∧ FSSquare fs K τ P ∧
    StandardStep L π σ (N.inc.push P) o e Q

def FSAssignment {U : Type} [NormedAddCommGroup U] [InnerProductSpace ℂ U]
    (ρ : G.group.adelic →* End ℂ U) : Prop :=
  ∃ (W : Type) (_ : NormedAddCommGroup W) (_ : InnerProductSpace ℂ W)
    (τ : G.group.localPoints v →* End ℂ W),
    LocalFactor G ρ v τ ∧ FSGraph fs o τ Q
end
end ResearchSupport.Defs.Ramanujan.C3
namespace ResearchSupport.Defs.Ramanujan.C3
open GroupModel Field Module Integration
noncomputable section
variable {F : Type} [Field F] {n m r : ℕ} {v : Ramanujan.Place F}
  {G : QuasiSplitModel F n} {B : MatrixFrame F m} {D : BasedDual G B r}
  (C : PinnedAction D) (p : PlaceLift v)

variable {C p} (f g : LeviFSAt C p)
def FSConjugate : Prop :=
  ∀ (R : StandardLevi (G.group.localPoints v) r) (K : DualLeviAt C p R)
    (X : Type) [NormedAddCommGroup X] [InnerProductSpace ℂ X]
    (τ : R.analytic.L →* End ℂ X) (h : SquareIntegrableModCenter τ),
    ∃ u : K.frame.G, u.val ∈ K.frame.J ∧ ∀ w, u * f R K X τ h w * u⁻¹ = g R K X τ h w

theorem FSConjugate.symm (e : FSConjugate f g) : FSConjugate g f := by
  intro R K X _ _ τ h
  obtain ⟨u,hu,he⟩ := e R K X τ h
  refine ⟨u⁻¹,K.frame.J.inv_mem hu,fun w => ?_⟩
  rw [← he]
  group

theorem change_square (e : FSConjugate f g)
    {R : StandardLevi (G.group.localPoints v) r} (K : DualLeviAt C p R)
    {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℂ X]
    (τ : R.analytic.L →* End ℂ X) (P : LocalWD p.frame K.frame)
    (hp : FSSquare g K τ P) : FSSquare f K τ P := by
  obtain ⟨h,ht,u,hu,hw⟩ := hp
  obtain ⟨b,hb,he⟩ := e R K X τ h
  refine ⟨h,ht,u*b,K.frame.J.mul_mem hu hb,fun w => ?_⟩
  rw [← hw,← he]
  group
end
end ResearchSupport.Defs.Ramanujan.C3
namespace ResearchSupport.Defs.Ramanujan.C3
open GroupModel Field Module Integration
noncomputable section
variable {F : Type} [Field F] {n m r : ℕ} {v : Ramanujan.Place F}
  {G : QuasiSplitModel F n} {B : MatrixFrame F m} {D : BasedDual G B r}
  (C : PinnedAction D) (p : PlaceLift v)
variable {C p} (f g : LeviFSAt C p) (o : NormalizedOrders F)
    {U : Type} [NormedAddCommGroup U] [InnerProductSpace ℂ U]
    (π : G.group.adelic →* End ℂ U)
    (P Q : LocalWD p.frame (localDual B p))

theorem reverse_parameter (h : Matches P Q) : Matches Q P := by
  obtain ⟨a,ha,he,hn⟩ := h
  refine ⟨a⁻¹,B.J.inv_mem ha,fun w => ?_,?_⟩
  · rw [← he]
    group
  rw [← hn]
  exact conjugate_cancel a.val _

theorem compose_parameter (Z : LocalWD p.frame (localDual B p))
    (h : Matches Z P) (e : Matches P Q) : Matches Z Q := by
  obtain ⟨a,ha,he,hn⟩ := h
  obtain ⟨b,hb,hh,hm⟩ := e
  refine ⟨b*a,B.J.mul_mem hb ha,fun w => ?_,?_⟩
  · rw [← hh,← he]
    group
  rw [← hm,← hn,Integration.conj_mul]
  rfl

theorem change_assignment (h : FSConjugate g f) (hm : Matches P Q)
    (hp : FSAssignment f o P π) : FSAssignment g o Q π := by
  obtain ⟨U',a,b,ρ,hρ,S,R,L,K,N,e,W,X,c,d,i,j,σ,τ,Z,hu,hs,hq,Y,hy,he⟩ := hp
  refine ⟨U',a,b,ρ,hρ,S,R,L,K,N,e,W,X,c,d,i,j,σ,τ,Z,hu,?_,hq,Y,hy,?_⟩
  · exact change_square g f h K τ Z hs
  exact compose_parameter P Q _ he hm

theorem assignment_iff (h : FSConjugate f g) (hm : Matches P Q) :
    FSAssignment f o P π ↔ FSAssignment g o Q π :=
  ⟨change_assignment f g o π P Q (FSConjugate.symm f g h) hm,
   change_assignment g f o π Q P h (reverse_parameter P Q hm)⟩
end
end ResearchSupport.Defs.Ramanujan.C3
open ResearchSupport.Defs.Ramanujan.C3
theorem Conjectures.GeneralizedRamanujan.LeviRepresentativeIndependence : (by
  classical
  exact ∀ (F : Type) [Field F] (n m r : ℕ) (v : ResearchSupport.Defs.Ramanujan.Place F)
    (G : ResearchSupport.Defs.Ramanujan.C3.QuasiSplitModel F n) (B : ResearchSupport.Defs.Ramanujan.C3.MatrixFrame F m) (D : ResearchSupport.Defs.Ramanujan.C3.BasedDual G B r)
    (C : ResearchSupport.Defs.Ramanujan.C3.PinnedAction D) (p : ResearchSupport.Defs.Ramanujan.C3.PlaceLift v) (o : ResearchSupport.Defs.Ramanujan.C3.NormalizedOrders F)
    (U : Type) [NormedAddCommGroup U] [InnerProductSpace ℂ U]
    (π : G.group.adelic →* Module.End ℂ U)
    (P Q : ResearchSupport.Defs.Ramanujan.C3.LocalWD p.frame (ResearchSupport.Defs.Ramanujan.C3.localDual B p)),
    let Family := ∀ (R : ResearchSupport.Defs.Ramanujan.C3.StandardLevi (G.group.localPoints v) r) (K : ResearchSupport.Defs.Ramanujan.C3.DualLeviAt C p R)
        (X : Type) [NormedAddCommGroup X] [InnerProductSpace ℂ X]
        (τ : R.analytic.L →* Module.End ℂ X), ResearchSupport.Defs.Ramanujan.C3.SquareIntegrableModCenter τ → p.weil →* K.frame.G
    let selects := fun (fs : Family) (Y : ResearchSupport.Defs.Ramanujan.C3.LocalWD p.frame (ResearchSupport.Defs.Ramanujan.C3.localDual B p)) =>
      ∃ (A : Type) (_ : NormedAddCommGroup A) (_ : InnerProductSpace ℂ A)
        (ρ : G.group.localPoints v →* Module.End ℂ A), ResearchSupport.Defs.Ramanujan.C3.LocalFactor G π v ρ ∧
      ∃ (S R : ResearchSupport.Defs.Ramanujan.C3.StandardLevi (G.group.localPoints v) r)
          (L : ResearchSupport.Defs.Ramanujan.C3.DualLeviAt C p S) (K : ResearchSupport.Defs.Ramanujan.C3.DualLeviAt C p R)
          (N : ResearchSupport.Defs.Ramanujan.C3.NestedLevi L K) (e : ResearchSupport.Defs.Ramanujan.C3.RealExponent S)
          (W X : Type) (_ : NormedAddCommGroup W) (_ : InnerProductSpace ℂ W)
          (_ : NormedAddCommGroup X) (_ : InnerProductSpace ℂ X)
          (σ : S.analytic.L →* Module.End ℂ W) (τ : R.analytic.L →* Module.End ℂ X)
          (Z : ResearchSupport.Defs.Ramanujan.C3.LocalWD p.frame K.frame),
          ResearchSupport.Defs.Ramanujan.C3.UnitaryConstituent N.lower σ (τ.comp N.forget) ∧ (∃ h : ResearchSupport.Defs.Ramanujan.C3.SquareIntegrableModCenter τ, ResearchSupport.Defs.Ramanujan.C3.PureZero Z ∧
          ∃ g : K.frame.G, g.val ∈ K.frame.J ∧
            ∀ w, g * fs R K X τ h w * g⁻¹ = Z.r w) ∧
          ResearchSupport.Defs.Ramanujan.C3.StandardStep L ρ σ (N.inc.push Z) o e Y
    ∀ f g : Family,
      (∀ (R : ResearchSupport.Defs.Ramanujan.C3.StandardLevi (G.group.localPoints v) r) (K : ResearchSupport.Defs.Ramanujan.C3.DualLeviAt C p R)
          (X : Type) [NormedAddCommGroup X] [InnerProductSpace ℂ X]
          (τ : R.analytic.L →* Module.End ℂ X) (h : ResearchSupport.Defs.Ramanujan.C3.SquareIntegrableModCenter τ),
          ∃ u : K.frame.G, u.val ∈ K.frame.J ∧ ∀ w, u * f R K X τ h w * u⁻¹ = g R K X τ h w) →
        ResearchSupport.Defs.Ramanujan.C3.Matches P Q → (selects f P ↔ selects g Q)) := by
  intro F _ n m r v G B D C p o U _ _ π P Q
  dsimp only
  intro f g h hm
  exact assignment_iff f g o π P Q h hm
