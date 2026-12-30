import Mathlib
import Conjectures.GeneralizedRamanujan.CuspidalPeriodLattice
import Conjectures.GeneralizedRamanujan.DegreeTwistCuspFactors
import Conjectures.GeneralizedRamanujan.LeviParameterTransport.LocalInductionSteps
section SourceWeightSpan
namespace ResearchSupport.Defs.Ramanujan.C3
noncomputable section
open Submodule
variable {K : Type} [Field K] {r : ℕ}

def weightCharacter (K : Type) [Field K] (a : Weight r) : SplitPoints r K →* K where
  toFun t := (wtEval a t : K)
  map_one' := by simp [wtEval]
  map_mul' := by intro x y; simp [wtEval,mul_zpow,Finset.prod_mul_distrib]

def weightSpan (K : Type) [Field K] (r : ℕ) : Submodule K (SplitPoints r K → K) :=
  span K (Set.range (fun a : Weight r => ⇑(weightCharacter K a)))

theorem weightSpan.one : (1 : SplitPoints r K → K) ∈ weightSpan K r := by
  apply subset_span
  refine ⟨0,?_⟩
  funext t
  simp [weightCharacter,wtEval]

theorem weightSpan.mul {f g : SplitPoints r K → K}
    (hf : f ∈ weightSpan K r) (hg : g ∈ weightSpan K r) : f * g ∈ weightSpan K r := by
  induction hf, hg using Submodule.span_induction₂ with
  | mem_mem x y hx hy =>
    obtain ⟨a,rfl⟩ := hx
    obtain ⟨b,rfl⟩ := hy
    refine subset_span ⟨a+b,?_⟩
    funext t
    simp [weightCharacter,wtEval,zpow_add,Finset.prod_mul_distrib]
  | zero_left => simp
  | zero_right => simp
  | add_left _ _ _ _ _ _ h₁ h₂ => rw [add_mul]; exact add_mem h₁ h₂
  | add_right _ _ _ _ _ _ h₁ h₂ => rw [mul_add]; exact add_mem h₁ h₂
  | smul_left a _ _ _ _ h => rw [smul_mul_assoc]; exact Submodule.smul_mem _ a h
  | smul_right a _ _ _ _ h => rw [mul_smul_comm]; exact Submodule.smul_mem _ a h

end
end ResearchSupport.Defs.Ramanujan.C3
end SourceWeightSpan


section SourceWeightCharacter
namespace ResearchSupport.Defs.Ramanujan.C3
noncomputable section
open Submodule
variable {K : Type} [Field K] {r : ℕ}

theorem weightSpan.character (χ : SplitPoints r K →* K)
    (h : ⇑χ ∈ weightSpan K r) : ∃ a : Weight r, weightCharacter K a = χ := by
  let f : (SplitPoints r K →* K) → (SplitPoints r K → K) := fun u => ⇑u
  let S := Set.range (weightCharacter (r := r) K)
  have hi : LinearIndependent K f := linearIndependent_monoidHom _ _
  have hm : f χ ∈ span K (f '' S) := by
    unfold S
    rw [← Set.range_comp]
    exact h
  exact ((hi.linearIndepOn S).mem_span_iff.mp hm) (hi.linearIndepOn _)

theorem LaurentCoord.span_mem {f : SplitPoints r K → K} (h : LaurentCoord f) :
    f ∈ weightSpan K r := by
  obtain ⟨s,c,hc⟩ := h
  have he : f = ∑ a ∈ s, c a • ⇑(weightCharacter K a) := by
    funext t
    rw [hc,Finset.sum_apply]
    rfl
  rw [he]
  exact Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (subset_span ⟨a,rfl⟩)

theorem LaurentCoord.inv_mem {f : SplitPoints r K → K} (h : LaurentCoord f) :
    (fun t => f t⁻¹) ∈ weightSpan K r := by
  obtain ⟨s,c,hc⟩ := h
  have he : (fun t => f t⁻¹) = ∑ a ∈ s, c a • ⇑(weightCharacter K (-a)) := by
    funext t
    rw [Finset.sum_apply,hc]
    simp [weightCharacter,wtEval]
  rw [he]
  exact Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (subset_span ⟨-a,rfl⟩)

end
end ResearchSupport.Defs.Ramanujan.C3
end SourceWeightCharacter


section SourceTorusRegularSpan
namespace ResearchSupport.Defs.Ramanujan.C3
noncomputable section
open Submodule
variable {K : Type} [Field K] {r : ℕ}

open MvPolynomial
variable {n : ℕ} {H : Subgroup (GLPoints n K)} (T : TorusChart r H)

theorem TorusChart.entries_span (i : MatrixSlot n) :
    (fun t => entriesInv (T.t t) i) ∈ weightSpan K r := by
  rcases i with ⟨b,j,l⟩
  cases b
  · simpa only [entriesInv,Bool.false_eq_true,ite_false,map_inv] using (T.regular j l).inv_mem
  · exact (T.regular j l).span_mem

theorem TorusChart.regular_span {F : Type} [Field F] (φ : F →+* K) (p : Reg n F) :
    (fun t => eval₂ φ (entriesInv (T.t t)) p) ∈ weightSpan K r := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    simp only [eval₂_C]
    have he : (fun _ : SplitPoints r K => φ a) = φ a • (1 : SplitPoints r K → K) := by
      ext; simp
    rw [he]
    exact Submodule.smul_mem _ _ weightSpan.one
  | add p q hp hq =>
    simp only [eval₂_add]
    exact add_mem hp hq
  | mul_X p i hp =>
    simp only [eval₂_mul,eval₂_X]
    exact weightSpan.mul hp (T.entries_span i)

end
end ResearchSupport.Defs.Ramanujan.C3
end SourceTorusRegularSpan
section SourceDegreeDataExists
namespace ResearchSupport.Defs.Ramanujan.C3
noncomputable section
variable {F : Type} [Field F] {n m r : ℕ} {H : GroupModel F n}

theorem RationalCharacter.weight_exists (c : RationalCharacter H) (T : TorusChart r H.geom) :
    ∃ a : Weight r, ∀ t, c.χ (AlgebraicClosure F) ⟨T.t t,T.inside ⟨_,rfl⟩⟩ = wtEval a t := by
  let K := AlgebraicClosure F
  let incl : SplitPoints r K →* H.geom :=
    T.t.codRestrict H.geom (fun t => T.inside ⟨t,rfl⟩)
  let χ := (Units.coeHom K).comp ((c.χ K).comp incl)
  have he : ⇑χ = fun t => MvPolynomial.eval₂ (algebraMap F K) (entriesInv (T.t t)) c.p :=
    funext fun t => c.value K (incl t)
  obtain ⟨a,ha⟩ := weightSpan.character χ (by rw [he];exact T.regular_span _ _)
  exact ⟨a,fun t => Units.ext (DFunLike.congr_fun ha t).symm⟩

variable {G : QuasiSplitModel F n} {B : MatrixFrame F m}
  {k : Type} [Field k] [Finite k] [Algebra (RatFunc k) F] [FunctionField k F]
  {η : G.group.adelic →* ℂˣ}

theorem UnitaryDegreeCharacter.dual_data (h : UnitaryDegreeCharacter k η) (D : BasedDual G B r) :
    Nonempty (DualDegreeData k D η) := by
  obtain ⟨hr,hs,o,d,c,z,hu,hf,he⟩ := h
  choose a ha using fun i => (c i).weight_exists D.source
  exact ⟨⟨o,d,c,a,z,hu,hf,hr,hs,he,ha⟩⟩

end
end ResearchSupport.Defs.Ramanujan.C3
end SourceDegreeDataExists
namespace ResearchSupport.Defs.Ramanujan.C3
open GroupModel Field Module
noncomputable section
variable {F : Type} [Field F] {n m r : ℕ} {v : Ramanujan.Place F}
  {G : QuasiSplitModel F n} {B : MatrixFrame F m} {D : BasedDual G B r}
  {k : Type} [Field k] [Finite k] [Algebra (RatFunc k) F] [FunctionField k F]
  {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  {π : G.group.adelic →* Module.End ℂ V} {e : V →ₗ[ℂ] ℂ}
open Conjectures.GeneralizedRamanujan


structure DegreeSetup (k : Type) [Field k] [Finite k] [Algebra (RatFunc k) F] [FunctionField k F]
    (D : BasedDual G B r) (π : G.group.adelic →* End ℂ V) where
  η : G.group.adelic →* ℂˣ
  norm : CenterNormalization k π η
  d : DualDegreeData k D η
  Λ : CenterLattice G.group k
  discrete : DiscreteTopology ↥((G.group.diagonal k).range ⊔ Λ.subgroup)
  hz : Λ.subgroup ≤ (twistAction π η).ker
  e : V →ₗ[ℂ] ℂ
  hne : e ≠ 0
  hr : RationalEval k (twistAction π η) e
  hc : CompactModuloCenter G k (twistAction π η) e
  hu : Cuspidal G k (twistAction π η) e
  hg : GloballyGeneric G k (twistAction π η) e

theorem degree_setup (D : BasedDual G B r) (h0 : GenericUnitaryCusp G k π) :
    Nonempty (DegreeSetup k D π) ∧ ∀ η, CenterNormalization k π η →
      ∃ P : DegreeSetup k D π, P.η = η := by
  have a : ∀ η, CenterNormalization k π η → ∃ P : DegreeSetup k D π, P.η = η := by
    intro η hn
    obtain ⟨Λ,hz,hd⟩ := CuspidalPeriodLattice F k n G V π h0 η hn
    obtain ⟨d⟩ := hn.1.dual_data D
    obtain ⟨_,e,he,hr,hc,hu,hg⟩ := (DegreeTwistCuspFactors F k n G V π η h0 hn.1).1
    exact ⟨⟨η,hn,d,Λ,hd,hz,e,he,hr,hc,hu,hg⟩,rfl⟩
  obtain ⟨η,hn⟩ := GRPeriods.normalization_of_local G k π (GRPeriods.local_linear G) h0
  exact ⟨⟨(a η hn).choose⟩,a⟩

end
end ResearchSupport.Defs.Ramanujan.C3
open ResearchSupport.Defs.Ramanujan.C3
theorem Conjectures.GeneralizedRamanujan.NormalizedCuspidalData : (by
  classical
  exact ∀ (F k : Type) [Field F] [Field k] [Finite k] [Algebra (RatFunc k) F] [FunctionField k F]
 (n m r : ℕ) (G : ResearchSupport.Defs.Ramanujan.C3.QuasiSplitModel F n) (B : ResearchSupport.Defs.Ramanujan.C3.MatrixFrame F m) (D : ResearchSupport.Defs.Ramanujan.C3.BasedDual G B r)
 (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℂ V] (π : G.group.adelic →* Module.End ℂ V),
 ResearchSupport.Defs.Ramanujan.C3.GenericUnitaryCusp G k π →
 (∃ η, ResearchSupport.Defs.Ramanujan.C3.CenterNormalization k π η) ∧
 ∀ η, ResearchSupport.Defs.Ramanujan.C3.CenterNormalization k π η →
 Nonempty (ResearchSupport.Defs.Ramanujan.C3.DualDegreeData k D η) ∧
 ∃ (Λ : ResearchSupport.Defs.Ramanujan.C3.CenterLattice G.group k) (e : V →ₗ[ℂ] ℂ),
 DiscreteTopology ↥((G.group.diagonal k).range ⊔ Λ.subgroup) ∧
 Λ.subgroup ≤ (ResearchSupport.Defs.Ramanujan.C3.twistAction π η).ker ∧ e ≠ 0 ∧
 ResearchSupport.Defs.Ramanujan.C3.GroupModel.RationalEval k (ResearchSupport.Defs.Ramanujan.C3.twistAction π η) e ∧
 ResearchSupport.Defs.Ramanujan.C3.CompactModuloCenter G k (ResearchSupport.Defs.Ramanujan.C3.twistAction π η) e ∧
 ResearchSupport.Defs.Ramanujan.C3.Cuspidal G k (ResearchSupport.Defs.Ramanujan.C3.twistAction π η) e ∧
 ResearchSupport.Defs.Ramanujan.C3.GloballyGeneric G k (ResearchSupport.Defs.Ramanujan.C3.twistAction π η) e) := by
  intro F k _ _ _ _ _ n m r G B D V _ _ π h
  obtain ⟨⟨P⟩,a⟩ := degree_setup D h
  refine ⟨⟨P.η,P.norm⟩,?_⟩
  intro η hn
  obtain ⟨Q,rfl⟩ := a η hn
  exact ⟨⟨Q.d⟩,Q.Λ,Q.e,Q.discrete,Q.hz,Q.hne,Q.hr,Q.hc,Q.hu,Q.hg⟩
