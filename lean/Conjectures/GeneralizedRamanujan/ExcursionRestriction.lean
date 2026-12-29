import Mathlib
import Conjectures.GeneralizedRamanujan.ExcursionMinimalQuotient
import Conjectures.GeneralizedRamanujan.FullJointSupport
namespace ResearchSupport.Defs.Ramanujan.C3
open Module
noncomputable section
variable {U W M X : Type} [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U]
  [AddCommGroup W] [Module ℂ W] [AddCommGroup M] [Module ℂ M]
  [TopologicalSpace X] {ℓ : ℕ} [Fact ℓ.Prime] (ι : PadicAlgCl ℓ ≃+* ℂ)

theorem matrix_continuity (E : M →ₗ[ℂ] (U →ₗ[ℂ] W)) (he : Function.Injective E)
    (a : X → M) (hc : ∀ u : U, ∀ l : Module.Dual ℂ W,
      Continuous fun x => ι.symm (l (E (a x) u))) (f : Module.Dual ℂ M) :
    Continuous fun x => ι.symm (f (a x)) := by
  let b := Module.finBasis ℂ U
  let I := Fin (finrank ℂ U)
  let A : M →ₗ[ℂ] (I → W) := LinearMap.pi fun i => (LinearMap.applyₗ (b i)).comp E
  have hi : Function.Injective A := by
    intro x y h
    exact he (b.ext fun i => congrFun h i)
  obtain ⟨B,hB⟩ := A.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hi)
  let l : I → Module.Dual ℂ W := fun i =>
    (f.comp B).comp (LinearMap.single ℂ (fun _ : I => W) i)
  have decomp (z : M) : f z = ∑ i : I, l i (E z (b i)) := by
    have hs : A z = ∑ i : I, LinearMap.single ℂ (fun _ : I => W) i (E z (b i)) := by
      funext j
      rw [Finset.sum_apply, Finset.sum_eq_single j]
      · simp [A]
      · intro i _ hn
        simp [Pi.single_eq_of_ne (Ne.symm hn)]
      · simp
    have hz : B (A z) = z := DFunLike.congr_fun hB z
    calc
      f z = (f.comp B) (A z) := by rw [LinearMap.comp_apply,hz]
      _ = _ := by rw [hs,map_sum]; rfl
  simp_rw [decomp,map_sum]
  exact continuous_finsetSum _ fun i _ => hc (b i) (l i)
end
end ResearchSupport.Defs.Ramanujan.C3

namespace ResearchSupport.Defs.Ramanujan.C3
open Module WordComparison
noncomputable section
variable {A : Type} [Ring A] [Algebra ℂ A] [Module.Finite ℂ A]
  {Γ U W : Type} [Group Γ] [TopologicalSpace Γ] [AddCommGroup U] [Module ℂ U]
  [AddCommGroup W] [Module ℂ W]
  {G J : Subgroup Aˣ} {ℓ : ℕ} [Fact ℓ.Prime]
  (R : ExcursionWord Γ G J → Module.End ℂ W)
  (h : J ≤ G) (ι : PadicAlgCl ℓ ≃+* ℂ)

structure AmbientIdentities : Prop where
  constants : ∀ {n} (x : Fin n → Γ) (z : ℂ), R (wordOfTest h (algebraMap ℂ _ z) x) =
    algebraMap ℂ _ z
  additive : ∀ {n} (x : Fin n → Γ) f g, R (wordOfTest h (f+g) x) =
    R (wordOfTest h f x) + R (wordOfTest h g x)
  multiplicative : ∀ {n} (x : Fin n → Γ) f g, R (wordOfTest h (f*g) x) =
    R (wordOfTest h f x) * R (wordOfTest h g x)
  substitution : ∀ {n m} (s : Fin m → LegExpr n) (x : Fin n → Γ) f,
    R (wordOfTest h (LegExpr.pull G J s f) x) = R (wordOfTest h f (LegExpr.applyTo s x))
  matrix : ∀ {n} (f : invariantTuples G J n) (w : W) (l : Module.Dual ℂ W),
    Continuous fun x => ι.symm (l (R (wordOfTest h f x) w))

theorem restrict_relations [Module.Finite ℂ U]
    (L : ∀ n, LegMaps U Γ G J n)
    (e : U →ₗ[ℂ] W) (he : Function.Injective e)
    (ht : ∀ i u, e ((wordOperator L) i u) = R i (e u))
    (H : AmbientIdentities R h ι) : OperatorRelations (wordOperator L) h ι where
  representative i := by
    apply Subtype.ext
    let w := wordOfTest h i.asTest i.legs
    change threeSteps (L i.arity) i.legs (canonical w) = wordOperator L i
    apply wordOperator_eq
    intro a
    exact (cyclic_coefficient (evalLegs G w.test) a).trans
      (congrFun (test_roundtrip h i.legs i.asTest) a)
  constants x z := by
    apply Subtype.ext
    apply LinearMap.ext
    intro u
    apply he
    change e ((wordOperator L) _ u) = e (z • u)
    rw [ht,H.constants,map_smul]
    rfl
  additive x f g := by
    apply Subtype.ext
    apply LinearMap.ext
    intro u
    apply he
    change e ((wordOperator L) _ u) = e ((wordOperator L) _ u + (wordOperator L) _ u)
    rw [map_add,ht,ht,ht,H.additive]
    rfl
  multiplicative x f g := by
    apply Subtype.ext
    apply LinearMap.ext
    intro u
    apply he
    change e ((wordOperator L) _ u) = e ((wordOperator L) _ ((wordOperator L) _ u))
    rw [ht,ht,ht,H.multiplicative]
    rfl
  substitution s x f := by
    apply Subtype.ext
    apply LinearMap.ext
    intro u
    apply he
    change e ((wordOperator L) _ u) = e ((wordOperator L) _ u)
    rw [ht,ht,H.substitution]
  continuous f l := by
    let E : wordAlgebra (wordOperator L) →ₗ[ℂ] (U →ₗ[ℂ] W) :=
      (LinearMap.compRight ℂ e).comp (wordAlgebra (wordOperator L)).val.toLinearMap
    have hi : Function.Injective E := by
      intro x y eq
      exact Subtype.ext (LinearMap.ext fun u => he (DFunLike.congr_fun eq u))
    apply matrix_continuity ι E hi (fun x => operatorTest (wordOperator L) h x f) _ l
    intro u q
    change Continuous fun x => ι.symm (q (e ((wordOperator L) (wordOfTest h f x) u)))
    simp_rw [ht]
    exact H.matrix f (e u) q
end
end ResearchSupport.Defs.Ramanujan.C3

open ResearchSupport.Defs.Ramanujan.C3
theorem Conjectures.GeneralizedRamanujan.ExcursionRestriction : (by
  classical
  exact ∀ (A Γ U W : Type) [Ring A] [Algebra ℂ A] [Module.Finite ℂ A]
    [Group Γ] [TopologicalSpace Γ] [AddCommGroup U] [Module ℂ U] [Module.Finite ℂ U]
    [AddCommGroup W] [Module ℂ W] (G J : Subgroup Aˣ) (h : J ≤ G)
    (ℓ : ℕ) [Fact ℓ.Prime] (ι : PadicAlgCl ℓ ≃+* ℂ)
    (L : ∀ n, ResearchSupport.Defs.Ramanujan.C3.WordComparison.LegMaps U Γ G J n)
    (R : ResearchSupport.Defs.Ramanujan.C3.ExcursionWord Γ G J → Module.End ℂ W) (e : U →ₗ[ℂ] W),
    Function.Injective e → (∀ i u, e (ResearchSupport.Defs.Ramanujan.C3.WordComparison.wordOperator L i u) = R i (e u)) →
    (∀ {n} (x : Fin n → Γ) (z : ℂ), R (ResearchSupport.Defs.Ramanujan.C3.wordOfTest h (algebraMap ℂ _ z) x) = algebraMap ℂ _ z) →
    (∀ {n} (x : Fin n → Γ) f g, R (ResearchSupport.Defs.Ramanujan.C3.wordOfTest h (f+g) x) =
      R (ResearchSupport.Defs.Ramanujan.C3.wordOfTest h f x) + R (ResearchSupport.Defs.Ramanujan.C3.wordOfTest h g x)) →
    (∀ {n} (x : Fin n → Γ) f g, R (ResearchSupport.Defs.Ramanujan.C3.wordOfTest h (f*g) x) =
      R (ResearchSupport.Defs.Ramanujan.C3.wordOfTest h f x) * R (ResearchSupport.Defs.Ramanujan.C3.wordOfTest h g x)) →
    (∀ {n m} (s : Fin m → ResearchSupport.Defs.Ramanujan.C3.LegExpr n) (x : Fin n → Γ) f,
      R (ResearchSupport.Defs.Ramanujan.C3.wordOfTest h (ResearchSupport.Defs.Ramanujan.C3.LegExpr.pull G J s f) x) = R (ResearchSupport.Defs.Ramanujan.C3.wordOfTest h f (ResearchSupport.Defs.Ramanujan.C3.LegExpr.applyTo s x))) →
    (∀ {n} (f : ResearchSupport.Defs.Ramanujan.C3.invariantTuples G J n) (w : W) (l : Module.Dual ℂ W),
      Continuous fun x => ι.symm (l (R (ResearchSupport.Defs.Ramanujan.C3.wordOfTest h f x) w))) →
    ResearchSupport.Defs.Ramanujan.C3.OperatorRelations (ResearchSupport.Defs.Ramanujan.C3.WordComparison.wordOperator L) h ι ∧
    ∀ i, R i = 0 → ResearchSupport.Defs.Ramanujan.C3.WordComparison.wordOperator L i = 0) := by
  intro A Γ U W _ _ _ _ _ _ _ _ _ _ G J h ℓ _ ι L R e he ht hc ha hm hs hw
  refine ⟨restrict_relations R h ι L e he ht ⟨hc,ha,hm,hs,hw⟩,?_⟩
  intro i hi
  apply LinearMap.ext
  intro u
  apply he
  rw [ht,hi]
  exact (map_zero e).symm
