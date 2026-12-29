import Mathlib
import Conjectures.GeneralizedRamanujan.AdelicGroupTopology

open ResearchSupport.Defs.Ramanujan ResearchSupport.Defs.Ramanujan.C3 Filter
open scoped RestrictedProduct

set_option maxHeartbeats 400000 in
theorem Conjectures.GeneralizedRamanujan.AdelicPolynomialCurve : (by
  classical
  exact ∀ (k F : Type) [Field k] [Finite k] [Field F]
    [Algebra (RatFunc k) F] [FunctionField k F] (n : ℕ) (H : ResearchSupport.Defs.Ramanujan.C3.GroupModel F n)
    (P : ResearchSupport.Defs.Ramanujan.C3.MatrixSlot n → Polynomial F),
    (∀ (K : Type) [Field K] [Algebra F K] (t : K), ∃ g ∈ H.points K,
      ∀ i, ResearchSupport.Defs.Ramanujan.C3.entriesInv g i = (P i).eval₂ (algebraMap F K) t) →
    ∃ s : ResearchSupport.Defs.Ramanujan.Adeles F → H.adelic,
      Continuous s ∧ ∀ x v i, ResearchSupport.Defs.Ramanujan.C3.entriesInv (s x v).val i =
        (P i).eval₂ (ResearchSupport.Defs.Ramanujan.embedLocal v) (x v)) := by
  classical
  intro k F _ _ _ _ _ n H P hp
  have loc (v : Place F) (x : LocalField v) :
      ∃ g : H.localPoints v, ∀ i, entriesInv g.val i = (P i).eval₂ (embedLocal v) x := by
    letI : Algebra F (LocalField v) := (embedLocal v).toAlgebra
    obtain ⟨g,hg,he⟩ := hp (LocalField v) x
    exact ⟨⟨g,hg⟩,he⟩
  choose f hf using loc
  have cont (v : Place F) : Continuous (f v) := by
    have hc (i : MatrixSlot n) : Continuous (fun x => entriesInv (f v x).val i) := by
      simp_rw [hf]
      exact (P i).continuous_eval₂ _
    have hc' : Continuous (fun x => (f v x).val) := by
      apply Units.continuous_iff.mpr
      constructor
      · exact continuous_matrix fun i j => hc (true,i,j)
      · exact continuous_matrix fun i j => hc (false,i,j)
    exact hc'.subtype_mk _
  have hint (p : Polynomial F) : ∀ᶠ v : Place F in cofinite, ∀ x : LocalField v,
      x ∈ LocalIntegers v → p.eval₂ (embedLocal v) x ∈ LocalIntegers v := by
    induction p using Polynomial.induction_on' with
    | add p q a b =>
      filter_upwards [a,b] with v hv hw x hx
      rw [Polynomial.eval₂_add]
      exact add_mem (hv x hx) (hw x hx)
    | monomial m a =>
      filter_upwards [integralAlmostEverywhere k a] with v hv x hx
      rw [Polynomial.eval₂_monomial]
      exact mul_mem hv (pow_mem hx _)
  have allp : ∀ᶠ v : Place F in cofinite, ∀ i : MatrixSlot n, ∀ x : LocalField v,
      x ∈ LocalIntegers v → (P i).eval₂ (embedLocal v) x ∈ LocalIntegers v :=
    Filter.eventually_all.mpr fun i => hint (P i)
  let T : Set (Place F) := {v | ∀ x : LocalField v, x ∈ LocalIntegers v → f v x ∈ H.level v}
  have hT : T ∈ cofinite := by
    change ∀ᶠ v : Place F in cofinite, ∀ x : LocalField v, x ∈ LocalIntegers v → f v x ∈ H.level v
    apply allp.mono
    intro v hv x hx
    have he (i : MatrixSlot n) : entriesInv (f v x).val i ∈ LocalIntegers v := by
      rw [hf]
      exact hv i x hx
    exact ⟨fun i j => he (true,i,j),fun i j => he (false,i,j)⟩
  let s : Adeles F → H.adelic := fun x => ⟨fun v => f v (x v),by
    filter_upwards [hT,x.property] with v hv hx
    exact hv _ hx⟩
  refine ⟨s,?_,fun x v i => hf v (x v) i⟩
  apply RestrictedProduct.continuous_dom.mpr
  intro S hS
  have hST : cofinite ≤ Filter.principal (S ∩ T) :=
    Filter.le_principal_iff.mpr (Filter.inter_mem (Filter.le_principal_iff.mp hS) hT)
  let g : (Πʳ v : Place F, [LocalField v, LocalIntegers v]_[Filter.principal S]) →
      Πʳ v : Place F, [H.localPoints v, H.level v]_[Filter.principal (S ∩ T)] :=
    fun x => ⟨fun v => f v (x v),by
      rw [Filter.eventually_principal]
      intro v hv
      exact hv.2 (x v) ((Filter.eventually_principal.mp x.property) v hv.1)⟩
  have hg : Continuous g := by
    apply RestrictedProduct.continuous_rng_of_principal.mpr
    exact continuous_pi fun v => (cont v).comp (RestrictedProduct.continuous_eval v)
  exact (RestrictedProduct.continuous_inclusion hST).comp hg

