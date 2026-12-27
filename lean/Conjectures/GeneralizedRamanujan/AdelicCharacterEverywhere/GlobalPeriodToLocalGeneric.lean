import Mathlib

/-! Local analytic definitions for EDGE IV, C3. Only groups of local points
and their smooth unitary representations are treated in this file. -/
namespace ResearchSupport.Defs.Ramanujan
noncomputable section
open MeasureTheory
variable {G V : Type} [Group G] [TopologicalSpace G]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- A smooth vector has an open subgroup of stabilizers. -/
def SmoothVector (π : G →* Module.End ℂ V) (x : V) : Prop :=
  IsOpen {g : G | π g x = x}

/-- The algebraic action preserves the given inner product. -/
def IsUnitaryAction (π : G →* Module.End ℂ V) : Prop :=
  ∀ g x y, inner ℂ (π g x) (π g y) = inner ℂ x y

/-- Scalar unitary action of the center. -/
def HasUnitaryCenter (π : G →* Module.End ℂ V) : Prop :=
  ∃ χ : Subgroup.center G →* ℂˣ, (∀ z, ‖(χ z : ℂ)‖ = 1) ∧
    ∀ z x, π z.val x = (χ z : ℂ) • x

/-- Whittaker functionals for a specified unipotent subgroup and character.
Nondegeneracy of the character is a separate root-datum condition. -/
def HasWhittaker (π : G →* Module.End ℂ V) (U : Subgroup G) (ψ : U →* ℂˣ) : Prop :=
  ∃ L : V →ₗ[ℂ] ℂ, L ≠ 0 ∧ ∀ u x, L (π u.val x) = (ψ u : ℂ) * L x

/-- The absolute coefficient descends to the central quotient. -/
def Descends (π : G →* Module.End ℂ V) (x y : V)
    (c : G ⧸ Subgroup.center G → ℝ) : Prop :=
  ∀ g : G, c (QuotientGroup.mk g) = ‖inner ℂ (π g x) y‖

/-- Integrability criterion modulo the center with the Borel Haar measure
fixed by the caller. The existence clause prevents vacuous descent. -/
def CoefficientBound (π : G →* Module.End ℂ V)
    (μ : @Measure (G ⧸ Subgroup.center G) (borel _)) : Prop :=
  letI : MeasurableSpace (G ⧸ Subgroup.center G) := borel _
  ∀ x y, SmoothVector π x → SmoothVector π y →
    ∃ c, Descends π x y c ∧ ∀ ε : ℝ, 0 < ε → MemLp c (ENNReal.ofReal (2 + ε)) μ

end
end ResearchSupport.Defs.Ramanujan
namespace ResearchSupport.Defs.Ramanujan
noncomputable section
open scoped RestrictedProduct
/-- All places, with no affine chart or distinguished place removed.
Only used for fields finite over a rational function field over a finite field. -/
def Place (F : Type) [Field F] := {v : ValuationSubring F // IsDiscreteValuationRing v}
abbrev LocalField {F : Type} [Field F] (v : Place F) :=
  v.val.valuation.Completion

variable {ι : Type} {G : ι → Type} [∀ i, Group (G i)] (K : ∀ i, Subgroup (G i))
abbrev AdelicGroup := Πʳ i, [G i, (K i : Set (G i))]

variable {U V : Type} [NormedAddCommGroup U] [InnerProductSpace ℂ U]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- Irreducibility on the algebraic space of smooth vectors. -/
def SmoothIrreducible {A : Type} [Group A] (ρ : A →* Module.End ℂ U) : Prop :=
  Nontrivial U ∧ ∀ S : Submodule ℂ U, (∀ a x, x ∈ S → ρ a x ∈ S) → S = ⊥ ∨ S = ⊤

variable [DecidableEq ι] (v : ι)
abbrev atPlace : G v →* AdelicGroup K := RestrictedProduct.mulSingleMonoidHom K v

/-- Occurrence in the algebraic restriction to one place. -/
def OccursAt (ρ : AdelicGroup K →* Module.End ℂ U) (π : G v →* Module.End ℂ V) : Prop :=
  ∃ T : V →ₗ[ℂ] U, T ≠ 0 ∧ ∀ g x, T (π g x) = ρ (atPlace K v g) (T x)

/-- A global translate splits into its v part and a commuting away part. -/
theorem splitAway (a : AdelicGroup K) :
    ∃ b : AdelicGroup K, a = b * atPlace K v (a v) ∧
      ∀ g, b * atPlace K v g = atPlace K v g * b := by
  let b := a * (atPlace K v (a v))⁻¹
  refine ⟨b, by simp [b], fun g => ?_⟩
  have one : b v = 1 := by
    change a v * (RestrictedProduct.mulSingle K v (a v) v)⁻¹ = 1
    rw [RestrictedProduct.mulSingle_eq_same, mul_inv_cancel]
  apply RestrictedProduct.ext
  intro i
  change b i * RestrictedProduct.mulSingle K v g i = RestrictedProduct.mulSingle K v g i * b i
  by_cases h : i = v
  · subst i
    rw [one, one_mul, mul_one]
  · rw [RestrictedProduct.mulSingle_eq_of_ne K g h, mul_one, one_mul]

/-- A nonzero global equivariant functional yields a nonzero equivariant
functional on every occurring local factor. No tensor spanning assumption. -/
theorem whittakerAtPlace
    (ρ : AdelicGroup K →* Module.End ℂ U) (π : G v →* Module.End ℂ V)
    (N : Subgroup (AdelicGroup K)) (ψ : N →* ℂˣ)
    (hi : SmoothIrreducible ρ) (ho : OccursAt K v ρ π) (hw : HasWhittaker ρ N ψ) :
    HasWhittaker π (N.comap (atPlace K v)) (ψ.comp ((atPlace K v).subgroupComap N)) := by
  obtain ⟨T, hn, ht⟩ := ho
  obtain ⟨L, hl, he⟩ := hw
  let S : Submodule ℂ U :=
    { add_mem' := by
        intro x y hx hy a
        rw [map_add, map_add, hx a, hy a, add_zero]
      carrier := {x | ∀ a, L (ρ a x) = 0}
      zero_mem' := by intro a; simp
      smul_mem' := by
        intro r x hx a
        rw [map_smul, map_smul, hx a, smul_zero] }
  have hs : S = ⊥ := by
    apply (hi.2 S (by
      intro a x hx b
      change L ((ρ b * ρ a) x) = 0
      rw [← map_mul]
      exact hx (b * a))).resolve_right
    intro top
    apply hl
    ext x
    have hx : x ∈ S := top.symm ▸ Submodule.mem_top
    simpa using hx 1
  obtain ⟨x, hx⟩ : ∃ x, T x ≠ 0 := by
    by_contra! h
    exact hn (LinearMap.ext h)
  obtain ⟨a, ha⟩ : ∃ a, L (ρ a (T x)) ≠ 0 := by
    by_contra! h
    have hm : T x ∈ S := h
    rw [hs, Submodule.mem_bot] at hm
    exact hx hm
  obtain ⟨b, hb, hc⟩ := splitAway K v a
  refine ⟨L.comp ((ρ b).comp T), ?_, ?_⟩
  · intro h
    apply ha
    rw [hb, map_mul]
    change L (ρ b (ρ (atPlace K v (a v)) (T x))) = 0
    rw [← ht]
    exact DFunLike.congr_fun h (π (a v) x)
  · intro u y
    change L (ρ b (T (π u.val y))) = _
    rw [ht]
    change L ((ρ b * ρ (atPlace K v u.val)) (T y)) = _
    rw [← map_mul, hc, map_mul]
    exact he ((atPlace K v).subgroupComap N u) (ρ b (T y))

end
end ResearchSupport.Defs.Ramanujan

namespace ResearchSupport.Defs.Ramanujan
noncomputable section
open MeasureTheory
variable {A U : Type} [Group A] [NormedAddCommGroup U] [InnerProductSpace ℂ U]
  (ρ : A →* Module.End ℂ U) (N : Subgroup A) (Γ : Subgroup N)
  (ψ : N →* ℂˣ) (e : U →ₗ[ℂ] ℂ)

/-- Using nΓ and the inverse argument implements the usual integral on Γ\N.
Here e is evaluation at the identity on the space of automorphic forms. -/
def integrand (x : U) (q : N ⧸ Γ) : ℂ :=
  (ψ q.out : ℂ) * e (ρ (q.out.val)⁻¹ x)

theorem integrand_mk
    (hψ : Γ ≤ ψ.ker) (he : ∀ γ ∈ Γ, ∀ x, e (ρ γ.val x) = e x)
    (x : U) (n : N) :
    integrand ρ N Γ ψ e x (QuotientGroup.mk n) = (ψ n : ℂ) * e (ρ n.val⁻¹ x) := by
  let q : N ⧸ Γ := QuotientGroup.mk n
  let m := q.out
  have hm : (QuotientGroup.mk m : N ⧸ Γ) = QuotientGroup.mk n := Quotient.out_eq q
  have h : m⁻¹ * n ∈ Γ := QuotientGroup.eq.mp hm
  have hχ : ψ (m⁻¹ * n) = 1 := hψ h
  rw [map_mul, map_inv, inv_mul_eq_one] at hχ
  have hh := he (m⁻¹ * n) h (ρ n.val⁻¹ x)
  rw [Subgroup.coe_mul, Subgroup.coe_inv, ← mul_apply_eq_comp, ← map_mul,
      mul_inv_cancel_right] at hh
  change (ψ m : ℂ) * e (ρ m.val⁻¹ x) = _
  rw [hχ, hh]

variable [MeasurableSpace (N ⧸ Γ)] [MeasurableConstSMul N (N ⧸ Γ)]
  (μ : Measure (N ⧸ Γ)) [SMulInvariantMeasure N (N ⧸ Γ) μ]

theorem periodWhittaker
    (hψ : Γ ≤ ψ.ker) (he : ∀ γ ∈ Γ, ∀ x, e (ρ γ.val x) = e x)
    (hi : ∀ x, Integrable (integrand ρ N Γ ψ e x) μ)
    (hn : ∃ x, (∫ q, integrand ρ N Γ ψ e x q ∂μ) ≠ 0) :
    HasWhittaker ρ N ψ := by
  let F := integrand ρ N Γ ψ e
  let L : U →ₗ[ℂ] ℂ :=
    { toFun := fun x => ∫ q, F x q ∂μ
      map_add' := by
        intro x y
        rw [← integral_add (hi x) (hi y)]
        congr 1
        funext q
        simp [F, integrand, mul_add]
      map_smul' := by
        intro r x
        change (∫ q, F (r • x) q ∂μ) = r • ∫ q, F x q ∂μ
        rw [← integral_smul]
        congr 1
        funext q
        simp [F, integrand, smul_eq_mul, mul_left_comm] }
  refine ⟨L, ?_, ?_⟩
  · obtain ⟨x, hx⟩ := hn
    intro hz
    exact hx (DFunLike.congr_fun hz x)
  · intro n x
    change (∫ q, F (ρ n.val x) q ∂μ) = (ψ n : ℂ) * ∫ q, F x q ∂μ
    rw [← integral_smul_eq_self (g := n) (F (ρ n.val x)), ← integral_const_mul]
    congr 1
    funext q
    obtain ⟨m, rfl⟩ := QuotientGroup.mk_surjective q
    rw [MulAction.Quotient.smul_mk, smul_eq_mul]
    dsimp only [F]
    rw [integrand_mk ρ N Γ ψ e hψ he, integrand_mk ρ N Γ ψ e hψ he,
        map_mul, Units.val_mul, Subgroup.coe_mul, mul_inv_rev,
        ← mul_apply_eq_comp, ← map_mul, inv_mul_cancel_right, mul_assoc]

end
end ResearchSupport.Defs.Ramanujan

namespace ResearchSupport.Defs.Ramanujan
noncomputable section
open MeasureTheory
open scoped RestrictedProduct
theorem periodContinuous {A U : Type} [Group A] [TopologicalSpace A] [IsTopologicalGroup A]
    [NormedAddCommGroup U] [InnerProductSpace ℂ U]
    (ρ : A →* Module.End ℂ U) (N : Subgroup A) (Γ : Subgroup N)
    (ψ : N →* ℂˣ) (e : U →ₗ[ℂ] ℂ)
    (hψ : Γ ≤ ψ.ker) (hc : Continuous ψ)
    (he : ∀ γ ∈ Γ, ∀ x, e (ρ γ.val x) = e x)
    (x : U) (hx : SmoothVector ρ x) :
    Continuous (integrand ρ N Γ ψ e x) := by
  rw [(QuotientGroup.isQuotientMap_mk Γ).continuous_iff]
  have h : (integrand ρ N Γ ψ e x) ∘ QuotientGroup.mk =
      fun n : N => (ψ n : ℂ) * e (ρ n.val⁻¹ x) :=
    funext (integrand_mk ρ N Γ ψ e hψ he x)
  rw [h]
  refine Continuous.mul (by fun_prop) ?_
  rw [continuous_iff_continuousAt]
  intro n
  apply ContinuousAt.congr (f := fun _ => e (ρ n.val⁻¹ x)) continuousAt_const
  have hc' : Continuous (fun m : N => n.val * m.val⁻¹) := by fun_prop
  have hn : n.val * n.val⁻¹ ∈ {a | ρ a x = x} := by simp
  filter_upwards [hc'.continuousAt (hx.mem_nhds hn)] with m hm
  change ρ (n.val * m.val⁻¹) x = x at hm
  have ht := congrArg (ρ n.val⁻¹) hm
  rw [← mul_apply_eq_comp, ← map_mul, inv_mul_cancel_left] at ht
  exact congrArg e ht.symm

/-- Global nonvanishing gives local equivariance at every place, including
ramified places. Nondegeneracy of the restricted character is separate. -/
theorem periodAtEveryPlace
    {ι : Type} [DecidableEq ι] {G : ι → Type} [∀ i, Group (G i)]
    [∀ i, TopologicalSpace (G i)] [∀ i, IsTopologicalGroup (G i)]
    (K : ∀ i, Subgroup (G i)) [Fact (∀ i, IsOpen (K i : Set (G i)))]
    {U : Type} [NormedAddCommGroup U] [InnerProductSpace ℂ U]
    (ρ : AdelicGroup K →* Module.End ℂ U) (N : Subgroup (AdelicGroup K))
    (Γ : Subgroup N) (ψ : N →* ℂˣ) (e : U →ₗ[ℂ] ℂ)
    [MeasurableSpace (N ⧸ Γ)] [MeasurableConstSMul N (N ⧸ Γ)]
    [CompactSpace (N ⧸ Γ)] [OpensMeasurableSpace (N ⧸ Γ)]
    (μ : Measure (N ⧸ Γ)) [SMulInvariantMeasure N (N ⧸ Γ) μ] [IsFiniteMeasureOnCompacts μ]
    (hψ : Γ ≤ ψ.ker) (hc : Continuous ψ)
    (he : ∀ γ ∈ Γ, ∀ x, e (ρ γ.val x) = e x)
    (hs : ∀ x, SmoothVector ρ x) (hi : SmoothIrreducible ρ)
    (hn : ∃ x, (∫ q, integrand ρ N Γ ψ e x q ∂μ) ≠ 0)
    (v : ι) {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (π : G v →* Module.End ℂ V) (ho : OccursAt K v ρ π) :
    HasWhittaker π (N.comap (atPlace K v)) (ψ.comp ((atPlace K v).subgroupComap N)) := by
  apply whittakerAtPlace K v ρ π N ψ hi ho
  apply periodWhittaker ρ N Γ ψ e μ hψ he _ hn
  intro x
  exact (periodContinuous ρ N Γ ψ e hψ hc he x (hs x)).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

end
end ResearchSupport.Defs.Ramanujan

namespace ResearchSupport.Defs.Ramanujan
noncomputable section
open scoped RestrictedProduct
open MeasureTheory

/-- Additive characters are represented on the multiplicative copy of
the additive group. Approximation occurs before applying the character. -/
theorem localCharacterNontrivial {B : Type} [AddCommGroup B] [TopologicalSpace B]
    {k : Type} [Field k] (j : k →+ B) (D : AddSubgroup B)
    (χ : B → ℂˣ) (hc : Continuous χ) (ha : ∀ x y, χ (x + y) = χ x * χ y)
    (hd : ∀ x ∈ D, χ x = 1) (hn : ∃ x, χ x ≠ 1)
    (approx : Dense {x : B | ∃ d ∈ D, ∃ t, x = d + j t}) :
    ∃ t, χ (j t) ≠ 1 := by
  by_contra! h
  obtain ⟨x, hx⟩ := hn
  apply hx
  have hs : IsClosed {y : B | χ y = 1} := isClosed_eq hc continuous_const
  refine closure_minimal ?_ hs (approx x)
  rintro y ⟨d, hd', t, rfl⟩
  change χ (d + j t) = 1
  rw [ha, hd d hd', h, one_mul]

/-- On a simple root orbit the character is the trace character. In
particular no assumption on the characteristic dividing the degree is needed. -/
theorem traceRootNontrivial {k E : Type} [Field k] [Field E] [Algebra k E]
    [FiniteDimensional k E] [Algebra.IsSeparable k E]
    (χ : k → ℂˣ) (hn : ∃ x, χ x ≠ 1) (a : E) (ha : a ≠ 0) :
    ∃ x : E, χ (Algebra.trace k E (a * x)) ≠ 1 := by
  obtain ⟨t, ht⟩ := hn
  obtain ⟨y, hy⟩ := Algebra.trace_surjective k E t
  refine ⟨a⁻¹ * y, ?_⟩
  rwa [mul_inv_cancel_left₀ ha, hy]

/-- The nonzero functional and nontriviality along every supplied simple
root coordinate. The family of coordinates must come from the pinning. -/
def GenericAlong {G V : Type} [Group G] [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (π : G →* Module.End ℂ V) (N : Subgroup G) (ψ : N →* ℂˣ)
    {I : Type} {E : I → Type} (root : ∀ i, E i → N) : Prop :=
  HasWhittaker π N ψ ∧ ∀ i, ∃ x, ψ (root i x) ≠ 1

theorem genericAlongTrace {G V : Type} [Group G] [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (π : G →* Module.End ℂ V) (N : Subgroup G) (ψ : N →* ℂˣ)
    {I k : Type} [Field k] {E : I → Type} [∀ i, Field (E i)] [∀ i, Algebra k (E i)]
    [∀ i, FiniteDimensional k (E i)] [∀ i, Algebra.IsSeparable k (E i)]
    (root : ∀ i, E i → N) (a : ∀ i, E i) (ha : ∀ i, a i ≠ 0)
    (χ : k → ℂˣ) (hn : ∃ x, χ x ≠ 1)
    (hr : ∀ i x, ψ (root i x) = χ (Algebra.trace k (E i) (a i * x)))
    (hw : HasWhittaker π N ψ) : GenericAlong π N ψ root := by
  refine ⟨hw, fun i => ?_⟩
  obtain ⟨x,hx⟩ := traceRootNontrivial χ hn (a i) (ha i)
  exact ⟨x, by rwa [hr]⟩

end
end ResearchSupport.Defs.Ramanujan
namespace ResearchSupport.Defs.Ramanujan
noncomputable section
open MeasureTheory
/-- C3, line 332. The group-theoretic and analytic descent for a supplied
adelic realization, with strong approximation and the pinned root formulas
as explicit inputs. Establishing these inputs for the algebraic group and
identifying the local factors is separate from this theorem. -/
theorem globalPeriodToLocalGeneric
    {ι : Type} [DecidableEq ι] {G : ι → Type} [∀ i, Group (G i)]
    [∀ i, TopologicalSpace (G i)] [∀ i, IsTopologicalGroup (G i)]
    (K : ∀ i, Subgroup (G i)) [Fact (∀ i, IsOpen (K i : Set (G i)))]
    {U : Type} [NormedAddCommGroup U] [InnerProductSpace ℂ U]
    (ρ : AdelicGroup K →* Module.End ℂ U) (N : Subgroup (AdelicGroup K))
    (Γ : Subgroup N) (ψ : N →* ℂˣ) (e : U →ₗ[ℂ] ℂ)
    [MeasurableSpace (N ⧸ Γ)] [MeasurableConstSMul N (N ⧸ Γ)]
    [CompactSpace (N ⧸ Γ)] [OpensMeasurableSpace (N ⧸ Γ)]
    (μ : Measure (N ⧸ Γ)) [SMulInvariantMeasure N (N ⧸ Γ) μ] [IsFiniteMeasureOnCompacts μ]
    (hψ : Γ ≤ ψ.ker) (hc : Continuous ψ)
    (he : ∀ γ ∈ Γ, ∀ x, e (ρ γ.val x) = e x)
    (hs : ∀ x, SmoothVector ρ x) (hi : SmoothIrreducible ρ)
    (hn : ∃ x, (∫ q, integrand ρ N Γ ψ e x q ∂μ) ≠ 0)
    (v : ι) {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (π : G v →* Module.End ℂ V) (ho : OccursAt K v ρ π)
    {B : Type} [AddCommGroup B] [TopologicalSpace B]
    {k : Type} [Field k] (j : k →+ B) (D : AddSubgroup B)
    (χ : B → ℂˣ) (hcont : Continuous χ) (ha : ∀ x y, χ (x + y) = χ x * χ y)
    (hd : ∀ x ∈ D, χ x = 1) (hne : ∃ x, χ x ≠ 1)
    (approx : Dense {x : B | ∃ d ∈ D, ∃ t, x = d + j t})
    {I : Type} {E : I → Type} [∀ i, Field (E i)] [∀ i, Algebra k (E i)]
    [∀ i, FiniteDimensional k (E i)] [∀ i, Algebra.IsSeparable k (E i)]
    (root : ∀ i, E i → N.comap (atPlace K v))
    (a : ∀ i, E i) (hna : ∀ i, a i ≠ 0)
    (hr : ∀ i x, ψ ((atPlace K v).subgroupComap N (root i x)) =
      χ (j (Algebra.trace k (E i) (a i * x)))) :
    GenericAlong π (N.comap (atPlace K v)) (ψ.comp ((atPlace K v).subgroupComap N)) root := by
  have hnloc := localCharacterNontrivial j D χ hcont ha hd hne approx
  have hw := periodAtEveryPlace K ρ N Γ ψ e μ hψ hc he hs hi hn v π ho
  exact genericAlongTrace π _ _ root a hna (χ ∘ j) hnloc hr hw

end
end ResearchSupport.Defs.Ramanujan
