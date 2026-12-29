import Mathlib

-- SPDX-License-Identifier: Apache-2.0
-- Adapted from Conjectures.CenterManuscripts.MazurIsogenyOddIntegrality.HeckeDuality in the Goldbach archive (Apache-2.0).

section HeckeDual

/-!
Linear algebra of InertAll §§5.2 and 6.2, equations (8), (11)–(13).
The algebra A acts faithfully on W over ℚ. K is the field of weights in (11).
The integral can take values in any K-vector space, including a larger field.
-/

noncomputable section

open scoped TensorProduct

namespace HeckeDual

/-- The coefficient of index i is first ∘ act (T i). The identity belongs to
the algebra by construction. The family T can be infinite and redundant. -/
structure ActionSystem (ι A W : Type*) [CommRing A] [Algebra ℚ A] [AddCommGroup W] [Module ℚ W] where
  act : A →ₐ[ℚ] Module.End ℚ W
  faithful : Function.Injective act
  T : ι → A
  span : Submodule.span ℚ (Set.range T) = ⊤
  first : Module.Dual ℚ W
  detect : ∀ w, (∀ i, first (act (T i) w) = 0) → w = 0

namespace ActionSystem

variable {ι A W : Type*} [CommRing A] [Algebra ℚ A] [AddCommGroup W] [Module ℚ W]
variable (S : ActionSystem ι A W)

def pair : A →ₗ[ℚ] W →ₗ[ℚ] ℚ where
  toFun a := S.first.comp (S.act a)
  map_add' a b := by ext w; simp
  map_smul' r a := by ext w; simp

theorem act_comm (a b : A) (w : W) : S.act a (S.act b w) = S.act b (S.act a w) := by
  simpa only [map_mul, mul_apply_eq_comp] using
    congrArg (fun x : A => S.act x w) (mul_comm a b)

section Pairing

variable [FiniteDimensional ℚ W]

/-- Equation (8). Both kernels vanish, including for nonreduced algebras. -/
theorem pair_perfect : S.pair.IsPerfPair := by
  apply LinearMap.IsPerfPair.of_injective'
  · intro a b hab
    apply S.faithful
    apply LinearMap.ext
    intro w
    apply sub_eq_zero.mp
    apply S.detect
    intro i
    rw [map_sub, map_sub, sub_eq_zero, S.act_comm (S.T i) a, S.act_comm (S.T i) b]
    exact LinearMap.congr_fun hab (S.act (S.T i) w)
  · intro v w hvw
    apply sub_eq_zero.mp
    apply S.detect
    intro i
    rw [map_sub, map_sub, sub_eq_zero]
    exact LinearMap.congr_fun hvw (S.T i)

def pairEquiv : A ≃ₗ[ℚ] Module.Dual ℚ W :=
  letI := S.pair_perfect
  S.pair.toPerfPair

include S in
theorem finite_algebra : FiniteDimensional ℚ A :=
  FiniteDimensional.of_injective S.pairEquiv.toLinearMap S.pairEquiv.injective

end Pairing

variable (K : Type*) [Field K] [Algebra ℚ K]

/-- The action of rational operators after scalar extension. -/
def actK : A →ₐ[ℚ] Module.End K (K ⊗[ℚ] W) :=
  (Module.End.baseChangeHom ℚ K W).comp S.act

@[simp] theorem actK_tmul (a : A) (c : K) (w : W) :
    S.actK K a (c ⊗ₜ[ℚ] w) = c ⊗ₜ[ℚ] S.act a w := rfl

section Pairing

variable [FiniteDimensional ℚ W]

/-- Base change of (8), giving the unique representative of a scalar integral. -/
def pairK : (K ⊗[ℚ] A) ≃ₗ[K] Module.Dual K (K ⊗[ℚ] W) :=
  (S.pairEquiv.baseChange ℚ K A (Module.Dual ℚ W)).trans
    (TensorProduct.isBaseChange ℚ W K).toDualBaseChange

theorem pairK_tmul (c : K) (a : A) (v : K ⊗[ℚ] W) :
    S.pairK K (c ⊗ₜ[ℚ] a) v =
      c • (Module.Dual.baseChange K S.first) (S.actK K a v) := by
  have h : S.pairK K (c ⊗ₜ[ℚ] a) =
      c • ((Module.Dual.baseChange K S.first).comp (S.actK K a)) := by
    apply (TensorProduct.isBaseChange ℚ W K).algHom_ext
    intro w
    change (TensorProduct.isBaseChange ℚ W K).toDualBaseChange
      (c ⊗ₜ[ℚ] S.first.comp (S.act a)) (TensorProduct.mk ℚ K W 1 w) =
      c * ((Module.Dual.baseChange K S.first) ((1 : K) ⊗ₜ[ℚ] S.act a w))
    rw [IsBaseChange.toDualBaseChange_tmul, Module.Dual.baseChange_apply_tmul,
      LinearMap.comp_apply, Algebra.algebraMap_eq_smul_one]
  exact LinearMap.congr_fun h v

theorem detectK (v : K ⊗[ℚ] W)
    (hv : ∀ i, S.pairK K ((1 : K) ⊗ₜ[ℚ] S.T i) v = 0) : v = 0 := by
  apply (Module.forall_dual_apply_eq_zero_iff K v).mp
  intro f
  obtain ⟨x, rfl⟩ := (S.pairK K).surjective f
  let g := (S.pairK K).toLinearMap.flip v
  have hg : (g.restrictScalars ℚ).comp (TensorProduct.mk ℚ K A 1) = 0 :=
    LinearMap.ext_on_range S.span fun i => hv i
  have hz : g = 0 := by
    apply (TensorProduct.isBaseChange ℚ A K).algHom_ext
    intro a
    exact LinearMap.congr_fun hg a
  exact LinearMap.congr_fun hz x

end Pairing

variable {K}

/-- A ↦ Aω, with rational domain. -/
def orbitQ (ω : K ⊗[ℚ] W) : A →ₗ[ℚ] K ⊗[ℚ] W where
  toFun a := S.actK K a ω
  map_add' a b := by simp only [map_add, LinearMap.add_apply]
  map_smul' r a := by simp only [map_smul, LinearMap.smul_apply, RingHom.id_apply]

/-- A ↦ Aω, now allowing K-linear combinations of operators. -/
def orbit (ω : K ⊗[ℚ] W) : (K ⊗[ℚ] A) →ₗ[K] K ⊗[ℚ] W :=
  (S.orbitQ ω).liftBaseChange K

@[simp] theorem orbit_tmul (ω : K ⊗[ℚ] W) (c : K) (a : A) :
    S.orbit ω (c ⊗ₜ[ℚ] a) = c • S.actK K a ω := rfl

def ann (ω : K ⊗[ℚ] W) : Ideal A where
  toAddSubmonoid := (S.orbitQ ω).ker.toAddSubmonoid
  smul_mem' a b hb := by
    change S.actK K b ω = 0 at hb
    change S.actK K (a * b) ω = 0
    rw [map_mul, mul_apply_eq_comp, hb, map_zero]

theorem mem_ann_iff (ω : K ⊗[ℚ] W) (a : A) : a ∈ S.ann ω ↔ S.actK K a ω = 0 := Iff.rfl

theorem ann_ne_top {ω : K ⊗[ℚ] W} (hω : ω ≠ 0) : S.ann ω ≠ ⊤ := by
  intro h
  have h1 : (1 : A) ∈ S.ann ω := by rw [h]; trivial
  rw [S.mem_ann_iff, map_one] at h1
  exact hω h1

section Descent

variable {V : Type*} [AddCommGroup V] [Module ℚ V]

/-- Equation (11) with a rational system of columns Z. The right side can
use the rational vector space of finitely supported divisors. -/
def Relations (ω : K ⊗[ℚ] W) (Z : ι → V) : Prop :=
  ∀ (s : Finset ι) (c : ι → K),
    (∑ i ∈ s, c i • S.actK K (S.T i) ω) = 0 ↔
    (∑ i ∈ s, c i ⊗ₜ[ℚ] Z i) = 0

/-- Lift (11) to the free coefficient module before imposing the Hecke relations. -/
theorem relations_tensor {ω : K ⊗[ℚ] W} {Z : ι → V} (h : S.Relations ω Z)
    (x : K ⊗[ℚ] (ι →₀ ℚ)) :
    S.orbit ω ((Finsupp.linearCombination ℚ S.T).baseChange K x) = 0 ↔
      (Finsupp.linearCombination ℚ Z).baseChange K x = 0 := by
  obtain ⟨c, rfl⟩ := TensorProduct.eq_repr_basis_right
    (Finsupp.basisSingleOne : Module.Basis ι ℚ (ι →₀ ℚ)) x
  simpa only [Finsupp.sum, Finsupp.coe_basisSingleOne, map_sum, LinearMap.baseChange_tmul,
    Finsupp.linearCombination_single, one_smul, orbit_tmul] using h c.support (fun i => c i)

/-- Equation (12). Flatness applies to the rational column map on the
free module. Surjectivity then descends the assertion to A. -/
theorem ker_orbit {ω : K ⊗[ℚ] W} {Z : ι → V} (h : S.Relations ω Z) :
    (S.orbit ω).ker = ((S.ann ω).restrictScalars ℚ).baseChange K := by
  let π := Finsupp.linearCombination ℚ S.T
  let z := Finsupp.linearCombination ℚ Z
  have hπ : Function.Surjective π :=
    LinearMap.range_eq_top.mp ((Finsupp.range_linearCombination ℚ (v := S.T)).trans S.span)
  have hz : (z.baseChange K).ker = z.ker.baseChange K :=
    Module.Flat.ker_lTensor_eq K K z
  have hrat : ∀ y ∈ z.ker, π y ∈ S.ann ω := by
    intro y hy
    have hy' : z.baseChange K ((1 : K) ⊗ₜ[ℚ] y) = 0 := by
      rw [LinearMap.baseChange_tmul, show z y = 0 from hy, TensorProduct.tmul_zero]
    have H : S.orbit ω (π.baseChange K ((1 : K) ⊗ₜ[ℚ] y)) = 0 :=
      (S.relations_tensor h _).mpr hy'
    rw [LinearMap.baseChange_tmul, orbit_tmul, one_smul] at H
    exact H
  apply le_antisymm
  · intro x hx
    obtain ⟨y, rfl⟩ := LinearMap.baseChange_surjective K hπ x
    have hy : y ∈ (z.baseChange K).ker := (S.relations_tensor h y).mp hx
    rw [hz] at hy
    clear hx
    obtain ⟨u, rfl⟩ := hy
    induction u using TensorProduct.inductionOn with
    | tmul c v =>
      rw [LinearMap.baseChange_tmul, LinearMap.baseChange_tmul]
      exact Submodule.tmul_mem_baseChange_of_mem c (hrat v.val v.property)
    | add x y hx hy => rw [map_add, map_add]; exact Submodule.add_mem _ hx hy
  · rw [Submodule.baseChange_le_iff_le_comap]
    intro a ha
    change S.orbit ω ((1 : K) ⊗ₜ[ℚ] a) = 0
    rw [orbit_tmul, one_smul]
    exact ha

end Descent

/-- A rational condition that does not mention any divisor or precision. -/
def Kills (ω : K ⊗[ℚ] W) (B : A) : Prop := ∀ a ∈ S.ann ω, B * a = 0

variable [FiniteDimensional ℚ W]

/-- In an Artinian ring a regular element is a unit. The common annihilator
of an ideal of zero divisors in a commutative Noetherian ring is nonzero. -/
theorem exists_killer {ω : K ⊗[ℚ] W} (hω : ω ≠ 0) :
    ∃ B : A, B ≠ 0 ∧ S.Kills ω B := by
  letI : FiniteDimensional ℚ A := S.finite_algebra
  letI : IsArtinianRing A := IsArtinianRing.of_finite ℚ A
  letI : IsNoetherianRing A := IsNoetherianRing.of_finite ℚ A
  have hd : Disjoint (S.ann ω : Set A) (nonZeroDivisors A : Set A) := by
    apply Set.disjoint_left.mpr
    intro a ha hreg
    exact S.ann_ne_top hω ((S.ann ω).eq_top_of_isUnit_mem ha
      (IsArtinianRing.isUnit_of_mem_nonZeroDivisors hreg))
  have hlt := Ideal.bot_lt_annihilator_of_disjoint_nonZeroDivisors (I := S.ann ω) hd
  obtain ⟨B, hB, hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hlt.ne'
  exact ⟨B, hne, (Submodule.mem_annihilator (N := S.ann ω)).mp hB⟩

theorem pairK_comm (x : K ⊗[ℚ] A) (a : A) (ω : K ⊗[ℚ] W) :
    S.pairK K x (S.actK K a ω) = S.pairK K ((1 : K) ⊗ₜ[ℚ] a) (S.orbit ω x) := by
  induction x using TensorProduct.inductionOn with
  | tmul c b =>
    rw [S.pairK_tmul, S.orbit_tmul, map_smul, S.pairK_tmul, one_smul]
    have hc : S.actK K b (S.actK K a ω) = S.actK K a (S.actK K b ω) := by
      simpa only [map_mul, mul_apply_eq_comp] using
        congrArg (fun t : A => S.actK K t ω) (mul_comm b a)
    rw [hc]
  | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]

/-- The unique representative of an integral vanishing on all T_i ω lies
in the extended annihilator. -/
theorem representative_mem_ker {ω : K ⊗[ℚ] W} (J : Module.Dual K (K ⊗[ℚ] W))
    (hJ : ∀ i, J (S.actK K (S.T i) ω) = 0) :
    (S.pairK K).symm J ∈ (S.orbit ω).ker := by
  apply S.detectK K
  intro i
  rw [← S.pairK_comm, LinearEquiv.apply_symm_apply]
  exact hJ i

theorem pairK_killed {ω : K ⊗[ℚ] W} {B : A} (hB : S.Kills ω B)
    {x : K ⊗[ℚ] A} (hx : x ∈ ((S.ann ω).restrictScalars ℚ).baseChange K)
    (v : K ⊗[ℚ] W) : S.pairK K x (S.actK K B v) = 0 := by
  obtain ⟨y, rfl⟩ := hx
  induction y using TensorProduct.inductionOn with
  | tmul c a =>
    have ha : a.val * B = 0 := (mul_comm _ _).trans (hB a.val a.property)
    have hz : S.actK K a.val * S.actK K B = 0 := by rw [← map_mul, ha, map_zero]
    rw [LinearMap.baseChange_tmul, S.pairK_tmul]
    change c • (Module.Dual.baseChange K S.first) ((S.actK K a.val * S.actK K B) v) = 0
    rw [hz, LinearMap.zero_apply, map_zero, smul_zero]
  | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy, add_zero]

variable {V L : Type*} [AddCommGroup V] [Module ℚ V] [AddCommGroup L] [Module K L]

/-- Equation (13) for one integral. Scalarization permits L-valued integrals
without postulating the weight relations over L. -/
theorem integral_zero {ω : K ⊗[ℚ] W} {Z : ι → V} (h : S.Relations ω Z)
    {B : A} (hB : S.Kills ω B) (J : (K ⊗[ℚ] W) →ₗ[K] L)
    (hJ : ∀ i, J (S.actK K (S.T i) ω) = 0) (v : K ⊗[ℚ] W) :
    J (S.actK K B v) = 0 := by
  apply (Module.forall_dual_apply_eq_zero_iff K _).mp
  intro φ
  have hx := S.representative_mem_ker (ω := ω) (φ.comp J) (fun i => by
    rw [LinearMap.comp_apply, hJ, map_zero])
  rw [S.ker_orbit h] at hx
  have hzero := S.pairK_killed hB hx v
  rw [LinearEquiv.apply_symm_apply] at hzero
  exact hzero

/-- Choose B before quantifying over the family of integral functionals. -/
theorem exists_uniform_operator {ω : K ⊗[ℚ] W} {Z : ι → V} (hω : ω ≠ 0)
    (h : S.Relations ω Z) :
    ∃ B : A, B ≠ 0 ∧ S.Kills ω B ∧
      ∀ J : (K ⊗[ℚ] W) →ₗ[K] L, (∀ i, J (S.actK K (S.T i) ω) = 0) →
        ∀ v, J (S.actK K B v) = 0 := by
  obtain ⟨B, hne, hB⟩ := S.exists_killer hω
  exact ⟨B, hne, hB, S.integral_zero h hB⟩

end ActionSystem
end HeckeDual

end
end HeckeDual

section HeckeDualAssembly

/-!
Assembly of InertAll (8), (11)–(13) for a commuting family of rational
endomorphisms. The conclusions use the same finite integer combination
on the space of differentials and on the group of divisors.
-/

noncomputable section

open scoped TensorProduct

namespace HeckeDual

variable {ι A W K : Type*} [CommRing A] [Algebra ℚ A] [AddCommGroup W] [Module ℚ W]
variable [Field K] [Algebra ℚ K]

/-- Finite rational columns in (11) can be tested coordinate by coordinate. -/
theorem columns_eq_zero_iff {j : Type*} [Fintype j] (Z : ι → j → ℚ)
    (s : Finset ι) (c : ι → K) :
    (∑ i ∈ s, c i ⊗ₜ[ℚ] Z i) = 0 ↔ ∀ u, (∑ i ∈ s, Z i u • c i) = 0 := by
  classical
  rw [← (TensorProduct.piScalarRight ℚ K K j).map_eq_zero_iff, map_sum, funext_iff]
  simp only [Finset.sum_apply, TensorProduct.piScalarRight_apply,
    TensorProduct.piScalarRightHom_tmul, Pi.zero_apply]

variable (L : Type*) [Field L] [Algebra ℚ L] [Algebra K L] [IsScalarTower ℚ K L]

/-- The canonical inclusion of differentials from the weight field K into
the field L of integration. -/
def liftWeight : (K ⊗[ℚ] W) →ₗ[K] L ⊗[ℚ] W :=
  TensorProduct.AlgebraTensorModule.map (Algebra.linearMap K L) (LinearMap.id (R := ℚ))

@[simp] theorem liftWeight_tmul (c : K) (w : W) :
    liftWeight L (c ⊗ₜ[ℚ] w) = algebraMap K L c ⊗ₜ[ℚ] w := rfl

namespace ActionSystem

variable (S : ActionSystem ι A W)

section RationalKernel

variable {V : Type*} [AddCommGroup V] [Module ℚ V]

/-- The rational ideal is exactly the image of the rational kernel of Z.
This makes the matrix to be solved over ℚ explicit even for redundant T. -/
theorem ann_eq_image {ω : K ⊗[ℚ] W} {Z : ι → V} (h : S.Relations ω Z) :
    (S.ann ω).restrictScalars ℚ =
      (Finsupp.linearCombination ℚ Z).ker.map (Finsupp.linearCombination ℚ S.T) := by
  have hπ : Function.Surjective (Finsupp.linearCombination ℚ S.T) :=
    LinearMap.range_eq_top.mp ((Finsupp.range_linearCombination ℚ (v := S.T)).trans S.span)
  have hrat (y : ι →₀ ℚ) :
      Finsupp.linearCombination ℚ S.T y ∈ S.ann ω ↔
        y ∈ (Finsupp.linearCombination ℚ Z).ker := by
    have hy := S.relations_tensor h ((1 : K) ⊗ₜ[ℚ] y)
    rw [LinearMap.baseChange_tmul, S.orbit_tmul, one_smul, LinearMap.baseChange_tmul,
      Module.FaithfullyFlat.one_tmul_eq_zero_iff] at hy
    exact hy
  apply SetLike.ext
  intro a
  constructor
  · intro ha
    obtain ⟨y, rfl⟩ := hπ a
    exact ⟨y, (hrat y).mp ha, rfl⟩
  · rintro ⟨y, hy, rfl⟩
    exact (hrat y).mpr hy

/-- Even without a map between weight fields, two realizations of the same
rational columns give the same rational ideal provided each satisfies (11). -/
theorem ann_eq_of_relations {E : Type*} [Field E] [Algebra ℚ E]
    {ω : K ⊗[ℚ] W} {ν : E ⊗[ℚ] W} {Z : ι → V}
    (hω : S.Relations ω Z) (hν : S.Relations ν Z) : S.ann ω = S.ann ν := by
  have he := (S.ann_eq_image hω).trans (S.ann_eq_image hν).symm
  exact SetLike.ext fun a => SetLike.ext_iff.mp he a

end RationalKernel

theorem liftWeight_act (a : A) (v : K ⊗[ℚ] W) :
    liftWeight L (S.actK K a v) = S.actK L a (liftWeight L v) := by
  induction v using TensorProduct.inductionOn with
  | tmul c w => rfl
  | add x y hx hy => simp only [map_add, hx, hy]

variable [FiniteDimensional ℚ W]

/-- A family detecting all coefficients already spans the ambient faithful
commutative algebra. Apply (8) first with every algebra element as an index. -/
theorem span_of_detection (ρ : A →ₐ[ℚ] Module.End ℚ W) (hρ : Function.Injective ρ)
    (T : ι → A) (first : Module.Dual ℚ W)
    (hd : ∀ w, (∀ i, first (ρ (T i) w) = 0) → w = 0) :
    Submodule.span ℚ (Set.range T) = ⊤ := by
  let U : ActionSystem A A W :=
    { act := ρ
      faithful := hρ
      T := id
      span := by simp
      first := first
      detect := fun w hw => hd w fun i => hw (T i) }
  let := U.pair_perfect
  by_contra h
  obtain ⟨φ, hφ, hker⟩ := (Submodule.span ℚ (Set.range T)).exists_le_ker_of_lt_top
    (lt_top_iff_ne_top.mpr h)
  obtain ⟨w, hw⟩ := (LinearMap.IsPerfPair.bijective_right U.pair).2 φ
  have hz : w = 0 := by
    apply hd
    intro i
    change U.pair.flip w (T i) = 0
    rw [hw]
    exact hker (Submodule.subset_span (Set.mem_range_self i))
  exact hφ (hw.symm.trans (by rw [hz, map_zero]))

/-- Pass from explicit coefficient identities to the abstract system. -/
def ofCoefficients (ρ : A →ₐ[ℚ] Module.End ℚ W) (hρ : Function.Injective ρ)
    (T : ι → A) (first : Module.Dual ℚ W) (coeff : ι → Module.Dual ℚ W)
    (hcoeff : ∀ i w, first (ρ (T i) w) = coeff i w)
    (hd : ∀ w, (∀ i, coeff i w = 0) → w = 0) : ActionSystem ι A W :=
  let detect : ∀ w, (∀ i, first (ρ (T i) w) = 0) → w = 0 :=
    fun w hw => hd w fun i => (hcoeff i w).symm.trans (hw i)
  { act := ρ
    faithful := hρ
    T := T
    span := span_of_detection ρ hρ T first detect
    first := first
    detect := detect }

/-- Clear all denominators once, before choosing a divisor. -/
theorem exists_integer_killer {ω : K ⊗[ℚ] W} (hω : ω ≠ 0) :
    ∃ (s : Finset ι) (b : ι → ℤ),
      (∑ i ∈ s, b i • S.T i) ≠ 0 ∧ S.Kills ω (∑ i ∈ s, b i • S.T i) := by
  obtain ⟨B, hne, hB⟩ := S.exists_killer hω
  have hm : B ∈ Submodule.span ℚ (Set.range S.T) := by rw [S.span]; trivial
  obtain ⟨t, ht⟩ := multiple_mem_span_of_mem_localization_span
    (nonZeroDivisors ℤ) ℚ (Set.range S.T) B hm
  change (t : ℤ) • B ∈ Submodule.span ℤ (Set.range S.T) at ht
  obtain ⟨b, hb⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp ht
  have hb' : (∑ i ∈ b.support, b i • S.T i) = (t : ℤ) • B := hb
  refine ⟨b.support, fun i => b i, ?_⟩
  rw [hb']
  constructor
  · have ht0 : (t : ℤ) ≠ 0 := nonZeroDivisors.ne_zero t.property
    rw [← Int.cast_smul_eq_zsmul ℚ]
    exact smul_ne_zero (Int.cast_ne_zero.mpr ht0) hne
  · intro a ha
    rw [smul_mul_assoc, hB a ha, smul_zero]

variable {V : Type*} [AddCommGroup V] [Module ℚ V]

/-- Extend (13) to every differential over L, using (11) only over K. -/
theorem integral_zero_over {ω : K ⊗[ℚ] W} {Z : ι → V} (h : S.Relations ω Z)
    {B : A} (hB : S.Kills ω B) (J : Module.Dual L (L ⊗[ℚ] W))
    (hJ : ∀ i, J (S.actK L (S.T i) (liftWeight L ω)) = 0) (v : L ⊗[ℚ] W) :
    J (S.actK L B v) = 0 := by
  let J₀ := (J.restrictScalars K).comp (liftWeight (K := K) (W := W) L)
  have h₀ : ∀ i, J₀ (S.actK K (S.T i) ω) = 0 := by
    intro i
    change J (liftWeight L (S.actK K (S.T i) ω)) = 0
    rw [S.liftWeight_act L (S.T i) ω]
    exact hJ i
  have hz : J.comp (S.actK L B) = 0 := by
    apply (TensorProduct.isBaseChange ℚ W L).algHom_ext
    intro w
    have hw := S.integral_zero h hB J₀ h₀ ((1 : K) ⊗ₜ[ℚ] w)
    change J (liftWeight L (S.actK K B ((1 : K) ⊗ₜ[ℚ] w))) = 0 at hw
    rw [S.liftWeight_act L B ((1 : K) ⊗ₜ[ℚ] w), liftWeight_tmul L (1 : K) w, map_one] at hw
    exact hw
  exact LinearMap.congr_fun hz v

variable {D : Type*} [AddCommGroup D]

/-- Transfer the fixed representative through (7). Only the images of the
individual generators need to satisfy the good-divisor condition. -/
theorem divisor_zero {ω : K ⊗[ℚ] W} {Z : ι → V} (h : S.Relations ω Z)
    {s : Finset ι} {b : ι → ℤ} (hB : S.Kills ω (∑ i ∈ s, b i • S.T i))
    (C : ι → D → D) (J : D →+ Module.Dual L (L ⊗[ℚ] W)) (d : D)
    (hpair : ∀ i v, J (C i d) v = J d (S.actK L (S.T i) v))
    (hvan : ∀ i, J (C i d) (liftWeight L ω) = 0) (v : L ⊗[ℚ] W) :
    J (∑ i ∈ s, b i • C i d) v = 0 := by
  have hJ : ∀ i, J d (S.actK L (S.T i) (liftWeight L ω)) = 0 :=
    fun i => (hpair i _).symm.trans (hvan i)
  calc
    _ = J d (S.actK L (∑ i ∈ s, b i • S.T i) v) := by
      simp only [map_sum, map_zsmul, LinearMap.sum_apply, LinearMap.smul_apply, hpair]
    _ = 0 := S.integral_zero_over L h hB (J d) hJ v

end ActionSystem

variable [FiniteDimensional ℚ W] {V : Type*} [AddCommGroup V] [Module ℚ V]
variable (D : Type*) [AddCommGroup D]

open scoped IsMulCommutative in
/-- From the original rational operators and the weight relations to a
single integral combination acting nontrivially on a rational differential.
The same combination works for every compatible divisor system and every
admissible divisor. No closure hypothesis on the linear span is needed. -/
theorem assemble (T : ι → Module.End ℚ W) (hcomm : ∀ i j, Commute (T i) (T j))
    (first : Module.Dual ℚ W) (coeff : ι → Module.Dual ℚ W)
    (hcoeff : ∀ i w, first (T i w) = coeff i w)
    (hd : ∀ w, (∀ i, coeff i w = 0) → w = 0)
    (ω : K ⊗[ℚ] W) (hω : ω ≠ 0) (Z : ι → V)
    (hrel : ∀ (s : Finset ι) (c : ι → K),
      (∑ i ∈ s, c i • (T i).baseChange K ω) = 0 ↔
      (∑ i ∈ s, c i ⊗ₜ[ℚ] Z i) = 0) :
    ∃ (s : Finset ι) (b : ι → ℤ),
      (∑ i ∈ s, b i • T i) ≠ 0 ∧ (∃ η : W, (∑ i ∈ s, b i • T i) η ≠ 0) ∧
      ∀ (P : D → Prop) (C : ι → D → D) (J : D →+ Module.Dual L (L ⊗[ℚ] W)),
        (∀ d, P d → ∀ i, P (C i d)) →
        (∀ d, P d → ∀ i v, J (C i d) v = J d ((T i).baseChange L v)) →
        (∀ d, P d → J d (liftWeight L ω) = 0) →
        ∀ d, P d → ∀ v, J (∑ i ∈ s, b i • C i d) v = 0 := by
  let H := Algebra.adjoin ℚ (Set.range T)
  let : IsMulCommutative H := Algebra.isMulCommutative_adjoin ℚ (s := Set.range T) (by
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ _
    exact hcomm i j)
  let t : ι → H := fun i => ⟨T i, Algebra.subset_adjoin (Set.mem_range_self i)⟩
  let S := ActionSystem.ofCoefficients H.val Subtype.val_injective t first coeff hcoeff hd
  have h : S.Relations ω Z := hrel
  obtain ⟨s, b, hne, hB⟩ := S.exists_integer_killer hω
  have hn : (∑ i ∈ s, b i • T i) ≠ 0 := by
    have h' : S.act (∑ i ∈ s, b i • S.T i) ≠ 0 :=
      fun he => hne (S.faithful (he.trans (map_zero S.act).symm))
    simp only [map_sum, map_zsmul] at h'
    exact h'
  refine ⟨s, b, hn, ?_, ?_⟩
  · by_contra! hall
    exact hn (LinearMap.ext hall)
  · intro P C J hclosed hpair hvan d hd' v
    exact S.divisor_zero L h hB C J d (hpair d hd') (fun i => hvan _ (hclosed d hd' i)) v

end HeckeDual

end
end HeckeDualAssembly
