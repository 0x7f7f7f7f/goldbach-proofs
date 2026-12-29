import Mathlib

/-! Twisted relations and finite averages for group representations. -/
noncomputable section

namespace TJ.Avg

variable {G U : Type} [Group G] [AddCommGroup U] [Module ℂ U]

/-- The source relation space, with the vectors constrained to `S`. -/
def R (ρ : G →* Module.End ℂ U) (N : G → Prop) (ζ : G → ℂ) (S : Submodule ℂ U) :
    Submodule ℂ U :=
  Submodule.span ℂ {x : U | ∃ a : G, N a ∧ ∃ v, v ∈ S ∧ x = ρ a v - ζ a • v}

/-- The relation space for a quotient representation. -/
def Rall (ρ : G →* Module.End ℂ U) (N : G → Prop) (ζ : G → ℂ) : Submodule ℂ U :=
  Submodule.span ℂ {x : U | ∃ a : G, N a ∧ ∃ v, x = ρ a v - ζ a • v}

/-- Each finite set of translations lies in a subgroup with finite orbits
on the given vectors and finite image under the character. -/
def Cover (ρ : G →* Module.End ℂ U) (N : G → Prop) (ζ : G → ℂ) (S : Submodule ℂ U) : Prop :=
  ∀ t : Finset G, (∀ a ∈ t, N a) → ∃ K : Subgroup G,
    (∀ a ∈ t, a ∈ K) ∧ (∀ a ∈ K, N a) ∧ (ζ '' (K : Set G)).Finite ∧
    ∀ v ∈ S, ((fun a : G => ρ a v) '' (K : Set G)).Finite

def right (G : Type) [Group G] : G →* Module.End ℂ (G → ℂ) where
  toFun a :=
    { toFun := fun v x => v (x * a)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  map_one' := by
    ext v x
    change v (x * 1) = v x
    rw [mul_one]
  map_mul' a b := by
    ext v x
    change v (x * (a * b)) = v (x * a * b)
    rw [mul_assoc]

lemma right_apply (a : G) (v : G → ℂ) (x : G) : right G a v x = v (x * a) := rfl

def sumMap (ρ : G →* Module.End ℂ U) (ζ : G → ℂ) (t : Finset G) : Module.End ℂ U :=
  ∑ a ∈ t, (ζ a)⁻¹ • ρ a

lemma sumMap_apply (ρ : G →* Module.End ℂ U) (ζ : G → ℂ) (t : Finset G) (v : U) :
    sumMap ρ ζ t v = ∑ a ∈ t, (ζ a)⁻¹ • ρ a v := by
  simp only [sumMap, LinearMap.sum_apply, LinearMap.smul_apply]

variable (ρ : G →* Module.End ℂ U)

private def restrictPerm (T : Set U) (hT : ∀ a : G, ∀ v ∈ T, ρ a v ∈ T) :
    G →* Equiv.Perm T where
  toFun a :=
    { toFun := fun v => ⟨ρ a v.val, hT a v.val v.property⟩
      invFun := fun v => ⟨ρ a⁻¹ v.val, hT a⁻¹ v.val v.property⟩
      left_inv := by
        intro v
        apply Subtype.ext
        change ρ a⁻¹ (ρ a v.val) = v.val
        rw [← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one]
        rfl
      right_inv := by
        intro v
        apply Subtype.ext
        change ρ a (ρ a⁻¹ v.val) = v.val
        rw [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one]
        rfl }
  map_one' := by
    apply Equiv.ext
    intro v
    apply Subtype.ext
    change ρ 1 v.val = v.val
    rw [map_one]
    rfl
  map_mul' a b := by
    apply Equiv.ext
    intro v
    apply Subtype.ext
    change ρ (a*b) v.val = ρ a (ρ b v.val)
    rw [map_mul, mul_apply_eq_comp]

/-- A common finite set of representatives gives simultaneous left and right
averaging on any finite family of vectors with finite orbits. -/
theorem finite_reps (t : Finset U)
    (hf : ∀ v ∈ t, (Set.range fun a : G => ρ a v).Finite) :
    ∃ s : Finset G, s.Nonempty ∧ ∀ v ∈ t, ∀ a b : G,
      (∑ c ∈ s, ρ (a*c*b) v) = ∑ c ∈ s, ρ c v := by
  classical
  let T := ⋃ v ∈ (t : Set U), Set.range fun a : G => ρ a v
  have hT : T.Finite := t.finite_toSet.biUnion hf
  have hstable (a : G) : ∀ v ∈ T, ρ a v ∈ T := by
    intro v hv
    obtain ⟨u, hu, b, rfl⟩ := Set.mem_iUnion₂.mp hv
    exact Set.mem_iUnion₂.mpr ⟨u, hu, a*b,
      congrArg (fun A : Module.End ℂ U => A u) (map_mul ρ a b)⟩
  have ht (v : U) (hv : v ∈ t) : v ∈ T :=
    Set.mem_iUnion₂.mpr ⟨v, hv, 1,
      congrArg (fun A : Module.End ℂ U => A v) (map_one ρ)⟩
  let : Fintype T := hT.fintype
  let φ := restrictPerm ρ T hstable
  let π := φ.rangeRestrict
  choose r hr using φ.rangeRestrict_surjective
  have hir : Function.Injective r :=
    Function.LeftInverse.injective (show Function.LeftInverse π r from hr)
  refine ⟨Finset.univ.image r, Finset.univ_nonempty.image _, ?_⟩
  intro v hv a b
  let e := (Equiv.mulLeft (π a)).trans (Equiv.mulRight (π b))
  rw [Finset.sum_image hir.injOn, Finset.sum_image hir.injOn]
  refine Eq.trans (Finset.sum_congr rfl ?_) (e.sum_comp (fun z => ρ (r z) v))
  intro z _
  have he : π (a * r z * b) = π (r (e z)) := by
    rw [map_mul, map_mul, show π (r z) = z from hr z, show π (r (e z)) = e z from hr _]
    rfl
  exact congrArg (fun y : φ.range => (y.val ⟨v, ht v hv⟩).val) he

end TJ.Avg
