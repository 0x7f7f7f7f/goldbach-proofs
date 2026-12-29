import Conjectures.LanglandsBridges.MinusculeCubicVolumeSaturation.Feature

noncomputable section
open scoped Classical
open Matrix
namespace MCV

variable {ι : Type} [Fintype ι]

-- The dot product gives an injection from the subspace to its dual.
-- Equality of dimensions then gives a representative for each functional.
private theorem dot_split (S : Submodule ℚ (ι → ℚ)) (y : ι → ℚ) :
    ∃ z ∈ S, ∀ w ∈ S, y ⬝ᵥ w = z ⬝ᵥ w := by
  let B : LinearMap.BilinForm ℚ (ι → ℚ) := dotProductBilin ℚ ℚ
  let f : S →ₗ[ℚ] Module.Dual ℚ S := B.restrict S
  have hi : Function.Injective f := by
    intro u v he
    apply Subtype.ext
    rw [← sub_eq_zero, ← dotProduct_self_eq_zero, sub_dotProduct]
    exact sub_eq_zero.mpr (DFunLike.congr_fun he (u - v))
  have hs : Function.Surjective f :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp)).mp hi
  obtain ⟨z, hz⟩ := hs ((B y).domRestrict S)
  exact ⟨z, z.property, fun w hw => DFunLike.congr_fun hz.symm ⟨w, hw⟩⟩

variable [DecidableEq ι]

def orb (r : StarAct ι) (x : ι → ℚ) :=
  Submodule.span ℚ {v | ∃ A : Mat ℚ, A.det ≠ 0 ∧ v = r.ρ A *ᵥ x}

theorem orbit_split (r : StarAct ι) (x y : ι → ℚ) :
    ∃ z ∈ orb r x, ∀ w ∈ orb r x, y ⬝ᵥ w = z ⬝ᵥ w :=
  dot_split (orb r x) y

theorem mem_orb (r : StarAct ι) (x : ι → ℚ) : x ∈ orb r x :=
  Submodule.subset_span ⟨1, by simp, by rw [r.one, one_mulVec]⟩

theorem orb_mul (r : StarAct ι) (x : ι → ℚ) {y} (hy : y ∈ orb r x) (A : Mat ℚ)
    (ha : A.det ≠ 0) : r.ρ A *ᵥ y ∈ orb r x := by
  induction hy using Submodule.span_induction with
  | mem y h =>
    obtain ⟨B, hb, rfl⟩ := h
    refine Submodule.subset_span ⟨A * B, ?_, ?_⟩
    · rw [det_mul]
      exact mul_ne_zero ha hb
    · rw [mulVec_mulVec, r.mul]
  | zero =>
    rw [mulVec_zero]
    exact (orb r x).zero_mem
  | add y z _ _ hy hz =>
    rw [mulVec_add]
    exact (orb r x).add_mem hy hz
  | smul a y _ hy =>
    rw [mulVec_smul]
    exact (orb r x).smul_mem a hy

theorem orbit_frame (r : StarAct ι) (x : ι → ℚ) :
    ∃ e : ι → ι → ℚ, (∀ i, e i ∈ orb r x) ∧
      ∀ w ∈ orb r x, ∀ i, e i ⬝ᵥ w = w i := by
  choose e he hp using fun i : ι => orbit_split r x (Pi.single i 1)
  refine ⟨e, he, fun w hw i => ?_⟩
  rw [← hp i w hw, single_dotProduct, one_mul]

theorem orbit_ext (r : StarAct ι) (x : ι → ℚ) {v w : ι → ℚ}
    (hv : v ∈ orb r x) (hw : w ∈ orb r x)
    (h : ∀ A : Mat ℚ, A.det ≠ 0 → v ⬝ᵥ (r.ρ A *ᵥ x) = w ⬝ᵥ (r.ρ A *ᵥ x)) :
    v = w := by
  have he : ∀ u ∈ orb r x, v ⬝ᵥ u = w ⬝ᵥ u := by
    intro u hu
    induction hu using Submodule.span_induction with
    | mem u hu =>
      obtain ⟨A, ha, rfl⟩ := hu
      exact h A ha
    | zero => simp
    | add y z _ _ hy hz => rw [dotProduct_add, dotProduct_add, hy, hz]
    | smul a y _ hy => rw [dotProduct_smul, dotProduct_smul, hy]
  rw [← sub_eq_zero, ← dotProduct_self_eq_zero, sub_dotProduct]
  exact sub_eq_zero.mpr (he _ ((orb r x).sub_mem hv hw))

end MCV
