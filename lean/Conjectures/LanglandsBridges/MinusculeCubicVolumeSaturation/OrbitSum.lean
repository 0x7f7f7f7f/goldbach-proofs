import Conjectures.LanglandsBridges.MinusculeCubicVolumeSaturation.OrbitProject

noncomputable section
open scoped Classical
open Matrix
namespace MCV

variable {ι : Type} [Fintype ι] [DecidableEq ι]

private def translates (q : Func) (T : (Mat ℚ)ˣ → Mat ℚ) : Set ((Mat ℚ)ˣ → ℚ) :=
  {f | ∃ U : Mat ℚ, U.det ≠ 0 ∧ f = fun A => q (U * T A)}

private theorem unit_det (A : (Mat ℚ)ˣ) : (A : Mat ℚ).det ≠ 0 :=
  ((Matrix.isUnit_iff_isUnit_det _).mp A.isUnit).ne_zero

private theorem dual_det (A : (Mat ℚ)ˣ) : ((A : Mat ℚ)⁻¹).transpose.det ≠ 0 := by
  rw [Matrix.det_transpose, ← Matrix.coe_units_inv]
  exact unit_det A⁻¹

private theorem pairing (r : StarAct ι) (z : ι → ℚ) (A : (Mat ℚ)ˣ) :
    (r.ρ A *ᵥ z) ⬝ᵥ (r.ρ ((A : Mat ℚ)⁻¹).transpose *ᵥ z) = z ⬝ᵥ z := by
  rw [Matrix.dotProduct_mulVec, r.trans, Matrix.vecMul_transpose, Matrix.mulVec_mulVec,
    ← r.mul, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (unit_det A)), r.one,
    Matrix.one_mulVec]

private theorem proj_coeff {q : Func} (r : StarAct ι) (u v z : ι → ℚ)
    (hq : ∀ A, q A = u ⬝ᵥ (r.ρ A *ᵥ v)) (hz : ∀ w ∈ orb r u, v ⬝ᵥ w = z ⬝ᵥ w)
    (A : Mat ℚ) (ha : A.det ≠ 0) : q A = u ⬝ᵥ (r.ρ A *ᵥ z) := by
  have hw : r.ρ A.transpose *ᵥ u ∈ orb r u :=
    Submodule.subset_span ⟨A.transpose, by rw [Matrix.det_transpose]; exact ha, rfl⟩
  have he := hz _ hw
  rw [r.trans, Matrix.mulVec_transpose] at he
  rw [hq, Matrix.dotProduct_mulVec, Matrix.dotProduct_mulVec, dotProduct_comm _ v, he,
    dotProduct_comm]

private theorem pull_coeff {q : Func} (r : StarAct ι) (u z : ι → ℚ)
    (hq : ∀ A : Mat ℚ, A.det ≠ 0 → q A = u ⬝ᵥ (r.ρ A *ᵥ z))
    (T : (Mat ℚ)ˣ → Mat ℚ) (ht : ∀ A, (T A).det ≠ 0)
    (w : ι → ℚ) (hw : w ∈ orb r u) :
    (fun A => w ⬝ᵥ (r.ρ (T A) *ᵥ z)) ∈ Submodule.span ℚ (translates q T) := by
  unfold orb at hw
  induction hw using Submodule.span_induction with
  | mem w h =>
    obtain ⟨U,hU,rfl⟩ := h
    have hu : U.transpose.det ≠ 0 := by rw [Matrix.det_transpose]; exact hU
    refine Submodule.subset_span ⟨U.transpose, hu, ?_⟩
    funext A
    rw [hq _ (by rw [Matrix.det_mul]; exact mul_ne_zero hu (ht A)), r.mul,
      ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec u (r.ρ U.transpose), r.trans,
      Matrix.vecMul_transpose]
  | zero =>
    simp only [zero_dotProduct]
    exact Submodule.zero_mem _
  | add _ _ _ _ h₁ h₂ =>
    simp only [add_dotProduct]
    exact Submodule.add_mem _ h₁ h₂
  | smul c _ _ h =>
    simp only [smul_dotProduct]
    exact Submodule.smul_mem _ c h

private theorem orbit_coordinate {q : Func} (r : StarAct ι) (u z : ι → ℚ)
    (hz : z ∈ orb r u) (hq : ∀ A : Mat ℚ, A.det ≠ 0 → q A = u ⬝ᵥ (r.ρ A *ᵥ z))
    (T : (Mat ℚ)ˣ → Mat ℚ) (ht : ∀ A, (T A).det ≠ 0) (i : ι) :
    (fun A => (r.ρ (T A) *ᵥ z) i) ∈ Submodule.span ℚ (translates q T) := by
  obtain ⟨e,he,hf⟩ := orbit_frame r u
  have h : (fun A => e i ⬝ᵥ (r.ρ (T A) *ᵥ z)) = fun A => (r.ρ (T A) *ᵥ z) i :=
    funext fun A => hf _ (orb_mul r u hz (T A) (ht A)) i
  rw [← h]
  exact pull_coeff r u z hq T ht _ (he i)

theorem orbit_sum {q : Func} (hr : Represents q)
    (hne : ∃ A : Mat ℚ, A.det ≠ 0 ∧ q A ≠ 0) :
    (fun _ : (Mat ℚ)ˣ => (1 : ℚ)) ∈ Submodule.span ℚ
      {f | ∃ U V : Mat ℚ, U.det ≠ 0 ∧ V.det ≠ 0 ∧
        f = fun A : (Mat ℚ)ˣ => q (U * (A : Mat ℚ)) * q (V * ((A : Mat ℚ)⁻¹).transpose)} := by
  obtain ⟨ι,hfin,hdec,r,u,v,hq⟩ := hr
  obtain ⟨z,hz,hproj⟩ := orbit_split r u v
  have hcoef := proj_coeff r u v z hq hproj
  have hpos : z ⬝ᵥ z ≠ 0 := by
    intro hzero
    obtain ⟨A,hA,hqA⟩ := hne
    exact hqA (by rw [hcoef A hA, dotProduct_self_eq_zero.mp hzero, mulVec_zero, dotProduct_zero])
  let L : (Mat ℚ)ˣ → Mat ℚ := fun A => A
  let R : (Mat ℚ)ˣ → Mat ℚ := fun A => ((A : Mat ℚ)⁻¹).transpose
  let X (i : ι) := fun A => (r.ρ (L A) *ᵥ z) i
  let Y (i : ι) := fun A => (r.ρ (R A) *ᵥ z) i
  -- The inverse transpose makes this pairing constant and nonzero on the group.
  have he : (∑ i, X i * Y i) = (z ⬝ᵥ z) • (fun _ : (Mat ℚ)ˣ => (1 : ℚ)) := by
    funext A
    simp only [Finset.sum_apply, Pi.mul_apply, Pi.smul_apply, smul_eq_mul, mul_one]
    exact pairing r z A
  have hsum : ∑ i, X i * Y i ∈
      Submodule.span ℚ (translates q L) * Submodule.span ℚ (translates q R) := by
    refine Submodule.sum_mem _ fun i _ => Submodule.mul_mem_mul ?_ ?_
    · exact orbit_coordinate r u z hz hcoef L unit_det i
    · exact orbit_coordinate r u z hz hcoef R dual_det i
  rw [he, Submodule.span_mul_span] at hsum
  apply (Submodule.smul_mem_iff _ hpos).mp
  refine Submodule.span_mono ?_ hsum
  intro f hf
  obtain ⟨_,⟨U,hU,rfl⟩,_,⟨V,hV,rfl⟩,rfl⟩ := Set.mem_mul.mp hf
  exact ⟨U,V,hU,hV,rfl⟩

end MCV
