import Conjectures.TwinPrimes.OddtwinCuspInfinityShell.Renewal

-- SPDX-License-Identifier: Apache-2.0

open Polynomial Finset CuspWindow DSWBlock DSWBlock.Plane
open scoped Classical InnerProductSpace
noncomputable section

namespace Shell

variable {K R : Type} [Field K] [Fintype K] [CommRing R] [Fintype R]
variable (π : K[X] →+* R)

omit [Fintype R] in
lemma reg_zero : Regular (0 : Vec R) :=
  ⟨fun _ _ _ => rfl, fun _ _ _ => rfl⟩

def indicator (R : Type) [CommRing R] : Vec R :=
  WithLp.toLp 2 fun z => if IsCoprime z.1 z.2 then 1 else 0

omit [Fintype R] in
lemma indicator_reg : Regular (indicator R) := by
  constructor
  · intro u x y
    change (if IsCoprime (u*x) (u*y) then (1:ℂ) else 0) =
      (if IsCoprime x y then 1 else 0)
    rw [prim_scale u.isUnit]
  · intro x y hn
    exact ite_eq_right hn

omit [Fintype R] in
lemma indicator_ne : indicator R ≠ 0 := by
  intro h
  have hl : indicator R (1,0) = 1 := ite_eq_left (regular_unit isUnit_one).symm
  rw [h, PiLp.zero_apply] at hl
  exact zero_ne_one hl

abbrev unitVec (R : Type) [CommRing R] [Fintype R] : Vec R :=
  (‖indicator R‖:ℂ)⁻¹ • indicator R

def mass : Vec R →ₗ[ℂ] ℂ := (‖indicator R‖:ℂ)⁻¹ • total

lemma unit_norm : ‖unitVec R‖ = 1 := by
  rw [unitVec, norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)]
  exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr indicator_ne)

lemma mass_inner {F : Vec R} (h : Regular F) : ⟪unitVec R,F⟫_ℂ = mass F := by
  have he : ⟪indicator R, F⟫_ℂ = total F := by
    rw [PiLp.inner_apply, Plane.total_def]
    refine sum_congr rfl fun ⟨x,y⟩ _ => ?_
    change ⟪if IsCoprime x y then (1:ℂ) else 0,F (x,y)⟫_ℂ = _
    by_cases hc : IsCoprime x y
    · simp [hc]
    · simp [hc, h.vanish x y hc]
  rw [unitVec, inner_smul_left, he, map_inv₀, Complex.conj_ofReal]
  rfl

lemma mass_norm {F : Vec R} (h : Regular F) : ‖mass F‖ ≤ ‖F‖ := by
  rw [← mass_inner h]
  simpa only [unit_norm, one_mul] using norm_inner_le_norm (𝕜 := ℂ) (unitVec R) F

lemma mass_eq_zero {F : Vec R} : mass F = 0 ↔ total F = 0 := by
  have hn : (‖indicator R‖:ℂ) ≠ 0 := by
    exact_mod_cast norm_ne_zero_iff.mpr (indicator_ne (R:=R))
  change (‖indicator R‖:ℂ)⁻¹ * total F = 0 ↔ _
  simp [hn]

lemma mass_W (F : Vec R) : mass (W F) = mass F := by
  simp only [mass, LinearMap.smul_apply, total_W]

lemma mass_back (s : ℕ) (F : Vec R) :
    mass (back π s F) = ((q K : ℂ)-1) * mass F := by
  simp only [mass, LinearMap.smul_apply, back_total, smul_eq_mul]
  rw [mul_left_comm]

lemma split_norm {A : Vec R} (ha : Regular A) {L : ℝ} (hl : 0 ≤ L)
    (h : ∀ F : Vec R, Regular F → total F = 0 → ‖⟪A,F⟫_ℂ‖ ≤ L * ‖F‖) :
    ‖A‖ ≤ L + ‖mass A‖ := by
  let e := unitVec R
  let F := A - (mass A) • e
  have he : Regular e := indicator_reg.smul _
  have hr : Regular F := ha.sub (he.smul _)
  have hm : mass e = 1 := by
    rw [← mass_inner he, inner_self_eq_norm_sq_to_K]
    simp only [e, unit_norm, RCLike.ofReal_one, one_pow]
  have ht : mass F = 0 := by
    rw [show F = A - _ from rfl, map_sub, map_smul, hm, smul_eq_mul, mul_one, sub_self]
  have hp : ⟪A,F⟫_ℂ = (‖F‖:ℂ)^2 := by
    refine Eq.trans ?_ (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) F)
    exact (show ⟪F,F⟫_ℂ = ⟪A,F⟫_ℂ by
      calc
        _ = ⟪A - mass A • e,F⟫_ℂ := rfl
        _ = _ := by rw [inner_sub_left, inner_smul_left, mass_inner hr, ht, mul_zero, sub_zero]).symm
  have hb := h F hr (mass_eq_zero.mp ht)
  rw [hp, norm_pow, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)] at hb
  have hf : ‖F‖ ≤ L := by nlinarith [norm_nonneg F]
  have ht' := norm_add_le F (mass A • e)
  rw [show F + mass A • e = A by exact sub_add_cancel _ _, norm_smul, unit_norm, mul_one] at ht'
  exact ht'.trans (add_le_add_left hf _)

end Shell
