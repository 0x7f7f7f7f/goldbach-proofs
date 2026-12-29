import Mathlib
import Conjectures.PaperProblems.LandauCommonZeroRigidity.LDPoly.Poly

/-!
The circle and dimension trade-off.
The two factors of the Charlier matrix are rectangular Vandermonde matrices,
one in ordinary powers and one in descending factorials. The vanishing of
their product bounds the sum of their ranks by the inner dimension.
-/

noncomputable section

open ConfluentJet LDPoly Matrix Finset
open scoped ComplexConjugate

namespace LDConstraints

namespace CharlierRanks

variable {q m h : ℕ}

/-- The row factor records the parameter, including the binomial weights. -/
def parameter (q : ℕ) (t : Fin h → ℂ) : Matrix (Fin h) (Fin (q+1)) ℂ :=
  Matrix.of fun i j => (-t i)^(q-j.val) * (q.choose j.val : ℂ)

/-- The column factor records the distinct integer modes. -/
def degree (q : ℕ) (k : Fin m → ℕ) : Matrix (Fin (q+1)) (Fin m) ℂ :=
  Matrix.of fun j i => ((k i).descFactorial j.val : ℂ)

theorem parameter_degree (t : Fin h → ℂ) (k : Fin m → ℕ) (i : Fin h) (l : Fin m) :
    (parameter q t * degree q k) i l = multiplier q (k l) (t i) := by
  rw [Matrix.mul_apply, multiplier, ← Fin.sum_univ_eq_sum_range]
  rfl

private theorem rank_minor {I J : Type*} [Fintype J] (M : Matrix I J ℂ)
    (u : Fin m → I) (v : Fin m → J) (hd : (M.submatrix u v).det ≠ 0) :
    m ≤ M.rank := by
  have hu := (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hd)
  have h := M.rank_submatrix_le u v
  rwa [Matrix.rank_of_isUnit _ hu, Fintype.card_fin] at h

theorem parameter_rank {t : Fin h → ℂ} (ht : Function.Injective t) (hh : h ≤ q+1) :
    h ≤ (parameter q t).rank := by
  let u : Fin h → Fin (q+1) := fun j => ⟨q-j.val, by omega⟩
  let w (j : Fin h) : ℂ := q.choose (q-j.val)
  let b (i : Fin h) := -t i
  apply rank_minor _ id u
  have he : (parameter q t).submatrix id u =
      Matrix.of (fun i j => w j * Matrix.vandermonde b i j) := by
    ext i j
    simp only [Matrix.submatrix_apply, parameter, Matrix.of_apply, id_eq, u, w,
      Matrix.vandermonde_apply, b]
    rw [Nat.sub_sub_self (by omega : j.val ≤ q), mul_comm]
  rw [he, Matrix.det_mul_row]
  have hb : Function.Injective b := fun _ _ he => ht (neg_injective he)
  refine mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun j _ => ?_)
    (Matrix.det_vandermonde_ne_zero_iff.mpr hb)
  exact Nat.cast_ne_zero.mpr (Nat.choose_pos (Nat.sub_le _ _)).ne'

theorem degree_rank {k : Fin m → ℕ} (hk : Function.Injective k) (hm : m ≤ q+1) :
    m ≤ (degree q k).rank := by
  let u : Fin m → Fin (q+1) := fun j => ⟨j.val, by omega⟩
  let v (i : Fin m) := (k i : ℂ)
  have hv : Function.Injective v := fun _ _ he => hk (Nat.cast_injective he)
  apply rank_minor _ u id
  have he : (degree q k).submatrix u id =
      (Matrix.of fun i j : Fin m => (descPochhammer ℂ j.val).eval (v i))ᵀ := by
    ext i j
    simp only [Matrix.submatrix_apply, degree, Matrix.of_apply, Matrix.transpose_apply, u,
      id_eq, v, descPochhammer_eval_eq_descFactorial]
  rw [he, Matrix.det_transpose, ← Matrix.det_eval_matrixOfPolynomials_eq_det_vandermonde
    v (fun i => descPochhammer ℂ i) (fun i => descPochhammer_natDegree ℂ i)
      (fun i => monic_descPochhammer ℂ i)]
  exact Matrix.det_vandermonde_ne_zero_iff.mpr hv

/-- A rectangular all-zero block of the Charlier evaluations. -/
theorem block {t : Fin h → ℂ} {k : Fin m → ℕ}
    (ht : Function.Injective t) (hk : Function.Injective k)
    (hh : h ≤ q+1) (hm : m ≤ q+1)
    (hz : ∀ i l, multiplier q (k l) (t i) = 0) : m + h ≤ q+1 := by
  have hmul : parameter q t * degree q k = 0 := by
    ext i l
    rw [parameter_degree, hz, Matrix.zero_apply]
  have hb := Matrix.rank_add_rank_le_card_of_mul_eq_zero hmul
  rw [Fintype.card_fin] at hb
  rw [add_comm]
  exact (Nat.add_le_add (parameter_rank ht hh) (degree_rank hk hm)).trans hb

end CharlierRanks
variable {q n : ℕ} {α c : ℂ} {R : Finset ℝ} {K : Finset ℕ} {F : Fin n → ℂ → ℂ}

theorem mode_tradeoff (hα : α ≠ 0) (hr : ∀ r ∈ R, 0 < r)
    (hR : R.card ≤ q+1) (hK : K.card ≤ q+1)
    (hz : ∀ k ∈ K, ∀ r ∈ R, multiplier q k (α * (r : ℂ)^2) = 0) :
    K.card + R.card ≤ q+1 := by
  let u := (Fintype.equivFinOfCardEq (Fintype.card_coe R)).symm
  let v := (Fintype.equivFinOfCardEq (Fintype.card_coe K)).symm
  let t (i : Fin R.card) := α * ((u i).val : ℂ)^2
  have ht : Function.Injective t := by
    intro i j he
    have hh : (u i).val ^ 2 = (u j).val ^ 2 := by exact_mod_cast mul_left_cancel₀ hα he
    apply u.injective
    apply Subtype.ext
    nlinarith [hr _ (u i).property, hr _ (u j).property]
  exact CharlierRanks.block ht (Subtype.val_injective.comp v.injective) hR hK
    (fun i j => hz _ (v j).property _ (u i).property)

/-- Each positive circle contains infinitely many distinct points. -/
theorem sphere_infinite (c : ℂ) {r : ℝ} (hr : 0 < r) : (Metric.sphere c r).Infinite := by
  have hi := injOn_circleMap_of_abs_sub_le' (c := c) hr.ne'
    (show Real.pi - 0 ≤ 2 * Real.pi by linarith [Real.pi_pos])
  exact ((Set.Ico_infinite Real.pi_pos).image hi).mono
    (Set.image_subset_iff.mpr fun t _ => circleMap_mem_sphere c hr.le t)

/-- Taylor support on a common finite mode set bounds the size of an independent
family. No square-integrability assumption is needed. -/
theorem family_le_modes (hi : LinearIndependent ℂ F)
    (hf : ∀ i, Differentiable ℂ (F i))
    (hs : ∀ i k, iteratedDeriv k (centered α c (F i)) 0 ≠ 0 → k ∈ K) :
    n ≤ K.card := by
  let v (k : K) (z : ℂ) := (z-c)^k.val / Complex.exp ((-α * conj c) * (z-c))
  have hle : Submodule.span ℂ (Set.range F) ≤ Submodule.span ℂ (Set.range v) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    let a := taylorCoeff (centered α c (F i))
    have he := entire_eq_synthesis (centered_entire (hf i) α c) (hs i)
    have him : F i = ∑ k : K, a k • v k := by
      funext z
      have hh := congrFun he (z-c)
      simp only [centered, tilt, one_mul, add_sub_cancel] at hh
      rw [← eq_div_iff (Complex.exp_ne_zero _)] at hh
      rw [hh]
      simp only [synthesis, ← Finset.sum_attach K, Finset.sum_div, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul, v, a, mul_div_assoc]
      rfl
    rw [him]
    exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
  have := Module.Finite.span_of_finite ℂ (Set.finite_range v)
  have hb := (Submodule.finrank_mono hle).trans (finrank_range_le_card (R := ℂ) v)
  rw [finrank_span_eq_card hi, Fintype.card_fin, Fintype.card_coe] at hb
  exact hb

/-- Every independent family of entire functions vanishing in the magnetic
equation on the same concentric circles satisfies the joint bound. -/
theorem family_tradeoff (hn : 0 < n) (hα : α ≠ 0) (hR : R.Nonempty)
    (hr : ∀ r ∈ R, 0 < r) (hi : LinearIndependent ℂ F)
    (hf : ∀ i, Differentiable ℂ (F i))
    (hz : ∀ i, ∀ z ∈ ⋃ r ∈ R, Metric.sphere c r,
      (magnetic α q (F i) z).eval (conj z) = 0) :
    n + R.card ≤ q+1 := by
  have hcircle (i : Fin n) (r : ℝ) (h : r ∈ R) (z : ℂ) (hmem : z ∈ Metric.sphere c r) :=
    hz i z (Set.mem_biUnion h hmem)
  let i : Fin n := ⟨0, hn⟩
  have hb := (radii_bound (q := q) (c := c) (R := ↑R) hα (hf i) (hi.ne_zero i) hr
    (fun r h => ⟨_, sphere_infinite c (hr _ h), Set.Subset.rfl, hcircle i r h⟩)).2
  rw [Set.ncard_coe_finset] at hb
  let S := {k : ℕ | ∀ r ∈ R, multiplier q k (α * (r : ℂ)^2) = 0}
  obtain ⟨r, hr₀⟩ := hR
  obtain ⟨hf₀, hk₀⟩ := indices_bound q (α * (r : ℂ)^2)
  have hu : S ⊆ {k | multiplier q k (α * (r : ℂ)^2) = 0} := fun _ h => h r hr₀
  have hs := hf₀.subset hu
  have hcard : hs.toFinset.card ≤ q := by
    rw [← Set.ncard_eq_toFinset_card S hs]
    exact (Set.ncard_le_ncard hu hf₀).trans hk₀
  have hfamily : n ≤ hs.toFinset.card := by
    refine family_le_modes (α := α) (c := c) hi hf fun j k hk => ?_
    exact hs.mem_toFinset.mpr fun t ht => jet_filter (hf j) (sphere_infinite c (hr _ ht))
      Set.Subset.rfl (hcircle j t ht) k hk
  exact (Nat.add_le_add_right hfamily _).trans (mode_tradeoff hα hr (Nat.le_succ_of_le hb)
    (Nat.le_succ_of_le hcard) (fun _ h => hs.mem_toFinset.mp h))

end LDConstraints
end
