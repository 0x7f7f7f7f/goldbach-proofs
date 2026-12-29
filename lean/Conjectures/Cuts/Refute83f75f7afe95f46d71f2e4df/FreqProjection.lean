import Conjectures.Cuts.Refute83f75f7afe95f46d71f2e4df.FreqExpand

open Finset
open scoped BigOperators ComplexConjugate

noncomputable section
namespace EG02

variable {P : ℕ} [Fact P.Prime]

namespace Freq
open scoped Classical

private theorem proj_first (Z z : ℕ) (m : ZMod P) (h2 : (2 : ZMod P) ≠ 0)
    (f : ZMod P → ℝ) :
    (∑ u ∈ band Z z m, ‖coeff f u.1‖ ^ 2) ≤
      ∑ i ∈ univ.filter (left Z z m), ‖coeff f i‖ ^ 2 := by
  have hinj : Set.InjOn Prod.fst (↑(band Z z m) : Set (ZMod P × ZMod P)) := by
    rintro ⟨i,j⟩ hij ⟨i',j'⟩ hij' hi
    have hm := (mem_filter.mp hij).2.1.trans (mem_filter.mp hij').2.1.symm
    change i=i' at hi
    change 3*i+2*j=3*i'+2*j' at hm
    rw [hi] at hm
    exact Prod.ext hi (mul_left_cancel₀ h2 (add_left_cancel hm))
  have hsub : (band Z z m).image Prod.fst ⊆ univ.filter (left Z z m) := by
    intro i hi
    obtain ⟨⟨i,j⟩,hu,rfl⟩ := mem_image.mp hi
    obtain ⟨ha,hb⟩ := (mem_filter.mp hu).2
    exact mem_filter.mpr ⟨mem_univ _, left_of_short Z z m i j ha hb⟩
  have hx : (∑ i ∈ (band Z z m).image Prod.fst, ‖coeff f i‖^2) ≤
      ∑ i ∈ univ.filter (left Z z m), ‖coeff f i‖^2 :=
    sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => sq_nonneg _
  rwa [sum_image hinj] at hx

private theorem proj_second (Z z : ℕ) (m : ZMod P) (h3 : (3 : ZMod P) ≠ 0)
    (g : ZMod P → ℝ) :
    (∑ u ∈ band Z z m, ‖coeff g u.2‖ ^ 2) ≤
      ∑ j ∈ univ.filter (right Z z m), ‖coeff g j‖ ^ 2 := by
  have hinj : Set.InjOn Prod.snd (↑(band Z z m) : Set (ZMod P × ZMod P)) := by
    rintro ⟨i,j⟩ hij ⟨i',j'⟩ hij' hj
    have hm := (mem_filter.mp hij).2.1.trans (mem_filter.mp hij').2.1.symm
    change j=j' at hj
    change 3*i+2*j=3*i'+2*j' at hm
    rw [hj] at hm
    exact Prod.ext (mul_left_cancel₀ h3 (add_right_cancel hm)) hj
  have hsub : (band Z z m).image Prod.snd ⊆ univ.filter (right Z z m) := by
    intro j hj
    obtain ⟨⟨i,j⟩,hu,rfl⟩ := mem_image.mp hj
    obtain ⟨ha,hb⟩ := (mem_filter.mp hu).2
    exact mem_filter.mpr ⟨mem_univ _, right_of_short Z z m i j ha hb⟩
  have hx : (∑ i ∈ (band Z z m).image Prod.snd, ‖coeff g i‖^2) ≤
      ∑ i ∈ univ.filter (right Z z m), ‖coeff g i‖^2 :=
    sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => sq_nonneg _
  rwa [sum_image hinj] at hx

theorem cs_coeff (Z z : ℕ) (hZ : 1 ≤ Z) (hP : Z ≤ P)
    (h2 : (2 : ZMod P) ≠ 0) (h3 : (3 : ZMod P) ≠ 0)
    (f g : ZMod P → ℝ) (m : ZMod P) :
    ‖coeff (mix Z z f g) m‖ ^ 2 ≤
    (∑ i ∈ univ.filter (left Z z m), ‖coeff f i‖ ^ 2) *
    (∑ j ∈ univ.filter (right Z z m), ‖coeff g j‖ ^ 2) := by
  have hb : ‖coeff (mix Z z f g) m‖ ≤
      ∑ u ∈ band Z z m, ‖coeff f u.1‖ * ‖coeff g u.2‖ := by
    rw [mix_coeff]
    refine (norm_sum_le _ _).trans (sum_le_sum fun u _ => ?_)
    rw [times, norm_mul, norm_mul]
    exact mul_le_of_le_one_right (by positivity) (coeff_kernel_le Z hZ hP _)
  refine (pow_le_pow_left₀ (norm_nonneg _) hb 2).trans ?_
  refine (sum_mul_sq_le_sq_mul_sq (band Z z m) (fun u => ‖coeff f u.1‖)
    (fun u => ‖coeff g u.2‖)).trans ?_
  exact mul_le_mul (proj_first Z z m h2 f) (proj_second Z z m h3 g)
    (sum_nonneg fun _ _ => sq_nonneg _) (sum_nonneg fun _ _ => sq_nonneg _)

private theorem switch_sums (A B : ZMod P → ℝ) (Z z : ℕ) :
    (∑ m, (∑ i ∈ univ.filter (left Z z m), A i) *
      (∑ j ∈ univ.filter (right Z z m), B j)) =
      ∑ i, ∑ j, ((hit Z z i j).card : ℝ) * (A i * B j) := by
  have he (m : ZMod P) :
      (∑ i ∈ univ.filter (left Z z m), A i) * (∑ j ∈ univ.filter (right Z z m), B j) =
      ∑ i, ∑ j, if left Z z m i ∧ right Z z m j then A i*B j else 0 := by
    rw [sum_mul]
    simp_rw [Finset.mul_sum, sum_filter]
    refine sum_congr rfl fun i _ => ?_
    by_cases h : left Z z m i <;> simp [h]
  simp_rw [he]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  rfl

theorem proj_energy (Z z : ℕ) (hZ : 1 ≤ Z) (hP : Z ≤ P)
    (h2 : (2 : ZMod P) ≠ 0) (h3 : (3 : ZMod P) ≠ 0)
    (f g : ZMod P → ℝ) :
    (∑ m, ‖coeff (mix Z z f g) m‖^2) ≤
      ∑ i, ∑ j, ((hit Z z i j).card : ℝ) * (‖coeff f i‖^2 * ‖coeff g j‖^2) := by
  refine (sum_le_sum fun m _ => cs_coeff Z z hZ hP h2 h3 f g m).trans_eq ?_
  exact switch_sums (fun i => ‖coeff f i‖ ^ 2) (fun j => ‖coeff g j‖ ^ 2) Z z

end Freq

end EG02
