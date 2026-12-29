import Conjectures.Cuts.Refute3bc425f7ebd55c8f8aa906cf.Jumps

-- SPDX-License-Identifier: Apache-2.0
/- A locally finite weighted family of intervals on a line. -/
namespace TilingPlane
open Set Filter Function MeasureTheory
open scoped Topology Classical

structure Row (A : Type) where
  site : A → ℝ
  wt : A → ℤ
  small : ∀ C : ℝ, {i | wt i ≠ 0 ∧ |site i| ≤ C}.Finite

namespace Row
variable {A : Type} (F : Row A)
noncomputable section

def repeats (s : ℝ) : Prop :=
  ∃ e : A ≃ A, (∀ i, F.site (e i) = F.site i - s) ∧ (∀ i, F.wt (e i) = F.wt i)

def load (a b x : ℝ) : ℤ :=
  ∑ᶠ i, F.wt i * mark (x - F.site i ∈ Ico a b)

def count (s : ℝ) : ℤ :=
  ∑ᶠ i, F.wt i * mark (F.site i ∈ Ico 0 s)

def atPoint (x : ℝ) : ℤ :=
  ∑ᶠ i, F.wt i * mark (F.site i = x)

def slice (C : ℝ) := (F.small C).toFinset

lemma mem_slice (C : ℝ) (i : A) : i ∈ F.slice C ↔ F.wt i ≠ 0 ∧ |F.site i| ≤ C :=
  (F.small C).mem_toFinset

lemma load_part (a b C x : ℝ) (h₁ : x - b ≥ -C) (h₂ : x - a ≤ C) :
    F.load a b x = ∑ i ∈ F.slice C, F.wt i * mark (x - F.site i ∈ Ico a b) := by
  apply finsum_eq_sum_of_support_subset
  intro i hi
  change F.wt i * mark (x - F.site i ∈ Ico a b) ≠ 0 at hi
  have he : x - F.site i ∈ Ico a b := by
    by_contra hy
    exact hi (by rw [mark_no hy, mul_zero])
  exact (F.mem_slice C i).mpr ⟨left_ne_zero_of_mul hi, abs_le.mpr
    ⟨by linarith [he.2], by linarith [he.1]⟩⟩

lemma count_part (s C : ℝ) (h₁ : 0 ≤ C) (h₂ : s ≤ C) :
    F.count s = ∑ i ∈ F.slice C, F.wt i * mark (F.site i ∈ Ico 0 s) := by
  apply finsum_eq_sum_of_support_subset
  intro i hi
  change F.wt i * mark (F.site i ∈ Ico 0 s) ≠ 0 at hi
  have he : F.site i ∈ Ico 0 s := by
    by_contra hy
    exact hi (by rw [mark_no hy, mul_zero])
  exact (F.mem_slice C i).mpr ⟨left_ne_zero_of_mul hi, abs_le.mpr
    ⟨by linarith [he.1], he.2.le.trans h₂⟩⟩

lemma point_part (x C : ℝ) (h : |x| ≤ C) :
    F.atPoint x = ∑ i ∈ F.slice C, F.wt i * mark (F.site i = x) := by
  apply finsum_eq_sum_of_support_subset
  intro i hi
  change F.wt i * mark (F.site i = x) ≠ 0 at hi
  have he : F.site i = x := by
    by_contra hy
    exact hi (by rw [mark_no hy, mul_zero])
  exact (F.mem_slice C i).mpr ⟨left_ne_zero_of_mul hi, by rwa [he]⟩

lemma load_jump {a b : ℝ} (hab : a < b) (x : ℝ) :
    ∀ᶠ e : ℝ in 𝓝[>] 0, F.load a b x - F.load a b (x-e) =
      F.atPoint (x-a) - F.atPoint (x-b) := by
  let C := |x-a| + |x-b| + 1
  have ha := abs_le.mp (le_refl |x-a|)
  have hb := abs_le.mp (le_refl |x-b|)
  have hu : ∀ᶠ e : ℝ in 𝓝[>] 0, ∀ i ∈ F.slice C,
      mark (x-F.site i ∈ Ico a b) - mark (x-e-F.site i ∈ Ico a b) =
      mark (F.site i = x-a) - mark (F.site i = x-b) :=
    (eventually_all_finite (F.slice C).finite_toSet).mpr (fun i _ => jump_shift x (F.site i) hab)
  filter_upwards [hu, Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with e h he
  have he₀ := he.1
  have he₁ := he.2
  rw [F.load_part a b C x (by unfold C; linarith) (by unfold C; linarith),
    F.load_part a b C (x-e) (by unfold C; linarith) (by unfold C; linarith),
    F.point_part (x-a) C (by unfold C; linarith),
    F.point_part (x-b) C (by unfold C; linarith),
    ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i hi => by rw [← mul_sub, ← mul_sub, h i hi]

lemma seg_real (i : A) (a b x : ℝ) :
    ((F.wt i * mark (x - F.site i ∈ Ico a b) : ℤ) : ℝ) =
      (Ico (F.site i + a) (F.site i + b)).indicator (fun _ => (F.wt i : ℝ)) x := by
  have e : x - F.site i ∈ Ico a b ↔ x ∈ Ico (F.site i + a) (F.site i + b) := by
    simp only [mem_Ico]
    constructor <;> rintro ⟨h,k⟩ <;> constructor <;> linarith
  simp only [Set.indicator, mark, e, Int.cast_mul]
  split <;> simp

lemma seg_integrable (i : A) (a b s : ℝ) :
    IntegrableOn (fun x => ((F.wt i * mark (x - F.site i ∈ Ico a b) : ℤ) : ℝ))
      (Ico 0 s) := by
  simp_rw [F.seg_real]
  exact (integrableOn_const (measure_Ico_lt_top.ne)).indicator measurableSet_Ico

lemma load_integrable (a b s : ℝ) :
    IntegrableOn (fun x => (F.load a b x : ℝ)) (Ico 0 s) := by
  let C := |a| + |b| + |s|
  have h₁ := abs_le.mp (le_refl |a|)
  have h₂ := abs_le.mp (le_refl |b|)
  have h₃ := abs_le.mp (le_refl |s|)
  apply IntegrableOn.congr_fun (f := fun x => ∑ i ∈ F.slice C,
    ((F.wt i * mark (x - F.site i ∈ Ico a b) : ℤ) : ℝ)) _ _ measurableSet_Ico
  · exact integrable_finsetSum _ (fun i _ => F.seg_integrable i a b s)
  intro x hx
  simp only [F.load_part a b C x (by unfold C; linarith [hx.1])
    (by unfold C; linarith [hx.2]), Int.cast_sum]

end
end Row
end TilingPlane
