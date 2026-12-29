import Conjectures.Cuts.Refute3bc425f7ebd55c8f8aa906cf.Projection
import Conjectures.Cuts.Refute3bc425f7ebd55c8f8aa906cf.Divide

-- SPDX-License-Identifier: Apache-2.0
namespace TilingPlane.Row
open Set Function Finset
open scoped Classical
noncomputable section

variable {A I : Type} [Fintype I] (F : Row A)

def places (a : I → ℕ) (x : ℝ) : ℤ := ∑ i, F.atPoint (x - a i)

lemma places_step [Nonempty I] (a b : I → ℕ)
    (ha : ∀ g : ℕ → ℤ, ∑ i, g (a i % 14) = 15 * ∑ j ∈ range 14, g j)
    (hb : ∀ i, 14 ∣ b i)
    (he : ∀ x, F.places a x = F.places b x)
    (hp : ∀ x, F.places a x = F.places a (x-1)) (x : ℝ) :
    14 ∣ F.places a x := by
  have eq (n : ℕ) : F.places a (x-n) = F.places a x := by
    induction n with
    | zero => simp
    | succ n ih => rw [Nat.cast_succ,← sub_sub,← hp,ih]
  apply divide_fourteen a b (fun n => F.atPoint (x-n)) _ ha hb
  · intro n
    simpa only [places, Nat.cast_add, sub_sub] using eq n
  intro n
  have hn := (he (x-n)).symm.trans (eq n)
  simpa only [places,Nat.cast_add,sub_sub] using hn

lemma site_expansion (a l r x C : ℝ) (h₁ : x - (a+r) ≥ -C)
    (h₂ : x - (a+l) ≤ C) :
    F.load (a+l) (a+r) x =
      ∑ y ∈ (F.slice C).image (fun i => F.site i + a),
        F.atPoint (y-a) * mark (x-y ∈ Ico l r) := by
  rw [F.load_part _ _ C x h₁ h₂]
  let S := F.slice C
  let D := S.image (fun i => F.site i + a)
  have kp (y : ℝ) (hy : y ∈ D) :
      F.atPoint (y-a) = ∑ i ∈ S, F.wt i * mark (F.site i = y-a) := by
    apply F.point_part
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hy
    rw [add_sub_cancel_right]
    exact ((F.mem_slice C i).mp hi).2
  symm
  calc
    _ = ∑ y ∈ D, ∑ i ∈ S, F.wt i * mark (F.site i = y-a) *
          mark (x-y ∈ Ico l r) := by
      apply sum_congr rfl
      intro y hy
      rw [kp y hy, Finset.sum_mul]
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro i hi
      rw [sum_eq_single_of_mem (F.site i + a) (show F.site i + a ∈ D from Finset.mem_image.mpr ⟨i,hi,rfl⟩)]
      · rw [add_sub_cancel_right, mark_yes rfl, mul_one]
        have e : x - (F.site i + a) ∈ Ico l r ↔ x - F.site i ∈ Ico (a+l) (a+r) := by
          rw [Set.mem_Ico,Set.mem_Ico]
          constructor <;> rintro ⟨h,k⟩ <;> constructor <;> linarith
        rw [e]
      intro y _ hy
      rw [mark_no (show F.site i ≠ y-a by intro h;apply hy; linarith),mul_zero,zero_mul]

lemma load_expansion (a : I → ℕ) (l r x : ℝ) :
    ∃ D : Finset ℝ, (∑ i, F.load (a i + l) (a i + r) x) =
      ∑ y ∈ D, F.places a y * mark (x-y ∈ Ico l r) := by
  obtain ⟨M,hM⟩ := (Set.finite_range (fun i => (a i : ℝ))).bddAbove
  let C := |x-l| + |x-r| + |M|
  have ha := abs_le.mp (le_refl |x-l|)
  have hb := abs_le.mp (le_refl |x-r|)
  let U := fun i => (F.slice C).image (fun t => F.site t + (a i : ℝ))
  let D := univ.biUnion U
  refine ⟨D, ?_⟩
  simp only [places,Finset.sum_mul]
  rw [sum_comm (s := D)]
  apply sum_congr rfl
  intro i _
  have h₀ : 0 ≤ (a i : ℝ) := Nat.cast_nonneg _
  have h₁ : (a i : ℝ) ≤ |M| := (hM (mem_range_self i)).trans (le_abs_self M)
  have h₂ : x - (a i + r) ≥ -C := by unfold C; linarith
  have h₃ : x - (a i + l) ≤ C := by unfold C; linarith
  rw [F.site_expansion _ _ _ _ C h₂ h₃]
  apply Finset.sum_subset (show U i ⊆ D from fun y hy => mem_biUnion.mpr ⟨i,mem_univ _,hy⟩)
  intro y _ hy
  by_cases hz : x-y ∈ Ico l r
  · have k : |y-a i| ≤ C := abs_le.mpr ⟨by linarith [hz.2], by linarith [hz.1]⟩
    rw [F.point_part _ C k]
    have zero (t : A) (ht : t ∈ F.slice C) : F.wt t * mark (F.site t = y-a i) = 0 := by
      rw [mark_no (show F.site t ≠ y-a i by
        intro e
        exact hy (mem_image.mpr ⟨t, ht, by linarith⟩)),mul_zero]
    rw [sum_eq_zero zero, zero_mul]
  rw [mark_no hz,mul_zero]

lemma load_divisible (a : I → ℕ) (h : ∀ x, 14 ∣ F.places a x) (l r x : ℝ) :
    14 ∣ ∑ i, F.load (a i + l) (a i + r) x := by
  obtain ⟨D,hD⟩ := F.load_expansion a l r x
  rw [hD]
  exact Finset.dvd_sum fun y _ => dvd_mul_of_dvd_left (h y) _

end
end TilingPlane.Row
