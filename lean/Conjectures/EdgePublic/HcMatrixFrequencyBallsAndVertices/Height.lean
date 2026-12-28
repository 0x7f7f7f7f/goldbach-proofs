import Mathlib

noncomputable section
open Finset
open scoped Classical
namespace MFreq


theorem height : ∀ (a : ℕ) (o : Fin a),
 let h := fun y : Fin a → ℤ => ∑ i, ∑ j, ((y i-y j : ℤ):ℝ)^2
 let φ := fun x : ℝ =>
   (1-(x-(⌊x⌋:ℝ)))*(⌊x⌋:ℝ)^2+(x-(⌊x⌋:ℝ))*((⌊x⌋:ℝ)+1)^2
 (∀ y, (∑ i, ∑ j, φ ((y i-y j:ℤ):ℝ))=h y) ∧
 (∀ y c, h (fun i => y i+c)=h y) ∧
 (∀ y, h y=0 ↔ ∀ i j, y i=y j) ∧
 ∀ H:ℝ, {y : Fin a → ℤ | y o=0 ∧ h y≤H}.Finite := by
  intro a o h φ
  have hpart (y : Fin a → ℤ) (i j : Fin a) : ((y i-y j : ℤ):ℝ)^2 ≤ h y := by
    apply le_trans (Finset.single_le_sum (f := fun k => ((y i-y k : ℤ):ℝ)^2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ j))
    exact Finset.single_le_sum (f := fun k => ∑ l, ((y k-y l : ℤ):ℝ)^2)
      (fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro y
    simp [φ, h]
  · intro y c
    simp [h]
  · intro y
    constructor
    · intro hy i j
      have hle := hpart y i j
      rw [hy] at hle
      have he := le_antisymm hle (sq_nonneg _)
      simpa [sub_eq_zero] using he
    · intro he
      simp [h, he _ o]
  · intro H
    apply (Set.Finite.pi' (fun _ : Fin a =>
      Set.finite_Icc ⌈-H-1⌉ ⌊H+1⌋)).subset
    rintro y ⟨hy, hle⟩ i
    have hi := (hpart y i o).trans hle
    rw [hy, sub_zero] at hi
    exact ⟨Int.ceil_le.mpr (by nlinarith [sq_nonneg ((y i:ℝ)+1)]),
      Int.le_floor.mpr (by nlinarith [sq_nonneg ((y i:ℝ)-1)])⟩

end MFreq
