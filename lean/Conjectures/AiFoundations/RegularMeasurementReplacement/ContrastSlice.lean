import Conjectures.AiFoundations.RegularMeasurementReplacement.ContrastHeights

/-!
沿整数向量平移一份函数，逐点取大。将原来的每一点送往两个位置之一，
在平移方向有非零分量的坐标上空出一整个切片。切片的质量给出增益。
-/
noncomputable section
namespace ContrastSlice

open ContrastPeaks ContrastFrames ContrastAtoms ContrastSigns Finset
open scoped Classical

variable {k : ℕ} {p : ℝ}

theorem on_slice (hp : 0 < p) (hg : 0 < 1-p-p) (i : Fin k) (c : Row k) :
    HasSum (fun x : Row k => if x i = c i then weight p (x-c) else 0) (1-p-p) := by
  let f : Fin k → ℤ → ℝ := fun j t =>
    if i = j then (if t = 0 then atom p p t else 0) else atom p p t
  have one : HasSum (atom p p) 1 := by
    rw [← law_one p p]
    refine (hasSum_sum (f := fun z t => if tag t = z then atom p p t else 0)
      (fun z _ => marginal hp hp hg z)).congr_fun fun t => ?_
    simp
  have sum (j) : HasSum (f j) (if i = j then 1-p-p else 1) := by
    by_cases h : i = j
    · simp only [f,h,ite_true]
      have eq : atom p p 0 = 1-p-p := by simp [atom,cost]
      rw [← eq]
      refine (hasSum_ite_eq (0 : ℤ) (atom p p 0)).congr_fun fun t => ?_
      by_cases ht : t = 0 <;> simp [ht]
    simpa only [f,ite_eq_right h] using one
  have hh := ContrastAtoms.product f (fun j => if i = j then 1-p-p else 1)
    (fun j t => by unfold f; split_ifs <;> first | exact (atom_pos hg _).le | exact le_rfl) sum
  rw [prod_ite_eq,ite_eq_left (mem_univ i)] at hh
  rw [← (Equiv.addRight c).hasSum_iff]
  refine hh.congr_fun fun x => ?_
  change (if (x+c) i = c i then weight p (x+c-c) else 0) = _
  simp only [Pi.add_apply,add_sub_cancel_right]
  simp only [show x i + c i = c i ↔ x i = 0 by omega]
  by_cases h : x i = 0
  · rw [ite_eq_left h]
    unfold weight mass ContrastPeaks.rate
    refine prod_congr rfl fun j _ => ?_
    by_cases e : i = j
    · subst j
      simp [f,h]
    simp [f,e]
  rw [ite_eq_right h]
  exact (prod_eq_zero (mem_univ i) (by simp [f,h])).symm

def move (i : Fin k) (c v x : Row k) : Row k :=
  if (0 < v i ∧ c i ≤ x i) ∨ (v i < 0 ∧ x i ≤ c i) then x+v else x

theorem away {i : Fin k} {v : Row k} (hv : v i ≠ 0) (c x : Row k) :
    move i c v x i ≠ c i := by
  unfold move
  split
  · rw [Pi.add_apply]; omega
  omega

theorem injective (i : Fin k) (c v : Row k) : Function.Injective (move i c v) := by
  intro x y h
  have e := congrFun h i
  unfold move at h e
  split_ifs at h e
  · exact add_right_cancel h
  · simp only [Pi.add_apply] at e
    omega
  · simp only [Pi.add_apply] at e
    omega
  exact h

/-- 对任意非负可和背景，平移量无需是坐标向量，也无需所有分量互质。 -/
theorem increase (hp : 0 < p) (hg : 0 < 1-p-p)
    {v : Row k} (hv : v ≠ 0) (c : Row k) {w : ℝ}
    {b : Row k → ℝ} (hb : Summable b) (nn : ∀ t, 0 ≤ b t)
    (center : ∀ t, w * weight p (t-c) ≤ b t) :
    (∑' t, min (b t) (b (t+v))) + w * (1-p-p) ≤ ∑' t, b t := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hv
  change v i ≠ 0 at hi
  let g := fun t : Row k => w * (if t i = c i then weight p (t-c) else 0)
  have eg : HasSum g (w * (1-p-p)) := (on_slice hp hg i c).mul_left w
  have le (t) : g t ≤ b t := by
    unfold g
    split
    · exact center _
    simpa using nn t
  have hd := hb.sub eg.summable
  have hm : Summable (fun t => min (b t) (b (t+v))) :=
    hb.of_nonneg_of_le (fun _ => le_min (nn _) (nn _)) (fun _ => min_le_left _ _)
  rw [← le_sub_iff_add_le, ← eg.tsum_eq, ← hb.tsum_sub eg.summable]
  refine Summable.tsum_le_tsum_of_inj (move i c v) (injective i c v)
    (fun t _ => sub_nonneg.mpr (le t)) (fun t => ?_) hm hd
  simp only [g,ite_eq_right (away hi c t),mul_zero,sub_zero]
  unfold move
  split
  · exact min_le_right _ _
  exact min_le_left _ _

end ContrastSlice
