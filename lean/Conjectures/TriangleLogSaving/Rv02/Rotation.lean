import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic.Linarith

noncomputable section
namespace TriangleRv02
open MeasureTheory

def circleStep (a x : ℝ) :=
  (AddCircle.equivIoc (1 : ℝ) 0 ((x : AddCircle (1:ℝ)) + (a : AddCircle (1:ℝ)))).val

theorem circleStep_eq (a x : ℝ) : ∃ m : ℤ, x + a = circleStep a x + m := by
  have hz : (((x+a-circleStep a x : ℝ) : AddCircle (1 : ℝ))) = 0 := by
    rw [AddCircle.coe_sub,AddCircle.coe_add]
    unfold circleStep
    rw [AddCircle.coe_equivIoc, sub_self]
  rw [AddCircle.coe_eq_zero_iff] at hz
  obtain ⟨m,hm⟩ := hz
  rw [zsmul_eq_mul,mul_one] at hm
  exact ⟨m, by linarith⟩

theorem circleStep_mp (a : ℝ) :
    MeasurePreserving (circleStep a) (volume.restrict (Set.Icc 0 1))
      (volume.restrict (Set.Icc 0 1)) := by
  have h : volume.restrict (Set.Icc (0:ℝ) 1) =
      volume.restrict (Set.Ioc (0:ℝ) (0+1)) := by
    rw [zero_add]
    exact (Measure.restrict_congr_set Ioc_ae_eq_Icc).symm
  rw [h]
  exact (measurePreserving_subtype_coe measurableSet_Ioc).comp
    ((AddCircle.measurePreserving_equivIoc (1:ℝ)).comp
     ((measurePreserving_add_right volume (a : AddCircle (1:ℝ))).comp
       (AddCircle.measurePreserving_mk (1:ℝ) 0)))

def rotate {K : ℕ} (p : ℕ) (a : ℝ) (x : Fin (K+1) → ℝ) : Fin (K+1) → ℝ :=
  fun j => if p ∣ j.val then circleStep a (x j) else x j

theorem rotate_mp (K p : ℕ) (a : ℝ) :
    MeasurePreserving (rotate (K:=K) p a)
      (volume.restrict (Set.Icc (0:Fin (K+1) → ℝ) 1))
      (volume.restrict (Set.Icc (0:Fin (K+1) → ℝ) 1)) := by
  rw [volume_pi, ← Set.pi_univ_Icc, Measure.restrict_pi_pi]
  let f : Fin (K+1) → ℝ → ℝ := fun j t => if p ∣ j.val then circleStep a t else t
  have hf (j : Fin (K+1)) : MeasurePreserving (f j)
      (volume.restrict (Set.Icc 0 1)) (volume.restrict (Set.Icc 0 1)) := by
    by_cases h : p ∣ j.val
    · simpa only [f,ite_eq_left h] using circleStep_mp a
    simp only [f,ite_eq_right h]
    exact MeasurePreserving.id _
  exact measurePreserving_pi _ _ hf

end TriangleRv02
end
