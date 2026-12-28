import Conjectures.EdgePublic.HcExactDepthSumAndRealBreakpoints.Base

noncomputable section
open Finset
open scoped Classical
namespace Depth

variable {r K p : ℕ}

private theorem linlo (s : Finset (Fin r × Fin K)) (x : Fin r → ℝ) :
    ∃ w : Fin r → ℚ, ∀ y : Fin r → ℝ,
      (∀ i j, coords K p x i ≤ coords K p x j → coords K p y i ≤ coords K p y j) →
      lo s (coords K p y) = ∑ i, (w i : ℝ)*y i := by
  by_cases hs : s.Nonempty
  · obtain ⟨a,ha,eq⟩ := exists_mem_eq_inf' hs (coords K p x)
    refine ⟨fun i => if i = a.1 then 1 / (p:ℚ) ^ a.2.val else 0, fun y hy => ?_⟩
    have hlo : lo s (coords K p y) = coords K p y a := by
      rw [lo, dite_eq_left hs]
      refine le_antisymm (inf'_le _ ha) (le_inf' _ _ fun j hj => hy _ _ ?_)
      rw [← eq]
      exact inf'_le _ hj
    rw [hlo, sum_eq_single a.1]
    · simp [coords,div_eq_mul_inv,mul_comm]
    · intro b _ hb
      simp [hb]
    · simp
  · exact ⟨0, fun y _ => by simp [lo,hs]⟩

private theorem oneBound {α : Type} (s : Finset α) {X Y : α → ℝ}
    (h : ∀ a, |X a - Y a| ≤ 1) : |lo s X - lo s Y| ≤ 1 := by
  by_cases hs : s.Nonempty
  · obtain ⟨a,ha,ea⟩ := exists_mem_eq_inf' hs X
    obtain ⟨b,hb,eb⟩ := exists_mem_eq_inf' hs Y
    have h1 := inf'_le X hb
    have h2 := inf'_le Y ha
    rw [lo,lo,dite_eq_left hs,dite_eq_left hs]
    rw [ea] at h1
    rw [eb] at h2
    rw [ea,eb]
    exact abs_le.mpr ⟨by linarith [(abs_le.mp (h a)).1],by linarith [(abs_le.mp (h b)).2]⟩
  · simp [lo,hs]

theorem analytic (g : Finset (Fin r × Fin K) → ℤ) (p : ℕ)
    (d : Finset (Fin r × Fin K) → ℚ)
    (he : ∀ X, (∀ i, 0 ≤ X i) → layer g X = ∑ s, (d s:ℝ) * lo s X) :
    let Q := {x : Fin r → ℝ | ∀ i, 0 ≤ x i}
    let H := fun x => layer g (coords K p x)
    ContinuousOn H Q ∧
    (∀ x ∈ Q, ∃ w : Fin r → ℚ, ∀ y ∈ Q,
      (∀ i j, coords K p x i ≤ coords K p x j → coords K p y i ≤ coords K p y j) →
      H y = ∑ i, (w i : ℝ)*y i) ∧
    ∃ C : ℝ, 0 ≤ C ∧ ∀ X Y : Fin r × Fin K → ℝ, (∀ i, 0 ≤ X i) →
      (∀ i, 0 ≤ Y i) → (∀ i, |X i - Y i| ≤ 1) → |layer g X - layer g Y| ≤ C := by
  intro Q H
  have pos {x : Fin r → ℝ} (hx : x ∈ Q) (a : Fin r × Fin K) :
      0 ≤ coords K p x a := div_nonneg (hx _) (by positivity)
  refine ⟨?_,?_,∑ s, |(d s:ℝ)|, by positivity, ?_⟩
  · have cont : Continuous (fun x => ∑ s, (d s:ℝ) * lo s (coords K p x)) := by
      refine continuous_finsetSum _ (fun s _ => ?_)
      refine Continuous.mul (f := fun _ : Fin r → ℝ => (d s:ℝ))
        (g := fun x => lo s (coords K p x)) continuous_const ?_
      by_cases hs : s.Nonempty
      · simp only [lo, dite_eq_left hs]
        exact Continuous.finset_inf'_apply (f := fun a x => coords K p x a) hs
          (fun a _ => (continuous_apply a.1).div_const _)
      · simp only [lo,dite_eq_right hs]
        exact continuous_const
    exact cont.continuousOn.congr (fun x hx => he _ (pos hx))
  · intro x _
    choose w hw using fun s : Finset (Fin r × Fin K) => linlo (p:=p) s x
    refine ⟨fun i => ∑ s, d s * w s i, fun y hy hxy => ?_⟩
    dsimp only [H]
    rw [he _ (pos hy)]
    simp_rw [fun s => hw s y hxy, Finset.mul_sum]
    rw [Finset.sum_comm]
    simp [Finset.sum_mul,mul_assoc]
  · intro X Y hx hy hb
    rw [he X hx,he Y hy,← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun s _ => ?_)
    rw [← mul_sub,abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (oneBound s hb)
