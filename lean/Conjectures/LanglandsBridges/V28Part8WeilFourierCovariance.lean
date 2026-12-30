import Mathlib

set_option maxHeartbeats 800000 in
theorem Conjectures.LanglandsBridges.V28Part8WeilFourierCovariance : (by
  classical
  exact
    ∀ (E I : Type) [Field E] [Fintype I] [DecidableEq I]
      [TopologicalSpace E] [IsTopologicalRing E] [MeasurableSpace E] [BorelSpace E]
      [SecondCountableTopology E] [T2Space E] (σ : E ≃+* E) (ψ : E → ℂ)
      (μ : MeasureTheory.Measure (I → E)) [μ.IsAddHaarMeasure] (B : Matrix I I E),
      Function.Involutive σ → (∀ x y, ψ (x+y) = ψ x * ψ y) → ψ 0 = 1 →
      (B.map σ).transpose = B →
      let h := fun x y : I → E => ∑ i, σ (x i) * y i
      let Q := fun x => h x (B.mulVec x)
      let ch := fun a => ψ (a + σ a)
      let T := fun (x : I → E) (f : (I → E) → ℂ) y => f (y+x)
      let M := fun (x : I → E) (f : (I → E) → ℂ) y => ch (h x y) * f y
      let N := fun (f : (I → E) → ℂ) y => ψ (Q y) * f y
      let W := fun (f : (I → E) → ℂ) z => ∫ y, ch (-h y z) * f y ∂μ
      ∀ x f, W (T x f) = M x (W f) ∧ W (M x f) = T (-x) (W f) ∧
        N (T x f) = fun y => ψ (-Q x) * M (-(B.mulVec x)) (T x (N f)) y) := by
  classical
  intro E I _ _ _ _ _ _ _ _ _ σ ψ μ _ B hi hc _ hb h Q ch T M N W x f
  have left (x y z : I → E) : h (x+y) z = h x z + h y z := by
    simp [h, add_mul, Finset.sum_add_distrib]
  have right (x y z : I → E) : h x (y+z) = h x y + h x z := by
    simp [h, mul_add, Finset.sum_add_distrib]
  have neg (x y : I → E) : h (-x) y = -h x y := by
    simp [h, Finset.sum_neg_distrib]
  have sym (x y : I → E) : σ (h x y) = h y x := by
    simp only [h, map_sum, map_mul, show ∀ b, σ (σ b) = b from hi]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  have conj (i j : I) : σ (B i j) = B j i := congrArg (fun A => A j i) hb
  have adj (x y : I → E) : h x (B.mulVec y) = h (B.mulVec x) y := by
    simp only [h, Matrix.mulVec, dotProduct, map_sum, map_mul, conj, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  refine ⟨?_, ?_, ?_⟩
  · funext z
    dsimp only [W, T, M]
    rw [← MeasureTheory.integral_const_mul,
        ← MeasureTheory.integral_add_right_eq_self
          (μ := μ) (fun y => ch (h x z) * (ch (-h y z) * f y)) x]
    congr 1
    funext y
    rw [left, ← mul_assoc]
    simp only [ch, ← hc, map_neg, map_add]
    congr 2
    abel
  · funext z
    dsimp only [W, T, M]
    congr 1
    funext y
    have hr : h y (-x) = -h y x := by simp [h, Finset.sum_neg_distrib]
    rw [right, hr, ← mul_assoc]
    simp only [ch, ← hc, map_neg, map_add, sym]
    congr 2
    abel
  · funext y
    dsimp only [T, M, N, Q, ch]
    rw [Matrix.mulVec_add, left, right, right, adj x y, neg, map_neg, sym,
      ← mul_assoc, ← mul_assoc, ← hc, ← hc]
    congr 2
    abel
