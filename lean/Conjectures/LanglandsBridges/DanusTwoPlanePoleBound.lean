import Mathlib

set_option maxHeartbeats 1600000 in
theorem Conjectures.LanglandsBridges.DanusTwoPlanePoleBound : (by
  classical
  exact
    ∀ (k I : Type) [Field k] [Fintype I] [DecidableEq I]
      (U V : Matrix I I (PowerSeries k)) (w : I → ℕ) (d : ℕ),
      (∀ i j, i ≠ j → d ≤ w i + w j) →
      let A := U * Matrix.diagonal (fun i => (PowerSeries.X : PowerSeries k)^w i) * V
      ∀ i j a b, PowerSeries.X^d ∣ A i a * A j b - A i b * A j a) := by
  classical
  intro k I _ _ _ U V w d h A i j a b
  have ha (u v : I) : A u v = ∑ r, U u r * PowerSeries.X ^ w r * V r v := by
    simp only [A,Matrix.mul_apply (M := U * Matrix.diagonal (fun r => PowerSeries.X ^ w r)),
      Matrix.mul_diagonal]
  simp only [ha,Finset.sum_mul]
  simp only [Finset.mul_sum,←Finset.sum_sub_distrib]
  apply Finset.dvd_sum
  intro r _
  apply Finset.dvd_sum
  intro s _
  by_cases hrs : r = s
  · subst s
    convert dvd_zero (PowerSeries.X ^ d : PowerSeries k) using 1
    ring
  · apply dvd_trans (pow_dvd_pow (PowerSeries.X : PowerSeries k) (h r s hrs))
    refine ⟨U i r * U j s * (V r a * V s b - V r b * V s a),?_⟩
    rw [pow_add]
    ring
