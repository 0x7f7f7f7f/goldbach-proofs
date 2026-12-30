import Mathlib.RingTheory.PowerSeries.Order
import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.Ring

open PowerSeries

theorem Conjectures.LanglandsBridges.DanusAlignedLatticePrefix : (by
  classical
  exact
    ∀ (k I : Type) [Field k] [Fintype I] [DecidableEq I] (A : Matrix I I (PowerSeries k))
      (w : I → ℕ → ℕ) (n : ℕ),
      (∀ i j r, r ≤ n → w i r ≤ w j r ∨ w i r + w j n ≤ w j r + w i n) →
      let L := fun r => {x : I → PowerSeries k | ∀ i, PowerSeries.X ^ w i r ∣ x i}
      (∀ x ∈ L n, A.mulVec x ∈ L n) → ∀ r ≤ n, ∀ x ∈ L r, A.mulVec x ∈ L r) := by
  classical
  intro k I _ _ _ A w n hw
  dsimp only
  intro stable r hr x hx i
  change X ^ w i r ∣ ∑ j, A i j * x j
  apply Finset.dvd_sum
  intro j _
  rcases hw i j r hr with small | le
  · exact (pow_dvd_pow X small).trans (dvd_mul_of_dvd_right (hx j) _)
  let v : I → PowerSeries k := fun a => if a = j then X ^ w j n else 0
  have hv : ∀ a, X ^ w a n ∣ v a := by
    intro a
    by_cases h : a = j <;> simp [v,h]
  have term : X ^ w i n ∣ A i j * X ^ w j n := by
    have h := stable v hv i
    change X ^ w i n ∣ ∑ a, A i a * v a at h
    simpa [v,mul_ite] using h
  have d : X ^ (w i r + w j n) ∣ (A i j * x j) * X ^ w j n := by
    refine (pow_dvd_pow X le).trans ?_
    rw [pow_add,show A i j * x j * X ^ w j n = x j * (A i j * X ^ w j n) by ring]
    exact mul_dvd_mul (hx j) term
  rw [pow_add] at d
  obtain ⟨b,hb⟩ := d
  refine ⟨b,PowerSeries.mul_X_pow_cancel (k := w j n) ?_⟩
  rw [hb]
  ring
