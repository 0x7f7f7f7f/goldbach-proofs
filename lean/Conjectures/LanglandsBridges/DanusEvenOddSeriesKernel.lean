import Mathlib

theorem Conjectures.LanglandsBridges.DanusEvenOddSeriesKernel : (by
  classical
  exact
    ∀ (k : Type) [Field k] [CharP k 2] (h : PowerSeries k),
      (∀ a : k, ∃ b : k, b^2 = a) →
      ∃! p : PowerSeries k × PowerSeries k,
        h = PowerSeries.X * p.1^2 + p.2^2) := by
  classical
  intro k _ _ h hs
  choose r hr using hs
  have ev (f : PowerSeries k) (n : ℕ) :
      PowerSeries.coeff (2*n) (f^2) = (PowerSeries.coeff n f)^2 := by
    rw [← PowerSeries.map_frobenius_expand 2 (by decide), PowerSeries.coeff_map,
      PowerSeries.coeff_expand_mul, frobenius_def]
  have od (f : PowerSeries k) (n : ℕ) :
      PowerSeries.coeff (2*n+1) (f^2) = 0 := by
    rw [← PowerSeries.map_frobenius_expand 2 (by decide), PowerSeries.coeff_map,
      PowerSeries.coeff_expand_of_not_dvd 2 (by decide) f (m := 2*n+1) (by omega), map_zero]
  have evenPart (f g : PowerSeries k) (n : ℕ) :
      PowerSeries.coeff (2*n) (PowerSeries.X * f^2 + g^2) = (PowerSeries.coeff n g)^2 := by
    rw [map_add, ev]
    cases n with
    | zero => rw [mul_zero, PowerSeries.coeff_zero_X_mul, zero_add]
    | succ n =>
      rw [show 2*(n+1) = 2*n+1+1 by omega, PowerSeries.coeff_succ_X_mul, od, zero_add]
  have oddPart (f g : PowerSeries k) (n : ℕ) :
      PowerSeries.coeff (2*n+1) (PowerSeries.X * f^2 + g^2) = (PowerSeries.coeff n f)^2 := by
    rw [map_add, od, PowerSeries.coeff_succ_X_mul, ev, add_zero]
  let f := PowerSeries.mk (fun n => r (PowerSeries.coeff (2*n+1) h))
  let g := PowerSeries.mk (fun n => r (PowerSeries.coeff (2*n) h))
  have he : h = PowerSeries.X * f^2 + g^2 := by
    apply PowerSeries.ext
    intro n
    by_cases hn : 2 ∣ n
    · obtain ⟨m, rfl⟩ := hn
      rw [evenPart]
      simp only [g, PowerSeries.coeff_mk, hr]
    · obtain ⟨m, rfl⟩ : ∃ m, n = 2*m+1 := ⟨n/2, by omega⟩
      rw [oddPart]
      simp only [f, PowerSeries.coeff_mk, hr]
  refine ⟨(f, g), he, ?_⟩
  rintro ⟨u, v⟩ huv
  change h = PowerSeries.X * u^2 + v^2 at huv
  apply Prod.ext
  · apply PowerSeries.ext
    intro n
    have H := congrArg (PowerSeries.coeff (2*n+1)) (huv.symm.trans he)
    rw [oddPart, oddPart] at H
    exact frobenius_inj k 2 H
  · apply PowerSeries.ext
    intro n
    have H := congrArg (PowerSeries.coeff (2*n)) (huv.symm.trans he)
    rw [evenPart, evenPart] at H
    exact frobenius_inj k 2 H
