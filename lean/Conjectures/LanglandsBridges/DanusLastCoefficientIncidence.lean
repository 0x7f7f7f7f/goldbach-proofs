import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
/- Danus Langlands_function_fields_fact_graph, facts/2025b567ffa2755e.md L118. Related manuscript by Jihao Liu, https://jihaoliu.org/abs/2612.0205v1/ . Original proof. -/

theorem Conjectures.LanglandsBridges.DanusLastCoefficientIncidence : (by
  classical
  exact
    ∀ (k : Type) [Field k] (h n j : ℕ), 0 < h → h < n → j ≤ n →
      let t : PowerSeries k := PowerSeries.X
      let S := fun r u : PowerSeries k =>
        t^(n-j) ∣ t^h ∧ ∃ a b : PowerSeries k,
          r = t^(n-j)*a + u*b ∧ t^h = t^j*b
      ∀ r u, S r u →
        0 < j ∧ j ≤ h ∧
        ∀ y : k, S (r + t^(h-1) * PowerSeries.C y)
          (u + t^(j-1) * PowerSeries.C y) ∧
        (PowerSeries.coeff (h-1) (r + t^(h-1) * PowerSeries.C y) =
          PowerSeries.coeff (h-1) r + y)) := by
  intro k _ h n j hh hn hj t S r u hs
  obtain ⟨hd,a,b,hr,hb⟩ := hs
  have leH (m : ℕ) (hm : t ^ m ∣ t ^ h) : m ≤ h := by
    by_contra! he
    exact one_ne_zero ((PowerSeries.coeff_X_pow_self (R := k) h).symm.trans
      (PowerSeries.X_pow_dvd_iff.mp hm h he))
  have hjp : 0 < j := by
    have := leH (n-j) hd
    omega
  refine ⟨hjp, leH j ⟨b,hb⟩, ?_⟩
  intro y
  have he : t ^ (h-1) = t ^ (j-1) * b := by
    apply mul_left_cancel₀ (show t ≠ 0 from PowerSeries.X_ne_zero)
    rw [← mul_assoc t _ b, ← pow_succ', ← pow_succ', Nat.sub_add_cancel hh,
      Nat.sub_add_cancel hjp, hb]
  refine ⟨⟨hd,a,b,?_,hb⟩, ?_⟩
  · rw [hr, add_mul, ← add_assoc, he, mul_right_comm (t ^ (j-1)) b]
  · rw [map_add, PowerSeries.coeff_mul_C, PowerSeries.coeff_X_pow_self, one_mul]
