import Mathlib.Basic.ENNReal.Operations
import Mathlib.RingTheory.PowerSeries.Basic

theorem Conjectures.LanglandsBridges.DanusWeightedInitialVector : (by
  classical
  exact
    ∀ (k I : Type) [Field k] [Fintype I] (r : I → PowerSeries k)
      (q : ℕ) (j : I) (v : k → ENNReal),
      v (PowerSeries.coeff q (r j)) = 0 →
      (∀ i n, (2*q : ENNReal) ≤ v (PowerSeries.coeff n (r i)) + 2*n) →
      ∀ a : ENNReal, 0 < a → a < 2 →
      (∀ i n, a*q ≤ v (PowerSeries.coeff n (r i)) + a*n) ∧
        (∀ i n, ((v (PowerSeries.coeff n (r i)) + a*n = a*q) ↔
          (n = q ∧ v (PowerSeries.coeff q (r i)) = 0)))) := by
  intro k I _ _ r q j v _ bound a ha ha2
  have atp : a ≠ ⊤ := ne_of_lt (ha2.trans (by simp))
  have fin (m : ℕ) : a * m ≠ ⊤ := ENNReal.mul_ne_top atp (by simp)
  have strict (i : I) (n : ℕ) (hne : n ≠ q) :
      a*q < v (PowerSeries.coeff n (r i)) + a*n := by
    rcases lt_or_gt_of_ne hne with hn|hn
    · have d : q-n ≠ 0 := by omega
      have eq : (q : ENNReal) = ↑(q-n) + (n : ENNReal) := by
        exact_mod_cast (show q = q-n+n by omega)
      have h := bound i n
      rw [eq,mul_add] at h ⊢
      apply ENNReal.add_lt_add_right (fin n)
      exact (ENNReal.mul_lt_mul_left (by exact_mod_cast d) (by simp) ha2).trans_le
        (ENNReal.le_of_add_le_add_right (ENNReal.mul_ne_top (by simp) (by simp)) h)
    · exact (ENNReal.mul_lt_mul_right ha.ne' atp (Nat.cast_lt.mpr hn)).trans_le (le_add_self)
  constructor
  · intro i n
    by_cases he : n = q
    · subst n; exact le_add_self
    exact (strict i n he).le
  · intro i n
    constructor
    · intro h
      have he : n = q := by by_contra hn; exact (strict i n hn).ne h.symm
      subst n
      refine ⟨rfl,le_antisymm ?_ zero_le⟩
      apply ENNReal.le_of_add_le_add_right (fin q)
      rw [h,zero_add]
    · rintro ⟨rfl,h⟩
      rw [h,zero_add]
