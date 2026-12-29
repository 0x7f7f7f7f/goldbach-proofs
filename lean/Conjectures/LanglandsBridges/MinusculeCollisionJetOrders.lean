import Mathlib
open PowerSeries
namespace OJet
theorem val (a b q s : ENat) (n : ℕ) (hn : 1 ≤ n)
    (h1 : min (2*b) (1+2*a) ≤ q)
    (h2 : 2*b ≠ 1+2*a → q = min (2*b) (1+2*a))
    (h3 : min (b+q) (12*a) ≤ s)
    (h4 : b+q ≠ 12*a → s = min (b+q) (12*a)) :
    ((n : ENat) ≤ a+q ∧ (n : ENat) ≤ s) ↔
    (↑(max 1 ((n+1)/3)) ≤ a ∧ ↑((n+2)/3) ≤ b) := by
  have u : 2*b = 1+2*a ∨ q ≤ 2*b ∧ q ≤ 1+2*a :=
    or_iff_not_imp_left.mpr fun h => le_min_iff.mp (h2 h).le
  have v : b+q = 12*a ∨ s ≤ b+q ∧ s ≤ 12*a :=
    or_iff_not_imp_left.mpr fun h => le_min_iff.mp (h4 h).le
  clear h2 h4
  rw [min_le_iff] at h1 h3
  enat_to_nat <;> (try simp at *) <;> (try omega)
  all_goals
    have hne (d : ℕ) : 2 * (d : ENat) ≠ ⊤ := by
      simpa using ENat.natCast_ne_top (2 * d)
    simp [hne] at u <;> omega
end OJet

theorem Conjectures.LanglandsBridges.MinusculeCollisionJetOrders : (by
  classical
  exact
    ∀ (k : Type) [Field k] [CharP k 2] (c : PowerSeries k),
      PowerSeries.order c = 1 →
      ∀ (n : ℕ), 1 ≤ n →
      ∀ u y : PowerSeries k,
        let t : PowerSeries k := PowerSeries.X
        let Q := y ^ 2 + c * u ^ 2
        ((t ^ n ∣ u * Q ∧ t ^ n ∣ y * Q + u ^ 12) ↔
          (t ^ (max 1 ((n + 1) / 3)) ∣ u ∧ t ^ ((n + 2) / 3) ∣ y))) := by
  intro k _ _ c hc n hn u y t Q
  have dv (m : ℕ) (a : PowerSeries k) : t ^ m ∣ a ↔ (m : ENat) ≤ order a :=
    X_pow_dvd_iff.trans nat_le_order_iff.symm
  simp only [dv,PowerSeries.order_mul]
  apply OJet.val (order u) (order y) (order Q) _ n hn
  · have hh := min_order_le_order_add (y ^ 2) (c * u ^ 2)
    rw [PowerSeries.order_pow, PowerSeries.order_mul, PowerSeries.order_pow,hc,nsmul_eq_mul,nsmul_eq_mul] at hh
    exact hh
  · intro h
    unfold Q
    rw [order_add_of_order_ne]
    all_goals simp only [PowerSeries.order_mul,PowerSeries.order_pow,hc,nsmul_eq_mul,Nat.cast_ofNat] at *
    assumption
  · have hh := min_order_le_order_add (y * Q) (u ^ 12)
    rw [PowerSeries.order_mul,PowerSeries.order_pow,nsmul_eq_mul] at hh
    exact hh
  · intro h
    rw [order_add_of_order_ne]
    all_goals simp only [PowerSeries.order_mul,PowerSeries.order_pow,nsmul_eq_mul,Nat.cast_ofNat] at *
    assumption
