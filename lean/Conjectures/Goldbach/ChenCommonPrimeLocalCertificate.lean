import Mathlib.Data.Nat.Factors
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.IntervalCases

private theorem pm (x : ℕ) (h : Nat.Prime x) :
    x = 2 ∨ x = 3 ∨ x % 6 = 1 ∨ x % 6 = 5 := by
  have he := h.eq_two_or_odd
  have h3 : 3 ∣ x → 3 = x := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) h).mp
  have hb : x % 6 < 6 := Nat.mod_lt _ (by decide)
  interval_cases r : x % 6 <;> omega

private theorem plen (a : ℕ) (ha : 2 ≤ a) : 1 ≤ a.primeFactorsList.length := by
  by_contra! hz
  have hh := (Nat.primeFactorsList_eq_nil a).mp (List.length_eq_zero_iff.mp (by omega))
  omega

theorem Conjectures.Goldbach.ChenCommonPrimeLocalCertificate : (∀ X n p q : ℕ, X ≤ n → n ≤ 2 * X → n % 6 = 4 → Nat.Prime p → (p + 2).primeFactorsList.length ≤ 2 → Nat.Prime q → (q + 2).primeFactorsList.length ≤ 2 → p + q = n → Nat.Prime (q + 6) → (q + 6 + 2).primeFactorsList.length ≤ 2 → Odd p ∧ Odd q ∧ Odd (q + 6) ∧ 3 ≤ p ∧ 5 ≤ q ∧ p < n ∧ q < n ∧ p < 2 * X ∧ q < 2 * X ∧ 10 ≤ n ∧ p + (q + 6) = n + 6 ∧ (n + 6) % 6 = 4 ∧ q + 6 < n + 6 ∧ ((p = 3 ∧ q % 6 = 1 ∧ (p + 2) % 6 = 5 ∧ (q + 2) % 6 = 3 ∧ (q + 6) % 6 = 1 ∧ (q + 8) % 6 = 3 ∧ 3 ∣ q + 2 ∧ 3 ∣ q + 8) ∨ (p % 6 = 5 ∧ q % 6 = 5 ∧ (p + 2) % 6 = 1 ∧ (q + 2) % 6 = 1 ∧ (q + 6) % 6 = 5 ∧ (q + 8) % 6 = 1 ∧ ¬ 3 ∣ p ∧ ¬ 3 ∣ q ∧ ¬ 3 ∣ q + 2 ∧ ¬ 3 ∣ q + 8)) ∧ 1 ≤ (p + 2).primeFactorsList.length ∧ (p + 2).primeFactorsList.length ≤ 2 ∧ 1 ≤ (q + 2).primeFactorsList.length ∧ (q + 2).primeFactorsList.length ≤ 2 ∧ 1 ≤ (q + 6 + 2).primeFactorsList.length ∧ (q + 6 + 2).primeFactorsList.length ≤ 2 ∧ Nat.Coprime p (p + 2) ∧ Nat.Coprime q (q + 2) ∧ Nat.Coprime q (q + 6) ∧ Nat.Coprime (q + 6) (q + 6 + 2)) := by
  intro X n p q _ hu hm hp lp hq lq he hr lr
  have hp' := pm p hp
  have hq' := pm q hq
  have hr' := pm (q+6) hr
  have pp := hp.two_le
  have qq := hq.two_le
  have hpq : (p = 3 ∧ q % 6 = 1) ∨ (p % 6 = 5 ∧ q % 6 = 5) := by omega
  have op : Odd p := Nat.odd_iff.mpr (by omega)
  have oq : Odd q := Nat.odd_iff.mpr (by omega)
  have ot : Odd (q+6) := Nat.odd_iff.mpr (by omega)
  refine ⟨op,oq,ot,by omega,by omega,by omega,by omega,by omega,by omega,by omega,
    by omega,by omega,by omega,?_,plen _ (by omega),lp,plen _ (by omega),lq,plen _ (by omega),lr,
    Nat.coprime_self_add_right.mpr op.coprime_two_right,
    Nat.coprime_self_add_right.mpr oq.coprime_two_right,
    Nat.coprime_self_add_right.mpr (hq.coprime_iff_not_dvd.mpr ?_),
    Nat.coprime_self_add_right.mpr ot.coprime_two_right⟩
  · rcases hpq with h|h
    · left;omega
    · right;omega
  · intro hd
    have := Nat.le_of_dvd (by decide : 0 < 6) hd
    have : q = 5 := by omega
    subst q
    contradiction
