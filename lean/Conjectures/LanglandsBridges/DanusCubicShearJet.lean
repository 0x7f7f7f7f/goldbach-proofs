import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

theorem Conjectures.LanglandsBridges.DanusCubicShearJet : (by
  classical
  exact
    ∀ (k : Type) [Field k] [CharP k 3] (I : Type) [Fintype I]
      (x y : Polynomial k) (z : I → Polynomial k) (s τ B : k),
      (∀ i, Polynomial.X^2 ∣ z i) →
      ∀ (u : Polynomial k), Polynomial.X^2 ∣ u - (y + Polynomial.C (τ*s)*x) →
      Polynomial.X^4 ∣
        (Polynomial.C B*u^3 + (∑ i, z i^2)) -
        (Polynomial.C B*y^3 + Polynomial.C (B*τ^3*s^3)*x^3)) := by
  classical
  intro k _ _ I _ x y z s τ B hz u hu
  let _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hz4 : (Polynomial.X : Polynomial k)^4 ∣ ∑ i, (z i)^2 := by
    apply Finset.dvd_sum
    intro i hi
    obtain ⟨v,hv⟩ := hz i
    rw [hv]
    refine ⟨v^2, ?_⟩
    ring
  have hu6 : (Polynomial.X : Polynomial k)^6 ∣ u^3 - (y + Polynomial.C (τ*s)*x)^3 := by
    rw [← sub_pow_char (p := 3) u (y + Polynomial.C (τ*s)*x)]
    obtain ⟨v,hv⟩ := hu
    rw [hv]
    refine ⟨v^3, ?_⟩
    ring
  have hu4 : (Polynomial.X : Polynomial k)^4 ∣ u^3 - (y + Polynomial.C (τ*s)*x)^3 :=
    dvd_trans (pow_dvd_pow (Polynomial.X : Polynomial k) (by decide : 4 ≤ 6)) hu6
  have hC : (Polynomial.C (τ*s))^3 = Polynomial.C (τ^3*s^3) := by
    rw [← map_pow, mul_pow]
  have hnorm : Polynomial.C B * (y + Polynomial.C (τ*s)*x)^3 =
      Polynomial.C B*y^3 + Polynomial.C (B*τ^3*s^3)*x^3 := by
    rw [add_pow_char y (Polynomial.C (τ*s)*x) 3, mul_pow, hC, mul_add, ← mul_assoc, ← map_mul]
    congr 2
    ring
  rw [← hnorm]
  have heq : Polynomial.C B*u^3 + (∑ i, (z i)^2) -
        Polynomial.C B*(y + Polynomial.C (τ*s)*x)^3 =
      Polynomial.C B*(u^3-(y + Polynomial.C (τ*s)*x)^3) + (∑ i, (z i)^2) := by
    ring
  rw [heq]
  exact dvd_add (dvd_mul_of_dvd_right hu4 (Polynomial.C B)) hz4
