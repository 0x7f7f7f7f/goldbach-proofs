import Mathlib
namespace JCube
theorem val (a b q : ENat) (n : ℕ) (_hn : 0 < n)
    (h1 : min (3*b) (1+3*a) ≤ q)
    (h2 : 3*b ≠ 1+3*a → q = min (3*b) (1+3*a)) :
    ((n : ENat) ≤ 4*a ∧ ↑(2*n) ≤ q) ↔
      (↑((2*n+1)/3) ≤ a ∧ ↑((2*n+2)/3) ≤ b) := by
  have u : 3*b = 1+3*a ∨ q ≤ 3*b ∧ q ≤ 1+3*a :=
    or_iff_not_imp_left.mpr fun h => le_min_iff.mp (h2 h).le
  clear h2
  rw [min_le_iff] at h1
  enat_to_nat <;> (try simp at *) <;> (try omega)
  all_goals
    have hne (d : ℕ) : 3 * (d : ENat) ≠ ⊤ := by
      simpa using ENat.natCast_ne_top (3 * d)
    simp [hne] at u 
  all_goals omega
theorem dvd {K : Type} [Field K] (n : ℕ) (p : Polynomial K) :
    Polynomial.X^n ∣ p ↔ (n : ENat) ≤ PowerSeries.order (p : PowerSeries K) := by
  rw [Polynomial.X_pow_dvd_iff, PowerSeries.nat_le_order_iff]
  simp only [Polynomial.coeff_coe]
end JCube
namespace JCube
open Polynomial
variable {K : Type} [Field K] [CharP K 3]
theorem rewriteP (a b δ τ : K) (c x y : Polynomial K) (h : b * τ ^ 3 = δ * c.coeff 0) :
    C a * x ^ 5 + C b * y ^ 3 + C δ * c * x ^ 3 =
      C b * (y + C τ * x)^3 + (C a * x^2 + C δ * (c - C (c.coeff 0))) * x^3 := by
  have he : C b * C τ ^ 3 = C δ * C (c.coeff 0) := by
    rw [← map_pow, ← map_mul, h, map_mul]
  rw [add_pow_char _ _ 3, mul_pow]
  linear_combination -(x^3) * he
end JCube
namespace JCube
open Polynomial
variable {K : Type} [Field K]
theorem one (a δ : K) (c x : Polynomial K) (hd : δ ≠ 0) (hc : c.coeff 1 ≠ 0) (hx : X ∣ x) :
    PowerSeries.order ((C a * x^2 + C δ * (c - C (c.coeff 0)) : Polynomial K) : PowerSeries K) = 1 := by
  have h := Polynomial.X_pow_dvd_iff.mp (pow_dvd_pow_of_dvd hx 2)
  refine (PowerSeries.order_eq_nat (n := 1)).mpr ⟨?_, ?_⟩
  · rw [Polynomial.coeff_coe, coeff_add, coeff_C_mul, h 1 (by decide), coeff_C_mul, coeff_sub]
    simpa using mul_ne_zero hd hc
  · intro i hi
    have e : i = 0 := by omega
    subst i
    rw [Polynomial.coeff_coe, coeff_add, coeff_C_mul, h 0 (by decide), coeff_C_mul, coeff_sub]
    simp
end JCube

theorem Conjectures.LanglandsBridges.CubicJetCriterion : (by
  classical
  exact
    ∀ (K : Type) [Field K] [CharP K 3] (n : ℕ) (a b δ τ : K) (c x y : Polynomial K),
      0 < n → a ≠ 0 → b ≠ 0 → δ ≠ 0 → c.coeff 1 ≠ 0 →
      b * τ ^ 3 = δ * c.coeff 0 →
        let t : Polynomial K := Polynomial.X
        let p := Polynomial.C a * x ^ 5 + Polynomial.C b * y ^ 3 + Polynomial.C δ * c * x ^ 3
        ((t ^ n ∣ x ^ 4 ∧ t ^ (2 * n) ∣ p) ↔
          (t ^ ((2 * n + 1) / 3) ∣ x ∧ t ^ ((2 * n + 2) / 3) ∣ y + Polynomial.C τ * x))) := by
  intro K _ _ n a b δ τ c x y hn ha hb hd hc he t p
  by_cases hx : Polynomial.X ∣ x
  · let Y := y + Polynomial.C τ * x
    let R := Polynomial.C a * x^2 + Polynomial.C δ * (c - Polynomial.C (c.coeff 0))
    have ho : PowerSeries.order (R : PowerSeries K) = 1 := JCube.one a δ c x hd hc hx
    have hb0 : PowerSeries.order ((Polynomial.C b : Polynomial K) : PowerSeries K) = 0 := by
      apply PowerSeries.order_eq_nat (n := 0) |>.mpr
      simp [hb]
    have hA : PowerSeries.order ((Polynomial.C b * Y ^ 3 : Polynomial K) : PowerSeries K) =
        3 * PowerSeries.order (Y : PowerSeries K) := by
      rw [Polynomial.coe_mul, PowerSeries.order_mul, hb0, zero_add, Polynomial.coe_pow,
        PowerSeries.order_pow, nsmul_eq_mul, Nat.cast_ofNat]
    have hB : PowerSeries.order ((R * x ^ 3 : Polynomial K) : PowerSeries K) =
        1 + 3 * PowerSeries.order (x : PowerSeries K) := by
      rw [Polynomial.coe_mul, PowerSeries.order_mul, ho, Polynomial.coe_pow,
        PowerSeries.order_pow, nsmul_eq_mul, Nat.cast_ofNat]
    unfold p t
    rw [JCube.rewriteP _ _ _ _ _ _ _ he, JCube.dvd, JCube.dvd, JCube.dvd, JCube.dvd,
      Polynomial.coe_pow, PowerSeries.order_pow, nsmul_eq_mul, Nat.cast_ofNat, Polynomial.coe_add]
    apply JCube.val (PowerSeries.order (x : PowerSeries K)) (PowerSeries.order (Y : PowerSeries K)) _ n hn
    · rw [← hA, ← hB]
      exact PowerSeries.min_order_le_order_add _ _
    · rw [← hA, ← hB]
      exact PowerSeries.order_add_of_order_ne _ _
  · apply iff_of_false
    · intro h
      apply hx
      apply (Polynomial.prime_X (R := K)).dvd_of_dvd_pow
      exact dvd_trans (dvd_pow_self _ hn.ne') h.1
    · exact fun h => hx (dvd_trans (dvd_pow_self _ (by omega : (2*n+1)/3 ≠ 0)) h.1)
