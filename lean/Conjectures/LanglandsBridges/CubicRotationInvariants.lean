import Mathlib

open MvPolynomial

theorem crMono2 {R : Type*} [CommRing R] (d : Fin 2 →₀ ℕ) (r : R) :
    monomial d r = C r * X 0 ^ d 0 * X 1 ^ d 1 := by
  rw [C_mul_X_pow_eq_monomial, ← monomial_add_single]
  refine congrArg (fun e => monomial e r) ?_
  ext i
  fin_cases i <;> simp [Finsupp.single_apply]

theorem crMono3 {R : Type*} [CommRing R] (d : Fin 3 →₀ ℕ) (r : R) :
    monomial d r = C r * X 0 ^ d 0 * X 1 ^ d 1 * X 2 ^ d 2 := by
  rw [C_mul_X_pow_eq_monomial, ← monomial_add_single, ← monomial_add_single]
  refine congrArg (fun e => monomial e r) ?_
  ext i
  fin_cases i <;> simp [Finsupp.single_apply]

theorem crCoeff {R : Type*} [CommRing R] (ζ : R)
    (σ : MvPolynomial (Fin 2) R →ₐ[R] MvPolynomial (Fin 2) R)
    (hx : σ (X 0) = C ζ * X 0) (hy : σ (X 1) = C (ζ^2) * X 1)
    (f : MvPolynomial (Fin 2) R) (d : Fin 2 →₀ ℕ) :
    (σ f).coeff d = ζ ^ (d 0 + 2 * d 1) * f.coeff d := by
  classical
  have hc (r : R) : σ (C r) = C r := σ.commutes r
  induction f using MvPolynomial.induction_on' with
  | add p q hp hq =>
    simp only [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hp, hq, mul_add]
  | monomial e a =>
    have hm : σ (monomial e a) = monomial e (ζ ^ (e 0 + 2 * e 1) * a) := by
      rw [crMono2, crMono2, map_mul, map_mul, hc, map_pow, map_pow, hx, hy]
      simp only [map_mul, pow_add, pow_mul, map_pow, mul_pow]
      ac_rfl
    rw [hm, coeff_monomial, coeff_monomial]
    by_cases h : e = d
    · subst e
      simp
    simp [h]

theorem crResidue {R : Type*} [CommRing R] (ζ r : R)
    (hz : ζ^3 = 1) (hu : IsUnit (1-ζ)) (hr : r ≠ 0)
    (a b : ℕ) (h : ζ^(a+2*b) * r = r) : a % 3 = b % 3 := by
  have hn : ζ * r ≠ r := by
    intro he
    apply hr
    exact hu.mul_left_cancel (by rw [sub_mul, he, one_mul, sub_self, mul_zero])
  have he : ζ^(a+2*b) = ζ^((a+2*b) % 3) := by
    conv_lhs => rw [← Nat.mod_add_div (a+2*b) 3, pow_add, pow_mul, hz, one_pow, mul_one]
  rw [he] at h
  by_contra hne
  rcases (show (a+2*b) % 3 = 1 ∨ (a+2*b) % 3 = 2 by omega) with h1|h2
  · rw [h1, pow_one] at h
    exact hn h
  rw [h2] at h
  apply hn
  calc
    ζ * r = ζ * (ζ^2 * r) := congrArg (ζ * ·) h.symm
    _ = r := by rw [← mul_assoc, ← pow_succ', hz, one_mul]

theorem crKernel {R : Type*} [CommRing R]
    (φ : MvPolynomial (Fin 3) R →ₐ[R] MvPolynomial (Fin 2) R)
    (h0 : φ (X 0) = X 0 ^ 3) (h1 : φ (X 1) = X 1 ^ 3) (h2 : φ (X 2) = X 0 * X 1)
    (g : MvPolynomial (Fin 3) R) :
    (φ g = 0 ↔ (X 0 * X 1 - X 2 ^ 3 : MvPolynomial (Fin 3) R) ∣ g) := by
  classical
  let F : (Fin 2 →₀ ℕ) → R → MvPolynomial (Fin 3) R := fun d r =>
    C r * X 0 ^ (d 0 / 3) * X 1 ^ (d 1 / 3) * X 2 ^ (d 0 % 3)
  let ψ := fun f : MvPolynomial (Fin 2) R => (AddMonoidAlgebra.coeff f).sum F
  have hadd (u v : MvPolynomial (Fin 2) R) : ψ (u+v) = ψ u + ψ v := by
    dsimp only [ψ]
    rw [AddMonoidAlgebra.coeff_add]
    exact Finsupp.sum_add_index' (fun d => by simp [F])
      (fun d r s => by simp [F, add_mul])
  have hm (r : R) (a b : ℕ) :
      ψ (C r * X 0 ^ a * X 1 ^ b) =
        C r * X 0 ^ (a / 3) * X 1 ^ (b / 3) * X 2 ^ (a % 3) := by
    rw [C_mul_X_pow_eq_monomial, ← monomial_add_single]
    dsimp only [ψ]
    rw [sum_monomial_eq (by simp [F])]
    simp [F, Finsupp.single_apply]
  let P := (X 0 * X 1 - X 2 ^ 3 : MvPolynomial (Fin 3) R)
  have hdiv (u : MvPolynomial (Fin 3) R) : P ∣ ψ (φ u) - u := by
    induction u using MvPolynomial.induction_on' with
    | add p q hp hq =>
      rw [map_add, hadd, add_sub_add_comm]
      exact dvd_add hp hq
    | monomial d r =>
      have hc : φ (C r) = C r := φ.commutes r
      have he : φ (monomial d r) = C r * X 0 ^ (3 * d 0 + d 2) * X 1 ^ (3 * d 1 + d 2) := by
        rw [crMono3]
        simp only [map_mul, map_pow, hc, h0, h1, h2, pow_add, pow_mul, mul_pow]
        ac_rfl
      rw [he, hm, crMono3]
      have hds : P ∣ (X 0 * X 1) ^ (d 2 / 3) - (X 2 ^ 3) ^ (d 2 / 3) :=
        sub_dvd_pow_sub_pow _ _ _
      convert dvd_mul_of_dvd_right hds (C r * X 0 ^ d 0 * X 1 ^ d 1 * X 2 ^ (d 2 % 3)) using 1
      rw [show (3 * d 0 + d 2) / 3 = d 0 + d 2 / 3 by omega,
        show (3 * d 1 + d 2) / 3 = d 1 + d 2 / 3 by omega,
        show (3 * d 0 + d 2) % 3 = d 2 % 3 by omega]
      rw [pow_add, pow_add, mul_pow, ← pow_mul,
        show (X 2 : MvPolynomial (Fin 3) R) ^ d 2 = X 2 ^ (d 2 % 3) * X 2 ^ (3 * (d 2 / 3)) by
          rw [← pow_add, Nat.mod_add_div]]
      ring
  constructor
  · intro h
    have hz : ψ 0 = 0 := by simp [ψ]
    have hd := hdiv g
    rw [h, hz, zero_sub, dvd_neg] at hd
    exact hd
  · rintro ⟨q, rfl⟩
    rw [map_mul, map_sub, map_mul, map_pow, h0, h1, h2, mul_pow, sub_self, zero_mul]

theorem Conjectures.LanglandsBridges.CubicRotationInvariants : (by
  classical
  exact
    ∀ (R : Type*) [CommRing R] (ζ : R), ζ ^ 3 = 1 → IsUnit (1 - ζ) →
      let x : MvPolynomial (Fin 2) R := MvPolynomial.X 0
      let y : MvPolynomial (Fin 2) R := MvPolynomial.X 1
      let σ : MvPolynomial (Fin 2) R →ₐ[R] MvPolynomial (Fin 2) R :=
        MvPolynomial.aeval ![MvPolynomial.C ζ * x, MvPolynomial.C (ζ ^ 2) * y]
      let φ : MvPolynomial (Fin 3) R →ₐ[R] MvPolynomial (Fin 2) R :=
        MvPolynomial.aeval ![x ^ 3, y ^ 3, x * y]
      (∀ f : MvPolynomial (Fin 2) R, (σ f = f ↔ ∃ g, φ g = f)) ∧
      (∀ g : MvPolynomial (Fin 3) R, (φ g = 0 ↔
        (MvPolynomial.X 0 * MvPolynomial.X 1 - MvPolynomial.X 2 ^ 3 : MvPolynomial (Fin 3) R) ∣ g))) := by
  classical
  intro R _ ζ hz hu x y σ φ
  have hx : σ (X 0) = C ζ * X 0 := by simp [σ, x, aeval_X]
  have hy : σ (X 1) = C (ζ^2) * X 1 := by simp [σ, y, aeval_X]
  have h0 : φ (X 0) = X 0 ^ 3 := by simp [φ, x, aeval_X]
  have h1 : φ (X 1) = X 1 ^ 3 := by simp [φ, y, aeval_X]
  have h2 : φ (X 2) = X 0 * X 1 := by simp [φ, x, y, aeval_X]
  refine ⟨?_, crKernel φ h0 h1 h2⟩
  intro f
  constructor
  · intro hf
    let F : (Fin 2 →₀ ℕ) → MvPolynomial (Fin 3) R := fun d =>
      C (f.coeff d) * X 0 ^ (d 0 / 3) * X 1 ^ (d 1 / 3) * X 2 ^ (d 0 % 3)
    refine ⟨∑ d ∈ f.support, F d, ?_⟩
    rw [map_sum]
    refine Eq.trans ?_ f.support_sum_monomial_coeff
    refine Finset.sum_congr rfl ?_
    intro d hd
    have hu' := crCoeff ζ σ hx hy f d
    rw [hf] at hu'
    have hr := crResidue ζ (f.coeff d) hz hu (mem_support_iff.mp hd) (d 0) (d 1) hu'.symm
    have hc : φ (C (f.coeff d)) = C (f.coeff d) := φ.commutes _
    dsimp only [F]
    rw [crMono2]
    simp only [map_mul, map_pow, hc, h0, h1, h2, mul_pow, ← pow_mul]
    have he (z : MvPolynomial (Fin 2) R) (a b : ℕ) (h : a % 3 = b) :
        z ^ a = z ^ (3 * (a / 3)) * z ^ b := by rw [← pow_add, ← h, Nat.div_add_mod]
    rw [he (X 0) (d 0) (d 0 % 3) rfl, he (X 1) (d 1) (d 0 % 3) hr.symm]
    ring
  · rintro ⟨g, rfl⟩
    have hs : σ.comp φ = φ := by
      apply MvPolynomial.algHom_ext
      intro i
      rw [AlgHom.comp_apply]
      fin_cases i
      · change σ (φ (X 0)) = φ (X 0)
        rw [h0, map_pow, hx, mul_pow, ← map_pow, hz, map_one, one_mul]
      · change σ (φ (X 1)) = φ (X 1)
        rw [h1, map_pow, hy, mul_pow, ← map_pow, ← pow_mul,
          show ζ^(2*3) = 1 by rw [Nat.mul_comm, pow_mul, hz, one_pow], map_one, one_mul]
      · change σ (φ (X 2)) = φ (X 2)
        rw [h2, map_mul, hx, hy, mul_mul_mul_comm, ← map_mul, ← pow_succ', hz, map_one, one_mul]
    exact DFunLike.congr_fun hs g

