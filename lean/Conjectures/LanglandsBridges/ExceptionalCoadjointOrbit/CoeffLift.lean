import Mathlib

noncomputable section
open scoped Classical Matrix
namespace ECO

variable {J : Type} [Fintype J] [DecidableEq J]

theorem coeffLift_eq_pow {R : Type} [CommRing R]
    (M : Matrix J J (Polynomial R)) (N : Matrix J J R)
    (h0 : M.map (Polynomial.eval 0) = 1)
    (hd : M.map Polynomial.derivative = N.map Polynomial.C * M) (r : ℕ) :
    (r.factorial : R) • M.map (fun f => f.coeff r) = N ^ r := by
  have hstep (s : ℕ) :
      ((s + 1 : ℕ) : R) • M.map (fun f => f.coeff (s + 1)) =
        N * M.map (fun f => f.coeff s) := by
    ext i j
    have h := congrArg (fun A => Polynomial.lcoeff R s (A i j)) hd
    simp only [Matrix.map_apply, Matrix.mul_apply, map_sum, Polynomial.lcoeff_apply,
      Polynomial.coeff_derivative, Polynomial.coeff_C_mul] at h
    rw [Matrix.smul_apply, smul_eq_mul, Nat.cast_add, Nat.cast_one, mul_comm]
    exact h
  induction r with
  | zero =>
    simp only [Nat.factorial_zero, Nat.cast_one, one_smul, pow_zero,
      Polynomial.coeff_zero_eq_eval_zero]
    exact h0
  | succ r ih =>
    rw [Nat.factorial_succ, Nat.cast_mul, mul_comm, mul_smul, hstep,
      ← Matrix.mul_smul, ih, pow_succ']

private theorem coeffLift_cast_zero {p : ℕ} [Fact p.Prime] (z : ZMod (p * p)) :
    ZMod.cast (R := ZMod p) z = 0 ↔ (p : ZMod (p * p)) * z = 0 := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  rw [ZMod.cast_eq_val, ZMod.natCast_eq_zero_iff, ← Nat.mul_dvd_mul_iff_left hp,
    ← ZMod.natCast_eq_zero_iff, Nat.cast_mul, ZMod.natCast_zmod_val]

theorem coeffLift {p : ℕ} [Fact p.Prime]
    (M : Matrix J J (Polynomial (ZMod (p * p)))) (N : Matrix J J (ZMod (p * p)))
    (ξ W : J → ZMod (p * p)) (j : J)
    (h0 : M.map (Polynomial.eval 0) = 1)
    (hd : M.map Polynomial.derivative = N.map Polynomial.C * M)
    (hξ : ξ ᵥ* N = (p : ZMod (p * p)) • W)
    (hw : ZMod.cast (R := ZMod p) ((W ᵥ* N ^ (p - 1)) j) ≠ 0) :
    ZMod.cast (R := ZMod p) ((ξ ᵥ* M.map (fun f => f.coeff p)) j) ≠ 0 := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have hpow : N ^ p = N * N ^ (p - 1) := by rw [← pow_succ', Nat.sub_add_cancel hp]
  have he := congrArg (fun A => (ξ ᵥ* A) j) (coeffLift_eq_pow M N h0 hd p)
  simp only [Matrix.vecMul_smul, hpow, ← Matrix.vecMul_vecMul, hξ, Matrix.smul_vecMul,
    Pi.smul_apply, smul_eq_mul] at he
  intro h
  apply hw
  apply (coeffLift_cast_zero _).mpr
  rw [← he, ← Nat.mul_factorial_pred hp.ne', Nat.cast_mul, mul_comm (p : ZMod (p * p)),
    mul_assoc, (coeffLift_cast_zero _).mp h, mul_zero]

end ECO
