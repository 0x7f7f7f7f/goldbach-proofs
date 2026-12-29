import Mathlib
import Conjectures.EdgePublic.TothCenteredSpectralDensity.P1Frobenius
noncomputable section

open Finset Equiv TothP1
open scoped Classical BigOperators

namespace TothP1B

/-! ### Part 1: Geometric power series & Cauchy/H generating series -/

def geom (c : ℝ) : PowerSeries ℝ :=
  PowerSeries.mk fun k => c ^ k

lemma coeff_geom (c : ℝ) (k : ℕ) : PowerSeries.coeff k (geom c) = c ^ k :=
  PowerSeries.coeff_mk k _

lemma geom_zero : geom 0 = 1 := by
  ext k
  rw [coeff_geom, PowerSeries.coeff_one]
  cases k <;> simp

lemma one_sub_X_mul_geom (c : ℝ) :
    (1 - PowerSeries.C c * PowerSeries.X) * geom c = 1 := by
  ext k
  rw [sub_mul, one_mul, mul_assoc, map_sub, PowerSeries.coeff_C_mul, coeff_geom]
  cases k with
  | zero => simp [PowerSeries.coeff_zero_X_mul, PowerSeries.coeff_one]
  | succ k =>
    simp [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_one, coeff_geom, pow_succ']

lemma geom_mul_one_sub_X (c : ℝ) :
    geom c * (1 - PowerSeries.C c * PowerSeries.X) = 1 := by
  rw [mul_comm]; exact one_sub_X_mul_geom c

lemma geom_sub_geom (a b : ℝ) :
    geom a - geom b = PowerSeries.C (a - b) * PowerSeries.X * geom a * geom b := by
  have ha := one_sub_X_mul_geom a
  have hb := one_sub_X_mul_geom b
  have h1 : (1 - PowerSeries.C a * PowerSeries.X) * (1 - PowerSeries.C b * PowerSeries.X) *
      (geom a - geom b) =
      (1 - PowerSeries.C a * PowerSeries.X) * (1 - PowerSeries.C b * PowerSeries.X) *
        (PowerSeries.C (a - b) * PowerSeries.X * geom a * geom b) := by
    calc (1 - PowerSeries.C a * PowerSeries.X) * (1 - PowerSeries.C b * PowerSeries.X) * (geom a - geom b)
        = (1 - PowerSeries.C b * PowerSeries.X) * ((1 - PowerSeries.C a * PowerSeries.X) * geom a) -
          (1 - PowerSeries.C a * PowerSeries.X) * ((1 - PowerSeries.C b * PowerSeries.X) * geom b) := by ring
      _ = (1 - PowerSeries.C b * PowerSeries.X) * 1 - (1 - PowerSeries.C a * PowerSeries.X) * 1 := by rw [ha, hb]
      _ = PowerSeries.C (a - b) * PowerSeries.X := by rw [map_sub]; ring
      _ = PowerSeries.C (a - b) * PowerSeries.X * 1 * 1 := by ring
      _ = PowerSeries.C (a - b) * PowerSeries.X * ((1 - PowerSeries.C a * PowerSeries.X) * geom a) *
            ((1 - PowerSeries.C b * PowerSeries.X) * geom b) := by rw [ha, hb]
      _ = _ := by ring
  have h2 := congrArg (fun p => geom a * geom b * p) h1
  have hcancel : ∀ p : PowerSeries ℝ,
      geom a * geom b *
        ((1 - PowerSeries.C a * PowerSeries.X) * (1 - PowerSeries.C b * PowerSeries.X) * p) = p := by
    intro p
    calc _ = (geom a * (1 - PowerSeries.C a * PowerSeries.X)) *
              (geom b * (1 - PowerSeries.C b * PowerSeries.X)) * p := by ring
      _ = 1 * 1 * p := by rw [geom_mul_one_sub_X, geom_mul_one_sub_X]
      _ = p := by ring
  rw [hcancel, hcancel] at h2
  exact h2

lemma mul_geom_sub_mul_geom (c a b : ℝ) :
    PowerSeries.C a * geom (c * a) - PowerSeries.C b * geom (c * b) =
      PowerSeries.C (a - b) * geom (c * a) * geom (c * b) := by
  have ha := one_sub_X_mul_geom (c * a)
  have hb := one_sub_X_mul_geom (c * b)
  have h1 : (1 - PowerSeries.C (c * a) * PowerSeries.X) * (1 - PowerSeries.C (c * b) * PowerSeries.X) *
      (PowerSeries.C a * geom (c * a) - PowerSeries.C b * geom (c * b)) =
      (1 - PowerSeries.C (c * a) * PowerSeries.X) * (1 - PowerSeries.C (c * b) * PowerSeries.X) *
        (PowerSeries.C (a - b) * geom (c * a) * geom (c * b)) := by
    calc _ = PowerSeries.C a * (1 - PowerSeries.C (c * b) * PowerSeries.X) *
                ((1 - PowerSeries.C (c * a) * PowerSeries.X) * geom (c * a)) -
              PowerSeries.C b * (1 - PowerSeries.C (c * a) * PowerSeries.X) *
                ((1 - PowerSeries.C (c * b) * PowerSeries.X) * geom (c * b)) := by ring
      _ = PowerSeries.C a * (1 - PowerSeries.C (c * b) * PowerSeries.X) * 1 -
          PowerSeries.C b * (1 - PowerSeries.C (c * a) * PowerSeries.X) * 1 := by rw [ha, hb]
      _ = PowerSeries.C (a - b) := by rw [map_sub, map_mul, map_mul]; ring
      _ = PowerSeries.C (a - b) * 1 * 1 := by ring
      _ = PowerSeries.C (a - b) * ((1 - PowerSeries.C (c * a) * PowerSeries.X) * geom (c * a)) *
            ((1 - PowerSeries.C (c * b) * PowerSeries.X) * geom (c * b)) := by rw [ha, hb]
      _ = _ := by ring
  have h2 := congrArg (fun p => geom (c * a) * geom (c * b) * p) h1
  have hcancel : ∀ p : PowerSeries ℝ,
      geom (c * a) * geom (c * b) *
        ((1 - PowerSeries.C (c * a) * PowerSeries.X) * (1 - PowerSeries.C (c * b) * PowerSeries.X) * p) = p := by
    intro p
    calc _ = (geom (c * a) * (1 - PowerSeries.C (c * a) * PowerSeries.X)) *
              (geom (c * b) * (1 - PowerSeries.C (c * b) * PowerSeries.X)) * p := by ring
      _ = 1 * 1 * p := by rw [geom_mul_one_sub_X, geom_mul_one_sub_X]
      _ = p := by ring
  rw [hcancel, hcancel] at h2
  exact h2

lemma derivative_geom (c : ℝ) :
    PowerSeries.derivative (geom c) = PowerSeries.C c * (geom c * geom c) := by
  ext k
  rw [PowerSeries.coeff_derivative, coeff_geom, PowerSeries.coeff_C_mul, PowerSeries.coeff_mul]
  have hsum : ∑ p ∈ Finset.HasAntidiagonal.antidiagonal k,
      PowerSeries.coeff p.1 (geom c) * PowerSeries.coeff p.2 (geom c) =
      ((k : ℝ) + 1) * c ^ k := by
    have hterm : ∀ p ∈ Finset.HasAntidiagonal.antidiagonal k,
        PowerSeries.coeff p.1 (geom c) * PowerSeries.coeff p.2 (geom c) = c ^ k := by
      intro p hp
      rw [coeff_geom, coeff_geom, ← pow_add, Finset.HasAntidiagonal.mem_antidiagonal.mp hp]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
    have hcard : (Finset.HasAntidiagonal.antidiagonal k).card = k + 1 := Finset.Nat.card_antidiagonal k
    rw [hcard]
    push_cast; ring
  rw [hsum, pow_succ']
  ring

lemma derivative_prod_geom {ι : Type*} (s : Finset ι) (a : ι → ℝ) :
    PowerSeries.derivative (∏ i ∈ s, geom (a i)) =
      (∏ i ∈ s, geom (a i)) * ∑ i ∈ s, PowerSeries.C (a i) * geom (a i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    rw [Finset.prod_insert hx, Finset.sum_insert hx, Derivation.leibniz, derivative_geom, ih]
    simp only [smul_eq_mul]
    ring

def powSumR {n : ℕ} (z : Fin n → ℝ) (k : ℕ) : ℝ := ∑ i : Fin n, z i ^ k

def F_ps {n : ℕ} (z w : Fin n → ℝ) : PowerSeries ℝ :=
  ∏ i : Fin n, ∏ j : Fin n, geom (z i * w j)

def H_ps {n : ℕ} (z : Fin n → ℝ) : PowerSeries ℝ :=
  ∏ i : Fin n, geom (z i)

lemma coeff_F_ps_zero {n : ℕ} (z w : Fin n → ℝ) :
    PowerSeries.coeff 0 (F_ps z w) = 1 := by
  unfold F_ps
  rw [PowerSeries.coeff_zero_eq_constantCoeff, map_prod]
  refine Finset.prod_eq_one fun i _ => ?_
  rw [map_prod]
  refine Finset.prod_eq_one fun j _ => ?_
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_geom, pow_zero]

lemma coeff_H_ps_zero {n : ℕ} (z : Fin n → ℝ) :
    PowerSeries.coeff 0 (H_ps z) = 1 := by
  unfold H_ps
  rw [PowerSeries.coeff_zero_eq_constantCoeff, map_prod]
  refine Finset.prod_eq_one fun i _ => ?_
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_geom, pow_zero]

lemma coeff_F_ps_recurrence {n : ℕ} (z w : Fin n → ℝ) (m : ℕ) :
    ((m : ℝ) + 1) * PowerSeries.coeff (m + 1) (F_ps z w) =
      ∑ k ∈ Finset.range (m + 1),
        powSumR z (k + 1) * powSumR w (k + 1) * PowerSeries.coeff (m - k) (F_ps z w) := by
  have hF_eq : F_ps z w = ∏ p : Fin n × Fin n, geom (z p.1 * w p.2) := by
    unfold F_ps; rw [Fintype.prod_prod_type]
  have hder := derivative_prod_geom (Finset.univ : Finset (Fin n × Fin n)) (fun p => z p.1 * w p.2)
  rw [← hF_eq] at hder
  have hcoeff := congrArg (PowerSeries.coeff m) hder
  rw [PowerSeries.coeff_derivative, PowerSeries.coeff_mul, mul_comm] at hcoeff
  rw [hcoeff]
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  have hrev := Finset.sum_range_reflect
    (fun k => PowerSeries.coeff k (F_ps z w) *
      PowerSeries.coeff (m - k) (∑ p : Fin n × Fin n, PowerSeries.C (z p.1 * w p.2) * geom (z p.1 * w p.2)))
    (m + 1)
  rw [← hrev]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hsub1 : m + 1 - 1 - k = m - k := by omega
  have hsub2 : m - (m - k) = k := by omega
  rw [hsub1, hsub2, mul_comm]
  congr 1
  rw [map_sum]
  simp only [PowerSeries.coeff_C_mul, coeff_geom, mul_pow]
  rw [Fintype.sum_prod_type]
  unfold powSumR
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  dsimp only
  rw [pow_succ', pow_succ']
  ring

lemma coeff_H_ps_recurrence {n : ℕ} (z : Fin n → ℝ) (m : ℕ) :
    ((m : ℝ) + 1) * PowerSeries.coeff (m + 1) (H_ps z) =
      ∑ k ∈ Finset.range (m + 1),
        powSumR z (k + 1) * PowerSeries.coeff (m - k) (H_ps z) := by
  have hder := derivative_prod_geom (Finset.univ : Finset (Fin n)) z
  change PowerSeries.derivative (H_ps z) = H_ps z * ∑ i : Fin n, PowerSeries.C (z i) * geom (z i) at hder
  have hcoeff := congrArg (PowerSeries.coeff m) hder
  rw [PowerSeries.coeff_derivative, PowerSeries.coeff_mul, mul_comm] at hcoeff
  rw [hcoeff]
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  have hrev := Finset.sum_range_reflect
    (fun k => PowerSeries.coeff k (H_ps z) *
      PowerSeries.coeff (m - k) (∑ i : Fin n, PowerSeries.C (z i) * geom (z i)))
    (m + 1)
  rw [← hrev]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hsub1 : m + 1 - 1 - k = m - k := by omega
  have hsub2 : m - (m - k) = k := by omega
  rw [hsub1, hsub2, mul_comm]
  congr 1
  rw [map_sum]
  simp only [PowerSeries.coeff_C_mul, coeff_geom, ← pow_succ']
  rfl

lemma descFactorial_mul_factorial_eq (m k : ℕ) (hk : k ≤ m) :
    m.descFactorial k * (m - k).factorial = m.factorial := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hkm : k ≤ m := by omega
    rw [Nat.descFactorial_succ]
    have hstep : (m - k) * (m - (k + 1)).factorial = (m - k).factorial := by
      have hpos : m - k = (m - (k + 1)) + 1 := by omega
      rw [hpos, Nat.factorial_succ]
    calc (m - k) * m.descFactorial k * (m - (k + 1)).factorial
        = m.descFactorial k * ((m - k) * (m - (k + 1)).factorial) := by ring
      _ = m.descFactorial k * (m - k).factorial := by rw [hstep]
      _ = m.factorial := ih hkm

lemma orbitProd_mul {m : ℕ} (f g : ℕ → ℝ) (σ : G m) :
    orbitProd (fun k => f k * g k) σ = orbitProd f σ * orbitProd g σ := by
  unfold orbitProd
  rw [Finset.prod_mul_distrib]

lemma orbitProd_sum_eq_of_recurrence (g : ℕ → ℝ) (F : ℕ → ℝ)
    (h0 : F 0 = 1)
    (hrec : ∀ m : ℕ, ((m : ℝ) + 1) * F (m + 1) =
      ∑ k ∈ Finset.range (m + 1), g (k + 1) * F (m - k)) :
    ∀ m : ℕ, F m = (1 / (m.factorial : ℝ)) * ∑ σ : G m, orbitProd g σ := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    cases m with
    | zero =>
      rw [h0]
      have hcard : (Finset.univ : Finset (G 0)) = {1} := by
        ext σ; simp [Subsingleton.elim σ 1]
      rw [hcard, Finset.sum_singleton]
      have horb : orbits (1 : G 0) = ∅ := by
        ext S; simp [orbits]
      simp [orbitProd, horb]
    | succ m =>
      have hpos : ((m : ℝ) + 1) ≠ 0 := by positivity
      apply mul_left_cancel₀ hpos
      rw [hrec m]
      have hfac : (((m + 1).factorial : ℝ)) = ((m : ℝ) + 1) * (m.factorial : ℝ) := by
        rw [Nat.factorial_succ]; push_cast; ring
      have hmf : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
      rw [hfac, show ((m : ℝ) + 1) * (1 / (((m : ℝ) + 1) * (m.factorial : ℝ)) *
          ∑ σ : G (m + 1), orbitProd g σ) =
          (1 / (m.factorial : ℝ)) * ∑ σ : G (m + 1), orbitProd g σ by field_simp]
      rw [orbitProd_recurrence g m, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hlt : m - k < m + 1 := by omega
      rw [ih (m - k) hlt]
      have hdesc : (m.descFactorial k : ℝ) * ((m - k).factorial : ℝ) = (m.factorial : ℝ) := by
        exact_mod_cast descFactorial_mul_factorial_eq m k hkm
      have hmkf : ((m - k).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hdiv : (m.descFactorial k : ℝ) / (m.factorial : ℝ) = 1 / ((m - k).factorial : ℝ) := by
        field_simp; linarith
      calc g (k + 1) * (1 / ((m - k).factorial : ℝ) * ∑ τ : G (m - k), orbitProd g τ)
          = (1 / ((m - k).factorial : ℝ)) * g (k + 1) * ∑ τ : G (m - k), orbitProd g τ := by ring
        _ = ((m.descFactorial k : ℝ) / (m.factorial : ℝ)) * g (k + 1) *
              ∑ τ : G (m - k), orbitProd g τ := by rw [← hdiv]
        _ = 1 / (m.factorial : ℝ) *
              ((m.descFactorial k : ℝ) * g (k + 1) * ∑ τ : G (m - k), orbitProd g τ) := by ring

lemma coeff_F_ps_eq_orbitProd {n : ℕ} (z w : Fin n → ℝ) (m : ℕ) :
    PowerSeries.coeff m (F_ps z w) =
      (1 / (m.factorial : ℝ)) * ∑ σ : G m, orbitProd (powSumR z) σ * orbitProd (powSumR w) σ := by
  have h := orbitProd_sum_eq_of_recurrence
    (fun k => powSumR z k * powSumR w k) (fun k => PowerSeries.coeff k (F_ps z w))
    (coeff_F_ps_zero z w) (coeff_F_ps_recurrence z w) m
  simp_rw [orbitProd_mul] at h
  exact h

lemma coeff_H_ps_eq_orbitProd {n : ℕ} (z : Fin n → ℝ) (m : ℕ) :
    PowerSeries.coeff m (H_ps z) =
      (1 / (m.factorial : ℝ)) * ∑ σ : G m, orbitProd (powSumR z) σ :=
  orbitProd_sum_eq_of_recurrence (powSumR z) (fun k => PowerSeries.coeff k (H_ps z))
    (coeff_H_ps_zero z) (coeff_H_ps_recurrence z) m

/-! ### Part 2: Cauchy determinant identity in `PowerSeries ℝ` -/

lemma sum_eq_add_two {ι α : Type*} [Fintype ι] [AddCommMonoid α]
    {a b : ι} (hab : a ≠ b) (f : ι → α)
    (hf : ∀ k, k ≠ a → k ≠ b → f k = 0) :
    ∑ k : ι, f k = f a + f b := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a)]
  have hb : b ∈ (Finset.univ : Finset ι).erase a := Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩
  rw [← Finset.add_sum_erase _ _ hb]
  have hrest : ∑ k ∈ ((Finset.univ : Finset ι).erase a).erase b, f k = 0 := by
    refine Finset.sum_eq_zero fun k hk => ?_
    obtain ⟨hkb, hka⟩ := Finset.mem_erase.mp hk
    exact hf k (Finset.mem_erase.mp hka).1 hkb
  rw [hrest, add_zero]

def revPerm (n : ℕ) : Equiv.Perm (Fin n) :=
  ⟨Fin.rev, Fin.rev, Fin.rev_rev, Fin.rev_rev⟩

def vandermondeRev {n : ℕ} (z : Fin n → ℝ) : ℝ :=
  Matrix.det (Matrix.of fun i j : Fin n => z i ^ (n - 1 - j.1))

lemma vandermondeRev_eq_sign_mul {n : ℕ} (z : Fin n → ℝ) :
    vandermondeRev z = ((Equiv.Perm.sign (revPerm n) : ℤ) : ℝ) * (Matrix.vandermonde z).det := by
  have hm : Matrix.of (fun i j : Fin n => z i ^ (n - 1 - j.1)) =
      (Matrix.vandermonde z).submatrix id (revPerm n) := by
    refine Matrix.ext fun i j => ?_
    simp only [Matrix.of_apply, Matrix.submatrix_apply, id_eq, Matrix.vandermonde, revPerm,
      Equiv.coe_fn_mk, Fin.val_rev]
    congr 1; omega
  rw [vandermondeRev, hm, Matrix.det_permute']

lemma int_units_sq_real (u : ℤˣ) : ((u : ℤ) : ℝ) * ((u : ℤ) : ℝ) = 1 := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> norm_num

lemma vandermondeRev_mul_eq {n : ℕ} (z w : Fin n → ℝ) :
    vandermondeRev z * vandermondeRev w =
      (Matrix.vandermonde z).det * (Matrix.vandermonde w).det := by
  rw [vandermondeRev_eq_sign_mul z, vandermondeRev_eq_sign_mul w]
  have hs := int_units_sq_real (Equiv.Perm.sign (revPerm n))
  calc (((Equiv.Perm.sign (revPerm n) : ℤ) : ℝ) * (Matrix.vandermonde z).det) *
        (((Equiv.Perm.sign (revPerm n) : ℤ) : ℝ) * (Matrix.vandermonde w).det)
      = (((Equiv.Perm.sign (revPerm n) : ℤ) : ℝ) * ((Equiv.Perm.sign (revPerm n) : ℤ) : ℝ)) *
          ((Matrix.vandermonde z).det * (Matrix.vandermonde w).det) := by ring
    _ = 1 * ((Matrix.vandermonde z).det * (Matrix.vandermonde w).det) := by rw [hs]
    _ = _ := one_mul _

def cauchyMat {n : ℕ} (z w : Fin n → ℝ) : Matrix (Fin n) (Fin n) (PowerSeries ℝ) :=
  Matrix.of fun i j => geom (z i * w j)

lemma det_vandermonde_succ {n : ℕ} (z : Fin (n + 1) → ℝ) :
    (Matrix.vandermonde z).det =
      (∏ j : Fin n, (z j.succ - z 0)) * (Matrix.vandermonde (z ∘ Fin.succ)).det := by
  rw [Matrix.det_vandermonde, Matrix.det_vandermonde, Fin.prod_univ_succ]
  congr 1
  · refine Finset.prod_bij (fun j _ => j.pred (by intro h; simp [h] at *))
      (fun j _ => Finset.mem_univ _) ?_ ?_ ?_
    · intro j₁ hj₁ j₂ hj₂ h
      have h1 : j₁ ≠ 0 := ne_of_gt (Finset.mem_Ioi.mp hj₁)
      have h2 : j₂ ≠ 0 := ne_of_gt (Finset.mem_Ioi.mp hj₂)
      have := congrArg Fin.succ h
      simpa [Fin.succ_pred] using this
    · intro j _
      exact ⟨j.succ, Finset.mem_Ioi.mpr (Fin.succ_pos j), Fin.pred_succ j⟩
    · intro j hj
      have hne : j ≠ 0 := ne_of_gt (Finset.mem_Ioi.mp hj)
      simp [Fin.succ_pred j hne]
  · refine Finset.prod_congr rfl fun i _ => ?_
    refine Finset.prod_bij (fun j hj => j.pred (by
        have hlt : i.succ < j := Finset.mem_Ioi.mp hj
        exact ne_of_gt ((Fin.succ_pos i).trans hlt)))
      (fun j hj => by
        rw [Finset.mem_Ioi]
        have hlt : i.succ < j := Finset.mem_Ioi.mp hj
        rw [Fin.lt_def, Fin.val_pred]
        have hlt' : i.1 + 1 < j.1 := hlt
        omega) ?_ ?_ ?_
    · intro j₁ hj₁ j₂ hj₂ h
      have h1 : j₁ ≠ 0 := ne_of_gt ((Fin.succ_pos i).trans (Finset.mem_Ioi.mp hj₁))
      have h2 : j₂ ≠ 0 := ne_of_gt ((Fin.succ_pos i).trans (Finset.mem_Ioi.mp hj₂))
      have := congrArg Fin.succ h
      simpa [Fin.succ_pred] using this
    · intro j hj
      exact ⟨j.succ, Finset.mem_Ioi.mpr (Fin.succ_lt_succ_iff.mpr (Finset.mem_Ioi.mp hj)),
        Fin.pred_succ j⟩
    · intro j hj
      have hne : j ≠ 0 := ne_of_gt ((Fin.succ_pos i).trans (Finset.mem_Ioi.mp hj))
      simp [Function.comp, Fin.succ_pred j hne]

lemma tri_add (n : ℕ) : n + n * (n - 1) / 2 = (n + 1) * n / 2 := by
  have h1 : 2 ∣ n * (n - 1) := (Nat.even_mul_pred_self n).two_dvd
  have h2 : 2 ∣ (n + 1) * n := by
    have := (Nat.even_mul_pred_self (n + 1)).two_dvd
    simpa using this
  have hmul : 2 * (n + n * (n - 1) / 2) = 2 * ((n + 1) * n / 2) := by
    rw [mul_add, Nat.mul_div_cancel' h1, Nat.mul_div_cancel' h2]
    cases n with
    | zero => simp
    | succ k => simp only [Nat.add_sub_cancel]; ring
  omega

lemma det_cauchyMat {n : ℕ} (z w : Fin n → ℝ) :
    (cauchyMat z w).det =
      PowerSeries.X ^ (n * (n - 1) / 2) *
        PowerSeries.C ((Matrix.vandermonde z).det * (Matrix.vandermonde w).det) *
        F_ps z w := by
  induction n with
  | zero =>
    simp [cauchyMat, F_ps, Matrix.det_isEmpty]
  | succ n ih =>
    let z' : Fin n → ℝ := z ∘ Fin.succ
    let w' : Fin n → ℝ := w ∘ Fin.succ
    let L : Matrix (Fin (n + 1)) (Fin (n + 1)) (PowerSeries ℝ) :=
      Matrix.of fun i j => if i = j then 1 else if j = 0 then -1 else 0
    have hL_lower : L.IsLowerTriangular := by
      intro i j hij
      have hne : i ≠ j := ne_of_lt hij
      have hj0 : j ≠ 0 := ne_of_gt ((Fin.zero_le i).trans_lt hij)
      simp [L, hne, hj0]
    have hL_det : L.det = 1 := by
      rw [Matrix.det_of_isLowerTriangular L hL_lower]
      refine Finset.prod_eq_one fun i _ => ?_
      simp [L]
    let dRow1 : Fin (n + 1) → PowerSeries ℝ :=
      Fin.cons 1 (fun i => PowerSeries.C (z i.succ - z 0) * PowerSeries.X)
    let dCol1 : Fin (n + 1) → PowerSeries ℝ :=
      fun j => geom (z 0 * w j)
    let B : Matrix (Fin (n + 1)) (Fin (n + 1)) (PowerSeries ℝ) :=
      Matrix.of fun i j =>
        Fin.cases 1 (fun i' => PowerSeries.C (w j) * geom (z i'.succ * w j)) i
    have hfac1 : L * cauchyMat z w = Matrix.diagonal dRow1 * B * Matrix.diagonal dCol1 := by
      refine Matrix.ext fun i j => ?_
      rw [Matrix.mul_apply, Matrix.mul_apply]
      simp only [Matrix.diagonal_apply, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
        ↓reduceIte, Matrix.mul_apply, ite_mul, zero_mul, Finset.sum_ite_eq]
      refine Fin.cases ?_ (fun i' => ?_) i
      · have hsum : ∑ k : Fin (n + 1), L 0 k * cauchyMat z w k j = cauchyMat z w 0 j := by
          rw [Finset.sum_eq_single 0]
          · simp [L]
          · intro k _ hk0
            have h0k : (0 : Fin (n + 1)) ≠ k := hk0.symm
            simp [L, h0k, hk0]
          · intro h; exact absurd (Finset.mem_univ 0) h
        rw [hsum]
        simp [dRow1, dCol1, B, cauchyMat]
      · have hi0 : i'.succ ≠ 0 := Fin.succ_ne_zero i'
        have hsum : ∑ k : Fin (n + 1), L i'.succ k * cauchyMat z w k j =
            cauchyMat z w i'.succ j - cauchyMat z w 0 j := by
          rw [sum_eq_add_two hi0]
          · simp [L, hi0]; ring
          · intro k hki hk0; simp [L, hki.symm, hk0]
        rw [hsum]
        simp only [cauchyMat, Matrix.of_apply, dRow1, Fin.cons_succ, B, Fin.cases_succ, dCol1]
        rw [geom_sub_geom]
        have hsub : z i'.succ * w j - z 0 * w j = (z i'.succ - z 0) * w j := by ring
        rw [hsub, map_mul]
        ring
    let BL := B * L.transpose
    have hBL_row0 : ∀ j : Fin (n + 1), BL 0 j = if j = 0 then 1 else 0 := by
      intro j
      dsimp [BL]
      rw [Matrix.mul_apply]
      refine Fin.cases ?_ (fun j' => ?_) j
      · rw [Finset.sum_eq_single 0]
        · simp [B, L]
        · intro k _ hk0; simp [L, hk0, hk0.symm]
        · intro h; exact absurd (Finset.mem_univ 0) h
      · have hj0 : j'.succ ≠ 0 := Fin.succ_ne_zero j'
        rw [sum_eq_add_two hj0]
        · simp [B, L, Matrix.transpose_apply, hj0]
        · intro k hkj hk0; simp [L, Matrix.transpose_apply, hkj.symm, hk0]
    have hBL_sub : BL.submatrix Fin.succ Fin.succ =
        Matrix.diagonal (fun i : Fin n => geom (z i.succ * w 0)) *
          cauchyMat z' w' *
          Matrix.diagonal (fun j : Fin n => PowerSeries.C (w j.succ - w 0)) := by
      refine Matrix.ext fun i j => ?_
      simp only [Matrix.submatrix_apply, BL, Matrix.mul_apply, Matrix.diagonal_apply,
        mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
        ite_mul, zero_mul, Finset.sum_ite_eq]
      have hj0 : j.succ ≠ 0 := Fin.succ_ne_zero j
      rw [sum_eq_add_two hj0]
      · simp only [B, Matrix.of_apply, Fin.cases_succ, L, Matrix.transpose_apply, ↓reduceIte,
          hj0, mul_one, mul_neg, cauchyMat, z', w', Function.comp_apply]
        rw [← sub_eq_add_neg, mul_geom_sub_mul_geom]
        ring
      · intro k hkj hk0; simp [L, Matrix.transpose_apply, hkj.symm, hk0]
    have hBL_det : BL.det = (BL.submatrix Fin.succ Fin.succ).det := by
      rw [Matrix.det_succ_row_zero, Finset.sum_eq_single 0]
      · simp [hBL_row0]
      · intro j _ hj0
        simp [hBL_row0, hj0]
      · intro h; exact absurd (Finset.mem_univ 0) h
    have hB_det : B.det =
        (∏ i : Fin n, geom (z i.succ * w 0)) *
          (cauchyMat z' w').det *
          (∏ j : Fin n, PowerSeries.C (w j.succ - w 0)) := by
      have h1 : B.det = BL.det := by
        dsimp [BL]
        rw [Matrix.det_mul, Matrix.det_transpose, hL_det, mul_one]
      rw [h1, hBL_det, hBL_sub, Matrix.det_mul, Matrix.det_mul,
        Matrix.det_diagonal, Matrix.det_diagonal]
    have hcauchy_det : (cauchyMat z w).det =
        (∏ i : Fin (n + 1), dRow1 i) * B.det * (∏ j : Fin (n + 1), dCol1 j) := by
      have h1 := congrArg Matrix.det hfac1
      rw [Matrix.det_mul, hL_det, one_mul, Matrix.det_mul, Matrix.det_mul,
        Matrix.det_diagonal, Matrix.det_diagonal] at h1
      exact h1
    rw [hcauchy_det, hB_det, ih z' w']
    have hdRow1 : ∏ i : Fin (n + 1), dRow1 i =
        PowerSeries.X ^ n * PowerSeries.C (∏ i : Fin n, (z i.succ - z 0)) := by
      rw [Fin.prod_univ_succ]
      simp only [dRow1, Fin.cons_zero, Fin.cons_succ, one_mul, Finset.prod_mul_distrib,
        Finset.prod_const, Finset.card_univ, Fintype.card_fin, map_prod]
      ring
    have hF_split : F_ps z w =
        (∏ j : Fin (n + 1), geom (z 0 * w j)) *
          (∏ i : Fin n, geom (z i.succ * w 0)) *
          F_ps z' w' := by
      unfold F_ps
      rw [Fin.prod_univ_succ]
      have hinner : ∏ i : Fin n, ∏ j : Fin (n + 1), geom (z i.succ * w j) =
          (∏ i : Fin n, geom (z i.succ * w 0)) *
            ∏ i : Fin n, ∏ j : Fin n, geom (z i.succ * w j.succ) := by
        simp_rw [Fin.prod_univ_succ, Finset.prod_mul_distrib]
      rw [hinner]
      dsimp [z', w']
      ring
    rw [hdRow1, hF_split, det_vandermonde_succ z, det_vandermonde_succ w]
    have hX : (PowerSeries.X : PowerSeries ℝ) ^ n * (PowerSeries.X : PowerSeries ℝ) ^ (n * (n - 1) / 2) =
        (PowerSeries.X : PowerSeries ℝ) ^ ((n + 1) * n / 2) := by
      rw [← pow_add, tri_add]
    have hCprod : ∏ j : Fin n, PowerSeries.C (w j.succ - w 0) =
        PowerSeries.C (∏ j : Fin n, (w j.succ - w 0)) := (map_prod PowerSeries.C _ _).symm
    rw [hCprod]
    simp only [Nat.add_sub_cancel, dCol1]
    calc PowerSeries.X ^ n * PowerSeries.C (∏ i : Fin n, (z i.succ - z 0)) *
          ((∏ i : Fin n, geom (z i.succ * w 0)) *
            (PowerSeries.X ^ (n * (n - 1) / 2) *
              PowerSeries.C ((Matrix.vandermonde z').det * (Matrix.vandermonde w').det) *
              F_ps z' w') *
            PowerSeries.C (∏ j : Fin n, (w j.succ - w 0))) *
          ∏ j : Fin (n + 1), geom (z 0 * w j)
        = (PowerSeries.X ^ n * PowerSeries.X ^ (n * (n - 1) / 2)) *
          (PowerSeries.C (∏ i : Fin n, (z i.succ - z 0)) *
            PowerSeries.C (∏ j : Fin n, (w j.succ - w 0)) *
            PowerSeries.C ((Matrix.vandermonde z').det * (Matrix.vandermonde w').det)) *
          ((∏ j : Fin (n + 1), geom (z 0 * w j)) *
            (∏ i : Fin n, geom (z i.succ * w 0)) * F_ps z' w') := by ring
      _ = PowerSeries.X ^ ((n + 1) * n / 2) *
          PowerSeries.C (((∏ j : Fin n, (z j.succ - z 0)) * (Matrix.vandermonde z').det) *
            ((∏ j : Fin n, (w j.succ - w 0)) * (Matrix.vandermonde w').det)) *
          ((∏ j : Fin (n + 1), geom (z 0 * w j)) *
            (∏ i : Fin n, geom (z i.succ * w 0)) * F_ps z' w') := by
          rw [hX, ← map_mul, ← map_mul]
          congr 2; congr 1; ring

/-! ### Part 3: Extracting coefficients from Cauchy's determinant identity -/

def altDetR {n : ℕ} (e : Fin n → ℕ) (z : Fin n → ℝ) : ℝ :=
  Matrix.det (Matrix.of fun i j : Fin n => z i ^ (e j))

lemma altDetR_comp {n : ℕ} (e : Fin n → ℕ) (τ : Equiv.Perm (Fin n)) (z : Fin n → ℝ) :
    altDetR (e ∘ τ) z = ((Equiv.Perm.sign τ : ℤ) : ℝ) * altDetR e z := by
  have hm : Matrix.of (fun i j : Fin n => z i ^ (e (τ j))) =
      (Matrix.of fun i j : Fin n => z i ^ (e j)).submatrix id τ := by
    refine Matrix.ext fun i j => by simp
  unfold altDetR
  change (Matrix.of fun i j : Fin n => z i ^ (e (τ j))).det = _
  rw [hm, Matrix.det_permute']

lemma altDetR_eq_zero_of_not_injective {n : ℕ} (e : Fin n → ℕ) (h : ¬ Function.Injective e)
    (z : Fin n → ℝ) : altDetR e z = 0 := by
  unfold Function.Injective at h
  push Not at h
  obtain ⟨i, j, hij, hne⟩ := h
  exact Matrix.det_zero_of_column_eq hne fun k => by simp [hij]

def Shape (n m : ℕ) := { a : Fin n → ℕ // Antitone a ∧ ∑ i, a i = m }

instance (n m : ℕ) : Fintype (Shape n m) :=
  Fintype.ofInjective
    (fun a : Shape n m => fun i : Fin n => (⟨a.1 i, by
      have hle : a.1 i ≤ ∑ j : Fin n, a.1 j :=
        Finset.single_le_sum (fun j _ => Nat.zero_le (a.1 j)) (Finset.mem_univ i)
      have hsum := a.2.2
      omega⟩ : Fin (m + 1)))
    (fun a b h => by
      apply Subtype.ext; funext i
      exact congrArg Fin.val (congrFun h i))

def mExp {n m : ℕ} (a : Shape n m) : Fin n → ℕ :=
  fun i => a.1 i + (n - 1 - i.1)

lemma sum_rev_fin (n : ℕ) : ∑ i : Fin n, (n - 1 - i.1) = n * (n - 1) / 2 := by
  have hrev := Equiv.sum_comp (revPerm n) (fun i : Fin n => i.1)
  have h1 : ∑ i : Fin n, (revPerm n i).1 = ∑ i : Fin n, (n - 1 - i.1) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [revPerm, Equiv.coe_fn_mk, Fin.val_rev]
    omega
  rw [← h1, hrev]
  have h2 : ∑ i : Fin n, i.1 = ∑ k ∈ Finset.range n, k := Fin.sum_univ_eq_sum_range id n
  rw [h2, Finset.sum_range_id]

lemma mExp_strictAnti {n m : ℕ} (a : Shape n m) : StrictAnti (mExp a) := by
  intro i j hij
  dsimp [mExp]
  have hant : a.1 j ≤ a.1 i := a.2.1 hij.le
  have hlt : j.1 < n := j.2
  have hij' : i.1 < j.1 := hij
  omega

lemma mExp_injective {n m : ℕ} (a : Shape n m) : Function.Injective (mExp a) :=
  (mExp_strictAnti a).injective

lemma sum_mExp {n m : ℕ} (a : Shape n m) : ∑ i : Fin n, mExp a i = m + n * (n - 1) / 2 := by
  unfold mExp
  rw [Finset.sum_add_distrib, a.2.2, sum_rev_fin]

lemma mExp_eq_iff {n m : ℕ} {a b : Shape n m} : mExp a = mExp b ↔ a = b := by
  constructor
  · intro h
    apply Subtype.ext
    funext i
    have hi := congrFun h i
    dsimp [mExp] at hi
    omega
  · intro h; rw [h]

lemma strictAnti_mExp_decomp {n m : ℕ} (v : Fin n → ℕ) (hv : StrictAnti v)
    (hsum : ∑ i, v i = m + n * (n - 1) / 2) :
    ∃ a : Shape n m, mExp a = v := by
  have hge : ∀ i : Fin n, n - 1 - i.1 ≤ v i := by
    intro i
    suffices ∀ d : ℕ, ∀ j : Fin n, n - 1 - j.1 = d → d ≤ v j from this (n - 1 - i.1) i rfl
    intro d
    induction d with
    | zero => intro j _; omega
    | succ d ih =>
      intro j hj
      have hj1 : j.1 + 1 < n := by omega
      let j' : Fin n := ⟨j.1 + 1, hj1⟩
      have hlt : v j' < v j := hv (show j < j' from by exact Nat.lt_succ_self j.1)
      have hge' := ih j' (by dsimp [j']; omega)
      omega
  let a0 : Fin n → ℕ := fun i => v i - (n - 1 - i.1)
  have ha0_ant : Antitone a0 := by
    intro i j hij
    dsimp [a0]
    by_cases heq : i = j
    · subst heq; exact le_rfl
    · have hgap : ∀ d : ℕ, ∀ p q : Fin n, q.1 = p.1 + d → v q + d ≤ v p := by
        intro d
        induction d with
        | zero =>
          intro p q h
          have : p = q := Fin.ext (by omega)
          subst this; omega
        | succ d ih =>
          intro p q h
          have hpd : p.1 + d < n := by omega
          let k : Fin n := ⟨p.1 + d, hpd⟩
          have h1 := ih p k rfl
          have hkj : k < q := Fin.lt_def.mpr (by dsimp [k]; omega)
          have h2 : v q < v k := hv hkj
          omega
      have hij' : i.1 ≤ j.1 := hij
      have hg := hgap (j.1 - i.1) i j (by omega)
      have hgei := hge i
      have hgej := hge j
      have hjlt : j.1 < n := j.2
      omega
  have ha0_sum : ∑ i, a0 i = m := by
    have hadd : ∑ i : Fin n, (a0 i + (n - 1 - i.1)) = ∑ i : Fin n, v i := by
      refine Finset.sum_congr rfl fun i _ => ?_
      have := hge i; dsimp [a0]; omega
    rw [Finset.sum_add_distrib, sum_rev_fin, hsum] at hadd
    omega
  refine ⟨⟨a0, ha0_ant, ha0_sum⟩, ?_⟩
  funext i
  have := hge i
  dsimp [mExp, a0]
  omega

lemma strictAnti_comp_perm_unique {n : ℕ} {u v : Fin n → ℕ}
    (hu : StrictAnti u) (hv : StrictAnti v) {σ τ : Equiv.Perm (Fin n)}
    (h : u ∘ σ = v ∘ τ) : u = v ∧ σ = τ := by
  have hrange : ∀ x : ℕ, (∃ i, u i = x) ↔ (∃ j, v j = x) := by
    intro x
    constructor
    · rintro ⟨i, rfl⟩
      refine ⟨τ (σ⁻¹ i), ?_⟩
      have := congrFun h (σ⁻¹ i)
      simpa using this.symm
    · rintro ⟨j, rfl⟩
      refine ⟨σ (τ⁻¹ j), ?_⟩
      have := congrFun h (τ⁻¹ j)
      simpa using this
  have huv : u = v := by
    have hrev_mono : StrictMono (u ∘ Fin.rev) := fun i j hij => hu (Fin.rev_lt_rev.mpr hij)
    have hrev_mono' : StrictMono (v ∘ Fin.rev) := fun i j hij => hv (Fin.rev_lt_rev.mpr hij)
    have himg : (Finset.univ.image (u ∘ Fin.rev) : Finset ℕ) = Finset.univ.image (v ∘ Fin.rev) := by
      ext x
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Function.comp_apply]
      constructor
      · rintro ⟨i, rfl⟩
        have ⟨j, hj⟩ := (hrange (u i.rev)).mp ⟨i.rev, rfl⟩
        exact ⟨j.rev, by simpa using hj⟩
      · rintro ⟨j, rfl⟩
        have ⟨i, hi⟩ := (hrange (v j.rev)).mpr ⟨j.rev, rfl⟩
        exact ⟨i.rev, by simpa using hi⟩
    let S := Finset.univ.image (u ∘ Fin.rev)
    have hcard : S.card = n := by
      rw [Finset.card_image_of_injective _ hrev_mono.injective, Finset.card_univ, Fintype.card_fin]
    have h1 : (u ∘ Fin.rev) = ⇑(S.orderEmbOfFin hcard) :=
      Finset.orderEmbOfFin_unique hcard (fun i => Finset.mem_image_of_mem _ (Finset.mem_univ i)) hrev_mono
    have h2 : (v ∘ Fin.rev) = ⇑(S.orderEmbOfFin hcard) :=
      Finset.orderEmbOfFin_unique hcard (fun i => by
        dsimp [S]; rw [himg]; exact Finset.mem_image_of_mem _ (Finset.mem_univ i)) hrev_mono'
    funext k
    have hk := congrFun (h1.trans h2.symm) k.rev
    simpa using hk
  refine ⟨huv, ?_⟩
  subst huv
  exact Equiv.ext fun i => hu.injective (congrFun h i)

lemma injective_decomp_mExp {n m : ℕ} (e : Fin n → ℕ) (he : Function.Injective e)
    (hsum : ∑ i, e i = m + n * (n - 1) / 2) :
    ∃ a : Shape n m, ∃ τ : Equiv.Perm (Fin n), e = mExp a ∘ τ := by
  let S : Finset ℕ := Finset.univ.image e
  have hcard : S.card = n := by
    rw [Finset.card_image_of_injective _ he, Finset.card_univ, Fintype.card_fin]
  let emb : Fin n ↪o ℕ := S.orderEmbOfFin hcard
  let v : Fin n → ℕ := fun i => emb i.rev
  have hv_anti : StrictAnti v := fun i j hij => emb.strictMono (Fin.rev_lt_rev.mpr hij)
  have hv_img : ∀ i : Fin n, ∃ j : Fin n, v j = e i := by
    intro i
    have hmem : e i ∈ S := Finset.mem_image_of_mem e (Finset.mem_univ i)
    have hmem' : e i ∈ Set.range emb := by
      rw [Finset.range_orderEmbOfFin]; exact hmem
    obtain ⟨j, hj⟩ := hmem'
    exact ⟨j.rev, by simp [v, hj]⟩
  let f : Fin n → Fin n := fun i => (hv_img i).choose
  have hf_eq : ∀ i, v (f i) = e i := fun i => (hv_img i).choose_spec
  have hf_inj : Function.Injective f := by
    intro i j hij
    apply he
    rw [← hf_eq i, ← hf_eq j, hij]
  let τ : Equiv.Perm (Fin n) := Equiv.ofBijective f ((Finite.injective_iff_bijective).mp hf_inj)
  have he_eq : e = v ∘ τ := by
    funext i; exact (hf_eq i).symm
  have hv_sum : ∑ i, v i = m + n * (n - 1) / 2 := by
    rw [← hsum, he_eq]
    exact (Equiv.sum_comp τ v).symm
  obtain ⟨a, ha⟩ := strictAnti_mExp_decomp v hv_anti hv_sum
  exact ⟨a, τ, by rw [he_eq, ha]⟩

lemma coeff_prod_geom {n : ℕ} (a : Fin n → ℝ) (K : ℕ) :
    PowerSeries.coeff K (∏ i : Fin n, geom (a i)) =
      ∑ e ∈ (Fintype.piFinset fun _ : Fin n => Finset.range (K + 1)).filter
        (fun e => ∑ i, e i = K), ∏ i : Fin n, a i ^ (e i) := by
  induction n generalizing K with
  | zero =>
    have hcard : ((Fintype.piFinset fun _ : Fin 0 => Finset.range (K + 1)).filter
        (fun e => ∑ i : Fin 0, e i = K)) =
        if 0 = K then {Fin.elim0} else ∅ := by
      ext e
      simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.univ_eq_empty, Finset.sum_empty]
      split_ifs with h0
      · simp [Subsingleton.elim e Fin.elim0, h0]
      · simp [h0]
    rw [hcard]
    simp only [Finset.univ_eq_empty, Finset.prod_empty, PowerSeries.coeff_one]
    split_ifs with h0 h1
    · simp
    · omega
    · omega
    · simp
  | succ n ih =>
    rw [Fin.prod_univ_succ, PowerSeries.coeff_mul]
    simp_rw [coeff_geom, ih]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_sigma']
    refine Finset.sum_bij
      (fun p _ => Fin.cons p.1.1 p.2)
      (fun p hp => ?_)
      (fun p₁ hp₁ p₂ hp₂ h => ?_)
      (fun e he => ?_)
      (fun p _ => ?_)
    · obtain ⟨hp1, hp2⟩ := Finset.mem_sigma.mp hp
      have hadd := Finset.HasAntidiagonal.mem_antidiagonal.mp hp1
      obtain ⟨hpi, hsum⟩ := Finset.mem_filter.mp hp2
      rw [Finset.mem_filter, Fintype.mem_piFinset]
      refine ⟨fun i => ?_, ?_⟩
      · refine Fin.cases ?_ (fun j => ?_) i
        · simp only [Fin.cons_zero, Finset.mem_range]; omega
        · simp only [Fin.cons_succ, Finset.mem_range]
          have hj := Finset.mem_range.mp (Fintype.mem_piFinset.mp hpi j)
          omega
      · rw [Fin.sum_univ_succ]
        simp only [Fin.cons_zero, Fin.cons_succ]
        omega
    · have h0 : p₁.1.1 = p₂.1.1 := by
        have := congrFun h 0; simpa using this
      have htail : p₁.2 = p₂.2 := by
        funext j; have := congrFun h j.succ; simpa using this
      have hp1 := Finset.HasAntidiagonal.mem_antidiagonal.mp (Finset.mem_sigma.mp hp₁).1
      have hp2 := Finset.HasAntidiagonal.mem_antidiagonal.mp (Finset.mem_sigma.mp hp₂).1
      have hsnd : p₁.1.2 = p₂.1.2 := by omega
      have hfst : p₁.1 = p₂.1 := Prod.ext h0 hsnd
      exact Sigma.ext hfst (heq_of_eq htail)
    · obtain ⟨hpi, hsum⟩ := Finset.mem_filter.mp he
      let c0 := e 0
      let rest : Fin n → ℕ := fun j => e j.succ
      have hsum_split : c0 + ∑ j, rest j = K := by
        rw [← hsum, Fin.sum_univ_succ]
      refine ⟨⟨(c0, ∑ j, rest j), rest⟩, ?_, ?_⟩
      · rw [Finset.mem_sigma]
        refine ⟨Finset.HasAntidiagonal.mem_antidiagonal.mpr hsum_split, ?_⟩
        rw [Finset.mem_filter, Fintype.mem_piFinset]
        refine ⟨fun j => Finset.mem_range.mpr ?_, rfl⟩
        have hle : rest j ≤ ∑ k, rest k :=
          Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
        dsimp only; omega
      · funext i
        refine Fin.cases rfl (fun j => rfl) i
    · rw [Fin.prod_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]

lemma coeff_det_cauchyMat {n m : ℕ} (z w : Fin n → ℝ) :
    PowerSeries.coeff (m + n * (n - 1) / 2) (cauchyMat z w).det =
      ∑ a : Shape n m, altDetR (mExp a) z * altDetR (mExp a) w := by
  set K := m + n * (n - 1) / 2
  set E := (Fintype.piFinset fun _ : Fin n => Finset.range (K + 1)).filter
    (fun e => ∑ i, e i = K)
  rw [Matrix.det_apply, map_sum]
  have h1 : ∑ σ : Equiv.Perm (Fin n),
      PowerSeries.coeff K (Equiv.Perm.sign σ • ∏ i : Fin n, cauchyMat z w (σ i) i) =
      ∑ σ : Equiv.Perm (Fin n), ((Equiv.Perm.sign σ : ℤ) : ℝ) *
        ∑ e ∈ E, (∏ i : Fin n, z (σ i) ^ (e i)) * (∏ i : Fin n, w i ^ (e i)) := by
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Units.smul_def, map_zsmul, zsmul_eq_mul]
    congr 1
    simp only [cauchyMat, Matrix.of_apply]
    rw [coeff_prod_geom]
    refine Finset.sum_congr rfl fun e _ => ?_
    simp_rw [mul_pow, Finset.prod_mul_distrib]
  rw [h1]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  have h2 : ∑ e ∈ E, ∑ σ : Equiv.Perm (Fin n),
      ((Equiv.Perm.sign σ : ℤ) : ℝ) *
        ((∏ i : Fin n, z (σ i) ^ (e i)) * (∏ i : Fin n, w i ^ (e i))) =
      ∑ e ∈ E, altDetR e z * (∏ i : Fin n, w i ^ (e i)) := by
    refine Finset.sum_congr rfl fun e _ => ?_
    have hl : ∀ σ : Equiv.Perm (Fin n),
        ((Equiv.Perm.sign σ : ℤ) : ℝ) *
          ((∏ i : Fin n, z (σ i) ^ (e i)) * (∏ i : Fin n, w i ^ (e i))) =
        (((Equiv.Perm.sign σ : ℤ) : ℝ) * (∏ i : Fin n, z (σ i) ^ (e i))) *
          (∏ i : Fin n, w i ^ (e i)) := fun σ => by ring
    simp_rw [hl, ← Finset.sum_mul]
    congr 1
    unfold altDetR
    rw [Matrix.det_apply]
    refine Finset.sum_congr rfl fun σ _ => ?_
    simp [Units.smul_def, zsmul_eq_mul]
  rw [h2]
  have hfilt : ∑ e ∈ E, altDetR e z * (∏ i : Fin n, w i ^ (e i)) =
      ∑ e ∈ E.filter Function.Injective, altDetR e z * (∏ i : Fin n, w i ^ (e i)) := by
    rw [← Finset.sum_filter_add_sum_filter_not E Function.Injective]
    have hzero : ∑ e ∈ E.filter (fun e => ¬ Function.Injective e),
        altDetR e z * (∏ i : Fin n, w i ^ (e i)) = 0 := by
      refine Finset.sum_eq_zero fun e he => ?_
      rw [altDetR_eq_zero_of_not_injective e (Finset.mem_filter.mp he).2 z, zero_mul]
    rw [hzero, add_zero]
  rw [hfilt]
  have hbij : ∑ e ∈ E.filter Function.Injective, altDetR e z * (∏ i : Fin n, w i ^ (e i)) =
      ∑ p : Shape n m × Equiv.Perm (Fin n),
        altDetR (mExp p.1 ∘ p.2) z * (∏ i : Fin n, w i ^ (mExp p.1 (p.2 i))) := by
    symm
    refine Finset.sum_bij (fun p _ => mExp p.1 ∘ p.2)
      (fun p _ => ?_)
      (fun p₁ _ p₂ _ h => ?_)
      (fun e he => ?_)
      (fun p _ => rfl)
    · rw [Finset.mem_filter]
      refine ⟨?_, (mExp_injective p.1).comp p.2.injective⟩
      rw [Finset.mem_filter, Fintype.mem_piFinset]
      have hsum : ∑ i : Fin n, mExp p.1 (p.2 i) = K := by
        rw [Equiv.sum_comp p.2 (mExp p.1), sum_mExp]
      refine ⟨fun i => Finset.mem_range.mpr ?_, hsum⟩
      have hle : mExp p.1 (p.2 i) ≤ ∑ j : Fin n, mExp p.1 (p.2 j) :=
        Finset.single_le_sum (f := fun j => mExp p.1 (p.2 j)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      change mExp p.1 (p.2 i) < K + 1
      omega
    · have ⟨hm, hτ⟩ := strictAnti_comp_perm_unique (mExp_strictAnti p₁.1) (mExp_strictAnti p₂.1) h
      exact Prod.ext (mExp_eq_iff.mp hm) hτ
    · obtain ⟨heE, heinj⟩ := Finset.mem_filter.mp he
      have hsum : ∑ i, e i = K := (Finset.mem_filter.mp heE).2
      obtain ⟨a, τ, rfl⟩ := injective_decomp_mExp e heinj hsum
      exact ⟨(a, τ), Finset.mem_univ _, rfl⟩
  rw [hbij, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  have hinner : ∑ τ : Equiv.Perm (Fin n),
      altDetR (mExp a ∘ τ) z * (∏ i : Fin n, w i ^ (mExp a (τ i))) =
      altDetR (mExp a) z *
        ∑ τ : Equiv.Perm (Fin n),
          ((Equiv.Perm.sign τ : ℤ) : ℝ) * (∏ i : Fin n, w i ^ (mExp a (τ i))) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [altDetR_comp]
    ring
  rw [hinner]
  congr 1
  unfold altDetR
  rw [← Matrix.det_transpose, Matrix.det_apply]
  refine Finset.sum_congr rfl fun τ _ => ?_
  simp [Matrix.transpose_apply, Units.smul_def, zsmul_eq_mul]

lemma cauchy_identity_real {n m : ℕ} (z w : Fin n → ℝ) :
    (1 / (m.factorial : ℝ)) *
      ∑ σ : G m,
        (vandermondeRev z * orbitProd (powSumR z) σ) *
        (vandermondeRev w * orbitProd (powSumR w) σ) =
      ∑ a : Shape n m, altDetR (mExp a) z * altDetR (mExp a) w := by
  have h1 := congrArg (PowerSeries.coeff (m + n * (n - 1) / 2)) (det_cauchyMat z w)
  rw [coeff_det_cauchyMat] at h1
  have h2 : PowerSeries.coeff (m + n * (n - 1) / 2)
      (PowerSeries.X ^ (n * (n - 1) / 2) *
        PowerSeries.C ((Matrix.vandermonde z).det * (Matrix.vandermonde w).det) * F_ps z w) =
      (Matrix.vandermonde z).det * (Matrix.vandermonde w).det * PowerSeries.coeff m (F_ps z w) := by
    rw [mul_assoc, add_comm m (n * (n - 1) / 2), PowerSeries.coeff_X_pow_mul',
      PowerSeries.coeff_C_mul]
    simp
  rw [h2, ← vandermondeRev_mul_eq, coeff_F_ps_eq_orbitProd] at h1
  rw [h1]
  have hmul : (1 / (m.factorial : ℝ)) *
      ∑ σ : G m, (vandermondeRev z * orbitProd (powSumR z) σ) *
        (vandermondeRev w * orbitProd (powSumR w) σ) =
      vandermondeRev z * vandermondeRev w *
        (1 / (m.factorial : ℝ) * ∑ σ : G m, orbitProd (powSumR z) σ * orbitProd (powSumR w) σ) := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => by ring
  exact hmul

/-! ### Part 4: `vandermondeRev * h_R = a_{(R, 0, ..., 0) + δ}` via upper-triangular matrix -/

def hookExp (n R : ℕ) : Fin n → ℕ :=
  fun j => (if j.1 = 0 then R else 0) + (n - 1 - j.1)

lemma vandermondeRev_mul_H_ps {n : ℕ} (_hn : 1 ≤ n) (z : Fin n → ℝ) :
    PowerSeries.C (vandermondeRev z) * H_ps z =
      Matrix.det (Matrix.of fun i j : Fin n =>
        if j.1 = 0 then PowerSeries.C (z i ^ (n - 1)) * geom (z i)
        else PowerSeries.C (z i ^ (n - 1 - j.1))) := by
  let M : Matrix (Fin n) (Fin n) (PowerSeries ℝ) :=
    Matrix.of fun i j =>
      if j.1 = 0 then PowerSeries.C (z i ^ (n - 1)) * geom (z i)
      else PowerSeries.C (z i ^ (n - 1 - j.1))
  let D : Matrix (Fin n) (Fin n) (PowerSeries ℝ) :=
    Matrix.diagonal fun i => 1 - PowerSeries.C (z i) * PowerSeries.X
  let V : Matrix (Fin n) (Fin n) (PowerSeries ℝ) :=
    Matrix.of fun i j => PowerSeries.C (z i ^ (n - 1 - j.1))
  let U : Matrix (Fin n) (Fin n) (PowerSeries ℝ) :=
    Matrix.of fun j k => if j = k then 1 else if j.1 + 1 = k.1 then -PowerSeries.X else 0
  have hU_upper : U.IsUpperTriangular := by
    intro i j hij
    have hne : i ≠ j := ne_of_gt hij
    have hne2 : i.1 + 1 ≠ j.1 := by
      have : j.1 < i.1 := hij
      omega
    simp [U, hne, hne2]
  have hU_det : U.det = 1 := by
    rw [Matrix.det_of_isUpperTriangular hU_upper]
    refine Finset.prod_eq_one fun i _ => by simp [U]
  have hV_det : V.det = PowerSeries.C (vandermondeRev z) := by
    have hV_eq : V = PowerSeries.C.mapMatrix (Matrix.of fun i j : Fin n => z i ^ (n - 1 - j.1)) := by
      refine Matrix.ext fun i j => by simp [V]
    rw [hV_eq, ← RingHom.map_det, vandermondeRev]
  have hDM : D * M = V * U := by
    refine Matrix.ext fun i k => ?_
    rw [Matrix.mul_apply, Matrix.mul_apply]
    simp only [D, Matrix.diagonal_apply, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
      ↓reduceIte, M, Matrix.of_apply]
    by_cases hk0 : k.1 = 0
    · simp only [hk0, ↓reduceIte]
      have hsum : ∑ j : Fin n, V i j * U j k = V i k := by
        rw [Finset.sum_eq_single k]
        · simp [U]
        · intro j _ hjk
          have hj1 : j.1 + 1 ≠ k.1 := by omega
          simp [U, hjk, hj1]
        · intro h; exact absurd (Finset.mem_univ k) h
      rw [hsum]
      simp only [V, Matrix.of_apply, hk0, Nat.sub_zero]
      calc (1 - PowerSeries.C (z i) * PowerSeries.X) * (PowerSeries.C (z i ^ (n - 1)) * geom (z i))
          = PowerSeries.C (z i ^ (n - 1)) * ((1 - PowerSeries.C (z i) * PowerSeries.X) * geom (z i)) := by ring
        _ = PowerSeries.C (z i ^ (n - 1)) * 1 := by rw [one_sub_X_mul_geom]
        _ = PowerSeries.C (z i ^ (n - 1)) := mul_one _
    · simp only [hk0, ↓reduceIte]
      let kp : Fin n := ⟨k.1 - 1, by omega⟩
      have hkpk : kp ≠ k := by intro h; have := congrArg Fin.val h; dsimp [kp] at this; omega
      have hkp1 : kp.1 + 1 = k.1 := by dsimp [kp]; omega
      have hsum : ∑ j : Fin n, V i j * U j k = V i k * U k k + V i kp * U kp k := by
        rw [sum_eq_add_two hkpk.symm]
        intro j hjk hjkp
        have hj1 : j.1 + 1 ≠ k.1 := by
          intro h; apply hjkp; exact Fin.ext (by dsimp [kp]; omega)
        simp [U, hjk, hj1]
      rw [hsum]
      simp only [U, Matrix.of_apply, ↓reduceIte, hkpk, hkp1, mul_one, mul_neg, V]
      have hexp : n - 1 - kp.1 = (n - 1 - k.1) + 1 := by
        have hklt : k.1 < n := k.2
        dsimp [kp]; omega
      rw [hexp, pow_succ, map_mul]
      ring
  have hdet_eq := congrArg Matrix.det hDM
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, hV_det, hU_det, mul_one] at hdet_eq
  have hprod_inv : H_ps z * (∏ i : Fin n, (1 - PowerSeries.C (z i) * PowerSeries.X)) = 1 := by
    unfold H_ps
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_eq_one fun i _ => geom_mul_one_sub_X (z i)
  calc PowerSeries.C (vandermondeRev z) * H_ps z
      = H_ps z * PowerSeries.C (vandermondeRev z) := mul_comm _ _
    _ = H_ps z * ((∏ i : Fin n, (1 - PowerSeries.C (z i) * PowerSeries.X)) * M.det) := by
        rw [← hdet_eq]
    _ = (H_ps z * (∏ i : Fin n, (1 - PowerSeries.C (z i) * PowerSeries.X))) * M.det := by ring
    _ = 1 * M.det := by rw [hprod_inv]
    _ = M.det := one_mul _

lemma vandermondeRev_mul_h_real {n : ℕ} (hn : 1 ≤ n) (R : ℕ) (z : Fin n → ℝ) :
    vandermondeRev z * ((1 / (R.factorial : ℝ)) * ∑ σ : G R, orbitProd (powSumR z) σ) =
      altDetR (hookExp n R) z := by
  rw [← coeff_H_ps_eq_orbitProd]
  have h1 := congrArg (PowerSeries.coeff R) (vandermondeRev_mul_H_ps hn z)
  rw [PowerSeries.coeff_C_mul] at h1
  rw [h1]
  rw [Matrix.det_apply, map_sum]
  unfold altDetR
  rw [Matrix.det_apply]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Units.smul_def, Units.smul_def, map_zsmul, zsmul_eq_mul, zsmul_eq_mul]
  congr 1
  let j0 : Fin n := ⟨0, hn⟩
  have hprod : ∏ j : Fin n,
      (if j.1 = 0 then PowerSeries.C (z (σ j) ^ (n - 1)) * geom (z (σ j))
       else PowerSeries.C (z (σ j) ^ (n - 1 - j.1))) =
      PowerSeries.C (∏ j ∈ Finset.univ.erase j0, z (σ j) ^ (n - 1 - j.1)) *
        (PowerSeries.C (z (σ j0) ^ (n - 1)) * geom (z (σ j0))) := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j0), mul_comm]
    simp only [j0, ↓reduceIte]
    congr 1
    rw [map_prod]
    refine Finset.prod_congr rfl fun j hj => ?_
    have hjne : j.1 ≠ 0 := by
      intro h0; exact (Finset.mem_erase.mp hj).1 (Fin.ext h0)
    simp [hjne]
  simp only [Matrix.of_apply]
  rw [hprod, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul, coeff_geom]
  rw [← Finset.mul_prod_erase Finset.univ (fun j : Fin n => z (σ j) ^ hookExp n R j)
    (Finset.mem_univ j0)]
  have hrest : ∏ j ∈ Finset.univ.erase j0, z (σ j) ^ hookExp n R j =
      ∏ j ∈ Finset.univ.erase j0, z (σ j) ^ (n - 1 - j.1) := by
    refine Finset.prod_congr rfl fun j hj => ?_
    have hjne : j.1 ≠ 0 := by
      intro h0; exact (Finset.mem_erase.mp hj).1 (Fin.ext h0)
    simp [hookExp, hjne]
  rw [hrest]
  have h0exp : hookExp n R j0 = R + (n - 1) := by simp [hookExp, j0]
  rw [h0exp, pow_add]
  ring

/-! ### Part 5: Lift to `MvPolynomial (Fin n) ℝ` and Frobenius–Schur characters -/

def toFinsupp {n : ℕ} (e : Fin n → ℕ) : Fin n →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm e

lemma toFinsupp_apply {n : ℕ} (e : Fin n → ℕ) (i : Fin n) : toFinsupp e i = e i := rfl

lemma toFinsupp_injective {n : ℕ} : Function.Injective (@toFinsupp n) :=
  Finsupp.equivFunOnFinite.symm.injective

def powSumPoly (n k : ℕ) : MvPolynomial (Fin n) ℝ :=
  ∑ i : Fin n, MvPolynomial.X i ^ k

def Δpoly (n : ℕ) : MvPolynomial (Fin n) ℝ :=
  Matrix.det (Matrix.of fun i j : Fin n => (MvPolynomial.X i : MvPolynomial (Fin n) ℝ) ^ (n - 1 - j.1))

def Ppoly (n : ℕ) {m : ℕ} (σ : G m) : MvPolynomial (Fin n) ℝ :=
  ∏ C ∈ orbits σ, powSumPoly n C.card

def aPoly (n : ℕ) (e : Fin n → ℕ) : MvPolynomial (Fin n) ℝ :=
  Matrix.det (Matrix.of fun i j : Fin n => (MvPolynomial.X i : MvPolynomial (Fin n) ℝ) ^ (e j))

def hPoly (n R : ℕ) : MvPolynomial (Fin n) ℝ :=
  (1 / (R.factorial : ℝ)) • ∑ σ : G R, Ppoly n σ

lemma eval_powSumPoly {n : ℕ} (k : ℕ) (z : Fin n → ℝ) :
    MvPolynomial.eval z (powSumPoly n k) = powSumR z k := by
  simp [powSumPoly, powSumR]

lemma eval_Δpoly {n : ℕ} (z : Fin n → ℝ) :
    MvPolynomial.eval z (Δpoly n) = vandermondeRev z := by
  unfold Δpoly vandermondeRev
  rw [RingHom.map_det]
  congr 1; refine Matrix.ext fun i j => by simp

lemma eval_Ppoly {n m : ℕ} (σ : G m) (z : Fin n → ℝ) :
    MvPolynomial.eval z (Ppoly n σ) = orbitProd (powSumR z) σ := by
  unfold Ppoly orbitProd
  rw [map_prod]
  refine Finset.prod_congr rfl fun C _ => eval_powSumPoly C.card z

lemma eval_aPoly {n : ℕ} (e : Fin n → ℕ) (z : Fin n → ℝ) :
    MvPolynomial.eval z (aPoly n e) = altDetR e z := by
  unfold aPoly altDetR
  rw [RingHom.map_det]
  congr 1; refine Matrix.ext fun i j => by simp

lemma eval_hPoly {n R : ℕ} (z : Fin n → ℝ) :
    MvPolynomial.eval z (hPoly n R) = (1 / (R.factorial : ℝ)) * ∑ σ : G R, orbitProd (powSumR z) σ := by
  unfold hPoly
  rw [MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.eval_C, map_sum]
  congr 1
  exact Finset.sum_congr rfl fun σ _ => eval_Ppoly σ z

lemma Δpoly_mul_hPoly {n : ℕ} (hn : 1 ≤ n) (R : ℕ) :
    Δpoly n * hPoly n R = aPoly n (hookExp n R) := by
  apply MvPolynomial.funext
  intro z
  rw [map_mul, eval_Δpoly, eval_hPoly, eval_aPoly]
  exact vandermondeRev_mul_h_real hn R z

lemma coeff_aPoly_monomial {n : ℕ} (e d : Fin n → ℕ) :
    (aPoly n e).coeff (toFinsupp d) =
      ∑ τ : Equiv.Perm (Fin n), if e ∘ τ = d then ((Equiv.Perm.sign τ : ℤ) : ℝ) else 0 := by
  unfold aPoly
  rw [← Matrix.det_transpose, Matrix.det_apply, MvPolynomial.coeff_sum]
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [Units.smul_def, MvPolynomial.coeff_smul, zsmul_eq_mul]
  have hprod : (∏ i : Fin n, (MvPolynomial.X i : MvPolynomial (Fin n) ℝ) ^ (e (τ i))) =
      MvPolynomial.monomial (toFinsupp (e ∘ τ)) (1 : ℝ) := by
    rw [MvPolynomial.monomial_eq, map_one, one_mul]
    rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
    rfl
  simp only [Matrix.transpose_apply, Matrix.of_apply]
  rw [hprod, MvPolynomial.coeff_monomial]
  split_ifs with h1 h2 h2
  · ring
  · exact absurd (toFinsupp_injective h1) h2
  · exact absurd (congrArg toFinsupp h2) h1
  · ring

lemma coeff_aPoly_mExp {n m : ℕ} (a b : Shape n m) :
    (aPoly n (mExp a)).coeff (toFinsupp (mExp b)) = if a = b then 1 else 0 := by
  rw [coeff_aPoly_monomial]
  by_cases hab : a = b
  · subst hab
    rw [ite_eq_left rfl, Finset.sum_eq_single (1 : Equiv.Perm (Fin n))]
    · simp
    · intro τ _ hτ1
      rw [ite_eq_right]
      intro hcomp
      have hcomp' : mExp a ∘ τ = mExp a ∘ (1 : Equiv.Perm (Fin n)) := hcomp
      have h := (strictAnti_comp_perm_unique (mExp_strictAnti a) (mExp_strictAnti a) hcomp').2
      exact hτ1 h
    · intro h; exact absurd (Finset.mem_univ 1) h
  · rw [ite_eq_right hab]
    refine Finset.sum_eq_zero fun τ _ => ?_
    rw [ite_eq_right]
    intro hcomp
    have hcomp' : mExp a ∘ τ = mExp b ∘ (1 : Equiv.Perm (Fin n)) := hcomp
    have h := (strictAnti_comp_perm_unique (mExp_strictAnti a) (mExp_strictAnti b) hcomp').1
    exact hab (mExp_eq_iff.mp h)

lemma coeff_rename_inl_zero_of_inr {n : ℕ} (p : MvPolynomial (Fin n) ℝ)
    (d : Fin n ⊕ Fin n →₀ ℕ) (h : ∃ j, d (Sum.inr j) ≠ 0) :
    (MvPolynomial.rename Sum.inl p).coeff d = 0 := by
  rw [MvPolynomial.coeff_rename_eq_zero]
  intro d' hd'
  obtain ⟨j, hj⟩ := h
  have : (Finsupp.mapDomain Sum.inl d') (Sum.inr j) = 0 := by
    rw [Finsupp.mapDomain_of_notMem_range]
    rintro ⟨i, hi⟩; cases hi
  rw [hd'] at this
  exact False.elim (hj this)

lemma coeff_rename_inr_zero_of_inl {n : ℕ} (q : MvPolynomial (Fin n) ℝ)
    (d : Fin n ⊕ Fin n →₀ ℕ) (h : ∃ i, d (Sum.inl i) ≠ 0) :
    (MvPolynomial.rename Sum.inr q).coeff d = 0 := by
  rw [MvPolynomial.coeff_rename_eq_zero]
  intro d' hd'
  obtain ⟨i, hi⟩ := h
  have : (Finsupp.mapDomain Sum.inr d') (Sum.inl i) = 0 := by
    rw [Finsupp.mapDomain_of_notMem_range]
    rintro ⟨j, hj⟩; cases hj
  rw [hd'] at this
  exact False.elim (hi this)

lemma coeff_rename_inl_mul_inr {n : ℕ} (p q : MvPolynomial (Fin n) ℝ)
    (d₁ d₂ : Fin n →₀ ℕ) :
    (MvPolynomial.rename Sum.inl p * MvPolynomial.rename Sum.inr q).coeff
        (Finsupp.mapDomain Sum.inl d₁ + Finsupp.mapDomain Sum.inr d₂) =
      p.coeff d₁ * q.coeff d₂ := by
  set m₁ := Finsupp.mapDomain Sum.inl d₁
  set m₂ := Finsupp.mapDomain Sum.inr d₂
  have hm1_inr : ∀ j : Fin n, m₁ (Sum.inr j) = 0 := fun j => by
    dsimp [m₁]; rw [Finsupp.mapDomain_of_notMem_range]; rintro ⟨i, hi⟩; cases hi
  have hm2_inl : ∀ i : Fin n, m₂ (Sum.inl i) = 0 := fun i => by
    dsimp [m₂]; rw [Finsupp.mapDomain_of_notMem_range]; rintro ⟨j, hj⟩; cases hj
  rw [MvPolynomial.coeff_mul]
  rw [Finset.sum_eq_single (m₁, m₂)]
  · rw [MvPolynomial.coeff_rename_mapDomain _ Sum.inl_injective,
        MvPolynomial.coeff_rename_mapDomain _ Sum.inr_injective]
  · intro x hx hne
    have hsum : x.1 + x.2 = m₁ + m₂ := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
    by_cases h1 : ∃ j, x.1 (Sum.inr j) ≠ 0
    · rw [coeff_rename_inl_zero_of_inr p x.1 h1, zero_mul]
    · by_cases h2 : ∃ i, x.2 (Sum.inl i) ≠ 0
      · rw [coeff_rename_inr_zero_of_inl q x.2 h2, mul_zero]
      · exfalso
        push Not at h1 h2
        apply hne
        refine Prod.ext (Finsupp.ext fun s => ?_) (Finsupp.ext fun s => ?_)
        · cases s with
          | inl i =>
            have hs := congrFun (congrArg DFunLike.coe hsum) (Sum.inl i)
            simp only [Finsupp.coe_add, Pi.add_apply, h2 i, hm2_inl i, add_zero] at hs
            exact hs
          | inr j =>
            rw [h1 j, hm1_inr j]
        · cases s with
          | inl i =>
            rw [h2 i, hm2_inl i]
          | inr j =>
            have hs := congrFun (congrArg DFunLike.coe hsum) (Sum.inr j)
            simp only [Finsupp.coe_add, Pi.add_apply, h1 j, hm1_inr j, zero_add] at hs
            exact hs
  · intro h
    have hmem : (m₁, m₂) ∈ Finset.HasAntidiagonal.antidiagonal (m₁ + m₂) :=
      Finset.HasAntidiagonal.mem_antidiagonal.mpr rfl
    exact absurd hmem h

lemma cauchy_identity_poly (n m : ℕ) :
    (1 / (m.factorial : ℝ)) •
      ∑ σ : G m,
        MvPolynomial.rename Sum.inl (Δpoly n * Ppoly n σ) *
        MvPolynomial.rename Sum.inr (Δpoly n * Ppoly n σ) =
      ∑ a : Shape n m,
        MvPolynomial.rename Sum.inl (aPoly n (mExp a)) *
        MvPolynomial.rename Sum.inr (aPoly n (mExp a)) := by
  apply MvPolynomial.funext
  intro x
  let z : Fin n → ℝ := x ∘ Sum.inl
  let w : Fin n → ℝ := x ∘ Sum.inr
  rw [MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.eval_C, map_sum, map_sum]
  simp only [map_mul, MvPolynomial.eval_rename, eval_Δpoly, eval_Ppoly, eval_aPoly]
  exact cauchy_identity_real z w

/-! ### Part 6: Schur characters on `G m`, orthonormality, completeness, and trivial character -/

def schurChar (n m : ℕ) (a : Shape n m) (σ : G m) : ℝ :=
  (Δpoly n * Ppoly n σ).coeff (toFinsupp (mExp a))

def ipPerm (m : ℕ) (f g : G m → ℝ) : ℝ :=
  (1 / (m.factorial : ℝ)) * ∑ σ : G m, f σ * g σ

lemma schurChar_conj (n m : ℕ) (a : Shape n m) (σ τ : G m) :
    schurChar n m a (τ * σ * τ⁻¹) = schurChar n m a σ := by
  unfold schurChar
  have hP : Ppoly n (τ * σ * τ⁻¹) = Ppoly n σ := by
    apply MvPolynomial.funext
    intro z
    rw [eval_Ppoly, eval_Ppoly, orbitProd_conj]
  rw [hP]

lemma schurChar_orthonormal (n m : ℕ) (a b : Shape n m) :
    ipPerm m (schurChar n m a) (schurChar n m b) = if a = b then 1 else 0 := by
  set d := Finsupp.mapDomain Sum.inl (toFinsupp (mExp a)) +
      Finsupp.mapDomain Sum.inr (toFinsupp (mExp b))
  have h := congrArg (fun p : MvPolynomial (Fin n ⊕ Fin n) ℝ => p.coeff d) (cauchy_identity_poly n m)
  rw [MvPolynomial.coeff_smul, smul_eq_mul, MvPolynomial.coeff_sum, MvPolynomial.coeff_sum] at h
  simp_rw [d, coeff_rename_inl_mul_inr, coeff_aPoly_mExp] at h
  have hrhs : ∑ c : Shape n m, (if c = a then (1 : ℝ) else 0) * (if c = b then 1 else 0) =
      if a = b then 1 else 0 := by
    rw [Finset.sum_eq_single a]
    · simp
    · intro c _ hca; simp [hca]
    · intro h'; exact absurd (Finset.mem_univ a) h'
  rw [hrhs] at h
  exact h

/-! ### Conjugacy from equal sorted orbit sizes & completeness of Schur characters on `G n` -/

lemma orbit_pow_bijection {n : ℕ} (σ : G n) (x₀ : Fin n) :
    let k := (orbitOf σ x₀).card
    (∀ a b : ℕ, a < k → b < k → (σ ^ a) x₀ = (σ ^ b) x₀ → a = b) ∧
    (σ ^ k) x₀ = x₀ ∧
    orbitOf σ x₀ = (Finset.range k).image (fun t => (σ ^ t) x₀) := by
  intro k
  have hkpos : 0 < k := orbitOf_card_pos σ (Finset.mem_image_of_mem _ (Finset.mem_univ x₀))
  have hinj : ∀ a b : ℕ, a < k → b < k → (σ ^ a) x₀ = (σ ^ b) x₀ → a = b := by
    intro a b ha hb hab
    by_contra hne
    wlog hlt : a < b generalizing a b
    · exact this b a hb ha hab.symm (Ne.symm hne) (by omega)
    have hper : (σ ^ (b - a)) x₀ = x₀ := by
      have : (σ ^ a) ((σ ^ (b - a)) x₀) = (σ ^ a) x₀ := by
        rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_cancel' hlt.le, hab]
      exact (σ ^ a).injective this
    have hsub : orbitOf σ x₀ ⊆ (Finset.range (b - a)).image (fun t => (σ ^ t) x₀) := by
      intro y hy
      obtain ⟨t, ht⟩ := sameCycle_exists_nat (mem_orbitOf.mp hy)
      refine Finset.mem_image.mpr ⟨t % (b - a), Finset.mem_range.mpr (Nat.mod_lt _ (by omega)), ?_⟩
      have hdiv : ∀ q r : ℕ, (σ ^ (q * (b - a) + r)) x₀ = (σ ^ r) x₀ := by
        intro q r
        induction q with
        | zero => simp
        | succ q ih =>
          rw [Nat.succ_mul, add_assoc, add_comm (b - a) r, ← add_assoc, pow_add,
            Equiv.Perm.mul_apply, hper, ih]
      have := hdiv (t / (b - a)) (t % (b - a))
      rw [mul_comm, Nat.div_add_mod] at this
      rw [← this, ht]
    have hle := (Finset.card_le_card hsub).trans Finset.card_image_le
    rw [Finset.card_range] at hle
    omega
  have himg_sub : (Finset.range k).image (fun t => (σ ^ t) x₀) ⊆ orbitOf σ x₀ := by
    intro y hy
    obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hy
    exact mem_orbitOf.mpr ⟨(t : ℤ), by change (σ ^ (t : ℤ)) x₀ = _; rw [zpow_natCast]⟩
  have himg_card : ((Finset.range k).image (fun t => (σ ^ t) x₀)).card = k := by
    rw [Finset.card_image_of_injOn, Finset.card_range]
    intro a ha b hb hab
    exact hinj a b (Finset.mem_range.mp ha) (Finset.mem_range.mp hb) hab
  have horb_eq : orbitOf σ x₀ = (Finset.range k).image (fun t => (σ ^ t) x₀) :=
    (Finset.eq_of_subset_of_card_le himg_sub (by rw [himg_card])).symm
  have hpow_k : (σ ^ k) x₀ = x₀ := by
    have hmem : (σ ^ k) x₀ ∈ orbitOf σ x₀ :=
      mem_orbitOf.mpr ⟨(k : ℤ), by change (σ ^ (k : ℤ)) x₀ = _; rw [zpow_natCast]⟩
    rw [horb_eq] at hmem
    obtain ⟨t, ht, hteq⟩ := Finset.mem_image.mp hmem
    have htlt : t < k := Finset.mem_range.mp ht
    by_cases ht0 : t = 0
    · simpa [ht0] using hteq.symm
    · exfalso
      have heq : (σ ^ t) ((σ ^ (k - t)) x₀) = (σ ^ t) x₀ := by
        rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_cancel' htlt.le, hteq]
      have h0 := (σ ^ t).injective heq
      have := hinj (k - t) 0 (by omega) hkpos (by simpa using h0)
      omega
  exact ⟨hinj, hpow_k, horb_eq⟩

def orbitOrd {n : ℕ} (A B : Finset (Fin n)) : Prop :=
  B.card < A.card ∨ (B.card = A.card ∧ Fintype.equivFin (Finset (Fin n)) A ≤ Fintype.equivFin (Finset (Fin n)) B)

instance {n : ℕ} : IsTrans (Finset (Fin n)) orbitOrd where
  trans A B C h1 h2 := by
    rcases h1 with h1 | ⟨heq1, hle1⟩
    · rcases h2 with h2 | ⟨heq2, _⟩
      · exact Or.inl (lt_trans h2 h1)
      · exact Or.inl (heq2 ▸ h1)
    · rcases h2 with h2 | ⟨heq2, hle2⟩
      · exact Or.inl (heq1 ▸ h2)
      · exact Or.inr ⟨heq2.trans heq1, le_trans hle1 hle2⟩

instance {n : ℕ} : Std.Antisymm (@orbitOrd n) where
  antisymm A B h1 h2 := by
    rcases h1 with h1 | ⟨heq1, hle1⟩
    · rcases h2 with h2 | ⟨heq2, _⟩
      · omega
      · omega
    · rcases h2 with h2 | ⟨_, hle2⟩
      · omega
      · exact (Fintype.equivFin (Finset (Fin n))).injective (le_antisymm hle1 hle2)

instance {n : ℕ} : Std.Total (@orbitOrd n) where
  total A B := by
    rcases lt_trichotomy B.card A.card with hlt | heq | hgt
    · exact Or.inl (Or.inl hlt)
    · rcases le_total (Fintype.equivFin (Finset (Fin n)) A) (Fintype.equivFin (Finset (Fin n)) B) with h1 | h2
      · exact Or.inl (Or.inr ⟨heq, h1⟩)
      · exact Or.inr (Or.inr ⟨heq.symm, h2⟩)
    · exact Or.inr (Or.inl hgt)

def orbitList {n : ℕ} (σ : G n) : List (Finset (Fin n)) :=
  (orbits σ).sort orbitOrd

lemma orbitList_nodup {n : ℕ} (σ : G n) : (orbitList σ).Nodup :=
  Finset.sort_nodup (orbits σ) orbitOrd

lemma mem_orbitList {n : ℕ} (σ : G n) {C : Finset (Fin n)} :
    C ∈ orbitList σ ↔ C ∈ orbits σ :=
  Finset.mem_sort orbitOrd

lemma orbitList_length_le {n : ℕ} (σ : G n) : (orbitList σ).length ≤ n := by
  have hcard : (orbitList σ).length = (orbits σ).card := Finset.length_sort orbitOrd
  rw [hcard]
  have hsum := sum_card_orbits σ
  calc (orbits σ).card = ∑ _C ∈ orbits σ, 1 := by simp
    _ ≤ ∑ C ∈ orbits σ, C.card := Finset.sum_le_sum fun C hC => orbitOf_card_pos σ hC
    _ = n := hsum

lemma orbitList_antitone_card {n : ℕ} (σ : G n) :
    ∀ i j : ℕ, (hi : i < (orbitList σ).length) → (hj : j < (orbitList σ).length) →
      i ≤ j → ((orbitList σ)[j]'hj).card ≤ ((orbitList σ)[i]'hi).card := by
  intro i j hi hj hij
  have hpw := Finset.pairwise_sort (orbits σ) orbitOrd
  rcases eq_or_lt_of_le hij with rfl | hlt
  · exact le_rfl
  · have hord : orbitOrd ((orbitList σ)[i]'hi) ((orbitList σ)[j]'hj) :=
      List.pairwise_iff_getElem.mp hpw i j hi hj hlt
    rcases hord with h1 | ⟨h2, _⟩
    · exact le_of_lt h1
    · exact le_of_eq h2

def shapeOf {n : ℕ} (σ : G n) : Shape n n :=
  ⟨fun i : Fin n => if h : i.1 < (orbitList σ).length then ((orbitList σ)[i.1]'h).card else 0,
   by
     intro i j hij
     dsimp only
     split_ifs with h1 h2 h2
     · exact orbitList_antitone_card σ i.1 j.1 h2 h1 hij
     · omega
     · exact Nat.zero_le _
     · exact le_rfl,
   by
     have hlen := orbitList_length_le σ
     have hsum_fin : ∑ i : Fin n,
         (if h : i.1 < (orbitList σ).length then ((orbitList σ)[i.1]'h).card else 0) =
         ∑ k ∈ Finset.range (orbitList σ).length,
           if h : k < (orbitList σ).length then ((orbitList σ)[k]'h).card else 0 := by
       rw [Fin.sum_univ_eq_sum_range (fun k => if h : k < (orbitList σ).length then ((orbitList σ)[k]'h).card else 0)]
       symm
       refine Finset.sum_subset (Finset.range_mono hlen) ?_
       intro k _ hk
       have hge : ¬ k < (orbitList σ).length := by simpa [Finset.mem_range] using hk
       simp [hge]
     rw [hsum_fin]
     have hlist : ∀ L : List (Finset (Fin n)),
         ∑ k ∈ Finset.range L.length, (if h : k < L.length then (L[k]'h).card else 0) =
         (L.map Finset.card).sum := by
       intro L
       induction L with
       | nil => simp
       | cons C L ih =>
         have hsplit : ∑ k ∈ Finset.range (C :: L).length,
             (if h : k < (C :: L).length then ((C :: L)[k]'h).card else 0) =
             (∑ k ∈ Finset.range L.length,
               (if h : k + 1 < (C :: L).length then ((C :: L)[k + 1]'h).card else 0)) +
             (if h : 0 < (C :: L).length then ((C :: L)[0]'h).card else 0) :=
           Finset.sum_range_succ' _ L.length
         rw [hsplit]
         simp only [List.length_cons, Nat.zero_lt_succ, ↓reduceDIte, List.getElem_cons_zero,
           List.map_cons, List.sum_cons, add_comm]
         congr 1
         refine (Finset.sum_congr rfl fun k hk => ?_).trans ih
         have hklt : k < L.length := Finset.mem_range.mp hk
         have hklt' : k + 1 < L.length + 1 := Nat.succ_lt_succ hklt
         simp [hklt, hklt']
     rw [hlist (orbitList σ), ← Multiset.sum_coe]
     have hcoe : (((orbitList σ).map Finset.card : List ℕ) : Multiset ℕ) =
         (orbits σ).val.map Finset.card := by
       rw [← Multiset.map_coe]
       congr 1
       exact Finset.sort_eq (orbits σ) orbitOrd
     rw [hcoe]
     exact sum_card_orbits σ⟩

lemma isConj_of_shapeOf_eq {n : ℕ} {σ τ : G n} (h : shapeOf σ = shapeOf τ) :
    ∃ g : G n, g * σ * g⁻¹ = τ := by
  have hval : ∀ i : Fin n, (shapeOf σ).1 i = (shapeOf τ).1 i := fun i =>
    congrFun (congrArg Subtype.val h) i
  have hlen : (orbitList σ).length = (orbitList τ).length := by
    by_contra hne
    wlog hlt : (orbitList σ).length < (orbitList τ).length generalizing σ τ
    · exact this h.symm (fun i => (hval i).symm) (Ne.symm hne) (by omega)
    have hlt_n : (orbitList σ).length < n := lt_of_lt_of_le hlt (orbitList_length_le τ)
    let idx : Fin n := ⟨(orbitList σ).length, hlt_n⟩
    have hi := hval idx
    simp only [shapeOf, idx, lt_irrefl, ↓reduceDIte, hlt] at hi
    have hpos : 0 < ((orbitList τ)[(orbitList σ).length]'hlt).card :=
      orbitOf_card_pos τ ((mem_orbitList τ).mp (List.getElem_mem hlt))
    omega
  set L := (orbitList σ).length
  have hlt_τ : ∀ i : Fin L, i.1 < (orbitList τ).length := fun i => hlen ▸ i.2
  have hcard_eq : ∀ i : Fin L, ((orbitList σ)[i.1]'i.2).card =
      ((orbitList τ)[i.1]'(hlt_τ i)).card := by
    intro i
    have hi_n : i.1 < n := lt_of_lt_of_le i.2 (orbitList_length_le σ)
    have hv := hval ⟨i.1, hi_n⟩
    change (if h : i.1 < (orbitList σ).length then ((orbitList σ)[i.1]'h).card else 0) =
      (if h : i.1 < (orbitList τ).length then ((orbitList τ)[i.1]'h).card else 0) at hv
    rw [dite_eq_left i.2, dite_eq_left (hlt_τ i)] at hv
    exact hv
  have hne_σ : ∀ i : Fin L, ((orbitList σ)[i.1]'i.2).Nonempty := fun i =>
    Finset.card_pos.mp (orbitOf_card_pos σ ((mem_orbitList σ).mp (List.getElem_mem i.2)))
  have hne_τ : ∀ i : Fin L, ((orbitList τ)[i.1]'(hlt_τ i)).Nonempty := fun i =>
    Finset.card_pos.mp (orbitOf_card_pos τ ((mem_orbitList τ).mp (List.getElem_mem (hlt_τ i))))
  let x₀ : Fin L → Fin n := fun i => (hne_σ i).choose
  let y₀ : Fin L → Fin n := fun i => (hne_τ i).choose
  have hx₀_orb : ∀ i : Fin L, orbitOf σ (x₀ i) = (orbitList σ)[i.1]'i.2 := by
    intro i
    have hmem_orb : (orbitList σ)[i.1]'i.2 ∈ orbits σ :=
      (mem_orbitList σ).mp (List.getElem_mem i.2)
    obtain ⟨u, _, hu⟩ := Finset.mem_image.mp hmem_orb
    have hxmem : x₀ i ∈ orbitOf σ u := hu ▸ (hne_σ i).choose_spec
    rw [← hu]
    exact orbitOf_eq_of_sameCycle (mem_orbitOf.mp hxmem).symm
  have hy₀_orb : ∀ i : Fin L, orbitOf τ (y₀ i) = (orbitList τ)[i.1]'(hlt_τ i) := by
    intro i
    have hmem_orb : (orbitList τ)[i.1]'(hlt_τ i) ∈ orbits τ :=
      (mem_orbitList τ).mp (List.getElem_mem (hlt_τ i))
    obtain ⟨u, _, hu⟩ := Finset.mem_image.mp hmem_orb
    have hymem : y₀ i ∈ orbitOf τ u := hu ▸ (hne_τ i).choose_spec
    rw [← hu]
    exact orbitOf_eq_of_sameCycle (mem_orbitOf.mp hymem).symm
  have hcover_σ : ∀ x : Fin n, ∃ i : Fin L, ∃ t : ℕ,
      t < ((orbitList σ)[i.1]'i.2).card ∧ (σ ^ t) (x₀ i) = x := by
    intro x
    have hmem : orbitOf σ x ∈ orbitList σ :=
      (mem_orbitList σ).mpr (Finset.mem_image_of_mem _ (Finset.mem_univ x))
    obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp hmem
    refine ⟨⟨k, hk⟩, ?_⟩
    have hbx : x ∈ orbitOf σ (x₀ ⟨k, hk⟩) := by
      rw [hx₀_orb ⟨k, hk⟩, hget]; exact self_mem_orbitOf σ x
    have hbij := orbit_pow_bijection σ (x₀ ⟨k, hk⟩)
    rw [hbij.2.2] at hbx
    obtain ⟨t, ht, hteq⟩ := Finset.mem_image.mp hbx
    exact ⟨t, by rw [← hx₀_orb ⟨k, hk⟩]; exact Finset.mem_range.mp ht, hteq⟩
  let gFun : Fin n → Fin n := fun x =>
    let i := (hcover_σ x).choose
    let t := (hcover_σ x).choose_spec.choose
    (τ ^ t) (y₀ i)
  have hgFun_eq : ∀ (i : Fin L) (t : ℕ), t < ((orbitList σ)[i.1]'i.2).card →
      gFun ((σ ^ t) (x₀ i)) = (τ ^ t) (y₀ i) := by
    intro i t ht
    set x := (σ ^ t) (x₀ i)
    set i' := (hcover_σ x).choose
    set t' := (hcover_σ x).choose_spec.choose
    have ht'_lt : t' < ((orbitList σ)[i'.1]'i'.2).card := (hcover_σ x).choose_spec.choose_spec.1
    have ht'_eq : (σ ^ t') (x₀ i') = x := (hcover_σ x).choose_spec.choose_spec.2
    have hi_eq : i' = i := by
      have hx_in_i : x ∈ (orbitList σ)[i.1]'i.2 := by
        rw [← hx₀_orb i]
        exact mem_orbitOf.mpr ⟨(t : ℤ), by change (σ ^ (t : ℤ)) (x₀ i) = x; rw [zpow_natCast]⟩
      have hx_in_i' : x ∈ (orbitList σ)[i'.1]'i'.2 := by
        rw [← hx₀_orb i', ← ht'_eq]
        exact mem_orbitOf.mpr ⟨(t' : ℤ), by change (σ ^ (t' : ℤ)) (x₀ i') = _; rw [zpow_natCast]⟩
      have horb_eq : (orbitList σ)[i'.1]'i'.2 = (orbitList σ)[i.1]'i.2 := by
        by_contra hne
        have hdisj := orbitOf_disjoint_of_ne
          ((mem_orbitList σ).mp (List.getElem_mem i'.2))
          ((mem_orbitList σ).mp (List.getElem_mem i.2)) hne
        exact Finset.disjoint_left.mp hdisj hx_in_i' hx_in_i
      have hidx := (List.Nodup.getElem_inj_iff (orbitList_nodup σ)).mp horb_eq
      exact Fin.ext hidx
    have ht_eq : t' = t := by
      have hbij := orbit_pow_bijection σ (x₀ i)
      rw [hx₀_orb i] at hbij
      have ht'_lt' : t' < ((orbitList σ)[i.1]'i.2).card := by rw [← hi_eq]; exact ht'_lt
      have ht'_eq' : (σ ^ t') (x₀ i) = (σ ^ t) (x₀ i) := by rw [hi_eq] at ht'_eq; exact ht'_eq
      exact hbij.1 t' t ht'_lt' ht ht'_eq'
    change (τ ^ t') (y₀ i') = (τ ^ t) (y₀ i)
    rw [hi_eq, ht_eq]
  have hgFun_inj : Function.Injective gFun := by
    intro x₁ x₂ h12
    obtain ⟨i₁, t₁, ht₁, rfl⟩ := hcover_σ x₁
    obtain ⟨i₂, t₂, ht₂, rfl⟩ := hcover_σ x₂
    rw [hgFun_eq i₁ t₁ ht₁, hgFun_eq i₂ t₂ ht₂] at h12
    have hi_eq : i₁ = i₂ := by
      have hy₁ : (τ ^ t₁) (y₀ i₁) ∈ (orbitList τ)[i₁.1]'(hlt_τ i₁) := by
        rw [← hy₀_orb i₁]
        exact mem_orbitOf.mpr ⟨(t₁ : ℤ), by change (τ ^ (t₁ : ℤ)) (y₀ i₁) = _; rw [zpow_natCast]⟩
      have hy₂ : (τ ^ t₁) (y₀ i₁) ∈ (orbitList τ)[i₂.1]'(hlt_τ i₂) := by
        rw [h12, ← hy₀_orb i₂]
        exact mem_orbitOf.mpr ⟨(t₂ : ℤ), by change (τ ^ (t₂ : ℤ)) (y₀ i₂) = _; rw [zpow_natCast]⟩
      have horb_eq : (orbitList τ)[i₁.1]'(hlt_τ i₁) = (orbitList τ)[i₂.1]'(hlt_τ i₂) := by
        by_contra hne
        have hdisj := orbitOf_disjoint_of_ne
          ((mem_orbitList τ).mp (List.getElem_mem (hlt_τ i₁)))
          ((mem_orbitList τ).mp (List.getElem_mem (hlt_τ i₂))) hne
        exact Finset.disjoint_left.mp hdisj hy₁ hy₂
      have hidx := (List.Nodup.getElem_inj_iff (orbitList_nodup τ)).mp horb_eq
      exact Fin.ext hidx
    have hbij := orbit_pow_bijection τ (y₀ i₁)
    rw [hy₀_orb i₁, ← hcard_eq i₁] at hbij
    have ht₂' : t₂ < ((orbitList σ)[i₁.1]'i₁.2).card := by rw [hi_eq]; exact ht₂
    have h12' : (τ ^ t₁) (y₀ i₁) = (τ ^ t₂) (y₀ i₁) := by rw [← hi_eq] at h12; exact h12
    have ht_eq := hbij.1 t₁ t₂ ht₁ ht₂' h12'
    rw [hi_eq, ht_eq]
  let g : G n := Equiv.ofBijective gFun ((Finite.injective_iff_bijective).mp hgFun_inj)
  refine ⟨g, ?_⟩
  have hcomm : ∀ x : Fin n, g (σ x) = τ (g x) := by
    intro x
    obtain ⟨i, t, ht, rfl⟩ := hcover_σ x
    change gFun (σ ((σ ^ t) (x₀ i))) = τ (gFun ((σ ^ t) (x₀ i)))
    rw [hgFun_eq i t ht, ← Equiv.Perm.mul_apply, ← pow_succ', ← Equiv.Perm.mul_apply, ← pow_succ']
    by_cases hlast : t + 1 < ((orbitList σ)[i.1]'i.2).card
    · exact hgFun_eq i (t + 1) hlast
    · have heq : t + 1 = ((orbitList σ)[i.1]'i.2).card := by omega
      have hbij_σ := orbit_pow_bijection σ (x₀ i)
      have hbij_τ := orbit_pow_bijection τ (y₀ i)
      rw [hx₀_orb i] at hbij_σ
      rw [hy₀_orb i, ← hcard_eq i] at hbij_τ
      rw [heq, hbij_σ.2.1, hbij_τ.2.1]
      have h0lt : 0 < ((orbitList σ)[i.1]'i.2).card := by omega
      simpa using hgFun_eq i 0 h0lt
  exact Equiv.ext fun y => by
    change g (σ (g⁻¹ y)) = τ y
    rw [hcomm (g⁻¹ y)]
    simp

lemma schurChar_complete (n : ℕ) (f : G n → ℝ)
    (hf : ∀ σ τ : G n, f (τ * σ * τ⁻¹) = f σ) :
    f = ∑ a : Shape n n, ipPerm n f (schurChar n n a) • schurChar n n a := by
  let V : Submodule ℝ (G n → ℝ) :=
    { carrier := { g : G n → ℝ | ∀ σ τ : G n, g (τ * σ * τ⁻¹) = g σ }, add_mem' := fun hg₁ hg₂ σ τ => by simp [hg₁ σ τ, hg₂ σ τ]
      zero_mem' := fun _ _ => rfl
      smul_mem' := fun c g hg σ τ => by simp [hg σ τ] }
  let ψ : V →ₗ[ℝ] (Shape n n → ℝ) :=
    { toFun := fun g a => if h : ∃ σ : G n, shapeOf σ = a then g.1 h.choose else 0
      map_add' := fun g₁ g₂ => by
        funext a; dsimp; split_ifs <;> simp
      map_smul' := fun c g => by
        funext a; dsimp; split_ifs <;> simp }
  have hψ_inj : Function.Injective ψ := by
    intro g₁ g₂ h12
    apply Subtype.ext
    funext σ
    have ha := congrFun h12 (shapeOf σ)
    have hex : ∃ τ : G n, shapeOf τ = shapeOf σ := ⟨σ, rfl⟩
    simp only [ψ, LinearMap.coe_mk, AddHom.coe_mk, hex, ↓reduceDIte] at ha
    obtain ⟨u, hu⟩ := isConj_of_shapeOf_eq hex.choose_spec
    rw [← hu, g₁.2 hex.choose u, g₂.2 hex.choose u]
    exact ha
  have hfin_le : Module.finrank ℝ V ≤ Fintype.card (Shape n n) := by
    calc Module.finrank ℝ V
        ≤ Module.finrank ℝ (Shape n n → ℝ) := LinearMap.finrank_le_finrank_of_injective hψ_inj
      _ = Fintype.card (Shape n n) := Module.finrank_pi ℝ
  let u : Shape n n → V := fun a => ⟨schurChar n n a, schurChar_conj n n a⟩
  have hu_li : LinearIndependent ℝ u := by
    rw [Fintype.linearIndependent_iff]
    intro c hc a
    have hval : (∑ b : Shape n n, c b • schurChar n n b) = 0 := by
      have := congrArg Subtype.val hc
      simpa [u] using this
    have hip : ipPerm n (∑ b : Shape n n, c b • schurChar n n b) (schurChar n n a) = 0 := by
      rw [hval]; simp [ipPerm]
    have hlin : ipPerm n (∑ b : Shape n n, c b • schurChar n n b) (schurChar n n a) = c a := by
      unfold ipPerm
      simp_rw [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
      rw [Finset.sum_comm, Finset.mul_sum]
      have hterm : ∀ b : Shape n n,
          (1 / (n.factorial : ℝ)) * ∑ σ : G n, c b * schurChar n n b σ * schurChar n n a σ =
          c b * ipPerm n (schurChar n n b) (schurChar n n a) := by
        intro b
        unfold ipPerm
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun σ _ => by ring
      simp_rw [hterm, schurChar_orthonormal]
      rw [Finset.sum_eq_single a]
      · simp
      · intro b _ hba; simp [hba]
      · intro h'; exact absurd (Finset.mem_univ a) h'
    rw [hlin] at hip
    exact hip
  have hcard_le : Fintype.card (Shape n n) ≤ Module.finrank ℝ V :=
    LinearIndependent.fintype_card_le_finrank hu_li
  have hfin_eq : Module.finrank ℝ V = Fintype.card (Shape n n) := le_antisymm hfin_le hcard_le
  have : Nonempty (Shape n n) := ⟨shapeOf 1⟩
  let bV : Module.Basis (Shape n n) ℝ V :=
    basisOfLinearIndependentOfCardEqFinrank hu_li hfin_eq.symm
  have hf_mem : (⟨f, hf⟩ : V) = ∑ a : Shape n n, (bV.repr ⟨f, hf⟩ a) • u a := by
    conv_lhs => rw [← bV.sum_repr ⟨f, hf⟩]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp [bV]
  have hf_eq : f = ∑ a : Shape n n, (bV.repr ⟨f, hf⟩ a) • schurChar n n a := by
    have := congrArg Subtype.val hf_mem
    simpa [u] using this
  have hcoord : ∀ a : Shape n n, bV.repr ⟨f, hf⟩ a = ipPerm n f (schurChar n n a) := by
    intro a
    conv_rhs => rw [hf_eq]
    unfold ipPerm
    simp_rw [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
    rw [Finset.sum_comm, Finset.mul_sum]
    have hterm : ∀ b : Shape n n,
        (1 / (n.factorial : ℝ)) *
          ∑ σ : G n, bV.repr ⟨f, hf⟩ b * schurChar n n b σ * schurChar n n a σ =
        bV.repr ⟨f, hf⟩ b * ipPerm n (schurChar n n b) (schurChar n n a) := by
      intro b; unfold ipPerm
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun σ _ => by ring
    simp_rw [hterm, schurChar_orthonormal]
    rw [Finset.sum_eq_single a]
    · simp
    · intro b _ hba; simp [hba]
    · intro h'; exact absurd (Finset.mem_univ a) h'
  conv_lhs => rw [hf_eq]
  refine Finset.sum_congr rfl fun a _ => by rw [hcoord a]

def trivShape (n : ℕ) (hn : 1 ≤ n) : Shape n n :=
  ⟨fun i : Fin n => if i.1 = 0 then n else 0,
   by
     intro i j hij
     dsimp only
     split_ifs with h1 h2 h2
     · exact le_rfl
     · omega
     · exact Nat.zero_le _
     · exact le_rfl,
   by
     let i0 : Fin n := ⟨0, hn⟩
     rw [Finset.sum_eq_single i0]
     · simp [i0]
     · intro j _ hj; have : j.1 ≠ 0 := fun h0 => hj (Fin.ext h0); simp [this]
     · intro h; exact absurd (Finset.mem_univ i0) h⟩

lemma mExp_trivShape (n : ℕ) (hn : 1 ≤ n) : mExp (trivShape n hn) = hookExp n n := by
  funext j; rfl

lemma ipPerm_one_schurChar (n : ℕ) (hn : 1 ≤ n) (a : Shape n n) :
    ipPerm n (fun _ => 1) (schurChar n n a) = if a = trivShape n hn then 1 else 0 := by
  unfold ipPerm schurChar
  simp only [one_mul]
  have hlin : (1 / (n.factorial : ℝ)) * ∑ σ : G n, (Δpoly n * Ppoly n σ).coeff (toFinsupp (mExp a)) =
      (Δpoly n * hPoly n n).coeff (toFinsupp (mExp a)) := by
    conv_rhs => rw [hPoly, mul_smul_comm, MvPolynomial.coeff_smul, smul_eq_mul, Finset.mul_sum,
      MvPolynomial.coeff_sum]
  rw [hlin, Δpoly_mul_hPoly hn n, ← mExp_trivShape n hn, coeff_aPoly_mExp]
  by_cases h : a = trivShape n hn <;> simp [h, eq_comm]

lemma schurChar_triv (n : ℕ) (hn : 1 ≤ n) (σ : G n) :
    schurChar n n (trivShape n hn) σ = 1 := by
  have h1 := schurChar_complete n (fun _ => 1) (fun _ _ => rfl)
  have h2 := congrFun h1 σ
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h2
  simp_rw [ipPerm_one_schurChar n hn] at h2
  rw [Finset.sum_eq_single (trivShape n hn)] at h2
  · simpa using h2.symm
  · intro a _ ha; simp [ha]
  · intro h; exact absurd (Finset.mem_univ _) h

end TothP1B
