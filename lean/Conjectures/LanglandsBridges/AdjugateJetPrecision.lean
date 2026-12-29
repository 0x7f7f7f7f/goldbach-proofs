import Mathlib

open Matrix

theorem Conjectures.LanglandsBridges.AdjugateJetPrecision : (
by
  classical
  exact
    ∀ (R : Type) [CommRing R] [IsDomain R] (n e h : ℕ) (t u : R)
      (A : Matrix (Fin n) (Fin n) R),
      h ≤ e → Prime t → ¬ (t ∣ u) → A.det = t ^ e * u →
        ((∀ (r : ℕ) (x : Fin n → R),
          (∀ i, t ^ (h + r) ∣ (A.mulVec x) i) → ∀ i, t ^ r ∣ x i) ↔
         (∀ i j, t ^ (e - h) ∣ A.adjugate i j))
) := by
  classical
  intro R _ _ n e h t u A he ht hu hdet
  constructor
  · intro H i j
    apply H (e-h) (fun k => A.adjugate k j) _ i
    intro k
    rw [Nat.add_sub_of_le he]
    change t^e ∣ (A * A.adjugate) k j
    rw [mul_adjugate,hdet]
    change t^e ∣ t^e*u*(1 : Matrix (Fin n) (Fin n) R) k j
    exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
  · intro H r x hx i
    have hh : t^(e+r) ∣ (A.adjugate *ᵥ (A *ᵥ x)) i := by
      change t^(e+r) ∣ ∑ j, A.adjugate i j * (A *ᵥ x) j
      rw [show e+r=e-h+(h+r) by omega,pow_add]
      exact Finset.dvd_sum (fun j _ => mul_dvd_mul (H i j) (hx j))
    rw [mulVec_mulVec,adjugate_mul,smul_mulVec,one_mulVec,Pi.smul_apply,
      smul_eq_mul,hdet,pow_add,mul_assoc] at hh
    exact ht.pow_dvd_of_dvd_mul_left _ hu ((mul_dvd_mul_iff_left (pow_ne_zero e ht.ne_zero)).mp hh)

