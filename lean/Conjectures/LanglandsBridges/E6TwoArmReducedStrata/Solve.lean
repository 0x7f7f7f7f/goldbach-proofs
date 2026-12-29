import Conjectures.LanglandsBridges.E6TwoArmReducedStrata.PolyReg

noncomputable section
open scoped Classical
open Polynomial
namespace ETS

variable {k I : Type} [Field k] {N s : ℕ} {p q w : Pol k}

-- Each term uses the reciprocal of the constant coefficient. The empty sum uses none.
private def invMod (m : ℕ) (p : Pol k) : Pol k :=
  ∑ i ∈ Finset.range m, C ((p.coeff 0)⁻¹) * (1 - p * C ((p.coeff 0)⁻¹)) ^ i

-- The two summands supply the determined lower coefficients and the prescribed upper ones.
def sol (N s : ℕ) (p q w : Pol k) : Pol k :=
  trunc (N - s) (invMod (N - s) (shift s p) * shift s q) + X ^ (N - s) * trunc s w

private theorem invMod_spec (m : ℕ) (p : Pol k) (h : 0 < m → p.coeff 0 ≠ 0) :
    Cong m (p * invMod m p) 1 := by
  by_cases hm : m = 0
  · simp [Cong, hm]
  let u := 1 - p * C ((p.coeff 0)⁻¹)
  have hd : X ∣ u := by
    rw [X_dvd_iff]
    unfold u
    rw [coeff_sub, AddMonoidAlgebra.coeff_one_zero, coeff_mul_C, mul_inv_cancel₀ (h (by omega)), sub_self]
  have he : p * invMod m p = 1 - u ^ m := by
    rw [invMod, ← Finset.mul_sum, ← mul_assoc]
    have hu : p * C ((p.coeff 0)⁻¹) = 1 - u := (sub_sub_cancel _ _).symm
    change p * C ((p.coeff 0)⁻¹) * (∑ i ∈ Finset.range m, u ^ i) = 1 - u ^ m
    rw [hu, mul_neg_geom_sum]
  rw [Cong, he, sub_right_comm, sub_self, zero_sub, dvd_neg]
  exact pow_dvd_pow_of_dvd hd m

private theorem cong_lower (hs : s ≤ N) (hp : X ^ s ∣ p) (hq : X ^ s ∣ q) (r : Pol k) :
    Cong N (p * r) q ↔ Cong (N - s) (shift s p * r) (shift s q) := by
  have hf {u : Pol k} (h : X ^ s ∣ u) : X ^ s * shift s u = u := by
    obtain ⟨v, rfl⟩ := h
    rw [shift, mul_divByMonic_cancel_left _ (monic_X_pow _)]
  have hx : (X : Pol k) ^ N = X ^ s * X ^ (N - s) := by
    rw [← pow_add, Nat.add_sub_of_le hs]
  have he : p * r - q = X ^ s * (shift s p * r - shift s q) := by
    rw [mul_sub, ← mul_assoc, hf hp, hf hq]
  rw [Cong, hx, he, mul_dvd_mul_iff_left (pow_ne_zero s X_ne_zero)]
  rfl

private theorem cong_low_iff (hs : s ≤ N) (hp : X ^ s ∣ p)
    (hlead : s < N → p.coeff s ≠ 0) (hq : X ^ s ∣ q) (r : Pol k) :
    Cong N (p * r) q ↔ Cong (N - s) r (invMod (N - s) (shift s p) * shift s q) := by
  rw [cong_lower hs hp hq]
  let a := shift s p
  let b := shift s q
  let t := invMod (N - s) a
  have hi : X ^ (N - s) ∣ a * t - 1 := by
    apply invMod_spec
    intro hm
    unfold a
    rw [coeff_shift, Nat.add_zero]
    exact hlead (by omega)
  change X ^ (N - s) ∣ a * r - b ↔ X ^ (N - s) ∣ r - t * b
  constructor
  · intro h
    rw [show r - t * b = t * (a * r - b) - (a * t - 1) * r by ring]
    exact dvd_sub (dvd_mul_of_dvd_right h _) (dvd_mul_of_dvd_left hi _)
  · intro h
    rw [show a * r - b = a * (r - t * b) + (a * t - 1) * b by ring]
    exact dvd_add (dvd_mul_of_dvd_right h _) (dvd_mul_of_dvd_left hi _)

theorem sol_spec (hs : s ≤ N) (hp : X ^ s ∣ p) (hlead : s < N → p.coeff s ≠ 0)
    (hq : X ^ s ∣ q) (hw : Small s w) :
    Small N (sol N s p q w) ∧ Cong N (p * sol N s p q w) q ∧
      shift (N - s) (sol N s p q w) = w := by
  rw [sol, hw.trunc_eq, cong_low_iff hs hp hlead hq]
  refine ⟨?_, ?_, ?_⟩
  · intro j hj
    rw [coeff_add, small_trunc _ _ j (by omega), zero_add, coeff_X_pow_mul',
      ite_eq_left (by omega), hw _ (by omega)]
  · rw [congr_iff]
    intro j hj
    rw [coeff_add, coeff_trunc, ite_eq_left hj, coeff_X_pow_mul',
      ite_eq_right (not_le.mpr hj), add_zero]
  · ext j
    rw [coeff_shift, coeff_add, small_trunc _ _ _ (by omega), zero_add,
      Nat.add_comm (N - s) j, coeff_X_pow_mul]

theorem sol_unique (hs : s ≤ N) (hp : X ^ s ∣ p) (hlead : s < N → p.coeff s ≠ 0)
    (r : Pol k) (hr : Small N r) (he : Cong N (p * r) q) :
    sol N s p q (shift (N - s) r) = r := by
  have hd : X ^ s ∣ p * r - q := dvd_trans (pow_dvd_pow X hs) he
  have hq : X ^ s ∣ q := by
    simpa only [sub_sub_cancel] using dvd_sub (dvd_mul_of_dvd_left hp r) hd
  have ht := (congr_trunc_iff _ _ _).mp ((cong_low_iff hs hp hlead hq r).mp he)
  have hh : Small s (shift (N - s) r) := by
    apply Small.shift
    rwa [Nat.sub_add_cancel hs]
  rw [sol, ← ht, hh.trunc_eq, trunc_shift]

theorem sol_reg {F G H : (I → k) → Pol k} {S : Set (I → k)}
    (hs : s ≤ N) (hF : Preg S F) (hG : Preg S G) (hH : Preg S H)
    (h : ∀ x ∈ S, s < N → (F x).coeff s ≠ 0) :
    Preg S (fun x => sol N s (F x) (G x) (H x)) := by
  have hi : Preg S (fun x => invMod (N - s) (shift s (F x))) := by
    refine Preg.sum (Finset.range (N - s)) (fun i x =>
      C (((shift s (F x)).coeff 0)⁻¹) *
      (1 - shift s (F x) * C (((shift s (F x)).coeff 0)⁻¹)) ^ i) ?_
    intro i hi
    have hlt : s < N := lt_of_le_of_ne hs (fun e => by simp [e] at hi)
    have hc : Preg S (fun x => C (((shift s (F x)).coeff 0)⁻¹)) := by
      apply Preg.of_reg
      apply reg.inv ((hF.shift s).coeff 0)
      intro x hx
      rw [coeff_shift, Nat.add_zero]
      exact h x hx hlt
    exact hc.mul (((Preg.const S 1).sub ((hF.shift s).mul hc)).pow i)
  exact ((hi.mul (hG.shift s)).trunc (N - s)).add
    ((Preg.const S (X ^ (N - s))).mul (hH.trunc s))

end ETS
