import Conjectures.LanglandsBridges.E6TwoArmReducedStrata.Common
import Conjectures.LanglandsBridges.E6TwoArmReducedStrata.Arms
import Conjectures.LanglandsBridges.E6TwoArmReducedStrata.Mix
import Conjectures.LanglandsBridges.E6TwoArmReducedStrata.Orders
import Conjectures.LanglandsBridges.E6TwoArmReducedStrata.Congruence
import Conjectures.LanglandsBridges.E6TwoArmReducedStrata.Compatible

noncomputable section
open scoped Classical
open Polynomial
namespace ETS

variable {k : Type} [Field k] {a b s : ℕ} {u y v z p q h : Pol k}

private theorem cut_bounds (ha : b ≤ a) (hl : lo b ≤ s) (hs : s ≤ 2*b) :
    min (2*a) (max 2 ((2*a+s+2)/3)) ≤ cut a b s ∧
    max 2 b ≤ max 2 ((2*a+s+2)/3) ∧ min (2*b) (max 2 b) ≤ s := by
  unfold lo at hl
  unfold cut
  split_ifs at * <;> omega

-- A polynomial supported in degrees below a has no terms left once the
-- required divisibility reaches a. This also treats a zero-length arm.
private theorem enough_of_small (hp : Small a p) (hd : X ^ (min a b) ∣ p) :
    X ^ b ∣ p := by
  rw [X_pow_dvd_iff] at hd ⊢
  intro j hj
  by_cases h : j < a
  · exact hd j (lt_min h hj)
  · exact hp j (not_lt.mp h)

private theorem lead_bound (hp : lead (2*b) s p) (ha : a ≤ 2*b) (hd : X ^ a ∣ p) :
    a ≤ s := by
  by_contra! h
  exact hp.2 (h.trans_le ha) (X_pow_dvd_iff.mp hd _ h)

-- When s is below b, the equation forces p to vanish through degree s.
-- Removing p * (p + q) from the compatibility relation then forces the
-- same vanishing for q, contradicting the prescribed leading term.
private theorem lead_compat (hp : lead (2*b) s (p+q))
    (hc : X ^ (2*b) ∣ p^2 + p*q + q^2)
    (hu : s < b → X ^ (s+1) ∣ p) : b ≤ s := by
  by_contra! h
  have hd := hu h
  have hq : X ^ s ∣ q := by
    have hp' : X ^ s ∣ p := (pow_dvd_pow X (Nat.le_succ s)).trans hd
    simpa only [add_sub_cancel_left] using dvd_sub hp.1 hp'
  have hq2 : X ^ (2*s+1) ∣ q^2 := by
    have hs : X ^ (2*s+1) ∣ p^2 + p*q + q^2 := (pow_dvd_pow X (by omega)).trans hc
    have hprod := mul_dvd_mul hd hp.1
    rw [← pow_add, show s + 1 + s = 2*s+1 by omega, mul_add, ← sq] at hprod
    simpa only [add_sub_cancel_left] using dvd_sub hs hprod
  have hq' : X ^ (s+1) ∣ q := by
    obtain ⟨r, hr⟩ := hq
    rw [hr, mul_pow, ← pow_mul, Nat.mul_comm 2 s, pow_succ,
      mul_dvd_mul_iff_left (pow_ne_zero _ X_ne_zero)] at hq2
    rw [hr, pow_succ]
    exact mul_dvd_mul (dvd_refl _) (prime_X.dvd_of_dvd_pow hq2)
  exact hp.2 (by omega) (X_pow_dvd_iff.mp (dvd_add hd hq') _ (Nat.lt_succ_self s))

theorem shift_numer_dvd (hd : X^(2*a+s) ∣ numer u y) :
    X^s ∣ shift (2*a) (numer u y) := by
  rw [X_pow_dvd_iff] at hd ⊢
  intro j hj
  rw [coeff_shift]
  exact hd _ (Nat.add_lt_add_left hj _)

theorem eqn_iff (hu : ordOk a u y) (b : ℕ) (v z h : Pol k) :
    eqn a b u y v z h ↔
      Cong (2*b) ((mix y u + mix z v)*h) (shift (2*a) (numer u y)) := by
  have hn : X ^ (2*a) ∣ numer u y := by
    rw [numer_dvd hu.lower]
    exact (pow_dvd_pow X (le_max_right 2 _)).trans ((ordOk_iff _ _ _).mp hu)
  have hm : X ^ (2*a) * shift (2*a) (numer u y) = numer u y := by
    obtain ⟨r, hr⟩ := hn
    rw [hr, shift, mul_divByMonic_cancel_left _ (monic_X_pow _)]
  have he (p : Pol k) : X ^ (2*a) * p - numer u y =
      X ^ (2*a) * (p - shift (2*a) (numer u y)) := by
    rw [mul_sub, hm]
  rw [eqn, Cong, Cong, Nat.mul_add, pow_add, he, mul_dvd_mul_iff_left (pow_ne_zero _ X_ne_zero)]

variable [CharP k 2]

theorem ord_forced (ha : b ≤ a) (hu : ordOk a u y) (hv : ordOk b v z)
    (hc : compat b u y v z) (he : eqn a b u y v z h) (hs : s ≤ 2*b)
    (hp : lead (2*b) s (mix y u + mix z v)) :
    lo b ≤ s ∧ X^(cut a b s) ∣ mix y u := by
  have hn : X ^ (2*a+s) ∣ numer u y := by
    unfold eqn at he
    apply (he.mono (show 2*a+s ≤ 2*(a+b) by omega)).dvd_iff.mp
    rw [pow_add]
    exact mul_dvd_mul (dvd_refl _) (dvd_mul_of_dvd_left hp.1 h)
  have hd := (numer_dvd hu.lower _).mp hn
  by_cases hb : b = 0
  · rw [lo, ite_eq_left hb, cut, ite_eq_left hb]
    exact ⟨Nat.zero_le _, (pow_dvd_pow X (min_le_right _ _)).trans ((ordOk_iff _ _ _).mp hu)⟩
  rw [lo, ite_eq_right hb, cut, ite_eq_right hb]
  refine ⟨max_le ?_ ?_, hd⟩
  · exact lead_bound hp (by omega) (dvd_add hu.lower hv.lower)
  · apply lead_compat hp (compat_necessary ha hu hv hc)
    intro hsb
    exact (pow_dvd_pow X (by omega)).trans hd

theorem ord_enough (ha : b ≤ a) (hl : lo b ≤ s) (hs : s ≤ 2*b)
    (hu : Small a u) (hy : Small a y) (hv : Small b v) (hz : Small b z)
    (hd : X^(cut a b s) ∣ mix y u) (hp : X^s ∣ mix y u + mix z v) :
    ordOk a u y ∧ ordOk b v z ∧ compat b u y v z ∧ X^(2*a+s) ∣ numer u y := by
  obtain ⟨hcut, hleft, hright⟩ := cut_bounds ha hl hs
  have hU : X ^ (max 2 ((2*a+s+2)/3)) ∣ mix y u :=
    enough_of_small ((small_mix a y u).mpr ⟨hy,hu⟩) ((pow_dvd_pow X hcut).trans hd)
  have hU' : X ^ (max 2 b) ∣ mix y u := (pow_dvd_pow X hleft).trans hU
  have hV : X ^ (max 2 b) ∣ mix z v := by
    apply enough_of_small ((small_mix b z v).mpr ⟨hz,hv⟩)
    have hsum := (pow_dvd_pow X hright).trans hp
    have hu' := (pow_dvd_pow X (min_le_right (2*b) _)).trans hU'
    simpa only [add_sub_cancel_left] using dvd_sub hsum hu'
  have hout : ordOk a u y := by
    rw [ordOk_iff]
    exact (pow_dvd_pow X (by omega)).trans hU
  refine ⟨hout, ?_, compat_sufficient hU' hV, ?_⟩
  · rw [ordOk_iff]
    exact (pow_dvd_pow X (by omega)).trans hV
  · rw [numer_dvd hout.lower]
    exact (pow_dvd_pow X (le_max_right 2 _)).trans hU

end ETS
