import Conjectures.LanglandsBridges.E6TwoArmReducedStrata.Common

noncomputable section
open scoped Classical
open Polynomial
namespace ETS

variable {k : Type} [Field k] {m n : ℕ} {p : Pol k}

theorem coeff_pack (n : ℕ) (v : ℕ → k) (j : ℕ) :
    (pack n v).coeff j = if j < n then v j else 0 := by
  simp only [pack, finsetSum_coeff, coeff_C_mul_X_pow, Finset.sum_ite_eq, Finset.mem_range]

theorem coeff_trunc (n : ℕ) (p : Pol k) (j : ℕ) :
    (trunc n p).coeff j = if j < n then p.coeff j else 0 :=
  coeff_pack n p.coeff j

theorem small_pack (n : ℕ) (v : ℕ → k) : Small n (pack n v) := by
  intro j hj
  rw [coeff_pack, ite_eq_right (not_lt.mpr hj)]

theorem small_trunc (n : ℕ) (p : Pol k) : Small n (trunc n p) :=
  small_pack n p.coeff

theorem Small.trunc_eq (h : Small n p) : trunc n p = p := by
  ext j
  rw [coeff_trunc]
  exact ite_eq_left_iff.mpr (fun hj => (h j (not_lt.mp hj)).symm)

theorem trunc_eq_modByMonic (n : ℕ) (p : Pol k) :
    trunc n p = Polynomial.modByMonic p (X ^ n) := by
  ext j
  rcases lt_or_ge j n with hj | hj
  · have h := congrArg (fun q : Pol k => q.coeff j) (modByMonic_add_div p (X ^ n))
    simp only [coeff_add, coeff_X_pow_mul', ite_eq_right (not_le.mpr hj), add_zero] at h
    rw [coeff_trunc, ite_eq_left hj]
    exact h.symm
  · have hd := degree_modByMonic_lt p (monic_X_pow n)
    rw [degree_X_pow] at hd
    rw [small_trunc n p j hj]
    exact (coeff_eq_zero_of_degree_lt (hd.trans_le (by exact_mod_cast hj))).symm

theorem trunc_shift (n : ℕ) (p : Pol k) : trunc n p + X ^ n * shift n p = p := by
  rw [trunc_eq_modByMonic]
  exact modByMonic_add_div p (X ^ n)

theorem coeff_shift (n : ℕ) (p : Pol k) (j : ℕ) :
    (shift n p).coeff j = p.coeff (n + j) := by
  have h := congrArg (fun q : Pol k => q.coeff (j + n)) (trunc_shift n p)
  simp only [coeff_add, small_trunc n p _ (Nat.le_add_left _ _), coeff_X_pow_mul,
    zero_add] at h
  rw [Nat.add_comm n j]
  exact h

theorem Small.shift (h : Small (m + n) p) : Small n (shift m p) := by
  intro j hj
  rw [coeff_shift]
  exact h _ (Nat.add_le_add_left hj m)

theorem congr_iff (n : ℕ) (p q : Pol k) :
    Cong n p q ↔ ∀ j < n, p.coeff j = q.coeff j := by
  simp only [Cong, X_pow_dvd_iff, coeff_sub, sub_eq_zero]

theorem cong_trunc (n : ℕ) (p : Pol k) : Cong n (trunc n p) p := by
  rw [congr_iff]
  intro j hj
  rw [coeff_trunc, ite_eq_left hj]

theorem congr_trunc_iff (n : ℕ) (p q : Pol k) :
    Cong n p q ↔ trunc n p = trunc n q := by
  rw [congr_iff]
  constructor
  · intro h
    ext j
    rw [coeff_trunc, coeff_trunc]
    split
    · exact h j ‹j < n›
    · rfl
  · intro h j hj
    have he := congrArg (fun v : Pol k => v.coeff j) h
    simpa only [coeff_trunc, ite_eq_left hj] using he

end ETS
