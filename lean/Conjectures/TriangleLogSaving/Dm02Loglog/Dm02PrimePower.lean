import Conjectures.TriangleLogSaving.Dm02Loglog.Dm02Moments

/-! 利用素数特征下的 Frobenius 等式细分余类，并保留幂和的整除信息。 -/

open Finset Polynomial
namespace DM02
noncomputable section

variable {p Q d u j L K : ℕ} {A B : Finset ℕ}

def wrap (A : Finset ℕ) (j d : ℕ) : ℤ[X] :=
  ∑ a ∈ A, C ((a:ℤ)^j) * X^(a % d)

theorem wrap_coeff (A : Finset ℕ) (j d r : ℕ) :
    (wrap A j d).coeff r = (mass (fibre A d r) j : ℤ) := by
  simp only [wrap, mass, fibre, finsetSum_coeff, coeff_C_mul_X_pow,
    sum_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_pow, Nat.cast_zero, eq_comm (a := r)]

theorem series_rem (A : Finset ℕ) (j : ℕ) (hd : 0 < d) :
    series A j %ₘ (X^d-1) = wrap A j d := by
  have hv : X^d - 1 ∣ series A j - wrap A j d := by
    unfold series wrap
    rw [← sum_sub_distrib]
    apply Finset.dvd_sum
    intro a _
    rw [← mul_sub]
    apply dvd_mul_of_dvd_right
    have h : (X^d-1 : ℤ[X]) ∣ (X^d)^(a/d)-1 := by
      simpa only [one_pow] using sub_dvd_pow_sub_pow (X^d : ℤ[X]) 1 (a/d)
    convert dvd_mul_of_dvd_right h ((X : ℤ[X])^(a % d)) using 1
    rw [mul_sub, ← pow_mul, ← pow_add, Nat.mod_add_div, mul_one]
  have hdeg : (wrap A j d).natDegree ≤ d - 1 := by
    refine natDegree_sum_le_of_forall_le _ _ fun a _ => ?_
    apply (natDegree_C_mul_le _ _).trans
    rw [natDegree_X_pow]
    exact Nat.le_sub_one_of_lt (Nat.mod_lt a hd)
  have hm := monic_X_pow_sub_one (R := ℤ) hd.ne'
  rw [modByMonic_eq_of_dvd_sub hm hv]
  apply (modByMonic_eq_self_iff hm).mpr
  have hx : (X^d-1 : ℤ[X]).degree = d := by
    simpa only [map_one] using degree_X_pow_sub_C hd (1:ℤ)
  rw [hx]
  exact degree_le_natDegree.trans_lt (by exact_mod_cast (show (wrap A j d).natDegree < d by omega))

theorem frobenius_lift (hp : p.Prime) (a : ℕ) :
    ∃ H : ℤ[X], (X-1)^(p^a) - (X^(p^a)-1) = C (p:ℤ) * H := by
  let _ : Fact p.Prime := ⟨hp⟩
  change C (p:ℤ) ∣ (X-1)^(p^a) - (X^(p^a)-1)
  rw [C_dvd_iff_dvd_coeff]
  intro i
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp
  let f := Int.castRingHom (ZMod p)
  change f _ = 0
  rw [← coeff_map]
  simp only [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_one,
    Polynomial.map_X, sub_pow_char_pow (p := p), one_pow, sub_self, coeff_zero]

theorem rem_divisible (hp : p.Prime) (a : ℕ) {F : ℤ[X]}
    (hf : (X-1)^(p^a*L) ∣ F) :
    C ((p:ℤ)^L) ∣ F %ₘ (X^(p^a)-1) := by
  obtain ⟨H,hH⟩ := frobenius_lift hp a
  rw [pow_mul] at hf
  obtain ⟨G,rfl⟩ := hf
  let M := (X^(p^a)-1 : ℤ[X])
  have hm : M.Monic := monic_X_pow_sub_one (pow_ne_zero _ hp.ne_zero)
  have h1 : M ∣ (X-1)^(p^a) - C (p:ℤ) * H := by
    rw [← hH, sub_sub_cancel]
  have hv := h1.trans (sub_dvd_pow_sub_pow _ _ L)
  have hg : M ∣ ((X-1)^(p^a))^L * G - (C (p:ℤ)*H)^L * G := by
    rw [← sub_mul]
    exact dvd_mul_of_dvd_left hv G
  rw [modByMonic_eq_of_dvd_sub hm hg, mul_pow, ← map_pow, mul_assoc, ← smul_eq_C_mul,
    smul_modByMonic, smul_eq_C_mul]
  exact dvd_mul_right _ _

/-- 从前 K 个幂和相等推出每个素数幂余类里的高精度同余。 -/
theorem prime_power_step (hp : p.Prime) (a r : ℕ) (h : ∀ i < K, mass A i = mass B i)
    (ht : j+p^a*L ≤ K) :
    mass (fibre A (p^a) r) j ≡ mass (fibre B (p^a) r) j [MOD p^L] := by
  have hf := rem_divisible hp a (shifted_dvd (A:=B) (B:=A)
    (fun i hi => (h i hi).symm) ht)
  rw [diff, sub_modByMonic, series_rem B j (pow_pos hp.pos _),
    series_rem A j (pow_pos hp.pos _), C_dvd_iff_dvd_coeff] at hf
  specialize hf r
  rw [coeff_sub, wrap_coeff, wrap_coeff] at hf
  rw [Nat.modEq_iff_dvd, Nat.cast_pow]
  exact hf

theorem fibre_crt (A : Finset ℕ) (hc : Q.Coprime u) (r : ℕ) :
    fibre A (Q*u) (r % (Q*u)) = fibre (fibre A u (r % u)) Q (r % Q) := by
  ext x
  simp only [fibre, mem_filter]
  change (x ∈ A ∧ x ≡ r [MOD Q*u]) ↔ ((x ∈ A ∧ x ≡ r [MOD u]) ∧ x ≡ r [MOD Q])
  rw [← Nat.modEq_and_modEq_iff_modEq_mul hc]
  tauto

theorem split_power (hp : p.Prime) (a r : ℕ) (hc : (p^a).Coprime u)
    (h : ∀ i < K, mass (fibre A u (r % u)) i = mass (fibre B u (r % u)) i)
    (ht : j+p^a*L ≤ K) :
    mass (fibre A (p^a*u) (r % (p^a*u))) j ≡
      mass (fibre B (p^a*u) (r % (p^a*u))) j [MOD p^L] := by
  rw [fibre_crt A hc, fibre_crt B hc]
  exact prime_power_step hp a _ h ht

end
end DM02
