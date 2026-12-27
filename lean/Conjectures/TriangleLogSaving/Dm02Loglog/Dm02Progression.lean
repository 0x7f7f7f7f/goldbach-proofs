import Conjectures.TriangleLogSaving.Dm02Loglog.Dm02Reduced
import Conjectures.TriangleLogSaving.Dm02Loglog.Dm02CoprimeMass

/-! 同一等差数列上的多模数计数。把约化模数的全部正因子各保留一次。 -/

open Finset Polynomial
namespace DM02
noncomputable section

variable {D M d i j : ℕ}

def apOrders (D M : ℕ) := (Icc 1 D).biUnion fun d => (reduceMod M d).divisors

def apDegree (D M : ℕ) := ∑ q ∈ apOrders D M, q.totient

def apPolynomial (D M : ℕ) : ℝ[X] := ∏ q ∈ apOrders D M, cyclotomic q ℝ

theorem reduced_pos (M : ℕ) (hd : 0 < d) : 0 < reduceMod M d :=
  Nat.div_pos (Nat.le_of_dvd hd (Nat.gcd_dvd_left d M)) (Nat.gcd_pos_of_pos_left _ hd)

theorem reduce_mod_eq (M a i j : ℕ) (hd : 0 < d) :
    (a+M*i) % d = (a+M*j) % d ↔ i % reduceMod M d = j % reduceMod M d := by
  let g := d.gcd M
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ hd
  have hd' : g*(d/g) = d := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  have hm' : g*(M/g) = M := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
  have h (i j : ℕ) : M*i ≡ M*j [MOD d] ↔ M/g*i ≡ M/g*j [MOD d/g] := by
    constructor
    · intro h
      apply Nat.ModEq.mul_left_cancel' hg.ne'
      rw [hd',← mul_assoc,← mul_assoc,hm']
      exact h
    · intro h
      have hh := h.mul_left' g
      rwa [hd',← mul_assoc,← mul_assoc,hm'] at hh
  exact ⟨fun H => Nat.ModEq.cancel_left_of_coprime (Nat.coprime_div_gcd_div_gcd hg)
    ((h i j).mp (Nat.ModEq.add_left_cancel' a H)),
    fun H => Nat.ModEq.add_left a ((h i j).mpr (Nat.ModEq.mul_left _ H))⟩

theorem ap_degree (D M : ℕ) : (apPolynomial D M).natDegree = apDegree D M := by
  rw [apPolynomial,natDegree_prod_of_monic _ _ (fun q _ => cyclotomic.monic q ℝ)]
  simp only [apDegree,natDegree_cyclotomic]

theorem ap_monic (D M : ℕ) : (apPolynomial D M).Monic :=
  monic_prod_of_monic _ _ (fun q _ => cyclotomic.monic q ℝ)

theorem ap_degree_lower (D M : ℕ) : coprimeRank D M ≤ apDegree D M := by
  apply sum_le_sum_of_subset
  intro q hq
  obtain ⟨h,hm⟩ := mem_filter.mp hq
  apply mem_biUnion.mpr
  refine ⟨q,h,?_⟩
  rw [reduceMod,show q.gcd M = 1 from hm.symm,Nat.div_one]
  exact Nat.mem_divisors.mpr ⟨dvd_rfl,ne_of_gt (show 0 < q from (mem_Icc.mp h).1)⟩

theorem ap_dvd_iff {P : ℝ[X]} : apPolynomial D M ∣ P ↔
    ∀ d ∈ Icc 1 D, X^(reduceMod M d)-1 ∣ P := by
  constructor
  · intro h d hd
    apply dvd_trans _ h
    rw [← prod_cyclotomic_eq_X_pow_sub_one (reduced_pos M (mem_Icc.mp hd).1) ℝ]
    apply prod_dvd_prod_of_subset
    exact fun _ hu => mem_biUnion.mpr ⟨d,hd,hu⟩
  · intro h
    apply Finset.prod_dvd_of_coprime
    · intro x _ y _ hxy
      have hh := (cyclotomic.isCoprime_rat hxy).map (mapRingHom (algebraMap ℚ ℝ))
      simpa only [coe_mapRingHom,map_cyclotomic] using hh
    · intro q hq
      obtain ⟨d,hd,hqd⟩ := mem_biUnion.mp hq
      have he := h d hd
      rw [← prod_cyclotomic_eq_X_pow_sub_one (reduced_pos M (mem_Icc.mp hd).1) ℝ] at he
      exact (dvd_prod_of_mem (fun q => cyclotomic q ℝ) hqd).trans he

theorem ap_mod_power (i : ℕ) (hd : 0 < d) :
    (X:ℝ[X])^i %ₘ (X^d-1) = X^(i % d) := by
  have hh := monic_X_pow_sub_one (R:=ℝ) hd.ne'
  have h : (X^d-1:ℝ[X]) ∣ X^i-X^(i % d) := by
    have hw : (X^d-1:ℝ[X]) ∣ (X^d)^(i/d)-1 := by
      simpa using sub_dvd_pow_sub_pow (X^d : ℝ[X]) 1 (i/d)
    have h' := dvd_mul_of_dvd_right hw ((X:ℝ[X])^(i % d))
    rwa [mul_sub,← pow_mul,← pow_add,Nat.mod_add_div,mul_one] at h'
  rw [modByMonic_eq_of_dvd_sub hh h]
  apply (modByMonic_eq_self_iff hh).mpr
  rw [degree_X_pow,degree_eq_natDegree hh.ne_zero]
  have he : (X^d-1:ℝ[X]).natDegree = d := by simpa using (natDegree_X_pow_sub_C (n:=d) (1:ℝ))
  rw [he]
  exact_mod_cast Nat.mod_lt _ hd

end
end DM02
