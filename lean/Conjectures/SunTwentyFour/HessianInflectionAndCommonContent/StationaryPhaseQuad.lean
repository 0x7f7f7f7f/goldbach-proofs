import Mathlib
import Conjectures.SunTwentyFour.HessianInflectionAndCommonContent.CommonDefs
import Conjectures.SunTwentyFour.HessianInflectionAndCommonContent.HenselContent
import Conjectures.SunTwentyFour.LowDenominatorPruningAndShellAssembly.Family
import Conjectures.SunTwentyFour.LowDenominatorPruningAndShellAssembly.FamilyProof
import Conjectures.SunTwentyFour.LowDenominatorPruningAndShellAssembly.Kernel

/-!
# Prime bound (`k = 1`), 1D quadratic stationary phase, and tangent-normal parametrization

Provides:
- `Kd_prime_primitive_bound`: uniform `k = 1` bound `‖Kd p N h‖ ≤ 2^j` via
  `SunLow.prime_of_families SunLow.familyGoal`.
- `sum_eC_linear_eq_zero`, `norm_quad_gauss_sum_le`: elementary additive orthogonality
  and complete quadratic Gauss sum `≤ √p`.
- `card_stationary_mod_p_le_twelve`: at most `12` stationary points mod `p` on `F0 = N`.
- `stationary_phase_quad_1d`: abstract 1D quadratic stationary phase `≤ p^(k/2)` for all `k ≥ 2`.
- Tangent-normal coordinates `(s, r)` around `z*` mod `p^k`, unique Hensel lift `rLift`,
  exact derivative identities, and `non_inflection_fiber_bound`.
-/

namespace SunHessianInflection

noncomputable section

open Finset
open scoped BigOperators Classical

/-! ### Section 1: `k = 1` prime bound from `SunLow.prime_of_families` -/

lemma prime_coprime_Lbad_factors {p N : ℕ} (hp : p.Prime) (hcop : Nat.Coprime p (Lbad N)) :
    ¬ p ∣ 2 ∧ ¬ p ∣ 3 ∧ ¬ p ∣ 11 ∧ ¬ p ∣ 59 ∧ ¬ p ∣ 577 ∧ ¬ p ∣ N ∧ 5 ≤ p := by
  have hnd : ¬ p ∣ Lbad N := hp.coprime_iff_not_dvd.mp hcop
  have h2 : ¬ p ∣ 2 := fun h => hnd (dvd_trans h ⟨3 * 11 * 59 * 577 * N, by unfold Lbad; ring⟩)
  have h3 : ¬ p ∣ 3 := fun h => hnd (dvd_trans h ⟨2 * 11 * 59 * 577 * N, by unfold Lbad; ring⟩)
  have h11 : ¬ p ∣ 11 := fun h => hnd (dvd_trans h ⟨6 * 59 * 577 * N, by unfold Lbad; ring⟩)
  have h59 : ¬ p ∣ 59 := fun h => hnd (dvd_trans h ⟨6 * 11 * 577 * N, by unfold Lbad; ring⟩)
  have h577 : ¬ p ∣ 577 := fun h => hnd (dvd_trans h ⟨6 * 11 * 59 * N, by unfold Lbad; ring⟩)
  have hN : ¬ p ∣ N := fun h => hnd (dvd_mul_of_dvd_right h _)
  have hp5 : 5 ≤ p := by
    have hge2 := hp.two_le
    have hne2 : p ≠ 2 := fun h => h2 (h ▸ dvd_rfl)
    have hne3 : p ≠ 3 := fun h => h3 (h ▸ dvd_rfl)
    have hne4 : p ≠ 4 := fun h => absurd (h ▸ hp) (by decide)
    omega
  exact ⟨h2, h3, h11, h59, h577, hN, hp5⟩

lemma prime_coprime_SunD_L_mul {p N : ℕ} (hp : p.Prime) (hcop : Nat.Coprime p (Lbad N)) :
    p.Coprime (SunD.L * N) := by
  obtain ⟨h2, h3, _, _, h577, hN, _⟩ := prime_coprime_Lbad_factors hp hcop
  rw [hp.coprime_iff_not_dvd]
  intro hd
  unfold SunD.L at hd
  rcases hp.dvd_mul.mp hd with hL | hN'
  · rcases hp.dvd_mul.mp hL with h163 | h577'
    · rcases hp.dvd_mul.mp h163 with h16 | h3'
      · have : p ∣ 2 ^ 4 := by simpa using h16
        exact h2 (hp.dvd_of_dvd_pow this)
      · exact h3 h3'
    · exact h577 h577'
  · exact hN hN'

theorem Kd_prime_primitive_bound :
    ∃ C1 : ℝ, 1 ≤ C1 ∧ ∀ (p N : ℕ) (h : ℤ × ℤ),
      p.Prime → Nat.Coprime p (Lbad N) → ¬ ((p : ℤ) ∣ h.1 ∧ (p : ℤ) ∣ h.2) →
      ‖Kd p N h‖ ≤ C1 := by
  obtain ⟨j, hj⟩ := SunLow.prime_of_families SunLow.familyGoal
  refine ⟨(2 : ℝ) ^ j, one_le_pow₀ (by norm_num), ?_⟩
  intro p N h hp hcop hprim
  have hp_pos : 0 < p := hp.pos
  have hp_ne : p ≠ 0 := hp.ne_zero
  have hsqrt_pos : 0 < Real.sqrt (p : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hp_pos)
  let z : ℂ := Complex.exp (2 * Real.pi * Complex.I / (p : ℂ))
  have hz : IsPrimitiveRoot z p := Complex.isPrimitiveRoot_exp p hp_ne
  let hNat : ℕ := (h.1 % (p : ℤ)).toNat
  let kNat : ℕ := (h.2 % (p : ℤ)).toNat
  have hh_eq : (hNat : ℤ) = h.1 % (p : ℤ) :=
    Int.toNat_of_nonneg (Int.emod_nonneg h.1 (Int.natCast_ne_zero.mpr hp_ne))
  have hk_eq : (kNat : ℤ) = h.2 % (p : ℤ) :=
    Int.toNat_of_nonneg (Int.emod_nonneg h.2 (Int.natCast_ne_zero.mpr hp_ne))
  have hprim_nat : ¬ (p ∣ hNat ∧ p ∣ kNat) := by
    rintro ⟨hd1, hd2⟩
    apply hprim
    constructor
    · have h1 : (p : ℤ) ∣ (hNat : ℤ) := Int.natCast_dvd_natCast.mpr hd1
      rw [hh_eq] at h1
      exact Int.dvd_of_emod_eq_zero (by simpa [Int.emod_emod] using Int.emod_eq_zero_of_dvd h1)
    · have h2 : (p : ℤ) ∣ (kNat : ℤ) := Int.natCast_dvd_natCast.mpr hd2
      rw [hk_eq] at h2
      exact Int.dvd_of_emod_eq_zero (by simpa [Int.emod_emod] using Int.emod_eq_zero_of_dvd h2)
  have hpsi_eq : Psi p N h = SunLow.kernel p N z hNat kNat := by
    unfold Psi SunLow.kernel SunD.sol SunLow.wave
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun x _ => ?_
    have hF : SunD.F x.1 x.2 = F0 x.1 x.2 := rfl
    rw [hF]
    split_ifs with hmod
    · have hzpow : z ^ (hNat * x.1 + kNat * x.2) =
          eC ((((hNat * x.1 + kNat * x.2 : ℕ) : ℤ) : ℝ) / (p : ℝ)) := by
        dsimp only [z, eC]
        rw [← Complex.exp_nat_mul]
        congr 1
        push_cast
        ring
      rw [hzpow]
      apply eC_eq_of_sub_int (k := (h.1 / (p : ℤ)) * (x.1 : ℤ) + (h.2 / (p : ℤ)) * (x.2 : ℤ))
      have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp_ne
      have h1d : h.1 = (p : ℤ) * (h.1 / (p : ℤ)) + (hNat : ℤ) := by
        rw [hh_eq]; exact (Int.mul_ediv_add_emod h.1 (p : ℤ)).symm
      have h2d : h.2 = (p : ℤ) * (h.2 / (p : ℤ)) + (kNat : ℤ) := by
        rw [hk_eq]; exact (Int.mul_ediv_add_emod h.2 (p : ℤ)).symm
      have hnum_neg :
          (h.1 * (x.1 : ℤ) + h.2 * (x.2 : ℤ)) - ((hNat * x.1 + kNat * x.2 : ℕ) : ℤ) =
            (p : ℤ) * ((h.1 / (p : ℤ)) * (x.1 : ℤ) + (h.2 / (p : ℤ)) * (x.2 : ℤ)) := by
        push_cast
        linear_combination (x.1 : ℤ) * h1d + (x.2 : ℤ) * h2d
      rw [← sub_div]
      have hcast :
          (((h.1 * (x.1 : ℤ) + h.2 * (x.2 : ℤ) : ℤ) : ℝ) -
              (((hNat * x.1 + kNat * x.2 : ℕ) : ℤ) : ℝ)) =
            (p : ℝ) * (((h.1 / (p : ℤ)) * (x.1 : ℤ) + (h.2 / (p : ℤ)) * (x.2 : ℤ) : ℤ) : ℝ) := by
        exact_mod_cast hnum_neg
      rw [hcast, mul_div_cancel_left₀ _ hp0]
    · rfl
  rw [norm_Kd, hpsi_eq]
  have hker := hj p N hp (prime_coprime_SunD_L_mul hp hcop) z hz hNat kNat hprim_nat
  calc
    (Real.sqrt (p : ℝ))⁻¹ * ‖SunLow.kernel p N z hNat kNat‖
        ≤ (Real.sqrt (p : ℝ))⁻¹ * ((2 : ℝ) ^ j * Real.sqrt (p : ℝ)) :=
          mul_le_mul_of_nonneg_left hker (by positivity)
    _ = (2 : ℝ) ^ j := by field_simp [hsqrt_pos.ne']

/-! ### Section 2: Linear orthogonality and complete quadratic Gauss sum -/

lemma eC_div_eq_of_dvd {m : ℕ} (hm : 1 ≤ m) {a b : ℤ} (h : (m : ℤ) ∣ a - b) :
    eC ((a : ℝ) / (m : ℝ)) = eC ((b : ℝ) / (m : ℝ)) := by
  obtain ⟨k, hk⟩ := h
  apply eC_eq_of_sub_int (k := k)
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [← sub_div]
  have hkR : (a : ℝ) - (b : ℝ) = (m : ℝ) * (k : ℝ) := by exact_mod_cast hk
  rw [hkR, mul_div_cancel_left₀ _ hm0]

lemma sum_eC_linear_eq_zero {m : ℕ} (hm : 1 ≤ m) {A : ℤ} (hA : ¬ (m : ℤ) ∣ A) :
    ∑ w ∈ Finset.range m, eC (((A * (w : ℤ) : ℤ) : ℝ) / (m : ℝ)) = 0 := by
  set ω : ℂ := eC ((A : ℝ) / (m : ℝ))
  have hω_ne : ω ≠ 1 := by
    intro h1
    unfold ω eC at h1
    rw [Complex.exp_eq_one_iff] at h1
    obtain ⟨k, hk⟩ := h1
    have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
      simp [Real.pi_ne_zero, Complex.I_ne_zero]
    have hmul : (((A : ℝ) / (m : ℝ) : ℝ) : ℂ) = (k : ℂ) := by
      apply mul_left_cancel₀ hpi
      have hk' : 2 * (Real.pi : ℂ) * Complex.I * (((A : ℝ) / (m : ℝ) : ℝ) : ℂ) =
          2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) := by
        linear_combination hk
      exact hk'
    have hR : (A : ℝ) / (m : ℝ) = (k : ℝ) := by exact_mod_cast hmul
    have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hA_eq : (A : ℝ) = (m : ℝ) * (k : ℝ) := by
      have := (div_eq_iff hm0).mp hR
      linarith
    have hAZ : A = (m : ℤ) * k := by exact_mod_cast hA_eq
    exact hA ⟨k, hAZ⟩
  have hterm : ∀ w : ℕ, eC (((A * (w : ℤ) : ℤ) : ℝ) / (m : ℝ)) = ω ^ w := by
    intro w
    dsimp only [ω, eC]
    rw [← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  simp_rw [hterm]
  rw [geom_sum_eq hω_ne]
  have hωm : ω ^ m = 1 := by
    rw [← hterm m]
    have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have : (((A * (m : ℤ) : ℤ) : ℝ) / (m : ℝ)) = (A : ℝ) := by
      push_cast; field_simp [hm0]
    rw [this, eC_intCast]
  rw [hωm, sub_self, zero_div]

lemma starRingEnd_eC (θ : ℝ) : starRingEnd ℂ (eC θ) = eC (-θ) := by
  unfold eC
  rw [← Complex.exp_conj]
  congr 1
  simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I, Complex.ofReal_neg]
  ring

lemma norm_quad_gauss_sum_le {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) {A B : ℤ}
    (hA : ¬ (p : ℤ) ∣ A) :
    ‖∑ y ∈ Finset.range p, eC (((A * (y : ℤ) ^ 2 + B * (y : ℤ) : ℤ) : ℝ) / (p : ℝ))‖ ≤
      Real.sqrt (p : ℝ) := by
  have hp1 : 1 ≤ p := hp.one_le
  have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  set S : ℂ := ∑ y ∈ Finset.range p, eC (((A * (y : ℤ) ^ 2 + B * (y : ℤ) : ℤ) : ℝ) / (p : ℝ))
  have hsq : (‖S‖ ^ 2 : ℂ) = (p : ℂ) := by
    rw [← Complex.mul_conj']
    have hconj : starRingEnd ℂ S =
        ∑ z ∈ Finset.range p, eC (-(((A * (z : ℤ) ^ 2 + B * (z : ℤ) : ℤ) : ℝ) / (p : ℝ))) := by
      dsimp only [S]
      rw [map_sum]
      exact Finset.sum_congr rfl fun z _ => starRingEnd_eC _
    rw [hconj, Finset.sum_mul_sum]
    -- Reindex `(y, z)` by `(d, z)` where `y ≡ z + d (mod p)`.
    have hpair :
        (∑ y ∈ Finset.range p, ∑ z ∈ Finset.range p,
          eC (((A * (y : ℤ) ^ 2 + B * (y : ℤ) : ℤ) : ℝ) / (p : ℝ)) *
            eC (-(((A * (z : ℤ) ^ 2 + B * (z : ℤ) : ℤ) : ℝ) / (p : ℝ)))) =
        ∑ d ∈ Finset.range p, ∑ z ∈ Finset.range p,
          eC (((A * (d : ℤ) ^ 2 + B * (d : ℤ) : ℤ) : ℝ) / (p : ℝ)) *
            eC ((((2 * A * (d : ℤ)) * (z : ℤ) : ℤ) : ℝ) / (p : ℝ)) := by
      rw [Finset.sum_comm]
      trans (∑ z ∈ Finset.range p, ∑ d ∈ Finset.range p,
          eC (((A * (d : ℤ) ^ 2 + B * (d : ℤ) : ℤ) : ℝ) / (p : ℝ)) *
            eC ((((2 * A * (d : ℤ)) * (z : ℤ) : ℤ) : ℝ) / (p : ℝ)))
      · refine Finset.sum_congr rfl fun z _ => ?_
        refine Finset.sum_bij (fun y _ => (y + p - z % p) % p)
          (fun _ _ => Finset.mem_range.mpr (Nat.mod_lt _ hp.pos)) ?_ ?_ ?_
        · intro y₁ hy₁ y₂ hy₂ h
          have h1 : y₁ < p := Finset.mem_range.mp hy₁
          have h2 : y₂ < p := Finset.mem_range.mp hy₂
          have hz : z % p < p := Nat.mod_lt z hp.pos
          have hmod : (y₁ + p - z % p) % p = (y₂ + p - z % p) % p := h
          have hdvd : (p : ℤ) ∣ ((y₁ : ℤ) - (y₂ : ℤ)) := by
            have h' : ((y₁ + p - z % p : ℕ) : ℤ) % (p : ℤ) =
                ((y₂ + p - z % p : ℕ) : ℤ) % (p : ℤ) := by exact_mod_cast hmod
            have hsub : (p : ℤ) ∣ ((y₁ + p - z % p : ℕ) : ℤ) - ((y₂ + p - z % p : ℕ) : ℤ) :=
              Int.modEq_iff_dvd.mp h'.symm
            have heq : ((y₁ + p - z % p : ℕ) : ℤ) - ((y₂ + p - z % p : ℕ) : ℤ) =
                (y₁ : ℤ) - (y₂ : ℤ) := by omega
            rwa [heq] at hsub
          obtain ⟨q, hq⟩ := hdvd
          have hq0 : q = 0 := by nlinarith
          rw [hq0, mul_zero] at hq
          omega
        · intro d hd
          have hdlt : d < p := Finset.mem_range.mp hd
          have hz : z % p < p := Nat.mod_lt z hp.pos
          refine ⟨(z + d) % p, Finset.mem_range.mpr (Nat.mod_lt _ hp.pos), ?_⟩
          have heq : ((z + d) % p + p - z % p) % p = d := by
            have h1 : (d : ℤ) ≡ (((z + d) % p + p - z % p : ℕ) : ℤ) [ZMOD (p : ℤ)] := by
              rw [Int.modEq_iff_dvd]
              have hle : z % p ≤ (z + d) % p + p := by omega
              have : (((z + d) % p + p - z % p : ℕ) : ℤ) - (d : ℤ) =
                  (((z + d) % p : ℕ) : ℤ) + (p : ℤ) - ((z % p : ℕ) : ℤ) - (d : ℤ) := by omega
              rw [this]
              have hz1 : ((z + d) % p : ℕ) ≡ z + d [MOD p] := Nat.mod_modEq _ _
              have hz2 : (z % p : ℕ) ≡ z [MOD p] := Nat.mod_modEq _ _
              have hz1Z : (((z + d) % p : ℕ) : ℤ) ≡ (z : ℤ) + (d : ℤ) [ZMOD (p : ℤ)] := by
                exact_mod_cast hz1
              have hz2Z : ((z % p : ℕ) : ℤ) ≡ (z : ℤ) [ZMOD (p : ℤ)] := by exact_mod_cast hz2
              obtain ⟨q1, hq1⟩ := Int.modEq_iff_dvd.mp hz1Z.symm
              obtain ⟨q2, hq2⟩ := Int.modEq_iff_dvd.mp hz2Z.symm
              refine ⟨q1 - q2 + 1, ?_⟩
              linear_combination hq1 - hq2
            have hmod : (((z + d) % p + p - z % p : ℕ) : ℤ) % (p : ℤ) = (d : ℤ) % (p : ℤ) := h1.symm
            have hnat : ((z + d) % p + p - z % p) % p = d % p := by exact_mod_cast hmod
            rwa [Nat.mod_eq_of_lt hdlt] at hnat
          exact heq
        · intro y hy
          rw [← eC_add, ← eC_add]
          set d := (y + p - z % p) % p
          have hdy : (p : ℤ) ∣ (y : ℤ) - ((z : ℤ) + (d : ℤ)) := by
            have hz : z % p < p := Nat.mod_lt z hp.pos
            have hd1 : ((d : ℕ) : ℤ) ≡ ((y + p - z % p : ℕ) : ℤ) [ZMOD (p : ℤ)] := by
              exact_mod_cast Nat.mod_modEq (y + p - z % p) p
            have hz1 : ((z % p : ℕ) : ℤ) ≡ (z : ℤ) [ZMOD (p : ℤ)] := by
              exact_mod_cast Nat.mod_modEq z p
            obtain ⟨q1, hq1⟩ := Int.modEq_iff_dvd.mp hd1.symm
            obtain ⟨q2, hq2⟩ := Int.modEq_iff_dvd.mp hz1.symm
            have hcast : ((y + p - z % p : ℕ) : ℤ) = (y : ℤ) + (p : ℤ) - ((z % p : ℕ) : ℤ) := by
              omega
            refine ⟨-q1 + q2 - 1, ?_⟩
            linear_combination -hq1 + hq2 - hcast
          have harg1 :
              (((A * (y : ℤ) ^ 2 + B * (y : ℤ) : ℤ) : ℝ) / (p : ℝ)) +
                -(((A * (z : ℤ) ^ 2 + B * (z : ℤ) : ℤ) : ℝ) / (p : ℝ)) =
              (((A * (y : ℤ) ^ 2 + B * (y : ℤ) - (A * (z : ℤ) ^ 2 + B * (z : ℤ)) : ℤ) : ℝ) /
                (p : ℝ)) := by push_cast; ring
          have harg2 :
              (((A * (d : ℤ) ^ 2 + B * (d : ℤ) : ℤ) : ℝ) / (p : ℝ)) +
                ((((2 * A * (d : ℤ)) * (z : ℤ) : ℤ) : ℝ) / (p : ℝ)) =
              (((A * (d : ℤ) ^ 2 + B * (d : ℤ) + 2 * A * (d : ℤ) * (z : ℤ) : ℤ) : ℝ) /
                (p : ℝ)) := by push_cast; ring
          rw [harg1, harg2]
          apply eC_div_eq_of_dvd hp1
          obtain ⟨q, hq⟩ := hdy
          have hy_eq : (y : ℤ) = (z : ℤ) + (d : ℤ) + (p : ℤ) * q := by linear_combination hq
          refine ⟨q * (A * (2 * ((z : ℤ) + (d : ℤ)) + (p : ℤ) * q) + B), ?_⟩
          rw [hy_eq]; ring
      · exact Finset.sum_comm
    rw [hpair]
    rw [Finset.sum_eq_single 0]
    · simp [eC_zero]
    · intro d hd hd0
      rw [← Finset.mul_sum]
      have hdlt : d < p := Finset.mem_range.mp hd
      have h2Ad : ¬ (p : ℤ) ∣ 2 * A * (d : ℤ) := by
        intro hdiv
        have hpint : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
        rcases hpint.dvd_or_dvd hdiv with h2A | hdd
        · rcases hpint.dvd_or_dvd h2A with h2 | hA'
          · have : p ∣ 2 := Int.natCast_dvd_natCast.mp (by exact_mod_cast h2)
            have := Nat.le_of_dvd (by decide) this
            have := hp.two_le
            omega
          · exact hA hA'
        · have : p ∣ d := Int.natCast_dvd_natCast.mp hdd
          have := Nat.le_of_dvd (Nat.pos_of_ne_zero hd0) this
          omega
      rw [sum_eC_linear_eq_zero hp1 h2Ad, mul_zero]
    · intro h; exact absurd (Finset.mem_range.mpr hp.pos) h
  have hsqR : ‖S‖ ^ 2 = (p : ℝ) := by exact_mod_cast hsq
  exact le_of_eq (by rw [← Real.sqrt_sq (norm_nonneg S), hsqR])

/-! ### Section 3: At most 12 stationary points mod `p` -/

lemma card_stationary_mod_p_le_twelve {p N : ℕ} (hp : p.Prime)
    (hcop : Nat.Coprime p (Lbad N)) {h : ℤ × ℤ} (hprim : ¬ ((p : ℤ) ∣ h.1 ∧ (p : ℤ) ∣ h.2)) :
    ((Finset.range p ×ˢ Finset.range p).filter fun z =>
      F0 z.1 z.2 % p = N % p ∧ (p : ℤ) ∣ h.1 * FtZ (z.1 : ℤ) (z.2 : ℤ) -
        h.2 * FaZ (z.1 : ℤ) (z.2 : ℤ)).card ≤ 12 := by
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨h2, h3, _, _, _, hN, hp5⟩ := prime_coprime_Lbad_factors hp hcop
  have hN_ne : (N : ZMod p) ≠ 0 := by
    intro h0; exact hN ((ZMod.natCast_eq_zero_iff N p).mp h0)
  have h2_ne : (2 : ZMod p) ≠ 0 := by
    intro h0; exact h2 ((ZMod.natCast_eq_zero_iff 2 p).mp h0)
  have h4_ne : (4 : ZMod p) ≠ 0 := by
    rw [show (4 : ZMod p) = 2 * 2 by norm_num]; exact mul_ne_zero h2_ne h2_ne
  set S := (Finset.range p ×ˢ Finset.range p).filter fun z =>
    F0 z.1 z.2 % p = N % p ∧ (p : ℤ) ∣ h.1 * FtZ (z.1 : ℤ) (z.2 : ℤ) -
      h.2 * FaZ (z.1 : ℤ) (z.2 : ℤ)
  -- Helper: for any fixed `c : ZMod p` with `c ≠ 0`, at most 4 elements `t : ZMod p` have `c * t^4 = N`.
  have hquartic_le : ∀ c : ZMod p,
      ((Finset.univ : Finset (ZMod p)).filter fun t : ZMod p => c * t ^ 4 = (N : ZMod p)).card ≤ 4 := by
    intro c
    by_cases hc : c = 0
    · subst hc
      have hemp : ((Finset.univ : Finset (ZMod p)).filter fun t : ZMod p =>
          (0 : ZMod p) * t ^ 4 = (N : ZMod p)) = ∅ := by
        ext t; simp [hN_ne.symm]
      rw [hemp]; simp
    · let P : Polynomial (ZMod p) := Polynomial.C c * Polynomial.X ^ 4 - Polynomial.C (N : ZMod p)
      have hP_deg : P.natDegree = 4 := by
        have h1 : (Polynomial.C c * Polynomial.X ^ 4 : Polynomial (ZMod p)).natDegree = 4 := by
          rw [Polynomial.natDegree_C_mul hc, Polynomial.natDegree_X_pow]
        rw [show P = Polynomial.C c * Polynomial.X ^ 4 - Polynomial.C (N : ZMod p) from rfl,
          Polynomial.natDegree_sub_eq_left_of_natDegree_lt]
        · exact h1
        · rw [Polynomial.natDegree_C, h1]; omega
      have hP_ne : P ≠ 0 := fun h0 => by simp [h0] at hP_deg
      have hsub : ((Finset.univ : Finset (ZMod p)).filter fun t : ZMod p =>
          c * t ^ 4 = (N : ZMod p)) ⊆ P.roots.toFinset := by
        intro t ht
        have heq := (Finset.mem_filter.mp ht).2
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hP_ne, Polynomial.IsRoot.def]
        simp [P, heq]
      calc
        ((Finset.univ : Finset (ZMod p)).filter fun t : ZMod p =>
            c * t ^ 4 = (N : ZMod p)).card
            ≤ P.roots.toFinset.card := Finset.card_le_card hsub
        _ ≤ P.roots.card := Multiset.toFinset_card_le _
        _ ≤ P.natDegree := Polynomial.card_roots' P
        _ = 4 := hP_deg
  -- Embed `S` into `ZMod p × ZMod p` via `(z.1, z.2)`.
  let T : Finset (ZMod p × ZMod p) :=
    Finset.univ.filter fun z : ZMod p × ZMod p =>
      z.1 ^ 4 + (z.2 * (z.1 + 6 * z.2)) ^ 2 = (N : ZMod p) ∧
      (h.1 : ZMod p) * (2 * z.1 ^ 2 * z.2 + 36 * z.1 * z.2 ^ 2 + 144 * z.2 ^ 3) -
        (h.2 : ZMod p) * (4 * z.1 ^ 3 + 2 * z.1 * z.2 ^ 2 + 12 * z.2 ^ 3) = 0
  have hS_le_T : S.card ≤ T.card := by
    refine Finset.card_le_card_of_injOn (fun z : ℕ × ℕ => ((z.1 : ZMod p), (z.2 : ZMod p))) ?_ ?_
    · intro z hz
      simp only [S, Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hz
      simp only [T, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · have hmod : (F0 z.1 z.2 : ZMod p) = (N : ZMod p) :=
          (ZMod.natCast_eq_natCast_iff' _ _ p).mpr hz.2.1
        simpa [F0] using hmod
      · have hd0 : ((h.1 * FtZ (z.1 : ℤ) (z.2 : ℤ) -
            h.2 * FaZ (z.1 : ℤ) (z.2 : ℤ) : ℤ) : ZMod p) = 0 :=
          (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hz.2.2
        simpa [FaZ, FtZ] using hd0
    · intro z₁ hz₁ z₂ hz₂ heq
      simp only [S, Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hz₁ hz₂
      have h1 := congrArg (fun q : ZMod p × ZMod p => q.1.val) heq
      have h2' := congrArg (fun q : ZMod p × ZMod p => q.2.val) heq
      dsimp only at h1 h2'
      rw [ZMod.val_natCast_of_lt hz₁.1.1, ZMod.val_natCast_of_lt hz₂.1.1] at h1
      rw [ZMod.val_natCast_of_lt hz₁.1.2, ZMod.val_natCast_of_lt hz₂.1.2] at h2'
      exact Prod.ext h1 h2'
  -- Split `T` into `t = 0` (`T0`) and `t ≠ 0` (`Tnz`), then case split on `(h.2 : ZMod p) = 0`.
  let T0 := T.filter fun z => z.2 = 0
  let Tnz := T.filter fun z => z.2 ≠ 0
  have hT_split : T.card = T0.card + Tnz.card := by
    simpa [T0, Tnz] using (Finset.card_filter_add_card_filter_not
      (s := T) (p := fun z : ZMod p × ZMod p => z.2 = 0)).symm
  -- On `Tnz`, `u = z.1 * z.2⁻¹` is a root of the cubic `Q(u)`.
  let Q : Polynomial (ZMod p) :=
    Polynomial.C (-4 * (h.2 : ZMod p)) * Polynomial.X ^ 3 +
    Polynomial.C (2 * (h.1 : ZMod p)) * Polynomial.X ^ 2 +
    Polynomial.C (36 * (h.1 : ZMod p) - 2 * (h.2 : ZMod p)) * Polynomial.X +
    Polynomial.C (144 * (h.1 : ZMod p) - 12 * (h.2 : ZMod p))
  have hTnz_bound : Tnz.card ≤ Q.roots.toFinset.card * 4 := by
    have hQ_ne : Q ≠ 0 := by
      intro h0
      have hc3 : Q.coeff 3 = 0 := by rw [h0]; rfl
      have hc2 : Q.coeff 2 = 0 := by rw [h0]; rfl
      simp only [Q, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        Polynomial.coeff_X, Polynomial.coeff_C] at hc3 hc2
      norm_num at hc3 hc2
      have hh2 : (h.2 : ZMod p) = 0 := hc3.resolve_left h4_ne
      have hh1 : (h.1 : ZMod p) = 0 := hc2.resolve_left h2_ne
      exact hprim ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd h.1 p).mp hh1,
        (ZMod.intCast_zmod_eq_zero_iff_dvd h.2 p).mp hh2⟩
    have hmaps : ∀ z ∈ Tnz, z.1 * z.2⁻¹ ∈ Q.roots.toFinset := by
      intro z hz
      have htz := (Finset.mem_filter.mp hz).1
      have hnz : z.2 ≠ 0 := (Finset.mem_filter.mp hz).2
      have hstat := (Finset.mem_filter.mp htz).2.2
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hQ_ne, Polynomial.IsRoot.def]
      simp only [Q, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X]
      have hmul : z.2 ^ 3 * (-4 * (h.2 : ZMod p) * (z.1 * z.2⁻¹) ^ 3 +
          2 * (h.1 : ZMod p) * (z.1 * z.2⁻¹) ^ 2 +
          (36 * (h.1 : ZMod p) - 2 * (h.2 : ZMod p)) * (z.1 * z.2⁻¹) +
          (144 * (h.1 : ZMod p) - 12 * (h.2 : ZMod p))) = 0 := by
        have hinv : z.2 * z.2⁻¹ = 1 := mul_inv_cancel₀ hnz
        calc
          z.2 ^ 3 * (-4 * (h.2 : ZMod p) * (z.1 * z.2⁻¹) ^ 3 +
              2 * (h.1 : ZMod p) * (z.1 * z.2⁻¹) ^ 2 +
              (36 * (h.1 : ZMod p) - 2 * (h.2 : ZMod p)) * (z.1 * z.2⁻¹) +
              (144 * (h.1 : ZMod p) - 12 * (h.2 : ZMod p)))
              = (h.1 : ZMod p) * (2 * z.1 ^ 2 * z.2 + 36 * z.1 * z.2 ^ 2 + 144 * z.2 ^ 3) -
                (h.2 : ZMod p) * (4 * z.1 ^ 3 + 2 * z.1 * z.2 ^ 2 + 12 * z.2 ^ 3) := by
                field_simp [hnz]; ring
          _ = 0 := hstat
      exact (mul_eq_zero.mp hmul).resolve_left (pow_ne_zero 3 hnz)
    have hfilt_eq : Tnz.filter (fun z => z.1 * z.2⁻¹ ∈ Q.roots.toFinset) = Tnz :=
      Finset.filter_true_of_mem hmaps
    rw [← hfilt_eq, ← Finset.sum_card_fiberwise_eq_card_filter (t := Q.roots.toFinset)
      (g := fun z : ZMod p × ZMod p => z.1 * z.2⁻¹)]
    calc
      ∑ u ∈ Q.roots.toFinset, (Tnz.filter fun z => z.1 * z.2⁻¹ = u).card
          ≤ ∑ _u ∈ Q.roots.toFinset, 4 := by
            refine Finset.sum_le_sum fun u _ => ?_
            have hfib : (Tnz.filter fun z => z.1 * z.2⁻¹ = u).card ≤
                ((Finset.univ : Finset (ZMod p)).filter fun t : ZMod p =>
                  (u ^ 4 + (u + 6) ^ 2) * t ^ 4 = (N : ZMod p)).card := by
              refine Finset.card_le_card_of_injOn (fun z : ZMod p × ZMod p => z.2) ?_ ?_
              · intro z hz
                simp only [Finset.mem_coe] at hz ⊢
                have hz1 := (Finset.mem_filter.mp hz).1
                have hu : z.1 * z.2⁻¹ = u := (Finset.mem_filter.mp hz).2
                have hnz : z.2 ≠ 0 := (Finset.mem_filter.mp hz1).2
                have hF := (Finset.mem_filter.mp (Finset.mem_filter.mp hz1).1).2.1
                have hz1_eq : z.1 = u * z.2 := by
                  rw [← hu, mul_assoc, inv_mul_cancel₀ hnz, mul_one]
                simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                rw [hz1_eq] at hF
                linear_combination hF
              · intro z₁ hz₁ z₂ hz₂ heq
                simp only [Finset.mem_coe] at hz₁ hz₂
                have hu₁ : z₁.1 * z₁.2⁻¹ = u := (Finset.mem_filter.mp hz₁).2
                have hu₂ : z₂.1 * z₂.2⁻¹ = u := (Finset.mem_filter.mp hz₂).2
                have hnz₁ : z₁.2 ≠ 0 := (Finset.mem_filter.mp (Finset.mem_filter.mp hz₁).1).2
                have hnz₂ : z₂.2 ≠ 0 := (Finset.mem_filter.mp (Finset.mem_filter.mp hz₂).1).2
                have hx₁ : z₁.1 = u * z₁.2 := by rw [← hu₁, mul_assoc, inv_mul_cancel₀ hnz₁, mul_one]
                have hx₂ : z₂.1 = u * z₂.2 := by rw [← hu₂, mul_assoc, inv_mul_cancel₀ hnz₂, mul_one]
                dsimp only at heq
                exact Prod.ext (by rw [hx₁, hx₂, heq]) heq
            exact hfib.trans (hquartic_le _)
      _ = Q.roots.toFinset.card * 4 := by simp
  by_cases hh2 : (h.2 : ZMod p) = 0
  · -- Case `p ∣ h.2`: `T0.card ≤ 4` and `Q` has degree ≤ 2 so `Tnz.card ≤ 2 * 4 = 8`.
    have hT0 : T0.card ≤ 4 := by
      have hle : T0.card ≤ ((Finset.univ : Finset (ZMod p)).filter fun a : ZMod p =>
          (1 : ZMod p) * a ^ 4 = (N : ZMod p)).card := by
        refine Finset.card_le_card_of_injOn (fun z : ZMod p × ZMod p => z.1) ?_ ?_
        · intro z hz
          simp only [Finset.mem_coe] at hz ⊢
          have hzT := (Finset.mem_filter.mp hz).1
          have hz2 : z.2 = 0 := (Finset.mem_filter.mp hz).2
          have hF := (Finset.mem_filter.mp hzT).2.1
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, one_mul]
          simpa [hz2] using hF
        · intro z₁ hz₁ z₂ hz₂ heq
          simp only [Finset.mem_coe] at hz₁ hz₂
          exact Prod.ext heq ((Finset.mem_filter.mp hz₁).2.trans (Finset.mem_filter.mp hz₂).2.symm)
      exact hle.trans (hquartic_le 1)
    have hQ_deg : Q.natDegree ≤ 2 := by
      have hQ2 : Q = Polynomial.C (2 * (h.1 : ZMod p)) * Polynomial.X ^ 2 +
          Polynomial.C (36 * (h.1 : ZMod p)) * Polynomial.X +
          Polynomial.C (144 * (h.1 : ZMod p)) := by
        simp [Q, hh2]
      rw [hQ2]
      have hd1 : (Polynomial.C (2 * (h.1 : ZMod p)) * Polynomial.X ^ 2 : Polynomial (ZMod p)).natDegree ≤ 2 :=
        (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
      have hd2 : (Polynomial.C (36 * (h.1 : ZMod p)) * Polynomial.X : Polynomial (ZMod p)).natDegree ≤ 2 :=
        (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
      have hd3 : (Polynomial.C (144 * (h.1 : ZMod p)) : Polynomial (ZMod p)).natDegree ≤ 2 := by
        rw [Polynomial.natDegree_C]; omega
      exact (Polynomial.natDegree_add_le _ _).trans (max_le ((Polynomial.natDegree_add_le _ _).trans
        (max_le hd1 hd2)) hd3)
    have hroots2 : Q.roots.toFinset.card ≤ 2 :=
      (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' Q).trans hQ_deg)
    have hTnz8 : Tnz.card ≤ 8 := hTnz_bound.trans (by omega)
    omega
  · -- Case `p ∤ h.2`: `T0 = ∅` and `Q` has degree ≤ 3 so `Tnz.card ≤ 3 * 4 = 12`.
    have hT0 : T0.card = 0 := by
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro z hz
      have hzT := (Finset.mem_filter.mp hz).1
      have hz2 : z.2 = 0 := (Finset.mem_filter.mp hz).2
      have hF := (Finset.mem_filter.mp hzT).2.1
      have hstat := (Finset.mem_filter.mp hzT).2.2
      simp only [hz2, mul_zero, zero_mul, add_zero, zero_pow (by decide : 2 ≠ 0),
        zero_pow (by decide : 3 ≠ 0), zero_sub, neg_eq_zero] at hF hstat
      have hz1 : z.1 = 0 := by
        have h4h2 : (h.2 : ZMod p) * 4 ≠ 0 := mul_ne_zero hh2 h4_ne
        have : ((h.2 : ZMod p) * 4) * z.1 ^ 3 = 0 := by linear_combination hstat
        exact eq_zero_of_pow_eq_zero ((mul_eq_zero.mp this).resolve_left h4h2)
      rw [hz1, zero_pow (by decide : 4 ≠ 0)] at hF
      exact hN_ne hF.symm
    have hQ_deg : Q.natDegree ≤ 3 := by
      have hd1 : (Polynomial.C (-4 * (h.2 : ZMod p)) * Polynomial.X ^ 3 : Polynomial (ZMod p)).natDegree ≤ 3 :=
        (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
      have hd2 : (Polynomial.C (2 * (h.1 : ZMod p)) * Polynomial.X ^ 2 : Polynomial (ZMod p)).natDegree ≤ 3 :=
        (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
      have hd3 : (Polynomial.C (36 * (h.1 : ZMod p) - 2 * (h.2 : ZMod p)) * Polynomial.X : Polynomial (ZMod p)).natDegree ≤ 3 :=
        (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
      have hd4 : (Polynomial.C (144 * (h.1 : ZMod p) - 12 * (h.2 : ZMod p)) : Polynomial (ZMod p)).natDegree ≤ 3 := by
        rw [Polynomial.natDegree_C]; omega
      exact (Polynomial.natDegree_add_le _ _).trans (max_le
        ((Polynomial.natDegree_add_le _ _).trans (max_le
          ((Polynomial.natDegree_add_le _ _).trans (max_le hd1 hd2)) hd3)) hd4)
    have hroots3 : Q.roots.toFinset.card ≤ 3 :=
      (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' Q).trans hQ_deg)
    have hTnz12 : Tnz.card ≤ 12 := hTnz_bound.trans (by omega)
    omega

/-! ### Section 4: Abstract 1D quadratic stationary phase for all `k ≥ 2` -/

theorem stationary_phase_quad_1d {p k : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hk : 2 ≤ k)
    (Φ D1 : ℤ → ℤ) (D2half : ℤ) (hD2 : ¬ (p : ℤ) ∣ D2half)
    (hshift1 : ∀ m : ℕ, 1 ≤ m → k ≤ 2 * m → ∀ s w : ℤ, (p : ℤ) ∣ s →
      (p : ℤ) ^ k ∣ Φ (s + (p : ℤ) ^ m * w) - (Φ s + (p : ℤ) ^ m * w * D1 s))
    (hshift2 : ∀ m : ℕ, 1 ≤ m → k = 2 * m + 1 → ∀ s w : ℤ, (p : ℤ) ∣ s →
      (p : ℤ) ^ k ∣ Φ (s + (p : ℤ) ^ m * w) -
        (Φ s + (p : ℤ) ^ m * w * D1 s + (p : ℤ) ^ (2 * m) * w ^ 2 * D2half))
    (hD1_lip : ∀ s₁ s₂ : ℤ, (p : ℤ) ∣ s₁ → (p : ℤ) ∣ s₂ → ∀ j : ℕ, j ≤ k →
      (((p : ℤ) ^ j ∣ D1 s₁ - D1 s₂) ↔ ((p : ℤ) ^ j ∣ s₁ - s₂))) :
    ‖∑ u ∈ Finset.range (p ^ (k - 1)), eC ((Φ ((p : ℤ) * (u : ℤ)) : ℝ) / ((p ^ k : ℕ) : ℝ))‖ ≤
      Real.sqrt ((p ^ k : ℕ) : ℝ) := by
  have hp_pos : 0 < p := hp.pos
  have hpk1 : 1 ≤ p ^ k := Nat.one_le_pow k p hp_pos
  have huniq : ∀ m : ℕ, 1 ≤ m → m ≤ k → ∀ u₁ ∈ Finset.range (p ^ (m - 1)),
      ∀ u₂ ∈ Finset.range (p ^ (m - 1)),
      (p : ℤ) ^ m ∣ D1 ((p : ℤ) * (u₁ : ℤ)) →
      (p : ℤ) ^ m ∣ D1 ((p : ℤ) * (u₂ : ℤ)) → u₁ = u₂ := by
    intro m hm hmk u₁ hu₁ u₂ hu₂ hd1 hd2
    have hdiff : (p : ℤ) ^ m ∣ D1 ((p : ℤ) * (u₁ : ℤ)) - D1 ((p : ℤ) * (u₂ : ℤ)) :=
      dvd_sub hd1 hd2
    have hs : (p : ℤ) ^ m ∣ (p : ℤ) * (u₁ : ℤ) - (p : ℤ) * (u₂ : ℤ) :=
      (hD1_lip _ _ (dvd_mul_right _ _) (dvd_mul_right _ _) m hmk).mp hdiff
    have hpm : (p : ℤ) ^ m = (p : ℤ) * (p : ℤ) ^ (m - 1) := by
      conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ']
    have hu : (p : ℤ) ^ (m - 1) ∣ (u₁ : ℤ) - (u₂ : ℤ) := by
      rw [hpm, ← mul_sub] at hs
      exact (mul_dvd_mul_iff_left (Int.natCast_ne_zero.mpr hp.ne_zero)).mp hs
    have hlt1 : (u₁ : ℤ) < (p : ℤ) ^ (m - 1) := by
      have := Finset.mem_range.mp hu₁
      exact_mod_cast this
    have hlt2 : (u₂ : ℤ) < (p : ℤ) ^ (m - 1) := by
      have := Finset.mem_range.mp hu₂
      exact_mod_cast this
    rcases lt_trichotomy u₁ u₂ with hlt | rfl | hgt
    · have hpos : (0 : ℤ) < (u₂ : ℤ) - (u₁ : ℤ) := by omega
      have hle := Int.le_of_dvd hpos (by simpa [neg_sub] using hu.neg_right)
      omega
    · rfl
    · have hpos : (0 : ℤ) < (u₁ : ℤ) - (u₂ : ℤ) := by omega
      have hle := Int.le_of_dvd hpos hu
      omega
  rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · -- Even `k = m + m = 2 * m` (`m ≥ 1`).
    have hm : 1 ≤ m := by omega
    have hk_eq : m + m = 2 * m := by ring
    have hsplit : (∑ u ∈ Finset.range (p ^ (m + m - 1)),
        eC ((Φ ((p : ℤ) * (u : ℤ)) : ℝ) / ((p ^ (m + m) : ℕ) : ℝ))) =
        ∑ u₀ ∈ Finset.range (p ^ (m - 1)),
          ∑ w ∈ Finset.range (p ^ m),
            eC ((Φ ((p : ℤ) * (u₀ : ℤ) + (p : ℤ) ^ m * (w : ℤ)) : ℝ) /
              ((p ^ (m + m) : ℕ) : ℝ)) := by
      have hexp : m + m - 1 = (m - 1) + m := by omega
      rw [hexp, pow_add]
      have hre : ∀ a b : ℕ, ∀ f : ℕ → ℂ,
          ∑ u ∈ Finset.range (a * b), f u =
            ∑ w ∈ Finset.range b, ∑ u₀ ∈ Finset.range a, f (a * w + u₀) := by
        intro a b f
        induction b with
        | zero => simp
        | succ b ih =>
          rw [Nat.mul_succ, Finset.sum_range_add, Finset.sum_range_succ, ih]
      rw [hre (p ^ (m - 1)) (p ^ m), Finset.sum_comm]
      refine Finset.sum_congr rfl fun u₀ _ => Finset.sum_congr rfl fun w _ => ?_
      congr 2
      have hp_eq : (p : ℤ) * ((p ^ (m - 1) * w + u₀ : ℕ) : ℤ) =
          (p : ℤ) * (u₀ : ℤ) + (p : ℤ) ^ m * (w : ℤ) := by
        have hpm : (p : ℤ) * (p : ℤ) ^ (m - 1) = (p : ℤ) ^ m := by
          conv_rhs => rw [show m = (m - 1) + 1 by omega, pow_succ']
        push_cast
        linear_combination (w : ℤ) * hpm
      rw [hp_eq]
    rw [hsplit]
    have hinner : ∀ u₀ ∈ Finset.range (p ^ (m - 1)),
        ∑ w ∈ Finset.range (p ^ m),
          eC ((Φ ((p : ℤ) * (u₀ : ℤ) + (p : ℤ) ^ m * (w : ℤ)) : ℝ) /
            ((p ^ (m + m) : ℕ) : ℝ)) =
        if (p : ℤ) ^ m ∣ D1 ((p : ℤ) * (u₀ : ℤ)) then
          ((p ^ m : ℕ) : ℂ) * eC ((Φ ((p : ℤ) * (u₀ : ℤ)) : ℝ) / ((p ^ (m + m) : ℕ) : ℝ))
        else 0 := by
      intro u₀ _
      have hstep : ∀ w ∈ Finset.range (p ^ m),
          eC ((Φ ((p : ℤ) * (u₀ : ℤ) + (p : ℤ) ^ m * (w : ℤ)) : ℝ) /
              ((p ^ (m + m) : ℕ) : ℝ)) =
            eC ((Φ ((p : ℤ) * (u₀ : ℤ)) : ℝ) / ((p ^ (m + m) : ℕ) : ℝ)) *
              eC (((D1 ((p : ℤ) * (u₀ : ℤ)) * (w : ℤ) : ℤ) : ℝ) / ((p ^ m : ℕ) : ℝ)) := by
        intro w _
        have hsh := hshift1 m hm (by omega) ((p : ℤ) * (u₀ : ℤ)) (w : ℤ) (dvd_mul_right _ _)
        rw [eC_div_eq_of_dvd hpk1 (by simpa using hsh)]
        rw [← eC_add]
        congr 1
        have hpm0 : ((p ^ m : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (pow_ne_zero m hp.ne_zero)
        push_cast [pow_add]
        field_simp [hpm0]
      rw [Finset.sum_congr rfl hstep, ← Finset.mul_sum]
      by_cases hd : (p : ℤ) ^ m ∣ D1 ((p : ℤ) * (u₀ : ℤ))
      · simp only [hd, ite_true]
        have hones : ∀ w ∈ Finset.range (p ^ m),
            eC (((D1 ((p : ℤ) * (u₀ : ℤ)) * (w : ℤ) : ℤ) : ℝ) / ((p ^ m : ℕ) : ℝ)) = 1 := by
          intro w _
          obtain ⟨q, hq⟩ := hd
          have hpm0 : (p : ℝ) ^ m ≠ 0 := pow_ne_zero m (Nat.cast_ne_zero.mpr hp.ne_zero)
          have harg : (((D1 ((p : ℤ) * (u₀ : ℤ)) * (w : ℤ) : ℤ) : ℝ) / ((p ^ m : ℕ) : ℝ)) =
              ((q * (w : ℤ) : ℤ) : ℝ) := by
            have hqR : (D1 ((p : ℤ) * (u₀ : ℤ)) : ℝ) = (p : ℝ) ^ m * (q : ℝ) := by
              exact_mod_cast hq
            push_cast
            rw [hqR]
            field_simp [hpm0]
          rw [harg, eC_intCast]
        rw [Finset.sum_congr rfl hones, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
          mul_one, mul_comm]
      · simp only [hd, ite_false]
        have hnd : ¬ ((p ^ m : ℕ) : ℤ) ∣ D1 ((p : ℤ) * (u₀ : ℤ)) := by simpa using hd
        rw [sum_eC_linear_eq_zero (Nat.one_le_pow m p hp_pos) hnd, mul_zero]
    rw [Finset.sum_congr rfl hinner]
    by_cases hex : ∃ u₀ ∈ Finset.range (p ^ (m - 1)), (p : ℤ) ^ m ∣ D1 ((p : ℤ) * (u₀ : ℤ))
    · obtain ⟨u₀, hu₀, hd₀⟩ := hex
      rw [Finset.sum_eq_single u₀]
      · simp only [hd₀, ite_true, norm_mul, norm_eC, mul_one, Complex.norm_natCast]
        rw [show p ^ (m + m) = (p ^ m) ^ 2 by rw [sq, pow_add]]
        push_cast
        rw [Real.sqrt_sq (by positivity)]
      · intro u₁ hu₁ hne
        have hnd : ¬ (p : ℤ) ^ m ∣ D1 ((p : ℤ) * (u₁ : ℤ)) :=
          fun hd1 => hne (huniq m hm (by omega) u₁ hu₁ u₀ hu₀ hd1 hd₀)
        simp [hnd]
      · intro h; exact absurd hu₀ h
    · push Not at hex
      have h0 : (∑ u₀ ∈ Finset.range (p ^ (m - 1)),
          if (p : ℤ) ^ m ∣ D1 ((p : ℤ) * (u₀ : ℤ)) then
            ((p ^ m : ℕ) : ℂ) * eC ((Φ ((p : ℤ) * (u₀ : ℤ)) : ℝ) / ((p ^ (m + m) : ℕ) : ℝ))
          else 0) = 0 :=
        Finset.sum_eq_zero fun u₀ hu₀ => by simp [hex u₀ hu₀]
      rw [h0, norm_zero]
      exact Real.sqrt_nonneg _
  · -- Odd `k = 2 * m + 1` (`m ≥ 1`).
    have hm : 1 ≤ m := by omega
    have hsplit : (∑ u ∈ Finset.range (p ^ (2 * m + 1 - 1)),
        eC ((Φ ((p : ℤ) * (u : ℤ)) : ℝ) / ((p ^ (2 * m + 1) : ℕ) : ℝ))) =
        ∑ u₀ ∈ Finset.range (p ^ (m - 1)),
          ∑ y ∈ Finset.range p,
            ∑ w ∈ Finset.range (p ^ m),
              eC ((Φ ((p : ℤ) * (u₀ : ℤ) + (p : ℤ) ^ m * (y : ℤ) +
                (p : ℤ) ^ (m + 1) * (w : ℤ)) : ℝ) / ((p ^ (2 * m + 1) : ℕ) : ℝ)) := by
      have hexp : 2 * m + 1 - 1 = (m - 1) + 1 + m := by omega
      rw [hexp, pow_add, pow_add, pow_one]
      have hre : ∀ a b : ℕ, ∀ f : ℕ → ℂ,
          ∑ u ∈ Finset.range (a * b), f u =
            ∑ w ∈ Finset.range b, ∑ u₀ ∈ Finset.range a, f (a * w + u₀) := by
        intro a b f
        induction b with
        | zero => simp
        | succ b ih =>
          rw [Nat.mul_succ, Finset.sum_range_add, Finset.sum_range_succ, ih]
      rw [hre (p ^ (m - 1) * p) (p ^ m)]
      simp_rw [hre (p ^ (m - 1)) p]
      trans (∑ u₀ ∈ Finset.range (p ^ (m - 1)), ∑ w ∈ Finset.range (p ^ m), ∑ y ∈ Finset.range p,
          eC ((Φ ((p : ℤ) * ((p ^ (m - 1) * p * w + (p ^ (m - 1) * y + u₀) : ℕ) : ℤ)) : ℝ) /
            ((p ^ (2 * m + 1) : ℕ) : ℝ)))
      · symm
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun w _ => Finset.sum_comm
      · refine Finset.sum_congr rfl fun u₀ _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun w _ => ?_
        congr 2
        have hpm : (p : ℤ) * (p : ℤ) ^ (m - 1) = (p : ℤ) ^ m := by
          conv_rhs => rw [show m = (m - 1) + 1 by omega, pow_succ']
        have hpm1 : (p : ℤ) * (p : ℤ) ^ (m - 1) * (p : ℤ) = (p : ℤ) ^ (m + 1) := by
          rw [hpm, pow_succ]
        have heq : (p : ℤ) * ((p ^ (m - 1) * p * w + (p ^ (m - 1) * y + u₀) : ℕ) : ℤ) =
            (p : ℤ) * (u₀ : ℤ) + (p : ℤ) ^ m * (y : ℤ) + (p : ℤ) ^ (m + 1) * (w : ℤ) := by
          push_cast
          linear_combination (w : ℤ) * hpm1 + (y : ℤ) * hpm
        rw [heq]
    rw [hsplit]
    have hinner_w : ∀ u₀ ∈ Finset.range (p ^ (m - 1)), ∀ y ∈ Finset.range p,
        ∑ w ∈ Finset.range (p ^ m),
          eC ((Φ ((p : ℤ) * (u₀ : ℤ) + (p : ℤ) ^ m * (y : ℤ) +
              (p : ℤ) ^ (m + 1) * (w : ℤ)) : ℝ) / ((p ^ (2 * m + 1) : ℕ) : ℝ)) =
        if (p : ℤ) ^ m ∣ D1 ((p : ℤ) * (u₀ : ℤ)) then
          ((p ^ m : ℕ) : ℂ) * eC ((Φ ((p : ℤ) * (u₀ : ℤ) + (p : ℤ) ^ m * (y : ℤ)) : ℝ) /
            ((p ^ (2 * m + 1) : ℕ) : ℝ))
        else 0 := by
      intro u₀ _ y _
      set s₁ : ℤ := (p : ℤ) * (u₀ : ℤ) + (p : ℤ) ^ m * (y : ℤ)
      have hs₁_dvd : (p : ℤ) ∣ s₁ := by
        refine dvd_add (dvd_mul_right _ _) ?_
        exact dvd_mul_of_dvd_left (dvd_pow_self _ (by omega)) _
      have hD1_mod : (p : ℤ) ^ m ∣ D1 s₁ - D1 ((p : ℤ) * (u₀ : ℤ)) :=
        (hD1_lip s₁ ((p : ℤ) * (u₀ : ℤ)) hs₁_dvd (dvd_mul_right _ _) m (by omega)).mpr
          ⟨(y : ℤ), by dsimp only [s₁]; ring⟩
      have hstep : ∀ w ∈ Finset.range (p ^ m),
          eC ((Φ (s₁ + (p : ℤ) ^ (m + 1) * (w : ℤ)) : ℝ) / ((p ^ (2 * m + 1) : ℕ) : ℝ)) =
            eC ((Φ s₁ : ℝ) / ((p ^ (2 * m + 1) : ℕ) : ℝ)) *
              eC (((D1 ((p : ℤ) * (u₀ : ℤ)) * (w : ℤ) : ℤ) : ℝ) / ((p ^ m : ℕ) : ℝ)) := by
        intro w _
        have hsh := hshift1 (m + 1) (by omega) (by omega) s₁ (w : ℤ) hs₁_dvd
        have hd_adj : (p : ℤ) ^ (2 * m + 1) ∣
            (Φ s₁ + (p : ℤ) ^ (m + 1) * (w : ℤ) * D1 s₁) -
              (Φ s₁ + (p : ℤ) ^ (m + 1) * (w : ℤ) * D1 ((p : ℤ) * (u₀ : ℤ))) := by
          obtain ⟨q, hq⟩ := hD1_mod
          refine ⟨(w : ℤ) * q, ?_⟩
          have hexp : (p : ℤ) ^ (2 * m + 1) = (p : ℤ) ^ (m + 1) * (p : ℤ) ^ m := by
            rw [← pow_add]; congr 1; omega
          rw [hexp]
          linear_combination (p : ℤ) ^ (m + 1) * (w : ℤ) * hq
        have hcomb := dvd_add hsh hd_adj
        rw [sub_add_sub_cancel] at hcomb
        have hcomb' : ((p ^ (2 * m + 1) : ℕ) : ℤ) ∣
            Φ (s₁ + (p : ℤ) ^ (m + 1) * (w : ℤ)) -
              (Φ s₁ + (p : ℤ) ^ (m + 1) * (w : ℤ) * D1 ((p : ℤ) * (u₀ : ℤ))) := by
          exact_mod_cast hcomb
        rw [eC_div_eq_of_dvd hpk1 hcomb', ← eC_add]
        congr 1
        have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
        push_cast
        rw [show 2 * m + 1 = m + (m + 1) by omega, pow_add]
        field_simp [hp0]
        ring
      rw [Finset.sum_congr rfl hstep, ← Finset.mul_sum]
      by_cases hd : (p : ℤ) ^ m ∣ D1 ((p : ℤ) * (u₀ : ℤ))
      · simp only [hd, ite_true]
        have hones : ∀ w ∈ Finset.range (p ^ m),
            eC (((D1 ((p : ℤ) * (u₀ : ℤ)) * (w : ℤ) : ℤ) : ℝ) / ((p ^ m : ℕ) : ℝ)) = 1 := by
          intro w _
          obtain ⟨q, hq⟩ := hd
          have hpm0 : (p : ℝ) ^ m ≠ 0 := pow_ne_zero m (Nat.cast_ne_zero.mpr hp.ne_zero)
          have harg : (((D1 ((p : ℤ) * (u₀ : ℤ)) * (w : ℤ) : ℤ) : ℝ) / ((p ^ m : ℕ) : ℝ)) =
              ((q * (w : ℤ) : ℤ) : ℝ) := by
            have hqR : (D1 ((p : ℤ) * (u₀ : ℤ)) : ℝ) = (p : ℝ) ^ m * (q : ℝ) := by
              exact_mod_cast hq
            push_cast; rw [hqR]; field_simp [hpm0]
          rw [harg, eC_intCast]
        rw [Finset.sum_congr rfl hones, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
          mul_one, mul_comm]
      · simp only [hd, ite_false]
        have hnd : ¬ ((p ^ m : ℕ) : ℤ) ∣ D1 ((p : ℤ) * (u₀ : ℤ)) := by simpa using hd
        rw [sum_eC_linear_eq_zero (Nat.one_le_pow m p hp_pos) hnd, mul_zero]
    have houter : ∀ u₀ ∈ Finset.range (p ^ (m - 1)),
        ∑ y ∈ Finset.range p, ∑ w ∈ Finset.range (p ^ m),
          eC ((Φ ((p : ℤ) * (u₀ : ℤ) + (p : ℤ) ^ m * (y : ℤ) +
              (p : ℤ) ^ (m + 1) * (w : ℤ)) : ℝ) / ((p ^ (2 * m + 1) : ℕ) : ℝ)) =
        if (p : ℤ) ^ m ∣ D1 ((p : ℤ) * (u₀ : ℤ)) then
          ((p ^ m : ℕ) : ℂ) * ∑ y ∈ Finset.range p,
            eC ((Φ ((p : ℤ) * (u₀ : ℤ) + (p : ℤ) ^ m * (y : ℤ)) : ℝ) /
              ((p ^ (2 * m + 1) : ℕ) : ℝ))
        else 0 := by
      intro u₀ hu₀
      rw [Finset.sum_congr rfl fun y hy => hinner_w u₀ hu₀ y hy]
      by_cases hd : (p : ℤ) ^ m ∣ D1 ((p : ℤ) * (u₀ : ℤ))
      · simp only [hd, ite_true, ← Finset.mul_sum]
      · simp [hd]
    rw [Finset.sum_congr rfl houter]
    by_cases hex : ∃ u₀ ∈ Finset.range (p ^ (m - 1)), (p : ℤ) ^ m ∣ D1 ((p : ℤ) * (u₀ : ℤ))
    · obtain ⟨u₀, hu₀, hd₀⟩ := hex
      rw [Finset.sum_eq_single u₀]
      · simp only [hd₀, ite_true]
        obtain ⟨B, hB⟩ := hd₀
        have hy_step : ∀ y ∈ Finset.range p,
            eC ((Φ ((p : ℤ) * (u₀ : ℤ) + (p : ℤ) ^ m * (y : ℤ)) : ℝ) /
                ((p ^ (2 * m + 1) : ℕ) : ℝ)) =
              eC ((Φ ((p : ℤ) * (u₀ : ℤ)) : ℝ) / ((p ^ (2 * m + 1) : ℕ) : ℝ)) *
                eC (((D2half * (y : ℤ) ^ 2 + B * (y : ℤ) : ℤ) : ℝ) / (p : ℝ)) := by
          intro y _
          have hsh := hshift2 m hm rfl ((p : ℤ) * (u₀ : ℤ)) (y : ℤ) (dvd_mul_right _ _)
          rw [eC_div_eq_of_dvd hpk1 (by simpa using hsh), ← eC_add]
          congr 1
          have hpm0 : ((p ^ (2 * m) : ℕ) : ℝ) ≠ 0 :=
            Nat.cast_ne_zero.mpr (pow_ne_zero (2 * m) hp.ne_zero)
          have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
          have hB_R : (D1 ((p : ℤ) * (u₀ : ℤ)) : ℝ) = ((p : ℝ) ^ m) * (B : ℝ) := by
            exact_mod_cast hB
          push_cast
          rw [hB_R]
          have hpow1 : (p : ℝ) ^ (2 * m + 1) = (p : ℝ) ^ (2 * m) * (p : ℝ) := pow_succ _ _
          have hpow2 : (p : ℝ) ^ m * (p : ℝ) ^ m = (p : ℝ) ^ (2 * m) := by
            rw [← pow_add, two_mul]
          rw [hpow1]
          field_simp [hp0, (pow_ne_zero (2 * m) hp0)]
          linear_combination (y : ℝ) * (B : ℝ) * hpow2
        rw [Finset.sum_congr rfl hy_step, ← Finset.mul_sum, norm_mul, norm_mul,
          Complex.norm_natCast, norm_eC, one_mul]
        have hg := norm_quad_gauss_sum_le hp hp2 (B := B) hD2
        calc
          ((p ^ m : ℕ) : ℝ) *
              ‖∑ y ∈ Finset.range p,
                eC (((D2half * (y : ℤ) ^ 2 + B * (y : ℤ) : ℤ) : ℝ) / (p : ℝ))‖
              ≤ ((p ^ m : ℕ) : ℝ) * Real.sqrt (p : ℝ) :=
                mul_le_mul_of_nonneg_left hg (Nat.cast_nonneg _)
          _ = Real.sqrt ((p ^ (2 * m + 1) : ℕ) : ℝ) := by
                rw [Nat.cast_pow, Nat.cast_pow, pow_succ, Real.sqrt_mul (by positivity),
                  show (p : ℝ) ^ (2 * m) = ((p : ℝ) ^ m) ^ 2 by rw [← pow_mul, mul_comm],
                  Real.sqrt_sq (by positivity)]
      · intro u₁ hu₁ hne
        have hnd : ¬ (p : ℤ) ^ m ∣ D1 ((p : ℤ) * (u₁ : ℤ)) :=
          fun hd1 => hne (huniq m hm (by omega) u₁ hu₁ u₀ hu₀ hd1 hd₀)
        simp [hnd]
      · intro h; exact absurd hu₀ h
    · push Not at hex
      have h0 : (∑ u₀ ∈ Finset.range (p ^ (m - 1)),
          if (p : ℤ) ^ m ∣ D1 ((p : ℤ) * (u₀ : ℤ)) then
            ((p ^ m : ℕ) : ℂ) * ∑ y ∈ Finset.range p,
              eC ((Φ ((p : ℤ) * (u₀ : ℤ) + (p : ℤ) ^ m * (y : ℤ)) : ℝ) /
                ((p ^ (2 * m + 1) : ℕ) : ℝ))
          else 0) = 0 :=
        Finset.sum_eq_zero fun u₀ hu₀ => by simp [hex u₀ hu₀]
      rw [h0, norm_zero]
      exact Real.sqrt_nonneg _

end

end SunHessianInflection
