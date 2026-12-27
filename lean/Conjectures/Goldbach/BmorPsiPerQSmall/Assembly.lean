import Mathlib
import Conjectures.Goldbach.BmorPsiPerQSmall.GrhTail
import Conjectures.Goldbach.BmorPsiPerQSmall.MidAll
import Conjectures.Goldbach.BmorPsiPerQSmall.LowAll

noncomputable section

namespace Conjectures.Goldbach.BmorPsiPerQSmall

private lemma sum_even_vonMangoldt_le_log (x : ℕ) (hx : 1 ≤ x) :
    ∑ n ∈ (Finset.range (x + 1)).filter (fun n => Even n),
      ArithmeticFunction.vonMangoldt n ≤ Real.log (x : ℝ) := by
  have hsub :
      (Finset.range (x + 1)).filter (fun n => Even n ∧ ArithmeticFunction.vonMangoldt n ≠ 0) ⊆
        (Finset.Icc 1 (Nat.log 2 x)).image (fun k => 2 ^ k) := by
    intro n hn
    simp only [Finset.mem_filter, Finset.mem_range] at hn
    obtain ⟨hnx, hev, hne⟩ := hn
    have hpp : IsPrimePow n := by
      by_contra h
      exact hne (by simp [ArithmeticFunction.vonMangoldt_apply, h])
    rw [isPrimePow_nat_iff] at hpp
    obtain ⟨p, k, hp, hk, rfl⟩ := hpp
    have h2dvd : 2 ∣ p ^ k := even_iff_two_dvd.mp hev
    have hp2 : p = 2 :=
      (hp.dvd_iff_eq (by decide : 2 ≠ 1)).mp (Nat.Prime.dvd_of_dvd_pow Nat.prime_two h2dvd)
    subst hp2
    rw [Finset.mem_image]
    refine ⟨k, Finset.mem_Icc.mpr ⟨hk, ?_⟩, rfl⟩
    exact Nat.le_log_of_pow_le (by decide) (by omega)
  have h1 :
      ∑ n ∈ (Finset.range (x + 1)).filter (fun n => Even n), ArithmeticFunction.vonMangoldt n ≤
      ∑ n ∈ (Finset.Icc 1 (Nat.log 2 x)).image (fun k => 2 ^ k),
        ArithmeticFunction.vonMangoldt n := by
    calc
      ∑ n ∈ (Finset.range (x + 1)).filter (fun n => Even n), ArithmeticFunction.vonMangoldt n
          = ∑ n ∈ (Finset.range (x + 1)).filter (fun n => Even n ∧ ArithmeticFunction.vonMangoldt n ≠ 0),
              ArithmeticFunction.vonMangoldt n := by
            rw [Finset.sum_filter, Finset.sum_filter]
            refine Finset.sum_congr rfl fun n _ => ?_
            by_cases h : Even n <;> by_cases h0 : ArithmeticFunction.vonMangoldt n = 0 <;> simp [h, h0]
      _ ≤ ∑ n ∈ (Finset.Icc 1 (Nat.log 2 x)).image (fun k => 2 ^ k),
            ArithmeticFunction.vonMangoldt n :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)
  have h2 :
      ∑ n ∈ (Finset.Icc 1 (Nat.log 2 x)).image (fun k => 2 ^ k),
        ArithmeticFunction.vonMangoldt n =
      ∑ k ∈ Finset.Icc 1 (Nat.log 2 x), ArithmeticFunction.vonMangoldt (2 ^ k) := by
    refine Finset.sum_image (fun a _ b _ hab => ?_)
    exact Nat.pow_right_injective (by decide : 1 < 2) hab
  have h3 :
      ∑ k ∈ Finset.Icc 1 (Nat.log 2 x), ArithmeticFunction.vonMangoldt (2 ^ k) =
        (Nat.log 2 x : ℝ) * Real.log 2 := by
    have hterm : ∀ k ∈ Finset.Icc 1 (Nat.log 2 x),
        ArithmeticFunction.vonMangoldt (2 ^ k) = Real.log 2 := by
      intro k hk
      rw [Finset.mem_Icc] at hk
      rw [ArithmeticFunction.vonMangoldt_apply_pow (by omega : k ≠ 0),
          ArithmeticFunction.vonMangoldt_apply_prime Nat.prime_two]
      norm_num
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Nat.card_Icc]
    simp
  have hpow : ((2 : ℕ) ^ Nat.log 2 x : ℝ) ≤ (x : ℝ) := by
    exact_mod_cast Nat.pow_log_le_self 2 (by omega : x ≠ 0)
  have hlog : (Nat.log 2 x : ℝ) * Real.log 2 ≤ Real.log (x : ℝ) := by
    have h2pos : (0 : ℝ) < ((2 : ℕ) ^ Nat.log 2 x : ℝ) := by positivity
    have hl := Real.log_le_log h2pos hpow
    simpa [Real.log_pow] using hl
  linarith [h1, h2, h3, hlog]

private lemma abs_psi_double_sub_odd_le_log {m a n : ℕ} (hm : Odd m) (hcop : a.Coprime (2 * m)) (hn : 1 ≤ n) :
    |∑ k ∈ Finset.range (n + 1) with k % (2 * m) = a % (2 * m),
        ArithmeticFunction.vonMangoldt k -
     ∑ k ∈ Finset.range (n + 1) with k % m = (a % m) % m,
        ArithmeticFunction.vonMangoldt k| ≤ Real.log (n : ℝ) := by
  have ha_odd : a % 2 = 1 := by
    have h2 : a.Coprime 2 := hcop.coprime_dvd_right (dvd_mul_right 2 m)
    have hndvd : ¬ 2 ∣ a := fun h => by
      have := Nat.dvd_gcd h (dvd_refl 2)
      rw [h2.gcd_eq_one] at this
      omega
    omega
  have hcop2m : Nat.Coprime 2 m := Nat.prime_two.coprime_iff_not_dvd.mpr (fun h => by
    obtain ⟨k, rfl⟩ := hm; omega)
  have hsub :
      (Finset.range (n + 1)).filter (fun k => k % (2 * m) = a % (2 * m)) ⊆
      (Finset.range (n + 1)).filter (fun k => k % m = (a % m) % m) := by
    intro k hk
    simp only [Finset.mem_filter, Finset.mem_range] at hk ⊢
    refine ⟨hk.1, ?_⟩
    rw [Nat.mod_mod]
    have h1 := congrArg (fun t => t % m) hk.2
    simpa [Nat.mod_mul_left_mod] using h1
  have hdiff_sub :
      ((Finset.range (n + 1)).filter (fun k => k % m = (a % m) % m)) \
      ((Finset.range (n + 1)).filter (fun k => k % (2 * m) = a % (2 * m))) ⊆
      (Finset.range (n + 1)).filter (fun k => Even k) := by
    intro k hk
    simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_range] at hk ⊢
    refine ⟨hk.1.1, ?_⟩
    rw [Nat.even_iff]
    by_contra hne
    have hk_odd : k % 2 = 1 := by omega
    have hkm : k % m = a % m := by simpa [Nat.mod_mod] using hk.1.2
    have hmod2 : k ≡ a [MOD 2] := by change k % 2 = a % 2; omega
    have hmodm : k ≡ a [MOD m] := hkm
    have hmod2m : k ≡ a [MOD 2 * m] := (Nat.modEq_and_modEq_iff_modEq_mul hcop2m).mp ⟨hmod2, hmodm⟩
    exact hk.2 ⟨hk.1.1, hmod2m⟩
  have hsum_eq :
      ∑ k ∈ (Finset.range (n + 1)).filter (fun k => k % m = (a % m) % m),
        ArithmeticFunction.vonMangoldt k -
      ∑ k ∈ (Finset.range (n + 1)).filter (fun k => k % (2 * m) = a % (2 * m)),
        ArithmeticFunction.vonMangoldt k =
      ∑ k ∈ ((Finset.range (n + 1)).filter (fun k => k % m = (a % m) % m)) \
            ((Finset.range (n + 1)).filter (fun k => k % (2 * m) = a % (2 * m))),
        ArithmeticFunction.vonMangoldt k := by
    rw [Finset.sum_sdiff_eq_sub hsub]
  have hnn : 0 ≤ ∑ k ∈ ((Finset.range (n + 1)).filter (fun k => k % m = (a % m) % m)) \
            ((Finset.range (n + 1)).filter (fun k => k % (2 * m) = a % (2 * m))),
        ArithmeticFunction.vonMangoldt k :=
    Finset.sum_nonneg (fun _ _ => ArithmeticFunction.vonMangoldt_nonneg)
  have hle :
      ∑ k ∈ ((Finset.range (n + 1)).filter (fun k => k % m = (a % m) % m)) \
            ((Finset.range (n + 1)).filter (fun k => k % (2 * m) = a % (2 * m))),
        ArithmeticFunction.vonMangoldt k ≤ Real.log (n : ℝ) :=
    (Finset.sum_le_sum_of_subset_of_nonneg hdiff_sub
      (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)).trans (sum_even_vonMangoldt_le_log n hn)
  rw [abs_sub_comm, abs_of_nonneg (by linarith [hsum_eq, hnn])]
  linarith [hsum_eq, hle]

private lemma double_modulus_sqrt_log {m a n : ℕ} (hm : Odd m) (hcop : a.Coprime (2 * m)) (hn : 1 ≤ n)
    (hodd : |∑ k ∈ Finset.range (n + 1) with k % m = (a % m) % m,
        ArithmeticFunction.vonMangoldt k - (n : ℝ) / (m.totient : ℝ)| ≤ (4 : ℝ) * √(n : ℝ)) :
    |∑ k ∈ Finset.range (n + 1) with k % (2 * m) = a % (2 * m),
        ArithmeticFunction.vonMangoldt k - (n : ℝ) / ((2 * m).totient : ℝ)| ≤
      (4 : ℝ) * √(n : ℝ) + Real.log (n : ℝ) := by
  have hcop2m : Nat.Coprime 2 m := Nat.prime_two.coprime_iff_not_dvd.mpr (fun h => by
    obtain ⟨k, rfl⟩ := hm; omega)
  have htot : (2 * m).totient = m.totient := by
    rw [Nat.totient_mul hcop2m, Nat.totient_two, one_mul]
  have hdiff_abs := abs_psi_double_sub_odd_le_log hm hcop hn
  rw [htot]
  have htri := abs_add_le
    (∑ k ∈ (Finset.range (n + 1)).filter (fun k => k % (2 * m) = a % (2 * m)), ArithmeticFunction.vonMangoldt k -
     ∑ k ∈ (Finset.range (n + 1)).filter (fun k => k % m = (a % m) % m), ArithmeticFunction.vonMangoldt k)
    (∑ k ∈ (Finset.range (n + 1)).filter (fun k => k % m = (a % m) % m), ArithmeticFunction.vonMangoldt k -
     (n : ℝ) / (m.totient : ℝ))
  have heq :
      (∑ k ∈ (Finset.range (n + 1)).filter (fun k => k % (2 * m) = a % (2 * m)), ArithmeticFunction.vonMangoldt k -
       ∑ k ∈ (Finset.range (n + 1)).filter (fun k => k % m = (a % m) % m), ArithmeticFunction.vonMangoldt k) +
      (∑ k ∈ (Finset.range (n + 1)).filter (fun k => k % m = (a % m) % m), ArithmeticFunction.vonMangoldt k -
       (n : ℝ) / (m.totient : ℝ)) =
      ∑ k ∈ (Finset.range (n + 1)).filter (fun k => k % (2 * m) = a % (2 * m)), ArithmeticFunction.vonMangoldt k -
      (n : ℝ) / (m.totient : ℝ) := by ring
  rw [heq] at htri
  linarith

private lemma quad_to_double_odd_sqrt_log {m a n : ℕ}
    (hm3 : 3 ≤ m) (hm26 : m ≤ 26) (hm : Odd m) (ha : a < 2 * m) (hcop : a.Coprime (2 * m))
    (hn1 : (10 : ℕ) ^ (11 : ℕ) ≤ n) (hn2 : n ≤ (10 : ℕ) ^ (12 : ℕ))
    (h_c83f : ∀ (x1 x2 x3 : ℕ), (3 : ℕ) ≤ x1 → x1 ≤ (105 : ℕ) → Even x1 → (4 : ℕ) ∣ x1 →
      x2 < x1 → x2.Coprime x1 → (10 : ℕ) ^ (11 : ℕ) ≤ x3 → x3 ≤ (10 : ℕ) ^ (12 : ℕ) →
      |∑ x12 ∈ Finset.range (x3 + (1 : ℕ)) with x12 % x1 = x2 % x1,
        ArithmeticFunction.vonMangoldt x12 - ↑x3 / ↑x1.totient| ≤ (4 : ℝ) * √↑x3 + Real.log ↑x3) :
    |∑ k ∈ Finset.range (n + 1) with k % (2 * m) = a % (2 * m),
        ArithmeticFunction.vonMangoldt k - (n : ℝ) / ((2 * m).totient : ℝ)| ≤
      (8 : ℝ) * √(n : ℝ) + (2 : ℝ) * Real.log (n : ℝ) := by
  have ha_c2 : a.Coprime 2 := hcop.coprime_dvd_right (dvd_mul_right 2 m)
  have ha_cm : a.Coprime m := hcop.coprime_dvd_right (dvd_mul_left m 2)
  have ha_c4 : a.Coprime 4 := by
    have h4 : (4 : ℕ) = 2 ^ 2 := by norm_num
    rw [h4]
    exact ha_c2.pow_right 2
  have ha1_cop : a.Coprime (4 * m) := ha_c4.mul_right ha_cm
  have ha2_c2 : (a + 2 * m).Coprime 2 := by
    have h2 : a % 2 = 1 := by
      have hndvd : ¬ 2 ∣ a := fun h => by
        have := Nat.dvd_gcd h (dvd_refl 2)
        rw [ha_c2.gcd_eq_one] at this
        omega
      omega
    exact (Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)).symm
  have ha2_c4 : (a + 2 * m).Coprime 4 := by
    have h4 : (4 : ℕ) = 2 ^ 2 := by norm_num
    rw [h4]
    exact ha2_c2.pow_right 2
  have ha2_cm : (a + 2 * m).Coprime m := by
    unfold Nat.Coprime
    rw [Nat.gcd_comm, Nat.gcd_rec]
    have hmod : (a + 2 * m) % m = a % m := by
      rw [show a + 2 * m = a + m * 2 by ring, Nat.add_mul_mod_self_left]
    rw [hmod, ← Nat.gcd_rec, Nat.gcd_comm]
    exact ha_cm
  have ha2_cop : (a + 2 * m).Coprime (4 * m) := ha2_c4.mul_right ha2_cm
  have hb1 := h_c83f (4 * m) a n (by omega) (by omega) ⟨2 * m, by ring⟩ ⟨m, by ring⟩
    (by omega) ha1_cop hn1 hn2
  have hb2 := h_c83f (4 * m) (a + 2 * m) n (by omega) (by omega) ⟨2 * m, by ring⟩ ⟨m, by ring⟩
    (by omega) ha2_cop hn1 hn2
  have hcop2m : Nat.Coprime 2 m := Nat.prime_two.coprime_iff_not_dvd.mpr (fun h => by
    obtain ⟨k, rfl⟩ := hm; omega)
  have hcop4m : Nat.Coprime 4 m := by
    have h4 : (4 : ℕ) = 2 ^ 2 := by norm_num
    rw [h4]
    exact hcop2m.pow_left 2
  have htot4 : (4 * m).totient = 2 * (2 * m).totient := by
    rw [Nat.totient_mul hcop4m, Nat.totient_mul hcop2m,
      show (4 : ℕ).totient = 2 by decide, Nat.totient_two, one_mul]
  let S1 := (Finset.range (n + 1)).filter (fun k => k % (4 * m) = a % (4 * m))
  let S2 := (Finset.range (n + 1)).filter (fun k => k % (4 * m) = (a + 2 * m) % (4 * m))
  let S := (Finset.range (n + 1)).filter (fun k => k % (2 * m) = a % (2 * m))
  have hdisj : Disjoint S1 S2 := by
    rw [Finset.disjoint_left]
    intro k hk1 hk2
    have h1 := (Finset.mem_filter.mp hk1).2
    have h2 := (Finset.mem_filter.mp hk2).2
    rw [Nat.mod_eq_of_lt (by omega : a < 4 * m)] at h1
    rw [Nat.mod_eq_of_lt (by omega : a + 2 * m < 4 * m)] at h2
    omega
  have hunion : S = S1 ∪ S2 := by
    ext k
    simp only [S, S1, S2, Finset.mem_union, Finset.mem_filter, Finset.mem_range]
    rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt (by omega : a < 4 * m),
        Nat.mod_eq_of_lt (by omega : a + 2 * m < 4 * m)]
    constructor
    · rintro ⟨hk, hkm⟩
      have hdiv := Nat.div_add_mod k (2 * m)
      have hdiv2 := Nat.div_add_mod (k / (2 * m)) 2
      have hpar : k / (2 * m) % 2 = 0 ∨ k / (2 * m) % 2 = 1 := by omega
      rcases hpar with he | ho
      · left
        refine ⟨hk, ?_⟩
        have hq : k = (4 * m) * (k / (2 * m) / 2) + a := by
          conv_lhs => rw [← hdiv, ← hdiv2, he, hkm]
          ring
        rw [hq, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
      · right
        refine ⟨hk, ?_⟩
        have hq : k = (4 * m) * (k / (2 * m) / 2) + (a + 2 * m) := by
          conv_lhs => rw [← hdiv, ← hdiv2, ho, hkm]
          ring
        rw [hq, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    · rintro (⟨hk, h1⟩ | ⟨hk, h2⟩)
      · refine ⟨hk, ?_⟩
        have h1' := congrArg (fun t => t % (2 * m)) h1
        rw [show 4 * m = (2 * m) * 2 by ring, Nat.mod_mul_right_mod] at h1'
        rw [h1', Nat.mod_eq_of_lt ha]
      · refine ⟨hk, ?_⟩
        have h2' := congrArg (fun t => t % (2 * m)) h2
        rw [show 4 * m = (2 * m) * 2 by ring, Nat.mod_mul_right_mod] at h2'
        rw [h2', Nat.add_mod_right, Nat.mod_eq_of_lt ha]
  have hsum :
      ∑ k ∈ S, ArithmeticFunction.vonMangoldt k =
      ∑ k ∈ S1, ArithmeticFunction.vonMangoldt k + ∑ k ∈ S2, ArithmeticFunction.vonMangoldt k := by
    rw [hunion, Finset.sum_union hdisj]
  have hmain_split :
      (n : ℝ) / ((2 * m).totient : ℝ) =
      (n : ℝ) / ((4 * m).totient : ℝ) + (n : ℝ) / ((4 * m).totient : ℝ) := by
    rw [htot4]
    push_cast
    ring
  have hrew :
      ∑ k ∈ S, ArithmeticFunction.vonMangoldt k - (n : ℝ) / ((2 * m).totient : ℝ) =
      (∑ k ∈ S1, ArithmeticFunction.vonMangoldt k - (n : ℝ) / ((4 * m).totient : ℝ)) +
      (∑ k ∈ S2, ArithmeticFunction.vonMangoldt k - (n : ℝ) / ((4 * m).totient : ℝ)) := by
    rw [hsum, hmain_split]; ring
  change |∑ k ∈ S, ArithmeticFunction.vonMangoldt k - (n : ℝ) / ((2 * m).totient : ℝ)| ≤ _
  rw [hrew]
  exact (abs_add_le _ _).trans (by linarith [hb1, hb2])

private lemma quad_to_odd_sqrt_log {m a n : ℕ}
    (hm3 : 3 ≤ m) (hm26 : m ≤ 26) (hm : Odd m) (ha : a < m) (hcop : a.Coprime m)
    (hn1 : (10 : ℕ) ^ (11 : ℕ) ≤ n) (hn2 : n ≤ (10 : ℕ) ^ (12 : ℕ))
    (h_c83f : ∀ (x1 x2 x3 : ℕ), (3 : ℕ) ≤ x1 → x1 ≤ (105 : ℕ) → Even x1 → (4 : ℕ) ∣ x1 →
      x2 < x1 → x2.Coprime x1 → (10 : ℕ) ^ (11 : ℕ) ≤ x3 → x3 ≤ (10 : ℕ) ^ (12 : ℕ) →
      |∑ x12 ∈ Finset.range (x3 + (1 : ℕ)) with x12 % x1 = x2 % x1,
        ArithmeticFunction.vonMangoldt x12 - ↑x3 / ↑x1.totient| ≤ (4 : ℝ) * √↑x3 + Real.log ↑x3) :
    |∑ k ∈ Finset.range (n + 1) with k % m = a % m,
        ArithmeticFunction.vonMangoldt k - (n : ℝ) / (m.totient : ℝ)| ≤
      (8 : ℝ) * √(n : ℝ) + (3 : ℝ) * Real.log (n : ℝ) := by
  let a' : ℕ := if a % 2 = 1 then a else a + m
  have ha'_lt : a' < 2 * m := by
    dsimp [a']; split_ifs <;> omega
  have ha'_odd : a' % 2 = 1 := by
    obtain ⟨t, ht⟩ := hm
    dsimp [a']; split_ifs <;> omega
  have ha'_mod : a' % m = a := by
    dsimp [a']
    split_ifs
    · exact Nat.mod_eq_of_lt ha
    · rw [Nat.add_mod_right, Nat.mod_eq_of_lt ha]
  have ha'_cop2 : a'.Coprime 2 := (Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)).symm
  have ha'_copm : a'.Coprime m := by
    unfold Nat.Coprime
    rw [Nat.gcd_comm, Nat.gcd_rec, ha'_mod, ← Nat.mod_eq_of_lt ha, ← Nat.gcd_rec, Nat.gcd_comm]
    exact hcop
  have ha'_cop : a'.Coprime (2 * m) := ha'_cop2.mul_right ha'_copm
  have h2m := quad_to_double_odd_sqrt_log hm3 hm26 hm ha'_lt ha'_cop hn1 hn2 h_c83f
  have hdiff := abs_psi_double_sub_odd_le_log (n := n) hm ha'_cop (by norm_num at hn1; omega)
  have hcop2m : Nat.Coprime 2 m := Nat.prime_two.coprime_iff_not_dvd.mpr (fun h => by
    obtain ⟨k, rfl⟩ := hm; omega)
  have htot : (2 * m).totient = m.totient := by
    rw [Nat.totient_mul hcop2m, Nat.totient_two, one_mul]
  rw [htot] at h2m
  rw [ha'_mod] at hdiff
  have htri := abs_add_le
    (∑ k ∈ (Finset.range (n + 1)).filter (fun k => k % m = a % m), ArithmeticFunction.vonMangoldt k -
     ∑ k ∈ (Finset.range (n + 1)).filter (fun k => k % (2 * m) = a' % (2 * m)), ArithmeticFunction.vonMangoldt k)
    (∑ k ∈ (Finset.range (n + 1)).filter (fun k => k % (2 * m) = a' % (2 * m)), ArithmeticFunction.vonMangoldt k -
     (n : ℝ) / (m.totient : ℝ))
  have heq :
      (∑ k ∈ (Finset.range (n + 1)).filter (fun k => k % m = a % m), ArithmeticFunction.vonMangoldt k -
       ∑ k ∈ (Finset.range (n + 1)).filter (fun k => k % (2 * m) = a' % (2 * m)), ArithmeticFunction.vonMangoldt k) +
      (∑ k ∈ (Finset.range (n + 1)).filter (fun k => k % (2 * m) = a' % (2 * m)), ArithmeticFunction.vonMangoldt k -
       (n : ℝ) / (m.totient : ℝ)) =
      ∑ k ∈ (Finset.range (n + 1)).filter (fun k => k % m = a % m), ArithmeticFunction.vonMangoldt k -
      (n : ℝ) / (m.totient : ℝ) := by ring
  rw [heq] at htri
  rw [abs_sub_comm] at hdiff
  linarith

private lemma log_1e11_le : Real.log ((10 : ℝ) ^ 11) ≤ (25.65 : ℝ) := by
  have hpow : ((10 : ℝ) ^ 11) ≤ (2 : ℝ) ^ 37 := by norm_num
  have hlog2 : Real.log (2 : ℝ) ≤ (0.6931471808 : ℝ) := by linarith [Real.log_two_lt_d9]
  calc Real.log ((10 : ℝ) ^ 11)
      ≤ Real.log ((2 : ℝ) ^ 37) := Real.log_le_log (by norm_num) hpow
    _ = (37 : ℝ) * Real.log (2 : ℝ) := by rw [Real.log_pow]; norm_num
    _ ≤ (25.65 : ℝ) := by linarith

private lemma eight_sqrt_log_le_bmor_rhs {x : ℝ} (hx : (10 ^ 11 : ℝ) ≤ x) :
    (8 : ℝ) * √x + (3 : ℝ) * Real.log x + 1 ≤ (9600 : ℝ) / 10 ^ 7 * x / Real.log x := by
  have hx0 : (0 : ℝ) < x := by linarith
  have hlogx_pos : (0 : ℝ) < Real.log x := Real.log_pos (by linarith)
  rw [le_div_iff₀ hlogx_pos]
  set x0 : ℝ := 10 ^ 11
  have hx0_pos : (0 : ℝ) < x0 := by dsimp [x0]; norm_num
  set s : ℝ := √(x / x0)
  have hs1 : (1 : ℝ) ≤ s := by
    dsimp [s]
    have hdiv : (1 : ℝ) ≤ x / x0 := (one_le_div hx0_pos).mpr hx
    calc (1 : ℝ) = √1 := Real.sqrt_one.symm
      _ ≤ √(x / x0) := Real.sqrt_le_sqrt hdiv
  have hs_pos : (0 : ℝ) < s := by linarith
  have hs2 : s ^ 2 = x / x0 := Real.sq_sqrt (div_nonneg hx0.le hx0_pos.le)
  have hx_eq : x = x0 * s ^ 2 := by
    rw [hs2]; field_simp [hx0_pos.ne']
  have hsqx_eq : √x = √x0 * s := by
    rw [hx_eq, Real.sqrt_mul hx0_pos.le, Real.sqrt_sq hs_pos.le]
  have hr0_le : √x0 ≤ (316228 : ℝ) := by
    rw [Real.sqrt_le_iff]
    constructor
    · norm_num
    · dsimp [x0]; norm_num
  have hlog_step : Real.log (x / x0) ≤ 2 * (s - 1) := by
    have hsq : Real.log (x / x0) = 2 * Real.log s := by
      rw [← hs2, Real.log_pow]; norm_num
    have hls : Real.log s ≤ s - 1 := Real.log_le_sub_one_of_pos hs_pos
    linarith
  have hlog_ub : Real.log x ≤ 2 * s + 23.65 := by
    have hsplit : Real.log x = Real.log x0 + Real.log (x / x0) := by
      rw [Real.log_div hx0.ne' hx0_pos.ne']; ring
    have hL0 : Real.log x0 ≤ 25.65 := log_1e11_le
    linarith
  have hsqx_ub : √x ≤ 316228 * s := by
    rw [hsqx_eq]
    exact mul_le_mul_of_nonneg_right hr0_le hs_pos.le
  have hfac1 : (8 : ℝ) * √x + (3 : ℝ) * Real.log x + 1 ≤ 2529830 * s + 71.95 := by linarith
  have hprod : ((8 : ℝ) * √x + (3 : ℝ) * Real.log x + 1) * Real.log x ≤
      (2529830 * s + 71.95) * (2 * s + 23.65) :=
    mul_le_mul hfac1 hlog_ub hlogx_pos.le (by linarith)
  have hquad : (2529830 * s + 71.95) * (2 * s + 23.65) ≤ (9600 : ℝ) / 10 ^ 7 * (x0 * s ^ 2) := by
    dsimp [x0]
    nlinarith [sq_nonneg (s - 1), hs1]
  rw [← hx_eq] at hquad
  exact hprod.trans hquad

private lemma eight_sqrt_log_to_bmor_real {q a : ℕ} {x : ℝ}
    (hq3 : 3 ≤ q) (hx : (10 ^ 11 : ℝ) ≤ x)
    (hnat : |∑ k ∈ Finset.range (Nat.floor x + 1) with k % q = (a % q) % q,
        ArithmeticFunction.vonMangoldt k - (Nat.floor x : ℝ) / (q.totient : ℝ)| ≤
      (8 : ℝ) * √(Nat.floor x : ℝ) + (3 : ℝ) * Real.log (Nat.floor x : ℝ)) :
    |(∑ k ∈ Finset.range (Nat.floor x + 1),
        if k % q = a % q then ArithmeticFunction.vonMangoldt k else 0) - x / (q.totient : ℝ)| ≤
      (9600 : ℝ) / 10 ^ 7 * x / Real.log x := by
  set n := Nat.floor x
  have hq0 : 0 < q := by omega
  have hx_nn : (0 : ℝ) ≤ x := by linarith
  have hn_le : (n : ℝ) ≤ x := Nat.floor_le hx_nn
  have hx_lt : x < (n : ℝ) + 1 := Nat.lt_floor_add_one x
  have hn_ge : 100000000000 ≤ n := Nat.le_floor (by norm_num at hx ⊢; linarith)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hsum_eq :
      (∑ k ∈ Finset.range (n + 1), if k % q = a % q then ArithmeticFunction.vonMangoldt k else 0) =
      ∑ k ∈ Finset.range (n + 1) with k % q = (a % q) % q, ArithmeticFunction.vonMangoldt k := by
    rw [Finset.sum_filter, Nat.mod_mod]
  rw [hsum_eq]
  have hphi_ge2 : (2 : ℝ) ≤ (q.totient : ℝ) := by
    have hq2 : 2 ≤ q.totient :=
      Nat.le_of_dvd (Nat.totient_pos.mpr hq0) (Nat.totient_even (by omega : 2 < q)).two_dvd
    exact_mod_cast hq2
  have hphi_pos : (0 : ℝ) < (q.totient : ℝ) := by linarith
  have hdiff_x : |x / (q.totient : ℝ) - (n : ℝ) / (q.totient : ℝ)| ≤ 1 := by
    rw [← sub_div, abs_of_nonneg (div_nonneg (by linarith) hphi_pos.le)]
    rw [div_le_one hphi_pos]
    linarith
  have htri :
      |∑ k ∈ Finset.range (n + 1) with k % q = (a % q) % q, ArithmeticFunction.vonMangoldt k - x / (q.totient : ℝ)| ≤
      |∑ k ∈ Finset.range (n + 1) with k % q = (a % q) % q, ArithmeticFunction.vonMangoldt k - (n : ℝ) / (q.totient : ℝ)| +
      |x / (q.totient : ℝ) - (n : ℝ) / (q.totient : ℝ)| := by
    have heq :
        (∑ k ∈ Finset.range (n + 1) with k % q = (a % q) % q, ArithmeticFunction.vonMangoldt k) - x / (q.totient : ℝ) =
        ((∑ k ∈ Finset.range (n + 1) with k % q = (a % q) % q, ArithmeticFunction.vonMangoldt k) - (n : ℝ) / (q.totient : ℝ)) -
        (x / (q.totient : ℝ) - (n : ℝ) / (q.totient : ℝ)) := by ring
    rw [heq]
    exact abs_sub _ _
  have hsq_mono : √(n : ℝ) ≤ √x := Real.sqrt_le_sqrt hn_le
  have hlog_mono : Real.log (n : ℝ) ≤ Real.log x := Real.log_le_log hn_pos hn_le
  have hcomb :
      |∑ k ∈ Finset.range (n + 1) with k % q = (a % q) % q, ArithmeticFunction.vonMangoldt k - x / (q.totient : ℝ)| ≤
      (8 : ℝ) * √x + (3 : ℝ) * Real.log x + 1 := by
    linarith
  exact hcomb.trans (eight_sqrt_log_le_bmor_rhs hx)

private lemma log_plus_one_le_1042_slack {x : ℝ} (hx : (10 ^ 11 : ℝ) ≤ x) :
    Real.log x + 1 ≤ ((9600 : ℝ) / 10 ^ 7 - 1 / 1042) * x / Real.log x := by
  have hx0 : (0 : ℝ) < x := by linarith
  have hlogx_pos : (0 : ℝ) < Real.log x := Real.log_pos (by linarith)
  rw [le_div_iff₀ hlogx_pos]
  set x0 : ℝ := 10 ^ 11
  have hx0_pos : (0 : ℝ) < x0 := by dsimp [x0]; norm_num
  set s : ℝ := √(x / x0)
  have hs1 : (1 : ℝ) ≤ s := by
    dsimp [s]
    have hdiv : (1 : ℝ) ≤ x / x0 := (one_le_div hx0_pos).mpr hx
    calc (1 : ℝ) = √1 := Real.sqrt_one.symm
      _ ≤ √(x / x0) := Real.sqrt_le_sqrt hdiv
  have hs_pos : (0 : ℝ) < s := by linarith
  have hs2 : s ^ 2 = x / x0 := Real.sq_sqrt (div_nonneg hx0.le hx0_pos.le)
  have hx_eq : x = x0 * s ^ 2 := by
    rw [hs2]; field_simp [hx0_pos.ne']
  have hlog_step : Real.log (x / x0) ≤ 2 * (s - 1) := by
    have hsq : Real.log (x / x0) = 2 * Real.log s := by
      rw [← hs2, Real.log_pow]; norm_num
    have hls : Real.log s ≤ s - 1 := Real.log_le_sub_one_of_pos hs_pos
    linarith
  have hlog_ub : Real.log x ≤ 2 * s + 23.65 := by
    have hsplit : Real.log x = Real.log x0 + Real.log (x / x0) := by
      rw [Real.log_div hx0.ne' hx0_pos.ne']; ring
    have hL0 : Real.log x0 ≤ 25.65 := log_1e11_le
    linarith
  have hprod : (Real.log x + 1) * Real.log x ≤ (2 * s + 24.65) * (2 * s + 23.65) :=
    mul_le_mul (by linarith) hlog_ub hlogx_pos.le (by linarith)
  have hquad : (2 * s + 24.65) * (2 * s + 23.65) ≤ ((9600 : ℝ) / 10 ^ 7 - 1 / 1042) * (x0 * s ^ 2) := by
    dsimp [x0]
    nlinarith [sq_nonneg (s - 1), hs1]
  rw [← hx_eq] at hquad
  exact hprod.trans hquad

private lemma double_small6_1042_to_bmor_real {m a : ℕ} {x : ℝ}
    (hm : m = 29 ∨ m = 31 ∨ m = 37 ∨ m = 41 ∨ m = 43 ∨ m = 47)
    (ha : a.Coprime (2 * m)) (hx1 : (10 ^ 11 : ℝ) ≤ x) (hx2 : x ≤ (519 * 10 ^ 9 : ℝ)) :
    |(∑ k ∈ Finset.range (Nat.floor x + 1),
        if k % (2 * m) = a % (2 * m) then ArithmeticFunction.vonMangoldt k else 0) - x / ((2 * m).totient : ℝ)| ≤
      (9600 : ℝ) / 10 ^ 7 * x / Real.log x := by
  have hm_odd : Odd m := by rcases hm with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have hm3 : 3 ≤ m := by rcases hm with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  set n := Nat.floor x
  have hx_nn : (0 : ℝ) ≤ x := by linarith
  have hn_le : (n : ℝ) ≤ x := Nat.floor_le hx_nn
  have hx_lt : x < (n : ℝ) + 1 := Nat.lt_floor_add_one x
  have hn_lo : 100000000000 ≤ n := Nat.le_floor (by norm_num at hx1 ⊢; linarith)
  have hn_hi : n ≤ 519000000000 := Nat.floor_le_of_le (by norm_num at hx2 ⊢; linarith)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hx_pos : (0 : ℝ) < x := lt_of_lt_of_le hn_pos hn_le
  have ha_m : a.Coprime m := ha.coprime_dvd_right (dvd_mul_left m 2)
  have ham_cop : (a % m).Coprime m := by
    unfold Nat.Coprime at ha_m ⊢; rw [← Nat.gcd_rec, Nat.gcd_comm]; exact ha_m
  have ham_lt : a % m < m := Nat.mod_lt a (by omega)
  have hsmall := bmor_w3_small6_nat m (a % m) n hm ham_lt ham_cop (by omega) (by omega)
  rw [add_zero] at hsmall
  have hpsi_m :
      Bmor10797aCore.Grid.psi m (a % m) n =
      ∑ k ∈ Finset.range (n + 1) with k % m = (a % m) % m, ArithmeticFunction.vonMangoldt k := by
    unfold Bmor10797aCore.Grid.psi
    rw [Nat.mod_eq_of_lt ham_lt]
  rw [hpsi_m] at hsmall
  have hdiff := abs_psi_double_sub_odd_le_log (n := n) hm_odd ha (by omega)
  have hcop2m : Nat.Coprime 2 m := Nat.prime_two.coprime_iff_not_dvd.mpr (fun h => by
    obtain ⟨k, rfl⟩ := hm_odd; omega)
  have htot : (2 * m).totient = m.totient := by
    rw [Nat.totient_mul hcop2m, Nat.totient_two, one_mul]
  have hnat :
      |∑ k ∈ Finset.range (n + 1) with k % (2 * m) = a % (2 * m),
          ArithmeticFunction.vonMangoldt k - (n : ℝ) / ((2 * m).totient : ℝ)| ≤
      (n : ℝ) / (1042 * Real.log (n : ℝ)) + Real.log (n : ℝ) := by
    rw [htot]
    have htri := abs_add_le
      (∑ k ∈ (Finset.range (n + 1)).filter (fun k => k % (2 * m) = a % (2 * m)), ArithmeticFunction.vonMangoldt k -
       ∑ k ∈ (Finset.range (n + 1)).filter (fun k => k % m = (a % m) % m), ArithmeticFunction.vonMangoldt k)
      (∑ k ∈ (Finset.range (n + 1)).filter (fun k => k % m = (a % m) % m), ArithmeticFunction.vonMangoldt k -
       (n : ℝ) / (m.totient : ℝ))
    have heq :
        (∑ k ∈ (Finset.range (n + 1)).filter (fun k => k % (2 * m) = a % (2 * m)), ArithmeticFunction.vonMangoldt k -
         ∑ k ∈ (Finset.range (n + 1)).filter (fun k => k % m = (a % m) % m), ArithmeticFunction.vonMangoldt k) +
        (∑ k ∈ (Finset.range (n + 1)).filter (fun k => k % m = (a % m) % m), ArithmeticFunction.vonMangoldt k -
         (n : ℝ) / (m.totient : ℝ)) =
        ∑ k ∈ (Finset.range (n + 1)).filter (fun k => k % (2 * m) = a % (2 * m)), ArithmeticFunction.vonMangoldt k -
        (n : ℝ) / (m.totient : ℝ) := by ring
    rw [heq] at htri
    linarith
  have hsum_eq :
      (∑ k ∈ Finset.range (n + 1), if k % (2 * m) = a % (2 * m) then ArithmeticFunction.vonMangoldt k else 0) =
      ∑ k ∈ Finset.range (n + 1) with k % (2 * m) = a % (2 * m), ArithmeticFunction.vonMangoldt k := by
    rw [Finset.sum_filter]
  rw [hsum_eq]
  have hphi_ge2 : (2 : ℝ) ≤ ((2 * m).totient : ℝ) := by
    have hq2 : 2 ≤ (2 * m).totient :=
      Nat.le_of_dvd (Nat.totient_pos.mpr (by omega)) (Nat.totient_even (by omega : 2 < 2 * m)).two_dvd
    exact_mod_cast hq2
  have hphi_pos : (0 : ℝ) < ((2 * m).totient : ℝ) := by linarith
  have hdiff_x : |x / ((2 * m).totient : ℝ) - (n : ℝ) / ((2 * m).totient : ℝ)| ≤ 1 := by
    rw [← sub_div, abs_of_nonneg (div_nonneg (by linarith) hphi_pos.le)]
    rw [div_le_one hphi_pos]; linarith
  have htri2 :
      |∑ k ∈ Finset.range (n + 1) with k % (2 * m) = a % (2 * m), ArithmeticFunction.vonMangoldt k - x / ((2 * m).totient : ℝ)| ≤
      |∑ k ∈ Finset.range (n + 1) with k % (2 * m) = a % (2 * m), ArithmeticFunction.vonMangoldt k - (n : ℝ) / ((2 * m).totient : ℝ)| +
      |x / ((2 * m).totient : ℝ) - (n : ℝ) / ((2 * m).totient : ℝ)| := by
    have heq :
        (∑ k ∈ Finset.range (n + 1) with k % (2 * m) = a % (2 * m), ArithmeticFunction.vonMangoldt k) - x / ((2 * m).totient : ℝ) =
        ((∑ k ∈ Finset.range (n + 1) with k % (2 * m) = a % (2 * m), ArithmeticFunction.vonMangoldt k) - (n : ℝ) / ((2 * m).totient : ℝ)) -
        (x / ((2 * m).totient : ℝ) - (n : ℝ) / ((2 * m).totient : ℝ)) := by ring
    rw [heq]; exact abs_sub _ _
  have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith [show (1 : ℝ) < (n : ℝ) by exact_mod_cast (by omega : 1 < n)])
  have hlogn_ge1 : (1 : ℝ) ≤ Real.log (n : ℝ) := by
    have he1 : Real.exp 1 ≤ (n : ℝ) :=
      le_trans (le_of_lt (Real.exp_one_lt_d9.trans (by norm_num : (2.7182818286 : ℝ) < 3)))
        (by exact_mod_cast (by omega : 3 ≤ n))
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log (n : ℝ) := Real.log_le_log (Real.exp_pos 1) he1
  have hnx_ratio : (n : ℝ) / Real.log (n : ℝ) ≤ x / Real.log x := by
    rw [div_le_div_iff₀ hlogn_pos hlogx_pos]
    have hlog_step : Real.log x - Real.log (n : ℝ) ≤ (x - (n : ℝ)) / (n : ℝ) := by
      rw [← Real.log_div hx_pos.ne' hn_pos.ne']
      exact (Real.log_le_sub_one_of_pos (div_pos hx_pos hn_pos)).trans_eq (div_sub_one hn_pos.ne')
    have hmul : (n : ℝ) * (Real.log x - Real.log (n : ℝ)) ≤ x - (n : ℝ) := by
      have h1 := mul_le_mul_of_nonneg_left hlog_step hn_pos.le
      rwa [mul_div_cancel₀ _ hn_pos.ne'] at h1
    have h2 : x - (n : ℝ) ≤ (x - (n : ℝ)) * Real.log (n : ℝ) :=
      le_mul_of_one_le_right (by linarith) hlogn_ge1
    linarith
  have h1042 : (n : ℝ) / (1042 * Real.log (n : ℝ)) ≤ x / (1042 * Real.log x) := by
    have h1 : (n : ℝ) / (1042 * Real.log (n : ℝ)) = (1 / 1042) * ((n : ℝ) / Real.log (n : ℝ)) := by ring
    have h2 : x / (1042 * Real.log x) = (1 / 1042) * (x / Real.log x) := by ring
    rw [h1, h2]; exact mul_le_mul_of_nonneg_left hnx_ratio (by norm_num)
  have hlog_mono : Real.log (n : ℝ) ≤ Real.log x := Real.log_le_log hn_pos hn_le
  have hslack := log_plus_one_le_1042_slack hx1
  have hsum_rhs : x / (1042 * Real.log x) + ((9600 : ℝ) / 10 ^ 7 - 1 / 1042) * x / Real.log x =
      (9600 : ℝ) / 10 ^ 7 * x / Real.log x := by ring
  linarith

private lemma grhThreshold_small6_le {q : ℕ}
    (hq : q = 29 ∨ q = 31 ∨ q = 37 ∨ q = 41 ∨ q = 43 ∨ q = 47 ∨
          q = 58 ∨ q = 62 ∨ q = 74 ∨ q = 82 ∨ q = 86 ∨ q = 94) :
    grhThreshold q ≤ 519 * 10 ^ 9 := by
  have hall : ∀ k ∈ ({29, 31, 37, 41, 43, 47, 58, 62, 74, 82, 86, 94} : Finset ℕ),
      grhThreshold k ≤ 519 * 10 ^ 9 := by decide +kernel
  apply hall q
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private lemma odd_prime_27_52_cases {m : ℕ} (hm1 : 27 ≤ m) (hm2 : m ≤ 52) (hodd : Odd m) (hp : Nat.Prime m) :
    m = 29 ∨ m = 31 ∨ m = 37 ∨ m = 41 ∨ m = 43 ∨ m = 47 := by
  have hfin : ∀ t : Fin 53, 27 ≤ t.val → t.val % 2 = 1 → t.val.Prime →
      t.val = 29 ∨ t.val = 31 ∨ t.val = 37 ∨ t.val = 41 ∨ t.val = 43 ∨ t.val = 47 := by
    decide +kernel
  exact hfin ⟨m, by omega⟩ hm1 (Nat.odd_iff.mp hodd) hp

private lemma log_9140000000_le : Real.log (9140000000 : ℝ) ≤ (22.9361 : ℝ) := by
  have hpow : (9140000000 : ℝ) ≤ (2 : ℝ) ^ 33 * (1003888 / 1000000 : ℝ) ^ 16 := by norm_num
  have h1 : Real.log (9140000000 : ℝ) ≤ Real.log ((2 : ℝ) ^ 33 * (1003888 / 1000000 : ℝ) ^ 16) :=
    Real.log_le_log (by norm_num) hpow
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow] at h1
  have hlog2 : Real.log (2 : ℝ) ≤ (0.6931471808 : ℝ) := by linarith [Real.log_two_lt_d9]
  have hlogc : Real.log (1003888 / 1000000 : ℝ) ≤ (3888 / 1000000 : ℝ) := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1003888 / 1000000)
    linarith
  norm_num at h1 ⊢
  linarith

private lemma sqrt_log_le_bmor_rhs {x : ℝ} (hx : (9140000000 : ℝ) ≤ x) :
    (4 : ℝ) * √x + Real.log x + 1 ≤ (9600 : ℝ) / 10 ^ 7 * x / Real.log x := by
  have hx0 : (0 : ℝ) < x := by linarith
  have hlogx_pos : (0 : ℝ) < Real.log x := Real.log_pos (by linarith)
  rw [le_div_iff₀ hlogx_pos]
  set x0 : ℝ := 9140000000
  have hx0_pos : (0 : ℝ) < x0 := by dsimp [x0]; norm_num
  set s : ℝ := √(x / x0)
  have hs1 : (1 : ℝ) ≤ s := by
    dsimp [s]
    have hdiv : (1 : ℝ) ≤ x / x0 := (one_le_div hx0_pos).mpr hx
    calc (1 : ℝ) = √1 := Real.sqrt_one.symm
      _ ≤ √(x / x0) := Real.sqrt_le_sqrt hdiv
  have hs_pos : (0 : ℝ) < s := by linarith
  have hs2 : s ^ 2 = x / x0 := Real.sq_sqrt (div_nonneg hx0.le hx0_pos.le)
  have hx_eq : x = x0 * s ^ 2 := by
    rw [hs2]; field_simp [hx0_pos.ne']
  have hsqx_eq : √x = √x0 * s := by
    rw [hx_eq, Real.sqrt_mul hx0_pos.le, Real.sqrt_sq hs_pos.le]
  have hr0_le : √x0 ≤ (95603.35 : ℝ) := by
    rw [Real.sqrt_le_iff]
    constructor
    · norm_num
    · dsimp [x0]; norm_num
  have hlog_step : Real.log (x / x0) ≤ 2 * (s - 1) := by
    have hsq : Real.log (x / x0) = 2 * Real.log s := by
      rw [← hs2, Real.log_pow]; norm_num
    have hls : Real.log s ≤ s - 1 := Real.log_le_sub_one_of_pos hs_pos
    linarith
  have hlog_ub : Real.log x ≤ 2 * s + 20.9361 := by
    have hsplit : Real.log x = Real.log x0 + Real.log (x / x0) := by
      rw [Real.log_div hx0.ne' hx0_pos.ne']; ring
    have hL0 : Real.log x0 ≤ 22.9361 := log_9140000000_le
    linarith
  have hsqx_ub : √x ≤ 95603.35 * s := by
    rw [hsqx_eq]
    exact mul_le_mul_of_nonneg_right hr0_le hs_pos.le
  have hfac1 : (4 : ℝ) * √x + Real.log x + 1 ≤ 382415.4 * s + 21.9361 := by linarith
  have hprod : ((4 : ℝ) * √x + Real.log x + 1) * Real.log x ≤
      (382415.4 * s + 21.9361) * (2 * s + 20.9361) :=
    mul_le_mul hfac1 hlog_ub hlogx_pos.le (by linarith)
  have hquad : (382415.4 * s + 21.9361) * (2 * s + 20.9361) ≤ (9600 : ℝ) / 10 ^ 7 * (x0 * s ^ 2) := by
    dsimp [x0]
    nlinarith [sq_nonneg (s - 1), hs1]
  rw [← hx_eq] at hquad
  exact hprod.trans hquad

private lemma sqrt_log_to_bmor_real {q a : ℕ} {x : ℝ}
    (hq3 : 3 ≤ q) (hx : (9140000000 : ℝ) ≤ x)
    (hnat : |∑ k ∈ Finset.range (Nat.floor x + 1) with k % q = (a % q) % q,
        ArithmeticFunction.vonMangoldt k - (Nat.floor x : ℝ) / (q.totient : ℝ)| ≤
      (4 : ℝ) * √(Nat.floor x : ℝ) + Real.log (Nat.floor x : ℝ)) :
    |(∑ k ∈ Finset.range (Nat.floor x + 1),
        if k % q = a % q then ArithmeticFunction.vonMangoldt k else 0) - x / (q.totient : ℝ)| ≤
      (9600 : ℝ) / 10 ^ 7 * x / Real.log x := by
  set n := Nat.floor x
  have hq0 : 0 < q := by omega
  have hx_nn : (0 : ℝ) ≤ x := by linarith
  have hn_le : (n : ℝ) ≤ x := Nat.floor_le hx_nn
  have hx_lt : x < (n : ℝ) + 1 := Nat.lt_floor_add_one x
  have hn_ge : 9140000000 ≤ n := Nat.le_floor hx
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hsum_eq :
      (∑ k ∈ Finset.range (n + 1), if k % q = a % q then ArithmeticFunction.vonMangoldt k else 0) =
      ∑ k ∈ Finset.range (n + 1) with k % q = (a % q) % q, ArithmeticFunction.vonMangoldt k := by
    rw [Finset.sum_filter, Nat.mod_mod]
  rw [hsum_eq]
  have hphi_ge2 : (2 : ℝ) ≤ (q.totient : ℝ) := by
    have hq2 : 2 ≤ q.totient :=
      Nat.le_of_dvd (Nat.totient_pos.mpr hq0) (Nat.totient_even (by omega : 2 < q)).two_dvd
    exact_mod_cast hq2
  have hphi_pos : (0 : ℝ) < (q.totient : ℝ) := by linarith
  have hdiff_x : |x / (q.totient : ℝ) - (n : ℝ) / (q.totient : ℝ)| ≤ 1 := by
    rw [← sub_div, abs_of_nonneg (div_nonneg (by linarith) hphi_pos.le)]
    rw [div_le_one hphi_pos]
    linarith
  have htri :
      |∑ k ∈ Finset.range (n + 1) with k % q = (a % q) % q, ArithmeticFunction.vonMangoldt k - x / (q.totient : ℝ)| ≤
      |∑ k ∈ Finset.range (n + 1) with k % q = (a % q) % q, ArithmeticFunction.vonMangoldt k - (n : ℝ) / (q.totient : ℝ)| +
      |x / (q.totient : ℝ) - (n : ℝ) / (q.totient : ℝ)| := by
    have heq :
        (∑ k ∈ Finset.range (n + 1) with k % q = (a % q) % q, ArithmeticFunction.vonMangoldt k) - x / (q.totient : ℝ) =
        ((∑ k ∈ Finset.range (n + 1) with k % q = (a % q) % q, ArithmeticFunction.vonMangoldt k) - (n : ℝ) / (q.totient : ℝ)) -
        (x / (q.totient : ℝ) - (n : ℝ) / (q.totient : ℝ)) := by ring
    rw [heq]
    exact abs_sub _ _
  have hsq_mono : √(n : ℝ) ≤ √x := Real.sqrt_le_sqrt hn_le
  have hlog_mono : Real.log (n : ℝ) ≤ Real.log x := Real.log_le_log hn_pos hn_le
  have hcomb :
      |∑ k ∈ Finset.range (n + 1) with k % q = (a % q) % q, ArithmeticFunction.vonMangoldt k - x / (q.totient : ℝ)| ≤
      (4 : ℝ) * √x + Real.log x + 1 := by
    linarith
  exact hcomb.trans (sqrt_log_le_bmor_rhs hx)

theorem bmor_psi_per_q_small_of_parts
    (hGRH : Conjectures.Goldbach.GmUnsmoothPsiApAux.GRHHyp)
    (h_ae6c : ∀ (x1 x2 x3 : ℕ), (3 : ℕ) ≤ x1 → x1 ≤ (105 : ℕ) → x2 < x1 → x2.Coprime x1 →
      (9000000000 : ℕ) ≤ x3 → x3 ≤ (10 : ℕ) ^ (10 : ℕ) →
      |∑ x10 ∈ Finset.range (x3 + (1 : ℕ)) with x10 % x1 = x2 % x1,
        ArithmeticFunction.vonMangoldt x10 - ↑x3 / ↑x1.totient| ≤ (4 : ℝ) * √↑x3 + Real.log ↑x3)
    (h_2151 : ∀ (x1 x2 x3 : ℕ), (3 : ℕ) ≤ x1 → x1 ≤ (105 : ℕ) → x2 < x1 → x2.Coprime x1 →
      (10 : ℕ) ^ (10 : ℕ) ≤ x3 → x3 ≤ (10 : ℕ) ^ (12 : ℕ) → x3 ≤ (100000000000 : ℕ) →
      |∑ x11 ∈ Finset.range (x3 + (1 : ℕ)) with x11 % x1 = x2 % x1,
        ArithmeticFunction.vonMangoldt x11 - ↑x3 / ↑x1.totient| ≤ (4 : ℝ) * √↑x3 + Real.log ↑x3)
    (h_c83f : ∀ (x1 x2 x3 : ℕ), (3 : ℕ) ≤ x1 → x1 ≤ (105 : ℕ) → Even x1 → (4 : ℕ) ∣ x1 →
      x2 < x1 → x2.Coprime x1 → (10 : ℕ) ^ (11 : ℕ) ≤ x3 → x3 ≤ (10 : ℕ) ^ (12 : ℕ) →
      |∑ x12 ∈ Finset.range (x3 + (1 : ℕ)) with x12 % x1 = x2 % x1,
        ArithmeticFunction.vonMangoldt x12 - ↑x3 / ↑x1.totient| ≤ (4 : ℝ) * √↑x3 + Real.log ↑x3)
    (h_2ad0 : ∀ (x1 x2 x3 : ℕ), (3 : ℕ) ≤ x1 → x1 ≤ (52 : ℕ) → Odd x1 → ¬Nat.Prime x1 →
      x2 < x1 → x2.Coprime x1 → (10 : ℕ) ^ (10 : ℕ) ≤ x3 → (10 : ℕ) ^ (11 : ℕ) < x3 → x3 ≤ (10 : ℕ) ^ (12 : ℕ) →
      |∑ x13 ∈ Finset.range (x3 + (1 : ℕ)) with x13 % x1 = x2 % x1,
        ArithmeticFunction.vonMangoldt x13 - ↑x3 / ↑x1.totient| ≤ (4 : ℝ) * √↑x3) :
    (let ψAP := fun (x : ℝ) (q a : ℕ) =>
        ∑ n ∈ Finset.range (Nat.floor x + 1),
        if n % q = a % q then ArithmeticFunction.vonMangoldt n else 0
      ∀ (q a : ℕ) (x : ℝ),
        3 ≤ q → q ≤ 105 → a.Coprime q → (2 * 10 ^ 9 : ℝ) ≤ x →
            |ψAP x q a - x / (q.totient : ℝ)| ≤ (9600 : ℝ) / 10 ^ 7 * x / Real.log x) := by
  dsimp only
  intro q a x hq3 hq105 ha hx
  by_cases hlow : x ≤ (9140000000 : ℝ)
  · exact bmor_w2_low_real q a x hq3 hq105 ha hx hlow
  by_cases hhi : (599 * 10 ^ 9 : ℝ) ≤ x
  · exact bmor_grh_tail hGRH q a x hq3 hq105 ha hhi
  have hgt_low : (9140000000 : ℝ) ≤ x := le_of_not_ge hlow
  have hlt_hi : x ≤ (599 * 10 ^ 9 : ℝ) := le_of_not_ge hhi
  set n := Nat.floor x
  have hn_ge : 9140000000 ≤ n := Nat.le_floor hgt_low
  have hn_le : n ≤ 599 * 10 ^ 9 := by
    have h1 : x ≤ ((599 * 10 ^ 9 : ℕ) : ℝ) := by norm_num at hlt_hi ⊢; exact hlt_hi
    exact Nat.floor_le_of_le h1
  have ha'_lt : a % q < q := Nat.mod_lt a (by omega)
  have ha'_cop : (a % q).Coprime q := by
    unfold Nat.Coprime at ha ⊢
    rw [← Nat.gcd_rec, Nat.gcd_comm]
    exact ha
  by_cases hmid11 : x < (10 ^ 11 : ℝ)
  · refine sqrt_log_to_bmor_real hq3 hgt_low ?_
    have hn_le11 : n ≤ 100000000000 := by
      have h1 : x ≤ ((100000000000 : ℕ) : ℝ) := by norm_num at hmid11 ⊢; linarith
      exact Nat.floor_le_of_le h1
    by_cases h10 : n ≤ (10 : ℕ) ^ (10 : ℕ)
    · exact h_ae6c q (a % q) n hq3 hq105 ha'_lt ha'_cop (by omega) h10
    · exact h_2151 q (a % q) n hq3 hq105 ha'_lt ha'_cop (by omega) (by norm_num at hn_le11 ⊢; omega) hn_le11
  have hge11 : (10 ^ 11 : ℝ) ≤ x := le_of_not_gt hmid11
  have hn_ge11 : (10 : ℕ) ^ (11 : ℕ) ≤ n := by
    have h1 : (((10 : ℕ) ^ (11 : ℕ) : ℕ) : ℝ) ≤ x := by norm_num at hge11 ⊢; exact hge11
    exact Nat.le_floor h1
  have hn_le12 : n ≤ (10 : ℕ) ^ (12 : ℕ) := by norm_num at hn_le ⊢; omega
  rcases Nat.even_or_odd q with hev | hodd
  · by_cases h4 : (4 : ℕ) ∣ q
    · exact sqrt_log_to_bmor_real hq3 hgt_low
        (h_c83f q (a % q) n hq3 hq105 hev h4 ha'_lt ha'_cop hn_ge11 hn_le12)
    · set m := q / 2
      have hq2m : q = 2 * m := by obtain ⟨k, hk⟩ := hev; omega
      have hm_odd : Odd m := by
        rcases Nat.even_or_odd m with ⟨k, hk⟩ | h
        · exact absurd ⟨k, by omega⟩ h4
        · exact h
      have hm3 : 3 ≤ m := by obtain ⟨k, hk⟩ := hm_odd; omega
      have hm52 : m ≤ 52 := by omega
      have hcop_2m : (a % q).Coprime (2 * m) := hq2m ▸ ha'_cop
      by_cases hm26 : m ≤ 26
      · refine eight_sqrt_log_to_bmor_real hq3 hge11 ?_
        have hq2m_res := quad_to_double_odd_sqrt_log hm3 hm26 hm_odd (hq2m ▸ ha'_lt) hcop_2m hn_ge11 hn_le12 h_c83f
        have hlog_nn : (0 : ℝ) ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by norm_num at hn_ge11; omega : 1 ≤ n))
        have hcast :
            |∑ k ∈ Finset.range (n + 1) with k % q = (a % q) % q,
                ArithmeticFunction.vonMangoldt k - (n : ℝ) / (q.totient : ℝ)| ≤
            (8 : ℝ) * √(n : ℝ) + (2 : ℝ) * Real.log (n : ℝ) := by
          simpa only [← hq2m] using hq2m_res
        linarith
      · by_cases hp : Nat.Prime m
        · have hm6 := odd_prime_27_52_cases (by omega) hm52 hm_odd hp
          by_cases h519 : x ≤ (519 * 10 ^ 9 : ℝ)
          · have hres := double_small6_1042_to_bmor_real hm6 (hq2m ▸ ha) hge11 h519
            simpa only [← hq2m] using hres
          · have hq6 : q = 29 ∨ q = 31 ∨ q = 37 ∨ q = 41 ∨ q = 43 ∨ q = 47 ∨
                q = 58 ∨ q = 62 ∨ q = 74 ∨ q = 82 ∨ q = 86 ∨ q = 94 := by
              rcases hm6 with hm_eq | hm_eq | hm_eq | hm_eq | hm_eq | hm_eq <;> (rw [hq2m, hm_eq]; decide)
            have hth : (grhThreshold q : ℝ) ≤ (519 * 10 ^ 9 : ℝ) := by
              exact_mod_cast grhThreshold_small6_le hq6
            exact bmor_grh_tail_per_q hGRH q a x hq3 hq105 ha (hth.trans (le_of_not_ge h519))
        · refine sqrt_log_to_bmor_real hq3 hgt_low ?_
          by_cases hn_eq11 : n ≤ 100000000000
          · exact h_2151 q (a % q) n hq3 hq105 ha'_lt ha'_cop (by norm_num at hn_ge11 ⊢; omega) hn_le12 hn_eq11
          · have hn_gt11 : (10 : ℕ) ^ (11 : ℕ) < n := by norm_num at hn_eq11 ⊢; omega
            have hcop_m : (a % q).Coprime m := hcop_2m.coprime_dvd_right (dvd_mul_left m 2)
            have hcop_am : ((a % q) % m).Coprime m := by
              unfold Nat.Coprime at hcop_m ⊢
              rw [← Nat.gcd_rec, Nat.gcd_comm]
              exact hcop_m
            have hlt_am : (a % q) % m < m := Nat.mod_lt _ (by omega)
            have h_odd_m := h_2ad0 m ((a % q) % m) n hm3 hm52 hm_odd hp hlt_am hcop_am
              (by norm_num at hn_ge11 ⊢; omega) hn_gt11 hn_le12
            have hres := double_modulus_sqrt_log hm_odd hcop_2m (by omega) h_odd_m
            simpa only [← hq2m] using hres
  · by_cases hq52 : q ≤ 52
    · by_cases hq26 : q ≤ 26
      · refine eight_sqrt_log_to_bmor_real hq3 hge11 ?_
        have hres := quad_to_odd_sqrt_log hq3 hq26 hodd ha'_lt ha'_cop hn_ge11 hn_le12 h_c83f
        simpa [Nat.mod_mod] using hres
      · by_cases hp : Nat.Prime q
        · have hq6 := odd_prime_27_52_cases (by omega) hq52 hodd hp
          by_cases h519 : x ≤ (519 * 10 ^ 9 : ℝ)
          · exact bmor_w3_small6_real q a x hq6 ha hge11 h519
          · have hq12 : q = 29 ∨ q = 31 ∨ q = 37 ∨ q = 41 ∨ q = 43 ∨ q = 47 ∨
                q = 58 ∨ q = 62 ∨ q = 74 ∨ q = 82 ∨ q = 86 ∨ q = 94 := by
              rcases hq6 with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
            have hth : (grhThreshold q : ℝ) ≤ (519 * 10 ^ 9 : ℝ) := by
              exact_mod_cast grhThreshold_small6_le hq12
            exact bmor_grh_tail_per_q hGRH q a x hq3 hq105 ha (hth.trans (le_of_not_ge h519))
        · refine sqrt_log_to_bmor_real hq3 hgt_low ?_
          by_cases hn_eq11 : n ≤ 100000000000
          · exact h_2151 q (a % q) n hq3 hq105 ha'_lt ha'_cop (by norm_num at hn_ge11 ⊢; omega) hn_le12 hn_eq11
          · have hn_gt11 : (10 : ℕ) ^ (11 : ℕ) < n := by norm_num at hn_eq11 ⊢; omega
            have hlog_nn : (0 : ℝ) ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
            exact (h_2ad0 q (a % q) n hq3 hq52 hodd hp ha'_lt ha'_cop (by norm_num at hn_ge11 ⊢; omega) hn_gt11 hn_le12).trans
              (le_add_of_nonneg_right hlog_nn)
    · by_cases hth : x ≤ (grhThreshold q : ℝ)
      · exact bmor_w3_mid_real q a x (by omega) hq105 hodd ha hge11 hth
      · exact bmor_grh_tail_per_q hGRH q a x hq3 hq105 ha (le_of_not_ge hth)

end Conjectures.Goldbach.BmorPsiPerQSmall

end
