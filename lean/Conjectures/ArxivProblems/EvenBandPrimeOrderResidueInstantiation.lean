import Mathlib

theorem Conjectures.ArxivProblems.EvenBandPrimeOrderResidueInstantiation : (∀ β ℓ : ℕ, β < 5 → Nat.Prime ℓ → ℓ ≠ 2 → ℓ ≠ 3 → ∃ m r s : ℕ, 0 < m ∧ m ∣ ℓ - 1 ∧ 3 ^ m ≡ 1 [MOD ℓ] ∧ (∀ x y : ℕ, x < m → y < m → 3 ^ x ≡ 3 ^ y [MOD ℓ] → x = y) ∧ r ≤ Nat.lcm 5 m ∧ s ≤ Nat.lcm 5 m ∧ (∀ b : ℕ, b % 5 = β → ((3 ^ b + 2) % ℓ = 0 ↔ b % Nat.lcm 5 m = r)) ∧ (∀ b : ℕ, b % 5 = β → ((2 * 3 ^ b + 1) % ℓ = 0 ↔ b % Nat.lcm 5 m = s))) := by
  intro β ℓ hβ hp hℓ2 hℓ3
  haveI : NeZero ℓ := ⟨by have := hp.two_le; omega⟩
  haveI : Fact ℓ.Prime := ⟨hp⟩
  have hcop3 : Nat.Coprime 3 ℓ := by
    rw [Nat.coprime_comm]
    exact (Nat.Prime.coprime_iff_not_dvd hp).mpr (by
      intro h
      have hle := Nat.le_of_dvd (by norm_num) h
      have hge := hp.two_le
      omega)
  set u : (ZMod ℓ)ˣ := ZMod.unitOfCoprime 3 hcop3 with hu
  have hucoe : (u : ZMod ℓ) = 3 := by simp [u]
  set m := orderOf u with hm
  have hmpos : 0 < m := orderOf_pos u
  have hmdvd : m ∣ ℓ - 1 := by
    have h1 : orderOf u ∣ Fintype.card (ZMod ℓ)ˣ := orderOf_dvd_card
    rw [ZMod.card_units_eq_totient, Nat.totient_prime hp] at h1
    exact h1
  have h3mZ : (3 : ZMod ℓ) ^ m = 1 := by
    have h := pow_orderOf_eq_one u
    have h2 : ((u ^ m : (ZMod ℓ)ˣ) : ZMod ℓ) = 1 := by rw [h]; simp
    simpa [hucoe] using h2
  have h3m : 3 ^ m ≡ 1 [MOD ℓ] := by
    have hcast : ((3 ^ m : ℕ) : ZMod ℓ) = ((1 : ℕ) : ZMod ℓ) := by
      push_cast
      exact h3mZ
    exact (ZMod.natCast_eq_natCast_iff (3 ^ m) 1 ℓ).mp hcast
  have hrangeu : ∀ x y : ℕ, x < m → y < m → u ^ x = u ^ y → x = y := by
    intro x y hx hy hxy
    rcases le_total x y with hle | hle
    · have h3 : u ^ (y - x) = 1 := by
        have h4 : u ^ y = u ^ x * u ^ (y - x) := by
          rw [← pow_add]
          congr 1
          omega
        rw [← hxy] at h4
        exact mul_left_cancel (a := u ^ x) (by simpa using h4.symm)
      have h5 : m ∣ y - x := orderOf_dvd_of_pow_eq_one h3
      have h6 : y - x = 0 := by
        rcases Nat.eq_zero_or_pos (y - x) with h | h
        · exact h
        · have := Nat.le_of_dvd h h5
          omega
      omega
    · have h3 : u ^ (x - y) = 1 := by
        have h4 : u ^ x = u ^ y * u ^ (x - y) := by
          rw [← pow_add]
          congr 1
          omega
        rw [hxy] at h4
        exact mul_left_cancel (a := u ^ y) (by simpa using h4.symm)
      have h5 : m ∣ x - y := orderOf_dvd_of_pow_eq_one h3
      have h6 : x - y = 0 := by
        rcases Nat.eq_zero_or_pos (x - y) with h | h
        · exact h
        · have := Nat.le_of_dvd h h5
          omega
      omega
  have hkey : ∀ x y : ℕ, (3 : ZMod ℓ) ^ x = (3 : ZMod ℓ) ^ y ↔ x % m = y % m := by
    intro x y
    constructor
    · intro hxy
      have hu_xy : u ^ x = u ^ y := by
        apply Units.ext
        simp only [Units.val_pow_eq_pow_val, hucoe]
        exact hxy
      have h1 : u ^ (x % m) = u ^ (y % m) := by
        rw [pow_mod_orderOf, pow_mod_orderOf, hu_xy]
      exact hrangeu (x % m) (y % m) (Nat.mod_lt x hmpos) (Nat.mod_lt y hmpos) h1
    · intro hxy
      have hu_xy : u ^ x = u ^ y := by
        rw [← pow_mod_orderOf u x, hxy, pow_mod_orderOf]
      have h2 : ((u ^ x : (ZMod ℓ)ˣ) : ZMod ℓ) = ((u ^ y : (ZMod ℓ)ˣ) : ZMod ℓ) := by
        rw [hu_xy]
      simpa [hucoe] using h2
  have hrange : ∀ x y : ℕ, x < m → y < m → 3 ^ x ≡ 3 ^ y [MOD ℓ] → x = y := by
    intro x y hx hy hxy
    have hcast : ((3 ^ x : ℕ) : ZMod ℓ) = ((3 ^ y : ℕ) : ZMod ℓ) :=
      (ZMod.natCast_eq_natCast_iff (3 ^ x) (3 ^ y) ℓ).mpr hxy
    push_cast at hcast
    have hmod : x % m = y % m := (hkey x y).mp hcast
    rw [Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at hmod
    exact hmod
  have hlcmpos : 0 < Nat.lcm 5 m :=
    Nat.lcm_pos (by norm_num) hmpos
  have hhelper : ∀ c d : ℕ, Nat.Coprime c ℓ → ∃ r : ℕ, r ≤ Nat.lcm 5 m ∧
      ∀ b : ℕ, b % 5 = β → ((c * 3 ^ b + d) % ℓ = 0 ↔ b % Nat.lcm 5 m = r) := by
    intro c d hcopc
    have hcne : (c : ZMod ℓ) ≠ 0 := by
      intro hc
      have hdvd : ℓ ∣ c := (CharP.cast_eq_zero_iff (ZMod ℓ) ℓ c).mp hc
      have h1 : ℓ ∣ Nat.gcd c ℓ := Nat.dvd_gcd hdvd dvd_rfl
      rw [hcopc] at h1
      have := Nat.le_of_dvd (by norm_num) h1
      have := hp.two_le
      omega
    have hcast0 : ∀ b : ℕ, (c * 3 ^ b + d) % ℓ = 0 ↔
        (c : ZMod ℓ) * (3 : ZMod ℓ) ^ b + (d : ZMod ℓ) = 0 := by
      intro b
      constructor
      · intro hb
        have hdvd : ℓ ∣ c * 3 ^ b + d := Nat.dvd_of_mod_eq_zero hb
        have hcast : ((c * 3 ^ b + d : ℕ) : ZMod ℓ) = 0 :=
          (CharP.cast_eq_zero_iff (ZMod ℓ) ℓ (c * 3 ^ b + d)).mpr hdvd
        push_cast at hcast
        exact hcast
      · intro hb
        have hcast : ((c * 3 ^ b + d : ℕ) : ZMod ℓ) = 0 := by
          push_cast
          exact hb
        have hdvd : ℓ ∣ c * 3 ^ b + d :=
          (CharP.cast_eq_zero_iff (ZMod ℓ) ℓ (c * 3 ^ b + d)).mp hcast
        exact Nat.mod_eq_zero_of_dvd hdvd
    by_cases hex : ∃ b0 : ℕ, b0 % 5 = β ∧ (c * 3 ^ b0 + d) % ℓ = 0
    · obtain ⟨b0, hb0β, hb0⟩ := hex
      refine ⟨b0 % Nat.lcm 5 m, Nat.le_of_lt (Nat.mod_lt b0 hlcmpos), ?_⟩
      intro b hbβ
      have hb0cast := (hcast0 b0).mp hb0
      constructor
      · intro hb
        have hbcast := (hcast0 b).mp hb
        have hceq : (c : ZMod ℓ) * (3 : ZMod ℓ) ^ b =
            (c : ZMod ℓ) * (3 : ZMod ℓ) ^ b0 := by
          linear_combination hbcast - hb0cast
        have h3eq : (3 : ZMod ℓ) ^ b = (3 : ZMod ℓ) ^ b0 :=
          mul_left_cancel₀ hcne hceq
        have hm_eq : b % m = b0 % m := (hkey b b0).mp h3eq
        have h5 : b ≡ b0 [MOD 5] := by
          unfold Nat.ModEq
          rw [hbβ, hb0β]
        have hm' : b ≡ b0 [MOD m] := hm_eq
        have hlcm : b ≡ b0 [MOD Nat.lcm 5 m] :=
          Nat.modEq_and_modEq_iff_modEq_lcm.mp ⟨h5, hm'⟩
        exact hlcm
      · intro hb
        have hlcm : b ≡ b0 [MOD Nat.lcm 5 m] := hb
        have hpair := Nat.modEq_and_modEq_iff_modEq_lcm.mpr hlcm
        have hm_eq : b % m = b0 % m := hpair.2
        have h3eq : (3 : ZMod ℓ) ^ b = (3 : ZMod ℓ) ^ b0 :=
          (hkey b b0).mpr hm_eq
        apply (hcast0 b).mpr
        linear_combination (c : ZMod ℓ) * h3eq + hb0cast
    · refine ⟨Nat.lcm 5 m, le_rfl, ?_⟩
      intro b hbβ
      constructor
      · intro hb
        exact absurd ⟨b, hbβ, hb⟩ hex
      · intro hb
        have hlt := Nat.mod_lt b hlcmpos
        omega
  obtain ⟨r, hrle, hr⟩ := hhelper 1 2 (Nat.coprime_one_left ℓ)
  obtain ⟨s, hsle, hs⟩ := hhelper 2 1 (by
    rw [Nat.coprime_comm]
    exact (Nat.Prime.coprime_iff_not_dvd hp).mpr (by
      intro h
      have hle := Nat.le_of_dvd (by norm_num) h
      have hge := hp.two_le
      omega))
  refine ⟨m, r, s, hmpos, hmdvd, h3m, hrange, hrle, hsle, ?_, ?_⟩
  · intro b hbβ
    have h := hr b hbβ
    simpa using h
  · intro b hbβ
    exact hs b hbβ
