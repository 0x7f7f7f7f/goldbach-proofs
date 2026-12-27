import Mathlib

theorem Conjectures.ArxivProblems.EvenBandConcreteBlockingSetAssembly : (∀ t B β : ℕ, 0 < t → β < 5 → ∃ L : Finset ℕ, ∃ m r s : ℕ → ℕ, L = (2 ^ (6 * t - 1) + 1).divisors.filter (fun ℓ => Nat.Prime ℓ ∧ ℓ ≠ 3 ∧ ℓ ≠ 11 ∧ ℓ ≤ 2 * 3 ^ B + 1) ∧ (∀ ℓ ∈ L, 0 < m ℓ ∧ m ℓ ∣ ℓ - 1 ∧ 3 ^ m ℓ ≡ 1 [MOD ℓ] ∧ (∀ x y : ℕ, x < m ℓ → y < m ℓ → 3 ^ x ≡ 3 ^ y [MOD ℓ] → x = y) ∧ r ℓ ≤ Nat.lcm 5 (m ℓ) ∧ s ℓ ≤ Nat.lcm 5 (m ℓ) ∧ (∀ b : ℕ, b % 5 = β → ((3 ^ b + 2) % ℓ = 0 ↔ b % Nat.lcm 5 (m ℓ) = r ℓ)) ∧ (∀ b : ℕ, b % 5 = β → ((2 * 3 ^ b + 1) % ℓ = 0 ↔ b % Nat.lcm 5 (m ℓ) = s ℓ))) ∧ (β ≠ 2 → ∀ b : ℕ, 2 ≤ b → b ≤ B → b % 5 = β → (∀ ℓ ∈ L, b % Nat.lcm 5 (m ℓ) ≠ r ℓ) → ∀ ℓ : ℕ, Nat.Prime ℓ → ℓ ∣ 2 ^ (6 * t - 1) + 1 → (3 ^ b + 2) % ℓ ≠ 0) ∧ (β ≠ 3 → ∀ b : ℕ, 2 ≤ b → b ≤ B → b % 5 = β → (∀ ℓ ∈ L, b % Nat.lcm 5 (m ℓ) ≠ s ℓ) → ∀ ℓ : ℕ, Nat.Prime ℓ → ℓ ∣ 2 ^ (6 * t - 1) + 1 → (2 * 3 ^ b + 1) % ℓ ≠ 0) ∧ (∀ b d : ℕ, 2 ≤ b → b ≤ B → 2 ≤ d → d ≤ B → b % 5 = 2 → d % 5 = 2 → (∀ ℓ ∈ L, (1 + 3 ^ b + 3 ^ d) % ℓ ≠ 0) → ∀ ℓ : ℕ, Nat.Prime ℓ → ℓ ∣ 2 ^ (6 * t - 1) + 1 → (1 + 3 ^ b + 3 ^ d) % ℓ ≠ 0)) := by
  intro t B β ht hβ
  have hD121 : ∀ β ℓ : ℕ, β < 5 → Nat.Prime ℓ → ℓ ≠ 2 → ℓ ≠ 3 → ∃ m r s : ℕ, 0 < m ∧ m ∣ ℓ - 1 ∧ 3 ^ m ≡ 1 [MOD ℓ] ∧ (∀ x y : ℕ, x < m → y < m → 3 ^ x ≡ 3 ^ y [MOD ℓ] → x = y) ∧ r ≤ Nat.lcm 5 m ∧ s ≤ Nat.lcm 5 m ∧ (∀ b : ℕ, b % 5 = β → ((3 ^ b + 2) % ℓ = 0 ↔ b % Nat.lcm 5 m = r)) ∧ (∀ b : ℕ, b % 5 = β → ((2 * 3 ^ b + 1) % ℓ = 0 ↔ b % Nat.lcm 5 m = s)) := by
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

  set N := 2 ^ (6 * t - 1) + 1 with hNdef
  have hNpos : 0 < N := by rw [hNdef]; positivity
  have hNodd : N % 2 = 1 := by
    obtain ⟨k, hk⟩ : 2 ∣ 2 ^ (6 * t - 1) := dvd_pow_self 2 (by omega)
    rw [hNdef, hk]
    omega
  have hℓ2 : ∀ ℓ : ℕ, ℓ ∣ N → ℓ ≠ 2 := by
    intro ℓ hd h2
    subst h2
    obtain ⟨k, hk⟩ := hd
    omega
  have hex : ∀ ℓ : ℕ, ∃ m r s : ℕ, Nat.Prime ℓ → ℓ ≠ 2 → ℓ ≠ 3 →
      0 < m ∧ m ∣ ℓ - 1 ∧ 3 ^ m ≡ 1 [MOD ℓ] ∧
      (∀ x y : ℕ, x < m → y < m → 3 ^ x ≡ 3 ^ y [MOD ℓ] → x = y) ∧
      r ≤ Nat.lcm 5 m ∧ s ≤ Nat.lcm 5 m ∧
      (∀ b : ℕ, b % 5 = β → ((3 ^ b + 2) % ℓ = 0 ↔ b % Nat.lcm 5 m = r)) ∧
      (∀ b : ℕ, b % 5 = β → ((2 * 3 ^ b + 1) % ℓ = 0 ↔ b % Nat.lcm 5 m = s)) := by
    intro ℓ
    by_cases h : Nat.Prime ℓ ∧ ℓ ≠ 2 ∧ ℓ ≠ 3
    · obtain ⟨m, r, s, hm⟩ := hD121 β ℓ hβ h.1 h.2.1 h.2.2
      exact ⟨m, r, s, fun _ _ _ => hm⟩
    · exact ⟨1, 0, 0, fun hp h2 h3 => absurd ⟨hp, h2, h3⟩ h⟩
  choose m r s hmrs using hex
  set L := N.divisors.filter (fun ℓ => Nat.Prime ℓ ∧ ℓ ≠ 3 ∧ ℓ ≠ 11 ∧ ℓ ≤ 2 * 3 ^ B + 1) with hLdef
  have hmem : ∀ ℓ : ℕ, ℓ ∈ L ↔ ℓ ∣ N ∧ Nat.Prime ℓ ∧ ℓ ≠ 3 ∧ ℓ ≠ 11 ∧ ℓ ≤ 2 * 3 ^ B + 1 := by
    intro ℓ
    rw [hLdef, Finset.mem_filter, Nat.mem_divisors]
    constructor
    · rintro ⟨⟨hd, -⟩, hp, h3, h11, hle⟩
      exact ⟨hd, hp, h3, h11, hle⟩
    · rintro ⟨hd, hp, h3, h11, hle⟩
      exact ⟨⟨hd, hNpos.ne'⟩, hp, h3, h11, hle⟩
  have hprops : ∀ ℓ ∈ L, 0 < m ℓ ∧ m ℓ ∣ ℓ - 1 ∧ 3 ^ m ℓ ≡ 1 [MOD ℓ] ∧
      (∀ x y : ℕ, x < m ℓ → y < m ℓ → 3 ^ x ≡ 3 ^ y [MOD ℓ] → x = y) ∧
      r ℓ ≤ Nat.lcm 5 (m ℓ) ∧ s ℓ ≤ Nat.lcm 5 (m ℓ) ∧
      (∀ b : ℕ, b % 5 = β → ((3 ^ b + 2) % ℓ = 0 ↔ b % Nat.lcm 5 (m ℓ) = r ℓ)) ∧
      (∀ b : ℕ, b % 5 = β → ((2 * 3 ^ b + 1) % ℓ = 0 ↔ b % Nat.lcm 5 (m ℓ) = s ℓ)) := by
    intro ℓ hℓ
    have h := (hmem ℓ).mp hℓ
    exact hmrs ℓ h.2.1 (hℓ2 ℓ h.1) h.2.2.1
  have h3mod11 : ∀ b : ℕ, 3 ^ b ≡ 3 ^ (b % 5) [MOD 11] := by
    intro b
    have h5 : (3 : ℕ) ^ 5 ≡ 1 [MOD 11] := by norm_num [Nat.ModEq]
    calc 3 ^ b = 3 ^ (5 * (b / 5) + b % 5) := by rw [Nat.div_add_mod]
      _ = (3 ^ 5) ^ (b / 5) * 3 ^ (b % 5) := by rw [pow_add, pow_mul]
      _ ≡ 1 ^ (b / 5) * 3 ^ (b % 5) [MOD 11] := (h5.pow (b / 5)).mul (Nat.ModEq.refl _)
      _ = 3 ^ (b % 5) := by simp
  have hcase : ∀ v ℓ : ℕ, Nat.Prime ℓ → ℓ ∣ N → 0 < v → v ≤ 2 * 3 ^ B + 1 →
      v % 3 ≠ 0 → v % 11 ≠ 0 → (ℓ ∈ L → v % ℓ ≠ 0) → v % ℓ ≠ 0 := by
    intro v ℓ hp hd hvpos hvle hv3 hv11 hL
    by_cases h3 : ℓ = 3
    · subst h3
      exact hv3
    by_cases h11 : ℓ = 11
    · subst h11
      exact hv11
    by_cases hle : ℓ ≤ 2 * 3 ^ B + 1
    · exact hL ((hmem ℓ).mpr ⟨hd, hp, h3, h11, hle⟩)
    · intro hzero
      have hdvd : ℓ ∣ v := Nat.dvd_of_mod_eq_zero hzero
      have hle2 := Nat.le_of_dvd hvpos hdvd
      omega
  refine ⟨L, m, r, s, rfl, hprops, ?_, ?_, ?_⟩
  · intro hβ2 b hb2 hbB hb5 havoid ℓ hp hd
    have h3b : 3 ^ b ≤ 3 ^ B := Nat.pow_le_pow_right (by norm_num) hbB
    have h3B : 1 ≤ 3 ^ B := Nat.one_le_pow B 3 (by norm_num)
    refine hcase (3 ^ b + 2) ℓ hp hd (by positivity) (by omega) ?_ ?_ ?_
    · obtain ⟨k, hk⟩ : 3 ∣ 3 ^ b := dvd_pow_self 3 (by omega)
      rw [hk]
      omega
    · have hmod := (h3mod11 b).add_right 2
      rw [hb5] at hmod
      unfold Nat.ModEq at hmod
      interval_cases β <;> norm_num at hmod <;> omega
    · intro hℓ hzero
      obtain ⟨-, -, -, -, -, -, hA, -⟩ := hprops ℓ hℓ
      exact havoid ℓ hℓ ((hA b hb5).mp hzero)
  · intro hβ3 b hb2 hbB hb5 havoid ℓ hp hd
    have h3b : 3 ^ b ≤ 3 ^ B := Nat.pow_le_pow_right (by norm_num) hbB
    refine hcase (2 * 3 ^ b + 1) ℓ hp hd (by positivity) (by omega) ?_ ?_ ?_
    · obtain ⟨k, hk⟩ : 3 ∣ 3 ^ b := dvd_pow_self 3 (by omega)
      rw [hk]
      omega
    · have hmod := ((h3mod11 b).mul_left 2).add_right 1
      rw [hb5] at hmod
      unfold Nat.ModEq at hmod
      interval_cases β <;> norm_num at hmod <;> omega
    · intro hℓ hzero
      obtain ⟨-, -, -, -, -, -, -, hB⟩ := hprops ℓ hℓ
      exact havoid ℓ hℓ ((hB b hb5).mp hzero)
  · intro b d hb2 hbB hd2 hdB hb5 hd5 hL ℓ hp hd
    have h3b : 3 ^ b ≤ 3 ^ B := Nat.pow_le_pow_right (by norm_num) hbB
    have h3d : 3 ^ d ≤ 3 ^ B := Nat.pow_le_pow_right (by norm_num) hdB
    refine hcase (1 + 3 ^ b + 3 ^ d) ℓ hp hd (by positivity) (by omega) ?_ ?_ ?_
    · obtain ⟨k, hk⟩ : 3 ∣ 3 ^ b := dvd_pow_self 3 (by omega)
      obtain ⟨j, hj⟩ : 3 ∣ 3 ^ d := dvd_pow_self 3 (by omega)
      rw [hk, hj]
      omega
    · have hmod := ((h3mod11 b).add (h3mod11 d)).add_left 1
      rw [hb5, hd5] at hmod
      unfold Nat.ModEq at hmod
      norm_num at hmod
      omega
    · intro hℓ
      exact hL ℓ hℓ
