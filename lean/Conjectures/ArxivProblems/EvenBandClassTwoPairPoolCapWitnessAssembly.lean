import Mathlib

theorem Conjectures.ArxivProblems.EvenBandClassTwoPairPoolCapWitnessAssembly : (∀ t B : ℕ, ∀ E L : Finset ℕ, ∀ m : ℕ → ℕ, ∀ A : ℕ → Finset ℕ, 0 < t → E ⊆ Finset.Icc 2 B → (∀ b ∈ E, b % 5 = 2) → (∀ b ∈ E, ((2 ^ (6 * t) + 1) / 3 ^ b) % 3 = 1) → 2 * 3 ^ B + 1 < 2 ^ (6 * t) → (∀ ℓ ∈ L, 0 < m ℓ) → (∀ ℓ ∈ L, 3 ^ m ℓ ≡ 1 [MOD ℓ]) → (∀ ℓ ∈ L, ∀ x y : ℕ, x < m ℓ → y < m ℓ → 3 ^ x ≡ 3 ^ y [MOD ℓ] → x = y) → (∀ ℓ ∈ L, ∀ b d : ℕ, b % 5 = 2 → d % 5 = 2 → (1 + 3 ^ b + 3 ^ d) % ℓ = 0 → b % m ℓ ∈ A ℓ) → (∀ b ∈ E, ∀ d ∈ E, b ≠ d → (∀ ℓ ∈ L, (1 + 3 ^ b + 3 ^ d) % ℓ ≠ 0) → ∀ ℓ : ℕ, Nat.Prime ℓ → ℓ ∣ 2 ^ (6 * t - 1) + 1 → (1 + 3 ^ b + 3 ^ d) % ℓ ≠ 0) → 12500 * ((∑ ℓ ∈ L, (A ℓ).card * (B / Nat.lcm 5 (m ℓ) + 1) ^ 2) + E.card) ≤ 29 * (B * B) → 29 * (B * B) < 12500 * (E.card * E.card) → ∃ k : ℕ, 2 < k ∧ k < 2 ^ (6 * t) ∧ Nat.Coprime k (2 ^ (6 * t) + 2) ∧ 3 ∣ Nat.choose (2 ^ (6 * t) + 2) k ∧ ¬ 9 ∣ Nat.choose (2 ^ (6 * t) + 2) k) := by
  have hmatch : ∀ t b d eps c1 c2 : ℕ, 0 < t → 2 ≤ b → b < d → eps ≤ 1 → 1 ≤ c1 → c1 ≤ 2 → 1 ≤ c2 → c2 ≤ 2 → 1 + eps + c1 * 3 ^ b + c2 * 3 ^ d < 2 ^ (6 * t) → c1 ≤ ((2 ^ (6 * t) + 1) / 3 ^ b) % 3 → c2 ≤ ((2 ^ (6 * t) + 1) / 3 ^ d) % 3 → Nat.Coprime (1 + eps + c1 * 3 ^ b + c2 * 3 ^ d) (2 ^ (6 * t) + 2) → ∃ k : ℕ, 2 < k ∧ k < 2 ^ (6 * t) ∧ Nat.Coprime k (2 ^ (6 * t) + 2) ∧ 3 ∣ Nat.choose (2 ^ (6 * t) + 2) k ∧ ¬ 9 ∣ Nat.choose (2 ^ (6 * t) + 2) k := by
    haveI hfact : Fact (Nat.Prime 3) := ⟨by norm_num⟩
    have hsplit : ∀ e m s c j : ℕ, s < 3 ^ e → j < 3 ^ e →
        Nat.choose (3 ^ e * m + s) (c * 3 ^ e + j) ≡
          Nat.choose m c * Nat.choose s j [MOD 3] := by
      intro e
      induction e with
      | zero =>
        intro m s c j hs hj
        have hs0 : s = 0 := by simpa using hs
        have hj0 : j = 0 := by simpa using hj
        simp only [hs0, hj0, pow_zero, one_mul, add_zero, Nat.choose_zero_right, mul_one]
        exact Nat.ModEq.refl _
      | succ e ih =>
        intro m s c j hs hj
        have hp : 0 < 3 ^ e := by positivity
        have e3 : (3 : ℕ) ^ (e + 1) = 3 * 3 ^ e := by ring
        have hdm := Nat.div_add_mod s 3
        have hdj := Nat.div_add_mod j 3
        have hs3 : s / 3 < 3 ^ e := by
          rw [e3] at hs
          omega
        have hj3 : j / 3 < 3 ^ e := by
          rw [e3] at hj
          omega
        have h := Choose.choose_modEq_choose_mod_mul_choose_div_nat (p := 3)
          (n := 3 ^ (e + 1) * m + s) (k := c * 3 ^ (e + 1) + j)
        have hnmod : (3 ^ (e + 1) * m + s) % 3 = s % 3 := by
          have hd : 3 ∣ 3 ^ (e + 1) * m := by
            apply dvd_mul_of_dvd_left
            exact dvd_pow_self 3 (by omega)
          obtain ⟨u, hu⟩ := hd
          omega
        have hndiv : (3 ^ (e + 1) * m + s) / 3 = 3 ^ e * m + s / 3 := by
          have ee : 3 ^ (e + 1) * m = 3 * (3 ^ e * m) := by ring
          omega
        have hkmod : (c * 3 ^ (e + 1) + j) % 3 = j % 3 := by
          have hd : 3 ∣ c * 3 ^ (e + 1) := by
            apply dvd_mul_of_dvd_right
            exact dvd_pow_self 3 (by omega)
          obtain ⟨u, hu⟩ := hd
          omega
        have hkdiv : (c * 3 ^ (e + 1) + j) / 3 = c * 3 ^ e + j / 3 := by
          have ee : c * 3 ^ (e + 1) = 3 * (c * 3 ^ e) := by ring
          omega
        rw [hnmod, hndiv, hkmod, hkdiv] at h
        have hih := ih m (s / 3) c (j / 3) hs3 hj3
        have hsj := Choose.choose_modEq_choose_mod_mul_choose_div_nat (p := 3)
          (n := s) (k := j)
        have step1 := h.trans (Nat.ModEq.mul_left _ hih)
        have step2 : Nat.choose (s % 3) (j % 3) *
              (Nat.choose m c * Nat.choose (s / 3) (j / 3)) =
            Nat.choose m c *
              (Nat.choose (s % 3) (j % 3) * Nat.choose (s / 3) (j / 3)) := by ring
        rw [step2] at step1
        exact step1.trans (Nat.ModEq.mul_left _ hsj.symm)
    have hfactor : ∀ x c : ℕ, 1 ≤ c → c ≤ 2 → c ≤ x % 3 →
        ¬ 3 ∣ Nat.choose x c := by
      intro x c hc1 hc2 hle hdvd
      interval_cases c
      · rw [Nat.choose_one_right] at hdvd
        obtain ⟨u, hu⟩ := hdvd
        omega
      · have hx3 : x % 3 = 2 := by
          have hlt := Nat.mod_lt x (by norm_num : 0 < 3)
          omega
        have h := Choose.choose_modEq_choose_mod_mul_choose_div_nat (p := 3)
          (n := x) (k := 2)
        rw [hx3] at h
        norm_num at h
        have h0 : Nat.choose x 2 ≡ 0 [MOD 3] :=
          Nat.modEq_zero_iff_dvd.mpr hdvd
        exact absurd (h.symm.trans h0) (by decide)
    have heps : ∀ s eps : ℕ, eps ≤ 1 → s % 3 = 2 →
        ¬ 3 ∣ Nat.choose s eps := by
      intro s eps he hs hdvd
      interval_cases eps
      · simp at hdvd
      · rw [Nat.choose_one_right] at hdvd
        obtain ⟨u, hu⟩ := hdvd
        omega
    have hN9 : ∀ t : ℕ, (2 ^ (6 * t) + 2) % 9 = 3 := by
      intro t
      have h64 : 2 ^ (6 * t) = 64 ^ t := by
        rw [show (64 : ℕ) = 2 ^ 6 by norm_num, ← pow_mul, mul_comm]
      have hmod : (64 : ℕ) ^ t % 9 = 1 := by
        have h : (64 : ℕ) ≡ 1 [MOD 9] := by decide
        have h2 := h.pow t
        unfold Nat.ModEq at h2
        simpa using h2
      omega
    have assemble : ∀ t k : ℕ, k % 3 ≠ 0 →
        ¬ 3 ∣ Nat.choose (2 ^ (6 * t) + 1) (k - 1) →
        2 < k → k < 2 ^ (6 * t) → Nat.Coprime k (2 ^ (6 * t) + 2) →
        ∃ k' : ℕ, 2 < k' ∧ k' < 2 ^ (6 * t) ∧ Nat.Coprime k' (2 ^ (6 * t) + 2) ∧
          3 ∣ Nat.choose (2 ^ (6 * t) + 2) k' ∧
          ¬ 9 ∣ Nat.choose (2 ^ (6 * t) + 2) k' := by
      intro t k hk3 hchoose hk2 hklt hcop
      have h9 := hN9 t
      have hid : k * Nat.choose (2 ^ (6 * t) + 2) k =
          (2 ^ (6 * t) + 2) * Nat.choose (2 ^ (6 * t) + 1) (k - 1) := by
        have h := Nat.choose_mul (n := 2 ^ (6 * t) + 2) (k := k) (s := 1) (by omega)
        have e : 2 ^ (6 * t) + 2 - 1 = 2 ^ (6 * t) + 1 := by omega
        rw [e] at h
        simpa [Nat.choose_one_right, mul_comm] using h
      refine ⟨k, hk2, hklt, hcop, ?_, ?_⟩
      · have h3n : 3 ∣ 2 ^ (6 * t) + 2 := by omega
        have h3prod : 3 ∣ k * Nat.choose (2 ^ (6 * t) + 2) k := by
          rw [hid]
          exact dvd_mul_of_dvd_left h3n _
        have hp3 : Nat.Prime 3 := by norm_num
        rcases (hp3.dvd_mul.mp h3prod) with h | h
        · exact absurd h (by omega)
        · exact h
      · obtain ⟨n', hn'⟩ : ∃ n', 2 ^ (6 * t) + 2 = 3 * n' := by
          have h3n : 3 ∣ 2 ^ (6 * t) + 2 := by omega
          obtain ⟨n', hn'⟩ := h3n
          exact ⟨n', hn'⟩
        have h3n' : ¬ 3 ∣ n' := by
          rintro ⟨x, hx⟩
          omega
        rintro ⟨w, hw⟩
        have heq : 3 * (k * w) = n' * Nat.choose (2 ^ (6 * t) + 1) (k - 1) := by
          have h1 : k * (9 * w) = (3 * n') * Nat.choose (2 ^ (6 * t) + 1) (k - 1) := by
            rw [← hw, ← hn']
            exact hid
          have h2 : 3 * (3 * (k * w)) = 3 * (n' * Nat.choose (2 ^ (6 * t) + 1) (k - 1)) := by
            linear_combination h1
          exact Nat.eq_of_mul_eq_mul_left (by norm_num : 0 < 3) h2
        have h3prod : 3 ∣ n' * Nat.choose (2 ^ (6 * t) + 1) (k - 1) := ⟨k * w, heq.symm⟩
        have hp3 : Nat.Prime 3 := by norm_num
        rcases (hp3.dvd_mul.mp h3prod) with h | h
        · exact h3n' h
        · exact hchoose h
    intro t b d eps c1 c2 ht hb hbd hepsle hc1 hc1' hc2 hc2' hband hdigb hdigd hcop
    set mb := (2 ^ (6 * t) + 1) / 3 ^ b with hmb
    set sb := (2 ^ (6 * t) + 1) % 3 ^ b with hsb
    set md := mb / 3 ^ (d - b) with hmd
    set q := mb % 3 ^ (d - b) with hq
    set k0 := 1 + eps + c1 * 3 ^ b + c2 * 3 ^ d with hk0
    have hpowb : 0 < 3 ^ b := by positivity
    have hpowdb : 0 < 3 ^ (d - b) := by positivity
    have hMdecomp : 2 ^ (6 * t) + 1 = 3 ^ b * mb + sb := by
      rw [hmb, hsb]
      exact (Nat.div_add_mod (2 ^ (6 * t) + 1) (3 ^ b)).symm
    have hmbdecomp : mb = 3 ^ (d - b) * md + q := by
      rw [hmd, hq]
      exact (Nat.div_add_mod mb (3 ^ (d - b))).symm
    have hsblt : sb < 3 ^ b := by
      rw [hsb]
      exact Nat.mod_lt _ hpowb
    have hqlt : q < 3 ^ (d - b) := by
      rw [hq]
      exact Nat.mod_lt _ hpowdb
    have hsbmod : sb % 3 = 2 := by
      have h1 : sb % 3 = (2 ^ (6 * t) + 1) % 3 := by
        rw [hsb]
        exact Nat.mod_mod_of_dvd _ (dvd_pow_self 3 (by omega))
      have h9 := hN9 t
      omega
    have hqmod : q % 3 = mb % 3 := by
      rw [hq]
      exact Nat.mod_mod_of_dvd _ (dvd_pow_self 3 (by omega))
    have hmdmod : md % 3 = ((2 ^ (6 * t) + 1) / 3 ^ d) % 3 := by
      have h1 : md = (2 ^ (6 * t) + 1) / 3 ^ d := by
        rw [hmd, hmb, Nat.div_div_eq_div_mul, ← pow_add,
          Nat.add_sub_cancel' hbd.le]
      rw [h1]
    have hepslt : eps < 3 ^ b := by
      have h1 : (3 : ℕ) ^ 2 ≤ 3 ^ b :=
        Nat.pow_le_pow_right (by norm_num) hb
      omega
    have hc1lt : c1 < 3 ^ (d - b) := by
      have h1 : (3 : ℕ) ^ 1 ≤ 3 ^ (d - b) :=
        Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    have hsplit1 := hsplit b mb sb (c1 + c2 * 3 ^ (d - b)) eps hsblt hepslt
    have hsplit2 := hsplit (d - b) md q c2 c1 hqlt hc1lt
    rw [← hmbdecomp, add_comm (c2 * 3 ^ (d - b)) c1] at hsplit2
    have hchoose : ¬ 3 ∣ Nat.choose (2 ^ (6 * t) + 1) (k0 - 1) := by
      have hpow : 3 ^ (d - b) * 3 ^ b = 3 ^ d := by
        rw [← pow_add, Nat.sub_add_cancel hbd.le]
      have hj : (c1 + c2 * 3 ^ (d - b)) * 3 ^ b + eps = k0 - 1 := by
        have ee : (c1 + c2 * 3 ^ (d - b)) * 3 ^ b =
            c1 * 3 ^ b + c2 * 3 ^ d := by
          have e1 : (c1 + c2 * 3 ^ (d - b)) * 3 ^ b =
              c1 * 3 ^ b + c2 * (3 ^ (d - b) * 3 ^ b) := by ring
          rw [e1, hpow]
        rw [ee, hk0]
        omega
      rw [hMdecomp, ← hj]
      intro hdvd
      have hmod0 : Nat.choose (3 ^ b * mb + sb)
            ((c1 + c2 * 3 ^ (d - b)) * 3 ^ b + eps) ≡ 0 [MOD 3] :=
        Nat.modEq_zero_iff_dvd.mpr hdvd
      have hprod := (hsplit1.symm.trans hmod0)
      have hprod2 := (Nat.ModEq.mul_right _ hsplit2).symm.trans hprod
      have hdvdprod : 3 ∣ (Nat.choose md c2 * Nat.choose q c1) *
          Nat.choose sb eps :=
        Nat.modEq_zero_iff_dvd.mp hprod2
      have hp3 : Nat.Prime 3 := by norm_num
      rcases (hp3.dvd_mul.mp hdvdprod) with h | h
      · rcases (hp3.dvd_mul.mp h) with h' | h'
        · exact hfactor md c2 hc2 hc2' (by rw [hmdmod]; exact hdigd) h'
        · exact hfactor q c1 hc1 hc1' (by rw [hqmod]; exact hdigb) h'
      · exact heps sb eps hepsle hsbmod h
    have hk3 : k0 % 3 ≠ 0 := by
      have hd1 : 3 ∣ c1 * 3 ^ b := by
        apply dvd_mul_of_dvd_right
        exact dvd_pow_self 3 (by omega)
      have hd2 : 3 ∣ c2 * 3 ^ d := by
        apply dvd_mul_of_dvd_right
        exact dvd_pow_self 3 (by omega)
      obtain ⟨u, hu⟩ := hd1
      obtain ⟨v, hv⟩ := hd2
      rw [hk0]
      omega
    have hk2 : 2 < k0 := by
      have h1 : 1 ≤ c1 * 3 ^ b := Nat.mul_pos hc1 hpowb
      have h2 : 1 ≤ c2 * 3 ^ d := Nat.mul_pos hc2 (by positivity)
      rw [hk0]
      omega
    exact assemble t k0 hk3 hchoose hk2 hband hcop
  have hpair : (∀ B β γ : ℕ, ∀ E F L : Finset ℕ, ∀ m : ℕ → ℕ, ∀ A : ℕ → Finset ℕ, E ⊆ Finset.Icc 2 B → F ⊆ Finset.Icc 2 B → (∀ b ∈ E, b % 5 = β) → (∀ d ∈ F, d % 5 = γ) → (∀ ℓ ∈ L, 0 < m ℓ) → (∀ ℓ ∈ L, 3 ^ m ℓ ≡ 1 [MOD ℓ]) → (∀ ℓ ∈ L, ∀ x y : ℕ, x < m ℓ → y < m ℓ → 3 ^ x ≡ 3 ^ y [MOD ℓ] → x = y) → (∀ ℓ ∈ L, ∀ b d : ℕ, b % 5 = β → d % 5 = γ → (1 + 3 ^ b + 3 ^ d) % ℓ = 0 → b % m ℓ ∈ A ℓ) → (E ×ˢ F).card ≤ ((E ×ˢ F).filter (fun p => ∀ ℓ ∈ L, (1 + 3 ^ p.1 + 3 ^ p.2) % ℓ ≠ 0)).card + ∑ ℓ ∈ L, (A ℓ).card * (B / Nat.lcm 5 (m ℓ) + 1) ^ 2 ∧ ((∑ ℓ ∈ L, (A ℓ).card * (B / Nat.lcm 5 (m ℓ) + 1) ^ 2) < (E ×ˢ F).card → ∃ b ∈ E, ∃ d ∈ F, ∀ ℓ ∈ L, (1 + 3 ^ b + 3 ^ d) % ℓ ≠ 0)) := by
    intro B β γ E F L m A hE hF hβ hγ hm hord hinj hA
    obtain ⟨f, hf⟩ : ∃ f : ℕ → ℕ → ℕ, ∀ ℓ ∈ L, ∀ b d : ℕ,
        ((1 + 3 ^ b + 3 ^ d) % ℓ = 0 ↔ d % m ℓ = f ℓ (b % m ℓ)) := by
      refine ⟨fun ℓ α => @dite ℕ (∃ γ, γ < m ℓ ∧ (1 + 3 ^ α + 3 ^ γ) % ℓ = 0)
        (Classical.propDecidable _) (fun h => Classical.choose h) (fun _ => m ℓ), ?_⟩
      intro ℓ hℓ b d
      have hmℓ : 0 < m ℓ := hm ℓ hℓ
      have hper : ∀ x : ℕ, 3 ^ x ≡ 3 ^ (x % m ℓ) [MOD ℓ] := by
        intro x
        have hdecomp : 3 ^ x = (3 ^ m ℓ) ^ (x / m ℓ) * 3 ^ (x % m ℓ) := by
          rw [← pow_mul, ← pow_add]
          congr 1
          have h := Nat.div_add_mod x (m ℓ)
          omega
        rw [hdecomp]
        calc (3 ^ m ℓ) ^ (x / m ℓ) * 3 ^ (x % m ℓ)
            ≡ 1 ^ (x / m ℓ) * 3 ^ (x % m ℓ) [MOD ℓ] :=
              Nat.ModEq.mul (Nat.ModEq.pow (x / m ℓ) (hord ℓ hℓ)) (Nat.ModEq.refl _)
          _ = 3 ^ (x % m ℓ) := by simp
      have hred : (1 + 3 ^ b + 3 ^ d) % ℓ = 0 ↔
          (1 + 3 ^ (b % m ℓ) + 3 ^ (d % m ℓ)) % ℓ = 0 := by
        have hcong : 1 + 3 ^ b + 3 ^ d ≡ 1 + 3 ^ (b % m ℓ) + 3 ^ (d % m ℓ) [MOD ℓ] :=
          Nat.ModEq.add (Nat.ModEq.add (Nat.ModEq.refl 1) (hper b)) (hper d)
        rw [Nat.ModEq] at hcong
        constructor
        · intro h
          rw [h] at hcong
          exact hcong.symm
        · intro h
          rw [h] at hcong
          exact hcong
      constructor
      · intro hbd
        have hex : ∃ γ, γ < m ℓ ∧ (1 + 3 ^ (b % m ℓ) + 3 ^ γ) % ℓ = 0 :=
          ⟨d % m ℓ, Nat.mod_lt d hmℓ, hred.mp hbd⟩
        have hf_eq : @dite ℕ (∃ γ, γ < m ℓ ∧ (1 + 3 ^ (b % m ℓ) + 3 ^ γ) % ℓ = 0)
            (Classical.propDecidable _) (fun h => Classical.choose h) (fun _ => m ℓ) = Classical.choose hex := dif_pos hex
        obtain ⟨hγlt, hγeq⟩ := Classical.choose_spec hex
        have hcong : (1 + 3 ^ (b % m ℓ)) + 3 ^ Classical.choose hex ≡
            (1 + 3 ^ (b % m ℓ)) + 3 ^ (d % m ℓ) [MOD ℓ] := by
          rw [Nat.ModEq, hγeq, hred.mp hbd]
        have hpow : 3 ^ Classical.choose hex ≡ 3 ^ (d % m ℓ) [MOD ℓ] :=
          Nat.ModEq.add_left_cancel (Nat.ModEq.refl _) hcong
        have heq : Classical.choose hex = d % m ℓ :=
          hinj ℓ hℓ _ _ hγlt (Nat.mod_lt d hmℓ) hpow
        show d % m ℓ = @dite ℕ (∃ γ, γ < m ℓ ∧ (1 + 3 ^ (b % m ℓ) + 3 ^ γ) % ℓ = 0)
          (Classical.propDecidable _) (fun h => Classical.choose h) (fun _ => m ℓ)
        rw [hf_eq, heq]
      · intro hfd
        by_cases hex : ∃ γ, γ < m ℓ ∧ (1 + 3 ^ (b % m ℓ) + 3 ^ γ) % ℓ = 0
        · have hf_eq : @dite ℕ (∃ γ, γ < m ℓ ∧ (1 + 3 ^ (b % m ℓ) + 3 ^ γ) % ℓ = 0)
              (Classical.propDecidable _) (fun h => Classical.choose h) (fun _ => m ℓ) = Classical.choose hex := dif_pos hex
          obtain ⟨hγlt, hγeq⟩ := Classical.choose_spec hex
          have hfd' : d % m ℓ = Classical.choose hex := by
            have h : d % m ℓ = @dite ℕ (∃ γ, γ < m ℓ ∧ (1 + 3 ^ (b % m ℓ) + 3 ^ γ) % ℓ = 0)
                (Classical.propDecidable _) (fun h => Classical.choose h) (fun _ => m ℓ) := hfd
            rw [hf_eq] at h
            exact h
          apply hred.mpr
          rw [← hfd'] at hγeq
          exact hγeq
        · have hf_eq : @dite ℕ (∃ γ, γ < m ℓ ∧ (1 + 3 ^ (b % m ℓ) + 3 ^ γ) % ℓ = 0)
              (Classical.propDecidable _) (fun h => Classical.choose h) (fun _ => m ℓ) = m ℓ := dif_neg hex
          have hfd' : d % m ℓ = m ℓ := by
            have h : d % m ℓ = @dite ℕ (∃ γ, γ < m ℓ ∧ (1 + 3 ^ (b % m ℓ) + 3 ^ γ) % ℓ = 0)
                (Classical.propDecidable _) (fun h => Classical.choose h) (fun _ => m ℓ) := hfd
            rw [hf_eq] at h
            exact h
          have hlt := Nat.mod_lt d hmℓ
          omega
    have hclass : ∀ ℓ ∈ L, ∀ S : Finset ℕ, S ⊆ Finset.Icc 2 B → ∀ β' : ℕ,
        (∀ b ∈ S, b % 5 = β') → ∀ γ' : ℕ, (S.filter (fun b => b % m ℓ = γ')).card ≤
        B / Nat.lcm 5 (m ℓ) + 1 := by
      intro ℓ hℓ S hS β' hβ' γ'
      have hmℓ : 0 < m ℓ := hm ℓ hℓ
      have hpos : 0 < Nat.lcm 5 (m ℓ) := by
        rcases Nat.eq_zero_or_pos (Nat.lcm 5 (m ℓ)) with h | h
        · rw [Nat.lcm_eq_zero_iff] at h
          rcases h with h | h <;> omega
        · exact h
      calc (S.filter (fun b => b % m ℓ = γ')).card
          ≤ (Finset.range (B / Nat.lcm 5 (m ℓ) + 1)).card := by
            apply Finset.card_le_card_of_injOn (fun b => b / Nat.lcm 5 (m ℓ))
            · intro b hb
              rw [Finset.mem_coe, Finset.mem_filter] at hb
              have hbB : b ≤ B := (Finset.mem_Icc.mp (hS hb.1)).2
              have hdiv : b / Nat.lcm 5 (m ℓ) ≤ B / Nat.lcm 5 (m ℓ) :=
                Nat.div_le_div_right hbB
              rw [Finset.mem_coe, Finset.mem_range]
              show b / Nat.lcm 5 (m ℓ) < B / Nat.lcm 5 (m ℓ) + 1
              omega
            · intro b₁ hb₁ b₂ hb₂ hdiv
              rw [Finset.mem_coe, Finset.mem_filter] at hb₁ hb₂
              simp only [] at hdiv
              have key : ∀ x y : ℕ, x ∈ S → y ∈ S → x % m ℓ = γ' → y % m ℓ = γ' →
                  x ≤ y → x / Nat.lcm 5 (m ℓ) = y / Nat.lcm 5 (m ℓ) → x = y := by
                intro x y hx hy hxm hym hxy hxydiv
                have hqx : x = 5 * (x / 5) + β' := by
                  have h := Nat.mod_add_div x 5
                  rw [hβ' x hx] at h
                  omega
                have hqy : y = 5 * (y / 5) + β' := by
                  have h := Nat.mod_add_div y 5
                  rw [hβ' y hy] at h
                  omega
                have hmx : x = m ℓ * (x / m ℓ) + γ' := by
                  have h := Nat.mod_add_div x (m ℓ)
                  rw [hxm] at h
                  omega
                have hmy : y = m ℓ * (y / m ℓ) + γ' := by
                  have h := Nat.mod_add_div y (m ℓ)
                  rw [hym] at h
                  omega
                have hdvdq : 5 ∣ y - x := by
                  refine ⟨y / 5 - x / 5, ?_⟩
                  rw [mul_tsub]
                  omega
                have hdvdm : m ℓ ∣ y - x := by
                  refine ⟨y / m ℓ - x / m ℓ, ?_⟩
                  rw [mul_tsub]
                  omega
                obtain ⟨t, ht⟩ := Nat.lcm_dvd hdvdq hdvdm
                have hlx : x = Nat.lcm 5 (m ℓ) * (x / Nat.lcm 5 (m ℓ)) +
                    x % Nat.lcm 5 (m ℓ) := by
                  have h := Nat.mod_add_div x (Nat.lcm 5 (m ℓ))
                  omega
                have hly : y = Nat.lcm 5 (m ℓ) * (y / Nat.lcm 5 (m ℓ)) +
                    y % Nat.lcm 5 (m ℓ) := by
                  have h := Nat.mod_add_div y (Nat.lcm 5 (m ℓ))
                  omega
                have hmodx : x % Nat.lcm 5 (m ℓ) < Nat.lcm 5 (m ℓ) :=
                  Nat.mod_lt x hpos
                have hmody : y % Nat.lcm 5 (m ℓ) < Nat.lcm 5 (m ℓ) :=
                  Nat.mod_lt y hpos
                rcases Nat.eq_zero_or_pos t with ht0 | htpos
                · rw [ht0, mul_zero] at ht
                  omega
                · have hge : Nat.lcm 5 (m ℓ) ≤ Nat.lcm 5 (m ℓ) * t :=
                    Nat.le_mul_of_pos_right _ htpos
                  rw [hxydiv] at hlx
                  omega
              rcases le_total b₁ b₂ with hle | hle
              · exact key b₁ b₂ hb₁.1 hb₂.1 hb₁.2 hb₂.2 hle hdiv
              · exact (key b₂ b₁ hb₂.1 hb₁.1 hb₂.2 hb₁.2 hle hdiv.symm).symm
        _ = B / Nat.lcm 5 (m ℓ) + 1 := Finset.card_range _
    have hblocked : ∀ ℓ ∈ L,
        ((E ×ˢ F).filter (fun p => (1 + 3 ^ p.1 + 3 ^ p.2) % ℓ = 0)).card ≤
        (A ℓ).card * (B / Nat.lcm 5 (m ℓ) + 1) ^ 2 := by
      intro ℓ hℓ
      calc ((E ×ˢ F).filter (fun p => (1 + 3 ^ p.1 + 3 ^ p.2) % ℓ = 0)).card
          ≤ ((A ℓ).biUnion
              (fun α => (E.filter (fun b => b % m ℓ = α)) ×ˢ
                (F.filter (fun d => d % m ℓ = f ℓ α)))).card := by
            apply Finset.card_le_card
            intro p hp
            obtain ⟨b, d⟩ := p
            rw [Finset.mem_filter, Finset.mem_product] at hp
            obtain ⟨⟨hbE, hdE⟩, hbd⟩ := hp
            simp only [] at hbd
            apply Finset.mem_biUnion.mpr
            refine ⟨b % m ℓ, hA ℓ hℓ b d (hβ b hbE) (hγ d hdE) hbd, ?_⟩
            rw [Finset.mem_product]
            exact ⟨Finset.mem_filter.mpr ⟨hbE, rfl⟩,
              Finset.mem_filter.mpr ⟨hdE, (hf ℓ hℓ b d).mp hbd⟩⟩
        _ ≤ ∑ α ∈ A ℓ,
              ((E.filter (fun b => b % m ℓ = α)) ×ˢ
                (F.filter (fun d => d % m ℓ = f ℓ α))).card :=
            Finset.card_biUnion_le
        _ ≤ ∑ α ∈ A ℓ, (B / Nat.lcm 5 (m ℓ) + 1) ^ 2 := by
            apply Finset.sum_le_sum
            intro α hα
            rw [Finset.card_product]
            have h1 := hclass ℓ hℓ E hE β hβ α
            have h2 := hclass ℓ hℓ F hF γ hγ (f ℓ α)
            calc (E.filter (fun b => b % m ℓ = α)).card *
                  (F.filter (fun d => d % m ℓ = f ℓ α)).card
                ≤ (B / Nat.lcm 5 (m ℓ) + 1) * (B / Nat.lcm 5 (m ℓ) + 1) :=
                  Nat.mul_le_mul h1 h2
              _ = (B / Nat.lcm 5 (m ℓ) + 1) ^ 2 := by ring
        _ = (A ℓ).card * (B / Nat.lcm 5 (m ℓ) + 1) ^ 2 := by
            rw [Finset.sum_const, smul_eq_mul]
    have hunion : ((E ×ˢ F).filter
          (fun p => ¬ ∀ ℓ ∈ L, (1 + 3 ^ p.1 + 3 ^ p.2) % ℓ ≠ 0)).card ≤
        ∑ ℓ ∈ L, (A ℓ).card * (B / Nat.lcm 5 (m ℓ) + 1) ^ 2 := by
      calc ((E ×ˢ F).filter
            (fun p => ¬ ∀ ℓ ∈ L, (1 + 3 ^ p.1 + 3 ^ p.2) % ℓ ≠ 0)).card
          ≤ (L.biUnion (fun ℓ => (E ×ˢ F).filter
              (fun p => (1 + 3 ^ p.1 + 3 ^ p.2) % ℓ = 0))).card := by
            apply Finset.card_le_card
            intro p hp
            rw [Finset.mem_filter] at hp
            obtain ⟨hpE, hpnot⟩ := hp
            push_neg at hpnot
            obtain ⟨ℓ, hℓ, he⟩ := hpnot
            exact Finset.mem_biUnion.mpr ⟨ℓ, hℓ,
              Finset.mem_filter.mpr ⟨hpE, he⟩⟩
        _ ≤ ∑ ℓ ∈ L, ((E ×ˢ F).filter
              (fun p => (1 + 3 ^ p.1 + 3 ^ p.2) % ℓ = 0)).card :=
            Finset.card_biUnion_le
        _ ≤ ∑ ℓ ∈ L, (A ℓ).card * (B / Nat.lcm 5 (m ℓ) + 1) ^ 2 :=
            Finset.sum_le_sum hblocked
    have hsplit : ((E ×ˢ F).filter
          (fun p => ∀ ℓ ∈ L, (1 + 3 ^ p.1 + 3 ^ p.2) % ℓ ≠ 0)).card +
        ((E ×ˢ F).filter
          (fun p => ¬ ∀ ℓ ∈ L, (1 + 3 ^ p.1 + 3 ^ p.2) % ℓ ≠ 0)).card =
        (E ×ˢ F).card :=
      Finset.card_filter_add_card_filter_not _
    constructor
    · omega
    · intro hlt
      have hposcard : 0 < ((E ×ˢ F).filter
          (fun p => ∀ ℓ ∈ L, (1 + 3 ^ p.1 + 3 ^ p.2) % ℓ ≠ 0)).card := by omega
      obtain ⟨⟨b, d⟩, hp⟩ := Finset.card_pos.mp hposcard
      rw [Finset.mem_filter, Finset.mem_product] at hp
      exact ⟨b, hp.1.1, d, hp.1.2, hp.2⟩
  intro t B E L m A ht hE hclass hdig hsize hm hord hinj hA hiface hbudget hcap
  obtain ⟨hcount, -⟩ := hpair B 2 2 E E L m A hE hE hclass hclass hm hord hinj hA
  have hprod : (E ×ˢ E).card = E.card * E.card := Finset.card_product E E
  have hlt : (∑ ℓ ∈ L, (A ℓ).card * (B / Nat.lcm 5 (m ℓ) + 1) ^ 2) + E.card <
      E.card * E.card := by omega
  have hgt : E.card < ((E ×ˢ E).filter
      (fun p => ∀ ℓ ∈ L, (1 + 3 ^ p.1 + 3 ^ p.2) % ℓ ≠ 0)).card := by
    apply (add_lt_add_iff_right (∑ ℓ ∈ L, (A ℓ).card * (B / Nat.lcm 5 (m ℓ) + 1) ^ 2)).mp
    calc E.card + (∑ ℓ ∈ L, (A ℓ).card * (B / Nat.lcm 5 (m ℓ) + 1) ^ 2)
        = (∑ ℓ ∈ L, (A ℓ).card * (B / Nat.lcm 5 (m ℓ) + 1) ^ 2) + E.card := by ring
      _ < E.card * E.card := hlt
      _ = (E ×ˢ E).card := hprod.symm
      _ ≤ ((E ×ˢ E).filter
            (fun p => ∀ ℓ ∈ L, (1 + 3 ^ p.1 + 3 ^ p.2) % ℓ ≠ 0)).card +
          (∑ ℓ ∈ L, (A ℓ).card * (B / Nat.lcm 5 (m ℓ) + 1) ^ 2) := hcount
  have hex : ∃ p ∈ (E ×ˢ E).filter
      (fun p => ∀ ℓ ∈ L, (1 + 3 ^ p.1 + 3 ^ p.2) % ℓ ≠ 0), p.1 ≠ p.2 := by
    by_contra hcon
    have hsub : (E ×ˢ E).filter
        (fun p => ∀ ℓ ∈ L, (1 + 3 ^ p.1 + 3 ^ p.2) % ℓ ≠ 0) ⊆
        E.image (fun b => (b, b)) := by
      intro ⟨b, d⟩ hp
      by_cases hne : b ≠ d
      · exact absurd ⟨(b, d), hp, hne⟩ hcon
      · have heq : b = d := not_ne_iff.mp hne
        rw [Finset.mem_filter, Finset.mem_product] at hp
        apply Finset.mem_image.mpr
        exact ⟨b, hp.1.1, by simp [heq]⟩
    exact (not_le_of_gt hgt) (le_trans (Finset.card_le_card hsub) Finset.card_image_le)
  obtain ⟨⟨b, d⟩, hp, hne⟩ := hex
  rw [Finset.mem_filter, Finset.mem_product] at hp
  obtain ⟨⟨hbE, hdE⟩, hun⟩ := hp
  have hbIcc := hE hbE
  rw [Finset.mem_Icc] at hbIcc
  have hdIcc := hE hdE
  rw [Finset.mem_Icc] at hdIcc
  have hdigb := hdig b hbE
  have hdigd := hdig d hdE
  have hunblocked := hiface b hbE d hdE hne hun
  have hsizepair : 1 + 3 ^ b + 3 ^ d < 2 ^ (6 * t) := by
    have hpb : 3 ^ b ≤ 3 ^ B := Nat.pow_le_pow_right (by norm_num) hbIcc.2
    have hpd : 3 ^ d ≤ 3 ^ B := Nat.pow_le_pow_right (by norm_num) hdIcc.2
    omega
  have hcop : Nat.Coprime (1 + 3 ^ b + 3 ^ d) (2 ^ (6 * t) + 2) := by
    apply Nat.coprime_of_dvd
    intro ℓ hℓ hℓk hℓN
    have hodd : (1 + 3 ^ b + 3 ^ d) % 2 = 1 := by
      have h3 : ∀ x : ℕ, 3 ^ x % 2 = 1 := by
        intro x
        simp [Nat.pow_mod]
      have hb2 := h3 b
      have hd2 := h3 d
      omega
    have hℓ2 : ℓ ≠ 2 := by
      rintro rfl
      obtain ⟨c, hc⟩ := hℓk
      omega
    have hNfact : 2 ^ (6 * t) + 2 = 2 * (2 ^ (6 * t - 1) + 1) := by
      have h6 : 6 * t = (6 * t - 1) + 1 := by omega
      conv_lhs => rw [h6, pow_succ]
      ring
    rw [hNfact] at hℓN
    rcases (Nat.Prime.dvd_mul hℓ).mp hℓN with h2 | hM
    · have hle : ℓ ≤ 2 := Nat.le_of_dvd (by norm_num) h2
      have hge : 2 ≤ ℓ := hℓ.two_le
      omega
    · exact hunblocked ℓ hℓ hM (by
        obtain ⟨c, hc⟩ := hℓk
        rw [hc, Nat.mul_mod_right])
  rcases lt_or_gt_of_ne hne with hlt2 | hgt2
  · apply hmatch t b d 0 1 1 ht hbIcc.1 hlt2 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
    · simpa using hsizepair
    · omega
    · omega
    · simpa using hcop
  · apply hmatch t d b 0 1 1 ht hdIcc.1 hgt2 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
    · have hcomm : 1 + 0 + 1 * 3 ^ d + 1 * 3 ^ b = 1 + 3 ^ b + 3 ^ d := by ring
      rw [hcomm]
      exact hsizepair
    · omega
    · omega
    · have hcomm : 1 + 0 + 1 * 3 ^ d + 1 * 3 ^ b = 1 + 3 ^ b + 3 ^ d := by ring
      rw [hcomm]
      exact hcop
