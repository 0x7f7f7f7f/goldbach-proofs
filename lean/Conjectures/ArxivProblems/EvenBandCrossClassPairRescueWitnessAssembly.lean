import Mathlib

theorem Conjectures.ArxivProblems.EvenBandCrossClassPairRescueWitnessAssembly : (∀ t b d β γ : ℕ, 0 < t → 2 ≤ b → 2 ≤ d → b % 5 = β → d % 5 = γ → β ≠ γ → ((2 ^ (6 * t) + 1) / 3 ^ b) % 3 = 1 → ((2 ^ (6 * t) + 1) / 3 ^ d) % 3 = 1 → 1 + 3 ^ b + 3 ^ d < 2 ^ (6 * t) → (∀ ℓ : ℕ, Nat.Prime ℓ → ℓ ∣ 2 ^ (6 * t - 1) + 1 → (1 + 3 ^ b + 3 ^ d) % ℓ ≠ 0) → ∃ k : ℕ, 2 < k ∧ k < 2 ^ (6 * t) ∧ Nat.Coprime k (2 ^ (6 * t) + 2) ∧ 3 ∣ Nat.choose (2 ^ (6 * t) + 2) k ∧ ¬ 9 ∣ Nat.choose (2 ^ (6 * t) + 2) k) := by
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
  intro t b d β γ ht hb hd hβ hγ hβγ hdigb hdigd hsize hunblocked
  have hne : b ≠ d := by
    intro h
    apply hβγ
    rw [← hβ, ← hγ, h]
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
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · apply hmatch t b d 0 1 1 ht hb hlt (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · simpa using hsize
    · omega
    · omega
    · simpa using hcop
  · apply hmatch t d b 0 1 1 ht hd hgt (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · have hcomm : 1 + 0 + 1 * 3 ^ d + 1 * 3 ^ b = 1 + 3 ^ b + 3 ^ d := by ring
      rw [hcomm]
      exact hsize
    · omega
    · omega
    · have hcomm : 1 + 0 + 1 * 3 ^ d + 1 * 3 ^ b = 1 + 3 ^ b + 3 ^ d := by ring
      rw [hcomm]
      exact hcop
