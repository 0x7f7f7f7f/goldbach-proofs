import Conjectures.SunTwentyFour.HessianInflectionAndCommonContent.CommonDefs

namespace SunHessianInflection

open Finset

/-!
# CRT factorization, smooth-fiber Hensel lifting, and Conjunct 2

Proves:
- General CRT factorization of `Psi`, `Kd`, and `rho` for coprime moduli (`Psi_mul_coprime`,
  `Kd_mul_coprime`, `rho_mul_coprime`, `Psi_mul_coprime_right`).
- Smooth-fiber prime lifting `Psi_mul_prime_of_dvd` and `rho_prime_pow`.
- Conjunct 2 (`conjunct2`): `Psi (r * m) N (m * h) = m * Psi r N h * beta N r m` for all
  `1 ≤ r`, `1 ≤ m` with `Nat.Coprime (r * m) (6 * 577 * N)`.
-/

/-! ### Modularity of `F0` and general CRT factorization -/

private lemma F0_modEq_of_modEq {a1 a2 t1 t2 d : ℕ}
    (ha : a1 ≡ a2 [MOD d]) (ht : t1 ≡ t2 [MOD d]) :
    F0 a1 t1 ≡ F0 a2 t2 [MOD d] := by
  unfold F0
  exact (ha.pow 4).add ((ht.mul (ha.add (ht.mul_left 6))).pow 2)

private lemma F0_mod_eq_iff_coprime {a t N d1 d2 : ℕ} (hcop : Nat.Coprime d1 d2) :
    F0 a t % (d1 * d2) = N % (d1 * d2) ↔
      F0 (a % d1) (t % d1) % d1 = N % d1 ∧ F0 (a % d2) (t % d2) % d2 = N % d2 := by
  change F0 a t ≡ N [MOD d1 * d2] ↔ F0 (a % d1) (t % d1) ≡ N [MOD d1] ∧ F0 (a % d2) (t % d2) ≡ N [MOD d2]
  rw [← Nat.modEq_and_modEq_iff_modEq_mul hcop]
  have h1 : F0 (a % d1) (t % d1) ≡ F0 a t [MOD d1] :=
    F0_modEq_of_modEq (Nat.mod_modEq a d1) (Nat.mod_modEq t d1)
  have h2 : F0 (a % d2) (t % d2) ≡ F0 a t [MOD d2] :=
    F0_modEq_of_modEq (Nat.mod_modEq a d2) (Nat.mod_modEq t d2)
  exact ⟨fun ⟨hm1, hm2⟩ => ⟨h1.trans hm1, h2.trans hm2⟩,
    fun ⟨hm1, hm2⟩ => ⟨h1.symm.trans hm1, h2.symm.trans hm2⟩⟩

private lemma eC_phase_crt {d1 d2 : ℕ} (hd1 : 1 ≤ d1) (hd2 : 1 ≤ d2)
    (h : ℤ × ℤ) (u1 u2 : ℤ) (hu : u1 * (d2 : ℤ) + u2 * (d1 : ℤ) = 1) (z : ℕ × ℕ) :
    eC ((((h.1 * (z.1 : ℤ) + h.2 * (z.2 : ℤ)) : ℤ) : ℝ) / ((d1 * d2 : ℕ) : ℝ)) =
      eC (((((u1 * h.1) * ((z.1 % d1 : ℕ) : ℤ) + (u1 * h.2) * ((z.2 % d1 : ℕ) : ℤ)) : ℤ) : ℝ) /
          (d1 : ℝ)) *
      eC (((((u2 * h.1) * ((z.1 % d2 : ℕ) : ℤ) + (u2 * h.2) * ((z.2 % d2 : ℕ) : ℤ)) : ℤ) : ℝ) /
          (d2 : ℝ)) := by
  rw [← eC_add]
  have hd10 : (d1 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hd20 : (d2 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let K : ℤ :=
    (u1 * h.1) * ((z.1 / d1 : ℕ) : ℤ) + (u1 * h.2) * ((z.2 / d1 : ℕ) : ℤ) +
    (u2 * h.1) * ((z.1 / d2 : ℕ) : ℤ) + (u2 * h.2) * ((z.2 / d2 : ℕ) : ℤ)
  apply eC_eq_of_sub_int (k := K)
  have huR : (u1 : ℝ) * (d2 : ℝ) + (u2 : ℝ) * (d1 : ℝ) = 1 := by exact_mod_cast hu
  have h11R : (z.1 : ℝ) = ((z.1 % d1 : ℕ) : ℝ) + (d1 : ℝ) * ((z.1 / d1 : ℕ) : ℝ) := by
    exact_mod_cast (Nat.mod_add_div z.1 d1).symm
  have h21R : (z.2 : ℝ) = ((z.2 % d1 : ℕ) : ℝ) + (d1 : ℝ) * ((z.2 / d1 : ℕ) : ℝ) := by
    exact_mod_cast (Nat.mod_add_div z.2 d1).symm
  have h12R : (z.1 : ℝ) = ((z.1 % d2 : ℕ) : ℝ) + (d2 : ℝ) * ((z.1 / d2 : ℕ) : ℝ) := by
    exact_mod_cast (Nat.mod_add_div z.1 d2).symm
  have h22R : (z.2 : ℝ) = ((z.2 % d2 : ℕ) : ℝ) + (d2 : ℝ) * ((z.2 / d2 : ℕ) : ℝ) := by
    exact_mod_cast (Nat.mod_add_div z.2 d2).symm
  simp only [K, Int.cast_add, Int.cast_mul, Int.cast_natCast, Nat.cast_mul]
  field_simp [hd10, hd20]
  linear_combination
    -((h.1 : ℝ) * (z.1 : ℝ) + (h.2 : ℝ) * (z.2 : ℝ)) * huR +
    (u1 : ℝ) * (h.1 : ℝ) * (d2 : ℝ) * h11R +
    (u1 : ℝ) * (h.2 : ℝ) * (d2 : ℝ) * h21R +
    (u2 : ℝ) * (h.1 : ℝ) * (d1 : ℝ) * h12R +
    (u2 : ℝ) * (h.2 : ℝ) * (d1 : ℝ) * h22R

theorem Psi_mul_coprime (d1 d2 N : ℕ) (h : ℤ × ℤ) (u1 u2 : ℤ)
    (hd1 : 1 ≤ d1) (hd2 : 1 ≤ d2) (hcop : Nat.Coprime d1 d2)
    (hu : u1 * (d2 : ℤ) + u2 * (d1 : ℤ) = 1) :
    Psi (d1 * d2) N h =
      Psi d1 N (u1 * h.1, u1 * h.2) * Psi d2 N (u2 * h.1, u2 * h.2) := by
  unfold Psi
  rw [Finset.sum_mul_sum, ← Finset.sum_product']
  refine Finset.sum_bij
    (fun z _ => ((z.1 % d1, z.2 % d1), (z.1 % d2, z.2 % d2)))
    ?_ ?_ ?_ ?_
  · intro z _
    simp only [Finset.mem_product, Finset.mem_range]
    exact ⟨⟨Nat.mod_lt _ (by omega), Nat.mod_lt _ (by omega)⟩,
      ⟨Nat.mod_lt _ (by omega), Nat.mod_lt _ (by omega)⟩⟩
  · intro a ha b hb heq
    simp only [Finset.mem_product, Finset.mem_range] at ha hb
    have ha1 : a.1 % d1 = b.1 % d1 := congrArg (fun x => x.1.1) heq
    have ha2 : a.1 % d2 = b.1 % d2 := congrArg (fun x => x.2.1) heq
    have ht1 : a.2 % d1 = b.2 % d1 := congrArg (fun x => x.1.2) heq
    have ht2 : a.2 % d2 = b.2 % d2 := congrArg (fun x => x.2.2) heq
    have hm1 : a.1 ≡ b.1 [MOD d1 * d2] :=
      (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp ⟨ha1, ha2⟩
    have hm2 : a.2 ≡ b.2 [MOD d1 * d2] :=
      (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp ⟨ht1, ht2⟩
    exact Prod.ext
      (by rwa [Nat.ModEq, Nat.mod_eq_of_lt ha.1, Nat.mod_eq_of_lt hb.1] at hm1)
      (by rwa [Nat.ModEq, Nat.mod_eq_of_lt ha.2, Nat.mod_eq_of_lt hb.2] at hm2)
  · intro w hw
    simp only [Finset.mem_product, Finset.mem_range] at hw
    let c1 := Nat.chineseRemainder hcop w.1.1 w.2.1
    let c2 := Nat.chineseRemainder hcop w.1.2 w.2.2
    refine ⟨(c1.1 % (d1 * d2), c2.1 % (d1 * d2)), ?_, ?_⟩
    · simp only [Finset.mem_product, Finset.mem_range]
      exact ⟨Nat.mod_lt _ (Nat.mul_pos (by omega) (by omega)),
        Nat.mod_lt _ (Nat.mul_pos (by omega) (by omega))⟩
    · have hc11 : c1.1 % (d1 * d2) % d1 = w.1.1 := by
        rw [Nat.mod_mul_right_mod]
        have := c1.2.1
        rwa [Nat.ModEq, Nat.mod_eq_of_lt hw.1.1] at this
      have hc12 : c1.1 % (d1 * d2) % d2 = w.2.1 := by
        rw [Nat.mod_mul_left_mod]
        have := c1.2.2
        rwa [Nat.ModEq, Nat.mod_eq_of_lt hw.2.1] at this
      have hc21 : c2.1 % (d1 * d2) % d1 = w.1.2 := by
        rw [Nat.mod_mul_right_mod]
        have := c2.2.1
        rwa [Nat.ModEq, Nat.mod_eq_of_lt hw.1.2] at this
      have hc22 : c2.1 % (d1 * d2) % d2 = w.2.2 := by
        rw [Nat.mod_mul_left_mod]
        have := c2.2.2
        rwa [Nat.ModEq, Nat.mod_eq_of_lt hw.2.2] at this
      exact Prod.ext (Prod.ext hc11 hc21) (Prod.ext hc12 hc22)
  · intro z _
    by_cases hmod : F0 z.1 z.2 % (d1 * d2) = N % (d1 * d2)
    · have ⟨hm1, hm2⟩ := (F0_mod_eq_iff_coprime hcop).mp hmod
      simp only [hmod, hm1, hm2, ↓reduceIte]
      exact eC_phase_crt hd1 hd2 h u1 u2 hu z
    · have hnot : ¬ (F0 (z.1 % d1) (z.2 % d1) % d1 = N % d1 ∧
          F0 (z.1 % d2) (z.2 % d2) % d2 = N % d2) :=
        fun hc => hmod ((F0_mod_eq_iff_coprime hcop).mpr hc)
      simp only [hmod, ↓reduceIte]
      by_cases hm1 : F0 (z.1 % d1) (z.2 % d1) % d1 = N % d1
      · have hm2 : F0 (z.1 % d2) (z.2 % d2) % d2 ≠ N % d2 := fun hm2 => hnot ⟨hm1, hm2⟩
        simp [hm1, hm2]
      · simp [hm1]

theorem Kd_mul_coprime (d1 d2 N : ℕ) (h : ℤ × ℤ) (u1 u2 : ℤ)
    (hd1 : 1 ≤ d1) (hd2 : 1 ≤ d2) (hcop : Nat.Coprime d1 d2)
    (hu : u1 * (d2 : ℤ) + u2 * (d1 : ℤ) = 1) :
    Kd (d1 * d2) N h =
      Kd d1 N (u1 * h.1, u1 * h.2) * Kd d2 N (u2 * h.1, u2 * h.2) := by
  unfold Kd
  rw [Psi_mul_coprime d1 d2 N h u1 u2 hd1 hd2 hcop hu]
  rw [Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg d1), Complex.ofReal_mul, mul_inv]
  ring

private lemma exists_bezout_coprime {d1 d2 : ℕ} (hcop : Nat.Coprime d1 d2) :
    ∃ u1 u2 : ℤ, u1 * (d2 : ℤ) + u2 * (d1 : ℤ) = 1 := by
  refine ⟨Nat.gcdB d1 d2, Nat.gcdA d1 d2, ?_⟩
  have h := Nat.gcd_eq_gcd_ab d1 d2
  rw [hcop.gcd_eq_one] at h
  push_cast at h
  linarith

theorem rho_mul_coprime (d1 d2 N : ℕ) (hcop : Nat.Coprime d1 d2) :
    rho (d1 * d2) N = rho d1 N * rho d2 N := by
  by_cases hd1 : d1 = 0
  · subst hd1; simp [rho]
  by_cases hd2 : d2 = 0
  · subst hd2; simp [rho]
  obtain ⟨u1, u2, hu⟩ := exists_bezout_coprime hcop
  have hPsi := Psi_mul_coprime d1 d2 N (0, 0) u1 u2 (by omega) (by omega) hcop hu
  simp only [mul_zero, Psi_zero_freq] at hPsi
  rw [← Nat.cast_mul] at hPsi
  exact Nat.cast_injective hPsi

theorem Psi_mul_coprime_right (d1 d2 N : ℕ) (k : ℤ × ℤ)
    (hd1 : 1 ≤ d1) (hd2 : 1 ≤ d2) (hcop : Nat.Coprime d1 d2) :
    Psi (d1 * d2) N ((d2 : ℤ) * k.1, (d2 : ℤ) * k.2) = Psi d1 N k * (rho d2 N : ℂ) := by
  obtain ⟨u1, u2, hu⟩ := exists_bezout_coprime hcop
  rw [Psi_mul_coprime d1 d2 N ((d2 : ℤ) * k.1, (d2 : ℤ) * k.2) u1 u2 hd1 hd2 hcop hu]
  have h1 : Psi d1 N (u1 * ((d2 : ℤ) * k.1), u1 * ((d2 : ℤ) * k.2)) = Psi d1 N k := by
    apply Psi_eq_of_modEq hd1
    · refine ⟨-u2 * k.1, ?_⟩
      linear_combination k.1 * hu
    · refine ⟨-u2 * k.2, ?_⟩
      linear_combination k.2 * hu
  have h2 : Psi d2 N (u2 * ((d2 : ℤ) * k.1), u2 * ((d2 : ℤ) * k.2)) = Psi d2 N (0, 0) := by
    apply Psi_eq_of_modEq hd2
    · exact ⟨u2 * k.1, by ring⟩
    · exact ⟨u2 * k.2, by ring⟩
  rw [h1, h2, Psi_zero_freq]

/-! ### Smooth-fiber prime lifting (`p ∣ R`) and Conjunct 2 -/

private lemma card_linear_mod_prime_left {p : ℕ} (hp : p.Prime) {A B C : ℤ}
    (hA : ¬ (p : ℤ) ∣ A) :
    ((Finset.range p ×ˢ Finset.range p).filter
      (fun uv => (p : ℤ) ∣ A * (uv.1 : ℤ) + B * (uv.2 : ℤ) + C)).card = p := by
  have hp_pos : 0 < p := hp.pos
  have hcop : IsCoprime A (p : ℤ) :=
    (Prime.coprime_iff_not_dvd (Nat.prime_iff_prime_int.mp hp)).mpr hA |>.symm
  obtain ⟨invA, w, hinv⟩ := hcop
  let uOf (v : ℕ) : ℕ := Int.toNat (((-invA * (B * (v : ℤ) + C)) % (p : ℤ)))
  have huOf_lt (v : ℕ) : uOf v < p := by
    have hnn : 0 ≤ (-invA * (B * (v : ℤ) + C)) % (p : ℤ) :=
      Int.emod_nonneg _ (by exact_mod_cast hp_pos.ne')
    have hlt : (-invA * (B * (v : ℤ) + C)) % (p : ℤ) < (p : ℤ) :=
      Int.emod_lt_of_pos _ (by exact_mod_cast hp_pos)
    dsimp only [uOf]
    omega
  have huOf_cast (v : ℕ) : (uOf v : ℤ) = (-invA * (B * (v : ℤ) + C)) % (p : ℤ) := by
    have hnn : 0 ≤ (-invA * (B * (v : ℤ) + C)) % (p : ℤ) :=
      Int.emod_nonneg _ (by exact_mod_cast hp_pos.ne')
    exact Int.toNat_of_nonneg hnn
  have huOf_dvd (v : ℕ) : (p : ℤ) ∣ A * (uOf v : ℤ) + B * (v : ℤ) + C := by
    rw [huOf_cast v]
    have hmod : (p : ℤ) ∣ ((-invA * (B * (v : ℤ) + C)) % (p : ℤ)) - (-invA * (B * (v : ℤ) + C)) := by
      have heq := Int.mul_ediv_add_emod (-invA * (B * (v : ℤ) + C)) (p : ℤ)
      exact ⟨-((-invA * (B * (v : ℤ) + C)) / (p : ℤ)), by linarith⟩
    obtain ⟨q1, hq1⟩ := hmod
    refine ⟨A * q1 + w * (B * (v : ℤ) + C), ?_⟩
    linear_combination A * hq1 - (B * (v : ℤ) + C) * hinv
  have huniq (u v : ℕ) (hu : u < p) (hdvd : (p : ℤ) ∣ A * (u : ℤ) + B * (v : ℤ) + C) :
      u = uOf v := by
    have hdiff : (p : ℤ) ∣ A * ((u : ℤ) - (uOf v : ℤ)) := by
      have := dvd_sub hdvd (huOf_dvd v)
      simpa [mul_sub] using this
    have hdu : (p : ℤ) ∣ (u : ℤ) - (uOf v : ℤ) := by
      rcases (Nat.prime_iff_prime_int.mp hp).dvd_or_dvd hdiff with h | h
      · exact (hA h).elim
      · exact h
    obtain ⟨q, hq⟩ := hdu
    have hlt2 := huOf_lt v
    have hq0 : q = 0 := by nlinarith
    rw [hq0, mul_zero] at hq
    omega
  trans (Finset.range p).card
  · symm
    refine Finset.card_bij (fun v _ => (uOf v, v)) ?_ ?_ ?_
    · intro v hv
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hv ⊢
      exact ⟨⟨huOf_lt v, hv⟩, huOf_dvd v⟩
    · intro v1 _ v2 _ heq
      exact congrArg Prod.snd heq
    · intro uv huv
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at huv
      refine ⟨uv.2, Finset.mem_range.mpr huv.1.2, ?_⟩
      exact Prod.ext (huniq uv.1 uv.2 huv.1.1 huv.2).symm rfl
  · exact Finset.card_range p

private lemma card_linear_mod_prime {p : ℕ} (hp : p.Prime) {A B C : ℤ}
    (h : ¬ ((p : ℤ) ∣ A ∧ (p : ℤ) ∣ B)) :
    ((Finset.range p ×ˢ Finset.range p).filter
      (fun uv => (p : ℤ) ∣ A * (uv.1 : ℤ) + B * (uv.2 : ℤ) + C)).card = p := by
  by_cases hA : (p : ℤ) ∣ A
  · have hB : ¬ (p : ℤ) ∣ B := fun hB => h ⟨hA, hB⟩
    have hswap := card_linear_mod_prime_left hp (A := B) (B := A) (C := C) hB
    trans ((Finset.range p ×ˢ Finset.range p).filter
        (fun uv => (p : ℤ) ∣ B * (uv.1 : ℤ) + A * (uv.2 : ℤ) + C)).card
    · refine Finset.card_bij (fun uv _ => (uv.2, uv.1)) ?_ ?_ ?_
      · intro uv huv
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at huv ⊢
        refine ⟨⟨huv.1.2, huv.1.1⟩, ?_⟩
        simpa [add_comm, add_left_comm, add_assoc] using huv.2
      · intro x _ y _ heq
        exact Prod.ext (congrArg Prod.snd heq) (congrArg Prod.fst heq)
      · intro uv huv
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at huv
        refine ⟨(uv.2, uv.1), ?_, rfl⟩
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
        refine ⟨⟨huv.1.2, huv.1.1⟩, ?_⟩
        simpa [add_comm, add_left_comm, add_assoc] using huv.2
    · exact hswap
  · exact card_linear_mod_prime_left hp hA

private lemma F0_lift_mod_iff {R p N : ℕ} (hR : 1 ≤ R) (hpR : p ∣ R)
    (a0 t0 u v : ℕ) (hmod0 : F0 a0 t0 % R = N % R) :
    F0 (a0 + R * u) (t0 + R * v) % (R * p) = N % (R * p) ↔
      (p : ℤ) ∣ FaZ (a0 : ℤ) (t0 : ℤ) * (u : ℤ) + FtZ (a0 : ℤ) (t0 : ℤ) * (v : ℤ) +
        ((F0Z (a0 : ℤ) (t0 : ℤ) - (N : ℤ)) / (R : ℤ)) := by
  have hR0 : (R : ℤ) ≠ 0 := by omega
  have hR_dvd_diff : (R : ℤ) ∣ F0Z (a0 : ℤ) (t0 : ℤ) - (N : ℤ) := by
    rw [F0Z_natCast]
    have hme : ((F0 a0 t0 : ℕ) : ℤ) ≡ (N : ℤ) [ZMOD (R : ℤ)] := by
      exact_mod_cast (hmod0 : F0 a0 t0 ≡ N [MOD R])
    exact Int.modEq_iff_dvd.mp hme.symm
  have hdiff_eq : (R : ℤ) * ((F0Z (a0 : ℤ) (t0 : ℤ) - (N : ℤ)) / (R : ℤ)) =
      F0Z (a0 : ℤ) (t0 : ℤ) - (N : ℤ) :=
    Int.mul_ediv_cancel' hR_dvd_diff
  obtain ⟨mR, hmR⟩ := hpR
  have hRsq : ((R * p : ℕ) : ℤ) ∣ (R : ℤ) ^ 2 := by
    refine ⟨(mR : ℤ), ?_⟩
    have : (R : ℤ) = (p : ℤ) * (mR : ℤ) := by exact_mod_cast hmR
    push_cast
    linear_combination (R : ℤ) * this
  have htaylor :
      F0Z ((a0 + R * u : ℕ) : ℤ) ((t0 + R * v : ℕ) : ℤ) - (N : ℤ) =
        (R : ℤ) * (FaZ (a0 : ℤ) (t0 : ℤ) * (u : ℤ) + FtZ (a0 : ℤ) (t0 : ℤ) * (v : ℤ) +
          ((F0Z (a0 : ℤ) (t0 : ℤ) - (N : ℤ)) / (R : ℤ))) +
        (R : ℤ) ^ 2 *
          ((6 * (a0 : ℤ) ^ 2 * (u : ℤ) ^ 2 + (a0 : ℤ) ^ 2 * (v : ℤ) ^ 2 +
            4 * (a0 : ℤ) * (t0 : ℤ) * (u : ℤ) * (v : ℤ) +
            36 * (a0 : ℤ) * (t0 : ℤ) * (v : ℤ) ^ 2 + (t0 : ℤ) ^ 2 * (u : ℤ) ^ 2 +
            36 * (t0 : ℤ) ^ 2 * (u : ℤ) * (v : ℤ) + 216 * (t0 : ℤ) ^ 2 * (v : ℤ) ^ 2) +
          (R : ℤ) * (4 * (a0 : ℤ) * (u : ℤ) ^ 3 + 2 * (t0 : ℤ) * (u : ℤ) ^ 2 * (v : ℤ) +
            (u : ℤ) * (v : ℤ) ^ 2 * (2 * (a0 : ℤ) + 36 * (t0 : ℤ)) +
            (v : ℤ) ^ 3 * (12 * (a0 : ℤ) + 144 * (t0 : ℤ))) +
          (R : ℤ) ^ 2 * F0Z (u : ℤ) (v : ℤ)) := by
    push_cast
    rw [F0Z_taylor]
    have hF0scale : F0Z ((R : ℤ) * (u : ℤ)) ((R : ℤ) * (v : ℤ)) =
        (R : ℤ) ^ 4 * F0Z (u : ℤ) (v : ℤ) := by
      simp only [F0Z]; ring
    rw [hF0scale]
    linear_combination -hdiff_eq
  have hiff_int :
      F0 (a0 + R * u) (t0 + R * v) % (R * p) = N % (R * p) ↔
        ((R * p : ℕ) : ℤ) ∣ F0Z ((a0 + R * u : ℕ) : ℤ) ((t0 + R * v : ℕ) : ℤ) - (N : ℤ) := by
    rw [F0Z_natCast]
    constructor
    · intro hm
      have hme : ((F0 (a0 + R * u) (t0 + R * v) : ℕ) : ℤ) ≡ (N : ℤ) [ZMOD ((R * p : ℕ) : ℤ)] := by
        exact_mod_cast (hm : F0 (a0 + R * u) (t0 + R * v) ≡ N [MOD R * p])
      exact Int.modEq_iff_dvd.mp hme.symm
    · intro hd
      have hme : ((F0 (a0 + R * u) (t0 + R * v) : ℕ) : ℤ) ≡ (N : ℤ) [ZMOD ((R * p : ℕ) : ℤ)] :=
        (Int.modEq_iff_dvd.mpr hd).symm
      exact Int.natCast_modEq_iff.mp hme
  rw [hiff_int, htaylor]
  have hrem : ((R * p : ℕ) : ℤ) ∣ (R : ℤ) ^ 2 *
      ((6 * (a0 : ℤ) ^ 2 * (u : ℤ) ^ 2 + (a0 : ℤ) ^ 2 * (v : ℤ) ^ 2 +
        4 * (a0 : ℤ) * (t0 : ℤ) * (u : ℤ) * (v : ℤ) +
        36 * (a0 : ℤ) * (t0 : ℤ) * (v : ℤ) ^ 2 + (t0 : ℤ) ^ 2 * (u : ℤ) ^ 2 +
        36 * (t0 : ℤ) ^ 2 * (u : ℤ) * (v : ℤ) + 216 * (t0 : ℤ) ^ 2 * (v : ℤ) ^ 2) +
      (R : ℤ) * (4 * (a0 : ℤ) * (u : ℤ) ^ 3 + 2 * (t0 : ℤ) * (u : ℤ) ^ 2 * (v : ℤ) +
        (u : ℤ) * (v : ℤ) ^ 2 * (2 * (a0 : ℤ) + 36 * (t0 : ℤ)) +
        (v : ℤ) ^ 3 * (12 * (a0 : ℤ) + 144 * (t0 : ℤ))) +
      (R : ℤ) ^ 2 * F0Z (u : ℤ) (v : ℤ)) := dvd_mul_of_dvd_left hRsq _
  rw [dvd_add_left hrem, Nat.cast_mul, mul_dvd_mul_iff_left hR0]

theorem Psi_mul_prime_of_dvd (R p N : ℕ) (k : ℤ × ℤ)
    (hR : 1 ≤ R) (hp : p.Prime) (hpR : p ∣ R) (hpN : ¬ p ∣ 2 * N) :
    Psi (R * p) N ((p : ℤ) * k.1, (p : ℤ) * k.2) = (p : ℂ) * Psi R N k := by
  have hp_pos : 0 < p := hp.pos
  unfold Psi
  have hreindex :
      (∑ z ∈ Finset.range (R * p) ×ˢ Finset.range (R * p),
        if F0 z.1 z.2 % (R * p) = N % (R * p) then
          eC (((((p : ℤ) * k.1) * (z.1 : ℤ) + ((p : ℤ) * k.2) * (z.2 : ℤ) : ℤ) : ℝ) /
              ((R * p : ℕ) : ℝ))
        else 0) =
      ∑ z0 ∈ Finset.range R ×ˢ Finset.range R,
        ∑ uv ∈ Finset.range p ×ˢ Finset.range p,
          if F0 (z0.1 + R * uv.1) (z0.2 + R * uv.2) % (R * p) = N % (R * p) then
            eC ((((k.1 * (z0.1 : ℤ) + k.2 * (z0.2 : ℤ)) : ℤ) : ℝ) / (R : ℝ))
          else 0 := by
    rw [← Finset.sum_product']
    refine Finset.sum_bij
      (fun z _ => ((z.1 % R, z.2 % R), (z.1 / R, z.2 / R)))
      ?_ ?_ ?_ ?_
    · intro z hz
      simp only [Finset.mem_product, Finset.mem_range] at hz ⊢
      exact ⟨⟨Nat.mod_lt _ (by omega), Nat.mod_lt _ (by omega)⟩,
        ⟨Nat.div_lt_of_lt_mul (mul_comm R p ▸ hz.1),
         Nat.div_lt_of_lt_mul (mul_comm R p ▸ hz.2)⟩⟩
    · intro a _ b _ heq
      have h1m : a.1 % R = b.1 % R := congrArg (fun x => x.1.1) heq
      have h1d : a.1 / R = b.1 / R := congrArg (fun x => x.2.1) heq
      have h2m : a.2 % R = b.2 % R := congrArg (fun x => x.1.2) heq
      have h2d : a.2 / R = b.2 / R := congrArg (fun x => x.2.2) heq
      exact Prod.ext
        (by rw [← Nat.div_add_mod a.1 R, ← Nat.div_add_mod b.1 R, h1d, h1m])
        (by rw [← Nat.div_add_mod a.2 R, ← Nat.div_add_mod b.2 R, h2d, h2m])
    · intro w hw
      simp only [Finset.mem_product, Finset.mem_range] at hw
      refine ⟨(w.1.1 + R * w.2.1, w.1.2 + R * w.2.2), ?_, ?_⟩
      · simp only [Finset.mem_product, Finset.mem_range]
        have hlt1 : w.1.1 + R * w.2.1 < R * p := by
          have : w.2.1 + 1 ≤ p := hw.2.1
          nlinarith [hw.1.1]
        have hlt2 : w.1.2 + R * w.2.2 < R * p := by
          have : w.2.2 + 1 ≤ p := hw.2.2
          nlinarith [hw.1.2]
        exact ⟨hlt1, hlt2⟩
      · have hm1 : (w.1.1 + R * w.2.1) % R = w.1.1 := by
          rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hw.1.1]
        have hd1 : (w.1.1 + R * w.2.1) / R = w.2.1 := by
          rw [Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hw.1.1, zero_add]
        have hm2 : (w.1.2 + R * w.2.2) % R = w.1.2 := by
          rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hw.1.2]
        have hd2 : (w.1.2 + R * w.2.2) / R = w.2.2 := by
          rw [Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hw.1.2, zero_add]
        exact Prod.ext (Prod.ext hm1 hm2) (Prod.ext hd1 hd2)
    · intro z _
      have hz1 : z.1 % R + R * (z.1 / R) = z.1 := by
        rw [add_comm]; exact Nat.div_add_mod z.1 R
      have hz2 : z.2 % R + R * (z.2 / R) = z.2 := by
        rw [add_comm]; exact Nat.div_add_mod z.2 R
      rw [hz1, hz2]
      split_ifs with hmod
      · apply eC_eq_of_sub_int (k := k.1 * (z.1 / R : ℕ) + k.2 * (z.2 / R : ℕ))
        have hR0 : (R : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp_pos.ne'
        have hz1R : (z.1 : ℝ) = ((z.1 % R : ℕ) : ℝ) + (R : ℝ) * ((z.1 / R : ℕ) : ℝ) := by
          exact_mod_cast hz1.symm
        have hz2R : (z.2 : ℝ) = ((z.2 % R : ℕ) : ℝ) + (R : ℝ) * ((z.2 / R : ℕ) : ℝ) := by
          exact_mod_cast hz2.symm
        simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, Nat.cast_mul]
        rw [hz1R, hz2R]
        field_simp [hR0, hp0]
        ring
      · rfl
  rw [hreindex, Finset.mul_sum]
  refine Finset.sum_congr rfl fun z0 _ => ?_
  by_cases hmod0 : F0 z0.1 z0.2 % R = N % R
  · simp only [hmod0, ↓reduceIte]
    have hinner :
        (∑ uv ∈ Finset.range p ×ˢ Finset.range p,
          if F0 (z0.1 + R * uv.1) (z0.2 + R * uv.2) % (R * p) = N % (R * p) then
            eC ((((k.1 * (z0.1 : ℤ) + k.2 * (z0.2 : ℤ)) : ℤ) : ℝ) / (R : ℝ))
          else 0) =
        (((Finset.range p ×ˢ Finset.range p).filter
          (fun uv => (p : ℤ) ∣ FaZ (z0.1 : ℤ) (z0.2 : ℤ) * (uv.1 : ℤ) +
            FtZ (z0.1 : ℤ) (z0.2 : ℤ) * (uv.2 : ℤ) +
            ((F0Z (z0.1 : ℤ) (z0.2 : ℤ) - (N : ℤ)) / (R : ℤ)))).card : ℂ) *
          eC ((((k.1 * (z0.1 : ℤ) + k.2 * (z0.2 : ℤ)) : ℤ) : ℝ) / (R : ℝ)) := by
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
      congr 3
      ext uv
      simp only [Finset.mem_filter]
      exact and_congr_right fun _ => F0_lift_mod_iff hR hpR z0.1 z0.2 uv.1 uv.2 hmod0
    rw [hinner]
    have hpF : (p : ℤ) ∣ F0Z (z0.1 : ℤ) (z0.2 : ℤ) - (N : ℤ) := by
      have hR_dvd : (R : ℤ) ∣ F0Z (z0.1 : ℤ) (z0.2 : ℤ) - (N : ℤ) := by
        rw [F0Z_natCast]
        have hme : ((F0 z0.1 z0.2 : ℕ) : ℤ) ≡ (N : ℤ) [ZMOD (R : ℤ)] := by
          exact_mod_cast (hmod0 : F0 z0.1 z0.2 ≡ N [MOD R])
        exact Int.modEq_iff_dvd.mp hme.symm
      exact dvd_trans (Int.natCast_dvd_natCast.mpr hpR) hR_dvd
    have hcard := card_linear_mod_prime hp
      (C := (F0Z (z0.1 : ℤ) (z0.2 : ℤ) - (N : ℤ)) / (R : ℤ))
      (grad_not_both_dvd hp hpN hpF)
    rw [hcard]
  · simp only [hmod0, ↓reduceIte, mul_zero]
    refine Finset.sum_eq_zero fun uv _ => ?_
    have hne : F0 (z0.1 + R * uv.1) (z0.2 + R * uv.2) % (R * p) ≠ N % (R * p) := by
      intro heq
      have hmodR : F0 (z0.1 + R * uv.1) (z0.2 + R * uv.2) % R = N % R := by
        have h1 := congrArg (· % R) heq
        rwa [Nat.mod_mul_right_mod, Nat.mod_mul_right_mod] at h1
      have hred : F0 (z0.1 + R * uv.1) (z0.2 + R * uv.2) ≡ F0 z0.1 z0.2 [MOD R] :=
        F0_modEq_of_modEq
          (by rw [Nat.ModEq, Nat.add_mul_mod_self_left])
          (by rw [Nat.ModEq, Nat.add_mul_mod_self_left])
      exact hmod0 (hred.symm.trans hmodR)
    simp [hne]

theorem rho_prime_pow (p b N : ℕ) (hp : p.Prime) (hb : 1 ≤ b) (hpN : ¬ p ∣ 2 * N) :
    rho (p ^ b) N = p ^ (b - 1) * rho p N := by
  induction b with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => simp
    | succ j =>
      have hk : 1 ≤ j + 1 := by omega
      have hPsi := Psi_mul_prime_of_dvd (p ^ (j + 1)) p N (0, 0)
        (Nat.one_le_pow _ _ hp.pos) hp (dvd_pow_self p (by omega)) hpN
      simp only [mul_zero, Psi_zero_freq] at hPsi
      have hnat : rho (p ^ (j + 1) * p) N = p * rho (p ^ (j + 1)) N := by
        rw [← Nat.cast_mul] at hPsi
        exact Nat.cast_injective hPsi
      rw [pow_succ, hnat, ih hk]
      simp only [Nat.add_sub_cancel]
      rw [pow_succ']
      ring

private lemma not_dvd_two_mul_of_coprime {p m N : ℕ} (hp : p.Prime) (hpm : p ∣ m)
    (hcop : Nat.Coprime m (6 * 577 * N)) : ¬ p ∣ 2 * N := by
  intro hd
  have h6 : p ∣ 6 * 577 * N := dvd_trans hd ⟨3 * 577, by ring⟩
  have h1 : p ∣ Nat.gcd m (6 * 577 * N) := Nat.dvd_gcd hpm h6
  rw [hcop.gcd_eq_one] at h1
  exact hp.not_dvd_one h1

private lemma beta_mul_prime_of_dvd {N r p m' : ℕ} (hp : p.Prime) (hm' : 1 ≤ m')
    (hpr : p ∣ r) : beta N r (p * m') = beta N r m' := by
  unfold beta
  congr 1
  ext q
  simp only [Finset.mem_filter, Nat.mem_primeFactors, ne_eq]
  constructor
  · rintro ⟨⟨hq, hqpm, _⟩, hqr⟩
    refine ⟨⟨hq, ?_, by omega⟩, hqr⟩
    rcases hq.dvd_mul.mp hqpm with hqp | hqm'
    · have hqe : q = p := (Nat.prime_dvd_prime_iff_eq hq hp).mp hqp
      subst hqe
      exact (hqr hpr).elim
    · exact hqm'
  · rintro ⟨⟨hq, hqm', _⟩, hqr⟩
    exact ⟨⟨hq, dvd_mul_of_dvd_right hqm' p, Nat.mul_ne_zero hp.ne_zero (by omega)⟩, hqr⟩

private lemma beta_mul_prime_pow_of_not_dvd {N r p b m' : ℕ} (hp : p.Prime) (hb : 1 ≤ b)
    (hm' : 1 ≤ m') (hpr : ¬ p ∣ r) (hpm' : ¬ p ∣ m') :
    beta N r (m' * p ^ b) = beta N r m' * ((rho p N : ℂ) / (p : ℂ)) := by
  unfold beta
  have hset :
      (m' * p ^ b).primeFactors.filter (fun q => ¬ q ∣ r) =
        insert p (m'.primeFactors.filter (fun q => ¬ q ∣ r)) := by
    ext q
    simp only [Finset.mem_filter, Finset.mem_insert, Nat.mem_primeFactors, ne_eq]
    constructor
    · rintro ⟨⟨hq, hqd, _⟩, hqr⟩
      rcases hq.dvd_mul.mp hqd with hqm' | hqpb
      · right; exact ⟨⟨hq, hqm', by omega⟩, hqr⟩
      · left; exact (Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow hqpb)
    · rintro (hqeq | ⟨⟨hq, hqm', _⟩, hqr⟩)
      · rw [hqeq]
        exact ⟨⟨hp, dvd_mul_of_dvd_right (dvd_pow_self p (by omega)) m',
          Nat.mul_ne_zero (by omega) (pow_ne_zero b hp.ne_zero)⟩, hpr⟩
      · exact ⟨⟨hq, dvd_mul_of_dvd_left hqm' _,
          Nat.mul_ne_zero (by omega) (pow_ne_zero b hp.ne_zero)⟩, hqr⟩
  have hnotmem : p ∉ m'.primeFactors.filter (fun q => ¬ q ∣ r) := by
    simp only [Finset.mem_filter, Nat.mem_primeFactors, not_and]
    intro h
    exact (hpm' h.2.1).elim
  rw [hset, Finset.prod_insert hnotmem, mul_comm]

theorem conjunct2 :
    ∀ (N r m : ℕ) (h : ℤ × ℤ),
      1 ≤ r → 1 ≤ m → Nat.Coprime (r * m) (6 * 577 * N) →
      Psi (r * m) N ((m : ℤ) * h.1, (m : ℤ) * h.2) =
        (m : ℂ) * Psi r N h * beta N r m := by
  intro N r m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro h hr hm hcop
    by_cases hm1 : m = 1
    · subst hm1
      simp [beta]
    · let p := m.minFac
      have hp : p.Prime := Nat.minFac_prime hm1
      have hpm : p ∣ m := Nat.minFac_dvd m
      have hpN : ¬ p ∣ 2 * N :=
        not_dvd_two_mul_of_coprime hp (dvd_mul_of_dvd_right hpm r) hcop
      by_cases hpr : p ∣ r
      · obtain ⟨m', hm'eq⟩ := hpm
        have hm'pos : 1 ≤ m' := by
          rcases Nat.eq_zero_or_pos m' with rfl | hpos
          · simp at hm'eq; omega
          · exact hpos
        have hm'lt : m' < m := by
          have := hp.one_lt
          nlinarith
        have hcop' : Nat.Coprime (r * m') (6 * 577 * N) := by
          refine Nat.Coprime.coprime_dvd_left ?_ hcop
          rw [hm'eq]
          exact ⟨p, by ring⟩
        have hstep := Psi_mul_prime_of_dvd (r * m') p N ((m' : ℤ) * h.1, (m' : ℤ) * h.2)
          (Nat.mul_pos (by omega) (by omega)) hp (dvd_mul_of_dvd_left hpr m') hpN
        have hrew : r * m = (r * m') * p := by rw [hm'eq]; ring
        have hrew_h :
            ((m : ℤ) * h.1, (m : ℤ) * h.2) =
              ((p : ℤ) * ((m' : ℤ) * h.1), (p : ℤ) * ((m' : ℤ) * h.2)) := by
          rw [hm'eq]; push_cast; ext <;> ring
        rw [hrew, hrew_h, hstep, ih m' hm'lt h hr hm'pos hcop', hm'eq,
          beta_mul_prime_of_dvd hp hm'pos hpr]
        push_cast
        ring
      · let b := m.factorization p
        have hb : 1 ≤ b := Nat.Prime.factorization_pos_of_dvd hp (by omega) hpm
        have hpb_dvd : p ^ b ∣ m := Nat.ordProj_dvd m p
        obtain ⟨m', hm'eq⟩ := hpb_dvd
        have hm'pos : 1 ≤ m' := by
          rcases Nat.eq_zero_or_pos m' with rfl | hpos
          · simp at hm'eq; omega
          · exact hpos
        have hm'lt : m' < m := by
          have hp2 : 2 ≤ p ^ b := by
            calc 2 ≤ p := hp.two_le
              _ = p ^ 1 := (pow_one p).symm
              _ ≤ p ^ b := Nat.pow_le_pow_right hp.pos hb
          nlinarith
        have hpm' : ¬ p ∣ m' := by
          intro hd
          have hpow : p ^ (b + 1) ∣ m := by
            rw [hm'eq, pow_succ]
            obtain ⟨q, rfl⟩ := hd
            exact ⟨q, by ring⟩
          have hle := (hp.pow_dvd_iff_le_factorization (by omega)).mp hpow
          omega
        have hcop_rm'_pb : Nat.Coprime (r * m') (p ^ b) := by
          apply Nat.Coprime.pow_right
          rw [Nat.coprime_comm]
          exact hp.coprime_iff_not_dvd.mpr fun hd =>
            (hp.dvd_mul.mp hd).elim hpr hpm'
        have hcop' : Nat.Coprime (r * m') (6 * 577 * N) := by
          refine Nat.Coprime.coprime_dvd_left ?_ hcop
          rw [hm'eq]
          exact ⟨p ^ b, by ring⟩
        have hstep := Psi_mul_coprime_right (r * m') (p ^ b) N
          ((m' : ℤ) * h.1, (m' : ℤ) * h.2)
          (Nat.mul_pos (by omega) (by omega)) (Nat.one_le_pow _ _ hp.pos) hcop_rm'_pb
        have hrew : r * m = (r * m') * p ^ b := by rw [hm'eq]; ring
        have hrew_h :
            ((m : ℤ) * h.1, (m : ℤ) * h.2) =
              (((p ^ b : ℕ) : ℤ) * ((m' : ℤ) * h.1), ((p ^ b : ℕ) : ℤ) * ((m' : ℤ) * h.2)) := by
          rw [hm'eq]; push_cast; ext <;> ring
        rw [hrew, hrew_h, hstep, ih m' hm'lt h hr hm'pos hcop', rho_prime_pow p b N hp hb hpN]
        have hm_eq' : m = m' * p ^ b := by rw [hm'eq, mul_comm]
        rw [hm_eq', beta_mul_prime_pow_of_not_dvd hp hb hm'pos hpr hpm']
        have hpC : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
        have hpow_eq : (p : ℂ) ^ (b - 1) * (p : ℂ) = (p : ℂ) ^ b := by
          rw [← pow_succ, Nat.sub_add_cancel hb]
        push_cast
        field_simp [hpC]
        calc
          (m' : ℂ) * Psi r N h * beta N r m' * (p : ℂ) ^ (b - 1) * (rho p N : ℂ) * (p : ℂ)
              = (m' : ℂ) * Psi r N h * beta N r m' * (rho p N : ℂ) * ((p : ℂ) ^ (b - 1) * (p : ℂ)) := by
                ring
          _ = (m' : ℂ) * Psi r N h * beta N r m' * (rho p N : ℂ) * (p : ℂ) ^ b := by
                rw [hpow_eq]

end SunHessianInflection
