import Conjectures.Goldbach.AntoCubicOnesixnineAllspaceUniversalConjecture.BandsReal

section

/-! Small nontrivial powered unit orders force a prime-power congruence. -/

noncomputable section
open scoped Classical BigOperators

namespace Cubic169.Orders

open Cubic169.Field Cubic169.Fejer

theorem primeFamily_of_degreeOne {s : Finset (Ideal O)} (hs : ∀ I ∈ s, I.absNorm.Prime) :
    PrimeFamily s := by
  intro I hI
  refine ⟨Ideal.isPrime_of_irreducible_absNorm ((Nat.irreducible_iff_nat_prime _).mpr (hs I hI)), ?_⟩
  exact Ideal.absNorm_eq_zero_iff.not.mp (hs I hI).ne_zero

theorem residueOrder_pos (I : Ideal O) (hI : I.IsPrime) (hI₀ : I ≠ ⊥) :
    0 < residueOrder I := by
  let _ : I.IsPrime := hI
  let _ := Ideal.finiteQuotientOfFreeOfNeBot I hI₀
  exact Nat.card_pos

theorem poweredOrder_pos (E : ℕ) (I : Ideal O) (hI : I.IsPrime) (hI₀ : I ≠ ⊥) :
    0 < poweredOrder E I := by
  let _ : I.IsPrime := hI
  let _ := Ideal.finiteQuotientOfFreeOfNeBot I hI₀
  exact Nat.card_pos

def periodPast (R ℓ : ℕ) : ℕ := ℓ ^ (Nat.log ℓ R + 1)

theorem lt_periodPast {R ℓ : ℕ} (hℓ : ℓ.Prime) : R < periodPast R ℓ :=
  Nat.lt_pow_succ_log_self hℓ.one_lt R

theorem periodPast_primePower {R ℓ : ℕ} (hℓ : ℓ.Prime) : PrimePowerPeriod (periodPast R ℓ) :=
  ⟨ℓ, _, hℓ, rfl⟩

theorem periodPast_dvd_order (I : Ideal O) (hI : I.IsPrime) (hI₀ : I ≠ ⊥)
    {R E ℓ : ℕ} (hE : 0 < E) (hlcm : Nat.lcmUpto R ∣ E) (hℓ : ℓ.Prime)
    (hdiv : ℓ ∣ poweredOrder E I) : periodPast R ℓ ∣ residueOrder I := by
  let n := residueOrder I
  have hn : n ≠ 0 := (residueOrder_pos I hI hI₀).ne'
  have he := (Nat.factorization_le_iff_dvd (Nat.lcmUpto_pos R).ne' hE.ne').mpr hlcm ℓ
  rw [Nat.factorization_lcmUpto R hℓ] at he
  have hf := (hℓ.dvd_iff_one_le_factorization (poweredOrder_pos E I hI hI₀).ne').mp hdiv
  rw [poweredOrder_formula E I hI hI₀, Nat.factorization_div (Nat.gcd_dvd_left _ _),
    Nat.factorization_gcd hn hE.ne', Finsupp.tsub_apply, Finsupp.inf_apply] at hf
  apply (hℓ.pow_dvd_iff_le_factorization hn).mpr
  change 1 ≤ n.factorization ℓ - min (n.factorization ℓ) (E.factorization ℓ) at hf
  omega

theorem small_powered_order_mod (I : Ideal O) (hdeg : I.absNorm.Prime)
    {R E H : ℕ} (hE : 0 < E) (hlcm : Nat.lcmUpto R ∣ E)
    (h₁ : 1 < poweredOrder E I) (hH : poweredOrder E I ≤ H) :
    ∃ ℓ ∈ Nat.primesLE H, I.absNorm ≡ 1 [MOD periodPast R ℓ] := by
  obtain ⟨ℓ, hℓ, hd⟩ := Nat.exists_prime_and_dvd h₁.ne'
  have hI := Ideal.isPrime_of_irreducible_absNorm ((Nat.irreducible_iff_nat_prime _).mpr hdeg)
  have hI₀ := Ideal.absNorm_eq_zero_iff.not.mp hdeg.ne_zero
  refine ⟨ℓ, Nat.mem_primesLE.mpr ⟨(Nat.le_of_dvd (zero_lt_one.trans h₁) hd).trans hH, hℓ⟩, ?_⟩
  apply Nat.ModEq.symm ((Nat.modEq_iff_dvd' hdeg.one_lt.le).mpr _)
  exact (periodPast_dvd_order I hI hI₀ hE hlcm hℓ hd).trans (residueOrder_dvd I hI hI₀)

theorem sum_le_sum_cover {α β : Type*} (s : Finset α) (t : Finset β) (r : α → β → Prop)
    [DecidableRel r]
    (w : α → ℝ) (hw : ∀ a ∈ s, 0 ≤ w a) (hst : ∀ a ∈ s, ∃ b ∈ t, r a b) :
    (∑ a ∈ s, w a) ≤ ∑ b ∈ t, ∑ a ∈ s.filter (fun a => r a b), w a := by
  simp only [Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro a ha
  obtain ⟨b, hb, hr⟩ := hst a ha
  calc
    w a = if r a b then w a else 0 := by simp [hr]
    _ ≤ _ := Finset.single_le_sum (f := fun c => if r a c then w a else 0)
      (fun c _ => by split_ifs <;> first | exact hw a ha | rfl) hb

def progressionCoeff (Y : ℝ) : ℝ :=
  1 + 4 / Real.log 2 * (1 + Real.log (2 + 1 / Real.log 2) + Real.log (Real.log Y))

theorem progressionCoeff_nonneg {Y : ℝ} (hY : Real.exp 1 ≤ Y) : 0 ≤ progressionCoeff Y := by
  have h₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h₁ : 1 ≤ Real.log Y := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos _) hY
  have h₃ : 0 ≤ Real.log (2 + 1 / Real.log 2) := Real.log_nonneg (by linarith [one_div_pos.mpr h₂])
  have h₄ := Real.log_nonneg h₁
  unfold progressionCoeff
  positivity

theorem primesLE_card_le (H : ℕ) : (Nat.primesLE H).card ≤ H := by
  have hsub : Nat.primesLE H ⊆ Finset.Icc 1 H := by
    intro p hp
    exact Finset.mem_Icc.mpr ⟨(Nat.prime_of_mem_primesLE hp).one_lt.le, Nat.le_of_mem_primesLE hp⟩
  exact (Finset.card_le_card hsub).trans_eq (by simp)

theorem moderate_order_reciprocal_le {R E H : ℕ} (hR : 0 < R) (hE : 0 < E)
    (hlcm : Nat.lcmUpto R ∣ E) {Y : ℝ} (hY : Real.exp 1 ≤ Y) (s : Finset (Ideal O))
    (hs : ∀ I ∈ s, I.absNorm.Prime ∧ 1 < poweredOrder E I ∧ poweredOrder E I ≤ H ∧
      (I.absNorm : ℝ) ≤ Y) :
    (∑ I ∈ s, 1 / (I.absNorm : ℝ)) ≤ 3 * H * progressionCoeff Y / R := by
  let t := s.image Ideal.absNorm
  let r (p ℓ : ℕ) := p ≡ 1 [MOD periodPast R ℓ]
  have hprime : ∀ I ∈ s, I.absNorm.Prime := fun I hI => (hs I hI).1
  have hcover : ∀ p ∈ t, ∃ ℓ ∈ Nat.primesLE H, r p ℓ := by
    intro p hp
    obtain ⟨I, hI, rfl⟩ := Finset.mem_image.mp hp
    exact small_powered_order_mod I (hprime I hI) hE hlcm (hs I hI).2.1 (hs I hI).2.2.1
  have hterms (ℓ : ℕ) (hℓ : ℓ ∈ Nat.primesLE H) :
      (∑ p ∈ t.filter (fun p => r p ℓ), 1 / (p : ℝ)) ≤ progressionCoeff Y / R := by
    have hp := Nat.prime_of_mem_primesLE hℓ
    have h := primeAP_reciprocal_le (periodPast_primePower (R := R) hp) hY
      (s := t.filter (fun p => r p ℓ)) (fun p hps => by
        obtain ⟨hpt, hpr⟩ := Finset.mem_filter.mp hps
        obtain ⟨I, hI, rfl⟩ := Finset.mem_image.mp hpt
        exact ⟨hprime I hI, hpr, (hs I hI).2.2.2⟩)
    exact h.trans (div_le_div_of_nonneg_left (progressionCoeff_nonneg hY)
      (by exact_mod_cast hR) (by exact_mod_cast (lt_periodPast (R := R) hp).le))
  calc
    _ ≤ 3 * ∑ p ∈ t, 1 / (p : ℝ) :=
      degreeOne_weight_le (primeFamily_of_degreeOne hprime) hprime _ (fun _ => by positivity)
    _ ≤ 3 * ∑ ℓ ∈ Nat.primesLE H, ∑ p ∈ t.filter (fun p => r p ℓ), 1 / (p : ℝ) :=
      mul_le_mul_of_nonneg_left (sum_le_sum_cover t _ r (fun p => 1 / (p : ℝ))
        (fun _ _ => by positivity) hcover) (by norm_num)
    _ ≤ 3 * ∑ ℓ ∈ Nat.primesLE H, progressionCoeff Y / R :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterms) (by norm_num)
    _ ≤ _ := by
      rw [Finset.sum_const, nsmul_eq_mul]
      have hcard : ((Nat.primesLE H).card : ℝ) ≤ H := by exact_mod_cast primesLE_card_le H
      calc
        _ ≤ 3 * ((H : ℝ) * (progressionCoeff Y / R)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcard
            (div_nonneg (progressionCoeff_nonneg hY) (Nat.cast_nonneg R))) (by norm_num)
        _ = _ := by ring

theorem degreeOne_reciprocal_le {Y : ℝ} (hY : Real.exp 1 ≤ Y) (s : Finset (Ideal O))
    (hs : ∀ I ∈ s, I.absNorm.Prime ∧ (I.absNorm : ℝ) ≤ Y) :
    (∑ I ∈ s, 1 / (I.absNorm : ℝ)) ≤ 3 * progressionCoeff Y := by
  have hp : ∀ I ∈ s, I.absNorm.Prime := fun I hI => (hs I hI).1
  have h := primeAP_reciprocal_le primePowerPeriod_one hY (s := s.image Ideal.absNorm)
    (fun p hp' => by
      obtain ⟨I, hI, rfl⟩ := Finset.mem_image.mp hp'
      exact ⟨hp I hI, Nat.modEq_one, (hs I hI).2⟩)
  refine (degreeOne_weight_le (primeFamily_of_degreeOne hp) hp (fun p => 1 / (p : ℝ))
    (fun _ => by positivity)).trans ?_
  exact mul_le_mul_of_nonneg_left (by simpa [progressionCoeff] using h) (by norm_num)

end Cubic169.Orders

end
end

section

/-! Truncating the logarithm of a common divisor and averaging over prime progressions. -/

noncomputable section
open scoped Classical BigOperators

namespace Cubic169.Orders

def primeFactorLogWeight (E : ℕ) : ℝ :=
  ∑ ℓ ∈ E.primeFactors, Real.log ℓ / ((ℓ : ℝ) - 1)

theorem primeFactorLogWeight_nonneg (E : ℕ) : 0 ≤ primeFactorLogWeight E := by
  apply Finset.sum_nonneg
  intro ℓ hℓ
  have h : 1 < (ℓ : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hℓ).one_lt
  exact div_nonneg (Real.log_nonneg h.le) (sub_nonneg.mpr h.le)

def cappedExponent (ℓ : ℕ) (Z : ℝ) : ℕ := Nat.log ℓ ⌊Real.sqrt Z⌋₊

def truncatedCommonLog (E : ℕ) (Z : ℝ) (p : ℕ) : ℝ :=
  ∑ ℓ ∈ E.primeFactors.filter (fun ℓ : ℕ => (ℓ : ℝ) ≤ Z ^ (1 / 4 : ℝ)),
    ∑ k ∈ Finset.range (cappedExponent ℓ Z),
      if ℓ ^ (k + 1) ∣ p - 1 then Real.log ℓ else 0

theorem nat_log_eq_sum_primeFactors (n : ℕ) :
    Real.log n = ∑ ℓ ∈ n.primeFactors, (n.factorization ℓ : ℝ) * Real.log ℓ := by
  rw [Real.log_nat_eq_sum_factorization, Finsupp.sum, Nat.support_factorization]

theorem cappedExponent_lower {ℓ : ℕ} (hℓ : ℓ.Prime) {Z : ℝ} (hZ : 2 ≤ Z)
    (hℓZ : (ℓ : ℝ) ≤ Z ^ (1 / 4 : ℝ)) :
    Real.log Z / 4 ≤ (cappedExponent ℓ Z : ℝ) * Real.log ℓ := by
  have hℓ₀ : 0 < (ℓ : ℝ) := by exact_mod_cast hℓ.pos
  have hZ₀ : 0 < Z := by linarith
  have h := Nat.lt_pow_succ_log_self hℓ.one_lt ⌊Real.sqrt Z⌋₊
  have hpow : Real.sqrt Z < (ℓ : ℝ) ^ (cappedExponent ℓ Z + 1) := by
    rw [← Nat.cast_pow, ← Nat.floor_lt (Real.sqrt_nonneg Z)]
    exact h
  have hlog := Real.log_lt_log (Real.sqrt_pos_of_pos hZ₀) hpow
  have hlarge := Real.log_le_log hℓ₀ hℓZ
  rw [Real.log_sqrt hZ₀.le, Real.log_pow, Nat.cast_add, Nat.cast_one] at hlog
  rw [Real.log_rpow hZ₀] at hlarge
  linarith

theorem truncatedCommonLog_lower {E p : ℕ} (hE : 0 < E) (hp : 1 < p)
    {Z : ℝ} (hZ : 2 ≤ Z) (hpZ : (p : ℝ) ≤ 2 * Z)
    (hsmall : ∀ ℓ ∈ (Nat.gcd E (p - 1)).primeFactors, (ℓ : ℝ) ≤ Z ^ (1 / 4 : ℝ)) :
    Real.log (Nat.gcd E (p - 1)) / 8 ≤ truncatedCommonLog E Z p := by
  let g := Nat.gcd E (p - 1)
  let t := E.primeFactors.filter (fun ℓ : ℕ => (ℓ : ℝ) ≤ Z ^ (1 / 4 : ℝ))
  let w (ℓ : ℕ) : ℝ := ∑ k ∈ Finset.range (cappedExponent ℓ Z),
    if ℓ ^ (k + 1) ∣ p - 1 then Real.log ℓ else 0
  have hgn : g ≠ 0 := (Nat.gcd_pos_of_pos_left _ hE).ne'
  have hpn : p - 1 ≠ 0 := by omega
  have hZ₀ : 0 < Z := by linarith
  have hlogZ : 0 ≤ Real.log Z := Real.log_nonneg (by linarith)
  have hsubset : g.primeFactors ⊆ t := fun ℓ hℓ =>
    Finset.mem_filter.mpr ⟨Nat.primeFactors_mono (Nat.gcd_dvd_left _ _) hE.ne' hℓ, hsmall ℓ hℓ⟩
  have hw_nn (ℓ : ℕ) (hℓ : ℓ ∈ t) : 0 ≤ w ℓ := by
    apply Finset.sum_nonneg
    intro k _
    split_ifs
    · exact Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hℓ).1).one_lt.le)
    · rfl
  have hw (ℓ : ℕ) (hℓ : ℓ ∈ g.primeFactors) :
      (g.factorization ℓ : ℝ) * Real.log ℓ / 8 ≤ w ℓ := by
    have hℓP := Nat.prime_of_mem_primeFactors hℓ
    have hℓ₀ : 0 < (ℓ : ℝ) := by exact_mod_cast hℓP.pos
    let k := min (g.factorization ℓ) (cappedExponent ℓ Z)
    have hsum : (k : ℝ) * Real.log ℓ ≤ w ℓ := by
      have hs : (Finset.range k) ⊆ Finset.range (cappedExponent ℓ Z) :=
        Finset.range_mono (min_le_right _ _)
      calc
        _ = ∑ j ∈ Finset.range k, (if ℓ ^ (j + 1) ∣ p - 1 then Real.log ℓ else 0) := by
          trans ∑ _ ∈ Finset.range k, Real.log ℓ
          · simp [nsmul_eq_mul]
          refine Finset.sum_congr rfl fun j hj => ?_
          have hj' : j + 1 ≤ g.factorization ℓ :=
            (Nat.succ_le_of_lt (Finset.mem_range.mp hj)).trans (min_le_left _ _)
          have hd := ((hℓP.pow_dvd_iff_le_factorization hgn).mpr hj').trans (Nat.gcd_dvd_right E (p - 1))
          simp [hd]
        _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hs (fun j _ _ => by
          split_ifs
          · exact Real.log_nonneg (by exact_mod_cast hℓP.one_lt.le)
          · rfl)
    apply le_trans _ hsum
    by_cases hc : g.factorization ℓ ≤ cappedExponent ℓ Z
    · rw [show k = g.factorization ℓ from min_eq_left hc]
      have hnn : 0 ≤ (g.factorization ℓ : ℝ) * Real.log ℓ :=
        mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by exact_mod_cast hℓP.one_lt.le))
      linarith
    · rw [show k = cappedExponent ℓ Z from min_eq_right (le_of_not_ge hc)]
      have h₁ := cappedExponent_lower hℓP hZ (hsmall ℓ hℓ)
      have hd := ((hℓP.pow_dvd_iff_le_factorization hgn).mpr le_rfl).trans (Nat.gcd_dvd_right E (p - 1))
      have hbound : (ℓ : ℝ) ^ g.factorization ℓ ≤ 2 * Z := by
        apply le_trans _ hpZ
        exact_mod_cast (Nat.le_of_dvd (Nat.pos_of_ne_zero hpn) hd).trans (Nat.sub_le _ _)
      have h₂ := Real.log_le_log (pow_pos hℓ₀ _) hbound
      rw [Real.log_pow, Real.log_mul (by norm_num) hZ₀.ne'] at h₂
      have h₃ := Real.log_le_log (by norm_num : 0 < (2 : ℝ)) hZ
      linarith
  change Real.log g / 8 ≤ ∑ ℓ ∈ t, w ℓ
  rw [nat_log_eq_sum_primeFactors, Finset.sum_div]
  exact (Finset.sum_le_sum hw).trans (Finset.sum_le_sum_of_subset_of_nonneg hsubset
    (fun ℓ hℓ _ => hw_nn ℓ hℓ))

theorem cappedExponent_pow_le_sqrt {ℓ : ℕ} (hℓ : ℓ.Prime) {Z : ℝ} (hZ : 2 ≤ Z)
    {k : ℕ} (hk : k < cappedExponent ℓ Z) : (ℓ : ℝ) ^ (k + 1) ≤ Real.sqrt Z := by
  have hsq : 1 ≤ Real.sqrt Z := (Real.le_sqrt (by norm_num) (by linarith)).mpr (by linarith)
  have hfl := Nat.le_floor (show (1 : ℝ) ≤ Real.sqrt Z from hsq)
  have hb := Nat.pow_log_le_self ℓ (show ⌊Real.sqrt Z⌋₊ ≠ 0 from (zero_lt_one.trans_le hfl).ne')
  have h : ℓ ^ (k + 1) ≤ ⌊Real.sqrt Z⌋₊ :=
    (Nat.pow_le_pow_right hℓ.pos (Nat.succ_le_of_lt hk)).trans hb
  exact (by exact_mod_cast h : (ℓ : ℝ) ^ (k + 1) ≤ (⌊Real.sqrt Z⌋₊ : ℝ)).trans
    (Nat.floor_le (Real.sqrt_nonneg _))

theorem reciprocal_power_sum_le {ℓ : ℕ} (hℓ : ℓ.Prime) (N : ℕ) :
    (∑ k ∈ Finset.range N, 1 / (ℓ : ℝ) ^ (k + 1)) ≤ 1 / ((ℓ : ℝ) - 1) := by
  have hℓ₁ : 1 < (ℓ : ℝ) := by exact_mod_cast hℓ.one_lt
  have hℓ₀ := zero_lt_one.trans hℓ₁
  let x := (ℓ : ℝ)⁻¹
  have hx₀ : 0 ≤ x := inv_nonneg.mpr hℓ₀.le
  have hx₁ : x < 1 := inv_lt_one_of_one_lt₀ hℓ₁
  have heq (k : ℕ) : 1 / (ℓ : ℝ) ^ (k + 1) = x * x ^ k := by
    rw [one_div, ← inv_pow, pow_succ']
  simp_rw [heq]
  rw [← Finset.mul_sum]
  have hsum := (summable_geometric_of_lt_one hx₀ hx₁).sum_le_tsum (Finset.range N)
    (fun k _ => pow_nonneg hx₀ k)
  rw [tsum_geometric_of_lt_one hx₀ hx₁] at hsum
  refine (mul_le_mul_of_nonneg_left hsum hx₀).trans_eq ?_
  have hne : 1 - x ≠ 0 := (sub_pos.mpr hx₁).ne'
  have hne' : (ℓ : ℝ) - 1 ≠ 0 := (sub_pos.mpr hℓ₁).ne'
  field_simp [hne, hne']
  dsimp [x]
  field_simp [hℓ₀.ne']

theorem truncatedCommonLog_average (E : ℕ) {Z : ℝ} (hZ : 2 ≤ Z)
    (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime ∧ Z < p ∧ (p : ℝ) ≤ 2 * Z) :
    (∑ p ∈ s, (1 / (p : ℝ)) * truncatedCommonLog E Z p) ≤
      (8 / Real.log Z) * primeFactorLogWeight E := by
  let t := E.primeFactors.filter (fun ℓ : ℕ => (ℓ : ℝ) ≤ Z ^ (1 / 4 : ℝ))
  have hlog : 0 < Real.log Z := Real.log_pos (by linarith)
  have h₈ : 0 ≤ 8 / Real.log Z := by positivity
  have hℓnn (ℓ : ℕ) (hℓ : ℓ ∈ E.primeFactors) : 0 ≤ Real.log ℓ / ((ℓ : ℝ) - 1) := by
    have h : (1 : ℝ) ≤ ℓ := by exact_mod_cast (Nat.prime_of_mem_primeFactors hℓ).one_lt.le
    exact div_nonneg (Real.log_nonneg h) (sub_nonneg.mpr h)
  change (∑ p ∈ s, (1 / (p : ℝ)) * ∑ ℓ ∈ t, ∑ k ∈ Finset.range (cappedExponent ℓ Z),
      if ℓ ^ (k + 1) ∣ p - 1 then Real.log ℓ else 0) ≤ _
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  calc
    _ ≤ ∑ ℓ ∈ t, (8 / Real.log Z) * (Real.log ℓ / ((ℓ : ℝ) - 1)) := by
      apply Finset.sum_le_sum
      intro ℓ hℓ
      have hℓP := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hℓ).1
      have hℓlog : 0 ≤ Real.log ℓ := Real.log_nonneg (by exact_mod_cast hℓP.one_lt.le)
      rw [Finset.sum_comm]
      have hk (k : ℕ) (hk : k ∈ Finset.range (cappedExponent ℓ Z)) :
          (∑ p ∈ s, (1 / (p : ℝ)) * (if ℓ ^ (k + 1) ∣ p - 1 then Real.log ℓ else 0)) ≤
            (8 / Real.log Z * Real.log ℓ) * (1 / (ℓ : ℝ) ^ (k + 1)) := by
        let d := ℓ ^ (k + 1)
        have hap := primeAP_reciprocal_small_modulus (d := d) ⟨ℓ, k + 1, hℓP, rfl⟩
          (by linarith : 1 < Z) (by
            change ((ℓ ^ (k + 1) : ℕ) : ℝ) ≤ _
            rw [Nat.cast_pow]
            exact cappedExponent_pow_le_sqrt hℓP hZ (Finset.mem_range.mp hk))
          (s := s.filter fun p => d ∣ p - 1) (fun p hp => by
            obtain ⟨hps, hpd⟩ := Finset.mem_filter.mp hp
            obtain ⟨hpP, hpZ₁, hpZ₂⟩ := hs p hps
            exact ⟨hpP, ((Nat.modEq_iff_dvd' hpP.one_lt.le).mpr hpd).symm, hpZ₁, hpZ₂⟩)
        calc
          _ = (∑ p ∈ s.filter (fun p => d ∣ p - 1), 1 / (p : ℝ)) * Real.log ℓ := by
            rw [Finset.sum_mul, Finset.sum_filter]
            refine Finset.sum_congr rfl fun p _ => ?_
            by_cases h : d ∣ p - 1 <;> simp [d] at h ⊢
          _ ≤ (8 / ((d : ℝ) * Real.log Z)) * Real.log ℓ :=
            mul_le_mul_of_nonneg_right hap hℓlog
          _ = _ := by
            change (8 / (((ℓ ^ (k + 1) : ℕ) : ℝ) * Real.log Z)) * Real.log ℓ = _
            rw [Nat.cast_pow]
            ring
      apply (Finset.sum_le_sum hk).trans
      rw [← Finset.mul_sum]
      exact (mul_le_mul_of_nonneg_left (reciprocal_power_sum_le hℓP _) (mul_nonneg h₈ hℓlog)).trans_eq (by ring)
    _ ≤ _ := by
      rw [← Finset.mul_sum, primeFactorLogWeight]
      exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.filter_subset _ _) (fun ℓ hℓ _ => hℓnn ℓ hℓ)) h₈

end Cubic169.Orders

end
end

section

/-! Reciprocal bounds for primes whose predecessor shares a large divisor with the exponent. -/

noncomputable section
open scoped Classical BigOperators

namespace Cubic169.Orders

theorem sum_primeFactors_log_le {E : ℕ} (hE : 0 < E) :
    (∑ ℓ ∈ E.primeFactors, Real.log ℓ) ≤ Real.log E := by
  have hp : ∀ ℓ ∈ E.primeFactors, (ℓ : ℝ) ≠ 0 := fun ℓ hℓ => by
    exact_mod_cast (Nat.prime_of_mem_primeFactors hℓ).ne_zero
  rw [← Real.log_prod hp, ← Nat.cast_prod]
  apply Real.log_le_log (by exact_mod_cast Finset.prod_pos fun ℓ hℓ => (Nat.prime_of_mem_primeFactors hℓ).pos)
  exact_mod_cast Nat.le_of_dvd hE (Nat.prod_primeFactors_dvd E)

theorem primeFactors_card_le_log {E : ℕ} (hE : 0 < E) :
    (E.primeFactors.card : ℝ) ≤ Real.log E / Real.log 2 := by
  apply (le_div_iff₀ (Real.log_pos (by norm_num))).mpr
  rw [← nsmul_eq_mul, ← Finset.sum_const]
  exact (Finset.sum_le_sum fun ℓ hℓ => Real.log_le_log (by norm_num)
    (by exact_mod_cast (Nat.prime_of_mem_primeFactors hℓ).two_le)).trans (sum_primeFactors_log_le hE)

theorem primes_log_le_of_bound {s : Finset ℕ} {x : ℝ} (hx : 0 ≤ x)
    (hs : ∀ p ∈ s, p.Prime ∧ (p : ℝ) ≤ x) :
    (∑ p ∈ s, Real.log p) ≤ Real.log 4 * x := by
  have hsub : s ⊆ Nat.primesLE ⌊x⌋₊ := fun p hp =>
    Nat.mem_primesLE.mpr ⟨Nat.le_floor (hs p hp).2, (hs p hp).1⟩
  apply (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun p hp _ =>
    Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primesLE hp).one_lt.le))).trans
  rw [← Chebyshev.theta_eq_sum_primesLE_log, ← Chebyshev.theta_eq_theta_coe_floor]
  exact Chebyshev.theta_le_log4_mul_x hx

theorem primes_logDiv_le_of_bound {s : Finset ℕ} {x : ℝ} (hx : 1 ≤ x)
    (hs : ∀ p ∈ s, p.Prime ∧ (p : ℝ) ≤ x) :
    (∑ p ∈ s, Real.log p / (p : ℝ)) ≤
      2 * Real.log 4 * (1 + Real.log x / Real.log 2) := by
  let N := ⌈Real.log x / Real.log 2⌉₊
  have hN : x ≤ dyadicPoint 1 N := by
    exact_mod_cast dyadicPoint_nat_log_cover hx 1 (by decide)
  have hlog₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog₄ : 0 < Real.log 4 := Real.log_pos (by norm_num)
  rw [sum_dyadic_of_window s (fun p => (p : ℝ)) (fun p => Real.log p / (p : ℝ))
    (by norm_num : (0 : ℝ) ≤ 1) N (fun p hp => ⟨by exact_mod_cast (hs p hp).1.one_lt, (hs p hp).2.trans hN⟩)]
  have hband (j : ℕ) :
      (∑ p ∈ dyadicBand s (fun p => (p : ℝ)) (dyadicPoint 1 j), Real.log p / (p : ℝ)) ≤ 2 * Real.log 4 := by
    let z := dyadicPoint 1 j
    have hz : 0 < z := dyadicPoint_pos zero_lt_one j
    let t := dyadicBand s (fun p => (p : ℝ)) z
    change (∑ p ∈ t, Real.log p / (p : ℝ)) ≤ _
    calc
      _ ≤ ∑ p ∈ t, Real.log p / z := by
        refine Finset.sum_le_sum fun p hp => ?_
        have h := mem_dyadicBand.mp hp
        exact div_le_div_of_nonneg_left (Real.log_nonneg (by exact_mod_cast (hs p h.1).1.one_lt.le)) hz h.2.1.le
      _ = (∑ p ∈ t, Real.log p) / z := (Finset.sum_div _ _ _).symm
      _ ≤ (Real.log 4 * (2 * z)) / z :=
        div_le_div_of_nonneg_right (primes_log_le_of_bound (by positivity) (fun p hp =>
          ⟨(hs p (mem_dyadicBand.mp hp).1).1, (mem_dyadicBand.mp hp).2.2⟩)) hz.le
      _ = _ := by field_simp
  apply (Finset.sum_le_sum (fun j _ => hband j)).trans
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hc := (Nat.ceil_lt_add_one (div_nonneg (Real.log_nonneg hx) hlog₂.le)).le
  have hm := mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ (2 : ℝ) * Real.log 4)
  change (N : ℝ) * _ ≤ _
  linarith

theorem primeFactorLogWeight_le {E : ℕ} (hE : 0 < E) {x : ℝ} (hx : 1 ≤ x) :
    primeFactorLogWeight E ≤ 4 * Real.log 4 * (1 + Real.log x / Real.log 2) + 2 * Real.log E / x := by
  let w (ℓ : ℕ) := Real.log ℓ / ((ℓ : ℝ) - 1)
  unfold primeFactorLogWeight
  change (∑ ℓ ∈ E.primeFactors, w ℓ) ≤ _
  rw [← Finset.sum_filter_add_sum_filter_not E.primeFactors (fun ℓ : ℕ => (ℓ : ℝ) ≤ x)]
  have hsmall : (∑ ℓ ∈ E.primeFactors.filter (fun ℓ : ℕ => (ℓ : ℝ) ≤ x), w ℓ) ≤
      4 * Real.log 4 * (1 + Real.log x / Real.log 2) := by
    let t := E.primeFactors.filter (fun ℓ : ℕ => (ℓ : ℝ) ≤ x)
    change (∑ ℓ ∈ t, w ℓ) ≤ _
    calc
      _ ≤ ∑ ℓ ∈ t, 2 * (Real.log ℓ / (ℓ : ℝ)) := by
        refine Finset.sum_le_sum fun ℓ hℓ => ?_
        have h₂ : (2 : ℝ) ≤ ℓ := by
          exact_mod_cast (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hℓ).1).two_le
        have h₁ : 0 < (ℓ : ℝ) - 1 := by linarith
        have h₀ : 0 < (ℓ : ℝ) := by linarith
        dsimp only [w]
        rw [← mul_div_assoc, div_le_div_iff₀ h₁ h₀]
        nlinarith [mul_nonneg (Real.log_nonneg (show 1 ≤ (ℓ : ℝ) by linarith)) (show 0 ≤ (ℓ : ℝ) - 2 by linarith)]
      _ ≤ 2 * (2 * Real.log 4 * (1 + Real.log x / Real.log 2)) := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (primes_logDiv_le_of_bound hx (fun ℓ hℓ =>
          ⟨Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hℓ).1, (Finset.mem_filter.mp hℓ).2⟩)) (by norm_num)
      _ = _ := by ring
  have hbig : (∑ ℓ ∈ E.primeFactors.filter (fun ℓ : ℕ => ¬ ((ℓ : ℝ) ≤ x)), w ℓ) ≤
      2 * Real.log E / x := by
    let t := E.primeFactors.filter (fun ℓ : ℕ => ¬ ((ℓ : ℝ) ≤ x))
    have hx₀ := zero_lt_one.trans_le hx
    change (∑ ℓ ∈ t, w ℓ) ≤ _
    calc
      _ ≤ ∑ ℓ ∈ t, (2 / x) * Real.log ℓ := by
        refine Finset.sum_le_sum fun ℓ hℓ => ?_
        obtain ⟨hℓP, hℓx⟩ := Finset.mem_filter.mp hℓ
        have h₂ : (2 : ℝ) ≤ ℓ := by exact_mod_cast (Nat.prime_of_mem_primeFactors hℓP).two_le
        have h₀ : 0 < (ℓ : ℝ) - 1 := by linarith
        have hln : 0 ≤ Real.log ℓ := Real.log_nonneg (by linarith)
        dsimp only [w]
        rw [div_mul_eq_mul_div, div_le_div_iff₀ h₀ hx₀]
        nlinarith [mul_nonneg hln (show 0 ≤ 2 * ((ℓ : ℝ) - 1) - x by linarith [lt_of_not_ge hℓx])]
      _ ≤ (2 / x) * Real.log E := by
        rw [← Finset.mul_sum]
        refine mul_le_mul_of_nonneg_left ((Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.filter_subset _ _) (fun ℓ hℓ _ => Real.log_nonneg
            (by exact_mod_cast (Nat.prime_of_mem_primeFactors hℓ).one_lt.le))).trans
            (sum_primeFactors_log_le hE)) (by positivity)
      _ = _ := by ring
  exact add_le_add hsmall hbig

theorem reciprocal_dvd_predecessor_le {s : Finset ℕ} {d : ℕ} (hd : 0 < d) {Z : ℝ} (hZ : 0 < Z)
    (hs : ∀ p ∈ s, 1 < p ∧ d ∣ p - 1 ∧ Z < p ∧ (p : ℝ) ≤ 2 * Z) :
    (∑ p ∈ s, 1 / (p : ℝ)) ≤ 2 / (d : ℝ) := by
  let f (p : ℕ) := (p - 1) / d
  have hd₀ : 0 < (d : ℝ) := by exact_mod_cast hd
  have hmul (p : ℕ) (hp : p ∈ s) : d * f p = p - 1 := by
    rw [mul_comm]
    exact Nat.div_mul_cancel (hs p hp).2.1
  have hfi : (s : Set ℕ).InjOn f := by
    intro p hp q hq h
    have hf : p - 1 = q - 1 := by rw [← hmul p hp, ← hmul q hq, h]
    have hp₀ := (hs p hp).1
    have hq₀ := (hs q hq).1
    omega
  have hc : (s.card : ℝ) ≤ 2 * Z / (d : ℝ) := by
    rw [← Finset.card_image_of_injOn hfi]
    refine (natural_card_bounded (s := s.image f) (z := 2 * Z / (d : ℝ)) ?_).trans_eq
      (max_eq_right (by positivity))
    intro q hq
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
    constructor
    · have hp₀ := (hs p hp).1
      by_contra! hf
      have hzero := hmul p hp
      rw [Nat.le_zero.mp hf, mul_zero] at hzero
      omega
    · apply (le_div_iff₀ hd₀).mpr
      have hle : d * f p ≤ p := (hmul p hp).trans_le (Nat.sub_le _ _)
      rw [mul_comm]
      exact (by exact_mod_cast hle : (d : ℝ) * (f p : ℝ) ≤ (p : ℝ)).trans (hs p hp).2.2.2
  exact (finite_reciprocal_le s (fun p => (p : ℝ)) hZ (fun p hp => (hs p hp).2.2.1.le) hc).trans_eq
    (by field_simp [hZ.ne'])

theorem large_common_prime_mass {s : Finset ℕ} {E : ℕ} (hE : 0 < E) {Z : ℝ} (hZ : 2 ≤ Z)
    (hs : ∀ p ∈ s, p.Prime ∧ Z < p ∧ (p : ℝ) ≤ 2 * Z ∧
      ∃ ℓ ∈ E.primeFactors, Z ^ (1 / 4 : ℝ) < (ℓ : ℝ) ∧ ℓ ∣ p - 1) :
    (∑ p ∈ s, 1 / (p : ℝ)) ≤ (2 * Real.log E / Real.log 2) * Z ^ (-(1 / 4 : ℝ)) := by
  let r (p ℓ : ℕ) := Z ^ (1 / 4 : ℝ) < (ℓ : ℝ) ∧ ℓ ∣ p - 1
  have hZ₀ : 0 < Z := by linarith
  have hZq := Real.rpow_pos_of_pos hZ₀ (1 / 4 : ℝ)
  have hb (ℓ : ℕ) (hℓ : ℓ ∈ E.primeFactors) :
      (∑ p ∈ s.filter (fun p => r p ℓ), 1 / (p : ℝ)) ≤ 2 * Z ^ (-(1 / 4 : ℝ)) := by
    by_cases hlZ : Z ^ (1 / 4 : ℝ) < (ℓ : ℝ)
    · have hr := reciprocal_dvd_predecessor_le (Nat.prime_of_mem_primeFactors hℓ).pos hZ₀
        (s := s.filter (fun p => r p ℓ)) (fun p hp => by
          obtain ⟨hp', hpr⟩ := Finset.mem_filter.mp hp
          obtain ⟨hpP, hpZ, hpZ', _⟩ := hs p hp'
          exact ⟨hpP.one_lt, hpr.2, hpZ, hpZ'⟩)
      apply hr.trans
      rw [Real.rpow_neg hZ₀.le, ← div_eq_mul_inv]
      exact div_le_div_of_nonneg_left (by norm_num) hZq hlZ.le
    · rw [Finset.filter_false_of_mem (fun p _ h => hlZ (show r p ℓ from h).1), Finset.sum_empty]
      positivity
  calc
    _ ≤ ∑ ℓ ∈ E.primeFactors, ∑ p ∈ s.filter (fun p => r p ℓ), 1 / (p : ℝ) :=
      sum_le_sum_cover s _ r (fun p => 1 / (p : ℝ)) (fun _ _ => by positivity) (fun p hp => (hs p hp).2.2.2)
    _ ≤ ∑ ℓ ∈ E.primeFactors, 2 * Z ^ (-(1 / 4 : ℝ)) := Finset.sum_le_sum hb
    _ ≤ _ := by
      rw [Finset.sum_const, nsmul_eq_mul]
      exact (mul_le_mul_of_nonneg_right (primeFactors_card_le_log hE)
        (by positivity : 0 ≤ (2 : ℝ) * Z ^ (-(1 / 4 : ℝ)))).trans_eq (by ring)

theorem small_common_primes_mass {s : Finset ℕ} {E : ℕ} (hE : 0 < E) {Z : ℝ} (hZ : 2 ≤ Z)
    {γ : ℝ} (hγ : 0 < γ)
    (hs : ∀ p ∈ s, p.Prime ∧ Z < p ∧ (p : ℝ) ≤ 2 * Z ∧
      Z ^ γ ≤ (Nat.gcd E (p - 1) : ℝ) ∧
      ∀ ℓ ∈ (Nat.gcd E (p - 1)).primeFactors, (ℓ : ℝ) ≤ Z ^ (1 / 4 : ℝ)) :
    (∑ p ∈ s, 1 / (p : ℝ)) ≤ 64 / γ * primeFactorLogWeight E / (Real.log Z) ^ 2 := by
  have hZ₀ : 0 < Z := by linarith
  have hlog : 0 < Real.log Z := Real.log_pos (by linarith)
  have hscale : 0 < γ * Real.log Z / 8 := by positivity
  have hw (p : ℕ) (hp : p ∈ s) : γ * Real.log Z / 8 ≤ truncatedCommonLog E Z p := by
    obtain ⟨hpP, _, hpZ, hg, hsmall⟩ := hs p hp
    have hh := Real.log_le_log (Real.rpow_pos_of_pos hZ₀ γ) hg
    rw [Real.log_rpow hZ₀] at hh
    exact (div_le_div_of_nonneg_right hh (by norm_num)).trans (truncatedCommonLog_lower hE hpP.one_lt hZ hpZ hsmall)
  have hmean := truncatedCommonLog_average E hZ s (fun p hp => ⟨(hs p hp).1, (hs p hp).2.1, (hs p hp).2.2.1⟩)
  calc
    _ = (∑ p ∈ s, 1 / (p : ℝ) * (γ * Real.log Z / 8)) / (γ * Real.log Z / 8) := by
      rw [← Finset.sum_mul, mul_div_cancel_right₀ _ hscale.ne']
    _ ≤ ((8 / Real.log Z) * primeFactorLogWeight E) / (γ * Real.log Z / 8) := by
      apply div_le_div_of_nonneg_right _ hscale.le
      exact (Finset.sum_le_sum fun p hp => mul_le_mul_of_nonneg_left (hw p hp) (by positivity)).trans hmean
    _ = _ := by ring

theorem common_divisor_mass {s : Finset ℕ} {E : ℕ} (hE : 0 < E) {Z : ℝ} (hZ : 2 ≤ Z)
    {γ : ℝ} (hγ : 0 < γ)
    (hs : ∀ p ∈ s, p.Prime ∧ Z < p ∧ (p : ℝ) ≤ 2 * Z ∧ Z ^ γ ≤ (Nat.gcd E (p - 1) : ℝ)) :
    (∑ p ∈ s, 1 / (p : ℝ)) ≤
      (2 * Real.log E / Real.log 2) * Z ^ (-(1 / 4 : ℝ)) +
      64 / γ * primeFactorLogWeight E / (Real.log Z) ^ 2 := by
  let large (p : ℕ) := ∃ ℓ ∈ E.primeFactors, Z ^ (1 / 4 : ℝ) < (ℓ : ℝ) ∧ ℓ ∣ p - 1
  rw [← Finset.sum_filter_add_sum_filter_not s large]
  refine add_le_add (large_common_prime_mass hE hZ ?_) (small_common_primes_mass hE hZ hγ ?_)
  · intro p hp
    obtain ⟨hp', hpLarge⟩ := Finset.mem_filter.mp hp
    obtain ⟨hpP, hpZ, hpZ', _⟩ := hs p hp'
    exact ⟨hpP, hpZ, hpZ', hpLarge⟩
  · intro p hp
    obtain ⟨hp', hpSmall⟩ := Finset.mem_filter.mp hp
    obtain ⟨hpP, hpZ, hpZ', hdiv⟩ := hs p hp'
    refine ⟨hpP, hpZ, hpZ', hdiv, fun ℓ hℓ => le_of_not_gt ?_⟩
    intro hℓZ
    have hEℓ := Nat.primeFactors_mono (Nat.gcd_dvd_left E (p - 1)) hE.ne' hℓ
    have hd := (Nat.dvd_of_mem_primeFactors hℓ).trans (Nat.gcd_dvd_right E (p - 1))
    exact hpSmall ⟨ℓ, hEℓ, hℓZ, hd⟩

end Cubic169.Orders

end
end

section

/-! Uniform reciprocal tails for degree-one primes of small powered unit order. -/

noncomputable section
open scoped Classical BigOperators

namespace Cubic169.Orders

open Cubic169.Field Cubic169.Fejer

theorem poweredOrder_mul_gcd (E : ℕ) (I : Ideal O) (hI : I.IsPrime) (hI₀ : I ≠ ⊥) :
    poweredOrder E I * Nat.gcd (residueOrder I) E = residueOrder I := by
  rw [poweredOrder_formula E I hI hI₀]
  exact Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)

theorem small_powered_order_large_common_divisor {E : ℕ} (hE : 0 < E)
    (I : Ideal O) (hI : I.IsPrime) (hI₀ : I ≠ ⊥) {Z ζ : ℝ} (hZ : 2 ≤ Z)
    (hζ₀ : 0 ≤ ζ) (hζ : ζ ≤ 1 / 20) (hP : (I.absNorm : ℝ) ≤ 2 * Z)
    (hn : Z ^ (1 / 3 : ℝ) < (residueOrder I : ℝ))
    (h : (poweredOrder E I : ℝ) ≤ (I.absNorm : ℝ) ^ ζ) :
    Z ^ (1 / 5 : ℝ) ≤ (Nat.gcd E (I.absNorm - 1) : ℝ) := by
  have hn₀ : 0 ≤ Z := by linarith
  have hn₁ : 1 ≤ Z := by linarith
  have hZsq : 2 * Z ≤ Z ^ 2 := by nlinarith
  have hh : (poweredOrder E I : ℝ) ≤ Z ^ (1 / 10 : ℝ) := by
    calc
      _ ≤ (I.absNorm : ℝ) ^ ζ := h
      _ ≤ (Z ^ (2 : ℕ)) ^ ζ := Real.rpow_le_rpow (Nat.cast_nonneg _) (hP.trans hZsq) hζ₀
      _ = Z ^ ((2 : ℝ) * ζ) := by simpa using (Real.rpow_natCast_mul hn₀ 2 ζ).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hn₁ (by linarith)
  have hd : Nat.gcd (residueOrder I) E ∣ Nat.gcd E (I.absNorm - 1) :=
    Nat.dvd_gcd (Nat.gcd_dvd_right _ _) ((Nat.gcd_dvd_left _ _).trans (residueOrder_dvd I hI hI₀))
  have hdle : (Nat.gcd (residueOrder I) E : ℝ) ≤ (Nat.gcd E (I.absNorm - 1) : ℝ) := by
    exact_mod_cast Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ hE) hd
  have hmul : (poweredOrder E I : ℝ) * (Nat.gcd (residueOrder I) E : ℝ) = (residueOrder I : ℝ) := by
    exact_mod_cast poweredOrder_mul_gcd E I hI hI₀
  by_contra! hg
  have H := mul_le_mul hh (hdle.trans hg.le) (Nat.cast_nonneg _)
    (Real.rpow_nonneg hn₀ (1 / 10 : ℝ))
  rw [hmul, ← Real.rpow_add (by linarith : 0 < Z)] at H
  exact hn.not_ge (H.trans (Real.rpow_le_rpow_of_exponent_le hn₁ (by norm_num)))

theorem small_full_order_band_le {s : Finset (Ideal O)} (hs : PrimeFamily s) {Z : ℝ}
    (hZ : 0 < Z) (hsZ : ∀ I ∈ s, Z ≤ I.absNorm)
    (hord : ∀ I ∈ s, (residueOrder I : ℝ) ≤ Z ^ (1 / 3 : ℝ)) :
    (∑ I ∈ s, 1 / (I.absNorm : ℝ)) ≤ 18 * Z ^ (-(1 / 3 : ℝ)) := by
  have hturn (I : Ideal O) (hI : I ∈ s) :
      (orderOf (residueUnit I turn) : ℝ) ≤ Z ^ (1 / 3 : ℝ) := by
    have hn := Nat.le_of_dvd (residueOrder_pos I (hs I hI).1 (hs I hI).2) (orderOf_residue_dvd I turn)
    exact (by exact_mod_cast hn : (orderOf (residueUnit I turn) : ℝ) ≤ residueOrder I).trans (hord I hI)
  apply (smallOrder_reciprocal_le hs hZ (Real.rpow_nonneg hZ.le _) hsZ hturn).trans_eq
  rw [mul_div_assoc, ← Real.rpow_natCast, ← Real.rpow_mul hZ.le]
  congr 1
  calc
    _ = Z ^ ((1 / 3 : ℝ) * 2) / Z ^ (1 : ℝ) := by rw [Real.rpow_one]; norm_num
    _ = _ := by rw [← Real.rpow_sub hZ]; norm_num

theorem small_powered_order_band_le {s : Finset (Ideal O)} {E : ℕ} (hE : 0 < E)
    {Z ζ : ℝ} (hZ : 2 ≤ Z) (hζ₀ : 0 ≤ ζ) (hζ : ζ ≤ 1 / 20)
    (hs : ∀ I ∈ s, I.absNorm.Prime ∧ Z < I.absNorm ∧ (I.absNorm : ℝ) ≤ 2 * Z ∧
      (poweredOrder E I : ℝ) ≤ (I.absNorm : ℝ) ^ ζ) :
    (∑ I ∈ s, 1 / (I.absNorm : ℝ)) ≤
      18 * Z ^ (-(1 / 3 : ℝ)) +
      (6 * Real.log E / Real.log 2) * Z ^ (-(1 / 4 : ℝ)) +
      960 * primeFactorLogWeight E / (Real.log Z) ^ 2 := by
  let small (I : Ideal O) := (residueOrder I : ℝ) ≤ Z ^ (1 / 3 : ℝ)
  rw [← Finset.sum_filter_add_sum_filter_not s small]
  have h₁ := small_full_order_band_le (s := s.filter small)
    (primeFamily_of_degreeOne (fun I hI => (hs I (Finset.mem_filter.mp hI).1).1))
    (by linarith : 0 < Z) (fun I hI => (hs I (Finset.mem_filter.mp hI).1).2.1.le)
    (fun I hI => (Finset.mem_filter.mp hI).2)
  let t := s.filter (fun I => ¬ small I)
  have hp (I : Ideal O) (hI : I ∈ t) : I.absNorm.Prime := (hs I (Finset.mem_filter.mp hI).1).1
  have hfamily := primeFamily_of_degreeOne hp
  have h₂ := degreeOne_weight_le hfamily hp (fun p => 1 / (p : ℝ)) (fun _ => by positivity)
  have h₃ := common_divisor_mass hE hZ (γ := 1 / 5) (by norm_num) (s := t.image Ideal.absNorm)
    (fun p hp' => by
      obtain ⟨I, hI, rfl⟩ := Finset.mem_image.mp hp'
      obtain ⟨hP, hZ₁, hZ₂, hh⟩ := hs I (Finset.mem_filter.mp hI).1
      exact ⟨hP, hZ₁, hZ₂, small_powered_order_large_common_divisor hE I (hfamily I hI).1
        (hfamily I hI).2 hZ hζ₀ hζ hZ₂ (lt_of_not_ge (Finset.mem_filter.mp hI).2) hh⟩)
  have hbig := h₂.trans (mul_le_mul_of_nonneg_left h₃ (by norm_num))
  convert add_le_add h₁ hbig using 1
  ring

theorem sum_dyadic_power_le {X γ : ℝ} (hX : 0 < X) (hγ : 0 < γ) (N : ℕ) :
    (∑ j ∈ Finset.range N, dyadicPoint X j ^ (-γ)) ≤ X ^ (-γ) / (1 - (2 : ℝ) ^ (-γ)) := by
  rw [← tsum_dyadic_rpow_neg hγ hX]
  exact (summable_dyadic_rpow_neg hγ hX).sum_le_tsum _ (fun j _ => dyadic_power_bound hX j)

theorem sum_dyadic_log_inv_sq_le {X : ℝ} (hX : 2 ≤ X) (N : ℕ) :
    (∑ j ∈ Finset.range N, 1 / (Real.log (dyadicPoint X j)) ^ 2) ≤
      2 / (Real.log 2 * Real.log X) := by
  have hX₀ : 0 < X := by linarith
  have hlog : Real.log 2 ≤ Real.log X := Real.log_le_log (by norm_num) hX
  simp_rw [log_dyadicPoint hX₀, mul_comm (_ : ℝ) (Real.log 2)]
  exact sum_linear_inv_sq_le (Real.log_pos (by norm_num)) hlog N

def smallPoweredTailBound (E : ℕ) (X : ℝ) : ℝ :=
  18 * X ^ (-(1 / 3 : ℝ)) / (1 - (2 : ℝ) ^ (-(1 / 3 : ℝ))) +
  (6 * Real.log E / Real.log 2) * X ^ (-(1 / 4 : ℝ)) / (1 - (2 : ℝ) ^ (-(1 / 4 : ℝ))) +
  1920 * primeFactorLogWeight E / (Real.log 2 * Real.log X)

theorem small_powered_order_tail {s : Finset (Ideal O)} {E : ℕ} (hE : 0 < E)
    {X ζ : ℝ} (hX : 2 ≤ X) (hζ₀ : 0 ≤ ζ) (hζ : ζ ≤ 1 / 20)
    (hs : ∀ I ∈ s, I.absNorm.Prime ∧ X < I.absNorm ∧ (poweredOrder E I : ℝ) ≤ (I.absNorm : ℝ) ^ ζ) :
    (∑ I ∈ s, 1 / (I.absNorm : ℝ)) ≤ smallPoweredTailBound E X := by
  have hX₀ : 0 < X := by linarith
  have h₆ : 0 ≤ 6 * Real.log E / Real.log 2 :=
    div_nonneg (mul_nonneg (by norm_num) (Real.log_nonneg (by exact_mod_cast hE))) (Real.log_pos (by norm_num)).le
  have h₉ : 0 ≤ 960 * primeFactorLogWeight E := mul_nonneg (by norm_num) (primeFactorLogWeight_nonneg _)
  obtain ⟨N, hN⟩ := exists_dyadicPoint_ge s (fun I => (I.absNorm : ℝ)) hX₀
  rw [sum_dyadic_of_window s (fun I => (I.absNorm : ℝ)) (fun I => 1 / (I.absNorm : ℝ)) hX₀.le N
    (fun I hI => ⟨(hs I hI).2.1, hN I hI⟩)]
  have hband (j : ℕ) :
      (∑ I ∈ dyadicBand s (fun I => (I.absNorm : ℝ)) (dyadicPoint X j), 1 / (I.absNorm : ℝ)) ≤
        18 * dyadicPoint X j ^ (-(1 / 3 : ℝ)) +
        (6 * Real.log E / Real.log 2) * dyadicPoint X j ^ (-(1 / 4 : ℝ)) +
        960 * primeFactorLogWeight E / (Real.log (dyadicPoint X j)) ^ 2 :=
    small_powered_order_band_le hE (hX.trans (dyadicPoint_ge hX₀.le j)) hζ₀ hζ (fun I hI => by
      obtain ⟨hI', hz₁, hz₂⟩ := mem_dyadicBand.mp hI
      exact ⟨(hs I hI').1, hz₁, hz₂, (hs I hI').2.2⟩)
  apply (Finset.sum_le_sum (fun j _ => hband j)).trans
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  simp_rw [div_eq_mul_inv (960 * primeFactorLogWeight E), ← one_div]
  rw [← Finset.mul_sum]
  have h₁ := mul_le_mul_of_nonneg_left (sum_dyadic_power_le hX₀ (γ := 1 / 3) (by norm_num) N)
    (by norm_num : (0 : ℝ) ≤ 18)
  have h₂ := mul_le_mul_of_nonneg_left (sum_dyadic_power_le hX₀ (γ := 1 / 4) (by norm_num) N) h₆
  have h₃ := mul_le_mul_of_nonneg_left (sum_dyadic_log_inv_sq_le hX N) h₉
  exact (add_le_add (add_le_add h₁ h₂) h₃).trans_eq (by unfold smallPoweredTailBound; ring)

end Cubic169.Orders

end
end

section

/-! The reciprocal loss from small nontrivial powered orders can be made arbitrarily small. -/

noncomputable section
open Filter
open scoped Classical BigOperators Topology

namespace Cubic169.Orders

open Cubic169.Field

def progressionLogCoeff (C : ℝ) : ℝ :=
  1 + 4 / Real.log 2 * (1 + Real.log (2 + 1 / Real.log 2) + C)

theorem progressionLogCoeff_nonneg {C : ℝ} (hC : 0 ≤ C) : 0 ≤ progressionLogCoeff C := by
  have hlog₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hf : 0 ≤ Real.log (2 + 1 / Real.log 2) :=
    Real.log_nonneg (by linarith [one_div_pos.mpr hlog₂])
  unfold progressionLogCoeff
  positivity

theorem progressionCoeff_exp_pow_le {R : ℝ} (hR : Real.exp 1 ≤ R) (C : ℕ) :
    progressionCoeff (Real.exp (R ^ C)) ≤ progressionLogCoeff C * Real.log R := by
  have hlogR : 1 ≤ Real.log R := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos _) hR
  have hlog₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hf : 0 ≤ Real.log (2 + 1 / Real.log 2) :=
    Real.log_nonneg (by linarith [one_div_pos.mpr hlog₂])
  have hcoef : 0 ≤ 4 / Real.log 2 * (1 + Real.log (2 + 1 / Real.log 2)) := by positivity
  rw [progressionCoeff, Real.log_exp, Real.log_pow, progressionLogCoeff]
  nlinarith [mul_nonneg hcoef (sub_nonneg.mpr hlogR)]

def primeFactorLogCoeff (A : ℝ) : ℝ :=
  4 * Real.log 4 * (1 + A / Real.log 2) + 2

theorem primeFactorLogCoeff_nonneg {A : ℝ} (hA : 0 ≤ A) : 0 ≤ primeFactorLogCoeff A := by
  have h₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h₄ : 0 < Real.log 4 := Real.log_pos (by norm_num)
  unfold primeFactorLogCoeff
  positivity

theorem primeFactorLogWeight_le_log {E : ℕ} (hE : 0 < E) {A R : ℝ}
    (hA : 0 ≤ A) (hR : Real.exp 1 ≤ R) (hbound : Real.log E ≤ R ^ A) :
    primeFactorLogWeight E ≤ primeFactorLogCoeff A * Real.log R := by
  have hR₀ : 0 < R := (Real.exp_pos _).trans_le hR
  have hR₁ : 1 ≤ R := (Real.one_le_exp_iff.mpr (by norm_num)).trans hR
  have hRlog : 1 ≤ Real.log R := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos _) hR
  have h₄ : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have h₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hpow₁ : 1 ≤ R ^ A := Real.one_le_rpow hR₁ hA
  apply (primeFactorLogWeight_le hE hpow₁).trans
  have h₁ : 2 * Real.log E / R ^ A ≤ 2 := by
    apply (div_le_iff₀ (Real.rpow_pos_of_pos hR₀ A)).mpr
    linarith
  rw [Real.log_rpow hR₀, primeFactorLogCoeff]
  calc
    _ ≤ 4 * Real.log 4 * (1 + A * Real.log R / Real.log 2) + 2 := add_le_add le_rfl h₁
    _ = (4 * Real.log 4 + 2) + (4 * Real.log 4 * (A / Real.log 2)) * Real.log R := by ring
    _ ≤ (4 * Real.log 4 + 2) * Real.log R + (4 * Real.log 4 * (A / Real.log 2)) * Real.log R := add_le_add_left (le_mul_of_one_le_right (by positivity : 0 ≤ 4 * Real.log 4 + 2) hRlog) _
    _ = _ := by ring

def tailPowerCoeff : ℝ :=
  18 / (1 - (2 : ℝ) ^ (-(1 / 3 : ℝ))) +
    (6 / Real.log 2) / (1 - (2 : ℝ) ^ (-(1 / 4 : ℝ)))

def tailLogCoeff (A : ℝ) : ℝ := 1920 * primeFactorLogCoeff A / Real.log 2

theorem smallPoweredTailBound_le {E : ℕ} (hE : 0 < E) {A R : ℝ}
    (hA : 0 ≤ A) (hR : Real.exp 1 ≤ R) {C : ℕ} (hC : 3 ≤ C)
    (hAC : 4 * (A + 1) ≤ (C : ℝ)) (hbound : Real.log E ≤ R ^ A) :
    smallPoweredTailBound E (R ^ C) ≤ tailPowerCoeff / R + tailLogCoeff A / (C : ℝ) := by
  have hR₀ : 0 < R := (Real.exp_pos _).trans_le hR
  have hR₁ : 1 ≤ R := (Real.one_le_exp_iff.mpr (by norm_num)).trans hR
  have hlogR : 0 < Real.log R := Real.log_pos ((Real.one_lt_exp_iff.mpr (by norm_num)).trans_le hR)
  have hlog₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hC' : (3 : ℝ) ≤ C := by exact_mod_cast hC
  have hC₀ : 0 < (C : ℝ) := by linarith
  have hden₁ : 0 < 1 - (2 : ℝ) ^ (-(1 / 3 : ℝ)) :=
    sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num))
  have hden₂ : 0 < 1 - (2 : ℝ) ^ (-(1 / 4 : ℝ)) :=
    sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num))
  have hinv : 1 / R = R ^ (-1 : ℝ) := by rw [Real.rpow_neg_one, one_div]
  have h₁ : (R ^ C) ^ (-(1 / 3 : ℝ)) ≤ 1 / R := by
    rw [hinv, ← Real.rpow_natCast_mul hR₀.le]
    exact Real.rpow_le_rpow_of_exponent_le hR₁ (by linarith)
  have h₂ : Real.log E * (R ^ C) ^ (-(1 / 4 : ℝ)) ≤ 1 / R := by
    refine (mul_le_mul_of_nonneg_right hbound (Real.rpow_nonneg (pow_nonneg hR₀.le C) _)).trans ?_
    rw [hinv, ← Real.rpow_natCast_mul hR₀.le, ← Real.rpow_add hR₀]
    exact Real.rpow_le_rpow_of_exponent_le hR₁ (by linarith)
  have h₃ := primeFactorLogWeight_le_log hE hA hR hbound
  rw [smallPoweredTailBound, tailPowerCoeff, tailLogCoeff]
  calc
    _ ≤ 18 * (1 / R) / (1 - (2 : ℝ) ^ (-(1 / 3 : ℝ))) +
        (6 / Real.log 2) * (1 / R) / (1 - (2 : ℝ) ^ (-(1 / 4 : ℝ))) +
        1920 * (primeFactorLogCoeff A * Real.log R) / (Real.log 2 * Real.log (R ^ C)) := by
      refine add_le_add (add_le_add ?_ ?_) ?_
      · exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h₁ (by norm_num)) hden₁.le
      · rw [show (6 * Real.log E / Real.log 2) * (R ^ C) ^ (-(1 / 4 : ℝ)) =
            (6 / Real.log 2) * (Real.log E * (R ^ C) ^ (-(1 / 4 : ℝ))) from by ring]
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h₂ (by positivity)) hden₂.le
      · rw [Real.log_pow]
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h₃ (by norm_num)) (by positivity)
    _ = _ := by
      rw [Real.log_pow]
      field_simp [hR₀.ne', hlogR.ne', hlog₂.ne', hC₀.ne', hden₁.ne', hden₂.ne']

theorem moderate_order_loss_le {R E C : ℕ} (hR : Real.exp 1 ≤ (R : ℝ))
    (hC : 2 ≤ C) (hE : 0 < E) (hlcm : Nat.lcmUpto R ∣ E) (s : Finset (Ideal O))
    (hs : ∀ I ∈ s, I.absNorm.Prime ∧ 1 < poweredOrder E I ∧
      (poweredOrder E I : ℝ) ≤ (I.absNorm : ℝ) ^ (1 / (10 * (C : ℝ))) ∧
      (I.absNorm : ℝ) ≤ (R : ℝ) ^ C) :
    (∑ I ∈ s, 1 / (I.absNorm : ℝ)) ≤
      (3 * progressionLogCoeff C) * (Real.log R / (R : ℝ) ^ (9 / 10 : ℝ)) := by
  have hR₀ : 0 < (R : ℝ) := (Real.exp_pos _).trans_le hR
  have hR₁ : 1 ≤ (R : ℝ) := (Real.one_le_exp_iff.mpr (by norm_num)).trans hR
  have hC' : (2 : ℝ) ≤ C := by exact_mod_cast hC
  have hC₀ : 0 < (C : ℝ) := by linarith
  let Y := Real.exp ((R : ℝ) ^ C)
  have hY : Real.exp 1 ≤ Y := Real.exp_le_exp.mpr (one_le_pow₀ hR₁)
  have hpow (I : Ideal O) (hI : I ∈ s) :
      (poweredOrder E I : ℝ) ≤ (R : ℝ) ^ (1 / 10 : ℝ) := by
    refine (hs I hI).2.2.1.trans ((Real.rpow_le_rpow (Nat.cast_nonneg _) (hs I hI).2.2.2
      (by positivity)).trans_eq ?_)
    rw [← Real.rpow_natCast_mul (Nat.cast_nonneg R)]
    rw [show (C : ℝ) * (1 / (10 * (C : ℝ))) = (1 / 10 : ℝ) by field_simp [hC₀.ne']]
  have hmod := moderate_order_reciprocal_le (by exact_mod_cast hR₀ : 0 < R) hE hlcm hY s
    (H := ⌊(R : ℝ) ^ (1 / 10 : ℝ)⌋₊) (fun I hI => by
      have hcut : (R : ℝ) ^ C ≤ Y := by linarith [Real.add_one_le_exp ((R : ℝ) ^ C)]
      exact ⟨(hs I hI).1, (hs I hI).2.1, Nat.le_floor (hpow I hI), (hs I hI).2.2.2.trans hcut⟩)
  apply hmod.trans
  have hfloor := Nat.floor_le (Real.rpow_nonneg hR₀.le (1 / 10 : ℝ))
  have hprog := progressionCoeff_exp_pow_le hR C
  have hprog₀ := progressionCoeff_nonneg hY
  have h₁ := mul_le_mul hfloor hprog hprog₀ (Real.rpow_nonneg hR₀.le (1 / 10 : ℝ))
  calc
    _ ≤ 3 * ((R : ℝ) ^ (1 / 10 : ℝ) * (progressionLogCoeff C * Real.log R)) / (R : ℝ) := by
      rw [mul_assoc]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h₁ (by norm_num)) hR₀.le
    _ = _ := by
      have heq : (R : ℝ) ^ (1 / 10 : ℝ) / (R : ℝ) = 1 / (R : ℝ) ^ (9 / 10 : ℝ) := by
        calc
          _ = (R : ℝ) ^ (1 / 10 : ℝ) / (R : ℝ) ^ (1 : ℝ) := by rw [Real.rpow_one]
          _ = (R : ℝ) ^ (-(9 / 10 : ℝ)) := by rw [← Real.rpow_sub hR₀]; norm_num
          _ = _ := by rw [Real.rpow_neg hR₀.le]; exact (one_div _).symm
      calc
        _ = (3 * progressionLogCoeff C * Real.log R) * ((R : ℝ) ^ (1 / 10 : ℝ) / R) := by ring
        _ = _ := by rw [heq]; ring

theorem poweredOrder_loss_uniform {A : ℝ} (hA : 0 ≤ A) {ε : ℝ} (hε : 0 < ε) :
    ∃ ζ ∈ Set.Ioo (0 : ℝ) 4, ∀ᶠ R : ℕ in atTop,
       ∀ E : ℕ, 0 < E → Nat.lcmUpto R ∣ E → Real.log E ≤ (R : ℝ) ^ A →
       ∀ s : Finset (Ideal O),
         (∀ I ∈ s, I.absNorm.Prime ∧ 1 < poweredOrder E I ∧
           (poweredOrder E I : ℝ) ≤ (I.absNorm : ℝ) ^ ζ) →
       (∑ I ∈ s, 1 / (I.absNorm : ℝ)) ≤ ε := by
  obtain ⟨C, hC⟩ := exists_nat_gt (max 3 (max (4 * (A + 1)) (2 * tailLogCoeff A / ε)))
  have hC₃ : (3 : ℝ) ≤ C := (le_max_left _ _).trans hC.le
  have hAC : 4 * (A + 1) ≤ (C : ℝ) := (le_max_left _ _).trans ((le_max_right _ _).trans hC.le)
  have hCC : (2 : ℝ) * tailLogCoeff A / ε ≤ C := (le_max_right _ _).trans ((le_max_right _ _).trans hC.le)
  have hC₀ : 0 < (C : ℝ) := by linarith
  have hC₃' : 3 ≤ C := by exact_mod_cast hC₃
  have hClog : tailLogCoeff A / (C : ℝ) ≤ ε / 2 := by
    apply (div_le_iff₀ hC₀).mpr
    have hh := (div_le_iff₀ hε).mp hCC
    linarith
  let ζ := (1 : ℝ) / (10 * (C : ℝ))
  have hζ₀ : 0 < ζ := by dsimp [ζ]; positivity
  have hζ : ζ ≤ 1 / 20 := by
    apply (div_le_iff₀ (by positivity : 0 < (10 : ℝ) * C)).mpr
    linarith
  refine ⟨ζ, ⟨hζ₀, hζ.trans_lt (by norm_num)⟩, ?_⟩
  have hlogT := (isLittleO_log_rpow_atTop (r := (9 / 10 : ℝ)) (by norm_num)).tendsto_div_nhds_zero
  have hpowT : Tendsto (fun R : ℝ => tailPowerCoeff / R) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, mul_zero] using (tendsto_inv_atTop_zero : Tendsto (fun R : ℝ => R⁻¹) atTop (𝓝 0)).const_mul tailPowerCoeff
  have ht : Tendsto (fun R : ℕ => 3 * progressionLogCoeff C * (Real.log R / (R : ℝ) ^ (9 / 10 : ℝ)) +
      tailPowerCoeff / (R : ℝ)) atTop (𝓝 0) := by
    have h := ((hlogT.const_mul (3 * progressionLogCoeff C)).add hpowT).comp tendsto_natCast_atTop_atTop
    simpa only [Function.comp_def, mul_zero, add_zero] using h
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (Real.exp 1),
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop 2,
    ht.eventually (ge_mem_nhds (show 0 < ε / 2 by positivity))] with R hR hR₂ hsmall
  intro E hE hlcm hlog s hs
  let near (I : Ideal O) := (I.absNorm : ℝ) ≤ (R : ℝ) ^ C
  rw [← Finset.sum_filter_add_sum_filter_not s near]
  have h₁ := moderate_order_loss_le hR (by omega : 2 ≤ C) hE hlcm (s.filter near) (fun I hI => by
    obtain ⟨hI', hv⟩ := Finset.mem_filter.mp hI
    exact ⟨(hs I hI').1, (hs I hI').2.1, (hs I hI').2.2, hv⟩)
  have hX : (2 : ℝ) ≤ (R : ℝ) ^ C := hR₂.trans (le_self_pow₀ (by linarith) (by omega : C ≠ 0))
  have h₂ := small_powered_order_tail hE hX hζ₀.le hζ (s := s.filter (fun I => ¬ near I)) (fun I hI => by
    obtain ⟨hI', hv⟩ := Finset.mem_filter.mp hI
    exact ⟨(hs I hI').1, lt_of_not_ge hv, (hs I hI').2.2⟩)
  have h₃ := h₂.trans (smallPoweredTailBound_le hE hA hR hC₃' hAC hlog)
  exact (add_le_add h₁ h₃).trans (by linarith [hsmall])

theorem mainModulus_order_loss {ε : ℝ} (hε : 0 < ε) :
    ∃ ζ ∈ Set.Ioo (0 : ℝ) 4, ∀ᶠ R : ℕ in atTop, ∀ s : Finset (Ideal O),
      (∀ I ∈ s, I.absNorm.Prime ∧ I ∉ primesAbove (mainModulus R) ∧
        (poweredOrder (exponent R) I : ℝ) < (I.absNorm : ℝ) ^ ζ) →
      (∑ I ∈ s, 1 / (I.absNorm : ℝ)) ≤ ε := by
  obtain ⟨ζ, hζ, h⟩ := poweredOrder_loss_uniform (A := 2) (by norm_num) hε
  refine ⟨ζ, hζ, ?_⟩
  filter_upwards [h, exponent_log_quadratic] with R hR hlog
  have hd : Nat.lcmUpto R ∣ exponent R := dvd_mul_left _ _
  rw [← Real.rpow_natCast] at hlog
  intro s hs
  have hfamily := primeFamily_of_degreeOne (fun I hI => (hs I hI).1)
  refine hR (exponent R) (exponent_pos R) hd (by simpa using hlog) s (fun I hI => ?_)
  obtain ⟨hP, hM, hsmall⟩ := hs I hI
  have hpos := poweredOrder_pos (exponent R) I (hfamily I hI).1 (hfamily I hI).2
  have hne : poweredOrder (exponent R) I ≠ 1 := fun he =>
    hM ((poweredOrder_exponent_one_iff_mem (hfamily I hI).1 (hfamily I hI).2).mp he)
  exact ⟨hP, by omega, hsmall.le⟩

end Cubic169.Orders

end
end

section

/-! On intervals beyond the exponential cutoff, all but a summable tail of ideals have large order. -/

noncomputable section
open scoped Classical BigOperators

namespace Cubic169.Orders

open Cubic169.Field

theorem poweredOrder_gt_of_large_full_order {E : ℕ} (hE : 0 < E)
    {I : Ideal O} (hI : I.IsPrime) (hI₀ : I ≠ ⊥) {Z : ℝ} (hZ : 0 < Z)
    (hlog : Real.log E ≤ Real.log Z / 12)
    (hord : Z ^ (1 / 3 : ℝ) < (residueOrder I : ℝ)) :
    Z ^ (1 / 4 : ℝ) < (poweredOrder E I : ℝ) := by
  have hg := Nat.le_of_dvd hE (Nat.gcd_dvd_right (residueOrder I) E)
  have hEc : 0 < (E : ℝ) := by exact_mod_cast hE
  have he : (E : ℝ) ≤ Z ^ (1 / 12 : ℝ) := by
    apply (Real.log_le_log_iff hEc (Real.rpow_pos_of_pos hZ _)).mp
    rw [Real.log_rpow hZ]
    linarith
  have hbound : (Nat.gcd (residueOrder I) E : ℝ) ≤ Z ^ (1 / 12 : ℝ) :=
    (by exact_mod_cast hg : (Nat.gcd (residueOrder I) E : ℝ) ≤ E).trans he
  have hmul : (poweredOrder E I : ℝ) * (Nat.gcd (residueOrder I) E : ℝ) = (residueOrder I : ℝ) := by
    exact_mod_cast poweredOrder_mul_gcd E I hI hI₀
  by_contra! h
  have h' := mul_le_mul h hbound (Nat.cast_nonneg _) (Real.rpow_nonneg hZ.le (1 / 4 : ℝ))
  rw [hmul, ← Real.rpow_add hZ] at h'
  norm_num at h'
  exact hord.not_ge h'

theorem small_powered_cutoff_tail {s : Finset (Ideal O)} {E : ℕ} (hE : 0 < E)
    {Y H : ℝ} (hY : 0 < Y) (hlog : Real.log E ≤ Real.log Y / 12)
    (hH : H ≤ Y ^ (1 / 4 : ℝ)) (hs : PrimeFamily s)
    (hP : ∀ I ∈ s, Y < I.absNorm) (hpow : ∀ I ∈ s, (poweredOrder E I : ℝ) ≤ H) :
    (∑ I ∈ s, 1 / (I.absNorm : ℝ)) ≤ 18 * Y ^ (-(1 / 3 : ℝ)) / (1 - (2 : ℝ) ^ (-(1 / 3 : ℝ))) := by
  let γ : ℝ := 1 / 3
  have hγ : 0 < γ := by norm_num [γ]
  have hgeom := summable_dyadic_rpow_neg hγ hY
  refine (sum_dyadic_le_tsum s (fun I => (I.absNorm : ℝ)) (fun I => 1 / (I.absNorm : ℝ))
    hY hP (hgeom.mul_left 18) (fun j => mul_nonneg (by norm_num) (dyadic_power_bound hY j)) ?_).trans_eq ?_
  · intro j
    let Z := dyadicPoint Y j
    let t := dyadicBand s (fun I => (I.absNorm : ℝ)) Z
    have hZY : Y ≤ Z := dyadicPoint_ge hY.le j
    have hZ := hY.trans_le hZY
    have hlog' := hlog.trans (div_le_div_of_nonneg_right (Real.log_le_log hY hZY) (by norm_num))
    have ht : PrimeFamily t := fun I hI => hs I (mem_dyadicBand.mp hI).1
    refine small_full_order_band_le ht hZ (fun I hI => (mem_dyadicBand.mp hI).2.1.le) ?_
    intro I hI
    by_contra! hord
    have hh := poweredOrder_gt_of_large_full_order hE (ht I hI).1 (ht I hI).2 hZ hlog' hord
    have hpow' := (hpow I (mem_dyadicBand.mp hI).1).trans
      (hH.trans (Real.rpow_le_rpow hY.le hZY (by norm_num : (0 : ℝ) ≤ 1 / 4)))
    exact hh.not_ge hpow'
  · rw [tsum_mul_left, tsum_dyadic_rpow_neg hγ hY, mul_div_assoc]

def weightedReciprocal (E : ℕ) (δ : ℝ) (I : Ideal O) : ℝ :=
  (1 / (I.absNorm : ℝ)) * (poweredOrder E I : ℝ) ^ (-δ)

theorem weightedReciprocal_eq {E : ℕ} {δ : ℝ} {I : Ideal O} :
    weightedReciprocal E δ I = 1 / ((I.absNorm : ℝ) * (poweredOrder E I : ℝ) ^ δ) := by
  rw [weightedReciprocal, Real.rpow_neg (Nat.cast_nonneg _)]
  ring

theorem weightedReciprocal_le {E : ℕ} {δ : ℝ} (hδ : 0 ≤ δ) {I : Ideal O} (hI : I.IsPrime) (hI₀ : I ≠ ⊥) :
    weightedReciprocal E δ I ≤ 1 / (I.absNorm : ℝ) := by
  have hp : (1 : ℝ) ≤ poweredOrder E I := by exact_mod_cast poweredOrder_pos E I hI hI₀
  have h := Real.rpow_le_rpow_of_exponent_le hp (neg_nonpos.mpr hδ)
  rw [Real.rpow_zero] at h
  simpa only [weightedReciprocal, mul_one] using mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 1 / (I.absNorm : ℝ))

theorem degreeOne_band_reciprocal_le {s : Finset (Ideal O)} {Z : ℝ} (hZ : 0 < Z)
    (hs : ∀ I ∈ s, I.absNorm.Prime ∧ Z < I.absNorm ∧ (I.absNorm : ℝ) ≤ 2 * Z) :
    (∑ I ∈ s, 1 / (I.absNorm : ℝ)) ≤ 6 := by
  have hp (I : Ideal O) (hI : I ∈ s) := (hs I hI).1
  let t := s.image Ideal.absNorm
  have hband (p : ℕ) (hpt : p ∈ t) : p.Prime ∧ Z < p ∧ (p : ℝ) ≤ 2 * Z := by
    obtain ⟨I, hI, rfl⟩ := Finset.mem_image.mp hpt
    exact hs I hI
  have hcard := natural_card_bounded (s := t) (fun p hp => ⟨(hband p hp).1.pos, (hband p hp).2.2⟩)
  rw [max_eq_right (by positivity)] at hcard
  have hr := finite_reciprocal_le t (fun p => (p : ℝ)) hZ (fun p hpt => (hband p hpt).2.1.le) hcard
  refine (degreeOne_weight_le (primeFamily_of_degreeOne hp) hp (fun p => 1 / (p : ℝ))
    (fun _ => by positivity)).trans ?_
  exact (mul_le_mul_of_nonneg_left hr (by norm_num)).trans_eq (by field_simp [hZ.ne']; norm_num)

theorem weightedReciprocal_band_le {s : Finset (Ideal O)} {E : ℕ} (hE : 0 < E)
    {Z δ : ℝ} (hZ : 0 < Z) (hδ : 0 < δ) (hlog : Real.log E ≤ Real.log Z / 12)
    (hs : ∀ I ∈ s, I.absNorm.Prime ∧ Z < I.absNorm ∧ (I.absNorm : ℝ) ≤ 2 * Z) :
    (∑ I ∈ s, weightedReciprocal E δ I) ≤ 18 * Z ^ (-(1 / 3 : ℝ)) + 6 * Z ^ (-(δ / 4)) := by
  let small (I : Ideal O) := (residueOrder I : ℝ) ≤ Z ^ (1 / 3 : ℝ)
  rw [← Finset.sum_filter_add_sum_filter_not s small]
  let t₁ := s.filter small
  let t₂ := s.filter (fun I => ¬ small I)
  have hfam := primeFamily_of_degreeOne (fun I hI => (hs I hI).1)
  apply add_le_add
  · have h₁ := small_full_order_band_le (s := t₁) (fun I hI => hfam I (Finset.mem_filter.mp hI).1)
      hZ (fun I hI => (hs I (Finset.mem_filter.mp hI).1).2.1.le) (fun I hI => (Finset.mem_filter.mp hI).2)
    exact (Finset.sum_le_sum fun I hI => weightedReciprocal_le hδ.le (hfam I (Finset.mem_filter.mp hI).1).1
      (hfam I (Finset.mem_filter.mp hI).1).2).trans h₁
  · have h₂ := degreeOne_band_reciprocal_le hZ (s := t₂) (fun I hI => hs I (Finset.mem_filter.mp hI).1)
    have hterm (I : Ideal O) (hI : I ∈ t₂) :
        weightedReciprocal E δ I ≤ (1 / (I.absNorm : ℝ)) * Z ^ (-(δ / 4)) := by
      obtain ⟨hI', hn⟩ := Finset.mem_filter.mp hI
      have hh := poweredOrder_gt_of_large_full_order hE (hfam I hI').1 (hfam I hI').2 hZ hlog (lt_of_not_ge hn)
      have hbase := Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hZ (1 / 4 : ℝ)) hh.le (neg_nonpos.mpr hδ.le)
      rw [← Real.rpow_mul hZ.le, show (1 / 4 : ℝ) * (-δ) = -(δ / 4) by ring] at hbase
      exact mul_le_mul_of_nonneg_left hbase (by positivity)
    apply (Finset.sum_le_sum hterm).trans
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right h₂ (Real.rpow_nonneg hZ.le _)

theorem weightedReciprocal_cutoff_tail {s : Finset (Ideal O)} {E : ℕ} (hE : 0 < E)
    {Y δ : ℝ} (hY : 0 < Y) (hδ : 0 < δ) (hlog : Real.log E ≤ Real.log Y / 12)
    (hs : ∀ I ∈ s, I.absNorm.Prime ∧ Y < I.absNorm) :
    (∑ I ∈ s, weightedReciprocal E δ I) ≤
      18 * Y ^ (-(1 / 3 : ℝ)) / (1 - (2 : ℝ) ^ (-(1 / 3 : ℝ))) +
      6 * Y ^ (-(δ / 4)) / (1 - (2 : ℝ) ^ (-(δ / 4))) := by
  obtain ⟨N, hN⟩ := exists_dyadicPoint_ge s (fun I => (I.absNorm : ℝ)) hY
  rw [sum_dyadic_of_window s (fun I => (I.absNorm : ℝ)) (weightedReciprocal E δ) hY.le N
    (fun I hI => ⟨(hs I hI).2, hN I hI⟩)]
  have hband (j : ℕ) :
      (∑ I ∈ dyadicBand s (fun I => (I.absNorm : ℝ)) (dyadicPoint Y j), weightedReciprocal E δ I) ≤
        18 * dyadicPoint Y j ^ (-(1 / 3 : ℝ)) + 6 * dyadicPoint Y j ^ (-(δ / 4)) := by
    have hYZ := dyadicPoint_ge hY.le j
    exact weightedReciprocal_band_le hE (hY.trans_le hYZ) hδ
      (hlog.trans (div_le_div_of_nonneg_right (Real.log_le_log hY hYZ) (by norm_num))) (fun I hI => by
        obtain ⟨hI', h₁, h₂⟩ := mem_dyadicBand.mp hI
        exact ⟨(hs I hI').1, h₁, h₂⟩)
  apply (Finset.sum_le_sum (fun j _ => hband j)).trans
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have h₁ := mul_le_mul_of_nonneg_left (sum_dyadic_power_le hY (γ := 1 / 3) (by norm_num) N)
    (by norm_num : (0 : ℝ) ≤ 18)
  have h₂ := mul_le_mul_of_nonneg_left (sum_dyadic_power_le hY (γ := δ / 4) (by positivity) N)
    (by norm_num : (0 : ℝ) ≤ 6)
  exact (add_le_add h₁ h₂).trans_eq (by ring)

end Cubic169.Orders

end
end

section

/-! Quantitative reciprocal sums for small and weighted powered unit orders. -/

noncomputable section
open Filter
open scoped Classical BigOperators Topology

namespace Cubic169.Orders

open Cubic169.Field

theorem lcm_poweredOrder_one_of_small_norm {R E : ℕ} (hlcm : Nat.lcmUpto R ∣ E)
    {I : Ideal O} (hI : I.IsPrime) (hI₀ : I ≠ ⊥) (hP : I.absNorm ≤ R + 1) :
    poweredOrder E I = 1 := by
  have hp2 := prime_absNorm_ge_two hI hI₀
  have hm := Finset.mem_Icc.mpr (show 1 ≤ I.absNorm - 1 ∧ I.absNorm - 1 ≤ R from by omega)
  exact poweredOrder_one_when_card_sub_one_dvd E hI hI₀
    ((Finset.dvd_lcm (f := id) hm).trans hlcm)

theorem exp_cutoff_log_le {R A : ℝ} (hR : 12 ≤ R) {C : ℕ}
    (hAC : A + 1 ≤ (C : ℝ)) {E : ℕ} (hlog : Real.log E ≤ R ^ A) :
    Real.log E ≤ Real.log (Real.exp (R ^ C)) / 12 := by
  have hR₀ : 0 < R := by linarith
  have hR₁ : 1 ≤ R := by linarith
  rw [Real.log_exp]
  apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 12)).mpr
  calc
    _ ≤ R ^ A * R := mul_le_mul hlog hR (by norm_num) (Real.rpow_nonneg hR₀.le _)
    _ = R ^ (A + 1) := by rw [Real.rpow_add hR₀, Real.rpow_one]
    _ ≤ R ^ C := by rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le hR₁ hAC

theorem exp_cutoff_power_le {R β γ : ℝ} (hR : 1 ≤ R) (hβ : 0 ≤ β) (hγ : 0 < γ)
    (hβγ : β ≤ γ * R) {C : ℕ} (hC : 2 ≤ C) :
    Real.exp (R ^ C) ^ (-γ) ≤ R ^ (-β) := by
  have hR₀ := zero_lt_one.trans_le hR
  have hlog := (Real.log_le_sub_one_of_pos hR₀).trans (sub_le_self R zero_le_one)
  have hpow := pow_le_pow_right₀ hR hC
  have h := (mul_le_mul_of_nonneg_left hlog hβ).trans
    ((mul_le_mul_of_nonneg_right hβγ hR₀.le).trans
      (show γ * R * R ≤ γ * R ^ C by
        rw [mul_assoc, ← pow_two]
        exact mul_le_mul_of_nonneg_left hpow hγ.le))
  apply (Real.log_le_log_iff (Real.rpow_pos_of_pos (Real.exp_pos _) _) (Real.rpow_pos_of_pos hR₀ _)).mp
  rw [Real.log_rpow (Real.exp_pos _), Real.log_exp, Real.log_rpow hR₀]
  linarith

theorem le_exp_cutoff_quarter {R : ℝ} (hR : 4 ≤ R) {C : ℕ} (hC : 2 ≤ C) :
    R ≤ Real.exp (R ^ C) ^ (1 / 4 : ℝ) := by
  have hR₀ : 0 < R := by linarith
  have hR₁ : 1 ≤ R := by linarith
  apply (Real.log_le_log_iff hR₀ (Real.rpow_pos_of_pos (Real.exp_pos _) _)).mp
  rw [Real.log_rpow (Real.exp_pos _), Real.log_exp]
  have hlog := Real.log_le_sub_one_of_pos hR₀
  have hpow := pow_le_pow_right₀ hR₁ hC
  nlinarith [mul_nonneg hR₀.le (show 0 ≤ R - 4 by linarith)]

def smallOrderRateCoeff (C : ℕ) : ℝ :=
  3 * progressionLogCoeff C + 18 / (1 - (2 : ℝ) ^ (-(1 / 3 : ℝ)))

theorem smallOrderRateCoeff_pos (C : ℕ) : 0 < smallOrderRateCoeff C := by
  have h₀ := progressionLogCoeff_nonneg (Nat.cast_nonneg C)
  have h₁ : 0 < 1 - (2 : ℝ) ^ (-(1 / 3 : ℝ)) :=
    sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num))
  unfold smallOrderRateCoeff
  positivity

theorem small_order_degreeOne_rate_le {R E C : ℕ} {A H : ℝ}
    (hR : (12 : ℝ) ≤ R) (hRexp : Real.exp 1 ≤ (R : ℝ)) (hC : 2 ≤ C)
    (hAC : A + 1 ≤ (C : ℝ)) (hE : 0 < E) (hlcm : Nat.lcmUpto R ∣ E)
    (hlog : Real.log E ≤ (R : ℝ) ^ A) (hH : 1 ≤ H) (hHR : H ≤ R) (s : Finset (Ideal O))
    (hs : ∀ I ∈ s, I.absNorm.Prime ∧ 1 < poweredOrder E I ∧ (poweredOrder E I : ℝ) ≤ H) :
    (∑ I ∈ s, 1 / (I.absNorm : ℝ)) ≤ smallOrderRateCoeff C * (H * Real.log R / R) := by
  let Y := Real.exp ((R : ℝ) ^ C)
  let near (I : Ideal O) := (I.absNorm : ℝ) ≤ Y
  have hR₀ : 0 < (R : ℝ) := by linarith
  have hR₁ : 1 ≤ (R : ℝ) := by linarith
  have hRlog : 1 ≤ Real.log R := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos _) hRexp
  have hY : Real.exp 1 ≤ Y := Real.exp_le_exp.mpr (one_le_pow₀ hR₁)
  have hY₀ : 0 < Y := Real.exp_pos _
  have hYlog : Real.log E ≤ Real.log Y / 12 := exp_cutoff_log_le hR hAC hlog
  have hnear := moderate_order_reciprocal_le (by exact_mod_cast hR₀ : 0 < R) hE hlcm hY
    (s.filter near) (H := ⌊H⌋₊) (fun I hI => by
      obtain ⟨hI', hP⟩ := Finset.mem_filter.mp hI
      exact ⟨(hs I hI').1, (hs I hI').2.1, Nat.le_floor (hs I hI').2.2, hP⟩)
  have hfar := small_powered_cutoff_tail hE hY₀ hYlog
    (hHR.trans (le_exp_cutoff_quarter (show (4 : ℝ) ≤ R by linarith) hC))
    (s := s.filter (fun I => ¬ near I)) (primeFamily_of_degreeOne (fun I hI => (hs I (Finset.mem_filter.mp hI).1).1))
    (fun I hI => lt_of_not_ge (Finset.mem_filter.mp hI).2)
    (fun I hI => (hs I (Finset.mem_filter.mp hI).1).2.2)
  have hnear' := mul_le_mul (Nat.floor_le (zero_le_one.trans hH)) (progressionCoeff_exp_pow_le hRexp C)
    (progressionCoeff_nonneg hY) (zero_le_one.trans hH)
  rw [mul_assoc] at hnear
  have h₁ := hnear.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hnear' (by norm_num)) hR₀.le)
  have hYdecay : Y ^ (-(1 / 3 : ℝ)) ≤ (R : ℝ) ^ (-1 : ℝ) :=
    exp_cutoff_power_le hR₁ (by norm_num) (by norm_num) (by linarith : (1 : ℝ) ≤ (1 / 3 : ℝ) * R) hC
  rw [Real.rpow_neg_one] at hYdecay
  have hgeo : 0 < 1 - (2 : ℝ) ^ (-(1 / 3 : ℝ)) :=
    sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num))
  have hden : (1 : ℝ) ≤ H * Real.log R := by nlinarith [mul_nonneg (sub_nonneg.mpr hH) (sub_nonneg.mpr hRlog)]
  have h₀ : (R : ℝ)⁻¹ ≤ H * Real.log R / (R : ℝ) := by
    rw [← one_div]; exact div_le_div_of_nonneg_right hden hR₀.le
  have h₂ := hfar.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hYdecay.trans h₀) (by norm_num)) hgeo.le)
  rw [← Finset.sum_filter_add_sum_filter_not s near]
  exact (add_le_add h₁ h₂).trans_eq (by unfold smallOrderRateCoeff; ring)

theorem small_order_rate_le {R E C : ℕ} {A H : ℝ}
    (hR : (12 : ℝ) ≤ R) (hRexp : Real.exp 1 ≤ (R : ℝ)) (hC : 2 ≤ C)
    (hAC : A + 1 ≤ (C : ℝ)) (hE : 0 < E) (hlcm : Nat.lcmUpto R ∣ E)
    (hlog : Real.log E ≤ (R : ℝ) ^ A) (hH : 1 ≤ H) (hHR : H ≤ R) (s : Finset (Ideal O))
    (hs : PrimeFamily s) (hh : ∀ I ∈ s, 1 < poweredOrder E I ∧ (poweredOrder E I : ℝ) ≤ H) :
    (∑ I ∈ s, 1 / (I.absNorm : ℝ)) ≤
      smallOrderRateCoeff C * (H * Real.log R / R) + 24 * (R : ℝ) ^ (-(1 / 2 : ℝ)) := by
  let good (I : Ideal O) := I.absNorm.Prime
  rw [← Finset.sum_filter_add_sum_filter_not s good]
  refine add_le_add (small_order_degreeOne_rate_le hR hRexp hC hAC hE hlcm hlog hH hHR _ ?_)
    (higherDegree_tail_quantitative (s := s.filter (fun I => ¬ good I))
      (fun I hI => hs I (Finset.mem_filter.mp hI).1) (fun I hI => (Finset.mem_filter.mp hI).2)
      (by linarith : (1 : ℝ) ≤ R) ?_)
  · intro I hI
    obtain ⟨hI', hg⟩ := Finset.mem_filter.mp hI
    exact ⟨hg, hh I hI'⟩
  · intro I hI
    have hI' := (Finset.mem_filter.mp hI).1
    have hg : R < I.absNorm := by
      by_contra! hP
      have ht := lcm_poweredOrder_one_of_small_norm hlcm (hs I hI').1 (hs I hI').2 (by omega)
      exact (hh I hI').1.ne' ht
    exact_mod_cast hg

theorem small_order_reciprocal_rate {A : ℝ} :
    ∃ K > 0, ∀ᶠ R : ℕ in atTop,
      ∀ (E : ℕ), 0 < E → Nat.lcmUpto R ∣ E → Real.log E ≤ (R : ℝ) ^ A →
      ∀ (H : ℝ), 1 ≤ H → H ≤ (R : ℝ) → ∀ s : Finset (Ideal O),
        PrimeFamily s → (∀ I ∈ s, 1 < poweredOrder E I ∧ (poweredOrder E I : ℝ) ≤ H) →
        (∑ I ∈ s, 1 / (I.absNorm : ℝ)) ≤ K * (H * Real.log R / R + (R : ℝ) ^ (-(1 / 2 : ℝ))) := by
  obtain ⟨C, hC⟩ := exists_nat_gt (max (2 : ℝ) (A + 1))
  have hC₂ : 2 ≤ C := by exact_mod_cast (le_max_left _ _).trans hC.le
  have hAC := (le_max_right _ _).trans hC.le
  let K := max (smallOrderRateCoeff C) 24
  refine ⟨K, (smallOrderRateCoeff_pos C).trans_le (le_max_left _ _), ?_⟩
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop 12,
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (Real.exp 1)] with R hR hRexp
  intro E hE hlcm hlog H hH hHR s hs hh
  refine (small_order_rate_le hR hRexp hC₂ hAC hE hlcm hlog hH hHR s hs hh).trans ?_
  rw [mul_add]
  have hlog₀ : 0 ≤ Real.log R := Real.log_nonneg (by linarith)
  exact add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))

end Cubic169.Orders

end
end

section

/-! The weighted reciprocal estimates, with polynomial decay in the cutoff parameter. -/

noncomputable section
open Filter
open scoped Classical BigOperators Topology

namespace Cubic169.Orders

open Cubic169.Field

theorem weightedReciprocal_large_order_le {s : Finset (Ideal O)} {E : ℕ} {Y H δ : ℝ}
    (hY : Real.exp 1 ≤ Y) (hH : 0 < H) (hδ : 0 ≤ δ)
    (hs : ∀ I ∈ s, I.absNorm.Prime ∧ (I.absNorm : ℝ) ≤ Y ∧ H ≤ (poweredOrder E I : ℝ)) :
    (∑ I ∈ s, weightedReciprocal E δ I) ≤ 3 * progressionCoeff Y * H ^ (-δ) := by
  have hterm (I : Ideal O) (hI : I ∈ s) :
      weightedReciprocal E δ I ≤ (1 / (I.absNorm : ℝ)) * H ^ (-δ) :=
    mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hH (hs I hI).2.2 (neg_nonpos.mpr hδ)) (by positivity)
  apply (Finset.sum_le_sum hterm).trans
  rw [← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right (degreeOne_reciprocal_le hY s (fun I hI => ⟨(hs I hI).1, (hs I hI).2.1⟩))
    (Real.rpow_nonneg hH.le _)

def weightedRateCoeff (C : ℕ) (δ : ℝ) : ℝ :=
  max (smallOrderRateCoeff C + 18 / (1 - (2 : ℝ) ^ (-(1 / 3 : ℝ))))
    (max 24 (3 * progressionLogCoeff C + 6 / (1 - (2 : ℝ) ^ (-(δ / 4)))))

theorem weightedRateCoeff_pos (C : ℕ) (δ : ℝ) : 0 < weightedRateCoeff C δ :=
  (by norm_num : 0 < (24 : ℝ)).trans_le ((le_max_left _ _).trans (le_max_right _ _))

theorem weighted_order_rate_le {R E C : ℕ} {A θ δ : ℝ}
    (hR : (12 : ℝ) ≤ R) (hRexp : Real.exp 1 ≤ (R : ℝ)) (hC : 2 ≤ C)
    (hAC : A + 1 ≤ (C : ℝ)) (hE : 0 < E) (hlcm : Nat.lcmUpto R ∣ E)
    (hlog : Real.log E ≤ (R : ℝ) ^ A) (hθ : 0 ≤ θ) (hθ₁ : θ ≤ 1) (hδ : 0 < δ)
    (s : Finset (Ideal O)) (hs : PrimeFamily s) (hord : ∀ I ∈ s, 1 < poweredOrder E I) :
    (∑ I ∈ s, weightedReciprocal E δ I) ≤
      weightedRateCoeff C δ * ((R : ℝ) ^ (θ - 1) + (R : ℝ) ^ (-(1 / 2 : ℝ)) +
        (R : ℝ) ^ (-(θ * δ))) * Real.log R := by
  let X : ℝ := R
  let H := X ^ θ
  let Y := Real.exp (X ^ C)
  let good (I : Ideal O) := I.absNorm.Prime
  let s₁ := s.filter good
  let s₂ := s.filter (fun I => ¬ good I)
  let near (I : Ideal O) := (I.absNorm : ℝ) ≤ Y
  let t₁ := s₁.filter near
  let t₂ := s₁.filter (fun I => ¬ near I)
  let small (I : Ideal O) := (poweredOrder E I : ℝ) ≤ H
  have hX₀ : 0 < X := by dsimp [X]; linarith
  have hX₁ : 1 ≤ X := by dsimp [X]; linarith
  have hlog₁ : 1 ≤ Real.log X := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos _) hRexp
  have hlog₀ := zero_le_one.trans hlog₁
  have hH : 1 ≤ H := Real.one_le_rpow hX₁ hθ
  have hH₀ := zero_lt_one.trans_le hH
  have hHX : H ≤ X := by
    calc
      _ ≤ X ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hX₁ hθ₁
      _ = _ := Real.rpow_one _
  have hY : Real.exp 1 ≤ Y := Real.exp_le_exp.mpr (one_le_pow₀ hX₁)
  have hY₀ : 0 < Y := Real.exp_pos _
  have hYlog : Real.log E ≤ Real.log Y / 12 := exp_cutoff_log_le hR hAC hlog
  have hpower : X ^ θ * Real.log X / X = X ^ (θ - 1) * Real.log X := by
    calc
      _ = (X ^ θ / X ^ (1 : ℝ)) * Real.log X := by rw [Real.rpow_one]; ring
      _ = _ := by rw [← Real.rpow_sub hX₀]
  have hpowH : H ^ (-δ) = X ^ (-(θ * δ)) := by
    dsimp only [H]
    rw [← Real.rpow_mul hX₀.le, mul_neg]
  have hcut₁ : Y ^ (-(1 / 3 : ℝ)) ≤ X ^ (θ - 1) * Real.log X := by
    have h₁ : (1 : ℝ) ≤ (1 / 3 : ℝ) * X := by dsimp [X]; linarith
    have hy := exp_cutoff_power_le hX₁ (β := 1) (by norm_num) (by norm_num) h₁ hC
    exact hy.trans ((Real.rpow_le_rpow_of_exponent_le hX₁ (show -1 ≤ θ - 1 by linarith)).trans
      (le_mul_of_one_le_right (Real.rpow_nonneg hX₀.le _) hlog₁))
  have hcut₂ : Y ^ (-(δ / 4)) ≤ X ^ (-(θ * δ)) * Real.log X := by
    have hθX : θ ≤ X / 4 := by dsimp [X]; linarith
    have h₁ : θ * δ ≤ (δ / 4) * X := by
      have h := mul_le_mul_of_nonneg_right hθX hδ.le
      convert h using 1
      ring
    exact (exp_cutoff_power_le hX₁ (mul_nonneg hθ hδ.le) (div_pos hδ (by norm_num)) h₁ hC).trans
      (le_mul_of_one_le_right (Real.rpow_nonneg hX₀.le _) hlog₁)
  have hden₁ : 0 < 1 - (2 : ℝ) ^ (-(1 / 3 : ℝ)) :=
    sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num))
  have hden₂ : 0 < 1 - (2 : ℝ) ^ (-(δ / 4)) :=
    sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith))
  have hs₂ : PrimeFamily s₂ := fun I hI => hs I (Finset.mem_filter.mp hI).1
  have h₂ : (∑ I ∈ s₂, weightedReciprocal E δ I) ≤ 24 * X ^ (-(1 / 2 : ℝ)) * Real.log X := by
    have htail := higherDegree_tail_quantitative hs₂ (fun I hI => (Finset.mem_filter.mp hI).2) hX₁ (fun I hI => by
      have hI' := (Finset.mem_filter.mp hI).1
      have hk : R < I.absNorm := by
        by_contra! hP
        have hh := lcm_poweredOrder_one_of_small_norm hlcm (hs₂ I hI).1 (hs₂ I hI).2 (by omega)
        exact (hord I hI').ne' hh
      change (R : ℝ) < I.absNorm
      exact_mod_cast hk)
    have hi (I : Ideal O) (hI : I ∈ s₂) : weightedReciprocal E δ I ≤ 1 / (I.absNorm : ℝ) :=
      weightedReciprocal_le hδ.le (hs₂ I hI).1 (hs₂ I hI).2
    exact ((Finset.sum_le_sum hi).trans htail).trans (le_mul_of_one_le_right (by positivity) hlog₁)
  have ht₁s {I : Ideal O} (hI : I ∈ t₁) : I ∈ s := (Finset.mem_filter.mp (Finset.mem_filter.mp hI).1).1
  have ht₁p {I : Ideal O} (hI : I ∈ t₁) : I.absNorm.Prime := (Finset.mem_filter.mp (Finset.mem_filter.mp hI).1).2
  have hsmall : (∑ I ∈ t₁.filter small, weightedReciprocal E δ I) ≤
      smallOrderRateCoeff C * (X ^ (θ - 1) * Real.log X) := by
    have h := small_order_degreeOne_rate_le hR hRexp hC hAC hE hlcm hlog hH hHX (t₁.filter small)
      (fun I hI => by
        obtain ⟨hI', hh⟩ := Finset.mem_filter.mp hI
        exact ⟨ht₁p hI', hord I (ht₁s hI'), hh⟩)
    have heq : H * Real.log R / R = X ^ (θ - 1) * Real.log X := hpower
    rw [heq] at h
    exact (Finset.sum_le_sum fun I hI =>
      weightedReciprocal_le hδ.le (hs I (ht₁s (Finset.mem_filter.mp hI).1)).1
        (hs I (ht₁s (Finset.mem_filter.mp hI).1)).2).trans h
  have hlarge : (∑ I ∈ t₁.filter (fun I => ¬ small I), weightedReciprocal E δ I) ≤
      (3 * progressionLogCoeff C) * (X ^ (-(θ * δ)) * Real.log X) := by
    refine (weightedReciprocal_large_order_le hY hH₀ hδ.le (s := t₁.filter (fun I => ¬ small I))
      (fun I hI => by
        obtain ⟨hI', hh⟩ := Finset.mem_filter.mp hI
        exact ⟨ht₁p hI', (Finset.mem_filter.mp hI').2, (lt_of_not_ge hh).le⟩)).trans ?_
    have hprog := mul_le_mul_of_nonneg_left (progressionCoeff_exp_pow_le hRexp C) (by norm_num : (0 : ℝ) ≤ 3)
    exact (mul_le_mul_of_nonneg_right hprog (Real.rpow_nonneg hH₀.le _)).trans_eq (by rw [hpowH]; ring)
  have hfar : (∑ I ∈ t₂, weightedReciprocal E δ I) ≤
      (18 / (1 - (2 : ℝ) ^ (-(1 / 3 : ℝ)))) * (X ^ (θ - 1) * Real.log X) +
      (6 / (1 - (2 : ℝ) ^ (-(δ / 4)))) * (X ^ (-(θ * δ)) * Real.log X) := by
    refine (weightedReciprocal_cutoff_tail hE hY₀ hδ hYlog (s := t₂) (fun I hI => by
      obtain ⟨hI', hh⟩ := Finset.mem_filter.mp hI
      exact ⟨(Finset.mem_filter.mp hI').2, lt_of_not_ge hh⟩)).trans ?_
    have h₁ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hcut₁ (by norm_num : (0 : ℝ) ≤ 18)) hden₁.le
    have h₂ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hcut₂ (by norm_num : (0 : ℝ) ≤ 6)) hden₂.le
    exact (add_le_add h₁ h₂).trans_eq (by ring)
  have hfirst (a : ℝ) (ha : 0 ≤ a) :
      (smallOrderRateCoeff C + 18 / (1 - (2 : ℝ) ^ (-(1 / 3 : ℝ)))) * a ≤ weightedRateCoeff C δ * a :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) ha
  have hmiddle (a : ℝ) (ha : 0 ≤ a) : 24 * a ≤ weightedRateCoeff C δ * a :=
    mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) ha
  have hlast (a : ℝ) (ha : 0 ≤ a) :
      (3 * progressionLogCoeff C + 6 / (1 - (2 : ℝ) ^ (-(δ / 4)))) * a ≤ weightedRateCoeff C δ * a :=
    mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) ha
  rw [← Finset.sum_filter_add_sum_filter_not s good]
  change (∑ I ∈ s₁, weightedReciprocal E δ I) + (∑ I ∈ s₂, weightedReciprocal E δ I) ≤ _
  rw [← Finset.sum_filter_add_sum_filter_not s₁ near]
  change (∑ I ∈ t₁, weightedReciprocal E δ I) + (∑ I ∈ t₂, weightedReciprocal E δ I) + _ ≤ _
  rw [← Finset.sum_filter_add_sum_filter_not t₁ small]
  apply (add_le_add (add_le_add (add_le_add hsmall hlarge) hfar) h₂).trans
  have H₁ := hfirst (X ^ (θ - 1) * Real.log X) (mul_nonneg (Real.rpow_nonneg hX₀.le _) hlog₀)
  have H₂ := hmiddle (X ^ (-(1 / 2 : ℝ)) * Real.log X) (mul_nonneg (Real.rpow_nonneg hX₀.le _) hlog₀)
  have H₃ := hlast (X ^ (-(θ * δ)) * Real.log X) (mul_nonneg (Real.rpow_nonneg hX₀.le _) hlog₀)
  convert add_le_add (add_le_add H₁ H₂) H₃ using 1 <;> ring

theorem weighted_order_reciprocal_rate {A θ δ : ℝ} (hθ : 0 < θ) (hθ₁ : θ < 1) (hδ : 0 < δ) :
    ∃ K > 0, ∀ᶠ R : ℕ in atTop,
      ∀ (E : ℕ), 0 < E → Nat.lcmUpto R ∣ E → Real.log E ≤ (R : ℝ) ^ A →
      ∀ s : Finset (Ideal O), PrimeFamily s → (∀ I ∈ s, 1 < poweredOrder E I) →
        (∑ I ∈ s, 1 / ((I.absNorm : ℝ) * (poweredOrder E I : ℝ) ^ δ)) ≤
        K * ((R : ℝ) ^ (θ - 1) + (R : ℝ) ^ (-(1 / 2 : ℝ)) + (R : ℝ) ^ (-(θ * δ))) * Real.log R := by
  obtain ⟨C, hC⟩ := exists_nat_gt (max (2 : ℝ) (A + 1))
  have hC₂ : 2 ≤ C := by exact_mod_cast (le_max_left _ _).trans hC.le
  have hAC := (le_max_right _ _).trans hC.le
  refine ⟨weightedRateCoeff C δ, weightedRateCoeff_pos _ _, ?_⟩
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop 12,
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (Real.exp 1)] with R hR hRexp
  intro E hE hlcm hlog s hs hord
  simpa only [weightedReciprocal_eq] using weighted_order_rate_le hR hRexp hC₂ hAC hE hlcm hlog hθ.le hθ₁.le hδ s hs hord

end Cubic169.Orders

end
end
