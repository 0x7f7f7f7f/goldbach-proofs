import Conjectures.Goldbach.LiLiuRampFloor.Sieve.Characters
import Conjectures.Goldbach.GmSmoothedExplicitFormula
import Conjectures.Goldbach.ExplicitPsiSubTheta
import Conjectures.Goldbach.LiLiuRampFloor.Windows.Smoothing

section

-- SPDX-License-Identifier: Apache-2.0
/-! Removing nonunits when moving a windowed Mangoldt sum to its conductor.
The support condition is a strict ratio below three, since all relevant
moduli are odd. The weight is allowed to have either sign. -/

open Finset ArithmeticFunction AquilaHinge CentralRamp.Explicit

namespace CentralRamp.Hybrid
noncomputable section

private theorem minFac_dvd {d n : ℕ} (hn : IsPrimePow n) (h : ¬ n.Coprime d) :
    n.minFac ∣ d := by
  by_contra hnd
  have hc := (Nat.minFac_prime hn.ne_one).coprime_iff_not_dvd.mpr hnd
  have hc' := hc.pow_left (n.factorization n.minFac)
  rw [hn.minFac_pow_factorization_eq] at hc'
  exact h hc'

private theorem compare_powers {p i j : ℕ} (hp : 3 ≤ p) (h : p^j < 3 * p^i) : j ≤ i := by
  by_contra! hlt
  apply h.not_ge
  calc
    _ ≤ p * p^i := Nat.mul_le_mul_right _ hp
    _ = p^(i+1) := (pow_succ' _ _).symm
    _ ≤ p^j := Nat.pow_le_pow_right (by omega) hlt

/-- In a support of ratio below three, every prime factor of an odd modulus
    accounts for at most one nonunit prime power. -/
theorem nonunit_mangoldt_le {s : Finset ℕ} {d : ℕ} (ho : ¬ 2 ∣ d)
    (hs : ∀ n ∈ s, ∀ k ∈ s, n < 3*k) :
    (∑ n ∈ s.filter (fun n => ¬ n.Coprime d), vonMangoldt n) ≤ Real.log d := by
  classical
  let T := (s.filter (fun n => ¬ n.Coprime d)).filter IsPrimePow
  have hmem (n : ℕ) (hn : n ∈ T) : n ∈ s ∧ IsPrimePow n ∧ n.minFac ∣ d := by
    obtain ⟨h, hp⟩ := mem_filter.mp hn
    obtain ⟨hn, hc⟩ := mem_filter.mp h
    exact ⟨hn, hp, minFac_dvd hp hc⟩
  have hinj : Set.InjOn Nat.minFac T := by
    intro n hn k hk he
    obtain ⟨hn', hpn, hd⟩ := hmem n hn
    obtain ⟨hk', hpk, _⟩ := hmem k hk
    have hp2 : n.minFac ≠ 2 := fun h => ho (h ▸ hd)
    have hp3 : 3 ≤ n.minFac := by have := (Nat.minFac_prime hpn.ne_one).two_le; omega
    have a := hpn.minFac_pow_factorization_eq
    have b := hpk.minFac_pow_factorization_eq
    rw [← he] at b
    have h1 := compare_powers (i := n.factorization n.minFac)
      (j := k.factorization n.minFac) hp3 (by rw [a, b]; exact hs k hk' n hn')
    have h2 := compare_powers (i := k.factorization n.minFac)
      (j := n.factorization n.minFac) hp3 (by rw [a, b]; exact hs n hn' k hk')
    rw [le_antisymm h1 h2] at b
    exact a.symm.trans b
  have hsub : T.image Nat.minFac ⊆ d.divisors := by
    intro p hp
    obtain ⟨n, hn, rfl⟩ := mem_image.mp hp
    exact Nat.mem_divisors.mpr ⟨(hmem n hn).2.2, fun h => ho (by rw [h]; exact dvd_zero 2)⟩
  calc
    _ = ∑ n ∈ T, vonMangoldt n :=
      (sum_filter_of_ne fun _ _ h => vonMangoldt_ne_zero_iff.mp h).symm
    _ = ∑ p ∈ T.image Nat.minFac, vonMangoldt p := by
      rw [sum_image hinj]
      refine sum_congr rfl fun n hn => ?_
      have hp := (hmem n hn).2.1
      rw [vonMangoldt_apply_prime (Nat.minFac_prime hp.ne_one),
        vonMangoldt_apply, ite_eq_left hp]
    _ ≤ ∑ p ∈ d.divisors, vonMangoldt p :=
      sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => vonMangoldt_nonneg
    _ = _ := vonMangoldt_sum

theorem norm_nonunitBlock_mangoldt {s : Finset ℕ} {f : ℕ → ℂ} (m d : ℕ) [NeZero d]
    (ho : ¬ 2 ∣ d) (hs : ∀ n ∈ s, ∀ k ∈ s, n < 3*k)
    (hf : ∀ n ∈ s, ‖f n‖ ≤ vonMangoldt n) :
    ‖nonunitBlock s f m d‖ ≤ (d.totient : ℝ) * Real.log d := by
  refine (norm_nonunitBlock_le s f m d).trans (mul_le_mul_of_nonneg_left
    (le_trans ?_ (nonunit_mangoldt_le ho hs)) (Nat.cast_nonneg _))
  exact sum_le_sum fun n hn => hf n (mem_filter.mp hn).1

/-- Weighted induction loss. The totient in the orthogonality formula
    cancels the count of characters at each ambient modulus. -/
theorem norm_weighted_nonunit {m : ℕ} {y : ℝ} (he : Even m) (hy : 1 ≤ y)
    {s : Finset ℕ} {f : ℕ → ℂ} (hs : ∀ n ∈ s, ∀ k ∈ s, n < 3*k)
    (hf : ∀ n ∈ s, ‖f n‖ ≤ vonMangoldt n) :
    ‖∑ d ∈ Icc 1 ⌊y⌋₊, (sievedCoefficient m d * (Real.log y - Real.log d)) •
      nonunitBlock s f m d‖ ≤ (y + Real.log y) / 2 * Real.log y := by
  let S := (Icc 1 ⌊y⌋₊).filter fun d => d.Coprime m
  have odd (d : ℕ) (hd : d ∈ S) : ¬ 2 ∣ d := by
    intro hd2
    have := Nat.eq_one_of_dvd_coprimes (mem_filter.mp hd).2 hd2 (even_iff_two_dvd.mp he)
    omega
  have hsum := odd_log_sum_le (Nat.floor_le (zero_le_one.trans hy)) hy
    (show S ⊆ Icc 1 ⌊y⌋₊ from filter_subset _ _) (fun d hd he' => odd d hd (even_iff_two_dvd.mp he'))
  have h0 := Real.log_nonneg hy
  have hfilter (d : ℕ) (_ : d ∈ Icc 1 ⌊y⌋₊)
      (h : (sievedCoefficient m d * (Real.log y - Real.log d)) • nonunitBlock s f m d ≠ 0) :
      d.Coprime m := by
    by_contra hc
    simp [sievedCoefficient, hc] at h
  rw [← sum_filter_of_ne hfilter]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ (∑ d ∈ S, (Real.log y - Real.log d)) * Real.log y := by
      rw [sum_mul]
      refine sum_le_sum fun d hd => ?_
      obtain ⟨hd', hc⟩ := mem_filter.mp hd
      obtain ⟨hd1, hdy⟩ := mem_Icc.mp hd'
      have : NeZero d := ⟨(show 0 < d from hd1).ne'⟩
      have hp : 0 < (d.totient : ℝ) := by exact_mod_cast (Nat.totient_pos.mpr hd1)
      have hlog : Real.log d ≤ Real.log y := Real.log_le_log (by exact_mod_cast (NeZero.pos d))
        ((Nat.cast_le.mpr hdy).trans (Nat.floor_le (zero_le_one.trans hy)))
      have hdelta := sub_nonneg.mpr hlog
      have hμ : |(moebius d : ℝ)| ≤ 1 := by exact_mod_cast abs_moebius_le_one (n := d)
      have hn := (norm_nonunitBlock_mangoldt m d (odd d hd) hs hf).trans
        (mul_le_mul_of_nonneg_left hlog hp.le)
      rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg hdelta]
      simp only [sievedCoefficient, ArithmeticFunction.coe_mk, ite_eq_left hc, abs_div,
        abs_of_pos hp]
      refine (mul_le_mul_of_nonneg_left hn (by positivity)).trans ?_
      rw [mul_mul_mul_comm, div_mul_cancel₀ _ hp.ne']
      exact mul_le_of_le_one_left (by positivity) hμ
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith only [hsum]) h0

def mangoldtWeight (h : ℝ → ℝ) (n : ℕ) : ℂ :=
  ((vonMangoldt n * h (Real.log (n : ℝ)) : ℝ) : ℂ)

theorem twist_mangoldtSum {s : Finset ℕ} {h : ℝ → ℝ}
    (hs : ∀ n : ℕ, n ∉ s → vonMangoldt n * h (Real.log (n : ℝ)) = 0)
    (q : ℕ) (ψ : chars q) :
    twist s (mangoldtWeight h) q ψ = GoldbachR581.mangoldtSum ψ h := by
  unfold GoldbachR581.mangoldtSum twist
  rw [tsum_eq_sum (s := s)]
  · refine sum_congr rfl fun n _ => ?_
    rw [mangoldtWeight, Complex.ofReal_mul]
    ring
  · intro n hn
    rw [mul_assoc, ← Complex.ofReal_mul, hs n hn, Complex.ofReal_zero, mul_zero]

/-- Direct interface from a common supported test function to R581. -/
theorem mangoldt_conductor {m : ℕ} {y : ℝ} (he : Even m) (hy : 1 ≤ y)
    {s : Finset ℕ} {h : ℝ → ℝ} (hr : ∀ n ∈ s, ∀ k ∈ s, n < 3*k)
    (hs : ∀ n : ℕ, n ∉ s → vonMangoldt n * h (Real.log (n : ℝ)) = 0)
    (hh : ∀ n ∈ s, |h (Real.log (n : ℝ))| ≤ 1) :
    ‖(∑ q ∈ Icc 1 ⌊y⌋₊, conductorCoeff m y q •
          primitiveBlock m (fun _ ψ => GoldbachR581.mangoldtSum ψ h) q) -
      (∑ d ∈ (Icc 1 ⌊y⌋₊).filter (fun d => d.Coprime m),
        ((moebius d : ℝ) * (Real.log y - Real.log d)) • ap s (mangoldtWeight h) m d)‖ ≤
      (y + Real.log y) / 2 * Real.log y := by
  have hw : twist s (mangoldtWeight h) = fun _ ψ => GoldbachR581.mangoldtSum ψ h :=
    funext fun q => funext fun ψ => twist_mangoldtSum hs q ψ
  rw [← hw, ← weighted_sieve, add_sub_cancel_left]
  refine norm_weighted_nonunit he hy hr ?_
  intro n hn
  rw [mangoldtWeight, Complex.norm_real, Real.norm_eq_abs, abs_mul,
    abs_of_nonneg vonMangoldt_nonneg]
  exact mul_le_of_le_one_right vonMangoldt_nonneg (hh n hn)

end
end CentralRamp.Hybrid

end

section

-- SPDX-License-Identifier: Apache-2.0
/-! Prime powers in a common Mangoldt test. The short support estimate
uses the prime bases only, and is independent of the modulus. -/

open Finset ArithmeticFunction Conjectures.Goldbach

namespace CentralRamp.Hybrid
noncomputable section

/-- Arbitrary support, including zero. -/
theorem powers_explicit {s : Finset ℕ} {t : ℝ} (ht : 2 ≤ t)
    (hs : ∀ n ∈ s, (n : ℝ) ≤ t) :
    (∑ n ∈ s.filter (fun n => ¬ n.Prime), vonMangoldt n) ≤
      Real.log 4 * Real.sqrt t + 2 * t ^ (1/3 : ℝ) * Real.log t := by
  have h := (ExplicitPsiSubTheta t ht).2
  dsimp only at h
  rw [ExplicitPsiSubTheta_aux.psi_sum_eq_chebyshev, ExplicitPsiSubTheta_aux.theta_sum_eq_chebyshev,
    Chebyshev.psi_sub_theta_eq_sum_not_prime] at h
  refine le_trans ?_ h
  rw [← sum_filter_of_ne (f := vonMangoldt) (p := IsPrimePow)
    (fun _ _ hn => vonMangoldt_ne_zero_iff.mp hn)]
  apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => vonMangoldt_nonneg)
  intro n hn
  obtain ⟨h', hp⟩ := mem_filter.mp hn
  obtain ⟨hn, hnp⟩ := mem_filter.mp h'
  exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨hp.pos, (Nat.le_floor_iff (by linarith)).mpr (hs n hn)⟩, hnp⟩

theorem proper_exponent {n : ℕ} (hp : IsPrimePow n) (hn : ¬ n.Prime) :
    2 ≤ n.factorization n.minFac := by
  have h := hp.minFac_pow_factorization_eq
  by_contra! hl
  rcases (show n.factorization n.minFac = 0 ∨ n.factorization n.minFac = 1 by omega) with hval | hval
  · rw [hval, pow_zero] at h
    exact hp.ne_one h.symm
  · rw [hval, pow_one] at h
    have hpr := Nat.minFac_prime hp.ne_one
    rw [h] at hpr
    exact hn hpr

theorem minFac_sqrt {n : ℕ} (hp : IsPrimePow n) (hn : ¬ n.Prime)
    {t : ℝ} (ht : (n : ℝ) ≤ t) : (n.minFac : ℝ) ≤ Real.sqrt t := by
  have h := (Nat.pow_le_pow_right (Nat.minFac_pos n) (proper_exponent hp hn)).trans_eq
    hp.minFac_pow_factorization_eq
  exact Real.le_sqrt_of_sq_le ((show (n.minFac : ℝ)^2 ≤ n by exact_mod_cast h).trans ht)

/-- Two powers of one prime in the support differ by at most one exponent.
    If they differ, their common base has to be two. -/
theorem minFac_collision {n k : ℕ} (hn : IsPrimePow n) (hk : IsPrimePow k)
    (he : n.minFac = k.minFac) (h : n < k) (hr : k < 3*n) :
    n.minFac = 2 ∧ k = 2*n := by
  have hp := Nat.minFac_prime hn.ne_one
  have a := hn.minFac_pow_factorization_eq
  have b := hk.minFac_pow_factorization_eq
  rw [← he] at b
  have hlt : n.factorization n.minFac < k.factorization n.minFac := by
    by_contra! hle
    have hpow := Nat.pow_le_pow_right hp.pos hle
    rw [a, b] at hpow
    exact h.not_ge hpow
  have hpn : n.minFac*n ≤ k := by
    have hpow := Nat.pow_le_pow_right hp.pos
      (show n.factorization n.minFac + 1 ≤ k.factorization n.minFac from hlt)
    rw [pow_succ', a, b] at hpow
    exact hpow
  have hdiv : n ∣ k := by
    have hh := pow_dvd_pow n.minFac hlt.le
    rwa [a, b] at hh
  have hp2 : n.minFac = 2 := by
    have hupper := Nat.lt_of_mul_lt_mul_right (hpn.trans_lt hr)
    have hlower := hp.two_le
    omega
  refine ⟨hp2, ?_⟩
  obtain ⟨j, hj⟩ := hdiv
  rw [hj, mul_comm n j] at hr h ⊢
  have hj3 := Nat.lt_of_mul_lt_mul_right hr
  have hj1 : 1 < j := Nat.lt_of_mul_lt_mul_right (by simpa using h : 1*n < j*n)
  rw [show j = 2 by omega]

theorem odd_base_inj {s : Finset ℕ} (hr : ∀ n ∈ s, ∀ k ∈ s, n < 3*k)
    (hp : ∀ n ∈ s, IsPrimePow n ∧ n.minFac ≠ 2) : Set.InjOn Nat.minFac s := by
  intro n hn k hk he
  rcases lt_trichotomy n k with h | h | h
  · exact ((hp n hn).2 (minFac_collision (hp n hn).1 (hp k hk).1 he h (hr k hk n hn)).1).elim
  · exact h
  · exact ((hp k hk).2 (minFac_collision (hp k hk).1 (hp n hn).1 he.symm h (hr n hn k hk)).1).elim

theorem powers_two_le {s : Finset ℕ} (hr : ∀ n ∈ s, ∀ k ∈ s, n < 3*k)
    (hp : ∀ n ∈ s, IsPrimePow n ∧ n.minFac = 2) :
    (∑ n ∈ s, vonMangoldt n) ≤ Real.log 4 := by
  have hc : s.card ≤ 2 := by
    rcases s.eq_empty_or_nonempty with he | h
    · simp [he]
    let n := s.min' h
    have hn : n ∈ s := min'_mem _ _
    have hsub : s ⊆ {n, 2*n} := by
      intro k hk
      rcases (show n ≤ k from min'_le _ _ hk).eq_or_lt with hnk | hnk
      · exact mem_insert.mpr (.inl hnk.symm)
      have he := (hp n hn).2.trans (hp k hk).2.symm
      exact mem_insert.mpr (.inr (mem_singleton.mpr
        (minFac_collision (hp n hn).1 (hp k hk).1 he hnk (hr k hk n hn)).2))
    exact (card_le_card hsub).trans card_le_two
  calc
    _ = ∑ _n ∈ s, Real.log 2 := by
      refine sum_congr rfl fun n hn => ?_
      rw [vonMangoldt_apply, ite_eq_left (hp n hn).1, (hp n hn).2]
      norm_num
    _ = (s.card : ℝ) * Real.log 2 := by rw [sum_const, nsmul_eq_mul]
    _ ≤ 2 * Real.log 2 := mul_le_mul_of_nonneg_right (by exact_mod_cast hc)
      (Real.log_nonneg (by norm_num))
    _ = Real.log 4 := by rw [show (4 : ℝ) = 2^2 by norm_num, Real.log_pow]; norm_num

theorem powers_by_base {s : Finset ℕ} {y : ℝ} (hy : 0 ≤ y)
    (hr : ∀ n ∈ s, ∀ k ∈ s, n < 3*k)
    (hb : ∀ n ∈ s, IsPrimePow n → (n.minFac : ℝ) ≤ y) :
    (∑ n ∈ s, vonMangoldt n) ≤ Real.log 4 * (y + 1) := by
  let T := s.filter IsPrimePow
  let U := T.filter fun n => n.minFac ≠ 2
  have hU (n : ℕ) (hn : n ∈ U) : n ∈ s ∧ IsPrimePow n ∧ n.minFac ≠ 2 := by
    obtain ⟨ht, hne⟩ := mem_filter.mp hn
    exact ⟨(mem_filter.mp ht).1, (mem_filter.mp ht).2, hne⟩
  have hi := odd_base_inj (s := U)
    (fun n hn k hk => hr n (hU n hn).1 k (hU k hk).1) (fun n hn => (hU n hn).2)
  have hu : U.image Nat.minFac ⊆ (Ioc 0 ⌊y⌋₊).filter Nat.Prime := by
    intro p hp
    obtain ⟨n, hn, rfl⟩ := mem_image.mp hp
    obtain ⟨hs, ht, _⟩ := hU n hn
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨Nat.minFac_pos n, (Nat.le_floor_iff hy).mpr (hb n hs ht)⟩,
      Nat.minFac_prime ht.ne_one⟩
  have hodd : (∑ n ∈ U, vonMangoldt n) ≤ Chebyshev.theta y := by
    calc
      _ = ∑ p ∈ U.image Nat.minFac, Real.log p := by
        rw [sum_image hi]
        exact sum_congr rfl fun n hn => by rw [vonMangoldt_apply, ite_eq_left (hU n hn).2.1]
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg hu fun p _ _ => Real.log_natCast_nonneg p
  have heven : (∑ n ∈ T.filter (fun n => n.minFac = 2), vonMangoldt n) ≤ Real.log 4 := by
    refine powers_two_le ?_ ?_
    · exact fun n hn k hk => hr n (mem_filter.mp (mem_filter.mp hn).1).1 k
        (mem_filter.mp (mem_filter.mp hk).1).1
    · exact fun _ hn => ⟨(mem_filter.mp (mem_filter.mp hn).1).2, (mem_filter.mp hn).2⟩
  have ht : (∑ n ∈ T, vonMangoldt n) = ∑ n ∈ s, vonMangoldt n :=
    sum_filter_of_ne fun _ _ h => vonMangoldt_ne_zero_iff.mp h
  rw [← ht, ← sum_filter_add_sum_filter_not T (fun n => n.minFac = 2), mul_add, mul_one, add_comm]
  exact add_le_add (hodd.trans (Chebyshev.theta_le_log4_mul_x hy)) heven

theorem powers_narrow {s : Finset ℕ} {t : ℝ}
    (hr : ∀ n ∈ s, ∀ k ∈ s, n < 3*k) (hs : ∀ n ∈ s, (n : ℝ) ≤ t) :
    (∑ n ∈ s.filter (fun n => ¬ n.Prime), vonMangoldt n) ≤
      Real.log 4 * (Real.sqrt t + 1) :=
  powers_by_base (Real.sqrt_nonneg _)
    (fun n hn k hk => hr n (mem_filter.mp hn).1 k (mem_filter.mp hk).1)
    (fun n hn hp => minFac_sqrt hp (mem_filter.mp hn).2 (hs n (mem_filter.mp hn).1))

/-- Only the support and the maximum size of the window enter this transfer. -/
theorem theta_twist_error {s : Finset ℕ} {h : ℝ → ℝ}
    (hs : ∀ n : ℕ, n ∉ s → vonMangoldt n * h (Real.log (n : ℝ)) = 0)
    (hh : ∀ n ∈ s, |h (Real.log (n : ℝ))| ≤ 1) {q : ℕ} (ψ : chars q) :
    ‖twist (s.filter Nat.Prime) (fun p => ((Real.log p * h (Real.log p) : ℝ) : ℂ)) q ψ -
      GoldbachR581.mangoldtSum ψ h‖ ≤
      ∑ n ∈ s.filter (fun n => ¬ n.Prime), vonMangoldt n := by
  rw [← twist_mangoldtSum hs, norm_sub_rev]
  unfold twist
  have hp : (∑ p ∈ s.filter Nat.Prime, mangoldtWeight h p * ψ (p : ZMod q)) =
      ∑ p ∈ s.filter Nat.Prime, ((Real.log p * h (Real.log p) : ℝ) : ℂ) * ψ (p : ZMod q) := by
    refine sum_congr rfl fun p hpr => ?_
    rw [mangoldtWeight, vonMangoldt_apply_prime (mem_filter.mp hpr).2]
  rw [← hp, ← sum_filter_add_sum_filter_not s Nat.Prime, add_sub_cancel_left]
  refine (norm_sum_le _ _).trans (sum_le_sum fun n hn => ?_)
  rw [norm_mul]
  refine (mul_le_of_le_one_right (norm_nonneg _) (ψ.norm_le_one _)).trans ?_
  rw [mangoldtWeight, Complex.norm_real, Real.norm_eq_abs, abs_mul,
    abs_of_nonneg vonMangoldt_nonneg]
  exact mul_le_of_le_one_right vonMangoldt_nonneg (hh n (mem_filter.mp hn).1)

theorem theta_twist_explicit {s : Finset ℕ} {h : ℝ → ℝ} {t : ℝ}
    (ht : 2 ≤ t) (hsup : ∀ n ∈ s, (n : ℝ) ≤ t)
    (hs : ∀ n : ℕ, n ∉ s → vonMangoldt n * h (Real.log (n : ℝ)) = 0)
    (hh : ∀ n ∈ s, |h (Real.log (n : ℝ))| ≤ 1) {q : ℕ} (ψ : chars q) :
    ‖twist (s.filter Nat.Prime) (fun p => ((Real.log p * h (Real.log p) : ℝ) : ℂ)) q ψ -
      GoldbachR581.mangoldtSum ψ h‖ ≤
      Real.log 4 * Real.sqrt t + 2 * t ^ (1/3 : ℝ) * Real.log t :=
  (theta_twist_error hs hh ψ).trans (powers_explicit ht hsup)

theorem theta_twist_narrow {s : Finset ℕ} {h : ℝ → ℝ} {t : ℝ}
    (hr : ∀ n ∈ s, ∀ k ∈ s, n < 3*k) (hsup : ∀ n ∈ s, (n : ℝ) ≤ t)
    (hs : ∀ n : ℕ, n ∉ s → vonMangoldt n * h (Real.log (n : ℝ)) = 0)
    (hh : ∀ n ∈ s, |h (Real.log (n : ℝ))| ≤ 1) {q : ℕ} (ψ : chars q) :
    ‖twist (s.filter Nat.Prime) (fun p => ((Real.log p * h (Real.log p) : ℝ) : ℂ)) q ψ -
      GoldbachR581.mangoldtSum ψ h‖ ≤ Real.log 4 * (Real.sqrt t + 1) :=
  (theta_twist_error hs hh ψ).trans (powers_narrow hr hsup)

theorem theta_twist_central {s : Finset ℕ} {h : ℝ → ℝ} {x : ℝ} (hx : 100000 ≤ x)
    (hr : ∀ n ∈ s, ∀ k ∈ s, n < 3*k) (hsup : ∀ n ∈ s, (n : ℝ) ≤ 25*x/36)
    (hs : ∀ n : ℕ, n ∉ s → vonMangoldt n * h (Real.log (n : ℝ)) = 0)
    (hh : ∀ n ∈ s, |h (Real.log (n : ℝ))| ≤ 1) {q : ℕ} (ψ : chars q) :
    ‖twist (s.filter Nat.Prime) (fun p => ((Real.log p * h (Real.log p) : ℝ) : ℂ)) q ψ -
      GoldbachR581.mangoldtSum ψ h‖ ≤ 7/6 * Real.sqrt x := by
  have hx0 : 0 ≤ x := by linarith
  have hx1 : 300 ≤ Real.sqrt x := Real.le_sqrt_of_sq_le (by linarith)
  have hu : Real.sqrt (25*x/36) ≤ 5/6 * Real.sqrt x := by
    rw [Real.sqrt_le_left (by positivity), mul_pow, Real.sq_sqrt hx0]
    exact le_of_eq (by ring)
  have h4 : Real.log 4 ≤ 1387/1000 := by
    rw [show (4 : ℝ) = 2^2 by norm_num, Real.log_pow]
    norm_num
    linarith [Real.log_two_lt_d9]
  refine (theta_twist_narrow hr hsup hs hh ψ).trans ?_
  refine (mul_le_mul_of_nonneg_right h4 (by positivity)).trans ?_
  linarith only [hu, hx1]

end
end CentralRamp.Hybrid

end

section

-- SPDX-License-Identifier: Apache-2.0
/-! A dyadic binomial bound on the prime bases of squares and cubes.
For a single character the squares cost about 0.578 * sqrt X.
For a row of the sieve, the remaining powers cost less than X^(1/3). -/

open Finset ArithmeticFunction
namespace CentralRamp.Hybrid
noncomputable section

private theorem binomial_bases {P : Finset ℕ} {m : ℕ}
    (hp : ∀ p ∈ P, p.Prime ∧ m < p ∧ p ≤ m + m) :
    (∑ p ∈ P, Real.log p) ≤ (m : ℝ) * (2 * Real.log 2) := by
  have hd : (∏ p ∈ P, p) ∣ (m + m).choose m := by
    refine prod_primes_dvd _ (fun p h => (hp p h).1.prime) ?_
    intro p h
    obtain ⟨hpr, hl, hu⟩ := hp p h
    exact hpr.dvd_choose_add hl hl hu
  have hu := (Nat.le_of_dvd (Nat.choose_pos (Nat.le_add_right m m)) hd).trans
    (Nat.choose_le_two_pow (m + m) m)
  have hl : (0 : ℝ) < ((∏ p ∈ P, p : ℕ) : ℝ) := by
    exact_mod_cast (prod_pos fun p h => (hp p h).1.pos)
  have h := Real.log_le_log hl
    (show ((∏ p ∈ P, p : ℕ) : ℝ) ≤ (2 : ℝ)^(m+m) by exact_mod_cast hu)
  rw [Nat.cast_prod, Real.log_prod (fun p h => by exact_mod_cast (hp p h).1.ne_zero),
    Real.log_pow, Nat.cast_add] at h
  linarith only [h]

/-- The active bases all lie in (m, 2m]. -/
theorem fixed_power_le {S : Finset ℕ} {m j : ℕ}
    (hs : ∀ n ∈ S, IsPrimePow n ∧ n.minFac^j = n ∧ m < n.minFac ∧ n.minFac ≤ m+m) :
    (∑ n ∈ S, vonMangoldt n) ≤ (m : ℝ) * (2 * Real.log 2) := by
  have hi : Set.InjOn Nat.minFac S := by
    intro n hn k hk he
    exact (hs n hn).2.1.symm.trans ((congrArg (· ^ j) he).trans (hs k hk).2.1)
  have hp : ∀ p ∈ S.image Nat.minFac, p.Prime ∧ m < p ∧ p ≤ m + m := by
    intro p h
    obtain ⟨n, hn, rfl⟩ := mem_image.mp h
    exact ⟨Nat.minFac_prime (hs n hn).1.ne_one, (hs n hn).2.2⟩
  refine le_trans ?_ (binomial_bases hp)
  rw [sum_image hi]
  refine sum_le_sum fun n hn => ?_
  rw [vonMangoldt_apply, ite_eq_left (hs n hn).1]

theorem square_support {x : ℝ} (hx : 0 ≤ x) {n : ℕ}
    (hl : x/4 ≤ (n : ℝ)) (hu : (n : ℝ) ≤ 25*x/36)
    (he : n.minFac^2 = n) :
    Real.sqrt x/2 ≤ (n.minFac : ℝ) ∧ (n.minFac : ℝ) ≤ 5*Real.sqrt x/6 := by
  have hs : (n.minFac : ℝ)^2 = n := by exact_mod_cast he
  constructor
  · rw [← pow_le_pow_iff_left₀ (by positivity : 0 ≤ Real.sqrt x/2)
      (Nat.cast_nonneg n.minFac) (by decide : 2 ≠ 0), div_pow, Real.sq_sqrt hx, hs]
    linarith only [hl]
  · rw [← pow_le_pow_iff_left₀ (Nat.cast_nonneg n.minFac)
      (by positivity : 0 ≤ 5*Real.sqrt x/6) (by decide : 2 ≠ 0),
      div_pow, mul_pow, Real.sq_sqrt hx, hs]
    linarith only [hu]

theorem square_half {s : Finset ℕ} {x : ℝ} (hx : 144 ≤ x)
    (hb : ∀ n ∈ s, x/4 ≤ (n : ℝ) ∧ (n : ℝ) ≤ 25*x/36)
    (he : ∀ n ∈ s, n.minFac^2 = n) :
    (∑ n ∈ s, vonMangoldt n) ≤ (5*Real.sqrt x/6 + 2) * Real.log 2 := by
  let m := ⌈5*Real.sqrt x/12⌉₊
  have hl : 5*Real.sqrt x/12 ≤ m := Nat.le_ceil _
  have hu : (m : ℝ) < 5*Real.sqrt x/12 + 1 := Nat.ceil_lt_add_one (by positivity)
  have hx' : 12 ≤ Real.sqrt x := Real.le_sqrt_of_sq_le (by linarith)
  rw [← sum_filter_of_ne (f := vonMangoldt) (p := IsPrimePow) (fun _ _ h => vonMangoldt_ne_zero_iff.mp h)]
  refine (fixed_power_le (m := m) (j := 2) ?_).trans ?_
  · intro n hn
    obtain ⟨hn, hp⟩ := mem_filter.mp hn
    obtain ⟨a,b⟩ := square_support (by linarith : 0 ≤ x) (hb n hn).1 (hb n hn).2 (he n hn)
    exact ⟨hp, he n hn, by exact_mod_cast (show (m : ℝ) < n.minFac by linarith only [a,hu,hx']),
      by exact_mod_cast (show (n.minFac : ℝ) ≤ (m : ℝ) + m by linarith only [b,hl])⟩
  · rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith only [hu]) (Real.log_nonneg (by norm_num))

theorem minFac_cube {n : ℕ} (hp : IsPrimePow n) (hn : ¬ n.Prime)
    (hne : n.minFac^2 ≠ n) : n.minFac^3 ≤ n := by
  have h2 := proper_exponent hp hn
  have h := hp.minFac_pow_factorization_eq
  have h3 : 3 ≤ n.factorization n.minFac := by
    by_contra! hlt
    rw [show n.factorization n.minFac = 2 by omega] at h
    exact hne h
  exact (Nat.pow_le_pow_right (Nat.minFac_pos _) h3).trans_eq h

theorem high_powers_le {X : ℕ} {s : Finset ℕ}
    (hr : ∀ n ∈ s, ∀ k ∈ s, n < 3*k)
    (hb : ∀ n ∈ s, n ≤ X)
    (he : ∀ n ∈ s, ¬ n.Prime ∧ n.minFac^2 ≠ n) :
    (∑ n ∈ s, vonMangoldt n) ≤ Real.log 4 * (root X + 1) := by
  have hx : 0 ≤ root X := by unfold root; positivity
  refine powers_by_base hx hr ?_
  intro n hn hp
  exact (Nat.le_floor_iff hx).mp ((root_cut X _).mpr
    ((minFac_cube hp (he n hn).1 (he n hn).2).trans (hb n hn)))

/-- Splitting off cubes improves the cost of all powers with exponent >= 3
    to D = X^(1/3) for D >= 625. The fourth-power cutoff D/5 uses 5^4 = 625. -/
theorem high_powers_sharp {X : ℕ} (hx : 625^3 ≤ X) {s : Finset ℕ}
    (hr : ∀ n ∈ s, ∀ k ∈ s, n < 3*k)
    (hb : ∀ n ∈ s, X ≤ 4*n ∧ n ≤ X)
    (he : ∀ n ∈ s, ¬ n.Prime ∧ n.minFac^2 ≠ n) :
    (∑ n ∈ s, vonMangoldt n) ≤ root X := by
  have hx0 : 0 ≤ root X := by unfold root; positivity
  have hD : 625 ≤ root X := by
    have h := (Nat.le_floor_iff hx0).mp ((root_cut X 625).mpr hx)
    norm_num at h
    exact h
  let m := ⌈root X/2⌉₊
  have hl : root X/2 ≤ m := Nat.le_ceil _
  have hu : (m : ℝ) < root X/2 + 1 := Nat.ceil_lt_add_one (by positivity)
  have hcube : (∑ n ∈ s.filter (fun n => n.minFac^3 = n), vonMangoldt n) ≤
      (m : ℝ) * (2 * Real.log 2) := by
    rw [← sum_filter_of_ne (f := vonMangoldt) (p := IsPrimePow) (fun _ _ h => vonMangoldt_ne_zero_iff.mp h)]
    refine fixed_power_le (j := 3) ?_
    intro n hn
    obtain ⟨h, hp⟩ := mem_filter.mp hn
    obtain ⟨hn, hn3⟩ := mem_filter.mp h
    obtain ⟨hlo,hup⟩ := hb n hn
    have hN := (Nat.le_floor_iff hx0).mp ((root_cut X n.minFac).mpr (hn3.trans_le hup))
    refine ⟨hp, hn3, ?_, ?_⟩
    · have h4 : (root X)^3 ≤ 4 * (n.minFac : ℝ)^3 := by
        rw [root_cube]
        rw [← hn3] at hlo
        exact_mod_cast hlo
      by_contra! he'
      have hl' : (n.minFac : ℝ) ≤ 3/5 * root X := by
        linarith only [show (n.minFac : ℝ) ≤ m by exact_mod_cast he', hu, hD]
      have h3 := pow_le_pow_left₀ (Nat.cast_nonneg n.minFac) hl' 3
      have hp3 : 0 < root X ^ 3 := pow_pos (by linarith) _
      nlinarith only [h3, h4, hp3]
    · exact_mod_cast (show (n.minFac : ℝ) ≤ (m : ℝ) + m by linarith only [hl, hN])
  have hmore : (∑ n ∈ s.filter (fun n => ¬ n.minFac^3 = n), vonMangoldt n) ≤
      Real.log 4 * (root X/5 + 1) := by
    refine powers_by_base (by positivity)
      (fun n hn k hk => hr n (mem_filter.mp hn).1 k (mem_filter.mp hk).1) ?_
    intro n hn hp
    obtain ⟨hn, hne⟩ := mem_filter.mp hn
    have h4 : n.minFac^4 ≤ n := by
      have a := hp.minFac_pow_factorization_eq
      have hi : 4 ≤ n.factorization n.minFac := by
        have h2 := proper_exponent hp (he n hn).1
        by_contra! hz
        rcases (show n.factorization n.minFac = 2 ∨ n.factorization n.minFac = 3 by omega) with e | e
        · rw [e] at a
          exact (he n hn).2 a
        · rw [e] at a
          exact hne a
      exact (Nat.pow_le_pow_right (Nat.minFac_pos _) hi).trans_eq a
    by_cases hsmall : n.minFac < 125
    · have h := (show (n.minFac : ℝ) < 125 by exact_mod_cast hsmall)
      linarith only [h, hD]
    have hp5 : (5*n.minFac)^3 ≤ X := by
      rw [mul_pow]
      refine le_trans ?_ (h4.trans (hb n hn).2)
      rw [show n.minFac^4 = n.minFac*n.minFac^3 by ring]
      exact Nat.mul_le_mul_right _ (by omega)
    have h := (Nat.le_floor_iff hx0).mp ((root_cut X _).mpr hp5)
    push_cast at h
    linarith only [h]
  rw [← sum_filter_add_sum_filter_not s (fun n => n.minFac^3 = n)]
  refine (add_le_add hcube hmore).trans ?_
  rw [show (4:ℝ) = 2^2 by norm_num, Real.log_pow]
  push_cast
  have hc : 2 * Real.log 2 ≤ 1387/1000 := by linarith [Real.log_two_lt_d9]
  linarith only [mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg (α := ℝ) m),
    mul_le_mul_of_nonneg_right hc (show 0 ≤ root X/5 + 1 by positivity), hu, hD]

private theorem square_and_high {X : ℕ} (hx : 625^3 ≤ X) :
    (5*Real.sqrt X/6 + 2) * Real.log 2 + root X ≤ 16/25 * Real.sqrt X := by
  have hD : (0:ℝ) ≤ root X := by unfold root; positivity
  have hd : (625:ℝ) ≤ root X := by
    have h := (Nat.le_floor_iff hD).mp ((root_cut X 625).mpr hx)
    norm_num at h
    exact h
  have h25 : 25 * root X ≤ Real.sqrt X := by
    refine Real.le_sqrt_of_sq_le ?_
    have h := mul_le_mul_of_nonneg_right hd (sq_nonneg (root X))
    linarith only [h, root_cube X]
  have h := mul_le_mul_of_nonneg_left Real.log_two_lt_d9.le
    (show 0 ≤ 5*Real.sqrt X/6+2 by positivity)
  linarith only [h, hd, h25]

theorem powers_central {X : ℕ} (hx : 625^3 ≤ X) {s : Finset ℕ}
    (hr : ∀ n ∈ s, ∀ k ∈ s, n < 3*k)
    (hb : ∀ n ∈ s, (X:ℝ)/4 ≤ n ∧ (n:ℝ) ≤ 25*X/36) :
    (∑ n ∈ s.filter (fun n => ¬ n.Prime), vonMangoldt n) ≤ 16/25 * Real.sqrt X := by
  let t := s.filter (fun n => ¬ n.Prime)
  have hs := square_half (s := t.filter fun n => n.minFac^2 = n)
    (by exact_mod_cast (show 144 ≤ X by omega) : (144:ℝ) ≤ X)
    (fun n hn => hb n (mem_filter.mp (mem_filter.mp hn).1).1)
    (fun _ hn => (mem_filter.mp hn).2)
  have hu : (∑ n ∈ t.filter (fun n => ¬ n.minFac^2 = n), vonMangoldt n) ≤ root X := by
    refine high_powers_sharp hx ?_ ?_ ?_
    · intro n hn k hk
      exact hr n (mem_filter.mp (mem_filter.mp hn).1).1 k (mem_filter.mp (mem_filter.mp hk).1).1
    · intro n hn
      obtain ⟨hl,hu⟩ := hb n (mem_filter.mp (mem_filter.mp hn).1).1
      exact ⟨by exact_mod_cast (show (X:ℝ) ≤ 4*n by linarith only [hl]),
        by exact_mod_cast (show (n:ℝ) ≤ X by linarith only [hu,Nat.cast_nonneg (α := ℝ) X])⟩
    · exact fun _ hn => ⟨(mem_filter.mp (mem_filter.mp hn).1).2, (mem_filter.mp hn).2⟩
  rw [← sum_filter_add_sum_filter_not t (fun n => n.minFac^2 = n)]
  exact (add_le_add hs hu).trans (square_and_high hx)

theorem theta_twist_small {X : ℕ} (hx : 625^3 ≤ X) {s : Finset ℕ} {h : ℝ → ℝ}
    (hr : ∀ n ∈ s, ∀ k ∈ s, n < 3*k)
    (hb : ∀ n ∈ s, (X:ℝ)/4 ≤ n ∧ (n:ℝ) ≤ 25*X/36)
    (hs : ∀ n : ℕ, n ∉ s → vonMangoldt n * h (Real.log (n : ℝ)) = 0)
    (hh : ∀ n ∈ s, |h (Real.log (n : ℝ))| ≤ 1) {q : ℕ} (ψ : chars q) :
    ‖twist (s.filter Nat.Prime) (fun p => ((Real.log p * h (Real.log p) : ℝ) : ℂ)) q ψ -
      GoldbachR581.mangoldtSum ψ h‖ ≤ 16/25 * Real.sqrt X :=
  (theta_twist_error hs hh ψ).trans (powers_central hx hr hb)

end
end CentralRamp.Hybrid

end

section

-- SPDX-License-Identifier: Apache-2.0
/-! Finite square-root counting for the positive rows of the sieve.
Fix any one solution r. Each prime factor of d requires only a sign relative
to r. The second index records a real interval of length 2*d. -/

open Finset
namespace CentralRamp.Hybrid
noncomputable section

private def signs (d r p : ℕ) : Finset ℕ :=
  d.primeFactors.filter fun l => Nat.ModEq l p r

private theorem same_signs {d X r p q : ℕ}
    (hr : Nat.ModEq d (r^2) X) (hp : Nat.ModEq d (p^2) X)
    (hq : Nat.ModEq d (q^2) X) (he : signs d r p = signs d r q)
    (l : ℕ) (hl : l ∈ d.primeFactors) : Nat.ModEq l p q := by
  have hd := Nat.dvd_of_mem_primeFactors hl
  have : Fact l.Prime := ⟨Nat.prime_of_mem_primeFactors hl⟩
  have hsq (n : ℕ) (hn : Nat.ModEq d (n^2) X) :
      (n : ZMod l) = r ∨ (n : ZMod l) = -(r : ZMod l) := by
    apply sq_eq_sq_iff_eq_or_eq_neg.mp
    rw [← Nat.cast_pow, ← Nat.cast_pow, ZMod.natCast_eq_natCast_iff]
    exact (hn.trans hr.symm).of_dvd hd
  have hiff : Nat.ModEq l p r ↔ Nat.ModEq l q r := by
    have h := congrArg (fun s : Finset ℕ => l ∈ s) he
    simpa only [signs, mem_filter, hl, true_and] using (Iff.of_eq h)
  simp only [← ZMod.natCast_eq_natCast_iff] at hiff
  rw [← ZMod.natCast_eq_natCast_iff]
  by_cases h : (p : ZMod l) = r
  · exact h.trans (hiff.mp h).symm
  · exact ((hsq p hp).resolve_left h).trans
      ((hsq q hq).resolve_left (mt hiff.mpr h)).symm

private theorem separated {d X r p q : ℕ} (hd : Squarefree d) (ho : Odd d)
    (hr : Nat.ModEq d (r^2) X) (hp : Nat.ModEq d (p^2) X)
    (hq : Nat.ModEq d (q^2) X) (he : signs d r p = signs d r q)
    (hpo : Odd p) (hqo : Odd q) (hlt : p < q) : p + 2*d ≤ q := by
  have ha : d ∣ q - p := by
    have h := Finset.prod_primes_dvd (s := d.primeFactors) (q-p)
      (fun _ hl => (Nat.prime_of_mem_primeFactors hl).prime)
      (fun l hl => (same_signs hr hp hq he l hl).dvd')
    rwa [Nat.prod_primeFactors_of_squarefree hd] at h
  have h2 : 2 ∣ q - p := by
    rw [Nat.odd_iff] at hpo hqo
    omega
  have h := Nat.le_of_dvd (Nat.sub_pos_of_lt hlt)
    (ho.coprime_two_left.mul_dvd_of_dvd_of_dvd h2 ha)
  omega

/-- A family with spacing L in the same class and diameter bounded by b-a.
    The endpoints may both be closed. -/
theorem class_card_le {ι : Type*} {S : Finset ℕ} {C : Finset ι} (f : ℕ → ι)
    {a b L : ℝ} (hL : 0 < L) (hab : a ≤ b)
    (hs : ∀ p ∈ S, a ≤ (p : ℝ) ∧ (p : ℝ) ≤ b ∧ f p ∈ C)
    (hgap : ∀ p ∈ S, ∀ q ∈ S, f p = f q → p < q → (p : ℝ) + L ≤ q) :
    (S.card : ℝ) ≤ C.card * (1 + (b-a)/L) := by
  let index := fun p : ℕ => ⌊((p : ℝ)-a)/L⌋₊
  let K := ⌊(b-a)/L⌋₊
  have hsep (p : ℕ) (hp : p ∈ S) (q : ℕ) (hq : q ∈ S) (he : f p = f q)
      (hlt : p < q) : index p < index q := by
    have h1 : (index p : ℝ) ≤ ((p:ℝ)-a)/L :=
      Nat.floor_le (div_nonneg (sub_nonneg.mpr (hs p hp).1) hL.le)
    refine Nat.succ_le_iff.mp ((Nat.le_floor_iff
      (div_nonneg (sub_nonneg.mpr (hs q hq).1) hL.le)).mpr ?_)
    rw [Nat.cast_succ, le_div_iff₀ hL]
    linarith only [(le_div_iff₀ hL).mp h1, hgap p hp q hq he hlt]
  have hc : S.card ≤ (C ×ˢ range (K+1)).card := by
    apply card_le_card_of_injOn (fun p => (f p, index p))
    · intro p hp
      obtain ⟨_, h, h'⟩ := hs p hp
      exact mem_product.mpr ⟨h', mem_range.mpr (Nat.lt_succ_of_le
        (Nat.floor_mono (div_le_div_of_nonneg_right
          (show (p : ℝ) - a ≤ b - a by linarith only [h]) hL.le)))⟩
    · intro p hp q hq he
      obtain ⟨h, h'⟩ := Prod.mk.inj he
      rcases lt_trichotomy p q with hlt | hlt | hlt
      · exact ((hsep p hp q hq h hlt).ne h').elim
      · exact hlt
      · exact ((hsep q hq p hp h.symm hlt).ne h'.symm).elim
  rw [card_product, card_range] at hc
  have hc' : (S.card : ℝ) ≤ (C.card : ℝ) * ((K : ℝ) + 1) := by exact_mod_cast hc
  exact hc'.trans (mul_le_mul_of_nonneg_left
    (by linarith only [show (K : ℝ) ≤ (b-a)/L from
      Nat.floor_le (div_nonneg (sub_nonneg.mpr hab) hL.le)]) (Nat.cast_nonneg _))

/-- The right side is 2^ω(d) * (1 + interval length / (2*d)).
    No coprimality hypothesis on the target X is needed. -/
theorem square_roots_card {S : Finset ℕ} {d X : ℕ} (hd : Squarefree d) (ho : Odd d)
    {a b : ℝ} (hab : a ≤ b)
    (hs : ∀ p ∈ S, a ≤ (p : ℝ) ∧ (p : ℝ) ≤ b ∧ Odd p ∧ Nat.ModEq d (p^2) X) :
    (S.card : ℝ) ≤ 2 ^ d.primeFactors.card * (1 + (b-a)/(2*d)) := by
  have hd0 : (0:ℝ) < d := by exact_mod_cast Nat.pos_of_ne_zero hd.ne_zero
  rcases S.eq_empty_or_nonempty with he | ⟨r, hr⟩
  · rw [he, card_empty, Nat.cast_zero]
    have h := sub_nonneg.mpr hab
    positivity
  have hc : (d.primeFactors.powerset.card : ℝ) = 2^d.primeFactors.card := by
    rw [card_powerset, Nat.cast_pow, Nat.cast_ofNat]
  rw [← hc]
  refine class_card_le (signs d r) (by positivity) hab ?_ ?_
  · intro p hp
    obtain ⟨hl, hu, _⟩ := hs p hp
    exact ⟨hl, hu, mem_powerset.mpr (filter_subset _ _)⟩
  · intro p hp q hq h hlt
    obtain ⟨_, _, op, sp⟩ := hs p hp
    obtain ⟨_, _, oq, sq⟩ := hs q hq
    exact_mod_cast separated hd ho (hs r hr).2.2.2 sp sq h op oq hlt

end
end CentralRamp.Hybrid

end

section

-- SPDX-License-Identifier: Apache-2.0
/-! Upper bound for the signed loss from replacing the windowed Mangoldt
sum by its prime part. Only rows with μ = +1 can cost anything.
The square-root interval [a,b] is closed at both ends. -/

open Finset ArithmeticFunction CentralRamp.Explicit
namespace CentralRamp.Hybrid
noncomputable section

def rowCost (X d : ℕ) (W : ℝ) : ℝ :=
  root X + Real.log X / 2 * (2 ^ d.primeFactors.card * (1 + W / (2*d)))

def powerPrice (X : ℕ) (y W : ℝ) : ℝ :=
  ∑ d ∈ (Icc 1 ⌊y⌋₊).filter (fun d => ¬ 2 ∣ d ∧ moebius d = 1),
    (Real.log y - Real.log d) * rowCost X d W

def properRow (s : Finset ℕ) (w : ℕ → ℝ) (X d : ℕ) : ℝ :=
  ∑ n ∈ s.filter (fun n => ¬ n.Prime ∧ Nat.ModEq d n X), vonMangoldt n * w n

theorem square_row {s : Finset ℕ} {X d : ℕ} (hd : Squarefree d) (ho : Odd d)
    {a b : ℝ} (hab : a ≤ b) (ha : 2 < a)
    (hs : ∀ n ∈ s, n ≤ X ∧ Nat.ModEq d n X ∧ n.minFac^2 = n ∧
      a ≤ (n.minFac : ℝ) ∧ (n.minFac : ℝ) ≤ b) :
    (∑ n ∈ s, vonMangoldt n) ≤
      Real.log X / 2 * (2 ^ d.primeFactors.card * (1 + (b-a)/(2*d))) := by
  let T := s.filter IsPrimePow
  have hT (n : ℕ) (hn : n ∈ T) : n ∈ s ∧ IsPrimePow n := mem_filter.mp hn
  have hi : Set.InjOn Nat.minFac T := by
    intro n hn k hk he
    have hn2 := (hs n (hT n hn).1).2.2.1
    have hk2 := (hs k (hT k hk).1).2.2.1
    exact hn2.symm.trans ((congrArg (· ^ 2) he).trans hk2)
  have hcard : (T.card : ℝ) ≤ 2 ^ d.primeFactors.card * (1 + (b-a)/(2*d)) := by
    rw [← card_image_of_injOn hi]
    refine square_roots_card (X := X) hd ho hab ?_
    intro p hp
    obtain ⟨n, hn, rfl⟩ := mem_image.mp hp
    obtain ⟨h, hpn⟩ := hT n hn
    obtain ⟨_, hm, he, hl, hu⟩ := hs n h
    have hp2 : 2 < n.minFac := by exact_mod_cast ha.trans_le hl
    exact ⟨hl,hu,(Nat.minFac_prime hpn.ne_one).odd_of_ne_two hp2.ne', by rwa [he]⟩
  have ht : (∑ n ∈ T, vonMangoldt n) = ∑ n ∈ s, vonMangoldt n :=
    sum_filter_of_ne fun _ _ h => vonMangoldt_ne_zero_iff.mp h
  rw [← ht]
  calc
    _ ≤ ∑ _n ∈ T, Real.log X / 2 := by
      refine sum_le_sum fun n hn => ?_
      obtain ⟨h,hp⟩ := hT n hn
      obtain ⟨hu,_,hsq,_⟩ := hs n h
      have hn2 : (n.minFac : ℝ)^2 ≤ X := by exact_mod_cast hsq.trans_le hu
      have hl := Real.log_le_log (by have := Nat.minFac_pos n; positivity) hn2
      rw [Real.log_pow] at hl
      push_cast at hl
      rw [vonMangoldt_apply, ite_eq_left hp]
      linarith only [hl]
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul, mul_comm]
      exact mul_le_mul_of_nonneg_left hcard (div_nonneg (Real.log_natCast_nonneg X) (by norm_num))

theorem properRow_le {X d : ℕ} (hx : 625^3 ≤ X) (hd : Squarefree d) (ho : Odd d)
    {s : Finset ℕ} {w : ℕ → ℝ} {a b : ℝ} (hab : a ≤ b) (ha : 2 < a)
    (hr : ∀ n ∈ s, ∀ k ∈ s, n < 3*k)
    (hb : ∀ n ∈ s, X ≤ 4*n ∧ n ≤ X)
    (hsq : ∀ n ∈ s, w n ≠ 0 → n.minFac^2 = n → a ≤ (n.minFac : ℝ) ∧ (n.minFac : ℝ) ≤ b)
    (hw : ∀ n ∈ s, w n ≤ 1) :
    properRow s w X d ≤ rowCost X d (b-a) := by
  let T := (s.filter fun n => ¬ n.Prime ∧ Nat.ModEq d n X).filter fun n => w n ≠ 0
  have ht (n : ℕ) (hn : n ∈ T) : (n ∈ s ∧ ¬ n.Prime ∧ Nat.ModEq d n X) ∧ w n ≠ 0 :=
    ⟨mem_filter.mp (mem_filter.mp hn).1, (mem_filter.mp hn).2⟩
  have h1 : properRow s w X d ≤ ∑ n ∈ T, vonMangoldt n := by
    unfold properRow
    rw [← sum_filter_of_ne (f := fun n => vonMangoldt n * w n) (p := fun n => w n ≠ 0)
      (fun _ _ h hz => h (by rw [hz, mul_zero]))]
    exact sum_le_sum fun n hn => mul_le_of_le_one_right vonMangoldt_nonneg (hw n (ht n hn).1.1)
  refine h1.trans ?_
  rw [← sum_filter_add_sum_filter_not T (fun n => n.minFac^2 = n), add_comm, rowCost]
  refine add_le_add (high_powers_sharp hx ?_ ?_ ?_) (square_row hd ho hab ha ?_)
  · exact fun n hn k hk =>
      hr n (ht n (mem_filter.mp hn).1).1.1 k (ht k (mem_filter.mp hk).1).1.1
  · exact fun n hn => hb n (ht n (mem_filter.mp hn).1).1.1
  · exact fun n hn => ⟨(ht n (mem_filter.mp hn).1).1.2.1, (mem_filter.mp hn).2⟩
  · intro n hn
    obtain ⟨ht', he⟩ := mem_filter.mp hn
    obtain ⟨⟨hn, _, hm⟩, hw'⟩ := ht n ht'
    exact ⟨(hb n hn).2, hm, he, hsq n hn hw' he⟩

theorem properRow_nonneg {s : Finset ℕ} {w : ℕ → ℝ} (hw : ∀ n ∈ s, 0 ≤ w n) (X d : ℕ) :
    0 ≤ properRow s w X d :=
  sum_nonneg fun n hn => mul_nonneg vonMangoldt_nonneg (hw n (mem_filter.mp hn).1)

theorem signed_power_loss {X : ℕ} (hx : 625^3 ≤ X) (he : Even X) (y : ℝ)
    {s : Finset ℕ} {w : ℕ → ℝ} {a b : ℝ} (hab : a ≤ b) (ha : 2 < a)
    (hr : ∀ n ∈ s, ∀ k ∈ s, n < 3*k)
    (hb : ∀ n ∈ s, X ≤ 4*n ∧ n ≤ X)
    (hsq : ∀ n ∈ s, w n ≠ 0 → n.minFac^2 = n → a ≤ (n.minFac : ℝ) ∧ (n.minFac : ℝ) ≤ b)
    (hw : ∀ n ∈ s, 0 ≤ w n ∧ w n ≤ 1) :
    (∑ d ∈ (Icc 1 ⌊y⌋₊).filter (fun d => d.Coprime X),
      ((moebius d : ℝ) * (Real.log y - Real.log d)) * properRow s w X d) ≤
        powerPrice X y (b-a) := by
  have hw0 := fun n hn => (hw n hn).1
  have hw1 := fun n hn => (hw n hn).2
  rw [powerPrice, sum_filter, sum_filter]
  refine sum_le_sum fun d hd => ?_
  obtain ⟨hp,hy,_⟩ := real_column_mem hd
  have hu := sub_nonneg.mpr (Real.log_le_log (by positivity : 0 < (d : ℝ))
    ((Nat.le_floor_iff hy.le).mp (mem_Icc.mp hd).2))
  have hrow := properRow_nonneg hw0 X d
  by_cases h : ¬ 2 ∣ d ∧ moebius d = 1
  · have hs := moebius_ne_zero_iff_squarefree.mp (show moebius d ≠ 0 by rw [h.2]; norm_num)
    have ho := Nat.coprime_two_left.mp (Nat.prime_two.coprime_iff_not_dvd.mpr h.1)
    have hcost := properRow_le (d := d) hx hs ho hab ha hr hb hsq hw1
    rw [ite_eq_left h, h.2, Int.cast_one, one_mul]
    split
    · exact mul_le_mul_of_nonneg_left hcost hu
    · exact mul_nonneg hu (hrow.trans hcost)
  · rw [ite_eq_right h]
    split
    next hc =>
      have hn : moebius d ≠ 1 := by
        intro h1
        apply h
        refine ⟨fun h2 => ?_, h1⟩
        have := Nat.eq_one_of_dvd_coprimes hc h2 (even_iff_two_dvd.mp he)
        omega
      have hμ : (moebius d : ℝ) ≤ 0 := by
        rcases moebius_eq_or d with h0 | h1 | hneg
        · simp [h0]
        · exact (hn h1).elim
        · simp [hneg]
      exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hμ hu) hrow
    next => exact le_rfl

theorem prime_ap_split (s : Finset ℕ) (h : ℝ → ℝ) (X d : ℕ) :
    ap s (mangoldtWeight h) X d =
      ap (s.filter Nat.Prime) (fun p => ((Real.log p * h (Real.log p) : ℝ) : ℂ)) X d +
      (properRow s (fun n => h (Real.log n)) X d : ℂ) := by
  unfold ap properRow
  rw [Complex.ofReal_sum, ← sum_filter_add_sum_filter_not
    (s.filter (fun n => Nat.ModEq d n X)) Nat.Prime]
  refine congrArg₂ (· + ·) ?_ ?_
  · rw [filter_filter, filter_filter]
    refine sum_congr ?_ ?_
    · ext n
      simp only [mem_filter]
      tauto
    · intro p hp
      rw [mangoldtWeight, vonMangoldt_apply_prime (mem_filter.mp hp).2.1]
  · rw [filter_filter]
    refine sum_congr ?_ (fun _ _ => rfl)
    ext n
    simp only [mem_filter]
    tauto

/-- Subtract the upper bound only after taking the real part.
    y can be any of the cutoffs in a decomposition of the window. -/
theorem smoothed_prime_lower {X : ℕ} (hx : 625^3 ≤ X) (he : Even X)
    {y : ℝ} (hy : 1 ≤ y) {s : Finset ℕ} {h : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (ha : 2 < a)
    (hr : ∀ n ∈ s, ∀ k ∈ s, n < 3*k)
    (hb : ∀ n ∈ s, X ≤ 4*n ∧ n ≤ X)
    (hsq : ∀ n ∈ s, h (Real.log n) ≠ 0 → n.minFac^2 = n → a ≤ (n.minFac : ℝ) ∧ (n.minFac : ℝ) ≤ b)
    (hs : ∀ n : ℕ, n ∉ s → vonMangoldt n * h (Real.log (n : ℝ)) = 0)
    (hh : ∀ n ∈ s, 0 ≤ h (Real.log n) ∧ h (Real.log n) ≤ 1) :
    (traces X y (fun _ ψ => GoldbachR581.mangoldtSum ψ h)).re -
      (y + Real.log y) / 2 * Real.log y - powerPrice X y (b-a) ≤
    (∑ d ∈ (Icc 1 ⌊y⌋₊).filter (fun d => d.Coprime X),
      ((moebius d : ℝ) * (Real.log y - Real.log d)) •
        ap (s.filter Nat.Prime) (fun p => ((Real.log p * h (Real.log p) : ℝ) : ℂ)) X d).re := by
  have herr := mangoldt_conductor he hy hr hs
    (fun n hn => (abs_of_nonneg (hh n hn).1).trans_le (hh n hn).2)
  have hreal := (Complex.re_le_norm _).trans herr
  have hpp := signed_power_loss hx he y hab ha hr hb hsq hh
  unfold traces
  simp_rw [prime_ap_split, smul_add] at hreal
  rw [sum_add_distrib, Complex.sub_re, Complex.add_re, Complex.re_sum] at hreal
  simp only [Complex.re_sum, Complex.real_smul, Complex.re_ofReal_mul, Complex.ofReal_re] at hreal ⊢
  linarith only [hreal, hpp]

end
end CentralRamp.Hybrid

end

section

-- SPDX-License-Identifier: Apache-2.0
/-! Finite support and prime-power bounds for the common middle-third window. -/

open Finset ArithmeticFunction CentralRamp.Explicit CentralRamp.ZeroBridge
open GoldbachR581.Triangular CentralRamp.Edge

namespace CentralRamp.Hybrid
noncomputable section

theorem thirds_bounds_unit {x δ : ℝ} (hx : 0 < x) (hδ : 0 < δ) (hd : δ ≤ 1/40) (t : ℝ) :
    0 ≤ thirds x δ t ∧ thirds x δ t ≤ 1 := by
  have hu := window_mem_Icc hδ (t - Real.log (2*x/3))
  have hl := window_mem_Icc hδ (t - Real.log (x/3))
  have he : Real.log (2*x/3) = Real.log 2 + Real.log (x/3) := by
    rw [show 2*x/3 = 2*(x/3) by ring, Real.log_mul (by norm_num) (by positivity)]
  unfold thirds tri difference
  refine ⟨?_, by linarith only [hu.2, hl.1]⟩
  by_cases h : δ ≤ t - Real.log (x/3)
  · rw [window_eq_zero hδ h, sub_zero]
    exact hu.1
  have h' : t - Real.log (2*x/3) ≤ -δ := by linarith only [hd, h, he, Real.log_two_gt_d9]
  rw [window_eq_one h']
  exact sub_nonneg.mpr hl.2

/-- Keep the original box for the prime trace. Only nonzero square terms
need the sharper interval, whose length is sqrt X / 4. -/
theorem active_square {X n : ℕ} (hx : 0 < X) {δ : ℝ} (hδ : 0 < δ) (hd : δ ≤ 1/125)
    (hn : n ∈ Edge.box X) (hw : thirds X δ (Real.log n) ≠ 0) (he : n.minFac^2 = n) :
    57*Real.sqrt X/100 ≤ (n.minFac : ℝ) ∧ (n.minFac : ℝ) ≤ 82*Real.sqrt X/100 := by
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr (mem_Icc.mp (mem_filter.mp hn).1).1
  have hx' : 0 < (X : ℝ) := Nat.cast_pos.mpr hx
  have hlog := Real.log_le_log (by positivity : 0 < (X:ℝ)/3)
    (show (X:ℝ)/3 ≤ 2*X/3 by linarith)
  unfold thirds tri difference at hw
  have hs : (n.minFac : ℝ)^2 = n := by exact_mod_cast he
  constructor
  · have hl : -δ < Real.log n - Real.log ((X:ℝ)/3) := by
      by_contra! h
      exact hw (by rw [window_eq_one (show Real.log n - Real.log (2*(X:ℝ)/3) ≤ -δ by
        linarith only [h,hlog]), window_eq_one h, sub_self])
    have h := Real.log_le_sub_one_of_pos (show 0 < (n:ℝ)/(X/3) by positivity)
    rw [Real.log_div hn'.ne' (by positivity)] at h
    have hb := (le_div_iff₀ (by positivity : 0 < (X:ℝ)/3)).mp
      (show (124:ℝ)/125 ≤ n/((X:ℝ)/3) by linarith only [h,hl,hd])
    rw [← pow_le_pow_iff_left₀ (by positivity : 0 ≤ 57*Real.sqrt X/100)
      (Nat.cast_nonneg n.minFac) (by decide : 2 ≠ 0), div_pow, mul_pow, Real.sq_sqrt hx'.le, hs]
    linarith only [hb,hx']
  · have hu : Real.log n - Real.log (2*(X:ℝ)/3) < δ := by
      by_contra! h
      exact hw (by rw [window_eq_zero hδ h, window_eq_zero hδ
        (show δ ≤ Real.log n - Real.log ((X:ℝ)/3) by linarith only [h,hlog]), sub_self])
    have h := Real.log_le_sub_one_of_pos (show 0 < (2*(X:ℝ)/3)/n by positivity)
    rw [Real.log_div (by positivity) hn'.ne'] at h
    have hb := (le_div_iff₀ hn').mp
      (show (124:ℝ)/125 ≤ (2*(X:ℝ)/3)/n by linarith only [h,hu,hd])
    rw [← pow_le_pow_iff_left₀ (Nat.cast_nonneg n.minFac)
      (by positivity : 0 ≤ 82*Real.sqrt X/100) (by decide : 2 ≠ 0),
      div_pow, mul_pow, Real.sq_sqrt hx'.le, hs]
    linarith only [hb,hx']

theorem primeTwist_error {X : ℕ} (hx : 625^3 ≤ X) {δ : ℝ} (hδ : 0 < δ) (hd : δ ≤ 1/40)
    {q : ℕ} (ψ : chars q) :
    ‖primeTwist X δ q ψ - GoldbachR581.mangoldtSum ψ (thirds X δ)‖ ≤ 16/25 * Real.sqrt X := by
  refine theta_twist_small (s := Edge.box X) (h := thirds X δ) hx box_ratio ?_
    (off_box (by omega : 0 < X) hδ hd)
    (fun n _ => thirds_unit hδ X n) ψ
  intro n hn
  have h := (mem_filter.mp hn).2.1
  refine ⟨?_, box_upper n hn⟩
  rw [div_le_iff₀ (by norm_num)]
  exact_mod_cast (show X ≤ n * 4 by omega)

private theorem smooth_power_interval {X : ℕ} (hx : 625^3 ≤ X) (he : Even X)
    {δ : ℝ} (hδ : 0 < δ) (hd : δ ≤ 1/40) {a b : ℝ} (hab : a ≤ b) (ha : 2 < a)
    (hsq : ∀ n ∈ Edge.box X, thirds X δ (Real.log n) ≠ 0 → n.minFac^2 = n →
      a ≤ (n.minFac : ℝ) ∧ (n.minFac : ℝ) ≤ b) :
    (traces X (root X) (fun _ ψ => GoldbachR581.mangoldtSum ψ (thirds X δ))).re -
      (root X + Real.log (root X)) / 2 * Real.log (root X) -
      powerPrice X (root X) (b-a) ≤ smooth X δ := by
  have hx' : 0 < X := by omega
  have hy : 1 ≤ root X :=
    Real.one_le_rpow (by exact_mod_cast (show 1 ≤ X by omega)) (by norm_num)
  have hb (n : ℕ) (hn : n ∈ Edge.box X) : X ≤ 4*n ∧ n ≤ X := by
    simp only [Edge.box,mem_filter,mem_Icc] at hn
    omega
  have h := smoothed_prime_lower (s := Edge.box X) (h := thirds X δ)
    hx he hy hab ha box_ratio hb hsq (off_box hx' hδ hd)
    (fun _ _ => thirds_bounds_unit (by exact_mod_cast hx') hδ hd _)
  have hp : ∀ p ∈ (Edge.box X).filter Nat.Prime, p.Prime ∧ ⌊root X⌋₊ < p :=
    fun p h => ⟨(mem_filter.mp h).2, (within (by omega : 128 ≤ X) h).2.2⟩
  rw [weighted_primes _ _ _ _ hp] at h
  change _ ≤ (traces X (root X) (primeTwist X δ)).re at h
  rwa [← smooth_projection (by omega : 128 ≤ X), Complex.ofReal_re] at h

theorem smooth_power_lower {X : ℕ} (hx : 625^3 ≤ X) (he : Even X)
    {δ : ℝ} (hδ : 0 < δ) (hd : δ ≤ 1/125) :
    (traces X (root X) (fun _ ψ => GoldbachR581.mangoldtSum ψ (thirds X δ))).re -
      (root X + Real.log (root X)) / 2 * Real.log (root X) -
      powerPrice X (root X) (Real.sqrt X/4) ≤ smooth X δ := by
  have hs : 5 ≤ Real.sqrt X :=
    Real.le_sqrt_of_sq_le (by exact_mod_cast (show 5^2 ≤ X by omega))
  rw [show Real.sqrt X/4 = 82*Real.sqrt X/100 - 57*Real.sqrt X/100 by ring]
  exact smooth_power_interval (a := 57*Real.sqrt X/100) (b := 82*Real.sqrt X/100)
    hx he hδ (by linarith) (by linarith) (by linarith)
    (fun _ hn => active_square (by omega : 0 < X) hδ hd hn)

theorem smooth_power_box {X : ℕ} (hx : 625^3 ≤ X) (he : Even X)
    {δ : ℝ} (hδ : 0 < δ) (hd : δ ≤ 1/40) :
    (traces X (root X) (fun _ ψ => GoldbachR581.mangoldtSum ψ (thirds X δ))).re -
      (root X + Real.log (root X)) / 2 * Real.log (root X) -
      powerPrice X (root X) (Real.sqrt X/3) ≤ smooth X δ := by
  have hs : 5 ≤ Real.sqrt X :=
    Real.le_sqrt_of_sq_le (by exact_mod_cast (show 5^2 ≤ X by omega))
  rw [show Real.sqrt X/3 = 5*Real.sqrt X/6 - Real.sqrt X/2 by ring]
  refine smooth_power_interval (a := Real.sqrt X/2) (b := 5*Real.sqrt X/6)
    hx he hδ hd (by linarith) (by linarith) ?_
  intro n hn _ hs'
  refine square_support (Nat.cast_nonneg X) ?_ (box_upper n hn) hs'
  have hm := (mem_filter.mp hn).2.1
  rw [div_le_iff₀ (by norm_num)]
  exact_mod_cast (show X ≤ n*4 by omega)

end
end CentralRamp.Hybrid

end

section

-- SPDX-License-Identifier: Apache-2.0
/-! Interface for the four COMPACT windows. Differences of windows are
used on the zero side; differences of cutoffs are used on the prime side. -/

open Finset ArithmeticFunction GoldbachR581 GoldbachR581.Triangular
open CentralRamp.Explicit CentralRamp.ZeroBridge CentralRamp.Edge

namespace CentralRamp.Hybrid
noncomputable section

abbrev TestFamily := ℝ → ∀ q, chars q → ℂ

def gamma (X : ℕ) (δ : ℝ) (q : ℕ) (χ : chars q) : ℂ :=
  mangoldtSum χ (thirds X δ) +
    ∑' n, laplaceTransform (thirds X δ) (dirichletTrivialZero χ n)

def fourTrace (X : ℕ) (F : TestFamily) : ℝ :=
  (traces X 100 (fun q χ => F (1/250) q χ - F (1/125) q χ)).re +
  (traces X 250 (fun q χ => F (1/125) q χ - F (2/125) q χ)).re +
  (traces X 600 (fun q χ => F (2/125) q χ - F (4/125) q χ)).re +
  (traces X (root X) (F (4/125))).re

theorem fourTrace_eq (X : ℕ) (F : TestFamily) :
    fourTrace X F =
      (traces X 100 (F (1/250))).re - (traces X 100 (F (1/125))).re +
      ((traces X 250 (F (1/125))).re - (traces X 250 (F (2/125))).re) +
      ((traces X 600 (F (2/125))).re - (traces X 600 (F (4/125))).re) +
      (traces X (root X) (F (4/125))).re := by
  rw [fourTrace, ← traces_sub, ← traces_sub, ← traces_sub]
  simp only [Complex.sub_re]

theorem fourTrace_by_cutoff (X : ℕ) (F : TestFamily) :
    fourTrace X F =
      (traces X 100 (F (1/250))).re +
      ((traces X 250 (F (1/125))).re - (traces X 100 (F (1/125))).re) +
      ((traces X 600 (F (2/125))).re - (traces X 250 (F (2/125))).re) +
      ((traces X (root X) (F (4/125))).re - (traces X 600 (F (4/125))).re) := by
  rw [fourTrace_eq]
  ring

theorem fourTrace_sub (X : ℕ) (F G : TestFamily) :
    fourTrace X F - fourTrace X G = fourTrace X (fun δ q χ => F δ q χ - G δ q χ) := by
  simp only [fourTrace_eq, ← traces_sub, Complex.sub_re]
  ring

theorem compact_unit {x δ : ℝ} (hx : 0 < x) (hδ : 0 < δ) (hd : δ ≤ 4/125) (t : ℝ) :
    0 ≤ thirds x δ t ∧ thirds x δ t ≤ 1 := by
  have hu := window_mem_Icc hδ (t - Real.log (2*x/3))
  have hl := window_mem_Icc hδ (t - Real.log (x/3))
  have he : Real.log (2*x/3) = Real.log 2 + Real.log (x/3) := by
    rw [show 2*x/3 = 2*(x/3) by ring, Real.log_mul (by norm_num) (by positivity)]
  unfold thirds tri difference
  refine ⟨?_, by linarith only [hu.2, hl.1]⟩
  by_cases h : δ ≤ t - Real.log (x/3)
  · rw [window_eq_zero hδ h, sub_zero]
    exact hu.1
  have h' : t - Real.log (2*x/3) ≤ -δ := by linarith only [hd, h, he, Real.log_two_gt_d9]
  rw [window_eq_one h']
  exact sub_nonneg.mpr hl.2

theorem compact_off_box {X : ℕ} {δ : ℝ} (hx : 0 < X) (hδ : 0 < δ) (hd : δ ≤ 4/125)
    (n : ℕ) (hn : n ∉ Edge.box X) :
    vonMangoldt n * thirds X δ (Real.log n) = 0 := by
  by_cases hz : n = 0
  · simp [hz]
  have hp : (0:ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hz)
  have left {c : ℝ} (hc : 0 < c) (h : 5*(n:ℝ) ≤ 4*c) :
      Triangular.window δ (Real.log n - Real.log c) = 1 := by
    apply window_eq_one
    rw [← Real.log_div hp.ne' hc.ne']
    have h' : (n:ℝ)/c ≤ 4/5 := (div_le_iff₀ hc).mpr (by linarith)
    linarith [Real.log_le_sub_one_of_pos (show 0 < (n:ℝ)/c by positivity)]
  have right {c : ℝ} (hc : 0 < c) (h : 25*c ≤ 24*(n:ℝ)) :
      Triangular.window δ (Real.log n - Real.log c) = 0 := by
    apply window_eq_zero hδ
    have h' : c/(n:ℝ) ≤ 24/25 := (div_le_iff₀ hp).mpr (by linarith)
    have hl := Real.log_le_sub_one_of_pos (show 0 < c/(n:ℝ) by positivity)
    rw [Real.log_div hc.ne' hp.ne'] at hl
    linarith
  unfold thirds tri Triangular.difference
  by_cases hl : 4*X ≤ 15*n
  · have hu : (25:ℝ)*X ≤ 36*n := by
      simp only [Edge.box,mem_filter,mem_Icc] at hn
      exact_mod_cast (show 25*X ≤ 36*n by omega)
    rw [right (by positivity : 0 < 2*(X:ℝ)/3) (by linarith),
      right (by positivity : 0 < (X:ℝ)/3) (by linarith),sub_self,mul_zero]
  · have ht : (15:ℝ)*n ≤ 4*X := by exact_mod_cast (le_of_not_ge hl)
    rw [left (by positivity : 0 < 2*(X:ℝ)/3) (by linarith),
      left (by positivity : 0 < (X:ℝ)/3) (by linarith),sub_self,mul_zero]

/-- The larger window has log width up to log 2 + 0.064. -/
theorem compact_bounds {x δ : ℝ} (hx : 128 ≤ x) (hd : δ ≤ 4/125) :
    Real.log (x/3) ≤ Real.log (2*x/3) ∧
    2 ≤ Real.log (x/3)-δ ∧ Real.log (2*x/3) - Real.log (x/3) + 2*δ ≤ 4/5 := by
  have he : Real.log (2*x/3) = Real.log 2 + Real.log (x/3) := by
    rw [show 2*x/3 = 2*(x/3) by ring, Real.log_mul (by norm_num) (by linarith)]
  have h8 := Real.log_le_log (show (0:ℝ) < 2^3 by norm_num)
    (show (2:ℝ)^3 ≤ x/3 by linarith)
  rw [Real.log_pow] at h8
  push_cast at h8
  exact ⟨by linarith [Real.log_two_gt_d9], by linarith [Real.log_two_gt_d9],
    by linarith [Real.log_two_lt_d9]⟩

open MeasureTheory Set in
theorem compact_trivial {X : ℕ} (hx : 128 ≤ X) {δ : ℝ} (hδ : 0 < δ) (hd : δ ≤ 4/125)
    {q : ℕ} [NeZero q] (χ : chars q) :
    ‖gamma X δ q χ - mangoldtSum χ (thirds X δ)‖ ≤ 1 := by
  obtain ⟨huv,ha,hw⟩ := compact_bounds (by exact_mod_cast hx : (128:ℝ) ≤ X) hd
  let a := Real.log ((X:ℝ)/3) - δ
  let b := Real.log (2*(X:ℝ)/3) + δ
  have ha₀ : 0 < a := by dsimp [a]; linarith
  have hab : a ≤ b := by dsimp [a,b]; linarith
  have hw' : b-a ≤ 4/5 := by dsimp [a,b]; linarith
  have hh : Continuous (thirds X δ) := tri_continuous _ _ hδ
  have hs : tsupport (thirds X δ) ⊆ Set.Icc a b := tri_support huv hδ
  have hu : ∀ t, ‖thirds X δ t‖ ≤ 1 := fun _ => norm_difference_le_one hδ hδ _
  have hi : Integrable (thirds X δ) := hh.integrable_of_hasCompactSupport
    (isCompact_Icc.of_isClosed_subset isClosed_closure hs : HasCompactSupport (thirds X δ))
  have hsum := summable_norm_laplace_dirichletTrivialZero χ hi
    (subset_closure.trans (hs.trans Set.Icc_subset_Ici_self)) ha₀
  rw [gamma,add_sub_cancel_left]
  refine (norm_tsum_le_tsum_norm hsum).trans ((trivial_abs_le χ ha₀ hab hh hs hu).trans ?_)
  have he : Real.exp (-2*a) ≤ 1/5 := by
    rw [neg_mul, Real.exp_neg, inv_eq_one_div, div_le_div_iff₀ (Real.exp_pos _) (by norm_num)]
    have ha' : 2 ≤ a := ha
    linarith only [ha',Real.add_one_le_exp (2*a)]
  rw [← div_eq_mul_inv, div_le_one (by linarith)]
  linarith only [hw',he]

end
end CentralRamp.Hybrid

end
