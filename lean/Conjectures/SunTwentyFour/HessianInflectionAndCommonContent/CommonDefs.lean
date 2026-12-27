import Mathlib

namespace SunHessianInflection

open Finset

/-!
# Common definitions, algebraic certificates, and Conjunct 1

Frozen-matching definitions for `F0`, `eC`, `rho`, `Psi`, `Kd`, `beta`, `chi4`,
together with exact `ℤ`-Bézout certificates for `F0`, its Hessian `Hpoly`, the
tangential cubic `C3poly`, and the dual Hessian quartics `B1`, `B2`, plus the
unconditional proof of Conjunct 1 (`B1 ≠ 0 ∧ B2 ≠ 0` on nonzero integer pairs).
-/

def F0 (a t : ℕ) : ℕ := a ^ 4 + (t * (a + 6 * t)) ^ 2

noncomputable def eC (θ : ℝ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ))

def rho (d N : ℕ) : ℕ :=
  ((Finset.range d ×ˢ Finset.range d).filter (fun z => F0 z.1 z.2 % d = N % d)).card

noncomputable def Psi (d N : ℕ) (h : ℤ × ℤ) : ℂ :=
  ∑ z ∈ Finset.range d ×ˢ Finset.range d,
    if F0 z.1 z.2 % d = N % d then
      eC ((((h.1 * (z.1 : ℤ) + h.2 * (z.2 : ℤ)) : ℤ) : ℝ) / (d : ℝ))
    else 0

noncomputable def Kd (d N : ℕ) (h : ℤ × ℤ) : ℂ :=
  ((Real.sqrt (d : ℝ) : ℂ)⁻¹) * Psi d N h

noncomputable def beta (N r m : ℕ) : ℂ :=
  ∏ p ∈ m.primeFactors.filter (fun p => ¬ (p ∣ r)), ((rho p N : ℂ) / (p : ℂ))

def chi4 (n : ℕ) : ℤ :=
  if n % 4 = 1 then 1 else if n % 4 = 3 then -1 else 0

def Lbad (N : ℕ) : ℕ := 6 * 11 * 59 * 577 * N

/-! ### Polynomials and derivatives over `ℤ` -/

def F0Z (a t : ℤ) : ℤ := a ^ 4 + (t * (a + 6 * t)) ^ 2

def FaZ (a t : ℤ) : ℤ := 4 * a ^ 3 + 2 * a * t ^ 2 + 12 * t ^ 3

def FtZ (a t : ℤ) : ℤ := 2 * a ^ 2 * t + 36 * a * t ^ 2 + 144 * t ^ 3

def FaaZ (a t : ℤ) : ℤ := 12 * a ^ 2 + 2 * t ^ 2

def FatZ (a t : ℤ) : ℤ := 4 * a * t + 36 * t ^ 2

def FttZ (a t : ℤ) : ℤ := 2 * a ^ 2 + 72 * a * t + 432 * t ^ 2

def Hpoly (a t : ℤ) : ℤ :=
  2 * a ^ 4 + 72 * a ^ 3 * t + 431 * a ^ 2 * t ^ 2 - 12 * a * t ^ 3 - 36 * t ^ 4

def C3q (a t : ℤ) : ℤ :=
  -12 * a ^ 4 + a ^ 3 * t + 18 * a ^ 2 * t ^ 2 + 144 * a * t ^ 3 + 432 * t ^ 4

def C3poly (a t : ℤ) : ℤ := a * (a + 12 * t) * C3q a t

def B1 (h1 h2 : ℤ) : ℤ := h1 ^ 4 - 2244674 * h1 ^ 2 * h2 ^ 2 + 577 * h2 ^ 4

def B2 (h1 h2 : ℤ) : ℤ :=
  (12 * h1 - h2) ^ 4 - 2244674 * (12 * h1 - h2) ^ 2 * h2 ^ 2 + 577 * h2 ^ 4

def B1u (u v : ℤ) : ℤ := 4 * u ^ 3 - 4489348 * u * v ^ 2

def B1v (u v : ℤ) : ℤ := -4489348 * u ^ 2 * v + 2308 * v ^ 3

theorem F0Z_natCast (a t : ℕ) : F0Z (a : ℤ) (t : ℤ) = (F0 a t : ℤ) := by
  simp only [F0Z, F0]
  push_cast
  ring

theorem B2_eq_B1 (h1 h2 : ℤ) : B2 h1 h2 = B1 (12 * h1 - h2) h2 := rfl

theorem euler_F0Z (a t : ℤ) : a * FaZ a t + t * FtZ a t = 4 * F0Z a t := by
  simp only [FaZ, FtZ, F0Z]
  ring

theorem hessian_det_eq (a t : ℤ) :
    FaaZ a t * FttZ a t - FatZ a t ^ 2 = 12 * Hpoly a t := by
  simp only [FaaZ, FttZ, FatZ, Hpoly]
  ring

theorem F0Z_taylor (a t u v : ℤ) :
    F0Z (a + u) (t + v) =
      F0Z a t + (u * FaZ a t + v * FtZ a t) +
      (6 * a ^ 2 * u ^ 2 + a ^ 2 * v ^ 2 + 4 * a * t * u * v + 36 * a * t * v ^ 2 +
        t ^ 2 * u ^ 2 + 36 * t ^ 2 * u * v + 216 * t ^ 2 * v ^ 2) +
      (4 * a * u ^ 3 + 2 * t * u ^ 2 * v + u * v ^ 2 * (2 * a + 36 * t) +
        v ^ 3 * (12 * a + 144 * t)) +
      F0Z u v := by
  simp only [F0Z, FaZ, FtZ]
  ring

theorem F0Z_tangent_taylor (a t s : ℤ) :
    F0Z (a - s * FtZ a t) (t + s * FaZ a t) =
      F0Z a t + 8 * F0Z a t * Hpoly a t * s ^ 2 -
      64 * F0Z a t * C3poly a t * s ^ 3 +
      F0Z (-FtZ a t) (FaZ a t) * s ^ 4 := by
  simp only [F0Z, FaZ, FtZ, Hpoly, C3poly, C3q]
  ring

/-! ### Conjunct 1: nonvanishing of `B1` and `B2` on nonzero integer pairs -/

private lemma five_dvd_of_five_dvd_B1 {h1 h2 : ℤ} (h : (5 : ℤ) ∣ B1 h1 h2) :
    (5 : ℤ) ∣ h1 ∧ (5 : ℤ) ∣ h2 := by
  have hmod : B1 h1 h2 % 5 = 0 := Int.emod_eq_zero_of_dvd h
  have hred : ((h1 % 5) ^ 4 + (h1 % 5) ^ 2 * (h2 % 5) ^ 2 + 2 * (h2 % 5) ^ 4) % 5 = 0 := by
    have heq :
        B1 h1 h2 % 5 =
          ((h1 % 5) ^ 4 + (h1 % 5) ^ 2 * (h2 % 5) ^ 2 + 2 * (h2 % 5) ^ 4) % 5 := by
      unfold B1
      have h1e : h1 = 5 * (h1 / 5) + h1 % 5 := (Int.mul_ediv_add_emod h1 5).symm
      have h2e : h2 = 5 * (h2 / 5) + h2 % 5 := (Int.mul_ediv_add_emod h2 5).symm
      conv_lhs => rw [h1e, h2e]
      set q1 := h1 / 5
      set r1 := h1 % 5
      set q2 := h2 / 5
      set r2 := h2 % 5
      have hdiv :
          (5 : ℤ) ∣
            ((5 * q1 + r1) ^ 4 - 2244674 * (5 * q1 + r1) ^ 2 * (5 * q2 + r2) ^ 2 +
              577 * (5 * q2 + r2) ^ 4) -
            (r1 ^ 4 + r1 ^ 2 * r2 ^ 2 + 2 * r2 ^ 4) := by
        refine ⟨125 * q1 ^ 4 + 100 * q1 ^ 3 * r1 + 30 * q1 ^ 2 * r1 ^ 2 + 4 * q1 * r1 ^ 3 -
          280584250 * q1 ^ 2 * q2 ^ 2 - 112233700 * q1 ^ 2 * q2 * r2 -
          11223370 * q1 ^ 2 * r2 ^ 2 - 112233700 * q1 * r1 * q2 ^ 2 -
          44893480 * q1 * r1 * q2 * r2 - 4489348 * q1 * r1 * r2 ^ 2 -
          11223370 * r1 ^ 2 * q2 ^ 2 - 4489348 * r1 ^ 2 * q2 * r2 -
          448935 * r1 ^ 2 * r2 ^ 2 + 72125 * q2 ^ 4 + 57700 * q2 ^ 3 * r2 +
          17310 * q2 ^ 2 * r2 ^ 2 + 2308 * q2 * r2 ^ 3 + 115 * r2 ^ 4, ?_⟩
        ring
      exact Int.ModEq.eq (Int.modEq_iff_dvd.mpr (by simpa [neg_sub] using hdiv.neg_right))
    linarith
  have h1lo : 0 ≤ h1 % 5 := Int.emod_nonneg h1 (by norm_num)
  have h1hi : h1 % 5 < 5 := Int.emod_lt_of_pos h1 (by norm_num)
  have h2lo : 0 ≤ h2 % 5 := Int.emod_nonneg h2 (by norm_num)
  have h2hi : h2 % 5 < 5 := Int.emod_lt_of_pos h2 (by norm_num)
  have h0 : h1 % 5 = 0 ∧ h2 % 5 = 0 := by
    have : h1 % 5 = 0 ∨ h1 % 5 = 1 ∨ h1 % 5 = 2 ∨ h1 % 5 = 3 ∨ h1 % 5 = 4 := by omega
    have : h2 % 5 = 0 ∨ h2 % 5 = 1 ∨ h2 % 5 = 2 ∨ h2 % 5 = 3 ∨ h2 % 5 = 4 := by omega
    rcases ‹h1 % 5 = 0 ∨ _› with h1v | h1v | h1v | h1v | h1v <;>
    rcases ‹h2 % 5 = 0 ∨ _› with h2v | h2v | h2v | h2v | h2v <;>
    simp [h1v, h2v] at hred ⊢
  exact ⟨Int.dvd_of_emod_eq_zero h0.1, Int.dvd_of_emod_eq_zero h0.2⟩

theorem B1_ne_zero (h1 h2 : ℤ) (h : h1 ≠ 0 ∨ h2 ≠ 0) : B1 h1 h2 ≠ 0 := by
  suffices ∀ n : ℕ, ∀ a b : ℤ, a.natAbs + b.natAbs = n → (a ≠ 0 ∨ b ≠ 0) → B1 a b ≠ 0 from
    this (h1.natAbs + h2.natAbs) h1 h2 rfl h
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro a b hsum hnz hzero
    have hdvd : (5 : ℤ) ∣ B1 a b := by rw [hzero]; exact dvd_zero 5
    obtain ⟨⟨a', ha'⟩, ⟨b', hb'⟩⟩ := five_dvd_of_five_dvd_B1 hdvd
    have hB' : B1 a' b' = 0 := by
      have hscale : B1 a b = 625 * B1 a' b' := by
        rw [ha', hb']; simp only [B1]; ring
      omega
    have hnz' : a' ≠ 0 ∨ b' ≠ 0 := by
      rcases hnz with ha | hb
      · left; intro h0; apply ha; simp [ha', h0]
      · right; intro h0; apply hb; simp [hb', h0]
    have hpos : 0 < a'.natAbs + b'.natAbs := by
      rcases hnz' with ha'0 | hb'0
      · exact Nat.add_pos_left (Int.natAbs_pos.mpr ha'0) _
      · exact Nat.add_pos_right _ (Int.natAbs_pos.mpr hb'0)
    have hlt : a'.natAbs + b'.natAbs < n := by
      have ha_abs : a.natAbs = 5 * a'.natAbs := by rw [ha', Int.natAbs_mul]; norm_num
      have hb_abs : b.natAbs = 5 * b'.natAbs := by rw [hb', Int.natAbs_mul]; norm_num
      omega
    exact ih (a'.natAbs + b'.natAbs) hlt a' b' rfl hnz' hB'

theorem B2_ne_zero (h1 h2 : ℤ) (h : h1 ≠ 0 ∨ h2 ≠ 0) : B2 h1 h2 ≠ 0 := by
  rw [B2_eq_B1]
  apply B1_ne_zero
  rcases h with h1n | h2n
  · by_cases h2z : h2 = 0
    · left; subst h2z; omega
    · right; exact h2z
  · right; exact h2n

theorem conjunct1 :
    ∀ h1 h2 : ℤ, (h1 ≠ 0 ∨ h2 ≠ 0) → B1 h1 h2 ≠ 0 ∧ B2 h1 h2 ≠ 0 :=
  fun h1 h2 h => ⟨B1_ne_zero h1 h2 h, B2_ne_zero h1 h2 h⟩

/-! ### Exact `ℤ`-Bézout certificates -/

theorem bezout_Hpoly_a12t_t (a t : ℤ) :
    (-1) * Hpoly a t +
      (2 * a ^ 3 + 48 * a ^ 2 * t - 145 * a * t ^ 2 + 1728 * t ^ 3) * (a + 12 * t) =
      20772 * t ^ 4 := by
  simp only [Hpoly]; ring

theorem bezout_Hpoly_a12t_a (a t : ℤ) :
    (-576) * Hpoly a t +
      (1729 * a ^ 3 + 20724 * a ^ 2 * t - 432 * a * t ^ 2 - 1728 * t ^ 3) * (a + 12 * t) =
      577 * a ^ 4 := by
  simp only [Hpoly]; ring

theorem bezout_Hpoly_C3q_t (a t : ℤ) :
    (-1129260 * a ^ 3 + 2385505 * a ^ 2 * t + 1191468 * a * t ^ 2 + 12195432 * t ^ 3) * Hpoly a t +
      (-188210 * a ^ 3 - 6393660 * a ^ 2 * t - 26862767 * a * t ^ 2 + 81902454 * t ^ 3) * C3q a t =
      34942824576 * t ^ 7 := by
  simp only [Hpoly, C3q]; ring

theorem bezout_Hpoly_C3q_a (a t : ℤ) :
    (721 * a ^ 2 + 10380 * a * t + 62280 * t ^ 2) * Hpoly a t +
      (-62292 * a ^ 2 + 865 * a * t + 5190 * t ^ 2) * C3q a t =
      748946 * a ^ 6 := by
  simp only [Hpoly, C3q]; ring

theorem bezout_F0Z_Hpoly_t (a t : ℤ) :
    (-144 * a ^ 3 - 4898 * a ^ 2 * t - 20712 * a * t ^ 2 + 63145 * t ^ 3) * F0Z a t +
      (72 * a ^ 3 - 143 * a ^ 2 * t + 60 * a * t ^ 2 + 829 * t ^ 3) * Hpoly a t =
      2243376 * t ^ 7 := by
  simp only [F0Z, Hpoly]; ring

theorem bezout_F0Z_Hpoly_a (a t : ℤ) :
    (1729 * a ^ 2 - 24 * a * t - 144 * t ^ 2) * F0Z a t +
      (a ^ 2 - 24 * a * t - 144 * t ^ 2) * Hpoly a t =
      1731 * a ^ 6 := by
  simp only [F0Z, Hpoly]; ring

theorem bezout_B1_B1u_v (u v : ℤ) :
    (-4489348 * u ^ 2 + 5038561363968 * v ^ 2) * B1 u v +
      (1122337 * u ^ 3 - 2519280682561 * u * v ^ 2) * B1u u v =
      2907249907009536 * v ^ 6 := by
  simp only [B1, B1u]; ring

theorem bezout_B1_B1v_u (u v : ℤ) :
    (5038561363968 * u ^ 2 - 2590353796 * v ^ 2) * B1 u v +
      (-2519280682561 * u ^ 2 * v + 647588449 * v ^ 3) * B1v u v =
      5038561363968 * u ^ 6 := by
  simp only [B1, B1v]; ring

theorem bezout_stat_Hpoly_t (a t h1 h2 : ℤ) :
    (-7788 * a ^ 3 * h1 ^ 3 - 787966 * a ^ 3 * h1 ^ 2 * h2 + 22638864 * a ^ 3 * h1 * h2 ^ 2 -
        1629808 * a ^ 3 * h2 ^ 3 - 228456 * a ^ 2 * h1 ^ 3 * t -
        22393956 * a ^ 2 * h1 ^ 2 * h2 * t + 759860064 * a ^ 2 * h1 * h2 ^ 2 * t -
        54126624 * a ^ 2 * h2 ^ 3 * t - 183162 * a * h1 ^ 3 * t ^ 2 +
        419975 * a * h1 ^ 2 * h2 * t ^ 2 + 2902266552 * a * h1 * h2 ^ 2 * t ^ 2 -
        187935112 * a * h2 ^ 3 * t ^ 2 + 769860 * h1 ^ 3 * t ^ 3 +
        1678746 * h1 ^ 2 * h2 * t ^ 3 - 11767105584 * h1 * h2 ^ 2 * t ^ 3 +
        978327120 * h2 ^ 3 * t ^ 3) * (h1 * FtZ a t - h2 * FaZ a t) +
      (-15576 * a ^ 2 * h1 ^ 3 * h2 - 1575932 * a ^ 2 * h1 ^ 2 * h2 ^ 2 +
        45277728 * a ^ 2 * h1 * h2 ^ 3 - 3259616 * a ^ 2 * h2 ^ 4 + 7788 * a * h1 ^ 4 * t +
        891790 * a * h1 ^ 3 * h2 * t - 10693224 * a * h1 ^ 2 * h2 ^ 2 * t -
        108648272 * a * h1 * h2 ^ 3 * t + 9092928 * a * h2 ^ 4 * t + 88272 * h1 ^ 4 * t ^ 2 +
        7455420 * h1 ^ 3 * h2 * t ^ 2 - 442738222 * h1 ^ 2 * h2 ^ 2 * t ^ 2 +
        64622544 * h1 * h2 ^ 3 * t ^ 2 - 2398192 * h2 ^ 4 * t ^ 2) * Hpoly a t =
      5193 * B2 h1 h2 * t ^ 6 := by
  simp only [FaZ, FtZ, Hpoly, B2]; ring

theorem bezout_stat_Hpoly_a (a t h1 h2 : ℤ) :
    (-645594624 * a ^ 3 * h1 ^ 3 + 46715937408 * a ^ 3 * h1 ^ 2 * h2 -
        7772538816 * a ^ 3 * h1 * h2 ^ 2 + 323585856 * a ^ 3 * h2 ^ 3 -
        7738172352 * a ^ 2 * h1 ^ 3 * t + 1288201536 * a ^ 2 * h1 ^ 2 * h2 * t -
        53488368 * a ^ 2 * h1 * h2 ^ 2 * t - 8640 * a ^ 2 * h2 ^ 3 * t +
        161336448 * a * h1 ^ 3 * t ^ 2 - 3918383424 * a * h1 ^ 2 * h2 * t ^ 2 +
        649515456 * a * h1 * h2 ^ 2 * t ^ 2 - 26998272 * a * h2 ^ 3 * t ^ 2 +
        645345792 * h1 ^ 3 * t ^ 3 - 161336448 * h1 ^ 2 * h2 * t ^ 3 +
        12695616 * h1 * h2 ^ 2 * t ^ 3 - 311040 * h2 ^ 3 * t ^ 3) * (h1 * FtZ a t - h2 * FaZ a t) +
      (5982336 * a ^ 2 * h1 ^ 4 - 1293183360 * a ^ 2 * h1 ^ 3 * h2 +
        179387424 * a ^ 2 * h1 ^ 2 * h2 ^ 2 - 2968704 * a ^ 2 * h1 * h2 ^ 3 -
        249984 * a ^ 2 * h2 ^ 4 + 430230528 * a * h1 ^ 4 * t -
        15637681152 * a * h1 ^ 3 * h2 * t + 3890994624 * a * h1 ^ 2 * h2 ^ 2 * t -
        323689248 * a * h1 * h2 ^ 3 * t + 8982144 * a * h2 ^ 4 * t +
        2581383168 * h1 ^ 4 * t ^ 2 - 860461056 * h1 ^ 3 * h2 * t ^ 2 +
        104561280 * h1 ^ 2 * h2 ^ 2 * t ^ 2 - 5476032 * h1 * h2 ^ 3 * t ^ 2 +
        103680 * h2 ^ 4 * t ^ 2) * Hpoly a t =
      577 * B2 h1 h2 * a ^ 6 := by
  simp only [FaZ, FtZ, Hpoly, B2]; ring

/-! ### Prime-divisibility corollaries from the Bézout certificates -/

private lemma not_prime_dvd_of_not_dvd_mul {p A B : ℕ}
    (h : ¬ p ∣ A * B) : ¬ p ∣ A ∧ ¬ p ∣ B :=
  ⟨fun hA => h (dvd_mul_of_dvd_left hA B), fun hB => h (dvd_mul_of_dvd_right hB A)⟩

private lemma int_not_dvd_of_nat {p k : ℕ} (h : ¬ p ∣ k) : ¬ (p : ℤ) ∣ (k : ℤ) := by
  intro hd
  exact h (Int.natCast_dvd_natCast.mp hd)

private lemma not_both_dvd_of_F0Z {p N : ℕ} {a t : ℤ} (hpN : ¬ p ∣ N)
    (hF : (p : ℤ) ∣ F0Z a t - (N : ℤ)) : ¬ ((p : ℤ) ∣ a ∧ (p : ℤ) ∣ t) := by
  rintro ⟨ha, ht⟩
  have hF0 : (p : ℤ) ∣ F0Z a t := by
    obtain ⟨a', rfl⟩ := ha
    obtain ⟨t', rfl⟩ := ht
    refine ⟨(p : ℤ) ^ 3 * a' ^ 4 + (p : ℤ) ^ 3 * (t' * (a' + 6 * t')) ^ 2, ?_⟩
    simp only [F0Z]; ring
  have hN : (p : ℤ) ∣ (N : ℤ) := by
    have := dvd_sub hF0 hF
    simpa using this
  exact hpN (Int.natCast_dvd_natCast.mp hN)

theorem grad_not_both_dvd {p N : ℕ} {a t : ℤ} (hp : p.Prime) (hpN : ¬ p ∣ 2 * N)
    (hF : (p : ℤ) ∣ F0Z a t - (N : ℤ)) : ¬ ((p : ℤ) ∣ FaZ a t ∧ (p : ℤ) ∣ FtZ a t) := by
  rintro ⟨hFa, hFt⟩
  have h4F : (p : ℤ) ∣ 4 * F0Z a t := by
    rw [← euler_F0Z]
    exact dvd_add (dvd_mul_of_dvd_right hFa a) (dvd_mul_of_dvd_right hFt t)
  have h4N : (p : ℤ) ∣ (4 * N : ℤ) := by
    have := dvd_sub h4F (dvd_mul_of_dvd_right hF 4)
    simpa [mul_sub] using this
  have h4N' : p ∣ 4 * N := Int.natCast_dvd_natCast.mp (by exact_mod_cast h4N)
  rcases hp.dvd_mul.mp h4N' with h4 | hN
  · have h2 : p ∣ 2 := by
      have : p ∣ 2 * 2 := by simpa using h4
      rcases hp.dvd_mul.mp this with h | h <;> exact h
    exact hpN (dvd_mul_of_dvd_left h2 N)
  · exact hpN (dvd_mul_of_dvd_right hN 2)

private lemma prime_pow_dvd_of_coprime_mul {p j : ℕ} {c x : ℤ} (hp : p.Prime)
    (hc : ¬ (p : ℤ) ∣ c) (h : (p : ℤ) ^ j ∣ c * x) : (p : ℤ) ^ j ∣ x := by
  have hcop : IsCoprime ((p : ℤ) ^ j) c := by
    apply IsCoprime.pow_left
    exact (Prime.coprime_iff_not_dvd (Nat.prime_iff_prime_int.mp hp)).mpr hc
  exact hcop.dvd_of_dvd_mul_left h

theorem dvd_B2_of_stat_Hpoly {p N j : ℕ} {a t h1 h2 : ℤ} (hp : p.Prime)
    (hbad : ¬ p ∣ 6 * 577 * N)
    (hF : (p : ℤ) ∣ F0Z a t - (N : ℤ))
    (hstat : (p : ℤ) ^ j ∣ h1 * FtZ a t - h2 * FaZ a t)
    (hH : (p : ℤ) ^ j ∣ Hpoly a t) :
    (p : ℤ) ^ j ∣ B2 h1 h2 := by
  have hp6577 : ¬ p ∣ 6 * 577 := (not_prime_dvd_of_not_dvd_mul hbad).1
  have hpN : ¬ p ∣ N := (not_prime_dvd_of_not_dvd_mul hbad).2
  have hp3 : ¬ p ∣ 3 := fun h => hp6577 (dvd_mul_of_dvd_left (dvd_trans h (by norm_num)) 577)
  have hp577 : ¬ p ∣ 577 := fun h => hp6577 (dvd_mul_of_dvd_right h 6)
  have hnotboth := not_both_dvd_of_F0Z hpN hF
  by_cases ha : (p : ℤ) ∣ a
  · have ht : ¬ (p : ℤ) ∣ t := fun ht => hnotboth ⟨ha, ht⟩
    have hdiv : (p : ℤ) ^ j ∣ (5193 * t ^ 6) * B2 h1 h2 := by
      have hlin : (p : ℤ) ^ j ∣ 5193 * B2 h1 h2 * t ^ 6 := by
        rw [← bezout_stat_Hpoly_t a t h1 h2]
        exact dvd_add (dvd_mul_of_dvd_right hstat _) (dvd_mul_of_dvd_right hH _)
      simpa [mul_comm, mul_left_comm, mul_assoc] using hlin
    have h5193 : ¬ (p : ℤ) ∣ 5193 := by
      intro hd
      have hnat : p ∣ 5193 := Int.natCast_dvd_natCast.mp (by exact_mod_cast hd)
      have hfac : p ∣ 3 * 3 * 577 := by simpa using hnat
      rcases hp.dvd_mul.mp hfac with h9 | h5
      · rcases hp.dvd_mul.mp h9 with h | h <;> exact hp3 h
      · exact hp577 h5
    have hpint : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
    have hc : ¬ (p : ℤ) ∣ 5193 * t ^ 6 := by
      intro hd
      rcases hpint.dvd_or_dvd hd with h1' | h2'
      · exact h5193 h1'
      · exact ht (hpint.dvd_of_dvd_pow h2')
    exact prime_pow_dvd_of_coprime_mul hp hc hdiv
  · have hdiv : (p : ℤ) ^ j ∣ (577 * a ^ 6) * B2 h1 h2 := by
      have hlin : (p : ℤ) ^ j ∣ 577 * B2 h1 h2 * a ^ 6 := by
        rw [← bezout_stat_Hpoly_a a t h1 h2]
        exact dvd_add (dvd_mul_of_dvd_right hstat _) (dvd_mul_of_dvd_right hH _)
      simpa [mul_comm, mul_left_comm, mul_assoc] using hlin
    have h577z : ¬ (p : ℤ) ∣ 577 := int_not_dvd_of_nat hp577
    have hpint : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
    have hc : ¬ (p : ℤ) ∣ 577 * a ^ 6 := by
      intro hd
      rcases hpint.dvd_or_dvd hd with h1' | h2'
      · exact h577z h1'
      · exact ha (hpint.dvd_of_dvd_pow h2')
    exact prime_pow_dvd_of_coprime_mul hp hc hdiv

private lemma prime_not_dvd_Lbad_factors {p N : ℕ}
    (hbad : ¬ p ∣ Lbad N) :
    ¬ p ∣ 2 ∧ ¬ p ∣ 3 ∧ ¬ p ∣ 11 ∧ ¬ p ∣ 59 ∧ ¬ p ∣ 577 ∧ ¬ p ∣ N := by
  unfold Lbad at hbad
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h; exact hbad (dvd_trans h (by exact ⟨3 * 11 * 59 * 577 * N, by ring⟩))
  · intro h; exact hbad (dvd_trans h (by exact ⟨2 * 11 * 59 * 577 * N, by ring⟩))
  · intro h; exact hbad (dvd_trans h (by exact ⟨6 * 59 * 577 * N, by ring⟩))
  · intro h; exact hbad (dvd_trans h (by exact ⟨6 * 11 * 577 * N, by ring⟩))
  · intro h; exact hbad (dvd_trans h (by exact ⟨6 * 11 * 59 * N, by ring⟩))
  · intro h; exact hbad (dvd_mul_of_dvd_right h _)

theorem not_dvd_C3poly_of_dvd_Hpoly {p N : ℕ} {a t : ℤ} (hp : p.Prime)
    (hbad : ¬ p ∣ Lbad N)
    (hF : (p : ℤ) ∣ F0Z a t - (N : ℤ))
    (hH : (p : ℤ) ∣ Hpoly a t) :
    ¬ (p : ℤ) ∣ C3poly a t := by
  obtain ⟨hp2, hp3, hp11, hp59, hp577, hpN⟩ := prime_not_dvd_Lbad_factors hbad
  have hpint : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hnotboth := not_both_dvd_of_F0Z hpN hF
  intro hC3
  unfold C3poly at hC3
  rcases hpint.dvd_or_dvd hC3 with h12 | hq
  · rcases hpint.dvd_or_dvd h12 with ha | ha12
    · have ht : ¬ (p : ℤ) ∣ t := fun ht => hnotboth ⟨ha, ht⟩
      have h36 : (p : ℤ) ∣ -36 * t ^ 4 := by
        have hdiff : (p : ℤ) ∣ Hpoly a t -
            (2 * a ^ 3 + 72 * a ^ 2 * t + 431 * a * t ^ 2 - 12 * t ^ 3) * a :=
          dvd_sub hH (dvd_mul_of_dvd_right ha _)
        have heq : Hpoly a t -
            (2 * a ^ 3 + 72 * a ^ 2 * t + 431 * a * t ^ 2 - 12 * t ^ 3) * a = -36 * t ^ 4 := by
          simp only [Hpoly]; ring
        rwa [heq] at hdiff
      have h36' : (p : ℤ) ∣ (36 : ℤ) * t ^ 4 := by simpa using h36.neg_right
      rcases hpint.dvd_or_dvd h36' with h36d | htd
      · have hnat : p ∣ 2 * 2 * 3 * 3 := Int.natCast_dvd_natCast.mp (by exact_mod_cast h36d)
        rcases hp.dvd_mul.mp hnat with h1 | h3
        · rcases hp.dvd_mul.mp h1 with h2 | h3
          · rcases hp.dvd_mul.mp h2 with h | h <;> exact hp2 h
          · exact hp3 h3
        · exact hp3 h3
      · exact ht (hpint.dvd_of_dvd_pow htd)
    · by_cases ha : (p : ℤ) ∣ a
      · have ht : ¬ (p : ℤ) ∣ t := fun ht => hnotboth ⟨ha, ht⟩
        have hlin : (p : ℤ) ∣ 20772 * t ^ 4 := by
          rw [← bezout_Hpoly_a12t_t a t]
          exact dvd_add (dvd_mul_of_dvd_right hH _) (dvd_mul_of_dvd_right ha12 _)
        rcases hpint.dvd_or_dvd hlin with hc | htd
        · have hnat : p ∣ 2 * 2 * 3 * 3 * 577 := Int.natCast_dvd_natCast.mp (by exact_mod_cast hc)
          rcases hp.dvd_mul.mp hnat with h1 | h577
          · rcases hp.dvd_mul.mp h1 with h2 | h3
            · rcases hp.dvd_mul.mp h2 with h3' | h3''
              · rcases hp.dvd_mul.mp h3' with h | h <;> exact hp2 h
              · exact hp3 h3''
            · exact hp3 h3
          · exact hp577 h577
        · exact ht (hpint.dvd_of_dvd_pow htd)
      · have hlin : (p : ℤ) ∣ 577 * a ^ 4 := by
          rw [← bezout_Hpoly_a12t_a a t]
          exact dvd_add (dvd_mul_of_dvd_right hH _) (dvd_mul_of_dvd_right ha12 _)
        rcases hpint.dvd_or_dvd hlin with hc | had
        · exact hp577 (Int.natCast_dvd_natCast.mp (by exact_mod_cast hc))
        · exact ha (hpint.dvd_of_dvd_pow had)
  · by_cases ha : (p : ℤ) ∣ a
    · have ht : ¬ (p : ℤ) ∣ t := fun ht => hnotboth ⟨ha, ht⟩
      have hlin : (p : ℤ) ∣ 34942824576 * t ^ 7 := by
        rw [← bezout_Hpoly_C3q_t a t]
        exact dvd_add (dvd_mul_of_dvd_right hH _) (dvd_mul_of_dvd_right hq _)
      rcases hpint.dvd_or_dvd hlin with hc | htd
      · have hnat : p ∣ 2 ^ 7 * 3 ^ 6 * 11 * 59 * 577 :=
          Int.natCast_dvd_natCast.mp (by exact_mod_cast hc)
        rcases hp.dvd_mul.mp hnat with h1 | h577
        · rcases hp.dvd_mul.mp h1 with h2 | h59
          · rcases hp.dvd_mul.mp h2 with h3 | h11
            · rcases hp.dvd_mul.mp h3 with h2p | h3p
              · exact hp2 (hp.dvd_of_dvd_pow h2p)
              · exact hp3 (hp.dvd_of_dvd_pow h3p)
            · exact hp11 h11
          · exact hp59 h59
        · exact hp577 h577
      · exact ht (hpint.dvd_of_dvd_pow htd)
    · have hlin : (p : ℤ) ∣ 748946 * a ^ 6 := by
        rw [← bezout_Hpoly_C3q_a a t]
        exact dvd_add (dvd_mul_of_dvd_right hH _) (dvd_mul_of_dvd_right hq _)
      rcases hpint.dvd_or_dvd hlin with hc | had
      · have hnat : p ∣ 2 * 11 * 59 * 577 :=
          Int.natCast_dvd_natCast.mp (by exact_mod_cast hc)
        rcases hp.dvd_mul.mp hnat with h1 | h577
        · rcases hp.dvd_mul.mp h1 with h2 | h59
          · rcases hp.dvd_mul.mp h2 with h2' | h11
            · exact hp2 h2'
            · exact hp11 h11
          · exact hp59 h59
        · exact hp577 h577
      · exact ha (hpint.dvd_of_dvd_pow had)

theorem not_dvd_B1u_of_dvd_B1 {p : ℕ} {u v : ℤ} (hp : p.Prime)
    (hbad : ¬ p ∣ 6 * 11 * 59 * 577)
    (hB : (p : ℤ) ∣ B1 u v) (hv : ¬ (p : ℤ) ∣ v) :
    ¬ (p : ℤ) ∣ B1u u v := by
  have hbad1 : ¬ p ∣ Lbad 1 := by simpa [Lbad] using hbad
  obtain ⟨hp2, hp3, hp11, hp59, hp577, _⟩ := prime_not_dvd_Lbad_factors hbad1
  have hpint : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  intro hBu
  have hlin : (p : ℤ) ∣ 2907249907009536 * v ^ 6 := by
    rw [← bezout_B1_B1u_v u v]
    exact dvd_add (dvd_mul_of_dvd_right hB _) (dvd_mul_of_dvd_right hBu _)
  rcases hpint.dvd_or_dvd hlin with hc | hvd
  · have hnat : p ∣ 2 ^ 11 * 3 ^ 2 * 11 ^ 3 * 59 ^ 3 * 577 :=
      Int.natCast_dvd_natCast.mp (by exact_mod_cast hc)
    rcases hp.dvd_mul.mp hnat with h1 | h577
    · rcases hp.dvd_mul.mp h1 with h2 | h59
      · rcases hp.dvd_mul.mp h2 with h3 | h11
        · rcases hp.dvd_mul.mp h3 with h2p | h3p
          · exact hp2 (hp.dvd_of_dvd_pow h2p)
          · exact hp3 (hp.dvd_of_dvd_pow h3p)
        · exact hp11 (hp.dvd_of_dvd_pow h11)
      · exact hp59 (hp.dvd_of_dvd_pow h59)
    · exact hp577 h577
  · exact hv (hpint.dvd_of_dvd_pow hvd)

theorem not_dvd_B1v_of_dvd_B1 {p : ℕ} {u v : ℤ} (hp : p.Prime)
    (hbad : ¬ p ∣ 6 * 11 * 59 * 577)
    (hB : (p : ℤ) ∣ B1 u v) (hu : ¬ (p : ℤ) ∣ u) :
    ¬ (p : ℤ) ∣ B1v u v := by
  have hbad1 : ¬ p ∣ Lbad 1 := by simpa [Lbad] using hbad
  obtain ⟨hp2, hp3, hp11, hp59, _, _⟩ := prime_not_dvd_Lbad_factors hbad1
  have hpint : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  intro hBv
  have hlin : (p : ℤ) ∣ 5038561363968 * u ^ 6 := by
    rw [← bezout_B1_B1v_u u v]
    exact dvd_add (dvd_mul_of_dvd_right hB _) (dvd_mul_of_dvd_right hBv _)
  rcases hpint.dvd_or_dvd hlin with hc | hud
  · have hnat : p ∣ 2 ^ 11 * 3 ^ 2 * 11 ^ 3 * 59 ^ 3 :=
      Int.natCast_dvd_natCast.mp (by exact_mod_cast hc)
    rcases hp.dvd_mul.mp hnat with h1 | h59
    · rcases hp.dvd_mul.mp h1 with h2 | h11
      · rcases hp.dvd_mul.mp h2 with h2p | h3p
        · exact hp2 (hp.dvd_of_dvd_pow h2p)
        · exact hp3 (hp.dvd_of_dvd_pow h3p)
      · exact hp11 (hp.dvd_of_dvd_pow h11)
    · exact hp59 (hp.dvd_of_dvd_pow h59)
  · exact hu (hpint.dvd_of_dvd_pow hud)

/-! ### Basic properties of `eC`, `rho`, `Psi`, `Kd` -/

theorem eC_zero : eC 0 = 1 := by
  simp [eC]

theorem eC_add (x y : ℝ) : eC (x + y) = eC x * eC y := by
  unfold eC
  rw [Complex.ofReal_add, mul_add, Complex.exp_add]

theorem eC_intCast (k : ℤ) : eC (k : ℝ) = 1 := by
  unfold eC
  have h : 2 * (Real.pi : ℂ) * Complex.I * ((k : ℝ) : ℂ) = (k : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast; ring
  rw [h, Complex.exp_int_mul_two_pi_mul_I]

theorem eC_eq_of_sub_int {x y : ℝ} {k : ℤ} (h : x - y = (k : ℝ)) : eC x = eC y := by
  have hx : x = y + (k : ℝ) := by linarith
  rw [hx, eC_add, eC_intCast, mul_one]

theorem norm_eC (θ : ℝ) : ‖eC θ‖ = 1 := by
  unfold eC
  have h : 2 * (Real.pi : ℂ) * Complex.I * (θ : ℂ) = ((2 * Real.pi * θ : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

theorem Psi_zero_freq (d N : ℕ) : Psi d N (0, 0) = (rho d N : ℂ) := by
  simp only [Psi, rho, zero_mul, add_zero, Int.cast_zero, zero_div, eC_zero]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]

theorem rho_one (N : ℕ) : rho 1 N = 1 := by
  simp [rho, Nat.mod_one]

theorem Psi_one (N : ℕ) (h : ℤ × ℤ) : Psi 1 N h = 1 := by
  simp [Psi, Nat.mod_one, eC_zero]

theorem Psi_eq_of_modEq {d N : ℕ} {h h' : ℤ × ℤ} (hd : 1 ≤ d)
    (h1 : (d : ℤ) ∣ h.1 - h'.1) (h2 : (d : ℤ) ∣ h.2 - h'.2) :
    Psi d N h = Psi d N h' := by
  unfold Psi
  refine Finset.sum_congr rfl fun z _ => ?_
  split_ifs with hmod
  · obtain ⟨q1, hq1⟩ := h1
    obtain ⟨q2, hq2⟩ := h2
    apply eC_eq_of_sub_int (k := q1 * (z.1 : ℤ) + q2 * (z.2 : ℤ))
    have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hnum :
        (h.1 * (z.1 : ℤ) + h.2 * (z.2 : ℤ)) - (h'.1 * (z.1 : ℤ) + h'.2 * (z.2 : ℤ)) =
          (d : ℤ) * (q1 * (z.1 : ℤ) + q2 * (z.2 : ℤ)) := by
      linear_combination (z.1 : ℤ) * hq1 + (z.2 : ℤ) * hq2
    rw [← sub_div]
    have hcast :
        (((h.1 * (z.1 : ℤ) + h.2 * (z.2 : ℤ) : ℤ) : ℝ) -
            ((h'.1 * (z.1 : ℤ) + h'.2 * (z.2 : ℤ) : ℤ) : ℝ)) =
          (d : ℝ) * (((q1 * (z.1 : ℤ) + q2 * (z.2 : ℤ) : ℤ) : ℝ)) := by
      exact_mod_cast hnum
    rw [hcast, mul_div_cancel_left₀ _ hd0]
  · rfl

theorem norm_Kd (d N : ℕ) (h : ℤ × ℤ) :
    ‖Kd d N h‖ = (Real.sqrt (d : ℝ))⁻¹ * ‖Psi d N h‖ := by
  unfold Kd
  rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]

end SunHessianInflection
