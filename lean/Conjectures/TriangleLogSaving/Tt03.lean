import Mathlib
import Conjectures.EmberEdisonNumberTheory.LixiangGoldbachExceptionalSet.AnalyticNumberTheory.ExponentialSums.LinearAndWeyl
import Conjectures.TriangleLogSaving.Ts03
import Conjectures.EmberEdisonNumberTheory.FrontierTwistedMangoldtInteger

noncomputable section
-- Adapted estimates of the Goldbach Frontier authors under Apache-2.0.
-- We restrict to primitive characters at zero height and bound the square sum.
namespace FinePair
open Finset Filter TwoSieve

def dev (q c t : ℕ) : ℝ :=
  |(∑ p ∈ ap t q c, TwoSieve.F p) - (t : ℝ) / (q.totient : ℝ)|

def SquareBound (R : ℝ) : Prop :=
  ∀ q : ℕ, 0 < q → Real.log q ≤ R ^ 3 →
    ∀ t : ℕ, (t : ℝ) ≤ 4 * R ^ 900 →
      ∑ c ∈ (range q).filter (fun c => c.Coprime q), (dev q c t)^2 ≤ R ^ 925


def Covers (R : ℝ) (E : ℕ → ℕ → ℕ → ℝ) : Prop :=
  (∀ w q c, 0 ≤ E w q c) ∧
  ∀ w q c t : ℕ, 0 < w → w ∣ q → 0 < q → c < q → c.Coprime q →
    (t : ℝ) ≤ R ^ 900 → dev q c t ≤ E w q c

def tags (u q A N : ℕ) : Finset ℕ :=
  (range q).filter fun c => c.Coprime q ∧ A.Coprime u ∧ Nat.ModEq u (A*c) N

def price (E : ℕ → ℕ → ℕ → ℝ) (w u q A N : ℕ) : ℝ :=
  ∑ c ∈ tags u q A N, E w q c

def Rates (R : ℝ) (E : ℕ → ℕ → ℕ → ℝ) : Prop :=
  ∀ w u q N : ℕ, 0 < w → w ∣ u → u ∣ q → 0 < q → (q : ℝ) ≤ u * R →
    Real.log q ≤ R ^ 3 → τ w ≤ R →
    ∀ (J : ℝ), 1 ≤ J → ∀ V : Finset ℕ, (V.card : ℝ) ≤ R ^ 400 →
      (∀ a ∈ V, 1 ≤ a ∧ (a : ℝ) ≤ w * J) →
      ∑ a ∈ V, price E w u q a N ≤ J * R ^ 776

def hue (d : ℕ) (x : ℕ × ℕ) := (x.1 % d, x.2 % d)

def chunk (n m a b : ℕ) (s : Finset ℕ) (d : ℕ) (i : ℕ × ℕ) : ℝ :=
  let g := a.gcd b
  let V := (keep n m a b s).filter fun x => hue d x = i
  |(∑ x ∈ V, F x.1) - V.card *
    (if (n/g).Coprime (b/g) ∧ i.1.Coprime d then rho (pr s*d*(b/g)) else 0)|

def charge3 (s : Finset ℕ) (L : ℝ) (w d : ℕ) :=
  2 * rho (pr s*d*w) * 2^s.card + (L + rho (pr s*d*w))


namespace SmallTwist

open scoped ComplexConjugate
variable {q : ℕ} [NeZero q]

def residues (r : ℕ) : Finset ℕ := (range r).filter fun c => c.Coprime r

def fourier (f : ℕ → ℝ) (χ : DirichletCharacter ℂ q) : ℂ :=
  ∑ c ∈ residues q, (f c : ℂ) * χ (c : ZMod q)

omit [NeZero q] in
lemma conj_unit (χ : DirichletCharacter ℂ q) {a : ZMod q} (ha : IsUnit a) :
    conj (χ a) = χ (a⁻¹) := by
  have hn : ‖χ a‖ = 1 := χ.unit_norm_eq_one ha.unit
  have hz : χ a ≠ 0 := norm_ne_zero_iff.mp (by rw [hn]; exact one_ne_zero)
  apply mul_right_cancel₀ hz
  rw [Complex.conj_mul', hn, ← map_mul, (ZMod.inv_mul_eq_one_of_isUnit ha a).mpr rfl, map_one]
  simp

lemma recover (f : ℕ → ℝ) {c : ℕ} (hc : c ∈ residues q) :
    (∑ χ : DirichletCharacter ℂ q, conj (χ (c : ZMod q)) * fourier f χ) =
      (q.totient : ℂ) * f c := by
  have hu := (ZMod.isUnit_iff_coprime c q).mpr (mem_filter.mp hc).2
  have hlt := mem_range.mp (mem_filter.mp hc).1
  simp only [fourier, conj_unit _ hu, mul_sum, mul_left_comm _ ((f _ : ℝ) : ℂ)]
  rw [sum_comm]
  simp_rw [← mul_sum, DirichletCharacter.sum_char_inv_mul_char_eq ℂ hu]
  rw [sum_eq_single_of_mem c hc]
  · simp [mul_comm]
  · intro d hd hdc
    have hne : (c : ZMod q) ≠ d := fun h =>
      hdc (((ZMod.natCast_eq_natCast_iff c d q).mp h).symm.eq_of_lt_of_lt
        (mem_range.mp (mem_filter.mp hd).1) hlt)
    rw [ite_eq_right hne, mul_zero]

lemma energy (f : ℕ → ℝ) :
    (∑ χ : DirichletCharacter ℂ q, ‖fourier f χ‖^2) =
      (q.totient : ℝ) * ∑ c ∈ residues q, (f c)^2 := by
  apply Complex.ofReal_injective
  push_cast
  calc
    _ = ∑ χ : DirichletCharacter ℂ q, ∑ c ∈ residues q,
        (f c : ℂ) * (conj (χ (c : ZMod q)) * fourier f χ) := by
      refine sum_congr rfl fun χ _ => ?_
      rw [← Complex.conj_mul']
      simp only [fourier, map_sum, map_mul, Complex.conj_ofReal, sum_mul, mul_assoc]
    _ = _ := by
      rw [sum_comm, mul_sum]
      refine sum_congr rfl fun c hc => ?_
      rw [← mul_sum, recover f hc]
      ring

lemma char_sum (χ : DirichletCharacter ℂ q) :
    (∑ c ∈ residues q, χ (c : ZMod q)) = if χ = 1 then (q.totient : ℂ) else 0 := by
  classical
  split_ifs with he
  · subst χ
    have hcard : (residues q).card = q.totient := by
      rw [Nat.totient_eq_card_coprime]
      unfold residues
      exact congrArg Finset.card (filter_congr fun c _ => Nat.coprime_comm)
    rw [sum_congr (s₂ := residues q) (g := fun _ => (1 : ℂ)) rfl
      (fun c hc => MulChar.one_apply ((ZMod.isUnit_iff_coprime c q).mpr (mem_filter.mp hc).2))]
    simp [hcard]
  · calc
      _ = ∑ c ∈ range q, χ (c : ZMod q) := by
        apply sum_subset (filter_subset _ _)
        intro c hc hnc
        exact χ.map_nonunit fun h =>
          hnc (mem_filter.mpr ⟨hc, (ZMod.isUnit_iff_coprime c q).mp h⟩)
      _ = ∑ x : ZMod q, χ x := by
        exact sum_bij' (fun c _ => (c : ZMod q)) (fun x _ => x.val)
          (fun _ _ => mem_univ _) (fun x _ => mem_range.mpr x.val_lt)
          (fun _ h => ZMod.val_natCast_of_lt (mem_range.mp h))
          (fun x _ => ZMod.natCast_zmod_val x) (fun _ _ => rfl)
      _ = 0 := MulChar.sum_eq_zero_of_ne_one he

def loss (r t c : ℕ) : ℝ := (∑ p ∈ ap t r c, TwoSieve.F p) - (t : ℝ) / r.totient

lemma sum_ap (χ : DirichletCharacter ℂ q) (t : ℕ) :
    (∑ c ∈ residues q, ((∑ p ∈ ap t q c, TwoSieve.F p : ℝ) : ℂ) * χ (c : ZMod q)) =
    ∑ p ∈ Icc 1 t, (TwoSieve.F p : ℂ) * χ (p : ZMod q) := by
  simp only [ap, Complex.ofReal_sum, sum_mul, sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun p _ => ?_
  have hlt : p % q < q := Nat.mod_lt p (NeZero.pos q)
  have hu (c : ℕ) (hc : c ∈ residues q) (h : Nat.ModEq q p c) : p % q = c :=
    ((Nat.mod_modEq p q).trans h).eq_of_lt_of_lt hlt (mem_range.mp (mem_filter.mp hc).1)
  by_cases hp : p.Coprime q
  · have hmod : (p % q).Coprime q := by
      rw [Nat.Coprime, (Nat.mod_modEq p q).gcd_eq]
      exact hp
    have hpm : p % q ∈ residues q := mem_filter.mpr ⟨mem_range.mpr hlt, hmod⟩
    rw [sum_eq_single_of_mem (p % q) hpm]
    · rw [ite_eq_left (Nat.mod_modEq p q).symm, ZMod.natCast_mod]
    · intro c hc hne
      rw [ite_eq_right (show ¬ Nat.ModEq q p c from fun h => hne (hu c hc h).symm),
        Complex.ofReal_zero, zero_mul]
  · rw [χ.map_nonunit (mt (ZMod.isUnit_iff_coprime p q).mp hp), mul_zero]
    refine sum_eq_zero fun c hc => ?_
    have hn : ¬ Nat.ModEq q p c := by
      intro h
      apply hp
      rw [Nat.Coprime, h.gcd_eq]
      exact (mem_filter.mp hc).2
    rw [ite_eq_right hn, Complex.ofReal_zero, zero_mul]

lemma loss_fourier (χ : DirichletCharacter ℂ q) (t : ℕ) :
    fourier (loss q t) χ =
      (∑ p ∈ Icc 1 t, (TwoSieve.F p : ℂ) * χ (p : ZMod q)) -
      (if χ = 1 then (t : ℂ) else 0) := by
  simp only [fourier, loss, Complex.ofReal_sub, Complex.ofReal_div,
    Complex.ofReal_natCast, sub_mul, sum_sub_distrib]
  rw [sum_ap, ← mul_sum, char_sum]
  have hq : 0 < q.totient := Nat.totient_pos.mpr (NeZero.pos q)
  split_ifs
  · rw [div_mul_cancel₀ _ (show (q.totient : ℂ) ≠ 0 by exact_mod_cast hq.ne')]
  · rw [mul_zero]

omit [NeZero q] in
lemma higher (χ : DirichletCharacter ℂ q) (t : ℕ) :
    ‖(∑ p ∈ Icc 1 t, (TwoSieve.F p : ℂ) * χ (p : ZMod q)) -
      (∑ p ∈ Icc 1 t, (ArithmeticFunction.vonMangoldt p : ℂ) * χ (p : ZMod q))‖ ≤
       Chebyshev.psi t - Chebyshev.theta t := by
  have hset : Ioc 0 t = Icc 1 t := by ext; simp; omega
  rw [Chebyshev.psi_sub_theta_eq_sum_not_prime, Nat.floor_natCast, hset, sum_filter,
    ← sum_sub_distrib]
  refine (norm_sum_le _ _).trans (sum_le_sum fun p _ => ?_)
  by_cases hp : p.Prime
  · simp [TwoSieve.F, hp, ArithmeticFunction.vonMangoldt_apply_prime]
  · simp only [TwoSieve.F, hp, ite_false, not_false_eq_true, ite_true, Complex.ofReal_zero,
      zero_mul, zero_sub, norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
    exact mul_le_of_le_one_right ArithmeticFunction.vonMangoldt_nonneg (χ.norm_le_one _)

-- SPDX-License-Identifier: Apache-2.0
-- Integer character estimate by the Goldbach Frontier authors, copyright 2026.
-- https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier
-- The correction here is applied to the prime sum after removing prime powers.

def PrimitiveBound (K : ℝ) : Prop :=
  ∀ (r : ℕ) [NeZero r] (χ : DirichletCharacter ℂ r), χ.IsPrimitive →
    ∀ t : ℕ, 1 ≤ t →
      ‖(∑ p ∈ Icc 1 t, (ArithmeticFunction.vonMangoldt p : ℂ) * χ (p : ZMod r)) -
       (if χ = 1 then (t : ℂ) else 0)‖ ≤
        K * Real.sqrt ((t : ℝ) + 1) * Real.log (4 * r * (((t : ℝ) + 2)^3 + 4))^2

lemma primitive_estimate : ∃ K : ℝ, 0 < K ∧ PrimitiveBound K := by
  obtain ⟨K, hk, hb⟩ := Conjectures.EmberEdisonNumberTheory.FrontierTwistedMangoldtInteger
  refine ⟨K, hk, fun r _ χ hp t ht => ?_⟩
  have h := hb r χ hp t 0 ht
  have hi : range (t + 1) = insert 0 (Icc 1 t) := by
    ext i
    simp
    omega
  rw [hi, sum_insert (by simp)] at h
  have hz : ArithmeticFunction.vonMangoldt 0 = 0 := by simp
  simp only [neg_zero, zero_mul, Complex.ofReal_zero, Complex.exp_zero, mul_one,
    sub_zero, Complex.cpow_one, div_one, abs_zero, zero_add,
    hz, mul_zero] at h
  simpa only [mul_comm (χ _)] using h

lemma sum_prime_logs (r : ℕ) (hr : 0 < r) :
    ∑ p ∈ r.primeFactors, Real.log p ≤ Real.log r := by
  have hp (p : ℕ) (h : p ∈ r.primeFactors) : (0 : ℝ) < p :=
    Nat.cast_pos.mpr (Nat.prime_of_mem_primeFactors h).pos
  rw [← Real.log_prod (f := fun p : ℕ => (p : ℝ)) (fun p h => (hp p h).ne')]
  apply Real.log_le_log (prod_pos hp)
  simpa only [Nat.cast_prod] using (Nat.cast_le (α := ℝ)).mpr
    (Nat.le_of_dvd hr (Nat.prod_primeFactors_dvd r))

def freq {r : ℕ} (χ : DirichletCharacter ℂ r) (t : ℕ) : ℂ :=
  ∑ p ∈ Icc 1 t, (TwoSieve.F p : ℂ) * χ (p : ZMod r)

lemma primitive_gap (χ : DirichletCharacter ℂ q) (t : ℕ) :
    ‖freq χ t - freq χ.primitiveCharacter t‖ ≤ Real.log q := by
  let f (p : ℕ) := (TwoSieve.F p : ℂ) * χ (p : ZMod q) -
    (TwoSieve.F p : ℂ) * χ.primitiveCharacter (p : ZMod χ.conductor)
  have he : freq χ t - freq χ.primitiveCharacter t =
      ∑ p ∈ Icc 1 t ∩ q.primeFactors, f p := by
    unfold freq
    rw [← sum_sub_distrib]
    symm
    refine sum_subset inter_subset_left ?_
    intro p hp hn
    unfold f
    by_cases hpr : p.Prime
    · have hcop : p.Coprime q := hpr.coprime_iff_not_dvd.mpr fun hd =>
        hn (mem_inter.mpr ⟨hp, Nat.mem_primeFactors.mpr ⟨hpr, hd, NeZero.ne _⟩⟩)
      have h := χ.primitiveCharacter_apply_of_isCoprime (a := (p : ℤ))
        (Nat.isCoprime_iff_coprime.2 hcop)
      push_cast at h
      rw [h, sub_self]
    · simp [TwoSieve.F, hpr]
  rw [he]
  refine (norm_sum_le _ _).trans (le_trans ?_ (sum_prime_logs q (NeZero.pos _)))
  refine (sum_le_sum (g := fun p : ℕ => Real.log p) ?_).trans
    (sum_le_sum_of_subset_of_nonneg (t := q.primeFactors) (s := Icc 1 t ∩ q.primeFactors)
      (f := fun p : ℕ => Real.log p) inter_subset_right fun p hp _ =>
      Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_le))
  intro p hp
  obtain ⟨hpr, hd, _⟩ := Nat.mem_primeFactors.mp (mem_inter.mp hp).2
  have hn : ¬ IsUnit (p : ZMod q) := fun h =>
    hpr.coprime_iff_not_dvd.mp ((ZMod.isUnit_iff_coprime p q).mp h) hd
  have hl : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast hpr.one_le)
  unfold f
  rw [χ.map_nonunit hn, mul_zero, zero_sub, norm_neg, norm_mul, Complex.norm_real,
    Real.norm_eq_abs, TwoSieve.F, ite_eq_left hpr, abs_of_nonneg hl]
  exact mul_le_of_le_one_right hl (χ.primitiveCharacter.norm_le_one _)

lemma principal (χ : DirichletCharacter ℂ q) :
    χ.primitiveCharacter = 1 ↔ χ = 1 := by
  constructor
  · intro h
    exact χ.changeLevel_primitiveCharacter.symm.trans
      ((congrArg (DirichletCharacter.changeLevel χ.conductor_dvd_level) h).trans (map_one _))
  · intro h
    subst χ
    exact DirichletCharacter.primitiveCharacter_one

omit [NeZero q] in
lemma logarithm {R : ℝ} (hR : 5000 ≤ R) (hq : 0 < q) (hl : Real.log q ≤ R^3)
    {t : ℕ} (hx : (t : ℝ) ≤ 4 * R^900) :
    Real.log (4 * q * (((t : ℝ) + 2)^3 + 4)) ≤ 2 * R^3 := by
  have h1 : 1 ≤ R := by linarith
  have hq' : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have h3 : 5000 * R ≤ R^3 := by
    refine (mul_le_mul_of_nonneg_right hR (by positivity : 0 ≤ R)).trans ?_
    rw [← sq]
    exact pow_le_pow_right₀ h1 (by decide)
  have hu : (t : ℝ) + 2 ≤ 6 * R^900 := by linarith [one_le_pow₀ h1 (n := 900)]
  have h4 := Real.log_le_log (by positivity : 0 < (t : ℝ) + 2) hu
  rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow] at h4
  norm_num at h4
  have ha : ((t : ℝ) + 2)^3 + 4 ≤ 5 * ((t : ℝ) + 2)^3 := by
    linarith [one_le_pow₀ (by linarith : 1 ≤ (t : ℝ) + 2) (n := 3)]
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) hq'.ne']
  apply (add_le_add le_rfl (Real.log_le_log (by positivity) ha)).trans
  rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
  norm_num
  linarith only [h3, h1, hl, h4, Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 4),
    Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 5),
    Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 6),
    Real.log_le_sub_one_of_pos (by linarith : 0 < R)]

lemma twist_est {K C R : ℝ} (hK : 0 < K) (hb : PrimitiveBound K)
    (hc : ∀ x, Chebyshev.psi x - Chebyshev.theta x ≤ C * Real.sqrt x)
    (hR : 5000 ≤ R)
    (hl : Real.log q ≤ R^3) {t : ℕ} (hx : (t : ℝ) ≤ 4 * R^900)
    (χ : DirichletCharacter ℂ q) : ‖fourier (loss q t) χ‖ ≤ (1 + 3 * |C| + 12 * K) * R^456 := by
  have h1 : 1 ≤ R := by linarith
  rw [loss_fourier]
  by_cases ht : 1 ≤ t
  case neg =>
    have : t = 0 := by omega
    simp [this]
    positivity
  have hn := Nat.pos_of_ne_zero χ.conductor_ne_zero
  let : NeZero χ.conductor := ⟨hn.ne'⟩
  have hcl := (Real.log_le_log (by exact_mod_cast hn : (0:ℝ) < χ.conductor)
    (Nat.cast_le.mpr (Nat.le_of_dvd (NeZero.pos q) χ.conductor_dvd_level))).trans hl
  have htw := hb _ χ.primitiveCharacter χ.primitiveCharacter_isPrimitive t ht
  simp only [principal χ] at htw
  have hsq : Real.sqrt ((t : ℝ) + 1) ≤ 3 * R^450 := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    rw [mul_pow, ← pow_mul]
    norm_num
    linarith [one_le_pow₀ h1 (n := 900)]
  have hs := (Real.sqrt_le_sqrt (show (t : ℝ) ≤ t + 1 by linarith)).trans hsq
  have hq₁ : 1 ≤ (χ.conductor : ℝ) := by exact_mod_cast hn
  have hlog : 0 ≤ Real.log (4 * χ.conductor * (((t : ℝ)+2)^3+4)) := by
    apply Real.log_nonneg
    exact one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (by norm_num) hq₁)
      (by linarith [one_le_pow₀ (by linarith : 1 ≤ (t : ℝ) + 2) (n := 3)])
  have hpow := pow_le_pow_left₀ hlog (logarithm hR hn hcl hx) 2
  have hhi := (higher χ.primitiveCharacter t).trans (hc t)
  have hupper := (mul_le_mul_of_nonneg_right (le_abs_self C) (Real.sqrt_nonneg t)).trans
    (mul_le_mul_of_nonneg_left hs (abs_nonneg _))
  have hlower := mul_le_mul (mul_le_mul_of_nonneg_left hsq hK.le) hpow
    (sq_nonneg _) (by positivity)
  have hgap := (primitive_gap χ t).trans hl
  rw [← dist_eq_norm] at hhi htw hgap ⊢
  have hnear := (dist_triangle _ _ _).trans (add_le_add (hhi.trans hupper) (htw.trans hlower))
  refine (dist_triangle _ _ _).trans (add_le_add hgap hnear) |>.trans ?_
  have hterm : R^450 ≤ R^456 := pow_le_pow_right₀ h1 (by decide)
  have hlow : R^3 ≤ R^456 := pow_le_pow_right₀ h1 (by decide)
  calc
    _ ≤ R^456 + (|C| * (3 * R^456) + K * (3 * R^450) * (2 * R^3)^2) := by gcongr
    _ = _ := by ring

lemma eventual_of_twist {K : ℝ} (hK : 0 < K)
    (hb : PrimitiveBound K) :
    ∀ᶠ R : ℝ in atTop, SquareBound R := by
  obtain ⟨C, hc⟩ := Chebyshev.psi_sub_theta_le_mul_sqrt
  filter_upwards [eventually_ge_atTop (5000 : ℝ),
    eventually_ge_atTop ((1 + 3 * |C| + 12 * K)^2)] with R hR hcoef
  have h1 : 1 ≤ R := by linarith
  intro q hq hl t hx
  let : NeZero q := ⟨hq.ne'⟩
  have hbound (χ : DirichletCharacter ℂ q) : ‖fourier (loss q t) χ‖^2 ≤ R^913 := by
    refine (pow_le_pow_left₀ (norm_nonneg _) (twist_est hK hb hc hR hl hx χ) 2).trans ?_
    rw [mul_pow, ← pow_mul]
    exact (mul_le_mul_of_nonneg_right hcoef (by positivity : 0 ≤ R^(456*2))).trans_eq
      (by ring)
  have hφ : (0 : ℝ) < q.totient := Nat.cast_pos.mpr (Nat.totient_pos.mpr hq)
  have hcard : Fintype.card (DirichletCharacter ℂ q) = q.totient := by
    rw [← Nat.card_eq_fintype_card]
    exact DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ q
  change (∑ c ∈ residues q, |loss q t c|^2) ≤ R ^ 925
  simp only [sq_abs]
  apply le_of_mul_le_mul_left _ hφ
  rw [← energy]
  refine (sum_le_sum fun χ _ => hbound χ).trans ?_
  rw [sum_const, nsmul_eq_mul, card_univ, hcard]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h1 (by decide)) hφ.le

end SmallTwist

theorem square_eventual : ∀ᶠ R : ℝ in atTop, SquareBound R := by
  obtain ⟨K, hK, hb⟩ := SmallTwist.primitive_estimate
  exact SmallTwist.eventual_of_twist hK hb

-- Adapted from Conjectures/TriangleLogSaving/Ts03.lean by gfhdhytghd under Apache-2.0.
-- Keep both original residue labels in the sieve, passing to the least common multiple.
namespace ChunkProof

variable {R L : ℝ} {E : ℕ → ℕ → ℕ → ℝ} {n m a b w g A N d D p q x y : ℕ}
  {s : Finset ℕ} {i : ℕ × ℕ}

theorem cancel_coprime (hc : A.Coprime w)
    (hA : Nat.ModEq m (A*x) (A*p)) (hw : Nat.ModEq m (w*x) (w*p)) :
    Nat.ModEq m x p := by
  have aux {j k : ℕ} (h : j ≤ k) (ha : Nat.ModEq m (A*j) (A*k))
      (hb : Nat.ModEq m (w*j) (w*k)) : Nat.ModEq m j k := by
    have hd := Nat.dvd_gcd ha.dvd' hb.dvd'
    rw [← Nat.mul_sub,← Nat.mul_sub,Nat.gcd_mul_right,hc.gcd_eq_one,one_mul] at hd
    exact (Nat.modEq_iff_dvd' h).mpr hd
  rcases le_total x p with h|h
  · exact aux h hA hw
  · exact (aux h hA.symm hw.symm).symm

theorem same_hue (z : Factors a b n g A w N)
    (e : a*x + b*y = n) (e' : a*p + b*q = n) :
    hue d (x,y) = hue d (p,q) ↔ Nat.ModEq (w*d) x p := by
  have eq : Nat.ModEq (w*d) (A*x+w*y) (A*p+w*q) := by
    rw [z.equation.mp e,z.equation.mp e']
  constructor
  · intro h
    have hx : Nat.ModEq d x p := congrArg Prod.fst h
    have hy : Nat.ModEq d y q := congrArg Prod.snd h
    exact cancel_coprime z.cp ((hy.mul_left' w).add_right_cancel eq) (hx.mul_left' w)
  · intro h
    have hy := Nat.ModEq.mul_left_cancel' z.hw.ne' ((h.mul_left A).add_left_cancel eq)
    exact Prod.ext (h.of_mul_left w) hy

theorem tagged_fiber (z : Factors a b n g A w N)
    (h0 : (p,q) ∈ part n m a b s D) (hi₀ : hue d (p,q) = i)
    (hd : A.Coprime D) (f : ℕ → ℝ) :
    (∑ v ∈ (part n m a b s D).filter (fun v => hue d v = i), f v.1) =
      ∑ r ∈ (slice (lo n m a) (hi n m a b) (w*Nat.lcm D d) p s).filter
        (fun r => (a+b)*r ≠ n), f r := by
  obtain ⟨hrow,hq⟩ := mem_filter.mp h0
  have e₀ := ((row_mem z.apos z.bpos).mp hrow).1
  have hr := z.rem e₀ hq
  have cp := (Nat.coprime_mul_iff_right.mpr ⟨z.cp,hd⟩).symm
  refine sum_bij (fun v _ => v.1) ?_ ?_ ?_ (fun _ _ => rfl)
  · rintro ⟨x,y⟩ h
    obtain ⟨hxy,hlabel⟩ := mem_filter.mp h
    obtain ⟨hx,hy⟩ := mem_filter.mp hxy
    obtain ⟨e,hx',l,u,hc,hne⟩ := (row_mem z.apos z.bpos).mp hx
    have he := Nat.ModEq.cancel_left_of_coprime cp ((z.rem e hy).trans hr.symm)
    have he' := (same_hue z e e₀).mp (hlabel.trans hi₀.symm)
    have hm : Nat.ModEq (w*Nat.lcm D d) x p := by
      rw [← Nat.lcm_mul_left, ← Nat.modEq_and_modEq_iff_modEq_lcm]
      exact ⟨he,he'⟩
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr
      ⟨mem_Icc.mpr ⟨hx',u⟩,hm⟩,hc⟩,l⟩,hne⟩
  · rintro ⟨x,y⟩ h ⟨x',y'⟩ h' e
    change x = x' at e
    subst x'
    have h1 := ((row_mem z.apos z.bpos).mp (mem_filter.mp (mem_filter.mp h).1).1).1
    have h2 := ((row_mem z.apos z.bpos).mp (mem_filter.mp (mem_filter.mp h').1).1).1
    exact Prod.ext rfl (Nat.eq_of_mul_eq_mul_left z.bpos (Nat.add_left_cancel (h1.trans h2.symm)))
  · intro x hx
    simp only [TwoSieve.slice,clean,ap,mem_filter,mem_Icc] at hx
    obtain ⟨⟨⟨⟨⟨hx,hx'⟩,he⟩,hc⟩,l⟩,hne⟩ := hx
    have hle := (Nat.le_add_right ..).trans ((high z.apos hx).mp hx')
    rw [← Nat.lcm_mul_left, ← Nat.modEq_and_modEq_iff_modEq_lcm] at he
    obtain ⟨y,e,hy⟩ := z.recover hle ((he.1.mul_left A).trans hr)
    exact ⟨(x,y),mem_filter.mpr ⟨mem_filter.mpr
      ⟨(row_mem z.apos z.bpos).mpr ⟨e,hx,l,hx',hc,hne⟩,hy⟩,
      ((same_hue z e e₀).mpr he.2).trans hi₀⟩,rfl⟩

theorem rho_lcm (hs : primes s) (hw : 0 < w) (hd : 0 < d) (hD : D ∣ pr s) :
    rho (pr s * (w * Nat.lcm D d)) = rho (pr s*d*w) := by
  have hdiv : Nat.lcm D d / d ∣ D := by
    rw [Nat.div_dvd_iff_dvd_mul (Nat.dvd_lcm_right D d) hd, mul_comm d D]
    exact Nat.lcm_dvd_mul D d
  have he : pr s * (w * Nat.lcm D d) = pr s*d*w * (Nat.lcm D d/d) := by
    calc
      _ = pr s * (w * (d * (Nat.lcm D d/d))) := by rw [Nat.mul_div_cancel' (Nat.dvd_lcm_right D d)]
      _ = _ := by ring
  rw [he]
  exact rho_stable (Nat.mul_pos (Nat.mul_pos hs.pos hd) hw)
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (hdiv.trans hD) d) w)

theorem label_coprime (h : hue d (p,q) = i) : i.1.Coprime d ↔ p.Coprime d := by
  rw [← h]
  change (p % d).Coprime d ↔ p.Coprime d
  rw [Nat.Coprime,Nat.Coprime,(Nat.mod_modEq p d).gcd_eq]

theorem ap_charge (hE : Covers R E) {p t r : ℕ}
    (hw : 0 < w) (hd : w ∣ m) (hm : 0 < m) (hr : r ∣ m) (hp : p.Coprime m) (ha : A.Coprime r)
    (hz : Nat.ModEq r (A*p) N) (ht : (t : ℝ) ≤ R ^ 900) :
    |(∑ i ∈ ap t m p, F i) - (t : ℝ) / (m.totient : ℝ)| ≤ price E w r m A N := by
  let c := p % m
  have he : Nat.ModEq m c p := Nat.mod_mod p m
  have hlt : c < m := Nat.mod_lt p hm
  have hc : c.Coprime m := by rw [Nat.Coprime, he.gcd_eq]; exact hp
  have hin : c ∈ tags r m A N := mem_filter.mpr
    ⟨mem_range.mpr hlt,hc,ha,((he.of_dvd hr).mul_left A).trans hz⟩
  have eq : ap t m p = ap t m c := by
    ext i
    simp only [ap,mem_filter]
    exact and_congr_right' ⟨fun h => h.trans he.symm,fun h => h.trans he⟩
  rw [eq]
  exact (hE.2 w m c t hw hd hm hlt hc ht).trans
    (single_le_sum (f := E w m) (fun i _ => hE.1 w m i) hin)

theorem slice_charge (hE : Covers R E) {u v r : ℕ} (hs : primes s) (h : u ≤ v)
    (cut : ∀ p ∈ s, p ≤ u) (hv : (v : ℝ) ≤ R ^ 900)
    (hw : 0 < w) (hd : w ∣ m) (hm : 0 < m) (hr : r ∣ m) (ha : a.Coprime m) (hA : A.Coprime r)
    (hz : Nat.ModEq r (A*a) N) :
    |∑ p ∈ slice u v m a s, (F p - rho (pr s*m))| ≤
      2*price E w r m A N + 2*rho (pr s*m)*2^s.card := by
  have diff (t : ℕ) (ht : t ≤ v) :
      |(∑ p ∈ ap t m a, F p) - ((clean t m a s).card:ℝ) * rho (pr s*m)| ≤
          price E w r m A N + rho (pr s*m)*2^s.card := by
    rw [mul_comm]
    have f := ap_charge hE hw hd hm hr ha hA hz ((Nat.cast_le.mpr ht).trans hv)
    have g := rough_ap hs t m a hm ha
    rw [abs_sub_comm] at g
    exact (abs_sub_le _ _ _).trans (add_le_add f g)
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul,slice_card _ _ _ _ _ h,slice_sum hs h cut]
  have b := (abs_sub ..).trans (add_le_add (diff v le_rfl) (diff u h))
  convert b using 1
  · congr 1
    ring
  · ring


theorem term_nonneg (hE : Covers R E) (hs : primes s) (hl : 0 ≤ L) (hw : 0 < w)
    (hd : 0 < d) (t : Finset ℕ) :
    0 ≤ 2 * price E w (w*pr t) (w*Nat.lcm (pr t) d) A N + charge3 s L w d := by
  have h : 0 ≤ price E w (w*pr t) (w*Nat.lcm (pr t) d) A N :=
    sum_nonneg (fun j _ => hE.1 _ _ j)
  have hr := rho_pos (Nat.mul_pos (Nat.mul_pos hs.pos hd) hw)
  unfold charge3
  positivity

theorem part_charge (z : Factors a b n g A w N) (hE : Covers R E)
    (win : Window n m a s (R ^ 900) L) (hc : N.Coprime w) (hdpos : 0 < d)
    (hi₀ : i.1.Coprime d) (t : Finset ℕ) (ht : t ∈ (away s A).powerset) :
    |∑ v ∈ (part n m a b s (pr t)).filter (fun v => hue d v = i),
        (F v.1 - rho (pr s*d*w))| ≤
      2 * price E w (w*pr t) (w*Nat.lcm (pr t) d) A N + charge3 s L w d := by
  have hsub := (mem_powerset.mp ht).trans (away_sub s A)
  have hd := (win.hs.mono hsub).pos
  have had := (win.hs.copAway A).of_dvd_right (pr_dvd (mem_powerset.mp ht))
  by_cases e : ((part n m a b s (pr t)).filter (fun v => hue d v = i)).Nonempty
  · obtain ⟨⟨p,q⟩,h₀⟩ := e
    obtain ⟨hp,hi'⟩ := mem_filter.mp h₀
    obtain ⟨he,_,hlo,hhi,hpc,_⟩ := (row_mem z.apos z.bpos).mp (mem_filter.mp hp).1
    have hpcd := (label_coprime hi').mp hi₀
    have hcp : p.Coprime (w * Nat.lcm (pr t) d) :=
      Nat.coprime_mul_iff_right.mpr ⟨(z.rcop he).mpr hc,
        (Nat.coprime_mul_iff_right.mpr ⟨hpc.of_dvd_right (pr_dvd hsub),hpcd⟩).of_dvd_right
          (Nat.lcm_dvd_mul (pr t) d)⟩
    have hub : (hi n m a b : ℝ) ≤ R ^ 900 :=
      (Nat.cast_le.mpr (Nat.div_le_div_right (Nat.sub_le n _))).trans win.hv
    have est := slice_charge hE win.hs (hlo.le.trans hhi) win.cut hub z.hw
      (dvd_mul_right ..) (Nat.mul_pos z.hw (Nat.lcm_pos hd hdpos))
      (Nat.mul_dvd_mul_left w (Nat.dvd_lcm_left (pr t) d)) hcp
      (Nat.coprime_mul_iff_right.mpr ⟨z.cp,had⟩) (z.rem he (mem_filter.mp hp).2)
    rw [rho_lcm win.hs z.hw hdpos (pr_dvd hsub)] at est
    have hr := rho_pos (Nat.mul_pos (Nat.mul_pos win.hs.pos hdpos) z.hw)
    have hl := win.hl
    rw [tagged_fiber z hp hi' had (fun j => F j - rho (pr s*d*w)),charge3,← add_assoc]
    refine (omit_point _ _ (Nat.add_pos_left z.apos b) _ _ _ (by positivity) ?_).trans
      (add_le_add est le_rfl)
    intro r h
    have hh := mem_Icc.mp (mem_filter.mp (mem_filter.mp (mem_filter.mp h).1).1).1
    refine (abs_sub ..).trans (add_le_add ?_ (abs_of_pos hr).le)
    exact F_bound _ hl ((Real.log_le_log (by exact_mod_cast hh.1)
      ((Nat.cast_le.mpr hh.2).trans hub)).trans win.hL)
  · rw [not_nonempty_iff_eq_empty.mp e,sum_empty,abs_zero]
    exact term_nonneg hE win.hs win.hl z.hw hdpos t

theorem side_charge (z : Factors a b n g A w N) (hE : Covers R E)
    (win : Window n m a s (R ^ 900) L) (hw : w ≤ n.sqrt)
    (hdpos : 0 < d) (hdle : d ≤ n.sqrt) (i : ℕ × ℕ) :
    |(∑ v ∈ (keep n m a b s).filter (fun v => hue d v = i), F v.1) -
      ((keep n m a b s).filter (fun v => hue d v = i)).card *
       (if N.Coprime w ∧ i.1.Coprime d then rho (pr s*d*w) else 0)| ≤
      ∑ t ∈ s.powerset, (2 * price E w (w*pr t) (w*Nat.lcm (pr t) d) A N +
        charge3 s L w d) := by
  have nn : 0 ≤ ∑ t ∈ s.powerset,
      (2 * price E w (w*pr t) (w*Nat.lcm (pr t) d) A N + charge3 s L w d) :=
    sum_nonneg fun t _ => term_nonneg hE win.hs win.hl z.hw hdpos t
  by_cases hc : N.Coprime w ∧ i.1.Coprime d
  case neg =>
    have hf : ∀ v ∈ (keep n m a b s).filter (fun v => hue d v = i), F v.1 = 0 := by
      rintro ⟨p,q⟩ hp
      obtain ⟨hkeep,hi₀⟩ := mem_filter.mp hp
      have hrow := (mem_filter.mp hkeep).1
      obtain ⟨he,_,hl,_⟩ := (row_mem z.apos z.bpos).mp hrow
      have hnp : n.sqrt < p := (le_max_right ..).trans_lt hl
      apply ite_eq_right
      intro hprime
      exact hc ⟨(z.rcop he).mp (hprime.coprime_iff_not_dvd.mpr
          (Nat.not_dvd_of_pos_of_lt z.hw (hw.trans_lt hnp))),
        (label_coprime hi₀).mpr (hprime.coprime_iff_not_dvd.mpr
          (Nat.not_dvd_of_pos_of_lt hdpos (hdle.trans_lt hnp)))⟩
    rw [sum_eq_zero hf,ite_eq_right hc,mul_zero,sub_zero,abs_zero]
    exact nn
  rw [ite_eq_left hc]
  by_cases e : (keep n m a b s).Nonempty
  case neg => simpa [not_nonempty_iff_eq_empty.mp e] using nn
  obtain ⟨⟨p,q⟩,hp⟩ := e
  obtain ⟨hr,hq⟩ := mem_filter.mp hp
  have he := ((row_mem z.apos z.bpos).mp hr).1
  let f := fun v : ℕ × ℕ => if hue d v = i then F v.1 - rho (pr s*d*w) else 0
  have hh : (∑ v ∈ keep n m a b s, f v) =
      ∑ t ∈ (away s A).powerset, sg t * ∑ v ∈ part n m a b s (pr t), f v := by
    simp only [part,mul_sum,sum_filter,keep,mul_ite,mul_zero]
    rw [sum_comm (s := (away s A).powerset)]
    refine sum_congr rfl ?_
    rintro ⟨x,y⟩ hxy
    have hj := ((row_mem z.apos z.bpos).mp hxy).1
    have hu := (win.hs.mono (away_sub s A)).mobius y
    have e1 := z.qcop hj he hq win.hs
    have e2 := congrArg (· * f (x,y)) hu
    simpa only [sum_mul,ite_mul,one_mul,zero_mul,e1] using e2
  have ee : (∑ v ∈ (keep n m a b s).filter (fun v => hue d v = i), F v.1) -
      ((keep n m a b s).filter (fun v => hue d v = i)).card * rho (pr s*d*w) =
      ∑ v ∈ keep n m a b s, f v := by
    dsimp only [f]
    rw [← sum_filter,sum_sub_distrib,sum_const,nsmul_eq_mul]
  rw [ee,hh]
  refine (abs_sum_le_sum_abs ..).trans ((sum_le_sum (g := fun t =>
    2 * price E w (w*pr t) (w*Nat.lcm (pr t) d) A N + charge3 s L w d) ?_).trans ?_)
  · intro t ht
    rw [abs_mul,abs_sg,one_mul]
    dsimp only [f]
    rw [← sum_filter]
    exact part_charge z hE win hc.1 hdpos hc.2 t ht
  · exact sum_le_sum_of_subset_of_nonneg (powerset_mono.mpr (away_sub s A))
      (fun t _ _ => term_nonneg hE win.hs win.hl z.hw hdpos t)

end ChunkProof

theorem chunk_control {n m a b d : ℕ} {s : Finset ℕ} {R L : ℝ} {E : ℕ → ℕ → ℕ → ℝ}
    (hE : Covers R E) (win : Window n m a s (R ^ 900) L) (ha : 0 < a) (hb : 0 < b)
    (hd : a.gcd b ∣ n) (hw : b ≤ n.sqrt) (hdpos : 0 < d) (hdle : d ≤ n.sqrt) (i : ℕ × ℕ) :
    chunk n m a b s d i ≤
      ∑ t ∈ s.powerset, (2 * price E (b/a.gcd b) (b/a.gcd b * pr t)
        (b/a.gcd b * Nat.lcm (pr t) d) (a/a.gcd b) (n/a.gcd b) +
        charge3 s L (b/a.gcd b) d) := by
  have hg := Nat.gcd_pos_of_pos_left b ha
  have h : Factors a b n (a.gcd b) (a/a.gcd b) (b/a.gcd b) (n/a.gcd b) :=
    ⟨hg,Nat.div_pos (Nat.le_of_dvd ha (Nat.gcd_dvd_left ..)) hg,
     Nat.div_pos (Nat.le_of_dvd hb (Nat.gcd_dvd_right ..)) hg,
     Nat.mul_div_cancel' (Nat.gcd_dvd_left ..), Nat.mul_div_cancel' (Nat.gcd_dvd_right ..),
     Nat.mul_div_cancel' hd,Nat.coprime_div_gcd_div_gcd hg⟩
  exact ChunkProof.side_charge h hE win ((Nat.div_le_self ..).trans hw) hdpos hdle i


namespace Mesh

def step (R : ℝ) : ℕ := ⌈R ^ 700⌉₊
def grid (R : ℝ) := range (⌊R ^ 200⌋₊ + 2)
def mass (R : ℝ) (q c : ℕ) : ℝ :=
  ∑ j ∈ grid R, dev q c (j * step R) ^ 2
def charge (R : ℝ) (_w q c : ℕ) : ℝ :=
  Real.sqrt (mass R q c) + (step R : ℝ) / q.totient

variable {R : ℝ}

theorem size_step (hR : 10 ≤ R) : (step R : ℝ) ≤ 2 * R ^ 700 := by
  have h : 1 ≤ R ^ 700 := one_le_pow₀ (by linarith)
  exact (Nat.ceil_lt_add_one (zero_le_one.trans h)).le.trans (by linarith only [h])

theorem size_grid (hR : 10 ≤ R) : ((grid R).card : ℝ) ≤ 2 * R ^ 200 := by
  have h : R ≤ R ^ 200 := le_self_pow₀ (by linarith) (by decide)
  rw [grid, card_range, Nat.cast_add, Nat.cast_ofNat]
  linarith only [h, hR, Nat.floor_le (show 0 ≤ R ^ 200 by positivity)]

theorem grid_mul (hR : 10 ≤ R) {j : ℕ} (hj : j ∈ grid R) :
    ((j * step R : ℕ) : ℝ) ≤ 4 * R ^ 900 := by
  have hj' : j < (grid R).card := by rw [grid, card_range]; exact mem_range.mp hj
  rw [Nat.cast_mul]
  calc
    _ ≤ (2 * R ^ 200) * (2 * R ^ 700) :=
      mul_le_mul ((Nat.cast_le.mpr hj'.le).trans (size_grid hR)) (size_step hR)
        (Nat.cast_nonneg _) (by positivity)
    _ = _ := by
      rw [mul_mul_mul_comm, ← pow_add]
      norm_num

theorem bracket_aux {X Y : ℝ} {H t : ℕ}
    (hp : 0 < Y) (hh : Y ≤ H) (ht : (t : ℝ) ≤ X * Y) :
    ∃ j ∈ range (⌊X⌋₊ + 2), j + 1 ∈ range (⌊X⌋₊ + 2) ∧
      j * H ≤ t ∧ t ≤ (j + 1) * H := by
  have hp' : 0 < H := by exact_mod_cast hp.trans_le hh
  let j := t / H
  have hl : j * H ≤ t := Nat.div_mul_le_self _ _
  have hu : t < (j + 1) * H := (Nat.div_lt_iff_lt_mul hp').mp (Nat.lt_succ_self j)
  have hb : (j : ℝ) * Y ≤ X * Y := by
    calc
      _ ≤ j * (H : ℝ) := mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg _)
      _ ≤ (t : ℝ) := by exact_mod_cast hl
      _ ≤ X * Y := ht
  have hb' := Nat.le_floor (le_of_mul_le_mul_right hb hp)
  refine ⟨j, mem_range.mpr ?_, mem_range.mpr ?_, hl, hu.le⟩ <;> omega

theorem bracket (hR : 10 ≤ R) (t : ℕ) (ht : (t : ℝ) ≤ R ^ 900) :
    ∃ j ∈ grid R, j + 1 ∈ grid R ∧ j * step R ≤ t ∧ t ≤ (j + 1) * step R := by
  have he : R ^ 900 = R ^ 200 * R ^ 700 := by rw [← pow_add]
  rw [he] at ht
  exact bracket_aux (X := R ^ 200) (Y := R ^ 700) (H := step R)
    (by positivity) (Nat.le_ceil _) ht

theorem sum_mono (q c u v : ℕ) (h : u ≤ v) :
    (∑ p ∈ ap u q c, TwoSieve.F p) ≤ ∑ p ∈ ap v q c, TwoSieve.F p := by
  refine sum_le_sum_of_subset_of_nonneg (ap_mono u v q c h) ?_
  intro p _ _
  unfold TwoSieve.F
  split
  · next hp => exact Real.log_nonneg (by exact_mod_cast hp.one_le)
  · exact le_rfl

theorem at_grid (q c : ℕ) {j : ℕ} (hj : j ∈ grid R) :
    dev q c (j * step R) ≤ Real.sqrt (mass R q c) := by
  apply Real.le_sqrt_of_sq_le
  exact single_le_sum (f := fun j => dev q c (j * step R) ^ 2)
    (fun _ _ => sq_nonneg _) hj

theorem covers (hR : 10 ≤ R) : Covers R (charge R) := by
  constructor
  · intro w q c
    unfold charge
    positivity
  intro w q c t _ _ _ _ _ ht
  obtain ⟨j, hj, hj', hl, hu⟩ := bracket hR t ht
  have ha := (abs_le.mp (at_grid q c hj)).1
  have hb := (abs_le.mp (at_grid q c hj')).2
  have hlow := sum_mono q c _ _ hl
  have hhigh := sum_mono q c _ _ hu
  have hlen : (((j + 1) * step R : ℕ) : ℝ) / q.totient =
      ((j * step R : ℕ) : ℝ) / q.totient + (step R : ℝ) / q.totient := by
    rw [Nat.add_mul, one_mul, Nat.cast_add, add_div]
  have hlo := div_le_div_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr hl)
    (Nat.cast_nonneg (α := ℝ) q.totient)
  have hhi := div_le_div_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr hu)
    (Nat.cast_nonneg (α := ℝ) q.totient)
  unfold charge dev
  rw [abs_le]
  constructor
  · linarith only [ha, hlow, hhi, hlen]
  · linarith only [hb, hhigh, hlo, hlen]

theorem mass_nonneg (R : ℝ) (q c : ℕ) : 0 ≤ mass R q c :=
  sum_nonneg fun _ _ => sq_nonneg _

def residues (q : ℕ) := (range q).filter (fun c => c.Coprime q)

theorem total_mass (hR : 10 ≤ R) (hsq : SquareBound R)
    (q : ℕ) (hq : 0 < q) (hlog : Real.log q ≤ R ^ 3) :
    ∑ c ∈ residues q, mass R q c ≤ R ^ 1126 := by
  have hgrid : ((grid R).card : ℝ) ≤ R ^ 201 := by
    calc
      _ ≤ 2 * R ^ 200 := size_grid hR
      _ ≤ R * R ^ 200 :=
        mul_le_mul_of_nonneg_right (by linarith only [hR]) (by positivity)
      _ = _ := (pow_succ' R 200).symm
  unfold mass
  rw [sum_comm]
  calc
    _ ≤ ∑ _j ∈ grid R, R ^ 925 :=
      sum_le_sum fun j hj => hsq q hq hlog _ (grid_mul hR hj)
    _ = ((grid R).card : ℝ) * R ^ 925 := by rw [sum_const, nsmul_eq_mul]
    _ ≤ R ^ 201 * R ^ 925 := mul_le_mul_of_nonneg_right hgrid (by positivity)
    _ = _ := (pow_add R 201 925).symm

theorem class_card {X : ℝ} (hx : 1 ≤ X) (m : ℕ) (hm : 0 < m) (V : Finset ℕ)
    (hv : ∀ a ∈ V, (a : ℝ) ≤ m * X)
    (hmv : ∀ a ∈ V, ∀ b ∈ V, Nat.ModEq m a b) :
    (V.card : ℝ) ≤ X + 1 := by
  have hcard : V.card ≤ ⌊X⌋₊ + 1 := by
    rw [← card_range (⌊X⌋₊ + 1)]
    refine card_le_card_of_injOn (fun a => a / m) ?_ ?_
    · intro a ha
      have hl : ((a / m : ℕ) : ℝ) * m ≤ a := by exact_mod_cast Nat.div_mul_le_self a m
      have hp : (0 : ℝ) < m := by exact_mod_cast hm
      exact mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor (le_of_mul_le_mul_right
        (hl.trans ((hv a ha).trans_eq (mul_comm ..))) hp)))
    · intro a ha b hb he
      exact (Nat.ext_div_modEq_iff m a b).mpr ⟨he, hmv a ha b hb⟩
  refine (Nat.cast_le.mpr hcard).trans ?_
  rw [Nat.cast_add, Nat.cast_one]
  exact add_le_add (Nat.floor_le (zero_le_one.trans hx)) le_rfl

theorem tag_card (hR : 10 ≤ R) (u q a N : ℕ) (hu : u ∣ q) (hq : 0 < q)
    (hm : (q : ℝ) ≤ u * R) :
    ((tags u q a N).card : ℝ) ≤ R ^ 2 := by
  refine (class_card (X := R) (by linarith) u (Nat.pos_of_dvd_of_pos hu hq)
    (tags u q a N) ?_ ?_).trans (by nlinarith only [hR])
  · intro c hc
    exact (Nat.cast_le.mpr (mem_range.mp (mem_filter.mp hc).1).le).trans hm
  · intro c hc d hd
    obtain ⟨_, _, hac, he⟩ := mem_filter.mp hc
    obtain ⟨_, _, _, he'⟩ := mem_filter.mp hd
    exact Nat.ModEq.cancel_left_of_coprime hac.symm (he.trans he'.symm)

theorem count (hR : 10 ≤ R) (w u q N : ℕ) (hw : 0 < w) (hd : w ∣ u) (hu : u ∣ q)
    (J : ℝ) (hJ : 1 ≤ J) (V : Finset ℕ) (hv : ∀ a ∈ V, 1 ≤ a ∧ (a : ℝ) ≤ w * J)
    (c : ℕ) : ((V.filter fun a => c ∈ tags u q a N).card : ℝ) ≤ (J * R) ^ 2 := by
  have hJR : J + 1 ≤ J * R := by nlinarith only [hJ, hR]
  have h1 : 1 ≤ J * R := by linarith only [hJR, hJ]
  refine (class_card hJ w hw _ (fun a ha => (hv a (mem_filter.mp ha).1).2) ?_).trans
    (hJR.trans (le_self_pow₀ h1 (by decide)))
  intro a ha b hb
  obtain ⟨_, hc, _, h₁⟩ := mem_filter.mp (mem_filter.mp ha).2
  obtain ⟨_, _, _, h₂⟩ := mem_filter.mp (mem_filter.mp hb).2
  exact (Nat.ModEq.cancel_right_of_coprime (hc.of_dvd_right hu).symm
    (h₁.trans h₂.symm)).of_dvd hd

theorem regroup (u q N : ℕ) (V : Finset ℕ) (f : ℕ → ℝ) :
    ∑ a ∈ V, ∑ c ∈ tags u q a N, f c =
      ∑ c ∈ residues q, ((V.filter fun a => c ∈ tags u q a N).card : ℝ) * f c := by
  calc
    _ = ∑ a ∈ V, ∑ c ∈ residues q, if c ∈ tags u q a N then f c else 0 := by
      refine sum_congr rfl fun a _ => ?_
      rw [← sum_filter]
      have he : (residues q).filter (fun c => c ∈ tags u q a N) = tags u q a N := by
        ext c
        constructor
        · exact fun h => (mem_filter.mp h).2
        · intro hc
          obtain ⟨hcq, hc', _⟩ := mem_filter.mp hc
          exact mem_filter.mpr ⟨mem_filter.mpr ⟨hcq, hc'⟩, hc⟩
      rw [he]
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun c _ => ?_
      rw [← sum_filter, sum_const, nsmul_eq_mul]


theorem masses (hR : 10 ≤ R) (hsq : SquareBound R)
    (w u q N : ℕ) (hw : 0 < w) (hd : w ∣ u) (hu : u ∣ q)
    (hq : 0 < q) (hlog : Real.log q ≤ R ^ 3)
    (J : ℝ) (hJ : 1 ≤ J) (V : Finset ℕ) (hv : ∀ a ∈ V, 1 ≤ a ∧ (a : ℝ) ≤ w * J) :
    ∑ a ∈ V, ∑ c ∈ tags u q a N, mass R q c ≤ (J * R) ^ 2 * R ^ 1126 := by
  rw [regroup]
  calc
    _ ≤ ∑ c ∈ residues q, (J * R) ^ 2 * mass R q c :=
      sum_le_sum fun c _ => mul_le_mul_of_nonneg_right (count hR w u q N hw hd hu J hJ V hv c)
        (mass_nonneg R q c)
    _ = (J * R) ^ 2 * ∑ c ∈ residues q, mass R q c := (mul_sum ..).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left (total_mass hR hsq q hq hlog) (sq_nonneg _)

theorem tag_sq (hR : 10 ≤ R) (u q a N : ℕ) (hu : u ∣ q) (hq : 0 < q)
    (hm : (q : ℝ) ≤ u * R) :
    (∑ c ∈ tags u q a N, Real.sqrt (mass R q c)) ^ 2 ≤
    R ^ 2 * ∑ c ∈ tags u q a N, mass R q c := by
  refine sq_sum_le_card_mul_sum_sq.trans ?_
  simp_rw [Real.sq_sqrt (mass_nonneg R q _)]
  exact mul_le_mul_of_nonneg_right (tag_card hR u q a N hu hq hm)
    (sum_nonneg fun _ _ => mass_nonneg ..)

theorem roots (hR : 10 ≤ R) (hsq : SquareBound R)
    (w u q N : ℕ) (hw : 0 < w) (hd : w ∣ u) (hu : u ∣ q)
    (hq : 0 < q) (hm : (q : ℝ) ≤ u * R) (hlog : Real.log q ≤ R ^ 3)
    (J : ℝ) (hJ : 1 ≤ J) (V : Finset ℕ) (hc : (V.card : ℝ) ≤ R ^ 400)
    (hv : ∀ a ∈ V, 1 ≤ a ∧ (a : ℝ) ≤ w * J) :
    ∑ a ∈ V, ∑ c ∈ tags u q a N, Real.sqrt (mass R q c) ≤ J * R ^ 765 := by
  have hb : ∑ a ∈ V, (∑ c ∈ tags u q a N, Real.sqrt (mass R q c)) ^ 2 ≤
      R ^ 2 * ((J * R) ^ 2 * R ^ 1126) := by
    refine (sum_le_sum fun a _ => tag_sq hR u q a N hu hq hm).trans ?_
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (masses hR hsq w u q N hw hd hu hq hlog J hJ V hv)
      (sq_nonneg _)
  refine le_of_sq_le_sq (sq_sum_le_card_mul_sum_sq.trans ?_) (by positivity)
  calc
    _ ≤ R ^ 400 * (R ^ 2 * ((J * R) ^ 2 * R ^ 1126)) :=
      mul_le_mul hc hb (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
    _ = _ := by ring

theorem rho_bound (w q : ℕ) (hw : 0 < w) (hd : w ∣ q) (hq : 0 < q) (htau : τ w ≤ R) :
    (w : ℝ) / q.totient ≤ R := by
  have hdiv := Nat.le_of_dvd (Nat.totient_pos.mpr hq) (Nat.totient_dvd_of_dvd hd)
  have hpos : (0 : ℝ) < w.totient := by exact_mod_cast Nat.totient_pos.mpr hw
  exact (div_le_div_of_nonneg_left (Nat.cast_nonneg w) hpos (Nat.cast_le.mpr hdiv)).trans
    ((rho_le_tau w hw).trans htau)

theorem size_V (hR : 1 ≤ R) (w : ℕ) (V : Finset ℕ)
    (hv : ∀ a ∈ V, 1 ≤ a ∧ (a : ℝ) ≤ w * R) : (V.card : ℝ) ≤ w * R := by
  have hs : V ⊆ Icc 1 ⌊(w : ℝ) * R⌋₊ :=
    fun a ha => mem_Icc.mpr ⟨(hv a ha).1, Nat.le_floor (hv a ha).2⟩
  have hc := card_le_card hs
  rw [Nat.card_Icc, Nat.add_sub_cancel] at hc
  exact (Nat.cast_le.mpr hc).trans (Nat.floor_le (by positivity))

theorem rounding (hR : 10 ≤ R)
    (w u q N : ℕ) (hw : 0 < w) (hd : w ∣ u) (hu : u ∣ q)
    (hq : 0 < q) (hm : (q : ℝ) ≤ u * R) (htau : τ w ≤ R)
    (J : ℝ) (hJ : 1 ≤ J) (V : Finset ℕ) (hv : ∀ a ∈ V, 1 ≤ a ∧ (a : ℝ) ≤ w * J) :
    ∑ a ∈ V, ∑ _c ∈ tags u q a N, (step R : ℝ) / q.totient ≤ J * R ^ 704 := by
  have hpos : 0 ≤ (step R : ℝ) / q.totient := by positivity
  have hstep : (step R : ℝ) ≤ R ^ 701 := by
    calc
      _ ≤ 2 * R ^ 700 := size_step hR
      _ ≤ R * R ^ 700 := mul_le_mul_of_nonneg_right (by linarith only [hR]) (by positivity)
      _ = _ := (pow_succ' R 700).symm
  calc
    _ ≤ ∑ _a ∈ V, R ^ 2 * ((step R : ℝ) / q.totient) := by
      refine sum_le_sum fun a _ => ?_
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (tag_card hR u q a N hu hq hm) hpos
    _ = V.card * (R ^ 2 * ((step R : ℝ) / q.totient)) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ (w * J) * (R ^ 2 * ((step R : ℝ) / q.totient)) :=
      mul_le_mul_of_nonneg_right (size_V hJ w V hv) (mul_nonneg (sq_nonneg _) hpos)
    _ = (w / (q.totient : ℝ)) * (J * R ^ 2) * (step R : ℝ) := by ring
    _ ≤ R * (J * R ^ 2) * R ^ 701 :=
      mul_le_mul (mul_le_mul_of_nonneg_right (rho_bound w q hw (hd.trans hu) hq htau)
        (by positivity)) hstep (Nat.cast_nonneg _) (by positivity)
    _ = _ := by ring

theorem rates (hR : 10 ≤ R) (hsq : SquareBound R) : Rates R (charge R) := by
  intro w u q N hw hd hu hq hm hlog htau J hJ V hc hv
  unfold price charge
  simp only [sum_add_distrib]
  have h1 : 1 ≤ R := by linarith
  calc
    _ ≤ J * R ^ 765 + J * R ^ 704 := by
      exact add_le_add (roots hR hsq w u q N hw hd hu hq hm hlog J hJ V hc hv)
        (rounding hR w u q N hw hd hu hq hm htau J hJ V hv)
    _ = J * (R ^ 765 + R ^ 704) := (mul_add ..).symm
    _ ≤ J * R ^ 776 := by
      refine mul_le_mul_of_nonneg_left ?_ (zero_le_one.trans hJ)
      calc
        _ ≤ R ^ 765 + R ^ 765 := add_le_add le_rfl (pow_le_pow_right₀ h1 (by decide))
        _ = 2 * R ^ 765 := (two_mul _).symm
        _ ≤ R * R ^ 765 := mul_le_mul_of_nonneg_right (by linarith only [hR]) (by positivity)
        _ = R ^ 766 := (pow_succ' R 765).symm
        _ ≤ R ^ 776 := pow_le_pow_right₀ h1 (by decide)

end Mesh

theorem fine_grid {R : ℝ} (hR : 10 ≤ R) (hsq : SquareBound R) :
    ∃ E, Covers R E ∧ Rates R E := by
  exact ⟨Mesh.charge R, Mesh.covers hR, Mesh.rates hR hsq⟩


-- The outer summation and the sifting estimates here adapt the Apache-2.0
-- TS03 proof of gfhdhytghd, with a different mean square for nearby factors.
open Real

structure Sizes (n : ℕ) (s : Finset ℕ) (R L : ℝ) : Prop where
  big : 10 ≤ R
  scale : R ^ 1200 = (n : ℝ)
  logeq : L = 1 + Real.log n
  one : 1 ≤ L
  small : L ≤ R
  near : Real.exp (uexp L) ≤ R
  sieve : primes s
  cut : ∀ p ∈ s, (p : ℝ) ≤ L
  count : (2:ℝ) ^ s.card ≤ R
  divs : ∀ b : ℕ, 0 < b → b ≤ n → τ b ≤ R

theorem sieve_count :
    ∀ᶠ L : ℝ in atTop, ∀ s : Finset ℕ, primes s → (∀ p ∈ s, (p:ℝ) ≤ L) →
      (2:ℝ)^s.card ≤ Real.exp (L / 2400) := by
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  filter_upwards [Chebyshev.eventually_primeCounting_le (show (0:ℝ)<1 by norm_num),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (2400*(Real.log 4+1)*Real.log 2)),
    eventually_ge_atTop (1:ℝ)] with L h h' hl
  intro s hs hp
  have e : s ⊆ Nat.primesLE ⌊L⌋₊ :=
    fun p hq => Nat.mem_primesLE.mpr ⟨Nat.le_floor (hp p hq),hs p hq⟩
  have g := card_le_card e
  rw [Nat.primesLE_card_eq_primeCounting] at g
  rw [← Real.log_le_log_iff (by positivity) (by positivity),Real.log_pow,Real.log_exp]
  have hlog : 0 < Real.log L := lt_of_lt_of_le (by positivity) h'
  refine (mul_le_mul_of_nonneg_right ((show (s.card:ℝ) ≤ _ by exact_mod_cast g).trans h)
    h2.le).trans ?_
  rw [div_mul_eq_mul_div, div_le_iff₀ hlog]
  nlinarith only [mul_le_mul_of_nonneg_right h' (by linarith : 0 ≤ L)]

theorem scales (A : ℝ) (hA : 0 < A) :
    ∀ᶠ n : ℕ in atTop,
      let L := 1 + Real.log (n:ℝ)
      let s := (Icc 1 n).filter (fun r => Nat.Prime r ∧ (r:ℝ) ≤ L)
      ∃ R : ℝ, Sizes n s R L ∧ SquareBound R ∧ L ^ A ≤ R := by
  obtain ⟨C,hC,hτ⟩ :=
    LixiangAnalyticNumberTheory.ExponentialSums.card_divisors_le_rpow
      (show (0:ℝ) < 1/2400 by norm_num)
  have hl : Tendsto (fun n : ℕ => 1+Real.log n) atTop atTop :=
    tendsto_atTop_add_const_left _ _ (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have hr : Tendsto (fun n : ℕ => (n:ℝ)^((1:ℝ)/1200)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/1200)).comp tendsto_natCast_atTop_atTop
  have hr' : Tendsto (fun n : ℕ => (n:ℝ)^((1:ℝ)/2400)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/2400)).comp tendsto_natCast_atTop_atTop
  have he : Tendsto (fun n : ℕ => (1+Real.log n)^((47:ℝ)/50)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 47/50)).comp hl
  filter_upwards [eventually_ge_atTop 1, hl.eventually (eventually_ge_atTop 2),
      hl.eventually sieve_count, hr.eventually (eventually_ge_atTop 10),
      hr.eventually square_eventual, hr'.eventually (eventually_ge_atTop C),
      he.eventually (eventually_ge_atTop 2400),
      hl.eventually (smalllog 1 (2400*A) (by norm_num) (by positivity)),
      hl.eventually (smalllog 1 2400 (by norm_num) (by norm_num))] with n hn hL hc hR hs hdiv hsep hpow hlog
  let R := (n:ℝ)^((1:ℝ)/1200)
  let L := 1+Real.log (n:ℝ)
  let s := (Icc 1 n).filter fun r => Nat.Prime r ∧ (r:ℝ) ≤ L
  have hp : primes s := fun _ h => (mem_filter.mp h).2.1
  have hcut : ∀ p ∈ s, (p:ℝ) ≤ L := fun p h => (mem_filter.mp h).2.2
  change 2 ≤ L at hL
  have hl0 : 0 < L := by linarith
  have hn0 : 0 < (n:ℝ) := by positivity
  have hr0 : 0 < R := by unfold R; positivity
  have hlogR : L / 2400 ≤ Real.log R := by
    unfold R
    rw [Real.log_rpow hn0]
    unfold L at *
    linarith only [hL]
  change 2400 * A * Real.log L ≤ L ^ (1:ℝ) at hpow
  change 2400 * Real.log L ≤ L ^ (1:ℝ) at hlog
  rw [Real.rpow_one] at hpow hlog
  refine ⟨R, ⟨hR, ?_, rfl, by linarith, ?_, ?_, hp, hcut, ?_, ?_⟩, hs, ?_⟩
  · unfold R
    rw [← Real.rpow_mul_natCast hn0.le]
    norm_num
  · exact (Real.log_le_log_iff hl0 hr0).mp (by linarith only [hlog,hlogR])
  · apply (Real.log_le_log_iff (by positivity) hr0).mp
    rw [Real.log_exp,uexp]
    have h := mul_le_mul_of_nonneg_left hsep
      (by positivity : 0 ≤ L ^ ((3:ℝ)/50))
    change _ ≤ L ^ ((3:ℝ)/50) * L ^ ((47:ℝ)/50) at h
    rw [← Real.rpow_add hl0,show (3:ℝ)/50+47/50=1 by norm_num,Real.rpow_one] at h
    linarith only [h,hlogR]
  · exact (hc s hp hcut).trans ((Real.exp_le_exp.mpr hlogR).trans_eq (Real.exp_log hr0))
  · intro b hb hb'
    refine (hτ b hb).trans ?_
    calc
      _ ≤ (n:ℝ)^((1:ℝ)/2400) * (n:ℝ)^((1:ℝ)/2400) :=
        mul_le_mul hdiv (Real.rpow_le_rpow (by positivity) (by exact_mod_cast hb') (by norm_num))
          (by positivity) (by positivity)
      _ = R := by rw [← Real.rpow_add hn0]; unfold R; norm_num
  · apply (Real.log_le_log_iff (by positivity) hr0).mp
    rw [Real.log_rpow hl0]
    linarith only [hpow,hlogR]


namespace Sizes
variable {n m a b g : ℕ} {s : Finset ℕ} {R L : ℝ} (h : Sizes n s R L)
include h

theorem Rpos : 0 < R := lt_of_lt_of_le (by norm_num) h.big

theorem Rone : 1 ≤ R := le_trans (by norm_num) h.big

theorem cap (ha : a ^ 3 ≤ n) : (a:ℝ) ≤ R ^ 400 := by
  apply (pow_le_pow_iff_left₀ (Nat.cast_nonneg a)
    (pow_nonneg h.Rpos.le 400) (by decide : (3:ℕ) ≠ 0)).mp
  rw [← pow_mul, show 400 * 3 = 1200 by decide, h.scale]
  exact_mod_cast ha

theorem win (m : ℕ) (ha : 0 < a) (hhi : n < a ^ 4) :
    Window n m a s (R ^ 900) L := by
  have hr := h.Rpos
  have h1 : R ^ 300 ≤ (a:ℝ) := by
    apply (pow_le_pow_iff_left₀ (by positivity : 0 ≤ R ^ 300)
      (Nat.cast_nonneg a) (by decide : (4:ℕ) ≠ 0)).mp
    rw [← pow_mul, show 300 * 4 = 1200 by decide,h.scale]
    exact_mod_cast hhi.le
  refine ⟨h.sieve,?_,by positivity,?_,?_,by linarith [h.one]⟩
  · intro p hp
    apply le_trans _ (le_max_right ..)
    rw [Nat.le_sqrt']
    have hpr : (p:ℝ) ≤ R := (h.cut p hp).trans h.small
    have hx := (pow_le_pow_left₀ (Nat.cast_nonneg p) hpr 2).trans
      (pow_le_pow_right₀ h.Rone (by decide : (2:ℕ) ≤ 1200))
    rw [h.scale] at hx
    exact_mod_cast hx
  · refine (Nat.cast_div_le (α:=ℝ)).trans ?_
    rw [div_le_iff₀ (by positivity)]
    calc
      _ = R ^ 900 * R ^ 300 := by rw [← pow_add, show 900 + 300 = 1200 by decide,h.scale]
      _ ≤ _ := mul_le_mul_of_nonneg_left h1 (by positivity)
  · rw [h.logeq,← h.scale,Real.log_pow,Real.log_pow]
    norm_num
    linarith [Real.log_nonneg h.Rone]

theorem log_mod {w : ℕ} (hw : 0 < w) (hw' : w ≤ n)
    {t : Finset ℕ} (ht : t ∈ s.powerset) : Real.log (↑(w * pr t) : ℝ) ≤ R + R * R := by
  have hsub := mem_powerset.mp ht
  have hp := h.sieve.mono hsub
  have hpos := hp.pos
  have hc : (t.card:ℝ) ≤ R := by
    have he : t ⊆ Icc 1 ⌊R⌋₊ :=
      fun p hq => mem_Icc.mpr ⟨(hp p hq).one_le,Nat.le_floor ((h.cut p (hsub hq)).trans h.small)⟩
    have hle := card_le_card he
    rw [Nat.card_Icc,Nat.add_sub_cancel] at hle
    exact (Nat.cast_le.mpr hle).trans (Nat.floor_le h.Rpos.le)
  rw [Nat.cast_mul,Real.log_mul (by positivity) (by positivity)]
  have hlogw : Real.log w ≤ R := (Real.log_le_log (by positivity)
    (Nat.cast_le.mpr hw')).trans (by linarith only [h.logeq,h.small])
  have hprd : Real.log (pr t) ≤ R * R := by
    rw [pr,Nat.cast_prod, Real.log_prod (fun p hq => by exact_mod_cast (hp p hq).ne_zero)]
    calc
      _ ≤ ∑ _p ∈ t, R := by
        refine sum_le_sum fun p hq => ?_
        exact (Real.log_le_sub_one_of_pos (Nat.cast_pos.mpr (hp p hq).pos)).trans
          ((sub_le_self _ zero_le_one).trans ((h.cut p (hsub hq)).trans h.small))
      _ ≤ _ := by rw [sum_const,nsmul_eq_mul];exact mul_le_mul_of_nonneg_right hc h.Rpos.le
  exact add_le_add hlogw hprd
theorem log_fine {w d : ℕ} (hw : 0 < w) (hw' : w ≤ n)
    (hd : 0 < d) (hd' : (d:ℝ) ≤ R) {t : Finset ℕ} (ht : t ∈ s.powerset) :
    Real.log (↑(w * Nat.lcm (pr t) d) : ℝ) ≤ R ^ 3 := by
  have hp := (h.sieve.mono (mem_powerset.mp ht)).pos
  have hu := Nat.mul_pos hw hp
  have hl := Nat.lcm_pos hp hd
  have hq := Nat.mul_pos hw hl
  have he : w * Nat.lcm (pr t) d ≤ w * pr t * d := by
    rw [mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.le_of_dvd (Nat.mul_pos hp hd)
      (Nat.lcm_dvd (dvd_mul_right ..) (dvd_mul_left ..)))
  refine (Real.log_le_log (by positivity) (Nat.cast_le.mpr he)).trans ?_
  rw [Nat.cast_mul, Real.log_mul (by positivity) (by positivity)]
  have hdlog := (Real.log_le_sub_one_of_pos (Nat.cast_pos.mpr hd)).trans
    ((sub_le_self _ zero_le_one).trans hd')
  refine (add_le_add (h.log_mod hw hw' ht) hdlog).trans ?_
  nlinarith only [h.big, h.Rpos, mul_le_mul_of_nonneg_right h.big (sq_nonneg R)]

theorem off_fine {w d : ℕ} (hw : 0 < w) (hw' : w ≤ n) (hd : 0 < d)
    (hd' : d ≤ n) : charge3 s L w d ≤ R ^ 5 := by
  have he : charge3 s L w d = offset s L (d*w) := by
    unfold charge3 offset
    rw [mul_assoc (pr s)]
  rw [he]
  refine (offset_cost h.sieve (Nat.mul_pos hd hw) h.one h.cut).trans ?_
  have h0 := h.Rpos
  have hL : 0 ≤ L := zero_le_one.trans h.one
  have ht := (tau_mul d w).trans
    (mul_le_mul (h.divs d hd hd') (h.divs w hw hw') (tau_nn w) h0.le)
  calc
    _ ≤ R*(R*R)*R*R := by
      exact mul_le_mul (mul_le_mul (mul_le_mul (le_trans (by norm_num) h.big)
        ht (tau_nn _) h0.le) h.small hL (by positivity)) h.count (by positivity) (by positivity)
    _ = R ^ 5 := by ring

end Sizes


def OpenBand (n : ℕ) (p : ℕ × ℕ) : Prop :=
  0 < p.1 ∧ 0 < p.2 ∧ n < p.1^4 ∧ p.1^3 ≤ n ∧
    p.2^3 ≤ n ∧ p.1.gcd p.2 ∣ n

theorem sum_bound_pow {ι : Type} {R : ℝ} {j k : ℕ}
    {V : Finset ι} {f : ι → ℝ} (hr : 0 < R) (hv : (V.card:ℝ) ≤ R ^ j)
    (hf : ∀ i ∈ V, f i ≤ R ^ k) :
    ∑ i ∈ V, f i ≤ R ^ (j+k) := by
  rw [pow_add]
  have h := sum_le_card_nsmul V f _ hf
  rw [nsmul_eq_mul] at h
  exact h.trans (mul_le_mul_of_nonneg_right hv (by positivity))

theorem sum_card_pos {U : Finset ℕ} {B : ℝ} (hb : 0 ≤ B)
    (hU : ∀ u ∈ U, 1 ≤ u ∧ (u:ℝ) ≤ B) : (U.card:ℝ) ≤ B := by
  have hi : U ⊆ Icc 1 ⌊B⌋₊ :=
    fun u h => mem_Icc.mpr ⟨(hU u h).1,Nat.le_floor (hU u h).2⟩
  have h := card_le_card hi
  rw [Nat.card_Icc,Nat.add_sub_cancel] at h
  exact (Nat.cast_le.mpr h).trans (Nat.floor_le hb)

set_option maxRecDepth 4096 in
theorem band_block {n m b g d : ℕ} (i : ℕ × ℕ) {s : Finset ℕ} {R L : ℝ} {E : ℕ → ℕ → ℕ → ℝ}
    (h : Sizes n s R L) (hE : Covers R E) (hPay : Rates R E)
    (hd : 0 < d) (hbd : (d:ℝ) ≤ R)
    (hb : 0 < b) (hb' : b ^ 3 ≤ n) (hg : g ∈ b.divisors)
    (P : Finset (ℕ × ℕ)) (hP : ∀ p ∈ P, OpenBand n p ∧ p.2 = b ∧ p.1.gcd b = g) :
    (∑ p ∈ P, τ p.1 * τ p.2 * chunk n m p.1 p.2 s d i) ≤ R ^ 400 / (b:ℝ) * R ^ 780 := by
  have hr := h.Rpos
  have h1 := h.Rone
  have hbn : b ≤ n := (Nat.le_self_pow (by decide : 3 ≠ 0) b).trans hb'
  let J := R ^ 400 / (b:ℝ)
  have hJ : 1 ≤ J := (one_le_div (by positivity)).mpr (h.cap hb')
  have hj : 0 < J := div_pos (pow_pos hr 400) (Nat.cast_pos.mpr hb)
  have hdle : d ≤ n.sqrt := by
    rw [Nat.le_sqrt']
    have hsq := (pow_le_pow_left₀ (Nat.cast_nonneg d) hbd 2).trans
      (pow_le_pow_right₀ h.Rone (by decide : (2:ℕ) ≤ 1200))
    rw [h.scale] at hsq
    exact_mod_cast hsq
  have hdn := hdle.trans (Nat.sqrt_le_self n)
  have hgd := (Nat.mem_divisors.mp hg).1
  have hgp := Nat.pos_of_mem_divisors hg
  let w := b/g
  have hw : 0 < w := Nat.div_pos (Nat.le_of_dvd hb hgd) hgp
  have hwb : w ≤ b := Nat.div_le_self ..
  have hwn := hwb.trans hbn
  have hc : (w:ℝ) ≤ R ^ 400 := (Nat.cast_le.mpr hwb).trans (h.cap hb')
  let f := fun p : ℕ × ℕ => p.1 / g
  have hgd' (p) (hp : p ∈ P) : g ∣ p.1 := (hP p hp).2.2 ▸ Nat.gcd_dvd_left ..
  have he (p) (hp : p ∈ P) : g * f p = p.1 := Nat.mul_div_cancel' (hgd' p hp)
  have hf : Set.InjOn f ↑P := by
    intro p hp q hq e
    exact Prod.ext ((he p hp).symm.trans ((congrArg (g * ·) e).trans (he q hq)))
      ((hP p hp).2.1.trans (hP q hq).2.1.symm)
  let V := P.image f
  have hm (p) (hp : p ∈ P) : 1 ≤ f p ∧ (f p:ℝ) ≤ w * J ∧ (f p:ℝ) ≤ R ^ 400 := by
    obtain ⟨⟨ha,_,_,ha',_,_⟩,_,_⟩ := hP p hp
    refine ⟨Nat.div_pos (Nat.le_of_dvd ha (hgd' p hp)) hgp, ?_,
      (Nat.cast_le.mpr (Nat.div_le_self ..)).trans (h.cap ha')⟩
    apply le_of_mul_le_mul_left _ (by positivity : 0 < (g:ℝ))
    rw [← Nat.cast_mul,he p hp,← mul_assoc,← Nat.cast_mul,show g * w = b from Nat.mul_div_cancel' hgd]
    unfold J
    rw [mul_div_cancel₀ _ (by positivity : (b:ℝ) ≠ 0)]
    exact h.cap ha'
  have hv : (V.card:ℝ) ≤ R ^ 400 := by
    refine sum_card_pos (by positivity) ?_
    intro i hi
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hi
    exact ⟨(hm p hp).1,(hm p hp).2.2⟩
  have hpv : (P.card:ℝ) ≤ R ^ 400 := by simpa only [V,card_image_of_injOn hf] using hv
  have hlbl (i) (hi : i ∈ V) : 1 ≤ i ∧ (i:ℝ) ≤ w*J := by
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hi
    exact ⟨(hm p hp).1,(hm p hp).2.1⟩
  let charge := fun (t : Finset ℕ) (p : ℕ × ℕ) =>
    2 * price E w (w * pr t) (w * Nat.lcm (pr t) d) (f p) (n/g) + charge3 s L w d
  have hcost (t) (ht : t ∈ s.powerset) : ∑ p ∈ P, charge t p ≤ J * R ^ 777 := by
    have hp := (h.sieve.mono (mem_powerset.mp ht)).pos
    have hq := Nat.mul_pos hw (Nat.lcm_pos hp hd)
    have huq : w * pr t ∣ w * Nat.lcm (pr t) d := Nat.mul_dvd_mul_left w (Nat.dvd_lcm_left ..)
    have hqr : ((w * Nat.lcm (pr t) d:ℕ):ℝ) ≤ ((w * pr t:ℕ):ℝ) * R := by
      have he : w * Nat.lcm (pr t) d ≤ w * pr t * d := by
        rw [mul_assoc]
        exact Nat.mul_le_mul_left _ (Nat.le_of_dvd (Nat.mul_pos hp hd)
          (Nat.lcm_dvd (dvd_mul_right ..) (dvd_mul_left ..)))
      refine (Nat.cast_le.mpr he).trans ?_
      rw [Nat.cast_mul]
      exact mul_le_mul_of_nonneg_left hbd (Nat.cast_nonneg _)
    have e := hPay w (w * pr t) (w * Nat.lcm (pr t) d) (n/g) hw (dvd_mul_right ..) huq hq hqr
      (h.log_fine hw hwn hd hbd ht) (h.divs w hw hwn) J hJ V hv hlbl
    rw [show V = P.image f from rfl, sum_image hf] at e
    unfold charge
    rw [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul]
    have hoff := (mul_le_mul_of_nonneg_left (h.off_fine hw hwn hd hdn) (Nat.cast_nonneg P.card)).trans
      (mul_le_mul_of_nonneg_right hpv (by positivity : 0 ≤ R^5))
    rw [← pow_add] at hoff
    have hoff' := hoff.trans (pow_le_pow_right₀ h1 (by decide : 400+5 ≤ 776))
    have hsum := hoff'.trans (le_mul_of_one_le_left (by positivity : 0 ≤ R ^ 776) hJ)
    rw [show 777 = 776+1 by decide,pow_succ,← mul_assoc]
    linarith only [e,hsum,mul_le_mul_of_nonneg_left h.big (by positivity : 0 ≤ J * R ^ 776),
      show 0 ≤ J * R ^ 776 by positivity]
  have htcard : (s.powerset.card:ℝ) ≤ R ^ 1 := by
    rw [card_powerset,Nat.cast_pow,Nat.cast_ofNat,pow_one]
    exact h.count
  calc
    _ ≤ R ^ 2 * ∑ p ∈ P, ∑ t ∈ s.powerset, charge t p := by
      rw [mul_sum]
      refine sum_le_sum ?_
      intro p hp
      obtain ⟨⟨ha,_,hlo,hhi,_,hdg⟩,ep,eg⟩ := hP p hp
      have han := (Nat.le_self_pow (by decide : 3 ≠ 0) p.1).trans hhi
      rw [ep] at hdg ⊢
      have hbq : b ≤ n.sqrt :=
        Nat.le_sqrt'.mpr ((Nat.pow_le_pow_right hb (by decide : 2 ≤ 3)).trans hb')
      have hm' := chunk_control hE (h.win m ha hlo) ha hb hdg hbq hd hdle i
      rw [eg] at hm'
      refine mul_le_mul ?_ hm' (abs_nonneg _) (by positivity)
      rw [sq]
      exact mul_le_mul (h.divs _ ha han) (h.divs _ hb hbn) (tau_nn _) hr.le
    _ ≤ R ^ 2 * (R * (J * R ^ 777)) := by
      rw [sum_comm]
      have hcst := sum_le_card_nsmul s.powerset (fun t => ∑ p ∈ P, charge t p) _ hcost
      rw [nsmul_eq_mul] at hcst
      rw [pow_one] at htcard
      exact mul_le_mul_of_nonneg_left (hcst.trans
        (mul_le_mul_of_nonneg_right htcard (by positivity))) (sq_nonneg R)
    _ = J * R ^ 780 := by ring


theorem color_total {n m d : ℕ} {s : Finset ℕ} {R L : ℝ}
    (h : Sizes n s R L) (hSq : SquareBound R) (hd : 0 < d) (hbd : (d:ℝ) ≤ R)
    (P : Finset (ℕ × ℕ))
    (hP : ∀ p ∈ P, 0 < p.1 ∧ 0 < p.2 ∧ n < p.1^4 ∧ p.1^3 ≤ n ∧
      p.2^3 ≤ n ∧ p.1.gcd p.2 ∣ n) (i : ℕ × ℕ) :
    (∑ p ∈ P, τ p.1 * τ p.2 * chunk n m p.1 p.2 s d i) ≤ R ^ 1190 := by
  obtain ⟨E,hE,hPay⟩ := fine_grid h.big hSq
  let B := P.image Prod.snd
  let f := fun p : ℕ × ℕ => τ p.1 * τ p.2 * chunk n m p.1 p.2 s d i
  have hr := h.Rpos
  have hb (b) (e : b ∈ B) : 0 < b ∧ b^3 ≤ n := by
    obtain ⟨p,hp,rfl⟩ := mem_image.mp e
    exact ⟨(hP p hp).2.1,(hP p hp).2.2.2.2.1⟩
  have hbsub : B ⊆ Icc 1 n := by
    intro b he
    obtain ⟨hbp,hbn⟩ := hb b he
    exact mem_Icc.mpr ⟨hbp,(Nat.le_self_pow (by decide : 3 ≠ 0) b).trans hbn⟩
  have hbweight : ∑ b ∈ B, wt 0 b ≤ R := by
    refine (sum_le_sum_of_subset_of_nonneg hbsub (fun b _ _ => wt_nn 0 b)).trans ?_
    have hh := wt_bound_up h.logeq.ge 0
    rw [pow_zero,pow_one] at hh
    exact hh.trans h.small
  have per (b) (e : b ∈ B) :
      ∑ p ∈ P.filter (fun p => p.2=b), f p ≤ wt 0 b * R ^ 1181 := by
    obtain ⟨hbp,hbn⟩ := hb b e
    have hdc : (b.divisors.card:ℝ) ≤ R :=
      h.divs b hbp ((Nat.le_self_pow (by decide : 3 ≠ 0) b).trans hbn)
    have hmem (p : ℕ × ℕ) (_ : p ∈ P.filter (fun p => p.2 = b)) :
        p.1.gcd b ∈ b.divisors := Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right .., hbp.ne'⟩
    rw [← sum_fiberwise_of_maps_to (g:=fun p : ℕ × ℕ => p.1.gcd b) hmem f]
    refine (sum_le_card_nsmul _ _ (R ^ 400 / (b:ℝ) * R ^ 780) ?_).trans ?_
    · intro g hg
      refine band_block i h hE hPay hd hbd hbp hbn hg _ ?_
      intro p hp
      obtain ⟨hp',eg⟩ := mem_filter.mp hp
      obtain ⟨hp'',ep⟩ := mem_filter.mp hp'
      exact ⟨hP p hp'',ep,eg⟩
    · rw [nsmul_eq_mul]
      refine (mul_le_mul_of_nonneg_right hdc (by positivity : 0 ≤ R ^ 400 / (b:ℝ) * R ^ 780)).trans ?_
      unfold wt
      rw [pow_zero]
      exact le_of_eq (by ring)
  change ∑ p ∈ P, f p ≤ _
  rw [← sum_fiberwise_of_maps_to (t:=B) (g:=Prod.snd) (fun p e => mem_image_of_mem _ e) f]
  refine (sum_le_sum per).trans ?_
  rw [← sum_mul]
  refine (mul_le_mul_of_nonneg_right hbweight (by positivity : 0 ≤ R ^ 1181)).trans ?_
  rw [← pow_succ']
  exact pow_le_pow_right₀ h.Rone (by decide)


-- Adapted from Conjectures/TriangleLogSaving/Ts03.lean by gfhdhytghd under Apache-2.0.
-- The pair reversal also exchanges the two coordinates of the residue label.
def spreadPairs (n : ℕ) (L : ℝ) : Finset (ℕ × ℕ) :=
  (Icc 1 n ×ˢ Icc 1 n).filter fun ab =>
    n < ab.1^4 ∧ (ab.1:ℝ) * Real.exp (uexp L) < ab.2 ∧
      ab.2^3 ≤ n ∧ ab.1.gcd ab.2 ∣ n

def coloredBoth (n m a b : ℕ) (s : Finset ℕ) (d : ℕ) (i : ℕ × ℕ) : ℝ :=
  let g := Nat.gcd a b
  let dens := fun t r : ℕ => if (n/g).Coprime t ∧ r.Coprime d then rho (pr s*d*t) else 0
  let B := (arena n m a b s).filter fun x => hue d x = i
  |(∑ x ∈ B, F x.1) - B.card * dens (b/g) i.1| +
    |(∑ x ∈ B, F x.2) - B.card * dens (a/g) i.2|

def spreadError (n d : ℕ) : ℝ :=
  let L := 1 + Real.log n
  let m := ⌊(n:ℝ)/L^12⌋₊
  let s := (Icc 1 n).filter (fun r => Nat.Prime r ∧ (r:ℝ) ≤ L)
  ∑ p ∈ spreadPairs n L, τ p.1 * τ p.2 *
    ∑ i ∈ (arena n m p.1 p.2 s).image (hue d), coloredBoth n m p.1 p.2 s d i

lemma color_split (n m a b : ℕ) (s : Finset ℕ) (d : ℕ) (i : ℕ × ℕ) :
    coloredBoth n m a b s d i = chunk n m a b s d i + chunk n m b a s d i.swap := by
  have e : ((keep n m b a s).filter fun x => hue d x = i.swap) =
      ((keep n m a b s).filter fun x => hue d x = i).image Prod.swap := by
    ext x
    constructor
    · intro hx
      obtain ⟨hx, he⟩ := mem_filter.mp hx
      refine mem_image.mpr ⟨x.swap, mem_filter.mpr ⟨swap_keep hx, ?_⟩, Prod.swap_swap x⟩
      change (hue d x).swap = i
      rw [he, Prod.swap_swap]
    · intro hx
      obtain ⟨y, hy, rfl⟩ := mem_image.mp hx
      obtain ⟨hy, he⟩ := mem_filter.mp hy
      exact mem_filter.mpr ⟨swap_keep hy, congrArg Prod.swap he⟩
  have hi : Set.InjOn (@Prod.swap ℕ ℕ)
      ((keep n m a b s).filter fun x => hue d x = i) := Prod.swap_injective.injOn
  simp only [coloredBoth, chunk]
  rw [arena_keep, e, card_image_of_injOn hi, sum_image hi, Nat.gcd_comm b a]
  rfl

lemma color_both_total {n m d : ℕ} {s : Finset ℕ} {R L : ℝ}
    (h : Sizes n s R L) (hSq : SquareBound R) (hd : 0 < d) (hbd : (d:ℝ) ≤ R)
    (i : ℕ × ℕ) :
    (∑ p ∈ spreadPairs n L, τ p.1 * τ p.2 * coloredBoth n m p.1 p.2 s d i) ≤
      2 * R ^ 1190 := by
  let P := spreadPairs n L
  have hab (p : ℕ × ℕ) (hp : p ∈ P) : p.1 ≤ p.2 := by
    have hsep := (mem_filter.mp hp).2.2.1
    have hl : 0 ≤ L := zero_le_one.trans h.one
    have he : 1 ≤ Real.exp (uexp L) := Real.one_le_exp_iff.mpr (by unfold uexp; positivity)
    exact Nat.cast_le.mp ((le_mul_of_one_le_right (Nat.cast_nonneg p.1) he).trans hsep.le)
  have e := color_total (m := m) h hSq hd hbd P (by
    intro p hp
    obtain ⟨hu,ha,_,hb,hg⟩ := mem_filter.mp hp
    obtain ⟨hp₁,hp₂⟩ := mem_product.mp hu
    exact ⟨(mem_Icc.mp hp₁).1, (mem_Icc.mp hp₂).1, ha,
      (Nat.pow_le_pow_left (hab p hp) 3).trans hb, hb, hg⟩) i
  have e' := color_total (m := m) h hSq hd hbd (P.image Prod.swap) (by
    intro p hp
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hp
    obtain ⟨hu,ha,_,hb,hg⟩ := mem_filter.mp hq
    obtain ⟨hp₁,hp₂⟩ := mem_product.mp hu
    exact ⟨(mem_Icc.mp hp₂).1, (mem_Icc.mp hp₁).1,
      ha.trans_le (Nat.pow_le_pow_left (hab q hq) 4), hb,
      (Nat.pow_le_pow_left (hab q hq) 3).trans hb, (Nat.gcd_comm _ _).symm ▸ hg⟩) i.swap
  rw [sum_image Prod.swap_injective.injOn] at e'
  rw [two_mul]
  refine le_trans ?_ (add_le_add e e')
  rw [← sum_add_distrib]
  refine sum_le_sum fun p _ => ?_
  change τ p.1 * τ p.2 * coloredBoth n m p.1 p.2 s d i ≤
    _ + τ p.2 * τ p.1 * chunk n m p.2 p.1 s d i.swap
  rw [color_split, mul_add, mul_comm (τ p.2) (τ p.1)]

lemma spread_total {n m d : ℕ} {s : Finset ℕ} {R L : ℝ}
    (h : Sizes n s R L) (hSq : SquareBound R) (hd : 0 < d) (hbd : (d:ℝ) ≤ R) :
    (∑ p ∈ spreadPairs n L, τ p.1 * τ p.2 *
      ∑ i ∈ (arena n m p.1 p.2 s).image (hue d), coloredBoth n m p.1 p.2 s d i) ≤
      2 * R ^ 1192 := by
  have hr : 1 ≤ R := h.one.trans h.small
  calc
    _ ≤ ∑ p ∈ spreadPairs n L, τ p.1 * τ p.2 *
        ∑ i ∈ range d ×ˢ range d, coloredBoth n m p.1 p.2 s d i := by
      refine sum_le_sum fun p _ => mul_le_mul_of_nonneg_left
        (sum_le_sum_of_subset_of_nonneg ?_ ?_) (mul_nonneg (tau_nn _) (tau_nn _))
      · intro i hi
        obtain ⟨x, _, rfl⟩ := mem_image.mp hi
        exact mem_product.mpr ⟨mem_range.mpr (Nat.mod_lt _ hd), mem_range.mpr (Nat.mod_lt _ hd)⟩
      · intro i _ _
        exact add_nonneg (abs_nonneg _) (abs_nonneg _)
    _ ≤ ∑ _i ∈ range d ×ˢ range d, 2 * R ^ 1190 := by
      simp_rw [mul_sum]
      rw [sum_comm]
      exact sum_le_sum fun i _ => color_both_total h hSq hd hbd i
    _ ≤ R^2 * (2 * R ^ 1190) := by
      rw [sum_const, card_product, card_range, nsmul_eq_mul, Nat.cast_mul, ← sq]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hbd 2) (by positivity)
    _ = _ := by ring

theorem spread_eventual (A : ℝ) (hA : 0 < A) :
    ∀ᶠ n : ℕ in atTop, ∀ d ∈ Icc 1 n, (d : ℝ) ≤ (n : ℝ)^((1:ℝ)/1200) →
      spreadError n d ≤ 2*n/(1+Real.log n)^A := by
  filter_upwards [scales A hA] with n hh
  obtain ⟨R, h, hSq, hs⟩ := hh
  have hR : 1 ≤ R := h.one.trans h.small
  have hl : 0 < 1 + Real.log n := zero_lt_one.trans_le h.one
  have heq : (n : ℝ)^((1:ℝ)/1200) = R := by
    rw [← h.scale, ← Real.rpow_natCast_mul (zero_le_one.trans hR)]
    norm_num
  intro d hd hbd
  rw [heq] at hbd
  refine (spread_total (m := ⌊(n:ℝ)/(1 + Real.log n)^12⌋₊)
    h hSq (mem_Icc.mp hd).1 hbd).trans ?_
  rw [le_div_iff₀ (by positivity)]
  calc
    _ ≤ 2 * R ^ 1192 * R := mul_le_mul_of_nonneg_left hs (by positivity)
    _ = 2 * R ^ 1193 := by rw [mul_assoc, ← pow_succ]
    _ ≤ 2 * R ^ 1200 := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hR (by decide)) (by norm_num)
    _ = _ := by rw [h.scale]

end FinePair
end

open FinePair

theorem Conjectures.TriangleLogSaving.Tt03 : (open scoped Classical in
let F := fun p : ℕ => if Nat.Prime p then Real.log p else 0
let τ := fun a : ℕ => (a.divisors.card:ℝ)
∃ η : ℝ, 0 < η ∧ η < 1/4 ∧
∀ A : ℝ, 0 < A → ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 4 ≤ n → Even n →
 let L := 1 + Real.log n
 let m := ⌊(n:ℝ)/L^12⌋₊
 let U := Finset.Icc 1 n
 let W := ∏ r ∈ U.filter (fun r => Nat.Prime r ∧ (r:ℝ) ≤ L), r
 let P := (U ×ˢ U).filter fun ab =>
   n < ab.1^4 ∧ (ab.1:ℝ)*Real.exp (L^((3:ℝ)/50)) < ab.2 ∧ ab.2^3 ≤ n ∧
   Nat.gcd ab.1 ab.2 ∣ n
 let H := fun a b : ℕ => (U ×ˢ U).filter fun pq =>
   let p := pq.1
   let q := pq.2
   a*p + b*q = n ∧ m < a*p ∧ a*p + m < n ∧ p ≠ q ∧ n < p^2 ∧ n < q^2 ∧
    Nat.Coprime (p*q) W
 ∀ d ∈ U, (d:ℝ) ≤ (n:ℝ)^η →
 let D := fun a b : ℕ =>
   let g := Nat.gcd a b
   let R := fun t r : ℕ => if Nat.Coprime (n/g) t ∧ Nat.Coprime r d
    then ((W*d*t:ℕ):ℝ) / Nat.totient (W*d*t) else 0
   let label := fun x : ℕ × ℕ => (x.1 % d,x.2 % d)
   ∑ i ∈ (H a b).image label,
    let B := (H a b).filter fun x => label x = i
    |(∑ x ∈ B, F x.1) - B.card * R (b/g) i.1| + |(∑ x ∈ B, F x.2) - B.card * R (a/g) i.2|
 (∑ ab ∈ P,τ ab.1 * τ ab.2 * D ab.1 ab.2) ≤ C*n/L^A) := by
  intro _ _
  refine ⟨1/1200, by norm_num, by norm_num, ?_⟩
  intro A hA
  obtain ⟨N,hN⟩ := Filter.eventually_atTop.mp (spread_eventual A hA)
  let f := fun i d : ℕ => |spreadError i d * (1+Real.log i)^A / i|
  let M := ∑ i ∈ Finset.range N, ∑ d ∈ Finset.Icc 1 i, f i d
  have hm : 0 ≤ M := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  refine ⟨2+M, by positivity, ?_⟩
  intro n hn _ L m U W P H d hd hbd
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have hn0 : (0:ℝ) < n := by linarith
  have hl0 : 0 < 1 + Real.log n := by linarith [Real.log_nonneg hn']
  change spreadError n d ≤ (2+M)*n/(1+Real.log n)^A
  by_cases he : N ≤ n
  · exact (hN n he d hd hbd).trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by linarith) hn0.le) (by positivity))
  · rw [le_div_iff₀ (by positivity), ← div_le_iff₀ hn0]
    have hmn : f n d ≤ M := by
      refine (Finset.single_le_sum (f := f n) (fun _ _ => abs_nonneg _) hd).trans ?_
      exact Finset.single_le_sum (f := fun i => ∑ e ∈ Finset.Icc 1 i, f i e)
        (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
        (Finset.mem_range.mpr (by omega : n < N))
    exact (le_abs_self _).trans (hmn.trans (by linarith))
