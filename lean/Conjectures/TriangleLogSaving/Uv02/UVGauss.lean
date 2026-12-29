import Mathlib

/-!
Quadratic Gauss sums and the exact finite Fourier expansion for UV02.
The cyclic shift and autocorrelation argument adapts the odd-modulus proof
in QuadraticPeaksDec28.lean, lines 366–457. The signed linear coefficient,
half-period contribution and translated Fourier expansion are treated here.
-/

noncomputable section

open Finset
open scoped ComplexConjugate

namespace UVGauss

def e (t : ℝ) : ℂ := Complex.exp (2 * (Real.pi : ℂ) * Complex.I * t)

def F (M : ℕ) (δ γ : ℝ) : ℂ :=
  ∑ n ∈ Icc 1 M, e (δ * (n : ℝ)^2 + γ * n)

def G (q r : ℕ) (s : ℤ) : ℂ :=
  ∑ j ∈ range q, e (((r : ℝ) * (j : ℝ)^2 + s * j) / q)

def g (q : ℕ) (s : ℤ) : ℝ :=
  if q % 2 = 0 then
    if s % 2 = ((q / 2 : ℕ) : ℤ) % 2 then Real.sqrt 2 else 0
  else 1

lemma e_zero : e 0 = 1 := by simp [e]

lemma e_add (x y : ℝ) : e (x + y) = e x * e y := by
  simp only [e, Complex.ofReal_add, mul_add, Complex.exp_add]

lemma e_sub (x y : ℝ) : e (x - y) = e x * conj (e y) := by
  unfold e
  rw [← Complex.exp_conj, ← Complex.exp_add]
  congr 1
  simp only [Complex.ofReal_sub, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
  ring

lemma e_int (k : ℤ) : e (k : ℝ) = 1 := by
  unfold e
  rw [Complex.ofReal_intCast, mul_comm, Complex.exp_int_mul_two_pi_mul_I]

lemma norm_e (x : ℝ) : ‖e x‖ = 1 := by
  unfold e
  convert Complex.norm_exp_I_mul_ofReal (2 * Real.pi * x) using 3
  push_cast
  ring

private lemma e_div_ne_one (a q : ℕ) (hq : 0 < q) (ha : ¬ q ∣ a) :
    e ((a : ℝ) / q) ≠ 1 := by
  intro he
  obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp he
  have hc : 2 * (Real.pi : ℂ) * Complex.I ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
  have hh : (a : ℝ) / q = (k : ℝ) := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_intCast]
    exact mul_right_cancel₀ hc ((mul_comm _ _).trans hk)
  have hd : (q : ℤ) ∣ (a : ℤ) := by
    refine ⟨k, ?_⟩
    have h := (div_eq_iff (by positivity : (q : ℝ) ≠ 0)).mp hh
    rw [mul_comm] at h
    exact_mod_cast h
  exact ha (by exact_mod_cast hd)

/-- Orthogonality over a complete residue system, including composite moduli. -/
theorem orthogonal (q a : ℕ) (hq : 0 < q) :
    ∑ j ∈ range q, e (((a : ℝ) / q) * j) = if q ∣ a then (q : ℂ) else 0 := by
  have hq' : (q : ℝ) ≠ 0 := by positivity
  by_cases ha : q ∣ a
  · rw [ite_eq_left ha]
    obtain ⟨k, rfl⟩ := ha
    have h (j : ℕ) : e (((↑(q * k : ℕ) : ℝ) / q) * j) = 1 := by
      convert e_int ((k : ℤ) * j) using 2
      push_cast
      field_simp
    simp only [h]
    simp
  rw [ite_eq_right ha]
  let f (j : ℕ) := e (((a : ℝ) / q) * j)
  apply (mul_eq_zero.mp _).resolve_right (sub_ne_zero.mpr (e_div_ne_one a q hq ha))
  rw [sum_mul]
  calc
    _ = ∑ j ∈ range q, (f (j + 1) - f j) := by
      refine sum_congr rfl fun j _ => ?_
      simp only [f, Nat.cast_add, Nat.cast_one, mul_add, mul_one, e_add, mul_sub]
    _ = f q - f 0 := sum_range_sub f q
    _ = 0 := by
      simp only [f, div_mul_cancel₀ _ hq', Nat.cast_zero, mul_zero, e_zero]
      simpa [sub_eq_zero] using e_int (a : ℤ)

private def phase (q r : ℕ) (s : ℤ) (j : ℕ) : ℂ :=
  e (((r : ℝ) * (j : ℝ)^2 + s * j) / q)

private lemma phase_period (q r : ℕ) (s : ℤ) (hq : 0 < q) (j : ℕ) :
    phase q r s (j + q) = phase q r s j := by
  have hq' : (q : ℝ) ≠ 0 := by positivity
  let k : ℤ := 2 * (r : ℤ) * j + r * (q : ℤ) + s
  unfold phase
  rw [← mul_one (e (((r : ℝ) * (j : ℝ)^2 + s * j) / q)), ← e_int k, ← e_add]
  congr 1
  unfold k
  push_cast
  field_simp
  ring

private lemma phase_sum (q r : ℕ) (s : ℤ) (hq : 0 < q) (b : ℕ) :
    ∑ j ∈ range q, phase q r s (b + j) = G q r s := by
  let f := phase q r s
  have h := sum_range_add f b q
  rw [Nat.add_comm b q, sum_range_add] at h
  have h' : ∑ j ∈ range b, f (q + j) = ∑ j ∈ range b, f j := by
    refine sum_congr rfl fun j _ => ?_
    rw [add_comm q j]
    exact phase_period q r s hq j
  rw [h', add_comm] at h
  exact add_left_cancel h.symm

private lemma autocorrelation (q r : ℕ) (s : ℤ) (hq : 0 < q)
    (hr : r.Coprime q) (h : ℕ) :
    ∑ j ∈ range q, phase q r s (j + h) * conj (phase q r s j) =
      if q ∣ 2 * h then phase q r s h * (q : ℂ) else 0 := by
  have hd : q ∣ 2 * r * h ↔ q ∣ 2 * h := by
    rw [show 2 * r * h = r * (2 * h) by ring]
    exact ⟨hr.symm.dvd_of_dvd_mul_left, fun h' => dvd_mul_of_dvd_right h' _⟩
  calc
    _ = phase q r s h * ∑ j ∈ range q, e (((↑(2 * r * h : ℕ) : ℝ) / q) * j) := by
      rw [mul_sum]
      refine sum_congr rfl fun j _ => ?_
      unfold phase
      rw [← e_sub, ← e_add]
      congr 1
      push_cast
      ring
    _ = _ := by rw [orthogonal q _ hq, if_congr hd rfl rfl, mul_ite, mul_zero]

private lemma twice_dvd (q h : ℕ) (hh : h < q) :
    q ∣ 2 * h ↔ h = 0 ∨ (q % 2 = 0 ∧ h = q / 2) := by
  constructor
  · rintro ⟨k, hk⟩
    have hk' : k < 2 := by
      by_contra! h₂
      have := Nat.mul_le_mul_left q h₂
      omega
    rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl
    · rw [Nat.mul_zero] at hk
      omega
    · rw [Nat.mul_one] at hk
      omega
  · rintro (rfl | ⟨he, h⟩)
    · simp
    · exact ⟨1, by omega⟩

private lemma norm_sq_G_aux (q r : ℕ) (s : ℤ) (hq : 0 < q) (hr : r.Coprime q) :
    ((‖G q r s‖^2 : ℝ) : ℂ) = (q : ℂ) +
      if q % 2 = 0 then phase q r s (q / 2) * (q : ℂ) else 0 := by
  have hz : 0 ∈ range q := mem_range.mpr hq
  have hm : q / 2 ∈ range q := mem_range.mpr (by omega)
  rw [Complex.sq_norm, ← Complex.mul_conj]
  calc
    _ = ∑ j ∈ range q, ∑ h ∈ range q, phase q r s (j + h) * conj (phase q r s j) := by
      change G q r s * conj (∑ j ∈ range q, phase q r s j) = _
      rw [map_sum, mul_sum]
      exact sum_congr rfl fun j _ => by rw [← sum_mul, phase_sum q r s hq]
    _ = ∑ h ∈ range q, ((if h = 0 then (q : ℂ) else 0) +
          if h = q / 2 then (if q % 2 = 0 then phase q r s (q / 2) * (q : ℂ) else 0)
          else 0) := by
      rw [sum_comm]
      refine sum_congr rfl fun h hh => ?_
      rw [autocorrelation q r s hq hr, if_congr (twice_dvd q h (mem_range.mp hh)) rfl rfl]
      by_cases h0 : h = 0
      · subst h
        have hp : phase q r s 0 = 1 := by simp [phase, e_zero]
        by_cases he : q % 2 = 0
        · have hne : 0 ≠ q / 2 := by omega
          simp [hp, hne]
        · simp [hp, he]
      by_cases hm' : h = q / 2
      · subst h
        simp [h0]
      · simp [h0, hm']
    _ = _ := by simp [sum_add_distrib, hz, hm]

private lemma e_half (a : ℤ) :
    e ((a : ℝ) / 2) = if a % 2 = 0 then 1 else -1 := by
  by_cases h : a % 2 = 0
  · have ha : (a : ℝ) = 2 * (↑(a / 2) : ℝ) := by
      exact_mod_cast (show a = 2 * (a / 2) by omega)
    rw [ite_eq_left h, show (a : ℝ) / 2 = (↑(a / 2) : ℝ) by linarith, e_int]
  · have ha : (a : ℝ) = 2 * (↑(a / 2) : ℝ) + 1 := by
      exact_mod_cast (show a = 2 * (a / 2) + 1 by omega)
    rw [ite_eq_right h, show (a : ℝ) / 2 = (↑(a / 2) : ℝ) + 1 / 2 by linarith,
      e_add, e_int, one_mul]
    unfold e
    convert Complex.exp_pi_mul_I using 2
    push_cast
    ring

private lemma phase_half (q r : ℕ) (s : ℤ) (hq : 0 < q) (hr : r.Coprime q)
    (he : q % 2 = 0) :
    phase q r s (q / 2) = if s % 2 = ((q / 2 : ℕ) : ℤ) % 2 then 1 else -1 := by
  have hodd : r % 2 = 1 := by
    by_contra h
    have hd := Nat.dvd_gcd (show 2 ∣ r by omega) (show 2 ∣ q by omega)
    rw [hr.gcd_eq_one] at hd
    omega
  have hodd' : (r : ℤ) % 2 = 1 := by exact_mod_cast hodd
  let m : ℕ := q / 2
  have hq' : (q : ℝ) = 2 * (m : ℝ) := by
    exact_mod_cast (show q = 2 * m by unfold m; omega)
  have hm : 0 < (m : ℝ) := by
    exact_mod_cast (show 0 < m by unfold m; omega)
  have hp : phase q r s m = e ((↑((r : ℤ) * m + s) : ℝ) / 2) := by
    unfold phase
    congr 1
    push_cast
    rw [hq']
    field_simp
  have hd : ((r : ℤ) * m + s) % 2 = 0 ↔ s % 2 = (m : ℤ) % 2 := by
    rw [Int.add_emod, Int.mul_emod, hodd', one_mul]
    omega
  change phase q r s m = _
  rw [hp, e_half, if_congr hd rfl rfl]

lemma g_nonneg (q : ℕ) (s : ℤ) : 0 ≤ g q s := by
  unfold g
  split_ifs <;> positivity

lemma g_le_sqrt_two (q : ℕ) (s : ℤ) : g q s ≤ Real.sqrt 2 := by
  unfold g
  split_ifs
  · exact le_rfl
  · positivity
  · simp

/-- Exact absolute value. For even moduli the surviving residue class
depends on the parity of the half modulus. -/
theorem norm_G (q r : ℕ) (s : ℤ) (hq : 0 < q) (hr : r.Coprime q) :
    ‖G q r s‖ = Real.sqrt q * g q s := by
  have hg := g_nonneg q s
  have hsq : ‖G q r s‖ ^ 2 = (Real.sqrt q * g q s)^2 := by
    apply Complex.ofReal_injective
    rw [norm_sq_G_aux q r s hq hr, mul_pow, Real.sq_sqrt (by positivity), g]
    by_cases he : q % 2 = 0
    · rw [ite_eq_left he, ite_eq_left he, phase_half q r s hq hr he]
      by_cases hs : s % 2 = ((q / 2 : ℕ) : ℤ) % 2
      · rw [ite_eq_left hs, ite_eq_left hs, Real.sq_sqrt (by norm_num)]
        push_cast
        ring
      · rw [ite_eq_right hs, ite_eq_right hs]
        simp
    · simp [he]
  rw [← Real.sqrt_sq (norm_nonneg (G q r s)), hsq, Real.sqrt_sq (by positivity)]

/-- The Fourier sum may start at any signed representative. -/
theorem fourier (q r n : ℕ) (b : ℤ) (hq : 0 < q) :
    (∑ s ∈ range q, G q r (b + s) * e (-(((b : ℝ) + s) / q * n))) =
      (q : ℂ) * e (((r : ℝ) * (n : ℝ)^2) / q) := by
  let P (j : ℕ) := e (((r : ℝ) * (↑(n + j : ℕ) : ℝ)^2 + b * j) / q)
  calc
    _ = ∑ s ∈ range q, ∑ j ∈ range q, P j * e (((j : ℝ) / q) * s) := by
      refine sum_congr rfl fun s _ => ?_
      rw [← phase_sum q r (b + s) hq n, sum_mul]
      refine sum_congr rfl fun j _ => ?_
      unfold phase P
      rw [← e_add, ← e_add]
      congr 1
      push_cast
      ring
    _ = ∑ j ∈ range q, P j * (if q ∣ j then (q : ℂ) else 0) := by
      rw [sum_comm]
      exact sum_congr rfl fun j _ => by rw [← mul_sum, orthogonal q j hq]
    _ = _ := by
      rw [sum_eq_single_of_mem 0 (mem_range.mpr hq)]
      · simp [P, mul_comm]
      · intro j hj hj0
        have hd := Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero hj0) (mem_range.mp hj)
        simp [hd]

/-- Exact expansion with any integer as the first residue.
There is no coprimality condition on the quadratic numerator. -/
theorem F_expand_shift (M q r : ℕ) (b : ℤ) (α β : ℝ) (hq : 0 < q) :
    F M α β = (1 / (q : ℂ)) * ∑ s ∈ range q,
      G q r (b + s) * F M (α - (r : ℝ) / q) (β - ((b : ℝ) + s) / q) := by
  have hq' : (q : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  suffices he : (∑ s ∈ range q, G q r (b + s) *
      F M (α - (r : ℝ) / q) (β - ((b : ℝ) + s) / q)) = (q : ℂ) * F M α β by
    rw [he, ← mul_assoc, one_div, inv_mul_cancel₀ hq', one_mul]
  unfold F
  simp_rw [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun n _ => ?_
  let t := (α - (r : ℝ) / q) * (n : ℝ)^2 + β * n
  calc
    _ = (∑ s ∈ range q, G q r (b + s) * e (-(((b : ℝ) + s) / q * n))) * e t := by
      rw [sum_mul]
      refine sum_congr rfl fun s _ => ?_
      rw [mul_assoc, ← e_add]
      congr 2
      unfold t
      ring
    _ = _ := by
      rw [fourier q r n b hq, mul_assoc, ← e_add]
      congr 2
      unfold t
      ring

/-- Fourier expansion of the quadratic sum over the standard residues. -/
theorem F_expand (M q r : ℕ) (α β : ℝ) (hq : 0 < q) :
    F M α β = (1 / (q : ℂ)) * ∑ s ∈ range q,
      G q r s * F M (α - (r : ℝ) / q) (β - (s : ℝ) / q) := by
  simpa using F_expand_shift M q r 0 α β hq

/-- Isolate a chosen residue when the two frequencies are written
as the center plus their respective errors. -/
theorem F_expand_center (M q r : ℕ) (b : ℤ) (δ γ : ℝ) (hq : 0 < q) :
    F M ((r : ℝ) / q + δ) ((b : ℝ) / q + γ) =
      (1 / (q : ℂ)) * (G q r b * F M δ γ +
        ∑ s ∈ (range q).erase 0, G q r (b + s) * F M δ (γ - (s : ℝ) / q)) := by
  rw [F_expand_shift M q r b _ _ hq]
  have h (s : ℕ) : (b : ℝ) / q + γ - ((b : ℝ) + s) / q = γ - (s : ℝ) / q := by ring
  simp_rw [h, add_sub_cancel_left]
  rw [← sum_erase_add _ _ (mem_range.mpr hq)]
  simp [add_comm]

end UVGauss

end
