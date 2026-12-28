import Mathlib
import Conjectures.Collatz.DriftWeightedArcs
import Conjectures.Collatz.PeakLinearLoss
import Conjectures.Collatz.DriftWeightedBoundary.Flow
import Conjectures.Collatz.AffineEntryTable.LogRatioMain

section

open Finset

namespace ArcPowerSep

/-- reciprocal sum of separated positive points via floor injection -/
theorem recip_sum_sep {ι : Type*} (T : Finset ι) (t : ι → ℝ) {s M : ℝ} (hs : 0 < s)
    (hlow : ∀ i ∈ T, s ≤ t i) (hup : ∀ i ∈ T, t i ≤ M)
    (hsep : ∀ i ∈ T, ∀ j ∈ T, i ≠ j → s ≤ |t i - t j|) :
    (∑ i ∈ T, 1 / t i) ≤ (1 / s) * ∑ n ∈ Icc 1 ⌊M / s⌋₊, (1 / (n : ℝ)) := by
  classical
  set g : ι → ℕ := fun i => ⌊t i / s⌋₊ with hg
  have hg1 : ∀ i ∈ T, 1 ≤ g i := by
    intro i hi
    have : (1:ℝ) ≤ t i / s := by rw [le_div_iff₀ hs]; linarith [hlow i hi]
    exact Nat.le_floor (by simpa using this)
  have hgle : ∀ i ∈ T, (g i : ℝ) * s ≤ t i := by
    intro i hi
    have h0 : 0 ≤ t i / s := div_nonneg (by linarith [hlow i hi]) hs.le
    have := Nat.floor_le h0
    calc (g i : ℝ) * s ≤ (t i / s) * s := by gcongr
      _ = t i := by field_simp
  have hinj : Set.InjOn g T := by
    intro i hi j hj hij
    by_contra hne
    have h := hsep i hi j hj hne
    have hi0 : 0 ≤ t i / s := div_nonneg (by linarith [hlow i hi]) hs.le
    have hj0 : 0 ≤ t j / s := div_nonneg (by linarith [hlow j hj]) hs.le
    have a1 := Nat.floor_le hi0
    have a2 := Nat.lt_floor_add_one (t i / s)
    have b1 := Nat.floor_le hj0
    have b2 := Nat.lt_floor_add_one (t j / s)
    have hij' : (g i : ℝ) = g j := by exact_mod_cast hij
    have : |t i / s - t j / s| < 1 := by
      rw [abs_lt]; simp only [hg] at hij'; constructor <;> linarith
    have : |t i - t j| < s := by
      have e : t i / s - t j / s = (t i - t j) / s := by ring
      rw [e, abs_div, abs_of_pos hs, div_lt_one hs] at this; exact this
    linarith
  have himg : T.image g ⊆ Icc 1 ⌊M / s⌋₊ := by
    intro n hn
    rw [mem_image] at hn
    obtain ⟨i, hi, rfl⟩ := hn
    rw [mem_Icc]
    refine ⟨hg1 i hi, ?_⟩
    apply Nat.floor_le_floor
    exact div_le_div_of_nonneg_right (hup i hi) hs.le
  calc (∑ i ∈ T, 1 / t i) ≤ ∑ i ∈ T, (1 / s) * (1 / (g i : ℝ)) := by
        apply sum_le_sum
        intro i hi
        have hpos : (0:ℝ) < g i := by exact_mod_cast hg1 i hi
        rw [div_mul_div_comm, one_mul]
        apply one_div_le_one_div_of_le (by positivity)
        linarith [hgle i hi]
    _ = (1 / s) * ∑ n ∈ T.image g, (1 / (n : ℝ)) := by
        rw [← mul_sum, sum_image hinj]
    _ ≤ (1 / s) * ∑ n ∈ Icc 1 ⌊M / s⌋₊, (1 / (n : ℝ)) := by
        gcongr

theorem harmonic_le (N : ℕ) : (∑ n ∈ Icc 1 N, (1 / (n : ℝ))) ≤ 1 + Real.log N := by
  have h := harmonic_le_one_add_log N
  rw [harmonic_eq_sum_Icc] at h
  have : ((∑ i ∈ Icc 1 N, ((i:ℚ))⁻¹ : ℚ) : ℝ) = ∑ n ∈ Icc 1 N, (1 / (n : ℝ)) := by
    push_cast; simp [one_div]
  rw [← this]; exact h

/-- distance to an integer is at least the min of fract and 1 - fract -/
theorem near_int (t : ℝ) (p : ℤ) : min (Int.fract t) (1 - Int.fract t) ≤ |t - p| := by
  have h1 := Int.floor_le t
  have h2 := Int.lt_floor_add_one t
  rcases le_or_gt p ⌊t⌋ with hp | hp
  · have : (p:ℝ) ≤ ⌊t⌋ := by exact_mod_cast hp
    rw [abs_of_nonneg (by linarith)]
    exact le_trans (min_le_left _ _) (by rw [Int.fract]; linarith)
  · have : (⌊t⌋:ℝ) + 1 ≤ p := by exact_mod_cast hp
    rw [abs_of_neg (by linarith)]
    exact le_trans (min_le_right _ _) (by rw [Int.fract]; linarith)

/-- chord: 4 * min(fract, 1 - fract) ≤ ‖e(t) - 1‖ -/
theorem chord_lower (t : ℝ) :
    4 * min (Int.fract t) (1 - Int.fract t) ≤
      ‖Complex.exp (2 * Real.pi * Complex.I * (t : ℂ)) - 1‖ := by
  set a := Int.fract t with ha
  have ha0 : 0 ≤ a := Int.fract_nonneg t
  have ha1 : a < 1 := Int.fract_lt_one t
  have key : Complex.exp (2 * Real.pi * Complex.I * (t : ℂ)) =
      Complex.exp (Complex.I * ((2 * Real.pi * a : ℝ) : ℂ)) := by
    have : t = a + (⌊t⌋ : ℝ) := by rw [ha, Int.fract]; ring
    rw [this]
    have e : 2 * Real.pi * Complex.I * (((a + (⌊t⌋:ℝ)) : ℝ) : ℂ) =
        Complex.I * ((2 * Real.pi * a : ℝ) : ℂ) + (⌊t⌋ : ℤ) * (2 * Real.pi * Complex.I) := by
      push_cast; ring
    rw [e, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  rw [key, Complex.norm_exp_I_mul_ofReal_sub_one]
  have hs : 2 * Real.pi * a / 2 = Real.pi * a := by ring
  rw [hs, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_two]
  have hsin : 0 ≤ Real.sin (Real.pi * a) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by nlinarith [Real.pi_pos])
  rw [abs_of_nonneg hsin]
  rcases le_total a (1/2) with h | h
  · have := Real.mul_le_sin (x := Real.pi * a) (by positivity) (by nlinarith [Real.pi_pos])
    have e2 : 2 / Real.pi * (Real.pi * a) = 2 * a := by field_simp
    rw [e2] at this
    have := min_le_left a (1 - a)
    linarith
  · have e3 : Real.sin (Real.pi * a) = Real.sin (Real.pi * (1 - a)) := by
      rw [show Real.pi * (1 - a) = Real.pi - Real.pi * a by ring, Real.sin_pi_sub]
    have := Real.mul_le_sin (x := Real.pi * (1 - a)) (by nlinarith [Real.pi_pos])
      (by nlinarith [Real.pi_pos])
    have e2 : 2 / Real.pi * (Real.pi * (1 - a)) = 2 * (1 - a) := by field_simp
    rw [e2] at this
    have := min_le_right a (1 - a)
    linarith

theorem harmonic_floor_le {s : ℝ} (hs : 0 < s) (hs1 : s ≤ 1) :
    (∑ n ∈ Icc 1 ⌊1 / s⌋₊, (1 / (n : ℝ))) ≤ 1 + Real.log (1 / s) := by
  refine le_trans (harmonic_le _) ?_
  rcases Nat.eq_zero_or_pos ⌊1 / s⌋₊ with h0 | h0
  · rw [h0]; simp only [Nat.cast_zero, Real.log_zero, add_zero]
    have : 0 ≤ Real.log (1 / s) := Real.log_nonneg (by rw [le_div_iff₀ hs]; linarith)
    linarith
  · have : Real.log (⌊1 / s⌋₊ : ℝ) ≤ Real.log (1 / s) :=
      Real.log_le_log (by exact_mod_cast h0) (Nat.floor_le (by positivity))
    linarith

/-- reciprocal distance sum on a block of frequencies with separation s -/
theorem fract_sep (α : ℝ) {s : ℝ} (N : ℕ)
    (hJ : ∀ q : ℕ, 1 ≤ q → q < N → ∀ p : ℤ, s ≤ |(q : ℝ) * α - p|) {i j : ℕ}
    (hi : i < N) (hij : i ≠ j) (hj : j < N) :
    s ≤ |Int.fract ((i:ℝ) * α) - Int.fract ((j:ℝ) * α)| := by
  have key : ∀ i j : ℕ, j < i → i < N →
      s ≤ |Int.fract ((i:ℝ) * α) - Int.fract ((j:ℝ) * α)| := by
    intro i j hji hiN
    have h := hJ (i - j) (by omega) (by omega) (⌊(i:ℝ) * α⌋ - ⌊(j:ℝ) * α⌋)
    have e : ((i - j : ℕ) : ℝ) * α - ((⌊(i:ℝ) * α⌋ - ⌊(j:ℝ) * α⌋ : ℤ) : ℝ) =
        Int.fract ((i:ℝ) * α) - Int.fract ((j:ℝ) * α) := by
      rw [Nat.cast_sub hji.le, Int.fract, Int.fract]; push_cast; ring
    rwa [e] at h
  rcases lt_or_gt_of_ne hij with h | h
  · rw [abs_sub_comm]; exact key j i h hj
  · exact key i j h hi

theorem block_recip (α : ℝ) {s : ℝ} (hs : 0 < s) (hs1 : s ≤ 1) (a b N : ℕ) (ha : 1 ≤ a)
    (hb : b ≤ N)
    (hJ : ∀ q : ℕ, 1 ≤ q → q < N → ∀ p : ℤ, s ≤ |(q : ℝ) * α - p|) :
    (∑ h ∈ Ico a b, 1 / min (Int.fract ((h:ℝ) * α)) (1 - Int.fract ((h:ℝ) * α))) ≤
      2 * ((1 / s) * (1 + Real.log (1 / s))) := by
  have hx : ∀ h ∈ Ico a b, s ≤ Int.fract ((h:ℝ) * α) := by
    intro h hh
    rw [mem_Ico] at hh
    have := hJ h (by omega) (by omega) ⌊(h:ℝ) * α⌋
    rw [← Int.fract, abs_of_nonneg (Int.fract_nonneg _)] at this
    exact this
  have hy : ∀ h ∈ Ico a b, s ≤ 1 - Int.fract ((h:ℝ) * α) := by
    intro h hh
    rw [mem_Ico] at hh
    have := hJ h (by omega) (by omega) (⌊(h:ℝ) * α⌋ + 1)
    have e : (h:ℝ) * α - ((⌊(h:ℝ) * α⌋ + 1 : ℤ) : ℝ) = -(1 - Int.fract ((h:ℝ) * α)) := by
      rw [Int.fract]; push_cast; ring
    rw [e, abs_neg, abs_of_nonneg (by linarith [Int.fract_lt_one ((h:ℝ) * α)])] at this
    exact this
  have hsepx : ∀ i ∈ Ico a b, ∀ j ∈ Ico a b, i ≠ j →
      s ≤ |Int.fract ((i:ℝ) * α) - Int.fract ((j:ℝ) * α)| := by
    intro i hi j hj hij
    rw [mem_Ico] at hi hj
    exact fract_sep α N hJ (by omega) hij (by omega)
  have hsepy : ∀ i ∈ Ico a b, ∀ j ∈ Ico a b, i ≠ j →
      s ≤ |(1 - Int.fract ((i:ℝ) * α)) - (1 - Int.fract ((j:ℝ) * α))| := by
    intro i hi j hj hij
    rw [show (1 - Int.fract ((i:ℝ) * α)) - (1 - Int.fract ((j:ℝ) * α)) =
      -(Int.fract ((i:ℝ) * α) - Int.fract ((j:ℝ) * α)) by ring, abs_neg]
    exact hsepx i hi j hj hij
  have sx := recip_sum_sep (Ico a b) (fun h : ℕ => Int.fract ((h:ℝ) * α)) (M := 1) hs hx
    (fun h _ => (Int.fract_lt_one _).le) hsepx
  have sy := recip_sum_sep (Ico a b) (fun h : ℕ => 1 - Int.fract ((h:ℝ) * α)) (M := 1) hs hy
    (fun h _ => by linarith [Int.fract_nonneg ((h:ℝ) * α)]) hsepy
  have hf := harmonic_floor_le hs hs1
  have hpos : 0 ≤ 1 / s := by positivity
  calc (∑ h ∈ Ico a b, 1 / min (Int.fract ((h:ℝ) * α)) (1 - Int.fract ((h:ℝ) * α)))
      ≤ ∑ h ∈ Ico a b, (1 / Int.fract ((h:ℝ) * α) + 1 / (1 - Int.fract ((h:ℝ) * α))) := by
        apply sum_le_sum
        intro h hh
        have h1 := hx h hh
        have h2 := hy h hh
        rcases min_cases (Int.fract ((h:ℝ) * α)) (1 - Int.fract ((h:ℝ) * α)) with ⟨e, _⟩ | ⟨e, _⟩
        · rw [e]; have : 0 < 1 / (1 - Int.fract ((h:ℝ) * α)) := by
            apply div_pos one_pos; linarith
          linarith
        · rw [e]; have : 0 < 1 / Int.fract ((h:ℝ) * α) := by
            apply div_pos one_pos; linarith
          linarith
    _ = (∑ h ∈ Ico a b, 1 / Int.fract ((h:ℝ) * α)) +
          ∑ h ∈ Ico a b, 1 / (1 - Int.fract ((h:ℝ) * α)) := sum_add_distrib
    _ ≤ (1 / s) * ∑ n ∈ Icc 1 ⌊1 / s⌋₊, (1 / (n : ℝ)) +
          (1 / s) * ∑ n ∈ Icc 1 ⌊1 / s⌋₊, (1 / (n : ℝ)) := by
        exact add_le_add sx sy
    _ ≤ 2 * ((1 / s) * (1 + Real.log (1 / s))) := by
        have := mul_le_mul_of_nonneg_left hf hpos
        linarith

end ArcPowerSep
end

section

open Finset

namespace ArcPowerJha

theorem near_int (t : ℝ) (p : ℤ) : min (Int.fract t) (1 - Int.fract t) ≤ |t - p| := by
  have h1 := Int.floor_le t
  have h2 := Int.lt_floor_add_one t
  rcases le_or_gt p ⌊t⌋ with hp | hp
  · have : (p:ℝ) ≤ ⌊t⌋ := by exact_mod_cast hp
    rw [abs_of_nonneg (by linarith)]
    exact le_trans (min_le_left _ _) (by rw [Int.fract]; linarith)
  · have : (⌊t⌋:ℝ) + 1 ≤ p := by exact_mod_cast hp
    rw [abs_of_neg (by linarith)]
    exact le_trans (min_le_right _ _) (by rw [Int.fract]; linarith)

theorem jha_uniform {δ : ℝ} (hδ : 0 < δ) : ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧
    ∀ q : ℕ, 1 ≤ q → ∀ p : ℤ,
      c ≤ (q:ℝ) ^ (2 + δ) * |(q:ℝ) * (Real.log 3 / Real.log 2) - p| := by
  set α := Real.log 3 / Real.log 2 with hα
  obtain ⟨Q, hQ2, hQ⟩ := LogarithmExtension.LogRatio.Main.logRatio_eventual_lower_bound (3 + δ)
    (by linarith)
  -- large q
  have big : ∀ q : ℕ, Q ≤ q → ∀ p : ℤ, 1 ≤ (q:ℝ) ^ (2 + δ) * |(q:ℝ) * α - p| := by
    intro q hq p
    have hq0 : (0:ℝ) < q := by
      have : 0 < q := by omega
      exact_mod_cast this
    have h := hQ p q hq
    have e : |(q:ℝ) * α - p| = q * |α - p / q| := by
      rw [show (q:ℝ) * α - p = q * (α - p / q) by field_simp, abs_mul, abs_of_pos hq0]
    rw [e]
    have e2 : (q:ℝ) ^ (2 + δ) * (q * (q:ℝ) ^ (-(3 + δ))) = 1 := by
      rw [show (q:ℝ) * (q:ℝ) ^ (-(3 + δ)) = (q:ℝ) ^ (1 + -(3 + δ)) by
        rw [Real.rpow_add hq0, Real.rpow_one]]
      rw [← Real.rpow_add hq0, show 2 + δ + (1 + -(3 + δ)) = (0:ℝ) by ring, Real.rpow_zero]
    calc (1:ℝ) = (q:ℝ) ^ (2 + δ) * (q * (q:ℝ) ^ (-(3 + δ))) := e2.symm
      _ ≤ (q:ℝ) ^ (2 + δ) * (q * |α - p / q|) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact mul_le_mul_of_nonneg_left h hq0.le
  -- small q: positive distance to integers
  have pos : ∀ q : ℕ, 1 ≤ q → 0 < min (Int.fract ((q:ℝ) * α)) (1 - Int.fract ((q:ℝ) * α)) := by
    intro q hq
    apply lt_min
    · rcases (Int.fract_nonneg ((q:ℝ) * α)).lt_or_eq with h | h
      · exact h
      · exfalso
        have hk : (q:ℝ) * α = ⌊(q:ℝ) * α⌋ := by
          have := Int.floor_add_fract ((q:ℝ) * α); rw [← h] at this; linarith
        have hb := big (Q * q) (by nlinarith) (Q * ⌊(q:ℝ) * α⌋)
        have : ((Q * q : ℕ) : ℝ) * α - ((Q * ⌊(q:ℝ) * α⌋ : ℤ) : ℝ) = 0 := by
          have hf0 : (q:ℝ) * α - ⌊(q:ℝ) * α⌋ = 0 := by rw [← Int.fract]; exact h.symm
          push_cast; linear_combination (Q:ℝ) * hf0
        rw [this, abs_zero, mul_zero] at hb
        linarith
    · linarith [Int.fract_lt_one ((q:ℝ) * α)]
  obtain ⟨q0, hq0, hmin⟩ := (Finset.Icc 1 Q).exists_min_image
    (fun q : ℕ => min (Int.fract ((q:ℝ) * α)) (1 - Int.fract ((q:ℝ) * α)))
    ⟨1, by rw [mem_Icc]; omega⟩
  have hq01 : 1 ≤ q0 := (mem_Icc.1 hq0).1
  refine ⟨min 1 (min (Int.fract ((q0:ℝ) * α)) (1 - Int.fract ((q0:ℝ) * α))),
    lt_min one_pos (pos q0 hq01), min_le_left _ _, ?_⟩
  intro q hq p
  rcases le_or_gt Q q with hQq | hQq
  · exact le_trans (min_le_left _ _) (big q hQq p)
  · have hm := hmin q (by rw [mem_Icc]; omega)
    have hn := near_int ((q:ℝ) * α) p
    have hq1 : (1:ℝ) ≤ (q:ℝ) ^ (2 + δ) := by
      apply Real.one_le_rpow (by exact_mod_cast hq) (by linarith)
    have h0 : 0 ≤ |(q:ℝ) * α - p| := abs_nonneg _
    calc min 1 (min (Int.fract ((q0:ℝ) * α)) (1 - Int.fract ((q0:ℝ) * α)))
        ≤ |(q:ℝ) * α - p| := le_trans (min_le_right _ _) (le_trans hm hn)
      _ ≤ (q:ℝ) ^ (2 + δ) * |(q:ℝ) * α - p| := by nlinarith

end ArcPowerJha
end

section

open Finset

namespace ArcPowerMass

theorem peak_mass : ∃ r C B : ℝ, 1 < r ∧ r ^ 20 < 2 ^ 19 ∧ 0 < C ∧ 0 < B ∧
    ∀ (S : Finset ℕ) (f : ℕ → ℝ) (h : ℕ), (∀ x ∈ S, 0 < x ∧ 0 ≤ f x ∧ f x ≤ 1) →
      (∑ x ∈ S.filter (fun x => x ≤ 2 ^ h), f x) ≤ C * r ^ h + B * h *
        ∑ y ∈ S, max (0 : ℝ) (f y - ∑ x ∈ S.filter (fun x =>
          (if x % 2 = 0 then x / 2 else (3 * x + 1) / 2) = y), f x) := by
  have hP := Conjectures.Collatz.PeakLinearLoss
  exact hP.1

theorem pointwise {x h k0 K : ℕ} (hx : 0 < x) (hxK : x ≤ 2 ^ (k0 + K)) (hh : h ≤ 2 ^ k0) :
    min 1 ((h:ℝ) / x) ≤ 2 * ∑ k ∈ range (K + 1), (1/2 : ℝ) ^ k *
      (if x ≤ 2 ^ (k0 + k) then 1 else 0) := by
  classical
  have hex : ∃ j, x ≤ 2 ^ (k0 + j) := ⟨K, hxK⟩
  set j := Nat.find hex with hj
  have hjx : x ≤ 2 ^ (k0 + j) := Nat.find_spec hex
  have hjK : j ≤ K := Nat.find_min' hex hxK
  have hterm : (1/2 : ℝ) ^ j ≤ ∑ k ∈ range (K + 1), (1/2 : ℝ) ^ k *
      (if x ≤ 2 ^ (k0 + k) then 1 else 0) := by
    have := single_le_sum (f := fun k => (1/2 : ℝ) ^ k * (if x ≤ 2 ^ (k0 + k) then 1 else 0))
      (fun k _ => by positivity) (mem_range.2 (Nat.lt_succ_of_le hjK))
    simp only [if_pos hjx, mul_one] at this
    exact this
  rcases Nat.eq_zero_or_pos j with h0 | hpos
  · rw [h0, pow_zero] at hterm
    have := min_le_left (1:ℝ) ((h:ℝ) / x)
    linarith
  · have hlt : ¬ x ≤ 2 ^ (k0 + (j - 1)) := Nat.find_min hex (by omega)
    have hlt' : (2:ℝ) ^ (k0 + (j - 1)) < x := by
      push_neg at hlt; exact_mod_cast hlt
    have hx' : (0:ℝ) < x := by exact_mod_cast hx
    have hh' : (h:ℝ) ≤ 2 ^ k0 := by exact_mod_cast hh
    have e1 : (2:ℝ) ^ (k0 + (j - 1)) = 2 ^ k0 * 2 ^ (j - 1) := pow_add _ _ _
    have e2 : (1/2:ℝ) ^ j * 2 = 1 / 2 ^ (j - 1) := by
      obtain ⟨i, hi⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
      rw [hi, Nat.add_sub_cancel, pow_succ, one_div_pow]; field_simp
    have : (h:ℝ) / x ≤ 1 / 2 ^ (j - 1) := by
      rw [div_le_div_iff₀ hx' (by positivity)]
      rw [e1] at hlt'
      have : (h:ℝ) * 2 ^ (j - 1) ≤ 2 ^ k0 * 2 ^ (j - 1) :=
        mul_le_mul_of_nonneg_right hh' (by positivity)
      linarith
    have := min_le_right (1:ℝ) ((h:ℝ) / x)
    nlinarith

theorem succ_le_pow (k : ℕ) : ((k:ℝ) + 1) ≤ 2 * (3/2 : ℝ) ^ k := by
  induction k with
  | zero => norm_num
  | succ n ih =>
    rcases Nat.eq_zero_or_pos n with h0 | hp
    · subst h0; norm_num
    · have : (1:ℝ) ≤ n := by exact_mod_cast hp
      rw [pow_succ]; push_cast; nlinarith

theorem lin_geom (K k0 : ℕ) :
    (∑ k ∈ range (K + 1), (1/2 : ℝ) ^ k * ((k0 + k : ℕ) : ℝ)) ≤ 8 * ((k0:ℝ) + 1) := by
  have hq : (∑ k ∈ range (K + 1), (3/4 : ℝ) ^ k) ≤ 4 := by
    have := geom_sum_eq (x := (3/4:ℝ)) (by norm_num) (K + 1)
    rw [this]
    have : (0:ℝ) ≤ (3/4) ^ (K + 1) := by positivity
    rw [div_le_iff_of_neg (by norm_num)]; linarith
  calc (∑ k ∈ range (K + 1), (1/2 : ℝ) ^ k * ((k0 + k : ℕ) : ℝ))
      ≤ ∑ k ∈ range (K + 1), ((k0:ℝ) + 1) * (2 * (3/4 : ℝ) ^ k) := by
        apply sum_le_sum
        intro k _
        have h1 := succ_le_pow k
        have h2 : ((k0 + k : ℕ) : ℝ) ≤ ((k0:ℝ) + 1) * ((k:ℝ) + 1) := by
          push_cast; nlinarith [(Nat.cast_nonneg k : (0:ℝ) ≤ k), (Nat.cast_nonneg k0 : (0:ℝ) ≤ k0)]
        have h3 : (1/2 : ℝ) ^ k * (2 * (3/2:ℝ) ^ k) = 2 * (3/4 : ℝ) ^ k := by
          rw [show (3/4:ℝ) = (1/2) * (3/2) by norm_num, mul_pow]; ring
        have h4 : (0:ℝ) ≤ (1/2) ^ k := by positivity
        calc (1/2 : ℝ) ^ k * ((k0 + k : ℕ) : ℝ) ≤ (1/2 : ℝ) ^ k * (((k0:ℝ) + 1) * ((k:ℝ) + 1)) :=
              mul_le_mul_of_nonneg_left h2 h4
          _ ≤ (1/2 : ℝ) ^ k * (((k0:ℝ) + 1) * (2 * (3/2 : ℝ) ^ k)) := by
              apply mul_le_mul_of_nonneg_left _ h4
              apply mul_le_mul_of_nonneg_left h1 (by positivity)
          _ = ((k0:ℝ) + 1) * (2 * (3/4 : ℝ) ^ k) := by rw [← h3]; ring
    _ = ((k0:ℝ) + 1) * (2 * ∑ k ∈ range (K + 1), (3/4 : ℝ) ^ k) := by
        rw [mul_sum, mul_sum]
    _ ≤ 8 * ((k0:ℝ) + 1) := by nlinarith [(Nat.cast_nonneg k0 : (0:ℝ) ≤ k0)]

theorem geom_r (K k0 : ℕ) {r : ℝ} (hr0 : 0 < r) (hr : r < 2) :
    (∑ k ∈ range (K + 1), (1/2 : ℝ) ^ k * r ^ (k0 + k)) ≤ r ^ k0 * (2 / (2 - r)) := by
  have hq : (∑ k ∈ range (K + 1), (r/2 : ℝ) ^ k) ≤ 2 / (2 - r) := by
    have hne : r / 2 ≠ 1 := by intro h; linarith
    rw [geom_sum_eq hne]
    have : (0:ℝ) ≤ (r/2) ^ (K + 1) := by positivity
    have e : ((r/2) ^ (K + 1) - 1) / (r / 2 - 1) = 2 * (1 - (r/2) ^ (K + 1)) / (2 - r) := by
      have h1 : r / 2 - 1 ≠ 0 := by intro h; apply hne; linarith
      have h2 : (2:ℝ) - r ≠ 0 := by intro h; linarith
      rw [div_eq_div_iff h1 h2]; ring
    rw [e]
    apply div_le_div_of_nonneg_right _ (by linarith)
    linarith
  calc (∑ k ∈ range (K + 1), (1/2 : ℝ) ^ k * r ^ (k0 + k))
      = r ^ k0 * ∑ k ∈ range (K + 1), (r/2 : ℝ) ^ k := by
        rw [mul_sum]; apply sum_congr rfl; intro k _
        rw [pow_add, div_pow, div_pow]; ring
    _ ≤ r ^ k0 * (2 / (2 - r)) := mul_le_mul_of_nonneg_left hq (by positivity)

theorem mass_min {r C B : ℝ} (hr1 : 1 < r) (hr2 : r < 2) (hC : 0 < C) (hB : 0 < B)
    (hM : ∀ (S : Finset ℕ) (f : ℕ → ℝ) (h : ℕ), (∀ x ∈ S, 0 < x ∧ 0 ≤ f x ∧ f x ≤ 1) →
      (∑ x ∈ S.filter (fun x => x ≤ 2 ^ h), f x) ≤ C * r ^ h + B * h *
        ∑ y ∈ S, max (0 : ℝ) (f y - ∑ x ∈ S.filter (fun x =>
          (if x % 2 = 0 then x / 2 else (3 * x + 1) / 2) = y), f x))
    {S : Finset ℕ} {f : ℕ → ℝ} (hf : ∀ x ∈ S, 0 < x ∧ 0 ≤ f x ∧ f x ≤ 1) {h k0 : ℕ}
    (hh : h ≤ 2 ^ k0) :
    (∑ x ∈ S, f x * min 1 ((h:ℝ) / x)) ≤
      2 * (C * (r ^ k0 * (2 / (2 - r))) + B * (∑ y ∈ S, max (0 : ℝ) (f y - ∑ x ∈ S.filter
        (fun x => (if x % 2 = 0 then x / 2 else (3 * x + 1) / 2) = y), f x)) *
          (8 * ((k0:ℝ) + 1))) := by
  classical
  set Bd := ∑ y ∈ S, max (0 : ℝ) (f y - ∑ x ∈ S.filter
        (fun x => (if x % 2 = 0 then x / 2 else (3 * x + 1) / 2) = y), f x) with hBd
  have hBd0 : 0 ≤ Bd := sum_nonneg (fun y _ => le_max_left _ _)
  set K := S.sup id
  have hxK : ∀ x ∈ S, x ≤ 2 ^ (k0 + K) := by
    intro x hx
    have h1 : x ≤ K := Finset.le_sup (f := id) hx
    have h2 : K < 2 ^ K := Nat.lt_two_pow_self
    have h3 : 2 ^ K ≤ 2 ^ (k0 + K) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  calc (∑ x ∈ S, f x * min 1 ((h:ℝ) / x))
      ≤ ∑ x ∈ S, f x * (2 * ∑ k ∈ range (K + 1), (1/2 : ℝ) ^ k *
          (if x ≤ 2 ^ (k0 + k) then 1 else 0)) := by
        apply sum_le_sum; intro x hx
        exact mul_le_mul_of_nonneg_left (pointwise (hf x hx).1 (hxK x hx) hh) (hf x hx).2.1
    _ = 2 * ∑ k ∈ range (K + 1), (1/2 : ℝ) ^ k *
          ∑ x ∈ S.filter (fun x => x ≤ 2 ^ (k0 + k)), f x := by
        simp_rw [mul_sum, sum_filter]
        rw [sum_comm]
        apply sum_congr rfl; intro k _
        apply sum_congr rfl; intro x _
        split_ifs <;> ring
    _ ≤ 2 * ∑ k ∈ range (K + 1), (1/2 : ℝ) ^ k * (C * r ^ (k0 + k) + B * ((k0 + k : ℕ) : ℝ) * Bd) := by
        gcongr with k hk
        exact hM S f (k0 + k) hf
    _ = 2 * (C * ∑ k ∈ range (K + 1), (1/2 : ℝ) ^ k * r ^ (k0 + k) +
          B * Bd * ∑ k ∈ range (K + 1), (1/2 : ℝ) ^ k * ((k0 + k : ℕ) : ℝ)) := by
        congr 1
        rw [mul_sum, mul_sum, ← sum_add_distrib]
        apply sum_congr rfl; intro k _; ring
    _ ≤ 2 * (C * (r ^ k0 * (2 / (2 - r))) + B * Bd * (8 * ((k0:ℝ) + 1))) := by
        have g1 := geom_r K k0 (by linarith : 0 < r) hr2
        have g2 := lin_geom K k0
        have : 0 ≤ B * Bd := mul_nonneg hB.le hBd0
        gcongr

end ArcPowerMass
end

section

open Finset Filter

namespace ArcPowerSeries

theorem poly_le_exp {t : ℝ} (ht : 1 < t) : ∃ C : ℝ, 0 < C ∧ ∀ i : ℕ, ((i:ℝ) + 2) ^ 2 ≤ C * t ^ i := by
  have hlim := tendsto_pow_const_div_const_pow_of_one_lt 2 ht
  have hb : BddAbove (Set.range (fun n : ℕ => ((n:ℝ) ^ 2 / t ^ n))) := hlim.bddAbove_range
  obtain ⟨M, hM⟩ := hb
  refine ⟨8 * (M + 1) + 8, by
    have : 0 ≤ M := le_trans (by positivity) (hM ⟨0, rfl⟩); linarith, ?_⟩
  intro i
  have hti : 0 < t ^ i := by positivity
  have h1 : (i:ℝ) ^ 2 / t ^ i ≤ M := hM ⟨i, rfl⟩
  have h2 : (i:ℝ) ^ 2 ≤ M * t ^ i := by rwa [div_le_iff₀ hti] at h1
  have h3 : (1:ℝ) ≤ t ^ i := one_le_pow₀ ht.le
  have h4 : ((i:ℝ) + 2) ^ 2 ≤ 2 * (i:ℝ) ^ 2 + 8 := by nlinarith [sq_nonneg ((i:ℝ) - 2)]
  have hM0 : 0 ≤ M := le_trans (by positivity) (hM ⟨0, rfl⟩)
  nlinarith

theorem geom_le {Q : ℝ} (hQ : 2 ≤ Q) (n : ℕ) : (∑ i ∈ range n, Q ^ i) ≤ Q ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, pow_succ]
    have : (1:ℝ) ≤ Q ^ n := one_le_pow₀ (by linarith)
    nlinarith

theorem dyadic_sum (g : ℕ → ℝ) (n : ℕ) :
    (∑ h ∈ Icc 1 (2 ^ n - 1), g h) = ∑ i ∈ range n, ∑ h ∈ Ico (2 ^ i) (2 ^ (i + 1)), g h := by
  have e : Icc 1 (2 ^ n - 1) = Ico 1 (2 ^ n) := by
    ext h; simp only [mem_Icc, mem_Ico]
    have : 0 < 2 ^ n := by positivity
    omega
  rw [e]
  clear e
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ← ih]
    have h1 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    have h2 : 2 ^ n ≤ 2 ^ (n + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [sum_Ico_consecutive _ h1 h2]

end ArcPowerSeries
end

section

namespace ArcPowerBalance

theorem split_mass {A Bd η : ℝ} (hA : 0 ≤ A) (hBd : 0 ≤ Bd) (hη : η < 1/2) (hη0 : 0 < η)
    (hlt : A ≤ 1 + Bd) : A ≤ A ^ (1/2 + η) * (1 + Bd) ^ (1/2 - η) := by
  have e : A = A ^ (1/2 + η) * A ^ (1/2 - η) := by
    rcases hA.lt_or_eq with hp | h0
    · rw [← Real.rpow_add hp]; norm_num
    · rw [← h0, Real.zero_rpow (by linarith), zero_mul]
  calc A = A ^ (1/2 + η) * A ^ (1/2 - η) := e
    _ ≤ A ^ (1/2 + η) * (1 + Bd) ^ (1/2 - η) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact Real.rpow_le_rpow hA hlt (by linarith)

theorem ratio_form {A Bd p : ℝ} (hBd : 0 ≤ Bd) (hA : 0 ≤ A) :
    (1 + Bd) * (A / (1 + Bd)) ^ p = A ^ p * (1 + Bd) ^ (1 - p) := by
  have hb : 0 < 1 + Bd := by linarith
  rw [Real.div_rpow hA hb.le, Real.rpow_sub hb, Real.rpow_one]
  field_simp

/-- balancing the two cutoffs -/
theorem balance {K1 K2 K3 κ η : ℝ} (hK1 : 0 < K1) (hK2 : 0 < K2) (hK3 : 0 < K3) (hκ : 0 < κ)
    (hη0 : 0 < η) (hη : η < 1/2) (hθ : (1 + κ) / (2 + κ) ≤ 1/2 + η)
    {A Bd E : ℝ} (hA : 0 ≤ A) (hBd : 0 ≤ Bd) (hEA : E ≤ A)
    (hE : ∀ n : ℕ, E ≤ K1 * A / 2 ^ n + K2 * ((2:ℝ) ^ n) ^ (39/20 : ℝ) +
      K3 * (1 + Bd) * ((2:ℝ) ^ n) ^ (1 + κ)) :
    E ≤ (2 * K1 + K2 + K3 + 1) * (A ^ (39/59 : ℝ) + A ^ (1/2 + η) * (1 + Bd) ^ (1/2 - η)) := by
  have hK : 1 ≤ 2 * K1 + K2 + K3 + 1 := by linarith
  have hp1 : 0 ≤ A ^ (39/59 : ℝ) := by positivity
  have hp2 : 0 ≤ A ^ (1/2 + η) * (1 + Bd) ^ (1/2 - η) := by positivity
  rcases lt_or_ge A (1 + Bd) with hlt | hge
  · have := split_mass hA hBd hη hη0 hlt.le
    nlinarith
  set r := A / (1 + Bd) with hr
  have hb : 0 < 1 + Bd := by linarith
  have hr1 : 1 ≤ r := by rw [hr, le_div_iff₀ hb]; linarith
  have hA1 : 1 ≤ A := by linarith
  have hApos : 0 < A := by linarith
  set X1 := A ^ (20/59 : ℝ)
  set X2 := r ^ (1 / (2 + κ))
  have hX1 : 1 ≤ X1 := Real.one_le_rpow hA1 (by norm_num)
  have hX2 : 1 ≤ X2 := Real.one_le_rpow hr1 (by positivity)
  set X := min X1 X2 with hX
  have hX1' : 1 ≤ X := le_min hX1 hX2
  set n := Nat.log 2 ⌊X⌋₊
  have hfl : 1 ≤ ⌊X⌋₊ := Nat.le_floor (by simpa using hX1')
  have hΛX : ((2:ℝ) ^ n) ≤ X := by
    have h1 : 2 ^ n ≤ ⌊X⌋₊ := Nat.pow_log_le_self 2 (by omega)
    have h2 : ((2 ^ n : ℕ) : ℝ) ≤ ⌊X⌋₊ := by exact_mod_cast h1
    have h3 := Nat.floor_le (by linarith : 0 ≤ X)
    push_cast at h2; linarith
  have hXΛ : X < 2 * (2:ℝ) ^ n := by
    have h1 : ⌊X⌋₊ < 2 ^ (n + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
    have h2 : (⌊X⌋₊ : ℝ) + 1 ≤ ((2 ^ (n + 1) : ℕ) : ℝ) := by exact_mod_cast h1
    have h3 := Nat.lt_floor_add_one X
    push_cast at h2; rw [pow_succ] at h2; linarith
  set Λ := (2:ℝ) ^ n
  have hΛ0 : 0 < Λ := by positivity
  -- the three terms
  set p := 1/2 + η
  set M2 := (1 + Bd) * r ^ p
  have hM2 : M2 = A ^ (1/2 + η) * (1 + Bd) ^ (1/2 - η) := by
    have := ratio_form (p := p) hBd hA
    rw [← hr] at this
    show (1 + Bd) * r ^ p = _
    rw [this]; congr 2; simp only [p]; ring
  have hθ' : (1 + κ) / (2 + κ) = 1 - 1 / (2 + κ) := by field_simp; ring
  have hrθ : r ^ ((1 + κ) / (2 + κ)) ≤ r ^ p := Real.rpow_le_rpow_of_exponent_le hr1 hθ
  -- term 2
  have t2 : Λ ^ (39/20 : ℝ) ≤ A ^ (39/59 : ℝ) := by
    calc Λ ^ (39/20 : ℝ) ≤ X1 ^ (39/20 : ℝ) :=
          Real.rpow_le_rpow hΛ0.le (le_trans hΛX (min_le_left _ _)) (by norm_num)
      _ = A ^ (39/59 : ℝ) := by
          rw [← Real.rpow_mul hA]; norm_num
  -- term 3
  have t3 : (1 + Bd) * Λ ^ (1 + κ) ≤ M2 := by
    have : Λ ^ (1 + κ) ≤ r ^ ((1 + κ) / (2 + κ)) := by
      calc Λ ^ (1 + κ) ≤ X2 ^ (1 + κ) :=
            Real.rpow_le_rpow hΛ0.le (le_trans hΛX (min_le_right _ _)) (by linarith)
        _ = r ^ ((1 + κ) / (2 + κ)) := by
            rw [← Real.rpow_mul (by linarith)]; congr 1; field_simp
    calc (1 + Bd) * Λ ^ (1 + κ) ≤ (1 + Bd) * r ^ p :=
          mul_le_mul_of_nonneg_left (le_trans this hrθ) hb.le
      _ = M2 := rfl
  -- term 1
  have t1 : A / Λ ≤ 2 * (A ^ (39/59 : ℝ) + M2) := by
    have hAX : A / Λ ≤ 2 * (A / X) := by
      rw [div_le_iff₀ hΛ0]
      have hXp : 0 < X := by linarith
      rw [show 2 * (A / X) * Λ = A * (2 * Λ / X) by field_simp]
      have : 1 ≤ 2 * Λ / X := by rw [le_div_iff₀ hXp]; linarith
      nlinarith
    have hM2' : 0 ≤ M2 := by positivity
    have hX1A : A / X1 = A ^ (39/59 : ℝ) := by
      rw [show (39/59 : ℝ) = 1 - 20/59 by norm_num, Real.rpow_sub hApos, Real.rpow_one]
    have hX2A : A / X2 ≤ M2 := by
      have hAeq : A = (1 + Bd) * r := by rw [hr]; field_simp
      have hrpos : 0 < r := by linarith
      calc A / X2 = (1 + Bd) * (r / X2) := by rw [hAeq]; ring
        _ = (1 + Bd) * r ^ ((1 + κ) / (2 + κ)) := by
            rw [hθ', Real.rpow_sub hrpos, Real.rpow_one]
        _ ≤ M2 := mul_le_mul_of_nonneg_left hrθ hb.le
    have : A / X ≤ A ^ (39/59 : ℝ) + M2 := by
      rcases min_cases X1 X2 with ⟨h, _⟩ | ⟨h, _⟩
      · rw [hX, h, hX1A]; linarith
      · rw [hX, h]; linarith
    linarith
  have hEn := hE n
  have e1 : K1 * A / Λ = K1 * (A / Λ) := by ring
  rw [e1] at hEn
  rw [← hM2]
  have := mul_le_mul_of_nonneg_left t1 hK1.le
  have := mul_le_mul_of_nonneg_left t2 hK2.le
  have : K3 * (1 + Bd) * Λ ^ (1 + κ) ≤ K3 * M2 := by
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left t3 hK3.le
  have hM2' : 0 ≤ M2 := by positivity
  nlinarith

end ArcPowerBalance
end

section

open Finset

namespace ArcPowerMode

noncomputable def e (t : ℝ) : ℂ := Complex.exp (((2 * Real.pi * t : ℝ) : ℂ) * Complex.I)

noncomputable def Lg (x : ℕ) : ℝ := Real.log (x : ℝ) / Real.log 2

theorem T_eq (x : ℕ) : DWB.T x = if x % 2 = 0 then x / 2 else (3 * x + 1) / 2 := rfl

theorem boundary_eq (S : Finset ℕ) (f : ℕ → ℝ) : DWB.boundary S f =
    ∑ y ∈ S, max (0 : ℝ) (f y - ∑ x ∈ S.filter (fun x => DWB.T x = y), f x) := rfl

theorem e_norm (t : ℝ) : ‖e t‖ = 1 := by
  unfold e; exact Complex.norm_exp_ofReal_mul_I _

theorem e_add (s t : ℝ) : e (s + t) = e s * e t := by
  unfold e; rw [← Complex.exp_add]; congr 1; push_cast; ring

theorem e_int (n : ℤ) : e n = 1 := by
  unfold e
  have : (((2 * Real.pi * (n:ℝ) : ℝ) : ℂ) * Complex.I) = n * (2 * Real.pi * Complex.I) := by
    push_cast; ring
  rw [this, Complex.exp_int_mul_two_pi_mul_I]

theorem e_nat (n : ℕ) : e n = 1 := by
  have := e_int n; simpa using this

theorem e_sub_one_le (t : ℝ) : ‖e t - 1‖ ≤ 2 * Real.pi * |t| := by
  unfold e
  have h := Real.norm_exp_I_mul_ofReal_sub_one_le (x := 2 * Real.pi * t)
  rw [mul_comm] at h
  refine le_trans h ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : (0:ℝ) < 2 * Real.pi)]

theorem e_sub_one_le_two (t : ℝ) : ‖e t - 1‖ ≤ 2 := by
  calc ‖e t - 1‖ ≤ ‖e t‖ + ‖(1:ℂ)‖ := norm_sub_le _ _
    _ = 2 := by rw [e_norm, norm_one]; norm_num

theorem Lg_half {x : ℕ} (hx : 0 < x) (he : x % 2 = 0) : Lg (x / 2) = Lg x - 1 := by
  unfold Lg
  have hd : (2:ℕ) ∣ x := Nat.dvd_of_mod_eq_zero he
  rw [Nat.cast_div hd (by norm_num)]
  have hx' : (0:ℝ) < x := by exact_mod_cast hx
  have hl2 : Real.log 2 ≠ 0 := by positivity
  push_cast
  rw [Real.log_div hx'.ne' (by norm_num)]
  field_simp

theorem Lg_step {x : ℕ} (hx : 0 < x) (ho : x % 2 = 1) :
    Lg ((3 * x + 1) / 2) = Lg x + Real.log 3 / Real.log 2 - 1 +
      Real.log (1 + 1 / (3 * (x:ℝ))) / Real.log 2 := by
  unfold Lg
  have hd : (2:ℕ) ∣ 3 * x + 1 := by omega
  rw [Nat.cast_div hd (by norm_num)]
  have hx' : (0:ℝ) < x := by exact_mod_cast hx
  have hl2 : Real.log 2 ≠ 0 := by positivity
  push_cast
  have e1 : (3 * (x:ℝ) + 1) = 3 * x * (1 + 1 / (3 * x)) := by field_simp
  rw [Real.log_div (by positivity) (by norm_num), e1, Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by norm_num) hx'.ne']
  field_simp
  ring

theorem eps_le {x : ℕ} (hx : 0 < x) :
    0 ≤ Real.log (1 + 1 / (3 * (x:ℝ))) / Real.log 2 ∧
    Real.log (1 + 1 / (3 * (x:ℝ))) / Real.log 2 ≤ 1 / (2 * x) := by
  have hx' : (0:ℝ) < x := by exact_mod_cast hx
  have hl : (1/2 : ℝ) < Real.log 2 := by
    have := Real.log_two_gt_d9; linarith
  have hy : 0 < 1 / (3 * (x:ℝ)) := by positivity
  have h1 : Real.log (1 + 1 / (3 * (x:ℝ))) ≤ 1 / (3 * x) := by
    have := Real.log_le_sub_one_of_pos (x := 1 + 1 / (3 * (x:ℝ))) (by linarith)
    linarith
  have h0 : 0 ≤ Real.log (1 + 1 / (3 * (x:ℝ))) := Real.log_nonneg (by linarith)
  constructor
  · positivity
  · rw [div_le_iff₀ (by linarith)]
    have : 1 / (3 * (x:ℝ)) ≤ 1 / (2 * x) * (2/3) := by
      field_simp; ring_nf; rfl
    have h3 : 1 / (2 * (x:ℝ)) * (2/3) ≤ 1 / (2 * x) * Real.log 2 := by
      have := Real.log_two_gt_d9
      apply mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    linarith

/-- one-step flow bound for a single mode -/
theorem mode_bound {S : Finset ℕ} {f : ℕ → ℝ} (hf : ∀ x ∈ S, 0 < x ∧ 0 ≤ f x ∧ f x ≤ 1)
    (h : ℕ) :
    ‖e ((h:ℝ) * (Real.log 3 / Real.log 2)) - 1‖ *
      ‖∑ x ∈ S.filter (fun x => x % 2 = 1), (f x : ℂ) * e ((h:ℝ) * Lg x)‖ ≤
    2 * DWB.boundary S f + 4 * ∑ x ∈ S, f x * min 1 ((h:ℝ) / x) := by
  classical
  set α := Real.log 3 / Real.log 2
  set g : ℕ → ℂ := fun x => e ((h:ℝ) * Lg x) with hg
  set O := S.filter (fun x => x % 2 = 1)
  set ε : ℕ → ℝ := fun x => Real.log (1 + 1 / (3 * (x:ℝ))) / Real.log 2
  have hbe := DWB.boundary_error hf g (fun x => by rw [hg]; exact le_of_eq (e_norm _))
  -- the flow sum equals the odd sum
  have hsplit : (∑ x ∈ S, (f x : ℂ) * (g (DWB.T x) - g x)) =
      ∑ x ∈ O, (f x : ℂ) * (g x * (e ((h:ℝ) * α) * e ((h:ℝ) * ε x) - 1)) := by
    rw [← sum_filter_add_sum_filter_not S (fun x => x % 2 = 1)]
    have hev : (∑ x ∈ S.filter (fun x => ¬ x % 2 = 1), (f x : ℂ) * (g (DWB.T x) - g x)) = 0 := by
      apply sum_eq_zero
      intro x hx
      rw [mem_filter] at hx
      have he : x % 2 = 0 := by omega
      have hx0 := (hf x hx.1).1
      rw [T_eq, if_pos he]
      simp only [hg]
      have : e (-(h:ℝ)) = 1 := by have := e_int (-(h:ℤ)); simpa using this
      have e2 : (h:ℝ) * (Lg x - 1) = (h:ℝ) * Lg x + (-(h:ℝ)) := by ring
      rw [Lg_half hx0 he, e2, e_add, this, mul_one, sub_self, mul_zero]
    rw [hev, add_zero]
    apply sum_congr rfl
    intro x hx
    rw [mem_filter] at hx
    have hx0 := (hf x hx.1).1
    have ho := hx.2
    rw [T_eq, if_neg (by omega)]
    simp only [hg]
    rw [Lg_step hx0 ho]
    congr 1
    have : (h:ℝ) * (Lg x + Real.log 3 / Real.log 2 - 1 +
        Real.log (1 + 1 / (3 * (x:ℝ))) / Real.log 2) =
        (h:ℝ) * Lg x + ((h:ℝ) * α + ((h:ℝ) * ε x + (-(h:ℝ)))) := by
      simp only [α, ε]; ring
    rw [this, e_add, e_add, e_add]
    have h1 : e (-(h:ℝ)) = 1 := by have := e_int (-(h:ℤ)); simpa using this
    rw [h1]; ring
  have hident : (e ((h:ℝ) * α) - 1) * (∑ x ∈ O, (f x : ℂ) * g x) =
      (∑ x ∈ S, (f x : ℂ) * (g (DWB.T x) - g x)) -
        ∑ x ∈ O, (f x : ℂ) * (g x * e ((h:ℝ) * α) * (e ((h:ℝ) * ε x) - 1)) := by
    rw [hsplit, mul_sum, ← sum_sub_distrib]
    apply sum_congr rfl
    intro x _; ring
  have herr : ‖∑ x ∈ O, (f x : ℂ) * (g x * e ((h:ℝ) * α) * (e ((h:ℝ) * ε x) - 1))‖ ≤
      ∑ x ∈ S, f x * (4 * min 1 ((h:ℝ) / x)) := by
    refine le_trans (norm_sum_le _ _) ?_
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (filter_subset (fun x => x % 2 = 1) S) ?_)
    · apply sum_le_sum
      intro x hx
      have hxS := (mem_filter.1 hx).1
      obtain ⟨hx0, hf0, _⟩ := hf x hxS
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hf0,
        e_norm, e_norm, one_mul, one_mul]
      apply mul_le_mul_of_nonneg_left _ hf0
      obtain ⟨he0, he1⟩ := eps_le hx0
      have hx' : (0:ℝ) < x := by exact_mod_cast hx0
      have a1 := e_sub_one_le ((h:ℝ) * ε x)
      have a2 := e_sub_one_le_two ((h:ℝ) * ε x)
      have hh0 : (0:ℝ) ≤ h := Nat.cast_nonneg h
      rw [abs_of_nonneg (mul_nonneg hh0 he0)] at a1
      rcases min_cases (1:ℝ) ((h:ℝ) / x) with ⟨hm, _⟩ | ⟨hm, hlt⟩
      · rw [hm]; linarith
      · rw [hm]
        have : (h:ℝ) * ε x ≤ (h:ℝ) / x / 2 := by
          calc (h:ℝ) * ε x ≤ (h:ℝ) * (1 / (2 * x)) := mul_le_mul_of_nonneg_left he1 hh0
            _ = (h:ℝ) / x / 2 := by field_simp
        have hpi := Real.pi_lt_four
        have : 2 * Real.pi * ((h:ℝ) * ε x) ≤ 2 * Real.pi * ((h:ℝ) / x / 2) :=
          mul_le_mul_of_nonneg_left this (by positivity)
        have hq : 0 ≤ (h:ℝ) / x := by positivity
        nlinarith
    · intro x hx _
      obtain ⟨hx0, hf0, _⟩ := hf x hx
      apply mul_nonneg hf0
      have : 0 ≤ (h:ℝ) / x := by positivity
      positivity
  have hfin : ‖e ((h:ℝ) * α) - 1‖ * ‖∑ x ∈ O, (f x : ℂ) * g x‖ ≤
      2 * DWB.boundary S f + ∑ x ∈ S, f x * (4 * min 1 ((h:ℝ) / x)) := by
    rw [← norm_mul, hident]
    refine le_trans (norm_sub_le _ _) ?_
    linarith
  have hr : (∑ x ∈ S, f x * (4 * min 1 ((h:ℝ) / x))) = 4 * ∑ x ∈ S, f x * min 1 ((h:ℝ) / x) := by
    rw [mul_sum]; apply sum_congr rfl; intro x _; ring
  rw [hr] at hfin
  exact hfin

end ArcPowerMode
end


open Finset

namespace ArcBandSum

noncomputable def e (t : ℝ) : ℂ := Complex.exp (((2 * Real.pi * t : ℝ) : ℂ) * Complex.I)
noncomputable def Lg (x : ℕ) : ℝ := Real.log (x : ℝ) / Real.log 2

theorem mode_bound {S : Finset ℕ} {f : ℕ → ℝ} (hf : ∀ x ∈ S, 0 < x ∧ 0 ≤ f x ∧ f x ≤ 1)
    (h : ℕ) :
    ‖e ((h:ℝ) * (Real.log 3 / Real.log 2)) - 1‖ *
      ‖∑ x ∈ S.filter (fun x => x % 2 = 1), (f x : ℂ) * e ((h:ℝ) * Lg x)‖ ≤
    2 * DWB.boundary S f + 4 * ∑ x ∈ S, f x * min 1 ((h:ℝ) / x) :=
  ArcPowerMode.mode_bound hf h

theorem chord_lower (t : ℝ) :
    4 * min (Int.fract t) (1 - Int.fract t) ≤
      ‖Complex.exp (2 * Real.pi * Complex.I * (t : ℂ)) - 1‖ :=
  ArcPowerSep.chord_lower t

theorem block_recip (α : ℝ) {s : ℝ} (hs : 0 < s) (hs1 : s ≤ 1) (a b N : ℕ) (ha : 1 ≤ a)
    (hb : b ≤ N)
    (hJ : ∀ q : ℕ, 1 ≤ q → q < N → ∀ p : ℤ, s ≤ |(q : ℝ) * α - p|) :
    (∑ h ∈ Ico a b, 1 / min (Int.fract ((h:ℝ) * α)) (1 - Int.fract ((h:ℝ) * α))) ≤
      2 * ((1 / s) * (1 + Real.log (1 / s))) :=
  ArcPowerSep.block_recip α hs hs1 a b N ha hb hJ

theorem near_int (t : ℝ) (p : ℤ) : min (Int.fract t) (1 - Int.fract t) ≤ |t - p| :=
  ArcPowerSep.near_int t p

theorem jha_uniform {δ : ℝ} (hδ : 0 < δ) : ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧
    ∀ q : ℕ, 1 ≤ q → ∀ p : ℤ,
      c ≤ (q:ℝ) ^ (2 + δ) * |(q:ℝ) * (Real.log 3 / Real.log 2) - p| :=
  ArcPowerJha.jha_uniform hδ

theorem peak_mass : ∃ r C B : ℝ, 1 < r ∧ r ^ 20 < 2 ^ 19 ∧ 0 < C ∧ 0 < B ∧
    ∀ (S : Finset ℕ) (f : ℕ → ℝ) (h : ℕ), (∀ x ∈ S, 0 < x ∧ 0 ≤ f x ∧ f x ≤ 1) →
      (∑ x ∈ S.filter (fun x => x ≤ 2 ^ h), f x) ≤ C * r ^ h + B * h *
        ∑ y ∈ S, max (0 : ℝ) (f y - ∑ x ∈ S.filter (fun x =>
          (if x % 2 = 0 then x / 2 else (3 * x + 1) / 2) = y), f x) :=
  ArcPowerMass.peak_mass

theorem mass_min {r C B : ℝ} (hr1 : 1 < r) (hr2 : r < 2) (hC : 0 < C) (hB : 0 < B)
    (hM : ∀ (S : Finset ℕ) (f : ℕ → ℝ) (h : ℕ), (∀ x ∈ S, 0 < x ∧ 0 ≤ f x ∧ f x ≤ 1) →
      (∑ x ∈ S.filter (fun x => x ≤ 2 ^ h), f x) ≤ C * r ^ h + B * h *
        ∑ y ∈ S, max (0 : ℝ) (f y - ∑ x ∈ S.filter (fun x =>
          (if x % 2 = 0 then x / 2 else (3 * x + 1) / 2) = y), f x))
    {S : Finset ℕ} {f : ℕ → ℝ} (hf : ∀ x ∈ S, 0 < x ∧ 0 ≤ f x ∧ f x ≤ 1) {h k0 : ℕ}
    (hh : h ≤ 2 ^ k0) :
    (∑ x ∈ S, f x * min 1 ((h:ℝ) / x)) ≤
      2 * (C * (r ^ k0 * (2 / (2 - r))) + B * (∑ y ∈ S, max (0 : ℝ) (f y - ∑ x ∈ S.filter
        (fun x => (if x % 2 = 0 then x / 2 else (3 * x + 1) / 2) = y), f x)) *
          (8 * ((k0:ℝ) + 1))) :=
  ArcPowerMass.mass_min hr1 hr2 hC hB hM hf hh

theorem poly_le_exp {t : ℝ} (ht : 1 < t) : ∃ C : ℝ, 0 < C ∧ ∀ i : ℕ, ((i:ℝ) + 2) ^ 2 ≤ C * t ^ i :=
  ArcPowerSeries.poly_le_exp ht

theorem geom_le {Q : ℝ} (hQ : 2 ≤ Q) (n : ℕ) : (∑ i ∈ range n, Q ^ i) ≤ Q ^ n :=
  ArcPowerSeries.geom_le hQ n

theorem dyadic_sum (g : ℕ → ℝ) (n : ℕ) :
    (∑ h ∈ Icc 1 (2 ^ n - 1), g h) = ∑ i ∈ range n, ∑ h ∈ Ico (2 ^ i : ℕ) (2 ^ (i + 1)), g h :=
  ArcPowerSeries.dyadic_sum g n

theorem e_eq (t : ℝ) : e t = Complex.exp (2 * Real.pi * Complex.I * (t : ℂ)) := by
  unfold e; congr 1; push_cast; ring

theorem pow_rpow_swap (a : ℝ) (n : ℕ) : ((2:ℝ) ^ a) ^ n = ((2:ℝ) ^ n) ^ a := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), ← Real.rpow_natCast (2:ℝ) n,
    ← Real.rpow_mul (by norm_num), mul_comm]

/-- one dyadic band of frequencies -/
theorem band_bound {α c δ M : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) (hδ : 0 < δ) (hM : 0 ≤ M)
    (hJ : ∀ q : ℕ, 1 ≤ q → ∀ p : ℤ, c ≤ (q:ℝ) ^ (2 + δ) * |(q:ℝ) * α - p|)
    (i : ℕ) (P : ℕ → ℝ) (hP0 : ∀ h, 0 ≤ P h)
    (hP : ∀ h ∈ Ico (2 ^ i : ℕ) (2 ^ (i + 1)),
      4 * min (Int.fract ((h:ℝ) * α)) (1 - Int.fract ((h:ℝ) * α)) * P h ≤ M) :
    (∑ h ∈ Ico (2 ^ i : ℕ) (2 ^ (i + 1)), (1 / (h:ℝ)) * P h) ≤
      M * ((i:ℝ) + 2) * ((2:ℝ) ^ (1 + δ)) ^ i * ((2:ℝ) ^ (2 + δ) * (3 + δ + Real.log (1 / c)) / (2 * c)) := by
  set N : ℕ := 2 ^ (i + 1) with hN
  have hN1 : (1:ℝ) ≤ N := by rw [hN]; push_cast; exact one_le_pow₀ (by norm_num)
  have hN0 : (0:ℝ) < N := by linarith
  set s : ℝ := c / (N:ℝ) ^ (2 + δ) with hs
  have hNp : (1:ℝ) ≤ (N:ℝ) ^ (2 + δ) := Real.one_le_rpow hN1 (by linarith)
  have hs0 : 0 < s := by positivity
  have hs1 : s ≤ 1 := by rw [hs, div_le_one (by linarith)]; linarith
  have hJs : ∀ q : ℕ, 1 ≤ q → q < N → ∀ p : ℤ, s ≤ |(q : ℝ) * α - p| := by
    intro q hq hqN p
    have h1 := hJ q hq p
    have hq0 : (0:ℝ) < q := by exact_mod_cast hq
    have hqN' : (q:ℝ) ^ (2 + δ) ≤ (N:ℝ) ^ (2 + δ) :=
      Real.rpow_le_rpow hq0.le (by exact_mod_cast hqN.le) (by linarith)
    rw [hs, div_le_iff₀ (by linarith)]
    calc c ≤ (q:ℝ) ^ (2 + δ) * |(q:ℝ) * α - p| := h1
      _ ≤ (N:ℝ) ^ (2 + δ) * |(q:ℝ) * α - p| := by gcongr
      _ = |(q:ℝ) * α - p| * (N:ℝ) ^ (2 + δ) := by ring
  have hrec := block_recip α hs0 hs1 (2 ^ i) (2 ^ (i + 1)) N Nat.one_le_two_pow le_rfl hJs
  -- positivity of the distances
  have hd : ∀ h ∈ Ico (2 ^ i : ℕ) (2 ^ (i + 1)),
      0 < min (Int.fract ((h:ℝ) * α)) (1 - Int.fract ((h:ℝ) * α)) := by
    intro h hh
    rw [mem_Ico] at hh
    have h1 : 1 ≤ h := le_trans Nat.one_le_two_pow hh.1
    apply lt_min
    · have := hJs h h1 hh.2 ⌊(h:ℝ) * α⌋
      rw [← Int.fract, abs_of_nonneg (Int.fract_nonneg _)] at this
      linarith
    · have := hJs h h1 hh.2 (⌊(h:ℝ) * α⌋ + 1)
      have e : (h:ℝ) * α - ((⌊(h:ℝ) * α⌋ + 1 : ℤ) : ℝ) = -(1 - Int.fract ((h:ℝ) * α)) := by
        rw [Int.fract]; push_cast; ring
      rw [e, abs_neg, abs_of_nonneg (by linarith [Int.fract_lt_one ((h:ℝ) * α)])] at this
      linarith
  have hpi : (0:ℝ) < 2 ^ i := by positivity
  have step1 : (∑ h ∈ Ico (2 ^ i : ℕ) (2 ^ (i + 1)), (1 / (h:ℝ)) * P h) ≤
      ∑ h ∈ Ico (2 ^ i : ℕ) (2 ^ (i + 1)), (M / (4 * 2 ^ i)) *
        (1 / min (Int.fract ((h:ℝ) * α)) (1 - Int.fract ((h:ℝ) * α))) := by
    apply sum_le_sum
    intro h hh
    have hdh := hd h hh
    have hP1 := hP h hh
    rw [mem_Ico] at hh
    have hh1 : (2:ℝ) ^ i ≤ h := by exact_mod_cast hh.1
    have hh0 : (0:ℝ) < h := by linarith
    set d := min (Int.fract ((h:ℝ) * α)) (1 - Int.fract ((h:ℝ) * α))
    have hPd : P h ≤ M / (4 * d) := by
      rw [le_div_iff₀ (by positivity)]; linarith
    calc (1 / (h:ℝ)) * P h ≤ (1 / 2 ^ i) * (M / (4 * d)) := by
          apply mul_le_mul (one_div_le_one_div_of_le hpi hh1) hPd (hP0 h) (by positivity)
      _ = (M / (4 * 2 ^ i)) * (1 / d) := by field_simp
  rw [← mul_sum] at step1
  -- size of 1/s and its log
  have hsinv : 1 / s = (2:ℝ) ^ (2 + δ) * ((2:ℝ) ^ (2 + δ)) ^ i / c := by
    rw [hs, one_div_div, hN, pow_rpow_swap]
    push_cast
    rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
      ← Real.rpow_mul (by norm_num), ← Real.rpow_add (by norm_num)]
    push_cast
    ring_nf
  have hlog : 1 + Real.log (1 / s) ≤ (3 + δ + Real.log (1 / c)) * ((i:ℝ) + 2) := by
    have hl2 : Real.log 2 < 1 := by
      have := Real.log_two_lt_d9; linarith
    have hl20 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hlc : 0 ≤ Real.log (1 / c) := Real.log_nonneg (by rw [le_div_iff₀ hc]; linarith)
    have e : Real.log (1 / s) = (2 + δ) * ((i:ℝ) + 1) * Real.log 2 + Real.log (1 / c) := by
      rw [hs, one_div_div, Real.log_div (by positivity) hc.ne', hN]
      push_cast
      rw [Real.log_rpow (by positivity), Real.log_pow, one_div, Real.log_inv]
      push_cast; ring
    rw [e]
    have hi : (0:ℝ) ≤ i := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hl2.le (show (0:ℝ) ≤ (2 + δ) * ((i:ℝ) + 1) by positivity),
      mul_nonneg hlc hi]
  have hpow : ((2:ℝ) ^ (2 + δ)) ^ i / 2 ^ i = ((2:ℝ) ^ (1 + δ)) ^ i := by
    rw [div_eq_iff (by positivity), ← mul_pow]
    congr 1
    rw [show (2:ℝ) + δ = (1 + δ) + 1 by ring, Real.rpow_add (by norm_num), Real.rpow_one]
  have hlog0 : 0 ≤ 1 + Real.log (1 / s) := by
    have : 0 ≤ Real.log (1 / s) := Real.log_nonneg (by rw [le_div_iff₀ hs0]; linarith)
    linarith
  calc (∑ h ∈ Ico (2 ^ i : ℕ) (2 ^ (i + 1)), (1 / (h:ℝ)) * P h)
      ≤ (M / (4 * 2 ^ i)) * (2 * ((1 / s) * (1 + Real.log (1 / s)))) :=
        le_trans step1 (mul_le_mul_of_nonneg_left hrec (by positivity))
    _ ≤ (M / (4 * 2 ^ i)) * (2 * ((1 / s) * ((3 + δ + Real.log (1 / c)) * ((i:ℝ) + 2)))) := by
        gcongr
    _ = M * ((i:ℝ) + 2) * (((2:ℝ) ^ (2 + δ)) ^ i / 2 ^ i) *
          ((2:ℝ) ^ (2 + δ) * (3 + δ + Real.log (1 / c)) / (2 * c)) := by
        rw [hsinv]; field_simp; ring
    _ = _ := by rw [hpow]

/-- all frequencies up to 2^n - 1 -/
theorem freq_sum : ∃ r : ℝ, 1 < r ∧ r ^ 20 < 2 ^ 19 ∧ ∀ κ : ℝ, 0 < κ → r * (2:ℝ) ^ κ ≤ (2:ℝ) ^ (19/20 : ℝ) →
    ∃ K : ℝ, 0 < K ∧ ∀ (S : Finset ℕ) (f : ℕ → ℝ), (∀ x ∈ S, 0 < x ∧ 0 ≤ f x ∧ f x ≤ 1) → ∀ n : ℕ,
      (∑ h ∈ Icc 1 (2 ^ n - 1 : ℕ), (1 / (h:ℝ)) *
          ‖∑ x ∈ S.filter (fun x => x % 2 = 1), (f x : ℂ) * e ((h:ℝ) * Lg x)‖) ≤
        K * (((2:ℝ) ^ n) ^ (39/20 : ℝ) + (1 + DWB.boundary S f) * ((2:ℝ) ^ n) ^ (1 + κ)) := by
  obtain ⟨r, C, B0, hr1, hr20, hC, hB0, hM⟩ := peak_mass
  have hr2 : r < 2 := by
    by_contra hcon
    have h2r : (2:ℝ) ≤ r := le_of_not_gt hcon
    have : (2:ℝ) ^ 20 ≤ r ^ 20 := pow_le_pow_left₀ (by norm_num) h2r 20
    norm_num at this hr20
    linarith
  refine ⟨r, hr1, hr20, ?_⟩
  intro κ hκ hrκ
  set δ := κ / 2 with hδ
  have hδ0 : 0 < δ := by positivity
  obtain ⟨c, hc, hc1, hJ⟩ := jha_uniform hδ0
  set t := (2:ℝ) ^ (κ / 2) with ht
  have ht1 : 1 < t := Real.one_lt_rpow (by norm_num) (by positivity)
  obtain ⟨Cp, hCp, hpoly⟩ := poly_le_exp ht1
  set Kb := (2:ℝ) ^ (2 + δ) * (3 + δ + Real.log (1 / c)) / (2 * c) with hKb
  have hlc : 0 ≤ Real.log (1 / c) := Real.log_nonneg (by rw [le_div_iff₀ hc]; linarith)
  have hKb0 : 0 < Kb := by rw [hKb]; positivity
  have h2r : 0 < 2 - r := by linarith
  set K5 := 16 * C * r / (2 - r) + 2 + 64 * B0 with hK5
  have hK50 : 0 < K5 := by rw [hK5]; have : 0 ≤ 16 * C * r / (2 - r) := by positivity
                           linarith
  refine ⟨K5 * Kb * Cp, by positivity, ?_⟩
  intro S f hf n
  set B := DWB.boundary S f with hBd
  have hB0' : 0 ≤ B := DWB.boundary_nonneg S f
  have hBeq : (∑ y ∈ S, max (0 : ℝ) (f y - ∑ x ∈ S.filter
        (fun x => (if x % 2 = 0 then x / 2 else (3 * x + 1) / 2) = y), f x)) = B := rfl
  set α := Real.log 3 / Real.log 2 with hα
  set P : ℕ → ℝ := fun h => ‖∑ x ∈ S.filter (fun x => x % 2 = 1), (f x : ℂ) * e ((h:ℝ) * Lg x)‖ with hPd
  set Q := (2:ℝ) ^ (1 + δ) with hQ
  set Q1 := r * (2:ℝ) ^ (1 + κ) with hQ1
  set Q2 := (2:ℝ) ^ (1 + κ) with hQ2
  have htQ : t * Q = Q2 := by
    rw [ht, hQ, hQ2, ← Real.rpow_add (by norm_num), hδ]; ring_nf
  have hQ2ge : 2 ≤ Q2 := by
    rw [hQ2]
    calc (2:ℝ) = 2 ^ (1:ℝ) := by norm_num
      _ ≤ 2 ^ (1 + κ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have hQ1ge : 2 ≤ Q1 := by
    rw [hQ1]; nlinarith
  have hQ2e : Q2 = 2 * (2:ℝ) ^ κ := by rw [hQ2, Real.rpow_add (by norm_num), Real.rpow_one]
  have h3920 : (2:ℝ) ^ (39/20 : ℝ) = 2 * (2:ℝ) ^ (19/20 : ℝ) := by
    rw [show (39/20 : ℝ) = 1 + 19/20 by norm_num, Real.rpow_add (by norm_num), Real.rpow_one]
  have hQ1le : Q1 ≤ (2:ℝ) ^ (39/20 : ℝ) := by
    rw [hQ1, hQ2e, h3920]
    nlinarith
  -- per band
  have band : ∀ i : ℕ, (∑ h ∈ Ico (2 ^ i : ℕ) (2 ^ (i + 1)), (1 / (h:ℝ)) * P h) ≤
      K5 * Kb * Cp * (Q1 ^ i + (1 + B) * Q2 ^ i) := by
    intro i
    set Mi := 2 * B + 4 * (2 * (C * (r ^ (i + 1) * (2 / (2 - r))) + B0 * B * (8 * (((i + 1 : ℕ) : ℝ) + 1))))
      with hMi
    have hMi0 : 0 ≤ Mi := by rw [hMi]; positivity
    have hP : ∀ h ∈ Ico (2 ^ i : ℕ) (2 ^ (i + 1)),
        4 * min (Int.fract ((h:ℝ) * α)) (1 - Int.fract ((h:ℝ) * α)) * P h ≤ Mi := by
      intro h hh
      rw [mem_Ico] at hh
      have hc1 := chord_lower ((h:ℝ) * α)
      rw [← e_eq] at hc1
      have hm := mode_bound hf h
      have hmass := mass_min hr1 hr2 hC hB0 hM hf (h := h) (k0 := i + 1) hh.2.le
      rw [hBeq] at hmass
      have hPn : 0 ≤ P h := norm_nonneg _
      calc 4 * min (Int.fract ((h:ℝ) * α)) (1 - Int.fract ((h:ℝ) * α)) * P h
          ≤ ‖e ((h:ℝ) * α) - 1‖ * P h := mul_le_mul_of_nonneg_right hc1 hPn
        _ ≤ 2 * B + 4 * ∑ x ∈ S, f x * min 1 ((h:ℝ) / x) := hm
        _ ≤ Mi := by rw [hMi]; linarith
    have hb := band_bound hc hc1 hδ0 hMi0 hJ i P (fun h => norm_nonneg _) hP
    refine le_trans hb ?_
    have hi0 : (0:ℝ) ≤ i := by positivity
    have hri : 0 ≤ r ^ i := by positivity
    have hQi : 0 ≤ Q ^ i := by positivity
    have hMbound : Mi ≤ K5 * (((i:ℝ) + 2) * (r ^ i + (1 + B))) := by
      rw [hMi, hK5]
      push_cast
      have e1 : r ^ (i + 1) = r * r ^ i := by rw [pow_succ]; ring
      rw [e1]
      have hfr : 16 * C * r / (2 - r) * r ^ i = 8 * (C * (r * r ^ i * (2 / (2 - r)))) := by
        field_simp; ring
      have a1 : 0 ≤ 16 * C * r / (2 - r) := by positivity
      have a2 : 0 ≤ 16 * C * r / (2 - r) * r ^ i := by positivity
      nlinarith [mul_nonneg a1 (mul_nonneg (by linarith : (0:ℝ) ≤ (i:ℝ) + 1) hri),
        mul_nonneg a1 (mul_nonneg (by linarith : (0:ℝ) ≤ (i:ℝ) + 2) (by linarith : (0:ℝ) ≤ 1 + B)),
        mul_nonneg hB0.le (mul_nonneg (by linarith : (0:ℝ) ≤ (i:ℝ) + 2) hri),
        mul_nonneg hB0.le (by linarith : (0:ℝ) ≤ (i:ℝ) + 2),
        mul_nonneg (by linarith : (0:ℝ) ≤ (i:ℝ) + 1) hri, mul_nonneg hi0 hB0',
        mul_nonneg (mul_nonneg hB0.le hi0) hB0', mul_nonneg hB0.le hB0']
    have hpi := hpoly i
    calc Mi * ((i:ℝ) + 2) * Q ^ i * Kb
        ≤ K5 * (((i:ℝ) + 2) * (r ^ i + (1 + B))) * ((i:ℝ) + 2) * Q ^ i * Kb := by gcongr
      _ = K5 * Kb * (((i:ℝ) + 2) ^ 2 * ((r ^ i + (1 + B)) * Q ^ i)) := by ring
      _ ≤ K5 * Kb * ((Cp * t ^ i) * ((r ^ i + (1 + B)) * Q ^ i)) := by gcongr
      _ = K5 * Kb * Cp * ((r * (t * Q)) ^ i + (1 + B) * (t * Q) ^ i) := by
          simp only [mul_pow]; ring
      _ = K5 * Kb * Cp * (Q1 ^ i + (1 + B) * Q2 ^ i) := by
          rw [htQ, hQ1, hQ2]
  rw [dyadic_sum]
  have hK0 : 0 ≤ K5 * Kb * Cp := by positivity
  calc (∑ i ∈ range n, ∑ h ∈ Ico (2 ^ i : ℕ) (2 ^ (i + 1)), (1 / (h:ℝ)) * P h)
      ≤ ∑ i ∈ range n, K5 * Kb * Cp * (Q1 ^ i + (1 + B) * Q2 ^ i) := sum_le_sum (fun i _ => band i)
    _ = K5 * Kb * Cp * ((∑ i ∈ range n, Q1 ^ i) + (1 + B) * ∑ i ∈ range n, Q2 ^ i) := by
        rw [← mul_sum, sum_add_distrib, ← mul_sum]
    _ ≤ K5 * Kb * Cp * (Q1 ^ n + (1 + B) * Q2 ^ n) := by
        gcongr
        · exact geom_le hQ1ge n
        · exact geom_le hQ2ge n
    _ ≤ K5 * Kb * Cp * (((2:ℝ) ^ n) ^ (39/20 : ℝ) + (1 + B) * ((2:ℝ) ^ n) ^ (1 + κ)) := by
        rw [← pow_rpow_swap, ← pow_rpow_swap, hQ2]
        gcongr

theorem e_norm (t : ℝ) : ‖e t‖ = 1 := by
  unfold e; exact Complex.norm_exp_ofReal_mul_I _

theorem wave_shift (S : Finset ℕ) (f : ℕ → ℝ) (h : ℕ) (a : ℝ) :
    ‖∑ x ∈ S.filter (fun x => x % 2 = 1), ((f x : ℝ) : ℂ) * DWA.wave h (Lg x - a)‖ =
      ‖∑ x ∈ S.filter (fun x => x % 2 = 1), (f x : ℂ) * e ((h:ℝ) * Lg x)‖ := by
  have hw : ∀ x, DWA.wave h (Lg x - a) = e ((h:ℝ) * Lg x) * e (-((h:ℝ) * a)) := by
    intro x
    show Complex.exp (2 * Real.pi * Complex.I * (h : ℂ) * ((Lg x - a : ℝ) : ℂ)) = _
    unfold e
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  simp_rw [hw]
  rw [show (∑ x ∈ S.filter (fun x => x % 2 = 1), ((f x : ℝ) : ℂ) *
      (e ((h:ℝ) * Lg x) * e (-((h:ℝ) * a)))) =
      (∑ x ∈ S.filter (fun x => x % 2 = 1), (f x : ℂ) * e ((h:ℝ) * Lg x)) * e (-((h:ℝ) * a)) by
    rw [sum_mul]; apply sum_congr rfl; intro x _; ring]
  rw [norm_mul, e_norm, mul_one]

theorem balance {K1 K2 K3 κ η : ℝ} (hK1 : 0 < K1) (hK2 : 0 < K2) (hK3 : 0 < K3) (hκ : 0 < κ)
    (hη0 : 0 < η) (hη : η < 1/2) (hθ : (1 + κ) / (2 + κ) ≤ 1/2 + η)
    {A Bd E : ℝ} (hA : 0 ≤ A) (hBd : 0 ≤ Bd) (hEA : E ≤ A)
    (hE : ∀ n : ℕ, E ≤ K1 * A / 2 ^ n + K2 * ((2:ℝ) ^ n) ^ (39/20 : ℝ) +
      K3 * (1 + Bd) * ((2:ℝ) ^ n) ^ (1 + κ)) :
    E ≤ (2 * K1 + K2 + K3 + 1) * (A ^ (39/59 : ℝ) + A ^ (1/2 + η) * (1 + Bd) ^ (1/2 - η)) :=
  ArcPowerBalance.balance hK1 hK2 hK3 hκ hη0 hη hθ hA hBd hEA hE

/-- the arc discrepancy is at most the odd mass -/
theorem trivial_bound (O : Finset ℕ) (f : ℕ → ℝ) (hf : ∀ x ∈ O, 0 ≤ f x) (p : ℕ → Prop) [DecidablePred p]
    {u : ℝ} (hu : 0 ≤ u) (hu1 : u ≤ 1) :
    |(∑ x ∈ O.filter p, f x) - u * ∑ x ∈ O, f x| ≤ ∑ x ∈ O, f x := by
  have h1 : (∑ x ∈ O.filter p, f x) ≤ ∑ x ∈ O, f x :=
    sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun x hx _ => hf x hx)
  have h2 : 0 ≤ ∑ x ∈ O.filter p, f x := sum_nonneg (fun x hx => hf x (mem_filter.1 hx).1)
  have h3 : 0 ≤ ∑ x ∈ O, f x := sum_nonneg hf
  rw [abs_le]; constructor <;> nlinarith

end ArcBandSum

open ArcBandSum in
theorem Conjectures.Collatz.DriftArcPower : (by
  classical
  exact (let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2; let L : ℕ → ℝ := fun x => Real.log (x : ℝ) / Real.log 2; ∀ η : ℝ, 0 < η → η < 1/2 → ∃ C : ℝ, 0 < C ∧ ∀ (S : Finset ℕ) (f : ℕ → ℝ), (∀ x ∈ S, 0 < x ∧ 0 ≤ f x ∧ f x ≤ 1) → (let B : ℝ := ∑ y ∈ S, max (0 : ℝ) (f y - ∑ x ∈ S.filter (fun x => T x = y), f x); let O : Finset ℕ := S.filter (fun x => x % 2 = 1); let A : ℝ := ∑ x ∈ O, f x; ∀ a u : ℝ, 0 ≤ u → u ≤ 1 → |(∑ x ∈ O.filter (fun x => Int.fract (L x - a) < u), f x) - u * A| ≤
        C * (Real.rpow A (39/59) + Real.rpow A (1/2 + η) * Real.rpow (1+B) (1/2 - η))))) := by
  intro T L η hη0 hη
  obtain ⟨r, hr1, hr20, hfs⟩ := freq_sum
  have hr2 : r < 2 := by
    by_contra hcon
    have h2r : (2:ℝ) ≤ r := le_of_not_gt hcon
    have : (2:ℝ) ^ 20 ≤ r ^ 20 := pow_le_pow_left₀ (by norm_num) h2r 20
    norm_num at this hr20
    linarith
  have hr0 : 0 < r := by linarith
  -- room between r and 2^(19/20)
  have hr1920 : r < (2:ℝ) ^ (19/20 : ℝ) := by
    have h1 : (r ^ (20:ℕ)) ^ (1/20 : ℝ) < ((2:ℝ) ^ (19:ℕ)) ^ (1/20 : ℝ) :=
      Real.rpow_lt_rpow (by positivity) hr20 (by norm_num)
    rw [← Real.rpow_natCast, ← Real.rpow_mul hr0.le, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)] at h1
    norm_num at h1
    exact h1
  set ρ := (2:ℝ) ^ (19/20 : ℝ) / r with hρ
  have hρ1 : 1 < ρ := by rw [hρ, lt_div_iff₀ hr0]; linarith
  set κ0 := Real.logb 2 ρ with hκ0
  have hκ00 : 0 < κ0 := Real.logb_pos (by norm_num) hρ1
  set κ := min κ0 (2 * η) with hκ
  have hκpos : 0 < κ := lt_min hκ00 (by linarith)
  have hrκ : r * (2:ℝ) ^ κ ≤ (2:ℝ) ^ (19/20 : ℝ) := by
    have h1 : (2:ℝ) ^ κ ≤ (2:ℝ) ^ κ0 := Real.rpow_le_rpow_of_exponent_le (by norm_num) (min_le_left _ _)
    have h2 : (2:ℝ) ^ κ0 = ρ := Real.rpow_logb (by norm_num) (by norm_num) (by linarith)
    rw [h2, hρ] at h1
    calc r * (2:ℝ) ^ κ ≤ r * ((2:ℝ) ^ (19/20 : ℝ) / r) := mul_le_mul_of_nonneg_left h1 hr0.le
      _ = (2:ℝ) ^ (19/20 : ℝ) := by field_simp
  obtain ⟨K, hK, hbound⟩ := hfs κ hκpos hrκ
  obtain ⟨CE, hCE, hET⟩ := DWA.unit_estimate
  set K1 := CE + 1 with hK1
  have hK10 : 0 < K1 := by linarith
  have hK2 : 0 < CE * K := by positivity
  have hθ : (1 + κ) / (2 + κ) ≤ 1/2 + η := by
    rw [div_le_iff₀ (by linarith)]
    have : κ ≤ 2 * η := min_le_right _ _
    nlinarith
  refine ⟨2 * K1 + CE * K + CE * K + 1, by positivity, ?_⟩
  intro S f hf B O A a u hu hu1
  have hO : ∀ x ∈ O, 0 ≤ f x := fun x hx => (hf x (mem_filter.1 hx).1).2.1
  have hA0 : 0 ≤ A := sum_nonneg hO
  have hBeq : B = DWB.boundary S f := rfl
  have hB0 : 0 ≤ B := by rw [hBeq]; exact DWB.boundary_nonneg S f
  have hEA := trivial_bound O f hO (fun x => Int.fract (L x - a) < u) hu hu1
  have key := balance (K1 := K1) (K2 := CE * K) (K3 := CE * K) (κ := κ) (η := η) hK10 hK2 hK2 hκpos hη0 hη hθ
    (A := A) (Bd := B) hA0 hB0 hEA ?_
  · exact key
  intro n
  have hP2 : (0:ℝ) < 2 ^ n := by positivity
  have hpow1 : 0 ≤ ((2:ℝ) ^ n) ^ (39/20 : ℝ) := by positivity
  have hpow2 : 0 ≤ ((2:ℝ) ^ n) ^ (1 + κ) := by positivity
  have hB1 : 0 ≤ CE * K * (1 + B) * ((2:ℝ) ^ n) ^ (1 + κ) := by positivity
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    have e0 : K1 * A / (2:ℝ) ^ 0 = K1 * A := by rw [pow_zero, div_one]
    rw [e0]
    have : A ≤ K1 * A := by nlinarith
    have hc1 : 0 ≤ CE * K * ((2:ℝ) ^ 0) ^ (39/20 : ℝ) := by positivity
    have hAeq : (∑ x ∈ O, f x) = A := rfl
    refine le_trans (b := A) ?_ ?_
    · exact hEA
    · exact le_add_of_le_of_nonneg (le_add_of_le_of_nonneg this hc1) hB1
  have hH : 1 ≤ 2 ^ n - 1 := by
    have : 2 ≤ 2 ^ n := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
    omega
  have hET' := DWA.weighted_sum hET hH O (fun i => L i - a) hu hu1 f hO
  have hHc : ((2 ^ n - 1 : ℕ) : ℝ) + 1 = 2 ^ n := by
    have : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    push_cast [Nat.cast_sub this]; ring
  rw [hHc] at hET'
  have hsum : (∑ h ∈ Icc 1 (2 ^ n - 1 : ℕ), 1 / (h:ℝ) * ‖∑ i ∈ O, ((f i : ℝ) : ℂ) * DWA.wave h (L i - a)‖) ≤
      K * (((2:ℝ) ^ n) ^ (39/20 : ℝ) + (1 + B) * ((2:ℝ) ^ n) ^ (1 + κ)) := by
    have hb := hbound S f hf n
    have hws : ∀ h : ℕ, ‖∑ i ∈ O, ((f i : ℝ) : ℂ) * DWA.wave h (L i - a)‖ =
        ‖∑ x ∈ S.filter (fun x => x % 2 = 1), (f x : ℂ) * e ((h:ℝ) * Lg x)‖ :=
      fun h => wave_shift S f h a
    simp_rw [hws]
    exact hb
  calc |(∑ x ∈ O.filter (fun x => Int.fract (L x - a) < u), f x) - u * A|
      ≤ CE * (A / 2 ^ n + ∑ h ∈ Icc 1 (2 ^ n - 1 : ℕ), 1 / (h:ℝ) *
          ‖∑ i ∈ O, ((f i : ℝ) : ℂ) * DWA.wave h (L i - a)‖) := hET'
    _ ≤ CE * (A / 2 ^ n + K * (((2:ℝ) ^ n) ^ (39/20 : ℝ) + (1 + B) * ((2:ℝ) ^ n) ^ (1 + κ))) := by
        gcongr
    _ ≤ K1 * A / 2 ^ n + CE * K * ((2:ℝ) ^ n) ^ (39/20 : ℝ) + CE * K * (1 + B) * ((2:ℝ) ^ n) ^ (1 + κ) := by
        have : CE * (A / 2 ^ n) ≤ K1 * A / 2 ^ n := by
          rw [mul_div_assoc]; gcongr; linarith
        nlinarith
