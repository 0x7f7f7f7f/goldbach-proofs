import Mathlib

noncomputable section

namespace Conjectures.QuadraticPrimes.LeventLowInnerPrimes

/-
  Wave 2 Auxiliary Core: Farey positive unimodular factorization,
  dyadic unbalanced-layer counts (R4 Eq. (10)-(12)), and relative matrix
  entry/multiplicity bounds (R4 Eq. (32)-(33)).
  Depends only on Mathlib and ProjectivePhysicalLift.
-/

/-! ### 1. Adjacent Farey cone factorization (R4 Eq. (10)) -/

/-- A normalized Farey pair matrix tau = [[a1, a2], [b1, b2]] with det = 1,
    positive bottom entries b1, b2 > 0, and adjacent Farey constraint b1 + b2 > L0. -/
structure FareyCone (L0 : ℕ) where
  a₁ : ℤ
  a₂ : ℤ
  b₁ : ℤ
  b₂ : ℤ
  hb₁ : 0 < b₁
  hb₂ : 0 < b₂
  hb₁_le : b₁ ≤ L0
  hb₂_le : b₂ ≤ L0
  hsum : (L0 : ℤ) < b₁ + b₂
  hdet : a₁ * b₂ - a₂ * b₁ = 1

/-- Unimodular cone coordinates: given any positive primitive vector (C, E) inside the open cone
    spanned by (b1, a1) and (b2, a2) (with a1*b2 - a2*b1 = 1), there exist unique positive
    integers l1, l2 such that C = l1*b1 + l2*b2 and E = l1*a1 + l2*a2. -/
theorem farey_cone_unique_coords {a₁ a₂ b₁ b₂ C E : ℤ}
    (hdet : a₁ * b₂ - a₂ * b₁ = 1)
    (h1 : a₂ * C < b₂ * E) (h2 : b₁ * E < a₁ * C) :
    ∃! p : ℤ × ℤ, 0 < p.1 ∧ 0 < p.2 ∧ C = p.1 * b₁ + p.2 * b₂ ∧ E = p.1 * a₁ + p.2 * a₂ := by
  let l₁ : ℤ := b₂ * E - a₂ * C
  let l₂ : ℤ := a₁ * C - b₁ * E
  have hl₁ : 0 < l₁ := by simp only [l₁]; linarith
  have hl₂ : 0 < l₂ := by simp only [l₂]; linarith
  have hC : C = l₁ * b₁ + l₂ * b₂ := by
    simp only [l₁, l₂]
    linear_combination -C * hdet
  have hE : E = l₁ * a₁ + l₂ * a₂ := by
    simp only [l₁, l₂]
    linear_combination -E * hdet
  refine ⟨(l₁, l₂), ⟨hl₁, hl₂, hC, hE⟩, ?_⟩
  rintro ⟨m₁, m₂⟩ ⟨_, _, hmC, hmE⟩
  ext
  · dsimp only [l₁]
    linear_combination -b₂ * hmE + a₂ * hmC - m₁ * hdet
  · dsimp only [l₂]
    linear_combination -a₁ * hmC + b₁ * hmE - m₂ * hdet

/-- Given gamma = [[A, B], [C, E]] with det = 1 and tau = [[a1, a2], [b1, b2]] with det = 1,
    the unique matrix delta = gamma * tau^{-1} has det(delta) = 1 and bottom row (l1, l2). -/
theorem unimodular_quotient_matrix {A B C E a₁ a₂ b₁ b₂ : ℤ}
    (hγ : A * E - B * C = 1) (hτ : a₁ * b₂ - a₂ * b₁ = 1) :
    let v₁ := A * b₂ - B * b₁
    let v₂ := -A * a₂ + B * a₁
    let l₁ := C * b₂ - E * b₁
    let l₂ := -C * a₂ + E * a₁
    v₁ * l₂ - v₂ * l₁ = 1 ∧
      v₁ * a₁ + v₂ * b₁ = A ∧
      v₁ * a₂ + v₂ * b₂ = B ∧
      l₁ * a₁ + l₂ * b₁ = C ∧
      l₁ * a₂ + l₂ * b₂ = E := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · calc (A * b₂ - B * b₁) * (-C * a₂ + E * a₁) - (-A * a₂ + B * a₁) * (C * b₂ - E * b₁)
        = (A * E - B * C) * (a₁ * b₂ - a₂ * b₁) := by ring
      _ = 1 * 1 := by rw [hγ, hτ]
      _ = 1 := by ring
  · linear_combination A * hτ
  · linear_combination B * hτ
  · linear_combination C * hτ
  · linear_combination E * hτ

/-! ### 2. Dyadic layer counting for Farey pairs (R4 Eq. (11a): #{tau} << W / D^2) -/

/-- For a fixed smaller denominator b in [1, B_max], the number of larger denominators d
    in (L0 - b, L0] is at most b. -/
theorem card_farey_partner_denominators (L0 b : ℕ) :
    (Finset.Ioc (L0 - b) L0).card ≤ b := by
  rw [Nat.card_Ioc]
  omega

/-- For fixed coprime denominators b, d > 0 with 0 <= a_1 <= b and 0 <= a_2 <= d,
    a_1 * d - a_2 * b = 1 determines (a_1, a_2) uniquely when 0 < a_1 <= b and 0 <= a_2 < d. -/
theorem farey_numerator_unique {a₁ a₂ a₁' a₂' b d : ℤ}
    (hb : 0 < b) (hd : 0 < d)
    (h1 : a₁ * d - a₂ * b = 1) (h2 : a₁' * d - a₂' * b = 1)
    (ha1 : 0 < a₁) (ha1_le : a₁ ≤ b)
    (ha1' : 0 < a₁') (ha1'_le : a₁' ≤ b) :
    a₁ = a₁' ∧ a₂ = a₂' := by
  have hsub : (a₁ - a₁') * d = (a₂ - a₂') * b := by linarith
  have hdv : b ∣ a₁ - a₁' := by
    refine ⟨a₁ * (a₂ - a₂') - a₂ * (a₁ - a₁'), ?_⟩
    calc a₁ - a₁' = (a₁ - a₁') * (a₁ * d - a₂ * b) := by rw [h1, mul_one]
      _ = a₁ * ((a₁ - a₁') * d) - a₂ * (a₁ - a₁') * b := by ring
      _ = a₁ * ((a₂ - a₂') * b) - a₂ * (a₁ - a₁') * b := by rw [hsub]
      _ = b * (a₁ * (a₂ - a₂') - a₂ * (a₁ - a₁')) := by ring
  obtain ⟨k, hk⟩ := hdv
  have hk0 : k = 0 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : k ≤ -1 := by omega
      nlinarith
    · have : 1 ≤ k := by omega
      nlinarith
  subst hk0
  have ha1_eq : a₁ = a₁' := by linarith
  have ha2_eq : a₂ = a₂' := by nlinarith
  exact ⟨ha1_eq, ha2_eq⟩

/-- Layer count bound (R4 Eq. (11a)): the number of pairs (b, d) with 1 <= b <= Bmax
    and L0 - b < d <= L0 is at most Bmax * (Bmax + 1) / 2 <= Bmax^2. -/
theorem card_farey_denom_layer_le (L0 Bmax : ℕ) :
    (∑ b ∈ Finset.Icc 1 Bmax, (Finset.Ioc (L0 - b) L0).card) ≤ Bmax ^ 2 := by
  calc ∑ b ∈ Finset.Icc 1 Bmax, (Finset.Ioc (L0 - b) L0).card
      ≤ ∑ b ∈ Finset.Icc 1 Bmax, b := Finset.sum_le_sum (fun b _ => card_farey_partner_denominators L0 b)
    _ ≤ ∑ _b ∈ Finset.Icc 1 Bmax, Bmax := Finset.sum_le_sum (fun b hb => (Finset.mem_Icc.mp hb).2)
    _ = Bmax * Bmax := by rw [Finset.sum_const, Nat.card_Icc]; simp
    _ = Bmax ^ 2 := by ring

/-! ### 3. Relative matrix entry bound (R4 Eq. (32)): |g| <= C * (1 + |c|) -/

/-- Exact entry formulas and bounds for g = delta * delta'^{-1} = [[a, b], [c, d]]
    (R4 Eq. (32)): for two normalized matrices in the same dyadic length band
    (max(l1, l2) >= L, max(l1', l2') >= L, all l_i, l_i' <= K * L with L > 0, K >= 1),
    we have |a| <= K + |c|, |d| <= K + |c|, and |b| <= 2 * K + |c|. -/
theorem relative_matrix_entry_bounds
    {v₁ v₂ l₁ l₂ v₁' v₂' l₁' l₂' L K : ℤ}
    (hL : 0 < L) (hK : 1 ≤ K)
    (hl₁ : 0 < l₁) (hl₂ : 0 < l₂) (hl₁' : 0 < l₁') (hl₂' : 0 < l₂')
    (hmax : L ≤ max l₁ l₂) (hmax' : L ≤ max l₁' l₂')
    (hl₁_le : l₁ ≤ K * L) (hl₂_le : l₂ ≤ K * L)
    (hl₁'_le : l₁' ≤ K * L) (hl₂'_le : l₂' ≤ K * L)
    (hd : v₁ * l₂ - v₂ * l₁ = 1) (hd' : v₁' * l₂' - v₂' * l₁' = 1)
    (hv₁ : 0 < v₁) (hv₁_le : v₁ ≤ l₁) (hv₂ : 0 ≤ v₂) (hv₂_lt : v₂ < l₂)
    (hv₁' : 0 < v₁') (hv₁'_le : v₁' ≤ l₁') (hv₂' : 0 ≤ v₂') (hv₂'_lt : v₂' < l₂') :
    let a := v₁ * l₂' - v₂ * l₁'
    let b := -v₁ * v₂' + v₂ * v₁'
    let c := l₁ * l₂' - l₂ * l₁'
    let d := -l₁ * v₂' + l₂ * v₁'
    a * d - b * c = 1 ∧ |a| ≤ K + |c| ∧ |d| ≤ K + |c| ∧ |b| ≤ 2 * K + |c| := by
  dsimp only
  set a := v₁ * l₂' - v₂ * l₁'
  set b := -v₁ * v₂' + v₂ * v₁'
  set c := l₁ * l₂' - l₂ * l₁'
  set d := -l₁ * v₂' + l₂ * v₁'
  have hdet_g : a * d - b * c = 1 := by
    simp only [a, b, c, d]
    calc (v₁ * l₂' - v₂ * l₁') * (-l₁ * v₂' + l₂ * v₁') - (-v₁ * v₂' + v₂ * v₁') * (l₁ * l₂' - l₂ * l₁')
        = (v₁ * l₂ - v₂ * l₁) * (v₁' * l₂' - v₂' * l₁') := by ring
      _ = 1 * 1 := by rw [hd, hd']
      _ = 1 := by ring
  have h_l2_a : l₂ * a = l₂' + v₂ * c := by
    simp only [a, c]
    linear_combination l₂' * hd
  have h_l1_a : l₁ * a = l₁' + v₁ * c := by
    simp only [a, c]
    linear_combination l₁' * hd
  have h_l2'_d : l₂' * d = l₂ - v₂' * c := by
    simp only [d, c]
    linear_combination l₂ * hd'
  have h_l1'_d : l₁' * d = l₁ - v₁' * c := by
    simp only [d, c]
    linear_combination l₁ * hd'
  have h_l1_b : l₁ * b = v₁ * d - v₁' := by
    simp only [b, d]
    linear_combination -v₁' * hd
  have h_l2_b : l₂ * b = v₂ * d - v₂' := by
    simp only [b, d]
    linear_combination -v₂' * hd
  have hK0 : 0 ≤ K := by omega
  have ha_bound : |a| ≤ K + |c| := by
    rcases le_total l₁ l₂ with h12 | h21
    · have hl2_ge : L ≤ l₂ := by simpa [max_eq_right h12] using hmax
      have h1 : l₂' ≤ K * l₂ := hl₂'_le.trans (mul_le_mul_of_nonneg_left hl2_ge hK0)
      have h2 : v₂ * |c| ≤ l₂ * |c| := mul_le_mul_of_nonneg_right hv₂_lt.le (abs_nonneg c)
      have hmul : l₂ * |a| ≤ l₂ * (K + |c|) := by
        calc l₂ * |a| = |l₂ * a| := by rw [abs_mul, abs_of_pos hl₂]
          _ = |l₂' + v₂ * c| := by rw [h_l2_a]
          _ ≤ |l₂'| + |v₂ * c| := abs_add_le _ _
          _ = l₂' + v₂ * |c| := by rw [abs_of_pos hl₂', abs_mul, abs_of_nonneg hv₂]
          _ ≤ K * l₂ + l₂ * |c| := by linarith
          _ = l₂ * (K + |c|) := by ring
      exact le_of_mul_le_mul_left hmul hl₂
    · have hl1_ge : L ≤ l₁ := by simpa [max_eq_left h21] using hmax
      have h1 : l₁' ≤ K * l₁ := hl₁'_le.trans (mul_le_mul_of_nonneg_left hl1_ge hK0)
      have h2 : v₁ * |c| ≤ l₁ * |c| := mul_le_mul_of_nonneg_right hv₁_le (abs_nonneg c)
      have hmul : l₁ * |a| ≤ l₁ * (K + |c|) := by
        calc l₁ * |a| = |l₁ * a| := by rw [abs_mul, abs_of_pos hl₁]
          _ = |l₁' + v₁ * c| := by rw [h_l1_a]
          _ ≤ |l₁'| + |v₁ * c| := abs_add_le _ _
          _ = l₁' + v₁ * |c| := by rw [abs_of_pos hl₁', abs_mul, abs_of_pos hv₁]
          _ ≤ K * l₁ + l₁ * |c| := by linarith
          _ = l₁ * (K + |c|) := by ring
      exact le_of_mul_le_mul_left hmul hl₁
  have hd_bound : |d| ≤ K + |c| := by
    rcases le_total l₁' l₂' with h12 | h21
    · have hl2'_ge : L ≤ l₂' := by simpa [max_eq_right h12] using hmax'
      have h1 : l₂ ≤ K * l₂' := hl₂_le.trans (mul_le_mul_of_nonneg_left hl2'_ge hK0)
      have h2 : v₂' * |c| ≤ l₂' * |c| := mul_le_mul_of_nonneg_right hv₂'_lt.le (abs_nonneg c)
      have hmul : l₂' * |d| ≤ l₂' * (K + |c|) := by
        calc l₂' * |d| = |l₂' * d| := by rw [abs_mul, abs_of_pos hl₂']
          _ = |l₂ - v₂' * c| := by rw [h_l2'_d]
          _ ≤ |l₂| + |v₂' * c| := abs_sub _ _
          _ = l₂ + v₂' * |c| := by rw [abs_of_pos hl₂, abs_mul, abs_of_nonneg hv₂']
          _ ≤ K * l₂' + l₂' * |c| := by linarith
          _ = l₂' * (K + |c|) := by ring
      exact le_of_mul_le_mul_left hmul hl₂'
    · have hl1'_ge : L ≤ l₁' := by simpa [max_eq_left h21] using hmax'
      have h1 : l₁ ≤ K * l₁' := hl₁_le.trans (mul_le_mul_of_nonneg_left hl1'_ge hK0)
      have h2 : v₁' * |c| ≤ l₁' * |c| := mul_le_mul_of_nonneg_right hv₁'_le (abs_nonneg c)
      have hmul : l₁' * |d| ≤ l₁' * (K + |c|) := by
        calc l₁' * |d| = |l₁' * d| := by rw [abs_mul, abs_of_pos hl₁']
          _ = |l₁ - v₁' * c| := by rw [h_l1'_d]
          _ ≤ |l₁| + |v₁' * c| := abs_sub _ _
          _ = l₁ + v₁' * |c| := by rw [abs_of_pos hl₁, abs_mul, abs_of_pos hv₁']
          _ ≤ K * l₁' + l₁' * |c| := by linarith
          _ = l₁' * (K + |c|) := by ring
      exact le_of_mul_le_mul_left hmul hl₁'
  have hb_bound : |b| ≤ 2 * K + |c| := by
    rcases le_total l₁ l₂ with h12 | h21
    · have hl2_ge : L ≤ l₂ := by simpa [max_eq_right h12] using hmax
      have h1 : v₂' ≤ K * l₂ := (hv₂'_lt.le.trans hl₂'_le).trans (mul_le_mul_of_nonneg_left hl2_ge hK0)
      have h2 : v₂ * |d| ≤ l₂ * (K + |c|) :=
        (mul_le_mul_of_nonneg_left hd_bound hv₂).trans
          (mul_le_mul_of_nonneg_right hv₂_lt.le (by positivity))
      have hmul : l₂ * |b| ≤ l₂ * (2 * K + |c|) := by
        calc l₂ * |b| = |l₂ * b| := by rw [abs_mul, abs_of_pos hl₂]
          _ = |v₂ * d - v₂'| := by rw [h_l2_b]
          _ ≤ |v₂ * d| + |v₂'| := abs_sub _ _
          _ = v₂ * |d| + v₂' := by rw [abs_mul, abs_of_nonneg hv₂, abs_of_nonneg hv₂']
          _ ≤ l₂ * (K + |c|) + K * l₂ := by linarith
          _ = l₂ * (2 * K + |c|) := by ring
      exact le_of_mul_le_mul_left hmul hl₂
    · have hl1_ge : L ≤ l₁ := by simpa [max_eq_left h21] using hmax
      have h1 : v₁' ≤ K * l₁ := (hv₁'_le.trans hl₁'_le).trans (mul_le_mul_of_nonneg_left hl1_ge hK0)
      have h2 : v₁ * |d| ≤ l₁ * (K + |c|) :=
        (mul_le_mul_of_nonneg_left hd_bound hv₁.le).trans
          (mul_le_mul_of_nonneg_right hv₁_le (by positivity))
      have hmul : l₁ * |b| ≤ l₁ * (2 * K + |c|) := by
        calc l₁ * |b| = |l₁ * b| := by rw [abs_mul, abs_of_pos hl₁]
          _ = |v₁ * d - v₁'| := by rw [h_l1_b]
          _ ≤ |v₁ * d| + |v₁'| := abs_sub _ _
          _ = v₁ * |d| + v₁' := by rw [abs_mul, abs_of_pos hv₁, abs_of_pos hv₁']
          _ ≤ l₁ * (K + |c|) + K * l₁ := by linarith
          _ = l₁ * (2 * K + |c|) := by ring
      exact le_of_mul_le_mul_left hmul hl₁
  exact ⟨hdet_g, ha_bound, hd_bound, hb_bound⟩

end Conjectures.QuadraticPrimes.LeventLowInnerPrimes
