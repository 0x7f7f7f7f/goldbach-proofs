import Mathlib

noncomputable section

namespace Conjectures.QuadraticPrimes.LeventLowInnerPrimes

/-
  Wave 2 Module 5: Correlation reference kernel bounds (R4 Lemma 1, Eq. (20)-(23)).
  Covers the zero-case diophantine equation (a - c*l)*(c*j + d) = 1,
  exceptional SL2(Z) matrix parameterization and O(R) count,
  divisor-bounded SL2(Z) box count, and dyadic layer summation.
  Zero community dependencies; uses only Mathlib.
-/

/-- R4 Eq. (22): If a*d - b*c = 1 and a*j + b = l*(c*j + d), then (a - c*l)*(c*j + d) = 1. -/
theorem spike_zero_case_identity {a b c d j l : ℤ}
    (hdet : a * d - b * c = 1) (hzero : a * j + b = l * (c * j + d)) :
    (a - c * l) * (c * j + d) = 1 := by
  linear_combination hdet + c * hzero

/-- Exact parameterization of zero-case SL2(Z) matrices by (c, j, l, eps) with eps^2 = 1. -/
theorem spike_zero_case_param {a b c d j l : ℤ}
    (hdet : a * d - b * c = 1) (hzero : a * j + b = l * (c * j + d)) :
    ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧
      a = c * l + ε ∧
      d = ε - c * j ∧
      b = -c * j * l + ε * (l - j) := by
  have hid := spike_zero_case_identity hdet hzero
  have hu : c * j + d = 1 ∨ c * j + d = -1 := Int.mul_eq_one_iff_eq_one_or_neg_one.mp hid |>.elim
    (fun h => Or.inl h.2) (fun h => Or.inr h.2)
  rcases hu with h1 | hm1
  · have ha : a = c * l + 1 := by linear_combination hid - (a - c * l) * h1
    refine ⟨1, Or.inl rfl, ha, by linarith, ?_⟩
    linear_combination hzero + l * h1 - j * ha
  · have ha : a = c * l - 1 := by linear_combination -hid + (a - c * l) * hm1
    refine ⟨-1, Or.inr rfl, ha, by linarith, ?_⟩
    linear_combination hzero + l * hm1 - j * ha

/-- For fixed c != 0 and fixed (a, b, c, d), a zero-case pair (j, l) is uniquely determined
    by eps in {1, -1}, hence at most 2 pairs (j, l) exist for each matrix. -/
theorem spike_zero_case_unique_given_eps {a b c d j₁ l₁ j₂ l₂ ε : ℤ}
    (hc : c ≠ 0)
    (h1a : a = c * l₁ + ε) (h1d : d = ε - c * j₁)
    (h2a : a = c * l₂ + ε) (h2d : d = ε - c * j₂) :
    j₁ = j₂ ∧ l₁ = l₂ := by
  have hl : c * (l₁ - l₂) = 0 := by linarith
  have hj : c * (j₁ - j₂) = 0 := by linarith
  have hl' : l₁ - l₂ = 0 := (mul_eq_zero.mp hl).resolve_left hc
  have hj' : j₁ - j₂ = 0 := (mul_eq_zero.mp hj).resolve_left hc
  exact ⟨by linarith, by linarith⟩

/-- Coefficient bound on c in the zero case: if K <= |j|, |l| <= 2K (K >= 5) and |b| <= R,
    then |c| * K^2 <= R + 4 * K. -/
theorem spike_zero_case_c_bound {b c j l ε R K : ℤ}
    (hK : 0 ≤ K)
    (hε : ε = 1 ∨ ε = -1)
    (hb : b = -c * j * l + ε * (l - j))
    (hbR : |b| ≤ R)
    (hj1 : K ≤ |j|) (hj2 : |j| ≤ 2 * K)
    (hl1 : K ≤ |l|) (hl2 : |l| ≤ 2 * K) :
    |c| * K ^ 2 ≤ R + 4 * K := by
  have habs_eps : |ε| = 1 := by rcases hε with rfl | rfl <;> norm_num
  have hlj : |ε * (l - j)| ≤ 4 * K := by
    rw [abs_mul, habs_eps, one_mul]
    calc |l - j| ≤ |l| + |j| := abs_sub l j
      _ ≤ 2 * K + 2 * K := add_le_add hl2 hj2
      _ = 4 * K := by ring
  have hprod : |c| * K ^ 2 ≤ |c * j * l| := by
    have hjl : K ^ 2 ≤ |j| * |l| := by nlinarith
    have heq : |c * j * l| = |c| * (|j| * |l|) := by
      rw [abs_mul, abs_mul, mul_assoc]
    rw [heq]
    exact mul_le_mul_of_nonneg_left hjl (abs_nonneg c)
  have htri : |c * j * l| ≤ |b| + |ε * (l - j)| := by
    have hrew : c * j * l = ε * (l - j) - b := by linarith
    calc |c * j * l| = |ε * (l - j) - b| := by rw [hrew]
      _ ≤ |ε * (l - j)| + |b| := abs_sub _ _
      _ = |b| + |ε * (l - j)| := add_comm _ _
  linarith

/-- Box count of integer matrices with c = 0, ad = 1, |b| <= R: exactly 2 * (2R + 1). -/
theorem card_sl2_c_zero_box (R : ℕ) :
    let S := (Finset.Icc (-(R : ℤ)) (R : ℤ)) ×ˢ (Finset.Icc (-(R : ℤ)) (R : ℤ)) ×ˢ
             (Finset.Icc (-(R : ℤ)) (R : ℤ)) ×ˢ (Finset.Icc (-(R : ℤ)) (R : ℤ))
    (S.filter (fun g => g.1 * g.2.2.2 - g.2.1 * g.2.2.1 = 1 ∧ g.2.2.1 = 0)).card ≤ 2 * (2 * R + 1) := by
  intro S
  let f : Bool × ℤ → ℤ × ℤ × ℤ × ℤ := fun x =>
    let e : ℤ := if x.1 then 1 else -1
    (e, x.2, 0, e)
  have hsub : S.filter (fun g => g.1 * g.2.2.2 - g.2.1 * g.2.2.1 = 1 ∧ g.2.2.1 = 0)
      ⊆ ((Finset.univ : Finset Bool) ×ˢ Finset.Icc (-(R : ℤ)) (R : ℤ)).image f := by
    intro g hg
    rcases Finset.mem_filter.mp hg with ⟨hgS, hdet, hc0⟩
    rcases Finset.mem_product.mp hgS with ⟨ha, hrest⟩
    rcases Finset.mem_product.mp hrest with ⟨hb, hrest2⟩
    rcases Finset.mem_product.mp hrest2 with ⟨_, hd⟩
    have had : g.1 * g.2.2.2 = 1 := by
      rw [hc0, mul_zero, sub_zero] at hdet
      exact hdet
    rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp had with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · refine Finset.mem_image.mpr ⟨(true, g.2.1), Finset.mem_product.mpr ⟨Finset.mem_univ _, hb⟩, ?_⟩
      ext <;> simp [f, h1, h2, hc0]
    · refine Finset.mem_image.mpr ⟨(false, g.2.1), Finset.mem_product.mpr ⟨Finset.mem_univ _, hb⟩, ?_⟩
      ext <;> simp [f, h1, h2, hc0]
  calc (S.filter (fun g => g.1 * g.2.2.2 - g.2.1 * g.2.2.1 = 1 ∧ g.2.2.1 = 0)).card
      ≤ (((Finset.univ : Finset Bool) ×ˢ Finset.Icc (-(R : ℤ)) (R : ℤ)).image f).card :=
        Finset.card_le_card hsub
    _ ≤ ((Finset.univ : Finset Bool) ×ˢ Finset.Icc (-(R : ℤ)) (R : ℤ)).card := Finset.card_image_le
    _ = 2 * (2 * R + 1) := by
        rw [Finset.card_product, Finset.card_univ, Fintype.card_bool, Int.card_Icc]
        omega

/-- Divisor bound for solutions of b * c = m (m != 0) in Z x Z:
    at most 2 * (m.natAbs.divisors.card) pairs (b, c). -/
theorem card_int_mul_eq_le_two_divisors {m : ℤ} (hm : m ≠ 0) (B : Finset ℤ) :
    ((B ×ˢ B).filter (fun p => p.1 * p.2 = m)).card ≤ 2 * m.natAbs.divisors.card := by
  let f : Bool × ℕ → ℤ × ℤ := fun x =>
    let b : ℤ := if x.1 then (x.2 : ℤ) else -(x.2 : ℤ)
    (b, m / b)
  have hsub : (B ×ˢ B).filter (fun p => p.1 * p.2 = m)
      ⊆ ((Finset.univ : Finset Bool) ×ˢ m.natAbs.divisors).image f := by
    intro p hp
    rcases Finset.mem_filter.mp hp with ⟨_, hmul⟩
    have hb_ne : p.1 ≠ 0 := by
      intro hb0
      rw [hb0, zero_mul] at hmul
      exact hm hmul.symm
    have hdvd_nat : p.1.natAbs ∣ m.natAbs := by
      refine ⟨p.2.natAbs, ?_⟩
      rw [← Int.natAbs_mul, hmul]
    have hmem_div : p.1.natAbs ∈ m.natAbs.divisors :=
      Nat.mem_divisors.mpr ⟨hdvd_nat, Int.natAbs_ne_zero.mpr hm⟩
    have hdiv_eq : m / p.1 = p.2 := by
      rw [← hmul, Int.mul_ediv_cancel_left _ hb_ne]
    rcases le_or_gt 0 p.1 with hpos | hneg
    · refine Finset.mem_image.mpr ⟨(true, p.1.natAbs),
        Finset.mem_product.mpr ⟨Finset.mem_univ _, hmem_div⟩, ?_⟩
      have hnat : (p.1.natAbs : ℤ) = p.1 := Int.natAbs_of_nonneg hpos
      ext
      · simp [f, hnat]
      · simp [f, hnat, hdiv_eq]
    · refine Finset.mem_image.mpr ⟨(false, p.1.natAbs),
        Finset.mem_product.mpr ⟨Finset.mem_univ _, hmem_div⟩, ?_⟩
      have hnat : -(p.1.natAbs : ℤ) = p.1 := by
        have := Int.ofNat_natAbs_of_nonpos hneg.le
        linarith
      ext
      · dsimp [f]
        exact hnat
      · dsimp [f]
        rw [hnat, hdiv_eq]
  calc ((B ×ˢ B).filter (fun p => p.1 * p.2 = m)).card
      ≤ (((Finset.univ : Finset Bool) ×ˢ m.natAbs.divisors).image f).card := Finset.card_le_card hsub
    _ ≤ ((Finset.univ : Finset Bool) ×ˢ m.natAbs.divisors).card := Finset.card_image_le
    _ = 2 * m.natAbs.divisors.card := by
        rw [Finset.card_product, Finset.card_univ, Fintype.card_bool]

/-- Dyadic layer summation lemma (R4 Eq. (23) -> Eq. (20)):
    If on every dyadic block [2^k, 2^(k+1)) we have sum_{n in block} f(n) <= A * (2^k)^2 + B * 2^k,
    then sum_{1 <= n < 2^M} f(n) / (1 + n) <= A * 2^M + B * M. -/
theorem dyadic_layer_reciprocal_sum_le (f : ℕ → ℝ) (A B : ℝ) (M : ℕ)
    (hA : 0 ≤ A)
    (hf : ∀ n, 0 ≤ f n)
    (hblock : ∀ k < M, (∑ n ∈ Finset.Ico (2 ^ k) (2 ^ (k + 1)), f n)
      ≤ A * ((2 ^ k : ℕ) : ℝ) ^ 2 + B * ((2 ^ k : ℕ) : ℝ)) :
    (∑ n ∈ Finset.Ico 1 (2 ^ M), f n / (1 + (n : ℝ)))
      ≤ A * ((2 ^ M : ℕ) : ℝ) + B * (M : ℝ) := by
  induction M with
  | zero =>
    simpa using hA
  | succ m ih =>
    have hsplit : Finset.Ico 1 (2 ^ (m + 1)) = Finset.Ico 1 (2 ^ m) ∪ Finset.Ico (2 ^ m) (2 ^ (m + 1)) := by
      have h1 : 1 ≤ 2 ^ m := Nat.one_le_two_pow
      have h2 : 2 ^ m ≤ 2 ^ (m + 1) := Nat.pow_le_pow_right (by norm_num) (Nat.le_succ m)
      exact (Finset.Ico_union_Ico_eq_Ico h1 h2).symm
    have hdisj : Disjoint (Finset.Ico 1 (2 ^ m)) (Finset.Ico (2 ^ m) (2 ^ (m + 1))) :=
      Finset.Ico_disjoint_Ico_consecutive 1 (2 ^ m) (2 ^ (m + 1))
    rw [hsplit, Finset.sum_union hdisj]
    have hprev := ih (fun k hk => hblock k (Nat.lt_succ_of_lt hk))
    have hpow_pos : (0 : ℝ) < ((2 ^ m : ℕ) : ℝ) := by positivity
    have hstep : (∑ n ∈ Finset.Ico (2 ^ m) (2 ^ (m + 1)), f n / (1 + (n : ℝ)))
        ≤ (∑ n ∈ Finset.Ico (2 ^ m) (2 ^ (m + 1)), f n) / ((2 ^ m : ℕ) : ℝ) := by
      rw [Finset.sum_div]
      apply Finset.sum_le_sum
      intro n hn
      have hn_ge : ((2 ^ m : ℕ) : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (Finset.mem_Ico.mp hn).1
      exact div_le_div_of_nonneg_left (hf n) hpow_pos (by linarith)
    have hcur := hblock m (Nat.lt_succ_self m)
    have hstep2 : (∑ n ∈ Finset.Ico (2 ^ m) (2 ^ (m + 1)), f n) / ((2 ^ m : ℕ) : ℝ)
        ≤ A * ((2 ^ m : ℕ) : ℝ) + B := by
      have hdiv := div_le_div_of_nonneg_right hcur hpow_pos.le
      have hsim : (A * ((2 ^ m : ℕ) : ℝ) ^ 2 + B * ((2 ^ m : ℕ) : ℝ)) / ((2 ^ m : ℕ) : ℝ)
          = A * ((2 ^ m : ℕ) : ℝ) + B := by
        field_simp [hpow_pos.ne']
      linarith
    have hpow_succ : ((2 ^ (m + 1) : ℕ) : ℝ) = ((2 ^ m : ℕ) : ℝ) + ((2 ^ m : ℕ) : ℝ) := by
      push_cast
      ring
    have hm_succ : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
    rw [hpow_succ, hm_succ]
    linarith

/-- Split weighted L2 sum on any finite set S into generic points (w <= B0) and exceptional
    points E (w <= B1): sum_{g in S} w(g)^2 <= |S| * B0^2 + |S inter E| * B1^2. -/
theorem finset_split_weighted_sq_le {α : Type*} [DecidableEq α]
    (S E : Finset α) (w : α → ℝ) (B₀ B₁ : ℝ)
    (hw : ∀ g ∈ S, 0 ≤ w g)
    (hB₀ : 0 ≤ B₀) (hB₁ : 0 ≤ B₁)
    (hgen : ∀ g ∈ S, g ∉ E → w g ≤ B₀)
    (hexc : ∀ g ∈ S, g ∈ E → w g ≤ B₁) :
    (∑ g ∈ S, (w g) ^ 2) ≤ (S.card : ℝ) * B₀ ^ 2 + ((S.filter (fun g => g ∈ E)).card : ℝ) * B₁ ^ 2 := by
  have hsplit : (∑ g ∈ S, (w g) ^ 2) =
      (∑ g ∈ S.filter (fun g => g ∉ E), (w g) ^ 2) + (∑ g ∈ S.filter (fun g => g ∈ E), (w g) ^ 2) := by
    rw [add_comm]
    exact (Finset.sum_filter_add_sum_filter_not S (fun g => g ∈ E) (fun g => (w g) ^ 2)).symm
  have h1 : (∑ g ∈ S.filter (fun g => g ∉ E), (w g) ^ 2) ≤ (S.card : ℝ) * B₀ ^ 2 := by
    have hle1 : (∑ g ∈ S.filter (fun g => g ∉ E), (w g) ^ 2)
        ≤ ∑ _g ∈ S.filter (fun g => g ∉ E), B₀ ^ 2 := by
      apply Finset.sum_le_sum
      intro g hg
      rcases Finset.mem_filter.mp hg with ⟨hgS, hgE⟩
      have hwg := hgen g hgS hgE
      nlinarith [hw g hgS]
    have hcard : ((S.filter (fun g => g ∉ E)).card : ℝ) ≤ (S.card : ℝ) :=
      Nat.cast_le.mpr (Finset.card_filter_le _ _)
    calc (∑ g ∈ S.filter (fun g => g ∉ E), (w g) ^ 2)
        ≤ ∑ _g ∈ S.filter (fun g => g ∉ E), B₀ ^ 2 := hle1
      _ = ((S.filter (fun g => g ∉ E)).card : ℝ) * B₀ ^ 2 := by simp
      _ ≤ (S.card : ℝ) * B₀ ^ 2 := mul_le_mul_of_nonneg_right hcard (sq_nonneg B₀)
  have h2 : (∑ g ∈ S.filter (fun g => g ∈ E), (w g) ^ 2)
      ≤ ((S.filter (fun g => g ∈ E)).card : ℝ) * B₁ ^ 2 := by
    have hle2 : (∑ g ∈ S.filter (fun g => g ∈ E), (w g) ^ 2)
        ≤ ∑ _g ∈ S.filter (fun g => g ∈ E), B₁ ^ 2 := by
      apply Finset.sum_le_sum
      intro g hg
      rcases Finset.mem_filter.mp hg with ⟨hgS, hgE⟩
      have hwg := hexc g hgS hgE
      nlinarith [hw g hgS]
    calc (∑ g ∈ S.filter (fun g => g ∈ E), (w g) ^ 2)
        ≤ ∑ _g ∈ S.filter (fun g => g ∈ E), B₁ ^ 2 := hle2
      _ = ((S.filter (fun g => g ∈ E)).card : ℝ) * B₁ ^ 2 := by simp
  linarith

/-- Full Lemma 1 (R4 Eq. (20)): Given any finite matrix set U with 1 <= normG(g) < 2^M,
    if on each dyadic layer [2^k, 2^(k+1)) the total count is <= c0 * (2^k)^2 and the
    exceptional subset count is <= c1 * 2^k, with Cplus <= B0 off Exc and Cplus <= B1 on Exc,
    then sum_{g in U} Cplus(g)^2 / (1 + normG(g)) <= c0 * B0^2 * 2^M + c1 * B1^2 * M. -/
theorem lemma1_dyadic_reference_kernel_sum_le {α : Type*} [DecidableEq α]
    (U Exc : Finset α) (normG : α → ℕ) (Cplus : α → ℝ) (M : ℕ)
    (c₀ c₁ B₀ B₁ : ℝ)
    (hc₀ : 0 ≤ c₀) (hB₀ : 0 ≤ B₀) (hB₁ : 0 ≤ B₁)
    (hU_range : ∀ g ∈ U, 1 ≤ normG g ∧ normG g < 2 ^ M)
    (hC_nonneg : ∀ g ∈ U, 0 ≤ Cplus g)
    (hgen : ∀ g ∈ U, g ∉ Exc → Cplus g ≤ B₀)
    (hexc : ∀ g ∈ U, g ∈ Exc → Cplus g ≤ B₁)
    (hcard_all : ∀ k < M,
      ((U.filter (fun g => 2 ^ k ≤ normG g ∧ normG g < 2 ^ (k + 1))).card : ℝ)
        ≤ c₀ * ((2 ^ k : ℕ) : ℝ) ^ 2)
    (hcard_exc : ∀ k < M,
      (((U.filter (fun g => 2 ^ k ≤ normG g ∧ normG g < 2 ^ (k + 1))).filter
        (fun g => g ∈ Exc)).card : ℝ)
        ≤ c₁ * ((2 ^ k : ℕ) : ℝ)) :
    (∑ g ∈ U, (Cplus g) ^ 2 / (1 + (normG g : ℝ)))
      ≤ (c₀ * B₀ ^ 2) * ((2 ^ M : ℕ) : ℝ) + (c₁ * B₁ ^ 2) * (M : ℝ) := by
  let f : ℕ → ℝ := fun n => ∑ g ∈ U.filter (fun g => normG g = n), (Cplus g) ^ 2
  have hf_nonneg : ∀ n, 0 ≤ f n := fun n =>
    Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hfiber_total :
      (∑ g ∈ U, (Cplus g) ^ 2 / (1 + (normG g : ℝ)))
        = ∑ n ∈ Finset.Ico 1 (2 ^ M), f n / (1 + (n : ℝ)) := by
    have hmap : ∀ g ∈ U, normG g ∈ Finset.Ico 1 (2 ^ M) := fun g hg =>
      Finset.mem_Ico.mpr (hU_range g hg)
    rw [← Finset.sum_fiberwise_of_maps_to hmap (fun g => (Cplus g) ^ 2 / (1 + (normG g : ℝ)))]
    apply Finset.sum_congr rfl
    intro n _
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro g hg
    have hgn : normG g = n := (Finset.mem_filter.mp hg).2
    rw [hgn]
  have hblock : ∀ k < M,
      (∑ n ∈ Finset.Ico (2 ^ k) (2 ^ (k + 1)), f n)
        ≤ (c₀ * B₀ ^ 2) * ((2 ^ k : ℕ) : ℝ) ^ 2 + (c₁ * B₁ ^ 2) * ((2 ^ k : ℕ) : ℝ) := by
    intro k hk
    let Sk := U.filter (fun g => 2 ^ k ≤ normG g ∧ normG g < 2 ^ (k + 1))
    have hSk_eq : (∑ n ∈ Finset.Ico (2 ^ k) (2 ^ (k + 1)), f n) = ∑ g ∈ Sk, (Cplus g) ^ 2 := by
      have hmap : ∀ g ∈ Sk, normG g ∈ Finset.Ico (2 ^ k) (2 ^ (k + 1)) := fun g hg =>
        Finset.mem_Ico.mpr (Finset.mem_filter.mp hg).2
      rw [← Finset.sum_fiberwise_of_maps_to hmap (fun g => (Cplus g) ^ 2)]
      apply Finset.sum_congr rfl
      intro n hn
      rcases Finset.mem_Ico.mp hn with ⟨hn1, hn2⟩
      apply Finset.sum_congr _ (fun _ _ => rfl)
      ext g
      simp only [Sk, Finset.mem_filter]
      constructor
      · intro ⟨hgU, hgn⟩
        exact ⟨⟨hgU, hgn ▸ hn1, hgn ▸ hn2⟩, hgn⟩
      · intro ⟨⟨hgU, _⟩, hgn⟩
        exact ⟨hgU, hgn⟩
    rw [hSk_eq]
    have hsplit := finset_split_weighted_sq_le Sk Exc Cplus B₀ B₁
      (fun g hg => hC_nonneg g (Finset.mem_filter.mp hg).1)
      hB₀ hB₁
      (fun g hg hnot => hgen g (Finset.mem_filter.mp hg).1 hnot)
      (fun g hg hin => hexc g (Finset.mem_filter.mp hg).1 hin)
    have h1 : (Sk.card : ℝ) * B₀ ^ 2 ≤ (c₀ * B₀ ^ 2) * ((2 ^ k : ℕ) : ℝ) ^ 2 := by
      calc (Sk.card : ℝ) * B₀ ^ 2
          ≤ (c₀ * ((2 ^ k : ℕ) : ℝ) ^ 2) * B₀ ^ 2 :=
            mul_le_mul_of_nonneg_right (hcard_all k hk) (sq_nonneg B₀)
        _ = (c₀ * B₀ ^ 2) * ((2 ^ k : ℕ) : ℝ) ^ 2 := by ring
    have h2 : ((Sk.filter (fun g => g ∈ Exc)).card : ℝ) * B₁ ^ 2
        ≤ (c₁ * B₁ ^ 2) * ((2 ^ k : ℕ) : ℝ) := by
      calc ((Sk.filter (fun g => g ∈ Exc)).card : ℝ) * B₁ ^ 2
          ≤ (c₁ * ((2 ^ k : ℕ) : ℝ)) * B₁ ^ 2 :=
            mul_le_mul_of_nonneg_right (hcard_exc k hk) (sq_nonneg B₁)
        _ = (c₁ * B₁ ^ 2) * ((2 ^ k : ℕ) : ℝ) := by ring
    linarith
  rw [hfiber_total]
  exact dyadic_layer_reciprocal_sum_le f (c₀ * B₀ ^ 2) (c₁ * B₁ ^ 2) M
    (mul_nonneg hc₀ (sq_nonneg B₀)) hf_nonneg hblock

end Conjectures.QuadraticPrimes.LeventLowInnerPrimes
