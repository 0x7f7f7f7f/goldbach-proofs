import Mathlib

/-!
# Small denominators for quadratic sampling

The elementary separation argument is motivated by itskashira's proof of BV01
(Conjectures.TriangleLogSaving.Bv01, BvDioph.separated). We count the
near-integer hits by inserting the origin before taking integer parts.
This removes the endpoint error even when the window is very narrow.
-/

namespace UVSmall

open Finset MeasureTheory
open scoped Classical

noncomputable section

def κ : ℝ := 1 / Real.sqrt 2

private theorem pell_gap (m n : ℤ) (hm : m ≠ 0) :
    1 ≤ |(m : ℝ)^2 - 2 * (n : ℝ)^2| := by
  have h : m^2 - 2*n^2 ≠ 0 := by
    intro hzero
    have he : (m : ℝ)^2 = 2 * (n : ℝ)^2 := by
      exact_mod_cast sub_eq_zero.mp hzero
    have hn : (n : ℝ) ≠ 0 := by
      intro hn0
      simp [hn0, hm] at he
    have hab : |(m : ℝ)| = Real.sqrt 2 * |(n : ℝ)| := by
      rw [← Real.sqrt_sq_eq_abs, he, Real.sqrt_mul (by norm_num), Real.sqrt_sq_eq_abs]
    apply irrational_sqrt_two.ne_rational |m| |n|
    rw [Int.cast_abs, Int.cast_abs, eq_div_iff (abs_ne_zero.mpr hn)]
    exact hab.symm
  exact_mod_cast Int.one_le_abs h

/-- The integer norm gap gives separation for every lift, including negative ones. -/
theorem separated (m n : ℤ) (hm : m ≠ 0) :
    1 ≤ 6 * |(m : ℝ)| * |κ * m - n| := by
  have hm1 : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast Int.one_le_abs hm
  by_cases h : 1 ≤ |κ * m - n|
  · exact one_le_mul_of_one_le_of_one_le (by linarith) h
  have hk : κ ≤ 1 := by
    apply div_le_self (by norm_num : (0 : ℝ) ≤ 1)
    nlinarith [Real.sqrt_nonneg (2 : ℝ), Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hx : |κ * m| ≤ |(m : ℝ)| := by
    rw [abs_mul, abs_of_nonneg (show 0 ≤ κ by unfold κ; positivity)]
    exact mul_le_of_le_one_left (abs_nonneg _) hk
  have hn : |(n : ℝ)| ≤ 2 * |(m : ℝ)| := by
    calc
      _ = |κ * m - (κ * m - n)| := by ring_nf
      _ ≤ |κ * m| + |κ * m - n| := abs_sub _ _
      _ ≤ _ := by linarith
  have hc : 2 * (κ * m)^2 = (m : ℝ)^2 := by
    unfold κ
    rw [mul_pow, div_pow, Real.sq_sqrt (by norm_num)]
    ring
  have hf : (m : ℝ)^2 - 2 * (n : ℝ)^2 =
      2 * (κ * m + n) * (κ * m - n) := by
    linear_combination -hc
  have hgap := pell_gap m n hm
  rw [hf, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hgap
  exact hgap.trans (mul_le_mul_of_nonneg_right
    (by linarith [abs_add_le (κ * m) (n : ℝ)]) (abs_nonneg _))

theorem separation {r : ℕ} (hr : 0 < r) (s : ℤ) :
    1 / (6 * (r : ℝ)) ≤ |κ * r - s| := by
  have h := separated (r : ℤ) s (by omega)
  rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg r)] at h
  exact (div_le_iff₀' (by positivity : 0 < 6 * (r : ℝ))).mpr h

/-- Positive numerators up to N whose distance from an integer is at most D
after multiplication by κ. -/
def hits (N : ℕ) (D : ℝ) : Finset ℕ :=
  (Icc 1 N).filter (fun r => ∃ s : ℤ, |κ * r - s| ≤ D)

theorem mem_hits {r N : ℕ} {D : ℝ} :
    r ∈ hits N D ↔ 0 < r ∧ r ≤ N ∧ ∃ s : ℤ, |κ * r - s| ≤ D := by
  simp only [hits, mem_filter, mem_Icc, and_assoc]
  rfl

/-- The zero lift occupies one of the bins, absorbing the endpoint term. -/
theorem card_hits_le (N : ℕ) {D : ℝ} (hD : 0 ≤ D) :
    ((hits N D).card : ℝ) ≤ 12 * N * D := by
  let S := insert 0 (hits N D)
  have hR (r : ℕ) (hr : r ∈ S) : r ≤ N ∧ ∃ s : ℤ, |κ * r - s| ≤ D := by
    rcases mem_insert.mp hr with h0 | hp
    · subst r
      exact ⟨Nat.zero_le _, 0, by simpa using hD⟩
    exact (mem_hits.mp hp).2
  have hw : ∀ r ∈ S, ∃ s : ℤ, |κ * r - s| ≤ D := fun r hr => (hR r hr).2
  choose! s hs using hw
  let y (r : ℕ) : ℝ := κ * r - s r
  let u (r : ℕ) : ℝ := 6 * N * (y r + D)
  have hrange (r : ℕ) (hr : r ∈ S) : ⌊u r⌋ ∈ Icc (0 : ℤ) ⌊12 * N * D⌋ := by
    have h : |y r| ≤ D := hs r hr
    obtain ⟨hl, hu⟩ := abs_le.mp h
    apply mem_Icc.mpr
    constructor
    · exact Int.floor_nonneg.mpr (mul_nonneg (by positivity) (by linarith))
    · apply Int.floor_mono
      calc
        u r ≤ 6 * N * (D + D) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ = _ := by ring
  have hinj : Set.InjOn (fun r => ⌊u r⌋) S := by
    intro r hr p hp he
    by_contra hne
    have hdiff : (r : ℤ) - p ≠ 0 := by omega
    have hsep := separated ((r : ℤ) - p) (s r - s p) hdiff
    push_cast at hsep
    have hr' : (r : ℝ) ≤ N := by exact_mod_cast (hR r hr).1
    have hp' : (p : ℝ) ≤ N := by exact_mod_cast (hR p hp).1
    have hd : |(r : ℝ) - p| ≤ N := by
      rw [abs_le]
      constructor <;> linarith [Nat.cast_nonneg (α := ℝ) r, Nat.cast_nonneg (α := ℝ) p]
    have hu : u r - u p = 6 * N * (κ * ((r : ℝ) - p) - (s r - (s p : ℝ))) := by
      unfold u y
      ring
    have hlt := Int.abs_sub_lt_one_of_floor_eq_floor (a := u r) (b := u p) he
    rw [hu, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 6 * (N : ℝ))] at hlt
    exact (not_lt_of_ge (hsep.trans
      (mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)))) hlt
  have hc := card_le_card_of_injOn (s := S) (t := Icc (0 : ℤ) ⌊12 * N * D⌋)
    (fun r => ⌊u r⌋) (fun r hr => hrange r hr) hinj
  have hzero : 0 ∉ hits N D := by simp [mem_hits]
  unfold S at hc
  rw [card_insert_of_notMem hzero, Int.card_Icc] at hc
  have hf : 0 ≤ ⌊12 * N * D⌋ := Int.floor_nonneg.mpr (by positivity)
  have hi : ((hits N D).card : ℤ) ≤ ⌊12 * N * D⌋ := by omega
  exact (show ((hits N D).card : ℝ) ≤ (⌊12 * N * D⌋ : ℤ) by exact_mod_cast hi).trans
    (Int.floor_le _)

theorem packing (q : ℕ) {C ρ : ℝ} (hC : 0 ≤ C) (hρ : 0 ≤ ρ) :
    ((hits (2*q) (C*ρ)).card : ℝ) ≤ 24 * q * C * ρ := by
  refine (card_hits_le _ (mul_nonneg hC hρ)).trans ?_
  push_cast
  exact le_of_eq (by ring)

private theorem cover {ι : Type*} (F : Finset ι) (A : ι → Set ℝ) (b : ℝ)
    (hA : ∀ i ∈ F, volume (A i) ≤ ENNReal.ofReal b) :
    volume (⋃ i ∈ F, A i) ≤ ENNReal.ofReal ((F.card : ℝ) * b) := by
  refine (measure_biUnion_finset_le F A).trans ?_
  refine (sum_le_sum hA).trans ?_
  rw [sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _),
    ENNReal.ofReal_natCast]

private theorem arc_volume (a d : ℝ) :
    volume {w : ℝ | |w - a| ≤ d} = ENNReal.ofReal (2*d) := by
  have he : {w : ℝ | |w - a| ≤ d} = Set.Icc (a - d) (a + d) := by
    ext w
    simp only [Set.mem_ofPred_eq, Set.mem_Icc, abs_le]
    constructor <;> intro h <;> constructor <;> linarith
  rw [he, Real.volume_Icc]
  congr 1
  ring

/-- One row of arcs, with independent window D and radius R. -/
theorem row_volume (q : ℕ) {D R : ℝ} (hD : 0 ≤ D) (hR : 0 ≤ R) :
    volume (⋃ r ∈ hits (2*q) D, {w : ℝ | |w - κ * r / q| ≤ R}) ≤
      ENNReal.ofReal (48 * q * D * R) := by
  refine (cover _ _ (2*R) (fun r _ => (arc_volume _ _).le)).trans ?_
  apply ENNReal.ofReal_le_ofReal
  refine (mul_le_mul_of_nonneg_right (card_hits_le _ hD) (by positivity)).trans ?_
  push_cast
  exact le_of_eq (by ring)

/-- All arcs with q strictly below εQ. No coprimality or disjointness is needed. -/
def smallArcs (M Q C ε : ℝ) : Set ℝ :=
  ⋃ q ∈ (Icc 1 ⌊ε * Q⌋₊).filter (fun q : ℕ => (q : ℝ) < ε * Q),
    ⋃ r ∈ hits (2*q) (C*(Q/M)),
      {w : ℝ | |w - κ * r / q| ≤ C * Q / (q * M^2)}

theorem mem_smallArcs {M Q C ε w : ℝ} :
    w ∈ smallArcs M Q C ε ↔
      ∃ q r : ℕ, 0 < q ∧ (q : ℝ) < ε * Q ∧ 0 < r ∧ r ≤ 2*q ∧
        (∃ s : ℤ, |κ * r - s| ≤ C*(Q/M)) ∧ |w - κ * r / q| ≤ C*Q/(q*M^2) := by
  simp only [smallArcs, Set.mem_iUnion, mem_filter, mem_Icc, mem_hits, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨q, ⟨⟨hq, _⟩, hq'⟩, r, ⟨hr, hr', hs⟩, hw⟩
    exact ⟨q, r, hq, hq', hr, hr', hs, hw⟩
  · rintro ⟨q, r, hq, hq', hr, hr', hs, hw⟩
    exact ⟨q, ⟨⟨hq, Nat.le_floor hq'.le⟩, hq'⟩, r, ⟨hr, hr', hs⟩, hw⟩

theorem measurableSet_smallArcs (M Q C ε : ℝ) : MeasurableSet (smallArcs M Q C ε) := by
  unfold smallArcs
  apply Finset.measurableSet_biUnion
  intro q _
  apply Finset.measurableSet_biUnion
  intro r _
  exact measurableSet_le (by fun_prop) measurable_const

theorem volume_smallArcs_le {M Q C ε : ℝ}
    (hM : 0 < M) (hQ : 0 ≤ Q) (hC : 0 ≤ C) (hε : 0 ≤ ε) :
    volume (smallArcs M Q C ε) ≤ ENNReal.ofReal (48 * C^2 * ε * (Q/M)^3) := by
  let F := (Icc 1 ⌊ε * Q⌋₊).filter (fun q : ℕ => (q : ℝ) < ε * Q)
  let b := 48 * C^2 * (Q/M) * Q / M^2
  have hF : (F.card : ℝ) ≤ ε * Q := by
    have hcard : F.card ≤ ⌊ε * Q⌋₊ := by
      refine (card_filter_le _ _).trans ?_
      simp
    exact (show (F.card : ℝ) ≤ (⌊ε * Q⌋₊ : ℕ) by exact_mod_cast hcard).trans
      (Nat.floor_le (mul_nonneg hε hQ))
  unfold smallArcs
  refine (cover F _ b ?_).trans (ENNReal.ofReal_le_ofReal ?_)
  · intro q hq
    have hq' : (0 : ℝ) < q := by
      exact_mod_cast (show 0 < q from (mem_Icc.mp (mem_filter.mp hq).1).1)
    refine (row_volume q (by positivity) (by positivity)).trans ?_
    apply le_of_eq
    congr 1
    unfold b
    field_simp
  · refine (mul_le_mul_of_nonneg_right hF (show 0 ≤ b by unfold b; positivity)).trans ?_
    unfold b
    apply le_of_eq
    field_simp

theorem volume_smallArcs_lt_top {M Q C ε : ℝ}
    (hM : 0 < M) (hQ : 0 ≤ Q) (hC : 0 ≤ C) (hε : 0 ≤ ε) :
    volume (smallArcs M Q C ε) < ⊤ :=
  (volume_smallArcs_le hM hQ hC hε).trans_lt ENNReal.ofReal_lt_top

theorem volumeReal_smallArcs_le {M Q C ε : ℝ}
    (hM : 0 < M) (hQ : 0 ≤ Q) (hC : 0 ≤ C) (hε : 0 ≤ ε) :
    volume.real (smallArcs M Q C ε) ≤ 48 * C^2 * ε * (Q/M)^3 :=
  ENNReal.toReal_le_of_le_ofReal (by positivity) (volume_smallArcs_le hM hQ hC hε)

end

end UVSmall
