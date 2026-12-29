import Mathlib

namespace ArmHits

open Finset

def grid (n U V : ℕ) := (range n).filter fun x => U ∣ x ∧ x ≡ n [MOD V]

-- Each complete period contributes one point. The quotient map is injective
-- on this residue class, so the last incomplete period contributes at most one.
private theorem periods {A : Finset ℕ} {n M r : ℕ} (hr : r < M)
    (ha : ∀ x, x ∈ A ↔ x < n ∧ x % M = r) :
    n / M ≤ A.card ∧ A.card ≤ n / M + 1 := by
  have hm : 0 < M := Nat.zero_lt_of_lt hr
  constructor
  · have hs : (range (n / M)).image (fun i => i * M + r) ⊆ A := by
      intro x hx
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
      apply (ha _).mpr
      have hi' : (i + 1) * M ≤ n :=
        (Nat.le_div_iff_mul_le hm).mp (mem_range.mp hi)
      rw [Nat.add_mul, Nat.one_mul] at hi'
      exact ⟨by omega, by simp [Nat.add_mod, Nat.mod_eq_of_lt hr]⟩
    have hi : Function.Injective (fun i : ℕ => i * M + r) := by
      intro i j h
      exact Nat.eq_of_mul_eq_mul_right hm (Nat.add_right_cancel h)
    simpa only [card_image_of_injective _ hi, card_range] using card_le_card hs
  · have hs : A.image (fun x => x / M) ⊆ range (n / M + 1) := by
      intro y hy
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
      exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right ((ha x).mp hx).1.le))
    have hi : Set.InjOn (fun x => x / M) A := by
      intro x hx y hy h
      change x / M = y / M at h
      have h₁ := Nat.mod_add_div x M
      have h₂ := Nat.mod_add_div y M
      rw [((ha x).mp hx).2, h] at h₁
      rw [((ha y).mp hy).2] at h₂
      exact h₁.symm.trans h₂
    simpa only [card_image_of_injOn hi, card_range] using card_le_card hs

theorem count {n U V : ℕ} (hU : 0 < U) (hV : 0 < V) (hc : Nat.Coprime U V) :
    |((grid n U V).card : ℝ) - (n : ℝ) / ((U : ℝ) * V)| ≤ 1 := by
  let r := Nat.chineseRemainder hc 0 n
  have hr : r.val < U * V := Nat.chineseRemainder_lt_mul hc 0 n hU.ne' hV.ne'
  have hm : 0 < U * V := Nat.mul_pos hU hV
  have hg (x : ℕ) : x ∈ grid n U V ↔ x < n ∧ x % (U * V) = r.val := by
    rw [grid, mem_filter, mem_range, ← Nat.modEq_zero_iff_dvd, ← Nat.mod_eq_of_lt hr]
    refine and_congr_right fun _ => ⟨fun h => Nat.chineseRemainder_modEq_unique hc h.1 h.2, ?_⟩
    intro h
    change x ≡ r.val [MOD U * V] at h
    exact ⟨(h.of_dvd (dvd_mul_right U V)).trans r.prop.1,
      (h.of_dvd (dvd_mul_left V U)).trans r.prop.2⟩
  obtain ⟨hl, hu⟩ := periods hr hg
  have hl' : ((n / (U * V) : ℕ) : ℝ) ≤ (grid n U V).card := by exact_mod_cast hl
  have hu' : ((grid n U V).card : ℝ) ≤ ((n / (U * V) : ℕ) : ℝ) + 1 := by exact_mod_cast hu
  have hq : ((n / (U * V) : ℕ) : ℝ) ≤ (n : ℝ) / (↑(U * V) : ℝ) := Nat.cast_div_le
  have ht : (n : ℝ) / (↑(U * V) : ℝ) < ((n / (U * V) : ℕ) : ℝ) + 1 := by
    rw [div_lt_iff₀ (Nat.cast_pos.mpr hm)]
    exact_mod_cast (Nat.div_lt_iff_lt_mul hm).mp (Nat.lt_succ_self (n / (U * V)))
  rw [← Nat.cast_mul, abs_le]
  constructor <;> linarith only [hl', hu', hq, ht]

end ArmHits

noncomputable section
open Finset

namespace ArmHarm

def D (T Q : ℕ) := (Icc 1 T).filter fun d => Squarefree d ∧ d.Coprime Q

/-- A multiplicative cover transfers harmonic mass, even when factors overlap. -/
theorem cover {ι : Type*} {S U : Finset ℕ} (I : Finset ι) (g : ι → ℕ)
    (h : ∀ x ∈ S, ∃ i ∈ I, ∃ y ∈ U, g i * y = x) :
    (∑ x ∈ S, (1 : ℝ) / x) ≤
      (∑ i ∈ I, (1 : ℝ) / g i) * ∑ y ∈ U, (1 : ℝ) / y := by
  let f : ι × ℕ → ℕ := fun z => g z.1 * z.2
  have hs : S ⊆ (I ×ˢ U).image f := by
    intro x hx
    obtain ⟨i, hi, y, hy, he⟩ := h x hx
    exact mem_image.mpr ⟨(i, y), mem_product.mpr ⟨hi, hy⟩, he⟩
  calc
    _ ≤ ∑ x ∈ (I ×ˢ U).image f, (1 : ℝ) / x :=
      sum_le_sum_of_subset_of_nonneg hs (by intros; positivity)
    _ ≤ ∑ z ∈ I ×ˢ U, (1 : ℝ) / f z :=
      sum_image_le_of_nonneg (by intros; positivity)
    _ = _ := by
      rw [sum_product, sum_mul]
      refine sum_congr rfl fun i _ => ?_
      rw [mul_sum]
      refine sum_congr rfl fun y _ => ?_
      simp only [f, Nat.cast_mul, one_div, mul_inv]

/-- Extracting the maximal square divisor costs a factor at most two. -/
theorem squarefree_mass (T : ℕ) :
    (∑ x ∈ Icc 1 T, (1 : ℝ) / x) ≤ 2 * ∑ x ∈ D T 1, (1 : ℝ) / x := by
  have bound : (∑ i ∈ Icc 1 T, (1 : ℝ) / ↑(i ^ 2)) ≤ 2 := by
    have hi : Icc 1 T = Ioo 0 (T + 1) := by
      ext i
      simp only [mem_Icc, mem_Ioo]
      omega
    rw [hi]
    simpa [one_div] using (sum_Ioo_inv_sq_le (α := ℝ) 0 (T + 1))
  refine le_trans (cover (Icc 1 T) (fun i => i ^ 2) ?_)
    (mul_le_mul_of_nonneg_right bound (by positivity))
  intro x hx
  obtain ⟨hx, hT⟩ := mem_Icc.mp hx
  obtain ⟨y, i, hy, hi, he, hsq⟩ := Nat.sq_mul_squarefree_of_pos hx
  have hyx : y ∣ x := he ▸ dvd_mul_left y (i ^ 2)
  have hix : i ∣ x := he ▸ dvd_trans (dvd_pow_self i (by decide : 2 ≠ 0))
    (dvd_mul_right (i ^ 2) y)
  refine ⟨i, mem_Icc.mpr ⟨hi, (Nat.le_of_dvd hx hix).trans hT⟩, y, ?_, he⟩
  exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hy, (Nat.le_of_dvd hx hyx).trans hT⟩, hsq, by simp⟩

/-- A squarefree number containing the forbidden prime has a unique copy to delete. -/
theorem remove_prime (T Q : ℕ) {p : ℕ} (hp : p.Prime) :
    (∑ x ∈ D T Q, (1 : ℝ) / x) ≤ 2 * ∑ x ∈ D T (Q * p), (1 : ℝ) / x := by
  have bound : (∑ i ∈ ({1, p} : Finset ℕ), (1 : ℝ) / i) ≤ 2 := by
    rw [sum_pair hp.ne_one.symm]
    have hp' : (1 : ℝ) ≤ p := by exact_mod_cast hp.one_lt.le
    have hu : (p : ℝ)⁻¹ ≤ 1 := by
      simpa [one_div] using one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1) hp'
    norm_num
    linarith only [hu]
  refine le_trans (cover ({1, p} : Finset ℕ) (fun i => i) ?_)
    (mul_le_mul_of_nonneg_right bound (by positivity))
  intro x hx
  obtain ⟨hx, hsq, hQ⟩ := mem_filter.mp hx
  by_cases hpx : p ∣ x
  · obtain ⟨y, rfl⟩ := hpx
    obtain ⟨hpos, hle⟩ := mem_Icc.mp hx
    have hy : 0 < y := Nat.pos_of_ne_zero (by rintro rfl; simp at hpos)
    have hyt := (Nat.le_of_dvd hpos (dvd_mul_left y p)).trans hle
    obtain ⟨hcop, _, hys⟩ := Nat.squarefree_mul_iff.mp hsq
    refine ⟨p, by simp, y, mem_filter.mpr ⟨mem_Icc.mpr ⟨hy, hyt⟩, hys, ?_⟩, rfl⟩
    exact Nat.coprime_mul_iff_right.mpr ⟨(Nat.coprime_mul_iff_left.mp hQ).2, hcop.symm⟩
  · refine ⟨1, by simp, x, mem_filter.mpr ⟨hx, hsq, ?_⟩, one_mul x⟩
    exact Nat.coprime_mul_iff_right.mpr ⟨hQ, (hp.coprime_iff_not_dvd.mpr hpx).symm⟩

theorem lower {a b c d T : ℕ} (ha : a.Prime) (hb : b.Prime) (hc : c.Prime)
    (hd : d.Prime) (hT : 2 ≤ T) :
    Real.log T ≤ 64 * ∑ x ∈ D T (a * b * (c * d)), (1 : ℝ) / x := by
  have hlog : Real.log T ≤ ∑ x ∈ Icc 1 T, (1 : ℝ) / x := by
    have hpos : 0 < (T : ℝ) := by exact_mod_cast (by omega : 0 < T)
    refine le_trans (Real.log_le_log hpos (Nat.cast_le.mpr (Nat.le_succ T))) ?_
    simpa only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast,
      one_div] using log_add_one_le_harmonic T
  have h1 := remove_prime T 1 ha
  rw [one_mul] at h1
  have h4 := remove_prime T (a * b * c) hd
  rw [mul_assoc (a * b) c d] at h4
  linarith only [hlog, squarefree_mass T, h1, remove_prime T a hb,
    remove_prime T (a * b) hc, h4, Real.log_nonneg (show (1 : ℝ) ≤ T by
      exact_mod_cast (by omega : 1 ≤ T))]

end ArmHarm

end

noncomputable section

open Finset

namespace ArmRecip

def W (n T A : ℕ) := (Icc 1 T ×ˢ Icc 1 T).filter fun z =>
  z.1.Prime ∧ z.2.Prime ∧ z.1 < z.2 ∧ T < z.1*z.2 ∧
    ((z.1:ℝ)*z.2 ≤ 2*T*(1+Real.log n)^A)

lemma log_two : 1/2 ≤ Real.log 2 ∧ Real.log 2 ≤ 1 :=
  ⟨by linarith [Real.log_two_gt_d9], by linarith [Real.log_two_lt_d9]⟩

lemma cover {x : ℝ} (hx : 1 ≤ x) :
    ∃ k : ℕ, 0 < k ∧ x ≤ (2:ℝ)^k ∧ (k:ℝ) ≤ 2 * Real.log x + 1 := by
  let k := ⌊2 * Real.log x⌋₊ + 1
  have hx' := lt_of_lt_of_le zero_lt_one hx
  refine ⟨k, Nat.succ_pos _, ?_, ?_⟩
  · have h : 2 * Real.log x < k := by
      simpa only [k, Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one (2 * Real.log x)
    rw [← Real.log_le_log_iff hx' (by positivity), Real.log_pow]
    nlinarith [mul_le_mul_of_nonneg_left log_two.1 (Nat.cast_nonneg (α := ℝ) k)]
  · simp only [k, Nat.cast_add, Nat.cast_one, add_le_add_iff_right]
    exact Nat.floor_le (mul_nonneg (by norm_num) (Real.log_nonneg hx))

/-- A dyadic shell has bounded logarithmically weighted prime mass. -/
lemma shell {x : ℝ} (hx : 0 < x) (s : Finset ℕ)
    (hs : ∀ p ∈ s, p.Prime ∧ x < (p:ℝ) ∧ (p:ℝ) ≤ 2*x) :
    ∑ p ∈ s, Real.log p / p ≤ 4 := by
  have hsub : s ⊆ (Ioc 0 ⌊2*x⌋₊).filter Nat.Prime := by
    intro p hp
    obtain ⟨hP, _, hu⟩ := hs p hp
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨hP.pos,
      (Nat.le_floor_iff (by positivity)).mpr hu⟩, hP⟩
  have hθ : ∑ p ∈ s, Real.log p ≤ Chebyshev.theta (2*x) :=
    sum_le_sum_of_subset_of_nonneg hsub fun p hp _ =>
      Real.log_nonneg (by exact_mod_cast (mem_filter.mp hp).2.one_le)
  have h4 : Real.log 4 ≤ 2 := by
    rw [show (4:ℝ) = 2^2 by norm_num, Real.log_pow]
    norm_num
    linarith [log_two.2]
  apply (mul_le_mul_iff_right₀ hx).mp
  rw [mul_sum]
  calc
    _ ≤ ∑ p ∈ s, Real.log p := by
      refine sum_le_sum fun p hp => ?_
      obtain ⟨hP, h, _⟩ := hs p hp
      rw [← mul_div_assoc, div_le_iff₀ (hx.trans h), mul_comm]
      exact mul_le_mul_of_nonneg_left h.le (Real.log_nonneg (by exact_mod_cast hP.one_le))
    _ ≤ Real.log 4 * (2*x) := hθ.trans (Chebyshev.theta_le_log4_mul_x (by positivity))
    _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_right h4 hx.le]

/-- Sum a shell estimate starting from an arbitrary positive scale. -/
lemma dyadic (x : ℝ) (f : ℕ → ℝ) (M : ℕ → ℝ)
    (h : ∀ j : ℕ, ∀ s : Finset ℕ, (∀ p ∈ s, p.Prime ∧
      x*2^j < (p:ℝ) ∧ (p:ℝ) ≤ 2*(x*2^j)) → ∑ p ∈ s, f p ≤ M j)
    (k : ℕ) (s : Finset ℕ)
    (hs : ∀ p ∈ s, p.Prime ∧ x < (p:ℝ) ∧ (p:ℝ) ≤ x*2^k) :
    ∑ p ∈ s, f p ≤ ∑ j ∈ range k, M j := by
  induction k generalizing s with
  | zero =>
    have he : s = ∅ := eq_empty_iff_forall_notMem.mpr fun p hp => by
      have ht := hs p hp
      exact ht.2.1.not_ge (by simpa using ht.2.2)
    simp [he]
  | succ k ih =>
    rw [sum_range_succ, ← sum_filter_add_sum_filter_not s (fun p : ℕ => (p:ℝ) ≤ x*2^k)]
    refine add_le_add (ih _ ?_) (h k _ ?_)
    · intro p hp
      obtain ⟨hp,hu⟩ := mem_filter.mp hp
      exact ⟨(hs _ hp).1, (hs _ hp).2.1, hu⟩
    · intro p hp
      obtain ⟨hp,hl⟩ := mem_filter.mp hp
      refine ⟨(hs _ hp).1, lt_of_not_ge hl, (hs _ hp).2.2.trans_eq ?_⟩
      rw [pow_succ]
      ring

lemma log_mass {x : ℝ} (hx : 0 < x) (k : ℕ) (s : Finset ℕ)
    (hs : ∀ p ∈ s, p.Prime ∧ x < (p:ℝ) ∧ (p:ℝ) ≤ x*2^k) :
    ∑ p ∈ s, Real.log p / p ≤ 4 * k := by
  have h := dyadic x (fun p => Real.log p / p) (fun _ => 4)
    (fun _ => shell (by positivity)) k s hs
  simpa [mul_comm] using h

lemma prime_shell (j : ℕ) (s : Finset ℕ)
    (hs : ∀ p ∈ s, p.Prime ∧ 1*2^j < (p:ℝ) ∧ (p:ℝ) ≤ 2*(1*2^j)) :
    ∑ p ∈ s, (1:ℝ) / p ≤ 16 * ((j:ℝ)+1)⁻¹ := by
  rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), sum_mul]
  calc
    _ ≤ ∑ p ∈ s, 4 * (Real.log p / p) := by
      refine sum_le_sum fun p hp => ?_
      obtain ⟨hP,hl,_⟩ := hs p hp
      have h₁ := Real.log_le_log (by norm_num : (0:ℝ) < 2)
        (show (2:ℝ) ≤ p by exact_mod_cast hP.two_le)
      rw [one_mul] at hl
      have h₂ := Real.log_le_log (by positivity) hl.le
      rw [Real.log_pow] at h₂
      have h₃ := mul_le_mul_of_nonneg_left log_two.1 (Nat.cast_nonneg (α := ℝ) j)
      rw [div_mul_eq_mul_div, one_mul, ← mul_div_assoc]
      exact div_le_div_of_nonneg_right (by linarith [log_two.1]) (Nat.cast_nonneg _)
    _ ≤ 16 := by
      rw [← mul_sum]
      linarith [shell (x := 1*2^j) (by positivity) s hs]

lemma prime_mass (k : ℕ) (s : Finset ℕ)
    (hs : ∀ p ∈ s, p.Prime ∧ (p:ℝ) ≤ 2^k) :
    ∑ p ∈ s, (1:ℝ) / p ≤ 16 * (1 + Real.log k) := by
  have h := dyadic 1 (fun p => 1 / p) (fun j => 16 * ((j:ℝ)+1)⁻¹) prime_shell k s
    (fun p hp => ⟨(hs p hp).1, by exact_mod_cast (hs p hp).1.one_lt,
      by simpa using (hs p hp).2⟩)
  refine h.trans ?_
  rw [← mul_sum]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  simpa [harmonic] using harmonic_le_one_add_log k

/-- Fix the smaller prime. All complementary primes lie above the square
root of the product threshold. This supplies the large logarithm. -/
lemma complement {T u : ℕ} (hT : 0 < T) (hu : 0 < u) (k : ℕ) (s : Finset ℕ)
    (hs : ∀ v ∈ s, v.Prime ∧ u < v ∧ T < u*v ∧ (u:ℝ)*v ≤ (T:ℝ)*2^k) :
    (∑ v ∈ s, (1:ℝ) / ((u:ℝ)*v)) * Real.log T ≤ (1:ℝ) / u * (8*k) := by
  have hu' : 0 < (u:ℝ) := by exact_mod_cast hu
  have hT' : 0 < (T:ℝ) := by exact_mod_cast hT
  have hm := log_mass (div_pos hT' hu') k s (by
    intro v hv
    obtain ⟨hp,_,hl,hh⟩ := hs v hv
    refine ⟨hp, ?_, ?_⟩
    · rw [div_lt_iff₀ hu', mul_comm]
      exact_mod_cast hl
    · rw [div_mul_eq_mul_div, le_div_iff₀ hu', mul_comm]
      exact hh)
  rw [sum_mul]
  calc
    _ ≤ ∑ v ∈ s, (1:ℝ) / u * (2 * (Real.log v / v)) := by
      refine sum_le_sum fun v hv => ?_
      obtain ⟨hp,huv,hl,_⟩ := hs v hv
      have hsq : (T:ℝ) ≤ (v:ℝ)^2 := by
        rw [sq]
        exact_mod_cast hl.le.trans (Nat.mul_le_mul_right _ huv.le)
      have hh := Real.log_le_log hT' hsq
      rw [Real.log_pow, Nat.cast_ofNat] at hh
      calc
        _ = (1:ℝ) / u * (Real.log T / v) := by ring
        _ ≤ _ := by
          rw [← mul_div_assoc (2:ℝ) (Real.log v) (v:ℝ)]
          exact mul_le_mul_of_nonneg_left
            (div_le_div_of_nonneg_right hh (Nat.cast_nonneg _)) (by positivity)
    _ ≤ _ := by
      rw [← mul_sum, ← mul_sum]
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

lemma window_sum (n T A j k : ℕ) (hT : 0 < T) (hj : (T:ℝ) ≤ 2^j)
    (hk : 2 * (1 + Real.log n)^A ≤ (2:ℝ)^k) :
    (∑ z ∈ W n T A, (1:ℝ) / ((z.1:ℝ)*z.2)) * Real.log T ≤
      16 * (1 + Real.log j) * (8*k) := by
  let P := (Icc 1 T).filter Nat.Prime
  have hm := prime_mass j P (by
    intro p hp
    obtain ⟨hp,hpr⟩ := mem_filter.mp hp
    exact ⟨hpr, (Nat.cast_le.mpr (mem_Icc.mp hp).2).trans hj⟩)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hm (by positivity))
  dsimp only [P]
  rw [W, sum_filter, sum_product, sum_filter, sum_mul, sum_mul]
  refine sum_le_sum fun u hu => ?_
  by_cases hp : u.Prime
  · simp only [hp, true_and, ite_true]
    rw [← sum_filter]
    refine complement hT (mem_Icc.mp hu).1 k _ ?_
    intro v hv
    obtain ⟨_, hv, hl, h₁, h₂⟩ := mem_filter.mp hv
    refine ⟨hv,hl,h₁,h₂.trans ?_⟩
    calc
      _ = (T:ℝ) * (2 * (1 + Real.log n)^A) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hk (Nat.cast_nonneg _)
  · simp [hp]

lemma log_scale {n T : ℕ} (hT : 2 ≤ T) (hl : T^16 ≤ n) (hh : n < (T+1)^16) :
    0 < Real.log T ∧ Real.log T ≤ Real.log n ∧
      1 + Real.log n ≤ 34 * Real.log T := by
  have ht : (2:ℝ) ≤ T := by exact_mod_cast hT
  have ht' : (0:ℝ) < T := by linarith
  have ht₁ := (log_two.1.trans (Real.log_le_log (by norm_num) ht))
  have h₁ := Real.log_le_log (x := (T:ℝ)^16) (by positivity)
    (y := (n:ℝ)) (by exact_mod_cast hl)
  have hn : 0 < n := lt_of_lt_of_le (by positivity) hl
  have h₂ := Real.log_le_log (x := (n:ℝ)) (by positivity)
    (y := ((T:ℝ)+1)^16) (by exact_mod_cast hh.le)
  have h₃ := Real.log_le_log (x := (T:ℝ)+1) (by positivity)
    (y := (T:ℝ)^2) (by nlinarith only [ht])
  rw [Real.log_pow, Nat.cast_ofNat] at h₁ h₂ h₃
  exact ⟨by linarith only [ht₁], by linarith only [h₁,ht₁], by linarith only [h₂,h₃,ht₁]⟩

/-- Uniform bound before passing to the limit. -/
lemma window_bound (n T A : ℕ) (hT : 2 ≤ T) (hl : T^16 ≤ n) (hh : n < (T+1)^16)
    (hlarge : 1 ≤ Real.log (1 + Real.log n)) :
    (∑ z ∈ W n T A, (1:ℝ) / ((z.1:ℝ)*z.2)) * (1+Real.log n) ≤
      (34*16*3*8*(3+2*(A:ℝ))) * (Real.log (1 + Real.log n))^2 := by
  let L := 1 + Real.log n
  let S := ∑ z ∈ W n T A, (1:ℝ) / ((z.1:ℝ)*z.2)
  have hS : 0 ≤ S := sum_nonneg fun _ _ => by positivity
  obtain ⟨ht,hlo,hhi⟩ := log_scale hT hl hh
  have hL : 1 ≤ L := le_add_of_nonneg_right (ht.le.trans hlo)
  have hL' : 0 < L := lt_of_lt_of_le zero_lt_one hL
  have hlog : 0 < Real.log L := lt_of_lt_of_le zero_lt_one hlarge
  obtain ⟨j,hj,hj₁,hj₂⟩ := cover (x := (T:ℝ)) (by exact_mod_cast (by omega : 1 ≤ T))
  obtain ⟨k,_,hk₁,hk₂⟩ := cover (x := 2*L^A)
    (one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ hL))
  have hj₃ : 1 + Real.log j ≤ 3 * Real.log L := by
    have he : (j:ℝ) ≤ 2*L := by
      dsimp only [L]
      linarith only [hj₂,hlo]
    have h := Real.log_le_log (Nat.cast_pos.mpr hj) he
    rw [Real.log_mul (by norm_num) hL'.ne'] at h
    change 1 ≤ Real.log L at hlarge
    linarith only [h, hlarge, log_two.2]
  have hk₃ : (k:ℝ) ≤ (3+2*(A:ℝ)) * Real.log L := by
    rw [Real.log_mul (by norm_num) (pow_pos hL' _).ne', Real.log_pow] at hk₂
    change 1 ≤ Real.log L at hlarge
    linarith only [hk₂,hlarge,log_two.2]
  calc
    S * L ≤ S * (34 * Real.log T) := mul_le_mul_of_nonneg_left hhi hS
    _ = 34 * (S * Real.log T) := by ring
    _ ≤ 34 * (16 * (1 + Real.log j) * (8*k)) :=
      mul_le_mul_of_nonneg_left (window_sum n T A j k (by omega) hj₁ hk₁) (by norm_num)
    _ ≤ 34 * (16 * (3 * Real.log L) * (8*((3+2*(A:ℝ)) * Real.log L))) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact mul_le_mul (mul_le_mul_of_nonneg_left hj₃ (by norm_num))
        (mul_le_mul_of_nonneg_left hk₃ (by norm_num)) (by positivity) (by positivity)
    _ = _ := by dsimp only [L]; ring

open Filter in
theorem estimate (A : ℕ) (ε : ℝ) (he : 0 < ε) :
    ∃ N : ℕ, 4 ≤ N ∧ ∀ n T : ℕ, N ≤ n → 2 ≤ T → T^16 ≤ n → n < (T+1)^16 →
      (∑ z ∈ W n T A, (1:ℝ) / ((z.1:ℝ)*z.2)) ^ 2 * (1+Real.log n)^2 ≤ ε * Real.log T := by
  let C : ℝ := 34*16*3*8*(3+2*(A:ℝ))
  have hC : 0 < C := by dsimp only [C]; positivity
  have ht : Tendsto (fun n : ℕ => 1 + Real.log n) atTop atTop := by
    have h := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    exact tendsto_atTop_mono (fun _ => le_add_of_nonneg_left zero_le_one) h
  have hz := (Real.isLittleO_pow_log_id_atTop (n := 4)).bound
    (show 0 < ε / (34*C^2) by positivity)
  obtain ⟨N,hN⟩ := eventually_atTop.mp ((ht.eventually hz).and
    ((Real.tendsto_log_atTop.comp ht).eventually_ge_atTop 1))
  refine ⟨max 4 N, le_max_left _ _, fun n T hn hT hl hh => ?_⟩
  obtain ⟨h₁, h₂⟩ := hN n ((le_max_right _ _).trans hn)
  let L := 1 + Real.log n
  let S := ∑ z ∈ W n T A, (1:ℝ) / ((z.1:ℝ)*z.2)
  obtain ⟨ht',hlo,hhi⟩ := log_scale hT hl hh
  have hL : 0 ≤ L := add_nonneg zero_le_one (ht'.le.trans hlo)
  have hS : 0 ≤ S := sum_nonneg fun _ _ => by positivity
  have hu : S * L ≤ C * (Real.log L)^2 := window_bound _ _ A hT hl hh h₂
  change ‖(Real.log L)^4‖ ≤ ε/(34*C^2) * ‖L‖ at h₁
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity), abs_of_nonneg hL] at h₁
  calc
    S^2 * L^2 = (S*L)^2 := (mul_pow _ _ _).symm
    _ ≤ (C * (Real.log L)^2)^2 := pow_le_pow_left₀ (mul_nonneg hS hL) hu _
    _ = C^2 * (Real.log L)^4 := by ring
    _ ≤ C^2 * (ε/(34*C^2) * L) := mul_le_mul_of_nonneg_left h₁ (sq_nonneg _)
    _ = ε/34 * L := by field_simp
    _ ≤ ε/34 * (34 * Real.log T) := mul_le_mul_of_nonneg_left hhi (by positivity)
    _ = ε * Real.log T := by ring

end ArmRecip
end

noncomputable section
namespace ArmSieve
open Finset ArithmeticFunction

/- Orthogonality of the divisor sums behind the one-dimensional sieve.
Möbius inversion in both variables diagonalizes the matrix of gcds. -/
lemma diagonal {d e : ℕ} (hd : 0 < d) (he : 0 < e) :
    ∑ a ∈ d.divisorsAntidiagonal, ∑ b ∈ e.divisorsAntidiagonal,
      (moebius a.1 : ℝ) * moebius b.1 * a.2.gcd b.2 =
    if d = e then (e.totient : ℝ) else 0 := by
  have inner (x : ℕ) :
      ∑ b ∈ e.divisorsAntidiagonal, (moebius b.1 : ℝ) * x.gcd b.2 =
        if e ∣ x then (e.totient : ℝ) else 0 := by
    refine (sum_eq_iff_sum_mul_moebius_eq (f := fun j => if j ∣ x then (j.totient : ℝ) else 0)
      (g := fun j => (x.gcd j : ℝ))).mp ?_ e he
    intro j hj
    have h : j.divisors.filter (· ∣ x) = (x.gcd j).divisors := by
      ext i
      simp [Nat.mem_divisors, Nat.dvd_gcd_iff, hj.ne', (Nat.gcd_pos_of_pos_right x hj).ne',
        and_comm]
    rw [← sum_filter, h, ← Nat.cast_sum, Nat.sum_totient]
  simp_rw [mul_assoc, ← mul_sum, inner]
  refine (sum_eq_iff_sum_mul_moebius_eq
    (f := fun j => if j = e then (e.totient : ℝ) else 0)
    (g := fun j => if e ∣ j then (e.totient : ℝ) else 0)).mp ?_ d hd
  intro j hj
  simp [Nat.mem_divisors, hj.ne']

def coeff (d : ℕ) (a : ℕ × ℕ) : ℝ :=
  (moebius d : ℝ) / d * moebius a.1 * a.2

lemma coeff_le {d : ℕ} {a : ℕ × ℕ} (h : a ∈ d.divisorsAntidiagonal) :
    |coeff d a| ≤ 1 := by
  have hμ (j : ℕ) : |(moebius j : ℝ)| ≤ 1 := by exact_mod_cast (abs_moebius_le_one (n := j))
  have hd : 0 < d := Nat.pos_of_ne_zero (Nat.mem_divisorsAntidiagonal.mp h).2
  have hle := Nat.le_of_dvd hd (Nat.dvd_of_mem_divisors
    (Nat.snd_mem_divisors_of_mem_antidiagonal h))
  rw [coeff, abs_mul, abs_mul, abs_div, Nat.abs_cast, Nat.abs_cast]
  calc
    _ ≤ (1:ℝ) / d * 1 * d := by gcongr <;> apply hμ
    _ = 1 := by field_simp

def ram (d x : ℕ) : ℝ :=
  ∑ a ∈ d.divisorsAntidiagonal, if a.2 ∣ x then coeff d a else 0

lemma ram_eq {d x : ℕ} (hd : Squarefree d) (hx : d.Coprime x) :
    ram d x = (1:ℝ)/d := by
  rw [ram, sum_eq_single_of_mem (d,1) (by simp [hd.ne_zero])]
  · have sq : (moebius d : ℝ)^2 = 1 := by exact_mod_cast moebius_sq_eq_one_of_squarefree hd
    simp only [coeff, one_dvd, ite_true, Nat.cast_one, mul_one]
    rw [div_mul_eq_mul_div, ← sq, pow_two]
  · intro a ha ne
    apply ite_eq_right
    intro ha'
    have ha1 := Nat.dvd_of_mem_divisors (Nat.snd_mem_divisors_of_mem_antidiagonal ha)
    have t : a.2 = 1 := Nat.eq_one_of_dvd_one (hx.gcd_eq_one ▸ Nat.dvd_gcd ha1 ha')
    have m := (Nat.mem_divisorsAntidiagonal.mp ha).1
    simp only [t, mul_one] at m
    exact ne (Prod.ext m t)

lemma main_bound {d e : ℕ} (hd : Squarefree d) (he : Squarefree e) :
    ∑ a ∈ d.divisorsAntidiagonal, ∑ b ∈ e.divisorsAntidiagonal,
      coeff d a * coeff e b / (a.2.lcm b.2 : ℝ) ≤ if d = e then (1:ℝ)/d else 0 := by
  have dp := Nat.pos_of_ne_zero hd.ne_zero
  have ep := Nat.pos_of_ne_zero he.ne_zero
  trans ((moebius d : ℝ) / d * (moebius e / (e:ℝ))) *
    ∑ a ∈ d.divisorsAntidiagonal, ∑ b ∈ e.divisorsAntidiagonal,
      (moebius a.1 : ℝ) * moebius b.1 * a.2.gcd b.2
  · apply le_of_eq
    simp only [mul_sum]
    refine sum_congr rfl fun a ha => sum_congr rfl fun b hb => ?_
    have ha' := Nat.pos_of_mem_divisors (Nat.snd_mem_divisors_of_mem_antidiagonal ha)
    have hb' := Nat.pos_of_mem_divisors (Nat.snd_mem_divisors_of_mem_antidiagonal hb)
    have l := Nat.lcm_pos ha' hb'
    have h : (a.2.gcd b.2 : ℝ) * (a.2.lcm b.2) = (a.2 : ℝ) * b.2 := by
      exact_mod_cast Nat.gcd_mul_lcm a.2 b.2
    rw [div_eq_iff (by positivity : (a.2.lcm b.2 : ℝ) ≠ 0)]
    unfold coeff
    linear_combination -(moebius d / (d:ℝ) * (moebius e / (e:ℝ)) *
      ((moebius a.1 : ℝ) * moebius b.1)) * h
  rw [diagonal dp ep]
  split
  · subst e
    have sq : (moebius d : ℝ)^2 = 1 := by exact_mod_cast moebius_sq_eq_one_of_squarefree hd
    rw [← pow_two, div_pow, sq]
    field_simp
    exact_mod_cast Nat.totient_le d
  · simp

open ArmHits

/- Testing two divisors of the sieve level retains a single progression,
with the same endpoint error. -/
lemma joint {n U V a b : ℕ} (hu : 0 < U) (hv : 0 < V) (hc : U.Coprime V)
    (ha : 0 < a) (hb : 0 < b) (ca : a.Coprime (U*V)) (cb : b.Coprime (U*V)) :
    |(((grid n U V).filter fun x => a ∣ x ∧ b ∣ x).card : ℝ) -
      (n:ℝ)/((U:ℝ)*V)/(a.lcm b : ℝ)| ≤ 1 := by
  have co : (a.lcm b).Coprime (U*V) :=
    (ca.mul_left cb).coprime_dvd_left (Nat.lcm_dvd (dvd_mul_right _ _) (dvd_mul_left _ _))
  obtain ⟨cl,cr⟩ := Nat.coprime_mul_iff_right.mp co
  have e : (grid n U V).filter (fun x => a ∣ x ∧ b ∣ x) =
      grid n ((a.lcm b)*U) V := by
    ext x
    simp only [grid, mem_filter]
    constructor
    · rintro ⟨⟨h,t,w⟩,u,v⟩
      exact ⟨h,cl.mul_dvd_of_dvd_of_dvd (Nat.lcm_dvd u v) t,w⟩
    · rintro ⟨h,t,w⟩
      exact ⟨⟨h,dvd_trans (dvd_mul_left _ _) t,w⟩,
        Nat.lcm_dvd_iff.mp (dvd_trans (dvd_mul_right _ _) t)⟩
  rw [e]
  have w := ArmHits.count (n := n) (Nat.mul_pos (Nat.lcm_pos ha hb) hu) hv (cr.mul_left hc)
  rw [Nat.cast_mul] at w
  convert w using 1
  ring_nf

lemma one_pair {n U V d e : ℕ} (hu : 0 < U) (hv : 0 < V) (hc : U.Coprime V)
    (hd : d.Coprime (U*V)) (he : e.Coprime (U*V)) (a b : ℕ × ℕ)
    (ha : a ∈ d.divisorsAntidiagonal) (hb : b ∈ e.divisorsAntidiagonal) :
    (∑ x ∈ grid n U V, (if a.2 ∣ x then coeff d a else 0) *
      (if b.2 ∣ x then coeff e b else 0)) ≤
    (n:ℝ)/((U:ℝ)*V) * (coeff d a * coeff e b / (a.2.lcm b.2 : ℝ)) + 1 := by
  have da := Nat.snd_mem_divisors_of_mem_antidiagonal ha
  have db := Nat.snd_mem_divisors_of_mem_antidiagonal hb
  have j := joint (n := n) hu hv hc (Nat.pos_of_mem_divisors da) (Nat.pos_of_mem_divisors db)
    (hd.coprime_dvd_left (Nat.dvd_of_mem_divisors da))
    (he.coprime_dvd_left (Nat.dvd_of_mem_divisors db))
  have eq (x : ℕ) : (if a.2 ∣ x then coeff d a else 0) * (if b.2 ∣ x then coeff e b else 0) =
      if a.2 ∣ x ∧ b.2 ∣ x then coeff d a * coeff e b else 0 := by
    by_cases k : a.2 ∣ x <;> by_cases l : b.2 ∣ x <;> simp [k,l]
  simp_rw [eq]
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  have h := mul_le_mul j (mul_le_mul (coeff_le ha) (coeff_le hb) (by positivity)
    (by positivity)) (by positivity) (by positivity)
  rw [← abs_mul, ← abs_mul, one_mul, one_mul] at h
  simp only [div_eq_mul_inv] at h ⊢
  linarith only [(abs_le.mp h).2]

lemma covariance {n U V d e : ℕ} (hu : 0 < U) (hv : 0 < V) (hc : U.Coprime V)
    (hd : d.Coprime (U*V)) (he : e.Coprime (U*V)) (sd : Squarefree d) (se : Squarefree e) :
    ∑ x ∈ grid n U V, ram d x * ram e x ≤
    (n:ℝ)/((U:ℝ)*V) * (if d = e then (1:ℝ)/d else 0) + (d:ℝ)*e := by
  trans (∑ a ∈ d.divisorsAntidiagonal, ∑ b ∈ e.divisorsAntidiagonal,
    ((n:ℝ)/((U:ℝ)*V) * (coeff d a * coeff e b / (a.2.lcm b.2 : ℝ)) + 1))
  · simp only [ram, sum_mul]
    simp only [mul_sum]
    rw [sum_comm]
    refine sum_le_sum fun a ha => ?_
    rw [sum_comm]
    exact sum_le_sum fun b hb => one_pair hu hv hc hd he a b ha hb
  simp only [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul, mul_one]
  refine add_le_add (mul_le_mul_of_nonneg_left (main_bound sd se) (by positivity)) ?_
  rw [← Nat.map_div_left_divisors, ← Nat.map_div_left_divisors, card_map, card_map]
  gcongr <;> exact Nat.card_divisors_le_self _

lemma ram_bound {n U V T : ℕ} (hu : 0 < U) (hv : 0 < V) (hc : U.Coprime V)
    (D : Finset ℕ) (hd : ∀ d ∈ D, (1 ≤ d ∧ d ≤ T) ∧ Squarefree d ∧ d.Coprime (U*V)) :
    ∑ x ∈ grid n U V, (∑ d ∈ D, ram d x)^2 ≤
      (n:ℝ) / ((U:ℝ)*V) * (∑ d ∈ D, (1:ℝ)/d) + (T:ℝ)^4 := by
  have dc : D.card ≤ T := by
    simpa using card_le_card (show D ⊆ Icc 1 T from fun d h => mem_Icc.mpr (hd d h).1)
  trans ∑ d ∈ D, ∑ e ∈ D,
    ((n:ℝ)/((U:ℝ)*V) * (if d = e then (1:ℝ)/d else 0) + (T:ℝ)*T)
  · simp only [sq, sum_mul]
    simp only [mul_sum]
    rw [sum_comm]
    refine sum_le_sum fun d d' => ?_
    rw [sum_comm]
    refine sum_le_sum fun e e' => ?_
    obtain ⟨⟨_,dl⟩,sd,dc'⟩ := hd d d'
    obtain ⟨⟨_,el⟩,se,ec⟩ := hd e e'
    exact le_trans (covariance hu hv hc dc' ec sd se) (add_le_add le_rfl (by gcongr))
  simp only [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
  refine add_le_add (le_of_eq ?_) ?_
  · congr 1
    exact sum_congr rfl fun d h => by simp [h]
  · calc
      _ ≤ (T:ℝ)*(T*(T*T)) := by gcongr
      _ = _ := by ring

theorem sieve {n U V T : ℕ} (hu : 0 < U) (hv : 0 < V) (hc : U.Coprime V)
    (size : T^4 * (U * V) ≤ n) (D : Finset ℕ) (one : 1 ∈ D)
    (hd : ∀ d ∈ D, (1 ≤ d ∧ d ≤ T) ∧ Squarefree d ∧ d.Coprime (U*V))
    (X : Finset ℕ) (sub : X ⊆ grid n U V)
    (rough : ∀ x ∈ X, ∀ d ∈ D, d.Coprime x) :
    (X.card:ℝ) * (∑ d ∈ D, (1:ℝ)/d) ≤ 2 * ((n:ℝ) / ((U:ℝ)*V)) := by
  let H := ∑ d ∈ D, (1:ℝ)/d
  have h1 : 1 ≤ H := by
    simpa [H] using single_le_sum (f := fun d : ℕ => (1:ℝ)/d) (fun _ _ => by positivity) one
  have ht : (T:ℝ)^4 ≤ (n:ℝ) / ((U:ℝ)*V) := by
    rw [le_div_iff₀ (by positivity : 0 < (U:ℝ)*V)]
    exact_mod_cast size
  apply le_of_mul_le_mul_right _ (show 0 < H by linarith)
  calc
    _ = ∑ x ∈ X, (∑ d ∈ D, ram d x)^2 := by
      trans ∑ _x ∈ X, H^2
      · rw [sum_const, nsmul_eq_mul, pow_two, ← mul_assoc]
      · refine sum_congr rfl fun x h => ?_
        exact congrArg (· ^ 2) (sum_congr rfl fun d h' =>
          (ram_eq (hd d h').2.1 (rough x h d h')).symm)
    _ ≤ ∑ x ∈ grid n U V, (∑ d ∈ D, ram d x)^2 :=
      sum_le_sum_of_subset_of_nonneg sub fun _ _ _ => sq_nonneg _
    _ ≤ _ := by
      refine le_trans (ram_bound hu hv hc D hd) ?_
      have hm := ht.trans (le_mul_of_one_le_right (by positivity) h1)
      change _ + _ ≤ 2 * _ * H
      linarith

end ArmSieve
end

noncomputable section
namespace ArmColors
open Finset ArmHits ArmRecip

abbrev Edge := ((ℕ × ℕ) × (ℕ × ℕ))

def sig (n u : ℕ) := (Icc 1 n).filter fun d => d^16 ≤ n ∧ d ∣ u
def level (n : ℕ) := ((Icc 1 n).filter fun j => j^16 ≤ n).card
def col (n : ℕ) (e : Edge) := (sig n e.1.1, sig n e.1.2)
def coord (e : Edge) := e.1.1 * e.2.1
def code (s : ℕ × ℕ) : Finset ℕ := {1,s.1,s.2}
def prod2 (s : ℕ × ℕ) := s.1 * s.2
def fiber (n : ℕ) (F : Finset Edge) (s t : ℕ × ℕ) := F.filter fun e => col n e = (code s, code t)
def pair (s : ℕ × ℕ) := s.1.Prime ∧ s.2.Prime ∧ s.1 < s.2

structure Scale (n T : ℕ) : Prop where
  big : 2 ≤ T
  lo : T^16 ≤ n
  hi : n < (T+1)^16

lemma scale {n : ℕ} (hn : 2^16 ≤ n) : Scale n (level n) := by
  let S := (Icc 1 n).filter fun j => j^16 ≤ n
  have c (x : ℕ) (h : x^16 ≤ n) : x ≤ S.card := by
    have sub : Icc 1 x ⊆ S := by
      intro i hi
      obtain ⟨hi,hl⟩ := mem_Icc.mp hi
      have hi' := (Nat.pow_le_pow_left hl 16).trans h
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hi, (Nat.le_self_pow (by decide : 16 ≠ 0) i).trans hi'⟩,hi'⟩
    simpa using card_le_card sub
  have h2 := c 2 hn
  refine ⟨h2, ?_, lt_of_not_ge (fun h => (Nat.not_succ_le_self S.card) (c _ h))⟩
  by_contra! hb
  have sub : S ⊆ Icc 1 (S.card-1) := by
    intro i hi
    obtain ⟨hi,hp⟩ := mem_filter.mp hi
    refine mem_Icc.mpr ⟨(mem_Icc.mp hi).1, Nat.le_sub_one_of_lt ?_⟩
    exact lt_of_not_ge fun hh => hb.not_ge ((Nat.pow_le_pow_left hh 16).trans hp)
  have h : S.card ≤ S.card - 1 := by simpa using card_le_card sub
  omega

variable {n T : ℕ} {e f : Edge} {s t : ℕ × ℕ}

lemma Scale.mem (sc : Scale n T) {x d : ℕ} :
    d ∈ sig n x ↔ 1 ≤ d ∧ d ≤ T ∧ d ∣ x := by
  simp only [sig,mem_filter,mem_Icc]
  constructor
  · rintro ⟨⟨h,_⟩,d16,w⟩
    exact ⟨h,le_of_not_gt fun hh => sc.hi.not_ge ((Nat.pow_le_pow_left hh 16).trans d16),w⟩
  · rintro ⟨h,le,w⟩
    have p := (Nat.pow_le_pow_left le 16).trans sc.lo
    exact ⟨⟨h,(Nat.le_self_pow (by decide : 16 ≠ 0) d).trans p⟩,p,w⟩

lemma Scale.above (sc : Scale n T) {p : ℕ} (h : n < p^2) : T < p := by
  by_contra! le
  have ht := sc.big
  exact h.not_ge (((Nat.pow_le_pow_left le 2).trans
    (Nat.pow_le_pow_right (by omega : 0 < T) (by decide : 2 ≤ 16))).trans sc.lo)

structure Raw (n : ℕ) (e : Edge) : Prop where
  left : 0 < e.1.1
  right : 0 < e.1.2
  balance : e.1.1 * e.2.1 + e.1.2 * e.2.2 = n
  p : e.2.1.Prime
  q : e.2.2.Prime
  pbig : n < e.2.1^2
  qbig : n < e.2.2^2

lemma unique_factor {u v p q : ℕ} (hu : 0 < u) (hp : p.Prime) (hq : q.Prime)
    (big : n < p^2) (bq : n < q^2) (h : u*p ≤ n) (eq : u*p = v*q) : (u,p) = (v,q) := by
  have hlt : n < p*q := by
    rcases le_total p q with e|e
    · exact big.trans_le (by rw [sq]; gcongr)
    · exact bq.trans_le (by rw [sq]; gcongr)
  have t : p ∣ v*q := eq ▸ dvd_mul_left p u
  rcases hp.dvd_mul.mp t with d|d
  · have vp := Nat.pos_of_ne_zero (left_ne_zero_of_mul (eq ▸ (Nat.mul_pos hu hp.pos).ne'))
    have h' := Nat.mul_le_mul_right q (Nat.le_of_dvd vp d)
    exact (hlt.not_ge (h'.trans (eq ▸ h))).elim
  · have pp := (Nat.prime_dvd_prime_iff_eq hp hq).mp d
    subst q
    exact Prod.ext (Nat.eq_of_mul_eq_mul_right hp.pos eq) rfl

lemma Raw.coord_lt (h : Raw n e) : coord e < n :=
  h.balance ▸ Nat.lt_add_of_pos_right (Nat.mul_pos h.right h.q.pos)

lemma raw_inj (h : Raw n e) (k : Raw n f) (same : coord e = coord f) : e = f := by
  have a := unique_factor h.left h.p k.p h.pbig k.pbig h.coord_lt.le same
  have b : e.1.2 * e.2.2 = f.1.2 * f.2.2 := by
    change e.1.1 * e.2.1 = f.1.1 * f.2.1 at same
    exact Nat.add_left_cancel (show f.1.1*f.2.1 + _ = _ from
      (congrArg (· + e.1.2 * e.2.2) same.symm).trans (h.balance.trans k.balance.symm))
  have c := unique_factor h.right h.q k.q h.qbig k.qbig
    (h.balance ▸ Nat.le_add_left _ _) b
  have aa := Prod.mk.inj a
  have cc := Prod.mk.inj c
  exact Prod.ext (Prod.ext aa.1 cc.1) (Prod.ext aa.2 cc.2)

/- Only a negative cofactor in a matching row is needed. Neither the
opposite arm nor the value of the truncated Möbius sums is used. -/
def Center (n : ℕ) (e : Edge) :=
  Raw n e ∧ (∃ s, pair s ∧ sig n e.1.1 = code s) ∧
    (∃ t, pair t ∧ sig n e.1.2 = code t) ∧
    ∃ f, Raw n f ∧ sig n f.1.1 = sig n e.1.1 ∧ sig n f.1.2 = {1}

structure Record (T : ℕ) (s : ℕ × ℕ) : Prop where
  same : pair s
  u : s.1 ≤ T
  v : s.2 ≤ T
  large : T < prod2 s

lemma pair.data (sc : Scale n T) (ps : pair s) {x : ℕ} (hx : sig n x = code s) :
    Record T s ∧ prod2 s ∣ x := by
  obtain ⟨u,v,w⟩ := ps
  have a := sc.mem.mp (show s.1 ∈ sig n x by rw [hx]; simp [code])
  have b := sc.mem.mp (show s.2 ∈ sig n x by rw [hx]; simp [code])
  have hc := u.coprime_iff_not_dvd.mpr (mt (Nat.prime_dvd_prime_iff_eq u v).mp w.ne)
  have dv : prod2 s ∣ x := hc.mul_dvd_of_dvd_of_dvd a.2.2 b.2.2
  refine ⟨⟨⟨u,v,w⟩,a.2.1,b.2.1,?_⟩,dv⟩
  by_contra! h
  have lt : s.2 < prod2 s := by
    simpa only [prod2, one_mul] using Nat.mul_lt_mul_of_pos_right u.one_lt v.pos
  have p := sc.mem.mpr (show 1 ≤ prod2 s ∧ prod2 s ≤ T ∧ prod2 s ∣ x from
    ⟨Nat.mul_pos u.pos v.pos,h,dv⟩)
  rw [hx] at p
  have := u.one_lt
  simp only [code, mem_insert, mem_singleton] at p
  omega

lemma Record.small {p : ℕ} (r : Record T s) (hp : p.Prime) (d : p ∣ prod2 s) : p ≤ T := by
  rcases hp.dvd_mul.mp d with w|w
  · exact (Nat.le_of_dvd r.same.1.pos w).trans r.u
  · exact (Nat.le_of_dvd r.same.2.1.pos w).trans r.v

lemma separate (sc : Scale n T) (h : Center n e) (r : Record T s) (a : prod2 s ∣ e.1.1)
    (b : prod2 t ∣ e.1.2) : (prod2 s).Coprime (prod2 t) := by
  obtain ⟨w,_,_,f,hf,f1,f2⟩ := h
  apply Nat.coprime_of_dvd
  intro p hp u v
  have pT := r.small hp u
  have d : p ∣ n := w.balance ▸ dvd_add
    (dvd_mul_of_dvd_left (dvd_trans u a) _) (dvd_mul_of_dvd_left (dvd_trans v b) _)
  have h1 : p ∈ sig n f.1.1 := f1.symm ▸ sc.mem.mpr ⟨hp.pos,pT,dvd_trans u a⟩
  have left := dvd_mul_of_dvd_left (sc.mem.mp h1).2.2 f.2.1
  have dq : p ∣ f.1.2 * f.2.2 := (Nat.dvd_add_iff_right left).mpr (hf.balance.symm ▸ d)
  rcases hp.dvd_mul.mp dq with z|z
  · have h2 : p ∈ sig n f.1.2 := sc.mem.mpr ⟨hp.pos,pT,z⟩
    rw [f2, mem_singleton] at h2
    exact hp.ne_one h2
  · exact (Nat.prime_dvd_prime_iff_eq hp hf.q).mp z |>.not_lt (pT.trans_lt (sc.above hf.qbig))

lemma rough_left (sc : Scale n T) (h : Raw n e) (hs : sig n e.1.1 = code s)
    {d : ℕ} (hd : 1 ≤ d ∧ d ≤ T) (hc : d.Coprime (prod2 s * prod2 t)) :
    d.Coprime (coord e) := by
  apply Nat.coprime_of_dvd
  intro p hp u v
  have pT := (Nat.le_of_dvd hd.1 u).trans hd.2
  rcases hp.dvd_mul.mp v with z|z
  · have hh := sc.mem.mpr (show 1 ≤ p ∧ p ≤ T ∧ p ∣ e.1.1 from ⟨hp.pos,pT,z⟩)
    rw [hs] at hh
    have hdv : p ∣ prod2 s := by
      simp only [code, mem_insert, mem_singleton, hp.ne_one, false_or] at hh
      exact hh.elim (fun w => w.symm ▸ dvd_mul_right _ _) (fun w => w.symm ▸ dvd_mul_left _ _)
    exact hp.coprime_iff_not_dvd.mp (hc.coprime_dvd_left u) (dvd_mul_of_dvd_left hdv _)
  · exact (Nat.prime_dvd_prime_iff_eq hp h.p).mp z |>.not_lt (pT.trans_lt (sc.above h.pbig))

lemma Raw.sub_grid (h : Raw n e) {U V : ℕ} (a : U ∣ e.1.1) (b : V ∣ e.1.2) :
    coord e ∈ grid n U V := by
  refine mem_filter.mpr ⟨mem_range.mpr h.coord_lt, dvd_mul_of_dvd_left a _, ?_⟩
  have z : e.1.2 * e.2.2 ≡ 0 [MOD V] := Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left b _)
  rw [← h.balance]
  exact (Nat.add_zero (coord e)) ▸ (Nat.ModEq.refl (coord e)).add z.symm

lemma Record.pos (r : Record T s) : 0 < prod2 s := Nat.mul_pos r.same.1.pos r.same.2.1.pos

lemma Record.le (r : Record T s) : prod2 s ≤ T*T := Nat.mul_le_mul r.u r.v

variable {F : Finset Edge}

lemma fiber_parts (sc : Scale n T) (ps : pair s) (pt : pair t)
    (h : e ∈ fiber n F s t) :
    Record T s ∧ Record T t ∧ prod2 s ∣ e.1.1 ∧ prod2 t ∣ e.1.2 := by
  have he := Prod.mk.inj (show (sig n e.1.1, sig n e.1.2) = (code s,code t) from
    (mem_filter.mp h).2)
  obtain ⟨r,a⟩ := ps.data sc he.1
  obtain ⟨z,b⟩ := pt.data sc he.2
  exact ⟨r,z,a,b⟩

/- A common color forces the coordinate into a single progression.
The crude cardinal bound detects heavy colors. The sharper bound sums
them using the missing small divisors. -/
lemma fiber_count (sc : Scale n T) (hf : ∀ e ∈ F, Center n e) (ps : pair s) (pt : pair t) :
    ((fiber n F s t).card : ℝ) * ((prod2 s : ℝ)*prod2 t) ≤ 2*n ∧
    ((fiber n F s t).card : ℝ) * Real.log T ≤
      128 * n * ((1:ℝ)/prod2 s) * ((1:ℝ)/prod2 t) := by
  by_cases h : (fiber n F s t).Nonempty
  swap
  · rw [not_nonempty_iff_eq_empty.mp h, card_empty, Nat.cast_zero, zero_mul, zero_mul]
    constructor <;> positivity
  obtain ⟨e,he⟩ := h
  have raw (x : Edge) (hx : x ∈ fiber n F s t) := (hf x (mem_filter.mp hx).1).1
  obtain ⟨r,z,a,b⟩ := fiber_parts sc ps pt he
  have cp := separate sc (hf e (mem_filter.mp he).1) r a b
  let X := (fiber n F s t).image coord
  have hs : X ⊆ grid n (prod2 s) (prod2 t) := by
    intro x h
    obtain ⟨y,hy,rfl⟩ := mem_image.mp h
    obtain ⟨_,_,u,v⟩ := fiber_parts sc ps pt hy
    exact (raw y hy).sub_grid u v
  have eq : X.card = (fiber n F s t).card := card_image_of_injOn
    (fun x hx y hy h => raw_inj (raw x hx) (raw y hy) h)
  have size : T^4 * (prod2 s * prod2 t) ≤ n := by
    have ht := sc.big
    calc
      _ ≤ T^4 * ((T*T)*(T*T)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul r.le z.le)
      _ = T^8 := by ring
      _ ≤ T^16 := Nat.pow_le_pow_right (by omega) (by decide)
      _ ≤ n := sc.lo
  have u := r.pos
  have v := z.pos
  have ht := sc.big
  rw [← eq]
  constructor
  · have h0 : prod2 s * prod2 t ≤ n :=
      (Nat.le_mul_of_pos_left _ (by positivity : 0 < T^4)).trans size
    have h1 : (1:ℝ) ≤ (n:ℝ)/((prod2 s:ℝ)*prod2 t) := by
      rw [le_div_iff₀ (by positivity), one_mul]
      exact_mod_cast h0
    have h2 := (abs_le.mp (ArmHits.count (n := n) u v cp)).2
    have h3 : (X.card:ℝ) ≤ (grid n (prod2 s) (prod2 t)).card := by
      exact_mod_cast card_le_card hs
    rw [← le_div_iff₀ (by positivity), mul_div_assoc]
    linarith
  · let D := ArmHarm.D T (prod2 s * prod2 t)
    have one : 1 ∈ D := mem_filter.mpr ⟨mem_Icc.mpr ⟨le_rfl, by omega⟩,
      squarefree_one, Nat.coprime_one_left _⟩
    have dh (d) (h : d ∈ D) :
        (1 ≤ d ∧ d ≤ T) ∧ Squarefree d ∧ d.Coprime (prod2 s * prod2 t) :=
      ⟨mem_Icc.mp (mem_filter.mp h).1, (mem_filter.mp h).2⟩
    have rough (x) (hx : x ∈ X) (d) (hd : d ∈ D) : Nat.Coprime d x := by
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
      have col' : (sig n y.1.1, sig n y.1.2) = (code s,code t) := (mem_filter.mp hy).2
      exact rough_left sc (raw y hy) (Prod.mk.inj col').1 (dh d hd).1 (dh d hd).2.2
    have h0 : Real.log T ≤ 64 * ∑ d ∈ D, (1:ℝ)/d :=
      ArmHarm.lower ps.1 ps.2.1 pt.1 pt.2.1 sc.big
    have h1 := ArmSieve.sieve u v cp size D one dh X hs rough
    calc
      _ ≤ (X.card:ℝ) * (64 * ∑ d ∈ D, (1:ℝ)/d) :=
        mul_le_mul_of_nonneg_left h0 (by positivity)
      _ ≤ 128 * ((n:ℝ)/((prod2 s:ℝ)*prod2 t)) := by linarith
      _ = _ := by ring

def bad (n T A : ℕ) (F : Finset Edge) := F.filter fun e =>
  (n:ℝ) < ((F.filter fun x => col n x = col n e).card:ℝ) * T^2 * (1+Real.log n)^A

lemma captures {A : ℕ} (sc : Scale n T) (hf : ∀ e ∈ F, Center n e) :
    bad n T A F ⊆ ((W n T A) ×ˢ (W n T A)).biUnion (fun z => fiber n F z.1 z.2) := by
  intro e h
  obtain ⟨he,hh⟩ := mem_filter.mp h
  obtain ⟨_,⟨s,ps,hs⟩,⟨t,pt,ht⟩,_⟩ := hf e he
  have hec : col n e = (code s,code t) := Prod.ext hs ht
  have mem : e ∈ fiber n F s t := mem_filter.mpr ⟨he,hec⟩
  obtain ⟨r,z,_,_⟩ := fiber_parts sc ps pt mem
  have bound := (fiber_count sc hf ps pt).1
  rw [hec] at hh
  let H := ((fiber n F s t).card:ℝ)
  change (n:ℝ) < H * T^2 * (1+Real.log n)^A at hh
  have hH : 0 < H := Nat.cast_pos.mpr (card_pos.mpr ⟨e,mem⟩)
  have hT : 0 < (T:ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le (by decide) sc.big)
  have enters (u v : ℕ × ℕ) (ru : Record T u) (rv : Record T v)
      (h : H * ((prod2 u:ℝ)*prod2 v) ≤ 2*n) : u ∈ W n T A := by
    refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_Icc.mpr ⟨ru.same.1.pos,ru.u⟩,
      mem_Icc.mpr ⟨ru.same.2.1.pos,ru.v⟩⟩,ru.same.1,ru.same.2.1,ru.same.2.2,ru.large,?_⟩
    rw [← Nat.cast_mul]
    have le : (T:ℝ) ≤ prod2 v := by exact_mod_cast rv.large.le
    apply le_of_mul_le_mul_left _ (mul_pos hH hT)
    calc
      _ = H * ((prod2 u:ℝ)*T) := by unfold prod2; ring
      _ ≤ H * ((prod2 u:ℝ)*prod2 v) := by gcongr
      _ ≤ 2*n := h
      _ ≤ 2 * (H * T^2 * (1+Real.log n)^A) := mul_le_mul_of_nonneg_left hh.le (by norm_num)
      _ = _ := by ring
  exact mem_biUnion.mpr ⟨(s,t),mem_product.mpr ⟨enters s t r z bound,
    enters t s z r (by rwa [mul_comm (prod2 t : ℝ)])⟩,mem⟩

lemma sum_bad {A : ℕ} (sc : Scale n T) (hf : ∀ e ∈ F, Center n e) :
    ((bad n T A F).card:ℝ) * Real.log T ≤
    128 * n * (∑ z ∈ W n T A, (1:ℝ)/((z.1:ℝ)*z.2))^2 := by
  have ht : 1 ≤ (T:ℝ) := by exact_mod_cast le_trans (by decide : 1 ≤ 2) sc.big
  have cnt := (card_le_card (captures (A := A) sc hf)).trans card_biUnion_le
  have p (z : ℕ × ℕ) (h : z ∈ W n T A) : pair z :=
    ⟨(mem_filter.mp h).2.1, (mem_filter.mp h).2.2.1, (mem_filter.mp h).2.2.2.1⟩
  calc
    _ ≤ (∑ z ∈ W n T A ×ˢ W n T A, ((fiber n F z.1 z.2).card:ℝ)) * Real.log T :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast cnt) (Real.log_nonneg ht)
    _ = ∑ z ∈ W n T A ×ˢ W n T A, ((fiber n F z.1 z.2).card:ℝ) * Real.log T := sum_mul ..
    _ ≤ ∑ z ∈ W n T A ×ˢ W n T A, 128 * n * ((1:ℝ)/prod2 z.1) * ((1:ℝ)/prod2 z.2) := by
      refine sum_le_sum fun z hz => ?_
      obtain ⟨u,v⟩ := mem_product.mp hz
      exact (fiber_count sc hf (p _ u) (p _ v)).2
    _ = _ := by
      rw [sum_product, sq, ← mul_assoc, mul_sum]
      refine sum_congr rfl fun z _ => ?_
      simp only [← mul_sum,prod2,Nat.cast_mul]
      ring

theorem bound (A : ℕ) (ε : ℝ) (he : 0 < ε) :
    ∃ N : ℕ, 4 ≤ N ∧ ∀ n : ℕ, N ≤ n → ∀ F : Finset Edge, (∀ e ∈ F, Center n e) →
      ((bad n (level n) A F).card:ℝ) ≤ ε*n/(1+Real.log n)^2 := by
  obtain ⟨B,hB,h⟩ := estimate A (ε/128) (by positivity)
  refine ⟨max B (2^16), hB.trans (le_max_left ..), ?_⟩
  intro n hn F hf
  obtain ⟨hn',hn2⟩ := max_le_iff.mp hn
  have sc := scale hn2
  have k := h n (level n) hn' sc.big sc.lo sc.hi
  have lg : 0 < Real.log (level n) := Real.log_pos (by exact_mod_cast sc.big)
  have ln : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
  rw [le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ lg
  calc
    _ = (((bad n (level n) A F).card:ℝ) * Real.log (level n)) * (1+Real.log n)^2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (sum_bad (A := A) sc hf) (sq_nonneg _)
    _ ≤ 128 * (n:ℝ) * (ε/128 * Real.log (level n)) := by
      rw [mul_assoc (128 * (n:ℝ))]
      exact mul_le_mul_of_nonneg_left k (by positivity)
    _ = _ := by ring

end ArmColors
end

theorem Conjectures.TriangleLogSaving.Em03 : (open scoped Classical in
∀ A : ℕ, ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, 4 ≤ N ∧ ∀ n : ℕ, N ≤ n → Even n →
let L := 1 + Real.log n
let m := ⌊(n:ℝ)/L^12⌋₊
let J := Finset.Icc 1 n
let E := ((J ×ˢ J) ×ˢ (J ×ˢ J)).filter fun e =>
  let a := e.1.1
  let b := e.1.2
  let p := e.2.1
  let q := e.2.2
  a*p+b*q = n ∧ p ≠ q ∧ p.Prime ∧ q.Prime ∧ n < p^2 ∧ n < q^2 ∧
  m < a*p ∧ a*p+m < n ∧ n < a^4 ∧ b^3 ≤ n ∧
  (a:ℝ)*Real.exp (L^(3/50:ℝ)) < b
let c := fun a : ℕ => -(∑ d ∈ (Finset.Icc 1 a).filter (fun d => d ∣ a ∧ d^16 ≤ n),
  (ArithmeticFunction.moebius d : ℝ))
let sig := fun u : ℕ => (Finset.Icc 1 n).filter fun d => d^16 ≤ n ∧ d ∣ u
let sr := fun e : ((ℕ × ℕ) × (ℕ × ℕ)) => (e.2.1, sig e.1.1)
let sc := fun e : ((ℕ × ℕ) × (ℕ × ℕ)) => (e.2.2, sig e.1.2)
let pos := fun x : ℕ => c x = 1 ∧ ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ sig x = {1,u,v}
let neg := fun x : ℕ => c x = -1 ∧ sig x = {1}
let allowed := fun e : ((ℕ × ℕ) × (ℕ × ℕ)) => e ∈ E ∧ Odd e.1.1 ∧ Odd e.1.2 ∧
 (pos e.1.1 ∨ neg e.1.1) ∧ (pos e.1.2 ∨ neg e.1.2)
let pick := fun (H : Finset ((ℕ × ℕ) × (ℕ × ℕ))) (f : ((ℕ × ℕ) × (ℕ × ℕ)) → Prop) =>
 @Finset.filter _ f (fun _ => Classical.propDecidable _) H
let H := pick E allowed
let pp := pick H fun e => pos e.1.1 ∧ pos e.1.2
let pn := pick H fun e => pos e.1.1 ∧ neg e.1.2
let np := pick H fun e => neg e.1.1 ∧ pos e.1.2
let dr := fun (A : (Finset ((ℕ × ℕ) × (ℕ × ℕ)))) (x : (ℕ × Finset ℕ)) => (A.filter fun e => sr e = x).card
let dc := fun (A : (Finset ((ℕ × ℕ) × (ℕ × ℕ)))) (y : (ℕ × Finset ℕ)) => (A.filter fun e => sc e = y).card
let F := pp.filter fun e => 0 < dr pn (sr e) ∧ 0 < dc np (sc e)
let colr := fun e : ((ℕ × ℕ) × (ℕ × ℕ)) => (sig e.1.1, sig e.1.2)
let T := ((Finset.Icc 1 n).filter fun j => j^16 ≤ n).card
let h := fun z : (Finset ℕ × Finset ℕ) => (F.filter fun e => colr e = z).card
let bad := F.filter fun e => (n:ℝ) < (h (colr e):ℝ) * T^2 * L^A
(bad.card:ℝ) ≤ ε*n/L^2) := by
  classical
  intro A ε he
  obtain ⟨N,hN,h⟩ := ArmColors.bound A ε he
  refine ⟨N,hN,?_⟩
  intro n hn _ L m J E c sig sr sc pos neg allowed pick H pp pn np dr dc F colr T hcol bad
  have picked {G : Finset ArmColors.Edge} {p : ArmColors.Edge → Prop}
      {e : ArmColors.Edge} (h : e ∈ pick G p) : e ∈ G ∧ p e := Finset.mem_filter.mp h
  have raw (e : ArmColors.Edge) (he : e ∈ H) : ArmColors.Raw n e := by
    obtain ⟨hJ,eq,_,p,q,pbig,qbig,_⟩ := Finset.mem_filter.mp (picked he).1
    obtain ⟨ha,hb⟩ := Finset.mem_product.mp (Finset.mem_product.mp hJ).1
    exact ⟨(Finset.mem_Icc.mp ha).1,(Finset.mem_Icc.mp hb).1,eq,p,q,pbig,qbig⟩
  refine h n hn F ?_
  intro e he
  obtain ⟨hp,hrow,_⟩ := Finset.mem_filter.mp he
  obtain ⟨hH,ha,hb⟩ := picked hp
  obtain ⟨u,v,pu,pv,uv,sa⟩ := ha.2
  obtain ⟨r,s,pr,ps,rs,sb⟩ := hb.2
  obtain ⟨f,hf⟩ := Finset.card_pos.mp hrow
  obtain ⟨hf1,eq⟩ := Finset.mem_filter.mp hf
  obtain ⟨hx,_,hy⟩ := picked hf1
  exact ⟨raw e hH,⟨(u,v),⟨pu,pv,uv⟩,sa⟩,⟨(r,s),⟨pr,ps,rs⟩,sb⟩,
    ⟨f,raw f hx,congrArg Prod.snd eq,hy.2⟩⟩
