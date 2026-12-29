import Conjectures.TriangleLogSaving.Dg03.Brun.Sieve

namespace Dg03.Brun
noncomputable section
open Finset

def bad (C : Finset ℤ) : Finset ℕ :=
  (C ×ˢ C).biUnion fun u => (u.1 - u.2).natAbs.primeFactors

lemma roots_card {C : Finset ℤ} {p : ℕ} (hp : p.Prime) (h : p ∉ bad C) :
    (roots C p).card = C.card := by
  apply card_image_of_injOn
  intro x hx y hy e
  by_contra hxy
  have hd : p ∣ (x - y).natAbs := by
    rw [← Int.natCast_dvd, ← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub]
    exact sub_eq_zero.mpr e
  exact h (mem_biUnion.mpr ⟨(x,y), mem_product.mpr ⟨hx,hy⟩,
    Nat.mem_primeFactors.mpr ⟨hp,hd,by simpa using sub_ne_zero.mpr hxy⟩⟩)

private lemma prime_count {d N : ℕ} (hd : d ≤ 10 * N) :
    d.primeFactors.card ≤ L N + 5 := by
  by_cases h : d = 0
  · simp [h]
  have h₁ : 2 ^ d.primeFactors.card ≤ d := by
    calc
      _ = ∏ _p ∈ d.primeFactors, (2 : ℕ) := (prod_const _).symm
      _ ≤ ∏ p ∈ d.primeFactors, p := prod_le_prod fun _ hp => (Nat.prime_of_mem_primeFactors hp).two_le
      _ ≤ d := Nat.le_of_dvd (Nat.pos_of_ne_zero h) (Nat.prod_primeFactors_dvd d)
  have h₂ : N < 2^(L N + 1) := Nat.lt_pow_succ_log_self (by decide : 1 < 2) N
  have hu : 2 ^ d.primeFactors.card ≤ 2 ^ (L N + 5) := by
    rw [show L N + 5 = (L N + 1) + 4 by omega, pow_add]
    omega
  simpa only [Nat.log_pow (by decide : 1 < 2)] using Nat.le_log_of_pow_le (by decide : 1 < 2) hu

lemma bad_card {C : Finset ℤ} {N : ℕ} (hC : ∀ c ∈ C, |c| ≤ 5 * (N : ℤ)) :
    (bad C).card ≤ C.card^2 * (L N + 5) := by
  calc
    _ ≤ ∑ u ∈ C ×ˢ C, (u.1 - u.2).natAbs.primeFactors.card := card_biUnion_le
    _ ≤ ∑ _u ∈ C ×ˢ C, (L N + 5) := by
      refine sum_le_sum fun u hu => prime_count ?_
      obtain ⟨hx,hy⟩ := mem_product.mp hu
      have := abs_le.mp (hC u.1 hx)
      have := abs_le.mp (hC u.2 hy)
      omega
    _ = _ := by simp [sq]

private lemma sum_inv_le {P : Finset ℕ} (hP : ∀ p ∈ P, Nat.Prime p) :
    (∑ p ∈ P, 1 / (p:ℝ)) ≤ W P := by
  suffices h : 1 + (∑ p ∈ P, 1 / (p:ℝ)) ≤ W P by linarith
  induction P using Finset.induction_on with
  | empty => simp [W, vol]
  | @insert p P hp ih =>
    have hpr : p.Prime := hP p (mem_insert_self ..)
    have hP' : ∀ q ∈ P, Nat.Prime q := fun q hq => hP q (mem_insert_of_mem hq)
    have h₁ := ih hP'
    have h₂ := one_le_W hP'
    have h₃ := factor_upper hpr
    have h₄ : 0 ≤ (1:ℝ) / p := by positivity
    rw [sum_insert hp, show W (insert p P) = (1 - 1 / (p:ℝ))⁻¹ * W P by
      rw [W, vol, prod_insert hp, mul_inv, W, vol]]
    linarith only [h₁, mul_le_mul_of_nonneg_right h₃ (zero_le_one.trans h₂),
      mul_le_mul_of_nonneg_left h₂ h₄]

private lemma power_error (m : ℕ) {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) :
    |(1-x)^m - (1 - (m:ℝ)*x)| ≤ (m:ℝ)^2 * x^2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    push_cast
    have h := Nat.cast_nonneg (α := ℝ) m
    rw [show (1-x)^(m+1) - (1 - ((m:ℝ)+1)*x) =
        (1-x)*((1-x)^m - (1 - (m:ℝ)*x)) + (m:ℝ)*x^2 by ring]
    calc
      _ ≤ |(1-x)*((1-x)^m - (1 - (m:ℝ)*x))| + |(m:ℝ)*x^2| := abs_add_le _ _
      _ ≤ 1 * ((m:ℝ)^2 * x^2) + (m:ℝ)*x^2 := by
        rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr hx'), abs_of_nonneg (by positivity : 0 ≤ (m:ℝ)*x^2)]
        exact add_le_add_left (mul_le_mul (sub_le_self 1 hx) ih (abs_nonneg _) zero_le_one) _
      _ ≤ _ := by nlinarith only [sq_nonneg x, mul_nonneg h (sq_nonneg x)]

private lemma factor_error (C : Finset ℤ) {Z p : ℕ} (hZ : 0 < Z) (hp : p.Prime) (hzp : Z ≤ p) :
    |(1 - 1 / (p:ℝ))^C.card - (1 - density C p)| ≤
      (C.card:ℝ)^2 / Z * (1 / p) + (if p ∈ bad C then (C.card:ℝ) / Z else 0) := by
  have h₀ : (0:ℝ) < Z := by exact_mod_cast hZ
  have h₁ : (Z:ℝ) ≤ p := by exact_mod_cast hzp
  have h₂ := one_div_le_one_div_of_le h₀ h₁
  have h₃ : 0 ≤ (1:ℝ) / p := by positivity
  have h₄ : (1:ℝ) / p ≤ 1 := by linarith only [(factor_mem hp).1]
  refine (abs_sub_le _ (1 - C.card * (1 / (p:ℝ))) _).trans (add_le_add ?_ ?_)
  · apply (power_error C.card h₃ h₄).trans
    calc
      _ = (C.card:ℝ)^2 * (1 / p) * (1 / p) := by ring
      _ ≤ (C.card:ℝ)^2 * (1 / Z) * (1 / p) := by gcongr
      _ = _ := by ring
  · rw [mul_one_div]
    by_cases h : p ∈ bad C
    · rw [ite_eq_left h, sub_sub_sub_cancel_left, abs_of_nonpos (sub_nonpos.mpr (density_upper C p))]
      have hl := (density_mem C hp).1
      have hu := div_le_div_of_nonneg_left (Nat.cast_nonneg (α := ℝ) C.card) h₀ h₁
      linarith only [hl,hu]
    · simp [h, density, roots_card hp h]

private lemma prod_error (P : Finset ℕ) (f g : ℕ → ℝ)
    (hf : ∀ p ∈ P, 0 ≤ f p ∧ f p ≤ 1)
    (hg : ∀ p ∈ P, 0 ≤ g p ∧ g p ≤ 1) :
    |(∏ p ∈ P, f p) - ∏ p ∈ P, g p| ≤ ∑ p ∈ P, |f p - g p| := by
  induction P using Finset.induction_on with
  | empty => simp
  | @insert p P hp ih =>
    have hf' : ∀ q ∈ P, 0 ≤ f q ∧ f q ≤ 1 := fun q hq => hf q (mem_insert_of_mem hq)
    have hg' : ∀ q ∈ P, 0 ≤ g q ∧ g q ≤ 1 := fun q hq => hg q (mem_insert_of_mem hq)
    have hpf := prod_le_one₀ (fun q hq => (hf' q hq).1) (fun q hq => (hf' q hq).2)
    have h₀ := prod_nonneg (fun q hq => (hf' q hq).1)
    have hpg := hg p (mem_insert_self ..)
    rw [prod_insert hp, prod_insert hp, sum_insert hp,
      show f p * (∏ q ∈ P, f q) - g p * (∏ q ∈ P, g q) =
        (f p - g p) * (∏ q ∈ P, f q) + g p * ((∏ q ∈ P, f q) - ∏ q ∈ P, g q) by ring]
    apply (abs_add_le _ _).trans
    rw [abs_mul, abs_mul, abs_of_nonneg h₀, abs_of_nonneg hpg.1]
    exact add_le_add (mul_le_of_le_one_right (abs_nonneg _) hpf)
      ((mul_le_of_le_one_left (abs_nonneg _) hpg.2).trans (ih hf' hg'))

lemma model_error (C : Finset ℤ) (P : Finset ℕ) {N Z : ℕ} (hZ : 0 < Z)
    (hC : ∀ c ∈ C, |c| ≤ 5 * (N : ℤ)) (hP : ∀ p ∈ P, Nat.Prime p ∧ Z ≤ p) :
    |model P C - vol P ^ C.card| ≤
      ((C.card:ℝ)^2 * W P + (C.card:ℝ)^3 * (L N + 5)) / Z := by
  have hsum := sum_inv_le (P := P) (fun p hp => (hP p hp).1)
  have hc : ((P ∩ bad C).card : ℝ) ≤ (C.card:ℝ)^2 * (L N + 5) := by
    exact_mod_cast (card_le_card inter_subset_right).trans (bad_card hC)
  rw [abs_sub_comm, vol, ← prod_pow, model]
  apply (prod_error P _ _ ?_ ?_).trans
  · calc
      _ ≤ ∑ p ∈ P, ((C.card:ℝ)^2 / Z * (1 / p) +
          (if p ∈ bad C then (C.card:ℝ) / Z else 0)) :=
        sum_le_sum fun p hp => factor_error C hZ (hP p hp).1 (hP p hp).2
      _ = (C.card:ℝ)^2 / Z * (∑ p ∈ P, 1 / (p:ℝ)) +
          ((P ∩ bad C).card:ℝ) * ((C.card:ℝ) / Z) := by
        rw [sum_add_distrib, ← mul_sum, sum_ite_mem, sum_const, nsmul_eq_mul]
      _ ≤ (C.card:ℝ)^2 / Z * W P + ((C.card:ℝ)^2 * (L N + 5)) * ((C.card:ℝ) / Z) := by
        exact add_le_add (mul_le_mul_of_nonneg_left hsum (by positivity))
          (mul_le_mul_of_nonneg_right hc (by positivity))
      _ = _ := by ring
  · intro p hp
    obtain ⟨h,h'⟩ := factor_mem (hP p hp).1
    exact ⟨pow_nonneg h.le _, pow_le_one₀ h.le h'⟩
  · intro p hp
    obtain ⟨h,h'⟩ := density_mem C (hP p hp).1
    exact ⟨sub_nonneg.mpr h', sub_le_self _ h⟩

end
end Dg03.Brun
