import Conjectures.TriangleLogSaving.Hd04.FSSmooth

/-!
Divisor expansion of W and two uniform mean estimates.
The elementary bound ∑_{p ≥ 2} 1/p² ≤ 1 is enough.
-/

open Finset

namespace HD04.FourSieve
namespace Mean

lemma series_le (n : ℕ) :
    (∑ p ∈ Icc 2 (n+1), 30 / (p : ℝ) / p) ≤ 30 - 30 / (↑(n+1) : ℝ) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    have he : (Icc 2 (n.succ + 1)) = insert (n.succ + 1) (Icc 2 (n+1)) := by
      ext x
      simp only [mem_insert, mem_Icc]
      omega
    have hnot : n.succ + 1 ∉ Icc 2 (n+1) := by
      rw [mem_Icc]
      omega
    rw [he, sum_insert hnot]
    have ht : (30 : ℝ) / ↑(n.succ + 1) / ↑(n.succ + 1) ≤
        30 / ↑(n+1) - 30 / ↑(n.succ+1) := by
      push_cast
      field_simp
      linarith
    linarith

lemma product_le (n : ℕ) :
    (∏ p ∈ Icc 2 n, (1 + 30 / (p : ℝ) / p)) ≤ C := by
  refine (Real.prod_one_add_le_exp_sum _ (fun p : ℕ => show 0 ≤ (30 : ℝ) / p / p by positivity)).trans ?_
  apply le_trans _ (le_add_of_nonneg_right (by norm_num : (0 : ℝ) ≤ 128^4))
  apply Real.exp_le_exp.mpr
  refine le_trans ?_ ((series_le n).trans (sub_le_self _ (by positivity)))
  apply sum_le_sum_of_subset_of_nonneg
  · intro p hp
    exact mem_Icc.mpr ⟨(mem_Icc.mp hp).1,(mem_Icc.mp hp).2.trans (Nat.le_succ n)⟩
  · exact fun _ _ _ => by positivity

lemma expansion {i n : ℕ} (hi : i ∈ Icc 1 n) :
    W i ≤ ∑ D ∈ (Icc 2 n).powerset.filter (fun D => (∏ p ∈ D, p) ∣ i),
      ∏ p ∈ D, 30 / (p : ℝ) := by
  rw [W, prod_one_add]
  apply sum_le_sum_of_subset_of_nonneg
  · intro D hD
    have h := mem_powerset.mp hD
    refine mem_filter.mpr ⟨mem_powerset.mpr ?_, ?_⟩
    · intro p hp
      exact mem_Icc.mpr ⟨(Nat.prime_of_mem_primeFactors (h hp)).two_le,
        (Nat.le_of_mem_primeFactors (h hp)).trans (mem_Icc.mp hi).2⟩
    · exact (Finset.prod_dvd_prod_of_subset D i.primeFactors (fun p => p) h).trans
        (Nat.prod_primeFactors_dvd i)
  · exact fun _ _ _ => prod_nonneg (fun _ _ => by positivity)

lemma weighted (n : ℕ) (f : ℕ → ℝ) (hf : ∀ i, 0 ≤ f i)
    (hdiv : ∀ d : ℕ, 0 < d → (d : ℝ) * ∑ i ∈ (Icc 1 n).filter (fun i => d ∣ i), f i ≤
      ∑ i ∈ Icc 1 n, f i) :
    (∑ i ∈ Icc 1 n, W i * f i) ≤ C * ∑ i ∈ Icc 1 n, f i := by
  let P := Icc 2 n
  let m := fun D : Finset ℕ => ∏ p ∈ D, p
  let b := fun D : Finset ℕ => ∏ p ∈ D, 30 / (p : ℝ)
  let s := ∑ i ∈ Icc 1 n, f i
  calc
    _ ≤ ∑ i ∈ Icc 1 n, ∑ D ∈ P.powerset,
        if m D ∣ i then b D * f i else 0 := by
      refine sum_le_sum fun i hi => ?_
      rw [← sum_filter, ← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (expansion hi) (hf i)
    _ ≤ ∑ D ∈ P.powerset, (∏ p ∈ D, 30 / (p : ℝ) / p) * s := by
      rw [sum_comm]
      refine sum_le_sum fun D hD => ?_
      have hm : 0 < m D := prod_pos fun p hp =>
        lt_of_lt_of_le (by norm_num : 0 < 2) (mem_Icc.mp (mem_powerset.mp hD hp)).1
      have hb : 0 ≤ b D := prod_nonneg fun _ _ => by positivity
      have ht : (∑ i ∈ (Icc 1 n).filter (fun i => m D ∣ i), f i) ≤ s / ↑(m D) := by
        apply (le_div_iff₀ (by positivity : (0 : ℝ) < m D)).mpr
        rw [mul_comm]
        exact hdiv _ hm
      rw [← sum_filter, ← Finset.mul_sum, prod_div_distrib, ← Nat.cast_prod]
      refine (mul_le_mul_of_nonneg_left ht hb).trans_eq ?_
      change b D * (s / (m D : ℝ)) = b D / (m D : ℝ) * s
      ring
    _ = (∏ p ∈ P, (1 + 30 / (p : ℝ) / p)) * s := by rw [← Finset.sum_mul, prod_one_add]
    _ ≤ _ := mul_le_mul_of_nonneg_right (product_le n) (sum_nonneg fun i _ => hf i)

lemma div_inj (n d : ℕ) :
    Set.InjOn (fun i => i / d) ↑((Icc 1 n).filter fun i => d ∣ i) := by
  intro i hi j hj he
  exact (Nat.mul_div_cancel' (mem_filter.mp hi).2).symm.trans
    ((congrArg (fun k => d * k) he).trans (Nat.mul_div_cancel' (mem_filter.mp hj).2))

lemma div_mem {i n d : ℕ} (hd : 0 < d)
    (hi : i ∈ (Icc 1 n).filter fun i => d ∣ i) : i / d ∈ Icc 1 (n / d) := by
  obtain ⟨hi',hdi⟩ := mem_filter.mp hi
  exact mem_Icc.mpr ⟨(mem_Icc.mp (Lower.quotient_mem hi' hd hdi)).1,
    Nat.div_le_div_right (mem_Icc.mp hi').2⟩

end Mean

open Mean in
theorem sum_W (n : ℕ) : (∑ i ∈ Icc 1 n, W i) ≤ C * n := by
  have h := weighted n (fun _ => 1) (fun _ => zero_le_one)
  have hdiv (d : ℕ) (hd : 0 < d) :
      (d : ℝ) * ∑ _i ∈ (Icc 1 n).filter (fun i => d ∣ i), (1 : ℝ) ≤
        ∑ _i ∈ Icc 1 n, (1 : ℝ) := by
    have hc : ((Icc 1 n).filter (fun i => d ∣ i)).card ≤ (Icc 1 (n / d)).card :=
      card_le_card_of_injOn (fun i => i / d) (fun _ hi => div_mem hd hi) (div_inj n d)
    simp only [Nat.card_Icc, Nat.add_sub_cancel] at hc
    simp only [sum_const, nsmul_eq_mul, mul_one, Nat.card_Icc, Nat.add_sub_cancel]
    exact_mod_cast (Nat.mul_le_mul_left d hc).trans (Nat.mul_div_le n d)
  simpa using h hdiv

open Mean in
theorem sum_W_div (n : ℕ) :
    (∑ i ∈ Icc 1 n, W i / (i : ℝ)) ≤ C * (1 + Real.log n) := by
  have hdiv (d : ℕ) (hd : 0 < d) :
      (d : ℝ) * ∑ i ∈ (Icc 1 n).filter (fun i => d ∣ i), (i : ℝ)⁻¹ ≤
        ∑ i ∈ Icc 1 n, (i : ℝ)⁻¹ := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum_of_injOn (fun i => i / d) (div_inj n d) ?_ ?_ ?_
    · intro i hi
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
      exact Lower.quotient_mem (mem_filter.mp hj).1 hd (mem_filter.mp hj).2
    · exact fun _ hi => (Lower.cancel_weight hd (Nat.mul_div_cancel' (mem_filter.mp hi).2)).le
    · exact fun _ _ _ => by positivity
  have h := harmonic_le_one_add_log n
  simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast] at h
  simp only [div_eq_mul_inv]
  exact (weighted n (fun i => (i : ℝ)⁻¹) (fun _ => by positivity) hdiv).trans
    (mul_le_mul_of_nonneg_left h (zero_le_one.trans one_le_C))

end HD04.FourSieve
