import Conjectures.TwinPrimes.OddtwinCuspFiniteHermite.Site

/- Schur estimate on the framed cells using quietsmile's DSWBlock arrays
for the correspondence of wuyichao71's CGU. -/
noncomputable section
open Finset DSWBlock
open scoped Classical

namespace Herm

private lemma series_row {r : ℝ} (hr : 0 ≤ r) (hr' : r < 1) (i d L : ℕ) :
    (∑ j ∈ range L, r ^ (j-(i+d) + (i-(j+d)))) ≤
    2 * (1-r)⁻¹ * ((d:ℝ)+1) := by
  let f (j : ℕ) := (min (2*d+1) (j+d+1-i), j-(i+d) + (i-(j+d)))
  have hs : ∑ k ∈ range (L+i+1), r^k ≤ (1-r)⁻¹ := by
    rw [← one_div, le_div_iff₀ (by linarith)]
    have h := geom_sum_mul r (L+i+1)
    nlinarith [pow_nonneg hr (L+i+1)]
  calc
    _ ≤ ∑ x ∈ range (2*d+2) ×ˢ range (L+i+1), r^x.2 := by
      apply sum_le_sum_of_injOn f
      · intro j _ k _ he
        have ha := congrArg Prod.fst he
        have hb := congrArg Prod.snd he
        dsimp [f] at ha hb
        omega
      · intro x hx
        obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
        have := mem_range.mp hj
        simp only [f, mem_product, mem_range]
        constructor <;> omega
      · exact fun _ _ => le_rfl
      · exact fun _ _ _ => pow_nonneg hr _
    _ = ((2*d+2:ℕ):ℝ) * ∑ k ∈ range (L+i+1), r^k := by
      rw [sum_product]
      simp only [sum_const, card_range, nsmul_eq_mul]
    _ ≤ ((2*d+2:ℕ):ℝ) * (1-r)⁻¹ := mul_le_mul_of_nonneg_left hs (by positivity)
    _ = _ := by push_cast; ring

private lemma cell_row {K : Type} [Field K] [Fintype K] {r : ℝ}
    (hr : 0 ≤ r) (hr' : r < 1) (d L : ℕ) (p : Key K) :
    (∑ q ∈ cells K L, r ^ (q.1-(p.1+d) + (p.1-(q.1+d)))) ≤
    (Fintype.card (Arr K) : ℝ) * (2 * (1-r)⁻¹) * ((d:ℝ)+1) := by
  rw [cells, sum_product]
  simp only [sum_const, card_univ, nsmul_eq_mul, ← mul_sum, mul_assoc]
  exact mul_le_mul_of_nonneg_left (by simpa only [mul_assoc] using series_row hr hr' p.1 d L)
    (by positivity)

private lemma schur_aux {ι : Type} (s : Finset ι) (w : ι → ι → ℝ) (a b : ι → ℝ)
    (hw : ∀ i j, 0 ≤ w i j) (hs : ∀ i j, w i j = w j i)
    (C : ℝ) (hC : 0 ≤ C) (hr : ∀ i, ∑ j ∈ s, w i j ≤ C) :
    (∑ i ∈ s, ∑ j ∈ s, w i j * a i * b j) ≤
      C * Real.sqrt (∑ i ∈ s, a i ^ 2) * Real.sqrt (∑ j ∈ s, b j ^ 2) := by
  have hh (f : ι → ℝ) :
      (∑ i ∈ s, ∑ j ∈ s, (Real.sqrt (w i j) * f i)^2) ≤ C * ∑ i ∈ s, f i^2 := by
    rw [mul_sum]
    refine sum_le_sum fun i _ => ?_
    simp only [mul_pow, Real.sq_sqrt (hw i _), ← sum_mul]
    exact mul_le_mul_of_nonneg_right (hr i) (sq_nonneg _)
  have hb : (∑ i ∈ s, ∑ j ∈ s, (Real.sqrt (w i j) * b j)^2) ≤ C * ∑ j ∈ s, b j^2 := by
    rw [sum_comm]
    apply le_trans _ (hh b)
    exact le_of_eq (sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [hs j i])
  have h := Real.sum_mul_le_sqrt_mul_sqrt (s ×ˢ s)
    (fun x => Real.sqrt (w x.1 x.2) * a x.1) (fun x => Real.sqrt (w x.1 x.2) * b x.2)
  rw [sum_product, sum_product, sum_product] at h
  refine le_trans (le_of_eq ?_) (h.trans ?_)
  · refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    change w i j * a i * b j = Real.sqrt (w i j) * a i * (Real.sqrt (w i j) * b j)
    rw [mul_mul_mul_comm, ← sq, Real.sq_sqrt (hw i j), mul_assoc]
  apply (mul_le_mul (Real.sqrt_le_sqrt (hh a)) (Real.sqrt_le_sqrt hb)
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)).trans_eq
  rw [Real.sqrt_mul hC, Real.sqrt_mul hC, mul_mul_mul_comm, ← sq, Real.sq_sqrt hC, mul_assoc]

theorem schur {K : Type} [Field K] [Fintype K] :
    ∃ C : ℝ, 0 < C ∧ ∀ (d L : ℕ) (a b : Key K → ℝ), (∀ p, 0 ≤ a p) → (∀ p, 0 ≤ b p) →
    (∑ p ∈ cells K L, ∑ q ∈ cells K L,
      (Real.sqrt (Fintype.card K : ℝ))⁻¹ ^ (q.1-(p.1+d) + (p.1-(q.1+d))) * a p * b q) ≤
      C * ((d:ℝ)+1) * Real.sqrt (∑ p ∈ cells K L, a p ^ 2) * Real.sqrt (∑ q ∈ cells K L, b q ^ 2) := by
  let r := (Real.sqrt (Fintype.card K : ℝ))⁻¹
  have hr : 0 ≤ r := by unfold r; positivity
  have hr' : r < 1 := by
    apply inv_lt_one_of_one_lt₀
    have hq : 1 < (Fintype.card K : ℝ) := by exact_mod_cast Fintype.one_lt_card (α := K)
    simpa using Real.sqrt_lt_sqrt (by norm_num : (0:ℝ) ≤ 1) hq
  have hd := sub_pos.mpr hr'
  refine ⟨(Fintype.card (Arr K) : ℝ) * (2 * (1-r)⁻¹), by positivity, ?_⟩
  intro d L a b _ _
  exact schur_aux (cells K L) (fun p q => r ^ (q.1-(p.1+d) + (p.1-(q.1+d)))) a b
    (fun _ _ => pow_nonneg hr _) (fun _ _ => by rw [Nat.add_comm (_-_)])
    _ (by positivity) (cell_row hr hr' d L)

end Herm
end
