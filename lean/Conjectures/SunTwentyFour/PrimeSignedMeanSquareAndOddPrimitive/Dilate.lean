import Conjectures.SunTwentyFour.PrimeSignedMeanSquareAndOddPrimitive.Core

/- Adapted from allezgavin’s S24 Averaging: dilate the toll coefficients,
   while retaining the original denominator of the discrepancy. -/
open Finset S24
open scoped Classical
noncomputable section
namespace OP

private def masked (P M b : ℕ) (g : ℕ → ℂ) (d : ℕ) : ℂ :=
  if b*d ≤ Qmax P ∧ d.Coprime M then g (b*d) else 0

private lemma masked_local {P L M b : ℕ} {g : ℕ → ℂ} (hb : 1 ≤ b)
    (hg : localOn (Qmax P) L g) : localOn (Qmax P) M (masked P M b g) := by
  constructor
  · intro d hd
    unfold masked
    split
    next h => exact hg.1 _ (mem_Icc.mpr ⟨Nat.mul_pos hb (mem_Icc.mp hd).1, h.1⟩)
    · simp
  · intro d _ h
    simp [masked,h]

private def dilTail (P L M b r k : ℕ) (E : Finset ℕ) (B : Finset (ℕ × ℕ)) : ℂ :=
  (fade (period P) k : ℂ) *
    pairSum (Qmax P) E (wav (period P) k) (masked P M b (tailFee P L r k)) B
      (fun z => weight (period P) k z.1 z.2)

private lemma dilFlat (P L M b r : ℕ) (E : Finset ℕ) (B : Finset (ℕ × ℕ)) :
    ∑ k ∈ Icc 1 (period P), dilTail P L M b r k E B =
      ∑ n ∈ E, ∑ z ∈ B, ∑ d ∈ Icc 1 (Qmax P), ∑ k ∈ Icc 1 (period P),
        ((fade (period P) k : ℂ) * (wav (period P) k n *
          (masked P M b (tailFee P L r k) d * back (period P) k (F0 z.1 z.2)))) *
            discrepancy d n z.1 z.2 := by
  simp only [dilTail,pair_flat,mul_sum,weight,mul_assoc]
  rw [sum_comm]
  apply sum_congr rfl
  intro n _
  rw [sum_comm]
  apply sum_congr rfl
  intro z _
  rw [sum_comm]

private lemma dilAgg {P r b : ℕ} (hb : 1 ≤ b) (hP : 1 ≤ P) (hr : 1 ≤ r) (hr' : r ≤ 4)
    {E : Finset ℕ} (he : ∀ n ∈ E, slab P n) (L M x y : ℕ) :
    let B := rect M x y P P
    (∑ n ∈ E, ∑ z ∈ B, dilErr P L M r b n z) =
      pairSum (Qmax P) E (fun _ => 1) (masked P M b (frontFee P L)) B (fun _ => 1) +
      pairSum (Qmax P) E (fun _ => 1) (masked P M b (midFee P L)) B (fun _ => 1) +
      ∑ k ∈ Icc 1 (period P), dilTail P L M b r k E B := by
  intro B
  unfold dilErr
  rw [pair_flat,pair_flat,dilFlat]
  simp only [← sum_add_distrib,one_mul,mul_one]
  apply sum_congr rfl
  intro n hn
  apply sum_congr rfl
  intro z hz
  apply sum_congr rfl
  intro d hd
  by_cases h : b*d ≤ Qmax P ∧ d.Coprime M
  · rw [ite_eq_left h]
    have hbd : b*d ∈ Icc 1 (Qmax P) := mem_Icc.mpr ⟨Nat.mul_pos hb (mem_Icc.mp hd).1, h.1⟩
    rw [toll_formula hP hr hr' hbd (he n hn).1 (he n hn).2 (rect_le hz)]
    simp only [masked, ite_eq_left h, add_mul, sum_mul]
  · simp [masked,h]

private lemma dilBound {P L M b x y r k : ℕ} (hb : 1 ≤ b) {D : ℝ} (hP : 1 ≤ P) (hr : 1 ≤ r) (hr' : r ≤ 4)
    {E : Finset ℕ} (hE : E ⊆ Icc 1 (top P)) (hD : RectBound P M x y D)
    (hk : k ∈ Icc 1 (period P)) :
    ‖dilTail P L M b r k E (rect M x y P P)‖ ≤
      fade (period P) k * var2 P (weight (period P) k) * bound (top P) (Qmax P) E D := by
  have hw : unitOn E (wav (period P) k) := fun _ _ => (wav_norm ..).le
  have hp := (fade_pos (period P) k).le
  rw [dilTail,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hp,mul_assoc]
  exact mul_le_mul_of_nonneg_left (pairSum_bound (top_pos hP) hP hD hE hw
    (masked_local hb (tailFee_local hP hr hr' (mem_Icc.mp hk).2 L)) _) hp

theorem dil_error_bound {P L M x y r b : ℕ} {D : ℝ} (hP : 1 ≤ P) (hr : 1 ≤ r)
    (hr' : r ≤ 4) (hb : 1 ≤ b) {E : Finset ℕ} (he : ∀ n ∈ E, slab P n)
    (hD : RectBound P M x y D) :
    ‖∑ n ∈ E, ∑ z ∈ rect M x y P P, dilErr P L M r b n z‖ ≤
      fullCost * bound (top P) (Qmax P) E D := by
  have hQ : 1 ≤ Qmax P := Nat.mul_pos (by decide) (pow_pos hP _)
  have hE := top_subset hP he
  have ha : unitOn E (fun _ => 1) := fun _ _ => norm_one.le
  have hh {g : ℕ → ℂ} (hg : localOn (Qmax P) L g) :=
    dual (top_pos hP) hQ (hD P P le_rfl le_rfl) hE ha (masked_local hb hg)
  rw [dilAgg hb hP hr hr' he,fullCost,add_mul,two_mul]
  refine (norm_add_le ..).trans (add_le_add ((norm_add_le ..).trans
    (add_le_add (hh (frontFee_local hP L)) (hh (midFee_local P L)))) ?_)
  refine (norm_sum_le ..).trans ((sum_le_sum fun k hk =>
    dilBound (L := L) hb hP hr hr' hE hD hk).trans ?_)
  rw [← sum_mul]
  exact mul_le_mul_of_nonneg_right (spectrum_cost hP) (bound_nonneg ..)

end OP
end
