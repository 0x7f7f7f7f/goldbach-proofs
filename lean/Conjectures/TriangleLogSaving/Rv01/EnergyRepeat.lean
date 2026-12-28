import Conjectures.TriangleLogSaving.Rv01.EnergyMain

noncomputable section
namespace TriangleRv01.Energy
open Finset MeasureTheory Real
open scoped Classical
variable {c : Case} {y t : ℝ}

def subsets := (Finset.univ : Finset (Fin 4)).powerset
def factor (m : Modes c) (t : ℝ) (s : Finset (Fin 4)) :=
  ∏ i ∈ s, -tone m i (-t)
def future (m : Modes c) (y t : ℝ) :=
  ∑ a ∈ Icc 1 4, ‖plain m (y+(a:ℕ)*t)‖^2

lemma forward (m : Modes c) (i : Fin 4) (y t : ℝ) (k : ℕ) :
    tone m i (y+k*t) = tone m i y * tone m i t ^ k := by
  unfold tone
  rw [← Complex.exp_nat_mul,← Complex.exp_add]
  push_cast
  congr 1
  ring

lemma vanish (m : Modes c) (i : Fin 4) (t : ℝ) :
    (∑ s ∈ subsets, factor m t s * tone m i t ^ s.card) = 0 := by
  let f (j : Fin 4) := -tone m j (-t) * tone m i t
  have hz : (∏ j, (1+f j)) = 0 := by
    apply prod_eq_zero (mem_univ i)
    rw [show f i = -1 by
      unfold f tone
      rw [neg_mul,← Complex.exp_add,Complex.ofReal_neg,mul_neg,neg_add_cancel,Complex.exp_zero]]
    exact add_neg_cancel _
  rw [prod_one_add] at hz
  apply Eq.trans _ hz
  refine sum_congr rfl fun s _ => ?_
  rw [factor,← prod_const]
  exact (prod_mul_distrib (f := fun j => -tone m j (-t)) (g := fun _ => tone m i t)).symm

/-- The translation polynomial kills each frequency separately, even for repeated rates. -/
lemma annihilate (m : Modes c) (y t : ℝ) :
    (∑ s ∈ subsets, factor m t s * plain m (y+s.card*t)) = 0 := by
  simp only [plain,line,forward,mul_sum]
  rw [sum_comm]
  apply sum_eq_zero
  intro l _
  rw [sum_comm]
  apply sum_eq_zero
  intro i _
  have he (s : Finset (Fin 4)) :
      factor m t s * (m.coeff l i * (tone m i y * tone m i t ^ s.card)) =
        (m.coeff l i * tone m i y) * (factor m t s * tone m i t ^ s.card) := by ring
  simp_rw [he]
  rw [← mul_sum,vanish,mul_zero]

lemma factor_bound (m : Modes c) (ht : |t| ≤ c.H) (s : Finset (Fin 4)) :
    ‖factor m t s‖ ≤ exp 20 := by
  rw [factor,norm_prod]
  have hi (i : Fin 4) : ‖-tone m i (-t)‖ ≤ exp 5 := by
    rw [norm_neg]
    exact tone_bound m i (by rwa [abs_neg])
  apply (prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun i _ => hi i)).trans
  rw [prod_const,← exp_nat_mul,exp_le_exp]
  have hs : s.card ≤ 4 := (card_le_univ _).trans_eq (Fintype.card_fin _)
  have hr : (s.card:ℝ) ≤ 4 := by exact_mod_cast hs
  linarith

lemma evasion (m : Modes c) (y : ℝ) (ht : |t| ≤ c.H) :
    ‖plain m y‖^2 ≤ cost * future m y t := by
  have hp : ∅ ∈ subsets := mem_powerset.mpr (empty_subset _)
  have hn : 0 ≤ future m y t := sum_nonneg fun _ _ => sq_nonneg _
  have hu := annihilate m y t
  rw [← sum_erase_add _ _ hp] at hu
  have h0 : factor m t ∅ = 1 := prod_empty
  rw [card_empty,Nat.cast_zero,zero_mul,add_zero,h0,one_mul] at hu
  have he : ‖plain m y‖ ≤ 16*exp 20*√(future m y t) := by
    rw [← neg_eq_of_add_eq_zero_right hu,norm_neg]
    apply (norm_sum_le ..).trans
    have hh (s) (hs : s ∈ subsets.erase ∅) :
        ‖factor m t s * plain m (y+s.card*t)‖ ≤ exp 20*√(future m y t) := by
      have hq : s.card ∈ Icc 1 4 := mem_Icc.mpr ⟨card_pos.mpr
        (nonempty_iff_ne_empty.mpr (mem_erase.mp hs).1),
        (card_le_univ _).trans_eq (Fintype.card_fin _)⟩
      rw [norm_mul]
      refine mul_le_mul (factor_bound m ht s) (Real.le_sqrt_of_sq_le ?_)
        (norm_nonneg _) (exp_pos _).le
      exact single_le_sum (f := fun a : ℕ => ‖plain m (y+a*t)‖^2) (fun _ _ => sq_nonneg _) hq
    apply (sum_le_sum hh).trans
    have hs : (subsets.erase ∅).card ≤ 16 :=
      (card_erase_le ..).trans_eq (by rw [subsets,card_powerset,card_univ,Fintype.card_fin];decide)
    rw [sum_const,nsmul_eq_mul,mul_assoc 16]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hs) (by positivity)
  apply (pow_le_pow_left₀ (norm_nonneg _) he 2).trans_eq
  rw [mul_pow,sq_sqrt hn,cost]

end TriangleRv01.Energy
end
