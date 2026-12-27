import Conjectures.Goldbach.B12PrimeToCenteredBoundaryComparison.Cost
import Conjectures.Goldbach.B12PrimeToCenteredBoundaryComparison.Exceptional

noncomputable section
namespace B12P.Core
open Finset

/-- Quantified cancellation, with one logarithm to spare. -/
def small (n : ℕ) (x C : ℝ) : Prop := |x| * J n ≤ C * (n : ℝ)

lemma small.mono {n : ℕ} {x c d : ℝ} (hx : small n x c) (h : c ≤ d) : small n x d :=
  le_trans hx (mul_le_mul_of_nonneg_right h (by positivity))

lemma small.add {n : ℕ} {x y c d : ℝ} (hx : small n x c) (hy : small n y d) :
    small n (x+y) (c+d) := by
  unfold small at *
  rw [add_mul]
  exact (mul_le_mul_of_nonneg_right (abs_add_le x y) (J_pos n).le).trans
    (by rw [add_mul]; exact add_le_add hx hy)

lemma small.sub {n : ℕ} {x y c d : ℝ} (hx : small n x c) (hy : small n y d) :
    small n (x-y) (c+d) := by
  unfold small at *
  rw [add_mul]
  exact (mul_le_mul_of_nonneg_right (abs_sub x y) (J_pos n).le).trans
    (by rw [add_mul]; exact add_le_add hx hy)

lemma corr_symm (n : ℕ) (f g : ℕ → ℝ) : corr n f g = corr n g f := by
  rw [corr,corr,← sum_range_reflect (fun m => f m * g (n-m)) (n+1)]
  apply sum_congr rfl
  intro m hm
  rw [Nat.add_sub_cancel,Nat.sub_sub_self (Nat.le_of_lt_succ (mem_range.mp hm)),mul_comm]

lemma corr_lin (n : ℕ) (f g : ℕ → ℝ) : corr n f g = lin n (reflected n g) f := by
  unfold corr lin reflected
  exact sum_congr rfl (fun _ _ => mul_comm _ _)

lemma corr_R_row {n B B' : ℕ} {f : ℕ → ℝ} {C : ℝ} (hf : APbound n B' f C)
    (hn : 1 ≤ n) (hB : B ≤ B₂ n) :
    |corr n (R n B) f| ≤ 7 * T n ^ 2 * ∑ j ∈ Icc 1 (P₀ n), rowCost n B B' C j := by
  have ht := T_one n
  let M := rowCost n B B' C
  have hM (j : ℕ) : 0 ≤ M j := row_nn hf.1 n B B' j
  have h1 : M 1 ≤ ∑ j ∈ Icc 1 (P₀ n), M j :=
    single_le_sum (f := M) (fun j _ => hM j) (mem_Icc.mpr ⟨le_rfl,P_one hn⟩)
  rw [corr_lin]
  refine (lin_R_est hn (hB.trans (B₂_n hn)) le_rfl (reflected n f) M
    (reflect_proj hf hn hB)).trans ?_
  have hsum : 0 ≤ ∑ j ∈ Icc 1 (P₀ n), M j := sum_nonneg (fun j _ => hM j)
  calc
    _ ≤ 6 * T n ^ 2 * (∑ j ∈ Icc 1 (P₀ n), M j) +
        T n ^ 2 * ∑ j ∈ Icc 1 (P₀ n), M j := add_le_add
        (mul_le_mul_of_nonneg_left h1 (by positivity))
        (mul_le_mul_of_nonneg_right (le_self_pow₀ ht (by decide)) hsum)
    _ = _ := by unfold M; ring

lemma corr_R {n B B' : ℕ} {f : ℕ → ℝ} {C : ℝ} (hf : APbound n B' f C)
    (hg : Green n) (hp : Pair n B B') : small n (corr n (R n B) f) (42 * C) := by
  have hn := hg.one
  have hc := hf.1
  have ht := T_one n
  have hj := J_pos n
  have hB := hp.2.1
  have hS := S_pos n
  have he := extra_nn n B'
  have hs : J n * T n ^ 46 * ((n : ℝ) / S n) ≤ n := by
    have hs' : J n * T n ^ 46 ≤ S n := by
      calc
        _ ≤ T n * T n ^ 46 := mul_le_mul_of_nonneg_right (J_T n) (by positivity)
        _ = T n ^ 47 := by ring
        _ ≤ _ := (hg.power (by decide)).trans (Z_S hn)
    rw [← mul_div_assoc,div_le_iff₀ hS,mul_comm (n : ℝ)]
    exact mul_le_mul_of_nonneg_right hs' (by positivity)
  have hr : J n * T n ^ 42 * (((B : ℝ) * P₀ n) * extra n B') ≤ 2 * (n : ℝ) := by
    have hr' : J n * T n ^ 42 ≤ Z n := by
      calc
        _ ≤ T n * T n ^ 42 := mul_le_mul_of_nonneg_right (J_T n) (by positivity)
        _ = T n ^ 43 := by ring
        _ ≤ _ := hg.power (by decide)
    refine (mul_le_mul_of_nonneg_right hr' (by positivity :
      0 ≤ ((B : ℝ) * P₀ n) * extra n B')).trans ?_
    rw [← mul_assoc]
    exact pair_cost hn hp
  unfold small
  refine (mul_le_mul_of_nonneg_right (corr_R_row hf hn hB) hj.le).trans ?_
  simp only [rowCost,← mul_sum]
  calc
    _ ≤ 7 * T n ^ 2 * (2 * C * T n ^ 40 *
        ((n : ℝ) / S n * T n ^ 4 + ((B : ℝ) * P₀ n) * extra n B')) * J n := by
      have hcost := cost_sum hn (hB.trans (B₂_n hn)) B'
      gcongr
    _ = 14 * C * (J n * T n ^ 46 * ((n : ℝ) / S n) +
        J n * T n ^ 42 * (((B : ℝ) * P₀ n) * extra n B')) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left (add_le_add hs hr)
      (by positivity : 0 ≤ 14 * C)).trans_eq (by ring)

lemma energy_nn (n : ℕ) (f : ℕ → ℝ) : 0 ≤ energy n f :=
  sum_nonneg (fun _ _ => sq_nonneg _)

lemma corr_sq (n : ℕ) (f g : ℕ → ℝ) : |corr n f g| ^ 2 ≤ energy n f * energy n g := by
  rw [sq_abs]
  have hg : (∑ i ∈ range (n+1), g (n-i) ^ 2) = energy n g := by
    simpa only [Nat.add_sub_cancel,energy] using sum_range_reflect (fun m => g m ^ 2) (n+1)
  rw [← hg]
  exact sum_mul_sq_le_sq_mul_sq _ _ (fun i => g (n-i))

lemma corr_err {n B : ℕ} {A₀ : ℝ} {f : ℕ → ℝ} (hw : WaveBound A₀)
    (hg : Green n) (hB : U n ≤ B) (hBn : B ≤ B₂ n)
    (hf : energy n f ≤ (errConst A₀ + 9) * (n : ℝ) * J n ^ 20) :
    small n (corr n (err n B) f) (errConst A₀ + 9) := by
  have hj := J_one n
  have hc := errConst_nn A₀
  have hE := energy_nn n (err n B)
  have he : energy n (err n B) * J n ^ 22 ≤ (errConst A₀ + 9) * (n : ℝ) :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hj (by decide : 22 ≤ 200)) hE).trans
      ((energy_err hw hg hB hBn).trans (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_right (by norm_num)) (by positivity)))
  unfold small
  apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : 2 ≠ 0)).mp
  rw [mul_pow]
  calc
    _ ≤ (energy n (err n B) * energy n f) * J n ^ 2 :=
      mul_le_mul_of_nonneg_right (corr_sq _ _ _) (sq_nonneg _)
    _ ≤ (energy n (err n B) * ((errConst A₀ + 9) * (n : ℝ) * J n ^ 20)) * J n ^ 2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hf hE) (sq_nonneg _)
    _ = (energy n (err n B) * J n ^ 22) * ((errConst A₀ + 9) * (n : ℝ)) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_right he (by positivity :
      0 ≤ (errConst A₀ + 9) * (n : ℝ))).trans_eq (sq _).symm

lemma energy_err' {n B : ℕ} {A₀ : ℝ} (hw : WaveBound A₀)
    (hg : Green n) (hB : U n ≤ B) (hBn : B ≤ B₂ n) :
    energy n (err n B) ≤ (errConst A₀ + 9) * (n : ℝ) * J n ^ 20 := by
  have hj := J_one n
  have hE := energy_nn n (err n B)
  have hc := errConst_nn A₀
  have h1 := le_mul_of_one_le_right hE (one_le_pow₀ hj (n := 200))
  refine (h1.trans (energy_err hw hg hB hBn)).trans ?_
  exact (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by norm_num : (0 : ℝ) ≤ 9))
    (Nat.cast_nonneg n)).trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hj))

end B12P.Core
