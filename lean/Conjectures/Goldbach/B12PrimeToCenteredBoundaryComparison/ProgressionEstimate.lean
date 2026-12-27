import Conjectures.Goldbach.B12PrimeToCenteredBoundaryComparison.ProgressionClass

noncomputable section
namespace B12P.VAP
open Finset B12P.Core

lemma cutoff {n M : ℕ} (q a : ℕ) (hM : M ≤ n) :
    |block n q a M - full n q a M| ≤ ((U n : ℝ) + 1) * T n := by
  let s := (range (M + 1)).filter (fun r => a * r % q = n % q)
  let t := s.filter (fun r => ¬ U n < r)
  have he : (Icc 1 M).filter (fun r => U n < r ∧ a * r % q = n % q) =
      s.filter (fun r => U n < r) := by
    ext r
    simp only [s, mem_filter, mem_range, mem_Icc]
    constructor
    · exact fun h => ⟨⟨Nat.lt_succ_of_le h.1.2, h.2.2⟩,h.2.1⟩
    · exact fun h => ⟨⟨Nat.zero_lt_of_lt h.2,Nat.le_of_lt_succ h.1.1⟩,h.2,h.1.2⟩
  have heq : block n q a M + (∑ r ∈ t, ArithmeticFunction.vonMangoldt r) = full n q a M := by
    rw [block, he]
    exact sum_filter_add_sum_filter_not s _ _
  rw [← heq, sub_add_cancel_left, abs_neg]
  have ht := T_pos n
  refine (abs_sum_le_sum_abs _ _).trans (le_trans (b :=
    ∑ _ ∈ t, T n) (sum_le_sum (fun r hr => ?_)) ?_)
  · have h := (mem_filter.mp (mem_filter.mp hr).1).1
    exact (VM_J ((Nat.le_of_lt_succ (mem_range.mp h)).trans hM)).trans (J_T n)
  · have hsub : t ⊆ range (U n + 1) :=
      fun r hr => mem_range.mpr (Nat.lt_succ_of_le (le_of_not_gt (mem_filter.mp hr).2))
    rw [sum_const,nsmul_eq_mul]
    have hcard := card_le_card hsub
    rw [card_range] at hcard
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) ht.le

lemma floor_error {n q X a : ℕ} (ha : 0 < a) (hq : 0 < q) :
    |((X / a : ℕ) : ℝ) * density n q (a.gcd q) -
      (X : ℝ) / (a : ℝ) * density n q (a.gcd q)| ≤ 1 := by
  have hg : a.gcd q ∈ q.divisors :=
    Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right _ _, hq.ne'⟩
  rw [← sub_mul, abs_mul, abs_sub_comm,
    abs_of_nonneg (sub_nonneg.mpr Nat.cast_div_le),
    abs_of_nonneg (density_nn _ _ _)]
  have hfloor : (X : ℝ) / (a : ℝ) - ((X / a : ℕ) : ℝ) ≤ 1 := by
    rw [sub_le_iff_le_add,div_le_iff₀ (by positivity),mul_comm,add_comm]
    exact_mod_cast (Nat.lt_mul_div_succ X ha).le
  exact (mul_le_mul hfloor (density_one hq hg) (density_nn _ _ _) zero_le_one).trans_eq
    (one_mul 1)

lemma block_bound {C : ℝ} (hC : 0 < C) (hGrh : GrhBound C)
    {n q X a : ℕ} (hn : 1 ≤ n) (ha : 0 < a) (hq : 0 < q) (hqn : q ≤ n) (hX : X ≤ n) :
    |block n q a (X / a) - (X : ℝ) / (a : ℝ) * density n q (a.gcd q)| ≤
      9 * C * T n ^ 2 * Real.sqrt ((X / a : ℕ) : ℝ) + 4 * T n * (U n : ℝ) := by
  have hM := (Nat.div_le_self X a).trans hX
  have hT := T_one n
  have hU : (1 : ℝ) ≤ U n := by exact_mod_cast U_one hn
  refine (abs_sub_le _ (full n q a (X / a)) _).trans ?_
  refine (add_le_add (cutoff q a hM) (abs_sub_le _ (((X / a : ℕ) : ℝ) *
    density n q (a.gcd q)) _)).trans ?_
  refine (add_le_add (le_refl _) (add_le_add (full_bound hC hGrh a hn hq hqn hM)
    (floor_error ha hq))).trans ?_
  nlinarith [mul_le_mul_of_nonneg_left hU (T_pos n).le]

lemma sqrt_weight {n B X a : ℕ} (ha : 0 < a) (hab : a ≤ B) (hX : X ≤ n) :
    Real.sqrt ((X / a : ℕ) : ℝ) ≤ Real.sqrt (n : ℝ) * Real.sqrt (B : ℝ) * (1 / (a : ℝ)) := by
  have h : ((X / a : ℕ) : ℝ) ≤ (n : ℝ) / (a : ℝ) :=
    Nat.cast_div_le.trans (div_le_div_of_nonneg_right (Nat.cast_le.mpr hX) (by positivity))
  refine (Real.sqrt_le_sqrt h).trans ?_
  rw [Real.sqrt_div (by positivity)]
  have ha' : (0 : ℝ) < a := by positivity
  have has : 0 < Real.sqrt (a : ℝ) := by positivity
  calc
    _ = Real.sqrt (n : ℝ) * Real.sqrt (a : ℝ) * (1 / (a : ℝ)) := by
      field_simp
      rw [Real.sq_sqrt ha'.le]
    _ ≤ _ := by gcongr

lemma error_bound {C : ℝ} (hC : 0 < C) (hGrh : GrhBound C)
    {n B q X : ℕ} (hn : 1 ≤ n) (hB : B ≤ n) (hq : 0 < q) (hqn : q ≤ n) (hX : X ≤ n) :
    |AP n q X (V n (U n) B) -
      ∑ a ∈ Icc 1 B, A n a * ((X : ℝ) / (a : ℝ) * density n q (a.gcd q))| ≤
      9 * C * T n ^ 4 * (Real.sqrt (n : ℝ) * Real.sqrt (B : ℝ)) +
        4 * T n ^ 2 * ((U n : ℝ) * (B : ℝ)) := by
  have ht := T_pos n
  rw [ap_decomp, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  let D := 9 * C * T n ^ 3 * (Real.sqrt (n : ℝ) * Real.sqrt (B : ℝ))
  have hd : 0 ≤ D := by unfold D; positivity
  calc
    _ ≤ ∑ a ∈ Icc 1 B, (D * (1 / (a : ℝ)) + 4 * T n ^ 2 * (U n : ℝ)) := by
      refine sum_le_sum fun a ha => ?_
      obtain ⟨ha1,haB⟩ := mem_Icc.mp ha
      rw [← mul_sub,abs_mul]
      refine (mul_le_mul ((A_tau n a).trans (tau_T (haB.trans hB)))
        (block_bound hC hGrh hn ha1 hq hqn hX) (abs_nonneg _) ht.le).trans ?_
      refine (mul_le_mul_of_nonneg_left (add_le_add
        (mul_le_mul_of_nonneg_left (sqrt_weight ha1 haB hX)
          (by positivity : 0 ≤ 9 * C * T n ^ 2))
        (le_refl (4 * T n * (U n : ℝ)))) ht.le).trans_eq ?_
      unfold D
      ring
    _ ≤ D * T n + (B : ℝ) * (4 * T n ^ 2 * (U n : ℝ)) := by
      rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel]
      exact add_le_add_left (mul_le_mul_of_nonneg_left ((harmonic hB).trans (J_T n)) hd) _
    _ = _ := by unfold D; ring

lemma final_bound {K C : ℝ} (hK : Harm K) (hC : 0 < C) (hGrh : GrhBound C)
    {n B q X : ℕ} (hn : 1 ≤ n) (hB : B ≤ n) (hq : 0 < q) (hqn : q ≤ n) (hX : X ≤ n) :
    |AP n q X (V n (U n) B)| ≤ (2 * K + 9 * C + 4) * T n ^ 40 * apCost n B q := by
  have hs := S_pos n
  have ht := T_pos n
  have hk : 0 < K := zero_lt_one.trans_le hK.1
  let m := ∑ a ∈ Icc 1 B, A n a * ((X : ℝ) / (a : ℝ) * density n q (a.gcd q))
  have he := error_bound hC hGrh hn hB hq hqn hX
  have hm := main_bound hK hB hq hqn hX
  calc
    _ ≤ |m| + |AP n q X (V n (U n) B) - m| := by
      rw [add_comm]
      simpa only [sub_add_cancel] using abs_add_le (AP n q X (V n (U n) B) - m) m
    _ ≤ _ := by
      refine (add_le_add hm he).trans ?_
      unfold apCost
      rw [← add_assoc, mul_add, mul_add]
      have h1 : 2 * K ≤ 2 * K + 9 * C + 4 := by linarith
      have h2 : 9 * C ≤ 2 * K + 9 * C + 4 := by linarith
      have h3 : (4 : ℝ) ≤ 2 * K + 9 * C + 4 := by linarith
      have hpow := T_one n
      gcongr <;> norm_num

end B12P.VAP
