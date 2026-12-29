import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Ring

namespace FlagGrowth

open Finset Nat

-- 以 t 为切点比较任意两行的阶乘，避免使用渐近误差。
private theorem tangent (t n : ℕ) :
    t.factorial * t ^ n ≤ n.factorial * t ^ t := by
  rcases le_total t n with h | h
  · calc
      _ = (t.factorial * t ^ (n-t)) * t ^ t := by
        rw [mul_assoc, ← pow_add, Nat.sub_add_cancel h]
      _ ≤ _ := Nat.mul_le_mul_right _ (factorial_mul_pow_sub_le_factorial h)
  · have a : t.factorial ≤ n.factorial * t ^ (t-n) := by
      have b := ascFactorial_le_pow_add n (t-n)
      rw [Nat.add_sub_of_le h] at b
      simpa only [factorial_mul_ascFactorial, Nat.add_sub_of_le h] using
        Nat.mul_le_mul_left n.factorial b
    calc
      _ ≤ n.factorial * t ^ (t-n) * t ^ n := Nat.mul_le_mul_right _ a
      _ = _ := by rw [mul_assoc, ← pow_add, Nat.sub_add_cancel h]

private theorem shift (a m j : ℕ) (hm : 0 < m) (ha : a ≤ m) (hj : j ≤ 12) :
    (a+j).factorial ≤ a.factorial * (m+1)^48 := by
  have h : a+12 ≤ (m+1)^4 := by
    calc
      _ ≤ (m+1)*2^3 := by omega
      _ ≤ (m+1)*(m+1)^3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
      _ = _ := by ring
  calc
    _ ≤ (a+12).factorial := factorial_le (by omega)
    _ = a.factorial * (a+1).ascFactorial 12 := (factorial_mul_ascFactorial _ _).symm
    _ ≤ a.factorial * (a+12)^12 := Nat.mul_le_mul_left _ (ascFactorial_le_pow_add _ _)
    _ ≤ a.factorial * ((m+1)^4)^12 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h _)
    _ = _ := by rw [← pow_mul]

-- 未被选入的末行对应 n = 0，无须假设它接近首行。
private theorem row (a t m j n : ℕ) (hm : 0 < m) (ht : 0 < t) (ha : a ≤ m)
    (hat : a ≤ t) (htm : t ≤ m+1) (hj : j ≤ 12) (h : n = 0 ∨ t ≤ a+15) :
    (a+j).factorial * t^n ≤ n.factorial * t^a * (m+1)^63 := by
  have b : a.factorial * t^n ≤ n.factorial * t^a * (m+1)^15 := by
    rcases h with rfl | h
    · simp only [pow_zero, mul_one, factorial_zero, one_mul]
      exact (a.factorial_le_pow.trans (Nat.pow_le_pow_left hat a)).trans
        (Nat.le_mul_of_pos_right _ (by positivity))
    · calc
        _ ≤ t.factorial * t^n := Nat.mul_le_mul_right _ (factorial_le hat)
        _ ≤ n.factorial * t^t := tangent _ _
        _ ≤ n.factorial * t^(a+15) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right ht h)
        _ = n.factorial * t^a * t^15 := by rw [pow_add, mul_assoc]
        _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left htm _)
  calc
    _ ≤ a.factorial * (m+1)^48 * t^n := Nat.mul_le_mul_right _ (shift a m j hm ha hj)
    _ = a.factorial * t^n * (m+1)^48 := mul_right_comm _ _ _
    _ ≤ n.factorial * t^a * (m+1)^15 * (m+1)^48 := Nat.mul_le_mul_right _ b
    _ = _ := by rw [mul_assoc, ← pow_add]

private theorem countVectors (s : Finset (Fin 13)) (m : ℕ) :
    (piAntidiag s m).card ≤ (m+1)^13 := by
  classical
  let S := piAntidiag s m
  have le (x : S) (i : Fin 13) : x.val i ≤ m := by
    obtain ⟨h, h'⟩ := mem_piAntidiag.mp x.property
    by_cases hi : x.val i = 0
    · simp [hi]
    · exact (single_le_sum (f := x.val) (fun _ _ => Nat.zero_le _) (h' i hi)).trans_eq h
  let enc : S → Fin 13 → Fin (m+1) := fun x i => ⟨x.val i, Nat.lt_succ_of_le (le x i)⟩
  have inj : Function.Injective enc := by
    intro x y e
    exact Subtype.ext (funext fun i => congrArg Fin.val (congrFun e i))
  simpa [S, Fintype.card_fun] using Fintype.card_le_of_injective enc inj

set_option maxHeartbeats 800000 in
theorem dimension (r : Fin 13) (m M D : ℕ) (μ : Fin 13 → ℕ)
    (hm : 0 < m) (hμ : Antitone μ) (hs : (∑ i, μ i) = m)
    (h₁ : μ 0 ≤ M) (h₂ : M ≤ μ r + 14)
    (hd : D * (∏ i, Nat.factorial (μ i + (12-i.val))) =
      Nat.factorial m * (∏ i, ∏ j ∈ Finset.univ.filter (fun j : Fin 13 => i < j),
        (μ i + j.val - (μ j + i.val)))) :
    (r.val+1)^m ≤ D * (m+1)^832 := by
  classical
  let s := Iic r
  let t := μ 0 + 1
  let B := ∏ i, Nat.factorial (μ i + (12-i.val))
  have hB : 0 < B := prod_pos fun _ _ => factorial_pos _
  have hD : m.factorial ≤ D * B := by
    unfold B
    rw [hd]
    apply Nat.le_mul_of_pos_right
    refine prod_pos fun i _ => prod_pos fun j hj => ?_
    have h := (mem_filter.mp hj).2
    have h' := hμ h.le
    omega
  have h0 (i : Fin 13) : μ i ≤ m :=
    (single_le_sum (f := μ) (fun _ _ => Nat.zero_le _) (mem_univ i)).trans_eq hs
  have bound (ν : Fin 13 → ℕ) (hν : ν ∈ piAntidiag s m) :
      Nat.multinomial s ν ≤ D * (m+1)^819 := by
    obtain ⟨sn, supp⟩ := mem_piAntidiag.mp hν
    have off (i : Fin 13) (hi : i ∉ s) : ν i = 0 := by
      by_contra ne
      exact hi (supp i ne)
    have sn' : ∑ i, ν i = m := by
      rw [← sn]
      exact (sum_subset (subset_univ s) (fun i _ hi => off i hi)).symm
    have fn : (∏ i, (ν i).factorial) = ∏ i ∈ s, (ν i).factorial :=
      (prod_subset (subset_univ s) (fun i _ hi => by simp [off i hi])).symm
    have hrow (i : Fin 13) :=
      row (μ i) t m (12-i.val) (ν i) hm (Nat.succ_pos _) (h0 i)
        ((hμ (Fin.zero_le i)).trans (Nat.le_succ _)) (Nat.succ_le_succ (h0 0))
        (by omega) (by
          by_cases hi : i ∈ s
          · right
            have := hμ (mem_Iic.mp hi)
            unfold t
            omega
          · exact Or.inl (off i hi))
    have hprod := prod_le_prod (s := univ) (fun i _ => hrow i)
    simp only [prod_mul_distrib, fn] at hprod
    rw [prod_pow_eq_pow_sum _ ν, prod_pow_eq_pow_sum _ μ, sn', hs, prod_const,
      card_univ, Fintype.card_fin, ← pow_mul] at hprod
    have hb : B ≤ (∏ i ∈ s, (ν i).factorial) * (m+1)^819 := by
      apply Nat.le_of_mul_le_mul_right _ (show 0 < t^m by unfold t; positivity)
      rw [mul_right_comm _ ((m+1)^819)]
      exact hprod
    apply Nat.le_of_mul_le_mul_left _ hB
    calc
      _ ≤ ((∏ i ∈ s, (ν i).factorial) * (m+1)^819) * Nat.multinomial s ν :=
        Nat.mul_le_mul_right _ hb
      _ = m.factorial * (m+1)^819 := by
        rw [mul_right_comm, Nat.multinomial_spec, sn]
      _ ≤ D * B * (m+1)^819 := Nat.mul_le_mul_right _ hD
      _ = _ := by rw [mul_comm D B, mul_assoc]
  have expand := Finset.sum_pow_eq_sum_piAntidiag s (fun _ => (1 : ℕ)) m
  simp only [sum_const, smul_eq_mul, mul_one, one_pow, prod_const_one, Nat.cast_id] at expand
  have card : s.card = r.val+1 := Fin.card_Iic r
  rw [← card, expand]
  calc
    _ ≤ ∑ _ν ∈ piAntidiag s m, D * (m+1)^819 := sum_le_sum bound
    _ = (piAntidiag s m).card * (D * (m+1)^819) := by rw [sum_const, smul_eq_mul]
    _ ≤ (m+1)^13 * (D * (m+1)^819) := Nat.mul_le_mul_right _ (countVectors s m)
    _ = _ := by rw [mul_left_comm, ← pow_add]

end FlagGrowth
