import Mathlib

open Finset

private def trB (n : ℕ) (v : ℕ → ℝ) :=
  ∑ k ∈ range (n+1), (n.choose k : ℝ) * v k

private theorem trStep (n : ℕ) (v : ℕ → ℝ) :
    trB (n+1) v = trB n v + trB n (fun k => v (k+1)) := by
  unfold trB
  rw [sum_range_succ',sum_range_succ' (fun k => (n.choose k : ℝ) * v k)]
  simp only [Nat.choose_succ_succ,Nat.cast_add,add_mul,sum_add_distrib,Nat.choose_zero_right]
  rw [sum_range_succ (fun k => (n.choose (k+1) : ℝ) * v (k+1)), Nat.choose_eq_zero_of_lt (by omega : n < n+1)]
  ring

private def trE {n : ℕ} (a : Fin n → ℝ) (k : ℕ) :=
  ∑ T ∈ (univ : Finset (Fin n)).powersetCard k, ∏ i ∈ T, a i

private theorem trMul {n : ℕ} (a : Fin n → ℝ) (ha : ∀ i, 0 ≤ a i ∧ a i ≤ 1)
    (k : ℕ) : trE a k * (∑ i, a i) ≤ (k:ℝ) * trE a k + (k+1:ℝ) * trE a (k+1) := by
  classical
  let U := (univ : Finset (Fin n))
  let f := fun T : Finset (Fin n) => ∏ i ∈ T, a i
  have pos (T) : 0 ≤ f T := prod_nonneg fun i _ => (ha i).1
  have diff (i : Fin n) :
      (∑ T ∈ U.powersetCard k with i ∉ T, f T * a i) =
      ∑ T ∈ U.powersetCard (k+1) with i ∈ T, f T := by
    refine sum_bij' (fun T _ => insert i T) (fun T _ => T.erase i) ?_ ?_ ?_ ?_ ?_
    · intro T h
      obtain ⟨hT,hi⟩ := mem_filter.mp h
      exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,by
        rw [card_insert_of_notMem hi,(mem_powersetCard.mp hT).2]⟩,mem_insert_self _ _⟩
    · intro T h
      obtain ⟨hT,hi⟩ := mem_filter.mp h
      exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,by
        rw [card_erase_of_mem hi,(mem_powersetCard.mp hT).2]; omega⟩,notMem_erase _ _⟩
    · exact fun T h => erase_insert (mem_filter.mp h).2
    · exact fun T h => insert_erase (mem_filter.mp h).2
    · intro T h
      simp [f,prod_insert (mem_filter.mp h).2,mul_comm]
  have count (m : ℕ) :
      (∑ i, ∑ T ∈ U.powersetCard m with i ∈ T, f T) = (m:ℝ) * trE a m := by
    simp only [sum_filter]
    rw [sum_comm]
    unfold trE
    rw [mul_sum]
    refine sum_congr rfl fun T h => ?_
    rw [← sum_filter]
    simp [(mem_powersetCard.mp h).2, f]
  calc
    _ = ∑ i, ∑ T ∈ U.powersetCard k, f T * a i := by simp [trE, U,f,mul_sum,sum_mul]
    _ ≤ ∑ i, ((∑ T ∈ U.powersetCard k with i ∈ T, f T) +
      ∑ T ∈ U.powersetCard (k+1) with i ∈ T, f T) := by
      refine sum_le_sum fun i _ => ?_
      rw [← diff,← sum_filter_add_sum_filter_not (U.powersetCard k) (fun T => i ∈ T)]
      exact add_le_add_left (sum_le_sum fun T _ => mul_le_of_le_one_right (pos _) (ha i).2) _
    _ = _ := by rw [sum_add_distrib, count, count, Nat.cast_add,Nat.cast_one]

private theorem trPow {n : ℕ} (a : Fin n → ℝ) (ha : ∀ i, 0 ≤ a i ∧ a i ≤ 1)
    (m : ℕ) : (∑ i, a i)^(m+1) ≤ ((m+1).factorial:ℝ) *
      trB m (fun k => trE a (k+1)) := by
  have pos (k) : 0 ≤ trE a k := sum_nonneg fun _ _ => prod_nonneg fun i _ => (ha i).1
  induction m with
  | zero =>
    have h := trMul a ha 0
    simpa [trB,show trE a 0 = 1 from by simp [trE]] using h
  | succ m ih =>
    rw [pow_succ _ (m+1),trStep,Nat.factorial_succ]
    refine (mul_le_mul_of_nonneg_right ih (sum_nonneg fun i _ => (ha i).1)).trans ?_
    rw [mul_assoc,Nat.cast_mul,mul_comm ((m+1+1:ℕ):ℝ), mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    unfold trB
    rw [← sum_add_distrib,sum_mul,mul_sum]
    refine sum_le_sum fun k hk => ?_
    have le : k+1 ≤ m+1 := mem_range.mp hk
    have h1 : ((k+1 : ℕ):ℝ) ≤ ((m+1+1:ℕ):ℝ) := by exact_mod_cast (show k+1 ≤ m+1+1 by omega)
    have h2 : ((k+1 : ℕ):ℝ)+1 ≤ ((m+1+1:ℕ):ℝ) := by exact_mod_cast Nat.succ_le_succ le
    have h := (trMul a ha (k+1)).trans (add_le_add (mul_le_mul_of_nonneg_right h1 (pos _))
      (mul_le_mul_of_nonneg_right h2 (pos _)))
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α:=ℝ) (m.choose k))).trans_eq (by ring)

private theorem trShift (m : ℕ) (v : ℕ → ℝ) :
    trB m (fun k => v (k+1)) = ∑ k ∈ Icc 1 (m+1), ((m+1-1).choose (k-1):ℝ) * v k := by
  unfold trB
  refine sum_bij' (fun k _ => k+1) (fun k _ => k-1) ?_ ?_ ?_ ?_ ?_
  · intro k hk; simp at * <;> omega
  · intro k hk; simp at * <;> omega
  · intro k _; simp
  · intro k hk; simp at hk ⊢ <;> omega
  · intro k _; simp

theorem Conjectures.EdgePublic.TothForcedTransportMoments : (
by
  classical
  exact (∀ (n p : ℕ), 0 < p →
∀ (Ω : Type) [Fintype Ω] (w : Ω → ℝ) (a : Ω → Fin n → ℝ) (b : ℝ),
(∀ ω, 0 ≤ w ω) → (∑ ω, w ω) = 1 → 0 ≤ b →
(∀ ω i, 0 ≤ a ω i ∧ a ω i ≤ 1) →
(∀ k ∈ Finset.Icc 1 p,
 (∑ ω, w ω * ∑ T ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
    ∏ i ∈ T, a ω i) ≤ b^k) →
(∑ ω, w ω * (∑ i, a ω i)^p) ≤
 (p.factorial:ℝ) * (∑ k ∈ Finset.Icc 1 p, ((p-1).choose (k-1):ℝ)*b^k) ∧
(∑ ω, w ω * (∑ i, a ω i)^p) ≤ (p.factorial:ℝ)*(1+b)^p ∧
∀ (K : ℝ) (u : ℕ → ℝ), 0 < K → u 0 ≤ K →
 (∀ i, u (i+1) ≤ u i + K/2) →
 (∀ i, (∀ j ≤ i, u j ≤ K) → u i ≤ K/2) →
 ∀ i, u i ≤ K/2)
) := by
  classical
  intro n p hp Ω _ w a b hw _ hb ha bound
  obtain _ | m := p
  · omega
  have main : (∑ ω, w ω * (∑ i, a ω i)^(m+1)) ≤
      ((m+1).factorial:ℝ) * trB m (fun k => b^(k+1)) := by
    calc
      _ ≤ ∑ ω, w ω * (((m+1).factorial:ℝ) * trB m (fun k => trE (a ω) (k+1))) :=
        sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (trPow _ (ha ω) _) (hw ω)
      _ = ((m+1).factorial:ℝ) * (∑ k ∈ range (m+1), (m.choose k:ℝ) *
            ∑ ω, w ω * trE (a ω) (k+1)) := by
        simp only [trB, mul_sum]
        rw [sum_comm]
        exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply sum_le_sum
        intro k hk
        exact mul_le_mul_of_nonneg_left (bound (k+1) (mem_Icc.mpr ⟨by omega,mem_range.mp hk⟩))
          (by positivity)
  refine ⟨by rwa [← trShift m (fun k => b^k)],main.trans ?_,?_⟩
  · apply mul_le_mul_of_nonneg_left _ (by positivity)
    have he : trB m (fun k => b^(k+1)) = b * (b+1)^m := by
      rw [add_pow]
      unfold trB
      rw [mul_sum]
      refine sum_congr rfl fun i _ => ?_
      simp only [one_pow,pow_succ]
      ring
    rw [he,add_comm (1:ℝ),pow_succ,mul_comm b]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  intro K u hK h0 step guard i
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    apply guard i
    intro j hj
    cases j with
    | zero => exact h0
    | succ j =>
      have := ih j (by omega)
      linarith [step j]

