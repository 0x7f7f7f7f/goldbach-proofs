import Conjectures.TriangleLogSaving.Zk01.Defs

noncomputable section
open MeasureTheory ZE Finset
open scoped Real
namespace SharpZ

/- The odd grid annihilates low cosine frequencies by telescoping. -/
private def node (L j : ℕ) : ℝ := (2 * (j : ℝ) + 1) * (π / L)

private lemma node_orth {L k : ℕ} (hk : 0 < k) (h : k < L) :
    ∑ j ∈ range L, Real.cos ((k : ℝ) * node L j) = 0 := by
  have hL : (0 : ℝ) < L := by exact_mod_cast hk.trans h
  let t : ℝ := (k : ℝ) * (π / L)
  have ht : 0 < Real.sin t := by
    apply Real.sin_pos_of_pos_of_lt_pi
    · unfold t
      positivity
    · unfold t
      rw [← mul_div_assoc, div_lt_iff₀ hL, mul_comm π]
      exact mul_lt_mul_of_pos_right (by exact_mod_cast h) Real.pi_pos
  apply mul_left_cancel₀ (show 2 * Real.sin t ≠ 0 by positivity)
  rw [mul_zero, mul_sum]
  let f := fun j : ℕ => Real.sin (2 * (j : ℝ) * t)
  calc
    _ = ∑ j ∈ range L, (f (j+1) - f j) := by
      refine sum_congr rfl fun j _ => ?_
      unfold f
      rw [Real.sin_sub_sin]
      unfold node t
      push_cast
      ring_nf
    _ = 0 := by
      rw [sum_range_sub]
      unfold f t
      rw [show 2 * (L : ℝ) * (k * (π / L)) = ((2*k : ℕ) : ℝ) * π by
        push_cast
        field_simp]
      rw [Real.sin_nat_mul_pi]
      simp

private def wt (L j : ℕ) : ℝ := Real.cos (π / L) - Real.cos (node L j)

private lemma wt_pos {L j : ℕ} (hL : 4 ≤ L) (hj : j ∈ range L) : 0 ≤ wt L j := by
  have hLp : (0 : ℝ) < L := by exact_mod_cast (show 0 < L by omega)
  have hh : (j : ℝ) + 1 ≤ L := by exact_mod_cast (mem_range.mp hj)
  have hπ : 0 ≤ π / (L : ℝ) := by positivity
  unfold wt
  apply sub_nonneg.mpr
  by_cases h : node L j ≤ π
  · apply Real.cos_le_cos_of_nonneg_of_le_pi hπ h
    unfold node
    exact le_mul_of_one_le_left hπ (by simp)
  · rw [← Real.cos_two_pi_sub (node L j)]
    apply Real.cos_le_cos_of_nonneg_of_le_pi hπ (by linarith)
    unfold node
    have he : (L : ℝ) * (π / L) = π := by field_simp
    nlinarith [mul_le_mul_of_nonneg_right hh hπ]

private def coeff (L k : ℕ) : ℝ :=
  ∑ j ∈ range L, wt L j * Real.cos ((k : ℝ) * node L j)

private lemma wt_sum {L : ℕ} (hL : 4 ≤ L) :
    ∑ j ∈ range L, wt L j = (L : ℝ) * Real.cos (π / L) := by
  have he := node_orth (k := 1) (L := L) (by decide) (by omega)
  simp only [Nat.cast_one, one_mul] at he
  simp [wt, sum_sub_distrib, he]

private lemma coeff_low {L k : ℕ} (hk : k+2 < L) :
    2 * coeff L (k+1) = - ∑ j ∈ range L, Real.cos ((k : ℝ) * node L j) := by
  unfold coeff
  rw [mul_sum]
  calc
    _ = ∑ j ∈ range L, (2 * Real.cos (π / L) * Real.cos (((k+1 : ℕ) : ℝ) * node L j) -
        Real.cos (((k+2 : ℕ) : ℝ) * node L j) - Real.cos ((k : ℝ) * node L j)) := by
      refine sum_congr rfl fun j _ => ?_
      unfold wt
      push_cast
      have H := Real.cos_add_cos ((k+2 : ℝ) * node L j) ((k : ℝ) * node L j)
      rw [show ((k+2 : ℝ) * node L j + k * node L j) / 2 = (k+1 : ℝ) * node L j by ring,
        show ((k+2 : ℝ) * node L j - k * node L j) / 2 = node L j by ring] at H
      linarith
    _ = _ := by
      rw [sum_sub_distrib, sum_sub_distrib, ← mul_sum, node_orth (Nat.succ_pos k) (by omega),
        node_orth (by omega) hk]
      ring

/- The triangular cosine polynomial is a square modulus. -/
private lemma fejer_aux (x : ℝ) (M : ℕ) :
    (∑ j ∈ range (M+1), Real.cos ((j : ℝ) * x)) ^ 2 +
    (∑ j ∈ range (M+1), Real.sin ((j : ℝ) * x)) ^ 2 =
    (M : ℝ) + 1 + 2 * ∑ k ∈ range M,
      ((M : ℝ) - k) * Real.cos (((k+1 : ℕ) : ℝ) * x) := by
  induction M with
  | zero => simp
  | succ M ih =>
    have cross :
        (∑ j ∈ range (M+1), Real.cos ((j : ℝ) * x)) * Real.cos (((M+1 : ℕ) : ℝ) * x) +
        (∑ j ∈ range (M+1), Real.sin ((j : ℝ) * x)) * Real.sin (((M+1 : ℕ) : ℝ) * x) =
        ∑ k ∈ range (M+1), Real.cos (((k+1 : ℕ) : ℝ) * x) := by
      rw [sum_mul, sum_mul, ← sum_add_distrib,
        ← sum_range_reflect (fun k => Real.cos (((k+1 : ℕ) : ℝ) * x)) (M+1)]
      refine sum_congr rfl fun j hj => ?_
      rw [mul_comm, mul_comm (Real.sin _), ← Real.cos_sub]
      have h : j ≤ M := Nat.le_of_lt_succ (mem_range.mp hj)
      rw [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_add, Nat.cast_sub h]
      congr 1
      ring
    have weights :
        (∑ k ∈ range (M+1), (((M+1 : ℕ) : ℝ) - k) * Real.cos (((k+1 : ℕ) : ℝ) * x)) =
        (∑ k ∈ range M, ((M : ℝ) - k) * Real.cos (((k+1 : ℕ) : ℝ) * x)) +
        ∑ k ∈ range (M+1), Real.cos (((k+1 : ℕ) : ℝ) * x) := by
      rw [sum_range_succ, sum_range_succ (fun k => Real.cos (((k+1 : ℕ) : ℝ) * x)),
        ← add_assoc, ← sum_add_distrib]
      congr 1
      · refine sum_congr rfl fun k _ => ?_
        push_cast
        ring
      · push_cast
        ring
    rw [weights, sum_range_succ (fun j => Real.cos ((j : ℝ) * x)) (M+1),
      sum_range_succ (fun j => Real.sin ((j : ℝ) * x)) (M+1)]
    have hh := Real.cos_sq_add_sin_sq (((M+1 : ℕ) : ℝ) * x)
    rw [Nat.cast_succ] at cross hh ⊢
    linarith

private lemma fejer_pair (x θ : ℝ) (M : ℕ) :
    0 ≤ (M : ℝ) + 1 + ∑ k ∈ range M, 2 * ((M : ℝ) - k) *
      Real.cos (((k+1 : ℕ) : ℝ) * x) * Real.cos (((k+1 : ℕ) : ℝ) * θ) := by
  have aux (t : ℝ) := (fejer_aux t M) ▸
    (show 0 ≤ (∑ j ∈ range (M+1), Real.cos ((j : ℝ) * t)) ^ 2 +
      (∑ j ∈ range (M+1), Real.sin ((j : ℝ) * t)) ^ 2 from add_nonneg (sq_nonneg _) (sq_nonneg _))
  have he :
      (∑ k ∈ range M, ((M : ℝ) - k) * Real.cos (((k+1 : ℕ) : ℝ) * (x+θ))) +
      (∑ k ∈ range M, ((M : ℝ) - k) * Real.cos (((k+1 : ℕ) : ℝ) * (x-θ))) =
      ∑ k ∈ range M, 2 * ((M : ℝ) - k) *
        Real.cos (((k+1 : ℕ) : ℝ) * x) * Real.cos (((k+1 : ℕ) : ℝ) * θ) := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun k _ => ?_
    rw [mul_add, mul_sub, Real.cos_add, Real.cos_sub]
    ring
  rw [← he]
  linarith [aux (x+θ), aux (x-θ)]

private def amp (L M n : ℕ) : ℝ := 2 * coeff L n * ((M : ℝ) + 1 - n)

private lemma average {L : ℕ} (hL : 4 ≤ L) (M : ℕ) (θ : ℝ) :
    0 ≤ ((M : ℝ)+1) * ((L : ℝ) * Real.cos (π / L)) +
      ∑ k ∈ range M, amp L M (k+1) * Real.cos (((k+1 : ℕ) : ℝ) * θ) := by
  have hp := sum_nonneg (s := range L) (fun j hj =>
    mul_nonneg (wt_pos hL hj) (fejer_pair (node L j) θ M))
  simp only [mul_add _ ((M : ℝ)+1), mul_sum, sum_add_distrib] at hp
  rw [← sum_mul, wt_sum hL, sum_comm, mul_comm (_ * Real.cos _)] at hp
  convert hp using 2
  refine sum_congr rfl fun k _ => ?_
  unfold amp coeff
  rw [mul_sum, sum_mul, sum_mul]
  refine sum_congr rfl fun j _ => ?_
  push_cast
  ring

private lemma drop_low {L M : ℕ} (hL : 4 ≤ L) (hM : L ≤ M) (θ : ℝ) :
    (∑ k ∈ range M, amp L M (k+1) * Real.cos (((k+1 : ℕ) : ℝ) * θ)) =
    -(L : ℝ) * M * Real.cos θ +
      ∑ n ∈ Icc (L-1) M, amp L M n * Real.cos ((n : ℝ) * θ) := by
  let f := fun n : ℕ => amp L M n * Real.cos ((n : ℝ) * θ)
  change (∑ k ∈ range M, f (k+1)) = _ + ∑ n ∈ Icc (L-1) M, f n
  rw [← sum_range_add_sum_Ico (fun k => f (k+1)) (show L-2 ≤ M by omega),
    sum_Ico_add' f, show L-2+1 = L-1 by omega,
    show Ico (L-1) (M+1) = Icc (L-1) M by ext; simp]
  congr 1
  rw [sum_eq_single_of_mem 0 (mem_range.mpr (by omega))]
  · unfold f amp
    rw [coeff_low (by omega)]
    simp
  · intro k hk hne
    have hk' := mem_range.mp hk
    unfold f amp
    rw [coeff_low (by omega), node_orth (by omega) (by omega)]
    ring

theorem grid : ∀ L : ℕ, 4 ≤ L → ∀ ε : ℝ, 0 < ε →
    ∃ M : ℕ, ∃ a : ℕ → ℝ, ∀ θ : ℝ, Real.cos θ ≤
      Real.cos (π / (L:ℝ)) + ε + ∑ k ∈ Finset.Icc (L-1) M, a k * Real.cos ((k:ℝ)*θ) := by
  intro L hL ε hε
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  let M := n + 1 + L
  have hM : L ≤ M := by omega
  have hLp : (0 : ℝ) < L := by exact_mod_cast (show 0 < L by omega)
  have hMp : (0 : ℝ) < M := by exact_mod_cast (show 0 < M by omega)
  have he : 1 ≤ ε * (M : ℝ) := by
    apply le_trans ((div_lt_iff₀ (by positivity)).mp hn).le
    exact mul_le_mul_of_nonneg_left (by unfold M; push_cast; linarith) hε.le
  refine ⟨M, fun n => amp L M n / ((L : ℝ)*M), fun θ => ?_⟩
  have h := average hL M θ
  rw [drop_low hL hM] at h
  simp_rw [div_mul_eq_mul_div, ← sum_div]
  apply le_of_mul_le_mul_right _ (mul_pos hLp hMp)
  rw [add_mul, div_mul_cancel₀ _ (mul_pos hLp hMp).ne']
  linarith [mul_le_mul_of_nonneg_left ((Real.cos_le_one (π / L)).trans he) hLp.le]

end SharpZ
