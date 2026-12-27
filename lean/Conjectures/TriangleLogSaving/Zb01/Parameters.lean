import Conjectures.TriangleLogSaving.Zb01.Capacity

/- Choose the number of cells and the common multiplicity after padding. -/
noncomputable section
open Real
namespace ZeroWindow

theorem large_threshold {A : ℝ} (ha : 0 < A) (B : ℝ) :
    ∃ T₀ : ℝ, 2 ≤ T₀ ∧ ∀ T : ℝ, T₀ ≤ T → B ≤ T ∧ Large A T := by
  refine ⟨max 2 (max B (exp (2400*(A+1)))), le_max_left _ _, fun T hT => ?_⟩
  obtain ⟨h2, h⟩ := max_le_iff.mp hT
  obtain ⟨hb, he⟩ := max_le_iff.mp h
  have ht : 0 < T := by linarith
  have hl : 2400*(A+1) ≤ log T := by
    simpa only [Real.log_exp] using Real.log_le_log (exp_pos _) he
  have hp : 0 ≤ log T := by linarith
  refine ⟨hb, ht, by linarith, ?_⟩
  have hx := Real.pow_div_factorial_le_exp (log T) hp 4
  rw [Real.exp_log ht] at hx
  norm_num [Nat.factorial] at hx
  linarith [mul_le_mul_of_nonneg_right hl (pow_nonneg hp 3)]

structure Choice (S : Finset ℝ) (T : ℝ) (n p : ℕ) (b q : ℝ) : Prop where
  npos : 0 < n
  capacity : ∀ j : ℕ, j < n → (∑ y ∈ cell S T n j, mu y) ≤ p
  qeq : q = exp (-(T/(π*log T))*(π/T))
  width : 2*b = (↑(2*n*p:ℕ):ℝ)*(π/T)
  bound_p : (p:ℝ) ≤ T
  small : q^(2*n) ≤ 1/2
  cost : (↑(2*n*p:ℕ):ℝ)*(π/n)/(1-q) ≤ 2*T
  bpos : 0 < b
  inner : 2*b ≤ log T+2

private theorem grid_room {L A T n : ℝ} (hl : 10 ≤ L) (ha : 0 < A)
    (hr : 100*(A+1)*L^3 ≤ T) (hn : 0 < n) (hn' : n ≤ 2*L^2) :
    2 ≤ T/n ∧ 2*A*L+1 ≤ (T/n)/(2*π) ∧ 2*π*n ≤ T := by
  have hL : 0 < L := by linarith
  have hD : 1 ≤ 2*A*L+1 := by linarith [mul_pos ha hL]
  have h : (2*A*L+1)*(2*π)*n ≤ T := by
    calc
      _ ≤ (2*A*L+1)*8*(2*L^2) := by
        apply mul_le_mul _ hn' hn.le (by positivity)
        exact mul_le_mul_of_nonneg_left (by linarith [pi_lt_four]) (by positivity)
      _ ≤ 100*(A+1)*L^3 := by
        have h1 : 2*A*L+1 ≤ 3*(A+1)*L := by nlinarith
        nlinarith [mul_le_mul_of_nonneg_right h1 (sq_nonneg L),
          show 0 ≤ (A+1)*L^3 by positivity]
      _ ≤ T := hr
  have hπ : 2*π*n ≤ T := by
    rw [mul_assoc] at h
    exact (le_mul_of_one_le_left (by positivity) hD).trans h
  refine ⟨(le_div_iff₀ hn).mpr ?_, (le_div_iff₀ (by positivity : 0 < 2*π)).mpr
    ((le_div_iff₀ hn).mpr h), hπ⟩
  exact (mul_le_mul_of_nonneg_right (by linarith [pi_gt_three] : 2 ≤ 2*π) hn.le).trans hπ

private theorem damping {L : ℝ} (hl : 10 ≤ L) {n : ℕ} (hn : L^2 ≤ (n:ℝ)) :
    exp (-(1/L))^(2*n) ≤ 1/2 ∧ 1/(L+1) ≤ 1-exp (-(1/L)) := by
  have hL : 0 < L := by linarith
  constructor
  · rw [← Real.exp_nat_mul]
    have h : (↑(2*n:ℕ):ℝ)* -(1/L) ≤ -1 := by
      push_cast
      rw [mul_neg, neg_le_neg_iff, ← mul_div_assoc, le_div_iff₀ hL]
      nlinarith
    refine (Real.exp_le_exp.mpr h).trans ?_
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ (by norm_num) (by linarith [Real.add_one_le_exp 1])
  · rw [Real.exp_neg]
    have hpos : 0 < 1/L+1 := by positivity
    have h := inv_anti₀ hpos (Real.add_one_le_exp (1/L))
    refine le_trans ?_ (sub_le_sub_left h 1)
    apply le_of_eq
    field_simp
    ring

private theorem cost_bound {n p : ℕ} {L T q : ℝ} (ht : 0 < T) (hl : 10 ≤ L)
    (hn : L^2 ≤ (n:ℝ)) (hn0 : 0 < (n:ℝ))
    (hup : (↑(2*n*p:ℕ):ℝ)*π ≤ (L+2)*T) (hq : 1/(L+1) ≤ 1-q) :
    (p:ℝ) ≤ T ∧ (↑(2*n*p:ℕ):ℝ)*(π/n)/(1-q) ≤ 2*T := by
  have hL : 0 < L := by linarith
  constructor
  · have hbig : L+2 ≤ 2*(n:ℝ)*π := by nlinarith [pi_gt_three]
    apply le_of_mul_le_mul_left _ (show 0 < 2*(n:ℝ)*π by positivity)
    push_cast at hup
    linarith [mul_le_mul_of_nonneg_right hbig ht.le]
  · refine (div_le_div_of_nonneg_left (by positivity) (by positivity) hq).trans ?_
    rw [← mul_div_assoc, one_div, div_inv_eq_mul, div_mul_eq_mul_div, div_le_iff₀ hn0]
    have haux : (L+2)*(L+1) ≤ 2*(n:ℝ) := by nlinarith
    linarith [mul_le_mul_of_nonneg_right hup (by positivity : 0 ≤ L+1),
      mul_le_mul_of_nonneg_right haux ht.le]

theorem choose_grid {S : Finset ℝ} {A T : ℝ} (hd : Data S A T) (hl : Large A T) :
    ∃ n p : ℕ, ∃ b q : ℝ, Choice S T n p b q := by
  let L := log T
  let n := ⌈L^2⌉₊
  let x := (T/n)/(2*π)*(L+1)
  let p := ⌈x⌉₊
  let b := (↑(2*n*p:ℕ):ℝ)*(π/T)/2
  let q := exp (-(1/L))
  have ht := hl.tpos
  have h10 : 10 ≤ L := hl.log_ge
  have hL : 0 < L := by linarith
  have hn : L^2 ≤ (n:ℝ) := Nat.le_ceil _
  have hn0 : 0 < (n:ℝ) := lt_of_lt_of_le (by positivity) hn
  have hn' : (n:ℝ) ≤ 2*L^2 := by
    have h : (n:ℝ) < L^2+1 := Nat.ceil_lt_add_one (sq_nonneg _)
    nlinarith
  have hnNat : 0 < n := by exact_mod_cast hn0
  have hx : 0 < x := by unfold x; positivity
  have hp : x ≤ (p:ℝ) := Nat.le_ceil _
  have hp0 : 0 < p := Nat.ceil_pos.mpr hx
  obtain ⟨h2, hw, hr⟩ := grid_room h10 hd.apos hl.room hn0 hn'
  have hup : (↑(2*n*p:ℕ):ℝ)*π ≤ (L+2)*T := by
    have hx' : 2*π*n*x = T*(L+1) := by
      unfold x
      field_simp
    have hp' : (p:ℝ) < x+1 := Nat.ceil_lt_add_one hx.le
    push_cast
    linarith [mul_le_mul_of_nonneg_left hp'.le (show 0 ≤ 2*π*n by positivity)]
  obtain ⟨hs, hq⟩ := damping h10 hn
  obtain ⟨hpT, hc⟩ := cost_bound ht h10 hn hn0 hup hq
  refine ⟨n, p, b, q, hnNat, cell_limit hd hnNat h2 hw hp, ?_, ?_, hpT, hs, hc, ?_, ?_⟩
  · unfold q
    congr 1
    change -(1/L) = -(T/(π*L))*(π/T)
    field_simp
  · unfold b
    ring
  · unfold b
    positivity
  · unfold b
    rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0), ← mul_div_assoc, div_le_iff₀ ht]
    exact hup

end ZeroWindow
