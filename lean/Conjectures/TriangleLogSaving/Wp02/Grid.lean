import Conjectures.TriangleLogSaving.Wp02.Step

/- Adapted from WP03 Two by allezgavin and the grid and budget estimates
   of kamyururi in D02dV2 and D02aV2. -/
noncomputable section
namespace WLo
open Finset ZLayer
open ZUpper (Jc)

private lemma diffTwo (h x : ℕ) : (∑ n ∈ Ioc (x-h) x, z n) = diff err h x := by
  have he : Icc 1 x = Icc 1 (x-h) ∪ Ioc (x-h) x := by
    ext t
    simp only [mem_Icc, mem_union, mem_Ioc]
    omega
  have hd : Disjoint (Icc 1 (x-h)) (Ioc (x-h) x) := by
    rw [disjoint_left]
    simp only [mem_Icc, mem_Ioc]
    omega
  change _ = (∑ n ∈ Icc 1 x, z n) - ∑ n ∈ Icc 1 (x-h), z n
  rw [he, sum_union hd]
  ring

private lemma transferTwo (m i : ℕ) (hi : i ≤ m) :
    A m (m-i) ≤ 2 / ((2^m : ℕ):ℝ) * (mass err (2^m) (2^i)/(2*(2:ℝ)^i)) := by
  unfold A
  dsimp only
  rw [show m-(m-i) = i by omega]
  simp only [diffTwo,Nat.cast_pow,Nat.cast_ofNat]
  have hm : (∑ x ∈ Ico 1 (2^m), diff err (2^i) x ^ 2) ≤ mass err (2^m) (2^i) := by
    apply sum_le_sum_of_subset_of_nonneg
    · intro x hx
      exact mem_range.mpr (lt_trans (mem_Ico.mp hx).2 (Nat.lt_succ_self _))
    · exact fun _ _ _ => sq_nonneg _
  refine (div_le_div_of_nonneg_right hm (by positivity)).trans_eq ?_
  field_simp

private lemma logCost {X : ℝ} (hx : 2 ≤ X) : Real.log (2*X)^2 ≤ 8*X := by
  have h : 0 < 2*X := by linarith
  have ht := Real.log_le_sub_one_of_pos (Real.sqrt_pos.2 h)
  rw [Real.log_sqrt h.le] at ht
  have hl := pow_le_pow_left₀ (Real.log_nonneg (show 1 ≤ 2*X by linarith))
    (show Real.log (2*X) ≤ 2 * Real.sqrt (2*X) by linarith) 2
  rw [mul_pow, Real.sq_sqrt h.le] at hl
  linarith

private lemma rowIndex {m j r : ℕ} (hj : j ≤ m) (hr : r ∈ wid (2^m) (2^(m-j))) :
    r ≤ j ∧ 2 ≤ Y (m-r) ∧ Y (m-j) ≤ Y (m-r) := by
  obtain ⟨hw,hh⟩ := mem_filter.mp hr
  have hg := (mem_filter.mp hw).2
  unfold grid at hg hh
  push_cast at hg hh
  have hrj : r ≤ j := by
    rw [le_div_iff₀ (by positivity), ← pow_add, pow_le_pow_iff_right₀
      (by norm_num : (1:ℝ) < 2)] at hh
    omega
  unfold Y
  rw [pow_sub₀ _ (by norm_num : (2:ℝ) ≠ 0) (hrj.trans hj)]
  exact ⟨hrj,hg,hh⟩

private lemma budgetNN (m j r : ℕ) : 0 ≤ bd m j r := by
  have := ypos (m-r)
  exact add_nonneg (ZUpper.budget_pos this (ypos (j-r)) _)
    (ZUpper.budget_pos (by positivity) (ypos (j-r)) _)

private lemma rowEstimate (hrh : RiemannHypothesis) :
    ∃ C : ℝ, 0 < C ∧ ∀ m j : ℕ, j ≤ m → ∀ r ∈ wid (2^m) (2^(m-j)),
      Jc (grid (2^m) r) (Y (m-j)) / Y (m-j) ≤
        C * Y m * ((1/2:ℝ)^r * bd m j r + 8 * (1/2:ℝ)^r) := by
  obtain ⟨C,hC,hest⟩ := ZUpper.final_est hrh
  refine ⟨C,hC,?_⟩
  intro m j hj r hr
  obtain ⟨hrj,hx,hix⟩ := rowIndex hj hr
  let X := Y (m-r)
  let H := Y (m-j)
  let T := Y (j-r)
  have hX : 0 < X := ypos _
  have hH : 0 < H := ypos _
  have hH1 : 1 ≤ H := ypos1 _
  have hmul : T*H = X := by
    unfold T H X Y
    rw [← pow_add, show j-r+(m-j) = m-r by omega]
  have hlo : X/(2*H) < T := by
    rw [div_lt_iff₀ (by positivity)]
    linarith
  have hhi : T ≤ X/H := (le_div_iff₀ hH).mpr hmul.le
  have hsq : X^2 = (2:ℝ)^(2*(m-r)) := by
    unfold X Y
    rw [← pow_mul, Nat.mul_comm (m-r)]
  have ht : (2:ℝ)^(2*(m-r)) < 2*X^2 := by rw [← hsq]; nlinarith
  have he : Jc X H ≤ C * (H*X*bd m j r + Real.log (2*X)^2) :=
    (hest X H (j-r) (2*(m-r)) hx hH1 hix hlo hhi hsq.le ht).2.2
  have hg : grid (2^m) r = X := by
    unfold grid X Y
    push_cast
    rw [pow_sub₀ _ (by norm_num : (2:ℝ) ≠ 0) (hrj.trans hj)]
    simp only [div_eq_mul_inv]
  have hscale : Y m * (1/2:ℝ)^r = X := by
    unfold X Y
    rw [pow_sub₀ _ (by norm_num : (2:ℝ) ≠ 0) (hrj.trans hj), div_pow, one_pow]
    ring
  rw [hg, div_le_iff₀ hH]
  refine he.trans ?_
  have hc : Real.log (2*X)^2 ≤ H*(8*X) :=
    (logCost hx).trans (le_mul_of_one_le_left (by positivity) hH1)
  refine (mul_le_mul_of_nonneg_left (add_le_add le_rfl hc) hC.le).trans_eq ?_
  rw [← hscale]
  ring

private lemma geoGrid (k : ℕ) : (∑ r ∈ range k, (1/2:ℝ)^r) ≤ 2 := by
  rw [geom_sum_eq (by norm_num : (1/2:ℝ) ≠ 1), div_le_iff_of_neg
    (by norm_num : (1/2:ℝ)-1 < 0)]
  linarith [show 0 ≤ (1/2:ℝ)^k by positivity]

private lemma sumGrid (m j : ℕ) : 0 ≤ ∑ r ∈ range (j+1), (1/2:ℝ)^r * bd m j r :=
  sum_nonneg fun r _ => mul_nonneg (by positivity) (budgetNN m j r)

private lemma transferGrid {m j : ℕ} (hj : j ≤ m) :
    A m j ≤ 2 / Y m * (mass err (2^m) (2^(m-j))/(2*Y (m-j))) := by
  have h := transferTwo m (m-j) (Nat.sub_le m j)
  rw [show m-(m-j) = j by omega] at h
  simpa only [Y, Nat.cast_pow, Nat.cast_ofNat] using h

theorem gridBound (hrh : RiemannHypothesis) :
    ∃ C : ℝ, 0 < C ∧ ∀ m : ℕ, 4 ≤ m → ∀ j : ℕ, j ≤ m →
      A m j ≤ C * (1 + (Real.log (Y m))^2 / Y j +
        ∑ r ∈ Finset.range (j+1), (1/2:ℝ)^r * bd m j r) := by
  obtain ⟨C,hC,he⟩ := ZUpper.edge (ZUpper.jlarge hrh)
  obtain ⟨D,hD,hd⟩ := rowEstimate hrh
  refine ⟨2500*C+32*D, by positivity, ?_⟩
  intro m hm j hj
  have hn : 2 ≤ (2:ℕ)^m :=
    (show 2 ≤ (2:ℕ)^1 by decide).trans (Nat.pow_le_pow_right (by decide) (by omega))
  have hh : (2:ℕ)^(m-j) ≤ 2^m := Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _)
  have hu := mass_bound hC he hn (Nat.one_le_two_pow (n:=m-j)) hh
  simp only [Nat.cast_pow, Nat.cast_ofNat] at hu
  have hm0 := ypos m
  have hj0 := ypos j
  have hs : (∑ r ∈ wid (2^m) (2^(m-j)), Jc (grid (2^m) r) (Y (m-j)) / Y (m-j)) ≤
      D * Y m * ((∑ r ∈ range (j+1), (1/2:ℝ)^r * bd m j r) + 16) := by
    refine (sum_le_sum (hd m j hj)).trans ?_
    rw [← mul_sum]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have hsub : wid (2^m) (2^(m-j)) ⊆ range (j+1) :=
      fun r hr => mem_range.mpr (Nat.lt_succ_of_le (rowIndex hj hr).1)
    refine (sum_le_sum_of_subset_of_nonneg hsub
      (fun r _ _ => add_nonneg (mul_nonneg (by positivity) (budgetNN m j r)) (by positivity))).trans ?_
    rw [sum_add_distrib, ← mul_sum]
    linarith only [geoGrid (j+1)]
  refine (transferGrid hj).trans ?_
  refine (mul_le_mul_of_nonneg_left (hu.trans (add_le_add le_rfl hs)) (by positivity)).trans ?_
  have hy : Y (m-j) = Y m / Y j := by
    unfold Y
    rw [pow_sub₀ _ (by norm_num : (2:ℝ) ≠ 0) hj, div_eq_mul_inv]
  change 2 / Y m * (1250*C*Y (m-j)*Real.log (Y m)^2 + _) ≤ _
  rw [hy]
  let a := Real.log (Y m)^2 / Y j
  let b := ∑ r ∈ range (j+1), (1/2:ℝ)^r * bd m j r
  have ha : 0 ≤ a := by unfold a; positivity
  have hb : 0 ≤ b := sumGrid m j
  calc
    _ = 2500*C*a + 2*D*(b+16) := by
      unfold a b
      field_simp
      ring
    _ ≤ (2500*C+32*D)*(1+a+b) := by
      linarith only [hC,mul_nonneg hC.le hb,mul_nonneg hD.le ha,mul_nonneg hD.le hb]

end WLo
