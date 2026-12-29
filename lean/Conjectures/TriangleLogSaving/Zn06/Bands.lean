import Conjectures.TriangleLogSaving.Zn06.Wave

/- Sum the translated packets with the absolute values of the Dirichlet
   coefficients. Uniformity in the translate is important here because
   the exponential moment at 1/2 has no derivative bound. -/
noncomputable section
open MeasureTheory Finset
open scoped Real
namespace OneSide

def piece (U : ℝ → ℂ) (x : ℝ) (n : ℕ) :=
  ‖packet U (x - Real.log ((n:ℝ)+1))‖ / ((n:ℝ)+1)

def step (c y n : ℝ) := Real.log (n+c) - Real.log (n+y)

private lemma log_step {n c y : ℝ} (hn : 0 ≤ n) (hc : 0 < c) (hy : c ≤ y) :
    (y-c)/((n+1+c)*(n+1+y)) ≤ step c y (n+1) - step c y n := by
  have hy' : 0 < y := hc.trans_le hy
  have h1 : 0 < (n+c)*(n+1+y) := by positivity
  have h2 : 0 < (n+y)*(n+1+c) := by positivity
  have h := Real.log_le_sub_one_of_pos (div_pos h1 h2)
  rw [Real.log_div h1.ne' h2.ne', Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity)] at h
  have he : (n+c)*(n+1+y)/((n+y)*(n+1+c))-1 = -(y-c)/((n+y)*(n+1+c)) := by
    field_simp
    ring
  rw [he, neg_div] at h
  refine le_trans (b := (y-c)/((n+y)*(n+1+c))) ?_ ?_
  · rw [mul_comm (n+y)]
    exact div_le_div_of_nonneg_left (sub_nonneg.mpr hy) (by positivity)
      (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
  · unfold step
    linarith

private lemma majorize {p n y A L : ℝ} (_hp : 0 ≤ p) (hn : 0 < n)
    (hy : 0 < y) (ha : 0 < A) (hl : 2 ≤ L)
    (h₁ : p*n^2 ≤ 100*y*A) (h₂ : p*n ≤ 8*A) (h₃ : y*p ≤ A*L) :
    p ≤ 240*A * ((y-y/L)/((n+y/L)*(n+y))) := by
  have hl' : 0 < L := by linarith
  have hq : 2*(y/L) ≤ y := by rw [← mul_div_assoc, div_le_iff₀ hl']; nlinarith
  have hv : 0 < y/L := by positivity
  have h₄ : p*y*(y/L) ≤ A*y := by
    rw [← mul_div_assoc, div_le_iff₀ hl']
    nlinarith only [mul_le_mul_of_nonneg_right h₃ hy.le]
  rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
  nlinarith only [h₁,h₄,mul_le_mul_of_nonneg_right h₂ hy.le,
    mul_le_mul_of_nonneg_right h₂ hv.le, mul_le_mul_of_nonneg_right hq ha.le]

lemma piece_small {U : ℝ → ℂ} {A B : ℝ} (hu : Probe U A B) (x : ℝ) (n : ℕ) :
    piece U x n * ((n:ℝ)+1)^2 ≤ 100*Real.exp x*A^2 := by
  let m := (n:ℝ)+1
  have hm : 0 < m := by unfold m; positivity
  have h := packet_small hu (x - Real.log m)
  rw [Real.exp_sub, Real.exp_log hm] at h
  change ‖packet U (x - Real.log m)‖ / m * m^2 ≤ _
  rw [sq m, ← mul_assoc, div_mul_cancel₀ _ hm.ne']
  apply (mul_le_mul_of_nonneg_right h hm.le).trans
  have hπ : 24*π ≤ 100 := by linarith [Real.pi_lt_four]
  field_simp
  nlinarith only [mul_le_mul_of_nonneg_right hπ (sq_nonneg A)]

lemma piece_step {U : ℝ → ℂ} {A B L : ℝ} (hu : Probe U A B)
    (ha : 0 < A) (ha' : A ≤ 1) (hl : 2 ≤ L) (hb : B ≤ A*L)
    (x : ℝ) (n : ℕ) :
    piece U x n ≤ 240*A * (step (Real.exp x/L) (Real.exp x) (n+1) -
      step (Real.exp x/L) (Real.exp x) n) := by
  let m := (n:ℝ)+1
  have hm : 0 < m := by unfold m; positivity
  have hl' : 0 < L := by linarith
  refine le_trans (majorize (show 0 ≤ piece U x n by unfold piece; positivity) hm
    (Real.exp_pos x) ha hl ?_ ?_ ?_) ?_
  · exact (piece_small hu x n).trans (mul_le_mul_of_nonneg_left
      (by nlinarith : A^2 ≤ A) (by positivity))
  · change _ / m * m ≤ _
    rw [div_mul_cancel₀ _ hm.ne']
    exact packet_bound hu _
  · have h := packet_large hu (x - Real.log m)
    rw [Real.exp_sub, Real.exp_log hm, div_mul_eq_mul_div] at h
    unfold piece
    rw [← mul_div_assoc]
    exact h.trans hb
  · exact mul_le_mul_of_nonneg_left
      (log_step (Nat.cast_nonneg n) (by positivity)
        (div_le_self (Real.exp_pos x).le (by linarith))) (by positivity)

lemma piece_sum {U : ℝ → ℂ} {A B L : ℝ} (hu : Probe U A B)
    (ha : 0 < A) (ha' : A ≤ 1) (hl : 2 ≤ L) (hb : B ≤ A*L)
    (x : ℝ) (N : ℕ) :
    ∑ n ∈ range N, piece U x n ≤ 240*A * Real.log L := by
  let c := Real.exp x / L
  have hl' : 0 < L := by linarith
  have hc : 0 < c := by unfold c; positivity
  have hc' : c ≤ Real.exp x := div_le_self (Real.exp_pos _).le (by linarith)
  let F : ℕ → ℝ := fun n => step c (Real.exp x) n
  refine le_trans (b := ∑ n ∈ range N, 240*A * (F (n+1)-F n)) ?_ ?_
  · apply sum_le_sum
    intro n _
    simpa [F, c] using piece_step hu ha ha' hl hb x n
  rw [← mul_sum, sum_range_sub]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have h0 : F 0 = -Real.log L := by
    simp [F,step,c,Real.log_div (Real.exp_pos x).ne' hl'.ne']
  have hN : F N ≤ 0 := sub_nonpos.mpr
    (Real.log_le_log (by positivity) (add_le_add_right hc' _))
  linarith

lemma piece_sum_small {U : ℝ → ℂ} {A B : ℝ} (hu : Probe U A B) (x : ℝ) (N : ℕ) :
    ∑ n ∈ range N, piece U x n ≤ 200*Real.exp x*A^2 := by
  let F (n : ℕ) := -1 / ((n:ℝ)+1)
  have hi (n : ℕ) : piece U x n ≤ 200*Real.exp x*A^2 * (F (n+1) - F n) := by
    have he : F (n+1) - F n = 1/(((n:ℝ)+1)*((n:ℝ)+1+1)) := by
      dsimp only [F]
      push_cast
      field_simp
      ring
    rw [he, ← mul_div_assoc, mul_one, le_div_iff₀ (by positivity)]
    have hp : 0 ≤ piece U x n := by unfold piece; positivity
    nlinarith only [piece_small hu x n, mul_nonneg hp (mul_nonneg (Nat.cast_nonneg (α:=ℝ) n)
      (show 0 ≤ (n:ℝ)+1 by positivity))]
  apply (sum_le_sum (s := range N) (fun n _ => hi n)).trans
  rw [← mul_sum, sum_range_sub]
  apply mul_le_of_le_one_right (by positivity)
  have h0 : F 0 = -1 := by norm_num [F]
  have hN : F N ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity)
  linarith

lemma weighted_sum {U : ℝ → ℂ} {A B L : ℝ} (hu : Probe U A B)
    (ha : 0 < A) (ha' : A ≤ 1) (hl : 2 ≤ L) (hb : B ≤ A*L)
    (x : ℝ) (hx : 0 ≤ x) (N : ℕ) :
    Real.exp (x/2) * (∑ n ∈ range N, piece U x n) ≤
      1800*A^2 + 720*A*Real.log L * (Real.exp (x/2)-1) := by
  have hl0 := Real.log_nonneg (show 1 ≤ L by linarith)
  rcases le_total x 1 with h | h
  · have hx1 : Real.exp x ≤ 3 := (Real.exp_le_exp.mpr h).trans
      (by linarith [Real.exp_one_lt_d9])
    have hx2 : Real.exp (x/2) ≤ 3 := (Real.exp_le_exp.mpr (by linarith : x/2 ≤ x)).trans hx1
    apply le_add_of_le_of_nonneg _ (mul_nonneg (by positivity)
      (sub_nonneg.mpr (Real.one_le_exp (by linarith))))
    apply (mul_le_mul_of_nonneg_left (piece_sum_small hu x N) (Real.exp_pos _).le).trans
    nlinarith only [mul_le_mul_of_nonneg_right (mul_le_mul hx2 hx1
      (Real.exp_pos x).le (by norm_num)) (sq_nonneg A)]
  · have hh : Real.exp (x/2) ≤ 3*(Real.exp (x/2)-1) := by linarith [Real.add_one_le_exp (x/2)]
    apply le_add_of_nonneg_of_le (by positivity)
    refine (mul_le_mul_of_nonneg_left (piece_sum hu ha ha' hl hb x N)
      (Real.exp_pos _).le).trans ?_
    nlinarith only [mul_le_mul_of_nonneg_right hh (show 0 ≤ A*Real.log L by positivity)]

end OneSide
