import Conjectures.TriangleLogSaving.Zk02.Defs

noncomputable section
open MeasureTheory ZE
open scoped Real
namespace StableZ

private lemma sin_err {z : ℝ} (hz : 0 ≤ z) (hz' : z ≤ 1) :
    |Real.sin z - z| ≤ z^2 := by
  rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (Real.sin_le hz))]
  nlinarith [Real.sin_ge_sub_cube hz, mul_le_mul_of_nonneg_left hz' (sq_nonneg z)]

private lemma weighted_err {p a m : ℝ} (hp : |p| ≤ 1) (ha : 0 ≤ a)
    (ha' : a ≤ 1) (hm : 0 < m) (hm' : m ≤ 1) :
    |p * (Real.sin (a*m) - a*m)| ≤ m^2 := by
  have h := mul_le_of_le_one_left hm.le ha'
  rw [abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) hp).trans
    ((sin_err (mul_nonneg ha hm.le) (h.trans hm')).trans
      (pow_le_pow_left₀ (mul_nonneg ha hm.le) h 2))

private lemma ratio_err (n B x m u : ℝ) (hn : 6 ≤ n) (hB : 1 ≤ B)
    (hm : 0 < m) (hm' : m ≤ 1) (hu : |u| ≤ 1) (ha : |1-u| ≤ 24*B/n^2) :
    |(Real.sin (π*x)/Real.sin (π/n)) * (u * Real.sin (m/n)) -
      m * (Real.sin (π*x)/π)| ≤ 41*B/n := by
  have hn0 : 0 < n := by linarith
  have hπ := Real.pi_pos
  have hπn : π/n ≤ 1 := (div_le_one hn0).mpr (by linarith [Real.pi_lt_four])
  have hs : 2/n ≤ Real.sin (π/n) := by
    rw [show 2/n = 2/π*(π/n) by field_simp]
    exact Real.mul_le_sin (by positivity) (by gcongr; linarith)
  have hs0 : 0 < Real.sin (π/n) := lt_of_lt_of_le (by positivity) hs
  let r := Real.sin (π*x)/Real.sin (π/n)
  have hr : |r| ≤ n := by
    unfold r
    rw [abs_div, abs_of_pos hs0, div_le_iff₀ hs0]
    calc
      _ ≤ 1 := Real.abs_sin_le_one _
      _ ≤ n * (2/n) := by rw [mul_div_cancel₀ _ hn0.ne']; norm_num
      _ ≤ _ := by gcongr
  have hmn : m/n ≤ 1 := (div_le_one hn0).mpr (by linarith)
  have h1 : |u * (Real.sin (m/n) - m/n)| ≤ 1/n^2 := by
    rw [abs_mul]
    refine (mul_le_of_le_one_left (abs_nonneg _) hu).trans
      ((sin_err (by positivity) hmn).trans ?_)
    rw [div_pow]
    gcongr
    nlinarith
  have h2 : |(u-1)*(m/n)| ≤ 24*B/n^2 := by
    rw [abs_mul, abs_sub_comm u, abs_of_pos (by positivity : 0 < m/n)]
    exact (mul_le_of_le_one_right (abs_nonneg _) hmn).trans ha
  have h3 : |(m/π) * (π/n - Real.sin (π/n))| ≤ 16/n^2 := by
    rw [abs_mul, abs_of_pos (by positivity : 0 < m/π), abs_sub_comm (π/n)]
    refine (mul_le_of_le_one_left (abs_nonneg _) ((div_le_one hπ).mpr
      (by linarith [Real.pi_gt_three]))).trans
      ((sin_err (by positivity) hπn).trans ?_)
    rw [div_pow]
    gcongr
    nlinarith [Real.pi_lt_four]
  have h4 : |u * Real.sin (m/n) - (m/π) * Real.sin (π/n)| ≤ 41*B/n^2 := by
    rw [show u * Real.sin (m/n) - (m/π) * Real.sin (π/n) =
      u * (Real.sin (m/n) - m/n) + (u-1)*(m/n) + (m/π) * (π/n - Real.sin (π/n)) by
        field_simp
        ring]
    refine (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans
      (add_le_add h1 h2)) h3).trans ?_)
    rw [← add_div, ← add_div]
    gcongr
    linarith
  have he : r * Real.sin (π/n) = Real.sin (π*x) := div_mul_cancel₀ _ hs0.ne'
  calc
    _ = |r * (u * Real.sin (m/n) - (m/π) * Real.sin (π/n))| := by
      rw [mul_sub, mul_left_comm r (m/π), he]
      unfold r
      ring_nf
    _ ≤ n * (41*B/n^2) := by
      rw [abs_mul]
      exact mul_le_mul hr h4 (abs_nonneg _) hn0.le
    _ = _ := by field_simp

theorem solve (n B x p q u : ℝ) (hn : 6 ≤ n) (hB : 1 ≤ B) (hx : 0 ≤ x) (hx' : x ≤ 1)
    (hp : |p| ≤ 1) (hq : |q| ≤ 1) (hu : |u| ≤ 1) (ha : |1-u| ≤ 24*B/n^2)
    (hreal : |p-q-Real.cos (π*x)| ≤ 500*B/n)
    (him : |p*Real.sin (x / Real.sqrt n) + q*Real.sin ((1-x) / Real.sqrt n) -
      (Real.sin (π*x)/Real.sin (π/n)) * (u * Real.sin (1/(n*Real.sqrt n)))| ≤ 500*B/n) :
    |p-G x| ≤ 5000*B / Real.sqrt n := by
  have hn0 : 0 < n := by linarith
  have hroot : 0 < Real.sqrt n := by positivity
  let m := 1 / Real.sqrt n
  have hm : 0 < m := by unfold m; positivity
  have hm' : m ≤ 1 := (div_le_one hroot).mpr (by
    nlinarith [Real.sq_sqrt hn0.le])
  have hm2 : m^2 = 1/n := by
    unfold m
    rw [div_pow, one_pow, Real.sq_sqrt hn0.le]
  have hy : 0 ≤ 1-x := by linarith
  have hy' : 1-x ≤ 1 := by linarith
  have h1 := weighted_err hp hx hx' hm hm'
  have h2 := weighted_err hq hy hy' hm hm'
  rw [hm2] at h1 h2
  have h3 := ratio_err n B x m u hn hB hm hm' hu ha
  have h4 : |m * (1-x) * (p-q-Real.cos (π*x))| ≤ 500*B/n := by
    rw [abs_mul, abs_of_nonneg (mul_nonneg hm.le hy)]
    exact (mul_le_of_le_one_left (abs_nonneg _)
      ((mul_le_of_le_one_left hy hm').trans hy')).trans hreal
  rw [show x / Real.sqrt n = x*m by unfold m; ring,
      show (1-x) / Real.sqrt n = (1-x)*m by unfold m; ring,
      show 1/(n*Real.sqrt n) = m/n by unfold m; ring] at him
  have h5 : 1/n ≤ B/n := by gcongr
  have hlin : |m * (p-G x)| ≤ 5000*B/n := by
    unfold G
    rw [abs_of_nonneg hx]
    obtain ⟨a,b⟩ := abs_le.mp h1
    obtain ⟨c,d⟩ := abs_le.mp h2
    obtain ⟨e,f⟩ := abs_le.mp h3
    obtain ⟨g,h⟩ := abs_le.mp h4
    obtain ⟨i,j⟩ := abs_le.mp him
    rw [abs_le]
    have h6 := one_div_pos.mpr hn0
    simp only [div_eq_mul_inv] at a b c d e f g h i j h5 h6 ⊢
    constructor
    · linarith only [b,d,e,g,i,h5,h6]
    · linarith only [a,c,f,h,j,h5,h6]
  rw [abs_mul, abs_of_pos hm] at hlin
  calc
    _ = Real.sqrt n * (m * |p-G x|) := by unfold m; field_simp
    _ ≤ Real.sqrt n * (5000*B/n) := mul_le_mul_of_nonneg_left hlin hroot.le
    _ = _ := by
      field_simp
      rw [Real.sq_sqrt hn0.le]

end StableZ
