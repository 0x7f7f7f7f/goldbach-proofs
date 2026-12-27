import Conjectures.TriangleLogSaving.Zb01.Basic

/- The negative frequency uses the left endpoint of a cell and the
   positive frequency uses the reflection of the right endpoint. -/
noncomputable section
open Polynomial
open scoped Real
namespace ZeroWindow.Grid

def turn (u : ℝ) : ℂ := Complex.exp (Complex.I * (u : ℂ))

lemma norm_turn (u : ℝ) : ‖turn u‖ = 1 := Complex.norm_exp_I_mul_ofReal u

lemma turn_add (u v : ℝ) : turn (u + v) = turn u * turn v := by
  unfold turn
  rw [Complex.ofReal_add, mul_add, Complex.exp_add]

lemma chord (u v : ℝ) : ‖turn u - turn v‖ ≤ |u-v| := by
  have he : turn u - turn v = (turn (u-v) - 1) * turn v := by
    rw [sub_mul, one_mul, ← turn_add, sub_add_cancel]
  rw [he, norm_mul, norm_turn, mul_one, ← Real.norm_eq_abs]
  exact Real.norm_exp_I_mul_ofReal_sub_one_le

def leftRoot (n j : ℕ) : ℂ := turn (j * (π / n))

def rightRoot (n j : ℕ) : ℂ := turn (-(((j : ℝ) + 1) * (π / n)))

lemma distances {S : Finset ℝ} {T y : ℝ} {n j : ℕ}
    (ht : 0 < T) (hy : y ∈ cell S T n j) :
    ‖phase (-y) (-(π/T)) - leftRoot n j‖ ≤ π/n ∧
    ‖phase y (-(π/T)) - rightRoot n j‖ ≤ π/n := by
  obtain ⟨_, hlo, hhi⟩ := Finset.mem_filter.mp hy
  have hh : 0 < π/T := by positivity
  have step : T / (n:ℝ) * (π/T) = π/n := by
    rw [div_mul_div_comm, mul_comm T π, mul_div_mul_right _ _ ht.ne']
  have ha := mul_lt_mul_of_pos_right hlo hh
  have hb := mul_le_mul_of_nonneg_right hhi hh.le
  rw [mul_assoc, step] at ha
  rw [mul_assoc, step] at hb
  change ‖turn (-y * -(π/T)) - turn (j * (π/n))‖ ≤ π/n ∧
    ‖turn (y * -(π/T)) - turn (-(((j:ℝ)+1) * (π/n)))‖ ≤ π/n
  constructor
  · refine (chord _ _).trans (abs_le.mpr ⟨?_, ?_⟩) <;> linarith
  · refine (chord _ _).trans (abs_le.mpr ⟨?_, ?_⟩) <;> linarith

private lemma primitive {n : ℕ} (hn : 0 < n) :
    IsPrimitiveRoot (turn (π/n)) (2*n) := by
  have h : Complex.I * ((π/(n:ℝ) : ℝ) : ℂ) =
      2 * (π : ℂ) * Complex.I / ((2*n:ℕ) : ℂ) := by
    push_cast
    field_simp <;> ring
  rw [turn, h]
  exact Complex.isPrimitiveRoot_exp _ (by omega)

private lemma leftRoot_eq_pow (n j : ℕ) : leftRoot n j = turn (π/n) ^ j := by
  unfold leftRoot turn
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

private lemma rightRoot_eq {n j : ℕ} (hn : 0 < n) (hj : j < n) :
    rightRoot n j = leftRoot n (2*n-1-j) := by
  have hangle : ((2*n-1-j : ℕ) : ℝ) * (π/n) =
      -(((j : ℝ)+1) * (π/n)) + 2*π := by
    rw [Nat.cast_sub (by omega : j ≤ 2*n-1), Nat.cast_sub (by omega : 1 ≤ 2*n)]
    push_cast
    field_simp <;> ring
  have hperiod : turn (2*π) = 1 := by
    unfold turn
    rw [Complex.ofReal_mul, Complex.ofReal_ofNat, mul_comm, Complex.exp_two_pi_mul_I]
  rw [rightRoot, leftRoot, hangle, turn_add, hperiod, mul_one]

private lemma full_product {n : ℕ} (hn : 0 < n) :
    (∏ j ∈ Finset.range (2*n), (X - C (leftRoot n j))) = X^(2*n) - 1 := by
  have h := X_pow_sub_C_eq_prod (primitive hn) (by omega : 0 < 2*n)
    (one_pow (2*n) : (1:ℂ)^(2*n) = 1)
  simpa only [leftRoot_eq_pow, mul_one, map_one] using h.symm

lemma reference {n : ℕ} (hn : 0 < n) (p : ℕ) :
    (∏ j ∈ Finset.range n, (X - C (leftRoot n j))^p * (X - C (rightRoot n j))^p) =
      (X^(2*n) - 1)^p := by
  let f : ℕ → ℂ[X] := fun j => (X - C (leftRoot n j))^p
  have hrefl : (∏ j ∈ Finset.range n, (X - C (rightRoot n j))^p) =
      ∏ j ∈ Finset.range n, f (n+j) := by
    rw [← Finset.prod_range_reflect (fun j => f (n+j)) n]
    refine Finset.prod_congr rfl fun j hj => ?_
    have hj' := Finset.mem_range.mp hj
    rw [rightRoot_eq hn hj', show 2*n-1-j = n + (n-1-j) by omega]
  rw [Finset.prod_mul_distrib, hrefl]
  change (∏ j ∈ Finset.range n, f j) * (∏ j ∈ Finset.range n, f (n+j)) = _
  rw [← Finset.prod_range_add, ← two_mul]
  unfold f
  rw [Finset.prod_pow, full_product hn]

end ZeroWindow.Grid
