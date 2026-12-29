import Conjectures.LanglandsBridges.PicardPencilCountAsymptotics.Defs

namespace Pic
open Filter Topology

private lemma stepBounds (p : ℕ) {x y : ℝ} (hx : 0 ≤ x) (h : x ≤ y) :
    ((p:ℝ)+1) * (y-x) * x^p ≤ y^(p+1) - x^(p+1) ∧
    y^(p+1) - x^(p+1) ≤ ((p:ℝ)+1) * (y-x) * y^p := by
  induction p with
  | zero => simp
  | succ p ih =>
    push_cast
    rw [pow_succ y (p+1), pow_succ x (p+1)]
    constructor
    · have h₁ := mul_le_mul_of_nonneg_right ih.1 hx
      have h₂ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx h (p+1)) (sub_nonneg.mpr h)
      simp only [pow_succ] at h₁ h₂ ⊢
      linarith only [h₁,h₂]
    · have h₁ := mul_le_mul_of_nonneg_right ih.2 (hx.trans h)
      have h₂ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx h (p+1)) (sub_nonneg.mpr h)
      simp only [pow_succ] at h₁ h₂ ⊢
      linarith only [h₁,h₂]

private lemma seqBounds (p r k : ℕ) (hr : r < 3) :
    let z := ((p:ℝ)+1)*3 * ∑ i ∈ Finset.range k, ((↑(3*i+r) : ℝ)^p)
    ((↑(3*k+r-3) : ℝ)^(p+1)) ≤ z ∧ z ≤ (↑(3*k+r) : ℝ)^(p+1) := by
  dsimp only
  induction k with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty, mul_zero, zero_add,
      Nat.sub_eq_zero_of_le hr.le, Nat.cast_zero, zero_pow (Nat.succ_ne_zero p)]
    exact ⟨le_rfl, by positivity⟩
  | succ k ih =>
    rw [Finset.sum_range_succ, mul_add (((p:ℝ)+1)*3), show 3*(k+1)+r-3 = 3*k+r by omega]
    have h := stepBounds p (x := (↑(3*k+r-3) : ℝ)) (y := ↑(3*k+r))
      (by positivity) (by exact_mod_cast Nat.sub_le _ _)
    have h' := stepBounds p (x := (↑(3*k+r) : ℝ)) (y := ↑(3*(k+1)+r))
      (by positivity) (by exact_mod_cast (show 3*k+r ≤ 3*(k+1)+r by omega))
    have hu : (↑(3*(k+1)+r) : ℝ) - ↑(3*k+r) = 3 := by push_cast; ring
    have hl : (↑(3*k+r) : ℝ) - ↑(3*k+r-3) ≤ 3 := by
      rw [sub_le_iff_le_add]
      exact_mod_cast (show 3*k+r ≤ 3+(3*k+r-3) by omega)
    rw [hu] at h'
    constructor
    · have ht := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hl
        (show 0 ≤ (p:ℝ)+1 by positivity)) (show 0 ≤ (↑(3*k+r) : ℝ)^p by positivity)
      exact (sub_le_iff_le_add'.mp (h.2.trans ht)).trans (add_le_add ih.1 le_rfl)
    · exact (add_le_add ih.2 le_rfl).trans (le_sub_iff_add_le'.mp h'.1)

private lemma reindex (p r m : ℕ) (hr : r < 3) :
    (∑ n ∈ (Finset.range (m+1)).filter (fun n => n % 3 = r), (n:ℝ)^p) =
      ∑ i ∈ Finset.range ((m+3-r)/3), ((↑(3*i+r) : ℝ)^p) := by
  symm
  refine Finset.sum_bij (fun i _ => 3*i+r) ?_ ?_ ?_ (by intros; rfl)
  · simp only [Finset.mem_range, Finset.mem_filter]
    intros
    omega
  · intros
    omega
  · simp only [Finset.mem_range, Finset.mem_filter]
    intro n hn
    exact ⟨n/3, by omega, by omega⟩

private lemma base (p r : ℕ) (hr : r < 3) :
    Tendsto (fun m : ℕ =>
      (∑ n ∈ (Finset.range (m+1)).filter (fun n => n % 3 = r), (n:ℝ)^p) /
          (m:ℝ)^(p+1)) atTop (𝓝 (1 / (((p:ℝ)+1)*3))) := by
  have ht : Tendsto (fun m : ℕ => (3:ℝ) / m) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have ha := ((tendsto_const_nhds (x := (1:ℝ))).sub ht).pow (p+1)
  have hb := ((tendsto_const_nhds (x := (1:ℝ))).add ht).pow (p+1)
  simp only [sub_zero, add_zero, one_pow] at ha hb
  let C := ((p:ℝ)+1)*3
  have hC : 0 < C := by unfold C; positivity
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (ha.div_const C) (hb.div_const C)
  · filter_upwards [eventually_ge_atTop 3] with m hm
    rw [reindex p r m hr]
    have hm' : (3:ℝ) ≤ m := by exact_mod_cast hm
    have hp : (0:ℝ) < m := by linarith
    have hcast : (m:ℝ)-3 ≤ ↑(3*((m+3-r)/3)+r-3) := by
      rw [sub_le_iff_le_add]
      exact_mod_cast (show m ≤ 3*((m+3-r)/3)+r-3+3 by omega)
    have h₁ := (pow_le_pow_left₀ (sub_nonneg.mpr hm') hcast (p+1)).trans
      (seqBounds p r ((m+3-r)/3) hr).1
    rw [show (1:ℝ)-3/m = (m-3:ℝ)/m by field_simp, div_pow, div_right_comm]
    exact div_le_div_of_nonneg_right ((div_le_iff₀' hC).mpr h₁) (by positivity)
  · filter_upwards [eventually_ge_atTop 3] with m hm
    rw [reindex p r m hr]
    have hp : (0:ℝ) < m := by exact_mod_cast (show 0 < m by omega)
    have hcast : (↑(3*((m+3-r)/3)+r) : ℝ) ≤ m+3 := by
      exact_mod_cast (show 3*((m+3-r)/3)+r ≤ m+3 by omega)
    have h₁ := (seqBounds p r ((m+3-r)/3) hr).2.trans
      (pow_le_pow_left₀ (by positivity) hcast (p+1))
    rw [show (1:ℝ)+3/m = (m+3:ℝ)/m by field_simp, div_pow, div_right_comm _ _ C]
    exact div_le_div_of_nonneg_right ((le_div_iff₀' hC).mpr h₁) (by positivity)

private lemma coeff_step (p q : ℕ) :
    (p.factorial:ℝ) * q.factorial / (p+q+1).factorial / 3 -
    ((p+1).factorial:ℝ) * q.factorial / (p+1+q+1).factorial / 3 =
    (p.factorial:ℝ) * (q+1).factorial / (p+(q+1)+1).factorial / 3 := by
  rw [show p+1+q = p+q+1 by omega, show p+(q+1) = p+q+1 by omega,
    Nat.factorial_succ (p+q+1), Nat.factorial_succ p, Nat.factorial_succ q]
  push_cast
  have ha : (0:ℝ) < (p+q+1).factorial := by positivity
  field_simp
  ring

theorem beta (p q r : ℕ) (hr : r < 3) :
    Tendsto (fun m : ℕ =>
      (∑ n ∈ (Finset.range (m+1)).filter (fun n => n % 3 = r), (n:ℝ)^p * ((m-n:ℕ):ℝ)^q) /
          (m:ℝ)^(p+q+1)) atTop
      (𝓝 ((p.factorial:ℝ) * q.factorial / (p+q+1).factorial / 3)) := by
  induction q generalizing p with
  | zero =>
    simp only [Nat.add_zero, pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one]
    have he : (p.factorial:ℝ) / (p+1).factorial / 3 = 1 / (((p:ℝ)+1)*3) := by
      rw [Nat.factorial_succ]
      push_cast
      have hp : (0:ℝ) < p.factorial := by positivity
      field_simp
    rw [he]
    exact base p r hr
  | succ q ih =>
    rw [← coeff_step]
    refine ((ih p).sub (ih (p+1))).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with m hm
    have hp : (0:ℝ) < m := by exact_mod_cast hm
    rw [Finset.sum_div, Finset.sum_div, Finset.sum_div, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun n hn => ?_
    have hnm : n ≤ m := Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_filter.mp hn).1)
    rw [Nat.cast_sub hnm, show p+1+q = p+q+1 by omega,
      show p+q.succ = p+q+1 by omega, pow_succ (m:ℝ) (p+q+1),
      pow_succ (n:ℝ) p, pow_succ _ q]
    field_simp

end Pic
