import Conjectures.TriangleLogSaving.Rv03.Weighted

/-! Deterministic four-corner comparison of the weighted zero statistics. -/

noncomputable section
namespace TriangleRv03
open MeasureTheory
variable {α : Type*} [MeasurableSpace α] {ν : Measure α}

def density (a b c d : α → ℂ) (z : α) := four (a z) (b z) (c z) (d z)
def ticket (P : ℝ) (a b c : α → ℂ) (z : α) := budget P (a z) (b z) (c z)
def gap (a b c d : α → ℂ) (z : α) := |rect (lg (a z)) (lg (b z)) (lg (c z)) (lg (d z))|
def debit (ν : Measure α) (P : ℝ) (a b c d : α → ℂ) :=
  cost ν (ticket P a b c) (density a b c d)

structure Panel (ν : Measure α) (P B : ℝ) (a b c d : α → ℂ)
    (u v w x : ℂ) (i j k l : ℝ) : Prop where
  pos : 0 < P
  size : 1 ≤ B
  vol : ν.real Set.univ ≤ 100
  affine : ∀ z, a z + d z = b z + c z
  left : Reading ν B a u i
  mid : Reading ν B b v j
  upper : Reading ν B c w k
  right : Reading ν B d x l
  ticket_int : Integrable (ticket P a b c) ν
  weighted : Integrable (fun z => ticket P a b c z * density a b c d z) ν
  horizontal : ‖v-u‖ ≤ B * ∫ z, |lg (b z) - lg (a z)| ∂ν
  vertical : ‖w-u‖ ≤ B * ∫ z, |lg (c z) - lg (a z)| ∂ν
  joint : ‖rect u v w x‖ + |rect i j k l| ≤ B * ∫ z, gap a b c d z ∂ν

private lemma edge_cost [IsFiniteMeasure ν] (hv : ν.real Set.univ ≤ 100)
    {P B : ℝ} (hp : 0 < P) {f g : α → ℂ} {u v : ℂ}
    {T R : α → ℝ} (hi : Integrable (fun z => T z * R z) ν)
    (ht : ∀ z, 1 + P * ‖g z - f z‖^2 ≤ T z)
    (hr : ∀ z, 2 + spike (f z) + spike (g z) ≤ R z)
    (hf : ∀ᵐ z ∂ν, f z ≠ 0) (hg : ∀ᵐ z ∂ν, g z ≠ 0)
    (he : ‖v-u‖ ≤ B * ∫ z, |lg (g z) - lg (f z)| ∂ν) :
    ‖v-u‖^2 ≤ 400 * B^2 * P ^ (-(3/4):ℝ) * ∫ z, T z * R z ∂ν := by
  have hl : ∀ᵐ z ∂ν, |lg (g z) - lg (f z)|^2 ≤
      4 * P ^ (-(3/4):ℝ) * (T z * R z) := by
    filter_upwards [hf,hg] with z hz hy
    apply (edge_log_sq hp hz hy).trans
    rw [← mul_assoc, mul_assoc (4 * _)]
    have ht' : 0 ≤ T z := (show 0 ≤ 1 + P * ‖g z - f z‖^2 by positivity).trans (ht z)
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul (ht z) (hr z) (by have := spike_nn (f z); have := spike_nn (g z); positivity)
        ht') (by positivity)
  have hs := integral_square hv (f := fun z => |lg (g z) - lg (f z)|) (fun z => abs_nonneg _)
    hi hl
  apply (pow_le_pow_left₀ (norm_nonneg _) he 2).trans
  rw [mul_pow]
  exact (mul_le_mul_of_nonneg_left hs (sq_nonneg B)).trans_eq (by ring)

private lemma edge_cross {P B U V M : ℝ} (hp : 0 < P) (hm : 0 ≤ M)
    (hu : U ^ 2 ≤ 400 * B^2 * P ^ (-(3/4):ℝ) * M)
    (hv : V ^ 2 ≤ 400 * B^2 * (P^2) ^ (-(3/4):ℝ) * M) :
    2 * U * V ≤ 800 * B^2 * P ^ (-(9/8):ℝ) * M := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, mul_pow]
  apply (mul_le_mul (mul_le_mul_of_nonneg_left hu (sq_nonneg _)) hv (sq_nonneg _)
    (by positivity)).trans
  have he : P ^ (-(3/4):ℝ) * (P^2) ^ (-(3/4):ℝ) = (P ^ (-(9/8):ℝ))^2 := by
    rw [← Real.rpow_natCast_mul hp.le, ← Real.rpow_add hp, ← Real.rpow_mul_natCast hp.le]
    norm_num
  apply le_of_eq
  linear_combination 640000 * B^4 * M^2 * he

namespace Panel
variable {P B : ℝ} {a b c d : α → ℂ} {u v w x : ℂ} {i j k l : ℝ}
  (h : Panel ν P B a b c d u v w x i j k l)
include h

lemma density_int : Integrable (density a b c d) ν :=
  ((h.left.int.add h.mid.int).add h.upper.int).add h.right.int

lemma ticket_nn (z : α) : 0 ≤ ticket P a b c z := budget_nn h.pos _ _ _

omit h in
lemma density_nn (a b c d : α → ℂ) (z : α) : 0 ≤ density a b c d z := four_nn _ _ _ _

variable [IsFiniteMeasure ν]

lemma upper_bound :
    (∫ z, ticket P a b c z * density a b c d z ∂ν) ≤ debit ν P a b c d :=
  cost_le h.ticket_nn (density_nn _ _ _ _) h.density_int h.weighted

lemma one_line {f : α → ℂ} {y : ℂ} {r : ℝ} (hy : Reading ν B f y r)
    (hf : ∀ z, rho (f z) ≤ density a b c d z) :
    ‖rect u v w x‖ * ‖y‖ ≤ 400 * B^2 * P ^ (-(9/8):ℝ) * debit ν P a b c d := by
  have hp := h.pos
  have hj := integral_pair h.vol (f := gap a b c d) (g := fun z => |lg (f z)|)
    (C := 4 * P ^ (-(9/8):ℝ)) (by positivity) (fun _ => abs_nonneg _)
    (fun _ => abs_nonneg _) h.ticket_nn (density_nn a b c d) h.ticket_int h.density_int
    h.weighted
  have hk : ∀ᵐ z ∂ν, ∀ s, gap a b c d z * |lg (f s)| ≤
      4 * P ^ (-(9/8):ℝ) * ticket P a b c z * (density a b c d z + density a b c d s) := by
    filter_upwards [h.left.nz,h.mid.nz,h.upper.nz,h.right.nz] with z ha hb hc hd
    intro s
    apply (mixed_log_mul hp (h.affine z) ha hb hc hd (abs_nonneg _)).trans
    have hh : |lg (f s)|^7 ≤ density a b c d s :=
      (le_add_of_nonneg_left (le_add_of_le_of_nonneg zero_le_one (spike_nn _))).trans (hf s)
    rw [mul_assoc (4:ℝ),mul_assoc (4:ℝ),mul_left_comm (4:ℝ)]
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg (by positivity) (h.ticket_nn z))
    have hl : loss (a z) (b z) (c z) (d z) ≤ density a b c d z := loss_le _ _ _ _
    linarith only [hl, hh, density_nn a b c d z]
  have he := hj hk
  rw [← cost_eq h.density_int h.weighted] at he
  have hx := (le_add_of_nonneg_right (abs_nonneg _)).trans h.joint
  have hy' := (le_add_of_nonneg_right (abs_nonneg _)).trans hy.bound
  apply (mul_le_mul hx hy' (norm_nonneg _) ((norm_nonneg _).trans hx)).trans
  rw [mul_mul_mul_comm, ← sq]
  exact (mul_le_mul_of_nonneg_left he (sq_nonneg B)).trans_eq (by unfold debit; ring)

lemma diag_line :
    |rect i j k l| ≤ B^2 * P ^ (-(9/8):ℝ) * debit ν P a b c d := by
  have hp := h.pos
  have hb := zero_le_one.trans h.size
  have he : (∫ z, gap a b c d z ∂ν) ≤ ∫ z, P ^ (-(9/8):ℝ) *
      (ticket P a b c z * density a b c d z) ∂ν := by
    refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => abs_nonneg _)
      (h.weighted.const_mul _) ?_
    filter_upwards [h.left.nz,h.mid.nz,h.upper.nz,h.right.nz] with z ha hb hc hd
    apply (mixed_log hp (h.affine z) ha hb hc hd).trans
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_left (loss_le _ _ _ _)
      (mul_nonneg (by positivity) (h.ticket_nn z))
  rw [integral_const_mul] at he
  apply ((le_add_of_nonneg_left (norm_nonneg _)).trans h.joint).trans
  rw [mul_assoc (B^2)]
  exact mul_le_mul (show B ≤ B^2 by nlinarith [h.size])
    (he.trans (mul_le_mul_of_nonneg_left h.upper_bound (by positivity)))
    (integral_nonneg fun _ => abs_nonneg _) (sq_nonneg _)

lemma crossings :
    2 * ‖v-u‖ * ‖w-u‖ ≤ 800 * B^2 * P ^ (-(9/8):ℝ) * debit ν P a b c d := by
  have hp := h.pos
  have hs : 0 ≤ debit ν P a b c d := cost_nn h.ticket_nn (density_nn _ _ _ _)
  apply edge_cross hp hs
  · refine (edge_cost h.vol hp h.weighted ?_ ?_ h.left.nz h.mid.nz h.horizontal).trans
      (mul_le_mul_of_nonneg_left h.upper_bound (by positivity))
    · intro z
      exact le_add_of_nonneg_right (by positivity)
    · intro z
      apply le_trans _ (loss_le _ _ _ _)
      unfold loss
      linarith only [spike_nn (c z),spike_nn (d z)]
  · refine (edge_cost h.vol (pow_pos hp 2) h.weighted ?_ ?_ h.left.nz h.upper.nz h.vertical).trans
      (mul_le_mul_of_nonneg_left h.upper_bound (by positivity))
    · intro z
      exact add_le_add_left (le_add_of_nonneg_right (by positivity)) _
    · intro z
      apply le_trans _ (loss_le _ _ _ _)
      unfold loss
      linarith only [spike_nn (b z),spike_nn (d z)]

lemma off :
    |rect (‖u‖^2-i) (‖v‖^2-j) (‖w‖^2-k) (‖x‖^2-l)| ≤
      2401 * B^2 * P ^ (-(9/8):ℝ) * debit ν P a b c d := by
  rw [show rect (‖u‖^2-i) (‖v‖^2-j) (‖w‖^2-k) (‖x‖^2-l) =
    rect (‖u‖^2) (‖v‖^2) (‖w‖^2) (‖x‖^2) - rect i j k l by unfold rect; ring]
  apply (abs_sub _ _).trans
  have ha := h.one_line h.left (fun z => (four_each (a z) (b z) (c z) (d z)).1)
  have hb := h.one_line h.mid (fun z => (four_each (a z) (b z) (c z) (d z)).2.1)
  have hc := h.one_line h.upper (fun z => (four_each (a z) (b z) (c z) (d z)).2.2.1)
  have hd := h.one_line h.right (fun z => (four_each (a z) (b z) (c z) (d z)).2.2.2)
  linarith only [ha,hb,hc,hd,h.diag_line,h.crossings,mixed_norm_sq u v w x]
end Panel
end TriangleRv03
