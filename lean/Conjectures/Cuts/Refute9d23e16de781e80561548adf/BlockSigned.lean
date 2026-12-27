import Conjectures.Cuts.Refute9d23e16de781e80561548adf.BlockLaws

open MeasureTheory Finset

namespace P61.Base
noncomputable section

namespace Blocks

def sign (a : Bool) : ℝ := if a then -1 else 1

@[simp] theorem abs_sign (a : Bool) : |sign a| = 1 := by cases a <;> simp [sign]

def mask : List Bool → ℝ
  | [] => 0
  | [b] => sign b
  | a :: b :: u => if a then mask (b :: u) else 0

theorem mask_cons (a : Bool) {u : List Bool} (hu : u ≠ []) :
    mask (a :: u) = if a then mask u else 0 := by
  cases u with
  | nil => contradiction
  | cons b v => rw [mask]

theorem mask_append (u : List Bool) (b : Bool) :
    mask (u ++ [b]) = if ∀ a ∈ u, a = true then sign b else 0 := by
  induction u with
  | nil => simp [mask]
  | cons a u ih =>
    rw [List.cons_append, mask_cons a (by simp), ih]
    cases a <;> simp

theorem abs_mask {u : List Bool} (hu : mask u ≠ 0) : |mask u| = 1 := by
  induction u with
  | nil => simp [mask] at hu
  | cons a u ih =>
    by_cases hz : u = []
    · subst u; simp [mask]
    rw [mask_cons a hz] at hu ⊢
    cases a with
    | false => simp at hu
    | true => exact ih hu

end Blocks

open Blocks

def alternating (B : Base) (v : ℝ → ℝ) (p : Bool → ℝ → ℝ) (H : ℕ → ℝ → ℝ) :
    B.BlockKernel where
  v := v
  p := p
  K a u x := Blocks.sign a * mask u * (B.q * H u.length (B.advance a x) / v x)

structure Initial (B : Base) (v : ℝ → ℝ) (p : Bool → ℝ → ℝ) (δ κ : ℝ) : Prop where
  density : ∀ x, 0 ≤ v x
  support : ∀ x, v x ≠ 0 → |x| ≤ 7
  integrable : Integrable v
  meas_v : Measurable v
  mass : (∫ x, v x) = 1
  meas_p : ∀ a, Measurable (p a)
  nonneg : ∀ a x, 0 ≤ p a x
  total : ∀ x, (∑ a, p a x) = 1
  stationary : ∀ y, (∑ a, v (B.prestate a y) * p a (B.prestate a y)) = B.q * v y
  δpos : 0 < δ
  κpos : 0 < κ
  v_lower : ∀ x, |x| ≤ 2 → δ ≤ v x
  enter : ∀ a x, |B.advance a x| ≤ 1 / 2 → κ ≤ p a x
  inside : ∀ a x, x ∈ Set.Icc (-(1/2 : ℝ)) (5/4) → κ ≤ p a x

structure Correction (B : Base) (H : ℕ → ℝ → ℝ) (δ κ : ℝ) (ω : ℕ → ℝ) : Prop where
  meas : ∀ n, Measurable (H n)
  support : ∀ n y, H n y ≠ 0 → |y| ≤ 1 / 2
  nonneg : ∀ n, 0 ≤ ω n
  budget : ∀ n, (∑ j ∈ range n, ω (j+1) * 2 ^ (j+1)) ≤ 1 / 2
  size : ∀ n y, B.q * |H n y| ≤ ω n * κ ^ (n+1) * δ

variable {B : Base} {v : ℝ → ℝ} {p : Bool → ℝ → ℝ} {H : ℕ → ℝ → ℝ}
  {δ κ : ℝ} {ω : ℕ → ℝ}

theorem enter_bound (B : Base) (a : Bool) (x : ℝ) (h : |B.advance a x| ≤ 1 / 2) :
    |x| ≤ 2 := by
  have he : B.q * x = (1 + B.q) * (bit a - 1 / 2) - B.advance a x := by
    unfold advance
    ring
  have ha : |bit a - 1 / 2| = 1 / 2 := by cases a <;> norm_num [bit]
  apply le_of_mul_le_mul_left _ B.q_pos
  rw [← abs_of_pos B.q_pos, ← abs_mul, he]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, ha, abs_of_pos (by linarith [B.q_pos] : 0 < 1 + B.q), abs_of_pos B.q_pos]
  linarith [B.hq₁]

theorem advance_one_mem (B : Base) {x : ℝ} (hx : x ∈ Set.Icc (-(1/2 : ℝ)) (5/4)) :
    B.advance true x ∈ Set.Icc (-(1/2 : ℝ)) (5/4) := by
  simp only [advance, bit, ite_true, Set.mem_Icc]
  constructor <;> nlinarith [hx.1, hx.2, B.q_pos, B.hq₂]

namespace Initial

theorem regular (h : B.Initial v p δ κ) (c : B.Correction H δ κ ω) :
    (B.alternating v p H).Regular where
  nonneg := h.density
  bounded := h.support
  integrable := h.integrable
  mass := h.mass
  meas_p := h.meas_p
  meas_K a u := measurable_const.mul ((measurable_const.mul
    ((c.meas u.length).comp (B.measurable_advance a))).div h.meas_v)

theorem deletes (h : B.Initial v p δ κ) (c : B.Correction H δ κ ω) :
    (B.alternating v p H).Deletes where
  prob := h.total
  initial := h.stationary
  final a u x := by
    simp only [alternating, Fintype.sum_bool, mask_append, List.length_append,
      List.length_singleton, Blocks.sign]
    split_ifs <;> first | contradiction | ring
  first u _ y := by
    have he (a : Bool) :
        v (B.prestate a y) * (B.alternating v p H).K a u (B.prestate a y) =
          Blocks.sign a * mask u * (B.q * H u.length y) := by
      simp only [alternating, B.advance_prestate]
      by_cases hz : H u.length y = 0
      · simp [hz]
      have hb := B.enter_bound a (B.prestate a y) (by rw [B.advance_prestate]; exact c.support _ _ hz)
      have hv := h.δpos.trans_le (h.v_lower _ hb)
      field_simp
    change (∑ a, v (B.prestate a y) * (B.alternating v p H).K a u (B.prestate a y)) = 0
    simp only [he, Fintype.sum_bool, Blocks.sign]
    norm_num

theorem path_nonneg (h : B.Initial v p δ κ) (H : ℕ → ℝ → ℝ) (u : List Bool) (y : ℝ) :
    0 ≤ (B.alternating v p H).path u y := by
  induction u generalizing y with
  | nil => rw [BlockKernel.path]; norm_num
  | cons a u ih => rw [BlockKernel.path]; exact mul_nonneg (h.nonneg _ _) (ih _)

theorem path_lower (h : B.Initial v p δ κ) (H : ℕ → ℝ → ℝ) {u : List Bool}
    (hu : mask u ≠ 0) {y : ℝ} (hy : y ∈ Set.Icc (-(1/2 : ℝ)) (5/4)) :
    κ ^ u.length ≤ (B.alternating v p H).path u y := by
  induction u generalizing y with
  | nil => simp [mask] at hu
  | cons a u ih =>
    rw [List.length_cons, pow_succ', BlockKernel.path]
    refine mul_le_mul (h.inside a y hy) ?_ (pow_nonneg h.κpos.le _) (h.nonneg _ _)
    by_cases hz : u = []
    · subst u; simp [BlockKernel.path]
    rw [mask_cons a hz] at hu
    cases a with
    | false => simp at hu
    | true => exact ih hu (B.advance_one_mem hy)

theorem controlled (h : B.Initial v p δ κ) (c : B.Correction H δ κ ω) :
    (B.alternating v p H).Controlled ω where
  prob := h.nonneg
  nonneg := c.nonneg
  budget := c.budget
  relative a u _ x := by
    let D := B.alternating v p H
    let y := B.advance a x
    have hr : 0 ≤ ω u.length * (p a x * D.path u y) :=
      mul_nonneg (c.nonneg _) (mul_nonneg (h.nonneg a x) (h.path_nonneg H u y))
    change |Blocks.sign a * mask u * (B.q * H u.length y / v x)| ≤
      ω u.length * (p a x * D.path u y)
    by_cases hm : mask u = 0
    · simpa only [hm, mul_zero, zero_mul, abs_zero] using hr
    by_cases hz : H u.length y = 0
    · simpa only [hz, mul_zero, zero_div, abs_zero] using hr
    have hy := c.support _ _ hz
    have hx := B.enter_bound a x hy
    have hv := h.v_lower x hx
    have hp := h.δpos.trans_le hv
    have hmem : y ∈ Set.Icc (-(1/2 : ℝ)) (5/4) :=
      ⟨(abs_le.mp hy).1, (abs_le.mp hy).2.trans (by norm_num)⟩
    rw [abs_mul, abs_mul, abs_sign, abs_mask hm, one_mul, one_mul, abs_div, abs_mul,
      abs_of_pos B.q_pos, abs_of_pos hp, div_le_iff₀ hp]
    apply (c.size _ _).trans
    rw [pow_succ']
    exact mul_le_mul (mul_le_mul_of_nonneg_left
      (mul_le_mul (h.enter _ _ hy) (h.path_lower H hm hmem) (pow_nonneg h.κpos.le _) (h.nonneg _ _))
      (c.nonneg _)) hv h.δpos.le hr

theorem consistent (h : B.Initial v p δ κ) (c : B.Correction H δ κ ω) (Q : ℕ) :
    B.Consistent (B.alternating v p H).density Q :=
  BlockKernel.consistent (h.regular c) (h.deletes c) (h.controlled c) Q

end Initial
end
end P61.Base
