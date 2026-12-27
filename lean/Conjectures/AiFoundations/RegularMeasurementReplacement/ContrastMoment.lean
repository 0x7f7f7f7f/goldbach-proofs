import Conjectures.AiFoundations.RegularMeasurementReplacement.ContrastSigns

/-!
由有限重现核的逐点和平方和上界，估计整个函数族的指数矩。
所有期望写成有限和，失败概率直接按独立标签的乘积权计算。
-/
noncomputable section
namespace ContrastMoment

open Finset Real ContrastSigns
open scoped Classical

variable {X I : Type} [Fintype X] [Fintype I] [Nonempty I]

/-- 用矩阵的行复原给定函数。这里矩阵已乘上位置总数。 -/
def reproduces (K : X → X → ℝ) (d : X → ℝ) :=
  ∀ x, (Fintype.card X : ℝ)*d x = ∑ y, K x y * d y

def mass (d : X → ℝ) := ∑ i, |d i|

theorem pointwise {κ : ℝ} {K : X → X → ℝ} {d : X → ℝ}
    (hm : ∀ x y, |K x y| ≤ κ) (hd : reproduces K d) (x : X) :
    (Fintype.card X : ℝ) * |d x| ≤ κ * mass d := by
  rw [← abs_of_nonneg (Nat.cast_nonneg (Fintype.card X) : (0:ℝ) ≤ _), ← abs_mul, hd x]
  apply (abs_sum_le_sum_abs _ _).trans
  unfold mass
  rw [mul_sum]
  apply sum_le_sum
  intro y _
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right (hm x y) (abs_nonneg _)

/-- 对小参数只用二次上界，整个证明所需的常数为有理数。 -/
theorem small_cosh {x : ℝ} (h : |x| ≤ 1/4) : cosh x ≤ 1+(9/17:ℝ)*x^2 := by
  have eq : x^2 ≤ 1/16 := by nlinarith [sq_abs x, abs_nonneg x]
  refine (cosh_le_exp_half_sq x).trans ?_
  apply (Real.exp_bound_div_one_sub_of_interval (by positivity) (by linarith)).trans
  rw [div_le_iff₀ (by linarith : 0 < 1-x^2/2)]
  nlinarith only [sq_nonneg x, mul_le_mul_of_nonneg_right eq (sq_nonneg x)]

theorem signed_mgf {r x : ℝ} (hr : 0 ≤ r) (hx : |x| ≤ 1/4) :
    (∑ a, law r r a * exp (coeff a*x)) ≤ exp ((18/17:ℝ)*r*x^2) := by
  have t := mul_le_mul_of_nonneg_left (small_cosh hx) hr
  rw [Real.cosh_eq] at t
  simp only [Fintype.sum_option, Fintype.sum_bool, law, coeff, zero_mul, exp_zero, one_mul,
    mul_one, neg_mul]
  linarith only [t, add_one_le_exp ((18/17:ℝ)*r*x^2)]

theorem column_mgf [DecidableEq X] {r c κ : ℝ} (k : X → ℝ)
    (hr : 0 ≤ r) (hs : ∀ x, |2*c*k x| ≤ 1/4)
    (he : ∑ x, k x ^ 2 ≤ (Fintype.card X : ℝ)*κ) :
    (∑ z : X → Label, (∏ x, law r r (z x)) *
      exp (∑ x, coeff (z x)*(2*c*k x))) ≤
    exp ((18/17:ℝ)*r*(2*c)^2*((Fintype.card X : ℝ)*κ)) := by
  let f := fun x a => law r r a * exp (coeff a*(2*c*k x))
  have hf (x : X) : 0 ≤ ∑ a, f x a := by
    simp only [f, Fintype.sum_option, Fintype.sum_bool, law, coeff, zero_mul, exp_zero, one_mul,
      mul_one, neg_mul]
    have h1 := add_one_le_exp (2*c*k x)
    have h2 := add_one_le_exp (-(2*c*k x))
    nlinarith only [mul_le_mul_of_nonneg_left h1 hr, mul_le_mul_of_nonneg_left h2 hr]
  simp only [Real.exp_sum, ← prod_mul_distrib]
  change (∑ z : X → Label, ∏ x, f x (z x)) ≤ _
  rw [← Fintype.prod_sum]
  refine (Finset.prod_le_prod₀ (fun x _ => hf x) (fun x _ => signed_mgf hr (hs x))).trans ?_
  rw [← Real.exp_sum]
  apply Real.exp_le_exp.mpr
  simp only [mul_pow, ← mul_assoc, ← mul_sum]
  rw [mul_assoc _ (Fintype.card X : ℝ) κ]
  apply mul_le_mul_of_nonneg_left he
  positivity

/-- 固定线性系数后，任意多候选的峰值可由一份带正、负两种方向的核控制。 -/
theorem kernel_peak [Nonempty X] {κ : ℝ} {K : X → X → ℝ} (w : X → ℝ) (d : I → X → ℝ)
    (hm : ∀ x y, |K x y| ≤ κ) (hd : ∀ i, reproduces K (d i))
    (hn : ∀ i, mass (d i) = (Fintype.card X : ℝ)) :
    (Fintype.card X : ℝ) * peak (fun i => ∑ x, w x * d i x) ≤
    κ * ∑ y, (exp (∑ x, w x * K x y) + exp (-(∑ x, w x * K x y))) := by
  let n := (Fintype.card X : ℝ)
  have hpos : 0 < n := by unfold n; exact_mod_cast Fintype.card_pos
  obtain ⟨i, hi⟩ := height_eq (fun i => ∑ x, w x * d i x)
  let H (y : X) := ∑ x, w x*K x y
  let u (y : X) := if 0 ≤ d i y then H y else -(H y)
  let p (y : X) := |d i y|/n
  have cap (y : X) : |d i y| ≤ κ := by
    have hp := pointwise hm (hd i) y
    rw [hn, mul_comm κ] at hp
    exact le_of_mul_le_mul_left hp hpos
  have hsum : ∑ y, p y = 1 := by
    simp only [p, div_eq_mul_inv, ← sum_mul]
    change mass (d i) * n⁻¹ = 1
    rw [hn]
    exact mul_inv_cancel₀ hpos.ne'
  have mul (y : X) : |d i y| * u y = d i y * H y := by
    unfold u
    split
    · rw [abs_of_nonneg ‹_›]
    · rw [abs_of_neg (lt_of_not_ge ‹_›), neg_mul_neg]
  have mean : (∑ x, w x * d i x) = ∑ y, p y*u y := by
    apply mul_left_cancel₀ hpos.ne'
    rw [mul_sum, mul_sum]
    simp only [p, ← mul_assoc, mul_div_cancel₀ _ hpos.ne', mul]
    simp only [H, mul_sum]
    rw [sum_comm (s := (univ : Finset X)) (t := (univ : Finset X))
      (f := fun y x => d i y * (w x * K x y))]
    refine sum_congr rfl fun x _ => ?_
    rw [mul_assoc, mul_left_comm, hd i x, mul_sum]
    exact sum_congr rfl fun y _ => by ring
  unfold peak
  rw [hi, mean]
  refine (mul_le_mul_of_nonneg_left (jensen p u (fun y => div_nonneg (abs_nonneg _) hpos.le)
    hsum) hpos.le).trans ?_
  change n * (∑ y, p y*exp (u y)) ≤ _
  rw [mul_sum, mul_sum]
  refine sum_le_sum fun y _ => ?_
  rw [← mul_assoc, show n*p y = |d i y| from mul_div_cancel₀ _ hpos.ne']
  refine (mul_le_mul_of_nonneg_right (cap y) (exp_pos _).le).trans ?_
  apply mul_le_mul_of_nonneg_left _ ((abs_nonneg _).trans (cap y))
  change exp (u y) ≤ exp (H y) + exp (-(H y))
  unfold u
  split
  · exact le_add_of_nonneg_right (exp_pos _).le
  · exact le_add_of_nonneg_left (exp_pos _).le


def weight (p b : ℝ) (z : X → Label) := ∏ x, law p b (z x)

def offset (p b : ℝ) (z : X → Label) (d : X → ℝ) :=
  ∑ x, centered p b (z x) (d x)

theorem weight_pos {p b : ℝ} (hp : 0 ≤ p) (hb : 0 ≤ b) (hg : 0 ≤ 1-p-b)
    (z : X → Label) : 0 ≤ weight p b z :=
  prod_nonneg fun x _ => law_pos hp hb hg (z x)

variable [DecidableEq X] [Nonempty X]

omit [Nonempty X] in
theorem weight_total (p b : ℝ) : (∑ z : X → Label, weight p b z) = 1 := by
  unfold weight
  rw [← Fintype.prod_sum (fun (_ : X) a => law p b a)]
  simp only [law_one, prod_const_one]

/-- 汇合每一列的有理二次上界，只在最后承担一次核对角元的代价。 -/
theorem family_mgf {p b κ c : ℝ} {K : X → X → ℝ} (d : I → X → ℝ)
    (hp : 0 ≤ p) (hb : 0 ≤ b) (hg : 0 ≤ 1-p-b) (hk : 0 < κ)
    (hm : ∀ x y, |K x y| ≤ κ) (he : ∀ y, ∑ x, K x y ^ 2 ≤ (Fintype.card X : ℝ)*κ)
    (hs : ∀ x y, |2*c*K x y| ≤ 1/4) (hd : ∀ i, reproduces K (d i))
    (hn : ∀ i, mass (d i) = (Fintype.card X : ℝ)) :
    (∑ z : X → Label, weight p b z * peak (fun i => c*offset p b z (d i))) ≤
      2*κ*exp ((18/17:ℝ)*rate p b*(2*c)^2*((Fintype.card X : ℝ)*κ)) := by
  let r := rate p b
  let n := (Fintype.card X : ℝ)
  have hr : 0 ≤ r := rate_pos hp hb hg
  have hn0 : 0 < n := by unfold n; exact_mod_cast Fintype.card_pos
  let W := fun (z : X → Label) (x : X) => coeff (z x)*(2*c)
  let H := fun (z : X → Label) (y : X) => ∑ x, W z x * K x y
  let B := exp ((18/17:ℝ)*r*(2*c)^2*(n*κ))
  have col (y : X) :
      (∑ z : X → Label, weight r r z * (exp (H z y)+exp (-(H z y)))) ≤ B+B := by
    simp only [mul_add, sum_add_distrib]
    apply add_le_add
    · simpa only [H, W, weight, B, n, mul_assoc] using
        column_mgf (c := c) (fun x => K x y) hr (fun x => hs x y) (he y)
    have hs' (x : X) : |2*(-c)*K x y| ≤ 1/4 := by
      simpa only [mul_neg, neg_mul, abs_neg] using hs x y
    have h := column_mgf (c := -c) (fun x => K x y) hr hs' (he y)
    simpa only [H, W, weight, B, n, mul_neg, neg_mul, even_two.neg_pow,
      sum_neg_distrib, mul_assoc] using h
  have tr := tensorize (law p b) (law r r) (law_pos hp hb hg) (rate_law hp hb hg)
    (fun x a i => c * centered p b a (d i x)) (fun x a i => coeff a * (2*c*d i x))
    (fun x h => compare_one p b c hp hb hg h (fun i => d i x))
  simp only [← mul_sum] at tr
  refine tr.trans ?_
  apply le_of_mul_le_mul_left _ hn0
  rw [mul_sum]
  calc
    _ ≤ ∑ z : X → Label, κ * ∑ y, weight r r z * (exp (H z y)+exp (-(H z y))) := by
      apply sum_le_sum
      intro z _
      have hw : 0 ≤ weight r r z := prod_nonneg fun x _ => rate_law hp hb hg (z x)
      have key := mul_le_mul_of_nonneg_left (kernel_peak (W z) d hm hd hn) hw
      rw [mul_left_comm n, ← mul_sum, mul_left_comm κ]
      simpa only [W, H, n, weight, mul_assoc] using key
    _ = κ * ∑ y, ∑ z : X → Label, weight r r z * (exp (H z y)+exp (-(H z y))) := by
      rw [← mul_sum, sum_comm]
    _ ≤ κ * ∑ _ : X, (B+B) := mul_le_mul_of_nonneg_left
        (sum_le_sum fun y _ => col y) hk.le
    _ = n * (2*κ*B) := by
      rw [sum_const, card_univ, nsmul_eq_mul]
      unfold n
      ring


/-- 失败只要求存在一个坏方向。每张坏标签表可独立选一个方向。 -/
def Bad (K : X → X → ℝ) (p b t : ℝ) (z : X → Label) : Prop :=
  ∃ d : X → ℝ, reproduces K d ∧ mass d = (Fintype.card X : ℝ) ∧
    (Fintype.card X : ℝ)*t ≤ offset p b z d

omit [Nonempty X] in
theorem markov_peak {K : X → X → ℝ} {p b t c : ℝ} (hc : 0 ≤ c)
    (hp : 0 ≤ p) (hb : 0 ≤ b) (hg : 0 ≤ 1-p-b)
    (d : I → X → ℝ)
    (cover : ∀ z, Bad K p b t z → ∃ i, (Fintype.card X : ℝ)*t ≤ offset p b z (d i)) :
    (∑ z ∈ univ.filter (Bad K p b t), weight p b z) * exp (c*((Fintype.card X : ℝ)*t)) ≤
    ∑ z : X → Label, weight p b z * peak (fun i => c * offset p b z (d i)) := by
  rw [sum_mul, sum_filter]
  refine sum_le_sum fun z _ => ?_
  split
  · obtain ⟨i, hi⟩ := cover z ‹_›
    apply mul_le_mul_of_nonneg_left _ (weight_pos hp hb hg z)
    apply Real.exp_le_exp.mpr
    exact (mul_le_mul_of_nonneg_left hi hc).trans
      (height_at (fun i => c * offset p b z (d i)) i)
  exact mul_nonneg (weight_pos hp hb hg z) (exp_pos _).le

private theorem exponent_cost {κ t β r : ℝ} (n : ℝ) (hn : 0 < n)
    (hk : 0 < κ) (hβ : 0 < β) (hr : r ≤ β) :
    (18/17:ℝ)*r*(2*(t/(8*κ*β)))^2*(n*κ) - t/(8*κ*β)*(n*t) ≤
      -(n*t^2/(17*κ*β)) := by
  refine le_trans (b := (18/17:ℝ)*β*(2*(t/(8*κ*β)))^2*(n*κ) - t/(8*κ*β)*(n*t)) ?_ ?_
  · gcongr
  apply le_of_eq
  field_simp
  ring

/-- 任意有限重现核的偏差上界。标签各自独立，候选背景和幅度可以依赖整份标签。 -/
theorem random_upper {p b κ t : ℝ} {K : X → X → ℝ}
    (hp : 0 ≤ p) (hb : 0 ≤ b) (ht : 0 < t) (hg : t ≤ 1-p-b) (hk : 0 < κ)
    (hm : ∀ x y, |K x y| ≤ κ)
    (he : ∀ y, ∑ x, K x y ^ 2 ≤ (Fintype.card X : ℝ)*κ) :
    (∑ z ∈ univ.filter (Bad K p b t), weight p b z) ≤
      2*κ*exp (-((Fintype.card X : ℝ)*t^2/(17*κ*(1-p-b+min p b)))) := by
  let n := (Fintype.card X : ℝ)
  let β := 1-p-b+min p b
  let c := t/(8*κ*β)
  have htg : 0 ≤ 1-p-b := ht.le.trans hg
  have htβ : t ≤ β := hg.trans (le_add_of_nonneg_right (le_min hp hb))
  have hβ : 0 < β := ht.trans_le htβ
  have hc : 0 < c := by unfold c; positivity
  have hn : 0 < n := by unfold n; exact_mod_cast Fintype.card_pos
  have hs (x y : X) : |2*c*K x y| ≤ 1/4 := by
    rw [abs_mul, abs_of_pos (by positivity : 0 < 2*c)]
    refine (mul_le_mul_of_nonneg_left (hm x y) (by positivity : 0 ≤ 2*c)).trans ?_
    unfold c
    field_simp
    linarith
  by_cases hex : ∃ z, Bad K p b t z
  · let J := {z : X → Label // Bad K p b t z}
    let : Nonempty J := ⟨⟨hex.choose, hex.choose_spec⟩⟩
    choose d hd hn' hval using (fun z : J => z.property)
    have cover (z : X → Label) (hz : Bad K p b t z) : ∃ i, n*t ≤ offset p b z (d i) :=
      ⟨⟨z, hz⟩, hval ⟨z, hz⟩⟩
    have bound := (markov_peak hc.le hp hb htg d cover).trans
      (family_mgf d hp hb htg hk hm he hs hd hn')
    apply (le_div_iff₀ (exp_pos (c*(n*t)))).mpr bound |>.trans
    rw [mul_div_assoc, ← Real.exp_sub]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact Real.exp_le_exp.mpr (exponent_cost n hn hk hβ (rate_bound hp hb htg))
  have empty : univ.filter (Bad K p b t) = ∅ := by
    ext z
    simp [show ¬ Bad K p b t z from fun h => hex ⟨z, h⟩]
  rw [empty, sum_empty]
  positivity

end ContrastMoment
