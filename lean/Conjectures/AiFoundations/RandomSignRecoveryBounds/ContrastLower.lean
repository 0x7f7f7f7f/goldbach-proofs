import Conjectures.AiFoundations.RandomSignRecoveryBounds.ContrastCoupling

/-!
在分组均值空间内证明任何解码器的失败下界。每个非零位置只需三种可能的幅度。
-/
noncomputable section
namespace ContrastLower

open Finset ContrastSigns ContrastMoment ContrastCoupling
open scoped Classical

variable {G X : Type} [Fintype G] [Fintype X]

def allowed : Label → ℝ → Prop
  | none => fun v => v = 0
  | some true => fun v => v = 1 ∨ v = 2 ∨ v = 3
  | some false => fun v => v = -1 ∨ v = -2 ∨ v = -3

def plus : Label → Bool
  | some true => true
  | _ => false

def nonneg : Label → Bool
  | some false => false
  | _ => true

def flags (f : Label → Bool) (s : X → Label) := fun i => f (s i)

/-- 若前者的正位置正好是后者的非负位置，可以安排相差二的目标值。 -/
theorem two_shift (a b : Label) (h : plus a = nonneg b) :
    ∃ u v : ℝ, allowed a u ∧ allowed b v ∧ u-v = 2 := by
  rcases a with _ | (_ | _) <;> rcases b with _ | (_ | _) <;>
    simp only [plus, nonneg] at h <;> try contradiction
  · exact ⟨0, -2, rfl, Or.inr (Or.inl rfl), by norm_num⟩
  · exact ⟨-1, -3, Or.inl rfl, Or.inr (Or.inr rfl), by norm_num⟩
  · exact ⟨2, 0, Or.inr (Or.inl rfl), rfl, by norm_num⟩
  exact ⟨3, 1, Or.inr (Or.inr rfl), Or.inl rfl, by norm_num⟩

omit [Fintype X] in
private theorem block (a b : X → Label)
    (h : a = b ∨ Related (flags plus) (flags nonneg) a b) :
    ∃ (u v : X → ℝ) (c : ℝ), (∀ j, allowed (a j) (u j) ∧ allowed (b j) (v j) ∧
      u j - v j = c) ∧ (Related (flags plus) (flags nonneg) a b → c ≠ 0) := by
  by_cases hr : Related (flags plus) (flags nonneg) a b
  · rcases hr with hpos | hneg
    · choose u v huv using fun j => two_shift (a j) (b j) (congrFun hpos j)
      exact ⟨u, v, 2, huv, by norm_num⟩
    choose v u hvu using fun j => two_shift (b j) (a j) (congrFun hneg j)
    exact ⟨u, v, -2, fun j => ⟨(hvu j).2.1, (hvu j).1, by linarith only [(hvu j).2.2]⟩,
      by norm_num⟩
  have same := h.resolve_right hr
  subst b
  have ok (z : Label) : allowed z (coeff z) := by
    rcases z with _ | (_ | _) <;> simp [allowed, coeff]
  exact ⟨coeff ∘ a, coeff ∘ a, 0, fun j => ⟨ok _, ok _, sub_self _⟩,
    fun he => (hr he).elim⟩

abbrev Decoder (G X : Type) := (G → X → ℝ) → G → X → ℝ

def Good (decode : Decoder G X) (z : G → X → Label) : Prop :=
  ∀ (u : G → X → ℝ) (c : G → ℝ), (∀ i j, allowed (z i j) (u i j)) →
    decode (fun i j => u i j + c i) = u

omit [Fintype X] [Fintype G] in
theorem incompatible [Nonempty X] (decode : Decoder G X) :
    Independent (flags plus) (flags nonneg) (Good decode) := by
  intro a b ha hb rel
  choose u v c hc using fun i => block (a i) (b i) (rel i)
  have hu := ha u (fun _ => 0) (fun i j => ((hc i).1 j).1)
  have hv := hb v c (fun i j => ((hc i).1 j).2.1)
  have same : (fun i j => u i j + (0:ℝ)) = fun i j => v i j + c i := by
    funext i j
    linarith only [((hc i).1 j).2.2]
  rw [same, hv] at hu
  intro i hi
  obtain ⟨j⟩ := ‹Nonempty X›
  apply (hc i).2 hi
  rw [← ((hc i).1 j).2.2, hu, sub_self]

variable [DecidableEq X] [DecidableEq G] [Nonempty X]

/-- 组长、组数、背景估计规则均可任意。失败事件只要求存在一份合格的困难输入。 -/
theorem block_lower (decode : Decoder G X) {p b : ℝ}
    (hp : 0 ≤ p) (hb : 0 ≤ b) (hg : 0 ≤ 1-p-b) :
    (1-(1-overlap (weight (X := X) p b) (flags plus) (flags nonneg))^Fintype.card G)/2 ≤
     ∑ z ∈ univ.filter (fun z => ¬ Good decode z), ∏ i, ∏ j, law p b (z i j) :=
  overlap_lower (weight_pos hp hb hg) (weight_total p b) (incompatible decode)


open Real

omit [Nonempty X] in
theorem flags_weight (p b : ℝ) (f : Label → Bool) (s : X → Bool) :
    marginal (weight p b) (flags f) s =
    ∏ i, ∑ a : Label, if f a = s i then law p b a else 0 := by
  rw [Fintype.prod_sum]
  unfold marginal weight
  rw [sum_filter]
  refine sum_congr rfl fun a _ => ?_
  rw [prod_ite_zero]
  have h : flags f a = s ↔ ∀ i ∈ (univ : Finset X), f (a i) = s i := by
    simp only [funext_iff, flags, mem_univ, forall_const]
  by_cases he : flags f a = s
  · rw [ite_eq_left he, ite_eq_left (h.mp he)]
  rw [ite_eq_right he, ite_eq_right (mt h.mpr he)]

omit [Nonempty X] in
theorem root_overlap (p b : ℝ) (hp : 0 ≤ p) (hb : 0 ≤ b) (hg : 0 ≤ 1-p-b) :
    (sqrt p * sqrt (1-b)+sqrt (1-p)*sqrt b) ^ Fintype.card X =
      ∑ s : X → Bool, sqrt (marginal (weight p b) (flags plus) s) *
        sqrt (marginal (weight p b) (flags nonneg) s) := by
  let a := fun (v : Bool) => if v then p else 1-p
  let c := fun (v : Bool) => if v then 1-b else b
  have h1 (v : Bool) : (∑ t, if plus t = v then law p b t else 0) = a v := by
    cases v <;> simp [law, plus, a]
  have h2 (v : Bool) : (∑ t, if nonneg t = v then law p b t else 0) = c v := by
    cases v <;> simp [law, nonneg, c]
    ring
  have ha (v : Bool) : 0 ≤ a v := by
    cases v <;> simp [a] <;> linarith
  have hc (v : Bool) : 0 ≤ c v := by
    cases v <;> simp [c] <;> linarith
  have left : (sqrt p * sqrt (1-b)+sqrt (1-p)*sqrt b) ^ Fintype.card X =
      ∏ _ : X, ∑ t : Bool, sqrt (a t)*sqrt (c t) := by
    simp [a, c]
  rw [left, Fintype.prod_sum]
  refine sum_congr rfl fun s _ => ?_
  simp only [flags_weight, h1, h2, prod_mul_distrib]
  rw [Real.sqrt_prod _ (fun i _ => ha (s i)), Real.sqrt_prod _ (fun i _ => hc (s i))]

omit [Nonempty X] in
theorem affinity_lower {p b : ℝ} (hp : 0 ≤ p) (hb : 0 ≤ b) (hg : 0 ≤ 1-p-b) :
    ((sqrt p*sqrt (1-b)+sqrt (1-p)*sqrt b)^Fintype.card X)^2 ≤
      2 * overlap (weight (X := X) p b) (flags plus) (flags nonneg) := by
  let w := weight (X := X) p b
  let u := marginal w (flags plus)
  let v := marginal w (flags nonneg)
  have hw : ∀ s, 0 ≤ w s := weight_pos hp hb hg
  have hu : ∀ s, 0 ≤ u s := marginal_pos hw _
  have hv : ∀ s, 0 ≤ v s := marginal_pos hw _
  have hmin (s) := le_min (hu s) (hv s)
  have hmax (s) := (hu s).trans (le_max_left (u s) (v s))
  have hx (s) : sqrt (u s)*sqrt (v s) =
      sqrt (min (u s) (v s))*sqrt (max (u s) (v s)) := by
    rcases le_total (u s) (v s) with h | h
    · rw [min_eq_left h, max_eq_right h]
    rw [min_eq_right h, max_eq_left h, mul_comm]
  have total (f : Label → Bool) : ∑ s, marginal w (flags f) s = 1 :=
    (sum_fiberwise _ _ _).trans (weight_total p b)
  have upper : (∑ s, max (u s) (v s)) ≤ 2 := by
    calc
      _ ≤ ∑ s, (u s + v s) := sum_le_sum fun s _ =>
        max_le (le_add_of_nonneg_right (hv s)) (le_add_of_nonneg_left (hu s))
      _ = 2 := by rw [sum_add_distrib, show ∑ s, u s = 1 from total plus,
        show ∑ s, v s = 1 from total nonneg]; norm_num
  rw [root_overlap p b hp hb hg]
  change (∑ s, sqrt (u s)*sqrt (v s))^2 ≤ 2 * ∑ s, min (u s) (v s)
  simp only [hx]
  refine (sum_mul_sq_le_sq_mul_sq _ _ _).trans ?_
  simp only [Real.sq_sqrt (hmin _), Real.sq_sqrt (hmax _)]
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right upper (sum_nonneg fun s _ => hmin s)


private theorem root_cost {x y β : ℝ} (hx : 0 ≤ x) (hy : x ≤ y)
    (hβ : 0 < β) (hc : β ≤ y) :
    x+y-2*sqrt x*sqrt y ≤ (y-x)^2/β := by
  have h1 := Real.sq_sqrt hx
  have h2 := Real.sq_sqrt (hx.trans hy)
  have h3 : β ≤ (sqrt y+sqrt x)^2 := by
    nlinarith only [h1, h2, hx, hc, mul_nonneg (sqrt_nonneg y) (sqrt_nonneg x)]
  have diff : (sqrt y-sqrt x)*(sqrt y+sqrt x) = y-x := by linarith only [h1, h2]
  rw [le_div_iff₀ hβ, show x+y-2*sqrt x*sqrt y=(sqrt y-sqrt x)^2 by
    linarith only [h1, h2], ← diff, mul_pow]
  exact mul_le_mul_of_nonneg_left h3 (sq_nonneg _)

private theorem root_ge {x y : ℝ} (hx : 0 ≤ x) (hy : x ≤ y) : x ≤ sqrt x * sqrt y := by
  exact (Real.mul_self_sqrt hx).symm.le.trans
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hy) (sqrt_nonneg _))

private theorem root_exp {p b : ℝ} (hp : 0 ≤ p) (hb : 0 ≤ b)
    (hg : 0 < 1-p-b) (hg' : 1-p-b ≤ 1/2) :
    exp (-2*((1-p-b)^2/(1-p-b+min p b))) ≤ sqrt p * sqrt (1-b)+sqrt (1-p)*sqrt b := by
  let β := 1-p-b+min p b
  have pos : 0 < β := add_pos_of_pos_of_nonneg hg (le_min hp hb)
  let a := sqrt p * sqrt (1-b)+sqrt (1-p)*sqrt b
  have va : 1/2 ≤ a := by
    unfold a
    linarith only [hg', root_ge hp (show p ≤ 1-b by linarith),
      root_ge hb (show b ≤ 1-p by linarith)]
  have small : 1-a ≤ (1-p-b)^2/β := by
    have sx := root_cost hp (show p ≤ 1-b by linarith) pos (by
      unfold β
      linarith only [min_le_left p b])
    have sy := root_cost hb (show b ≤ 1-p by linarith) pos (by
      unfold β
      linarith only [min_le_right p b])
    rw [show 1-b-p = 1-p-b by ring] at sx
    unfold a
    linarith only [sx, sy]
  have first : exp (-2*((1-p-b)^2/β)) ≤ exp (-(2*(1-a))) := by
    rw [Real.exp_le_exp]
    linarith only [small]
  refine first.trans ?_
  rw [Real.exp_neg, inv_eq_one_div, div_le_iff₀ (exp_pos _)]
  change 1 ≤ a * _
  have step := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (2*(1-a)))
    (show 0 ≤ a by linarith only [va])
  have top : a ≤ 1 := by
    unfold a
    nlinarith only [sq_nonneg (sqrt p - sqrt (1-b)), sq_nonneg (sqrt b - sqrt (1-p)),
      Real.sq_sqrt hp, Real.sq_sqrt hb, Real.sq_sqrt (show 0 ≤ 1-b by linarith),
      Real.sq_sqrt (show 0 ≤ 1-p by linarith)]
  exact (show 1 ≤ a*(2*(1-a)+1) by
    nlinarith only [mul_nonneg (sub_nonneg.mpr va) (sub_nonneg.mpr top)]).trans step

omit [Nonempty X] in
theorem overlap_exp {p b : ℝ} (hp : 0 ≤ p) (hb : 0 ≤ b)
    (hg : 0 < 1-p-b) (hg' : 1-p-b ≤ 1/2) :
    exp (-4*(Fintype.card X : ℝ)*((1-p-b)^2/(1-p-b+min p b)))/2 ≤
    overlap (weight (X := X) p b) (flags plus) (flags nonneg) := by
  rw [div_le_iff₀ (by norm_num : (0:ℝ)<2), mul_comm _ (2:ℝ)]
  refine le_trans ?_ (affinity_lower hp hb hg.le)
  have e := root_exp hp hb hg hg'
  have pp := pow_le_pow_left₀ (exp_pos _).le e (Fintype.card X)
  refine le_trans ?_ (pow_le_pow_left₀ (by positivity) pp 2)
  rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
  apply le_of_eq
  congr 1
  push_cast
  ring

/-- 对任意解码器的显式失败概率。它与充分界含有相同的符号比例参数。 -/
theorem random_lower (decode : Decoder G X) {p b : ℝ}
    (hp : 0 ≤ p) (hb : 0 ≤ b) (hg : 0 < 1-p-b) (hg' : 1-p-b ≤ 1/2) :
    (1-(1-exp (-4*(Fintype.card X : ℝ)*((1-p-b)^2/(1-p-b+min p b)))/2)^Fintype.card G)/2 ≤
     ∑ z ∈ univ.filter (fun z => ¬ Good decode z), ∏ i, ∏ j, law p b (z i j) := by
  have rest : 0 ≤ 1-overlap (weight (X := X) p b) (flags plus) (flags nonneg) := by
    rw [← rest_total (weight_pos hp hb hg.le) (weight_total p b)]
    exact sum_nonneg fun _ _ => rest_pos (weight_pos hp hb hg.le) _ _ _
  refine le_trans ?_ (block_lower decode hp hb hg.le)
  exact div_le_div_of_nonneg_right (sub_le_sub_left
    (pow_le_pow_left₀ rest (sub_le_sub_left (overlap_exp hp hb hg hg') 1) _) 1) (by norm_num)

end ContrastLower
