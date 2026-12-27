import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Tactic.Abel
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

/-!
在任意有限集合上进行独立抽样，控制一族函数的最大偏差。
有限求和形式便于把连续幅度的反例按标签各选一个见证，无需可测性假设。
-/
noncomputable section
namespace ContrastSigns

open Finset Real
open scoped Classical

variable {I A X : Type} [Fintype I] [Nonempty I] [Fintype A] [Fintype X]

def height (f : I → ℝ) := univ.sup' univ_nonempty f

def peak (f : I → ℝ) := exp (height f)

theorem height_at (f : I → ℝ) (i : I) : f i ≤ height f :=
  le_sup' f (mem_univ i)

theorem height_eq (f : I → ℝ) : ∃ i, height f = f i := by
  obtain ⟨i, _, h⟩ := exists_mem_eq_sup' univ_nonempty f
  exact ⟨i, h⟩

/-- 只需控制较大的一项与两项之和，便能控制两个指数之和。 -/
theorem exp_pair (a b c d : ℝ) (ha : a ≤ c) (hb : b ≤ c) (hs : a+b ≤ c+d) :
    exp a + exp b ≤ exp c + exp d := by
  have h := Real.exp_le_exp.mpr hs
  rw [Real.exp_add, Real.exp_add] at h
  have u := mul_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr ha))
    (sub_nonneg.mpr (Real.exp_le_exp.mpr hb))
  apply le_of_mul_le_mul_left _ (exp_pos c)
  linarith only [h, u]

/-- 单个随机符号的收缩，不在每次替换时损失常数。 -/
theorem contraction (h u v : I → ℝ) (hp : ∀ i, |u i| ≤ |v i|)
    (hd : ∀ i j, |u i-u j| ≤ |v i-v j|) :
    peak (fun i => h i+u i) + peak (fun i => h i-u i) ≤
    peak (fun i => h i+v i) + peak (fun i => h i-v i) := by
  let c := height (fun i => h i+v i)
  let d := height (fun i => h i-v i)
  have hc (i : I) : h i+v i ≤ c := height_at _ i
  have he (i : I) : h i-v i ≤ d := height_at _ i
  have major (i : I) : h i + |u i| ≤ max c d := by
    refine (add_le_add_right (hp i) (h i)).trans ?_
    rcases le_total 0 (v i) with hi | hi
    · rw [abs_of_nonneg hi]
      exact (hc i).trans (le_max_left _ _)
    rw [abs_of_nonpos hi, ← sub_eq_add_neg]
    exact (he i).trans (le_max_right _ _)
  obtain ⟨i, hi⟩ := height_eq (fun i => h i+u i)
  obtain ⟨j, hj⟩ := height_eq (fun i => h i-u i)
  have ha : h i + u i ≤ max c d := le_trans (by linarith only [le_abs_self (u i)]) (major i)
  have hb : h j - u j ≤ max c d := le_trans (by linarith only [neg_le_abs (u j)]) (major j)
  have hs : h i + u i + (h j - u j) ≤ c+d := by
    have hu := (le_abs_self _).trans (hd i j)
    rcases le_total 0 (v i-v j) with h1 | h1
    · rw [abs_of_nonneg h1] at hu
      linarith only [hu, hc i, he j]
    rw [abs_of_nonpos h1] at hu
    linarith only [hu, hc j, he i]
  unfold peak
  rw [hi, hj]
  rcases le_total d c with hdc | hdc
  · rw [max_eq_left hdc] at ha hb
    exact exp_pair _ _ c d ha hb hs
  rw [max_eq_right hdc] at ha hb
  rw [add_comm c d] at hs
  exact (exp_pair _ _ d c ha hb hs).trans_eq (add_comm _ _)

/-- 有限概率权的指数凸性，用一条切线即可。 -/
theorem jensen (w f : A → ℝ) (hw : ∀ a, 0 ≤ w a) (h1 : ∑ a, w a = 1) :
    exp (∑ a, w a*f a) ≤ ∑ a, w a*exp (f a) := by
  let m := ∑ a, w a*f a
  have line (a : A) : w a*((f a-m+1)*exp m) ≤ w a*exp (f a) := by
    apply mul_le_mul_of_nonneg_left _ (hw a)
    have h := mul_le_mul_of_nonneg_right (add_one_le_exp (f a-m)) (exp_pos m).le
    rwa [← Real.exp_add, sub_add_cancel] at h
  refine le_trans ?_ (sum_le_sum (s := univ) fun a _ => line a)
  simp only [← mul_assoc, ← sum_mul, mul_add, mul_one, mul_sub, sum_add_distrib,
    sum_sub_distrib, h1, one_mul]
  change exp m ≤ (m - m + 1) * exp m
  simp

/-- 将一个中心化的随机项替换为两个独立样本的差。 -/
theorem ghost (w : A → ℝ) (h : I → ℝ) (g : A → I → ℝ)
    (hw : ∀ a, 0 ≤ w a) (h1 : ∑ a, w a = 1) :
    (∑ a, w a * peak (fun i => h i + (g a i - ∑ b, w b*g b i))) ≤
      ∑ a, w a * ∑ b, w b * peak (fun i => h i + (g a i-g b i)) := by
  refine sum_le_sum fun a _ => mul_le_mul_of_nonneg_left ?_ (hw a)
  let f := fun b i => h i + (g a i-g b i)
  obtain ⟨i, hi⟩ := height_eq (fun i => h i + (g a i - ∑ b, w b*g b i))
  have e : h i + (g a i - ∑ b, w b*g b i) = ∑ b, w b*f b i := by
    simp only [f, mul_add, mul_sub, sum_add_distrib, sum_sub_distrib, ← sum_mul, h1, one_mul]
  unfold peak
  rw [hi, e]
  exact (jensen w (fun b => f b i) hw h1).trans
    (sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (height_at (f b) i)) (hw b))

section Product

variable [Nonempty A] [DecidableEq X]

private def swapAt (x : X) : ((X → A) × A) ≃ ((X → A) × A) where
  toFun p := (Function.update p.1 x p.2, p.1 x)
  invFun p := (Function.update p.1 x p.2, p.1 x)
  left_inv := by rintro ⟨v, a⟩; simp [Function.update_idem]
  right_inv := by rintro ⟨v, a⟩; simp [Function.update_idem]

omit [Nonempty A] in
private theorem refresh (F : (X → A) → ℝ) (x : X) :
    (∑ v : X → A, ∑ a, F (Function.update v x a)) =
      (Fintype.card A : ℝ) * ∑ v, F v := by
  have h := (swapAt (A := A) x).sum_comp (fun p => F p.1)
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at h
  change (∑ v : X → A, ∑ a, F (Function.update v x a)) = ∑ v, ∑ _ : A, F v at h
  rw [h]
  simp [nsmul_eq_mul, mul_sum]

omit [Nonempty A] in
private theorem one_coord (w : X → A → ℝ) (v : X → A → I → ℝ) (x : X) (z : X → A) :
    (∑ a, (∏ y, w y (Function.update z x a y)) *
      peak (fun i => ∑ y, v y (Function.update z x a y) i)) =
    (∏ y ∈ univ.erase x, w y (z y)) *
    ∑ a, w x a * peak (fun i => (∑ y ∈ univ.erase x, v y (z y) i) + v x a i) := by
  rw [mul_sum]
  refine sum_congr rfl fun a _ => ?_
  have hp : (∏ y, w y (Function.update z x a y)) =
      (∏ y ∈ univ.erase x, w y (z y)) * w x a := by
    rw [← prod_erase_mul _ (fun y => w y (Function.update z x a y)) (mem_univ x),
        Function.update_self]
    congr 1
    exact prod_congr rfl fun y hy => by simp [(mem_erase.mp hy).1]
  have hs (i : I) : (∑ y, v y (Function.update z x a y) i) =
      (∑ y ∈ univ.erase x, v y (z y) i) + v x a i := by
    rw [← sum_erase_add _ (fun y => v y (Function.update z x a y) i) (mem_univ x),
        Function.update_self]
    congr 1
    exact sum_congr rfl fun y hy => by simp [(mem_erase.mp hy).1]
  rw [hp, mul_assoc, funext hs]

/-- 如果对任意既有得分，替换一个位置都不减小指数矩，就可替换所有独立位置。 -/
theorem tensorize (p q : A → ℝ) (hp : ∀ a, 0 ≤ p a) (hq : ∀ a, 0 ≤ q a)
    (u v : X → A → I → ℝ)
    (step : ∀ (x : X) (h : I → ℝ),
      (∑ a, p a * peak (fun i => h i + u x a i)) ≤
       ∑ a, q a * peak (fun i => h i + v x a i)) :
    (∑ z : X → A, (∏ x, p (z x)) * peak (fun i => ∑ x, u x (z x) i)) ≤
     ∑ z : X → A, (∏ x, q (z x)) * peak (fun i => ∑ x, v x (z x) i) := by
  let w := fun (s : Finset X) (x : X) => if x ∈ s then q else p
  let g := fun (s : Finset X) (x : X) => if x ∈ s then v x else u x
  let F := fun (s : Finset X) (z : X → A) =>
    (∏ x, w s x (z x)) * peak (fun i => ∑ x, g s x (z x) i)
  have total (s : Finset X) : (∑ z, F ∅ z) ≤ ∑ z, F s z := by
    induction s using Finset.induction_on with
    | empty => exact le_rfl
    | @insert x s hx ih =>
      refine ih.trans ?_
      have pos : 0 < (Fintype.card A : ℝ) := by exact_mod_cast Fintype.card_pos
      apply le_of_mul_le_mul_left _ pos
      rw [← refresh (F s) x, ← refresh (F (insert x s)) x]
      refine sum_le_sum fun z _ => ?_
      unfold F
      rw [one_coord, one_coord]
      have ew (y : X) (hy : y ∈ univ.erase x) : w (insert x s) y = w s y := by
        simp [w, (mem_erase.mp hy).1]
      have eg (y : X) (hy : y ∈ univ.erase x) : g (insert x s) y = g s y := by
        simp [g, (mem_erase.mp hy).1]
      have pw : (∏ y ∈ univ.erase x, w (insert x s) y (z y)) =
          ∏ y ∈ univ.erase x, w s y (z y) :=
        prod_congr rfl fun y hy => by rw [ew y hy]
      have pg (i : I) : (∑ y ∈ univ.erase x, g (insert x s) y (z y) i) =
          ∑ y ∈ univ.erase x, g s y (z y) i :=
        sum_congr rfl fun y hy => by rw [eg y hy]
      rw [pw]
      apply mul_le_mul_of_nonneg_left
      · simp only [pg, show w s x = p from ite_eq_right hx, show g s x = u x from ite_eq_right hx,
          show w (insert x s) x = q from ite_eq_left (mem_insert_self ..),
          show g (insert x s) x = v x from ite_eq_left (mem_insert_self ..)]
        exact step x _
      exact prod_nonneg fun y _ => by unfold w; split <;> first | apply hp | apply hq
  simpa [F, g, w] using total univ

end Product

/-- 三种标签，空标签代表干净位置。 -/
abbrev Label := Option Bool

def law (p b : ℝ) : Label → ℝ
  | none => 1-p-b
  | some true => p
  | some false => b

def rate (p b : ℝ) := p*b+(p+b)*(1-p-b)

def term : Label → ℝ → ℝ
  | none => fun x => -|x|
  | some true => fun x => x
  | some false => fun x => -x

def coeff : Label → ℝ
  | none => 0
  | some true => 1
  | some false => -1

theorem law_one (p b : ℝ) : ∑ a, law p b a = 1 := by
  rw [Fintype.sum_option, Fintype.sum_bool]
  simp only [law]
  ring

theorem law_pos {p b : ℝ} (hp : 0 ≤ p) (hb : 0 ≤ b) (hg : 0 ≤ 1-p-b) :
    ∀ a, 0 ≤ law p b a := by
  rintro (_ | (_ | _)) <;> simp only [law] <;> assumption

theorem rate_pos {p b : ℝ} (hp : 0 ≤ p) (hb : 0 ≤ b) (hg : 0 ≤ 1-p-b) :
    0 ≤ rate p b := add_nonneg (mul_nonneg hp hb) (mul_nonneg (add_nonneg hp hb) hg)

theorem rate_law {p b : ℝ} (hp : 0 ≤ p) (hb : 0 ≤ b) (hg : 0 ≤ 1-p-b) :
    ∀ a, 0 ≤ law (rate p b) (rate p b) a := by
  apply law_pos (rate_pos hp hb hg) (rate_pos hp hb hg)
  unfold rate
  nlinarith only [sq_nonneg p, sq_nonneg b, sq_nonneg (1-p-b)]

theorem rate_bound {p b : ℝ} (hp : 0 ≤ p) (hb : 0 ≤ b) (hg : 0 ≤ 1-p-b) :
    rate p b ≤ 1-p-b + min p b := by
  unfold rate
  rcases le_total p b with h | h
  · rw [min_eq_left h]
    nlinarith only [sq_nonneg (1-p-b), mul_nonneg hp (show 0 ≤ 1-b by linarith)]
  rw [min_eq_right h]
  nlinarith only [sq_nonneg (1-p-b), mul_nonneg hb (show 0 ≤ 1-p by linarith)]

theorem term_mean (p b x : ℝ) :
    (∑ a, law p b a * term a x) = (p-b)*x-(1-p-b)*|x| := by
  simp only [Fintype.sum_option, Fintype.sum_bool, law, term]
  ring

theorem term_change (a : Label) (x y : ℝ) : |term a x-term a y| ≤ |x-y| := by
  rcases a with _ | (_ | _)
  · simp only [term, neg_sub_neg]
    apply abs_le.mpr
    exact ⟨by linarith only [abs_sub_abs_le_abs_sub x y],
      (abs_sub_abs_le_abs_sub y x).trans_eq (abs_sub_comm y x)⟩
  · simp only [term, neg_sub_neg, abs_sub_comm y x, le_refl]
  exact le_rfl

private theorem term_pair (a b : Label) (x y c : ℝ) :
    |(c*term a x-c*term b x) - (c*term a y-c*term b y)| ≤ |2*c*x-2*c*y| := by
  rw [show (c*term a x-c*term b x)-(c*term a y-c*term b y) =
    c*((term a x-term a y)-(term b x-term b y)) by ring, abs_mul,
    show 2*c*x-2*c*y = c*(2*(x-y)) by ring, abs_mul c, abs_mul (2:ℝ), abs_of_pos (by norm_num : (0:ℝ)<2)]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg c)
  linarith only [abs_sub (term a x-term a y) (term b x-term b y),
    term_change a x y, term_change b x y]

def centered (p b : ℝ) (a : Label) (x : ℝ) :=
  term a x - ((p-b)*x-(1-p-b)*|x|)

/-- 单个位置的比较。两个副本相同的概率完全保留在零标签上。 -/
theorem compare_one (p b c : ℝ) (hp : 0 ≤ p) (hb : 0 ≤ b) (hg : 0 ≤ 1-p-b)
    (h d : I → ℝ) :
    (∑ a, law p b a * peak (fun i => h i + c * centered p b a (d i))) ≤
    ∑ a, law (rate p b) (rate p b) a *
      peak (fun i => h i + coeff a * (2*c*d i)) := by
  let F := fun (a b : Label) => peak (fun i => h i + (c*term a (d i)-c*term b (d i)))
  let U := peak (fun i => h i + 2*c*d i)
  let V := peak (fun i => h i - 2*c*d i)
  have diag (a : Label) : F a a = peak h := by simp [F]
  have pair (a b : Label) : F a b + F b a ≤ U+V := by
    have hp' (i : I) : |c*term a (d i)-c*term b (d i)| ≤ |2*c*d i| := by
      have zero (t : Label) : term t 0 = 0 := by
        rcases t with _ | (_ | _) <;> simp [term]
      simpa only [zero, mul_zero, sub_self, sub_zero] using term_pair a b (d i) 0 c
    have e := contraction h (fun i => c*term a (d i)-c*term b (d i))
      (fun i => 2*c*d i) hp' (fun i j => term_pair a b (d i) (d j) c)
    have same (i : I) : h i - (c*term a (d i)-c*term b (d i)) =
        h i + (c*term b (d i)-c*term a (d i)) := by ring
    simp only [same] at e
    exact e
  have hh := ghost (law p b) h (fun a i => c*term a (d i)) (law_pos hp hb hg) (law_one p b)
  have mean (i : I) : (∑ a, law p b a * (c*term a (d i))) =
      c * ((p-b)*d i-(1-p-b)*|d i|) := by
    rw [← term_mean, mul_sum]
    exact sum_congr rfl fun a _ => by ring
  have center (a : Label) (i : I) :
      c * centered p b a (d i) = c*term a (d i) -
        ∑ l, law p b l * (c*term l (d i)) := by
    rw [mean, centered, mul_sub]
  simp only [center]
  refine hh.trans ?_
  change (∑ a, law p b a * ∑ t, law p b t * F a t) ≤ _
  have h1 := mul_le_mul_of_nonneg_left (pair none (some true)) (mul_nonneg hg hp)
  have h2 := mul_le_mul_of_nonneg_left (pair none (some false)) (mul_nonneg hg hb)
  have h3 := mul_le_mul_of_nonneg_left (pair (some true) (some false)) (mul_nonneg hp hb)
  simp only [Fintype.sum_option, Fintype.sum_bool, law, diag, coeff, one_mul, zero_mul,
    neg_mul, add_zero, ← sub_eq_add_neg, rate]
  change _ ≤ _ * peak h + (_ * U + _ * V)
  linarith only [h1, h2, h3]

end ContrastSigns
