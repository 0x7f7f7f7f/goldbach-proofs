import Conjectures.TriangleLogSaving.Rl05.CriticalModel

noncomputable section
namespace Twist.RL
open Osc Real

variable {x y v w m n : ℝ} {b : Base}

def normalized (m x : ℝ) := x / √(x^2 + m)
def curve (v : ℝ) := (9*v - 5*v^3)/45
lemma curve_one : curve 1 = 4/45 := by norm_num [curve]
lemma shape_eq (m x : ℝ) : shape m x = curve (normalized m x) := rfl

lemma curve_lip (hv : 0 ≤ v) (hv' : v ≤ 1) (hw : 0 ≤ w) (hw' : w ≤ 1) :
    |curve v - curve w| ≤ |v-w| := by
  have h : curve v - curve w = (v-w) * ((9 - 5*(v^2 + v*w + w^2))/45) := by
    unfold curve
    ring
  rw [h,abs_mul]
  refine mul_le_of_le_one_right (abs_nonneg _) (abs_le.mpr ?_)
  have he := mul_le_one₀ hv' hw hw'
  constructor <;> nlinarith [mul_nonneg hv hw]

lemma axis_le (hx : 0 ≤ x) (hm : 0 ≤ m) : x ≤ √(x^2 + m) :=
  le_sqrt_of_sq_le (le_add_of_nonneg_right hm)
lemma axis_pos (x : ℝ) (hm : 0 < m) : 0 < √(x^2 + m) :=
  sqrt_pos.mpr (add_pos_of_nonneg_of_pos (sq_nonneg _) hm)
lemma norm_unit (hx : 0 ≤ x) (hm : 0 < m) :
    0 ≤ normalized m x ∧ normalized m x ≤ 1 :=
  ⟨div_nonneg hx (sqrt_nonneg _),(div_le_one (axis_pos _ hm)).mpr (axis_le hx hm.le)⟩

lemma shape_dist (hx : 0 ≤ x) (hm : 0 < m) :
    |shape m x - 4/45| ≤ 1-normalized m x := by
  obtain ⟨ha,hv⟩ := norm_unit hx hm
  rw [shape_eq,← curve_one]
  exact (curve_lip ha hv zero_le_one le_rfl).trans_eq
    (by rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr hv)])

lemma shape_small (hx : 0 ≤ x) (hm : 0 < m) :
    |shape m x - 4/45| ≤ 1 :=
  (shape_dist hx hm).trans (sub_le_self _ (norm_unit hx hm).1)

lemma shape_cost (hx : 0 ≤ x) (hm : 0 < m) :
    |shape m x - 4/45| * x^2 ≤ m := by
  have hd := axis_pos x hm
  have he : 1-normalized m x ≤ 1-(normalized m x)^2 := by
    exact sub_le_sub_left (pow_le_of_le_one (norm_unit hx hm).1 (norm_unit hx hm).2
      (by decide : (2:ℕ) ≠ 0)) _
  refine (mul_le_mul ((shape_dist hx hm).trans he) (le_add_of_nonneg_right hm.le)
    (sq_nonneg _) ((abs_nonneg _).trans ((shape_dist hx hm).trans he))).trans_eq ?_
  rw [normalized,div_pow,sq_sqrt (by positivity),sub_mul,div_mul_cancel₀ _ (by positivity)]
  ring

lemma norm_lip (hx : 0 ≤ x) (hy : 0 ≤ y) (hm : 0 < m) (hn : 0 < n) :
    |normalized m x - normalized n y| ≤
      (|x-y| + (|x-y| + |m-n|/√(x^2 + m))) / √(x^2+m) := by
  let u := √(x^2 + m)
  let v := √(y^2 + n)
  have hu : 0 < u := axis_pos _ hm
  have hv : 0 < v := axis_pos _ hn
  have hu2 : u^2 = x^2 + m := sq_sqrt (by positivity)
  have hv2 : v^2 = y^2 + n := sq_sqrt (by positivity)
  have hd : |u-v| ≤ |x-y| + |m-n|/u := by
    apply (mul_le_mul_iff_left₀ (add_pos hu hv)).mp
    rw [← abs_of_pos (add_pos hu hv)] at *
    rw [← abs_mul,mul_comm (u-v),← sq_sub_sq,hu2,hv2,add_sub_add_comm]
    apply (abs_add_le ..).trans
    rw [sq_sub_sq,abs_mul,add_mul]
    apply add_le_add
    · rw [mul_comm]
      exact mul_le_mul_of_nonneg_left
        (by rw [abs_of_nonneg (add_nonneg hx hy),abs_of_pos (add_pos hu hv)]
            exact add_le_add (axis_le hx hm.le) (axis_le hy hn.le)) (abs_nonneg _)
    rw [abs_of_pos (add_pos hu hv),div_mul_eq_mul_div,le_div_iff₀ hu]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hv.le) (abs_nonneg _)
  have hi : (normalized m x - normalized n y)*u =
      (x-y) - normalized n y * (u-v) := by
    change (x/u - y/v)*u = (x-y) - y/v*(u-v)
    field_simp
    ring
  rw [le_div_iff₀ hu]
  conv_lhs => rw [← abs_of_pos hu,← abs_mul,hi]
  refine (abs_sub ..).trans (add_le_add le_rfl ?_)
  rw [abs_mul,abs_of_nonneg (norm_unit hy hn).1]
  exact (mul_le_of_le_one_left (abs_nonneg _) (norm_unit hy hn).2).trans hd

lemma shape_near (hx : 0 ≤ x) (hy : 0 ≤ y) (hm : b.w (-1) ≤ m) (hn : 0 < n)
    (he : |x-y| ≤ b.w (-27)) (hd : |m-n| ≤ b.w (-599970)) :
    |shape m x - shape n y| ≤ b.w (-24) := by
  have hp := (b.p _).trans_le hm
  obtain ⟨h1,h2⟩ := norm_unit hx hp
  obtain ⟨h3,h4⟩ := norm_unit hy hn
  rw [shape_eq,shape_eq]
  have hs : b.w (-1) ≤ √(x^2 + m) := by
    apply Real.le_sqrt_of_sq_le
    rw [b.pow]
    exact ((b.le (by decide)).trans hm).trans (le_add_of_nonneg_left (sq_nonneg _))
  have hq : |m-n|/√(x^2+m) ≤ b.w (-599969) :=
    (div_le_div₀ (b.nn _) hd (b.p _) hs).trans_eq (b.div (-599970) (-1))
  have ht := b.add_le he (b.add_le he hq (k := -26) (by decide) (by decide))
    (k := -25) (by decide) (by decide)
  exact (curve_lip h1 h2 h3 h4).trans ((norm_lip hx hy hp hn).trans
    ((div_le_div₀ (b.nn _) ht (b.p _) hs).trans_eq (b.div (-25) (-1))))

lemma shape_ct {ι : Type} [TopologicalSpace ι] {m u : ι → ℝ}
    (hm : Continuous m) (hu : Continuous u) (hp : ∀ t, 0 < m t) :
    Continuous (fun t => shape (m t) (u t)) := by
  have hv : Continuous fun t => normalized (m t) (u t) :=
    hu.div ((hu.pow 2).add hm).sqrt (fun t => (axis_pos _ (hp t)).ne')
  simp_rw [shape_eq]
  exact ((continuous_const.mul hv).sub (continuous_const.mul (hv.pow 3))).div_const _
end Twist.RL
end
