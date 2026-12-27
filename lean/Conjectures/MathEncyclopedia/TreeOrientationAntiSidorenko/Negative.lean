import Conjectures.MathEncyclopedia.TreeOrientationAntiSidorenko.Potential
import Conjectures.MathEncyclopedia.TreeOrientationAntiSidorenko.Book
import Conjectures.MathEncyclopedia.TreeOrientationAntiSidorenko.Mixed
import Conjectures.MathEncyclopedia.TreeOrientationAntiSidorenko.Kernel

section
noncomputable section
namespace Arbor.LowDual

open Fund BridgeLemmas

structure Zone (z θ g : ℝ) : Prop where
  hz : 0 < z
  hq : z ≤ q
  ht : 1/2 ≤ θ
  ht' : θ ≤ 1
  hg : 0 ≤ g
  hg' : g ≤ 0.0718*θ

structure Shape (z x X W R F j : ℝ) : Prop where
  hx : 0 ≤ x
  hx' : x ≤ z
  hX : 0 ≤ X
  hX' : X ≤ 1
  hW : 0 ≤ W
  hW' : W ≤ 2
  hF : R ≤ F
  hF' : F ≤ R+2*z
  hj : |j| ≤ 1/2
  hgap : W < X → 1-2*z ≤ X ∧ X-W ≤ 1-z/q

def m (θ : ℝ) := 0.0967*θ
def p (g : ℝ) := 0.225+0.60*g
def b (z θ : ℝ) := 1/12+5.625*m θ*z
def A (z θ g : ℝ) := (1/24+g)/z+5.0625*m θ+0.45
def H (z θ : ℝ) := z/24+1.5625*m θ*z^2
def J (z θ g : ℝ) := 2.5*m θ*z+2*g
def beta (z : ℝ) := 2*c z
def t (z : ℝ) := 20/9*K z-0.40

def cost (z θ g R X E : ℝ) :=
  (R+z*(X+E))^2/(24*z) + m θ*((1+2.25*R+1.25*z*(X+E))^2-1) +
    g*(R^2/z+2*(X+E)) + 0.45*R^2

def poly (z θ g R X E : ℝ) :=
  A z θ g*R^2 + (4.5*m θ+b z θ*X)*R + b z θ*R*E +
    (H z θ*X+J z θ g)*X + (2*H z θ*X+J z θ g)*E + H z θ*E^2

def income (z g R F X W E : ℝ) :=
  t z*F^2 + p g*W + 0.30*X + beta z*(|R-z*E+z*(W-X)|+z*|E|) +
    0.28*E^2 + 0.18*max E 0

def imagCost (z θ g B N j : ℝ) :=
  m θ + (B/2+N+j)^2/6 + m θ*z*(2.25*B+2.5*(N+j))^2 + g*B^2 -1.80*N^2 - θ*B

def imagPay (z x e : ℝ) :=
  M z 0 x e + C z + (K z - 0.28)*e^2 - 0.245*max e 0

theorem cost_eq {z : ℝ} (hz : 0 < z) (θ g R X E : ℝ) :
    cost z θ g R X E = poly z θ g R X E := by
  unfold cost poly A b H J
  field_simp
  ring

theorem beta_eq (z : ℝ) : beta z = 1/3+8/3*z := by
  unfold beta c
  ring

variable {z θ g x X W R F j : ℝ}

theorem Zone.bpos (h : Zone z θ g) : 0 < beta z := mul_pos (by norm_num) (c_pos h.hz.le)

theorem Zone.hmax (h : Zone z θ g) : g ≤ 0.0718 := by linarith only [h.hg',h.ht']

theorem Zone.mpos (h : Zone z θ g) : 0 ≤ m θ := by
  unfold m
  linarith only [h.ht]

theorem Zone.mmax (h : Zone z θ g) : m θ ≤ 0.0967 := by
  unfold m
  linarith only [h.ht']

theorem Zone.b_bounds (h : Zone z θ g) : 0 ≤ b z θ ∧ b z θ ≤ 0.306 := by
  have hz : z ≤ 49/120 := h.hq
  unfold b
  constructor
  · linarith only [mul_nonneg h.mpos h.hz.le]
  · linarith only [hz,mul_le_mul_of_nonneg_right h.mmax h.hz.le]

theorem Zone.h_bounds (h : Zone z θ g) : 0 ≤ H z θ ∧ H z θ ≤ 0.043 := by
  have hz : z ≤ 49/120 := h.hq
  unfold H
  constructor
  · linarith only [h.hz,mul_nonneg h.mpos (sq_nonneg z)]
  · linarith only [hz,pow_le_pow_left₀ h.hz.le hz 2,mul_le_mul_of_nonneg_right h.mmax (sq_nonneg z)]

theorem Zone.j_bounds (h : Zone z θ g) : 0 ≤ J z θ g ∧ J z θ g ≤ 0.243 := by
  have hz : z ≤ 49/120 := h.hq
  unfold J
  constructor
  · linarith only [h.hg,mul_nonneg h.mpos h.hz.le]
  · linarith only [hz,h.hmax,mul_le_mul_of_nonneg_right h.mmax h.hz.le]

theorem Zone.Apos (h : Zone z θ g) : 0 ≤ A z θ g := by
  unfold A
  have := h.mpos
  have := h.hg
  have := h.hz
  positivity

theorem Zone.Az (h : Zone z θ g) :
    z*A z θ g = 1/24+g+(5.0625*m θ+0.45)*z := by
  have hz := h.hz
  unfold A
  field_simp
  ring

theorem Zone.delta (h : Zone z θ g) : 0.141+0.0717/z ≤ t z-A z θ g := by
  have hz := h.hz
  have he : 1/(12*z) = 1/12/z := by field_simp
  have h₁ := K_left z
  rw [he] at h₁
  have h₂ : (1/24+g)/z ≤ (1/24+0.0718)/z := by gcongr; exact h.hmax
  have h₃ := div_nonneg (by norm_num : (0:ℝ) ≤ 1) hz.le
  unfold t A
  simp only [div_eq_mul_inv] at h₁ h₂ h₃ ⊢
  linarith only [h₁,h₂,h₃,h.mmax]

theorem Zone.margin (h : Zone z θ g) : 0.316 ≤ t z-A z θ g := by
  have hz : z ≤ 49/120 := h.hq
  have h₀ : 0.175 ≤ 0.0717/z := (le_div_iff₀ h.hz).2 (by linarith)
  linarith only [h₀,h.delta]

theorem Zone.tpos (h : Zone z θ g) : 0 ≤ t z := by linarith only [h.margin,h.Apos]

theorem cross {u x y : ℝ} (hlo : 0 ≤ u) (hhi : u ≤ 0.306) :
    u*x*y ≤ 0.1*x^2+0.237*y^2 := by
  have h₁ := le_trans (le_abs_self (u*x*y)) (le_of_eq
    (show |u*x*y| = u*|x| * |y| by rw [abs_mul,abs_mul,abs_of_nonneg hlo]))
  have h₂ := mul_le_mul_of_nonneg_right hhi (mul_nonneg (abs_nonneg x) (abs_nonneg y))
  have h₃ := sq_nonneg (|x|-1.53*|y|)
  linarith only [h₁,h₂,h₃,sq_abs x,sq_abs y,sq_nonneg y]

end Arbor.LowDual
end
end

section
noncomputable section
namespace Arbor.LowDual
open Fund

def eta (z : ℝ) := min (beta z) (0.519+0.544*z)

def cap (z : ℝ) := 0.525-1.4*0.0718-z/24-1.5625*0.0967*z^2-0.24175*z

variable {z θ g x X W R F j : ℝ}

theorem Zone.etaSpec (h : Zone z θ g) :
    0 ≤ eta z ∧ eta z ≤ beta z ∧ eta z ≤ 0.519+0.544*z := by
  exact ⟨le_min h.bpos.le (by linarith only [h.hz]), min_le_left _ _, min_le_right _ _⟩

theorem Zone.preCap (h : Zone z θ g) :
    cap z ≤ 0.30+p g-H z θ-J z θ g := by
  unfold cap p H J
  linarith only [h.hmax,mul_le_mul_of_nonneg_right h.mmax h.hz.le,
    mul_le_mul_of_nonneg_right h.mmax (sq_nonneg z)]

theorem Zone.capPos (h : Zone z θ g) : 0 ≤ cap z := by
  have hz : z ≤ 49/120 := h.hq
  unfold cap
  linarith only [hz,pow_le_pow_left₀ h.hz.le hz 2]

theorem Zone.capCut (h : Zone z θ g) :
    (p g+eta z*z)*(1-z/q) ≤ cap z*(1-2*z) := by
  have h₀ : 0 ≤ 1-z/q := sub_nonneg.mpr ((div_le_one q_pos).2 h.hq)
  have h₁ : p g+eta z*z ≤ 0.225+0.6*0.0718+(0.519+0.544*z)*z := by
    unfold p
    linarith only [h.hmax,mul_le_mul_of_nonneg_right h.etaSpec.2.2 h.hz.le]
  apply le_trans (mul_le_mul_of_nonneg_right h₁ h₀)
  have h₂ := mul_nonneg (sq_nonneg (z-0.275)) (show 0 ≤ z+0.55 by linarith only [h.hz])
  unfold cap q
  linarith only [h.hz,sq_nonneg z,pow_nonneg h.hz.le 3,sq_nonneg (z-0.274),h₂]

theorem Zone.template (h : Zone z θ g) (s : Shape z x X W R F j) :
    (H z θ*X+J z θ g)*X+eta z*z*(X-W) ≤ p g*W + 0.30*X := by
  have h₀ : 0 ≤ p g+eta z*z := by
    unfold p
    linarith only [h.hg,mul_nonneg h.etaSpec.1 h.hz.le]
  have h₁ := mul_le_mul_of_nonneg_right h.preCap s.hX
  have h₂ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right s.hX' s.hX) h.h_bounds.1
  rcases le_or_gt X W with h₃|h₃
  · linarith only [h₁,h₂,mul_nonneg h.capPos s.hX,mul_le_mul_of_nonneg_left h₃ h₀]
  · obtain ⟨h₄,h₅⟩ := s.hgap h₃
    linarith only [h₁,h₂,mul_le_mul_of_nonneg_left h₄ h.capPos,
      mul_le_mul_of_nonneg_left h₅ h₀,h.capCut]

theorem Zone.slope (h : Zone z θ g) :
    2*H z θ+J z θ g+eta z*z ≤ beta z*z + 0.18 := by
  have hh : 0.1436+0.511*z-1.82*z^2 ≤ 0.18 := by
    linarith only [sq_nonneg (z-0.1404),h.hz,sq_nonneg z]
  rw [beta_eq]
  unfold H J
  linarith only [hh,h.hmax,mul_le_mul_of_nonneg_right h.etaSpec.2.2 h.hz.le,
    h.hz,sq_nonneg z,mul_le_mul_of_nonneg_right h.mmax h.hz.le,
    mul_le_mul_of_nonneg_right h.mmax (sq_nonneg z)]

theorem Zone.nudge (h : Zone z θ g) (s : Shape z x X W R F j) (E : ℝ) :
    (2*H z θ*X+J z θ g+eta z*z)*E ≤ beta z*z*|E| + 0.18*max E 0 := by
  rcases le_total E 0 with he|he
  · have hp : 0 ≤ 2*H z θ*X+J z θ g+eta z*z := by
      linarith only [mul_nonneg h.h_bounds.1 s.hX,h.j_bounds.1,mul_nonneg h.etaSpec.1 h.hz.le]
    exact (mul_nonpos_of_nonneg_of_nonpos hp he).trans (add_nonneg
      (mul_nonneg (mul_nonneg h.bpos.le h.hz.le) (abs_nonneg E))
      (mul_nonneg (by norm_num) (le_max_right _ _)))
  · rw [abs_of_nonneg he,max_eq_left he]
    have h₀ : 2*H z θ*X+J z θ g+eta z*z ≤ beta z*z + 0.18 := by
      linarith only [h.slope,mul_le_mul_of_nonneg_left s.hX' h.h_bounds.1]
    linarith only [mul_le_mul_of_nonneg_right h₀ he]

theorem slope_tip {z : ℝ} (_hz : 0 < z) (hr : 0 ≤ 0.186-2.12*z) :
    z*(0.186-2.12*z)^2 ≤ 4*0.071*0.002 := by
  have ht := mul_nonneg (sq_nonneg (2.12*z-0.186/3))
    (show 0 ≤ 4*0.186/3-2.12*z by linarith only [hr])
  linarith only [ht]

theorem Zone.realTip (h : Zone z θ g) (s : Shape z x X W R F j) (hr : 0 ≤ R) :
    (4.5*m θ+b z θ*X-eta z)*R ≤ (t z-A z θ g-0.1)*R^2+0.002 := by
  have h₀ : 0.071/z ≤ t z-A z θ g-0.1 := by
    have hd : (0.071:ℝ)/z ≤ 0.0717/z := div_le_div_of_nonneg_right (by norm_num) h.hz.le
    linarith only [h.delta,hd]
  have h₁ : 4.5*m θ+b z θ*X ≤ 0.519+0.544*z := by
    have hb := mul_le_mul_of_nonneg_left s.hX' h.b_bounds.1
    unfold b at hb ⊢
    linarith only [hb,h.mmax,h.hz,mul_le_mul_of_nonneg_right h.mmax h.hz.le]
  by_cases hc : 4.5*m θ+b z θ*X ≤ eta z
  · have hn := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hc) hr
    linarith only [hn,mul_le_mul_of_nonneg_right h.margin (sq_nonneg R),sq_nonneg R]
  have he : eta z = beta z := min_eq_left (le_of_not_ge (fun hle =>
    hc (le_min (h₁.trans hle) h₁)))
  rw [he,beta_eq] at hc ⊢
  have ht := slope_tip h.hz (by linarith only [h₁,hc,h.hz])
  have hb : (0.186-2.12*z)*R ≤ 0.071/z*R^2+0.002 := by
    apply le_of_mul_le_mul_left _ (show 0 < 4*0.071*z by linarith only [h.hz])
    have hh : z*(0.071/z) = 0.071 := mul_div_cancel₀ _ h.hz.ne'
    have h₂ := mul_le_mul_of_nonneg_right ht h.hz.le
    linarith only [h₂,sq_nonneg (2*0.071*R-z*(0.186-2.12*z)),
      congrArg (fun y => y*R^2) hh]
  linarith only [hb,mul_le_mul_of_nonneg_right h₁ hr,mul_le_mul_of_nonneg_right h₀ (sq_nonneg R),
    hr,mul_nonneg h.hz.le hr]

theorem Zone.realPos (h : Zone z θ g) (s : Shape z x X W R F j) (hr : 0 ≤ R) (E : ℝ) :
    poly z θ g R X E ≤ income z g R F X W E+0.002 := by
  have he := (mul_le_mul_of_nonneg_left (le_abs_self (R-z*E+z*(W-X))) h.etaSpec.1).trans
    (mul_le_mul_of_nonneg_right h.etaSpec.2.1 (abs_nonneg _))
  have hc := cross (x:=R) (y:=E) h.b_bounds.1 h.b_bounds.2
  unfold poly income
  linarith only [h.realTip s hr,h.template s,h.nudge s E,he,hc,
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr s.hF 2) h.tpos,
    mul_le_mul_of_nonneg_right h.h_bounds.2 (sq_nonneg E)]

end Arbor.LowDual
end
end

section
noncomputable section
namespace Arbor.LowDual
open Fund

variable {z θ g x X W R F j : ℝ}

theorem Zone.z_le (h : Zone z θ g) : z ≤ 49/120 := h.hq

theorem Zone.z_pos (h : Zone z θ g) : 0 ≤ z := h.hz.le

theorem Zone.anchor (h : Zone z θ g) :
    2*z*(A z θ g+0.1) -4.5*m θ-beta z ≤ -0.10 := by
  rw [beta_eq]
  linarith only [h.Az,h.hmax,h.z_pos,h.mpos,
    mul_le_mul_of_nonneg_right h.z_le h.mpos]

theorem Zone.lowSlope (h : Zone z θ g) :
    2*z*(A z θ g+0.1) - 4.5*m θ ≤ p g/z := by
  apply (le_div_iff₀ h.hz).2
  have hg : 0.98*g ≤ 0.73*m θ := by
    unfold m
    linarith only [h.hg',h.ht]
  have h₁ := mul_le_mul_of_nonneg_right
    (show 20.25*z-9 ≤ -0.73 by linarith only [h.z_le]) (mul_nonneg h.z_pos h.mpos)
  have h₂ := mul_le_mul_of_nonneg_right h.z_le h.hg
  have he := congrArg (fun u => z*u) h.Az
  unfold p
  linarith only [h₁,h₂,he,h.z_le,pow_le_pow_left₀ h.z_pos h.z_le 2,
    mul_le_mul_of_nonneg_left hg h.z_pos,h.hmax]

theorem Zone.smallSlope (h : Zone z θ g) (hc : beta z*z ≤ p g) :
    4*z*(A z θ g+0.1)-4.5*m θ-beta z ≤ 0.4*z := by
  rw [beta_eq] at hc ⊢
  unfold p at hc
  have hs : z ≤ 0.27 := by linarith only [hc,h.hmax,sq_nonneg (z-0.27)]
  have hu : 0 ≤ 20.25*m θ-13/15 := by unfold m; linarith only [h.ht]
  linarith only [h.Az,mul_le_mul_of_nonneg_right hs hu,h.hmax,h.mmax]

theorem Zone.largeSlope (h : Zone z θ g) :
    4*z*A z θ g-4.5*m θ-beta z ≤ 2*g := by
  rw [beta_eq]
  have hu : 0 ≤ 20.25*m θ-13/15 := by unfold m; linarith only [h.ht]
  linarith only [h.Az,mul_le_mul_of_nonneg_right h.z_le hu,h.hmax,h.mmax]

theorem Zone.largeCost (h : Zone z θ g) :
    4*z^2*A z θ g-9*z*m θ -2*p g ≤ -0.081+0.434*g := by
  have h₁ := mul_le_mul_of_nonneg_right
    (show 20.25*z-9 ≤ 0 by linarith only [h.z_le]) (mul_nonneg h.z_pos h.mpos)
  have h₂ := mul_le_mul_of_nonneg_right h.z_le h.hg
  have he := congrArg (fun u => z*u) h.Az
  unfold p
  linarith only [h₁,h₂,he,h.z_le,pow_le_pow_left₀ h.z_pos h.z_le 2,h.hg]

theorem Zone.largeLin (h : Zone z θ g) :
    2*z*b z θ-J z θ g ≤ 0.152-2*g := by
  unfold b J
  linarith only [h.z_le,mul_le_mul_of_nonneg_left h.z_le (mul_nonneg h.mpos h.z_pos),
    mul_le_mul_of_nonneg_left h.z_le h.mpos,h.mmax]

theorem Zone.middle (h : Zone z θ g) (hr : R ≤ 0) (hl : -2*z ≤ R)
    {k : ℝ} (hk : 2*z*(A z θ g+0.1)-4.5*m θ ≤ k) :
    (A z θ g+0.1)*R^2+(4.5*m θ+k)*R ≤ t z*F^2 := by
  have hm := mul_le_mul_of_nonneg_left hl
    (mul_nonneg (show 0 ≤ A z θ g+0.1 by linarith only [h.Apos]) (neg_nonneg.mpr hr))
  linarith only [hm,mul_le_mul_of_nonpos_right hk hr,mul_nonneg h.tpos (sq_nonneg F)]

theorem Zone.tailSmall (h : Zone z θ g) (s : Shape z x X W R F j)
    (hl : R ≤ -2*z) (hc : beta z*z ≤ p g) :
    (A z θ g+0.1)*R^2+(4.5*m θ+beta z)*R ≤ t z*F^2 := by
  let y := -R-2*z
  have hy : 0 ≤ y := by unfold y; linarith only [hl]
  have hyF : y ≤ -F := by unfold y; linarith only [s.hF']
  have ht := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hy hyF 2) h.tpos
  rw [neg_sq] at ht
  have he : (A z θ g+0.1)*R^2+(4.5*m θ+beta z)*R =
      (A z θ g+0.1)*y^2 + (4*z*(A z θ g+0.1)-4.5*m θ-beta z)*y +
      2*z*(2*z*(A z θ g+0.1)-4.5*m θ-beta z) := by unfold y; ring
  rw [he]
  linarith only [ht,mul_le_mul_of_nonneg_left h.anchor h.z_pos,
    mul_le_mul_of_nonneg_right (h.smallSlope hc) hy,
    mul_le_mul_of_nonneg_right h.margin (sq_nonneg y),
    sq_nonneg (y-z),sq_nonneg y,mul_le_mul_of_nonneg_right h.z_le h.z_pos,h.z_pos]

theorem Zone.tailLarge (h : Zone z θ g) (s : Shape z x X W R F j)
    (hl : R ≤ -2*z) :
    A z θ g*R^2+(4.5*m θ+beta z)*R + 2*(beta z*z-p g) +
      0.19*(-R-2*z)^2+(0.152-2*g)^2/0.44 ≤ t z*F^2 := by
  let y := -R-2*z
  have hy : 0 ≤ y := by unfold y; linarith only [hl]
  have hyF : y ≤ -F := by unfold y; linarith only [s.hF']
  have ht := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hy hyF 2) h.tpos
  rw [neg_sq] at ht
  have he : A z θ g*R^2+(4.5*m θ+beta z)*R + 2*(beta z*z-p g) =
      A z θ g*y^2 + (4*z*A z θ g-4.5*m θ-beta z)*y +
      (4*z^2*A z θ g-9*z*m θ-2*p g) := by unfold y; ring
  rw [he]
  change _+0.19*y^2+(0.152-2*g)^2/0.44 ≤ _
  rw [show (0.44:ℝ) = 11/25 by norm_num]
  linarith only [ht,h.largeCost,mul_le_mul_of_nonneg_right h.largeSlope hy,
    mul_le_mul_of_nonneg_right h.margin (sq_nonneg y),
    sq_nonneg (0.126*y-g),mul_le_mul_of_nonneg_right h.hmax h.hg,h.hmax,h.hg]

end Arbor.LowDual
end
end

section
noncomputable section
namespace Arbor.LowDual

variable {z θ g x X W R F j k : ℝ}

theorem Zone.down (h : Zone z θ g) (s : Shape z x X W R F j) (hr : R ≤ 0) :
    b z θ*X*R+(H z θ*X+J z θ g)*X ≤ 0.30*X := by
  have h₁ : H z θ*X+J z θ g ≤ 0.30 := by
    linarith only [h.h_bounds.2,h.j_bounds.2,mul_le_mul_of_nonneg_left s.hX' h.h_bounds.1]
  exact (add_le_add (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg h.b_bounds.1 s.hX) hr)
    (mul_le_mul_of_nonneg_right h₁ s.hX)).trans (le_of_eq (zero_add _))

theorem Zone.negativeE (h : Zone z θ g) (s : Shape z x X W R F j)
    (hk : 0 ≤ k) (hk' : k ≤ beta z) (E : ℝ) :
    (2*H z θ*X+J z θ g-k*z)*E ≤ beta z*z*|E|+0.18*max E 0 := by
  rcases le_total E 0 with he|he
  · rw [abs_of_nonpos he,max_eq_right he]
    have hb : -beta z*z ≤ 2*H z θ*X+J z θ g-k*z := by
      linarith only [h.j_bounds.1,mul_nonneg h.h_bounds.1 s.hX,
        mul_le_mul_of_nonneg_right hk' h.z_pos]
    linarith only [mul_le_mul_of_nonpos_right hb he]
  · have h₁ := h.nudge s E
    linarith only [h₁,mul_nonneg (mul_nonneg hk h.z_pos) he,
      mul_nonneg (mul_nonneg h.etaSpec.1 h.z_pos) he]

theorem Zone.subsidy (h : Zone z θ g) (hk : 0 ≤ k) (hk' : k ≤ beta z)
    (s : Shape z x X W R F j) (E : ℝ) :
    -k*R+k*z*E-k*z*W ≤ beta z*|R-z*E+z*(W-X)| := by
  have hu := (mul_le_mul_of_nonneg_left (neg_le_abs (R-z*E+z*(W-X))) hk).trans
    (mul_le_mul_of_nonneg_right hk' (abs_nonneg _))
  linarith only [hu,mul_nonneg (mul_nonneg hk h.z_pos) s.hX]

theorem Zone.crude (h : Zone z θ g) (s : Shape z x X W R F j) (hr : R ≤ 0)
    (hk : 0 ≤ k) (hk' : k ≤ beta z) (hk'' : k*z ≤ p g)
    (ha : (A z θ g+0.1)*R^2+(4.5*m θ+k)*R ≤ t z*F^2) (E : ℝ) :
    poly z θ g R X E ≤ income z g R F X W E := by
  have hc := cross (x:=R) (y:=E) h.b_bounds.1 h.b_bounds.2
  unfold poly income
  linarith only [ha,h.down s hr,h.negativeE s hk hk' E,h.subsidy hk hk' s E,hc,
    mul_le_mul_of_nonneg_right h.h_bounds.2 (sq_nonneg E),mul_le_mul_of_nonneg_right hk'' s.hW]

theorem Zone.fineE (h : Zone z θ g) (s : Shape z x X W R F j)
    (hl : R ≤ -2*z) (E : ℝ) :
    b z θ*R*E+(2*H z θ*X+J z θ g-beta z*z)*E ≤ beta z*z*|E|+0.18*max E 0+
      0.237*E^2+0.19*(-R-2*z)^2+(0.152-2*g)^2/0.44 := by
  rw [show (0.44:ℝ) = 11/25 by norm_num]
  rcases le_total E 0 with he|he
  · rw [abs_of_nonpos he,max_eq_right he]
    let y := -R-2*z
    have hy : 0 ≤ y := by unfold y; linarith only [hl]
    have h₁ : b z θ*y*(-E) ≤ 0.126*E^2+0.19*y^2 := by
      have hu := mul_nonneg hy (neg_nonneg.mpr he)
      linarith only [mul_le_mul_of_nonneg_right h.b_bounds.2 hu,
        sq_nonneg (y+0.806*E),sq_nonneg E,hu]
    have h₂ : (2*z*b z θ-J z θ g)*(-E) ≤ 0.11*E^2+(0.152-2*g)^2/(11/25) := by
      linarith only [mul_le_mul_of_nonneg_right h.largeLin (neg_nonneg.mpr he),
        sq_nonneg (0.22*E+(0.152-2*g))]
    unfold y at h₁
    linarith only [h₁,h₂,sq_nonneg E,mul_nonpos_of_nonneg_of_nonpos (mul_nonneg h.h_bounds.1 s.hX) he]
  · have h₁ := h.negativeE s h.bpos.le le_rfl E
    have h₂ := mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos h.b_bounds.1 (show R ≤ 0 by linarith only [hl,h.hz])) he
    linarith only [h₁,h₂,sq_nonneg E,sq_nonneg (-R-2*z),sq_nonneg (0.152-2*g)]

theorem Zone.realNeg (h : Zone z θ g) (s : Shape z x X W R F j) (hr : R ≤ 0) (E : ℝ) :
    poly z θ g R X E ≤ income z g R F X W E := by
  rcases le_total (beta z*z) (p g) with hc|hc
  · apply h.crude s hr h.bpos.le le_rfl hc _ E
    rcases le_total R (-2*z) with hl|hl
    · exact h.tailSmall s hl hc
    · exact h.middle hr hl (by linarith only [h.anchor])
  rcases le_total (-2*z) R with hl|hl
  · have hp : 0 ≤ p g := by unfold p; linarith only [h.hg]
    exact h.crude s hr (div_nonneg hp h.z_pos) ((div_le_iff₀ h.hz).2 hc)
      (div_mul_cancel₀ _ h.hz.ne').le (h.middle hr hl h.lowSlope) E
  · have hW := mul_le_mul_of_nonneg_left s.hW' (sub_nonneg.mpr hc)
    unfold poly income
    linarith only [hW,h.tailLarge s hl,h.down s hr,h.fineE s hl E,
      h.subsidy h.bpos.le le_rfl s E,mul_le_mul_of_nonneg_right h.h_bounds.2 (sq_nonneg E)]

theorem Zone.realV (h : Zone z θ g) (s : Shape z x X W R F j) (E : ℝ) :
    cost z θ g R X E ≤ income z g R F X W E+0.002 := by
  rw [cost_eq h.hz]
  rcases le_total 0 R with hr|hr
  · exact h.realPos s hr E
  · exact (h.realNeg s hr E).trans (by linarith)

end Arbor.LowDual
end
end

section
noncomputable section
namespace Arbor.LowDual
open Fund

def uA (z : ℝ) := 0.96+1/(24*z)

def uReal (z R X E : ℝ) := (R+z*(X+E))^2/(24*z)+0.5*(1+R)^2+0.45*R^2

def uImag (z θ w B N j : ℝ) :=
  (B/2+N+j)^2/6 + 0.5*z*B^2-0.43515*θ*w*B-1.66*N^2

variable {z θ g x X W R F j w : ℝ}

theorem Zone.u_margin (h : Zone z θ g) : 0.47 ≤ t z-uA z := by
  have h₁ := K_left z
  have hz := h.hz
  have h₂ : 120/49 ≤ 1/z := (le_div_iff₀ hz).2 (by linarith only [h.z_le])
  rw [show 1/(12*z) = 1/12*(1/z) by field_simp] at h₁
  unfold t uA
  rw [show 1/(24*z) = 1/24*(1/z) by field_simp]
  linarith only [h₁,h₂]

theorem Zone.u_factor (h : Zone z θ g) : 2*z*uA z ≤ 0.87 := by
  have hz := h.hz
  have he : z*uA z = 0.96*z+1/24 := by unfold uA; field_simp
  linarith only [he,h.z_le]

theorem Zone.u_parabola (h : Zone z θ g) (s : Shape z x X W R F j) (E : ℝ) :
    uReal z R X E ≤ 0.5+(1+X/12)*R+uA z*R^2+0.035*X+0.22*E^2 := by
  have hz := h.hz
  have he : uReal z R X E = 0.5+(1+X/12)*R+(uA z-0.01)*R^2+
      R*E/12+z*(X+E)^2/24 := by unfold uReal uA; field_simp; ring
  rw [he]
  have h₁ := mul_le_mul_of_nonneg_right h.z_le (sq_nonneg (X+E))
  have h₂ := mul_nonneg s.hX (sub_nonneg.mpr s.hX')
  linarith only [h₁,h₂,sq_nonneg (X-E),sq_nonneg (0.1*R-5/12*E),s.hX,sq_nonneg E]

theorem Zone.u_poly (h : Zone z θ g) (s : Shape z x X W R F j) (E : ℝ) :
    (1+X/12)*R+uA z*R^2 ≤ 0.41+t z*F^2+0.25*X+
      beta z*(|R-z*E+z*(W-X)|+z*|E|) := by
  rcases le_total 0 R with hr|hr
  · have h₁ : R/3-z*X/3 ≤ beta z*(|R-z*E+z*(W-X)|+z*|E|) := by
      have ha := add_nonneg (abs_nonneg (R-z*E+z*(W-X))) (mul_nonneg h.z_pos (abs_nonneg E))
      have hb : 1/3 ≤ beta z := by rw [beta_eq]; linarith only [h.hz]
      linarith only [mul_le_mul_of_nonneg_right hb ha,le_abs_self (R-z*E+z*(W-X)),
        mul_nonneg h.z_pos s.hW,mul_le_mul_of_nonneg_left (le_abs_self E) h.z_pos]
    have ht := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr s.hF 2) h.tpos
    linarith only [h₁,ht,mul_le_mul_of_nonneg_right h.u_margin (sq_nonneg R),
      sq_nonneg (0.47*R-0.375),mul_le_mul_of_nonneg_right s.hX' hr,s.hX,
      mul_le_mul_of_nonneg_right h.z_le s.hX]
  · have hy : R^2 ≤ -2*z*R+2*z*|F|+F^2 := by
      have h₁ : -R ≤ 2*z+|F| := by linarith only [s.hF',neg_le_abs F]
      have h₂ := mul_le_mul_of_nonneg_left h₁ (neg_nonneg.mpr hr)
      have h₃ := mul_le_mul_of_nonneg_right h₁ (abs_nonneg F)
      linarith only [h₂,h₃,sq_abs F]
    have ha : 0 ≤ uA z := by unfold uA; have := h.hz; positivity
    have hcost := mul_nonneg h.bpos.le
      (add_nonneg (abs_nonneg (R-z*E+z*(W-X))) (mul_nonneg h.z_pos (abs_nonneg E)))
    linarith only [mul_le_mul_of_nonneg_left hy ha,
      mul_le_mul_of_nonneg_right h.u_factor (abs_nonneg F),
      mul_le_mul_of_nonneg_right h.u_factor (neg_nonneg.mpr hr),
      mul_le_mul_of_nonneg_right h.u_margin (sq_nonneg F),
      sq_nonneg (0.47*|F|-0.435),sq_abs F,mul_nonpos_of_nonneg_of_nonpos s.hX hr,hr,hcost,s.hX]

theorem Zone.realU (h : Zone z θ g) (s : Shape z x X W R F j) (E : ℝ) :
    uReal z R X E ≤ income z g R F X W E+0.91 := by
  have hp : 0 ≤ p g := by unfold p; linarith only [h.hg]
  unfold income
  linarith only [h.u_parabola s E,h.u_poly s E,mul_nonneg hp s.hW,s.hX,
    sq_nonneg E,le_max_right E 0]

theorem Zone.imagU (h : Zone z θ g) (s : Shape z x X W R F j) (hw : 0 ≤ w) (hw' : w ≤ 1)
    (e N : ℝ) : uImag z θ w (x+e) N j+0.30*θ*x ≤ imagPay z x e+0.32 := by
  have hj := pow_le_pow_left₀ (abs_nonneg j) s.hj 2
  rw [sq_abs] at hj
  have hB : ( (x+e)/2+N+j)^2/6 + 0.5*z*(x+e)^2-1.66*N^2 ≤ 0.33*(x+e)^2+0.125 := by
    linarith only [hj,mul_le_mul_of_nonneg_right h.z_le (sq_nonneg (x+e)),
      sq_nonneg ((x+e)/2-N),sq_nonneg ((x+e)/2-j),sq_nonneg (N-j),
      sq_nonneg N,sq_nonneg (x+e)]
  have hx := s.hx'.trans h.z_le
  have hE : 0.33*(x+e)^2 ≤ 0.056 + 0.27*|e| + 0.33*e^2 := by
    linarith only [pow_le_pow_left₀ s.hx hx 2,mul_le_mul_of_nonneg_left (le_abs_self e) s.hx,
      mul_le_mul_of_nonneg_right hx (abs_nonneg e),abs_nonneg e]
  have hM : -0.43515*θ*w*(x+e) ≤ 1.5*max 0 (x/2-(x+e)) := by
    have hm : -(x+e) ≤ max 0 (x/2-(x+e)) :=
      (show -(x+e) ≤ x/2-(x+e) by linarith only [s.hx]).trans (le_max_right _ _)
    have h₀ := mul_nonneg (show 0 ≤ θ by linarith only [h.ht]) hw
    have h₁ : θ*w ≤ 1 := (mul_le_mul_of_nonneg_right h.ht' hw).trans (by linarith only [hw'])
    have hp := le_max_left (0:ℝ) (x/2-(x+e))
    linarith only [mul_le_mul_of_nonneg_left hm h₀,mul_le_mul_of_nonneg_right h₁ hp,hp]
  have hd : max e 0 ≤ |e| := max_le (le_abs_self _) (abs_nonneg _)
  have hρ : BridgeLemmas.rho0 z ≤ 13/50 := min_le_left _ _
  unfold uImag imagPay
  rw [M_low]
  unfold templ
  linarith only [hB,hE,hM,hd,C_lower h.hz.le,mul_le_mul_of_nonneg_right (K_lower h.hz) (sq_nonneg e),
    mul_le_mul_of_nonneg_right h.ht' s.hx,mul_le_mul_of_nonneg_right hρ s.hx,hx,sq_nonneg (z*x),
    sq_nonneg (|e|-0.03),sq_abs e,sq_nonneg e,abs_nonneg e]

end Arbor.LowDual
end
end

section
noncomputable section
namespace Arbor.LowDual
open Fund BridgeLemmas

def osc (z θ B N j : ℝ) :=
  m θ+(B/2+N+j)^2/6+m θ*z*(2.25*B+2.5*(N+j))^2+0.0718*θ*B^2-1.80*N^2

def L (z : ℝ) := 0.092+0.747*z
def T₁ (z : ℝ) := 0.143+0.216*z

variable {z θ g x X W R F j : ℝ}

theorem half_osc (hu : z ≤ q) (hj : |j| ≤ 1/2) (B N : ℝ) :
    osc z 0.5 B N j ≤ 0.204*B^2+2*j*0.233*B+0.136 := by
  have hj2 := pow_le_pow_left₀ (abs_nonneg j) hj 2
  rw [sq_abs] at hj2
  have hz := mul_le_mul_of_nonneg_right hu (sq_nonneg (2.25*B+2.5*(N+j)))
  unfold q at hz
  unfold osc m
  linarith only [hj2,hz,sq_nonneg (N-746447/5798170*B-111383/579817*j),
    sq_nonneg (B+22107030/25391111*j),sq_nonneg j]

theorem one_osc (hz : 0 ≤ z) (hu : z ≤ q) (hj : |j| ≤ 1/2) (B N : ℝ) :
    osc z 1 B N j ≤ 0.381*B^2+2*j*L z*B+T₁ z := by
  have hj2 := pow_le_pow_left₀ (abs_nonneg j) hj 2
  rw [sq_abs] at hj2
  have h₀ : osc 0 1 B N j ≤ 0.381*B^2+2*j*L 0*B+T₁ 0 := by
    unfold osc m L T₁
    linarith only [hj2,sq_nonneg (N-5/98*B-5/49*j),sq_nonneg (B+5/8063*j),sq_nonneg j]
  have h₁ : osc q 1 B N j ≤ 0.381*B^2+2*j*L q*B+T₁ q := by
    unfold osc m L T₁ q
    linarith only [hj2,sq_nonneg (N-586447/2662170*B-26461/88739*j),
      sq_nonneg (B+16121331/11211488*j),sq_nonneg j]
  have h₂ := mul_le_mul_of_nonneg_left h₀ (sub_nonneg.mpr hu)
  have h₃ := mul_le_mul_of_nonneg_left h₁ hz
  unfold osc m L T₁ at h₂ h₃ ⊢
  unfold q at h₂ h₃
  linarith only [h₂,h₃]

theorem C_linear {z : ℝ} (hz : 0 ≤ z) : 0.4525-(1-z)/3 ≤ C z := by
  by_cases h : z < 1/5
  · linarith only [C_lower hz,h]
  have hm : muStar z = 447/1000 := by
    unfold muStar
    rw [ite_eq_right (by linarith : ¬ z < 1/10),ite_eq_right h]
  have hr : rho0 z ≤ (1-z)/3 := (min_le_right _ _).trans (min_le_right _ _)
  unfold C SLeaf
  linarith only [hm,hr,T_lower z]

theorem T_room (hz : 0 ≤ z) : T₁ z + 0.007 ≤ C z := by
  unfold T₁
  linarith only [C_linear hz,C_lower hz]

theorem half_edges (hz : 0 ≤ z) (hu : z ≤ q) (hx : 0 ≤ x) (hx' : x ≤ z) {l : ℝ}
    (hl : l ≤ 0.233) :
    (0.204*x+l-0.70*0.5+rho0 z)*x + 0.136 + 0.002 ≤ C z ∧
    (l/2-0.20*0.5-0.25+rho0 z)*x + 0.136 + 0.002 ≤ C z := by
  have hq : z ≤ 49/120 := hu
  have hr : rho0 z ≤ (1-z)/3 := (min_le_right _ _).trans (min_le_right _ _)
  have hu' : rho0 z ≤ 13/50 := min_le_left _ _
  constructor
  · have hh : 0.204*x+l-0.70*0.5+rho0 z ≤ 0.217-0.129*z := by
      linarith only [hr,hl,hx',hz]
    have hp : 0 ≤ 0.217-0.129*z := by linarith only [hq]
    linarith only [C_lower hz,mul_le_mul_of_nonneg_right hh hx,
      mul_le_mul_of_nonneg_left hx' hp,hq,sq_nonneg (z-49/120)]
  · linarith only [C_lower hz,mul_le_mul_of_nonneg_right hl hx,
      mul_le_mul_of_nonneg_right hu' hx,hx',hq]

theorem one_edges (hz : 0 ≤ z) (hu : z ≤ q) (hx : 0 ≤ x) (hx' : x ≤ z) {l : ℝ}
    (hl : l ≤ L z) :
    (0.381*x+l-0.70*1+rho0 z)*x + T₁ z + 0.002 ≤ C z ∧
    (l/2-0.20*1-0.25+rho0 z)*x + T₁ z + 0.002 ≤ C z := by
  have hq : z ≤ 49/120 := hu
  have hr : rho0 z ≤ (1-z)/3 := (min_le_right _ _).trans (min_le_right _ _)
  have hu' : rho0 z ≤ 13/50 := min_le_left _ _
  unfold L at hl
  constructor
  · rcases le_total (0.381*x+l-0.70*1+rho0 z) 0 with hl'|hl'
    · linarith only [T_room hz,mul_nonpos_of_nonpos_of_nonneg hl' hx]
    · have he := mul_le_mul_of_nonneg_left (hx'.trans hq) hl'
      unfold T₁
      linarith only [C_linear hz,he,hr,hl,hx',hq]
  · have hl' : l ≤ 0.398 := by linarith only [hl,hq]
    linarith only [T_room hz,mul_le_mul_of_nonneg_right hl' hx,
      mul_le_mul_of_nonneg_right hu' hx,hx',hq]

end Arbor.LowDual
end
end

section
noncomputable section
namespace Arbor.LowDual
open Fund BridgeLemmas

variable {z θ g x X W R F j : ℝ}

theorem priceCut {P l u : ℝ} (hz : 0 < z) (hq : z ≤ q)
    (ht : 1/2 ≤ θ) (ht' : θ ≤ 1) (hx : 0 ≤ x) (hx' : x ≤ z)
    (hp : 0 ≤ P) (hp' : P ≤ 0.381) (hl : |l| ≤ 0.398)
    (h₁ : (P*x+l-0.70*θ+rho0 z)*x+u+0.002 ≤ C z)
    (h₂ : (l/2-0.20*θ-0.25+rho0 z)*x+u+0.002 ≤ C z)
    (e : ℝ) :
    P*(x+e)^2+l*(x+e)+u-θ*(x+e)+0.30*θ*x+0.002 ≤ imagPay z x e := by
  have hlb : -0.398 ≤ l := (abs_le.mp hl).1
  have hub : l ≤ 0.398 := (abs_le.mp hl).2
  have hup : 2*P*x+l-θ ≤ 0.255 := by
    have hxq : x ≤ 49/120 := hx'.trans hq
    linarith only [mul_le_mul_of_nonneg_right hp' hx,hxq,hub,ht]
  have hlo : θ-2*P*x-l-0.5 ≤ 1.5 := by
    linarith only [mul_nonneg hp hx,hlb,ht']
  have hcost := mul_le_mul_of_nonneg_right
    (show P ≤ K z - 0.28 by linarith only [K_lower hz,hp']) (sq_nonneg e)
  have hk := sq_nonneg (z*x)
  have h₀ := le_max_left (0:ℝ) (x/2-(x+e))
  unfold imagPay
  rw [M_low]
  unfold templ
  rcases le_total 0 e with he|he
  · rw [abs_of_nonneg he,max_eq_left he]
    linarith only [hcost,hk,h₀,h₁,mul_le_mul_of_nonneg_right hup he]
  · rw [abs_of_nonpos he,max_eq_right he]
    rcases le_total (θ-2*P*x-l-0.5) 0 with hr|hr
    · linarith only [hcost,hk,h₀,h₁,mul_nonneg_of_nonpos_of_nonpos hr he]
    · have h₃ := mul_le_mul_of_nonneg_left (le_max_right (0:ℝ) (x/2-(x+e))) hr
      have h₄ := mul_le_mul_of_nonneg_right hlo h₀
      linarith only [hcost,hk,h₂,h₃,h₄]

theorem halfPay (hz : 0 < z) (hq : z ≤ q) (hx : 0 ≤ x) (hx' : x ≤ z)
    (hj : |j| ≤ 1/2) (e N : ℝ) :
    osc z 0.5 (x+e) N j-0.5*(x+e)+0.30*0.5*x+0.002 ≤ imagPay z x e := by
  have id : |2*j*0.233| ≤ 0.233 := by
    rw [abs_mul,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2),
      abs_of_nonneg (by norm_num : (0:ℝ) ≤ 0.233)]
    linarith only [hj]
  have hk := half_edges hz.le hq hx hx' (le_trans (le_abs_self _) id)
  have hc := priceCut hz hq (by norm_num : (1:ℝ)/2 ≤ 0.5)
    (by norm_num) hx hx' (by norm_num : (0:ℝ) ≤ 0.204)
    (by norm_num) (id.trans (by norm_num)) hk.1 hk.2 e
  linarith only [hc,half_osc hq hj (x+e) N]

theorem onePay (hz : 0 < z) (hq : z ≤ q) (hx : 0 ≤ x) (hx' : x ≤ z)
    (hj : |j| ≤ 1/2) (e N : ℝ) :
    osc z 1 (x+e) N j-1*(x+e)+0.30*1*x+0.002 ≤ imagPay z x e := by
  have hzq : z ≤ 49/120 := hq
  have hL : 0 ≤ L z := by unfold L; positivity
  have hL' : L z ≤ 0.398 := by unfold L; linarith only [hzq]
  have id : |2*j*L z| ≤ L z := by
    rw [abs_mul,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2),abs_of_nonneg hL]
    linarith only [mul_le_mul_of_nonneg_right hj hL]
  have hk := one_edges hz.le hq hx hx' (le_trans (le_abs_self _) id)
  have hc := priceCut hz hq (by norm_num : (1:ℝ)/2 ≤ 1)
    (by norm_num) hx hx' (by norm_num : (0:ℝ) ≤ 0.381)
    (by norm_num) (id.trans hL') hk.1 hk.2 e
  linarith only [hc,one_osc hz.le hq hj (x+e) N]

theorem Zone.imagV (h : Zone z θ g) (s : Shape z x X W R F j) (e N : ℝ) :
    imagCost z θ g (x+e) N j+0.30*θ*x+0.002 ≤ imagPay z x e := by
  have h₀ := halfPay h.hz h.hq s.hx s.hx' s.hj e N
  have h₁ := onePay h.hz h.hq s.hx s.hx' s.hj e N
  have h₂ := mul_le_mul_of_nonneg_left h₀ (sub_nonneg.mpr h.ht')
  have h₃ := mul_le_mul_of_nonneg_left h₁ (sub_nonneg.mpr h.ht)
  unfold osc m at h₂ h₃
  unfold imagCost m
  linarith only [h₂,h₃,mul_le_mul_of_nonneg_right h.hg' (sq_nonneg (x+e))]

end Arbor.LowDual
end
end

section
noncomputable section
namespace Arbor.LowDual
open Fund LowKernel LowMixed LowRow GlobalTree

def jzero (r : Base) := side (r.t r.j) (r.c r.j) 0/2

def nj (r : Base) (z : ℝ) := side (r.t r.j) (r.c r.j) z/2-jzero r

def ship (r : Base) (θ z : ℝ) := rates r.v θ (9/20) z + outNeg r.v z

def money (r : Base) (g z : ℝ) :=
  r.p.charge r.χ r.ω z + r.posA 0 0 z + r.posV g z + negFee (r.c r.j).entry z

def net (r : Base) (θ g z : ℝ) := money r g z - ship r θ z

variable (r : Base) {z : ℝ}

theorem jzero_bound : |jzero r| ≤ 1/2 := by
  unfold jzero side Entry.second
  rcases (r.tree r.j).cond_at.1.2.1 with h|h <;> cases h₁ : r.t r.j <;>
    norm_num [bandSign,h]

theorem nj_eq (z : ℝ) : 1.8*nj r z^2 = 9/20*(r.c r.j).entry.J z := by
  unfold nj jzero side Entry.second Entry.J
  cases h : r.t r.j <;> simp only [bandSign, Bool.false_eq_true, ↓reduceIte] <;> ring

theorem line_eq (v : Entry) (z : ℝ) :
    v.x z = (1-z/q)*v.b 0+z/q*v.b q := by
  unfold Entry.x Jet.line Jet.slope
  change v.b 0 + z*((v.b q-v.b 0)/q) = _
  ring

theorem gap (hz : 0 < z) (hu : z ≤ q) (hw : r.posX z < (r.c r.j).entry.x z) :
    1-2*z ≤ (r.c r.j).entry.x z ∧ (r.c r.j).entry.x z-r.posX z ≤ 1-z/q := by
  have h₀ : 0 ≤ 1-z/q := sub_nonneg.mpr ((div_le_one q_pos).mpr hu)
  have h₁ := mul_nonneg (div_nonneg hz.le q_pos.le) r.D_bound.1
  have he : r.posX z - (r.c r.j).entry.x z =
      (1-z/q)*((r.c r.i).entry.b 0+(r.c r.l).entry.b 0-(r.c r.j).entry.b 0)+z/q*r.D := by
    unfold Base.posX Base.D
    rw [line_eq,line_eq,line_eq]
    ring
  have h₂ (k : Fin 3) : 0 ≤ (r.c k).entry.b 0 := by
    rcases (r.tree k).cond_at.2.2.1 with h|h <;> norm_num [h]
  have h₃ : (r.c r.j).entry.b 0 = 1 := by
    rcases (r.tree r.j).cond_at.2.2.1 with h|h
    · rw [h] at he
      linarith only [hw,he,h₁,mul_nonneg h₀ (add_nonneg (h₂ r.i) (h₂ r.l))]
    · exact h
  have hs := (r.tree r.j).cond_at.2.slope_lower
  rw [h₃] at hs he
  constructor
  · unfold Entry.x Jet.line
    rw [h₃]
    linarith only [mul_le_mul_of_nonneg_left hs hz.le]
  · linarith only [he,h₁,mul_nonneg h₀ (add_nonneg (h₂ r.i) (h₂ r.l))]

theorem geometry (hz : 0 < z) (hu : z ≤ q) :
    Shape z (r.v.x z) ((r.c r.j).entry.x z) (r.posX z) (remA r.v z) (r.v.F z) (jzero r) := by
  obtain ⟨h₁,h₂⟩ := r.x_bound hz hu
  obtain ⟨h₃,h₄⟩ := r.xk r.j hz hu
  obtain ⟨h₅,h₆⟩ := r.xk r.i hz hu
  obtain ⟨h₇,h₈⟩ := r.xk r.l hz hu
  refine ⟨h₁,h₂,h₃,h₄,add_nonneg h₅ h₇,?_,?_,?_,jzero_bound r,gap r hz hu⟩
  · unfold Base.posX
    linarith only [h₆,h₈]
  · rw [r.F_eq]
    exact le_add_of_nonneg_right (mul_nonneg hz.le r.D_bound.1)
  · rw [r.F_eq]
    linarith only [mul_le_mul_of_nonneg_left r.D_bound.2 hz.le]

theorem abs_gain (hz : 0 < z) :
    beta z*(|remA r.v z-z*(r.c r.j).entry.e z+z*(r.posX z-(r.c r.j).entry.x z)|+
      z*|(r.c r.j).entry.e z|) ≤
    2*Fund.c z*z*(|(r.c r.i).entry.e z| + |(r.c r.l).entry.e z| + |(r.c r.j).entry.e z|) := by
  have he : remA r.v z-z*(r.c r.j).entry.e z+z*(r.posX z-(r.c r.j).entry.x z) =
      -(z*((r.c r.i).entry.e z+(r.c r.l).entry.e z)) := by
    rw [r.rem_eq]
    unfold Entry.e Base.posX
    ring
  rw [he,abs_neg,abs_mul,abs_of_pos hz]
  have hb := mul_le_mul_of_nonneg_left (abs_add_le ((r.c r.i).entry.e z) ((r.c r.l).entry.e z))
    (mul_nonneg (c_pos hz.le).le hz.le)
  unfold beta
  linarith only [hb]

theorem net_bound (hz : 0 < z) (hu : z ≤ q) (θ g : ℝ) :
    income z g (remA r.v z) (r.v.F z) ((r.c r.j).entry.x z) (r.posX z) ((r.c r.j).entry.e z) +
      imagPay z (r.v.x z) (r.v.e z) - 0.45*(remA r.v z)^2 - 0.30*θ*r.v.x z +
      1.8*nj r z^2 ≤ net r θ g z := by
  have hc := r.charge_one hz hu
  unfold Base.minCharge Entry.M at hc
  rw [r.low] at hc
  rw [nj_eq]
  unfold income imagPay t net money ship rates outNeg Base.posA negFee
  rw [r.J_eq,max_comm ((r.c r.j).entry.e z) 0,max_comm (r.v.e z) 0]
  have hV : r.posV g z = p g*r.posX z := by unfold p Base.posV Base.posX; ring
  rw [hV]
  linarith only [hc,abs_gain r hz,sq_nonneg ((r.c r.i).entry.e z),
    sq_nonneg ((r.c r.l).entry.e z),le_max_left (0:ℝ) ((r.c r.j).entry.e z)]

end Arbor.LowDual
end
end

section
noncomputable section
namespace Arbor.LowDual
open Fund LowKernel LowMixed LowRow GlobalTree

def pYr (r : Base) := yr (remA r.v) (r.c r.j).entry.b
def pYi (r : Base) := yi r.v.b (side (r.t r.j) (r.c r.j))
def pQr (r : Base) := qr (remA r.v) (r.c r.j).entry.b (r.c r.i).entry.b
  (r.c r.l).entry.b mixed.k mixed.d
def pQi (r : Base) := qi r.v.b (side (r.t r.j) (r.c r.j)) (side (r.t r.i) (r.c r.i))
  (side (r.t r.l) (r.c r.l)) mixed.k mixed.d

def pY (r : Base) (z : ℝ) := (pYr r z)^2/z+(pYi r z)^2
def pQ (r : Base) (z : ℝ) := (pQr r z)^2 + z*(pQi r z)^2
def pB (r : Base) (z : ℝ) := (1+remA r.v z)^2+z*(r.v.b z)^2

variable (r : Base) {z θ g w : ℝ}

theorem pY_eq (hz : 0 < z) : pY r z / 6 =
    (remA r.v z+z*((r.c r.j).entry.x z+(r.c r.j).entry.e z))^2/(24*z)+
    ((r.v.x z+r.v.e z)/2+nj r z+jzero r)^2/6 := by
  unfold pY pYr pYi yr yi nj Entry.e
  field_simp
  ring

theorem pQr_eq (z : ℝ) : pQr r z =
    1+2.25*remA r.v z+1.25*z*((r.c r.j).entry.x z+(r.c r.j).entry.e z) := by
  unfold pQr qr yr Entry.e
  simp only [mixed]
  ring

theorem pQi_eq (z : ℝ) : pQi r z =
    2.25*(r.v.x z+r.v.e z)+2.5*(nj r z+jzero r) := by
  unfold pQi qi yi nj Entry.e
  simp only [mixed]
  ring

theorem b_eq (z : ℝ) : r.v.b z = r.v.x z+r.v.e z := by unfold Entry.e; ring

theorem pointV (h : Zone z θ g) :
    pY r z/6+m θ*pQ r z-θ*r.v.b z+g*clipTerm r z ≤ net r θ g z := by
  have s := geometry r h.hz h.hq
  have hv := h.realV s ((r.c r.j).entry.e z)
  have hi := h.imagV s (r.v.e z) (nj r z)
  have hp := net_bound r h.hz h.hq θ g
  rw [pY_eq r h.hz,pQ,pQr_eq,pQi_eq,clipTerm,b_eq r]
  have he : (r.c r.j).entry.b z = (r.c r.j).entry.x z+(r.c r.j).entry.e z := by
    unfold Entry.e; ring
  rw [he]
  unfold cost at hv
  unfold imagCost at hi
  linarith only [hp,hv,hi]

theorem cross_U (h : Zone z θ g) (hw : 0 ≤ w) (hw' : w ≤ 1) :
    -(2*m θ)*w*pQi r z ≤ -0.43515*θ*w*(r.v.x z+r.v.e z) + 0.14*(nj r z)^2+0.67 := by
  have ht : 0 ≤ θ*w := mul_nonneg (by linarith only [h.ht]) hw
  have h₁ : θ*w ≤ 1 := (mul_le_mul_of_nonneg_right h.ht' hw).trans (by linarith only [hw'])
  have h₂ := mul_le_mul_of_nonneg_left (neg_le_abs (nj r z)) ht
  have h₃ := mul_le_mul_of_nonneg_right h₁ (abs_nonneg (nj r z))
  have h₄ := mul_le_mul_of_nonneg_left (abs_le.mp (jzero_bound r)).1 ht
  rw [pQi_eq,m]
  linarith only [h₁,h₂,h₃,h₄,sq_nonneg (0.28*|nj r z|-0.4835),sq_abs (nj r z)]

theorem pointU (h : Zone z θ g) (hw : 0 ≤ w) (hw' : w ≤ 1) :
    pY r z/6 + 0.5*pB r z - 2*m θ*w*pQi r z ≤ net r θ g z + 1.9 := by
  have s := geometry r h.hz h.hq
  have hv := h.realU s ((r.c r.j).entry.e z)
  have hi := h.imagU s hw hw' (r.v.e z) (nj r z)
  have hp := net_bound r h.hz h.hq θ g
  have he := cross_U r h hw hw'
  rw [pY_eq r h.hz,pB,b_eq r]
  unfold uReal at hv
  unfold uImag at hi
  linarith only [hv,hi,hp,he]

end Arbor.LowDual
end
end

section
noncomputable section
namespace Arbor.LowDual
open Fund LowKernel LowMixed LowRow GlobalTree

variable {W : Type*} [Fintype W] {Ahost : W → W → Prop}
  (sp : SpeSplit Ahost (bias Ahost)) (r : Base) {θ g w : ℝ}

theorem priceV (ht : 1/2 ≤ θ) (ht' : θ ≤ 1) (hg : 0 ≤ g) (hg' : g ≤ 0.0718*θ) :
    sp.moment (pY r)/6 + m θ*sp.moment (pQ r) - θ*sp.moment r.v.b + g*sp.moment (clipTerm r) ≤
    sp.moment (net r θ g) := by
  have hh := moment_mono_pos (f:=fun z => 1/6*pY r z + m θ*pQ r z - θ*r.v.b z + g*clipTerm r z)
    (g:=net r θ g) sp (fun z hz hu => by
      rw [show 1/6*pY r z = pY r z/6 by ring]
      exact pointV r ⟨hz,hu,ht,ht',hg,hg'⟩)
  rw [sp.moment_add,sp.moment_sub,sp.moment_add,sp.moment_smul,sp.moment_smul,sp.moment_smul,
    sp.moment_smul] at hh
  linarith only [hh]

theorem priceU [Nonempty W] (ht : 1/2 ≤ θ) (ht' : θ ≤ 1) (hg : 0 ≤ g) (hg' : g ≤ 0.0718*θ)
    (hw : 0 ≤ w) (hw' : w ≤ 1) :
    sp.moment (pY r)/6 + 0.5*sp.moment (pB r) - 2*m θ*w*sp.moment (pQi r) ≤
      sp.moment (net r θ g) + 1.9/3 := by
  have hh := moment_mono_pos (f:=fun z => 1/6*pY r z + 0.5*pB r z - 2*m θ*w*pQi r z)
    (g:=fun z => net r θ g z + 1.9) sp (fun z hz hu => by
      rw [show 1/6*pY r z = pY r z/6 by ring]
      exact pointU r ⟨hz,hu,ht,ht',hg,hg'⟩ hw hw')
  rw [sp.moment_sub,sp.moment_add,sp.moment_smul,sp.moment_smul,sp.moment_smul,
    sp.moment_add,sp.moment_const] at hh
  have hm : dot (bias Ahost) (bias Ahost) ≤ 1/3 := by
    rw [dot_self]
    exact skew_bias_sq_le Ahost
  linarith only [hh,hm]

theorem scale_cost {a : ℝ} (ha : 0 ≤ a) (ht : 1/2 ≤ θ) (ht' : θ ≤ 1) :
    (1.9/3+0.5)*(1-disc a)+m θ*disc a*a^2+
      2*(θ*0.3231*2/9)*(1-disc a)*disc a ≤ 1.30*a := by
  have hu := sub_nonneg.mpr (disc_one ha)
  have hv := (disc_pos a).le
  have h₁ := mul_le_mul_of_nonneg_right ht' (mul_nonneg hv (sq_nonneg a))
  have h₂ := mul_le_mul_of_nonneg_right ht' (mul_nonneg hu hv)
  have h₃ := mul_le_mul_of_nonneg_left (disc_one ha) hu
  have h₄ : 0 ≤ θ := by linarith only [ht]
  unfold m
  linarith only [h₁,h₂,h₃,disc_square ha,disc_margin ha,hu,sq_nonneg (1-disc a),h₄]

theorem combine {a Y Q Z B H I G P C ell₀ : ℝ} (ha : 0 ≤ a)
    (ht : 1/2 ≤ θ) (ht' : θ ≤ 1) (hH : 0 ≤ H)
    (hZ : Z ≤ B+1/(4*(1/2))+(1/2)*H)
    (hv : Y/6 + m θ*Q - θ*B + g*G ≤ I)
    (hu : Y/6 + 0.5*H - 2*m θ*w*P ≤ I + 1.9/3)
    (hw : disc a*a = (1-disc a)*w)
    (hclip : θ*0.3231*disc a*C ≤ disc a*g*G - 4*g*pos ell₀ +
      2*(θ*0.3231*2/9)*(1-disc a)*disc a) :
    Y/6-θ*(B-((1-disc a)*Z+2*0.04835*disc a*(Q+a^2-2*a*P)+0.3231*disc a*C)) +
      4*g*pos ell₀ ≤ 1.30*a + I := by
  have hu₀ := sub_nonneg.mpr (disc_one ha)
  have hv₀ := (disc_pos a).le
  have h₁ := mul_le_mul_of_nonneg_left hv hv₀
  have h₂ := mul_le_mul_of_nonneg_left hu hu₀
  have h₃ := mul_le_mul_of_nonneg_left hZ (mul_nonneg (show 0 ≤ θ by linarith only [ht]) hu₀)
  have h₄ := mul_le_mul_of_nonneg_right ht' (mul_nonneg hu₀ hH)
  have h₅ := mul_le_mul_of_nonneg_right ht' hu₀
  have h₆ := scale_cost ha ht ht'
  have h₇ := congrArg (fun u => 2*m θ*u*P) hw
  unfold m at h₁ h₂ h₆ h₇
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇,hclip]

end Arbor.LowDual
end
end

section
noncomputable section
namespace Arbor.LowDual
open Fund LowKernel LowMixed LowRow GlobalTree

variable {W : Type*} [Fintype W] {Ahost : W → W → Prop}
  {sp : SpeSplit Ahost (bias Ahost)} {r : Base} {cap : Fin 3 → ℝ} {θ g : ℝ}

theorem net_moment (sp : SpeSplit Ahost (bias Ahost)) (r : Base) (θ g : ℝ) :
    sp.moment (net r θ g) =
      sp.moment (r.p.charge r.χ r.ω) + sp.moment (r.posA 0 0) +
        sp.moment (r.posV g) + sp.moment (negFee (r.c r.j).entry) - sp.moment (ship r θ) := by
  unfold net money
  rw [sp.moment_sub,sp.moment_add,sp.moment_add,sp.moment_add]

theorem symL_eq (b : Book sp r cap) :
    b.symL mixed = sp.moment r.v.b -
      ((1-disc b.a)*root sp.moment (remA r.v) r.v.b +
      2*0.04835*disc b.a*(sp.moment (pQ r)+b.a^2-2*b.a*sp.moment (pQi r))+
      0.3231*disc b.a*symClip sp.moment (remA r.v) r.v.b b.a) := by
  have hv : mixed.β = 0.3231 := by norm_num [Config.β,mixed]
  unfold Book.symL parentL lam loss shifted
  rw [hv]
  rfl

theorem expense [Nonempty W] (b : Book sp r cap) (ht : 1/2 ≤ θ) (ht' : θ ≤ 1) :
    ∃ g : ℝ, 0 ≤ g ∧ g ≤ 1/8 ∧
      parentU sp.moment r.v r.t r.c r.j/6 - θ*b.symL mixed +
        4*g*pos (ell (b.l r.i) (b.l r.l)) ≤ 1.30*b.a + sp.moment (net r θ g) := by
  have hθ : 0 ≤ θ := by linarith only [ht]
  obtain ⟨g,hg,hu,hc⟩ := clip_bound b (θ:=θ) (β:=0.3231) (by positivity)
  have hg' : g ≤ 0.0718*θ := by linarith only [hu]
  have ha := a_pos b
  obtain ⟨w,hw,hw',hb⟩ := disc_blend ha
  have hz := root_le sp (remA r.v) r.v.b (by norm_num : (0:ℝ) < 1/2)
  have he := quad_nn sp (fun z => 1+remA r.v z) r.v.b
  refine ⟨g,hg,by linarith only [hg',ht'],?_⟩
  rw [symL_eq]
  exact combine ha ht ht' he hz (priceV sp r ht ht' hg hg') (priceU sp r ht ht' hg hg' hw hw') hb hc

theorem mixed_rates [Nonempty W] (b : Book sp r cap) (h : b.threeIn)
    (ht : 1/2 ≤ θ) (ht' : θ ≤ 1) :
    b.pays (b.symL mixed) θ (ship r θ) := by
  obtain ⟨hi,hl,hj⟩ := h
  obtain ⟨g,hg,hg',he⟩ := expense b ht ht'
  have hp := b.pos_allocate hi hl hg hg'
  rw [net_moment] at he
  unfold Book.neg Book.buys Pay at hj
  unfold Book.pays Pay Book.amount stdM
  rw [r.cost_eq]
  unfold Book.positiveCost at hp
  linarith only [he,hj,hp]

end Arbor.LowDual

namespace Arbor.LowRow
open LowKernel GlobalTree

variable {W : Type*} [Fintype W] [Nonempty W] {A : W → W → Prop}

theorem mixedOK (sp : SpeSplit A (bias A)) (r : Base) (cap : Fin 3 → ℝ) :
    MixedOK sp r cap := by
  intro b h
  constructor
  · apply Pay.weaken (LowDual.mixed_rates b h le_rfl (by norm_num))
    intro z _ _
    unfold LowDual.ship rates outNeg
    unfold Entry.J
    linarith only [sq_nonneg (r.v.a z-r.v.a 0), sq_nonneg (r.v.F z),
      le_max_left (0:ℝ) (r.v.e z)]
  · intro θ hθ
    exact LowDual.mixed_rates b h (by rcases hθ with rfl|rfl <;> norm_num)
      (by rcases hθ with rfl|rfl <;> norm_num)

end Arbor.LowRow
end
end
