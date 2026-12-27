import Conjectures.TriangleLogSaving.Ig04.Chamber

noncomputable section
namespace Ig04Core
open Filter Set Metric
open scoped Topology Real ComplexConjugate NNReal

def node (T : ℝ) (s : ℂ) : ℂ := β + (qlog s + π * Complex.I) / T

def line (T x : ℝ) : ℝ := (β - x) * T + (qlog (x : ℂ)).re

structure Far (r M T : ℝ) : Prop where
  pos : 0 < T
  cost : 10 * M ≤ T
  map : 2 * π ≤ r * T
  floor : 1/2 < β - 5 * κ / T^3
  depth : 5 * κ / T^3 ≤ r/2
  small : 6 * κ / T^2 ≤ 0.1
  low : 6 * κ / T^2 ≤ loss β 0 / 4
  tiny : 6 * κ / T^2 ≤ loss β 0 * r^2 / 16

variable {r M T : ℝ} {s z : ℂ}

lemma Chamber.real_mem (_h : Chamber r M) (hs : s ∈ closedBall (β : ℂ) r) :
    (s.re : ℂ) ∈ closedBall (β : ℂ) r := by
  rw [mem_closedBall,dist_eq_norm] at hs ⊢
  rw [← Complex.ofReal_sub, Complex.norm_real,Real.norm_eq_abs]
  simpa using (Complex.abs_re_le_norm (s - (β:ℂ))).trans hs

lemma Chamber.basic (h : Chamber r M) (hs : s ∈ closedBall (β : ℂ) r) :
    0 < s.re ∧ |s.im| ≤ 1/4 := by
  rw [mem_closedBall,dist_eq_norm] at hs
  have hx := (Complex.abs_re_le_norm (s-(β:ℂ))).trans (hs.trans h.thin)
  have hy := (Complex.abs_im_le_norm (s-(β:ℂ))).trans (hs.trans h.thin)
  simp only [Complex.sub_re,Complex.sub_im,Complex.ofReal_re,Complex.ofReal_im,sub_zero] at hx hy
  exact ⟨by linarith [(abs_le.mp hx).1,beta_gt],hy⟩

lemma Chamber.node_maps (h : Chamber r M) (f : Far r M T) :
    MapsTo (node T) (closedBall (β : ℂ) r) (closedBall (β : ℂ) r) := by
  intro s hs
  rw [mem_closedBall,dist_eq_norm,node,add_sub_cancel_left,norm_div,
    Complex.norm_of_nonneg f.pos.le,div_le_iff₀ f.pos]
  apply (norm_add_le ..).trans
  rw [norm_mul,Complex.norm_I,Complex.norm_of_nonneg Real.pi_pos.le]
  linarith [h.low s hs, f.map, Real.pi_pos]

lemma Chamber.node_lip (h : Chamber r M) (f : Far r M T) :
    LipschitzOnWith (1/2 : ℝ≥0) (node T) (closedBall (β : ℂ) r) := by
  rw [lipschitzOnWith_iff_norm_sub_le]
  intro s hs z hz
  rw [node,node,add_sub_add_left_eq_sub,← sub_div,add_sub_add_right_eq_sub,
    norm_div,Complex.norm_of_nonneg f.pos.le,div_le_iff₀ f.pos]
  push_cast
  apply (h.lip s hs z hz).trans
  rw [mul_right_comm (1/2 : ℝ)]
  exact mul_le_mul_of_nonneg_right (by linarith [f.cost,h.cost]) (norm_nonneg _)

lemma Chamber.fixed (h : Chamber r M) (f : Far r M T) :
    ∃ z ∈ closedBall (β : ℂ) r, node T z = z := by
  have hm := h.node_maps f
  have hc : ContractingWith (1/2 : ℝ≥0) (hm.restrict _ _ _) :=
    ⟨by norm_num,(h.node_lip f).to_restrict⟩
  obtain ⟨z,hz,hfix,_⟩ := ContractingWith.exists_fixedPoint'
    isClosed_closedBall.isComplete hm hc (mem_closedBall_self h.rad.le) (edist_ne_top _ _)
  exact ⟨z,hz,hfix⟩

lemma Chamber.unique (h : Chamber r M) (f : Far r M T)
    (hs : s ∈ closedBall (β : ℂ) r) (hz : z ∈ closedBall (β : ℂ) r)
    (es : node T s = s) (ez : node T z = z) : s = z := by
  have he := lipschitzOnWith_iff_norm_sub_le.mp (h.node_lip f) hs hz
  rw [es,ez] at he
  push_cast at he
  exact sub_eq_zero.mp (norm_eq_zero.mp (by linarith [norm_nonneg (s - z)]))

lemma node_eq (ht : 0 < T) :
    node T s = s ↔ expo T s = -((π : ℂ) * Complex.I) := by
  have hT : (T : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  rw [node,add_comm,← eq_sub_iff_add_eq,div_eq_iff hT,expo]
  constructor <;> intro he <;> linear_combination he

lemma Chamber.root (h : Chamber r M) (f : Far r M T)
    (hz : z ∈ closedBall (β : ℂ) r) (ez : node T z = z) :
    1 + seedM T z = 0 ∧ 0 < z.im ∧ z.im * T ≤ 1.1 * π := by
  have e := (node_eq f.pos).mp ez
  refine ⟨by rw [seedM_exp (h.basic hz).1,e,Complex.exp_neg_pi_mul_I]; ring,?_⟩
  have hi := congrArg Complex.im e
  simp only [expo,Complex.add_im,Complex.mul_im,Complex.sub_im,Complex.neg_im,
    Complex.ofReal_im,Complex.ofReal_re,Complex.I_im,Complex.I_re] at hi
  have hb := abs_le.mp ((Complex.abs_im_le_norm _).trans (h.low z hz))
  refine ⟨pos_of_mul_pos_left (show 0 < z.im*T by linarith [Real.pi_pos]) f.pos.le,
    by linarith⟩

lemma root_left (ht : 0 < T) (he : 1 + seedM T s = 0) : s.re ≤ β := by
  by_contra! h
  have hh := seedM_small ht h
  have e : seedM T s = -1 := by linear_combination he
  rw [e,norm_neg,norm_one] at hh
  exact lt_irrefl _ hh

lemma Chamber.simple (h : Chamber r M) (f : Far r M T)
    (hs : s ∈ closedBall (β : ℂ) r) : deriv (seedM T) s ≠ 0 := by
  have hh := h.diff s hs
  rw [seedM_deriv (h.basic hs).1 hh.1]
  exact mul_ne_zero (Complex.exp_ne_zero _) (by
    intro e
    have he : deriv qlog s = (T:ℂ) := by linear_combination e
    have hl := hh.2
    rw [he,Complex.norm_of_nonneg f.pos.le] at hl
    linarith [f.cost,h.cost])

lemma Chamber.line_bounds (h : Chamber r M) (f : Far r M T)
    (hs : (s.re:ℂ) ∈ closedBall (β : ℂ) r) (hx : s.re ≤ β) :
    0.9 * ((β - s.re) * T) ≤ line T s.re ∧ line T s.re ≤ 1.1 * ((β - s.re) * T) := by
  have hh := h.lip _ hs _ (mem_closedBall_self h.rad.le)
  rw [qlog_beta,sub_zero,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonpos (sub_nonpos.mpr hx)] at hh
  have ha := abs_le.mp ((Complex.abs_re_le_norm _).trans hh)
  unfold line
  constructor <;> linarith [mul_le_mul_of_nonneg_right f.cost (sub_nonneg.mpr hx)]

lemma mass_eq (hs : 0 < s.re) (he : 1 + seedM T s = 0) :
    1 - gap s.re s.im * s.im ^ 2 = Real.exp (-line T s.re) := by
  have hn : seedM T s = -1 := by linear_combination he
  have hh : ‖seedM T s‖ = 1 := by rw [hn,norm_neg,norm_one]
  rw [seedM_norm hs, ← exp_qlog_real hs, ← Real.exp_add, ← show line T s.re =
    (β - s.re) * T + (qlog (s.re:ℂ)).re from rfl] at hh
  rw [Real.exp_neg,← one_div, eq_div_iff (Real.exp_pos _).ne',mul_comm]
  exact hh

lemma mass_le (hs : 0 < s.re) (he : 1 + seedM T s = 0) :
    gap s.re s.im * s.im ^ 2 ≤ line T s.re := by
  linarith [mass_eq hs he, Real.add_one_le_exp (-line T s.re)]

end Ig04Core
