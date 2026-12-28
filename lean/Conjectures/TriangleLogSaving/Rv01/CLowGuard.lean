import Conjectures.TriangleLogSaving.Rv01.CLowInverse

noncomputable section
namespace TriangleRv01.Low
open Osc Complex MeasureTheory
open scoped Classical
variable {c : Case}

structure Large (d : Room c) : Prop where
  guard : Many.guardCost c.Q ≤ d.b.w 1
  speed : Many.speedCost c.Q ≤ d.b.w 1

lemma ample (m : ℕ) :
    EventuallyFor fun c => ∃ d : Room c, Large d ∧ cost m ≤ Real.log d.b.x := by
  intro Q hQ
  obtain ⟨N,hN⟩ := room (max (max (Many.guardCost Q) (Many.speedCost Q)) (cost m)) Q hQ
  refine ⟨N,fun c hc he hk => ?_⟩
  obtain ⟨d,hd⟩ := hN _ hc he hk
  obtain ⟨hd,hm⟩ := max_le_iff.mp hd
  have h := hd.trans ((Real.log_le_sub_one_of_pos d.b.pos).trans (sub_le_self _ zero_le_one))
  rw [← d.b.w1,← he] at h
  exact ⟨d,⟨(max_le_iff.mp h).1,(max_le_iff.mp h).2⟩,hm⟩

namespace Setup
variable (e : Setup c)

structure Fit (d : Room c) (x : Point c) : Prop where
  main : e.main.Good d x
  remote : e.remote.Good d x
  inverse : e.inverse.Good d x

def total (m : ℕ) (x : Point c) :=
  e.main.price m x + e.remote.price m x + e.inverse.price m x

lemma total_ct (m : ℕ) : Continuous (e.total m) :=
  ((e.main.price_ct m).add (e.remote.price_ct m)).add (e.inverse.price_ct m)

lemma total_nn (m : ℕ) (x : Point c) : 0 ≤ e.total m x :=
  le_add_of_le_of_nonneg (le_add_of_le_of_nonneg (e.main.price_nn m x) (e.remote.price_nn m x))
    (e.inverse.price_nn m x)

lemma total_le {d : Room c} {m : ℕ} (hm : 0 < m) (ha : cost m ≤ Real.log d.b.x) :
    (∫ x, e.total m x ∂Osc.cube (Small c)) ≤ d.b.w 2321280000000005 := by
  have hi := Osc.cube_int (e.main.price_ct m)
  have hj := Osc.cube_int (e.remote.price_ct m)
  have hk := Osc.cube_int (e.inverse.price_ct m)
  unfold total
  have hs : Integrable (fun x => e.main.price m x + e.remote.price m x)
      (Osc.cube (Small c)) := hi.add hj
  rw [integral_add hs hk,integral_add hi hj]
  exact d.b.add_le (d.b.add_le (e.main.price_le d ha hm) (e.remote.price_le d ha hm)
    (k:=2321280000000004) le_rfl le_rfl) (e.inverse.price_le d ha hm) le_rfl (by decide)

lemma fit {d : Room c} {m : ℕ} (hm : 0 < m) {y : Point c}
    (hy : e.total m y ≤ d.b.x^(m*2)) : e.Fit d y := by
  have hu := e.main.price_nn m y
  have hv := e.remote.price_nn m y
  have hw := e.inverse.price_nn m y
  unfold total at hy
  exact ⟨e.main.good d hm (by linarith),e.remote.good d hm (by linarith),
    e.inverse.good d hm (by linarith)⟩

def stock (x : Point c) := Many.choir c.Q (depth c) (e.theta x)

lemma split_speed (x : Point c) (s : ℝ) :
    ‖(e.main.full x).first s‖ ≤
      ‖(e.remote.full x).first s‖*‖(e.stock x).val (e.center+s)‖ +
      ‖(e.remote.full x).val s‖*‖(e.stock x).first (e.center+s)‖ := by
  have h := ((e.stock x).speed (s+e.center)).comp_add_const s e.center
  have ht := ((e.remote.full x).speed s).mul h
  have he : (e.main.full x).val =
      (e.remote.full x).val * (fun t => (e.stock x).val (t+e.center)) := by
    ext1 t
    simpa [Pi.mul_apply,stock,add_comm e.center] using e.main_split x t
  rw [← he] at ht
  have hu := ((e.main.full x).speed s).unique ht
  have hn := (congrArg norm hu).le.trans (norm_add_le _ _)
  simpa only [norm_mul,norm_neg,norm_I,mul_one,add_comm e.center] using hn

end Setup

lemma guard_mul {a b r D U V F X Y : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hr : 0 < r) (h1 : r ≤ 1)
    (hU : 0 ≤ U) (hV : 0 ≤ V) (hX : 0 ≤ X) (hY : 0 ≤ Y)
    (hlow : 1 ≤ Y*U) (hscale : a*Y ≤ F) (hrate : X*Y+b ≤ F)
    (hs : r^3 ≤ a*V) (hd : D ≤ X*V+U*(b/r*V)) :
    r^3 ≤ F*(U*V) ∧ D ≤ F/r*(U*V) := by
  have hs' : V ≤ Y*(U*V) := by rw [← mul_assoc];exact le_mul_of_one_le_left hV hlow
  constructor
  · refine hs.trans ((mul_le_mul_of_nonneg_left hs' ha).trans ?_)
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hscale (mul_nonneg hU hV)
  have hx : X*V*r ≤ X*Y*(U*V) := by
    refine (mul_le_of_le_one_right (mul_nonneg hX hV) h1).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hs' hX
  rw [div_mul_eq_mul_div,le_div_iff₀ hr]
  refine (mul_le_mul_of_nonneg_right hd hr.le).trans ?_
  rw [add_mul,show U*(b/r*V)*r = b*(U*V) by field_simp]
  exact (add_le_add hx le_rfl).trans (by
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right hrate (mul_nonneg hU hV))

namespace Setup
variable {e : Setup c} {d : Room c} {x : Point c} (h : e.Fit d x)
include h

lemma Fit.inverse_bound {s : ℝ} (hs : |s| ≤ 40) :
    1 ≤ d.b.w 23 * ‖(e.remote.full x).val s‖ := by
  have ht := h.inverse.full_le hs
  have hu := e.undo_bound d x s
  rw [mul_comm] at hu
  have he := mul_le_mul_of_nonneg_left hu (by norm_num : (0:ℝ) ≤ 2)
  rw [← mul_assoc,show (2:ℝ)*(1/2) = 1 by norm_num] at he
  exact he.trans (mul_le_mul_of_nonneg_right
    (d.b.mul_le d.b.w2 ht.val (norm_nonneg _) le_rfl) (norm_nonneg _))

lemma Fit.guard (hd : Large d) {s r : ℝ} (hs : |s| ≤ 40)
    (hr : Many.Safe (depth c) (e.theta x) r (e.center+s)) :
    r^3 ≤ d.b.w 1000 * ‖(e.main.full x).val s‖ ∧
    ‖(e.main.full x).first s‖ ≤ d.b.w 1000/r * ‖(e.main.full x).val s‖ := by
  rw [e.main_split,norm_mul]
  refine guard_mul (a:=Many.guardCost c.Q) (b:=Many.speedCost c.Q)
      (X:=d.b.w 22) (Y:=d.b.w 23)
      (by unfold Many.guardCost;positivity) (by unfold Many.speedCost;positivity)
      hr.pos hr.le (norm_nonneg _) (norm_nonneg _) (d.b.nn _) (d.b.nn _)
      (h.inverse_bound hs) ?_ ?_ (hr.lower _) ?_
  · exact d.b.mul_le hd.guard le_rfl (d.b.nn _) (by decide)
  · exact d.b.add_le (d.b.prod 22 23).le hd.speed (by decide) (by decide)
  exact (e.split_speed x s).trans (add_le_add
    (mul_le_mul_of_nonneg_right (h.remote.full_le hs).first (norm_nonneg _))
    (mul_le_mul_of_nonneg_left (hr.speed c.Q) (norm_nonneg _)))

end Setup
end TriangleRv01.Low
