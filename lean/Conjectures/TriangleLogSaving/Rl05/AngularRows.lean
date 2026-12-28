import Conjectures.TriangleLogSaving.Rl05.AngularIntegral

noncomputable section
namespace Twist.RL
open Osc Real MeasureTheory
open PrimeRows (X coord)

variable {D : Device} {b : Base} {K n : ℕ} {g h : Many.Grid K} {S U : Many.Spec K}

lemma ratio_normal (p q r y : ℝ) : 2/(p * q^2)*(r*y) = 2*r*y / (p*q^2) := by ring

lemma height_normal (hl : Many.Ready g b) (D : Device) (t : ℝ) :
    Real.log K * ‖top D b K t‖^2 = height D b K t ^ 2 := by
  rw [hl.log,height,mul_pow,b.pow]
  rfl

lemma normal_shape (hd : Sized D b K) (t m : ℝ) :
    shape (m/height D b K t ^ 2) 1 = shape m (height D b K t) := by
  unfold height
  generalize (1200000:ℤ) = i
  have hp : 0 < ‖top D b K t‖ := (b.p (-1200032)).trans_le (top_floor hd t)
  exact shape_variance m (mul_pos (b.p i) hp)

lemma two_actual (hd : Sized D b K) (hq : S.g.Q = 2) (hl : Many.Ready S.g b)
    (hs : S.d = drive D b) (j : ℝ) (x : X K) :
    shape (energy (S.rehold x) b j) 1 - 4/45 =
      actual D b K (mTwo D b S.g) (offset D (coord x 2) (S.arg j)) := by
  have hf := (b.le (show (-2280000:ℤ) ≤ -1200033 by decide)).trans
    (re_floor_drive (Or.inl hq) hd (Or.inl hs) x j)
  rw [bias_two hq x hf,hs,top_eq,row_eq,ratio_normal,height_normal hl,
    normal_shape hd]
  rfl

lemma three_actual (hd : Sized D b K) (hq : U.g.Q = 3) (hr : Many.Ready U.g b)
    (hu : U.d = drive D b) (j : ℝ) (x : X K) :
    shape (energy (U.rehold x) b j) 1 - 4/45 =
      actual D b K (mThree D b U.g (U.arg j*Real.log 3) (coord x 3))
        (offset D (coord x 2) (U.arg j)) := by
  have hf := (b.le (show (-2280000:ℤ) ≤ -1200033 by decide)).trans
    (re_floor_drive (Or.inr hq) hd (Or.inl hu) x j)
  rw [bias_three hq (clean_three (Or.inl hu)) x hf,hu,top_eq,row_eq,ratio_normal,
    height_normal hr,normal_shape hd]
  rfl

def contrast (D : Device) (b : Base) (g h : Many.Grid K) (s v t : ℝ) :=
  actual D b K (mTwo D b g) t - actual D b K (mThree D b h s v) t

lemma shape_diff_ct {u k : ℝ → ℝ} {w : ℝ → ℝ → ℝ} (hu : Continuous u)
    (hw : Continuous fun p : ℝ × ℝ => w p.2 p.1) (hk : Continuous k)
    (pu : ∀ t, 0 < u t) (pw : ∀ t x, 0 < w x t) :
    Continuous (fun p : ℝ × ℝ => (shape (u p.2) (k p.2) - 4/45) -
      (shape (w p.1 p.2) (k p.2) - 4/45)) := by
  have hs : Continuous fun p : ℝ × ℝ => (p.2,p.1) := continuous_snd.prodMk continuous_fst
  have ht : Continuous fun p : ℝ × ℝ => w p.1 p.2 := hw.comp hs
  have hπ : Continuous fun p : ℝ × ℝ => p.2 := continuous_snd
  have h1 := (shape_ct hu hk pu).comp hπ
  have h2 := shape_ct ht (hk.comp hπ) (fun p => pw p.2 p.1)
  exact (h1.sub continuous_const).sub (h2.sub continuous_const)

lemma contrast_ct (hd : Sized D b K) (hc : Coupled g h n)
    (hl : Many.Ready g b) (hr : Many.Ready h b) (s : ℝ) :
    Continuous (contrast D b g h s).uncurry := by
  unfold Function.uncurry contrast actual
  exact shape_diff_ct (u := mTwo D b g) (w := mThree D b h s) (k := height D b K)
    (mTwo_ct D b g) (mThree_ct D b h s) (height_ct D b K)
    (regular_two hd hc hl hr).pos (fun t v => (regular_three hd hc hl hr s v).pos t)

lemma contrast_per (hd : Sized D b K) (hc : Coupled g h n)
    (hl : Many.Ready g b) (hr : Many.Ready h b) (s v : ℝ) :
    Function.Periodic (contrast D b g h s v) (2*π) := by
  intro t
  rw [contrast,contrast,actual_per (regular_two hd hc hl hr) D K t,
    actual_per (regular_three hd hc hl hr s v) D K t]

lemma contrast_eq (hd : Sized D b K) (hc : Coupled S.g U.g n)
    (hl : Many.Ready S.g b) (hr : Many.Ready U.g b) (he : S.c = U.c)
    (hs : S.d = drive D b) (hu : U.d = drive D b) (j : ℝ) (x : X K) :
    shape (energy (S.rehold x) b j) 1 - shape (energy (U.rehold x) b j) 1 =
      contrast D b S.g U.g (S.arg j*Real.log 3) (coord x 3)
        (offset D (coord x 2) (S.arg j)) := by
  have eq : U.arg j = S.arg j := by rw [Many.Spec.arg,Many.Spec.arg,he]
  rw [← sub_sub_sub_cancel_right _ _ (4/45:ℝ),two_actual hd hc.two hl hs,
    three_actual hd hc.three hr hu,eq]
  rfl

end Twist.RL
end
