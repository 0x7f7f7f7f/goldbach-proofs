import Conjectures.TriangleLogSaving.Rl05.Core
import Mathlib.Analysis.Real.Pi.Bounds

noncomputable section
namespace Twist.RL
open Osc Many Finset MeasureTheory
open PrimeRows (X coord)

variable {K : ℕ} {b : Base} {D : Device} {S : Many.Spec K} {d : Tune}

def rowVec (D : Device) (b : Base) (t : ℝ) (i : ℕ) :=
  D.A.turn t i * cis (liftSize b * Angles.tilt D.p D.q i)

def top (D : Device) (b : Base) (K : ℕ) (t : ℝ) :=
  D.A.jolted K D.p D.q (liftSize b) t

def height (D : Device) (b : Base) (K : ℕ) (t : ℝ) :=
  b.w 1200000 * ‖top D b K t‖

lemma drive_zero (D : Device) (b : Base) : drive D b 2 0 = 0 := by
  simp [drive,Angles.tune,Angles.germ,Angles.unit,Angles.tilt]
lemma drive_three (D : Device) (b : Base) : ∀ i, drive D b 3 i = 0 := by
  simp [drive,Angles.tune]
lemma clean_three (h : d = drive D b ∨ d = 0) : ∀ i, d 3 i = 0 := by
  rcases h with rfl | rfl
  · exact drive_three D b
  exact fun _ => rfl

lemma row_eq (D : Device) (b : Base) (x s : ℝ) :
    pairU (drive D b) x s = rowVec D b (offset D x s) := by
  funext n
  simp only [rowVec,pairU,drive,Angles.tune,ite_true,Angles.turn,Angles.z,
    ← D.A.germ_eq,offset]
  simp only [mul_right_comm (cis _) ((decay 2:ℂ)^n),← cis_add]
  apply congrArg (fun z => z * (decay 2:ℂ)^n)
  apply congrArg cis
  ring

lemma top_eq (D : Device) (b : Base) (K : ℕ) (x s : ℝ) :
    totalU K (drive D b) x s = top D b K (offset D x s) := by
  rw [totalU,row_eq]
  rfl

lemma row_priced (D : Device) (b : Base) (t : ℝ) : Priced (rowVec D b t) := by
  intro i
  rw [rowVec,norm_mul,cis_norm,mul_one,D.A.turn_norm]

lemma row_zero (D : Device) (b : Base) (t : ℝ) : rowVec D b t 0 = 1 := by
  simp [rowVec,Angles.tilt,Angles.turn,Angles.z,Angles.unit,cis_zero]

lemma row_ct (D : Device) (b : Base) (i : ℕ) : Continuous fun t => rowVec D b t i :=
  (continuous_const.mul (cis_cont.comp (continuous_id'.neg.mul continuous_const))).mul
    continuous_const

lemma row_periodic (D : Device) (b : Base) :
    Function.Periodic (rowVec D b) (2*Real.pi) := by
  intro t
  funext i
  have ht : cis (t+2*Real.pi) = cis t := by
    rw [cis_add]
    have h : cis (2*Real.pi) = 1 := by
      rw [cis]
      push_cast
      exact Complex.exp_two_pi_mul_I
    rw [h,mul_one]
  simp only [rowVec,Angles.turn,Angles.cis_n,cis_neg,ht]

lemma height_ct (D : Device) (b : Base) (K : ℕ) : Continuous (height D b K) := by
  have he : Continuous (top D b K) := continuous_finsetSum (range (K+1)) fun i _ => row_ct D b i
  unfold height
  exact (continuous_const (y := b.w 1200000)).mul he.norm

lemma height_periodic (D : Device) (b : Base) (K : ℕ) :
    Function.Periodic (height D b K) (2*Real.pi) := by
  intro t
  have h := row_periodic D b t
  change b.w 1200000 * ‖∑ i ∈ range (K+1), rowVec D b (t + 2*Real.pi) i‖ = _
  rw [h]
  rfl

lemma top_close (h : Sized D b K) (t : ℝ) :
    ‖top D b K t - (D.A.sum 0 t + liftSize b*D.A.steer D.p D.q t)‖ ≤
      b.w (-2000000) := by
  refine (D.A.distance h.big _ _ _ _).trans (b.add_le (i := -2000001) (j := -2000001)
    ?_ ?_ le_rfl le_rfl)
  · rw [div_le_iff₀ (by positivity)]
    apply h.fee.trans
    apply le_trans _ (mul_le_mul_of_nonneg_left
      (h.vast.trans (le_add_of_nonneg_right zero_le_one)) (b.nn _))
    rw [b.prod]
    exact b.le (by decide)
  unfold liftSize
  rw [b.pow]
  exact b.mul_le h.cost le_rfl (b.nn _) (by decide)

lemma top_error (h : Sized D b K) (t : ℝ) :
    ‖top D b K t - D.A.sum 0 t‖ ≤ b.w (-1200028) := by
  refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (b.add_le (top_close h t)
    (j := -1200029) ?_ (by decide) le_rfl)
  rw [add_sub_cancel_left,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    liftSize,abs_of_nonneg (b.nn _)]
  exact b.mul_le le_rfl ((D.A.steer_norm D.p D.q t).trans h.cap) (norm_nonneg _) (by decide)

lemma top_floor (h : Sized D b K) (t : ℝ) :
    b.w (-1200032) ≤ ‖top D b K t‖ := by
  obtain ⟨w,hw,he⟩ := Angles.wrap t
  rw [top,D.A.jolted_congr he]
  have ht := top_close h w
  have hy : liftSize b ≤ D.c := (b.le (by decide)).trans h.floor
  have hn : 0 ≤ liftSize b := b.nn _
  have ha := D.lower w (abs_le.mp (hw.trans (by linarith [Real.pi_lt_four]))) _ hn hy
  have hq := (mul_le_mul_of_nonneg_right h.floor hn).trans ha
  unfold liftSize at hq
  rw [b.prod] at hq
  have hz := norm_sub_norm_le (D.A.sum 0 w + liftSize b*D.A.steer D.p D.q w) (top D b K w)
  rw [norm_sub_rev] at hz
  have hc : b.w (-1200032) + b.w (-2000000) ≤ b.w (-1 + (-1200030)) :=
    b.add (by decide) (by decide)
  change _ ≤ ‖top D b K w‖
  unfold liftSize at ht hz
  linarith only [hq,hz,ht,hc]

lemma height_pos (h : Sized D b K) (t : ℝ) : 0 < height D b K t := by
  unfold height
  have hp : 0 < ‖top D b K t‖ := (b.p (-1200032)).trans_le (top_floor h t)
  generalize (1200000:ℤ) = i
  exact mul_pos (b.p i) hp

lemma drive_floor (h : Sized D b K) (hd : d = drive D b ∨ d = 0) (a c j : ℝ) :
    b.w (-1200032) ≤ profile K d a c j := by
  rcases hd with rfl | rfl
  · rw [profile,top_eq]
    exact top_floor h _
  exact (b.le (by decide)).trans (profile_floor h (d := 0) (Or.inr rfl) a c j)

lemma re_floor_drive (hq : S.g.Q = 2 ∨ S.g.Q = 3) (h : Sized D b K)
    (hd : S.d = drive D b ∨ S.d = 0) (x : X K) (j : ℝ) :
    b.w (-1200033) ≤ (S.rehold x).amp j := by
  apply le_trans _ (re_floor hq (clean_three hd) x j)
  rw [le_div_iff₀ (by norm_num : (0:ℝ) < 8)]
  exact (b.mul_le le_rfl (h.num (by norm_num)) (by norm_num)
    (k := -1200032) le_rfl).trans (drive_floor h hd _ _ _)

lemma re_pointwise {T l : ℝ} (hq : S.g.Q = 2 ∨ S.g.Q = 3) (h : Sized D b K)
    (hd : S.d = drive D b ∨ S.d = 0) (hh : Many.Hall S b T l) (x : X K) (j : ℝ) :
    Pointwise (S.rehold x) b j :=
  ⟨(hh.rehold x).armed,(b.le (by decide)).trans (re_floor_drive hq h hd x j)⟩

end Twist.RL
end
