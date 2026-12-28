import Conjectures.TriangleLogSaving.Rv01.CLowWindow

noncomputable section
namespace TriangleRv01.Low
open Finset Osc Complex
open scoped Classical
variable {D : Type} [Fintype D] (A : Many.Sound D)

def raised : Many.Sound D where
  amp i := A.amp i * (A.rate i:ℂ)
  rate i := A.rate i
  nn i := A.nn i

lemma raised_val : (raised A).val = A.first := by
  ext1 s
  unfold Many.Sound.val Many.Sound.first
  refine sum_congr rfl fun i _ => ?_
  simp only [Many.Sound.term,raised]
  ring

lemma raised_first (s : ℝ) : (raised A).first s = A.second s := by
  unfold Many.Sound.first Many.Sound.second
  refine sum_congr rfl fun i _ => ?_
  simp only [Many.Sound.term,raised]
  ring

lemma first_speed (s : ℝ) : HasDerivAt A.first (A.second s * (-I)) s := by
  have h := (raised A).speed s
  rw [raised_val,raised_first] at h
  exact h

lemma first_move {M : ℝ} (h : ∀ s, |s| ≤ 40 → Bounded A s M)
    {s t : ℝ} (hs : |s| ≤ 40) (ht : |t| ≤ 40) :
    ‖A.first t - A.first s‖ ≤ M*|t-s| := by
  have h' : ∀ u ∈ Set.Icc (-40:ℝ) 40, ‖A.second u * (-I)‖ ≤ M := by
    intro u hu
    simpa only [norm_mul,norm_neg,norm_I,mul_one] using (h u (abs_le.mpr hu)).second
  rw [← Real.norm_eq_abs]
  exact (convex_Icc _ _).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun u _ => (first_speed A u).hasDerivWithinAt) h' (abs_le.mp hs) (abs_le.mp ht)

lemma second_move {M : ℝ} (hM : 0 ≤ M) (h : ∀ s, |s| ≤ 40 → Bounded A s M)
    {s t R : ℝ} (hs : |s| ≤ 40) (ht : |t| ≤ 40) (hR : |t-s| ≤ R) :
    ‖A.val t - A.val s‖ ≤ M*R^2 + ‖A.first s‖*R := by
  have h' : ∀ u ∈ Set.uIcc s t, ‖A.first u * (-I)‖ ≤ M*R+‖A.first s‖ := by
    intro u hu
    have hu' : |u| ≤ 40 := abs_le.mpr
      (Set.uIcc_subset_Icc (abs_le.mp hs) (abs_le.mp ht) hu)
    have hu'' : |u-s| ≤ R := by
      rcases Set.mem_uIcc.mp hu with h1|h1
      all_goals rw [abs_sub_le_iff] at * <;> constructor <;> linarith
    rw [norm_mul,norm_neg,norm_I,mul_one]
    exact (norm_le_norm_sub_add (A.first u) (A.first s)).trans
      (add_le_add ((first_move A h hs hu').trans (mul_le_mul_of_nonneg_left hu'' hM)) le_rfl)
  have he := (convex_uIcc s t).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun u _ => (A.speed u).hasDerivWithinAt) h' Set.left_mem_uIcc Set.right_mem_uIcc
  rw [Real.norm_eq_abs] at he
  have hp := le_trans (abs_nonneg _) hR
  exact he.trans ((mul_le_mul_of_nonneg_left hR (by positivity :
    0 ≤ M*R + ‖A.first s‖)).trans_eq (by ring))

variable (c : Case)

def slide (j : ℝ) := max (-40) (min 40 (j/c.H))

lemma slide_bd (j : ℝ) : |slide c j| ≤ 40 :=
  abs_le.mpr ⟨le_max_left _ _,max_le (by norm_num) (min_le_left _ _)⟩

variable {c} (d : Room c)
include d

lemma slide_eq {j : ℝ} (hj : |j| ≤ 40*c.H) : slide c j = j/c.H := by
  have h : |j/c.H| ≤ 40 := by
    rw [abs_div,abs_of_pos d.H_pos]
    exact (div_le_iff₀ d.H_pos).mpr hj
  rw [slide,min_eq_right (abs_le.mp h).2,max_eq_right (abs_le.mp h).1]

lemma slide_lip (j k : ℝ) : |slide c k - slide c j| ≤ |j-k|/c.H := by
  have h : |k/c.H - j/c.H| ≤ |j-k|/c.H := by
    rw [← sub_div,abs_div,abs_of_pos d.H_pos,abs_sub_comm]
  unfold slide
  rw [abs_sub_le_iff] at h ⊢
  have hp := div_nonneg (abs_nonneg (j-k)) d.H_pos.le
  constructor <;> simp only [max_def,min_def] <;> split_ifs <;> linarith

lemma slide_two {u : Tape c} {x : Small c → ℝ} (h : u.Good d x) (j k : ℝ) :
    ‖(u.full x).val (slide c k) - (u.full x).val (slide c j)‖ ≤
      d.b.w 22 * (|j-k|/c.H)^2 + ‖(u.full x).first (slide c j)‖*(|j-k|/c.H) :=
  second_move (u.full x) (d.b.nn _) (fun _ hs => h.full_le hs)
    (slide_bd c j) (slide_bd c k) (slide_lip d j k)

end TriangleRv01.Low
