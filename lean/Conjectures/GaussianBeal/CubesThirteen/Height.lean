import Conjectures.GaussianBeal.CubesThirteen.Sum

noncomputable section
namespace CubesThirteen.Data
open Real SeventeenThreeHighMaster
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic
open Shape Fiber

variable (s : Data)
variable {i w : ℂ}

def height := max (s.level true) (s.level false)

lemma magY (hi : i^2 = -1) (hw : hex.Root w) :
    ‖s.Y (embG i hi) w‖ = exp (s.level true) := by
  have he : 0 < ‖s.Y (embG i hi) w‖ :=
    norm_pos_iff.mpr (s.Y_ne _ hw (embG_ne_zero _ hi s.hd0))
  have hp : 0 < (gN (s.d^s.r) : ℝ) := by
    exact_mod_cast (gN_pos_iff.mpr (pow_ne_zero s.r s.hd0))
  have hd : 0 < ‖hex.det w‖ := norm_pos_iff.mpr (det_ne hw)
  have hh : ‖hex.det w‖^2 = 3 := by rw [← norm_pow,det_sq hw]; norm_num
  have hl : 2 * log ‖hex.det w‖ = log 3 := by
    conv => rhs; rw [← hh, log_pow]
    norm_num
  apply log_injOn_pos (Set.mem_Ioi.mpr he) (Set.mem_Ioi.mpr (exp_pos _))
  rw [log_exp,s.Y_eq,norm_div,embG_complex_norm,norm_mul,norm_pow,norm_pow]
  have h3 : ‖(3:ℂ)‖ = 3 := by norm_num
  rw [h3,log_div (by positivity) (by positivity),log_sqrt hp.le,
    log_mul (by positivity) (by positivity),log_pow,log_pow]
  simp only [level,↓reduceIte]
  linear_combination -(s.k:ℝ)/2 * hl

lemma magXZ (hi : i^2 = -1) (hw : hex.Root w) :
    ‖s.X (embG i hi) w‖ * ‖s.Z (embG i hi) w‖ = (exp (s.level false))^2 := by
  have hp : 0 < (gN (s.e^s.r):ℝ) := by
    exact_mod_cast (gN_pos_iff.mpr (pow_ne_zero s.r s.he0))
  rw [← norm_mul,s.XZ _ hw,norm_mul,norm_pow,norm_neg,norm_one,one_pow,one_mul,
    embG_complex_norm]
  apply log_injOn_pos (Set.mem_Ioi.mpr (by positivity)) (Set.mem_Ioi.mpr (by positivity))
  rw [log_sqrt hp.le,log_pow,log_exp]
  norm_num [level]
  ring

private lemma pair_max {x y z h : ℝ} (hx : 0 ≤ x) (hz : 0 ≤ z) (hh : 0 < h)
    (hy : y ≤ h) (prod : x*z ≤ h^2) (tri : x ≤ y+z) : x ≤ 2*h := by
  by_contra! big
  have ge : h < z := by linarith
  nlinarith [mul_lt_mul_of_pos_right big (hh.trans ge)]

lemma maximum (hi : i^2 = -1) (hw : hex.Root w) :
    let f := embG i hi
    ‖s.X f w‖ ≤ 2 * exp s.height ∧ ‖s.Y f w‖ ≤ 2 * exp s.height ∧
    ‖s.Z f w‖ ≤ 2 * exp s.height := by
  let f := embG i hi
  have hy : ‖s.Y f w‖ ≤ exp s.height := by
    rw [show ‖s.Y f w‖ = _ from s.magY hi hw]
    exact exp_le_exp.mpr (le_max_left _ _)
  have hp : ‖s.X f w‖ * ‖s.Z f w‖ ≤ (exp s.height)^2 := by
    rw [show ‖s.X f w‖ * ‖s.Z f w‖ = _ from s.magXZ hi hw]
    apply pow_le_pow_left₀ (exp_pos _).le _ _
    exact exp_le_exp.mpr (le_max_right _ _)
  have hx : ‖s.X f w‖ ≤ ‖s.Y f w‖ + ‖s.Z f w‖ := by
    simpa only [Z,sub_sub_cancel] using norm_sub_le (s.Y f w) (s.Z f w)
  have hz : ‖s.Z f w‖ ≤ ‖s.Y f w‖ + ‖s.X f w‖ := norm_sub_le _ _
  exact ⟨pair_max (norm_nonneg _) (norm_nonneg _) (exp_pos _) hy hp hx,
    by linarith [exp_pos s.height],
    pair_max (norm_nonneg _) (norm_nonneg _) (exp_pos _) hy (by rw [mul_comm]; exact hp) hz⟩

def cap := max 9 (log 2 + (log 2 + s.height)/3)

private lemma cap_aux {x y : ℂ} (hx : ‖x‖ ≤ 2*exp s.height) (hy : ‖y‖ ≤ 2*exp s.height)
    (hne : x ≠ 0) : six.arch x y ≤ s.cap := by
  apply le_trans _ (le_max_right _ _)
  let M := 2 * exp s.height
  have hm : 0 < M := by unfold M; positivity
  have p := norm_pos_iff.mpr hne
  have hq : (2:ℝ) / six.d = 1/3 := by norm_num [Fiber.d,Fiber.k,Fiber.s,Shape.n]
  rw [arch,hq]
  calc log (‖x‖ ^ (1/3:ℝ) + ‖y‖ ^ (1/3:ℝ))
      ≤ log (2 * M ^ (1/3:ℝ)) := by
        apply log_le_log (by positivity)
        rw [two_mul]
        exact add_le_add (rpow_le_rpow (norm_nonneg _) hx (by norm_num))
          (rpow_le_rpow (norm_nonneg _) hy (by norm_num))
    _ = _ := by
        rw [log_mul (by norm_num) (by positivity),log_rpow hm]
        unfold M
        rw [log_mul (by norm_num) (by positivity),log_exp]
        ring

lemma arch_point (hi : i^2 = -1) (hw : hex.Root w) (b : Bool) :
    six.arch (s.lhs b (embG i hi) w) (s.rhs b (embG i hi) w) ≤ s.cap := by
  obtain ⟨hx,hy,hz⟩ := s.maximum hi hw
  apply s.cap_aux
  · cases b
    · exact hy
    · exact hx
  · cases b
    · exact hz
    · simpa [rhs] using hz
  exact (s.incident b _ hw (embG_ne_zero _ hi s.hd0) (embG_ne_zero _ hi s.he0)).1

private lemma arch_swap (x y : ℂ) : six.arch x y = six.arch y x := by
  unfold arch
  rw [add_comm]

set_option maxHeartbeats 1500000 in
theorem at_height (global : Global Shape.Local)
    (hc : six.Valid 11 0.4619) (he : six.expense 2 ≤ 3.696) (b : Bool) :
    0.4619*s.level b - (log 2 + log 3/2) ≤ s.cap + 3.696 := by
  obtain ⟨w,hw⟩ := hex.exists_root Qbar
  obtain ⟨i,hi⟩ := square.exists_root Qbar
  have hi' : i^2 = -1 := eq_neg_of_add_eq_zero_left (by simpa [Root,Shape.e] using hi)
  have h := orientedBound hw (show Fintype.card Ix = 4 by norm_num [Ix]) global (s.family hi' hw b) (s.price_sum b)
    (show 9 ≤ s.cap from le_max_left _ _) ?_ ?_
  · exact h.trans (add_le_add_right he _)
  · intro σ j
    rw [(s.transportUV σ b hi' w j).1,(s.transportUV σ b hi' w j).2]
    have hiσ : (σ i)^2 = -1 := by rw [← map_pow,hi',map_neg,map_one]
    have ha := s.arch_point (turn_sq hiσ j.1) (spin_root (hw.map σ) j.2) b
    unfold U V
    split
    · exact ha
    · rw [arch_swap]
      exact ha
  · intro p σ
    have hiσ : (σ i)^2 = -1 := by rw [← map_pow,hi',map_neg,map_one]
    obtain ⟨u,hu,le⟩ := s.finite hc hiσ (hw.map σ) b
    refine ⟨u,fun j => ?_,le⟩
    rw [(s.transportUV σ b hi' w j).1,(s.transportUV σ b hi' w j).2]
    exact hu j

private lemma to_range {z k : ℕ} (hz : 0 < z) (h : log (z:ℝ) < k * log 2) :
    z < 2^k := by
  rw [← log_pow] at h
  exact_mod_cast (log_lt_log_iff (by exact_mod_cast hz) (by positivity)).mp h

theorem bounds (global : Global Shape.Local) (hc : six.Valid 11 0.4619)
    (he : six.expense 2 ≤ 3.696) :
    gN s.d ^ s.r < 2^138 ∧ gN s.e ^ s.r < 2^264 := by
  have h : 0.4619*s.height - (log 2 + log 3/2) ≤ s.cap + 3.696 := by
    unfold height
    rcases le_total (s.level true) (s.level false) with le|le
    · rw [max_eq_right le]; exact s.at_height global hc he false
    · rw [max_eq_left le]; exact s.at_height global hc he true
  have hmax : s.height < 66 * log 2 := by
    unfold cap at h
    rcases max_choice (9:ℝ) (log 2 + (log 2 + s.height)/3) with hh|hh <;>
      rw [hh] at h <;> linarith only [h,log_two_gt_d9,log_two_lt_d9,log_three_lt_d9]
  have hd := (le_max_left (s.level true) (s.level false)).trans_lt hmax
  have hw := (le_max_right (s.level true) (s.level false)).trans_lt hmax
  rw [← gN_pow,← gN_pow]
  constructor
  · apply to_range (gN_pos_iff.mpr (pow_ne_zero _ s.hd0))
    simp only [level,↓reduceIte] at hd
    have hk : (s.k:ℝ)*log 3 ≤ log 3 :=
      mul_le_of_le_one_left (by linarith [log_three_gt_d9]) (by exact_mod_cast s.hk)
    norm_num
    linarith only [hd,hk,log_two_gt_d9,log_three_lt_d9]
  · apply to_range (gN_pos_iff.mpr (pow_ne_zero _ s.he0))
    simp only [level,Bool.false_eq_true,↓reduceIte] at hw
    norm_num
    linarith only [hw]

end CubesThirteen.Data
