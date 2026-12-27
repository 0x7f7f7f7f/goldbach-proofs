import Conjectures.GaussianBeal.CubesEleven.Sum

noncomputable section
namespace CubesEleven.Data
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

def overhead (b : Bool) := if b then (0.722:ℝ) else 0.579
def cap (b : Bool) := max 9 (overhead b + s.height/3)
def bill (b : Bool) := if b then (3.002:ℝ) else 3.696

private lemma cube_root {x : ℝ} (hx : 0 ≤ x) : (x^(1/3:ℝ))^3 = x := by
  rw [← rpow_mul_natCast hx]
  norm_num

private lemma rt_le {x M c : ℝ} (hx : 0 ≤ x) (hm : 0 ≤ M) (hc : 0 ≤ c)
    (h : x ≤ c^3*M) : x ^ (1/3:ℝ) ≤ c * M ^ (1/3:ℝ) := by
  apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : 3 ≠ 0)).mp
  rw [mul_pow,cube_root hx,cube_root hm]
  exact h

private lemma combined {x z M : ℝ} (hx : 0 ≤ x) (hz : 0 ≤ z) (hm : 0 < M)
    (a : x ≤ 2*M) (b : z ≤ 2*M) (prod : x*z ≤ M^2) :
    x ^ (1/3:ℝ) + z ^ (1/3:ℝ) ≤ 2.055 * M ^ (1/3:ℝ) := by
  let C := M ^ (1/3:ℝ)
  have hc : 0 < C := by unfold C; positivity
  have dx : x ^ (1/3:ℝ) ≤ 1.26*C := rt_le hx hm.le (by norm_num) (by linarith)
  have dz : z ^ (1/3:ℝ) ≤ 1.26*C := rt_le hz hm.le (by norm_num) (by linarith)
  have dp : x ^ (1/3:ℝ) * z ^ (1/3:ℝ) ≤ C^2 := by
    apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : 3 ≠ 0)).mp
    rw [mul_pow,cube_root hx,cube_root hz,pow_right_comm]
    unfold C
    rw [cube_root hm.le]
    exact prod
  change _ ≤ 2.055*C
  apply le_of_mul_le_mul_left _ hc
  nlinarith only [dp,mul_nonneg (sub_nonneg.mpr dx) (sub_nonneg.mpr dz),sq_nonneg C]

private lemma boundZ {x y z M : ℝ} (hm : 0 < M)
    (hy : y ≤ M/3) (prod : x*z ≤ M^2) (tri : z ≤ y+x) :
    z ≤ 1.2*M := by
  by_contra! big
  have zz : 0 < z := by linarith
  have xx : 0.86*M < x := by linarith
  nlinarith only [prod,mul_lt_mul_of_pos_right xx zz,
    mul_lt_mul_of_pos_left big hm,sq_nonneg M]

private lemma log_upper {x y M c a : ℝ} (hx : 0 < x) (hy : 0 ≤ y) (hm : 0 < M)
    (hc : 0 < c) (ha : log 2 + (c/2-1) ≤ a)
    (h : x^(1/3:ℝ) + y^(1/3:ℝ) ≤ c * M^(1/3:ℝ)) :
    log (x^(1/3:ℝ) + y^(1/3:ℝ)) ≤ a + log M/3 := by
  have b := log_le_sub_one_of_pos (show 0 < c/2 by positivity)
  rw [log_div hc.ne' (by norm_num)] at b
  apply (log_le_log (by positivity) h).trans
  rw [log_mul hc.ne' (by positivity),log_rpow hm]
  linarith

private lemma cap_Y (hi : i^2 = -1) (hw : hex.Root w) :
    let f := embG i hi
    six.arch (s.X f w) (-s.Z f w) ≤ s.cap true := by
  let f := embG i hi
  have hp : ‖s.X f w‖ * ‖s.Z f w‖ ≤ (exp s.height)^2 := by
    rw [show ‖s.X f w‖ * ‖s.Z f w‖ = _ from s.magXZ hi hw]
    apply pow_le_pow_left₀ (exp_pos _).le _ _
    exact exp_le_exp.mpr (le_max_right _ _)
  obtain ⟨hx,_,hz⟩ := s.maximum hi hw
  have hn : 0 < ‖s.X f w‖ := norm_pos_iff.mpr (s.XZ_ne f hw (embG_ne_zero _ hi s.he0)).1
  apply le_trans _ (le_max_right _ _)
  rw [arch,norm_neg,show (2:ℝ)/six.d = 1/3 by norm_num [Fiber.d,Fiber.k,Fiber.s,n]]
  have h0 := combined (norm_nonneg _) (norm_nonneg _) (exp_pos _) hx hz hp
  have h := log_upper hn (norm_nonneg _) (exp_pos _) (by norm_num : (0:ℝ)<2.055)
    (show log 2 + (2.055/2-1) ≤ 0.722 by linarith [log_two_lt_d9]) h0
  rw [log_exp] at h
  exact h

private lemma cap_X (hi : i^2 = -1) (hw : hex.Root w)
    (gap : s.level true + log 3 ≤ s.height) :
    let f := embG i hi
    six.arch (s.Y f w) (s.Z f w) ≤ s.cap false := by
  let f := embG i hi
  have hp : ‖s.X f w‖ * ‖s.Z f w‖ ≤ (exp s.height)^2 := by
    rw [show ‖s.X f w‖ * ‖s.Z f w‖ = _ from s.magXZ hi hw]
    apply pow_le_pow_left₀ (exp_pos _).le _ _
    exact exp_le_exp.mpr (le_max_right _ _)
  have hy : ‖s.Y f w‖ ≤ exp s.height / 3 := by
    have h := exp_le_exp.mpr gap
    rw [exp_add,exp_log (by norm_num)] at h
    rw [show ‖s.Y f w‖ = _ from s.magY hi hw]
    exact (le_div_iff₀ (by norm_num : (0:ℝ) < 3)).mpr h
  have hz := boundZ (exp_pos _) hy hp (show ‖s.Z f w‖ ≤ ‖s.Y f w‖ + ‖s.X f w‖ from norm_sub_le _ _)
  have hn := norm_pos_iff.mpr (s.Y_ne f hw (embG_ne_zero _ hi s.hd0))
  have rt : ‖s.Y f w‖ ^ (1/3:ℝ) + ‖s.Z f w‖ ^ (1/3:ℝ) ≤ 1.77 * (exp s.height) ^ (1/3:ℝ) := by
    have em := exp_pos s.height
    have ay := rt_le hn.le em.le (by norm_num : (0:ℝ) ≤ 0.7) (by linarith)
    have az := rt_le (norm_nonneg (s.Z f w)) em.le (by norm_num : (0:ℝ) ≤ 1.07) (by linarith)
    linarith only [ay,az]
  apply le_trans _ (le_max_right _ _)
  rw [arch,show (2:ℝ)/six.d = 1/3 by norm_num [Fiber.d,Fiber.k,Fiber.s,n]]
  have h := log_upper hn (norm_nonneg _) (exp_pos _) (by norm_num : (0:ℝ)<1.77)
    (show log 2 + (1.77/2-1) ≤ 0.579 by linarith [log_two_lt_d9]) rt
  rw [log_exp] at h
  exact h

lemma arch_point (hi : i^2 = -1) (hw : hex.Root w) (b : Bool)
    (gap : b = false → s.level true + log 3 ≤ s.height) :
    six.arch (s.lhs b (embG i hi) w) (s.rhs b (embG i hi) w) ≤ s.cap b := by
  cases b
  · exact s.cap_X hi hw (gap rfl)
  · exact s.cap_Y hi hw

private lemma arch_swap (x y : ℂ) : six.arch x y = six.arch y x := by
  unfold arch
  rw [add_comm]

set_option maxHeartbeats 1500000 in
theorem at_height (global : Global Shape.Local)
    (hc : six.Valid 11 0.4619) (hn : six.Valid 9 0.459)
    (he : six.expense 2 ≤ 3.696) (h1 : six.expense 1 ≤ 3.002) (b : Bool)
    (gap : b = false → s.level true + log 3 ≤ s.height) :
    0.4619*s.level b - (log 2 + cost3 s.k * log 3) ≤ s.cap b + bill b := by
  obtain ⟨w,hw⟩ := hex.exists_root Qbar
  obtain ⟨i,hi⟩ := square.exists_root Qbar
  have hi' : i^2 = -1 := eq_neg_of_add_eq_zero_left (by simpa [Root,Shape.e] using hi)
  obtain ⟨rep,hrep⟩ := s.samples (w:=w) hi' b
  have h := polarBound hw (count b) rep (Fintype.card_fin _) hrep global (s.family hi' hw b)
    (s.price_sum b) (show 9 ≤ s.cap b from le_max_left _ _) ?_ ?_
  · exact h.trans (add_le_add_right (show six.expense (count b) ≤ bill b by
      cases b; exact he; exact h1) _)
  · intro σ j
    rw [(s.transportUV σ b hi' w j).1,(s.transportUV σ b hi' w j).2]
    have hiσ : (σ i)^2 = -1 := by rw [← map_pow,hi',map_neg,map_one]
    have ha := s.arch_point (turn_sq hiσ j.1) (spin_root (hw.map σ) j.2) b gap
    unfold U V
    split
    · exact ha
    · rw [arch_swap]
      exact ha
  · intro p σ
    have hiσ : (σ i)^2 = -1 := by rw [← map_pow,hi',map_neg,map_one]
    obtain ⟨u,hu,le⟩ := s.finite hc hn hiσ (hw.map σ) b
    refine ⟨u,fun j => ?_,le⟩
    rw [(s.transportUV σ b hi' w j).1,(s.transportUV σ b hi' w j).2]
    exact hu j

private lemma to_range {z k : ℕ} (hz : 0 < z) (h : log (z:ℝ) < k * log 2) :
    z < 2^k := by
  rw [← log_pow] at h
  exact_mod_cast (log_lt_log_iff (by exact_mod_cast hz) (by positivity)).mp h

set_option maxHeartbeats 2500000 in
theorem bounds (global : Global Shape.Local) (hc : six.Valid 11 0.4619)
    (hn : six.Valid 9 0.459) (he : six.expense 2 ≤ 3.696) (h1 : six.expense 1 ≤ 3.002) :
    gN s.d ^ s.r < 2^(if s.k = 0 then 122 else 115) ∧
      gN s.e ^ s.r < 2^(if s.k = 0 then 248 else 240) := by
  have hd := s.at_height global hc hn he h1 true (by simp)
  change 0.4619 * s.level true - (log 2 + cost3 s.k * log 3) ≤
    max 9 (0.722 + s.height / 3) + 3.002 at hd
  have casesk : s.k = 0 ∨ s.k = 1 := by have := s.hk; omega
  have hmax : s.height < (if s.k = 0 then (62:ℝ) else 57)*log 2 := by
    by_contra! large
    have gap : s.level true + log 3 ≤ s.height := by
      rcases max_choice (9:ℝ) (0.722 + s.height / 3) with g|g <;>
        rw [g] at hd <;> rcases casesk with e|e <;> norm_num [cost3,e] at hd large <;>
        linarith only [hd,large,log_two_gt_d9,log_two_lt_d9,log_three_lt_d9]
    have hh : s.height = s.level false := by
      apply max_eq_right
      by_contra! low
      have hhi : s.height = s.level true := max_eq_left low.le
      linarith [log_three_gt_d9]
    have h := s.at_height global hc hn he h1 false (fun _ => gap)
    change 0.4619 * s.level false - (log 2 + cost3 s.k * log 3) ≤
      max 9 (0.579 + s.height / 3) + 3.696 at h
    rw [← hh] at h
    rcases max_choice (9:ℝ) (0.579 + s.height / 3) with g|g <;>
      rw [g] at h <;> rcases casesk with e|e <;> norm_num [cost3,e] at h large <;>
      linarith only [h,large,log_two_gt_d9,log_two_lt_d9,log_three_lt_d9]
  have hw := (le_max_right (s.level true) (s.level false)).trans_lt hmax
  rw [← gN_pow,← gN_pow]
  constructor
  · apply to_range (gN_pos_iff.mpr (pow_ne_zero _ s.hd0))
    rcases max_choice (9:ℝ) (0.722 + s.height / 3) with g|g <;>
      rw [g] at hd <;> rcases casesk with e|e <;> norm_num [level,cost3,e] at hd hmax ⊢ <;>
      linarith only [hd,hmax,log_two_gt_d9,log_two_lt_d9,log_three_lt_d9]
  · apply to_range (gN_pos_iff.mpr (pow_ne_zero _ s.he0))
    rcases casesk with e|e <;> norm_num [level,e] at hw ⊢ <;>
      linarith only [hw,log_two_gt_d9]

end CubesEleven.Data
