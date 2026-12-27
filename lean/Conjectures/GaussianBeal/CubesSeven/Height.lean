import Conjectures.GaussianBeal.CubesSeven.Sum
import Conjectures.GaussianBeal.CubesSeven.Separate

noncomputable section
namespace CubesSeven.Data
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

def cap := log 2 / 2 + (log 2 + s.height) / 6

lemma arch (hi : i^2 = -1) (hw : hex.Root w) (b : Bool) (x y : ℂ)
    (hx : x^2 = s.lhs b (embG i hi) w) (hy : y^2 = s.rhs b (embG i hi) w) :
    OrderTriple.termInfinity x y ≤ s.cap := by
  have h0 := (s.incident b _ hw (embG_ne_zero _ hi s.hd0) (embG_ne_zero _ hi s.he0)).1
  have xpos : x ≠ 0 := by
    intro he
    apply h0
    rw [← hx,he]
    norm_num
  have hn : 0 < ‖x‖^2 + ‖y‖^2 := by positivity
  apply (termInfinity_holder x y hn).trans
  have hm : (‖x‖^2 + ‖y‖^2)/2 ≤ 2*exp s.height := by
    rw [← norm_pow,← norm_pow,hx,hy]
    obtain ⟨u,v,z⟩ := s.maximum hi hw
    cases b <;> simp only [lhs,rhs,Bool.false_eq_true,↓reduceIte,norm_neg] <;> linarith
  have he := log_le_log (by positivity) hm
  rw [log_mul (by norm_num) (exp_pos _).ne',log_exp] at he
  unfold cap
  linarith

private lemma unsign {i w t : Qbar} {j : Bool} (h : CanSplit (turn i j) w t) :
    CanSplit i w t := by
  rcases h with h|h
  · left
    intro σ τ he
    have he' := h σ τ he
    cases j <;> simpa [turn] using he'
  · exact Or.inr h

set_option maxHeartbeats 1600000 in
lemma at_height (par : s.a.re*s.b.im ≠ s.a.im*s.b.re) (b : Bool) :
    0.2168*s.level b - (38/55 * log 2 + 19/55 * log 3) ≤
      s.cap + log 3 / 4 - 0.3028927 := by
  obtain ⟨w,hw⟩ := hex.exists_root Qbar
  obtain ⟨i,hi⟩ := square.exists_root Qbar
  have hi' : i^2 = -1 := eq_neg_of_add_eq_zero_left (by simpa [Root,Shape.e] using hi)
  choose x hx using fun j => IsAlgClosed.exists_pow_nat_eq (s.A b hi' w j) (show 0 < 2 by decide)
  choose y hy using fun j => IsAlgClosed.exists_pow_nat_eq (s.B b hi' w j) (show 0 < 2 by decide)
  have xx (j : J) : signedRoot x j ^ 2 = s.A b hi' w j.1 := (signedRoot_sq _ _).trans (hx _)
  rw [← (s.price_sum b).eq]
  refine comparison_PN i w (signedRoot x) (fun j => y j.1) s.cap (s.price b) hi' hw ?_ ?_
    (s.price_sum b).fin ?_ ?_
  · intro j
    have h : s.A b hi' w j.1 ≠ 0 ∧ s.B b hi' w j.1 ≠ 0 ∧ s.A b hi' w j.1 ≠ s.B b hi' w j.1 :=
      s.incident b _ (spin_root hw j.1.2) (embG_ne_zero _ (turn_sq hi' j.1.1) s.hd0)
        (embG_ne_zero _ _ s.he0)
    constructor
    · intro e
      apply h.1
      rw [← xx j,e]
      norm_num
    · intro e
      apply h.2.1
      rw [← hy j.1,e]
      norm_num
  · intro j u hu
    have eq : u^6 = s.A b hi' w j.1 / s.B b hi' w j.1 := by
      rw [show (6:ℕ)=3*2 by decide,pow_mul,hu,div_pow,xx,hy]
    obtain ⟨hne,hs⟩ := s.separate par (turn_sq hi' j.1.1) hw (spin_root hw j.1.2) b eq
    exact ⟨hne,unsign hs⟩
  · intro σ
    have hiσ : (σ i)^2 = -1 := by rw [← map_pow,hi',map_neg,map_one]
    rw [← nsmul_eq_mul,← Finset.card_univ,← Finset.sum_const]
    apply Finset.sum_le_sum
    intro j _
    apply s.arch (turn_sq hiσ j.1.1) (spin_root (hw.map σ) j.1.2) b
    · rw [← map_pow,xx]
      exact (s.transport σ b hi' w j.1).1
    · rw [← map_pow,hy]
      exact (s.transport σ b hi' w j.1).2
  · intro p σ
    have hiσ : (σ i)^2 = -1 := by rw [← map_pow,hi',map_neg,map_one]
    obtain ⟨d,hd,le⟩ := s.finite hiσ (hw.map σ) b (fun j => σ (x j)) (fun j => σ (y j))
      (fun j => by rw [← map_pow,hx]; exact (s.transport σ b hi' w j).1)
      (fun j => by rw [← map_pow,hy]; exact (s.transport σ b hi' w j).2)
    refine ⟨d,fun j => ?_,le⟩
    simpa only [signedRoot,apply_ite σ,map_neg] using hd j

private lemma to_range {z k : ℕ} (hz : 0 < z) (h : log (z:ℝ) < k * log 2) :
    z < 2^k := by
  rw [← log_pow] at h
  exact_mod_cast (log_lt_log_iff (by exact_mod_cast hz) (by positivity)).mp h

theorem bounds (par : s.a.re*s.b.im ≠ s.a.im*s.b.re) :
    gN s.d ^ s.r < 2^82 ∧ gN s.e ^ s.r < 2^154 := by
  have hmax : s.height < 38*log 2 := by
    obtain ⟨b,hb⟩ : ∃ b, s.height = s.level b := by
      rcases max_choice (s.level true) (s.level false) with h|h
      · exact ⟨true,h⟩
      · exact ⟨false,h⟩
    have h := s.at_height par b
    rw [← hb,cap] at h
    linarith only [h,log_two_gt_d9,log_two_lt_d9,log_three_lt_d9]
  have hd := (le_max_left (s.level true) (s.level false)).trans_lt hmax
  have he := (le_max_right (s.level true) (s.level false)).trans_lt hmax
  rw [← gN_pow,← gN_pow]
  constructor
  · apply to_range (gN_pos_iff.mpr (pow_ne_zero _ s.hd0))
    rcases (show s.k = 0 ∨ s.k = 1 by have := s.hk; omega) with h|h <;>
      norm_num [level,h] at hd ⊢ <;> linarith only [hd,log_two_gt_d9,log_three_lt_d9]
  · apply to_range (gN_pos_iff.mpr (pow_ne_zero _ s.he0))
    norm_num [level] at he ⊢
    linarith only [he,log_two_gt_d9]

end CubesSeven.Data
