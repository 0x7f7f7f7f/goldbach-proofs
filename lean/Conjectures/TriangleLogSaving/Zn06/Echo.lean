import Conjectures.TriangleLogSaving.Zn06.Slices
import Conjectures.TriangleLogSaving.Zn06.Translate

noncomputable section
open MeasureTheory Filter ZE Finset
open scoped Topology
namespace OneSide

def cover (T x : ℝ) := min (Real.exp (-x/2)) (T^3*Real.exp (-(5/2)*x))

lemma cover_pos {T : ℝ} (ht : 0 < T) (x : ℝ) : 0 < cover T x := by unfold cover; positivity

lemma cover_form {T : ℝ} (_ht : 0 < T) (x : ℝ) :
    cover T x = min (1:ℝ) (T^3 * Real.exp (-(2*x))) * Real.exp (-x/2) := by
  have h (p q : ℝ) : min p q * Real.exp (-x/2) = min (p * Real.exp (-x/2)) (q * Real.exp (-x/2)) :=
    (show Monotone (fun z => z * Real.exp (-x/2)) from
      fun _ _ hh => mul_le_mul_of_nonneg_right hh (Real.exp_pos _).le).map_min
  rw [cover,h,one_mul,mul_assoc,← Real.exp_add]
  ring_nf

lemma cover_short {T : ℝ} (ht : 1 ≤ T) {x : ℝ} (hx : x ≤ Real.log T) :
    cover T x = Real.exp (-x/2) := by
  have hp : 0 < T := by linarith
  rw [cover_form hp,min_eq_left,one_mul]
  rw [Real.exp_neg,← div_eq_mul_inv,le_div_iff₀ (Real.exp_pos _),one_mul,two_mul,Real.exp_add]
  have he : Real.exp x ≤ T := (Real.exp_le_exp.mpr hx).trans_eq (Real.exp_log hp)
  exact (mul_le_mul he he (Real.exp_pos _).le hp.le).trans (by rw [← sq]; gcongr; norm_num)

variable {δ T u a A : ℝ} {n : ℕ} {v : ℝ → ℝ}

lemma echo_cont (hv : Box v (2/a)) : Continuous (echo v) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  let N := ⌈Real.exp (x+1+2/a)⌉₊
  have hc : Continuous (fun y : ℝ => -∑ i ∈ range N, altRow (etaTerm v y) i) := by
    have := hv.cont
    unfold altRow etaTerm
    fun_prop
  apply hc.continuousAt.congr
  filter_upwards [gt_mem_nhds (lt_add_one x)] with y hy
  unfold echo alt
  exact congrArg Neg.neg (tsum_eq_sum (hv.slice y |>.finite (N := N)
    ((Real.exp_le_exp.mpr (by linarith : y+2/a ≤ x+1+2/a)).trans (Nat.le_ceil _)))).symm

lemma echo_zero (hv : Box v (2/a)) (ha : 16 ≤ a) {x : ℝ} (hx : x < 1/4) : echo v x = 0 := by
  have hp : 0 < a := by linarith
  have hh (i : ℕ) : altRow (etaTerm v x) i = 0 := by
    have hl : 1/2 ≤ Real.log (i+2) := by
      refine le_trans ?_ (Real.log_le_log (by norm_num : (0:ℝ) < 2) (by simp))
      linarith [Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2)]
    have hs : 2/a < |x-Real.log (i+2)| := by
      have he : 2/a ≤ 1/8 := (div_le_iff₀ hp).mpr (by linarith)
      linarith [neg_le_abs (x-Real.log (i+2))]
    simp [altRow,etaTerm,hv.supp _ hs]
  simp [echo,alt,hh]

private lemma direct_echo (h : Size δ T u a n) (hv : Ripple T a A v) (hA : 0 ≤ A)
    {x : ℝ} (hx : x ≤ Real.log T) :
    |echo v x| ≤ 12*Real.exp 11 * A * u * cover T x := by
  have ha := h.ap
  have hu : 1 ≤ u := by linarith [h.big]
  have hj := hv.box.slice x
  have hb (t : ℝ) (ht : 2 ≤ t) (hn : etaTerm v x t ≠ 0) :
      |etaTerm v x t| ≤ Real.exp 11 * A * Real.exp (-x/2) := by
    have hh : |x-Real.log t| ≤ 2/a := le_of_not_gt fun hg =>
      hn (by simp [etaTerm,hv.box.supp _ hg])
    have he : -Real.log t/2 ≤ 11 + -x/2 := by
      have h₁ := (div_le_one ha).mpr (show 2 ≤ a by linarith [h.big,h.le])
      linarith [abs_le.mp hh]
    rw [etaTerm,abs_mul,abs_of_pos (Real.exp_pos _),mul_right_comm (Real.exp _),← Real.exp_add]
    exact mul_le_mul (Real.exp_le_exp.mpr he) (hv.cap _) (abs_nonneg _) (Real.exp_pos _).le
  have hc : 4+8*Real.exp x/a ≤ 12*u := by
    have he := Real.exp_le_exp.mpr hx
    rw [Real.exp_log h.tp,← h.rel] at he
    have hn : 8*Real.exp x/a ≤ 8*u := (div_le_iff₀ ha).mpr (by linarith)
    linarith
  rw [echo,abs_neg,cover_short (by linarith [h.ut]) hx]
  apply (hj.bound (by linarith [h.big,h.le]) (by norm_num) (by positivity) hb).trans
  exact (mul_le_mul_of_nonneg_right hc (by positivity)).trans_eq (by ring)

private lemma short_vanish (h : Size δ T u a n) (hv : Box v (2/a)) {x : ℝ}
    (hx : Real.log T ≤ x) {t : ℝ} (ht : 2 ≤ t) (ht' : t ≤ 4) : etaTerm v x t = 0 := by
  have ha := h.ap
  have hh : 2/a ≤ 1/2 := (div_le_iff₀ ha).mpr (by linarith [h.big,h.le])
  have ht0 : 0 < t := by linarith
  have hz := Real.log_le_log (show 0 < 4*t by positivity) (show 4*t ≤ T by linarith [h.big,h.ut])
  rw [Real.log_mul (by norm_num) ht0.ne'] at hz
  have hl : 3/4 ≤ Real.log 4 := by
    linarith [Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 4)]
  have hg : 2/a < |x-Real.log t| := by linarith [le_abs_self (x-Real.log t)]
  simp [etaTerm,hv.supp _ hg]

set_option maxHeartbeats 700000 in
lemma echo_bound (h : Size δ T u a n) (hv : Ripple T a A v) (hA : 0 ≤ A) (x : ℝ) :
    |echo v x| ≤ 12*Real.exp 11 * A * u * cover T x := by
  rcases le_total x (Real.log T) with hx|hx
  · exact direct_echo h hv hA hx
  let f := etaTerm v x
  have hj := hv.box.slice x
  have he (t : ℝ) (ht : 2 ≤ t) (ht' : t ≤ 4) : f t = 0 := short_vanish h hv.box hx ht ht'
  have h₁ : jumpD f 2 = 0 := by simp only [jumpD,he 2 (by norm_num) (by norm_num),
    he (2+1) (by norm_num) (by norm_num),sub_zero]
  have h₂ : jumpD (jumpD f) 2 = 0 := by
    simp only [jumpD,he 2 (by norm_num) (by norm_num),he (2+1) (by norm_num) (by norm_num),
      he (2+1+1) (by norm_num) (by norm_num),sub_zero]
  have h₃ : alt (jumpD (jumpD (jumpD f))) = -8 * alt f := by
    rw [alt_step hj.jump.jump h₂,alt_step hj.jump h₁,alt_step hj (he 2 le_rfl (by norm_num))]
    ring
  have ha := h.ap
  have ht := h.tp
  have hu := h.up
  have hb (t : ℝ) (ht' : 2 ≤ t) (hn : jumpD (jumpD (jumpD f)) t ≠ 0) :
      |jumpD (jumpD (jumpD f)) t| ≤ A*T^3*Real.exp 11*Real.exp (-(7/2)*x) := by
    obtain ⟨p,hp,hp',hx'⟩ := hj.jump.jump.jump t ht' hn
    have ht0 : 0 < t := by linarith
    have hh := Real.log_le_log (by linarith : 0 < p) (by linarith : p ≤ 3*t)
    rw [Real.log_mul (by norm_num) ht0.ne'] at hh
    have hl : x ≤ Real.log t+3 := by
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 3),
        abs_le.mp hx',(div_le_one ha).mpr (show 2 ≤ a by linarith [h.big,h.le])]
    apply (hv.third_diff x ht0).trans
    rw [mul_assoc (A*T^3),← Real.exp_add]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by positivity)
  have hc : 4+8*Real.exp x/a ≤ 12*u*Real.exp x/T := by
    have hx' : T ≤ Real.exp x := (Real.exp_log ht).symm.trans_le (Real.exp_le_exp.mpr hx)
    have hl : a ≤ Real.exp x := h.atT.trans hx'
    rw [← h.rel]
    field_simp
    linarith
  have hi := hj.jump.jump.jump.bound (by linarith [h.big,h.le]) (by norm_num) (by positivity) hb
  rw [h₃,abs_mul] at hi
  have he' : |echo v x| ≤ |(-8:ℝ)| * |alt f| := by
    rw [echo,abs_neg]
    exact le_mul_of_one_le_left (abs_nonneg _) (by norm_num)
  apply (he'.trans hi).trans
  apply (mul_le_mul_of_nonneg_right hc (by positivity)).trans
  rw [show Real.exp (-(7/2)*x) = Real.exp (-(5/2)*x) / Real.exp x by
    rw [← Real.exp_sub]; congr 1; ring]
  have hm : 1/T * (T^3*Real.exp (-(5/2)*x)) ≤ cover T x := by
    apply le_min
    · have hh : T^2 ≤ Real.exp (2*x) := by
        rw [two_mul,Real.exp_add,← sq]
        exact pow_le_pow_left₀ ht.le ((Real.exp_log ht).symm.trans_le (Real.exp_le_exp.mpr hx)) _
      rw [show 1/T * (T^3 * Real.exp (-(5/2)*x)) = T^2*Real.exp (-(5/2)*x) by field_simp]
      apply (mul_le_mul_of_nonneg_right hh (Real.exp_pos _).le).trans_eq
      rw [← Real.exp_add]; congr 1; ring
    exact mul_le_of_le_one_left (by positivity) ((div_le_one ht).mpr (by linarith [h.big,h.ut]))
  apply le_trans _ (mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ 12*Real.exp 11*A*u))
  exact le_of_eq (by field_simp)

end OneSide
