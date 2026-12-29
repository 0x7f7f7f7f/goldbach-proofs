import Conjectures.TriangleLogSaving.Zn06.Remote
import Conjectures.TriangleLogSaving.Zn06.Transport

noncomputable section
open MeasureTheory Filter ZE GridStability ZetaWindow
open scoped Topology Real
namespace OneSide

def remainder (a q : ℝ) (P : ℂ → ℂ) (s : ℂ) := spec a q s * (P s - 1)

lemma trace_spec {δ : ℝ} (hδ : 0 < δ) (hd : δ ≤ 1) {n : ℕ} (hn : n ≠ 0) :
    ∀ᶠ u : ℝ in atTop, ∀ a T q : ℝ, 3 ≤ a → T = u^n → a*u = T →
      (1+2*δ)*T ≤ |q| → ∀ P, Low T P →
      Trace (remainder a q P) (1/T^3) ∧ ‖spec a q 0‖ * ang ≤ (6/a)^2 := by
  have ht := tendsto_pow_atTop (α := ℝ) hn
  filter_upwards [spec_remote hδ n 8,ht.eventually (Low.remote hδ hd),eventually_ge_atTop (1 : ℝ),
    ht.eventually (eventually_ge_atTop 512)] with u hs hb hu ht a T q ha he hm hq P hp
  rw [← he] at ht hb
  have ha' : 0 < a := by linarith
  have ht' : 0 < T := by linarith
  have hcomp (z : ℂ) : |z.im| ≤ (1+δ)*T → δ*T ≤ |z.im-q| := by
    intro hz
    rw [abs_sub_comm]
    linarith [abs_sub_abs_le_abs_sub q z.im]
  specialize hs a T q ha he hm
  refine ⟨⟨fun z hz => (spec_an ha' q z).mul ((hp.reg _ hz).sub analyticAt_const),
    fun z hz => ?_⟩,?_⟩
  · rw [le_div_iff₀ (by positivity),remainder,norm_mul]
    rcases le_total ((1+δ)*T) |z.im| with hy|hy
    · exact le_trans (by gcongr; exact spec_bd ha q z hz) (hb P hp z hz hy)
    have h₁ : ‖P z-1‖ ≤ 2 := by
      apply (norm_sub_le _ _).trans
      rw [norm_one]
      linarith [hp.le z (by linarith)]
    have h₂ : 1+‖z‖ ≤ 4*T := by nlinarith [cnorm z]
    calc
      _ ≤ ‖spec a q z‖ * 2 * (4*T)^4 * T^3 := by gcongr
      _ = ‖spec a q z‖ * (512*T^7) := by ring
      _ ≤ ‖spec a q z‖ * T^8 := by rw [show T^8 = T*T^7 from by ring]; gcongr
      _ ≤ _ := hs z hz (hcomp z hy)
  · have h₁ := hs 0 (by norm_num) (hcomp 0 (by simp; positivity))
    have h₂ : ang ≤ 36 := by unfold ang; linarith [Real.pi_lt_four]
    have h₃ : a^2 ≤ T^8 :=
      (show a^2 ≤ T^2 by gcongr; nlinarith).trans (pow_le_pow_right₀ (by linarith) (by decide))
    rw [div_pow,le_div_iff₀ (by positivity),mul_right_comm]
    have hh := (mul_le_mul_of_nonneg_left h₃ (norm_nonneg (spec a q 0))).trans h₁
    exact (mul_le_mul hh h₂ ang_pos.le zero_le_one).trans (by norm_num)

set_option maxHeartbeats 700000 in
lemma offband_at {T a L D q : ℝ} {f : ℝ → ℝ} {P : ℂ → ℂ}
    (hT : 512 ≤ T) (ha : 7 ≤ a) (hat : a ≤ T) (hl : 2 ≤ L)
    (hd : ∀ x, |deriv cut x| ≤ D)
    (hb : 6 * (‖1-center q‖ + D*a) + 1 ≤ 7/a*L)
    (hp : Low T P) (hr : Trace (remainder a q P) (1/T^3))
    (hc : ‖spec a q 0‖ * ang ≤ (6/a)^2)
    (hf : fast 2 f) (hm : prob f) (hs : ∀ x, x < 0 → f x = 0)
    (hk : ∀ s, ZE.zero s → T < |s.im| → kills f s) :
    ‖avg f (pulse a q) 0‖ ≤ 1804*(7/a)^2 + 720*(7/a)*Real.log L * ((∫ x, paid f x)-1) := by
  have ht : 0 < T := by linarith
  have ha' : 0 < a := by linarith
  let E := remainder a q P
  let U := fun x => pulse a q x + invLine E 0 x
  let F := spec a q * P
  have fe : F = fun z => spec a q z + E z := by
    funext z
    simp only [F,E,Pi.mul_apply,remainder]
    ring
  have pp (b : ℝ) (h : |b| ≤ 2) : Pair b F U := by
    rw [fe]
    exact (spec_pair ha' q b).add (hr.pair h)
  have hd' : 4 * (1/T^3) * π ≤ (1/a)^2 := by
    calc
      _ ≤ (1/T)^2 := by field_simp; linarith [Real.pi_lt_four]
      _ ≤ _ := by gcongr
  have hu := (pulse_probe hd (by linarith) hc).add
    (hr.probe (by positivity) (by positivity) hd' ((div_le_one ha').mpr (by linarith)))
      (by positivity) (by positivity)
  rw [show 6/a+1/a = 7/a by ring] at hu
  have hv : Target (pulse a q) U (7/a) := by
    refine ⟨select_cont _ _,pulse_cap _ _,fun x hx => ?_,fun x hx => ?_⟩
    · apply select_vanish ha'
      have hh : 1/2 ≤ Real.log 2 := by
        linarith [Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2)]
      apply lt_of_lt_of_le _ (le_abs_self x)
      rw [div_lt_iff₀ ha']
      nlinarith
    · simp only [U,add_sub_cancel_left]
      have ht := (hr.both x).1
      rw [abs_of_nonneg hx] at ht
      apply ht.trans
      apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
      refine le_trans ?_ (hd'.trans (show (1/a)^2 ≤ (7/a)^2 by gcongr; norm_num))
      nlinarith [show 0 < 1/T^3*π by positivity]
  have hg : AnalyticOnNhd ℂ F band := by
    intro z hz
    change |z.re-1/2| < 1 at hz
    exact (spec_an ha' q z).mul (hp.reg _ (by rw [abs_lt]; constructor <;> linarith [abs_lt.mp hz]))
  have ho (z : ℂ) (hz : ZE.zero z) (hzi : |z.im| ≤ T) : analyticOrderAt xi z ≤ analyticOrderAt F z := by
    have hv : |z.re| < 3 := by rw [abs_lt]; constructor <;> linarith [hz.1,hz.2.1]
    rw [show F = spec a q * P from rfl,analyticOrderAt_mul (spec_an ha' _ _) (hp.reg _ hv)]
    exact le_add_left (hp.vanish _ hz hzi)
  have hw : ∃ C : ℝ, 0 < C ∧ ∀ z : ℂ, |z.re-1/2| ≤ 19/20 → ‖F z‖ ≤ C := by
    refine ⟨6,by norm_num,fun z hz => ?_⟩
    have he : |z.re| ≤ 2 := by rw [abs_le]; constructor <;> linarith [abs_le.mp hz]
    rw [show F = spec a q * P from rfl,Pi.mul_apply,norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (hp.le _ (by linarith))).trans
      (spec_bd (by linarith) q z he)
  have p := pp (5/4) (by norm_num)
  have r := pp (-1/4) (by norm_num)
  exact extract hu hv (by positivity) ((div_le_one ha').mpr ha) hl hb hf hm hs p r
    (transport hf hs hk hg ho hw hu.cont hu.base p r)

end OneSide
