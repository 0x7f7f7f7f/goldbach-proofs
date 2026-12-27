import Conjectures.Cuts.Refute69266663d2eec4c2cf117c18.Basic
import Conjectures.Cuts.Refute69266663d2eec4c2cf117c18.Counts.Kernel
import Conjectures.TriangleLogSaving.Pc04.MontgomeryUpper

noncomputable section
namespace Annulus
namespace Counts

section
/- A unit block retains the linear frequency factor and the decaying
error separately. The latter will be multiplied by a mean-zero transform. -/

open MeasureTheory Filter Finset ZeroWindows AM110Seed
open Conjectures.TriangleLogSaving.Pc04.MontgomeryUpper

def scaleX (T : ℝ) := Real.log T / 4

lemma band_eq (rh : RiemannHypothesis) {T : ℝ} (ht : 0 ≤ T)
    {G : Finset ℝ} (hg : Complete T G) : G = band rh T :=
  complete_unique (show complete T G from hg) (band_complete rh ht)

def block (G : Finset ℝ) (n : ℕ) := ∫ u in (n:ℝ)..(n+1), energy G u

lemma block_poisson (G : Finset ℝ) (n : ℕ) :
    block G n ≤ Real.exp 2 * (2 * poisson G (n+1)) := by
  have hu := unit_window G (n+1)
  rw [add_sub_cancel_right] at hu
  exact (intervalIntegral.integral_mono_interval le_rfl (by linarith : (n:ℝ) ≤ n+1)
    (by linarith : (n:ℝ)+1 ≤ n+1+1) (Filter.Eventually.of_forall (energy_nonneg G))
    ((energy_continuous G).intervalIntegrable _ _)).trans hu

private lemma block_error {T V : ℝ} (ht : 4 ≤ T) (hv : T ≤ V) (hv' : V ≤ 2*T) (n : ℕ) :
    V*(n+1) + V * Real.log (V+3)^2 / Real.exp (n+1) + Real.log (V+3)^2 ≤
      128*T*((n+1)+scaleX T^2/2^n) := by
  have hp : 0 < T := by linarith
  have hl := Real.log_pos (by linarith : 1 < T)
  have hw : 0 < V := hp.trans_le hv
  have hs : Real.log (V+3) ≤ 2*Real.log T := by
    rw [two_mul,← Real.log_mul hp.ne' hp.ne']
    exact Real.log_le_log (by positivity) (by nlinarith)
  have hsq : Real.log (V+3)^2 ≤ 4*Real.log T^2 := by
    nlinarith [Real.log_nonneg (by linarith : 1 ≤ V+3)]
  have hsmall : Real.log T^2 ≤ 4*T := by
    have h := Real.log_le_rpow_div hp.le (by norm_num : (0:ℝ) < 1/2)
    rw [← Real.sqrt_eq_rpow] at h
    nlinarith [Real.sq_sqrt hp.le,Real.sqrt_nonneg T]
  have he : (2:ℝ)^n ≤ Real.exp (n+1) := by
    calc
      _ ≤ Real.exp 1 ^ n := pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) _
      _ ≤ _ := by rw [← Real.exp_nat_mul,mul_one]; exact Real.exp_le_exp.mpr (by linarith)
  have hmain := mul_le_mul_of_nonneg_right hv' (show 0 ≤ (n:ℝ)+1 by positivity)
  have herr : V * Real.log (V+3)^2 / Real.exp (n+1) ≤ 8*T*Real.log T^2 / 2^n := by
    have hn : V * Real.log (V+3)^2 ≤ 8*T*Real.log T^2 :=
      (mul_le_mul hv' hsq (sq_nonneg _) (by positivity)).trans_eq (by ring)
    exact (div_le_div_of_nonneg_right hn (Real.exp_pos _).le).trans
      (div_le_div_of_nonneg_left (by positivity) (by positivity) he)
  have hsplit : 128*T*((n:ℝ)+1+scaleX T^2/2^n) =
      128*T*((n:ℝ)+1) + 8*T*Real.log T^2/2^n := by
    unfold scaleX
    ring
  rw [hsplit]
  linarith only [hp,hmain,herr,hsq,hsmall,show 0 ≤ T*(n:ℝ) by positivity]

theorem blocks (rh : RiemannHypothesis) :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 4 ≤ T → ∀ G : Finset ℝ, Complete T G →
      ∀ n : ℕ, (n:ℝ)+1 ≤ Real.log T →
        block G n ≤ C*T*((n+1)+scaleX T^2/2^n) := by
  obtain ⟨C,hc,h⟩ := montgomery_F_upper_general rh
  refine ⟨1024*Real.exp 2*C,by positivity,?_⟩
  intro T ht G hg n hn
  have hp : 0 < T := by linarith
  rw [band_eq rh hp.le hg]
  have h1 : 2 ≤ Real.exp (n+1) := by
    linarith [Real.add_one_le_exp (n+1), Nat.cast_nonneg (α := ℝ) n]
  have h2 := (Real.exp_le_exp.mpr hn).trans (Real.exp_log hp).le
  have hb (V : ℝ) (hv : T ≤ V) (hv' : V ≤ 2*T) :
      poisson (positiveOrdinates rh V) (n+1) ≤
        C * (128*T*((n+1)+scaleX T^2/2^n)) := by
    have hm := h (Real.exp (n+1)) V h1 (h2.trans hv) _ (positiveOrdinates_spec rh V)
    rw [Real.log_exp] at hm
    exact hm.trans (mul_le_mul_of_nonneg_left (block_error ht hv hv' n) hc.le)
  have hb' := (band_poisson rh hp.le (n+1)).trans (mul_le_mul_of_nonneg_left
    (add_le_add (hb (2*T) (by linarith) le_rfl) (hb T le_rfl (by linarith))) (by norm_num))
  refine (block_poisson _ _).trans ?_
  exact (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hb' (by norm_num : (0:ℝ) ≤ 2)) (Real.exp_pos 2).le).trans_eq
      (by ring)

def cap (X H : ℝ) (n : ℕ) := min (min H (X/(n+1))) ((n:ℝ)+1)

lemma cap_nonneg {X H : ℝ} (hx : 0 ≤ X) (hh : 0 ≤ H) (n : ℕ) : 0 ≤ cap X H n := by
  unfold cap
  positivity

private def bulk (X H : ℝ) (n : ℕ) := ((n:ℝ)+1) * min H (X/(n+1)) ^ 2

private lemma bulk_crude {X H : ℝ} (hx : 0 ≤ X) (hh : 0 ≤ H) (N : ℕ) :
    (∑ n ∈ range N, bulk X H n) ≤ ((N:ℝ)*H)^2 := by
  calc
    _ ≤ ∑ _n ∈ range N, (N:ℝ) * H^2 := by
      refine sum_le_sum fun n hn => ?_
      have hn' : (n:ℝ)+1 ≤ N := by exact_mod_cast mem_range.mp hn
      unfold bulk
      exact mul_le_mul hn' (pow_le_pow_left₀ (by positivity) (min_le_left _ _) 2)
        (sq_nonneg _) (Nat.cast_nonneg _)
    _ = _ := by rw [sum_const,card_range,nsmul_eq_mul]; ring

private lemma bulk_step {X H : ℝ} (hx : 0 ≤ X) (hh : 0 < H) (N : ℕ) :
    (∑ n ∈ range N, bulk X (2*H) n) ≤ (∑ n ∈ range N, bulk X H n) + 4*X^2 := by
  induction N with
  | zero => simp; positivity
  | succ N ih =>
    by_cases h : X/((N:ℝ)+1) ≤ H
    · have he : bulk X (2*H) N = bulk X H N := by
        rw [bulk,bulk,min_eq_right (by linarith : X/((N:ℝ)+1) ≤ 2*H),min_eq_right h]
      rw [sum_range_succ,sum_range_succ,he]
      linarith only [ih]
    · have he := (lt_div_iff₀ (by positivity : 0 < (N:ℝ)+1)).mp (lt_of_not_ge h)
      have hu : ((N+1:ℕ):ℝ)*(2*H) ≤ 2*X := by push_cast; linarith
      have hn : 0 ≤ ∑ n ∈ range (N+1), bulk X H n := by
        refine sum_nonneg fun n _ => ?_
        unfold bulk
        positivity
      refine (bulk_crude hx (show 0 ≤ 2*H by positivity) (N+1)).trans ?_
      exact (pow_le_pow_left₀ (by positivity) hu 2).trans (by linarith only [hn])

private lemma bulk_sum {X : ℝ} (hx : 0 ≤ X) (N j : ℕ) (hn : (N:ℝ) ≤ 3*X) :
    (∑ n ∈ range N, bulk X (2^j) n) ≤ (9+4*(j:ℝ))*X^2 := by
  induction j with
  | zero =>
    rw [pow_zero,Nat.cast_zero]
    refine (bulk_crude hx (by norm_num : (0:ℝ) ≤ 1) N).trans ?_
    nlinarith only [pow_le_pow_left₀ (Nat.cast_nonneg N) hn 2]
  | succ j ih =>
    rw [pow_succ',Nat.cast_succ]
    exact (bulk_step hx (by positivity) N).trans (by linarith only [ih])

private lemma decay_sum (N : ℕ) :
    (∑ n ∈ range N, ((n:ℝ)+1)^2 / 2^n) ≤ 12 := by
  have he : (∑ n ∈ range N, ((n:ℝ)+1)^2 / 2^n) =
      12 - (2*(N:ℝ)^2+8*N+12)/2^N := by
    induction N with
    | zero => norm_num
    | succ N ih => rw [sum_range_succ,ih,Nat.cast_succ,pow_succ]; ring
  rw [he]
  exact sub_le_self _ (by positivity)

lemma cap_sum {X : ℝ} (hx : 0 ≤ X) (N j : ℕ) (hn : (N:ℝ) ≤ 3*X) :
    (∑ n ∈ range N, cap X (2^j) n ^ 2 * (((n:ℝ)+1)+X^2/2^n)) ≤
      (21+4*(j:ℝ))*X^2 := by
  calc
    _ ≤ ∑ n ∈ range N, (bulk X (2^j) n + X^2 * (((n:ℝ)+1)^2 / 2^n)) := by
      refine sum_le_sum fun n _ => ?_
      have h₀ := cap_nonneg hx (by positivity : (0:ℝ) ≤ 2^j) n
      have h₁ : cap X (2^j) n ≤ min (2^j) (X/(n+1)) := min_le_left _ _
      have h₂ : cap X (2^j) n ≤ (n:ℝ)+1 := min_le_right _ _
      unfold bulk
      rw [mul_add,mul_comm _ ((n:ℝ)+1)]
      exact add_le_add (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h₀ h₁ 2) (by positivity))
        ((mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h₀ h₂ 2) (by positivity :
          0 ≤ X^2/2^n)).trans_eq (by ring))
    _ ≤ _ := by
      rw [sum_add_distrib,← mul_sum]
      linarith only [bulk_sum hx N j hn,mul_le_mul_of_nonneg_left (decay_sum N) (sq_nonneg X)]

end

section
/- Change variables back to the log frequency. Three bounds on the
box difference yield a constant cost in each dyadic frequency range. -/

open MeasureTheory Finset ZeroWindows

variable {p q w D X H C T : ℝ}

lemma profile_cap (hd : 1 ≤ D) (hh : 1 ≤ H) (hx : D*H ≤ X)
    (h : Matched p q (X/H) w) (hl : q-p ≤ D*H)
    {n : ℕ} (hn : (n:ℝ)+1 ≤ 3*X) {u : ℝ} (hu : u ∈ Set.Icc (n:ℝ) (n+1)) :
    1 + ‖delta p q (X/H) w (u/X)‖ ≤ (10*D) * cap X H n := by
  have hd' : 0 < D := by linarith
  have hh' : 0 < H := by linarith
  have hx' : 0 < X := lt_of_lt_of_le (by positivity) hx
  have hu' : 0 ≤ u := (Nat.cast_nonneg n).trans hu.1
  let v := ‖delta p q (X/H) w (u/X)‖
  have ht : 0 ≤ v := norm_nonneg _
  have h₁ : v ≤ 2 * (D * H) :=
    (delta_length h _).trans (by linarith only [hl])
  have h₂ : u * v ≤ 4*X := by
    have ha : |u/X| * v ≤ 4 := delta_osc h _
    rw [abs_of_nonneg (by positivity : 0 ≤ u/X),div_mul_eq_mul_div,div_le_iff₀ hx'] at ha
    exact ha
  have h₃ : v ≤ 2*D*((n:ℝ)+1) := by
    calc
      _ ≤ 2*(q-p)*(X/H)*|u/X| := delta_flat h _
      _ ≤ 2*(D*H)*(X/H)*|u/X| := by gcongr
      _ = 2*D*u := by rw [abs_of_nonneg (by positivity : 0 ≤ u/X)]; field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hu.2 (by positivity)
  have ha : D*H ≥ 1 := one_le_mul_of_one_le_of_one_le hd hh
  have hb : D*X ≥ X := le_mul_of_one_le_left hx'.le hd
  have hc : D*((n:ℝ)+1) ≥ 1 := one_le_mul_of_one_le_of_one_le hd (by simp)
  change 1 + v ≤ _
  rw [cap,mul_min_of_nonneg _ _ (by positivity : 0 ≤ 10*D),
    mul_min_of_nonneg _ _ (by positivity : 0 ≤ 10*D)]
  refine le_min (le_min (by linarith only [ha,h₁]) ?_) (by linarith only [hc,h₃])
  rw [← mul_div_assoc,le_div_iff₀ (by positivity : 0 < (n:ℝ)+1)]
  linarith only [h₁,h₂,hx,hb,hn,mul_le_mul_of_nonneg_right hu.1 ht,hx']

def integrand (G : Finset ℝ) (X : ℝ) (F : ℝ → ℂ) (u : ℝ) :=
  energy G u * (1 + ‖F (u/X)‖^2)

lemma integrand_cont (G : Finset ℝ) (X : ℝ) {F : ℝ → ℂ} (hf : Continuous F) :
    Continuous (integrand G X F) :=
  (energy_continuous G).mul (continuous_const.add
    ((hf.comp (continuous_id.div_const X)).norm.pow 2))

lemma rescaled (G : Finset ℝ) (hx : 0 < X) {F : ℝ → ℂ} (hf : Continuous F) :
    X * (area G X + cost G X F) = ∫ u in (0:ℝ)..(2*X), integrand G X F u := by
  have hc : Continuous (fun u => energy G (X*u)) :=
    (energy_continuous G).comp (continuous_const.mul continuous_id)
  have hj : IntervalIntegrable (fun u => energy G (X*u) * ‖F u‖^2) volume 0 2 :=
    (hc.mul (hf.norm.pow 2)).intervalIntegrable _ _
  rw [area,cost,← intervalIntegral.integral_add (hc.intervalIntegrable _ _) hj]
  have he (u : ℝ) : energy G (X*u) + energy G (X*u) * ‖F u‖^2 =
      integrand G X F (X*u) := by
    rw [integrand,mul_div_cancel_left₀ _ hx.ne',mul_add,mul_one]
  simp_rw [he]
  rw [intervalIntegral.integral_comp_mul_left _ hx.ne',mul_zero,
    smul_eq_mul,mul_inv_cancel_left₀ hx.ne',mul_comm X 2]

lemma bound_block (G : Finset ℝ) (hd : 1 ≤ D) (hh : 1 ≤ H) (hx : D*H ≤ X)
    (h : Matched p q (X/H) w) (hl : q-p ≤ D*H)
    {n : ℕ} (hn : (n:ℝ)+1 ≤ 3*X) :
    (∫ u in (n:ℝ)..(n+1), integrand G X (delta p q (X/H) w) u) ≤
      ((10*D) * cap X H n)^2 * block G n := by
  rw [block,← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_mono_on (by linarith)
    ((integrand_cont _ _ (delta_cont _ _ _ _)).intervalIntegrable _ _)
    (((energy_continuous G).intervalIntegrable _ _).const_mul _) ?_
  intro u hu
  rw [integrand,mul_comm (energy G u)]
  refine mul_le_mul_of_nonneg_right ?_ (energy_nonneg _ _)
  have he := profile_cap hd hh hx h hl hn hu
  refine le_trans ?_ (pow_le_pow_left₀ (by positivity) he 2)
  nlinarith only [norm_nonneg (delta p q (X/H) w (u/X))]

lemma to_blocks (G : Finset ℝ) (hx : 0 < X) {F : ℝ → ℂ} (hf : Continuous F)
    {N : ℕ} (hn : 2*X ≤ N) :
    X * (area G X + cost G X F) ≤
      ∑ n ∈ range N, ∫ u in (n:ℝ)..(n+1), integrand G X F u := by
  have hc := integrand_cont G X hf
  have hi := intervalIntegral.sum_integral_adjacent_intervals (a := fun n => (n:ℝ))
    (n := N) (μ := volume) (fun _ _ => hc.intervalIntegrable _ _)
  simp only [Nat.cast_succ,Nat.cast_zero] at hi
  rw [rescaled G hx hf,hi]
  refine intervalIntegral.integral_mono_interval le_rfl (by positivity) hn
    (Filter.Eventually.of_forall fun u => ?_) (hc.intervalIntegrable _ _)
  exact mul_nonneg (energy_nonneg _ _) (by positivity)

lemma profile_total {G : Finset ℝ} (ht : 0 < T) (hc : 0 < C)
    (hd : 1 ≤ D) (j : ℕ) (hx : D*2^j ≤ X) (h : Matched p q (X/2^j) w)
    (hl : q-p ≤ D*2^j)
    (hb : ∀ n : ℕ, (n:ℝ)+1 ≤ 3*X → block G n ≤ C*T*((n+1)+X^2/2^n)) :
    area G X + cost G X (delta p q (X/2^j) w) ≤
      ((10*D)^2*C)*(21+4*(j:ℝ))*(T*X) := by
  have hh := one_le_pow₀ (show (1:ℝ) ≤ 2 by norm_num) (n := j)
  have hx₁ := (one_le_mul_of_one_le_of_one_le hd hh).trans hx
  have hx' : 0 < X := by linarith
  let N := ⌈2*X⌉₊
  have hn : 2*X ≤ (N:ℝ) := Nat.le_ceil _
  have hn' : (N:ℝ) ≤ 3*X := by
    have : (N:ℝ) < 2*X+1 := Nat.ceil_lt_add_one (by positivity)
    linarith
  apply le_of_mul_le_mul_left _ hx'
  refine (to_blocks G hx' (delta_cont _ _ _ _) hn).trans ?_
  calc
    _ ≤ ∑ n ∈ range N, ((10*D)^2*C*T) *
        (cap X (2^j) n ^ 2 * (((n:ℝ)+1)+X^2/2^n)) := by
      refine sum_le_sum fun n hmem => ?_
      have hn₁ : (n:ℝ)+1 ≤ N := by exact_mod_cast mem_range.mp hmem
      have hn₂ := hn₁.trans hn'
      refine (bound_block G hd hh hx h hl hn₂).trans ?_
      exact (mul_le_mul_of_nonneg_left (hb n hn₂) (sq_nonneg _)).trans_eq (by ring)
    _ ≤ _ := by
      rw [← mul_sum]
      exact (mul_le_mul_of_nonneg_left (cap_sum hx'.le N j hn')
        (show 0 ≤ (10*D)^2*C*T by positivity)).trans_eq (by ring)

theorem spectrum_bound (rh : RiemannHypothesis) (hd : 1 ≤ D) :
    ∃ B : ℝ, 0 < B ∧ ∀ T : ℝ, 4 ≤ T → ∀ G : Finset ℝ, Complete T G →
      ∀ j : ℕ, D*2^j ≤ scaleX T → ∀ p q w : ℝ,
        Matched p q (scaleX T/2^j) w → q-p ≤ D*2^j →
          area G (scaleX T) + cost G (scaleX T) (delta p q (scaleX T/2^j) w) ≤
            B*(21+4*(j:ℝ))*(T*Real.log T) := by
  obtain ⟨C,hc,h⟩ := blocks rh
  have hd' : 0 < D := by linarith
  refine ⟨(10*D)^2*C/4,by positivity,?_⟩
  intro T ht G hg j hx p q w hm hl
  have hl' := Real.log_pos (show 1 < T by linarith)
  have hb (n : ℕ) (hn : (n:ℝ)+1 ≤ 3*scaleX T) :=
    h T ht G hg n (by unfold scaleX at hn; linarith)
  exact (profile_total (by linarith : 0 < T) hc hd j hx hm hl hb).trans_eq
    (by unfold scaleX; ring)

end

end Counts
end Annulus
