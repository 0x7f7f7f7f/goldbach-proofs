import Conjectures.Cuts.Refute69266663d2eec4c2cf117c18.Basic
import Conjectures.Cuts.Refute69266663d2eec4c2cf117c18.Dual.Osc

open MeasureTheory Set Filter
noncomputable section
namespace Annulus.Dual

/- On a row where the coefficient is nonzero, the packet is supported
   strictly between T/q and T. All bounds below hold for T ≤ t ≤ 2T. -/
section Scale

open scoped Topology

structure Frame (h q T t : ℝ) : Prop where
  big : 100 ≤ q
  power : q^100 = T
  bottom : T ≤ t
  top : t ≤ 2 * T
  hpos : 0 < h
  small : h ≤ 0.001
  slow : 1 ≤ h * Real.log T

structure Row (W : ℝ → ℝ) (h q T t : ℝ) (m : ℕ) : Prop extends Frame h q T t where
  bounds : Bounds W q
  supp : Function.support W ⊆ innerBand
  low : 0 ≤ x T m
  high : x T m ≤ 0.005

def center (h T : ℝ) (m : ℕ) (u : ℝ) := (1 - Real.log u / Real.log T - x T m) / h

def stretch (h T : ℝ) := 1 / (h * Real.log T)

def packet (W : ℝ → ℝ) (h T t : ℝ) (m : ℕ) (u : ℝ) : ℂ :=
  if 0 < u then ((W (center h T m u) / Real.sqrt u : ℝ) : ℂ) * e (-t * Real.log u) else 0

variable {h q T t u : ℝ} {m : ℕ} {W : ℝ → ℝ}

namespace Frame

lemma qone (H : Frame h q T t) : 1 ≤ q := by linarith [H.big]
lemma qp (H : Frame h q T t) : 0 < q := by linarith [H.big]
set_option maxRecDepth 8192 in
lemma Tlarge (H : Frame h q T t) : 1 < T :=
  lt_of_lt_of_eq (one_lt_pow₀ (by linarith [H.big] : 1 < q) (by decide : 100 ≠ 0)) H.power
lemma Tp (H : Frame h q T t) : 0 < T := zero_lt_one.trans H.Tlarge
lemma tp (H : Frame h q T t) : 0 < t := H.Tp.trans_le H.bottom
lemma logp (H : Frame h q T t) : 0 < Real.log T := Real.log_pos H.Tlarge
lemma stretch_bound (H : Frame h q T t) : |stretch h T| ≤ 1 := by
  have h0 := H.hpos
  have h1 := H.logp
  rw [stretch, abs_of_pos (by positivity)]
  exact (div_le_iff₀ (by positivity)).mpr (by linarith [H.slow])
lemma sqrtT (H : Frame h q T t) : Real.sqrt T = q^50 := by
  rw [← H.power, show q^100 = (q^50)^2 by ring]
  exact Real.sqrt_sq (pow_nonneg H.qp.le _)
lemma N_eq (H : Frame h q T t) : N T = ⌊q^2⌋₊ := by
  unfold N
  have he : T ^ (0.02 : ℝ) = q^2 := by
    rw [← H.power, ← Real.rpow_natCast, ← Real.rpow_mul H.qp.le]
    norm_num
  rw [he]

end Frame

lemma center_mul {r y : ℝ} (hr : 0 < r) (hy : 0 < y) (h T : ℝ) (m : ℕ) :
    center h T m (r * y) = center h T m r - stretch h T * Real.log y := by
  unfold center stretch
  rw [Real.log_mul hr.ne' hy.ne']
  simp only [div_eq_mul_inv, mul_inv]
  ring

namespace Row

lemma range (H : Row W h q T t m) (hu : 0 < u) (hn : W (center h T m u) ≠ 0) :
    u ∈ Ioo (T / q) T := by
  have hz : center h T m u ∈ innerBand := H.supp hn
  change 0.4999 ≤ (1 - Real.log u / Real.log T - x T m) / h ∧
    (1 - Real.log u / Real.log T - x T m) / h ≤ 0.5001 at hz
  have h1 := (le_div_iff₀ H.hpos).mp hz.1
  have h2 := (div_le_iff₀ H.hpos).mp hz.2
  have hx : 0.99 < Real.log u / Real.log T := by linarith [H.small, H.high]
  have hy : Real.log u / Real.log T < 1 := by linarith [H.hpos, H.low]
  have hlog : Real.log T = 100 * Real.log q := by
    rw [← H.power, Real.log_pow]
    norm_num
  constructor
  · rw [← Real.log_lt_log_iff (div_pos H.Tp H.qp) hu, Real.log_div H.Tp.ne' H.qp.ne']
    linarith [(lt_div_iff₀ H.logp).mp hx]
  · rw [← Real.log_lt_log_iff hu H.Tp]
    linarith [(div_lt_iff₀ H.logp).mp hy]

lemma packet_range (H : Row W h q T t m) :
    Function.support (packet W h T t m) ⊆ Ioo (T/q) T := by
  intro u hu
  change packet W h T t m u ≠ 0 at hu
  by_cases hp : 0 < u
  · refine H.range hp ?_
    intro he
    exact hu (by simp [packet, hp, he])
  · exact (hu (by simp [packet, hp])).elim

lemma packet_compact (H : Row W h q T t m) : HasCompactSupport (packet W h T t m) :=
  HasCompactSupport.of_support_subset_isCompact isCompact_Icc
    (H.packet_range.trans Ioo_subset_Icc_self)

lemma packet_cont (H : Row W h q T t m) : Continuous (packet W h T t m) := by
  rw [continuous_iff_continuousAt]
  intro u
  by_cases hu : 0 < u
  · have hW := H.bounds.smooth.continuous
    have he := e_cont
    have hloc : packet W h T t m =ᶠ[𝓝 u]
        fun v => ((W (center h T m v) / Real.sqrt v : ℝ) : ℂ) * e (-t * Real.log v) := by
      filter_upwards [lt_mem_nhds hu] with v hv
      exact ite_eq_left hv
    refine ContinuousAt.congr ?_ hloc.symm
    unfold center
    fun_prop (disch := positivity)
  · have hlt : u < T / q := lt_of_le_of_lt (not_lt.mp hu) (div_pos H.Tp H.qp)
    have hloc : packet W h T t m =ᶠ[𝓝 u] fun _ => 0 := by
      filter_upwards [gt_mem_nhds hlt] with v hv
      by_contra hn
      exact (H.packet_range hn).1.not_gt hv
    exact continuousAt_const.congr hloc.symm

lemma left_zero (H : Row W h q T t m) :
    amp (center h T m T) (stretch h T) W (1 / q) = 0 := by
  have hp := one_div_pos.mpr H.qp
  have hx : W (center h T m (T * (1 / q))) = 0 := by
    by_contra hn
    have hx := (H.range (mul_pos H.Tp hp) hn).1
    rw [mul_one_div] at hx
    exact lt_irrefl _ hx
  rw [amp_eq hp, ← center_mul H.Tp hp, hx, zero_div]

lemma right_zero (H : Row W h q T t m) :
    amp (center h T m T) (stretch h T) W 1 = 0 := by
  rw [amp_one]
  by_contra hn
  exact lt_irrefl _ (H.range H.Tp hn).2

end Row

end Scale

/- The Fourier sample is taken at −k. Rescaling the integration variable
   by r gives the linear coefficient 2πkr and the factor √r. -/
section Transform

open scoped FourierTransform

def modulated (k : ℝ) (F : ℝ → ℂ) (u : ℝ) := e (2 * Real.pi * k * u) * F u

def freq (W : ℝ → ℝ) (h T t : ℝ) (m : ℕ) (k : ℝ) :=
  𝓕 (packet W h T t m) (-k)

lemma fourier_neg (F : ℝ → ℂ) (k : ℝ) :
    𝓕 F (-k) = ∫ u : ℝ, modulated k F u := by
  rw [Real.fourier_real_eq_integral_exp_smul]
  refine integral_congr_ae (Eventually.of_forall fun u => ?_)
  change Complex.exp (((-2 * Real.pi * u * -k : ℝ) : ℂ) * Complex.I) * F u = _
  rw [modulated, e, show -2 * Real.pi * u * -k = 2 * Real.pi * k * u by ring,
    mul_comm _ Complex.I]

variable {W : ℝ → ℝ} {h q T t k r b y : ℝ} {m : ℕ}

lemma amp_scale (hr : 0 < r) (hy : 0 < y) (W : ℝ → ℝ) (h T : ℝ) (m : ℕ) :
    r * (W (center h T m (r * y)) / Real.sqrt (r * y)) =
      Real.sqrt r * amp (center h T m r) (stretch h T) W y := by
  rw [amp_eq hy, ← center_mul hr hy, Real.sqrt_mul hr.le]
  have hs := Real.sqrt_pos.mpr hr
  have he : r / Real.sqrt r = Real.sqrt r := by
    rw [div_eq_iff hs.ne', ← sq, Real.sq_sqrt hr.le]
  calc
    _ = r / Real.sqrt r * (W (center h T m (r * y)) / Real.sqrt y) := by
      simp only [div_eq_mul_inv, mul_inv]
      ring
    _ = _ := by rw [he]

lemma modulated_scale (hr : 0 < r) (hy : 0 < y)
    (W : ℝ → ℝ) (h T t : ℝ) (m : ℕ) (k : ℝ) :
    (r : ℂ) * modulated k (packet W h T t m) (r * y) =
      (Real.sqrt r : ℂ) * e (-t * Real.log r) *
        wave (2 * Real.pi * k * r) t (amp (center h T m r) (stretch h T) W) y := by
  have he : e (2 * Real.pi * k * (r * y)) * e (-t * Real.log (r * y)) =
      e (-t * Real.log r) * osc (2 * Real.pi * k * r) t y := by
    rw [osc, ← e_add, ← e_add, Real.log_mul hr.ne' hy.ne']
    congr 1
    ring
  rw [modulated, packet, ite_eq_left (mul_pos hr hy), wave]
  calc
    _ = ((r * (W (center h T m (r * y)) / Real.sqrt (r * y)) : ℝ) : ℂ) *
        (e (2 * Real.pi * k * (r * y)) * e (-t * Real.log (r * y))) := by
          rw [Complex.ofReal_mul]
          ring
    _ = _ := by rw [amp_scale hr hy, he, Complex.ofReal_mul]; ring

lemma Row.freq_eq (H : Row W h q T t m) (hr : 0 < r) (hrT : r ≤ T)
    (hb : T ≤ r * b) (hab : 1 / q ≤ b) (k : ℝ) :
    freq W h T t m k =
      (Real.sqrt r : ℂ) * e (-t * Real.log r) *
        moment (2 * Real.pi * k * r) t (amp (center h T m r) (stretch h T) W) (1/q) b := by
  have hs : Function.support (modulated k (packet W h T t m)) ⊆ Ioc (r * (1/q)) (r*b) := by
    intro u hu
    have hp : packet W h T t m u ≠ 0 := by
      intro hh
      exact hu (by simp [modulated, hh])
    have hmem := H.packet_range hp
    rw [mul_one_div]
    exact ⟨lt_of_le_of_lt (div_le_div_of_nonneg_right hrT H.qp.le) hmem.1, hmem.2.le.trans hb⟩
  rw [freq, fourier_neg, ← intervalIntegral.integral_eq_integral_of_support_subset hs,
    ← intervalIntegral.smul_integral_comp_mul_left, Complex.real_smul, moment,
    ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le hab]
  intro y hy
  exact modulated_scale hr ((one_div_pos.mpr H.qp).trans_le hy.1) W h T t m k

end Transform

/- For 1 ≤ k ≤ N choose r = t/(2πk). The remaining phase and central
   integral then have no dependence on k or m. The center of the window
   is exactly (x(T,k) − x(T,m) + off(T,t))/h. -/
section Modes

def root (t : ℝ) := t / (2 * Real.pi)

def factor (q t : ℝ) : ℂ :=
  (Real.sqrt (root t) : ℂ) * e (-t * Real.log (root t)) * core t (1/q^32)

def shortTerm (W : ℝ → ℝ) (h T t : ℝ) (m k : ℕ) : ℂ :=
  ((W ((x T k - x T m + off T t) / h) / Real.sqrt k : ℝ) : ℂ) * e (t * Real.log k)

variable {W : ℝ → ℝ} {h q T t : ℝ} {m k : ℕ}

namespace Frame

lemma root_pos (H : Frame h q T t) : 0 < root t :=
  div_pos H.tp (by positivity)

lemma root_le (H : Frame h q T t) : root t ≤ T := by
  rw [root, div_le_iff₀ (by positivity)]
  exact H.top.trans (by nlinarith [H.Tp, Real.pi_gt_three])

lemma N_le (H : Frame h q T t) : (N T : ℝ) ≤ q^2 := by
  rw [H.N_eq]
  exact Nat.floor_le (sq_nonneg q)

lemma center_eq (H : Frame h q T t) (hk : 0 < (k:ℝ)) (m : ℕ) :
    center h T m (root t / k) = (x T k - x T m + off T t) / h := by
  rw [center, Real.log_div H.root_pos.ne' hk.ne']
  unfold x off root
  ring

lemma root_range (H : Frame h q T t) (hk : k ∈ Finset.Icc 1 (N T)) :
    0 < root t / k ∧ root t / k ≤ T ∧ T ≤ root t / k * q^3 := by
  obtain ⟨hk1, hk2⟩ := Finset.mem_Icc.mp hk
  have hk1' : 1 ≤ (k:ℝ) := by exact_mod_cast hk1
  have hk2' : (k:ℝ) ≤ q^2 := (show (k:ℝ) ≤ N T by exact_mod_cast hk2).trans H.N_le
  have hp : 0 < (k:ℝ) := by linarith
  have hq := H.qp
  have ht := H.Tp
  refine ⟨div_pos H.root_pos hp, ?_, ?_⟩
  · exact (div_le_self H.root_pos.le hk1').trans H.root_le
  · rw [root, div_mul_eq_mul_div, le_div_iff₀ hp, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    have hpi : 2 * Real.pi ≤ q := by linarith [H.big, Real.pi_lt_four]
    calc
      _ ≤ T * q^2 * q := by gcongr
      _ = T * q^3 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right H.bottom (by positivity)

lemma norm_factor (H : Frame h q T t) : ‖factor q t‖ ≤ 18 := by
  have hq := H.qp
  rw [factor, norm_mul, norm_mul, e_norm, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _)]
  have h1 : Real.sqrt (root t) ≤ q^50 := (Real.sqrt_le_sqrt H.root_le).trans_eq H.sqrtT
  have h2 := core_bound H.big (H.power.trans_le H.bottom)
  refine (mul_le_mul h1 h2 (norm_nonneg _) (by positivity)).trans ?_
  exact le_of_eq (by field_simp)

lemma main_identity (H : Frame h q T t) (hk : 0 < (k:ℝ)) (W : ℝ → ℝ) (m : ℕ) :
    (Real.sqrt (root t / k) : ℂ) * e (-t * Real.log (root t / k)) *
      ((amp (center h T m (root t / k)) (stretch h T) W 1 : ℂ) * core t (1/q^32)) =
    factor q t * shortTerm W h T t m k := by
  rw [amp_one, H.center_eq hk, Real.sqrt_div H.root_pos.le, Real.log_div H.root_pos.ne' hk.ne',
    show -t * (Real.log (root t) - Real.log k) =
      -t * Real.log (root t) + t * Real.log k by ring, e_add, factor, shortTerm]
  push_cast
  ring

end Frame

namespace Row

lemma near (H : Row W h q T t m) (hk : k ∈ Finset.Icc 1 (N T)) :
    ‖freq W h T t m k - factor q t * shortTerm W h T t m k‖ ≤ 1 / q^7 := by
  have hq := H.qp
  have hk' : 0 < (k:ℝ) := by
    exact_mod_cast (show 0 < k from (Finset.mem_Icc.mp hk).1)
  obtain ⟨hp, hr, hb⟩ := H.root_range hk
  have hab : 1 / q ≤ q^3 :=
    le_trans ((div_le_iff₀ hq).mpr (by linarith [H.qone]) : 1/q ≤ 1)
      (one_le_pow₀ H.qone)
  have he : 2 * Real.pi * (k:ℝ) * (root t / k) = t := by
    unfold root
    field_simp
  let c := center h T m (root t / k)
  let d := stretch h T
  have hpos := fun y (hy : y ∈ Icc (1/q) (q^3)) => (one_div_pos.mpr hq).trans_le hy.1
  have hbd := fun y (hy : y ∈ Icc (1/q) (q^3)) => amp_bounds H.bounds H.big H.stretch_bound hy.1 c
  have hstat := stationary (A := amp c d W) (D := ampD c d W) H.big (H.power.trans_le H.bottom)
    (fun y hy => deriv_amp H.bounds.smooth c d (hpos y hy))
    (fun y hy => (deriv_ampD H.bounds.smooth c d (hpos y hy)).continuousAt.continuousWithinAt)
    (fun y hy => (hbd y hy).1) (fun y hy => (hbd y hy).2.1)
  rw [H.freq_eq hp hr hb hab, he, ← H.main_identity hk', ← mul_sub,
    norm_mul, norm_mul, e_norm, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _)]
  have h1 : Real.sqrt (root t / k) ≤ q^50 := (Real.sqrt_le_sqrt hr).trans_eq H.sqrtT
  refine (mul_le_mul h1 hstat (norm_nonneg _) (by positivity)).trans ?_
  exact le_of_eq (by field_simp)

lemma far (H : Row W h q T t m) {k : ℝ} (hk : k ≤ 0 ∨ q^2 < k) :
    ‖freq W h T t m k‖ ≤ 1 / q^7 / (1 + |k|)^2 := by
  have hq := H.qp
  have hab : 1 / q ≤ 1 := (div_le_iff₀ hq).mpr (by linarith [H.qone])
  let c := center h T m T
  let d := stretch h T
  have hpos := fun y (hy : y ∈ Icc (1/q) 1) => (one_div_pos.mpr hq).trans_le hy.1
  have hbd := fun y (hy : y ∈ Icc (1/q) 1) => amp_bounds H.bounds H.big H.stretch_bound hy.1 c
  have h45 := pow_le_pow_right₀ H.qone (by decide : 4 ≤ 5)
  have hnon := nonstationary (A := amp c d W) (D := ampD c d W) (E := ampDD c d W)
    H.big H.power H.bottom H.top hk (fun y hy => deriv_amp H.bounds.smooth c d (hpos y hy))
    (fun y hy => deriv_ampD H.bounds.smooth c d (hpos y hy))
    (ampDD_cont H.bounds.smooth c d (one_div_pos.mpr hq))
    (fun y hy => (hbd y hy).1.trans h45) (fun y hy => (hbd y hy).2.1.trans h45)
    (fun y hy => (hbd y hy).2.2) H.left_zero H.right_zero
  rw [H.freq_eq H.Tp le_rfl (by simp : T ≤ T * 1) hab, norm_mul, norm_mul, e_norm,
    mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), H.sqrtT]
  refine (mul_le_mul_of_nonneg_left hnon (by positivity : 0 ≤ q^50)).trans ?_
  exact le_of_eq (by field_simp)

end Row

end Modes

/- Summability comes from the explicit two-sided tail bound. This also
   controls the truncation error in the Poisson formula. -/
section Poisson

open scoped FourierTransform

def ints (B : ℕ) : Finset ℤ := (Finset.Icc 1 B).image (fun n : ℕ => (n : ℤ))

lemma ints_out {B : ℕ} {z : ℤ} (hz : z ∉ ints B) : z ≤ 0 ∨ (B:ℤ) < z := by
  by_contra! he
  apply hz
  exact Finset.mem_image.mpr ⟨z.toNat, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩

lemma ints_sum (B : ℕ) (F : ℤ → ℂ) :
    ∑ z ∈ ints B, F z = ∑ k ∈ Finset.Icc 1 B, F k := by
  unfold ints
  exact Finset.sum_image (fun _ _ _ _ he => by simpa using he)

lemma icc_card (B : ℕ) : (Finset.Icc 1 B).card = B := by
  rw [Nat.card_Icc]
  omega

def budget (z : ℤ) : ℝ := 1 / (1 + |(z:ℝ)|)^2

lemma budget_nonneg (z : ℤ) : 0 ≤ budget z := by unfold budget; positivity

lemma budget_summable : Summable budget := by
  have h : Summable fun n : ℕ => 1 / ((n:ℝ) + 1)^2 := by
    simpa only [Nat.cast_add, Nat.cast_one] using
      (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2))
  apply Summable.of_nat_of_neg
  · simpa [budget, add_comm] using h
  · simpa [budget, add_comm] using h

lemma finite_modes (B : ℕ) (F : ℤ → ℂ) (G : ℕ → ℂ) {ε : ℝ} (he : 0 ≤ ε)
    (hmain : ∀ k ∈ Finset.Icc 1 B, ‖F k - G k‖ ≤ ε)
    (htail : ∀ z ∉ ints B, ‖F z‖ ≤ ε * budget z) :
    Summable F ∧ ‖(∑' z, F z) - ∑ k ∈ Finset.Icc 1 B, G k‖ ≤
      (B:ℝ) * ε + ε * ∑' z, budget z := by
  let R : ℤ → ℂ := fun z => if z ∈ ints B then 0 else F z
  have hR : ∀ z, ‖R z‖ ≤ ε * budget z := by
    intro z
    by_cases hz : z ∈ ints B
    · simpa only [R, ite_eq_left hz, norm_zero] using mul_nonneg he (budget_nonneg z)
    · simpa only [R, ite_eq_right hz] using htail z hz
  have hc : Summable fun z => ε * budget z := budget_summable.mul_left _
  have hr : Summable R := .of_norm_bounded hc hR
  have hr' : ‖∑' z, R z‖ ≤ ε * ∑' z, budget z := by
    rw [← tsum_mul_left]
    exact (norm_tsum_le_tsum_norm hr.norm).trans (hr.norm.tsum_le_tsum hR hc)
  have hf : HasSum (fun z => F z - R z) (∑ k ∈ Finset.Icc 1 B, F k) := by
    rw [← ints_sum B F]
    have h0 : ∀ z ∉ ints B, F z - R z = 0 := by
      intro z hz
      simp [R, hz]
    have heq : ∑ z ∈ ints B, (F z - R z) = ∑ z ∈ ints B, F z := by
      exact Finset.sum_congr rfl fun z hz => by simp [R, hz]
    rw [← heq]
    exact hasSum_sum_of_ne_finset_zero h0
  have ha : HasSum F ((∑ k ∈ Finset.Icc 1 B, F k) + ∑' z, R z) := by
    simpa [Pi.add_def] using hf.add hr.hasSum
  refine ⟨ha.summable, ?_⟩
  rw [ha.tsum_eq, add_sub_right_comm, ← Finset.sum_sub_distrib]
  refine (norm_add_le _ _).trans (add_le_add ?_ hr')
  calc
    _ ≤ ∑ k ∈ Finset.Icc 1 B, ‖F k - G k‖ := norm_sum_le _ _
    _ ≤ ∑ _k ∈ Finset.Icc 1 B, ε := Finset.sum_le_sum hmain
    _ = _ := by rw [Finset.sum_const, icc_card, nsmul_eq_mul]

lemma poisson (F : ℝ → ℂ) (hc : Continuous F) (hs : HasCompactSupport F)
    (h : Summable fun z : ℤ => 𝓕 F (-(z:ℝ))) :
    ∑' z : ℤ, F z = ∑' z : ℤ, 𝓕 F (-(z:ℝ)) := by
  have hb : Asymptotics.IsBigO (Filter.cocompact ℝ) F (fun x : ℝ => |x| ^ (-(2:ℝ))) := by
    rw [← Filter.coclosedCompact_eq_cocompact]
    apply Asymptotics.IsBigO.of_bound'
    filter_upwards [hasCompactSupport_iff_eventuallyEq.mp hs] with x hx
    rw [hx]
    change ‖(0:ℂ)‖ ≤ _
    rw [norm_zero]
    exact norm_nonneg _
  have hu : Summable (fun z : ℤ => 𝓕 F z) := by
    simpa [Function.comp_def] using h.comp_injective (Equiv.neg ℤ).injective
  have he := Real.tsum_eq_tsum_fourier_of_rpow_decay_of_summable hc one_lt_two hb hu 0
  have hi : (∑' z : ℤ, F z) = ∑' z : ℤ, 𝓕 F z := by simpa using he
  rw [hi]
  simpa using ((Equiv.neg ℤ).tsum_eq (fun z : ℤ => 𝓕 F z)).symm

end Poisson

/- Sum the per-frequency errors before inserting the outer coefficients. -/
section Rows

def initial (W : ℝ → ℝ) (h T t : ℝ) (m : ℕ) :=
  ∑ n ∈ Finset.Icc 1 ⌊T⌋₊, packet W h T t m n

def finalSum (W : ℝ → ℝ) (h T t : ℝ) (m : ℕ) :=
  ∑ k ∈ Finset.Icc 1 (N T), shortTerm W h T t m k

def coeff (f : ℝ → ℝ) (T t : ℝ) (m : ℕ) :=
  (((ArithmeticFunction.moebius m : ℝ) * f (x T m) / Real.sqrt m : ℝ) : ℂ) *
    e (-t * Real.log m)

variable {W f : ℝ → ℝ} {h q T t : ℝ} {m : ℕ}

lemma above_floor {z : ℤ} {y : ℝ} (hz : (⌊y⌋₊ : ℤ) < z) : y < (z:ℝ) := by
  have h : (⌊y⌋₊ : ℤ) + 1 ≤ z := by omega
  exact (Nat.lt_floor_add_one y).trans_le (by exact_mod_cast h)

lemma Row.initial_eq (H : Row W h q T t m) : initial W h T t m = ∑' z : ℤ, packet W h T t m z := by
  let F : ℤ → ℂ := fun z => packet W h T t m z
  have hf : ∀ z ∉ ints ⌊T⌋₊, F z = 0 := by
    intro z hz
    by_contra hn
    have hu : (z : ℝ) ∈ Ioo (T / q) T := H.packet_range hn
    rcases ints_out hz with h | h
    · have hz0 : (z:ℝ) ≤ 0 := by exact_mod_cast h
      exact (div_pos H.Tp H.qp).not_ge (hu.1.le.trans hz0)
    · exact (above_floor h).not_ge hu.2.le
  change initial W h T t m = ∑' z, F z
  rw [tsum_eq_sum hf, ints_sum]
  simp only [initial, F, Int.cast_natCast]

lemma Row.approx (H : Row W h q T t m) (hc : ∑' z, budget z ≤ q^2) :
    ‖initial W h T t m - factor q t * finalSum W h T t m‖ ≤ 2 / q^5 := by
  let F : ℤ → ℂ := fun z => freq W h T t m z
  let G : ℕ → ℂ := fun k => factor q t * shortTerm W h T t m k
  have hq := H.qp
  have hmain : ∀ k ∈ Finset.Icc 1 (N T), ‖F k - G k‖ ≤ 1 / q^7 := by
    intro k hk
    simpa only [F, G, Int.cast_natCast] using H.near hk
  have htail : ∀ z ∉ ints (N T), ‖F z‖ ≤ 1 / q^7 * budget z := by
    intro z hz
    have he : (z:ℝ) ≤ 0 ∨ q^2 < (z:ℝ) := by
      rcases ints_out hz with hu | hu
      · left
        exact_mod_cast hu
      · rw [H.N_eq] at hu
        exact Or.inr (above_floor hu)
    simpa only [F, budget, mul_one_div] using H.far he
  obtain ⟨hu, he⟩ := finite_modes (N T) F G (by positivity) hmain htail
  rw [H.initial_eq, poisson _ H.packet_cont H.packet_compact hu, finalSum, Finset.mul_sum]
  refine he.trans ?_
  calc
    _ ≤ q^2 * (1 / q^7) + 1 / q^7 * q^2 := add_le_add
      (mul_le_mul_of_nonneg_right H.N_le (by positivity))
        (mul_le_mul_of_nonneg_left hc (by positivity))
    _ = _ := by field_simp; ring

lemma coeff_le (hf : ∀ z, |f z| ≤ q) (hm : 1 ≤ m) (T t : ℝ) :
    ‖coeff f T t m‖ ≤ q := by
  have hu : |(ArithmeticFunction.moebius m : ℝ)| ≤ 1 := by
    exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := m))
  have hm1 : 1 ≤ (m:ℝ) := by exact_mod_cast hm
  have hs : 1 ≤ Real.sqrt m := Real.sqrt_one.symm.trans_le (Real.sqrt_le_sqrt hm1)
  rw [coeff, norm_mul, e_norm, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_div,
    abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
  have hv := mul_le_mul hu (hf (x T m)) (abs_nonneg _) zero_le_one
  rw [one_mul] at hv
  exact (div_le_self (by positivity) hs).trans hv

lemma long_eq (f W : ℝ → ℝ) (h T t : ℝ) :
    longWave f W h T t =
      ∑ m ∈ Finset.Icc 1 (N T), coeff f T t m * initial W h T t m := by
  unfold longWave
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [initial, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n hn => ?_
  have hn0 : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n from (Finset.mem_Icc.mp hn).1)
  rw [packet, ite_eq_left hn0, coeff, mul_add, e_add, center]
  unfold x
  push_cast
  simp only [div_eq_mul_inv, mul_inv]
  ring

lemma short_eq (f W : ℝ → ℝ) (h T t : ℝ) :
    shortWave f W h T t (off T t) =
      ∑ m ∈ Finset.Icc 1 (N T), coeff f T t m * finalSum W h T t m := by
  unfold shortWave
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [finalSum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [shortTerm, coeff, show t * (Real.log n - Real.log m) =
    -t * Real.log m + t * Real.log n by ring, e_add]
  push_cast
  simp only [div_eq_mul_inv, mul_inv]
  ring

lemma Frame.paired (H : Frame h q T t) (hf : Test f) (hw : Window W) (hb : Bounds W q)
    (hc : ∑' z, budget z ≤ q^2) (hfb : ∀ z, |f z| ≤ q) :
    ‖longWave f W h T t - factor q t * shortWave f W h T t (off T t)‖ ≤ 2 / q^2 := by
  have hq := H.qp
  rw [long_eq, short_eq, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _m ∈ Finset.Icc 1 (N T), q * (2 / q^5) := by
      refine Finset.sum_le_sum fun m hm => ?_
      rw [mul_left_comm (factor q t), ← mul_sub, norm_mul]
      have hm' := (Finset.mem_Icc.mp hm).1
      by_cases hz : f (x T m) = 0
      · rw [coeff, hz]
        simp only [mul_zero, zero_div, Complex.ofReal_zero, zero_mul, norm_zero]
        positivity
      have hlow : 0 ≤ x T m :=
        div_nonneg (Real.log_nonneg (by exact_mod_cast hm')) H.logp.le
      have hrow : Row W h q T t m := ⟨H, hb, hw.2.1, hlow, (hf.2.1 hz).2⟩
      exact mul_le_mul (coeff_le hfb hm' T t) (hrow.approx hc) (norm_nonneg _) hq.le
    _ = (N T : ℝ) * (q * (2 / q^5)) := by rw [Finset.sum_const, icc_card, nsmul_eq_mul]
    _ ≤ q^2 * (q * (2/q^5)) := mul_le_mul_of_nonneg_right H.N_le (by positivity)
    _ = _ := by field_simp

end Rows

end Annulus.Dual

namespace Annulus
open Annulus.Dual

theorem duality (f W : ℝ → ℝ) (hf : Test f) (hw : Window W) :
    ∃ C : ℝ, 0 < C ∧ ∀ h : ℝ, 0 < h → h ≤ 0.001 →
      ∀ᶠ T : ℝ in Filter.atTop, ∀ t ∈ Jmid T,
        ‖longWave f W h T t‖ ≤ C * ‖shortWave f W h T t (off T t)‖ + h^2 := by
  refine ⟨18, by norm_num, ?_⟩
  intro h hp hs
  have hw2 : ContDiff ℝ 2 W := hw.1.of_le (by simp)
  have hwc : HasCompactSupport W := HasCompactSupport.of_support_subset_isCompact
    (show IsCompact innerBand from isCompact_Icc) hw.2.1
  have hfc : HasCompactSupport f := HasCompactSupport.of_support_subset_isCompact
    isCompact_Icc hf.2.1
  have tq := tendsto_rpow_atTop (by norm_num : (0:ℝ) < 0.01)
  filter_upwards [eventually_gt_atTop (0:ℝ),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (1/h)),
    tq.eventually (eventually_ge_atTop 100),
    tq.eventually (eventually_ge_atTop (2/h^2)),
    tq.eventually (eventually_ge_atTop (∑' z, budget z)),
    tq.eventually (eventually_bounds hw2 hwc),
    tq.eventually (eventually_bounded hf.1.continuous hfc)] with T hT hl hq hu hc hb hfb
  intro t ht
  let q := T ^ (0.01 : ℝ)
  have he : q^100 = T := by
    unfold q
    rw [← Real.rpow_mul_natCast hT.le]
    norm_num
  have H : Frame h q T t := by
    have hslow : 1 ≤ h * Real.log T := by
      rw [mul_comm]
      exact (div_le_iff₀ hp).mp hl
    change 4*T/3 ≤ t ∧ t ≤ 5*T/3 at ht
    exact ⟨hq, he, by linarith [ht.1], by linarith [ht.2], hp, hs, hslow⟩
  have hq2 : q ≤ q^2 := le_self_pow₀ H.qone (by decide)
  have err : 2 / q^2 ≤ h^2 := by
    rw [div_le_iff₀ (pow_pos H.qp 2), mul_comm]
    exact (div_le_iff₀ (pow_pos hp 2)).mp (hu.trans hq2)
  have hcomp := H.paired hf hw hb (hc.trans hq2) hfb
  refine (norm_le_norm_sub_add _ (factor q t * shortWave f W h T t (off T t))).trans ?_
  rw [norm_mul, add_comm]
  exact add_le_add (mul_le_mul_of_nonneg_right H.norm_factor (norm_nonneg _)) (hcomp.trans err)

end Annulus
