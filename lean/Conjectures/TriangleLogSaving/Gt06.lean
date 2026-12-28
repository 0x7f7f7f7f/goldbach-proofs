import Mathlib
import Conjectures.TriangleLogSaving.Tg02

noncomputable section
open Real MeasureTheory

namespace GT06

def K (A d : ℝ) : ℝ :=
  (∫ t in A..2*A, 4 * Real.cos (t*d) / (4+d^2)) / A

theorem K_abs {A d : ℝ} (hA : 1 ≤ A) : |K A d| ≤ 1 := by
  have hA' : 0 < A := by linarith
  have hb : 0 < 4 + d^2 := by positivity
  rw [K, abs_div, abs_of_pos hA', div_le_iff₀ hA', ← Real.norm_eq_abs]
  calc
    _ ≤ 1 * |2 * A - A| := by
      apply intervalIntegral.norm_integral_le_of_norm_le_const
      intro t _
      rw [Real.norm_eq_abs, abs_div, abs_of_pos hb, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 4),
        div_le_iff₀ hb]
      linarith [Real.abs_cos_le_one (t*d), sq_nonneg d]
    _ = 1 * A := by rw [show 2 * A - A = A by ring, abs_of_pos hA']

theorem K_small {A d : ℝ} (hA : 1 ≤ A) (hd : A*|d| ≤ 1/4) : 1/2 ≤ K A d := by
  have hA' : 0 < A := by linarith
  have hb : 0 < 4 + d^2 := by positivity
  have hd' : |d| ≤ 1 := by
    nlinarith [mul_le_mul_of_nonneg_right hA (abs_nonneg d)]
  have hds : d^2 ≤ 1 := by simpa using (sq_le_sq.mpr (by simpa using hd' : |d| ≤ |(1:ℝ)|))
  rw [K, le_div_iff₀ hA']
  calc
    _ = ∫ _ in A..2*A, (1:ℝ)/2 := by rw [intervalIntegral.integral_const, smul_eq_mul]; ring
    _ ≤ _ := by
      apply intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const
        ((show Continuous (fun t : ℝ => 4 * Real.cos (t*d) / (4+d^2)) by fun_prop).intervalIntegrable _ _)
      intro t ht
      have ht' : 0 < t := hA'.trans_le ht.1
      have htd : |t*d| ≤ |(1:ℝ)/2| := by
        rw [abs_mul, abs_of_pos ht', abs_of_pos (by norm_num : (0:ℝ) < 1/2)]
        linarith [mul_le_mul_of_nonneg_right ht.2 (abs_nonneg d)]
      rw [le_div_iff₀ hb]
      linarith [sq_le_sq.mpr htd, Real.one_sub_sq_div_two_le_cos (x := t*d)]

theorem K_far {A d R : ℝ} (hA : 1 ≤ A) (hR : 0 < R) (hd : R ≤ A*|d|) :
    |K A d| ≤ (8/R) * (1/(1+d^2)) := by
  have hA' : 0 < A := by linarith
  have hd' : d ≠ 0 := by
    intro hd0
    rw [hd0, abs_zero, mul_zero] at hd
    exact hR.not_ge hd
  have hb : 0 < 4 + d^2 := by positivity
  have hs : |sin (2*A*d) - sin (A*d)| ≤ 2 := by
    exact (abs_sub _ _).trans (by linarith [abs_sin_le_one (2*A*d), abs_sin_le_one (A*d)])
  rw [K, intervalIntegral.integral_div, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_mul_right Real.cos hd', integral_cos, smul_eq_mul,
    abs_div, abs_div, abs_mul, abs_mul, abs_inv, abs_of_pos hA', abs_of_pos hb,
    abs_of_pos (by norm_num : (0:ℝ) < 4)]
  calc
    _ = (4 * |sin (2*A*d) - sin (A*d)|) / ((A * |d|) * (4+d^2)) := by
      simp only [div_eq_mul_inv, mul_inv_rev]
      ring
    _ ≤ 8 / (R * (1+d^2)) := by
      apply div_le_div₀ (by norm_num) (by linarith) (by positivity)
      exact mul_le_mul hd (by linarith) (by positivity) (by positivity)
    _ = _ := by rw [div_mul_div_comm, mul_one]

end GT06
end

noncomputable section
open Real Filter

namespace GT06

def Budget (B : ℝ → ℝ → ℝ) (c : ℝ) : Prop :=
  ∀ b : ℝ, 0 < b → ∀ ε : ℝ, 0 < ε → ∀ᶠ T : ℝ in atTop,
    B b T ≤ (c + ε) * T * log T

lemma contract {B : ℝ → ℝ → ℝ} {C : ℝ} (hC : 0 < C) (hbase : Budget B C)
    (hstep : ∀ b : ℝ, 0 < b → ∀ ε : ℝ, 0 < ε → ∀ᶠ T : ℝ in atTop,
      (3/2 : ℝ) * B b T ≤ B (b/4) T + ε * T * log T) : Budget B 0 := by
  have hgeom : ∀ n : ℕ, Budget B ((2/3 : ℝ)^n * C) := by
    intro n
    induction n with
    | zero => simpa using hbase
    | succ n ih =>
      intro b hb ε hε
      have hδ : 0 < 3 * ε / 4 := by positivity
      filter_upwards [hstep b hb _ hδ, ih (b/4) (by positivity) _ hδ] with T hT hQ
      rw [pow_succ]
      linarith only [hT, hQ]
  intro b hb ε hε
  have hp := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 2/3)
    (by norm_num)
  obtain ⟨n, hn⟩ := (hp.eventually (gt_mem_nhds (div_pos hε hC))).exists
  have hsmall : (2/3 : ℝ)^n * C < ε := (lt_div_iff₀ hC).mp hn
  have he : (2/3 : ℝ)^n * C + (ε - (2/3 : ℝ)^n * C) = ε := by ring
  simpa only [he, zero_add] using hgeom n b hb _ (sub_pos.mpr hsmall)

end GT06
end

noncomputable section
open TG02 Finset Real
namespace GT06

private lemma unit_mass {C T v : ℝ} {V U : Finset ℝ}
    (hB : Bounds C T V U) (hv : v ∈ V) (S : Finset ℝ)
    (hs : ∀ u ∈ S, |u - v| ≤ 1) : mass S ≤ 2 * (C * log T) := by
  obtain ⟨s, hsum, hle⟩ := hB.far v hv
  have htail (u : ℝ) : 0 ≤ tail v u := by
    unfold tail
    exact mul_nonneg (w_nonneg _) (by positivity)
  have h := (sum_le_hasSum S (fun u _ => htail u) hsum).trans hle
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h (by norm_num : (0 : ℝ) ≤ 2))
  rw [mul_sum]
  refine sum_le_sum fun u hu => ?_
  have hd := abs_le.mp (hs u hu)
  have hsq : (v-u)^2 ≤ 1 := by nlinarith [hd.1, hd.2]
  have hfrac : 1 ≤ 2 * (1 / (1 + (v-u)^2)) := by
    rw [← mul_div_assoc, mul_one]
    exact (one_le_div (by positivity)).mpr (by linarith)
  unfold tail
  rw [mul_left_comm]
  exact le_mul_of_one_le_right (w_nonneg _) hfrac

private lemma strip_mass {C T a : ℝ} {V U S : Finset ℝ}
    (hc : 0 < C) (H : Large T) (hB : Bounds C T V U) (hsub : S ⊆ V)
    (hs : ∀ u ∈ S, a ≤ u ∧ u ≤ a+1) : mass S ≤ 2 * (C * log T) := by
  by_cases h : S.Nonempty
  · obtain ⟨v, hv⟩ := h
    refine unit_mass hB (hsub hv) S ?_
    intro u hu
    obtain ⟨hu₁,hu₂⟩ := hs u hu
    obtain ⟨hv₁,hv₂⟩ := hs v hv
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · have hl := H.lp
    rw [not_nonempty_iff_eq_empty.mp h, mass, sum_empty]
    positivity

lemma boundary {C T D : ℝ} {V U : Finset ℝ} (hc : 0 < C) (H : Large T)
    (hV : Win T V) (hU : Near T U) (hB : Bounds C T V U) (hD : D ≤ 1) :
    pairs V U D ≤ pairs V V D + 8 * (C * log T)^2 := by
  have hl := H.lp
  let L := V.filter fun v => v ≤ T+1
  let R := V.filter fun v => 2*T-1 ≤ v
  have hL : mass L ≤ 2 * (C * log T) := by
    apply strip_mass (a := T) hc H hB (filter_subset _ _)
    intro u hu
    obtain ⟨hu,hle⟩ := mem_filter.mp hu
    exact ⟨((hV u).mp hu).2.1.le, hle⟩
  have hR : mass R ≤ 2 * (C * log T) := by
    apply strip_mass (a := 2*T-1) hc H hB (filter_subset _ _)
    intro u hu
    obtain ⟨hu,hle⟩ := mem_filter.mp hu
    exact ⟨hle, by linarith only [((hV u).mp hu).2.2]⟩
  calc
    _ ≤ pairs V V D + (mass L + mass R) * (2 * (C * log T)) := by
      rw [pairs, pairs]
      conv_rhs => rhs; lhs; rw [mass, mass]
      unfold L R
      rw [sum_filter, sum_filter, ← sum_add_distrib, sum_mul, ← sum_add_distrib]
      refine sum_le_sum fun v hv => ?_
      have hw := w_nonneg v
      have hp := mul_nonneg hw (mass_nn (neighbors V v D))
      by_cases h : v ≤ T+1 ∨ 2*T-1 ≤ v
      · have hu := unit_mass hB hv (neighbors U v D)
          (fun _ he => (mem_filter.mp he).2.trans hD)
        refine le_trans (mul_le_mul_of_nonneg_left hu hw) ?_
        refine le_add_of_nonneg_of_le hp (mul_le_mul_of_nonneg_right ?_ (by positivity))
        split_ifs <;> first | linarith | exact False.elim (by tauto)
      · push Not at h
        have hsub : neighbors U v D ⊆ neighbors V v D := by
          intro u hu
          obtain ⟨he, hd⟩ := mem_filter.mp hu
          obtain ⟨hne,hu'⟩ := mem_erase.mp he
          have hb := abs_le.mp (hd.trans hD)
          have hvu : u ∈ V := (hV u).mpr ⟨((hU u).mp hu').1,
            by linarith [h.1, hb.1], by linarith [h.2, hb.2]⟩
          exact mem_filter.mpr ⟨mem_erase.mpr ⟨hne,hvu⟩, hd⟩
        rw [ite_eq_right (not_le.mpr h.1), ite_eq_right (not_le.mpr h.2),
          zero_add, zero_mul, add_zero]
        exact mul_le_mul_of_nonneg_left (mass_mono hsub) hw
    _ ≤ _ := add_le_add le_rfl ((mul_le_mul_of_nonneg_right (add_le_add hL hR)
      (by positivity : 0 ≤ 2 * (C * log T))).trans_eq (by ring))

end GT06
end

noncomputable section
open Finset Real MeasureTheory Filter
namespace GT06
open TG02

/-- The same weighted ordered pairs, tested against an arbitrary function of the gap. -/
def test (V : Finset ℝ) (f : ℝ → ℝ) : ℝ :=
  ∑ v ∈ V, w v * ∑ u ∈ V.erase v, w u * f (u-v)

def ball (D d : ℝ) : ℝ := if |d| ≤ D then 1 else 0
def major (d : ℝ) : ℝ := 1 / (1+d^2)

def P (V : Finset ℝ) (t : ℝ) :=
  ∑ v ∈ V, ∑ u ∈ V.erase v, w u * w v * 4 * Real.cos (t*(u-v)) / (4+(u-v)^2)

variable {V U : Finset ℝ} {C T A D E R : ℝ}

lemma int_P (V : Finset ℝ) (A : ℝ) : IntervalIntegrable (P V) volume A (2*A) := by
  apply Continuous.intervalIntegrable
  unfold P
  fun_prop

lemma mean_P (V : Finset ℝ) (A : ℝ) :
    (∫ t in A..2*A, P V t) / A = test V (K A) := by
  unfold P test
  rw [intervalIntegral.integral_finsetSum, sum_div]
  · refine sum_congr rfl fun v _ => ?_
    rw [intervalIntegral.integral_finsetSum, sum_div, mul_sum]
    · refine sum_congr rfl fun u _ => ?_
      have eq : (fun t : ℝ => w u * w v * 4 * Real.cos (t*(u-v)) / (4+(u-v)^2)) =
          (fun t : ℝ => (w u * w v) * (4 * Real.cos (t*(u-v)) / (4+(u-v)^2))) := by
        funext t
        ring
      rw [eq, intervalIntegral.integral_const_mul, K]
      ring
    · intros
      apply Continuous.intervalIntegrable
      fun_prop
  · intros
    apply Continuous.intervalIntegrable
    fun_prop

lemma test_mono {f g : ℝ → ℝ} (h : ∀ d, f d ≤ g d) :
    test V f ≤ test V g :=
  sum_le_sum fun v _ => mul_le_mul_of_nonneg_left
    (sum_le_sum fun u _ => mul_le_mul_of_nonneg_left (h _) (w_nonneg u)) (w_nonneg v)

lemma test_add (V : Finset ℝ) (f g : ℝ → ℝ) :
    test V (fun d => f d + g d) = test V f + test V g := by
  simp only [test, mul_add, sum_add_distrib]

lemma test_mul (V : Finset ℝ) (a : ℝ) (f : ℝ → ℝ) :
    test V (fun d => a * f d) = a * test V f := by
  unfold test
  simp only [mul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

lemma test_abs (V : Finset ℝ) (f : ℝ → ℝ) :
    |test V f| ≤ test V (fun d => |f d|) := by
  unfold test
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun v _ => ?_)
  rw [abs_mul, abs_of_nonneg (w_nonneg _)]
  apply mul_le_mul_of_nonneg_left _ (w_nonneg _)
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun u _ => ?_)
  rw [abs_mul, abs_of_nonneg (w_nonneg _)]

lemma test_ball (V : Finset ℝ) (D : ℝ) : test V (ball D) = pairs V V D := by
  simp only [test, ball, pairs, mass, neighbors, sum_filter, mul_ite, mul_one, mul_zero]

lemma test_major (hC : 0 < C) (H : Large T) (hB : Bounds C T V U) :
    test V major ≤ (C * T * log T) * (C * log T) := by
  have hl := H.lp
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hB.size (by positivity))
  rw [mass, sum_mul]
  refine sum_le_sum fun v hv => mul_le_mul_of_nonneg_left ?_ (w_nonneg v)
  obtain ⟨s, hs, he⟩ := hB.far v hv
  have hn (u : ℝ) : 0 ≤ tail v u := mul_nonneg (w_nonneg _) (by positivity)
  refine le_trans ?_ ((hs.summable.sum_le_tsum (V.erase v) (fun u _ => hn u)).trans
    (hs.tsum_eq.le.trans he))
  exact le_of_eq (sum_congr rfl fun u _ => by rw [major, tail, sub_sq_comm u v])

def cost (C T R : ℝ) := (8/R) * ((C*T*log T) * (C*log T))

/-- At scale A the only uncontrolled part outside the central peak is a
    wider neighbourhood and a summable error. -/
lemma compare_test (hC : 0 < C) (H : Large T) (hB : Bounds C T V U)
    (hA : 1 ≤ A) (hR : 0 < R) (hD : R ≤ A*D)
    (hE : E ≤ D) (he : A*E ≤ 1/4) :
    |test V (K A)| ≤ pairs V V D + cost C T R ∧
    3/2 * pairs V V E ≤ test V (K A) + (pairs V V D + cost C T R) := by
  let g (d : ℝ) := ball D d + (8/R) * major d
  have hmain : test V g ≤ pairs V V D + cost C T R := by
    unfold g cost
    rw [test_add, test_ball, test_mul]
    exact add_le_add_right
      (mul_le_mul_of_nonneg_left (test_major hC H hB) (by positivity)) _
  have ht (d : ℝ) : 0 ≤ (8/R) * major d := by unfold major; positivity
  have bound (d : ℝ) : |K A d| ≤ g d := by
    by_cases hd : |d| ≤ D
    · simpa only [g, ball, ite_eq_left hd] using (K_abs (d := d) hA).trans (le_add_of_nonneg_right (ht d))
    · have h := hD.trans (mul_le_mul_of_nonneg_left (le_of_not_ge hd) (by linarith : 0 ≤ A))
      simpa only [g, ball, ite_eq_right hd, zero_add, major] using K_far hA hR h
  refine ⟨(test_abs _ _).trans ((test_mono bound).trans hmain), ?_⟩
  have low (d : ℝ) : 3/2 * ball E d ≤ K A d + g d := by
    by_cases hd : |d| ≤ E
    · have hs := K_small hA ((mul_le_mul_of_nonneg_left hd (by linarith : 0 ≤ A)).trans he)
      simp only [g, ball, ite_eq_left hd, ite_eq_left (hd.trans hE)]
      linarith [ht d]
    · rw [ball, ite_eq_right hd, mul_zero]
      linarith only [(abs_le.mp (bound d)).1]
  have hlow := test_mono (V := V) low
  rw [test_mul, test_ball, test_add] at hlow
  exact hlow.trans (add_le_add_right hmain _)

end GT06
end

noncomputable section
open TG02 Filter Real
namespace GT06
variable {b ε C T : ℝ} {V U : Finset ℝ}

lemma log_small (hb : 0 < b) (he : 0 < ε) :
    ∀ᶠ T : ℝ in atTop, log T ≤ ε * T^b := by
  filter_upwards [eventually_large, (isLittleO_log_rpow_atTop hb).bound he] with T H ht
  simpa only [Real.norm_eq_abs, abs_of_pos H.lp, abs_of_nonneg (Real.rpow_nonneg H.pos.le b)] using ht

lemma small_radius (H : Large T) (hb : 0 < b) : T^(-b) ≤ 1 :=
  Real.rpow_le_one_of_one_le_of_nonpos (by linarith [H.big]) (by linarith)

lemma cost_small (hc : 0 < C) (hb : 0 < b) (he : 0 < ε) :
    ∀ᶠ T : ℝ in atTop, cost C T (T^b) ≤ ε*T*log T := by
  filter_upwards [eventually_large, log_small hb (show 0 < ε / (8*C^2) by positivity)] with T H ht
  have ht' := H.pos
  have hl := H.lp
  have h1 : log T * (8*C^2) ≤ ε * T^b := by
    rw [div_mul_eq_mul_div] at ht
    exact (le_div_iff₀ (by positivity)).mp ht
  rw [cost, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  exact (show _ = log T * (8*C^2) * (T * log T) by ring).le.trans
    ((mul_le_mul_of_nonneg_right h1 (by positivity)).trans_eq (by ring))

lemma edge_small (hc : 0 < C) (he : 0 < ε) :
    ∀ᶠ T : ℝ in atTop, 8 * (C*log T)^2 ≤ ε*T*log T := by
  filter_upwards [eventually_large, log_small zero_lt_one
    (show 0 < ε / (8*C^2) by positivity)] with T H ht
  rw [Real.rpow_one, div_mul_eq_mul_div] at ht
  have h1 := (le_div_iff₀ (by positivity : 0 < 8*C^2)).mp ht
  exact (show _ = log T * (8*C^2) * log T by ring).le.trans
    (mul_le_mul_of_nonneg_right h1 H.lp.le)

lemma pairs_core_le (hV : Win T V) (hU : Near T U) (D : ℝ) :
    pairs V V D ≤ pairs V U D := by
  have hvu : V ⊆ U := by
    intro v hv
    obtain ⟨hz, hlo, hhi⟩ := (hV v).mp hv
    exact (hU v).mpr ⟨hz, by linarith, by linarith⟩
  refine Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (mass_mono ?_) (w_nonneg v)
  exact Finset.filter_subset_filter _ (Finset.erase_subset_erase _ hvu)

lemma pair_bound (hc : 0 < C) (hb : 0 < b) :
    ∀ᶠ T : ℝ in atTop, ∀ V U, Win T V → Near T U → Bounds C T V U →
      pairs V V (T^(-b)) ≤ (2*C)*T*log T := by
  filter_upwards [eventually_large, log_small hb zero_lt_one] with T H h
  intro V U hV hU hB
  have ht := H.pos
  have hl := H.lp
  have hlg : T^(-b) * log T ≤ 1 := by
    rw [Real.rpow_neg ht.le, inv_mul_le_iff₀ (by positivity)]
    simpa using h
  refine (pairs_core_le hV hU _).trans ((hB.count _ (by positivity) (small_radius H hb)).trans ?_)
  refine le_trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (show 1 + T^(-b) * log T ≤ 2 by linarith) hc.le)
    (by positivity : 0 ≤ T * log T)) ?_
  exact le_of_eq (by ring)

/-- For each fixed exponent the outer and inner radii can be taken at
    half and twice the exponent, with an arbitrarily small remainder. -/
lemma compare_scale (hc : 0 < C) (hb : 0 < b) (he : 0 < ε) :
    ∀ᶠ T : ℝ in atTop, ∀ V U, Bounds C T V U →
      |test V (K (T^b))| ≤ pairs V V (T^(-(b/2))) + ε*T*log T ∧
      3/2 * pairs V V (T^(-(2*b))) ≤ test V (K (T^b)) +
        (pairs V V (T^(-(b/2))) + ε*T*log T) := by
  filter_upwards [eventually_large, cost_small hc (half_pos hb) he,
    (tendsto_rpow_atTop hb).eventually (eventually_ge_atTop 4)] with T H hcost ht4
  intro V U hB
  have ht := H.pos
  have ht1 : 1 ≤ T := by linarith [H.big]
  have hD : T^(b/2) ≤ T^b * T^(-(b/2)) := by
    rw [← Real.rpow_add ht, show b + -(b/2) = b/2 by ring]
  have hE : T^(-(2*b)) ≤ T^(-(b/2)) :=
    Real.rpow_le_rpow_of_exponent_le ht1 (by linarith)
  have he' : T^b * T^(-(2*b)) ≤ 1/4 := by
    rw [← Real.rpow_add ht, show b + -(2*b) = -b by ring, Real.rpow_neg ht.le, ← one_div]
    exact one_div_le_one_div_of_le (by norm_num) ht4
  obtain ⟨h₁,h₂⟩ := compare_test hc H hB (by linarith : 1 ≤ T^b) (by positivity) hD hE he'
  exact ⟨h₁.trans (add_le_add_right hcost _),
    h₂.trans (add_le_add_right (add_le_add_right hcost _) _)⟩

end GT06
end

noncomputable section
open TG02 Filter Real MeasureTheory
namespace GT06

abbrev Family := ℝ → Finset ℝ → Prop

def Shift (W : Family) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ X : ℝ, 3 ≤ X ∧ ∀ T : ℝ, X ≤ T →
    ∃ V, W T V ∧
      (∀ v ∈ V, Xi (pt v (1/log T)) ≠ 0 ∧ Xi (pt v (1/T)) ≠ 0) ∧
      |energy T V| ≤ ε*T*log T^2

def Sparse : Prop :=
  ∀ b : ℝ, 0 < b → ∀ ε : ℝ, 0 < ε → ∃ X : ℝ, 3 ≤ X ∧ ∀ T : ℝ, X ≤ T →
    ∃ V U, Win T V ∧ Near T U ∧ pairs V U (T^(-b)) ≤ ε*T*log T

def Mean (W : Family) : Prop :=
  ∀ b : ℝ, 0 < b → ∀ ε : ℝ, 0 < ε → ∃ X : ℝ, 3 ≤ X ∧ ∀ T : ℝ, X ≤ T →
    ∃ V, W T V ∧ IntervalIntegrable (P V) volume (T^b) (2*T^b) ∧
      |(∫ t in T^b..2*T^b, P V t)/(T^b)| ≤ ε*T*log T

def raw : Family := fun T V =>
  ∀ v : ℝ, v ∈ V ↔ T < v ∧ v ≤ 2*T ∧ 0 < m v

lemma raw_eq : raw = Win := by
  funext T V
  simp only [raw, Win, pos_iff, and_comm, and_assoc]

lemma z_form : (fun y : ℝ => (1/2:ℂ)+(y:ℂ)*Complex.I) = z := by
  funext y
  rw [z, mul_comm Complex.I]

lemma displacement (rh : RiemannHypothesis) : Shift Win ↔ Sparse :=
  Conjectures.TriangleLogSaving.Tg02 rh

open scoped Classical in
def core (T : ℝ) : Finset ℝ :=
  if h : ∃ V, Win T V then h.choose else ∅

lemma core_win (rh : RiemannHypothesis) {T : ℝ} (H : Large T) : Win T (core T) := by
  have h := make_win rh H
  rw [core, dite_eq_left h]
  exact h.choose_spec

lemma core_eq {T : ℝ} {V : Finset ℝ} (hV : Win T V) : core T = V := by
  have h : ∃ V, Win T V := ⟨V, hV⟩
  rw [core, dite_eq_left h]
  exact Finset.ext fun v => (h.choose_spec v).trans (hV v).symm

def B (b T : ℝ) := pairs (core T) (core T) (T^(-b))

lemma mean_eventually (h : Mean Win) {b ε : ℝ} (hb : 0 < b) (he : 0 < ε) :
    ∀ᶠ T : ℝ in atTop, |test (core T) (K (T^b))| ≤ ε*T*log T := by
  obtain ⟨X, _, hX⟩ := h b hb ε he
  filter_upwards [eventually_ge_atTop X] with T ht
  obtain ⟨V, hV, _, hP⟩ := hX T ht
  rw [core_eq hV, ← mean_P]
  exact hP

lemma sparse_eventually (h : Sparse) {b ε : ℝ} (hb : 0 < b) (he : 0 < ε) :
    ∀ᶠ T : ℝ in atTop, B b T ≤ ε*T*log T := by
  obtain ⟨X, _, hX⟩ := h b hb ε he
  filter_upwards [eventually_ge_atTop X] with T ht
  obtain ⟨V, U, hV, hU, hP⟩ := hX T ht
  rw [B, core_eq hV]
  exact (pairs_core_le hV hU _).trans hP

/-- The core counts are first bounded uniformly in the exponent. If the
    averages vanish, the comparison at half the exponent improves this bound
    by a factor of 2/3, at the cost of changing the exponent in the input. -/
lemma budget_zero (rh : RiemannHypothesis) (h : Mean Win) : Budget B 0 := by
  obtain ⟨C, hc, hC⟩ := uniform_bounds rh
  apply contract (show 0 < 2*C by positivity)
  · intro b hb ε he
    filter_upwards [eventually_large, pair_bound hc hb] with T H hp
    obtain ⟨U,hU⟩ := make_near rh H
    have hV := core_win rh H
    exact (hp _ _ hV hU (hC T H _ _ hV hU)).trans
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right he.le) H.pos.le) H.lp.le)
  · intro b hb ε he
    filter_upwards [eventually_large, compare_scale hc (half_pos hb) (half_pos he),
      mean_eventually h (half_pos hb) (half_pos he)] with T H hp hm
    obtain ⟨U,hU⟩ := make_near rh H
    have hV := core_win rh H
    have hlow := (hp _ _ (hC T H _ _ hV hU)).2
    rw [show 2*(b/2) = b by ring, show b/2/2 = b/4 by ring] at hlow
    unfold B
    linarith only [hlow, (le_abs_self _).trans hm]

lemma sparse_iff (rh : RiemannHypothesis) : Sparse ↔ Mean Win := by
  obtain ⟨C, hc, hC⟩ := uniform_bounds rh
  constructor
  · intro h b hb ε he
    obtain ⟨X, hX⟩ := eventually_atTop.mp (eventually_large.and
      ((compare_scale hc hb (half_pos he)).and (sparse_eventually h (half_pos hb) (half_pos he))))
    refine ⟨max 3 X, le_max_left _ _, fun T ht => ?_⟩
    obtain ⟨H, hp, hs⟩ := hX T (le_of_max_le_right ht)
    obtain ⟨U,hU⟩ := make_near rh H
    have hV := core_win rh H
    refine ⟨core T, hV, int_P _ _, ?_⟩
    rw [mean_P]
    unfold B at hs
    exact (hp _ _ (hC T H _ _ hV hU)).1.trans (by linarith only [hs])
  · intro h b hb ε he
    obtain ⟨X,hX⟩ := eventually_atTop.mp (eventually_large.and
      ((budget_zero rh h b hb _ (half_pos he)).and (edge_small hc (half_pos he))))
    refine ⟨max 3 X, le_max_left _ _, fun T ht => ?_⟩
    obtain ⟨H,hbnd,herr⟩ := hX T (le_of_max_le_right ht)
    obtain ⟨U,hU⟩ := make_near rh H
    have hV := core_win rh H
    refine ⟨core T, U, hV, hU, ?_⟩
    unfold B at hbnd
    exact (boundary hc H hV hU (hC T H _ _ hV hU) (small_radius H hb)).trans
      (by linarith only [hbnd, herr])

end GT06
end

theorem Conjectures.TriangleLogSaving.Gt06 : (open scoped Classical in
RiemannHypothesis →
let ρ := fun y : ℝ => (1/2:ℂ)+(y:ℂ)*Complex.I
let m := fun y : ℝ => analyticOrderNatAt riemannZeta (ρ y)
let win := fun (T : ℝ) (V : Finset ℝ) =>
 ∀ v : ℝ, v ∈ V ↔ T < v ∧ v ≤ 2*T ∧ 0 < m v
let ξ := fun s : ℂ =>
 s*(s-1)*Complex.exp (-s*Real.log Real.pi/2)*Complex.Gamma (s/2)*riemannZeta s/2
let F := fun v h : ℝ => ξ (ρ v + (h:ℂ))
((∀ ε : ℝ, 0 < ε → ∃ X : ℝ, 3 ≤ X ∧ ∀ T : ℝ, X ≤ T →
let L := Real.log T
∃ V, win T V ∧ (∀ v ∈ V, F v (1/L) ≠ 0 ∧ F v (1/T) ≠ 0) ∧
 |∑ v ∈ V, (m v:ℝ)*Real.log ((L/T)^m v*‖F v (1/L)/F v (1/T)‖)| ≤ ε*T*L^2) ↔
(∀ b : ℝ, 0 < b → ∀ ε : ℝ, 0 < ε → ∃ X : ℝ, 3 ≤ X ∧ ∀ T : ℝ, X ≤ T →
let L := Real.log T
∃ V, win T V ∧
 let A := T^b
 let P := fun t : ℝ => ∑ v ∈ V, ∑ u ∈ V.erase v,
   (m u:ℝ)*m v*4*Real.cos (t*(u-v))/(4+(u-v)^2)
 IntervalIntegrable P MeasureTheory.volume A (2*A) ∧
 |(∫ t in A..2*A, P t)/A| ≤ ε*T*L))) := by
  intro rh
  rw [GT06.z_form]
  change GT06.Shift GT06.raw ↔ GT06.Mean GT06.raw
  rw [GT06.raw_eq]
  exact (GT06.displacement rh).trans (GT06.sparse_iff rh)
