import Conjectures.Cuts.Refute69266663d2eec4c2cf117c18.Ratios.Local
import Conjectures.Cuts.Refute69266663d2eec4c2cf117c18.Ratios.Prime

noncomputable section
namespace Annulus.Ratios

open Filter Finset

/- The sixteen frequencies form four signed blocks. Each block contributes
   the same constant term, so all logarithms of the scale cancel. -/
def budget (T u a : ℝ) := height (u / Real.sqrt (Real.log T)) + height a

def box (f : ℝ → ℝ) (u v w r : ℝ) :=
  f (u-w) + f (u-r) + f (v-w) + f (v-r)

def rectangle (f : ℝ → ℝ) (u v w r a b c d : ℝ) :=
  box f u v w r - box f u v (u-a) (v-b) -
    box f (w-c) (r-d) w r + box f (w-c) (r-d) (u-a) (v-b)

def logPair (u v w r : ℝ) :=
  2 * (height (u-v) + height (w-r) - box height u v w r)

private lemma height_add (u v : ℝ) : height (u+v) ≤ height u + height v := by
  unfold height
  rw [← Real.log_mul (by positivity) (by positivity)]
  apply Real.log_le_log (by positivity)
  nlinarith [abs_add_le u v, mul_nonneg (abs_nonneg u) (abs_nonneg v)]

private lemma height_sub (u v : ℝ) : height (u-v) ≤ height u + height v := by
  simpa only [sub_eq_add_neg, height_neg] using height_add u (-v)

private lemma height_change (u v a b : ℝ) :
    |height ((u-a)-(v-b)) - height (u-v)| ≤ height a + height b := by
  have h := height_sub a b
  have h' := height_sub (u-v) (a-b)
  have h'' := height_add ((u-a)-(v-b)) (a-b)
  rw [show u-v-(a-b) = u-a-(v-b) by ring] at h'
  rw [show u-a-(v-b)+(a-b) = u-v by ring] at h''
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private lemma height_argument {T : ℝ} (hT : 1 ≤ Real.log T) (u a : ℝ) :
    height ((u-a) / Real.sqrt (Real.log T)) ≤ budget T u a := by
  rw [sub_div, budget]
  refine (height_sub _ _).trans (add_le_add le_rfl ?_)
  unfold height
  apply Real.log_le_log (by positivity)
  rw [abs_div, abs_of_nonneg (Real.sqrt_nonneg _)]
  have h := div_le_self (abs_nonneg a) (Real.one_le_sqrt.mpr hT)
  linarith

private lemma budget_zero (T u a : ℝ) : budget T u 0 ≤ budget T u a := by
  unfold budget
  rw [height_zero]
  linarith [height_nonneg a]

private lemma budget_ge (T u a : ℝ) : height a ≤ budget T u a :=
  le_add_of_nonneg_left (height_nonneg _)

section

variable {T C : ℝ}

private lemma pair_estimate (hT : 1 ≤ Real.log T)
    (h : ∀ t : ℝ, |P T t - (Real.log (Real.log T) - height t)| ≤
      C + 5*height (t / Real.sqrt (Real.log T))) (u v a b : ℝ) :
    |P T ((u-a)-(v-b)) - (Real.log (Real.log T) - height (u-v))| ≤
      C + 6*(budget T u a + budget T v b) := by
  have hp := h ((u-a)-(v-b))
  have hr : height (((u-a)-(v-b)) / Real.sqrt (Real.log T)) ≤
      budget T u a + budget T v b := by
    rw [sub_div]
    exact (height_sub _ _).trans (add_le_add (height_argument hT u a) (height_argument hT v b))
  have hc := height_change u v a b
  rw [abs_le] at hp hc ⊢
  constructor <;> linarith [budget_ge T u a, budget_ge T v b]

private lemma box_estimate (hT : 1 ≤ Real.log T)
    (h : ∀ t : ℝ, |P T t - (Real.log (Real.log T) - height t)| ≤
      C + 5*height (t / Real.sqrt (Real.log T))) (u v w r a b c d : ℝ) :
    |box (P T) (u-a) (v-b) (w-c) (r-d) -
      (4*Real.log (Real.log T) - box height u v w r)| ≤
      4*C + 12*(budget T u a + budget T v b + budget T w c + budget T r d) := by
  have h1 := abs_le.mp (pair_estimate hT h u w a c)
  have h2 := abs_le.mp (pair_estimate hT h u r a d)
  have h3 := abs_le.mp (pair_estimate hT h v w b c)
  have h4 := abs_le.mp (pair_estimate hT h v r b d)
  unfold box
  rw [abs_le]
  constructor <;> linarith only [h1, h2, h3, h4]

end

private lemma height_symm (u v : ℝ) : height (u-v) = height (v-u) := by
  unfold height
  rw [abs_sub_comm]

private lemma box_diag (u v : ℝ) : box height u v u v = 2*height (u-v) := by
  unfold box
  rw [sub_self, sub_self, height_zero, height_symm v u]
  ring

private lemma box_symm (u v w r : ℝ) : box height w r u v = box height u v w r := by
  unfold box
  rw [height_symm w u, height_symm w v, height_symm r u, height_symm r v]
  ring

set_option maxHeartbeats 700000 in
lemma rectangle_bound :
    ∃ C : ℝ, ∀ᶠ T : ℝ in atTop, ∀ u v w r a b c d : ℝ,
      rectangle (P T) u v w r a b c d ≤
        C + 48 * (budget T u a + budget T v b + budget T w c + budget T r d) +
          logPair u v w r := by
  obtain ⟨C, _, he⟩ := prime_estimate
  refine ⟨16*C, ?_⟩
  filter_upwards [he, Real.tendsto_log_atTop.eventually (eventually_ge_atTop 1)] with T h hT
  intro u v w r a b c d
  have h1 := (abs_le.mp (box_estimate hT h u v w r 0 0 0 0)).2
  have h2 := (abs_le.mp (box_estimate hT h u v u v 0 0 a b)).1
  have h3 := (abs_le.mp (box_estimate hT h w r w r c d 0 0)).1
  have h4 := (abs_le.mp (box_estimate hT h w r u v c d a b)).2
  simp only [sub_zero, box_diag] at h1 h2 h3
  rw [box_symm u v w r] at h4
  unfold rectangle logPair
  linarith only [h1, h2, h3, h4, budget_zero T u a, budget_zero T v b,
    budget_zero T w c, budget_zero T r d]

lemma exp_budget {T : ℝ} (hT : 1 ≤ Real.log T) (u a : ℝ) :
    Real.exp (48 * budget T u a) = shiftCost T 48 u a := by
  have hs := Real.sqrt_pos_of_pos (by linarith : 0 < Real.log T)
  unfold budget height shiftCost
  rw [mul_add, Real.exp_add, abs_div, abs_of_pos hs,
    show (48 : ℝ) = ((48 : ℕ) : ℝ) by norm_num, Real.exp_nat_mul, Real.exp_nat_mul,
    Real.exp_log (by positivity), Real.exp_log (by positivity)]

/- The two possible pairings come from the determinant identity for differences. -/
private def weight (t : ℝ) : ℝ := 1 + |t|

private lemma weight_pos (t : ℝ) : 0 < weight t := by unfold weight; positivity

private lemma determinant (u v w r : ℝ) :
    |u-v| * |w-r| ≤ |u-w| * |v-r| + |u-r| * |v-w| := by
  rw [← abs_mul, ← abs_mul, ← abs_mul,
    show (u-v)*(w-r) = (u-w)*(v-r) - (u-r)*(v-w) by ring]
  exact abs_sub _ _

private lemma weight_pair (u v w r : ℝ) :
    weight (u-v)*weight (w-r) ≤
      weight (u-w)*weight (v-r) + weight (u-r)*weight (v-w) := by
  have h1 := abs_sub_le u w v
  have h2 := abs_sub_le u r v
  have h3 := abs_sub_le w u r
  have h4 := abs_sub_le w v r
  rw [abs_sub_comm w v] at h1 h4
  rw [abs_sub_comm r v] at h2
  rw [abs_sub_comm w u] at h3
  unfold weight
  linarith [determinant u v w r]

private lemma fraction {Q A B : ℝ} (hQ : 0 < Q) (hA : 0 < A) (hB : 0 < B) (h : Q ≤ A+B) :
    (Q/(A*B))^2 ≤ 2*((1/A)^2+(1/B)^2) := by
  calc
    _ ≤ ((A+B)/(A*B))^2 := by gcongr
    _ = (1/A + 1/B)^2 := by
      have he : (A+B)/(A*B) = 1/A + 1/B := by
        field_simp
        ring
      rw [he]
    _ ≤ _ := by nlinarith [sq_nonneg (1/A - 1/B)]

private lemma exp_height (u : ℝ) : Real.exp (height u) = weight u :=
  Real.exp_log (weight_pos _)

private lemma exp_box (u v w r : ℝ) :
    Real.exp (box height u v w r) =
      (weight (u-w)*weight (v-r))*(weight (u-r)*weight (v-w)) := by
  unfold box
  simp only [Real.exp_add, exp_height]
  ring

lemma exp_logPair (u v w r : ℝ) :
    Real.exp (logPair u v w r) ≤ 2 * pairCost u v w r := by
  rw [logPair, two_mul, Real.exp_add, ← sq, Real.exp_sub, Real.exp_add,
    exp_height, exp_height, exp_box]
  refine (fraction (mul_pos (weight_pos _) (weight_pos _))
    (mul_pos (weight_pos _) (weight_pos _)) (mul_pos (weight_pos _) (weight_pos _))
    (weight_pair u v w r)).trans ?_
  unfold weight pairCost
  simp only [mul_pow, one_div, mul_inv_rev, inv_pow]
  exact le_of_eq (by ring)

/- Expand the local coefficient into the four blocks and sum the cubic errors. -/
private lemma phase_product (s u w : ℝ) :
    phase s u * star (phase s w) = phase s (u-w) := by
  rw [← phase_neg]
  unfold phase
  rw [← e_add, sub_eq_add_neg, add_mul]

private lemma phase_box (s u v w r : ℝ) :
    ((phase s u + phase s v)*star (phase s w + phase s r)).re =
      box (fun t ↦ (phase s t).re) u v w r := by
  rw [star_add, add_mul, mul_add, mul_add]
  simp only [phase_product, Complex.add_re, box]
  ring

private lemma first_eq (s u v w r : ℝ) :
    first s u v w r = (phase s u + phase s v) - (phase s w + phase s r) := by
  unfold first
  ring

private lemma coeff_expand (s u v w r a b c d : ℝ) :
    (coeff s u v w r a b c d).re =
      rectangle (fun t ↦ (phase s t).re) u v w r a b c d := by
  rw [coeff, first_eq, first_eq, star_sub, sub_mul, mul_sub, mul_sub]
  simp only [Complex.sub_re, phase_box, rectangle]
  ring

set_option maxHeartbeats 600000 in
private lemma sum_coeff (T u v w r a b c d : ℝ) :
    (∑ p ∈ primes T, radius T p^2 * (coeff (x T p) u v w r a b c d).re) =
      rectangle (P T) u v w r a b c d := by
  simp only [coeff_expand, rectangle, box, phase, P_eq, mul_sub, mul_add,
    sum_sub_distrib, sum_add_distrib]

private lemma radius_nonneg (T : ℝ) (p : ℕ) : 0 ≤ radius T p := by
  unfold radius
  positivity

private lemma radius_inv {T : ℝ} (hT : 0 < Real.log T) {p : ℕ} (hp : p ∈ primes T) :
    radius T p ≤ (Real.sqrt p)⁻¹ := by
  have h := x_nonneg hT (mem_filter.mp hp).2
  unfold radius
  rw [← one_div]
  exact div_le_div_of_nonneg_right (Real.exp_le_one_iff.mpr (neg_nonpos.mpr h))
    (Real.sqrt_nonneg _)

private lemma radius_le {T : ℝ} (hT : 0 < Real.log T) {p : ℕ} (hp : p ∈ primes T) :
    radius T p ≤ 3/4 := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (mem_filter.mp hp).2.two_le
  have hs : (4 : ℝ)/3 ≤ Real.sqrt p := Real.le_sqrt_of_sq_le (by linarith)
  refine (radius_inv hT hp).trans ?_
  rw [← one_div, div_le_iff₀ (by linarith)]
  linarith

def totalError := ∑' n : ℕ, ((n : ℝ)^(3/2 : ℝ))⁻¹

private lemma cube_bound {T : ℝ} (hT : 0 < Real.log T) :
    ∑ p ∈ primes T, radius T p^3 ≤ totalError := by
  have hsum := Real.summable_nat_rpow_inv.mpr (by norm_num : (1 : ℝ) < 3/2)
  refine le_trans ?_ (hsum.sum_le_tsum (primes T) (fun _ _ ↦ by positivity))
  apply sum_le_sum
  intro p hp
  refine (pow_le_pow_left₀ (radius_nonneg _ _) (radius_inv hT hp) 3).trans ?_
  rw [inv_pow, Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast (Nat.cast_nonneg p)]
  norm_num

lemma product_estimate {T : ℝ} (hT : 0 < Real.log T) (hn : 2 ≤ N T)
    (u v w r a b c d : ℝ) :
    ‖∏ p ∈ primes T, four T p u v w r a b c d‖ ≤
      Real.exp (rectangle (P T) u v w r a b c d + cubic*totalError) := by
  rw [norm_prod]
  refine (Finset.prod_le_prod₀ (s := primes T)
    (fun p _ ↦ norm_nonneg (four T p u v w r a b c d))
    (fun p hp ↦ four_bound hn (radius_nonneg T p) (radius_le hT hp) u v w r a b c d)).trans ?_
  rw [← Real.exp_sum, sum_add_distrib, ← mul_sum, sum_coeff, Real.exp_le_exp]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (cube_bound hT) cubic_pos.le)

lemma eventually_N : ∀ᶠ T : ℝ in atTop, 2 ≤ N T := by
  filter_upwards [(tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 0.02)).eventually
    (eventually_ge_atTop ((2 : ℕ) : ℝ))] with T h
  exact Nat.le_floor h

end Annulus.Ratios

namespace Annulus

open Ratios Filter

theorem euler_bound :
    ∃ (A : ℝ) (k : ℕ), 0 < A ∧ ∀ᶠ T : ℝ in Filter.atTop,
      ∀ u v w r a b c d : ℝ,
      ‖∏ p ∈ primes T, four T p u v w r a b c d‖ ≤
        A * shiftCost T k u a * shiftCost T k v b * shiftCost T k w c *
          shiftCost T k r d * pairCost u v w r := by
  obtain ⟨C, hC⟩ := rectangle_bound
  let K := C + cubic*totalError
  refine ⟨Real.exp K * 2, 48, by positivity, ?_⟩
  filter_upwards [hC, eventually_N, Real.tendsto_log_atTop.eventually (eventually_ge_atTop 1)]
    with T h hn hT
  intro u v w r a b c d
  refine (product_estimate (by linarith : 0 < Real.log T) hn u v w r a b c d).trans ?_
  calc
    _ ≤ Real.exp (K + 48*budget T u a + 48*budget T v b +
          48*budget T w c + 48*budget T r d + logPair u v w r) := by
      rw [Real.exp_le_exp]
      unfold K
      linarith only [h u v w r a b c d]
    _ ≤ _ := by
      rw [Real.exp_add]
      refine (mul_le_mul_of_nonneg_left (exp_logPair u v w r) (Real.exp_pos _).le).trans ?_
      simp only [Real.exp_add, exp_budget hT]
      exact le_of_eq (by ring)

end Annulus
