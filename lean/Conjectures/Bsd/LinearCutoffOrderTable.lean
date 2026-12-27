import Mathlib

/-!
The grid has logarithmic size. A fixed compact Taylor estimate pays for
extrapolation on every row, and an absolutely summable Euler product
estimate pays for finite prime cutoffs. The last step recovers the order
from any array of samples within the stated error thresholds.
-/

noncomputable section
namespace CutGrid
open Finset

def node (d i : ℕ) : ℂ := 3 + (i : ℂ) / ((d : ℂ) + 1)
def w (d : ℕ) (x : ℂ) (i : ℕ) := (Lagrange.basis (range (d+1)) (node d) i).eval x

lemma step_norm (d : ℕ) : ‖(d : ℂ) + 1‖ = (d : ℝ) + 1 := by
  rw [← Nat.cast_succ, Complex.norm_natCast, Nat.cast_succ]

lemma step_ne (d : ℕ) : (d : ℂ) + 1 ≠ 0 := by
  exact_mod_cast Nat.succ_ne_zero d

lemma node_norm {d i : ℕ} (hi : i ∈ range (d+1)) : ‖node d i‖ ≤ 4 := by
  have h : (i : ℝ) ≤ d := by exact_mod_cast Nat.le_of_lt_succ (mem_range.mp hi)
  refine (norm_add_le ..).trans ?_
  rw [norm_div, step_norm, Complex.norm_natCast]
  have he : (i : ℝ) / (d + 1) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  norm_num
  linarith

lemma node_inj (d : ℕ) : Function.Injective (node d) := by
  intro i j h
  exact_mod_cast (div_left_inj₀ (step_ne d)).mp (add_left_cancel h)

lemma grid_den (i k : ℕ) :
    ∏ j ∈ (range (i+k+1)).erase i, ‖(i : ℂ) - (j : ℂ)‖ =
    (i.factorial : ℝ) * k.factorial := by
  induction k with
  | zero =>
    rw [add_zero, range_add_one, erase_insert notMem_range_self, Nat.factorial_zero,
      Nat.cast_one, mul_one, Nat.factorial_eq_prod_range_add_one, Nat.cast_prod,
      ← prod_range_reflect (fun j => ‖(i : ℂ) - (j : ℂ)‖)]
    apply prod_congr rfl
    intro j hj
    have h : i = (i - 1 - j) + (j+1) := by have := mem_range.mp hj; omega
    have hh : (i : ℂ) - ((i-1-j : ℕ) : ℂ) = ((j+1 : ℕ) : ℂ) := by
      rw [sub_eq_iff_eq_add', ← Nat.cast_add, ← h]
    rw [hh, Complex.norm_natCast]
  | succ k ih =>
    rw [← add_assoc, range_add_one, erase_insert_of_ne (by omega : i+k+1 ≠ i),
      prod_insert (notMem_mono (erase_subset _ _) notMem_range_self), ih]
    have h : (i : ℂ) - ((i+k+1 : ℕ) : ℂ) = -((k+1 : ℕ) : ℂ) := by push_cast; ring
    rw [h, norm_neg, Complex.norm_natCast, Nat.factorial_succ, Nat.cast_mul]
    ring


lemma weight_bound {d i : ℕ} (hi : i ∈ range (d+1)) {x : ℂ} (hx : ‖x‖ ≤ 2) :
    ‖w d x i‖ ≤ ((6 : ℝ)*(d+1))^d / d.factorial * (d.choose i : ℝ) := by
  have hi' := Nat.le_of_lt_succ (mem_range.mp hi)
  have den := grid_den i (d-i)
  rw [Nat.add_sub_of_le hi'] at den
  have iden : (d.factorial : ℝ) =
      (d.choose i : ℝ) * i.factorial * (d-i).factorial := by
    exact_mod_cast (Nat.choose_mul_factorial_mul_factorial hi').symm
  have cp : 0 < (d.choose i : ℝ) := by exact_mod_cast Nat.choose_pos hi'
  have value (j : ℕ) :
      ‖(Lagrange.basisDivisor (node d i) (node d j)).eval x‖ =
        ‖x - node d j‖ * ((d : ℝ)+1) / ‖(i : ℂ) - (j : ℂ)‖ := by
    have eq : node d i - node d j = ((i : ℂ)-j) / ((d : ℂ)+1) := by
      unfold node
      rw [sub_div]
      ring
    simp only [Lagrange.basisDivisor, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_sub, Polynomial.eval_X, norm_mul, eq,
      norm_div, step_norm, inv_div]
    ring
  rw [w, Lagrange.basis, Polynomial.eval_prod, norm_prod]
  simp_rw [value]
  rw [prod_div_distrib, den]
  have num : ∏ j ∈ (range (d+1)).erase i, ‖x - node d j‖ * ((d : ℝ) + 1) ≤
      (6 * ((d : ℝ)+1))^d := by
    have card : ((range (d+1)).erase i).card = d := by rw [card_erase_of_mem hi]; simp
    have h : ∏ _j ∈ (range (d+1)).erase i, (6 * ((d : ℝ)+1)) = (6*((d:ℝ)+1))^d := by
      rw [prod_const, card]
    rw [← h]
    apply prod_le_prod₀ (fun _ _ => by positivity)
    intro j hj
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact (norm_sub_le ..).trans (by linarith [node_norm (mem_of_mem_erase hj)])
  apply (div_le_div_of_nonneg_right num (by positivity)).trans_eq
  rw [iden]
  field_simp

lemma weight_sum (d : ℕ) {x : ℂ} (hx : ‖x‖ ≤ 2) :
    ∑ i ∈ range (d+1), ‖w d x i‖ ≤ 3 * (64 : ℝ)^d := by
  have h : Real.exp ((d : ℝ)+1) ≤ 3 * (3 : ℝ)^d := by
    rw [Real.exp_add, ← mul_one (d : ℝ), Real.exp_nat_mul, mul_comm]
    have exp1 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
    exact mul_le_mul exp1 (pow_le_pow_left₀ (by positivity) exp1 d) (by positivity) (by norm_num)
  apply (sum_le_sum fun i hi => weight_bound hi hx).trans
  rw [← mul_sum, ← Nat.cast_sum, Nat.sum_range_choose, Nat.cast_pow, Nat.cast_ofNat]
  calc
    _ = (12 : ℝ)^d * (((d : ℝ)+1)^d / d.factorial) := by
      rw [mul_pow, show (12 : ℝ) = 6*2 by norm_num, mul_pow]
      ring
    _ ≤ (12 : ℝ)^d * (3*3^d) := mul_le_mul_of_nonneg_left
      ((Real.pow_div_factorial_le_exp _ (by positivity) d).trans h) (by positivity)
    _ = 3 * (36 : ℝ)^d := by rw [show (36 : ℝ) = 12*3 by norm_num, mul_pow]; ring
    _ ≤ _ := by gcongr; norm_num

lemma interpolate {d : ℕ} (P : Polynomial ℂ) (hp : P.natDegree ≤ d) (x : ℂ) :
    P.eval x = ∑ i ∈ range (d+1), w d x i * P.eval (node d i) := by
  have hd : P.degree < ((range (d+1)).card : WithBot ℕ) := by
    apply Polynomial.degree_le_natDegree.trans_lt
    rw [card_range]
    exact_mod_cast Nat.lt_succ_of_le hp
  have h := congrArg (Polynomial.eval x) (Lagrange.eq_interpolate (node_inj d).injOn hd)
  rw [Lagrange.interpolate_apply, Polynomial.eval_finsetSum] at h
  apply h.trans
  apply sum_congr rfl
  intro i _
  rw [Polynomial.eval_mul, Polynomial.eval_C, mul_comm]
  rfl

theorem grid_error (d : ℕ) {P : Polynomial ℂ} (hp : P.natDegree ≤ d)
    {f : ℂ → ℂ} {x : ℂ} (hx : ‖x‖ ≤ 2) {y : ℕ → ℂ} {A B : ℝ} (ha : 0 ≤ A) (hb : 0 ≤ B)
    (hf : ∀ z : ℂ, ‖z‖ ≤ 4 → ‖f z - P.eval z‖ ≤ A)
    (hy : ∀ i ∈ range (d+1), ‖f (node d i) - y i‖ ≤ B) :
    ‖f x - ∑ i ∈ range (d+1), w d x i * y i‖ ≤ A + 3 * 64^d * (A+B) := by
  refine (norm_sub_le_norm_sub_add_norm_sub _ (P.eval x) _).trans
    (add_le_add (hf _ (by linarith)) ?_)
  rw [interpolate P hp, ← sum_sub_distrib]
  apply (norm_sum_le ..).trans
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (weight_sum d hx) (add_nonneg ha hb))
  rw [sum_mul]
  refine sum_le_sum fun i hi => ?_
  rw [← mul_sub, norm_mul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  apply (norm_sub_le_norm_sub_add_norm_sub _ (f (node d i)) _).trans
  rw [norm_sub_rev (P.eval _)]
  exact add_le_add (hf _ (node_norm hi)) (hy _ hi)


/-- The interpolation grid loses at most six binary digits per node. -/
lemma grid_scale (j n d : ℕ) (hd : d = (j+1)*Nat.log 2 (n+1))
    {M C : ℝ} (hm : 0 ≤ M) (hc : 0 ≤ C) :
    ((n : ℝ)+1)^j * (M/2^(10*d) + 3 * 64^d *
       (M/2^(10*d) + C/((n : ℝ)+1)^(7*(j+1)))) ≤ 4 * 2^j * M + 3*C := by
  let b := Nat.log 2 (n+1)
  let N := (n : ℝ)+1
  have hn : 1 ≤ N := by unfold N; simp
  have hn' : 0 < N := by linarith
  have hlo : (2 : ℝ)^b ≤ N := by
    unfold N b
    exact_mod_cast Nat.pow_log_le_self 2 (Nat.succ_ne_zero n)
  have hhi : N ≤ (2 : ℝ)^(b+1) := by
    unfold N b
    exact_mod_cast (Nat.lt_pow_succ_log_self (by decide : 1 < 2) (n+1)).le
  have hu : N^j ≤ 2^j * (2:ℝ)^d := by
    apply (pow_le_pow_left₀ hn'.le hhi j).trans
    rw [← pow_mul, ← pow_add]
    apply pow_le_pow_right₀ (by norm_num)
    change d = (j+1)*b at hd
    rw [hd]
    nlinarith
  have hw : (64:ℝ)^d ≤ N^(6*(j+1)) := by
    change d = (j+1)*b at hd
    rw [show (64 : ℝ) = 2^6 by norm_num, ← pow_mul, hd, ← mul_assoc, mul_comm _ b, pow_mul]
    exact pow_le_pow_left₀ (by positivity) hlo _
  have first : N^j * 64^d * (M/2^(10*d)) ≤ 2^j * M := by
    calc
      _ ≤ (2^j*2^d) * 64^d * (M/2^(10*d)) := by gcongr
      _ = 2^j * M * (2^d * 64^d / 2^(10*d)) := by ring
      _ ≤ 2^j * M := by
        apply mul_le_of_le_one_right (by positivity)
        rw [div_le_one (by positivity), show (64:ℝ) = 2^6 by norm_num, ← pow_mul, ← pow_add]
        exact pow_le_pow_right₀ (by norm_num) (by omega)
  have base : N^j * (M/2^(10*d)) ≤ 2^j * M := by
    apply le_trans _ first
    exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by positivity)
      (one_le_pow₀ (by norm_num))) (by positivity)
  have last : N^j * 64^d * (C/N^(7*(j+1))) ≤ C := by
    have hw' : N^j * 64^d ≤ N^(7*(j+1)) := by
      apply (mul_le_mul_of_nonneg_left hw (by positivity : 0 ≤ N^j)).trans
      rw [← pow_add]
      exact pow_le_pow_right₀ hn (by omega)
    apply (mul_le_mul_of_nonneg_right hw' (by positivity : 0 ≤ C/N^(7*(j+1)))).trans_eq
    exact mul_div_cancel₀ _ (by positivity)
  change N^j * (M/2^(10*d) + 3 * 64^d * (M/2^(10*d) + C/N^(7*(j+1)))) ≤ _
  linarith only [first, base, last]

end CutGrid
end

noncomputable section
namespace CutEuler
open Finset Filter

lemma prod_dev {ι : Type*} (f : ι → ℂ) (s : Finset ι) :
    ‖(∏ i ∈ s, f i) - 1‖ + 1 ≤ Real.exp (∑ i ∈ s, ‖f i - 1‖) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [prod_insert hi, sum_insert hi, Real.exp_add]
    apply le_trans _ (mul_le_mul (Real.add_one_le_exp _) ih (by positivity) (by positivity))
    let z := ∏ i ∈ s, f i
    have nz : ‖z‖ ≤ ‖z-1‖ + 1 := by
      simpa using norm_sub_le_norm_sub_add_norm_sub z (1:ℂ) 0
    change ‖f i * z - 1‖ + 1 ≤ (‖f i - 1‖ + 1) * (‖z - 1‖ + 1)
    rw [show f i * z - 1 = (f i-1)*z + (z-1) by ring]
    have h := norm_add_le ((f i-1)*z) (z-1)
    rw [norm_mul] at h
    nlinarith [mul_le_mul_of_nonneg_left nz (norm_nonneg (f i-1))]

lemma prod_shift {ι : Type*} (f : ι → ℂ) (s : Finset ι) {C D : ℝ}
    (hc : (∑ i ∈ s, ‖f i-1‖) ≤ C) (hd : (∑ i ∈ s, ‖f i-1‖) ≤ D) :
    ‖(∏ i ∈ s, f i) - 1‖ ≤ Real.exp C * D := by
  let v := ∑ i ∈ s, ‖f i-1‖
  have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-v)) (Real.exp_pos v).le
  rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at h
  have hv : 0 ≤ v := sum_nonneg (fun _ _ => norm_nonneg _)
  apply le_trans _ (mul_le_mul (Real.exp_le_exp.mpr hc) hd hv (Real.exp_pos _).le)
  change _ ≤ Real.exp v * v
  have g : ‖(∏ i ∈ s, f i) - 1‖ + 1 ≤ Real.exp v := prod_dev f s
  linarith

def major (p : Nat.Primes) : ℝ := 4 * (1 / ((p : ℕ) : ℝ)^2)
def total : ℝ := ∑' p, major p

lemma major_nn (p) : 0 ≤ major p := by unfold major; positivity

lemma major_sum (s : Finset Nat.Primes) : ∑ p ∈ s, major p ≤ total := by
  have hc : Summable major :=
    ((Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2)).subtype Nat.Prime).mul_left 4
  exact hc.sum_le_tsum s (fun p _ => major_nn p)

lemma nonneg : 0 ≤ total := tsum_nonneg major_nn


def early (n : ℕ) : Finset Nat.Primes := (range (n+1)).subtype Nat.Prime

lemma tail {j n : ℕ} (f : Nat.Primes → ℂ)
    (h : ∀ p, ‖f p - 1‖ ≤ 4 / ((p : ℕ) : ℝ)^(9+10*j))
    (s : Finset Nat.Primes) (late : ∀ p ∈ s, n+1 ≤ p.val) :
    ∑ p ∈ s, ‖f p-1‖ ≤ total / ((n : ℝ)+1)^(7*(j+1)) := by
  apply le_trans _ (div_le_div_of_nonneg_right (major_sum s) (by positivity))
  rw [Finset.sum_div]
  apply Finset.sum_le_sum
  intro p hp
  apply (h p).trans
  have h1 : (1 : ℝ) ≤ ((p : ℕ) : ℝ) := by exact_mod_cast (p.property.one_le)
  have h2 : (n : ℝ)+1 ≤ ((p : ℕ) : ℝ) := by exact_mod_cast late p hp
  unfold major
  rw [← mul_div_assoc, mul_one, ← div_mul_eq_div_div]
  apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
  apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h2 _) (by positivity)).trans
  rw [← pow_add]
  exact pow_le_pow_right₀ h1 (by omega)

lemma all_sum {j : ℕ} (f : Nat.Primes → ℂ)
    (h : ∀ p, ‖f p - 1‖ ≤ 4 / ((p : ℕ) : ℝ)^(9+10*j))
    (s : Finset Nat.Primes) : ∑ p ∈ s, ‖f p-1‖ ≤ total := by
  simpa using tail (n := 0) f h s (fun p _ => p.property.one_le)

def budget : ℝ := Real.exp total * total * Real.exp total
lemma budget_nn : 0 ≤ budget := by have := nonneg; unfold budget; positivity

theorem uniform_tail {j n : ℕ} (f : Nat.Primes → ℂ) {z : ℂ} (hp : HasProd f z)
    (h : ∀ p, ‖f p - 1‖ ≤ 4 / ((p : ℕ) : ℝ)^(9+10*j)) :
    ‖z - ∏ p ∈ early n, f p‖ ≤ budget / ((n : ℝ)+1)^(7*(j+1)) := by
  have ht : Tendsto (fun s : Finset Nat.Primes => ∏ p ∈ s, f p) atTop (nhds z) := hp
  apply le_of_tendsto ((ht.sub_const (∏ p ∈ early n, f p)).norm)
  filter_upwards [eventually_ge_atTop (early n)] with s hs
  let a := ∏ p ∈ early n, f p
  let b := ∏ p ∈ s \ early n, f p
  have ha : ‖a‖ ≤ Real.exp total := by
    have ha' : ‖a - 1‖ + 1 ≤ Real.exp total :=
      (prod_dev _ _).trans (Real.exp_le_exp.mpr (all_sum f h _))
    apply le_trans _ ha'
    simpa using norm_sub_le_norm_sub_add_norm_sub a (1:ℂ) 0
  have hl : ∀ p ∈ s \ early n, n+1 ≤ p.val := by
    intro p hps
    have hx := (mem_sdiff.mp hps).2
    exact not_lt.mp (fun hlt => hx (mem_subtype.mpr (mem_range.mpr hlt)))
  have hb : ‖b - 1‖ ≤ Real.exp total * (total / ((n : ℝ)+1)^(7*(j+1))) :=
    prod_shift f _ (all_sum f h _) (tail f h _ hl)
  change ‖(∏ p ∈ s, f p) - a‖ ≤ _
  rw [← prod_sdiff hs]
  change ‖b * a - a‖ ≤ _
  rw [← sub_one_mul, norm_mul]
  apply (mul_le_mul hb ha (norm_nonneg _) (by have := nonneg; positivity)).trans_eq
  unfold budget
  ring


theorem nontrivial_product (L : ℂ → ℂ) (f : ℂ → Nat.Primes → ℂ)
    (hs : ∀ s : ℂ, 3 / 2 < s.re → HasProd (f s) (L s))
    (hf : ∀ s p (j : ℕ), 11 + 10 * (j : ℝ) ≤ s.re →
      ‖f s p - 1‖ ≤ 4 / ((p : ℕ) : ℝ) ^ (9 + 10 * j)) :
    ∃ z, L z ≠ 0 := by
  obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt budget (show (1:ℝ) < 2 by norm_num)
  let z : ℂ := 11 + 10 * (j : ℂ)
  have he : 11 + 10 * (j : ℝ) ≤ z.re := by simp [z]
  have ht := uniform_tail (n := 1) (f z) (hs z (by linarith [Nat.cast_nonneg (α := ℝ) j]))
    (fun p => hf z p j he)
  have eq : early 1 = ∅ := by
    ext p
    simp only [notMem_empty, iff_false]
    exact fun h => (not_lt.mpr p.property.two_le) (mem_range.mp (mem_subtype.mp h))
  refine ⟨z, fun hz => ?_⟩
  rw [hz, eq, prod_empty, zero_sub, norm_neg, norm_one, Nat.cast_one,
    le_div_iff₀ (by positivity), one_mul] at ht
  exact (not_le_of_gt hj) ((pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
    (by omega : j ≤ 7*(j+1))).trans (by norm_num at ht; exact ht))

end CutEuler
end

namespace CutLocal

noncomputable def fac (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (s : ℂ)
    (p : Nat.Primes) : ℂ :=
  letI : Fact (Nat.Prime (p : ℕ)) := ⟨p.property⟩
  let P := (E.baseChange (Padic (p : ℕ))).localPolynomial (PadicInt (p : ℕ))
  (P.eval₂ (Int.castRingHom ℂ) (((p : ℕ) : ℂ) ^ (-s)))⁻¹

-- At most one point at infinity and one point per pair of coordinates.
private theorem point_bound {K : Type*} [Field K] [Finite K] (W : WeierstrassCurve.Affine K) :
    Nat.card W.Point ≤ Nat.card K ^ 2 + 1 := by
  rw [Nat.card_congr W.nonsingularPointEquiv]
  change Nat.card (Option {xy : K × K // W.Nonsingular xy.1 xy.2}) ≤ _
  rw [Finite.card_option, sq, ← Nat.card_prod]
  exact Nat.add_le_add_right (Finite.card_subtype_le _) _

open Polynomial in
private theorem good_bound {p m : ℕ} (hp : 2 ≤ p) (hm : m ≤ p ^ 2 + 1)
    {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖(1 - C ((p : ℤ) + 1 - m) * X + C (p : ℤ) * X ^ 2).eval₂ (Int.castRingHom ℂ) z - 1‖ ≤
      2 * ((p : ℝ) ^ 2 * ‖z‖) := by
  simp only [eval₂_add, eval₂_sub, eval₂_one, eval₂_mul, eval₂_C, eval₂_pow, eval₂_X,
    Int.coe_castRingHom, Int.cast_natCast]
  have hp' : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have hm' : (m : ℝ) ≤ (p : ℝ) ^ 2 + 1 := by exact_mod_cast hm
  have ha : ‖(((p : ℤ) + 1 - m : ℤ) : ℂ)‖ ≤ (p : ℝ) ^ 2 := by
    rw [Complex.norm_intCast, abs_le]
    push_cast
    constructor <;> nlinarith [Nat.cast_nonneg (α := ℝ) m]
  have hz' : ‖z‖ ^ 2 ≤ ‖z‖ := by nlinarith [norm_nonneg z]
  rw [show ∀ a b : ℂ, 1 - a + b - 1 = b - a by intros; ring]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul, Complex.norm_natCast, norm_pow, norm_mul, two_mul]
  exact add_le_add (mul_le_mul (by nlinarith) hz' (sq_nonneg _) (sq_nonneg _))
    (mul_le_mul_of_nonneg_right ha (norm_nonneg z))

private theorem polynomial_bound {p : ℕ} [Fact p.Prime] (W : WeierstrassCurve (Padic p))
    {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖(W.localPolynomial (PadicInt p)).eval₂ (Int.castRingHom ℂ) z - 1‖ ≤
      2 * ((p : ℝ) ^ 2 * ‖z‖) := by
  have hp : p.Prime := Fact.out
  have hp' : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hlinear : ‖z‖ ≤ 2 * ((p : ℝ) ^ 2 * ‖z‖) := by
    rw [← mul_assoc]
    exact le_mul_of_one_le_left (norm_nonneg _) (by nlinarith)
  have hc : Nat.card (IsLocalRing.ResidueField (PadicInt p)) = p := by
    rw [Nat.card_congr (PadicInt.residueField (p := p)).toEquiv, Nat.card_zmod]
  unfold WeierstrassCurve.localPolynomial
  rw [hc]
  split
  · have := Nat.finite_of_card_ne_zero (hc.trans_ne hp.ne_zero)
    have hm := point_bound (((W.minimal (PadicInt p)).reduction (PadicInt p)).toAffine)
    rw [hc] at hm
    exact good_bound hp.two_le hm hz
  · split
    · simpa [Polynomial.eval₂_sub] using hlinear
    · split
      · simpa [Polynomial.eval₂_add] using hlinear
      · simpa using (norm_nonneg z).trans hlinear

private theorem inv_bound {w : ℂ} {B : ℝ} (hB : 4 ≤ B) (hw : ‖w - 1‖ ≤ 2 / B) :
    ‖w⁻¹ - 1‖ ≤ 4 / B := by
  have hb : 0 < B := by linarith
  have hhalf : 1 / 2 ≤ ‖w‖ := by
    have h := norm_sub_norm_le (1 : ℂ) w
    rw [norm_one, norm_sub_rev] at h
    have h' : 2 / B ≤ 1 / 2 := by rw [div_le_iff₀ hb]; linarith
    linarith
  have hn : w ≠ 0 := norm_pos_iff.mp (by linarith)
  rw [show w⁻¹ - 1 = (1 - w) / w by field_simp, norm_div, norm_sub_rev,
    div_le_iff₀ (norm_pos_iff.mpr hn)]
  refine hw.trans ?_
  rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right hb]
  linarith

theorem bound (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (s : ℂ) (p : Nat.Primes)
    (j : ℕ) (hs : 11 + 10 * (j : ℝ) ≤ s.re) :
    ‖fac E s p - 1‖ ≤ 4 / ((p : ℕ) : ℝ) ^ (9 + 10 * j) := by
  have : Fact (Nat.Prime (p : ℕ)) := ⟨p.property⟩
  have hp : (2 : ℝ) ≤ (p : ℕ) := by exact_mod_cast p.property.two_le
  have hp1 : (1 : ℝ) ≤ (p : ℕ) := one_le_two.trans hp
  have hB : (4 : ℝ) ≤ ((p : ℕ) : ℝ) ^ (9 + 10 * j) := by
    calc
      _ ≤ ((p : ℕ) : ℝ) ^ 2 := by nlinarith
      _ ≤ _ := pow_le_pow_right₀ hp1 (by omega)
  have hz := Complex.norm_prime_cpow_le_one_half p (s := s) (by linarith [Nat.cast_nonneg (α := ℝ) j])
  unfold fac
  apply inv_bound hB
  refine (polynomial_bound _ (hz.trans (by norm_num))).trans ?_
  rw [show (2 : ℝ) / ((p : ℕ) : ℝ) ^ (9 + 10 * j) =
      2 * (1 / ((p : ℕ) : ℝ) ^ (9 + 10 * j)) by rw [mul_one_div]]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rw [← le_div_iff₀' (show 0 < ((p : ℕ) : ℝ) ^ 2 by positivity), div_div, ← pow_add, one_div,
    ← Real.rpow_natCast, ← Real.rpow_neg (Nat.cast_nonneg _),
    Complex.norm_natCast_cpow_of_pos p.property.pos, Complex.neg_re]
  apply Real.rpow_le_rpow_of_exponent_le hp1
  apply neg_le_neg
  push_cast
  linarith

end CutLocal

namespace CutTaylor

open Finset Polynomial

/-- Absolute convergence at radius `4 * 2^10` controls every Taylor remainder
on the closed disk of radius four, with a single constant for all degrees. -/
theorem poly_approx (f : ℂ → ℂ) (hf : Differentiable ℂ f) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ d : ℕ, ∃ P : Polynomial ℂ, P.natDegree ≤ d ∧
      ∀ z : ℂ, ‖z‖ ≤ 4 → ‖f z - P.eval z‖ ≤ M / (2 : ℝ) ^ (10 * d) := by
  let a (n : ℕ) := (n.factorial : ℂ)⁻¹ * iteratedDeriv n f 0
  have series (w : ℂ) : HasSum (fun n : ℕ => a n * w ^ n) (f w) := by
    simpa only [a, sub_zero, smul_eq_mul, mul_assoc, mul_left_comm, mul_comm] using
      Complex.hasSum_taylorSeries_of_entire hf 0 w
  let q : ℝ := 2 ^ 10
  have hq : 1 ≤ q := by norm_num [q]
  let R : ℂ := ↑(4 * q)
  have hR : ‖R‖ = 4 * q := by
    rw [show R = ↑(4 * q) from rfl, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  let b (n : ℕ) := ‖a n * R ^ n‖
  have hb : Summable b := (series R).summable.norm
  refine ⟨∑' n, b n, tsum_nonneg (fun _ => norm_nonneg _), ?_⟩
  intro d
  refine ⟨∑ n ∈ range (d + 1), monomial n (a n), ?_, ?_⟩
  · exact natDegree_sum_le_of_forall_le _ _ fun n hn =>
      (natDegree_monomial_le _).trans (Nat.le_of_lt_succ (mem_range.mp hn))
  intro z hz
  simp only [eval_finsetSum, eval_monomial, pow_mul]
  have tail := (hasSum_nat_add_iff' (d + 1)).mpr (series z)
  have majorant := (hasSum_nat_add_iff' (d + 1)).mpr hb.hasSum
  refine (tail.norm_le_of_bounded (majorant.div_const (q ^ d)) ?_).trans ?_
  · intro n
    let k := n + (d + 1)
    change ‖a k * z ^ k‖ ≤ ‖a k * R ^ k‖ / q ^ d
    rw [le_div_iff₀ (by positivity), norm_mul (a k) (z ^ k), norm_mul (a k) (R ^ k),
      norm_pow, norm_pow, hR, mul_pow, mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hz k)
        (pow_le_pow_right₀ hq (show d ≤ k by unfold k; omega)) (by positivity) (by positivity))
      (norm_nonneg _)
  · exact div_le_div_of_nonneg_right
      (sub_le_self _ (Finset.sum_nonneg fun _ _ => norm_nonneg _)) (by positivity)

end CutTaylor

namespace CutOrder

open Filter Topology

/-- Rescaling by the order at one gives a finite strictly positive limit. -/
private theorem fit_scale (L : ℂ → ℂ) (hL : Differentiable ℂ L) (hne : ∃ z, L z ≠ 0) :
    ∃ k : ℕ, analyticOrderAt L 1 = (k : ENat) ∧ ∃ c : ℝ, 0 < c ∧
      Tendsto (fun n : ℕ => ((n : ℝ) + 1)^k * ‖L (1 + (1 : ℂ) / ((n : ℂ) + 1))‖)
        atTop (𝓝 c) := by
  have hfin : analyticOrderAt L 1 ≠ ⊤ := by
    rw [Ne, AnalyticOnNhd.analyticOrderAt_eq_top_iff_eq_zero 1 hL.analyticAt]
    obtain ⟨z, hz⟩ := hne
    exact fun h => hz (congrFun h z)
  have hk := (Nat.cast_analyticOrderNatAt hfin).symm
  obtain ⟨g, hg, hg1, heq⟩ := (hL.analyticAt 1).analyticOrderAt_eq_natCast.mp hk
  refine ⟨_, hk, ‖g 1‖, norm_pos_iff.mpr hg1, ?_⟩
  have ht : Tendsto (fun n : ℕ => 1 + (1 : ℂ) / ((n : ℂ) + 1)) atTop (𝓝 1) := by
    simpa only [add_zero] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℂ)).const_add 1
  refine (hg.continuousAt.tendsto.comp ht).norm.congr' ?_
  filter_upwards [ht.eventually heq] with n hn
  have hnorm : ‖(n : ℂ) + 1‖ = (n : ℝ) + 1 := by
    simpa only [Nat.cast_add, Nat.cast_one] using Complex.norm_natCast (n+1)
  rw [hn, add_sub_cancel_left, norm_smul, norm_pow, norm_div, norm_one, hnorm,
    one_div ((n : ℝ) + 1), inv_pow, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
  rfl

/-- Rows up through the true order stay bounded, and the next row grows at least linearly. -/
private theorem fit_thresholds (F : ℕ → ℂ) (Y : ℕ → ℕ → ℂ) (k : ℕ) (c : ℝ)
    (hc : 0 < c) (ht : Tendsto (fun n : ℕ => ((n : ℝ) + 1)^k * ‖F n‖) atTop (𝓝 c))
    (he : ∀ j : ℕ, ∃ C : ℝ, ∀ n : ℕ,
      |((n : ℝ) + 1)^j * ‖F n‖ - ((n : ℝ) + 1)^j * ‖Y j n‖| ≤ C) :
    ∀ᶠ n : ℕ in atTop,
      (∀ j : ℕ, j ≤ k → (((n : ℝ) + 1)^j * ‖Y j n‖)^2 < (n : ℝ) + 1) ∧
      (n : ℝ) + 1 ≤ (((n : ℝ) + 1)^(k+1) * ‖Y (k+1) n‖)^2 := by
  have htop : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
    tendsto_atTop_mono (f := fun n : ℕ => (n : ℝ))
      (fun _ => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop
  apply Eventually.and
  · apply (eventually_all_finite (Set.finite_Iic k)).mpr
    intro j hj
    obtain ⟨C, hC⟩ := he j
    filter_upwards [ht.eventually_lt_const (lt_add_one c),
      htop.eventually_gt_atTop ((c + 1 + C)^2)] with n hn hlarge
    have hle := mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (show (1 : ℝ) ≤ (n : ℝ) + 1 by simp) (show j ≤ k from hj))
      (norm_nonneg (F n))
    refine lt_of_le_of_lt (pow_le_pow_left₀ (by positivity) ?_ 2) hlarge
    linarith only [hle, hn, (abs_le.mp (hC n)).1]
  · obtain ⟨C, hC⟩ := he (k+1)
    let d := c / 4
    have hd : 0 < d := by unfold d; positivity
    have hdc : 2*d < c := by unfold d; linarith
    filter_upwards [ht.eventually_const_lt hdc, htop.eventually_ge_atTop (C/d),
      htop.eventually_ge_atTop (1 / d^2)] with n hn hlarge hsq
    have h₁ := (div_le_iff₀ hd).mp hlarge
    have h₂ := (div_le_iff₀ (pow_pos hd 2)).mp hsq
    have h₃ := (abs_le.mp (hC n)).2
    rw [pow_succ] at h₃
    have hp : 0 ≤ (n : ℝ) + 1 := by positivity
    calc
      _ ≤ ((n : ℝ) + 1) * (((n : ℝ) + 1) * d^2) := le_mul_of_one_le_right hp h₂
      _ = (((n : ℝ) + 1) * d)^2 := by ring
      _ ≤ _ := by
        apply pow_le_pow_left₀ (by positivity)
        rw [pow_succ]
        linarith only [mul_le_mul_of_nonneg_left hn.le hp, h₁, h₃]

theorem order_fit (L : ℂ → ℂ) (R : ℕ → ℕ → ℂ) (hL : Differentiable ℂ L)
    (hne : ∃ z, L z ≠ 0)
    (hR : ∀ j : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ,
      ((n : ℝ) + 1)^j * ‖L (1 + (1 : ℂ) / ((n : ℂ) + 1)) - R j n‖ ≤ C) :
    ∃ k : ℕ, analyticOrderAt L 1 = (k : ENat) ∧
      ∀ Y : ℕ → ℕ → ℂ, (∀ j n : ℕ, ((n : ℝ) + 1)^j * ‖R j n - Y j n‖ ≤ 1) →
        Filter.Eventually (fun n : ℕ => ∀ m : ℕ,
          ((m ≤ Nat.log 2 (n + 1) ∧ ∀ j : ℕ, j ≤ m →
            (((n : ℝ) + 1)^j * ‖Y j n‖)^2 < (n : ℝ) + 1) ↔ m ≤ k)) Filter.atTop := by
  obtain ⟨k, hk, c, hc, ht⟩ := fit_scale L hL hne
  refine ⟨k, hk, fun Y hY => ?_⟩
  let F (n : ℕ) := L (1 + (1 : ℂ) / ((n : ℂ) + 1))
  have he : ∀ j : ℕ, ∃ C : ℝ, ∀ n : ℕ,
      |((n : ℝ) + 1)^j * ‖F n‖ - ((n : ℝ) + 1)^j * ‖Y j n‖| ≤ C := by
    intro j
    obtain ⟨C, _, hC⟩ := hR j
    refine ⟨C + 1, fun n => ?_⟩
    rw [← mul_sub, abs_mul, abs_of_nonneg (show 0 ≤ ((n : ℝ) + 1)^j by positivity)]
    have h := (abs_norm_sub_norm_le (F n) (Y j n)).trans
      (norm_sub_le_norm_sub_add_norm_sub _ (R j n) _)
    refine (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ ((n : ℝ) + 1)^j)).trans ?_
    rw [mul_add]
    exact add_le_add (hC n) (hY j n)
  filter_upwards [fit_thresholds F Y k c hc ht he, eventually_ge_atTop (2^k)] with n hn hnlog
  intro m
  constructor
  · rintro ⟨_, hm⟩
    by_contra! h
    exact hn.2.not_gt (hm (k+1) h)
  · intro hm
    exact ⟨hm.trans (Nat.le_log_of_pow_le (by decide) (hnlog.trans (Nat.le_succ n))),
      fun j hj => hn.1 j (hj.trans hm)⟩

end CutOrder


noncomputable section
namespace CutFit
open CutGrid CutEuler

def scale (j : ℕ) : ℝ := 1 + 5 * ((j : ℝ)+1)
def sample (n : ℕ) : ℂ := 1 / ((n : ℂ)+1)
def target (j n : ℕ) : ℂ := 1 + (scale j : ℂ)⁻¹ * sample n
def shift (j : ℕ) (z : ℂ) : ℂ := 1 + (scale j : ℂ) * (z-1)

lemma scale_one (j : ℕ) : 1 ≤ scale j := by
  unfold scale
  exact le_add_of_nonneg_right (by positivity)

lemma shift_target (j n : ℕ) : shift j (target j n) = 1 + sample n := by
  have hp : 0 < scale j := lt_of_lt_of_le zero_lt_one (scale_one _)
  rw [shift, target, add_sub_cancel_left, mul_inv_cancel_left₀ (by exact_mod_cast hp.ne')]

lemma target_norm (j n : ℕ) : ‖target j n‖ ≤ 2 := by
  apply (norm_add_le ..).trans
  rw [norm_one, norm_mul, norm_inv, Complex.norm_of_nonneg (zero_le_one.trans (scale_one _)),
    sample, norm_div, norm_one, step_norm]
  have a : (scale j)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (scale_one _)
  have b : (1:ℝ)/((n : ℝ)+1) ≤ 1 := (div_le_one (by positivity)).mpr (by simp)
  linarith [mul_le_mul a b (by positivity) zero_le_one]

lemma shift_re (j d i : ℕ) : 11 + 10 * (j : ℝ) ≤ (shift j (node d i)).re := by
  have hq : node d i = ((3 + (i : ℝ) / ((d : ℝ)+1) : ℝ) : ℂ) := by
    simp [node]
  rw [shift, hq, Complex.add_re, Complex.one_re, Complex.re_ofReal_mul,
    Complex.sub_re, Complex.ofReal_re, Complex.one_re]
  have h : 0 ≤ (i : ℝ) / ((d : ℝ)+1) := by positivity
  unfold scale
  nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) j) h]

def row (f : ℂ → Nat.Primes → ℂ) (j n : ℕ) : ℂ :=
  let d := (j+1)*Nat.log 2 (n+1)
  ∑ i ∈ Finset.range (d+1), w d (target j n) i *
    ∏ p ∈ early n, f (shift j (node d i)) p

theorem approx (f : ℂ → Nat.Primes → ℂ) (L : ℂ → ℂ) (hL : Differentiable ℂ L)
    (hp : ∀ s : ℂ, 3 / 2 < s.re → HasProd (f s) (L s))
    (hf : ∀ s p (j : ℕ), 11 + 10 * (j : ℝ) ≤ s.re →
      ‖f s p - 1‖ ≤ 4 / ((p : ℕ) : ℝ) ^ (9 + 10 * j)) (j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ,
      ((n : ℝ) + 1)^j * ‖L (1 + sample n) - row f j n‖ ≤ C := by
  let g := fun z => L (shift j z)
  have hg : Differentiable ℂ g := hL.comp (by unfold shift; fun_prop)
  obtain ⟨M, hm, H⟩ := CutTaylor.poly_approx g hg
  have hc := budget_nn
  refine ⟨4 * 2^j * M + 3 * budget, by positivity, ?_⟩
  intro n
  let d := (j+1) * Nat.log 2 (n+1)
  let y := fun i => ∏ p ∈ early n, f (shift j (node d i)) p
  have hy : ∀ i ∈ Finset.range (d+1), ‖g (node d i) - y i‖ ≤
      budget / ((n : ℝ)+1)^(7*(j+1)) := by
    intro i _
    have hs := shift_re j d i
    exact uniform_tail _ (hp _ (by linarith [Nat.cast_nonneg (α := ℝ) j] :
      3/2 < (shift j (node d i)).re)) (fun p => hf _ p _ hs)
  obtain ⟨P, hP, hP'⟩ := H d
  have e := grid_error d hP (target_norm j n) (by positivity) (by positivity) hP' hy
  rw [← shift_target j n]
  exact (mul_le_mul_of_nonneg_left e (by positivity : 0 ≤ ((n : ℝ)+1)^j)).trans
    (grid_scale j n d rfl hm hc)

end CutFit
end

theorem Conjectures.Bsd.LinearCutoffOrderTable : (by
  classical
  exact
    ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (L : ℂ → ℂ),
    let f := fun (s : ℂ) (p : Nat.Primes) =>
      letI : Fact (Nat.Prime (p : ℕ)) := ⟨p.property⟩
      let P := (E.baseChange (Padic (p : ℕ))).localPolynomial (PadicInt (p : ℕ))
      (P.eval₂ (Int.castRingHom ℂ) (((p : ℕ) : ℂ) ^ (-s)))⁻¹
    let b := fun n : ℕ => Nat.log 2 (n + 1)
    let S := fun j : ℕ => 1 + 5 * ((j : ℝ) + 1)
    let t := fun n : ℕ => (1 : ℂ) / ((n : ℂ) + 1)
    let R := fun j n : ℕ =>
      let d := (j + 1) * b n
      let I := Finset.range (d + 1)
      let u := fun i : ℕ => (3 : ℂ) + (i : ℂ) / ((d : ℂ) + 1)
      let x := 1 + (S j : ℂ)⁻¹ * t n
      ∑ i ∈ I, (Lagrange.basis I u i).eval x *
        ∏ p ∈ (Finset.range (n + 1)).subtype Nat.Prime, f (1 + (S j : ℂ) * (u i - 1)) p
    Differentiable ℂ L → (∀ s : ℂ, 3 / 2 < s.re → HasProd (f s) (L s)) →
      (∀ j : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ,
        ((n : ℝ) + 1)^j * ‖L (1 + t n) - R j n‖ ≤ C) ∧
      ∃ k : ℕ, analyticOrderAt L 1 = (k : ENat) ∧
        ∀ Y : ℕ → ℕ → ℂ, (∀ j n : ℕ, ((n : ℝ) + 1)^j * ‖R j n - Y j n‖ ≤ 1) →
          Filter.Eventually (fun n : ℕ => ∀ m : ℕ,
            ((m ≤ b n ∧ ∀ j : ℕ, j ≤ m →
              (((n : ℝ) + 1)^j * ‖Y j n‖)^2 < (n : ℝ) + 1) ↔ m ≤ k)) Filter.atTop) := by
  intro E _ L f b S t R hL hp
  have hf : ∀ s p (j : ℕ), 11 + 10 * (j : ℝ) ≤ s.re →
      ‖f s p - 1‖ ≤ 4 / ((p : ℕ) : ℝ) ^ (9 + 10 * j) := CutLocal.bound E
  have h := CutFit.approx f L hL hp hf
  exact ⟨h, CutOrder.order_fit L R hL (CutEuler.nontrivial_product L f hp hf) h⟩
