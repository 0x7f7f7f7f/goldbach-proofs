import Conjectures.Cuts.Refute69266663d2eec4c2cf117c18.Basic
import Conjectures.Cuts.Refute69266663d2eec4c2cf117c18.Euler

noncomputable section
namespace Annulus.Ratios

open Finset

/- A quadratic expansion with a uniform bound on the cubic remainder. -/
structure Jet (x : ℂ) (C : ℝ) (f a b : ℂ) : Prop where
  lower : 1 ≤ C
  value : ‖f‖ ≤ C
  linear : ‖a‖ ≤ C
  quadratic : ‖b‖ ≤ C
  remainder : ‖f - (1 + x*a + x^2*b)‖ ≤ C * ‖x‖^3

namespace Jet

variable {x y f g a b c d : ℂ} {C D : ℝ}

set_option maxHeartbeats 1000000 in
lemma mul (hf : Jet x C f a b) (hg : Jet x D g c d) (hx : ‖x‖ ≤ 1) :
    Jet x (8*C*D) (f*g) (a+c) (b+d+a*c) := by
  have hC := hf.lower
  have hD := hg.lower
  have hCD : C ≤ C*D := le_mul_of_one_le_right (by linarith) hD
  have hDC : D ≤ C*D := le_mul_of_one_le_left (by linarith) hC
  refine ⟨by nlinarith, (norm_mul_le_of_le hf.value hg.value).trans (by nlinarith),
    (norm_add_le_of_le hf.linear hg.linear).trans (by nlinarith), ?_, ?_⟩
  · exact (norm_add_le_of_le (norm_add_le_of_le hf.quadratic hg.quadratic)
      (norm_mul_le_of_le hf.linear hg.linear)).trans (by nlinarith)
  have h2 : ‖x^2‖ ≤ 1 := by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg x) hx
  have hhead : ‖1 + x*a + x^2*b‖ ≤ 3*C := by
    refine (norm_add_le_of_le (norm_add_le_of_le (norm_one (α := ℂ)).le
      (norm_mul_le_of_le hx hf.linear)) (norm_mul_le_of_le h2 hf.quadratic)).trans ?_
    linarith
  have htail : ‖a*d + b*c + x*(b*d)‖ ≤ 3*C*D := by
    refine (norm_add_le_of_le (norm_add_le_of_le (norm_mul_le_of_le hf.linear hg.quadratic)
      (norm_mul_le_of_le hf.quadratic hg.linear))
        (norm_mul_le_of_le hx (norm_mul_le_of_le hf.quadratic hg.quadratic))).trans ?_
    exact le_of_eq (by ring)
  rw [show f*g - (1 + x*(a+c) + x^2*(b+d+a*c)) =
    (f - (1 + x*a + x^2*b))*g + (1 + x*a + x^2*b)*(g - (1 + x*c + x^2*d)) +
      x^3*(a*d + b*c + x*(b*d)) by ring]
  refine (norm_add_le_of_le (norm_add_le_of_le (norm_mul_le_of_le hf.remainder hg.value)
    (norm_mul_le_of_le hhead hg.remainder))
      (norm_mul_le_of_le (norm_pow x 3).le htail)).trans ?_
  have : 0 ≤ C * D * ‖x‖^3 := by
    have : 0 ≤ C := by linarith
    have : 0 ≤ D := by linarith
    positivity
  linarith

lemma rotate (hf : Jet (y*x) C f a b) (hy : ‖y‖ = 1) :
    Jet x C f (y*a) (y^2*b) := by
  refine ⟨hf.lower, hf.value, ?_, ?_, ?_⟩
  · simpa [norm_mul, hy] using hf.linear
  · simpa [norm_mul, norm_pow, hy] using hf.quadratic
  · rw [show 1 + x*(y*a) + x^2*(y^2*b) = 1 + y*x*a + (y*x)^2*b by ring]
    simpa only [norm_mul, hy, one_mul] using hf.remainder

lemma conjugate (hf : Jet x C f a b) : Jet (star x) C (star f) (star a) (star b) := by
  refine ⟨hf.lower, by simpa using hf.value, by simpa using hf.linear,
    by simpa using hf.quadratic, ?_⟩
  have h := hf.remainder
  rw [← norm_star (f - _)] at h
  simpa only [star_sub, star_add, star_one, star_mul, star_pow, norm_star, mul_comm] using h

lemma polynomial (hx : ‖x‖ ≤ 1) (ha : ‖a‖ = 1) :
    Jet x 4 (1 - x*a) (-a) 0 := by
  refine ⟨by norm_num, ?_, by rw [norm_neg, ha]; norm_num, by norm_num, ?_⟩
  · have h := norm_sub_le (1 : ℂ) (x*a)
    rw [norm_one, norm_mul, ha] at h
    linarith
  · rw [show (1 - x*a) - (1 + x*(-a) + x^2*0) = 0 by ring, norm_zero]
    positivity

private lemma geometric_bound (hx : ‖x‖ ≤ 3/4) (n : ℕ) :
    ‖∑ k ∈ range n, x^k‖ ≤ 4 := by
  refine (norm_sum_le _ _).trans ?_
  simp only [norm_pow]
  have h₁ := geom_sum_mul_neg ‖x‖ n
  have h₂ : 0 ≤ ∑ k ∈ range n, ‖x‖^k := by positivity
  nlinarith [pow_nonneg (norm_nonneg x) n]

lemma geometric (hx : ‖x‖ ≤ 3/4) (ha : ‖a‖ = 1) {n : ℕ} (hn : 3 ≤ n) :
    Jet x 4 (∑ k ∈ range n, (x*a)^k) a (a^2) := by
  have hxa : ‖x*a‖ ≤ 3/4 := by simpa [norm_mul, ha] using hx
  refine ⟨by norm_num, geometric_bound hxa n, by rw [ha]; norm_num,
    by rw [norm_pow, ha]; norm_num, ?_⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [sum_range_add, show (∑ k ∈ range 3, (x*a)^k) = 1 + x*a + x^2*a^2 by
    simp [sum_range_succ, mul_pow], add_sub_cancel_left]
  simp only [pow_add, ← mul_sum]
  refine (norm_mul_le_of_le (norm_pow (x*a) 3).le (geometric_bound hxa m)).trans ?_
  rw [norm_mul, ha, mul_one, mul_comm]

end Jet

/- Averaging a product against its conjugate retains just the product of the linear
   coefficients at degree two. Only the first two nonconstant moments are needed. -/
private lemma root_pow_sum (T : ℝ) {j : ℕ} (hj : 0 < j) (hj' : j ≤ 2) :
    ∑ i : Fin (order T), root T i ^ j = 0 := by
  let z := Complex.exp (2 * Real.pi * Complex.I / order T)
  have horder : 2 < order T := by unfold order; omega
  have hz : IsPrimitiveRoot z (order T) :=
    Complex.isPrimitiveRoot_exp _ (by omega)
  have hroot (i : Fin (order T)) : root T i ^ j = (z^j)^i.val := by
    have hi : root T i = z^i.val := by
      unfold root e z
      rw [← Complex.exp_nat_mul]
      push_cast
      congr 1
      ring
    rw [hi, ← pow_mul, ← pow_mul, Nat.mul_comm]
  simp_rw [hroot]
  rw [Fin.sum_univ_eq_sum_range (fun i ↦ (z^j)^i)]
  refine (mul_eq_zero.mp ?_).resolve_right (sub_ne_zero.mpr
    (hz.pow_ne_one_of_pos_of_lt hj.ne' (lt_of_le_of_lt hj' horder)))
  rw [geom_sum_mul, ← pow_mul, Nat.mul_comm, pow_mul, hz.pow_eq_one, one_pow, sub_self]

lemma root_unit {T : ℝ} (i : Fin (order T)) : ‖root T i‖ = 1 := e_norm _

private lemma root_mul_star {T : ℝ} (i : Fin (order T)) :
    root T i * star (root T i) = 1 := by
  unfold root
  rw [← e_neg, ← e_add, add_neg_cancel]
  simp [e]

private lemma sum_model {T : ℝ} (X a b c d : ℂ) :
    ∑ i : Fin (order T), (1 + X*(root T i*a + star (root T i)*c) +
        X^2*(root T i^2*b + star (root T i)^2*d + a*c)) =
      (order T : ℂ) * (1 + X^2*(a*c)) := by
  have h1 : ∑ i : Fin (order T), root T i = 0 := by
    simpa only [pow_one] using root_pow_sum T (j := 1) (by decide) (by decide)
  have h2 := root_pow_sum T (j := 2) (by decide) (by decide)
  have hs1 := congrArg star h1
  have hs2 := congrArg star h2
  simp only [star_sum, star_zero, star_pow] at hs1 hs2
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, sum_add_distrib,
    ← sum_mul, ← sum_mul, h1, hs1, sum_add_distrib, sum_add_distrib,
    ← sum_mul, ← sum_mul, h2, hs2]
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

set_option maxHeartbeats 800000 in
lemma average_jet {T ρ C : ℝ} (hρ : |ρ| ≤ 1) {a b c d : ℂ}
    {F G : Fin (order T) → ℂ}
    (hf : ∀ i, Jet (root T i * ρ) C (F i) a b)
    (hg : ∀ i, Jet (root T i * ρ) C (G i) c d) :
    ‖(∑ i, F i * star (G i)) / (order T : ℂ) - (1 + (ρ : ℂ)^2*(a * star c))‖ ≤
      8*C*C * |ρ|^3 := by
  let model (i : Fin (order T)) := 1 + (ρ : ℂ)*(root T i*a + star (root T i)*star c) +
      (ρ : ℂ)^2*(root T i^2*b + star (root T i)^2*star d + a*star c)
  have hpoint (i : Fin (order T)) :
      ‖F i * star (G i) - model i‖ ≤ 8*C*C * |ρ|^3 := by
    have hG := (hg i).conjugate
    rw [star_mul, mul_comm (star (ρ : ℂ)), show star (ρ : ℂ) = (ρ : ℂ) by simp] at hG
    have hz : ‖star (root T i)‖ = 1 := by rw [norm_star, root_unit]
    have hX : ‖(ρ : ℂ)‖ ≤ 1 := by simpa using hρ
    have h := ((hf i).rotate (root_unit i) |>.mul (hG.rotate hz) hX).remainder
    rw [show (root T i*a)*(star (root T i)*star c) = a*star c by
      rw [mul_mul_mul_comm, root_mul_star, one_mul], Complex.norm_real, Real.norm_eq_abs] at h
    exact h
  have horder : 0 < order T := by unfold order; omega
  have ho : (order T : ℂ) ≠ 0 := by exact_mod_cast horder.ne'
  have hs : (∑ i, model i) = (order T : ℂ) * (1 + (ρ : ℂ)^2*(a*star c)) :=
    sum_model _ _ _ _ _
  rw [div_sub' ho, ← hs, ← sum_sub_distrib, norm_div, Complex.norm_natCast]
  apply (div_le_iff₀ (by exact_mod_cast horder : (0 : ℝ) < order T)).2
  refine (norm_sum_le _ _).trans ((sum_le_sum (fun i _ ↦ hpoint i)).trans ?_)
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact le_of_eq (mul_comm _ _)

/- Move the conjugate numerator factors onto the opposite side before expanding.
   Each side is then a polynomial in the same variable with constant coefficient one. -/
def phase (s u : ℝ) := e (u*s)

lemma phase_norm (s u : ℝ) : ‖phase s u‖ = 1 := e_norm _

lemma phase_neg (s u : ℝ) : phase s (-u) = star (phase s u) := by
  rw [phase, neg_mul, e_neg, phase]

def first (s u v w r : ℝ) : ℂ :=
  (phase s u + phase s v) + (-phase s w + -phase s r)

lemma first_le (s u v w r : ℝ) : ‖first s u v w r‖ ≤ 4 := by
  have h (t : ℝ) : ‖-phase s t‖ ≤ 1 := by rw [norm_neg, phase_norm]
  refine (norm_add_le_of_le (norm_add_le_of_le (phase_norm s u).le (phase_norm s v).le)
    (norm_add_le_of_le (h w) (h r))).trans ?_
  norm_num

def coeff (s u v w r a b c d : ℝ) : ℂ :=
  first s u v (w-c) (r-d) * star (first s w r (u-a) (v-b))

private def side (n : ℕ) (s u v w r : ℝ) (y : ℂ) : ℂ :=
  ((∑ k ∈ range (n+1), (y*phase s u)^k) *
    (∑ k ∈ range (n+1), (y*phase s v)^k)) *
    ((1 - y*phase s w)*(1 - y*phase s r))

private def bound : ℝ := 8 * (8*4*4) * (8*4*4)

private lemma side_jet {n : ℕ} (hn : 2 ≤ n) (s u v w r : ℝ) :
    ∃ B : ℂ, ∀ y : ℂ, ‖y‖ ≤ 3/4 →
      Jet y bound (side n s u v w r y) (first s u v w r) B := by
  refine ⟨(phase s u^2 + phase s v^2 + phase s u*phase s v) +
    (0 + 0 + (-phase s w)*(-phase s r)) +
      (phase s u + phase s v)*(-phase s w + -phase s r), ?_⟩
  intro y hy
  have h : ‖y‖ ≤ 1 := by linarith
  have hn' : 3 ≤ n+1 := by omega
  exact ((Jet.geometric hy (phase_norm s u) hn').mul (Jet.geometric hy (phase_norm s v) hn') h).mul
    ((Jet.polynomial h (phase_norm s w)).mul (Jet.polynomial h (phase_norm s r)) h) h

private lemma atom_repr (T : ℝ) (p : ℕ) (u a : ℝ) (i : Fin (order T)) :
    atom T p u a i =
      star (1 - root T i * (radius T p : ℂ) * phase (x T p) (u-a)) *
      ∑ k ∈ range (N T+1), (root T i * (radius T p : ℂ) * phase (x T p) u)^k := by
  rw [star_sub, star_one, star_mul, star_mul, ← phase_neg, neg_sub,
    show star (radius T p : ℂ) = (radius T p : ℂ) by simp]
  unfold atom phase
  ring

private lemma reorganize (A B C D U V W R : ℂ) :
    star A*U * (star B*V) * star (star C*W) * star (star D*R) =
      (U*V*(C*D))*star (W*R*(A*B)) := by
  simp only [star_mul, star_star]
  ring

private lemma four_repr (T : ℝ) (p : ℕ) (u v w r a b c d : ℝ) :
    four T p u v w r a b c d =
      (∑ i : Fin (order T), side (N T) (x T p) u v (w-c) (r-d) (root T i * radius T p) *
        star (side (N T) (x T p) w r (u-a) (v-b) (root T i * radius T p))) / order T := by
  unfold four
  refine congrArg (fun z : ℂ ↦ z / (order T : ℂ)) (sum_congr rfl ?_)
  intro i _
  simp only [side, atom_repr]
  exact reorganize _ _ _ _ _ _ _ _

private lemma four_approx {T : ℝ} {p : ℕ} (hn : 2 ≤ N T) (hρ : |radius T p| ≤ 3/4)
    (u v w r a b c d : ℝ) :
    ‖four T p u v w r a b c d -
      (1 + (radius T p : ℂ)^2*coeff (x T p) u v w r a b c d)‖ ≤
        8*bound*bound*|radius T p|^3 := by
  obtain ⟨B, hB⟩ := side_jet hn (x T p) u v (w-c) (r-d)
  obtain ⟨D, hD⟩ := side_jet hn (x T p) w r (u-a) (v-b)
  have h (i : Fin (order T)) : ‖root T i * (radius T p : ℂ)‖ ≤ 3/4 := by
    simpa only [norm_mul, root_unit, one_mul, Complex.norm_real, Real.norm_eq_abs] using hρ
  rw [four_repr, coeff]
  exact average_jet (C := bound) (ρ := radius T p) (by linarith)
    (fun i ↦ hB _ (h i)) (fun i ↦ hD _ (h i))

private lemma norm_one_add (v : ℂ) : ‖1+v‖ ≤ 1 + v.re + ‖v‖^2 := by
  have h := Complex.sq_norm_sub_sq_re (1+v)
  simp only [Complex.add_re, Complex.one_re, Complex.add_im, Complex.one_im, zero_add] at h
  nlinarith [Complex.sq_norm_sub_sq_re v, sq_nonneg (‖1+v‖ - 1), sq_nonneg ‖v‖]

def cubic : ℝ := 8*bound*bound + 16^2

lemma cubic_pos : 0 < cubic := by unfold cubic bound; positivity

lemma four_bound {T : ℝ} {p : ℕ} (hn : 2 ≤ N T)
    (hρ0 : 0 ≤ radius T p) (hρ : radius T p ≤ 3/4) (u v w r a b c d : ℝ) :
    ‖four T p u v w r a b c d‖ ≤
      Real.exp (radius T p^2 * (coeff (x T p) u v w r a b c d).re + cubic*radius T p^3) := by
  let z := coeff (x T p) u v w r a b c d
  let t := (radius T p : ℂ)^2*z
  have hz : ‖z‖ ≤ 16 := by
    unfold z coeff
    rw [norm_mul, norm_star]
    refine (mul_le_mul (first_le ..) (first_le ..) (norm_nonneg _) (by norm_num)).trans ?_
    norm_num
  have ht : ‖t‖^2 ≤ 16^2 * radius T p^3 := by
    unfold t
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hρ0]
    calc
      _ ≤ (radius T p^2*16)^2 := by gcongr
      _ = 16^2*radius T p^3*radius T p := by ring
      _ ≤ _ := mul_le_of_le_one_right (by positivity) (by linarith)
  have hre : t.re = radius T p^2*z.re := by
    unfold t
    rw [← Complex.ofReal_pow, Complex.re_ofReal_mul]
  have h := four_approx hn (by rwa [abs_of_nonneg hρ0] : |radius T p| ≤ 3/4) u v w r a b c d
  rw [abs_of_nonneg hρ0] at h
  change ‖four T p u v w r a b c d - (1 + t)‖ ≤ 8*bound*bound*radius T p^3 at h
  have hnorm : ‖four T p u v w r a b c d‖ ≤ 8*bound*bound*radius T p^3 +
      (1 + t.re + ‖t‖^2) := by
    simpa only [sub_add_cancel] using norm_add_le_of_le h (norm_one_add t)
  apply le_trans _ (Real.add_one_le_exp _)
  change _ ≤ radius T p^2*z.re + cubic*radius T p^3 + 1
  unfold cubic
  linarith

end Annulus.Ratios
