import Conjectures.LanglandsBridges.MinusculeResidueProfileIsomorphism.CubicIdentities

/- Homogeneous coefficients of the Cartesian restriction and its converse. -/

/- The stabilizer equation is recovered from the diagonal by cubic polarization. -/
noncomputable section
namespace MinRes

variable {K : Type} [Field K]

namespace Cubic

def tri (D : U → U → U → K) (x y z : V K) : K :=
  ∑ i, ∑ j, ∑ k, x i * y j * z k * D i j k

theorem swap₁₂ (D : U → U → U → K) (x y z : V K) :
    tri (fun i j k => D j i k) x y z = tri D y x z := by
  unfold tri
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => by ring

theorem swap₂₃ (D : U → U → U → K) (x y z : V K) :
    tri (fun i j k => D i k j) x y z = tri D x z y := by
  unfold tri
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem add₁ (D : U → U → U → K) (x y z w : V K) :
    tri D (x+y) z w = tri D x z w + tri D y z w := by
  simp only [tri, Pi.add_apply, add_mul, Finset.sum_add_distrib]

theorem add₂ (D : U → U → U → K) (x y z w : V K) :
    tri D x (y+z) w = tri D x y w + tri D x z w := by
  simp only [tri, Pi.add_apply, mul_add, add_mul, Finset.sum_add_distrib]

theorem add₃ (D : U → U → U → K) (x y z w : V K) :
    tri D x y (z+w) = tri D x y z + tri D x y w := by
  simp only [tri, Pi.add_apply, mul_add, add_mul, Finset.sum_add_distrib]

theorem polarize [CharZero K] (D : U → U → U → K)
    (s : ∀ i j k, D i j k = D j i k) (t : ∀ i j k, D i j k = D i k j)
    (hz : ∀ x, tri D x x x = 0) (i j k : U) : D i j k = 0 := by
  have h₁ (x y z : V K) : tri D x y z = tri D y x z := by
    rw [← swap₁₂ D x y z]
    exact congrArg (fun T => tri T x y z) (funext fun a => funext fun b => funext (s a b))
  have h₂ (x y z : V K) : tri D x y z = tri D x z y := by
    rw [← swap₂₃ D x y z]
    exact congrArg (fun T => tri T x y z) (funext fun a => funext fun b => funext (t a b))
  have h₃ (x y z : V K) : tri D x y z = 0 := by
    have he : tri D (x+y+z) (x+y+z) (x+y+z) - tri D (x+y) (x+y) (x+y) -
        tri D (x+z) (x+z) (x+z) - tri D (y+z) (y+z) (y+z) +
        tri D x x x + tri D y y y + tri D z z z = 0 := by simp only [hz, sub_zero, add_zero]
    simp only [add₁, add₂, add₃] at he
    rw [h₁ z y x, h₂ y z x, h₁ y x z, h₁ z x y, h₂ x z y] at he
    linear_combination he / 6
  have h := h₃ (fun a => if a = i then 1 else 0)
    (fun a => if a = j then 1 else 0) (fun a => if a = k then 1 else 0)
  simpa only [tri, ite_mul, mul_ite, one_mul, mul_one, zero_mul, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte, Finset.sum_const_zero] using h

def act (A : U → U → K) (i j k : U) : K := ∑ t, A i t * C t j k

theorem act_symm (A : U → U → K) (i j k : U) : act A i j k = act A i k j := by
  unfold act
  exact Finset.sum_congr rfl fun t _ => by rw [C₂₃ t j k]

theorem slice_h (x : V K) (i : U) :
    (∑ j, ∑ k, x j * x k * C i j k) = h x i := by
  simp only [h, b, Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by
    rw [C₂₃ i j k, C₁₂ i k j]
    ring

theorem diag_C (x : V K) : tri C x x x = N x := by
  unfold tri N
  apply Finset.sum_congr rfl
  intro i _
  rw [← slice_h x i]
  simp only [Finset.mul_sum, mul_assoc]

theorem diag_act (A : U → U → K) (x : V K) :
    tri (act A) x x x = ∑ i, ∑ t, x i * A i t * h x t := by
  unfold tri act
  apply Finset.sum_congr rfl
  intro i _
  simp only [Finset.mul_sum]
  simp_rw [show ∀ j : U, (∑ k, ∑ t, x i * x j * x k * (A i t * C t j k)) =
    ∑ t, ∑ k, x i * x j * x k * (A i t * C t j k) from fun _ => Finset.sum_comm]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro t _
  rw [← slice_h x t]
  simp only [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

def err (A : U → U → K) (d : K) (i j k : U) : K :=
  act A i j k + act A j i k + act A k i j - d * C i j k

theorem err_eq (A : U → U → K) (d : K) (i j k : U) :
    err A d i j k = (∑ t, (A i t * C t j k + A j t * C i t k + A k t * C i j t)) -
      d * C i j k := by
  simp only [err, act, Finset.sum_add_distrib]
  simp_rw [C₁₂ i _ k, C₂₃ i j _, C₁₂ i _ j]

theorem diag_err (A : U → U → K) (d : K) (x : V K) :
    tri (err A d) x x x = 3 * (∑ i, ∑ t, x i * A i t * h x t) - d * N x := by
  have he : tri (err A d) x x x =
      tri (act A) x x x + tri (fun i j k => act A j i k) x x x +
      tri (fun i j k => act A k i j) x x x - d * tri C x x x := by
    simp only [tri, err, mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      Finset.mul_sum, mul_left_comm _ d]
  rw [he, swap₁₂, swap₂₃ (fun i j k => act A j i k), swap₁₂, diag_C, diag_act]
  ring

end Cubic

open MinRes.Cubic in
theorem stab_iff [CharZero K] (A : U → U → K) (d : K) :
    (∀ i j k : U, (∑ t, (A i t * C t j k + A j t * C i t k +
      A k t * C i j t)) = d * C i j k) ↔
    ∀ x : V K, 3 * (∑ i, ∑ j, x i * A i j * h x j) = d * N x := by
  constructor
  · intro ha x
    apply sub_eq_zero.mp
    rw [← diag_err]
    simp only [tri, err_eq, ha, sub_self, mul_zero, Finset.sum_const_zero]
  · intro ha i j k
    apply sub_eq_zero.mp
    rw [← err_eq]
    apply polarize
    · intro a b c
      unfold err
      rw [act_symm A c a b, C₁₂ a b c, add_comm (act A a b c)]
    · intro a b c
      unfold err
      rw [act_symm A a b c, C₂₃ a b c, add_right_comm]
    · intro x
      rw [diag_err, ha, sub_self]

end MinRes
end

/- Splitting the Cartesian equation by the seven powers of a scalar. -/
noncomputable section
namespace MinRes.Layers

variable {K : Type} [Field K]

theorem ev₀ (t : K) (x : V K) : ev (t • x) 0 = t ^ 3 * N x := by
  rw [← N_smul]
  rfl

theorem ev₁ (t : K) (x : V K) (i : U) : ev (t • x) (w₁ i) = (3 * t ^ 2) * h x i := by
  change (if g (w₁ i) = 0 then N (t • x) else if g (w₁ i) = 1 then
    3 * h (t • x) (idx (w₁ i)) else if g (w₁ i) = 2 then 3 * (t • x) (idx (w₁ i)) else 1) = _
  rw [g_w₁, idx_w₁, h_smul]
  simp only [one_ne_zero, ↓reduceIte, mul_assoc]

theorem ev₂ (t : K) (x : V K) (i : U) : ev (t • x) (w₂ i) = (3 * t) * x i := by
  norm_num [ev, mul_assoc]

theorem ev₃ (t : K) (x : V K) : ev (t • x) 55 = 1 := by
  norm_num [ev]

theorem sum_symm (G : M K) (hs : ∀ i j, G i j = G j i) :
    (∑ i, ∑ j, G i j) = G 0 0 + 2 * (∑ i, G 0 (w₁ i)) + 2 * (∑ i, G 0 (w₂ i)) +
      2 * G 0 55 + (∑ i, ∑ j, G (w₁ i) (w₁ j)) + 2 * (∑ i, ∑ j, G (w₁ i) (w₂ j)) +
      2 * (∑ i, G (w₁ i) 55) + (∑ i, ∑ j, G (w₂ i) (w₂ j)) +
      2 * (∑ i, G (w₂ i) 55) + G 55 55 := by
  have hs₀ (w : U → W) : (∑ i, G (w i) 0) = ∑ i, G 0 (w i) :=
    Finset.sum_congr rfl fun i _ => hs (w i) 0
  have hs₃ (w : U → W) : (∑ i, G 55 (w i)) = ∑ i, G (w i) 55 :=
    Finset.sum_congr rfl fun i _ => hs 55 (w i)
  have hs₂ : (∑ i, ∑ j, G (w₂ i) (w₁ j)) = ∑ i, ∑ j, G (w₁ i) (w₂ j) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => hs _ _
  simp only [sum_W, Finset.sum_add_distrib]
  rw [hs₀ w₁, hs₀ w₂, hs₃ w₁, hs₃ w₂, hs₂, hs 55 0]
  ring

theorem sum_left (F : M K) (w : U → W) (a b : K) (x : V K) :
    (∑ i, F 0 (w i) * a * (b * x i)) = a * b * (∑ i, F 0 (w i) * x i) := by
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem sum_right (F : M K) (w : U → W) (a : K) (x : V K) :
    (∑ i, F (w i) 55 * (a * x i) * 1) = a * (∑ i, F (w i) 55 * x i) := by
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem sum_diag (F : M K) (w : U → W) (a : K) (x : V K) :
    (∑ i, ∑ j, F (w i) (w j) * (a * x i) * (a * x j)) =
      a ^ 2 * (∑ i, ∑ j, F (w i) (w j) * x i * x j) := by
  simp only [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem sum_off (F : M K) (a b : K) (x y : V K) :
    (∑ i, ∑ j, F (w₁ i) (w₂ j) * (a * x i) * (b * y j)) =
      a * b * (∑ i, ∑ j, y i * F (w₁ j) (w₂ i) * x j) := by
  rw [Finset.sum_comm]
  simp only [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

def q₁ (F : M K) (x : V K) : K := 6 * ∑ i, F (w₂ i) 55 * x i

def q₂ (F : M K) (x : V K) : K :=
  6 * (∑ i, F (w₁ i) 55 * h x i) + 9 * ∑ i, ∑ j, F (w₂ i) (w₂ j) * x i * x j

def q₃ (F : M K) (x : V K) : K :=
  2 * F 0 55 * N x + 18 * ∑ i, ∑ j, x i * F (w₁ j) (w₂ i) * h x j

def q₄ (F : M K) (x : V K) : K :=
  6 * N x * (∑ i, F 0 (w₂ i) * x i) + 9 * ∑ i, ∑ j, F (w₁ i) (w₁ j) * h x i * h x j

def q₅ (F : M K) (x : V K) : K := 6 * N x * ∑ i, F 0 (w₁ i) * h x i

def q₆ (F : M K) (x : V K) : K := F 0 0 * N x ^ 2

theorem scaled (F : M K) (hs : ∀ i j, F i j = F j i) (x : V K) (t : K) :
    (∑ i, ∑ j, F i j * ev (t • x) i * ev (t • x) j) =
    F 55 55 + q₁ F x * t + q₂ F x * t^2 + q₃ F x * t^3 + q₄ F x * t^4 +
      q₅ F x * t^5 + q₆ F x * t^6 := by
  rw [sum_symm (fun i j => F i j * ev (t • x) i * ev (t • x) j)
    (fun i j => by rw [hs i j, mul_right_comm])]
  simp only [ev₀, ev₁, ev₂, ev₃]
  rw [sum_left F w₁ _ _ (h x), sum_left F w₂ _ _ x, sum_diag F w₁ _ (h x),
    sum_diag F w₂ _ x, sum_off F _ _ (h x) x, sum_right F w₁ _ (h x), sum_right F w₂ _ x]
  unfold q₁ q₂ q₃ q₄ q₅ q₆
  ring

variable [CharZero K]

open Polynomial in
theorem split_coef (a b c d e f g : K)
    (hz : ∀ t : K, a + b*t + c*t^2 + d*t^3 + e*t^4 + f*t^5 + g*t^6 = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 ∧ e = 0 ∧ f = 0 ∧ g = 0 := by
  let p := Polynomial.C a * X^0 + Polynomial.C b * X^1 + Polynomial.C c * X^2 +
    Polynomial.C d * X^3 + Polynomial.C e * X^4 + Polynomial.C f * X^5 + Polynomial.C g * X^6
  have hp : p = 0 := by
    apply Polynomial.funext
    intro t
    simpa only [p, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X, Polynomial.eval_pow, Polynomial.eval_zero, pow_zero, pow_one, mul_one]
      using hz t
  have he (i : ℕ) := congrArg (fun q : Polynomial K => q.coeff i) hp
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [p, Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_zero,
      ↓reduceIte, Nat.reduceEqDiff, add_zero, zero_add] using he 0
  · simpa only [p, Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_zero,
      ↓reduceIte, Nat.reduceEqDiff, add_zero, zero_add] using he 1
  · simpa only [p, Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_zero,
      ↓reduceIte, Nat.reduceEqDiff, add_zero, zero_add] using he 2
  · simpa only [p, Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_zero,
      ↓reduceIte, Nat.reduceEqDiff, add_zero, zero_add] using he 3
  · simpa only [p, Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_zero,
      ↓reduceIte, Nat.reduceEqDiff, add_zero, zero_add] using he 4
  · simpa only [p, Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_zero,
      ↓reduceIte, Nat.reduceEqDiff, add_zero, zero_add] using he 5
  · simpa only [p, Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_zero,
      ↓reduceIte, Nat.reduceEqDiff, add_zero, zero_add] using he 6

theorem layers {F : M K} (hs : ∀ i j, F i j = F j i) :
    cart F ↔ ∀ x, F 55 55 = 0 ∧ q₁ F x = 0 ∧ q₂ F x = 0 ∧ q₃ F x = 0 ∧
      q₄ F x = 0 ∧ q₅ F x = 0 ∧ q₆ F x = 0 := by
  constructor
  · intro hf x
    apply split_coef
    intro t
    rw [← scaled F hs x t]
    exact hf _
  · intro he x
    obtain ⟨h₀,h₁,h₂,h₃,h₄,h₅,h₆⟩ := he x
    have hx := scaled F hs x 1
    rw [one_smul, h₀, h₁, h₂, h₃, h₄, h₅, h₆] at hx
    simpa only [zero_mul, add_zero] using hx

end MinRes.Layers
end

/- Polynomial cancellation for the cubic norm and quadratic detection by its adjoint. -/
noncomputable section
open scoped Classical
namespace MinRes

variable {K : Type} [Field K]

def h_poly (i : U) : MvPolynomial U K :=
  ∑ j : U, (∑ k : U, MvPolynomial.X k * MvPolynomial.C (C k i j : K)) * MvPolynomial.X j

def N_poly : MvPolynomial U K := ∑ i : U, MvPolynomial.X i * h_poly i

theorem eval_h_poly (x : V K) (i : U) : MvPolynomial.eval x (h_poly i) = h x i := by
  simp only [h_poly, h, b, map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]

theorem eval_N_poly (x : V K) : MvPolynomial.eval x N_poly = N x := by
  simp only [N_poly, N, map_sum, map_mul, MvPolynomial.eval_X, eval_h_poly]

theorem N_ne_zero (K : Type) [Field K] [CharZero K] : ∃ x : V K, N x ≠ 0 := by
  let x : V K := fun i => (if i = 0 then 1 else 0) + (if i = 15 then 1 else 0) +
    (if i = 26 then 1 else 0)
  have he (f : U → K) : (∑ i, x i * f i) = f 0 + f 15 + f 26 := by
    simp only [x, add_mul, ite_mul, one_mul, zero_mul, Finset.sum_add_distrib,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hb (i j : U) : b x i j = C 0 i j + C 15 i j + C 26 i j := he (fun k => C k i j)
  have hh (i : U) : h x i = b x i 0 + b x i 15 + b x i 26 := by
    unfold h
    simp_rw [mul_comm (b x i _)]
    exact he (b x i)
  refine ⟨x, ?_⟩
  rw [N, he (h x)]
  simp only [hh, hb]
  change (0 + 0 + 0 + (0 + 0 + 1) + (0 + 1 + 0) +
    (0 + 0 + 1 + (0 + 0 + 0) + (1 + 0 + 0)) +
    (0 + 1 + 0 + (1 + 0 + 0) + (0 + 0 + 0)) : K) ≠ 0
  norm_num

variable [CharZero K]

theorem N_pow_cancel (n : ℕ) {f : V K → K}
    (hf : ∃ P : MvPolynomial U K, ∀ x, MvPolynomial.eval x P = f x)
    (he : ∀ x : V K, N x ^ n * f x = 0) : ∀ x : V K, f x = 0 := by
  obtain ⟨P, hp⟩ := hf
  have hn : (N_poly : MvPolynomial U K) ≠ 0 := by
    obtain ⟨x, hx⟩ := N_ne_zero K
    intro hz
    apply hx
    rw [← eval_N_poly, hz, map_zero]
  have hz : (N_poly : MvPolynomial U K)^n * P = 0 := by
    apply MvPolynomial.funext
    intro x
    rw [map_mul, map_pow, eval_N_poly, hp, he, map_zero]
  have hP : P = 0 := (mul_eq_zero.mp hz).resolve_left (pow_ne_zero _ hn)
  intro x
  rw [← hp, hP, map_zero]

theorem N_cancel {f : V K → K}
    (hf : ∃ P : MvPolynomial U K, ∀ x, MvPolynomial.eval x P = f x)
    (he : ∀ x : V K, N x * f x = 0) : ∀ x : V K, f x = 0 :=
  N_pow_cancel 1 hf (by simpa only [pow_one] using he)

theorem quad_injective (M : U → U → K) (hs : ∀ i j, M i j = M j i)
    (hz : ∀ x : V K, (∑ i, ∑ j, M i j * x i * x j) = 0) : ∀ i j, M i j = 0 := by
  intro i j
  let e : U → V K := fun a t => if t = a then 1 else 0
  have polar (x y : V K) : (∑ i, ∑ j, (M i j * x i * y j + M i j * y i * x j)) = 0 := by
    rw [show (∑ i, ∑ j, (M i j * x i * y j + M i j * y i * x j)) =
        (∑ i, ∑ j, M i j * (x + y) i * (x + y) j) -
        (∑ i, ∑ j, M i j * x i * x j) - (∑ i, ∑ j, M i j * y i * y j) by
          simp only [← Finset.sum_sub_distrib, Pi.add_apply]
          exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring,
      hz, hz, hz, sub_zero, sub_zero]
  have hb := polar (e i) (e j)
  simp only [e, Finset.sum_add_distrib, mul_ite, mul_zero, mul_one,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hb
  rw [hs j i] at hb
  linear_combination hb / 2


theorem quad_h_injective (hh : ∀ (x : V K) (i : U), 3 * h (h x) i = 4 * N x * x i)
    (M : U → U → K) (hs : ∀ i j, M i j = M j i)
    (hz : ∀ x : V K, (∑ i, ∑ j, M i j * h x i * h x j) = 0) :
    ∀ i j, M i j = 0 := by
  apply quad_injective M hs
  apply N_pow_cancel 2
  · refine ⟨∑ i, ∑ j, MvPolynomial.C (M i j) * MvPolynomial.X i * MvPolynomial.X j, ?_⟩
    intro x
    simp only [map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]
  intro x
  calc
    _ = (9 / 16 : K) * ∑ i, ∑ j, M i j * h (h x) i * h (h x) j := by
      simp only [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      have hi : h (h x) i = 4 * N x * x i / 3 := by linear_combination hh x i / 3
      have hj : h (h x) j = 4 * N x * x j / 3 := by linear_combination hh x j / 3
      rw [hi, hj]
      ring
    _ = 0 := by rw [hz, mul_zero]

end MinRes
end

/- The second, third, and fourth homogeneous equations recover v, A and l.
   Subtracting their packed matrix leaves a Cartesian matrix whose remaining
   blocks are detected by the six noncentral equations. -/
noncomputable section
namespace MinRes

variable {K : Type} [Field K]

namespace Layers

theorem pack_symm (v l : V K) (A : U → U → K) (i j : W) :
    pack v l A i j = pack v l A j i := by
  rcases W_cases i with rfl | ⟨a,rfl⟩ | ⟨a,rfl⟩ | rfl <;>
    rcases W_cases j with rfl | ⟨b,rfl⟩ | ⟨b,rfl⟩ | rfl <;>
    norm_num [pack, B, b_comm]

theorem pack_00 (v l : V K) (A : U → U → K) : pack v l A 0 0 = 0 := by
  norm_num [pack, B]

theorem pack_01 (v l : V K) (A : U → U → K) (i : U) : pack v l A 0 (w₁ i) = 0 := by
  norm_num [pack, B]

theorem pack_23 (v l : V K) (A : U → U → K) (i : U) : pack v l A (w₂ i) 55 = 0 := by
  norm_num [pack, B]

theorem pack_33 (v l : V K) (A : U → U → K) : pack v l A 55 55 = 0 := by
  norm_num [pack, B]

theorem sub_cart {F D : M K} (hf : cart F) (hd : cart D) : cart (F - D) := by
  intro x
  simp only [Pi.sub_apply, sub_mul, Finset.sum_sub_distrib, hf x, hd x, sub_self]

variable [CharZero K]

theorem pack_cart (v l : V K) (A : U → U → K) (d : K)
    (ha : ∀ i j k : U, (∑ t, (A i t * C t j k + A j t * C i t k +
      A k t * C i j t)) = d * C i j k) : cart (pack v l A) := by
  apply (layers (pack_symm v l A)).mpr
  intro x
  refine ⟨pack_33 v l A, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [q₁, pack_23, zero_mul, Finset.sum_const_zero, mul_zero]
  · simp only [q₂, pack_13, pack_22, b_contract, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero fun _ _ => by ring
  · simp only [q₃, pack_03, pack_12, tr_stab A d ha]
    linear_combination 6 * ((stab_iff A d).mp ha x)
  · have he : (∑ i, ∑ j, b l i j / 10 * h x i * h x j) = (∑ i, l i * h (h x) i) / 10 := by
      rw [← b_contract l (h x)]
      simp only [div_mul_eq_mul_div, Finset.sum_div]
    simp only [q₄, pack_02, pack_11, he, Finset.mul_sum, Finset.sum_div, ← Finset.sum_add_distrib]
    apply Finset.sum_eq_zero
    intro i _
    linear_combination (3 * l i / 10) * h_h x i
  · simp only [q₅, pack_01, zero_mul, Finset.sum_const_zero, mul_zero]
  · simp only [q₆, pack_00, zero_mul]

theorem detect₀₁ (u : V K) (hz : ∀ x, N x * (∑ i, u i * h x i) = 0) :
    ∀ i, u i = 0 := by
  have h₁ : ∀ x, (∑ i, u i * h x i) = 0 := by
    apply N_cancel _ hz
    exact ⟨∑ i, MvPolynomial.C (u i) * h_poly i, fun x => by
      simp only [map_sum, map_mul, MvPolynomial.eval_C, eval_h_poly]⟩
  have h₂ := quad_injective (b u) (b_comm u) (fun x => by rw [b_contract]; exact h₁ x)
  intro i
  rw [← b_rec u i]
  exact h₂ _ _

theorem reduced {F : M K} (hs : ∀ i j, F i j = F j i) (hf : cart F)
    (h₀₂ : ∀ i, F 0 (w₂ i) = 0) (h₀₃ : F 0 55 = 0)
    (h₁₂ : ∀ i j, F (w₁ i) (w₂ j) = 0) (h₁₃ : ∀ i, F (w₁ i) 55 = 0) :
    F = 0 := by
  have he := (layers hs).mp hf
  have h₃₃ := (he 0).1
  have h₂₃ (i : U) : F (w₂ i) 55 = 0 := by
    have hz := (he (fun a => if a = i then 1 else 0)).2.1
    simp only [q₁, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte] at hz
    linear_combination hz / 6
  have h₂₂ : ∀ i j, F (w₂ i) (w₂ j) = 0 := by
    apply quad_injective (fun i j => F (w₂ i) (w₂ j)) (fun i j => hs _ _)
    intro x
    have hz := (he x).2.2.1
    simp only [q₂, h₁₃, zero_mul, Finset.sum_const_zero, mul_zero, zero_add] at hz
    linear_combination hz / 9
  have h₁₁ : ∀ i j, F (w₁ i) (w₁ j) = 0 := by
    apply quad_h_injective h_h (fun i j => F (w₁ i) (w₁ j)) (fun i j => hs _ _)
    intro x
    have hz := (he x).2.2.2.2.1
    simp only [q₄, h₀₂, zero_mul, Finset.sum_const_zero, mul_zero, zero_add] at hz
    linear_combination hz / 9
  have h₀₁ : ∀ i, F 0 (w₁ i) = 0 := by
    apply detect₀₁ (fun i => F 0 (w₁ i))
    intro x
    have hz := (he x).2.2.2.2.2.1
    unfold q₅ at hz
    linear_combination hz / 6
  have h₀₀ : F 0 0 = 0 := by
    obtain ⟨x,hx⟩ := N_ne_zero K
    exact (mul_eq_zero.mp (show F 0 0 * N x ^ 2 = 0 from (he x).2.2.2.2.2.2)).resolve_right
      (pow_ne_zero _ hx)
  funext a b
  change F a b = 0
  rcases W_cases a with rfl | ⟨i,rfl⟩ | ⟨i,rfl⟩ | rfl <;>
    rcases W_cases b with rfl | ⟨j,rfl⟩ | ⟨j,rfl⟩ | rfl <;>
    first
    | solve | simp only [h₀₀, h₀₁, h₀₂, h₀₃, h₁₁, h₁₂, h₁₃, h₂₂, h₂₃, h₃₃]
    | rw [hs]; simp only [h₀₁, h₀₂, h₀₃, h₁₂, h₁₃, h₂₃]

end Layers

open Layers in
theorem raw_iff_cart [CharZero K] {F : M K} (hs : ∀ i j, F i j = F j i) :
    raw (fun _ _ => True) F ↔ cart F := by
  rw [raw_iff_pack]
  constructor
  · rintro ⟨v,l,A,d,ha,rfl⟩
    exact pack_cart v l A d ha
  · intro hf
    let v : V K := fun i => -2 * F (w₁ i) 55 / 3
    let l : V K := fun i => -5 * F 0 (w₂ i)
    let A : U → U → K := fun i j => F (w₁ j) (w₂ i)
    let d := -F 0 55 / 3
    have ha : ∀ i j k : U, (∑ t, (A i t * C t j k + A j t * C i t k +
        A k t * C i j t)) = d * C i j k := by
      apply (stab_iff A d).mpr
      intro x
      have he := ((layers hs).mp hf x).2.2.2.1
      unfold q₃ at he
      unfold A d
      linear_combination he / 6
    refine ⟨v, l, A, d, ha, sub_eq_zero.mp ?_⟩
    refine reduced ?_ (sub_cart hf (pack_cart v l A d ha)) ?_ ?_ ?_ ?_
    · intro i j
      simp only [Pi.sub_apply, hs i j, pack_symm v l A i j]
    · intro i
      simp only [Pi.sub_apply, pack_02, l]
      ring
    · simp only [Pi.sub_apply, pack_03, tr_stab A d ha, d]
      ring
    · intro i j
      simp only [Pi.sub_apply, pack_12, A, sub_self]
    · intro i
      simp only [Pi.sub_apply, pack_13, v]
      ring

end MinRes
end
