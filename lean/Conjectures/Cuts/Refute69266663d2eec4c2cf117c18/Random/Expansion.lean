import Conjectures.Cuts.Refute69266663d2eec4c2cf117c18.Random.Divisors

/- Expand the finite characteristic polynomial in the two phase variables. -/

noncomputable section
namespace Annulus.Random
open Finset ArithmeticFunction
open scoped ArithmeticFunction.zeta

variable {T : ℝ}

def twist (draw : Toss T) (u : ℝ) : ArithmeticFunction ℂ :=
  ⟨fun n => chip draw n * (radius T n : ℂ) * e (u * x T n), by simp [radius]⟩

def twistC (draw : Toss T) (u : ℝ) : ArithmeticFunction ℂ :=
  ⟨fun n => star (twist draw u n), by simp⟩

lemma twist_one (draw : Toss T) (u : ℝ) : twist draw u 1 = 1 := by
  change chip draw 1 * (radius T 1 : ℂ) * e (u * x T 1) = 1
  rw [chip_one]
  have hx : x T 1 = 0 := by simp [x]
  rw [radius,hx]
  simp [e]

lemma twist_mul (draw : Toss T) (u : ℝ) {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) :
    twist draw u (m*n) = twist draw u m * twist draw u n := by
  have hx : x T (m*n) = x T m + x T n := by
    unfold x
    rw [Nat.cast_mul,Real.log_mul (by positivity) (by positivity),add_div]
  have hr : radius T (m*n) = radius T m * radius T n := by
    unfold radius
    rw [hx,neg_add,Real.exp_add,Nat.cast_mul,Real.sqrt_mul (by positivity),div_mul_div_comm]
  simp only [twist,coe_mk,chip_mul draw hm hn,hr,Complex.ofReal_mul,hx,mul_add,e_add]
  ring

lemma twist_pow (draw : Toss T) (u : ℝ) {p : ℕ} (hp : p.Prime) (k : ℕ) :
    twist draw u (p^k) = (twist draw u p)^k := by
  induction k with
  | zero => rw [pow_zero,pow_zero,twist_one]
  | succ k ih =>
    rw [pow_succ,pow_succ,twist_mul _ _ (pow_ne_zero _ hp.ne_zero) hp.ne_zero,ih]

lemma twist_mult (draw : Toss T) (u : ℝ) : IsMultiplicative (twist draw u) :=
  IsMultiplicative.iff_ne_zero.mpr ⟨twist_one draw u,fun hm hn _ => twist_mul draw u hm hn⟩

lemma twistC_mult (draw : Toss T) (u : ℝ) : IsMultiplicative (twistC draw u) := by
  refine IsMultiplicative.iff_ne_zero.mpr ⟨?_,?_⟩
  · simp [twistC,twist_one]
  · intro m n hm hn _
    simp [twistC,twist_mul draw u hm hn]

lemma twist_sum (draw : Toss T) (u : ℝ) :
    (∑ n ∈ ds T, twist draw u n) =
    ∏ p ∈ primes T, ∑ k ∈ range (N T+1), (twist draw u p)^k := by
  unfold ds
  rw [← coe_zeta_mul_apply,
    (isMultiplicative_zeta.natCast.mul (twist_mult draw u)).multiplicative_factorization _ (box_ne T),
    Nat.prod_factorization_eq_prod_primeFactors,pf_box]
  refine prod_congr rfl fun p hp => ?_
  rw [box_factor hp,coe_zeta_mul_apply,Nat.sum_divisors_prime_pow (in_primes.mp hp).1]
  exact sum_congr rfl fun k _ => twist_pow draw u (in_primes.mp hp).1 k

lemma twistC_sum (draw : Toss T) (v : ℝ) :
    (∑ m ∈ ds T, (moebius m : ℂ) * twistC draw v m) =
      ∏ p ∈ primes T, (1 - twistC draw v p) := by
  have hs := IsMultiplicative.prodPrimeFactors_one_sub _ (twistC_mult draw v) (box_ne T)
  rw [pf_box] at hs
  simpa [ds] using hs.symm

def poly (draw : Toss T) (u v : ℝ) : ℂ :=
  ∏ p : ↥(primes T), atom T p.val u v (draw p)

lemma atom_eq (draw : Toss T) (u v : ℝ) (p : ↥(primes T)) :
    atom T p.val u v (draw p) =
      (1 - twistC draw (u-v) p.val) *
        ∑ k ∈ range (N T+1), twist draw u p.val ^ k := by
  have h : e ((v-u)*x T p.val) = star (e ((u-v)*x T p.val)) := by
    rw [← e_neg,← neg_mul,neg_sub]
  simp only [atom,twistC,twist,coe_mk,chip_prime,h]
  simp only [star_mul',Complex.star_def,Complex.conj_ofReal]

def baseCoeff (draw : Toss T) (m n : ℕ) : ℂ :=
  (moebius m : ℂ) * star (chip draw m) * chip draw n *
    (radius T m : ℂ) * (radius T n : ℂ)

lemma poly_expand (draw : Toss T) (u v : ℝ) :
    poly draw u v = ∑ m ∈ ds T, ∑ n ∈ ds T, baseCoeff draw m n *
      e (u * (x T n - x T m)) * e (v * x T m) := by
  have h : poly draw u v =
      (∑ m ∈ ds T, (moebius m : ℂ) * twistC draw (u-v) m) *
        ∑ n ∈ ds T, twist draw u n := by
    rw [twist_sum,twistC_sum,← prod_mul_distrib,← prod_attach]
    exact prod_congr rfl fun p _ => atom_eq draw u v p
  rw [h,sum_mul]
  refine sum_congr rfl fun m _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun n _ => ?_
  have he : e (u * (x T n - x T m)) * e (v * x T m) =
      star (e ((u-v) * x T m)) * e (u * x T n) := by
    rw [← e_neg,← e_add,← e_add]; congr 1; ring
  rw [mul_assoc (baseCoeff draw m n),he]
  simp only [twist,twistC,coe_mk,baseCoeff,star_mul',Complex.star_def,Complex.conj_ofReal]
  ring

end Annulus.Random
