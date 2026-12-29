import Mathlib
import Conjectures.Goldbach.MomoseSplitCartanIntegrality.CMTests

-- SPDX-License-Identifier: Apache-2.0
-- Adapted from Conjectures.CenterManuscripts.MazurIsogenyOddIntegrality.Ramification in the Goldbach archive (Apache-2.0).

section TwoDifferential

/-!
A polynomial differential equation for the degree-two correspondence.
All formulas are polynomial identities. No reduction of a rational
function at a pole is used.
-/

open Polynomial
open scoped Classical
noncomputable section
namespace TwoCorrespondence

variable {K : Type*} [Field K]

def euler : K[X] →ₗ[K] K[X] := (LinearMap.mulLeft K X).comp derivative

theorem euler_apply (P : K[X]) : euler P = X * derivative P := rfl

theorem euler_mul (P Q : K[X]) : euler (P*Q) = euler P * Q + P * euler Q := by
  rw [euler_apply,derivative_mul,euler_apply,euler_apply]
  ring

theorem euler_pow (P : K[X]) (i : ℕ) :
    P * euler (P^i) = i * P^i * euler P := by
  cases i with
  | zero => simp [euler_apply]
  | succ i =>
    rw [euler_apply,derivative_pow_succ,euler_apply,pow_succ]
    rw [map_add,map_one,map_natCast,Nat.cast_succ]
    ring

theorem euler_X_pow (i : ℕ) : euler (X^i : K[X]) = (i:K[X]) * X^i := by
  apply mul_left_cancel₀ (X_ne_zero (R := K))
  rw [euler_pow,euler_apply,derivative_X]
  ring

def ode : K[X] →ₗ[K] K[X] :=
  (LinearMap.mulLeft K (144*X*(X-1728))).comp (derivative.comp derivative) +
  (LinearMap.mulLeft K (168*X-96*1728)).comp derivative + LinearMap.id

theorem ode_apply (P : K[X]) :
    ode P = 144*X*(X-1728)*derivative (derivative P) +
      (168*X-96*1728)*derivative P + P := rfl

theorem ode_euler (P : K[X]) :
    X * ode P = X * (144 * euler (euler P) + 24 * euler P + P) -
      1728 * (144 * euler (euler P) - 48 * euler P) := by
  rw [ode_apply,euler_apply,euler_apply,derivative_mul,derivative_X]
  ring

theorem ode_X_pow (i : ℕ) :
    ode (X^i : K[X]) = (12*(i:K[X])+1)^2 * X^i - (1728 * (144*(i:K[X])^2-48*(i:K[X]))) * X^(i-1) := by
  apply mul_left_cancel₀ (X_ne_zero (R := K))
  rw [ode_euler,euler_X_pow,euler_mul,euler_X_pow,euler_apply,derivative_natCast]
  cases i with
  | zero => simp
  | succ i =>
    rw [Nat.succ_sub_one,pow_succ]
    ring

def upstairs : K[X] →ₗ[K] K[X] :=
  (LinearMap.mulLeft K (144*(X+64))).comp (euler.comp euler) +
  (LinearMap.mulLeft K (72*X)).comp euler + LinearMap.mulLeft K (9*X)

theorem upstairs_apply (P : K[X]) :
    upstairs P = 144*(X+64)*euler (euler P) + 72*X*euler P + 9*X*P := rfl

def term (a r n i : ℕ) : K[X] := X^(r*(n-i)) * (X+(a:K[X]))^(3*i)

def pull (a r n : ℕ) : K[X] →ₗ[K] K[X] where
  toFun P := P.sum (fun i c => C c * term a r n i)
  map_add' P Q := by
    rw [Polynomial.sum_add_index]
    · intro i
      rw [map_zero,zero_mul]
    · intro i x y
      rw [map_add,add_mul]
  map_smul' c P := by
    simp only [RingHom.id_apply]
    rw [Polynomial.sum_smul_index,Polynomial.smul_sum]
    · simp only [map_mul,mul_assoc,Polynomial.smul_eq_C_mul]
    · intro i
      rw [map_zero,zero_mul]

theorem pull_X_pow (a r n i : ℕ) :
    pull a r n (X^i : K[X]) = term a r n i := by
  change (X^i : K[X]).sum (fun j c => C c * term a r n j) = term a r n i
  rw [←one_mul (X^i : K[X]),←C_1,C_mul_X_pow_eq_monomial,sum_monomial_index]
  · rw [map_one,one_mul]
  · rw [map_zero,zero_mul]

theorem term_euler (a r n i : ℕ) :
    (X+(a:K[X])) * euler (term (K := K) a r n i) =
      ((r:K[X]) * ((n-i:ℕ):K[X]) * (X+(a:K[X])) + 3*(i:K[X])*X) * term a r n i := by
  unfold term
  rw [euler_mul,euler_X_pow]
  have h := euler_pow (X+(a:K[X])) (3*i)
  rw [euler_apply (X+(a:K[X])),derivative_add,derivative_X,derivative_natCast] at h
  rw [Nat.cast_mul]
  push_cast at h
  linear_combination (X^(r*(n-i)) : K[X]) * h

theorem term_euler_sq (a r n i : ℕ) :
    (X+(a:K[X]))^2 * euler (euler (term (K := K) a r n i)) =
      (((r:K[X]) * ((n-i:ℕ):K[X]) * (X+(a:K[X])) + 3*(i:K[X])*X)^2 + 3*(i:K[X])*(a:K[X])*X) * term a r n i := by
  let B : K[X] := (r:K[X]) * ((n-i:ℕ):K[X]) * (X+(a:K[X])) + 3*(i:K[X])*X
  let Z := term (K := K) a r n i
  have h : (X+(a:K[X])) * euler Z = B * Z := term_euler a r n i
  have h' := congrArg euler h
  rw [euler_mul,euler_mul,euler_apply (X+(a:K[X])),derivative_add,derivative_X,
    derivative_natCast] at h'
  have hb : euler B = ((r:K[X]) * ((n-i:ℕ):K[X]) + 3*(i:K[X])) * X := by
    simp only [B,euler_apply,derivative_add,derivative_mul,derivative_natCast,
      derivative_X,derivative_ofNat]
    ring
  rw [hb] at h'
  change (X+(a:K[X]))^2 * euler (euler Z) = (B^2 + 3*(i:K[X])*(a:K[X])*X) * Z
  unfold B at h h' ⊢
  linear_combination (X+(a:K[X])) * h' +
    (((r:K[X])*((n-i:ℕ):K[X])*(X+(a:K[X])) + 3*(i:K[X])*X)-X) * h

end TwoCorrespondence

end
end TwoDifferential

section TwoRamificationBase

/-!
The weighted divisor of a finite support for the degree-two
correspondence, following notes/TwoCorrespondence.md, section 1.
The weights are natural numbers even in positive characteristic.
-/

open Polynomial
open scoped Classical
noncomputable section
namespace TwoCorrespondence

variable {K : Type*} [Field K]

def weight (x : K) : ℕ := if x = 0 then 2 else if x = 1728 then 3 else 6

def weightedDegree (S : Finset K) : ℕ := ∑ x ∈ S, weight x

def weightedPolynomial (S : Finset K) : K[X] := ∏ x ∈ S, (X - C x)^weight x

def fiberPoly (a r : ℕ) (x : K) : K[X] := (X + C (a : K))^3 - C x * X^r

def fiberProduct (a r : ℕ) (S : Finset K) : K[X] :=
  ∏ x ∈ S, (fiberPoly a r x)^weight x

def StableSupport (S : Finset K) : Prop :=
  ∀ t : K, t ≠ 0 → ((t+256)^3/t^2 ∈ S ↔ (t+16)^3/t ∈ S)

theorem weightedDegree_bounds {S : Finset K} (hs : S.Nonempty) :
    0 < weightedDegree S ∧ weightedDegree S ≤ 6 * S.card := by
  have hw (x : K) : 0 < weight x ∧ weight x ≤ 6 := by
    unfold weight
    split_ifs <;> decide
  refine ⟨Finset.sum_pos (fun x _ => (hw x).1) hs, ?_⟩
  calc
    weightedDegree S ≤ ∑ _x ∈ S, 6 := Finset.sum_le_sum fun x _ => (hw x).2
    _ = 6 * S.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]

theorem weightedPolynomial_monic (S : Finset K) : (weightedPolynomial S).Monic :=
  monic_prod_of_monic S (fun x => (X - C x)^weight x)
    (fun x _ => (monic_X_sub_C x).pow (weight x))

theorem weightedPolynomial_degree (S : Finset K) :
    (weightedPolynomial S).natDegree = weightedDegree S := by
  unfold weightedPolynomial weightedDegree
  rw [natDegree_prod_of_monic S (fun x => (X - C x)^weight x)
    (fun x _ => (monic_X_sub_C x).pow (weight x))]
  simp only [natDegree_pow, natDegree_X_sub_C, mul_one]

theorem weighted_product_multiplicity (S : Finset K) (f : K → K[X])
    (hm : ∀ x : K, (f x).Monic) (t : K) :
    (∏ x ∈ S, (f x)^weight x).rootMultiplicity t =
      ∑ x ∈ S, weight x * (f x).rootMultiplicity t := by
  have hn := (monic_prod_of_monic S (fun x => (f x)^weight x)
    (fun x _ => (hm x).pow _)).ne_zero
  rw [← count_roots, roots_prod _ _ hn, Multiset.count_bind]
  simp only [roots_pow, Multiset.count_nsmul, count_roots, Finset.sum_eq_multiset_sum]

theorem weightedPolynomial_multiplicity {S : Finset K} {x : K} (hx : x ∈ S) :
    (weightedPolynomial S).rootMultiplicity x = weight x := by
  unfold weightedPolynomial
  rw [weighted_product_multiplicity S (fun y => X - C y) monic_X_sub_C,
    Finset.sum_eq_single_of_mem x hx, rootMultiplicity_X_sub_C_self, mul_one]
  intro y _ hy
  rw [rootMultiplicity_X_sub_C, if_neg (Ne.symm hy), mul_zero]

variable {p : ℕ} [CharP K p]

theorem ramification_small_ne_zero (hp : 23 ≤ p) {n : ℕ} (hn : 0 < n) (hl : n < 23) :
    (n : K) ≠ 0 :=
  fun h => Nat.not_dvd_of_pos_of_lt hn (hl.trans_le hp) ((CharP.cast_eq_zero_iff K p n).mp h)

/-- The two forced neighbours may coincide with each other (at 23
and 47). Each avoids both special values in every characteristic ≥ 23. -/
theorem StableSupport.exists_ordinary {S : Finset K} (hs : StableSupport S)
    (hp : 23 ≤ p) (hne : S.Nonempty) :
    ∃ x ∈ S, x ≠ 0 ∧ x ≠ 1728 := by
  have h₂ : (2 : K) ≠ 0 := by
    simpa using ramification_small_ne_zero (K := K) hp (n := 2) (by decide) (by decide)
  have h₃ : (3 : K) ≠ 0 := by
    simpa using ramification_small_ne_zero (K := K) hp (n := 3) (by decide) (by decide)
  have h₁₁ : (11 : K) ≠ 0 := by
    simpa using ramification_small_ne_zero (K := K) hp (n := 11) (by decide) (by decide)
  obtain ⟨x,hx⟩ := hne
  by_cases h0 : x = 0
  · rw [h0] at hx
    have ht : (-256 : K) ≠ 0 := by
      rw [show (256 : K) = 2^8 by ring]
      exact neg_ne_zero.mpr (pow_ne_zero _ h₂)
    have he : ((-256 : K)+16)^3 / (-256) = 54000 := (div_eq_iff ht).mpr (by ring)
    have hm := (hs (-256) ht).mp (by simpa using hx)
    rw [he] at hm
    refine ⟨54000, hm, ?_, ?_⟩
    · have h₅ : (5 : K) ≠ 0 := by
        simpa using ramification_small_ne_zero (K := K) hp (n := 5) (by decide) (by decide)
      rw [show (54000 : K) = 2^4 * 3^3 * 5^3 by ring]
      exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ h₂) (pow_ne_zero _ h₃)) (pow_ne_zero _ h₅)
    · apply sub_ne_zero.mp
      rw [show (54000 : K) - 1728 = 2^4 * 3^3 * 11^2 by ring]
      exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ h₂) (pow_ne_zero _ h₃)) (pow_ne_zero _ h₁₁)
  by_cases h1 : x = 1728
  · rw [h1] at hx
    have ht : (512 : K) ≠ 0 := by
      rw [show (512 : K) = 2^9 by ring]
      exact pow_ne_zero _ h₂
    have hL : ((512 : K)+256)^3 / 512^2 = 1728 :=
      (div_eq_iff (pow_ne_zero _ ht)).mpr (by ring)
    have hR : ((512 : K)+16)^3 / 512 = 287496 := (div_eq_iff ht).mpr (by ring)
    have hm := (hs 512 ht).mp (by rw [hL]; exact hx)
    rw [hR] at hm
    refine ⟨287496, hm, ?_, ?_⟩
    · rw [show (287496 : K) = 2^3 * 3^3 * 11^3 by ring]
      exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ h₂) (pow_ne_zero _ h₃)) (pow_ne_zero _ h₁₁)
    · have h₇ : (7 : K) ≠ 0 := by
        simpa using ramification_small_ne_zero (K := K) hp (n := 7) (by decide) (by decide)
      apply sub_ne_zero.mp
      rw [show (287496 : K) - 1728 = 2^3 * 3^6 * 7^2 by ring]
      exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ h₂) (pow_ne_zero _ h₃)) (pow_ne_zero _ h₇)
  exact ⟨x,hx,h0,h1⟩

end TwoCorrespondence

end
end TwoRamificationBase

section TwoRamificationFiber

/-!
The two cubic pencils have the same weighted multiplicity at every
point over the support. Their common unramified point over 1728 is -64.
-/

open Polynomial
open scoped Classical
noncomputable section
namespace TwoCorrespondence

variable {K : Type*} [Field K] {a r : ℕ} {b t x : K}

/-- Data of a branch with a double point b and a simple point -64 over 1728. -/
structure CubicBranch (a r : ℕ) (b : K) : Prop where
  pos : 0 < r
  lt : r < 3
  nonzero : (a : K) ≠ 0
  distinct : b ≠ -64
  factor : fiberPoly a r (1728 : K) = (X - C b)^2 * (X - C (-64))
  critical : ∀ t : K, 3*t - (r : K)*(t+a) = 0 → t = b

theorem cubic_branches {p : ℕ} [CharP K p] (hp : 23 ≤ p) :
    (1728 : K) ≠ 0 ∧ CubicBranch 256 2 (512 : K) ∧ CubicBranch 16 1 (8 : K) := by
  have h₂ : (2 : K) ≠ 0 := by
    simpa using ramification_small_ne_zero (K := K) hp (n := 2) (by decide) (by decide)
  have h₃ : (3 : K) ≠ 0 := by
    simpa using ramification_small_ne_zero (K := K) hp (n := 3) (by decide) (by decide)
  refine ⟨?_, ⟨by decide, by decide, ?_, ?_, ?_, ?_⟩,
    ⟨by decide, by decide, ?_, ?_, ?_, ?_⟩⟩
  · rw [show (1728 : K) = 2^6 * 3^3 by ring]
    exact mul_ne_zero (pow_ne_zero _ h₂) (pow_ne_zero _ h₃)
  · rw [Nat.cast_ofNat, show (256 : K) = 2^8 by ring]
    exact pow_ne_zero _ h₂
  · apply sub_ne_zero.mp
    rw [show (512 : K) - -64 = 2^6 * 3^2 by ring]
    exact mul_ne_zero (pow_ne_zero _ h₂) (pow_ne_zero _ h₃)
  · simp only [fiberPoly, Nat.cast_ofNat, map_ofNat, map_neg]
    ring
  · intro t h
    norm_num at h
    linear_combination h
  · rw [Nat.cast_ofNat, show (16 : K) = 2^4 by ring]
    exact pow_ne_zero _ h₂
  · apply sub_ne_zero.mp
    rw [show (8 : K) - -64 = 2^3 * 3^2 by ring]
    exact mul_ne_zero (pow_ne_zero _ h₂) (pow_ne_zero _ h₃)
  · simp only [fiberPoly, Nat.cast_ofNat, map_ofNat, map_neg, pow_one]
    ring
  · intro t h
    norm_num at h
    apply mul_left_cancel₀ h₂
    linear_combination h

theorem fiberPoly_root_iff (a r : ℕ) (x : K) (ht : t ≠ 0) :
    (fiberPoly a r x).IsRoot t ↔ (t+a)^3 / t^r = x := by
  rw [div_eq_iff (pow_ne_zero r ht)]
  simp only [IsRoot.def, fiberPoly, eval_sub, eval_pow, eval_add, eval_X, eval_C,
    eval_mul, sub_eq_zero]

private theorem fiber_derivative (a : ℕ) (hr : 0 < r) (x t : K) :
    t * (derivative (fiberPoly a r x)).eval t - (r : K) * (fiberPoly a r x).eval t =
      (t+a)^2 * (3*t - (r : K)*(t+a)) := by
  rw [fiberPoly, derivative_sub, derivative_C_mul_X_pow, derivative_pow,
    derivative_add, derivative_X, derivative_C]
  simp only [eval_sub, eval_mul, eval_pow, eval_add, eval_C, eval_X, eval_zero, eval_one,
    Nat.cast_ofNat, show 3 - 1 = (2 : ℕ) by decide]
  have he : t^r = t * t^(r-1) := by rw [← pow_succ', Nat.sub_add_cancel hr]
  rw [he]
  ring

namespace CubicBranch

theorem monic (h : CubicBranch a r b) (x : K) : (fiberPoly a r x).Monic := by
  apply ((monic_X_add_C (a : K)).pow 3).sub_of_left
  apply degree_lt_degree
  rw [natDegree_pow, natDegree_X_add_C, mul_one]
  exact (natDegree_C_mul_le ..).trans_lt (by rw [natDegree_X_pow]; exact h.lt)

theorem at_zero (h : CubicBranch a r b) (x : K) : ¬(fiberPoly a r x).IsRoot 0 := by
  simp only [IsRoot.def, fiberPoly, eval_sub, eval_pow, eval_add, eval_C, eval_X,
    eval_mul, zero_add, zero_pow h.pos.ne', mul_zero, sub_zero]
  exact pow_ne_zero 3 h.nonzero

private theorem over_special (h : CubicBranch a r b)
    (hr : (fiberPoly a r (1728 : K)).IsRoot t) :
    (fiberPoly a r (1728 : K)).rootMultiplicity t = if t = -64 then 1 else 2 := by
  have hn := (h.monic 1728).ne_zero
  rw [h.factor] at hn hr ⊢
  have he : t = b ∨ t = -64 := by
    simpa only [IsRoot.def, eval_mul, eval_pow, eval_sub, eval_C, eval_X, mul_eq_zero,
      pow_eq_zero_iff (by decide : 2 ≠ 0), sub_eq_zero] using hr
  rw [rootMultiplicity_mul hn, rootMultiplicity_X_sub_C (y := (-64 : K))]
  rcases he with rfl | rfl
  · simp only [rootMultiplicity_X_sub_C_pow, ite_eq_right h.distinct, add_zero]
  · have hn' : ¬ ((X - C b)^2).IsRoot (-64 : K) := by
      simp only [IsRoot.def, eval_pow, eval_sub, eval_X, eval_C]
      exact pow_ne_zero _ (sub_ne_zero.mpr h.distinct.symm)
    simp [rootMultiplicity_eq_zero hn']

private theorem over_zero (hr : (fiberPoly a r (0 : K)).IsRoot t) :
    (fiberPoly a r (0 : K)).rootMultiplicity t = 3 := by
  have he : t + (a : K) = 0 := by
    simpa only [IsRoot.def, fiberPoly, map_zero, zero_mul, sub_zero, eval_pow, eval_add,
      eval_X, eval_C, pow_eq_zero_iff (by decide : 3 ≠ 0)] using hr
  have ht := eq_neg_of_add_eq_zero_left he
  rw [fiberPoly, map_zero, zero_mul, sub_zero, ht, ← sub_neg_eq_add, ← map_neg,
    rootMultiplicity_X_sub_C_pow]

private theorem over_ordinary (h : CubicBranch a r b) (ht : t ≠ 0) (hx : x ≠ 0)
    (hb : t ≠ b) (hr : (fiberPoly a r x).IsRoot t) :
    (fiberPoly a r x).rootMultiplicity t = 1 := by
  have hn := (h.monic x).ne_zero
  have hpos := (rootMultiplicity_pos hn).mpr hr
  refine le_antisymm (le_of_not_gt fun hm => ?_) (Nat.succ_le_of_lt hpos)
  have hd := ((one_lt_rootMultiplicity_iff_isRoot hn).mp hm).2
  have he := fiber_derivative a h.pos x t
  rw [IsRoot.def] at hd hr
  rw [hd, hr, mul_zero, mul_zero, sub_zero] at he
  have hy : t + (a : K) ≠ 0 := by
    intro e
    simp only [fiberPoly, eval_sub, eval_pow, eval_add, eval_mul, eval_X, eval_C, e,
      zero_pow (by decide : 3 ≠ 0), zero_sub, neg_eq_zero] at hr
    exact mul_ne_zero hx (pow_ne_zero _ ht) hr
  exact hb (h.critical t ((mul_eq_zero.mp he.symm).resolve_left (pow_ne_zero _ hy)))

/-- The weighted multiplicity at a root only depends on the source parameter. -/
theorem weighted_multiplicity (h : CubicBranch a r b) (h1728 : (1728 : K) ≠ 0)
    (ht : t ≠ 0) (hr : (fiberPoly a r x).IsRoot t) :
    weight x * (fiberPoly a r x).rootMultiplicity t = if t = -64 then 3 else 6 := by
  by_cases hx : x = 1728
  · subst x
    rw [weight, ite_eq_right h1728, ite_eq_left rfl, h.over_special hr]
    by_cases hd : t = -64 <;> simp [hd]
  have hn : ¬(fiberPoly a r (1728 : K)).IsRoot t := fun g =>
    hx (((fiberPoly_root_iff a r x ht).mp hr).symm.trans ((fiberPoly_root_iff a r _ ht).mp g))
  have hd : t ≠ -64 := by
    intro e
    apply hn
    rw [h.factor, IsRoot.def, eval_mul, eval_sub, eval_X, eval_C, e, sub_self, mul_zero]
  have hb : t ≠ b := by
    intro e
    apply hn
    rw [h.factor, IsRoot.def, eval_mul, eval_pow, eval_sub, eval_X, eval_C, e,
      sub_self, zero_pow (by decide : 2 ≠ 0), zero_mul]
  rw [ite_eq_right hd]
  by_cases h0 : x = 0
  · subst x
    rw [weight, ite_eq_left rfl, over_zero hr]
  rw [weight, ite_eq_right h0, ite_eq_right hx, h.over_ordinary ht h0 hb hr, mul_one]

end CubicBranch
end TwoCorrespondence

end
end TwoRamificationFiber

section TwoRamificationPull

/-!
Identify the coefficientwise pullback with the product of the
cleared cubic fibres, including all powers of the weighted polynomial.
-/

open Polynomial
open scoped Classical
noncomputable section
namespace TwoCorrespondence

variable {K : Type*} [Field K] {t : K}

theorem eval_pull (a r n : ℕ) {P : K[X]} (hn : P.natDegree ≤ n) (ht : t ≠ 0) :
    (pull a r n P).eval t = (t^r)^n * P.eval ((t+(a : K))^3 / t^r) := by
  change (P.sum (fun i c => C c * term a r n i)).eval t = _
  rw [eval_sum, eval_eq_sum (p := P)]
  unfold Polynomial.sum
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have hle := (le_natDegree_of_mem_supp i hi).trans hn
  have he : (t^r)^n = (t^r)^(n-i) * (t^r)^i := by rw [← pow_add, Nat.sub_add_cancel hle]
  simp only [term, eval_mul, eval_C, eval_pow, eval_add, eval_X, eval_natCast]
  rw [pow_mul, pow_mul, div_pow, ← mul_div_assoc, ← mul_div_assoc,
    eq_div_iff (pow_ne_zero i (pow_ne_zero r ht)), he]
  ring

theorem eval_fiberProduct (a r : ℕ) (S : Finset K) (ht : t ≠ 0) :
    (fiberProduct a r S).eval t =
      (t^r)^(weightedDegree S) * (weightedPolynomial S).eval ((t+(a : K))^3 / t^r) := by
  unfold fiberProduct weightedDegree weightedPolynomial
  rw [eval_prod, eval_prod, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro x _
  simp only [fiberPoly, eval_pow, eval_sub, eval_add, eval_mul, eval_C, eval_X]
  rw [← mul_pow, mul_sub, mul_div_cancel₀ _ (pow_ne_zero r ht), mul_comm (t^r) x]

/-- Multiplication by X allows the evaluation proof to ignore the pole at zero. -/
theorem pull_weighted_pow [Infinite K] (a r : ℕ) (S : Finset K) (k : ℕ) :
    pull a r (weightedDegree S * k) (weightedPolynomial S ^ k) = fiberProduct a r S ^ k := by
  have hd : (weightedPolynomial S ^ k).natDegree ≤ weightedDegree S * k := by
    apply le_of_eq
    rw [natDegree_pow, weightedPolynomial_degree, Nat.mul_comm]
  apply mul_left_cancel₀ (X_ne_zero (R := K))
  apply Polynomial.funext
  intro z
  rw [eval_mul, eval_mul, eval_X]
  by_cases hz : z = 0
  · rw [hz, zero_mul, zero_mul]
  rw [eval_pull _ _ _ hd hz, eval_pow, eval_pow, eval_fiberProduct a r S hz, mul_pow,
    pow_mul (z^r) (weightedDegree S) k]

end TwoCorrespondence

end
end TwoRamificationPull

section TwoRamification

/-!
The pullbacks of every power of the weighted support polynomial coincide.
This supplies the polynomial, degree and ordinary root for ordinary_bound.
-/

open Polynomial
open scoped Classical
noncomputable section
namespace TwoCorrespondence

variable {K : Type*} [Field K] {S : Finset K}

namespace CubicBranch

variable {a r : ℕ} {b : K}

theorem product_monic (h : CubicBranch a r b) (S : Finset K) :
    (fiberProduct a r S).Monic :=
  monic_prod_of_monic S (fun x => (fiberPoly a r x)^weight x)
    (fun x _ => (h.monic x).pow (weight x))

theorem product_at_zero (h : CubicBranch a r b) (S : Finset K) :
    (fiberProduct a r S).rootMultiplicity 0 = 0 := by
  unfold fiberProduct
  rw [weighted_product_multiplicity S (fiberPoly a r) h.monic]
  apply Finset.sum_eq_zero
  intro x _
  rw [rootMultiplicity_eq_zero (h.at_zero x), mul_zero]

theorem product_multiplicity (h : CubicBranch a r b) (h1728 : (1728 : K) ≠ 0)
    (S : Finset K) {t : K} (ht : t ≠ 0) :
    (fiberProduct a r S).rootMultiplicity t =
      if (t+a)^3 / t^r ∈ S then (if t = -64 then 3 else 6) else 0 := by
  unfold fiberProduct
  rw [weighted_product_multiplicity S (fiberPoly a r) h.monic]
  let j := (t+a)^3 / t^r
  have hz (x : K) (hne : x ≠ j) : weight x * (fiberPoly a r x).rootMultiplicity t = 0 := by
    have hn : ¬ (fiberPoly a r x).IsRoot t :=
      fun hr => hne ((fiberPoly_root_iff a r x ht).mp hr).symm
    rw [rootMultiplicity_eq_zero hn, mul_zero]
  by_cases hj : j ∈ S
  · rw [ite_eq_left hj, Finset.sum_eq_single_of_mem j hj]
    · exact h.weighted_multiplicity h1728 ht ((fiberPoly_root_iff a r j ht).mpr rfl)
    · exact fun x _ hne => hz x hne
  · rw [ite_eq_right hj]
    exact Finset.sum_eq_zero fun x hx => hz x (fun e => hj (e ▸ hx))

end CubicBranch

variable [IsAlgClosed K] {p : ℕ} [CharP K p]

theorem StableSupport.fiberProducts_eq (hs : StableSupport S) (hp : 23 ≤ p) :
    fiberProduct 256 2 S = fiberProduct 16 1 S := by
  obtain ⟨h1728,hL,hR⟩ := cubic_branches (K := K) hp
  have he : (fiberProduct 256 2 S).roots = (fiberProduct 16 1 S).roots := by
    apply Multiset.ext.mpr
    intro t
    rw [count_roots, count_roots]
    by_cases ht : t = 0
    · rw [ht, hL.product_at_zero, hR.product_at_zero]
    rw [hL.product_multiplicity h1728 S ht, hR.product_multiplicity h1728 S ht]
    simp only [Nat.cast_ofNat, pow_one, hs t ht]
  rw [(IsAlgClosed.splits _).eq_prod_roots_of_monic (hL.product_monic S),
    (IsAlgClosed.splits _).eq_prod_roots_of_monic (hR.product_monic S), he]

theorem StableSupport.pull_eq (hs : StableSupport S) (hp : 23 ≤ p) (k : ℕ) :
    pull 256 2 (weightedDegree S * k) (weightedPolynomial S ^ k) =
      pull 16 1 (weightedDegree S * k) (weightedPolynomial S ^ k) := by
  rw [pull_weighted_pow, pull_weighted_pow, hs.fiberProducts_eq hp]

/-- Direct input for the differential equation, with no choice of k required. -/
theorem ramification (hp : 23 ≤ p) (hne : S.Nonempty)
    (hs : ∀ t : K, t ≠ 0 → ((t+256)^3/t^2 ∈ S ↔ (t+16)^3/t ∈ S)) :
    ∃ (P : K[X]) (D : ℕ) (x : K), x ∈ S ∧ x ≠ 0 ∧ x ≠ 1728 ∧
      P.rootMultiplicity x = 6 ∧ P.Monic ∧ P.natDegree = D ∧ 0 < D ∧ D ≤ 6 * S.card ∧
      ∀ k : ℕ, pull 256 2 (D*k) (P^k) = pull 16 1 (D*k) (P^k) := by
  obtain ⟨x,hx,h0,h1728⟩ := StableSupport.exists_ordinary hs hp hne
  obtain ⟨hd,hle⟩ := weightedDegree_bounds hne
  refine ⟨weightedPolynomial S, weightedDegree S, x, hx, h0, h1728, ?_,
    weightedPolynomial_monic S, weightedPolynomial_degree S, hd, hle, StableSupport.pull_eq hs hp⟩
  rw [weightedPolynomial_multiplicity hx, weight, ite_eq_right h0, ite_eq_right h1728]

end TwoCorrespondence

end
end TwoRamification

section TwoPull

/-! The two pullbacks intertwine the same differential operators. -/

open Polynomial
open scoped Classical
noncomputable section
namespace TwoCorrespondence

variable {K : Type*} [Field K]

theorem pull_C_mul (a r n : ℕ) (c : K) (P : K[X]) :
    pull a r n (C c * P) = C c * pull a r n P := by
  rw [←Polynomial.smul_eq_C_mul,←Polynomial.smul_eq_C_mul,map_smul]

theorem pull_ode_term (a r n i : ℕ) (hi : i ≤ n) :
    (X+(a:K[X]))^3 * pull a r n (ode (X^i : K[X])) =
      ((X+(a:K[X]))^3 * (12*(i:K[X])+1)^2 - 1728 * (144*(i:K[X])^2-48*(i:K[X]))*X^r) * term a r n i := by
  have h1 : (12*(i : K[X])+1)^2 = C ((12*(i : K)+1)^2) := by simp [map_ofNat]
  have h2 : 1728 * (144*(i : K[X])^2-48*(i:K[X])) = C (1728 * (144*(i : K)^2-48*(i:K))) := by simp [map_ofNat]
  rw [ode_X_pow,h1,h2,map_sub,pull_C_mul,pull_C_mul,pull_X_pow,pull_X_pow]
  cases i with
  | zero => simp
  | succ i =>
    have h : (X+(a:K[X]))^3 * term (K := K) a r n i = X^r * term a r n (i+1) := by
      unfold term
      rw [show n-i = n-(i+1)+1 by omega,Nat.mul_add r,Nat.mul_one,pow_add,
        Nat.mul_succ 3,pow_add (X+(a:K[X]))]
      ring
    rw [Nat.succ_sub_one]
    linear_combination -(C (1728 * (144*((i+1 : ℕ) : K)^2-48*((i+1 : ℕ) : K)))) * h

def Rule (a r g : ℕ) : Prop := (a = 256 ∧ r = 2 ∧ g = 1) ∨ (a = 16 ∧ r = 1 ∧ g = 4)

theorem factor_identity {a r g : ℕ} (h : Rule a r g) (x i : K[X]) :
    let Y := x + (a:K[X])
    let B := -(1+12*i)*(r:K[X])*Y+36*i*x
    (x+64)*(B^2+432*i*(a:K[X])*x)+6*x*B*Y+9*x*Y^2 =
      (g:K[X]) * (Y^3 * (12*(i:K[X])+1)^2 - 1728 * (144*(i:K[X])^2-48*(i:K[X]))*x^r) := by
  rcases h with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ <;> dsimp only <;> push_cast <;> ring

theorem pull_ode_monomial {a r g n i : ℕ} (h : Rule a r g)
    (hn : 12*(n : K)+1 = 0) (hi : i ≤ n) :
    upstairs (pull a r n (X^i : K[X])) =
      (g:K[X]) * (X+(a:K[X])) * pull a r n (ode (X^i : K[X])) := by
  have hc : 12*(n : K[X])+1 = 0 := by simpa [map_ofNat] using congrArg C hn
  let B : K[X] := (r:K[X]) * ((n-i:ℕ):K[X]) * (X+(a:K[X])) + 3*(i:K[X])*X
  let Y : K[X] := X+(a:K[X])
  let Z := term (K := K) a r n i
  have hb : 12 * B = -(1+12*(i:K[X]))*(r:K[X])*Y+36*(i:K[X])*X := by
    dsimp only [B,Y]
    rw [Nat.cast_sub hi]
    linear_combination (r:K[X])*(X+(a:K[X])) * hc
  have hY : Y ≠ 0 := by
    intro he
    have hd := congrArg derivative he
    simp [Y] at hd
  have h₁ : Y * euler Z = B * Z := term_euler a r n i
  have h₂ : Y^2 * euler (euler Z) = (B^2+3*(i:K[X])*(a:K[X])*X)*Z := term_euler_sq a r n i
  apply mul_left_cancel₀ (pow_ne_zero 2 hY)
  rw [upstairs_apply,pull_X_pow]
  calc
    _ = ((X+64)*((12*B)^2+432*(i:K[X])*(a:K[X])*X)+6*X*(12*B)*Y+9*X*Y^2) * Z := by
      change Y^2 * (144*(X+64)*euler (euler Z)+72*X*euler Z+9*X*Z) = _
      linear_combination 144*(X+64) * h₂ + 72*X*Y * h₁
    _ = _ := by
      rw [hb]
      have he := congrArg (fun z => z * Z) (factor_identity h X (i:K[X]))
      dsimp only [Z,Y] at he ⊢
      rw [he, mul_assoc (g:K[X]), ←pull_ode_term a r n i hi]
      ring

theorem pull_ode {a r g n : ℕ} (h : Rule a r g) (hn : 12*(n : K)+1 = 0) (P : K[X])
    (hp : P.natDegree ≤ n) :
    upstairs (pull a r n P) = (g:K[X]) * (X+(a:K[X])) * pull a r n (ode P) := by
  rw [P.as_sum_range_C_mul_X_pow' (Nat.lt_succ_of_le hp),map_sum,map_sum,map_sum,map_sum,
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have hi' : i ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  rw [←Polynomial.smul_eq_C_mul,map_smul,map_smul,map_smul,map_smul,
    pull_ode_monomial h hn hi',mul_smul_comm]

end TwoCorrespondence

end
end TwoPull

section TwoDegree

/-! Degree argument for a stable divisor of the 2-correspondence. -/

open Polynomial
open scoped Classical
noncomputable section
namespace TwoCorrespondence

variable {K : Type*} [Field K]

theorem term_monic (a r n i : ℕ) : (term (K := K) a r n i).Monic := by
  have hy : (X+(a:K[X])).Monic := by simpa using (monic_X_add_C (a:K))
  exact (monic_X_pow _).mul (hy.pow _)

theorem term_degree (a r n i : ℕ) :
    (term (K := K) a r n i).natDegree = r*(n-i)+3*i := by
  have hy : (X+(a:K[X])).natDegree = 1 := by simpa using (natDegree_X_add_C (a:K))
  have hne := ne_zero_of_natDegree_gt (hy.symm ▸ Nat.zero_lt_one : 0 < (X+(a:K[X])).natDegree)
  rw [term,natDegree_mul (pow_ne_zero _ X_ne_zero) (pow_ne_zero _ hne),
    natDegree_X_pow,natDegree_pow,hy,mul_one]

theorem pull_degree (a r n : ℕ) (hr : r = 1 ∨ r = 2) {P : K[X]} (hp : P ≠ 0)
    (hn : P.natDegree ≤ n) :
    (pull a r n P).natDegree = r*(n-P.natDegree)+3*P.natDegree := by
  let f (i : ℕ) := C (P.coeff i) * term (K := K) a r n i
  have hf (i : ℕ) (hi : i ∈ P.support) : (f i).natDegree = r*(n-i)+3*i := by
    unfold f
    rw [natDegree_C_mul (mem_support_iff.mp hi), term_degree]
  change (∑ i ∈ P.support, f i).natDegree = _
  rw [natDegree_sum_eq_of_disjoint]
  · apply le_antisymm
    · apply Finset.sup_le
      intro i hi
      rw [hf i hi]
      have := le_natDegree_of_mem_supp i hi
      rcases hr with rfl | rfl <;> omega
    · have htop := natDegree_mem_support_of_ne_zero hp
      rw [←hf _ htop]
      exact Finset.le_sup (f := fun i => (f i).natDegree) htop
  · intro i hi j hj hij
    change (f i).natDegree ≠ (f j).natDegree
    rw [hf _ hi.1,hf _ hj.1]
    have hh := le_natDegree_of_mem_supp i hi.1
    have := le_natDegree_of_mem_supp j hj.1
    rcases hr with rfl | rfl <;> omega

theorem coeff_euler (P : K[X]) (i : ℕ) :
    (euler P).coeff i = P.coeff i * i := by
  cases i with
  | zero => simp [euler_apply]
  | succ i => rw [euler_apply,coeff_X_mul,coeff_derivative,Nat.cast_add,Nat.cast_one]

theorem coeff_ode (P : K[X]) (i : ℕ) :
    (ode P).coeff i = P.coeff i * (12*i+1)^2 -
      P.coeff (i+1) * (1728 * (144*((i+1 : ℕ) : K)^2-48*((i+1 : ℕ) : K))) := by
  have h := congrArg (fun Q : K[X] => Q.coeff (i+1)) (ode_euler P)
  simp only [coeff_sub,coeff_X_mul,coeff_add,coeff_ofNat_mul,coeff_euler] at h
  linear_combination h

theorem degree_ode_lt {P : K[X]} {n : ℕ} (hn : 12*(n:K)+1 = 0)
    (hle : P.natDegree ≤ n) (h : ode P ≠ 0) : (ode P).natDegree < n := by
  by_contra! hge
  let i := (ode P).natDegree
  have htop : (ode P).coeff i ≠ 0 := leadingCoeff_ne_zero.mpr h
  rw [coeff_ode,coeff_eq_zero_of_natDegree_lt (show P.natDegree < i+1 by omega),
    zero_mul,sub_zero] at htop
  rcases eq_or_lt_of_le hge with he | he
  · change n = i at he
    rw [←he,hn,zero_pow (by decide : 2 ≠ 0),mul_zero] at htop
    exact htop rfl
  · rw [coeff_eq_zero_of_natDegree_lt (hle.trans_lt he),zero_mul] at htop
    exact htop rfl

theorem ode_zero {n : ℕ} {P : K[X]} (hn : 12*(n:K)+1 = 0)
    (h4 : (4:K) ≠ 0) (hdeg : P.natDegree ≤ n) (he : pull 256 2 n P = pull 16 1 n P) :
    ode P = 0 := by
  by_contra hc
  have hl := degree_ode_lt hn hdeg hc
  have h₁ := pull_ode (a := 256) (r := 2) (g := 1) (.inl ⟨rfl,rfl,rfl⟩) hn P hdeg
  have h₂ := pull_ode (a := 16) (r := 1) (g := 4) (.inr ⟨rfl,rfl,rfl⟩) hn P hdeg
  rw [he,h₂] at h₁
  have hd (a r : ℕ) (hr : r = 1 ∨ r = 2) (hr' : 0 < r) :
      pull (K := K) a r n (ode P) ≠ 0 := by
    apply ne_zero_of_natDegree_gt (n := 0)
    rw [pull_degree a r n hr hc hl.le]
    exact lt_of_lt_of_le (Nat.mul_pos hr' (Nat.sub_pos_of_lt hl)) (Nat.le_add_right _ _)
  have hy (a : ℕ) : (X+(a:K[X])).natDegree = 1 := by simpa using natDegree_X_add_C (a:K)
  have hy' (a : ℕ) : X+(a:K[X]) ≠ 0 := ne_zero_of_natDegree_gt (n := 0) (by rw [hy];decide)
  have eq := congrArg Polynomial.natDegree h₁
  rw [Nat.cast_one,one_mul,Nat.cast_ofNat,←map_ofNat (C : K →+* K[X]),
    mul_assoc,natDegree_C_mul h4,natDegree_mul (hy' _) (hd _ _ (.inl rfl) (by decide)),
    natDegree_mul (hy' _) (hd _ _ (.inr rfl) (by decide)),hy,hy,
    pull_degree _ _ _ (.inl rfl) hc hl.le,pull_degree _ _ _ (.inr rfl) hc hl.le] at eq
  omega

end TwoCorrespondence

end
end TwoDegree

section TwoMultiplicity

/-! A nonexceptional root forces a congruence on the degree. -/

open Polynomial
open scoped Classical
noncomputable section
namespace TwoCorrespondence

variable {K : Type*} [Field K]

theorem first_shift (x : K) (e : ℕ) (G : K[X]) :
    (X-C x) * derivative ((X-C x)^e * G) =
      (X-C x)^e * ((e:K[X]) * G + (X-C x) * derivative G) := by
  have he : (X-C x) * derivative ((X-C x)^e) = (e:K[X]) * (X-C x)^e := by
    cases e with
    | zero => simp
    | succ i =>
      rw [derivative_pow_succ,derivative_sub,derivative_X,derivative_C,pow_succ]
      rw [map_add,map_one,map_natCast,Nat.cast_succ]
      ring
  rw [derivative_mul]
  linear_combination G * he

theorem second_shift (x : K) (e : ℕ) (G : K[X]) :
    let H := (e:K[X]) * G + (X-C x) * derivative G
    (X-C x)^2 * derivative (derivative ((X-C x)^e * G)) =
      (X-C x)^e * (((e:K[X])-1) * H + (X-C x) * derivative H) := by
  intro H
  have h := first_shift x e G
  have h' := congrArg derivative h
  rw [derivative_mul,derivative_sub,derivative_X,derivative_C] at h'
  have he := first_shift x e H
  change (X-C x) * derivative ((X-C x)^e * G) = (X-C x)^e * H at h
  change (1-0)*derivative ((X-C x)^e * G) + (X-C x)*derivative (derivative ((X-C x)^e * G)) =
    derivative ((X-C x)^e * H) at h'
  linear_combination (X-C x) * h' + he - h

theorem ordinary_root (x : K) (e : ℕ) (G : K[X]) (hg : G.eval x ≠ 0)
    (h : ode ((X-C x)^e * G) = 0)
    (hx : x ≠ 0) (hex : x ≠ 1728) (h12 : (12:K) ≠ 0) : (e:K) = 0 ∨ (e:K) = 1 := by
  let Y := X-C x
  let H := (e:K[X]) * G + Y * derivative G
  have he : 144*X*(X-1728)*(((e:K[X])-1)*H + Y*derivative H) +
      (168*X-96*1728)*Y*H + Y^2*G = 0 := by
    apply mul_left_cancel₀ (pow_ne_zero e (X_sub_C_ne_zero x))
    rw [mul_zero]
    rw [ode_apply] at h
    have h₁ := first_shift x e G
    have h₂ := second_shift x e G
    dsimp only [H,Y]
    dsimp only at h₂
    linear_combination (X-C x)^2*h - (144*X*(X-1728))*h₂ -
      ((168*X-96*1728)*(X-C x))*h₁
  have hval := congrArg (Polynomial.eval x) he
  simp [H,Y] at hval
  have h144 : (144:K) ≠ 0 := by
    rw [show (144:K) = 12^2 by ring]
    exact pow_ne_zero 2 h12
  by_contra! hbad
  have hz := sub_ne_zero.mpr hex
  have h1 := sub_ne_zero.mpr hbad.2
  simp_all only [mul_eq_zero,or_self]

theorem ordinary_bound (P : K[X]) (x : K) (D k : ℕ)
    (hP : P ≠ 0) (hD : P.natDegree = D) (hroot : P.rootMultiplicity x = 6)
    (hx : x ≠ 0) (hex : x ≠ 1728) (h12 : (12:K) ≠ 0)
    (hn : 12*(D:K)*(k:K) + 1 = 0) (he : pull 256 2 (D*k) (P^k) = pull 16 1 (D*k) (P^k)) :
    2*(D:K)+1 = 0 := by
  have h₄ : (4:K) ≠ 0 := by
    intro hc
    apply h12
    rw [show (12:K) = 3*4 by ring,hc,mul_zero]
  have h₀ := ode_zero (n := D*k) (by rw [Nat.cast_mul,←mul_assoc];exact hn) h₄
    (by rw [natDegree_pow,hD,mul_comm]) he
  obtain ⟨G,hg,hg'⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd P hP x
  have hnz : eval x G ≠ 0 := fun h => hg' (dvd_iff_isRoot.mpr h)
  rw [hroot] at hg
  rw [hg,mul_pow,←pow_mul] at h₀
  have hc := ordinary_root x (6*k) (G^k) (by rw [eval_pow];exact pow_ne_zero _ hnz) h₀
    hx hex h12
  rw [Nat.cast_mul,Nat.cast_ofNat] at hc
  rcases hc with hc | hc
  · have : (1:K) = 0 := by linear_combination hn - 2*(D:K) * hc
    exact (one_ne_zero this).elim
  · linear_combination hn - 2*(D:K) * hc

end TwoCorrespondence

end
end TwoMultiplicity

section TwoBound

/-! A nonempty support stable under both branches must be large. -/

open Polynomial
noncomputable section
namespace TwoCorrespondence

variable {K : Type} [Field K] [IsAlgClosed K] {p : ℕ} [Fact p.Prime] [CharP K p]

omit [IsAlgClosed K] [Fact p.Prime] in
private theorem small_nonzero (a : ℕ) (ha : 0 < a) (hb : a < p) : (a:K) ≠ 0 :=
  fun h => hb.not_ge (Nat.le_of_dvd ha ((CharP.cast_eq_zero_iff K p a).mp h))

private theorem choose_weight {D : ℕ} (hp : 23 ≤ p) (hd : 0 < D) (hb : D < p) :
    ∃ k : ℕ, 12*(D:K)*(k:K) + 1 = 0 := by
  let u : ZMod p := 12 * (D:ZMod p)
  have hu : u ≠ 0 := mul_ne_zero
    (by exact_mod_cast small_nonzero (K := ZMod p) (p := p) 12 (by decide) (by omega))
    (small_nonzero D hd hb)
  let k := (-u⁻¹).val
  have he : (12:ZMod p) * (D:ZMod p) * (k:ZMod p) + 1 = 0 := by
    change u * ((-u⁻¹).val : ZMod p) + 1 = 0
    rw [ZMod.natCast_zmod_val,mul_neg,mul_inv_cancel₀ hu,neg_add_cancel]
  have hel := congrArg (ZMod.castHom (dvd_refl p) K) he
  exact ⟨k,by simpa only [map_add,map_mul,map_ofNat,map_natCast,map_one,map_zero] using hel⟩

theorem support_bound (hp : 23 ≤ p) {S : Finset K} (hne : S.Nonempty)
    (hs : ∀ t : K, t ≠ 0 → ((t+256)^3/t^2 ∈ S ↔ (t+16)^3/t ∈ S)) :
    p ≤ 12 * S.card + 1 := by
  obtain ⟨P,D,x,_,hx,hex,hroot,hP,hdeg,hd,hle,hpull⟩ := ramification hp hne hs
  by_contra! hb
  obtain ⟨k,hk⟩ := choose_weight (K := K) hp hd (by omega)
  have ht : (12:K) ≠ 0 := by
    simpa using small_nonzero (K := K) (p := p) 12 (by decide) (by omega)
  have h := ordinary_bound P x D k hP.ne_zero hdeg hroot hx hex ht hk (hpull k)
  apply small_nonzero (K := K) (p := p) (2*D+1) (by omega) (by omega)
  simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one] using h

end TwoCorrespondence

end
end TwoBound

section TwoNontrivial

/-! Small integral supports cannot be fixed under the degree-two correspondence. -/

open Polynomial PhiPrime
open scoped Classical
noncomputable section
namespace TwoCorrespondence

variable {p : ℕ} [Fact p.Prime]

private theorem symmetry {K : Type} [Field K] {x y : K}
    (h : ((Φ 2).map (intEval x)).eval y = 0) :
    ((Φ 2).map (intEval y)).eval x = 0 := by
  rw [two_eval,formulaTwo] at h ⊢
  linear_combination h

theorem nontrivial (hl : 23 ≤ p) {H A : ℤ[X]}
    (hm : H.Monic) (hd : 0 < H.natDegree) (hs : 12 * H.natDegree + 1 < p)
    (move : ∀ x y : AlgebraicClosure (ZMod p), intEval x H = 0 →
      ((Φ 2).map (intEval x)).eval y = 0 → intEval y A = 0) :
    A.map (Int.castRingHom (ZMod p)) ≠ (H^3).map (Int.castRingHom (ZMod p)) := by
  intro he
  let K := AlgebraicClosure (ZMod p)
  let P := H.map (algebraMap ℤ K)
  have hP : P.Monic := hm.map _
  have hdeg : P.natDegree = H.natDegree := hm.natDegree_map _
  have hpos : P.degree ≠ 0 := by
    rw [degree_eq_natDegree hP.ne_zero,hdeg]
    exact_mod_cast hd.ne'
  let S := P.roots.toFinset
  have mem (x : K) : x ∈ S ↔ intEval x H = 0 := by
    unfold S
    rw [Multiset.mem_toFinset,mem_roots hP.ne_zero,IsRoot.def]
    exact iff_of_eq (congrArg (· = 0) (eval_map_algebraMap H x))
  have hne : S.Nonempty := by
    obtain ⟨x,hx⟩ := IsAlgClosed.exists_root P hpos
    exact ⟨x,Multiset.mem_toFinset.mpr ((mem_roots hP.ne_zero).mpr hx)⟩
  have hcard : S.card ≤ H.natDegree :=
    (Multiset.toFinset_card_le _).trans ((card_roots' P).trans hdeg.le)
  have eq : A.map (algebraMap ℤ K) = (H^3).map (algebraMap ℤ K) := by
    have h := congrArg (Polynomial.map (algebraMap (ZMod p) K)) he
    rw [Polynomial.map_map,Polynomial.map_map,
      show (algebraMap (ZMod p) K).comp (Int.castRingHom (ZMod p)) = algebraMap ℤ K from
        Subsingleton.elim ..] at h
    exact h
  have step {x y : K} (h : ((Φ 2).map (intEval x)).eval y = 0) (hx : x ∈ S) : y ∈ S := by
    have hy : intEval y A = 0 := move x y ((mem x).mp hx) h
    have e : intEval y A = intEval y (H ^ 3) := by
      exact (eval_map_algebraMap A y).symm.trans
        ((congrArg (Polynomial.eval y) eq).trans (eval_map_algebraMap (H^3) y))
    rw [e,map_pow] at hy
    exact (mem y).mpr (eq_zero_of_pow_eq_zero hy)
  have hb := support_bound hl hne (fun t ht =>
    ⟨step (parametrization_two t ht),step (symmetry (parametrization_two t ht))⟩)
  omega

end TwoCorrespondence

end
end TwoNontrivial
