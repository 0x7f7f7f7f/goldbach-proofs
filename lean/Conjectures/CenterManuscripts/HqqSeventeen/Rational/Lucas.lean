import Mathlib.NumberTheory.PellMatiyasevic
import Mathlib.Data.Int.ModEq
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Finset.Lattice.Union
import Mathlib.Tactic.Positivity
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Data.Fintype.BigOperators

-- Rational.Integer.Lucas
section

/-!
Signed Lucas coordinates (Sun--Xie 2612.00568v1, §2).
The index is an integer throughout. We use the unit in ℤ[√Δ], so the
addition identities apply to negative representatives of a residue class.
-/

namespace Hqq17.Lucas

def delta (A : ℤ) := A^2-1

def generator (A : ℤ) : (Zsqrtd (delta A))ˣ :=
  let u : Zsqrtd (delta A) := ⟨A, 1⟩
  have hu : u * star u = 1 := by
    apply Pell.isPell_norm.mp
    change A * A - (A^2 - 1) * 1 * 1 = 1
    ring
  ⟨u, star u, hu, (mul_comm _ _).trans hu⟩

def point (A n : ℤ) : Zsqrtd (delta A) := ↑(generator A ^ n)
def T (A n : ℤ) := (point A n).re
def D (A n : ℤ) := (point A n).im

@[simp] theorem point_zero (A : ℤ) : point A 0 = 1 := by simp [point]
@[simp] theorem T_zero (A : ℤ) : T A 0 = 1 := by simp [T]
@[simp] theorem D_zero (A : ℤ) : D A 0 = 0 := by simp [D]
@[simp] theorem T_one (A : ℤ) : T A 1 = A := by simp [T,point,generator]
@[simp] theorem D_one (A : ℤ) : D A 1 = 1 := by simp [D,point,generator]

theorem point_add (A m n : ℤ) : point A (m+n) = point A m * point A n := by
  simp only [point, zpow_add, Units.val_mul]

theorem T_add (A m n : ℤ) :
    T A (m+n) = T A m*T A n + delta A*D A m*D A n := by
  simp only [T,D,point_add,Zsqrtd.re_mul]

theorem D_add (A m n : ℤ) :
    D A (m+n) = T A m*D A n + D A m*T A n := by
  simp only [T,D,point_add,Zsqrtd.im_mul]

theorem point_neg (A n : ℤ) : point A (-n) = star (point A n) := by
  have h (k : ℕ) : point A (-(k:ℤ)) = star (point A k) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.cast_succ, neg_add, point_add, ih, point_add, star_mul, mul_comm]
      have hh : point A (-1) = star (point A 1) := by
        rw [point, point, zpow_neg, zpow_one]
        rfl
      rw [hh]
  rcases Int.eq_nat_or_neg n with ⟨k, rfl | rfl⟩
  · exact h k
  · rw [neg_neg, h, star_star]

@[simp] theorem T_neg (A n : ℤ) : T A (-n) = T A n := by simp [T,point_neg]
@[simp] theorem D_neg (A n : ℤ) : D A (-n) = -D A n := by simp [D,point_neg]

theorem pell (A n : ℤ) : T A n ^ 2 - delta A * D A n ^ 2 = 1 := by
  have h := T_add A n (-n)
  rw [add_neg_cancel, T_zero, T_neg, D_neg] at h
  linear_combination -h

theorem T_double (A n : ℤ) : T A (2*n) = 2*T A n^2-1 := by
  rw [two_mul n,T_add]
  linear_combination -(pell A n)

theorem D_double (A n : ℤ) : D A (2*n) = 2*T A n*D A n := by
  rw [two_mul n,D_add]
  ring

theorem D_triple (A n : ℤ) : D A (3*n) = 3*D A n+4*delta A*D A n^3 := by
  rw [show 3*n=2*n+n by ring,D_add,D_double,T_double]
  linear_combination 4*D A n*(pell A n)

theorem D_difference (A u v : ℤ) :
    D A (u+v)-D A (u-v) = 2*T A u*D A v := by
  rw [sub_eq_add_neg u, D_add, D_add, D_neg, T_neg]
  ring

theorem T_difference (A u v : ℤ) :
    T A (u+v)-T A (u-v) = 2*delta A*D A u*D A v := by
  rw [sub_eq_add_neg u, T_add, T_add, D_neg, T_neg]
  ring

/-- Connect the signed unit to the verified positive-index library. -/
theorem nat_pair {A : ℕ} (hA : 1 < A) (n : ℕ) :
    T A n = (Pell.xn hA n : ℤ) ∧ D A n = (Pell.yn hA n : ℤ) := by
  have hd : delta A = (↑(A*A-1 : ℕ) : ℤ) := by
    rw [Pell.dz_val hA]
    simp [delta, Pell.az, sq]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ,T_add,D_add,T_one,D_one,ih.1,ih.2,hd,
      Pell.xn_succ,Pell.yn_succ]
    push_cast
    constructor <;> ring

theorem T_lower {A : ℕ} (hA : 1 < A) (n : ℕ) :
    (A : ℤ)^n ≤ T A n := by
  rw [(nat_pair hA n).1]
  exact_mod_cast Pell.xn_ge_a_pow hA n

theorem D_dvd {A : ℕ} (hA : 1 < A) (m n : ℤ) :
    D A m ∣ D A n ↔ m ∣ n := by
  have h (i j : ℕ) : D A i ∣ D A j ↔ (i:ℤ) ∣ j := by
    rw [(nat_pair hA i).2, (nat_pair hA j).2]
    exact_mod_cast Pell.y_dvd_iff hA i j
  rcases Int.eq_nat_or_neg m with ⟨i,rfl | rfl⟩ <;>
    rcases Int.eq_nat_or_neg n with ⟨j,rfl | rfl⟩ <;>
    simpa using h i j

theorem characterize {A : ℕ} (hA : 1 < A) {x y : ℤ}
    (hx : 0 ≤ x) (he : x^2-delta A*y^2 = 1) :
    ∃ n : ℤ, T A n = x ∧ D A n = y := by
  have hd : delta A = (↑(A*A-1 : ℕ) : ℤ) := by
    rw [Pell.dz_val hA]
    simp [delta, Pell.az, sq]
  have hn : x.natAbs*x.natAbs = 1 + (A*A-1)*(y.natAbs*y.natAbs) := by
    have he' : (x.natAbs : ℤ)*(x.natAbs : ℤ) =
        1 + (↑(A*A-1 : ℕ) : ℤ)*((y.natAbs : ℤ)*(y.natAbs : ℤ)) := by
      rw [← hd, Int.natCast_natAbs, Int.natCast_natAbs, ← sq, ← sq, sq_abs, sq_abs]
      linarith
    exact_mod_cast he'
  have hp : x.natAbs*x.natAbs - (A*A-1)*y.natAbs*y.natAbs = 1 := by
    rw [hn, mul_assoc]
    omega
  obtain ⟨k, hxk, hyk⟩ := Pell.eq_pell hA hp
  obtain ⟨ht, hu⟩ := nat_pair hA k
  rw [← hxk, Int.natCast_natAbs, abs_of_nonneg hx] at ht
  rw [← hyk, Int.natCast_natAbs] at hu
  rcases le_total 0 y with hy | hy
  · exact ⟨k,ht,hu.trans (abs_of_nonneg hy)⟩
  · exact ⟨-(k:ℤ), by rw [T_neg,ht], by rw [D_neg, hu, abs_of_nonpos hy,neg_neg]⟩

/-- Algebraic substitution at a fixed (possibly negative) phase. -/
theorem composition (A m n : ℤ) :
    T A (m*n) = T (T A m) n ∧ D A (m*n) = D A m * D (T A m) n := by
  have hd : delta (T A m) = delta A * D A m ^ 2 := by
    unfold delta
    have h := pell A m
    unfold delta at h
    linarith
  have h (k : ℕ) :
      T A (m*k) = T (T A m) k ∧ D A (m*k) = D A m * D (T A m) k := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.cast_succ,mul_add,mul_one,T_add,D_add,T_add (T A m),D_add (T A m),
        ih.1,ih.2,T_one,D_one,hd]
      constructor <;> ring
  rcases Int.eq_nat_or_neg n with ⟨k, rfl | rfl⟩
  · exact h k
  · simpa only [mul_neg,T_neg,D_neg] using
      (show T A (m*k) = T (T A m) k ∧ -(D A (m*k)) = -(D A m * D (T A m) k)
       from ⟨(h k).1,congrArg Neg.neg (h k).2⟩)

theorem base_congr {A B m : ℤ} (hab : A ≡ B [ZMOD m]) (n : ℤ) :
    T A n ≡ T B n [ZMOD m] ∧ D A n ≡ D B n [ZMOD m] := by
  have hd : delta A ≡ delta B [ZMOD m] := (hab.pow 2).sub_right 1
  have h (k : ℕ) : T A k ≡ T B k [ZMOD m] ∧ D A k ≡ D B k [ZMOD m] := by
    induction k with
    | zero => simp
    | succ k ih =>
      simp only [Nat.cast_succ, T_add, D_add, T_one, D_one, mul_one]
      exact ⟨(ih.1.mul hab).add (hd.mul ih.2), ih.1.add (ih.2.mul hab)⟩
  rcases Int.eq_nat_or_neg n with ⟨k, rfl | rfl⟩
  · exact h k
  · rw [T_neg,T_neg,D_neg,D_neg,Int.neg_modEq_neg]
    exact h k

end Hqq17.Lucas

end

-- Rational.Integer.Lifting
section

/-!
Elementary lifts used by Lucas winding tests. Compare Sun--Xie, Hexagon
2612.00568v1, Lemmas 6.3, 6.5 and 9.16. The cubic calculation is also
valid at a pure half-trace support, with the half-trace as k.
-/

namespace Hqq17.Lifting

/-- A unit linear coefficient gives one residue class, also for L = 1. -/
theorem linear_class {L u : ℤ} (hu : IsCoprime L u) (b : ℤ) :
    ∃ z₀ : ℤ, ∀ z : ℤ, L ∣ u*z-b ↔ z ≡ z₀ [ZMOD L] := by
  obtain ⟨i,j,h⟩ := hu
  have h₀ : L ∣ u*(j*b)-b := ⟨-i*b, by linear_combination b*h⟩
  refine ⟨j*b, fun z => ?_⟩
  rw [Int.modEq_comm, Int.modEq_iff_dvd]
  have hc : IsCoprime L u := ⟨i,j,h⟩
  exact (show L ∣ u*z-b ↔ L ∣ u*(z-j*b) by
    rw [mul_sub, show u*z-u*(j*b) = (u*z-b)-(u*(j*b)-b) by ring, dvd_sub_left h₀]).trans
    hc.dvd_mul_left_iff

/-- A quadratic correction divisible by L does not destroy unique lifting. -/
theorem quadratic_class {L u : ℤ} (hu : IsCoprime L u) (v b : ℤ) :
    ∃ z₀ : ℤ, ∀ z : ℤ, L^2 ∣ u*z + L*v*z^2 - b ↔ z ≡ z₀ [ZMOD L^2] := by
  let p (z : ℤ) := u*z + L*v*z^2 - b
  obtain ⟨z₁, hz₁⟩ := linear_class hu b
  obtain ⟨m,hm⟩ : L ∣ p z₁ := by
    unfold p
    rw [add_sub_right_comm]
    exact dvd_add ((hz₁ z₁).mpr (Int.ModEq.refl _)) (by exact ⟨v*z₁^2, by ring⟩)
  obtain ⟨t,ht⟩ := linear_class hu (-m)
  obtain ⟨w,hw⟩ := (ht t).mpr (Int.ModEq.refl _)
  let z₀ := z₁+L*t
  have h₀ : L^2 ∣ p z₀ := by
    refine ⟨w+2*v*z₁*t+L*v*t^2, ?_⟩
    unfold z₀ p
    unfold p at hm
    linear_combination hm + L*hw
  refine ⟨z₀, fun z => ?_⟩
  have he : p z - p z₀ = (u+L*(v*(z+z₀)))*(z-z₀) := by unfold p; ring
  have hc : IsCoprime L (u+L*(v*(z+z₀))) := by
    obtain ⟨i,j,h⟩ := hu
    exact ⟨i-j*(v*(z+z₀)), j, by linear_combination h⟩
  change L^2 ∣ p z ↔ _
  rw [← dvd_sub_left h₀, he, (hc.pow_left (m := 2)).dvd_mul_left_iff,
    Int.modEq_comm, Int.modEq_iff_dvd]

/-- Expansion in the quotient by K³. The parameter c₂ is the coefficient
of the second-order correction; for the pure support it is -8*C². -/
theorem cube_mod {K d X B c₂ z : ℤ}
    (hx : X ≡ d+K*B*z+K^2*c₂*d*z^2 [ZMOD K^3]) :
    X^3-d^3 ≡ K*(3*d^2*B*z+3*K*d*(B^2+c₂*d^2)*z^2) [ZMOD K^3] := by
  refine ((hx.pow 3).sub_right (d^3)).trans ?_
  rw [Int.modEq_iff_dvd]
  refine ⟨-(B^3*z^3 + 6*B*c₂*d^2*z^3 +
    3*K*B^2*c₂*d*z^4 + 3*K*c₂^2*d^3*z^4 +
    3*K^2*B*c₂^2*d^2*z^5 + K^3*c₂^3*d^3*z^6), ?_⟩
  ring

theorem cube_factor {K k L a X B c₂ z : ℤ} (hK : K = k*L) (hn : K ≠ 0)
    (hx : X ≡ k*a+K*B*z+K^2*c₂*(k*a)*z^2 [ZMOD K^3]) (b : ℤ) :
    K^3 ∣ X^3-(k*a)^3-K*b ↔
      L^2*k^2 ∣ k^2*(3*a^2*B*z+L*(3*a*(B^2+c₂*(k*a)^2))*z^2)-b := by
  rw [((cube_mod hx).sub_right (K*b)).dvd_iff]
  have he : K*(3*(k*a)^2*B*z+3*K*(k*a)*(B^2+c₂*(k*a)^2)*z^2)-K*b =
      K*(k^2*(3*a^2*B*z+L*(3*a*(B^2+c₂*(k*a)^2))*z^2)-b) := by
    rw [hK]
    ring
  rw [he, show K^3 = K*(L^2*k^2) by rw [hK]; ring, mul_dvd_mul_iff_left hn]

/-- The precise local criterion. The only supplied Lucas facts are the
third-order expansion and the reduction of the target ordinate modulo k². -/
theorem cubic_reader {K k L a B c₂ y v c : ℤ} (X : ℤ → ℤ)
    (hK : K = k*L) (hn : K ≠ 0)
    (ha : IsCoprime k a) (hu : IsCoprime L (3*a^2*B))
    (hy : y ≡ k*a*v [ZMOD k^2])
    (hx : ∀ z, X z ≡ k*a+K*B*z+K^2*c₂*(k*a)*z^2 [ZMOD K^3]) :
    ∃ z₀ : ℤ, ∀ z : ℤ,
      K^3 ∣ (X z)^3-(k*a)^3-K*(y-c*(k*a)) ↔
        k ∣ v-c ∧ z ≡ z₀ [ZMOD L^2] := by
  have hk : k ≠ 0 := left_ne_zero_of_mul (hK ▸ hn)
  have htest : k^2 ∣ y-c*(k*a) ↔ k ∣ v-c := by
    rw [(hy.sub_right (c*(k*a))).dvd_iff, show k*a*v-c*(k*a) = k*(a*(v-c)) by ring,
      sq, mul_dvd_mul_iff_left hk, ha.dvd_mul_left_iff]
  by_cases h : k ∣ v-c
  · obtain ⟨b,hb⟩ := htest.mpr h
    obtain ⟨z₀,hz₀⟩ := quadratic_class hu (3*a*(B^2+c₂*(k*a)^2)) b
    refine ⟨z₀, fun z => ?_⟩
    rw [cube_factor hK hn (hx z), hb, ← mul_sub, mul_comm (L^2),
      mul_dvd_mul_iff_left (pow_ne_zero 2 hk), hz₀, and_iff_right h]
  · refine ⟨0, fun z => ?_⟩
    rw [cube_factor hK hn (hx z)]
    constructor
    · intro hd
      have ht := dvd_of_mul_left_dvd hd
      exact (h (htest.mp ((dvd_sub_right (dvd_mul_right _ _)).mp ht))).elim
    · exact fun hh => (h hh.1).elim

end Hqq17.Lifting

end

-- Rational.Integer.Expansion
section

/-!
Signed expansion at a pure half-trace. The first two coefficients follow
from the Pell identity; the two-sided induction avoids any division by 2.
The cubed ordinate supplies the input congruence at an extra pure depth,
using the ordinary pure supports of Sun--Xie, Hexagon 2612.00568v1, §6.
-/

namespace Hqq17.Lucas

theorem four_step (A j : ℤ) :
    T A (4*j) ≡ 1-8*(T A j)^2 [ZMOD (T A j)^3] ∧
    D A (4*j) ≡ -4*T A j*D A j [ZMOD (T A j)^3] := by
  rw [show 4*j = 2*(2*j) by ring,T_double,D_double,T_double,D_double]
  constructor
  · exact Int.modEq_iff_dvd.mpr ⟨-8*T A j, by ring⟩
  · exact Int.modEq_iff_dvd.mpr ⟨-8*D A j, by ring⟩

theorem four_nat (A j : ℤ) (n : ℕ) :
    T A (4*j*n) ≡ 1-8*(T A j)^2*(n:ℤ)^2 [ZMOD (T A j)^3] ∧
    D A (4*j*n) ≡ -4*T A j*D A j*n [ZMOD (T A j)^3] := by
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨ht,hd⟩ := four_step A j
    rw [Nat.cast_succ,mul_add,mul_one,T_add,D_add]
    constructor
    · refine ((ih.1.mul ht).add (((ih.2.mul_left (delta A)).mul hd))).trans ?_
      apply Int.modEq_iff_dvd.mpr
      refine ⟨-64*T A j*(n:ℤ)^2-16*T A j*n, ?_⟩
      linear_combination 16*T A j^2*(n:ℤ)*(pell A j)
    · refine ((ih.1.mul hd).add (ih.2.mul ht)).trans ?_
      exact Int.modEq_iff_dvd.mpr
        ⟨-32*D A j*((n:ℤ)^2+n), by ring⟩

theorem four_signed (A j z : ℤ) :
    T A (4*j*z) ≡ 1-8*(T A j)^2*z^2 [ZMOD (T A j)^3] ∧
    D A (4*j*z) ≡ -4*T A j*D A j*z [ZMOD (T A j)^3] := by
  rcases Int.eq_nat_or_neg z with ⟨n,rfl | rfl⟩
  · exact four_nat A j n
  · rw [mul_neg,T_neg,D_neg,neg_sq,mul_neg,Int.neg_modEq_neg]
    exact four_nat A j n

theorem winding (A j C g z : ℤ) :
    D A (C*(g+4*j*z)) ≡ D A (C*g) +
      T A j * (-4*C*D A j*T A (C*g))*z +
      T A j^2 * (-8*C^2) * D A (C*g)*z^2 [ZMOD T A j^3] := by
  obtain ⟨ht,hd⟩ := four_signed A j (C*z)
  rw [show C*(g+4*j*z)=C*g+4*j*(C*z) by ring,D_add]
  refine ((hd.mul_left _).add (ht.mul_left _)).trans ?_
  apply Int.modEq_iff_dvd.mpr
  exact ⟨0, by ring⟩

theorem special_neg_one (v : ℤ) (hv : Odd v) : D (-1) v = v := by
  have hp (n : ℕ) : T (-1) n = (-1:ℤ)^n ∧
      D (-1) n = -(-1:ℤ)^n*n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ,T_add,D_add,T_one,D_one,ih.1,ih.2,pow_succ]
      unfold delta
      constructor <;> ring
  rcases Int.eq_nat_or_neg v with ⟨n,rfl | rfl⟩
  · have ho : Odd n := by exact_mod_cast hv
    rw [(hp n).2, ho.neg_one_pow]
    ring
  · have ho : Odd n := by
      have h' : Odd (n:ℤ) := by simpa using hv
      exact_mod_cast h'
    rw [D_neg,(hp n).2,ho.neg_one_pow]
    ring

theorem target_mod (A m v : ℤ) (hv : Odd v) :
    D A (2*m*v) ≡ T A m * (2*D A m) * v [ZMOD T A m^2] := by
  have ht : T A (2*m) ≡ -1 [ZMOD T A m^2] := by
    rw [T_double]
    exact Int.modEq_iff_dvd.mpr ⟨-2, by ring⟩
  rw [(composition A (2*m) v).2, D_double]
  have h := (base_congr ht v).2
  rw [special_neg_one v hv] at h
  rw [show 2*T A m*D A m = T A m*(2*D A m) by ring]
  exact h.mul_left _

theorem pure_reader {A j C g v c k L : ℤ}
    (hC : C*g = 2*k) (hv : Odd v)
    (hK : T A j = T A k*L) (hn : T A j ≠ 0)
    (ha : IsCoprime (T A k) (2*D A k))
    (hu : IsCoprime L (3*(2*D A k)^2*(-4*C*D A j*T A (C*g)))) :
    ∃ z₀ : ℤ, ∀ z : ℤ,
    T A j^3 ∣ D A (C*(g+4*j*z))^3-D A (C*g)^3-
      T A j*(D A (C*(g*v))-c*D A (C*g)) ↔
        T A k ∣ v-c ∧ z ≡ z₀ [ZMOD L^2] := by
  have hd : D A (C*g) = T A k*(2*D A k) := by rw [hC,D_double]; ring
  have hy : D A (C*(g*v)) ≡ T A k*(2*D A k)*v [ZMOD T A k^2] := by
    rw [← mul_assoc, hC]
    exact target_mod A k v hv
  simp only [hd]
  apply Lifting.cubic_reader (c₂ := -8*C^2) _ hK hn ha hu hy
  intro z
  simpa only [hd] using winding A j C g z

end Hqq17.Lucas

end

-- Rational.Integer.Ordinary
section

/-!
Ordinary ordinate supports. Compare Sun--Xie, Hexagon 2612.00568v1,
Lemmas 6.3 and 6.4. The quotient period is signed. The same test handles
both the direct affine reads and the reciprocal affine reads.
-/

namespace Hqq17.Lucas

theorem T_D_coprime (A n : ℤ) : IsCoprime (T A n) (D A n) :=
  ⟨T A n,-delta A*D A n,by linear_combination pell A n⟩

theorem T_delta_coprime (A n : ℤ) : IsCoprime (T A n) (delta A) :=
  ⟨T A n,-D A n^2,by linear_combination pell A n⟩

theorem T_odd_mul (A j : ℤ) {e : ℤ} (he : Odd e) : T A j ∣ T A (j*e) := by
  have hz : T 0 e = 0 := by
    obtain ⟨u,rfl⟩ := he
    have h : D 0 2 = 0 := by
      have h₂ := D_double 0 1
      simpa using h₂
    rw [T_add,T_one,D_one,(composition 0 2 u).2,h]
    ring
  rw [(composition A j e).1]
  have hb := (base_congr (dvd_refl (T A j)).modEq_zero_int e).1
  rwa [hz,Int.modEq_zero_iff_dvd] at hb

theorem D_odd_T (A j : ℤ) {e : ℤ} (he : Odd e) : IsCoprime (D A e) (T A j) := by
  have hd : D A e ∣ D A (j*e) := by
    rw [mul_comm,(composition A e j).2]
    exact dvd_mul_right _ _
  exact ((T_D_coprime A (j*e)).symm.of_isCoprime_of_dvd_left hd).of_isCoprime_of_dvd_right
    (T_odd_mul A j he)

theorem D_odd_two (A : ℤ) {e : ℤ} (he : Odd e) : IsCoprime (D A e) 2 := by
  obtain ⟨u,rfl⟩ := he
  rw [D_add,D_double,T_double,T_one,D_one]
  exact ⟨1,1-T A u^2-T A u*D A u*A,by ring⟩

theorem special_one (n : ℤ) : T 1 n = 1 ∧ D 1 n = n := by
  have h (k : ℕ) : T 1 k = 1 ∧ D 1 k = k := by
    induction k with
    | zero => simp
    | succ k ih => simp [Nat.cast_succ,T_add,D_add,ih.1,ih.2,delta,add_comm]
  rcases Int.eq_nat_or_neg n with ⟨k,rfl | rfl⟩
  · exact h k
  · rw [T_neg,D_neg,(h k).1,(h k).2]
    simp

theorem D_odd_delta (A : ℤ) {e : ℤ} (he : Odd e) (hc : IsCoprime e (delta A)) :
    IsCoprime (D A e) (delta A) := by
  obtain ⟨u,rfl⟩ := he
  have hb : T A 2 ≡ 1 [ZMOD delta A] := by
    have h₂ : T A 2 = 2*A^2-1 := by simpa using T_double A 1
    rw [h₂]
    exact Int.modEq_iff_dvd.mpr ⟨-2,by unfold delta; ring⟩
  obtain ⟨ht,hd⟩ := base_congr hb u
  rw [(special_one u).1] at ht
  rw [(special_one u).2] at hd
  have h₂ : D A 2 = 2*A := by simpa using D_double A 1
  obtain ⟨r,hr⟩ := ht.dvd
  obtain ⟨s,hs⟩ := hd.dvd
  obtain ⟨x,y,hxy⟩ := hc
  rw [D_add,T_one,D_one,(composition A 2 u).1,(composition A 2 u).2,h₂]
  refine ⟨x,y+x*(r+2*A^2*s-2*u),?_⟩
  unfold delta at *
  linear_combination hxy - x*hr - 2*A^2*x*hs

theorem ordinary_expansion (A τ e z : ℤ) :
    T A (2*(e+2*τ*z)) ≡ T A (2*e) +
      D A τ*(4*delta A*T A τ*D A (2*e)*z) [ZMOD D A τ^2] := by
  have hb : T A (2*τ) ≡ 1 [ZMOD D A τ^2] := by
    rw [T_double]
    exact Int.modEq_iff_dvd.mpr ⟨-2*delta A,by linear_combination -2*pell A τ⟩
  obtain ⟨ht,hd⟩ := base_congr hb (2*z)
  rw [(special_one _).1] at ht
  rw [(special_one _).2] at hd
  rw [show 2*(e+2*τ*z) = 2*e+(2*τ)*(2*z) by ring,T_add,
    (composition A (2*τ) (2*z)).1,(composition A (2*τ) (2*z)).2,D_double A τ]
  refine ((ht.mul_left _).add ((hd.mul_left _).mul_left _)).trans ?_
  exact Int.modEq_iff_dvd.mpr ⟨0,by ring⟩

/-- A square modulus with a known common divisor in the linear term. -/
theorem linear_reader {H d L U y : ℤ} {X : ℤ → ℤ} {Z : ℤ}
    (hh : H = d*L) (hn : H ≠ 0) (hu : IsCoprime L U)
    (hx : ∀ z, X z ≡ Z + H*(d*U*z) [ZMOD H^2]) :
    ∃ z₀ : ℤ, ∀ z : ℤ, H^2 ∣ X z-Z-H*y ↔ d ∣ y ∧ z ≡ z₀ [ZMOD L] := by
  have hd := left_ne_zero_of_mul (hh ▸ hn : d*L ≠ 0)
  have h (z : ℤ) : H^2 ∣ X z-Z-H*y ↔ d*L ∣ d*U*z-y := by
    rw [(((hx z).sub_right Z).sub_right (H*y)).dvd_iff,
      show Z+H*(d*U*z)-Z-H*y = H*(d*U*z-y) by ring,
      sq,mul_dvd_mul_iff_left hn,hh]
  by_cases hy : d ∣ y
  · obtain ⟨b,rfl⟩ := hy
    obtain ⟨z₀,hz₀⟩ := Lifting.linear_class hu b
    refine ⟨z₀,fun z => ?_⟩
    rw [h,mul_assoc,← mul_sub,mul_dvd_mul_iff_left hd,
      and_iff_right (dvd_mul_right d b),hz₀]
  · refine ⟨0,fun z => ?_⟩
    rw [h]
    constructor
    · intro h'
      exact (hy ((dvd_sub_right (dvd_mul_of_dvd_left (dvd_mul_right d U) z)).mp
        (dvd_of_mul_right_dvd h'))).elim
    · exact fun ht => (hy ht.1).elim

theorem ordinary_reader {A : ℕ} (hA : 1 < A) {τ e L : ℤ} (hτ : Odd τ) (he : Odd e)
    (hc : IsCoprime τ (delta A)) (hL : D A τ = D A e * L)
    (hn : D A τ ≠ 0) (u v : ℤ) :
    ∃ z₀ : ℤ, ∀ z : ℤ,
      D A τ^2 ∣ T A (2*(e+2*τ*z))-T A (2*e)-D A τ*(D A (u+v)-D A (u-v)) ↔
      e ∣ v ∧ z ≡ z₀ [ZMOD L] := by
  let U := 4*delta A*T A τ*(2*T A e)
  have hl : L ∣ D A τ := hL ▸ dvd_mul_left _ _
  have ht := D_odd_two A hτ
  have h₄ : IsCoprime (D A τ) 4 := by
    rw [show (4:ℤ) = 2*2 by decide]
    exact ht.mul_right ht
  have hu : IsCoprime L U :=
    (((h₄.mul_right (D_odd_delta A hτ hc)).mul_right (T_D_coprime A τ).symm).mul_right
      (ht.mul_right (D_odd_T A e hτ))).of_isCoprime_of_dvd_left hl
  have hx (z : ℤ) : T A (2*(e+2*τ*z)) ≡ T A (2*e)+D A τ*(D A e*U*z)
      [ZMOD D A τ^2] := by
    refine (ordinary_expansion A τ e z).trans ?_
    rw [D_double]
    exact Int.modEq_iff_dvd.mpr ⟨0,by unfold U; ring⟩
  obtain ⟨z₀,hz⟩ := linear_reader (y := D A (u+v)-D A (u-v)) hL hn hu hx
  refine ⟨z₀,fun z => ?_⟩
  rw [hz,D_difference,((D_odd_two A he).mul_right (D_odd_T A u he)).dvd_mul_left_iff,
      D_dvd hA]

end Hqq17.Lucas

end

-- Rational.Integer.Ranks
section

/-!
Orders at half-trace moduli for arbitrary signed indices. The gcd step
below uses linear combinations of indices and the addition identity, so
that no information about prime divisors or primitive divisors is needed.
-/

namespace Hqq17.Lucas

theorem D_multiple (A m n : ℤ) : D A m ∣ D A (m*n) :=
  ⟨_,(composition A m n).2⟩

theorem D_gcd {A p u v : ℤ} (hu : p ∣ D A u) (hv : p ∣ D A v) :
    p ∣ D A (Int.gcd u v) := by
  rw [Int.gcd_eq_gcd_ab,D_add]
  exact dvd_add (dvd_mul_of_dvd_right (hv.trans (D_multiple _ _ _)) _)
    (dvd_mul_of_dvd_left (hu.trans (D_multiple _ _ _)) _)

theorem D_coprime {u v : ℤ} (A : ℤ) (hc : IsCoprime u v) :
    IsCoprime (D A u) (D A v) := by
  have h := D_gcd (Int.gcd_dvd_left (D A u) (D A v)) (Int.gcd_dvd_right _ _)
  rw [Int.isCoprime_iff_gcd_eq_one.mp hc,Nat.cast_one,D_one] at h
  exact Int.isCoprime_iff_gcd_eq_one.mpr (Nat.dvd_one.mp (by exact_mod_cast h))

theorem T_pos {A : ℕ} (hA : 1 < A) (u : ℤ) : 0 < T A u := by
  have ht : T A u = T A u.natAbs := by
    rw [Int.natCast_natAbs]
    rcases le_total 0 u with hu | hu
    · rw [abs_of_nonneg hu]
    · rw [abs_of_nonpos hu,T_neg]
  rw [ht,(nat_pair hA _).1]
  exact_mod_cast Pell.x_pos hA _

theorem D_ne_zero {A : ℕ} (hA : 1 < A) {u : ℤ} (hu : u ≠ 0) : D A u ≠ 0 := by
  intro h
  have hd : D A 0 ∣ D A u := by rw [h]; exact dvd_zero _
  exact hu (zero_dvd_iff.mp ((D_dvd hA _ _).mp hd))

theorem D_lt_T {A : ℕ} (hA : 1 < A) (u : ℤ) : D A u < T A u := by
  have ha : 2 ≤ (A:ℤ) := by omega
  have hδ : 1 ≤ delta A := by unfold delta; nlinarith
  have hsq : D A u^2 < T A u^2 := by
    nlinarith [pell A u, mul_le_mul_of_nonneg_right hδ (sq_nonneg (D A u))]
  nlinarith [T_pos hA u]

theorem D_mod_T {A : ℕ} (hA : 1 < A) {u v : ℤ} (hu : u ≠ 0) :
    T A u ∣ D A v ↔ 2*u ∣ v := by
  have ht : T A u ∣ D A (2*u) := by
    rw [D_double]
    exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  constructor
  · intro hv
    let d := Int.gcd (2*u) v
    have hd : T A u ∣ D A d := D_gcd ht hv
    have hd₀ : 0 < d := Int.gcd_pos_of_ne_zero_left v (by omega : 2*u ≠ 0)
    have hleft : (d:ℤ) ∣ 2*u := Int.gcd_dvd_left _ _
    have hb : u.natAbs < d := by
      by_contra! h
      have hm : D A d ≤ D A u.natAbs := by
        rw [(nat_pair hA _).2,(nat_pair hA _).2]
        exact_mod_cast (Pell.strictMono_y hA).monotone h
      have ht' : T A u.natAbs = T A u := by
        rw [Int.natCast_natAbs]
        rcases le_total 0 u with ha | ha
        · rw [abs_of_nonneg ha]
        · rw [abs_of_nonpos ha,T_neg]
      have hpos : 0 < D A d := by
        rw [(nat_pair hA _).2]
        exact_mod_cast lt_of_lt_of_le hd₀ (Pell.yn_ge_n hA d)
      have hl := Int.le_of_dvd hpos hd
      rw [← ht'] at hl
      exact (hm.trans_lt (D_lt_T hA _)).not_ge hl
    obtain ⟨k,hk⟩ := hleft
    have hk₀ : k = 1 ∨ k = -1 := by
      have hu' : -(d:ℤ) < u ∧ u < d := by omega
      rcases lt_trichotomy k 0 with h | h | h
      · right
        by_contra hh
        nlinarith [show k ≤ -2 by omega]
      · rw [h,mul_zero] at hk
        omega
      · left
        by_contra hh
        nlinarith [show 2 ≤ k by omega]
    have hr : (d:ℤ) ∣ v := Int.gcd_dvd_right _ _
    rw [hk]
    rcases hk₀ with h | h <;> simpa [h] using hr
  · exact fun h => ht.trans ((D_dvd hA _ _).mpr h)

theorem T_at_2u (A u : ℤ) : T A (2*u) ≡ -1 [ZMOD T A u] := by
  rw [T_double]
  exact Int.modEq_iff_dvd.mpr ⟨-2*T A u,by ring⟩

/-- No common prime factor between distinct dyadic depths. -/
theorem distinct_depth (A u v : ℤ) (hu : Odd u) {f j : ℕ}
    (hj : f < j) :
    IsCoprime (T A (2^f*u)) (T A (2^j*v)) := by
  obtain ⟨i,hi⟩ := Nat.exists_eq_add_of_le hj
  have he : 2^j*v = 2 * (2^f*(2^i*v)) := by
    rw [hi,pow_add,pow_succ]
    ring
  have h (l : ℤ) : T A l ∣ D A (2*l) := by
    rw [D_double]
    exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  have hm : T A (2^f*u) ∣ D A (2^j*v*u) := by
    rw [he,show 2*(2^f*(2^i*v))*u = 2*(2^f*u)*(2^i*v) by ring]
    exact (h _).trans (D_multiple _ _ _)
  exact ((T_D_coprime A (2^j*v*u)).symm.of_isCoprime_of_dvd_left hm).of_isCoprime_of_dvd_right
    (T_odd_mul A (2^j*v) hu)

end Hqq17.Lucas

end

-- Rational.Integer.Sieve
section

/-!
An elementary alternative to the finite-field order calculation in
Sun--Xie 2612.00568v1, §5 for affine forms. The two parents are already
coprime at every candidate considered. Therefore a collision at t,u
implies p divides D(d (u-t)/p) by a Bezout combination of indices.
The cost of primes with a short period in the block [K^4,16K^4) is
bounded by a product of K ordinary Pell ordinates. No information about
the factorization of p±1 is needed.
-/

namespace Hqq17.Sieve

open Finset Lucas

theorem cancel_index {A p r z : ℤ} (hc : IsCoprime p r)
    (hr : p ∣ D A r) (hz : p ∣ D A (p*z)) : p ∣ D A z := by
  obtain ⟨a,b,h⟩ := hc
  have he : z = p*z*a+r*(b*z) := by linear_combination -z*h
  have hd : p ∣ D A (p*z*a+r*(b*z)) := by
    rw [D_add]
    exact dvd_add (dvd_mul_of_dvd_right (hr.trans (D_multiple _ _ _)) _)
      (dvd_mul_of_dvd_left (hz.trans (D_multiple _ _ _)) _)
  rwa [← he] at hd

def Hit (A a b d e : ℤ) (p t : ℕ) : Prop :=
  IsCoprime (p:ℤ) a ∧ (p:ℤ) ∣ a*t+b ∧
  IsCoprime (p:ℤ) (d*t+e) ∧ (p:ℤ) ∣ D A (d*t+e)

theorem collision {A a b d e : ℤ} {p x y : ℕ} (h : x < y)
    (hx : Hit A a b d e p x) (hy : Hit A a b d e p y) :
    ∃ k : ℕ, 0 < k ∧ y=x+p*k ∧ (p:ℤ) ∣ D A (d*k) := by
  obtain ⟨ha,hu,hc,hr⟩ := hx
  obtain ⟨_,hv,_,hs⟩ := hy
  have hp : (p:ℤ) ∣ (y:ℤ)-x := ha.dvd_of_dvd_mul_left (by
    rw [show a*((y:ℤ)-x)=(a*y+b)-(a*x+b) by ring]
    exact dvd_sub hv hu)
  rw [← Nat.cast_sub h.le,Int.natCast_dvd_natCast] at hp
  obtain ⟨k,hk⟩ := hp
  have he : y = x+p*k := by omega
  have hk₀ : 0 < k := Nat.pos_of_ne_zero (by intro h₀; rw [h₀,mul_zero] at hk;omega)
  refine ⟨k,hk₀,he,cancel_index hc hr ?_⟩
  have he' : (y:ℤ) = x+(p:ℤ)*k := by exact_mod_cast he
  rw [show (p:ℤ)*(d*k)=(d*y+e)+ -(d*x+e) by rw [he']; ring,D_add,D_neg]
  exact dvd_add (dvd_mul_of_dvd_right (dvd_neg.mpr hr) _) (dvd_mul_of_dvd_left hs _)

theorem growth {A : ℕ} (ha : 1 < A) (n : ℕ) :
    T A n ≤ (A+(A:ℤ)^2)^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hc : (A:ℤ) ≤ A+(A:ℤ)^2 := le_add_of_nonneg_right (sq_nonneg _)
    have hp : 0 ≤ (A:ℤ)+(A:ℤ)^2 := (Int.natCast_nonneg _).trans hc
    have hn : 0 ≤ D A n := by rw [(nat_pair ha n).2];exact Int.natCast_nonneg _
    rw [Nat.cast_succ,T_add,D_one,T_one,mul_one,pow_succ]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right ih hp)
    unfold delta
    linarith [mul_le_mul_of_nonneg_left (D_lt_T ha n).le (sq_nonneg (A:ℤ))]

theorem ordinate_size {A : ℕ} (ha : 1 < A) (u : ℤ) :
    (D A u).natAbs ≤ 2^((A+A^2)*u.natAbs) := by
  have hd : (D A u).natAbs = (D A u.natAbs).natAbs := by
    rw [Int.natCast_natAbs]
    rcases le_total 0 u with hu | hu
    · rw [abs_of_nonneg hu]
    · rw [abs_of_nonpos hu,D_neg,Int.natAbs_neg]
  have hh := (D_lt_T ha u.natAbs).le.trans (growth ha u.natAbs)
  have hn : 0 ≤ D A u.natAbs := by rw [(nat_pair ha _).2];exact Int.natCast_nonneg _
  have h₁ : (D A u.natAbs).natAbs ≤ (A+A^2)^u.natAbs := by
    have hh' : ((D A u.natAbs).natAbs:ℤ) ≤ ((A:ℤ)+A^2)^u.natAbs := by
      rw [Int.natCast_natAbs,abs_of_nonneg hn]
      exact hh
    exact_mod_cast hh'
  rw [hd,pow_mul]
  exact h₁.trans (Nat.pow_le_pow_left (Nat.lt_pow_self (by decide : 1 < 2)).le _)

theorem few_factors {m l : ℕ} (hm : m ≤ 2^l) : m.primeFactors.card ≤ l := by
  by_cases h : m = 0
  · simp [h]
  have hp : (2:ℕ)^m.primeFactors.card ≤ m :=
    calc
      _ = ∏ _p ∈ m.primeFactors, (2:ℕ) := by simp
      _ ≤ ∏ p ∈ m.primeFactors, p :=
        prod_le_prod₀ (fun _ _ => by decide) (fun _ h' => (Nat.prime_of_mem_primeFactors h').two_le)
      _ ≤ m := Nat.le_of_dvd (Nat.pos_of_ne_zero h) (Nat.prod_primeFactors_dvd m)
  by_contra! hh
  exact (pow_lt_pow_right₀ (by decide : 1 < (2:ℕ)) hh).not_ge (hp.trans hm)

def exceptional (A d : ℤ) (K : ℕ) : Finset ℕ :=
  (range K).biUnion fun k => (D A (d*((k:ℤ)+1))).natAbs.primeFactors

theorem exceptional_count {A : ℕ} (ha : 1 < A) (d : ℤ) (K : ℕ) :
    (exceptional A d K).card ≤ (A+A^2)*d.natAbs*K^2 := by
  unfold exceptional
  apply card_biUnion_le.trans
  calc
    _ ≤ ∑ _k ∈ range K, (A+A^2)*d.natAbs*K := by
      apply sum_le_sum
      intro i hi
      apply (few_factors (ordinate_size ha _)).trans
      rw [Int.natAbs_mul,show ((i:ℤ)+1).natAbs=i+1 by omega,← mul_assoc]
      exact Nat.mul_le_mul_left _ (mem_range.mp hi)
    _ = _ := by rw [sum_const,card_range,smul_eq_mul];ring

theorem short_period {A : ℕ} (ha : 1 < A) {p K k : ℕ} (hp : p.Prime)
    {d : ℤ} (hd : d ≠ 0) (hk : 0 < k) (hk' : k ≤ K)
    (hv : (p:ℤ) ∣ D A (d*k)) : p ∈ exceptional A d K := by
  have hn := D_ne_zero ha (mul_ne_zero hd (by exact_mod_cast hk.ne' : (k:ℤ) ≠ 0))
  refine mem_biUnion.mpr ⟨k-1,mem_range.mpr (by omega),?_⟩
  rw [show (↑(k-1:ℕ):ℤ)+1 = k by omega]
  apply hp.mem_primeFactors _ (by omega)
  obtain ⟨u,hu⟩ := hv
  exact ⟨u.natAbs,by rw [hu,Int.natAbs_mul,Int.natAbs_natCast]⟩

theorem separated_card {S : Finset ℕ} {N L : ℕ} (hl : 0 < L)
    (hn : ∀ x ∈ S, x ≤ N) (hs : ∀ x ∈ S, ∀ y ∈ S, x < y → x+L ≤ y) :
    (S.card-1)*L ≤ N := by
  have h : Set.InjOn (fun x : ℕ => x / L) (S : Set ℕ) := by
    intro x hx y hy he
    change x/L=y/L at he
    have h' (a b : ℕ) (hab : a+L ≤ b) (heq : a/L=b/L) : False := by
      have hh : (a+L)/L ≤ b/L := Nat.div_le_div_right hab
      rw [Nat.add_div_right _ hl,heq] at hh
      omega
    rcases lt_trichotomy x y with h | h | h
    · exact (h' _ _ (hs _ hx _ hy h) he).elim
    · exact h
    · exact (h' _ _ (hs _ hy _ hx h) he.symm).elim
  have ht : S.image (fun x => x/L) ⊆ range (N/L+1) := by
    intro v hv
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hv
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (hn x hx)))
  have hh := card_le_card ht
  rw [card_image_iff.mpr h,card_range] at hh
  exact (Nat.mul_le_mul_right L (Nat.sub_le_iff_le_add.mpr hh)).trans (Nat.div_mul_le_self N L)

theorem band_spacing {A : ℕ} (ha : 1 < A) {a b d e : ℤ} (hd : d ≠ 0)
    {K p N : ℕ} (hk : 0 < K) (hp : p.Prime) (hl : K^4 ≤ p)
    {S : Finset ℕ} (hn : ∀ x ∈ S, x ≤ N) (hs : ∀ x ∈ S, Hit A a b d e p x) :
    (S.card-1)*K^4 ≤ N ∧
    (p ∉ exceptional A d K → (S.card-1)*K^5 ≤ N) := by
  constructor
  · apply separated_card (by positivity) hn
    intro x hx y hy h
    obtain ⟨k,hk',he,_⟩ := collision h (hs x hx) (hs y hy)
    rw [he]
    exact Nat.add_le_add_left (hl.trans (Nat.le_mul_of_pos_right _ hk')) _
  · intro hne
    apply separated_card (by positivity) hn
    intro x hx y hy h
    obtain ⟨k,hk',he,hv⟩ := collision h (hs x hx) (hs y hy)
    have ht : K < k := lt_of_not_ge fun h' => hne (short_period ha hp hd hk' h' hv)
    rw [he,pow_succ]
    exact Nat.add_le_add_left (Nat.mul_le_mul hl ht.le) _

def budget (A : ℕ) (d : ℤ) := (A+A^2)*d.natAbs+16

/-- Subtracting one point per prime isolates the part that can be
summed geometrically. The remaining point costs only π(C N) in total. -/
theorem band {A : ℕ} (ha : 1 < A) {a b d e : ℤ} (hd : d ≠ 0)
    {K N : ℕ} (hk : 0 < K) (P : Finset ℕ)
    (hp : ∀ p ∈ P, Nat.Prime p) (hl : ∀ p ∈ P, K^4 ≤ p) (hu : ∀ p ∈ P, p < (2*K)^4)
    (S : ℕ → Finset ℕ) (hn : ∀ p ∈ P, ∀ x ∈ S p, x ≤ N)
    (hs : ∀ p ∈ P, ∀ x ∈ S p, Hit A a b d e p x) :
    (∑ p ∈ P, ((S p).card-1))*K ≤ budget A d*N := by
  let E := exceptional A d K
  let C := (A+A^2)*d.natAbs
  have hP : P.card ≤ 16*K^4 := by
    have hh : P ⊆ range ((2*K)^4) := fun p h => mem_range.mpr (hu p h)
    simpa only [card_range,mul_pow,show (2:ℕ)^4=16 by decide] using card_le_card hh
  have hE : (P.filter (fun p => p ∈ E)).card ≤ C*K^2 :=
    (card_le_card (show P.filter (fun p => p ∈ E) ⊆ E from
      fun _ h => (mem_filter.mp h).2)).trans (exceptional_count ha d K)
  have h₁ (p : ℕ) (h : p ∈ P) :
      ((S p).card-1)*K^5 ≤ N + if p ∈ E then K*N else 0 := by
    obtain ⟨h₂,h₃⟩ := band_spacing ha hd hk (hp p h) (hl p h) (hn p h) (hs p h)
    split
    · rw [pow_succ,← mul_assoc]
      exact (Nat.mul_le_mul_right K h₂).trans (by rw [mul_comm N K];omega)
    · rw [add_zero]
      exact h₃ (by assumption)
  have hh := sum_le_sum h₁
  rw [← sum_mul,sum_add_distrib,← sum_filter,sum_const,sum_const,smul_eq_mul,smul_eq_mul] at hh
  have h₄ : K^3 ≤ K^4 := Nat.pow_le_pow_right hk (by decide)
  apply le_of_mul_le_mul_right _ (by positivity : 0 < K^4)
  calc
    _ = (∑ p ∈ P, ((S p).card-1))*K^5 := by ring
    _ ≤ _ := hh
    _ ≤ 16*K^4*N + C*K^2*(K*N) :=
      Nat.add_le_add (Nat.mul_le_mul_right N hP) (Nat.mul_le_mul_right _ hE)
    _ = 16*K^4*N + C*K^3*N := by ring
    _ ≤ 16*K^4*N + C*K^4*N :=
      Nat.add_le_add_left (Nat.mul_le_mul_right N (Nat.mul_le_mul_left C h₄)) _
    _ = _ := by unfold budget C;ring

theorem tail {A : ℕ} (ha : 1 < A) {a b d e : ℤ} (hd : d ≠ 0)
    {N : ℕ} (S : ℕ → Finset ℕ) (P : Finset ℕ) {K : ℕ} (hk : 0 < K)
    (hp : ∀ p ∈ P, Nat.Prime p) (hl : ∀ p ∈ P, K^4 ≤ p)
    (hn : ∀ p ∈ P, ∀ x ∈ S p, x ≤ N)
    (hs : ∀ p ∈ P, ∀ x ∈ S p, Hit A a b d e p x) :
    (∑ p ∈ P, ((S p).card-1))*K ≤ 2*(budget A d*N) := by
  have hh : ∃ l : ℕ, ∀ p ∈ P, p < (2^l*K)^4 := by
    refine ⟨P.sup id,fun p h => ?_⟩
    have hb : p ≤ P.sup id := le_sup (f := id) h
    have ht : P.sup id < 2^(P.sup id) := Nat.lt_pow_self (by decide)
    exact (hb.trans_lt ht).trans_le ((Nat.le_mul_of_pos_right _ hk).trans
      (Nat.le_self_pow (by decide : 4 ≠ 0) _))
  obtain ⟨l,hu⟩ := hh
  induction l generalizing P K with
  | zero =>
    have he : P = ∅ := by
      apply eq_empty_of_forall_notMem
      intro p h
      have ht := hu p h
      rw [pow_zero,one_mul] at ht
      exact ht.not_ge (hl p h)
    simp [he]
  | succ l ih =>
    let small := fun p => p < (2*K)^4
    let P₁ := P.filter small
    let P₂ := P.filter (fun p => ¬small p)
    have h₁ : P₁ ⊆ P := filter_subset _ _
    have h₂ : P₂ ⊆ P := filter_subset _ _
    have hs₁ := band ha hd hk P₁ (fun p h => hp p (h₁ h)) (fun p h => hl p (h₁ h))
      (fun _ h => (mem_filter.mp h).2) S (fun p h => hn p (h₁ h)) (fun p h => hs p (h₁ h))
    have hs₂ := ih P₂ (K := 2*K) (by positivity) (fun p h => hp p (h₂ h))
      (fun _ h => le_of_not_gt (mem_filter.mp h).2) (fun p h => hn p (h₂ h))
      (fun p h => hs p (h₂ h)) (fun p h => by
        have ht := hu p (h₂ h)
        rwa [pow_succ (2:ℕ) l, mul_assoc] at ht)
    rw [← sum_filter_add_sum_filter_not P small]
    change ((∑ p ∈ P₁, ((S p).card-1)) + ∑ p ∈ P₂, ((S p).card-1))*K ≤ _
    linarith

open Filter

/-- A weak prime counting estimate suffices both for the single
point per prime and for the local density product. -/
theorem prime_sparse (c : ℕ) : ∀ᶠ n : ℕ in atTop, c*n.primeCounting ≤ n := by
  have ht : Tendsto (fun n : ℕ => Real.log (n:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_gt_atTop 1, ht.eventually
    (eventually_ge_atTop ((c:ℝ)*(Real.log 4+1))),
    tendsto_natCast_atTop_atTop.eventually
      (Chebyshev.eventually_primeCounting_le (zero_lt_one : (0:ℝ) < 1))] with n hn hc hp
  rw [Nat.floor_natCast] at hp
  have hl := Real.log_pos (by exact_mod_cast hn : (1:ℝ)< n)
  have h₁ := (le_div_iff₀ hl).mp hp
  have h₂ := mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg c)
  have h₃ := mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg n)
  have h₄ : (c:ℝ)*n.primeCounting ≤ n := by
    apply le_of_mul_le_mul_right _ hl
    linarith
  exact_mod_cast h₄

def primesTo (K : ℕ) := (range (K^4)).filter Nat.Prime

theorem primesTo_card (K : ℕ) : (primesTo K).card ≤ (K^4).primeCounting := by
  rw [Nat.primeCounting,Nat.primeCounting',Nat.count_eq_card_filter_range]
  exact card_le_card (filter_subset_filter _ (range_mono (Nat.le_succ _)))

noncomputable def density (R : ℕ → Finset ℕ) (P : Finset ℕ) : ℝ :=
  ∏ p ∈ P, (((R p).card:ℝ)/p)

structure Local (R : ℕ → Finset ℕ) (b : ℕ) : Prop where
  bound : ∀ p, Nat.Prime p → R p ⊆ range p
  pos : ∀ p, Nat.Prime p → (R p).Nonempty
  loss : ∀ p, Nat.Prime p → p ≤ (R p).card+b

theorem density_pos {R : ℕ → Finset ℕ} {b : ℕ} (h : Local R b)
    {P : Finset ℕ} (hp : ∀ p ∈ P, Nat.Prime p) : 0 < density R P := by
  apply prod_pos
  intro p h'
  exact div_pos (by exact_mod_cast card_pos.mpr (h.pos p (hp _ h')))
    (by exact_mod_cast (hp _ h').pos)

theorem product_deficit (P : Finset ℕ) (f : ℕ → ℝ) (h : ∀ p ∈ P, f p ∈ Set.Icc 0 1) :
    1-(∑ p ∈ P, (1-f p)) ≤ ∏ p ∈ P, f p := by
  induction P using Finset.induction_on with
  | empty => simp
  | @insert i P hi ih =>
    have hp : ∀ p ∈ P, f p ∈ Set.Icc 0 1 := fun _ h' => h _ (mem_insert_of_mem h')
    obtain ⟨h₁,h₂⟩ := h i (mem_insert_self _ _)
    have hh := mul_le_mul_of_nonneg_left (ih hp) h₁
    have hs : 0 ≤ ∑ p ∈ P, (1-f p) :=
      sum_nonneg fun p h' => sub_nonneg.mpr (hp p h').2
    rw [sum_insert hi,prod_insert hi]
    nlinarith

theorem density_step {R : ℕ → Finset ℕ} {b : ℕ} (h : Local R b) {K : ℕ} (hk : 0 < K)
    (hc : 64*b*((2*K)^4).primeCounting ≤ (2*K)^4) :
    3*density R (primesTo K) ≤ 4*density R (primesTo (2*K)) := by
  let P := primesTo (2*K) \ primesTo K
  have hsub : primesTo K ⊆ primesTo (2*K) :=
    filter_subset_filter _ (range_mono (Nat.pow_le_pow_left (by omega) _))
  have hp (p : ℕ) (h' : p ∈ P) : Nat.Prime p := (mem_filter.mp (mem_sdiff.mp h').1).2
  have hl (p : ℕ) (h' : p ∈ P) : K^4 ≤ p :=
    le_of_not_gt fun ht => (mem_sdiff.mp h').2 (mem_filter.mpr ⟨mem_range.mpr ht,hp p h'⟩)
  have ha (p : ℕ) (h' : p ∈ P) : (1-((R p).card:ℝ)/p)*K^4 ≤ b := by
    have h₁ : (K:ℝ)^4 ≤ p := by exact_mod_cast hl p h'
    have h₂ : (0:ℝ) < p := by exact_mod_cast (hp _ h').pos
    have h₃ : ((R p).card:ℝ) ≤ p := by
      exact_mod_cast (card_le_card (h.bound p (hp p h'))).trans_eq (card_range p)
    have h₄ : (p:ℝ) ≤ (R p).card+b := by exact_mod_cast h.loss p (hp _ h')
    have h₅ := (div_le_one h₂).mpr h₃
    exact (mul_le_mul_of_nonneg_left h₁ (sub_nonneg.mpr h₅)).trans
      (by rw [sub_mul,one_mul,div_mul_cancel₀ _ h₂.ne'];linarith)
  have hcard : P.card ≤ ((2*K)^4).primeCounting :=
    (card_le_card sdiff_subset).trans (primesTo_card _)
  have hm : 4*P.card*b ≤ K^4 := by
    have hc' := hc.trans_eq (show (2*K)^4 = 16*K^4 by ring)
    linarith [Nat.mul_le_mul_left b hcard]
  have ht := sum_le_sum ha
  rw [← sum_mul,sum_const,nsmul_eq_mul] at ht
  have hsum : (∑ p ∈ P, (1-((R p).card:ℝ)/p)) ≤ 1/4 := by
    have hh : (4:ℝ)*P.card*b ≤ (K:ℝ)^4 := by exact_mod_cast hm
    apply le_of_mul_le_mul_right _ (by positivity : 0 < (K:ℝ)^4)
    linarith
  have hu := product_deficit P (fun p => ((R p).card:ℝ)/p) (by
    intro p h'
    refine ⟨by positivity,(div_le_one (by exact_mod_cast (hp p h').pos : (0:ℝ)<p)).mpr ?_⟩
    exact_mod_cast (card_le_card (h.bound p (hp p h'))).trans_eq (card_range p))
  have hv : 3 ≤ 4*density R P := by unfold density;linarith
  have he : density R (primesTo (2*K)) = density R P * density R (primesTo K) :=
    (prod_sdiff hsub).symm
  rw [he,← mul_assoc]
  exact mul_le_mul_of_nonneg_right hv
    (density_pos h (fun _ h' => (mem_filter.mp h').2)).le

theorem density_large {R : ℕ → Finset ℕ} {b : ℕ} (h : Local R b) (c : ℝ) :
    ∃ K : ℕ, 0 < K ∧ c < density R (primesTo K)*K := by
  obtain ⟨n,hn⟩ := eventually_atTop.1 (prime_sparse (64*b))
  let k := n+1
  let f (m : ℕ) := density R (primesTo m)*(m:ℝ)
  have hk : 0 < f k :=
    mul_pos (density_pos h fun _ hh => (mem_filter.mp hh).2) (by unfold k;positivity)
  have ht (i : ℕ) : (3/2:ℝ)^i*f k ≤ f (2^i*k) := by
    induction i with
    | zero => simp
    | succ i ih =>
      let m := 2^i*k
      have hm : n+1 ≤ m := Nat.le_mul_of_pos_left k (by positivity)
      have h₁ : n ≤ (2*m)^4 := (show n ≤ 2*m by omega).trans (Nat.le_self_pow (by decide) _)
      have h₂ := density_step h (show 0 < m by omega) (hn _ h₁)
      have h₃ : (3/2:ℝ)*f m ≤ f (2*m) := by
        unfold f
        rw [Nat.cast_mul 2 m,Nat.cast_ofNat]
        linarith [mul_le_mul_of_nonneg_right h₂ (Nat.cast_nonneg (α := ℝ) m)]
      rw [pow_succ',mul_assoc,pow_succ',mul_assoc]
      exact (mul_le_mul_of_nonneg_left ih (by norm_num : (0:ℝ) ≤ 3/2)).trans h₃
  obtain ⟨i,hi⟩ := pow_unbounded_of_one_lt (c/f k) (by norm_num : (1:ℝ) < 3/2)
  exact ⟨2^i*k,by unfold k;positivity, ((div_lt_iff₀ hk).mp hi).trans_le (ht i)⟩

/-- The local product is attained in every integral number of periods.
Use independent residue tuples and inject them into a full block. -/
theorem crt_count {R : ℕ → Finset ℕ} {b : ℕ} (h : Local R b)
    (P : Finset ℕ) (hp : ∀ p ∈ P, Nat.Prime p) (L : ℕ) :
    ∃ (N : ℕ) (T : Finset ℕ), L ≤ N ∧ density R P*N ≤ (T.card:ℝ) ∧
      ∀ t ∈ T, t < N ∧ ∀ p ∈ P, t % p ∈ R p := by
  classical
  let M := ∏ p ∈ P, p
  have hm : 0 < M := prod_pos fun p h' => (hp p h').pos
  let U := P.pi (β := fun _ => ℕ) R
  let a (v : ∀ p ∈ P, ℕ) (p : ℕ) := if h' : p ∈ P then v p h' else 0
  have hco : Set.Pairwise (P : Set ℕ) (fun i j => Nat.Coprime i j) :=
    fun i hi j hj hij => (Nat.coprime_primes (hp i hi) (hp j hj)).mpr hij
  have hnz : ∀ p ∈ P, p ≠ 0 := fun p h' => (hp p h').ne_zero
  let z (v : ∀ p ∈ P, ℕ) := (Nat.chineseRemainderOfFinset (a v) id P hnz hco).val
  have hz (v) : z v < M := Nat.chineseRemainderOfFinset_lt_prod (a v) id hnz hco
  have he (v) (hv : v ∈ U) (p) (h' : p ∈ P) : z v % p = v p h' := by
    have hg := (Nat.chineseRemainderOfFinset (a v) id P hnz hco).property p h'
    have ht := mem_range.mp (h.bound p (hp p h') (mem_pi.mp hv p h'))
    change z v % p = a v p % p at hg
    simpa only [a,dite_eq_left h',Nat.mod_eq_of_lt ht] using hg
  let f (u : (∀ p ∈ P, ℕ) × ℕ) := z u.1+u.2*M
  have hf (u : (∀ p ∈ P, ℕ) × ℕ) (hu : u.1 ∈ U) (p) (h' : p ∈ P) :
      f u % p = u.1 p h' := by
    have h₁ : p ∣ M := dvd_prod_of_mem (fun i => i) h'
    have h₂ := Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right h₁ u.2)
    have h₃ := h₂.add_left (z u.1)
    rw [add_zero] at h₃
    exact Eq.trans h₃ (he u.1 hu p h')
  let V := U ×ˢ range L
  have hi : Set.InjOn f (V : Set ((∀ p ∈ P, ℕ) × ℕ)) := by
    intro u hu v hv huv
    have h₁ : u.1 = v.1 := by
      funext p h'
      exact (hf _ (mem_product.mp hu).1 p h').symm.trans
        ((congrArg (fun l => l % p) huv).trans (hf _ (mem_product.mp hv).1 p h'))
    unfold f at huv
    rw [h₁] at huv
    exact Prod.ext h₁ (mul_right_cancel₀ hm.ne' (Nat.add_left_cancel huv))
  refine ⟨L*M,V.image f,Nat.le_mul_of_pos_right _ hm,?_,?_⟩
  · rw [card_image_iff.mpr hi,show V=U ×ˢ range L from rfl,
      card_product,card_range,show U=P.pi (β := fun _ => ℕ) R from rfl,card_pi]
    have hm' : (M:ℝ) ≠ 0 := by exact_mod_cast hm.ne'
    have hd : density R P = ((∏ p ∈ P, (R p).card : ℕ):ℝ)/M := by
      unfold density M
      rw [prod_div_distrib,Nat.cast_prod,Nat.cast_prod]
    rw [hd,Nat.cast_mul,Nat.cast_mul,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    exact le_of_eq (by ring)
  · intro t ht
    obtain ⟨u,hu,rfl⟩ := mem_image.mp ht
    obtain ⟨hv,hl⟩ := mem_product.mp hu
    refine ⟨?_,fun p h' => by rw [hf u hv p h'];exact mem_pi.mp hv _ h'⟩
    have h₁ := Nat.mul_le_mul_right M (show u.2+1 ≤ L from mem_range.mp hl)
    rw [Nat.succ_mul] at h₁
    unfold f
    have := hz u.1
    omega

/-- A single affine pair has a uniformly small exceptional tail. -/
theorem tail_set {A : ℕ} (ha : 1 < A) (a b d e : ℤ) (hd : d ≠ 0)
    {K : ℕ} (hk : 0 < K) :
    ∀ᶠ N : ℕ in atTop, ∃ U : Finset ℕ, U.card*K ≤ (2*budget A d+1)*N ∧
      ∀ t < N, a*t+b ≠ 0 → ∀ p : ℕ, p.Prime → K^4 ≤ p → Hit A a b d e p t → t ∈ U := by
  classical
  let B := a.natAbs+b.natAbs+1
  have hB : 0 < B := Nat.succ_pos _
  obtain ⟨N₀,hc⟩ := eventually_atTop.1 (prime_sparse (B*K))
  filter_upwards [eventually_ge_atTop (N₀+1)] with N hn
  let Q := (range (B*N+1)).filter Nat.Prime
  let P := Q.filter fun p => K^4 ≤ p
  let S := fun p => (range N).filter (Hit A a b d e p)
  have hp (p) (h : p ∈ P) : Nat.Prime p := (mem_filter.mp (mem_filter.mp h).1).2
  have hl (p) (h : p ∈ P) : K^4 ≤ p := (mem_filter.mp h).2
  have hs (p) (x) (h : x ∈ S p) : x < N ∧ Hit A a b d e p x := by
    exact ⟨mem_range.mp (mem_filter.mp h).1,(mem_filter.mp h).2⟩
  have ht := tail ha hd S P hk hp hl (fun p _ x h => (hs p x h).1.le)
    (fun p _ x h => (hs p x h).2)
  have hcard : P.card ≤ (B*N).primeCounting := by
    rw [Nat.primeCounting,Nat.primeCounting',Nat.count_eq_card_filter_range]
    exact card_le_card (filter_subset _ _)
  have hsmall : P.card*K ≤ N := by
    apply le_of_mul_le_mul_left _ hB
    have hh := hc (B*N) ((by omega : N₀ ≤ N).trans (Nat.le_mul_of_pos_left N hB))
    rw [show B*(P.card*K) = B*K*P.card by ring]
    exact (Nat.mul_le_mul_left _ hcard).trans hh
  refine ⟨P.biUnion S,?_,?_⟩
  · have hsum : (P.biUnion S).card ≤ (∑ p ∈ P, ((S p).card-1))+P.card := by
      apply card_biUnion_le.trans
      have hw : (∑ p ∈ P, (S p).card) ≤ ∑ p ∈ P, (((S p).card-1)+1) :=
        sum_le_sum fun _ _ => by omega
      simpa only [sum_add_distrib,sum_const,smul_eq_mul,mul_one] using hw
    linarith [Nat.mul_le_mul_right K hsum]
  · intro t ht' hne p hp' hpk hh
    have hpb : p ≤ B*N := by
      have hv := Int.natAbs_le_of_dvd_ne_zero hh.2.1 hne
      rw [Int.natAbs_natCast] at hv
      have hw := hv.trans (Int.natAbs_add_le (a*t) b)
      rw [Int.natAbs_mul,Int.natAbs_natCast] at hw
      unfold B
      nlinarith [Nat.mul_le_mul_left a.natAbs ht'.le,
        Nat.le_mul_of_pos_right b.natAbs (show 0<N by omega)]
    exact mem_biUnion.mpr ⟨p,mem_filter.mpr ⟨mem_filter.mpr
      ⟨mem_range.mpr (Nat.lt_succ_of_le hpb),hp'⟩,hpk⟩,mem_filter.mpr ⟨mem_range.mpr ht',hh⟩⟩

/-- Linear exclusion on a common parameter, with only finite local
admissibility data. The offset of a second form may vanish. -/
theorem cofinal {ι : Type} [Fintype ι] {A : ℕ} (ha : 1 < A)
    (a b d e : ι → ℤ) (ha' : ∀ i, a i ≠ 0) (hd : ∀ i, d i ≠ 0)
    {R : ℕ → Finset ℕ} {r : ℕ} (hR : Local R r)
    (hav : ∀ p : ℕ, p.Prime → ∀ t : ℕ, t % p ∈ R p → ∀ i, ¬Hit A (a i) (b i) (d i) (e i) p t)
    (L : ℕ) :
    ∃ t : ℕ, L ≤ t ∧ ∀ i, ∀ p : ℕ, p.Prime → ¬Hit A (a i) (b i) (d i) (e i) p t := by
  classical
  let B := L+1+univ.sup (fun i => (b i).natAbs)
  have hB : 0 < B := by unfold B;omega
  let C := ∑ i, (2*budget A (d i)+1)
  obtain ⟨K,hK,hc⟩ := density_large hR ((C:ℝ)+1)
  have htail := (eventually_all).mpr (fun i => tail_set ha (a i) (b i) (d i) (e i) (hd i) hK)
  obtain ⟨n₀,h₀⟩ := eventually_atTop.1 htail
  obtain ⟨N,T,hN,hT,ht⟩ := crt_count hR (primesTo K) (fun _ h => (mem_filter.mp h).2)
    (n₀+B*K)
  have hbk : B*K ≤ N := by omega
  have hn : 0 < N := (Nat.mul_pos hB hK).trans_le hbk
  choose U hU hu using h₀ N (by omega)
  let bad := range B ∪ univ.biUnion U
  have hbad : bad.card*K ≤ (C+1)*N := by
    have h₁ := sum_le_sum (s := univ) fun i _ => hU i
    rw [← sum_mul,← sum_mul] at h₁
    have h₂ : bad.card ≤ B+∑ i, (U i).card := by
      apply (card_union_le _ _).trans
      rw [card_range]
      exact Nat.add_le_add_left card_biUnion_le _
    unfold C
    linarith [Nat.mul_le_mul_right K h₂]
  have hlt : bad.card < T.card := by
    have hm := mul_lt_mul_of_pos_right hc (by exact_mod_cast hn : 0 < (N:ℝ))
    have hh : ((C:ℝ)+1)*N < (T.card:ℝ)*K := by
      linarith [mul_le_mul_of_nonneg_right hT (Nat.cast_nonneg (α := ℝ) K)]
    have hh' : (C+1)*N < T.card*K := by exact_mod_cast hh
    exact lt_of_mul_lt_mul_right (hbad.trans_lt hh') (Nat.zero_le K)
  obtain ⟨t,hmem,hout⟩ := exists_mem_notMem_of_card_lt_card hlt
  obtain ⟨ht₁,ht₂⟩ := ht t hmem
  have htb : B ≤ t :=
    le_of_not_gt fun h => hout (mem_union_left _ (mem_range.mpr h))
  unfold B at htb
  refine ⟨t,by omega,fun i p hp hhit => ?_⟩
  by_cases hp' : p < K^4
  · exact hav p hp t (ht₂ p (mem_filter.mpr ⟨mem_range.mpr hp',hp⟩)) i hhit
  have hne : a i*t+b i ≠ 0 := by
    intro hz
    have hh : (b i).natAbs ≤ univ.sup (fun j => (b j).natAbs) :=
      le_sup (f := fun j => (b j).natAbs) (mem_univ i)
    have he : a i*t = -b i := by linarith
    have h₁ := congrArg Int.natAbs he
    rw [Int.natAbs_mul,Int.natAbs_natCast,Int.natAbs_neg] at h₁
    have h₂ := Nat.le_mul_of_pos_left t (show 0 < (a i).natAbs by have := ha' i;omega)
    omega
  exact hout (mem_union_right _ (mem_biUnion.mpr
    ⟨i,mem_univ _,hu i t ht₁ hne p hp (le_of_not_gt hp') hhit⟩))

/-- Simultaneous affine exclusion in the exact coprimality form.
The first affine forms must be primitive and be coprime to their
paired second forms. Both conditions need only hold for large t. -/
theorem linear {ι : Type} [Fintype ι] {A : ℕ} (ha : 1 < A)
    (a b d e : ι → ℤ) (ha' : ∀ i, a i ≠ 0) (hd : ∀ i, d i ≠ 0)
    (hs : ∀ p : ℕ, p.Prime → p ≤ Fintype.card ι →
      ∃ r < p, ∀ i, ¬((p:ℤ) ∣ a i*r+b i))
    (L : ℕ)
    (hg : ∀ t : ℕ, L ≤ t → ∀ i, IsCoprime (a i*t+b i) (a i) ∧
        IsCoprime (a i*t+b i) (d i*t+e i)) :
    ∃ t : ℕ, L ≤ t ∧ ∀ i, IsCoprime (a i*t+b i) (D A (d i*t+e i)) := by
  classical
  let B (p : ℕ) (i : ι) := (range p).filter fun t : ℕ =>
    IsCoprime (p:ℤ) (a i) ∧ (p:ℤ) ∣ a i*t+b i
  let R (p : ℕ) := range p \ univ.biUnion (B p)
  have hl (p : ℕ) : p ≤ (R p).card + Fintype.card ι := by
    have hb (i : ι) : (B p i).card ≤ 1 := by
      apply card_le_one.mpr
      intro x hx y hy
      obtain ⟨hx',hc,h₁⟩ := mem_filter.mp hx
      obtain ⟨hy',_,h₂⟩ := mem_filter.mp hy
      have hh : (p:ℤ) ∣ (x:ℤ)-y := hc.dvd_of_dvd_mul_left (by
        rw [show a i*((x:ℤ)-y)=(a i*x+b i)-(a i*y+b i) by ring]
        exact dvd_sub h₁ h₂)
      have h : y ≡ x [MOD p] := Nat.modEq_iff_dvd.mpr hh
      change y % p=x % p at h
      rw [Nat.mod_eq_of_lt (mem_range.mp hy'),Nat.mod_eq_of_lt (mem_range.mp hx')] at h
      exact h.symm
    have hu : (univ.biUnion (B p)).card ≤ Fintype.card ι :=
      card_biUnion_le.trans (by simpa using sum_le_sum (s := univ) (fun i _ => hb i))
    have h₁ : (range p).card ≤ (R p).card + (univ.biUnion (B p)).card := card_le_card_sdiff_add_card
    rw [card_range] at h₁
    exact h₁.trans (Nat.add_le_add_left hu _)
  have hr : Local R (Fintype.card ι) := by
    refine ⟨fun _ _ => sdiff_subset,fun p hp => ?_,fun p _ => hl p⟩
    by_cases hh : p ≤ Fintype.card ι
    · obtain ⟨r,hr',h⟩ := hs p hp hh
      refine ⟨r,mem_sdiff.mpr ⟨mem_range.mpr hr',?_⟩⟩
      intro hrb
      obtain ⟨i,_,hi⟩ := mem_biUnion.mp hrb
      exact h i (mem_filter.mp hi).2.2
    · exact card_pos.mp (by have := hl p;omega)
  have havoid (p : ℕ) (hp : p.Prime) (t : ℕ) (ht : t % p ∈ R p) (i : ι)
      (hh : Hit A (a i) (b i) (d i) (e i) p t) : False := by
    apply (mem_sdiff.mp ht).2
    apply mem_biUnion.mpr
    refine ⟨i,mem_univ i,mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ hp.pos),hh.1,?_⟩⟩
    have hm : ((t % p:ℕ):ℤ) ≡ t [ZMOD p] := Int.natCast_modEq_iff.mpr (Nat.mod_modEq t p)
    exact ((hm.mul_left (a i)).add_right (b i)).dvd_iff.mpr hh.2.1
  obtain ⟨t,ht,ht'⟩ := cofinal ha a b d e ha' hd hr havoid L
  refine ⟨t,ht,fun i => ?_⟩
  rw [Int.isCoprime_iff_gcd_eq_one]
  by_contra h
  obtain ⟨p,hp,hdiv⟩ := Nat.exists_prime_and_dvd h
  have h₁ := (Int.natCast_dvd_natCast.mpr hdiv).trans (Int.gcd_dvd_left _ _)
  have h₂ := (Int.natCast_dvd_natCast.mpr hdiv).trans (Int.gcd_dvd_right _ _)
  exact ht' i p hp ⟨(hg t ht i).1.of_isCoprime_of_dvd_left h₁,h₁,
    (hg t ht i).2.of_isCoprime_of_dvd_left h₁,h₂⟩

end Hqq17.Sieve

end
