import Mathlib.NumberTheory.Zsqrtd.QuadraticReciprocity
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.RingTheory.EuclideanDomain
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Push

namespace CubesThirteen

private theorem primeThree : Prime (3 : GaussianInt) := by
  letI : Fact (Nat.Prime 3) := ⟨by decide⟩
  simpa using GaussianInt.prime_of_nat_prime_of_mod_four_eq_three 3 (by decide)

private theorem unitFour (v : GaussianInt) (hv : IsUnit v) : v ^ 4 = 1 := by
  have hn := (Zsqrtd.norm_eq_one_iff' (d := -1) (by decide) v).mpr hv
  obtain ⟨x, y⟩ := v
  change x * x - (-1) * y * y = 1 at hn
  have hx : -1 ≤ x ∧ x ≤ 1 := by constructor <;> nlinarith [sq_nonneg y]
  have hy : -1 ≤ y ∧ y ≤ 1 := by constructor <;> nlinarith [sq_nonneg x]
  obtain ⟨hx1, hx2⟩ := hx
  obtain ⟨hy1, hy2⟩ := hy
  interval_cases x <;> interval_cases y <;> first | decide | omega

private theorem toPower {r : ℕ} (ho : Odd r) {u v c : GaussianInt}
    (h : IsCoprime u v) (eq : u * v = c ^ r) : ∃ d : GaussianInt, u = d ^ r := by
  obtain ⟨x, w, hw⟩ := exists_associated_pow_of_mul_eq_pow' h eq
  refine ⟨x * (w : GaussianInt) ^ r, ?_⟩
  have hp : ((w : GaussianInt) ^ r) ^ r = w := by
    obtain ⟨n, rfl⟩ := ho
    rw [← pow_mul, show (2*n+1)*(2*n+1) = 4*(n*n+n)+1 by ring, pow_succ, pow_mul,
      unitFour _ w.isUnit, one_pow, one_mul]
  rw [mul_pow, hp, hw]

private def modTwo : GaussianInt →+* ZMod 2 :=
  Zsqrtd.lift (d := -1) ⟨1, by decide⟩

private theorem normEven {z : GaussianInt} (hz : 2 ∣ z.norm.natAbs) : modTwo z = 0 := by
  have h : (z.norm : ZMod 2) = 0 := by
    rw [← Int.natAbs_of_nonneg (Zsqrtd.norm_nonneg (by decide : (-1:ℤ) ≤ 0) z), Int.cast_natCast]
    exact (ZMod.natCast_eq_zero_iff _ _).mpr hz
  have aux : ∀ x y : ZMod 2, x * x - (-1) * y * y = 0 → x + y * 1 = 0 := by decide
  apply aux
  rw [Zsqrtd.norm_def] at h
  push_cast at h
  exact h

private theorem oddPart {r k : ℕ} (hr : 0 < r) {a b e : GaussianInt}
    (hab : IsCoprime a b) (he : a ^ 2 - a*b + b ^ 2 = 3 ^ k * e ^ r) :
    ¬ 2 ∣ e.norm.natAbs := by
  intro h
  have hh := congrArg modTwo he
  rw [map_add, map_sub, map_mul, map_pow, map_pow, map_mul, map_pow, map_pow, normEven h,
    zero_pow hr.ne', mul_zero] at hh
  have aux : ∀ x y : ZMod 2, x^2-x*y+y^2 = 0 → x = 0 ∧ y = 0 := by decide
  obtain ⟨hx, hy⟩ := aux _ _ hh
  obtain ⟨u, v, ha⟩ := hab.map modTwo
  rw [hx, hy, mul_zero, mul_zero, add_zero] at ha
  exact zero_ne_one ha

private theorem splitCoprime {a b : GaussianInt} (hab : IsCoprime a b) :
    ∃ (k : ℕ) (q : GaussianInt), k ≤ 1 ∧
      a^2 - a*b + b^2 = 3^k * q ∧ IsCoprime (3^k * (a+b)) q := by
  have hs : IsCoprime (a+b) (a*b) := by
    apply IsCoprime.mul_right
    · simpa only [mul_one] using hab.symm.mul_add_left_left 1
    · simpa only [mul_one] using hab.add_mul_left_left 1
  by_cases h3 : (3 : GaussianInt) ∣ a+b
  · obtain ⟨t, ht⟩ := h3
    refine ⟨1, (a+b)*t - a*b, le_rfl, ?_, ?_⟩
    · calc
        a^2-a*b+b^2 = (a+b)*(a+b) - 3*(a*b) := by ring
        _ = 3^1 * ((a+b)*t - a*b) := by rw [ht]; ring
    · have hc : IsCoprime (a+b) ((a+b)*t-a*b) := IsCoprime.mul_sub_left_right_iff.mpr hs
      rw [pow_one]
      exact (hc.of_isCoprime_of_dvd_left ⟨t, ht⟩).mul_left hc
  · have h3' : IsCoprime (a+b) 3 := (primeThree.coprime_iff_not_dvd.mpr h3).symm
    refine ⟨0, (a+b)*(a+b)-3*(a*b), by decide, by ring, ?_⟩
    rw [pow_zero, one_mul]
    exact IsCoprime.mul_sub_left_right_iff.mpr (h3'.mul_right hs)

theorem factor {r : ℕ} {a b c : GaussianInt} (hr : r.Prime) (hr13 : 13 ≤ r)
    (ha : 2 ≤ a.norm.natAbs) (hb : 2 ≤ b.norm.natAbs) (hc : 2 ≤ c.norm.natAbs)
    (hab : IsCoprime a b) (hac : IsCoprime a c) (hbc : IsCoprime b c)
    (h : a^3+b^3=c^r) :
    ∃ d e : GaussianInt, ∃ k : ℕ, k ≤ 1 ∧ (3:GaussianInt)^k * (a+b)=d^r ∧
      a^2-a*b+b^2=3^k*e^r ∧ IsCoprime d e ∧ d≠0 ∧ e≠0 ∧ ¬2 ∣ e.norm.natAbs ∧
      (k=1 → (3:GaussianInt) ∣ d) := by
  have ho : Odd r := hr.odd_iff.mpr (by omega)
  obtain ⟨k, q, hk, hq, hcop⟩ := splitCoprime hab
  have hmul : (3^k * (a+b)) * q = c^r := by
    calc
      (3^k * (a+b)) * q = (a+b) * (3^k * q) := by ring
      _ = a^3+b^3 := by rw [← hq]; ring
      _ = c^r := h
  obtain ⟨d, hd⟩ := toPower ho hcop hmul
  obtain ⟨e, he⟩ := toPower ho hcop.symm (by rw [mul_comm]; exact hmul : q * (3^k * (a+b)) = c^r)
  subst q
  rw [hd] at hmul hcop
  have hc0 : c ≠ 0 := by
    intro hz
    simp [hz] at hc
  have hn : d^r * e^r ≠ 0 := by rw [hmul]; exact pow_ne_zero r hc0
  have hde := (hcop.of_isCoprime_of_dvd_left (dvd_pow_self d hr.pos.ne')).of_isCoprime_of_dvd_right
    (dvd_pow_self e hr.pos.ne')
  refine ⟨d, e, k, hk, hd, hq, hde, ?_, ?_, oddPart hr.pos hab hq, ?_⟩
  · intro hz
    exact hn (by rw [hz, zero_pow hr.pos.ne', zero_mul])
  · intro hz
    exact hn (by rw [hz, zero_pow hr.pos.ne', mul_zero])
  · intro hk1
    apply primeThree.dvd_of_dvd_pow (n := r)
    rw [← hd, hk1, pow_one]
    exact dvd_mul_right _ _

end CubesThirteen
