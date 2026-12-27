import Conjectures.GaussianBeal.ResidualNineteen.FinalStep
import Mathlib.NumberTheory.Zsqrtd.QuadraticReciprocity
import Mathlib.RingTheory.PrincipalIdealDomain

/- The difference d = c - b divides the fourth power. Its cofactor
is coprime to d outside 7. If 7 divides d we can move exactly one 7
to the d side, which would force 343 to divide d. -/
namespace Gaussian47
open GaussianInt

theorem seven_prime : Prime (7 : GaussianInt) := by
  let : Fact (Nat.Prime 7) := ⟨by decide⟩
  simpa using (prime_iff_mod_four_eq_three_of_nat_prime 7).mpr (by decide)

lemma nprod (x y : GaussianInt) : (x*y).norm.natAbs = x.norm.natAbs * y.norm.natAbs := by
  rw [Zsqrtd.norm_mul, Int.natAbs_mul]

lemma n4 (t : GaussianInt) (u : GaussianIntˣ) :
    (t^4 * (u : GaussianInt)).norm.natAbs = t.norm.natAbs^4 := by
  rw [nprod, Zsqrtd.norm_eq_one_iff.mpr u.isUnit, mul_one]
  rw [show (4:ℕ) = 2 + 2 by decide, pow_add, sq, nprod, nprod]
  ring

lemma ndiff {b c : GaussianInt} (hb : b.norm.natAbs ≤ 26880) (hc : c.norm.natAbs ≤ 26880) :
    (c-b).norm.natAbs ≤ 107520 := by
  have eq : (c-b).norm + (c+b).norm = 2*(b.norm+c.norm) := by
    simp [Zsqrtd.norm_def]
    ring
  have h := GaussianInt.norm_nonneg (c+b)
  have h' := GaussianInt.norm_nonneg (c-b)
  omega

set_option maxHeartbeats 2200000 in
theorem difference {a b c : GaussianInt} (bc : IsCoprime b c) (hc : 2 ≤ c.norm.natAbs)
    (hb' : b.norm.natAbs ≤ 26880) (hc' : c.norm.natAbs ≤ 26880)
    (eqn : a^4 + b^7 = c^7) :
    ∃ t u : GaussianInt, 1 ≤ t.norm.natAbs ∧ t.norm.natAbs ≤ 18 ∧ u.norm.natAbs = 1 ∧
      c - b = t^4 * u := by
  let d := c - b
  have hd : IsCoprime d b := by
    simpa only [d, sub_eq_add_neg, mul_neg_one] using bc.symm.add_mul_left_left (-1)
  have hne : d ≠ 0 := by
    intro e
    exact G33.forbid hc bc ((sub_eq_zero.mp e) ▸ dvd_refl b)
  have hn : d.norm.natAbs ≤ 107520 := ndiff hb' hc'
  have hpos : 0 < d.norm.natAbs := Int.natAbs_pos.mpr (mt GaussianInt.norm_eq_zero.mp hne)
  let w := 3*b^5 + 5*b^4*d + 5*b^3*d^2 + 3*b^2*d^3 + b*d^4
  have hf : d * (7*b^6 + d*(7*w + d^5)) = a^4 := by
    have h : b + d = c := by unfold d; ring
    calc
      _ = (b+d)^7 - b^7 := by unfold w; ring
      _ = _ := by rw [h, ← eqn]; ring
  by_cases h : 7 ∣ d
  · obtain ⟨v,hv⟩ := h
    let y := b^6 + d*(w + d^4*v)
    have hy : IsCoprime d y := hd.pow_right.add_mul_left_right _
    have hy7 : IsCoprime 7 y := hy.of_isCoprime_of_dvd_left ⟨v,hv⟩
    have hprod : 7 * d * y = a^4 := by rw [← hf]; unfold y; rw [hv]; ring
    obtain ⟨t,u,ht⟩ := exists_associated_pow_of_mul_eq_pow' (hy7.mul_left hy) hprod
    have h7t : 7 ∣ t^4 := by
      have hdiv : (7:GaussianInt) ∣ t^4 * (u : GaussianInt) := ht.symm ▸ dvd_mul_right _ d
      exact (seven_prime.dvd_or_dvd hdiv).resolve_right (fun hu =>
        seven_prime.not_isUnit (isUnit_of_dvd_unit hu u.isUnit))
    have n := n4 t u
    rw [ht, nprod, show (7:GaussianInt).norm.natAbs = 49 by decide] at n
    obtain ⟨v',hv'⟩ := seven_prime.dvd_of_dvd_pow h7t
    rw [hv', nprod, show (7:GaussianInt).norm.natAbs = 49 by decide] at n
    have hvn : 1 ≤ v'.norm.natAbs := by
      by_contra! bad
      rw [show v'.norm.natAbs = 0 by omega] at n
      rw [mul_zero, zero_pow (by decide : 4 ≠ 0)] at n
      exact (Nat.ne_of_gt (Nat.mul_pos (by decide : 0 < 49) hpos)) n
    have hh := Nat.pow_le_pow_left (show 49 ≤ 49*v'.norm.natAbs by omega) 4
    omega
  · have h7 := (seven_prime.coprime_iff_not_dvd.mpr h).symm
    have hcop := h7.mul_right (show IsCoprime d (b^6) from hd.pow_right)
    obtain ⟨t,u,ht⟩ := exists_associated_pow_of_mul_eq_pow'
      (hcop.add_mul_left_right (7*w + d^5)) hf
    have n := n4 t u
    rw [ht] at n
    refine ⟨t, u, ?_, ?_, Zsqrtd.norm_eq_one_iff.mpr u.isUnit, ht.symm⟩
    · by_contra! bad
      rw [show t.norm.natAbs = 0 by omega, zero_pow (by decide : 4 ≠ 0)] at n
      omega
    · by_contra! bad
      have hh := Nat.pow_le_pow_left (show 19 ≤ t.norm.natAbs by omega) 4
      omega

end Gaussian47
