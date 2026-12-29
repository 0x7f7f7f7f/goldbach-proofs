import Conjectures.Cuts.Refute83f75f7afe95f46d71f2e4df.CubeCut

open Finset

noncomputable section
namespace EG02

open ArithmeticFunction
open scoped ArithmeticFunction.Moebius

/-- A nontrivial cofactor below the cutoff has vanishing full divisor sum. -/
theorem wt_zero (n A d P h : ℕ) (hA : A = 3*h*P) (hd : d^16 ≤ n) (hP : P.Prime)
    (hp : n < P^16) (hs : 9*h ≤ d) (hh : 0 < h) : wt n A = 0 := by
  have he : 1 < 3*h := by omega
  have hi : (3*h).divisors.filter (fun x => x^16 ≤ n) = (3*h).divisors := by
    apply filter_true_of_mem
    intro x hx
    have h1 : x ≤ 3*h := Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_divisors hx)
    exact (Nat.pow_le_pow_left (show x ≤ d by omega) 16).trans hd
  rw [Cube.weight_filter hA (by omega) hP hp, hi, Cube.mu_zero he.ne', neg_zero]

/-- The distinguished semiprime is the sole retained complete multiple. -/
theorem wt_good (n A d t i j P h : ℕ) (hA : A = 3*t*h*P) (hodd : Odd A)
    (hd : d^16 ≤ n) (hn : 2^16*n < (3*d)^16) (ht : d < 2*t) (htu : t ≤ d)
    (htij : t = i*j) (hi : i.Prime) (hj : j.Prime) (hi3 : 3 < i) (hij : i < j)
    (hP : P.Prime) (hp : n < P^16) (hs : 9*j*h ≤ d) (hh : 0 < h) :
    wt n A = -1 := by
  have hA' : A = t*(3*h)*P := by rw [hA]; ring
  have he : 1 < 3*h := by omega
  have ht0 : 0 < t := by omega
  have hcop := (Nat.coprime_primes hi hj).mpr hij.ne
  have hmu : μ t = 1 := by
    rw [htij, isMultiplicative_moebius.map_mul_of_coprime hcop,
      moebius_apply_prime hi, moebius_apply_prime hj]
    simp
  have hi9 : 9*h < 2*i := by
    by_contra! hn'
    have hh' : 2*i*j ≤ 9*h*j := Nat.mul_le_mul_right j hn'
    rw [show 2*i*j = 2*t by rw [htij]; ring, show 9*h*j = 9*j*h by ring] at hh'
    exact ht.not_ge (hh'.trans hs)
  have hc : t.Coprime (3*h) := by
    rw [htij, Nat.coprime_mul_iff_left]
    have small (p : ℕ) (hpi : p.Prime) (hp3 : 3 < p) (hph : h < p) :
        p.Coprime (3*h) :=
      (hpi.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by decide) hp3)).mul_right
        (hpi.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hh hph))
    exact ⟨small i hi hi3 (by omega), small j hj (hi3.trans hij) (by omega)⟩
  rw [Cube.weight_filter hA' (by positivity) hP hp]
  apply congrArg Neg.neg
  refine Cube.weighted_pair ht0 he hc ((Nat.pow_le_pow_left htu 16).trans hd) hmu ?_ ?_
  · intro x hx hnt
    have hx' := Cube.missing_prime htij hi hj hij hs hh (Nat.dvd_of_mem_divisors hx) hnt
    exact (Nat.pow_le_pow_left hx' 16).trans hd
  · intro x hx htx hxn
    have hxA : x ∣ A := by rw [hA']; exact dvd_mul_of_dvd_left (Nat.dvd_of_mem_divisors hx) P
    exact Cube.single_multiple hodd hn ht (Nat.pos_of_mem_divisors hx) hxA htx hxn

end EG02
