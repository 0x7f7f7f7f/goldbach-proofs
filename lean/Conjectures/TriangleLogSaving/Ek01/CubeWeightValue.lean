import Conjectures.TriangleLogSaving.Ek01.CubeWeightCore
import Conjectures.TriangleLogSaving.Ek01.CubeCut
import Conjectures.TriangleLogSaving.Ek01.SmallMod
import Mathlib.Data.Nat.ModEq

open Finset

noncomputable section
namespace EK01

open ArithmeticFunction
open scoped ArithmeticFunction.Moebius

/-- For a dense coordinate the cofactor has a complete divisor sum. -/
theorem wt_zero {n A C P : ℕ} (hA : A = C*P) (hC : 1 < C)
    (hP : P.Prime) (hp : n < P^16) (hs : C^16 ≤ n) : wt n A = 0 := by
  have hi : C.divisors.filter (fun x => x^16 ≤ n) = C.divisors := by
    apply filter_true_of_mem
    intro x hx
    exact (Nat.pow_le_pow_left (Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_divisors hx)) 16).trans hs
  rw [Cube.weight_filter hA (by omega) hP hp, hi, Cube.mu_zero hC.ne', neg_zero]

private theorem small_modulus {g h m k : ℕ} (he : Nat.ModEq Q g (m*5)) (hc : h.Coprime Q)
    (hk : 0 < k) (hk' : k ≤ 105) : k ∣ g*h ↔ k ∣ m*5 := by
  have hd := Qdiv hk hk'
  have hp := hc.symm.of_dvd_left hd
  exact ⟨fun hkg => (he.dvd_iff hd).mp (hp.dvd_of_dvd_mul_right hkg),
    fun hkm => dvd_mul_of_dvd_left ((he.dvd_iff hd).mpr hkm) _⟩

/-- After removing the medium prime, the multiplier is read modulo Q. -/
theorem wt_short {n A t i j P g h m : ℕ}
    (hA : A = g*(t*P*h)) (htij : t = i*j) (hi : i.Prime) (hj : j.Prime) (hij : i < j)
    (hP : P.Prime) (hp : n < P^16)
    (hl : (35*t)^16 ≤ n) (hu : n < (105*t)^16)
    (hg : 1 < g) (hh : 0 < h) (hs : 9*(g*h) < i)
    (hm : m = 35 ∨ m = 105) (he : Nat.ModEq Q g (m*5)) (hc : h.Coprime Q) :
    wt n A = -(∑ k ∈ m.divisors.erase 105, (μ k : ℝ)) := by
  have hA' : A = (t*(g*h))*P := by rw [hA]; ring
  have ht : 0 < t := htij.symm ▸ Nat.mul_pos hi.pos hj.pos
  have hC : 1 < g*h := hg.trans_le (Nat.le_mul_of_pos_right _ hh)
  have hcop : t.Coprime (g*h) := by
    rw [htij, Nat.coprime_mul_iff_left]
    exact ⟨hi.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by omega) (by omega)),
      hj.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))⟩
  have hmu : μ t = 1 := by
    rw [htij, isMultiplicative_moebius.map_mul_of_coprime
      ((Nat.coprime_primes hi hj).mpr hij.ne), moebius_apply_prime hi, moebius_apply_prime hj]
    simp
  have hlim : 9*j*(g*h) ≤ t := by
    rw [mul_right_comm, htij]
    exact Nat.mul_le_mul_right j hs.le
  have hsmall (x : ℕ) (hx : x ∈ (t*(g*h)).divisors) (hn : ¬ t ∣ x) : x^16 ≤ n := by
    have hx' : x ∣ t*(3*(g*h)) :=
      (Nat.dvd_of_mem_divisors hx).trans (Nat.mul_dvd_mul_left _ (dvd_mul_left _ 3))
    have hx'' := Cube.missing_prime htij hi hj hij hlim (by omega) hx' hn
    exact (Nat.pow_le_pow_left (hx''.trans (Nat.le_mul_of_pos_left t (by decide))) 16).trans hl
  rw [Cube.weight_filter hA' (Nat.mul_pos ht (by omega)) hP hp,
    Cube.complete_sum ht hC hcop hmu hsmall,
    Cube.truncated_sum hm (by omega) hl hu (fun _ => small_modulus he hc)]

end EK01
