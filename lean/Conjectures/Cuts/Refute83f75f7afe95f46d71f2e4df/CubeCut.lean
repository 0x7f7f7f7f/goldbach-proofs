import Conjectures.Cuts.Refute83f75f7afe95f46d71f2e4df.CubeDiv

open Finset

noncomputable section
namespace EG02
namespace Cube

open ArithmeticFunction
open scoped ArithmeticFunction.Moebius

/-- A divisor that misses a prime of the pair has only one large prime left. -/
theorem missing_prime {x t i j h d : ℕ}
    (htij : t = i*j) (hi : i.Prime) (hj : j.Prime) (hij : i < j)
    (hs : 9*j*h ≤ d) (hh : 0 < h) (hd : x ∣ t * (3*h)) (hn : ¬ t ∣ x) : x ≤ d := by
  have hcop := (Nat.coprime_primes hi hj).mpr hij.ne
  have hi' := hi.pos
  have hj' := hj.pos
  by_cases hx : i ∣ x
  · have hnj : ¬ j ∣ x := by
      intro he
      exact hn (htij.symm ▸ hcop.mul_dvd_of_dvd_of_dvd hx he)
    have hd' : x ∣ j * (3*i*h) := by
      rw [show j * (3*i*h) = t*(3*h) by rw [htij]; ring]
      exact hd
    have hx' := (hj.coprime_iff_not_dvd.mpr hnj).symm.dvd_of_dvd_mul_left hd'
    exact (Nat.le_of_dvd (by positivity) hx').trans
      ((Nat.mul_le_mul_right h (Nat.mul_le_mul (by decide : 3 ≤ 9) hij.le)).trans hs)
  · have hd' : x ∣ i * (3*j*h) := by
      rw [show i * (3*j*h) = t*(3*h) by rw [htij]; ring]
      exact hd
    have hx' := (hi.coprime_iff_not_dvd.mpr hx).symm.dvd_of_dvd_mul_left hd'
    exact (Nat.le_of_dvd (by positivity) hx').trans
      ((Nat.mul_le_mul_right h (Nat.mul_le_mul_right j (by decide : 3 ≤ 9))).trans hs)

/-- Among odd multiples of the pair only the pair itself can survive. -/
theorem single_multiple {n A d t x : ℕ} (hodd : Odd A) (hn : 2^16*n < (3*d)^16)
    (ht : d < 2*t) (hx : 0 < x) (hxA : x ∣ A) (htx : t ∣ x)
    (hcut : x^16 ≤ n) : x = t := by
  obtain ⟨r,rfl⟩ := htx
  have hr : r < 3 := by
    by_contra! h
    have hbig : 3*d ≤ 2*(t*r) := by
      have := Nat.mul_le_mul_left t h
      omega
    apply hn.not_ge
    calc
      _ ≤ (2*(t*r))^16 := Nat.pow_le_pow_left hbig 16
      _ = 2^16 * (t*r)^16 := by rw [mul_pow]
      _ ≤ _ := Nat.mul_le_mul_left _ hcut
  have hr0 : r ≠ 0 := by intro he; simp [he] at hx
  have hr2 : r ≠ 2 := by
    intro he
    rw [he] at hxA
    have heven := (dvd_mul_left 2 t).trans hxA
    obtain ⟨m,hm⟩ := heven
    obtain ⟨s,hs⟩ := hodd
    omega
  have hr1 : r = 1 := by omega
  rw [hr1, mul_one]

theorem weighted_pair {n t C : ℕ} (ht : 0 < t) (hC : 1 < C)
    (hc : t.Coprime C) (htu : t^16 ≤ n) (hm : μ t = 1)
    (hsmall : ∀ x ∈ (t*C).divisors, ¬ t ∣ x → x^16 ≤ n)
    (hbig : ∀ x ∈ (t*C).divisors, t ∣ x → x^16 ≤ n → x = t) :
    (∑ x ∈ (t*C).divisors.filter (fun x => x^16 ≤ n), (μ x : ℝ)) = 1 := by
  have htC : t ∈ (t*C).divisors :=
    Nat.mem_divisors.mpr ⟨dvd_mul_right t C, (Nat.mul_pos ht (by omega : 0 < C)).ne'⟩
  have he : (t*C).divisors.filter (fun x => x^16 ≤ n) =
      insert t ((t*C).divisors.filter fun x => ¬ t ∣ x) := by
    ext x
    constructor
    · intro hx
      obtain ⟨hmem,hx'⟩ := mem_filter.mp hx
      by_cases h : t ∣ x
      · exact mem_insert.mpr (Or.inl (hbig x hmem h hx'))
      · exact mem_insert.mpr (Or.inr (mem_filter.mpr ⟨hmem,h⟩))
    · intro hx
      rcases mem_insert.mp hx with rfl | h
      · exact mem_filter.mpr ⟨htC,htu⟩
      · obtain ⟨hmem,hn⟩ := mem_filter.mp h
        exact mem_filter.mpr ⟨hmem,hsmall x hmem hn⟩
  rw [he, sum_insert (by simp), mu_omitting hC ht hc, hm]
  simp

end Cube
end EG02
