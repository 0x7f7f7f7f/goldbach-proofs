import Conjectures.SunTwentyFour.ManyShortHeadsWithPrescribedRoot.Base

open Finset
namespace Heads
lemma primePs {Z p : ℕ} (hp : p ∈ Ps Z) : Nat.Prime p := (mem_filter.mp hp).2
lemma big_pos (Z : ℕ) : 0 < big Z :=
  prod_pos fun _ hp => pow_pos (primePs hp).pos _

lemma small_dvd {Z q : ℕ} (hq : 0 < q) (h : q ≤ Z) : q ∣ big Z := by
  apply (Nat.dvd_iff_prime_pow_dvd_dvd ..).mpr
  intro p k hp hk
  by_cases k0 : k=0
  · simp [k0]
  have hh := (Nat.le_of_dvd hq hk).trans h
  have hP : p ∈ Ps Z := mem_filter.mpr ⟨mem_Icc.mpr ⟨hp.two_le,
    (Nat.le_self_pow k0 _).trans hh⟩,hp⟩
  exact dvd_trans (pow_dvd_pow p (Nat.le_log_of_pow_le hp.one_lt hh))
    (dvd_prod_of_mem (fun p => p ^ Nat.log p Z) hP)

theorem euler (f : ℕ → ℝ) (one : f 1 = 1)
    (mul : ∀ a b : ℕ, 0 < a → 0 < b → Nat.Coprime a b → f (a*b) = f a * f b)
    (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) (k : ℕ → ℕ) :
    ∑ q ∈ (∏ p ∈ S, p ^ k p).divisors, f q =
    ∏ p ∈ S, ∑ i ∈ range (k p+1), f (p ^ i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [one]
  | @insert p S h ih =>
    have hp := hS p (mem_insert_self ..)
    have hs (x) (hx : x ∈ S) := hS x (mem_insert_of_mem hx)
    have co : Nat.Coprime (p ^ k p) (∏ x ∈ S, x ^ k x) := by
      apply Nat.coprime_prod_right_iff.mpr
      exact fun x hx => ((Nat.coprime_primes hp (hs x hx)).mpr
        (by rintro rfl; contradiction)).pow _ _
    rw [prod_insert h,prod_insert h,←ih hs,←Nat.sum_divisors_prime_pow hp, co.divisors_mul,
      sum_map,sum_mul_sum,←sum_product']
    rw [←sum_attach (s := (p ^ k p).divisors ×ˢ (∏ x ∈ S, x ^ k x).divisors)
      (f := fun u => f u.1 * f u.2)]
    apply sum_congr rfl
    intro w _
    obtain ⟨hx,hy⟩ := mem_product.mp w.property
    exact mul _ _ (Nat.pos_of_mem_divisors hx) (Nat.pos_of_mem_divisors hy)
      ((co.of_dvd_left (Nat.dvd_of_mem_divisors hx)).of_dvd_right (Nat.dvd_of_mem_divisors hy))
