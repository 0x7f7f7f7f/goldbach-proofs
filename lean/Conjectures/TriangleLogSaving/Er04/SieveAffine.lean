import Conjectures.TriangleLogSaving.Er04.Basic
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Squarefree
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Finset

namespace ER4.Sieve

/-- An invertible affine change of residue permutes a complete period. -/
theorem sum_affine (p a r : ℕ) (hp : 0 < p) (hr : Nat.Coprime p r) (f : ℕ → ℝ) :
    (∑ i ∈ range p, f ((a + r * i) % p)) = ∑ j ∈ range p, f j := by
  let e := fun i : ℕ => (a + r * i) % p
  have hi : Set.InjOn e ↑(range p) := by
    intro i hi j hj he
    have h : a + r * i ≡ a + r * j [MOD p] := he
    have h' : i ≡ j [MOD p] :=
      Nat.ModEq.cancel_left_of_coprime hr (Nat.ModEq.add_left_cancel' a h)
    exact h'.eq_of_lt_of_lt (mem_range.mp hi) (mem_range.mp hj)
  have hsub : (range p).image e ⊆ range p := by
    intro x hx
    obtain ⟨i, _, rfl⟩ := mem_image.mp hx
    exact mem_range.mpr (Nat.mod_lt _ hp)
  have heq : (range p).image e = range p :=
    eq_of_subset_of_card_le hsub (le_of_eq (card_image_iff.mpr hi).symm)
  exact (sum_image (f := f) hi).symm.trans (congrArg (fun s => ∑ j ∈ s, f j) heq)

/-- Cut a sum of length p q into p blocks of length q. -/
theorem sum_blocks (p q : ℕ) (f : ℕ → ℝ) :
    (∑ i ∈ range (p*q), f i) =
      ∑ k ∈ range p, ∑ j ∈ range q, f (j + q*k) := by
  induction p with
  | zero => simp
  | succ p ih =>
    rw [Nat.succ_mul, sum_range_add, ih, sum_range_succ]
    congr 1
    exact sum_congr rfl (fun j _ => by rw [Nat.mul_comm, Nat.add_comm])

/-- The product modulus is positive, including the empty family. -/
theorem modulus_pos (D : Finset ℕ) (hD : ∀ p ∈ D, p.Prime) :
    0 < ∏ p ∈ D, p :=
  prod_pos (fun p hp => (hD p hp).pos)

/-- Independence of local functions on a full period of prime moduli. -/
theorem sum_full (D : Finset ℕ) (a r : ℕ)
    (hD : ∀ p ∈ D, p.Prime) (hr : ∀ p ∈ D, ¬ p ∣ r) (f : ℕ → ℕ → ℝ) :
    (∑ i ∈ range (∏ p ∈ D, p), ∏ p ∈ D, f p ((a + r * i) % p)) =
      ∏ p ∈ D, ∑ j ∈ range p, f p j := by
  induction D using Finset.induction_on with
  | empty => simp
  | @insert p D hp ih =>
    have hD' : ∀ q ∈ D, q.Prime := fun q hq => hD q (mem_insert_of_mem hq)
    have hr' : ∀ q ∈ D, ¬ q ∣ r := fun q hq => hr q (mem_insert_of_mem hq)
    have hprime := hD p (mem_insert_self _ _)
    let N := ∏ q ∈ D, q
    have hN : ¬ p ∣ N := by
      intro hd
      have hh := Nat.mem_primeFactors.mpr ⟨hprime, hd, (modulus_pos D hD').ne'⟩
      rw [Nat.primeFactors_prod hD'] at hh
      exact hp hh
    have hcop : Nat.Coprime p (r * N) :=
      (hprime.coprime_iff_not_dvd.mpr (hr p (mem_insert_self _ _))).mul_right
        (hprime.coprime_iff_not_dvd.mpr hN)
    rw [prod_insert hp, sum_blocks, prod_insert hp, ← ih hD' hr', Finset.mul_sum, sum_comm]
    refine sum_congr rfl ?_
    intro j _
    rw [← sum_affine p (a+r*j) (r*N) hprime.pos hcop (f p), Finset.sum_mul]
    refine sum_congr rfl ?_
    intro k _
    rw [prod_insert hp, show a + r * (j + N*k) = a + r*j + r*N*k by ring]
    congr 1
    refine prod_congr rfl ?_
    intro q hq
    have hdiv : q ∣ N := dvd_prod_of_mem (fun l : ℕ => l) hq
    have hzero := Nat.modEq_zero_iff_dvd.mpr
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hdiv r) k)
    have heq : a + r*j + r*N*k ≡ a + r*j [MOD q] := by
      simpa using hzero.add_left (a + r*j)
    exact congrArg (f q) heq

end ER4.Sieve
