import Mathlib
import Conjectures.TriangleLogSaving.Wc04.Block
import Conjectures.TriangleLogSaving.Wc04.Contrast

/-!
# Sparse observations of a cubic Fourier statistic

WC04 was posed by Amaori following BC03 (dimweaker), TC01 (zsyty)
and TC02 (umaribnlaahad). The short-arc argument uses endpoint factors
as in Borwein and Erdélyi, Theorem 3.1 on subarcs. We use Talagrand's
convex distance inequality in sign coordinates and the four-event
decoupling inequality of Costello, Tao and Vu (arXiv:math/0505156,
Lemma 4.7). Compare also Adamczak (arXiv:math/0505175, Theorem 4)
on tensor seminorms. The imported helpers prove the estimates used here
from Mathlib with explicit constants.
-/

theorem Conjectures.TriangleLogSaving.Wc04 : (open scoped Classical in
∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ p₀ : ℕ, 11 ≤ p₀ ∧ ∀ p : ℕ, p₀ ≤ p → Nat.Prime p →
let P := (Finset.range p).filter Nat.Prime
let sig := fun a : ℕ → ℝ => ∀ q ∈ P, a q = 1 ∨ a q = -1
let A := fun (a : ℕ → ℝ) (k : ℕ) =>
 ∑ q ∈ P, (a q : ℂ) * Complex.exp (2 * (Real.pi:ℂ) * Complex.I * k * q / p)
let B := fun (a : ℕ → ℝ) (k : ℕ) => (A a k)^2 * (star (A a (2*k)))
let n : ℝ := P.card
let join := fun (S : Finset ℕ) (u w : ℕ → ℝ) (q : ℕ) =>
  if q ∈ S then u q else w q
∀ S : Finset ℕ, S ⊆ P → 1 ≤ S.card → 2*S.card ≤ P.card →
∀ u v, sig u → sig v → (∃ q ∈ S, u q ≠ v q) →
 (∃ b : ℕ, b < p ∧ ∀ q ∈ S, u q ≠ v q → (q+p-b) % p ≤ (p-1)/2) →
∀ a m : ℕ, 1 ≤ a → a+m ≤ p → C*n ≤ (m:ℝ) →
 let allW := (P \ S).powerset
 let w := fun (J : Finset ℕ) (q : ℕ) => if q ∈ J then (1:ℝ) else -1
 let ok := fun J : Finset ℕ => ∀ k ∈ Finset.Ico a (a+m),
   ‖B (join S u (w J)) k - B (join S v (w J)) k‖ ≤ 2/n^3
 ((allW.filter ok).card:ℝ) ≤ (allW.card:ℝ)*Real.exp (-c*n/Real.log n)) := by
  refine ⟨SampleGap.gain, 801, SampleGap.gain_pos, by norm_num, ?_⟩
  obtain ⟨p₀, hs⟩ := Filter.eventually_atTop.1
    ((SampleGap.prime_window.and NatFourier.block_discrepancy).and
      (SampleGap.tendsto_primeCount.eventually SampleGap.last_mile))
  refine ⟨max p₀ 11, le_max_right _ _, ?_⟩
  intro p hp hp' P sig A B n join S hS _ hsize u v hu hv hne hshift a m _ hap hm
    allW w ok
  obtain ⟨⟨hw,hb⟩, hend⟩ := hs p ((le_max_left _ _).trans hp)
  obtain ⟨hn, _, hM, hC, _, _, hd⟩ := hw
  have h3 : 3 < p := lt_of_lt_of_le (by decide : 3 < 11) ((le_max_right _ _).trans hp)
  have hc := hb S hS u v (fun q hq => hu q (hS hq)) (fun q hq => hv q (hS hq))
    hne hshift a
  have hMm : ⌈100 * (p:ℝ) / Real.log n⌉₊ ≤ m := by exact_mod_cast hC.trans hm
  have count (dec : DecidablePred ok) :
      ((@Finset.filter _ ok dec allW).card:ℝ) ≤
        (allW.card:ℝ) * Real.exp (-SampleGap.gain * n / Real.log n) := by
    rw [show dec = fun J => Classical.propDecidable (ok J) from Subsingleton.elim _ _]
    exact FourierContrast.density hp' h3 (Finset.filter_subset _ _) hS hsize hn hap hMm hM
      (Nat.le_ceil _) hd hc ok (fun _ hj => hj) (hend p)
  exact count _
