import Mathlib
import Conjectures.TriangleLogSaving.Wc04.Interpolation
import Conjectures.TriangleLogSaving.Wc04.Sampling

/-!
# A block of Fourier discrepancies

Translate just the differing positions into the prescribed half period,
then move the smallest exponent to zero. This costs a common unit phase.
The resulting sparse exponential sum meets the hypotheses of the arc estimate.
-/

namespace NatFourier

open Finset Filter
open scoped Classical

private lemma rotation_lift {b p q : ℕ} (hb : b < p) (hq : q < p) :
    b + (q + p - b) % p = q ∨ b + (q + p - b) % p = q + p := by
  by_cases h : q < b
  · right
    rw [Nat.mod_eq_of_lt (by omega : q + p - b < p)]
    omega
  · left
    rw [show q + p - b = q - b + p by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega : q - b < p)]
    omega

private lemma sign_difference {x y : ℝ} (hx : x = 1 ∨ x = -1)
    (hy : y = 1 ∨ y = -1) (hne : x ≠ y) :
    ‖((x : ℂ) - y) / 2‖ = 1 := by
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> norm_num at *

/-- Reindex a nonzero difference of two sign tables supported in a common
cyclic half period. The translation is independent of frequency. -/
theorem shifted_support {S : Finset ℕ} {p b : ℕ} {u v : ℕ → ℝ}
    (hS : S ⊆ range p) (hu : ∀ q ∈ S, u q = 1 ∨ u q = -1)
    (hv : ∀ q ∈ S, v q = 1 ∨ v q = -1) (hne : ∃ q ∈ S, u q ≠ v q)
    (hb : b < p) (hrot : ∀ q ∈ S, u q ≠ v q → (q + p - b) % p ≤ (p - 1) / 2) :
    ∃ (T : Finset ℕ) (c : ℕ → ℂ), 0 ∈ T ∧ T.card ≤ S.card ∧
      (∀ j ∈ T, j ≤ (p - 1) / 2) ∧ (∀ j ∈ T, ‖c j‖ = 1) ∧
      ∀ k : ℕ, ‖∑ q ∈ S, ((u q : ℂ) - v q) * χ p k q‖ =
        2 * ‖∑ j ∈ T, c j * χ p k j‖ := by
  let D := S.filter fun q => u q ≠ v q
  let r := fun q : ℕ => (q + p - b) % p
  have hD : D.Nonempty := by
    obtain ⟨q, hq, huq⟩ := hne
    exact ⟨q, mem_filter.mpr ⟨hq, huq⟩⟩
  obtain ⟨q₀, h₀, hmin⟩ := D.exists_min_image r hD
  let j := fun q => r q - r q₀
  let m := b + r q₀
  let back := fun i => (m + i) % p
  let c := fun i => ((u (back i) : ℂ) - v (back i)) / 2
  have hq' (q) (hq : q ∈ D) : q < p := mem_range.mp (hS (mem_filter.mp hq).1)
  have hshift (q) (hq : q ∈ D) : m + j q = q ∨ m + j q = q + p := by
    rw [show m + j q = b + r q by
      unfold m j
      rw [add_assoc, Nat.add_sub_of_le (hmin q hq)]]
    exact rotation_lift hb (hq' q hq)
  have hback (q) (hq : q ∈ D) : back (j q) = q := by
    unfold back
    rcases hshift q hq with h | h
    · rw [h, Nat.mod_eq_of_lt (hq' q hq)]
    · rw [h, Nat.add_mod_right, Nat.mod_eq_of_lt (hq' q hq)]
  have hinj : Set.InjOn j D := by
    intro q hq q' hq' he
    exact (hback _ hq).symm.trans ((congrArg back he).trans (hback _ hq'))
  refine ⟨D.image j, c, mem_image.mpr ⟨q₀, h₀, Nat.sub_self _⟩,
    card_image_le.trans (card_filter_le _ _), ?_, ?_, ?_⟩
  · intro i hi
    obtain ⟨q, hq, rfl⟩ := mem_image.mp hi
    obtain ⟨hs, huq⟩ := mem_filter.mp hq
    exact (Nat.sub_le _ _).trans (hrot q hs huq)
  · intro i hi
    obtain ⟨q, hq, rfl⟩ := mem_image.mp hi
    unfold c
    rw [hback q hq]
    obtain ⟨hs, huq⟩ := mem_filter.mp hq
    exact sign_difference (hu q hs) (hv q hs) huq
  · intro k
    have hsum : (∑ q ∈ S, ((u q : ℂ) - v q) * χ p k q) =
        2 * χ p k m * ∑ i ∈ D.image j, c i * χ p k i := by
      calc
        _ = ∑ q ∈ D, ((u q : ℂ) - v q) * χ p k q := by
          symm
          refine sum_subset (filter_subset _ _) ?_
          intro q hq hnot
          have he : u q = v q := by
            by_contra h
            exact hnot (mem_filter.mpr ⟨hq, h⟩)
          simp [he]
        _ = _ := by
          rw [sum_image hinj, mul_sum]
          apply sum_congr rfl
          intro q hq
          have hphase : χ p k m * χ p k (j q) = χ p k q := by
            rw [← χ_add_right]
            rcases hshift q hq with h | h
            · rw [h]
            · rw [h, χ_add_period p k q (by omega)]
          unfold c
          rw [hback q hq, ← hphase]
          ring
    rw [hsum, norm_mul, norm_mul, norm_χ, Complex.norm_ofNat, mul_one]

private lemma norm_integer_sample (T : Finset ℕ) (c : ℕ → ℂ) (p d k : ℕ) :
    ‖SparseArc.f T c p d k‖ = ‖∑ j ∈ T, c j * χ p k j‖ := by
  rw [SparseArc.norm_f_eq_Q, SparseArc.Q]
  congr 1
  refine sum_congr rfl fun j _ => ?_
  rw [← Complex.exp_nat_mul, χ]
  congr 2
  push_cast
  ring

/-- For every sufficiently large cutoff and every half-period support of
sign differences, a millionth of any block of the prescribed length has
Fourier discrepancy strictly above the indicated threshold. -/
theorem block_discrepancy :
    ∀ᶠ p : ℕ in atTop,
      let n := SampleGap.primeCount p
      let M := ⌈100 * (p : ℝ) / Real.log n⌉₊
      ∀ S ⊆ (range p).filter Nat.Prime, ∀ u v : ℕ → ℝ,
        (∀ q ∈ S, u q = 1 ∨ u q = -1) →
        (∀ q ∈ S, v q = 1 ∨ v q = -1) →
        (∃ q ∈ S, u q ≠ v q) →
        (∃ b : ℕ, b < p ∧ ∀ q ∈ S, u q ≠ v q → (q + p - b) % p ≤ (p - 1) / 2) →
        ∀ a : ℕ, M ≤ 1000000 * ((Ico a (a + M)).filter fun k =>
          2 / n ^ 2 < ‖∑ q ∈ S, ((u q : ℂ) - v q) * χ p k q‖).card := by
  filter_upwards [SampleGap.prime_window, eventually_gt_atTop (0 : ℕ),
    SampleGap.tendsto_primeCount.eventually SampleGap.eventual_scale] with p hw hp hbound
  intro n M S hS u v hu hv hne hshift a
  obtain ⟨b, hb, hrot⟩ := hshift
  obtain ⟨T, c, h₀, hcard, hT, hc, hphase⟩ :=
    shifted_support (hS.trans (filter_subset _ _)) hu hv hne hb hrot
  let d := (p - 1) / 2
  let N := ⌈5 * Real.log n⌉₊
  let β := Real.pi * M / (p : ℝ)
  let x₀ := (a : ℝ) + M / 2
  have hcount := hcard.trans (card_le_card hS)
  have hd : 2 * d ≤ p := by unfold d; omega
  obtain ⟨hn, htrim, hM, _, hβ, hscale, _⟩ := hw
  obtain ⟨hbudget, hscalar⟩ := hbound
  have hM' : 0 < M := hM
  have htrim' : 10 * N ≤ M := by
    change 100 * N ≤ M at htrim
    omega
  have hparam (x : ℝ) :
      ‖SparseArc.f T c p d x‖ =
        ‖SparseArc.R T c p x₀ (Complex.exp (Complex.I * ↑(2 * β / M * (x - a - M / 2) : ℝ)))‖ := by
    rw [SparseArc.norm_f_eq_R T c p d x₀ x]
    rw [show 2 * β / M * (x - a - M / 2) = 2 * Real.pi / p * (x - x₀) by
      unfold β x₀
      field_simp
      ring]
  have hs := ArcCells.many_samples (N := N) (β := β) (n := n)
    hM' htrim' hbudget rfl (by change 23 ≤ n at hn; linarith) (by unfold β; positivity)
    hβ hscale (SparseArc.differentiable_R T c p x₀).differentiableOn
    (SparseArc.norm_R_quarter h₀ hc p x₀)
    (SparseArc.norm_R_disk hc p x₀) (SparseArc.norm_R_circle hc hcount p x₀)
    (SparseArc.contDiff_f T c p d)
    (SparseArc.norm_iteratedDeriv_f hc hcount hp hd hT _) hparam hscalar
  refine hs.trans (Nat.mul_le_mul_left _ (card_le_card ?_))
  intro k hk
  obtain ⟨hk, hlarge⟩ := mem_filter.mp hk
  refine mem_filter.mpr ⟨hk, ?_⟩
  rw [hphase k, ← norm_integer_sample T c p d k,
    show 2 / n ^ 2 = 2 * (1 / n ^ 2) by ring]
  exact mul_lt_mul_of_pos_left hlarge (by norm_num)

end NatFourier
