import Conjectures.TriangleLogSaving.Er04.Progression
import Conjectures.TriangleLogSaving.Er04.Lower
import Conjectures.TriangleLogSaving.Er04.Sieve
import Mathlib.Data.Nat.Cast.Order.Field

/-!
For a fixed colour and an extra left divisor k, the points lie in a
progression of step den x * k * den y.
Even the integer quotient of n by this step dominates the sieve error scale.
The empty product gives H ≥ 1, so the error can be absorbed before using
the logarithmic lower bound for H.
-/

namespace ER4
namespace Fibre
open Finset

lemma one_le_H (T : ℕ) (hT : 1 ≤ T) (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime ∧ 5 ≤ p) : 1 ≤ H P T := by
  have h0 : (∅ : Finset ℕ) ∈ Sieve.family P T :=
    Sieve.mem_family.mpr ⟨empty_subset _, by simpa using hT⟩
  have hn : ∀ D ∈ Sieve.family P T, 0 ≤ Sieve.coeff D := by
    intro D hD
    exact Sieve.coeff_nonneg D fun p hp => (hP p ((Sieve.mem_family.mp hD).1 hp)).2
  rw [← Sieve.sum_coeff]
  simpa only [Sieve.coeff, prod_empty] using Finset.single_le_sum hn h0

lemma quotient_lower {n k : ℕ} (hT : 2 ≤ cut n) {x y : Tag}
    (hx : x ∈ tags (cut n)) (hy : y ∈ tags (cut n)) (hk : 1 ≤ k) (hk2 : k ≤ (cut n)^2) :
    cut n ^ 4 ≤ n / (den x * k * den y) := by
  have ht : 1 ≤ cut n := by omega
  apply (Nat.le_div_iff_mul_le (Nat.mul_pos (Nat.mul_pos (tag_pos hx) hk) (tag_pos hy))).mpr
  calc
    _ ≤ cut n ^ 4 * (cut n ^ 2 * cut n ^ 2 * cut n ^ 2) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul (tag_le ht hx) hk2) (tag_le ht hy))
    _ = cut n ^ 10 := by ring
    _ ≤ cut n ^ 16 := Nat.pow_le_pow_right (by omega) (by decide)
    _ ≤ n := cut_pow n

lemma quotient_upper (n k : ℕ) (x y : Tag) :
    (↑(n / (den x * k * den y)) : ℝ) ≤ (n : ℝ) * (wt x / (k : ℝ) * wt y) := by
  have hw : wt x / (k : ℝ) * wt y = 1 / (↑(den x * k * den y) : ℝ) := by
    simp only [wt, den, Nat.cast_mul, div_eq_mul_inv, mul_inv, one_mul]
  rw [hw, ← mul_div_assoc, mul_one]
  exact Nat.cast_div_le

lemma absorb {T q : ℕ} (hT : 1 ≤ T) (hq : T^4 ≤ q) (c h : ℝ) (hh : 1 ≤ h)
    (hs : c * h^2 ≤ (↑(q+1) : ℝ) * h + 4 * (T : ℝ)^4) :
    c * h ≤ 6 * q := by
  have hq₁ : 1 ≤ q := (one_le_pow₀ hT).trans hq
  have hlen : (↑(q+1) : ℝ) ≤ 2 * (q : ℝ) := by
    exact_mod_cast (by omega : q + 1 ≤ 2 * q)
  have herr : (T : ℝ)^4 ≤ (q : ℝ) * h :=
    le_trans (by exact_mod_cast hq : (T : ℝ)^4 ≤ q)
      (le_mul_of_one_le_right (Nat.cast_nonneg _) hh)
  apply (mul_le_mul_iff_left₀ (zero_lt_one.trans_le hh)).mp
  calc
    _ = c * h^2 := by ring
    _ ≤ (↑(q+1) : ℝ) * h + 4 * (T : ℝ)^4 := hs
    _ ≤ (2 * q) * h + 4 * ((q : ℝ) * h) := by
      have mainTerm := mul_le_mul_of_nonneg_right hlen (zero_le_one.trans hh)
      linarith only [mainTerm, herr]
    _ = 6 * (q : ℝ) * h := by ring

lemma card_H {n k : ℕ} (hT : 2 ≤ cut n) {F : Finset Edge} (hF : ∀ e ∈ F, Fit n e)
    (hne : F.Nonempty) {x y : Tag} (hx : x ∈ tags (cut n)) (hy : y ∈ tags (cut n))
    (hk : 1 ≤ k) (hk2 : k ≤ (cut n)^2)
    (hc : ∀ e ∈ F, col n e = (label x,label y)) (hd : ∀ e ∈ F, den x * k ∣ e.1.1) :
    (F.card : ℝ) * H (primesFor (cut n) n (marks x y)) (cut n) ≤
      6 * ((n : ℝ) * (wt x / (k : ℝ) * wt y)) := by
  let P := primesFor (cut n) n (marks x y)
  have hP : ∀ p ∈ P, p.Prime ∧ 5 ≤ p :=
    fun _ hp => ⟨(mem_filter.mp hp).2.1,(mem_Icc.mp (mem_filter.mp hp).1).1⟩
  have h₁ : 1 ≤ cut n := by omega
  obtain ⟨a,I,hI,heq,hi⟩ := single_progression hF hne hy hc hd
  obtain ⟨e,he⟩ := hne
  have hr := sieve_primes (hF e he) hy (hc e he) (hd e he)
  have hs := sieve_card (cut n) h₁ P hP (den x * k * den y) n a hr
    (n / (den x * k * den y) + 1) I hI hi
  rw [heq]
  exact (absorb h₁ (quotient_lower hT hx hy hk hk2) I.card (H P (cut n))
    (one_le_H _ h₁ P hP) hs).trans (mul_le_mul_of_nonneg_left
      (quotient_upper n k x y) (by norm_num))

end Fibre

theorem fibre_bound (n : ℕ) (B : ℝ) (hT : 2 ≤ cut n) (hB : 1 ≤ B)
    (hs : sigma n (cut n) ≤ B) (F : Finset Edge) (hF : ∀ e ∈ F, Fit n e)
    (x y : Tag) (k : ℕ) (hx : x ∈ tags (cut n)) (hy : y ∈ tags (cut n))
    (hk : 1 ≤ k) (hk2 : k ≤ (cut n)^2)
    (hc : ∀ e ∈ F, col n e = (label x,label y)) (hd : ∀ e ∈ F, den x * k ∣ e.1.1) :
    (F.card : ℝ) * (Real.log (cut n))^2 ≤
      6000000 * B^2 * (n : ℝ) * (wt x / (k : ℝ) * wt y) := by
  rcases F.eq_empty_or_nonempty with h | hne
  · rw [h, Finset.card_empty, Nat.cast_zero, zero_mul]
    unfold wt
    positivity
  let P := primesFor (cut n) n (marks x y)
  have hlog := lower_H (cut n) n (marks x y) B hT (marks_size x y) hB hs
  calc
    _ ≤ (F.card : ℝ) * (1000000 * B^2 * H P (cut n)) :=
      mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg _)
    _ = 1000000 * B^2 * ((F.card : ℝ) * H P (cut n)) := by ring
    _ ≤ 1000000 * B^2 * (6 * ((n : ℝ) * (wt x / (k : ℝ) * wt y))) :=
      mul_le_mul_of_nonneg_left (Fibre.card_H hT hF hne hx hy hk hk2 hc hd) (by positivity)
    _ = _ := by ring

end ER4
