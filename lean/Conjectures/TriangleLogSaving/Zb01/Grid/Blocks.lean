import Conjectures.TriangleLogSaving.Zb01.Basic

/- Keep the multiplicities in the factors, even at coinciding phases. -/
noncomputable section
open Polynomial
namespace ZeroWindow.Grid

variable {δ : ℝ}

lemma match_power {P Q : ℂ[X]} (h : Matched δ 1 P Q) (k : ℕ) :
    Matched δ k (P^k) (Q^k) := by
  induction k with
  | zero =>
    rw [pow_zero, pow_zero]
    exact Matched.one
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact ih.mul h

lemma match_product {ι : Type*} (s : Finset ι) (r : ι → ℕ) (P Q : ι → ℂ[X])
    (h : ∀ i ∈ s, Matched δ (r i) (P i) (Q i)) :
    Matched δ (∑ i ∈ s, r i) (∏ i ∈ s, P i) (∏ i ∈ s, Q i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty, Finset.prod_empty]
    exact Matched.one
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha, Finset.prod_insert ha]
    exact (h a (Finset.mem_insert_self _ _)).mul
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

/- The unused slots keep their original root. -/
def padded (B : Finset ℝ) (h : ℝ) (p : ℕ) (sign : ℝ → ℝ) (v : ℂ) : ℂ[X] :=
  (X - C v)^(p - ∑ y ∈ B, mu y) * ∏ y ∈ B, factor h (sign y) ^ mu y

lemma padded_match (B : Finset ℝ) (h : ℝ) (p : ℕ) (sign : ℝ → ℝ) (v : ℂ)
    (hδ : 0 ≤ δ) (hv : ‖v‖ = 1) (hc : (∑ y ∈ B, mu y) ≤ p)
    (he : ∀ y ∈ B, ‖phase (sign y) (-h) - v‖ ≤ δ) :
    Matched δ p (padded B h p sign v) ((X - C v)^p) := by
  have hroot (y : ℝ) (hy : y ∈ B) :
      Matched δ 1 (factor h (sign y)) (X - C v) :=
    Matched.root (Complex.norm_exp_I_mul_ofReal _) hv (he y hy)
  have hsame : Matched δ 1 (X - C v) (X - C v) :=
    Matched.root hv hv (by simpa only [sub_self, norm_zero] using hδ)
  have hprod := match_product B mu (fun y => factor h (sign y) ^ mu y)
    (fun y => (X - C v) ^ mu y) (fun y hy => match_power (hroot y hy) (mu y))
  rw [Finset.prod_pow_eq_pow_sum] at hprod
  have hm := (match_power hsame (p - ∑ y ∈ B, mu y)).mul hprod
  rw [← pow_add, Nat.sub_add_cancel hc] at hm
  exact hm

lemma padded_dvd {B : Finset ℝ} {y : ℝ} (hy : y ∈ B) (h : ℝ) (p : ℕ)
    (sign : ℝ → ℝ) (v : ℂ) :
    factor h (sign y)^mu y ∣ padded B h p sign v := by
  exact (Finset.dvd_prod_of_mem (fun u => factor h (sign u)^mu u) hy).trans
    (dvd_mul_left _ _)

end ZeroWindow.Grid
