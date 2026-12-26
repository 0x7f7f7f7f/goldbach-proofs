import Mathlib

/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

/- Finite averaging over independent selections. No limit or measure
   assumptions are imposed on scores, and indices may be empty. -/
noncomputable section
namespace Conjectures.Bsd.ClosureErArithmeticRoot.G2BV

section Mean
variable {Ω : Type} [Fintype Ω]

def avg (v : Ω → ℝ) : ℝ := (∑ f, v f) / (Fintype.card Ω : ℝ)

theorem avg_const [Nonempty Ω] (x : ℝ) : avg (fun _ : Ω => x) = x := by
  have h : (Fintype.card Ω : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [avg, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_div_cancel_left₀ _ h]

theorem avg_mono {u v : Ω → ℝ} (h : ∀ f, u f ≤ v f) : avg u ≤ avg v :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum fun f _ => h f) (by positivity)

theorem avg_add (u v : Ω → ℝ) :
    avg (fun f => u f + v f) = avg u + avg v := by
  rw [avg, Finset.sum_add_distrib, add_div, avg, avg]

theorem avg_sub (u v : Ω → ℝ) :
    avg (fun f => u f - v f) = avg u - avg v := by
  rw [avg, Finset.sum_sub_distrib, sub_div, avg, avg]

theorem avg_smul (c : ℝ) (u : Ω → ℝ) :
    avg (fun f => c * u f) = c * avg u := by
  rw [avg, ← Finset.mul_sum, mul_div_assoc, avg]

theorem avg_mul (u : Ω → ℝ) (c : ℝ) :
    avg (fun f => u f * c) = avg u * c := by
  rw [avg, ← Finset.sum_mul, avg, div_mul_eq_mul_div]

theorem avg_sum {J : Type} [Fintype J] (u : Ω → J → ℝ) :
    avg (fun f => ∑ j, u f j) = ∑ j, avg (fun f => u f j) := by
  unfold avg
  rw [Finset.sum_comm, Finset.sum_div]

end Mean

section Pick
variable {A : Type} [Fintype A] [DecidableEq A] {n : ℕ} [NeZero n]

def pick (f : A → Fin n) (i : A) : ℝ := if f i = 0 then n else 0

theorem avg_pick_mul (i : A) (v : (A → Fin n) → ℝ)
    (hv : ∀ f g, (∀ j, j ≠ i → f j = g j) → v f = v g) :
    avg (fun f => pick f i * v f) = avg v := by
  let s (a : Fin n) := ∑ f : A → Fin n, if f i = a then v f else 0
  have hs (a : Fin n) : s a = s 0 := by
    let e : Equiv.Perm (A → Fin n) := Equiv.piCongrRight
      (fun j => if j = i then Equiv.swap a 0 else Equiv.refl (Fin n))
    refine Fintype.sum_equiv e _ _ fun f => ?_
    have hvf : v f = v (e f) := hv f _ (by
      intro j ne
      change f j = (if j = i then Equiv.swap a 0 else Equiv.refl (Fin n)) (f j)
      rw [if_neg ne]
      rfl)
    have he : e f i = 0 ↔ f i = a := by
      change (if i = i then Equiv.swap a 0 else Equiv.refl (Fin n)) (f i) = 0 ↔ _
      rw [if_pos rfl, ← Equiv.eq_symm_apply]
      simp
    simp only [he, hvf]
  have all : (∑ f, v f) = (n : ℝ) * s 0 := by
    calc
      _ = ∑ a : Fin n, s a := by
        unfold s
        rw [Finset.sum_comm]
        simp
      _ = _ := by simp_rw [hs]; simp
  unfold avg pick
  simp only [ite_mul, zero_mul]
  rw [all]
  congr 1
  unfold s
  rw [Finset.mul_sum]
  simp only [mul_ite, mul_zero]

theorem avg_pick (i : A) : avg (fun f : A → Fin n => pick f i) = 1 := by
  simpa only [mul_one, avg_const] using
    (avg_pick_mul i (fun _ : A → Fin n => (1 : ℝ)) (fun _ _ _ => rfl))

theorem avg_pair (i j : A) (ne : j ≠ i) :
    avg (fun f : A → Fin n => pick f i * pick f j) = 1 :=
  (avg_pick_mul i (fun f : A → Fin n => pick f j)
    (by intro f g h; unfold pick; rw [h j ne])).trans (avg_pick _)

theorem avg_square (i : A) :
    avg (fun f : A → Fin n => pick f i * pick f i) = (n : ℝ) := by
  have eq (f : A → Fin n) : pick f i * pick f i = (n : ℝ) * pick f i := by
    unfold pick
    split <;> simp
  simp_rw [eq]
  rw [avg_smul, avg_pick, mul_one]

/-- Exact diagonal correction for a product of two sums. -/
theorem avg_product (p q : A → ℝ) :
    avg (fun f : A → Fin n => (∑ i, pick f i * p i) * (∑ j, pick f j * q j)) =
      (∑ i, p i) * (∑ j, q j) + ((n : ℝ) - 1) * ∑ i, p i * q i := by
  have cell (i j : A) :
      avg (fun f : A → Fin n => pick f i * p i * (pick f j * q j)) =
        p i * q j + (if j = i then ((n : ℝ) - 1) * (p i * q i) else 0) := by
    simp_rw [mul_mul_mul_comm (pick _ i) (p i) (pick _ j) (q j)]
    rw [avg_mul]
    by_cases e : j = i
    · subst j
      rw [avg_square, if_pos rfl]
      ring
    · rw [avg_pair _ _ e, if_neg e, one_mul, add_zero]
  simp_rw [Finset.sum_mul, Finset.mul_sum, avg_sum, cell, Finset.sum_add_distrib]
  simp

end Pick

end Conjectures.Bsd.ClosureErArithmeticRoot.G2BV
