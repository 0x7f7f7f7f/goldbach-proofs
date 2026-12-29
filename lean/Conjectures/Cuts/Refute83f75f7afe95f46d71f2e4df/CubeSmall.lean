import Conjectures.Cuts.Refute83f75f7afe95f46d71f2e4df.Base
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

open Finset

noncomputable section
namespace EG02
namespace Cube

variable {P : ℕ} [Fact P.Prime]

/-- The short factors all have two different large prime factors. -/
def Family (Y d : ℕ) (D : Finset ℕ) : Prop :=
  ∀ t ∈ D, d < 2*t ∧ t ≤ d ∧
    ∃ i j : ℕ, i.Prime ∧ j.Prime ∧ Y^52 < i ∧ i < j ∧ t = i*j

theorem Family.pos {Y d t : ℕ} {D : Finset ℕ} (h : Family Y d D)
    (ht : t ∈ D) : 0 < t := by
  have := (h t ht).1
  omega

theorem Family.card_le {Y d : ℕ} {D : Finset ℕ} (h : Family Y d D) : D.card ≤ d := by
  have hi : D ⊆ Icc 1 d := fun t ht => mem_Icc.mpr ⟨h.pos ht, (h t ht).2.1⟩
  simpa [Nat.card_Icc] using card_le_card hi

/-- A representative of this size has fewer than forty primes above the cutoff. -/
theorem large_count {Y m k : ℕ} (hk : k ≤ 2010) (hY : 2 ≤ Y) (hm : 0 < m) (h : m ≤ Y^k) :
    (m.primeFactors.filter (fun p => Y^52 < p)).card ≤ 40 := by
  let A := m.primeFactors.filter fun p => Y^52 < p
  have ha : A ⊆ m.primeFactors := filter_subset _ _
  have he : Y^(52 * A.card) ≤ m := calc
    Y^(52 * A.card) = ∏ _p ∈ A, Y^52 := by rw [prod_const, pow_mul]
    _ ≤ ∏ p ∈ A, p := prod_le_prod fun _ hp => (mem_filter.mp hp).2.le
    _ ≤ m := Nat.le_of_dvd hm ((prod_dvd_prod_of_subset A m.primeFactors id ha).trans
      (Nat.prod_primeFactors_dvd m))
  change A.card ≤ 40
  by_contra! hc
  have hlt := Nat.pow_lt_pow_right (show 1 < Y by omega) (show k < 52 * A.card by omega)
  have hb : Y^(52 * A.card) ≤ Y^k := Nat.le_trans he h
  exact Nat.not_lt_of_ge hb hlt

theorem mults_le {Y d : ℕ} {D : Finset ℕ}
    (hY : 2 ≤ Y) (hP : P ≤ Y^2010) (h : Family Y d D) (x : ZMod P) :
    mults D x ≤ 1600 := by
  by_cases he : x.val = 0
  · simp [mults, he]
  let A := x.val.primeFactors.filter fun p => Y^52 < p
  have ha : A.card ≤ 40 := large_count (k := 2010) le_rfl hY (Nat.pos_of_ne_zero he) (x.val_lt.le.trans hP)
  let B := D.filter fun t => x.val ≠ 0 ∧ t ∣ x.val
  have hi : B ⊆ (A ×ˢ A).image (fun z => z.1 * z.2) := by
    intro t ht
    obtain ⟨htD, _, htX⟩ := mem_filter.mp ht
    obtain ⟨_, _, i, j, hpi, hpj, hi, hj, rfl⟩ := h t htD
    have h1 : i ∈ A := mem_filter.mpr
      ⟨hpi.mem_primeFactors ((dvd_mul_right i j).trans htX) he, hi⟩
    have h2 : j ∈ A := mem_filter.mpr
      ⟨hpj.mem_primeFactors ((dvd_mul_left j i).trans htX) he, hi.trans hj⟩
    exact mem_image.mpr ⟨(i,j), mem_product.mpr ⟨h1,h2⟩, rfl⟩
  have hb : B.card ≤ 1600 := calc
    B.card ≤ (A ×ˢ A).card := (card_le_card hi).trans card_image_le
    _ ≤ 40 * 40 := by rw [card_product]; exact Nat.mul_le_mul ha ha
  have heq : mults D x = B.card := by simp [mults, B]
  rw [heq]
  exact_mod_cast hb

end Cube

theorem nu_le (Y d : ℕ) (D : Finset ℕ) {P : ℕ} [Fact P.Prime]
    (hY : 2 ≤ Y) (hP : P ≤ Y^2010)
    (hD : ∀ t ∈ D, d < 2*t ∧ t ≤ d ∧
      ∃ i j : ℕ, i.Prime ∧ j.Prime ∧ Y^52 < i ∧ i < j ∧ t = i*j)
    (hm : 0 < mass D) (x : ZMod P) : nu D x ≤ 1600 * (mass D)⁻¹ := by
  rw [nu, div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_right (Cube.mults_le hY hP hD x) (by positivity)

end EG02
