import Conjectures.Cuts.Refute83f75f7afe95f46d71f2e4df.FreqCount
import Conjectures.Cuts.Refute83f75f7afe95f46d71f2e4df.FreqProg

open Finset
open scoped BigOperators ComplexConjugate

noncomputable section
namespace EG02

variable {P : ℕ} [Fact P.Prime]

namespace Freq
open scoped Classical

private theorem prog_batch (D : Finset ℕ) (i : ZMod P) (hi : i ≠ 0) (Q T B E M : ℕ)
    (hQ : 0 < Q) (hT : 2 ≤ T) (hB : 2*B ≤ Q) (hE : 9*Q ≤ E*T)
    (hd : ∀ b ∈ D, 0 < b ∧ b ≤ B ∧ ∀ p : ℕ, p.Prime → p ∣ b → T ≤ p)
    (hM : ∀ b ∈ D, (P-1)/b ≤ M) :
    ‖∑ b ∈ D, prog i b‖ ≤ ((B*T+E*M : ℕ) : ℝ) := by
  have hc : D.card ≤ B := by
    have hs : D ⊆ Icc 1 B := fun b hb => mem_Icc.mpr ⟨(hd b hb).1,(hd b hb).2.1⟩
    simpa using card_le_card hs
  refine (norm_sum_le _ _).trans ?_
  obtain ⟨a,q,hq,hq',ha,hap⟩ := approximate i Q hQ
  by_cases h : q = 1
  · subst q
    let t : ℤ := (i.val : ℤ) - a*P
    have ht : (t : ZMod P) = i := by
      simp [t]
    have ht' : |t| * (Q : ℤ) ≤ P := by simpa [t] using hap
    have hsmall (b : ℕ) (hb : b ∈ D) : ‖prog i b‖ ≤ (T : ℝ) := by
      refine (prog_small i hi b (hd b hb).1 t ht ?_).trans (by exact_mod_cast hT)
      refine le_trans (mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)) ht'
      exact_mod_cast (Nat.mul_le_mul_left 2 (hd b hb).2.1).trans hB
    refine (sum_le_sum hsmall).trans ?_
    rw [sum_const, nsmul_eq_mul]
    exact_mod_cast (Nat.mul_le_mul_right T hc).trans (Nat.le_add_right _ (E*M))
  have ht : 0 < T := by omega
  have he := card_close D i a q Q T B (by omega) hq' ha hap hB ht hd
  have hcount : (D.filter (close i T)).card ≤ E :=
    (Nat.le_of_mul_le_mul_right (he.trans hE) ht)
  have hterm (b : ℕ) (hb : b ∈ D) :
      ‖prog i b‖ ≤ (T : ℝ) + if close i T b then (M : ℝ) else 0 := by
    by_cases hclose : close i T b
    · rw [ite_eq_left hclose]
      exact (prog_trivial i b).trans ((Nat.cast_le.mpr (hM b hb)).trans
        (le_add_of_nonneg_left (by positivity)))
    rw [ite_eq_right hclose, add_zero]
    exact prog_far i T b ht hclose
  refine (sum_le_sum hterm).trans ?_
  rw [sum_add_distrib, ← sum_filter, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul]
  exact_mod_cast Nat.add_le_add (Nat.mul_le_mul_right T hc) (Nat.mul_le_mul_right M hcount)

private theorem budget_factor {y p m n : ℕ} (hp : 100*y^m < p) (hy : 1 ≤ y)
    (hn : n ≤ m) : 1801*y^n ≤ 1000*p := by
  have h := Nat.pow_le_pow_right hy hn
  omega

private theorem prime_lower {y p m n : ℕ} (hp : y^m < p) (hy : 1 ≤ y)
    (hn : n ≤ m) : y^n ≤ p := (Nat.pow_le_pow_right hy hn).trans hp.le

private theorem room (y m n : ℕ) (hy : 2 ≤ y^4) (hm : m = 4+n) : 2*y^n ≤ y^m := by
  rw [hm, pow_add]
  exact Nat.mul_le_mul_right _ hy

private theorem total_budget (Y P : ℕ) (hy : 1 ≤ Y) (hp : 100*Y^2000 < P) :
    (Y^1984*Y^14+(9*Y^1974)*(200*Y^24))*Y ≤ 1000*P := by
  calc
    _ = 1801 * Y^1999 := by ring
    _ ≤ _ := budget_factor hp hy (by decide)

end Freq

theorem coeff_center_mults (Y : ℕ) (D : Finset ℕ) (hY : 200 ≤ Y)
    (hP : 100 * Y^2000 < P) (hP' : P ≤ 200 * Y^2000)
    (hd : ∀ b ∈ D, Y^1976 < b ∧ b ≤ Y^1984 ∧
      ∀ p : ℕ, p.Prime → p ∣ b → Y^500 < p) (i : ZMod P) :
    ‖coeff (fun x : ZMod P => mults D x - (𝔼 t : ZMod P, mults D t)) i‖ ≤ 1000/(Y : ℝ) := by
  have hpos : 0 < Y := by omega
  have hR : 0 < (Y : ℝ) := Nat.cast_pos.mpr hpos
  have hp : 0 < (P : ℝ) := by exact_mod_cast (Fact.out : Nat.Prime P).pos
  have hb (b : ℕ) (hh : b ∈ D) : 0 < b := lt_trans (pow_pos hpos _) (hd b hh).1
  by_cases hi : i = 0
  · subst i
    rw [Freq.center_zero, norm_zero]
    positivity
  rw [Freq.center_as_sum D hb i hi, norm_div, Complex.norm_natCast,
    div_le_div_iff₀ hp hR]
  have ht (j : ℕ) (hj : 1 ≤ j) : 2 ≤ Y^j :=
    (show 2 ≤ Y by omega).trans (by simpa using Nat.pow_le_pow_right hpos hj)
  have hB : 2*Y^1984 ≤ Y^1988 :=
    Freq.room Y 1988 1984 (ht 4 (by decide)) (by decide)
  have hE : 9*Y^1988 ≤ 9*Y^1974*Y^14 := by
    rw [mul_assoc, ← pow_add]
  have hM (b : ℕ) (hh : b ∈ D) : (P-1)/b ≤ 200*Y^24 := by
    apply Nat.le_of_mul_le_mul_right _ (hb b hh)
    calc
      _ ≤ P-1 := Nat.div_mul_le_self _ _
      _ ≤ 200*Y^2000 := (Nat.sub_le P 1).trans hP'
      _ = (200*Y^24)*Y^1976 := by rw [mul_assoc, ← pow_add]
      _ ≤ _ := Nat.mul_le_mul_left _ (hd b hh).1.le
  have hd' (b : ℕ) (hh : b ∈ D) :
      0 < b ∧ b ≤ Y^1984 ∧ ∀ p : ℕ, p.Prime → p ∣ b → Y^14 ≤ p := by
    refine ⟨hb b hh, (hd b hh).2.1, fun p hp' hpb => ?_⟩
    exact Freq.prime_lower ((hd b hh).2.2 p hp' hpb) hpos (by decide)
  have hs := Freq.prog_batch D (-i) (neg_ne_zero.mpr hi) (Y^1988) (Y^14) (Y^1984)
    (9*Y^1974) (200*Y^24) (pow_pos hpos _) (ht _ (by decide)) hB hE hd' hM
  refine (mul_le_mul_of_nonneg_right hs hR.le).trans ?_
  exact_mod_cast Freq.total_budget Y P hpos hP

end EG02
