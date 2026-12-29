import Conjectures.TriangleLogSaving.Ec03.FreqCount
import Conjectures.TriangleLogSaving.Ec03.FreqProg

open Finset
open scoped BigOperators ComplexConjugate

noncomputable section
namespace EC03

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

private theorem modulus_room {R X : ℕ} (hRX : R^8 ∣ X) :
    X / R^8 * R^8 = X ∧ (X / R^8) * R^3 = X / R^5 := by
  have h₁ := Nat.div_mul_cancel hRX
  refine ⟨h₁,?_⟩
  by_cases h : R = 0
  · simp [h]
  apply Nat.eq_of_mul_eq_mul_right (by positivity : 0 < R^5)
  rw [mul_assoc, ← pow_add, show 3+5=8 by decide, h₁,
    Nat.div_mul_cancel ((pow_dvd_pow R (by decide : 5 ≤ 8)).trans hRX)]

private theorem prog_total {X P R : ℕ} (hRX : R^8 ∣ X) (hP : 100 * X < P) :
    (X/R^5*R^3 + 18*(X/R^8)*(200*R^6))*R^2 ≤ 37*P := by
  obtain ⟨he,hf⟩ := modulus_room hRX
  rw [← hf, show (X/R^8*R^3*R^3 + 18*(X/R^8)*(200*R^6))*R^2 =
    3601*(X/R^8*R^8) by ring, he]
  omega

end Freq

theorem coeff_center_mults {X R : ℕ} (D : Finset ℕ) (hR : 2 ≤ R) (hRX : R^8 ∣ X)
    (hP : 100 * X < P) (hP' : P ≤ 200 * X) (hX : 0 < X)
    (hd : ∀ m ∈ D, X < m * R^6 ∧ m * R^5 ≤ X ∧ ∀ p : ℕ, p.Prime → p ∣ m → R^3 ≤ p)
    (i : ZMod P) :
    ‖coeff (fun x : ZMod P => mults D x - (𝔼 t : ZMod P, mults D t)) i‖ ≤ 37/(R:ℝ)^2 := by
  have hr : 0 < R := by omega
  have hp : 0 < (P : ℝ) := by exact_mod_cast (Fact.out : Nat.Prime P).pos
  have hb (m : ℕ) (hm : m ∈ D) : 0 < m :=
    Nat.pos_of_mul_pos_right (hX.trans (hd m hm).1)
  by_cases hi : i = 0
  · subst i
    rw [Freq.center_zero, norm_zero]
    positivity
  rw [Freq.center_as_sum D hb i hi, norm_div, Complex.norm_natCast,
    div_le_div_iff₀ hp (by positivity : (0 : ℝ) < (R:ℝ)^2)]
  have hB : 0 < X / R^5 := Nat.div_pos
    (Nat.le_of_dvd hX ((pow_dvd_pow R (by decide : 5 ≤ 8)).trans hRX)) (by positivity)
  have hE : 9*(2*(X/R^5)) ≤ 18*(X/R^8)*R^3 := by
    rw [mul_assoc 18, (Freq.modulus_room hRX).2]
    omega
  have hM (m : ℕ) (hm : m ∈ D) : (P-1)/m ≤ 200*R^6 := by
    apply Nat.le_of_mul_le_mul_right _ (hb m hm)
    calc
      _ ≤ P-1 := Nat.div_mul_le_self _ _
      _ ≤ 200*X := (Nat.sub_le P 1).trans hP'
      _ ≤ 200*(m*R^6) := Nat.mul_le_mul_left 200 (hd m hm).1.le
      _ = _ := by ring
  have hd' (m : ℕ) (hm : m ∈ D) :
      0 < m ∧ m ≤ X/R^5 ∧ ∀ p : ℕ, p.Prime → p ∣ m → R^3 ≤ p :=
    ⟨hb m hm, (Nat.le_div_iff_mul_le (by positivity)).mpr (hd m hm).2.1, (hd m hm).2.2⟩
  have hs := Freq.prog_batch D (-i) (neg_ne_zero.mpr hi) (2*(X/R^5)) (R^3) (X/R^5)
    (18*(X/R^8)) (200*R^6) (by positivity) (hR.trans (Nat.le_self_pow (by decide) _))
    le_rfl hE hd' hM
  refine (mul_le_mul_of_nonneg_right hs (sq_nonneg _)).trans ?_
  exact_mod_cast Freq.prog_total hRX hP

end EC03
