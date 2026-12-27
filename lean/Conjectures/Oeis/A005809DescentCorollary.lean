import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Inductions
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity

open Finset Polynomial

namespace BlockPrime

noncomputable def F (p : ℕ) : ℤ[X] := ∏ i ∈ range (p-1), (X + C ((i:ℤ)+1))

theorem eval_neg {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    (F p).eval (-(p:ℤ)) = (F p).eval 0 := by
  have he : Even (p-1) := Nat.Odd.sub_odd (hp.odd_of_ne_two (by omega)) (by decide : Odd (1:ℕ))
  simp only [F, eval_prod, eval_add, eval_X, eval_C, zero_add]
  rw [← prod_range_reflect (fun j : ℕ => (j:ℤ)+1) (p-1)]
  calc
    _ = ∏ j ∈ range (p-1), -(((↑(p-1-1-j : ℕ)):ℤ)+1) := by
      apply prod_congr rfl
      intro j hj
      rw [mem_range] at hj
      omega
    _ = ∏ j ∈ range (p-1), (-1:ℤ)*(((↑(p-1-1-j : ℕ)):ℤ)+1) := by
      apply prod_congr rfl
      intros
      simp
    _ = _ := by
      rw [prod_mul_distrib, prod_const, card_range, he.neg_one_pow, one_mul]

theorem coeff_two {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    (p:ℤ) ∣ (F p).coeff 2 := by
  have : Fact (Nat.Prime p) := ⟨hp⟩
  let G := (F p).map (Int.castRingHom (ZMod p))
  have hG : G = ∏ i ∈ range (p-1), (X+C ((i:ZMod p)+1)) := by
    simp [G,F,Polynomial.map_prod]
  have hd : G.natDegree ≤ p-1 := by
    rw [hG]
    apply le_trans
    · apply natDegree_prod_le
    simp only [natDegree_X_add_C, sum_const, card_range, smul_eq_mul, mul_one, le_refl]
  have hf : G = C (G.eval 0) * (1-X^(p-1)) := by
    apply eq_of_natDegree_lt_card_of_eval_eq _ _ (Function.injective_id (α := ZMod p))
    · intro x
      change G.eval x = _
      by_cases hx : x = 0
      · subst x
        simp [show p-1 ≠ 0 by omega]
      change _ = eval x _
      rw [eval_mul, eval_C, eval_sub, eval_one, eval_pow, eval_X,
        ZMod.pow_card_sub_one_eq_one hx, sub_self, mul_zero, hG, eval_prod]
      have hpos : 0 < (-x).val := Nat.pos_of_ne_zero (by
        intro h
        apply hx
        simpa [h] using (ZMod.natCast_zmod_val (-x)).symm)
      have hlt := ZMod.val_lt (-x)
      apply prod_eq_zero (mem_range.mpr (show (-x).val-1 < p-1 by omega))
      simp only [eval_add, eval_X, eval_C, ← Nat.cast_succ,
        show ((-x).val-1).succ = (-x).val by omega, ZMod.natCast_zmod_val, add_neg_cancel]
    · rw [ZMod.card]
      have hd' : (C (G.eval 0) * (1-X^(p-1)) : (ZMod p)[X]).natDegree ≤ p-1 := by
        refine (natDegree_C_mul_le _ _).trans ?_
        exact (natDegree_sub_le _ _).trans (by simp)
      omega
  have hz : G.coeff 2 = 0 := by
    rw [hf, coeff_C_mul, coeff_sub, coeff_X_pow]
    rw [coeff_eq_zero_of_natDegree_lt (show natDegree (1 : (ZMod p)[X]) < 2 by simp)]
    simp [show 2 ≠ p-1 by omega]
  unfold G at hz
  rw [coeff_map, Int.coe_castRingHom] at hz
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hz

theorem expand (P : ℤ[X]) (a : ℤ) :
    P.eval a = P.eval 0 + a*P.coeff 1 + a^2*P.coeff 2 +
      a^3*((P.divX.divX.divX).eval a) := by
  have h (q : ℤ[X]) : q.eval a = q.divX.eval a * a + q.coeff 0 := by
    simpa only [eval_add, eval_mul, eval_X, eval_C] using
      congrArg (eval a) (divX_mul_X_add q).symm
  rw [h P, h P.divX, h P.divX.divX, ← coeff_zero_eq_eval_zero]
  simp only [coeff_divX]
  norm_num
  ring

theorem shift {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (m : ℤ) :
    (p:ℤ)^3 ∣ (F p).eval ((p:ℤ)*m) - (F p).eval 0 := by
  obtain ⟨b,hb⟩ := coeff_two hp hp5
  have step (x : ℤ) : ∃ z : ℤ, (F p).eval ((p:ℤ)*x) =
      (F p).eval 0 + (p:ℤ)*x*(F p).coeff 1 + (p:ℤ)^3*z := by
    refine ⟨x^2*b+x^3*((F p).divX.divX.divX).eval ((p:ℤ)*x), ?_⟩
    rw [expand (F p) ((p:ℤ)*x), hb]
    ring
  obtain ⟨c,hc⟩ := step (-1)
  simp only [mul_neg_one, eval_neg hp hp5] at hc
  obtain ⟨d,hd⟩ := step m
  refine ⟨d+m*c, ?_⟩
  rw [hd]
  have hc' : (p:ℤ)*(F p).coeff 1 = (p:ℤ)^3*c := by linarith only [hc]
  calc
    _ = m*((p:ℤ)*(F p).coeff 1)+(p:ℤ)^3*d := by ring
    _ = _ := by rw [hc']; ring

def part (p m : ℕ) := (p*m+1).ascFactorial (p-1)

theorem piece {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (m : ℕ) :
    Nat.ModEq (p^3) (part p m) ((p-1).factorial) := by
  apply Nat.ModEq.symm
  rw [Nat.modEq_iff_dvd]
  have hs := shift hp hp5 m
  rw [part, Nat.ascFactorial_eq_prod_range, Nat.factorial_eq_prod_range_add_one]
  simp only [F, eval_prod, eval_add, eval_X, eval_C, zero_add] at hs
  push_cast
  simpa only [add_assoc, add_comm (1:ℤ)] using hs

def U (p : ℕ) (n : ℕ) := ∏ i ∈ range n, part p i

theorem U_mod {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (n : ℕ) :
    Nat.ModEq (p^3) (U p n) ((p-1).factorial^n) := by
  induction n with
  | zero => simp [U,Nat.ModEq]
  | succ n ih =>
    rw [show U p (n+1) = U p n * part p n by simp [U, prod_range_succ], pow_succ]
    exact ih.mul (piece hp hp5 n)

theorem factor {p : ℕ} (hp : p.Prime) (n : ℕ) :
    (p*n).factorial = p^n*n.factorial*U p n := by
  induction n with
  | zero => simp [U]
  | succ n ih =>
    have e : (p*(n+1)).factorial =
        p*(n+1) * ((p*n).factorial * part p n) := by
      rw [part, Nat.factorial_mul_ascFactorial]
      have hs : p*(n+1) = (p*n+(p-1))+1 := by
        rw [Nat.mul_succ]
        have := hp.pos
        omega
      rw [hs,Nat.factorial_succ]
    rw [e, ih, pow_succ, Nat.factorial_succ,
        show U p (n+1) = U p n * part p n by simp [U, prod_range_succ]]
    ring

theorem descent {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (m : ℕ) :
    Nat.ModEq (p^3) ((3*(p*m)).choose (p*m)) ((3*m).choose m) := by
  have prod (x : ℕ) : (3*x).choose x * x.factorial * (2*x).factorial = (3*x).factorial := by
    simpa only [show 3*x-x = 2*x by omega] using
      Nat.choose_mul_factorial_mul_factorial (show x ≤ 3*x by omega)
  have e : (3*(p*m)).choose (p*m) * (U p m * U p (2*m)) =
      (3*m).choose m * U p (3*m) := by
    have hpos : 0 < p^(3*m)*m.factorial*(2*m).factorial :=
      Nat.mul_pos (Nat.mul_pos (pow_pos hp.pos _) (Nat.factorial_pos _)) (Nat.factorial_pos _)
    apply Nat.eq_of_mul_eq_mul_right hpos
    calc
      _ = (3*(p*m)).choose (p*m) * (p*m).factorial * (2*(p*m)).factorial := by
        rw [show 2*(p*m) = p*(2*m) by ring, factor hp m, factor hp (2*m),
          show 3*m=m+2*m by omega, pow_add]
        ring
      _ = (3*(p*m)).factorial := prod _
      _ = p^(3*m)*(3*m).factorial*U p (3*m) := by
        rw [show 3*(p*m) = p*(3*m) by ring, factor hp]
      _ = _ := by rw [← prod m]; ring
  have hc : p.Coprime (p-1).factorial := by
    rw [hp.coprime_iff_not_dvd, hp.dvd_factorial]
    have := hp.two_le
    omega
  apply Nat.ModEq.cancel_right_of_coprime ((hc.pow_left 3).pow_right (3*m))
  have hpiece : Nat.ModEq (p^3) (U p m * U p (2*m)) ((p-1).factorial^(3*m)) := by
    rw [show 3*m = m+2*m by omega, pow_add]
    exact (U_mod hp hp5 m).mul (U_mod hp hp5 (2*m))
  refine (hpiece.symm.mul_left _).trans ?_
  rw [e]
  exact (U_mod hp hp5 (3*m)).mul_left _

end BlockPrime

theorem Conjectures.Oeis.A005809DescentCorollary : (∀ n q : ℕ, Nat.Prime q → 5 ≤ q → q ∣ n → Nat.ModEq (n ^ 3) (Nat.choose (3 * n) n) 3 → Nat.ModEq (q ^ 3) (Nat.choose (3 * (n / q)) (n / q)) 3) := by
  intro n q hq h5 hd h
  have h' : Nat.ModEq (q ^ 3) (Nat.choose (3 * n) n) 3 :=
    h.of_dvd (pow_dvd_pow_of_dvd hd 3)
  obtain ⟨m, rfl⟩ := hd
  rw [Nat.mul_div_cancel_left m hq.pos]
  exact (BlockPrime.descent hq h5 m).symm.trans h'
