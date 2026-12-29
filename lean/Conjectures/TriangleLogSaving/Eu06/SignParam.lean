import Conjectures.TriangleLogSaving.Eu06.SignScale
import Conjectures.TriangleLogSaving.Hd04.SWPrimes
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Finset
open scoped Classical
noncomputable section

namespace EU6.SignCut

variable {d : ℕ}

def Windows (N : ℕ) : Prop :=
  ∀ x : ℝ, N ≤ x → ∃ p : ℕ, p.Prime ∧ x < p ∧ (p : ℝ) ≤ (1+1/9)*x

lemma chooseBand {N : ℕ} (hN : Windows N) (z : ℕ) (hz : N ≤ z) (b : Bool) :
    ∃ p : ℕ, p.Prime ∧ band b z p := by
  cases b
  · obtain ⟨p,hp,he,hp'⟩ := hN (45*z) (by exact_mod_cast (show N ≤ 45*z by omega))
    have hi : (p:ℝ) ≤ 50*z := by linarith only [hp']
    exact ⟨p,hp,show 45*z < p ∧ p ≤ 50*z from ⟨by exact_mod_cast he,by exact_mod_cast hi⟩⟩
  · obtain ⟨p,hp,he,hp'⟩ := hN (9*z) (by exact_mod_cast (show N ≤ 9*z by omega))
    have hi : (p:ℝ) ≤ 10*z := by linarith only [hp']
    exact ⟨p,hp,show 9*z < p ∧ p ≤ 10*z from ⟨by exact_mod_cast he,by exact_mod_cast hi⟩⟩

lemma grid (N d : ℕ) :
    ∃ (A : ℕ) (z : Color d → ℕ), 15 ≤ A ∧ N ≤ A ∧
      (∀ i, A ≤ z i) ∧ (∀ i, 125*z i ≤ A*A) ∧
      ∀ i k, i ≠ k → 100*z i ≤ z k ∨ 100*z k ≤ z i := by
  let m := Fintype.card (Color d)
  let rank (i : Color d) := (Fintype.equivFin _ i).val
  let A := 15 + N + 125*100^m
  let z (i) := 100^rank i * A
  have hl : 15 ≤ A := by unfold A; omega
  have hs (i k) (h : rank i < rank k) : 100*z i ≤ z k := by
    unfold z
    rw [←mul_assoc,←Nat.pow_succ']
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) h)
  refine ⟨A,z,hl,by unfold A; omega,fun i => Nat.le_mul_of_pos_left _ (by positivity),?_,?_⟩
  · intro i
    have hi : rank i ≤ m := (Fintype.equivFin _ i).isLt.le
    unfold z
    rw [←mul_assoc]
    exact Nat.mul_le_mul_right A ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_right
      (by decide : 0 < 100) hi)).trans (Nat.le_add_left _ _))
  · intro i k hne
    have h : rank i ≠ rank k := fun e => hne ((Fintype.equivFin _).injective (Fin.ext e))
    exact (lt_or_gt_of_ne h).imp (hs _ _) (hs _ _)

private lemma adjust {N Q M D : ℕ} (hN : Windows N) (hQ : 2 ≤ Q) (hD : 1 < D)
    (h : max Q N * D ≤ M^16) :
    ∃ a : ℕ, 0 < a ∧ Odd a ∧ Q.Coprime a ∧ M^16 ≤ D*a ∧ D*a ≤ 3*M^16 := by
  let x := (M:ℝ)^16 / D
  have hd : (0:ℝ) < D := by positivity
  have hx : ((max Q N : ℕ) : ℝ) ≤ x := (le_div_iff₀ hd).mpr (by exact_mod_cast h)
  have hn : (N:ℝ) ≤ x := (Nat.cast_le.mpr (le_max_right Q N)).trans hx
  obtain ⟨a,ha,hlo,hhi⟩ := hN x hn
  have hqa : Q < a := Nat.cast_lt.mp ((Nat.cast_le.mpr (le_max_left Q N)).trans_lt
    (hx.trans_lt hlo))
  have hc : Q.Coprime a := (ha.coprime_iff_not_dvd.mpr
    (Nat.not_dvd_of_pos_of_lt (by omega) hqa)).symm
  refine ⟨a,ha.pos,ha.odd_of_ne_two (by omega),hc,?_,?_⟩
  · have he : (M:ℝ)^16 ≤ D*(a:ℝ) := by
      rw [mul_comm]
      exact ((div_lt_iff₀ hd).mp hlo).le
    exact_mod_cast he
  · have h' : (a:ℝ) ≤ 3*x := hhi.trans
      (mul_le_mul_of_nonneg_right (by norm_num) (by unfold x; positivity))
    have he : (D:ℝ)*a ≤ 3*(M:ℝ)^16 := by
      rw [mul_comm]
      unfold x at h'
      rw [←mul_div_assoc] at h'
      exact (le_div_iff₀ hd).mp h'
    exact_mod_cast he

private lemma largeM {N Q : ℕ} (z : Color d → ℕ) (D : Fin d → ℕ) (hz : ∀ i, 0 < z i) :
    ∃ M : ℕ, 2 ≤ M ∧ (∀ i, 100*z i ∣ M) ∧ ∀ j, max Q N * D j ≤ M^16 := by
  let B := max 2 (max (univ.sup fun i => 100*z i) (univ.sup fun j => max Q N * D j))
  let M := B.factorial
  have hm : B ≤ M := Nat.self_le_factorial _
  refine ⟨M,(le_max_left _ _).trans hm,?_,?_⟩
  · intro i
    exact Nat.dvd_factorial (Nat.mul_pos (by decide) (hz i))
      ((le_sup (f := fun i => 100*z i) (mem_univ i)).trans
        ((le_max_left _ _).trans (le_max_right _ _)))
  · intro j
    have hl : max Q N * D j ≤ B := (le_sup (f := fun j => max Q N * D j) (mem_univ j)).trans
      ((le_max_right _ _).trans (le_max_right _ _))
    exact (hl.trans hm).trans (Nat.le_self_pow (by decide : (16:ℕ) ≠ 0) _)

lemma params {N Q : ℕ} (hN : Windows N) (hQ : 2 ≤ Q) (z : Color d → ℕ) (D : Fin d → ℕ)
    (hz : ∀ i, 0 < z i) (hd : ∀ j, 1 < D j)
    (hsep : ∀ i k, i ≠ k → 100*z i ≤ z k ∨ 100*z k ≤ z i) :
    ∃ (M : ℕ) (C : Color d → ℕ) (a : Fin d → ℕ), 2 ≤ M ∧ (∀ i, 0 < C i) ∧
      (∀ i, 100*z i*C i = M) ∧
      (∀ i k, i ≠ k → 4*C i < C k ∨ 4*C k < C i) ∧
      ∀ j, 0 < a j ∧ Odd (a j) ∧ Q.Coprime (a j) ∧
        M^16 ≤ D j*a j ∧ D j*a j ≤ 3*M^16 := by
  obtain ⟨M,hM,hm,hb⟩ := largeM (N := N) (Q := Q) z D hz
  let C (i : Color d) := M / (100*z i)
  have eq (i) : 100*z i*C i = M := Nat.mul_div_cancel' (hm i)
  have hc (i) : 0 < C i := Nat.pos_of_ne_zero fun he => by
    have hh := eq i
    rw [he,mul_zero] at hh
    omega
  have gap (i k) (h : 100*z i ≤ z k) : 4*C k < C i := by
    apply Nat.lt_of_mul_lt_mul_left (a := 100*z i)
    rw [eq i,←eq k,←mul_assoc]
    exact Nat.mul_lt_mul_of_pos_right (by have := hz i; omega) (hc k)
  choose a ha using fun j => adjust hN hQ (hd j) (hb j)
  exact ⟨M,C,a,hM,hc,eq,fun i k h => (hsep i k h).symm.imp (gap _ _) (gap _ _),ha⟩

end EU6.SignCut
