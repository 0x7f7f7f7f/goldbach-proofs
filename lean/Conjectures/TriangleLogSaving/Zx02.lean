import Mathlib
import Conjectures.TriangleLogSaving.Am112.AmShift
open Finset

lemma zxWindow (f : ℕ → ℝ) (hf : ∀ n, 0 ≤ f n) (N h : ℕ) :
    (∑ x ∈ Ico 1 N, (∑ a ∈ Ioc (x-h) x, f a)^2) ≤ (h:ℝ) *
    ((∑ a ∈ Icc 1 N, f a ^ 2) + 2 * ∑ j ∈ Icc 1 h, ∑ a ∈ Icc 1 N, f a * f (a+j)) := by
  let F := fun a : ℕ => f a ^ 2 + 2 * ∑ j ∈ Icc 1 h, f a * f (a+j)
  have hF (a : ℕ) : 0 ≤ F a := add_nonneg (sq_nonneg _) (mul_nonneg (by norm_num)
      (sum_nonneg fun j _ => mul_nonneg (hf _) (hf _)))
  have tri (x : ℕ) (s : Finset ℕ) (hs : s ⊆ Ioc (x-h) x) :
      (∑ a ∈ s, f a)^2 ≤ ∑ a ∈ s, F a := by
    induction s using Finset.induction_on_min with
    | empty => simp
    | insert a s ha ih =>
      have has : a ∉ s := fun hh => lt_irrefl _ (ha a hh)
      have hax := mem_Ioc.mp (hs (mem_insert_self a s))
      have hs' : s ⊆ Ioc (x-h) x := fun b hb => hs (mem_insert_of_mem hb)
      have cross : f a * (∑ b ∈ s, f b) ≤ ∑ j ∈ Icc 1 h, f a * f (a+j) := by
        rw [mul_sum]
        apply Finset.sum_le_sum_of_injOn (fun b => b - a)
        · intro b hb c hc hbc
          have hb1 := ha b hb
          have hc1 := ha c hc
          dsimp only at hbc
          omega
        · intro j hj
          obtain ⟨b,hb,rfl⟩ := mem_image.mp hj
          have := ha b hb
          have hbx := mem_Ioc.mp (hs' hb)
          exact mem_Icc.mpr (by omega)
        · intro b hb
          rw [Nat.add_sub_of_le (ha b hb).le]
        · exact fun _ _ _ => mul_nonneg (hf _) (hf _)
      rw [sum_insert has, sum_insert has]
      dsimp only [F] at ih ⊢
      linarith only [ih hs', cross]
  calc
    _ ≤ ∑ x ∈ Ico 1 N, ∑ a ∈ Icc 1 N, if a ∈ Ioc (x-h) x then F a else 0 := by
      refine sum_le_sum fun x hx => (tri x _ (Subset.refl _)).trans ?_
      rw [← sum_filter]
      apply sum_le_sum_of_subset_of_nonneg
      · intro a ha
        have hx' := mem_Ico.mp hx
        have ha' := mem_Ioc.mp ha
        exact mem_filter.mpr ⟨mem_Icc.mpr (by omega), ha⟩
      · exact fun a _ _ => hF a
    _ ≤ ∑ a ∈ Icc 1 N, (h:ℝ) * F a := by
      rw [sum_comm]
      refine sum_le_sum fun a _ => ?_
      rw [← sum_filter, sum_const, nsmul_eq_mul]
      apply mul_le_mul_of_nonneg_right _ (hF a)
      have hsub : ((Ico 1 N).filter fun x => a ∈ Ioc (x-h) x) ⊆ Ico a (a+h) := by
        intro x hx
        have := mem_Ioc.mp (mem_filter.mp hx).2
        exact mem_Ico.mpr (by omega)
      have hc := card_le_card hsub
      rw [Nat.card_Ico, Nat.add_sub_cancel_left] at hc
      exact_mod_cast hc
    _ = _ := by
      rw [← mul_sum]
      congr 1
      dsimp only [F]
      rw [sum_add_distrib, ← mul_sum, sum_comm (s := Icc 1 N) (t := Icc 1 h)]


theorem Conjectures.TriangleLogSaving.Zx02 : (RiemannHypothesis →
let z : ℕ → ℝ := fun a => ArithmeticFunction.vonMangoldt a - 1
let D := fun h x : ℕ => ∑ a ∈ Finset.Ioc (x-h) x, z a
∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 16 ≤ N →
let L := Real.log N
let I := (Finset.range N).filter fun i =>
  4*2^i ≤ N ∧ L ≤ (2:ℝ)^i ∧ (2:ℝ)^i*L^2 ≤ N
let X := Finset.Ico 1 N
∀ i ∈ I, (2:ℝ)^i < 4*L →
  (∑ x ∈ X, D (2^i) x * |D (2^i) x| / (2:ℝ)^i) ≤ C*N*L) := by
  intro _ z D
  obtain ⟨C, hC, hs⟩ := PairBudget.shift
  have hl4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  refine ⟨Real.log 4 + 4 + 8*C, by positivity, ?_⟩
  intro N hN L I X i hi hiL
  let h : ℕ := 2^i
  have hh : 1 ≤ h := Nat.one_le_pow i 2 (by decide)
  have hhN : h ≤ N := by
    have ht : 4*h ≤ N := (Finset.mem_filter.mp hi).2.1
    omega
  have hhR : 0 < (h : ℝ) := by exact_mod_cast (show 0 < h from hh)
  have hhL : (h : ℝ) ≤ 4 * L := by simpa [h] using hiL.le
  have hL : 0 ≤ L := by linarith only [hhR, hhL]
  let f : ℕ → ℝ := fun a => ArithmeticFunction.vonMangoldt a
  have hf (a : ℕ) : 0 ≤ f a := ArithmeticFunction.vonMangoldt_nonneg
  have hsum : (∑ a ∈ Finset.Icc 1 N, f a) ≤ (Real.log 4 + 4) * N := by
    have hI : Finset.Ioc 0 N = Finset.Icc 1 N := by
      ext a
      simp only [Finset.mem_Ioc, Finset.mem_Icc]
      omega
    simpa [Chebyshev.psi, hI, f] using
      (Chebyshev.psi_le_const_mul_self (x := (N:ℝ)) (by positivity))
  have hdiag : (∑ a ∈ Finset.Icc 1 N, f a ^ 2) ≤ L * ((Real.log 4 + 4) * N) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hsum hL)
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro a ha
    obtain ⟨ha1, haN⟩ := Finset.mem_Icc.mp ha
    rw [sq]
    apply mul_le_mul_of_nonneg_right _ (hf a)
    exact ArithmeticFunction.vonMangoldt_le_log.trans
      (Real.log_le_log (by exact_mod_cast (show 0 < a from ha1)) (Nat.cast_le.mpr haN))
  have hpair : (∑ j ∈ Finset.Icc 1 h, ∑ a ∈ Finset.Icc 1 N, f a * f (a+j)) ≤
      C * N * (4 * L) := (hs N h hh hhN).trans
        (mul_le_mul_of_nonneg_left hhL (by positivity))
  have hpt (x : ℕ) : D h x * |D h x| ≤ (∑ a ∈ Finset.Ioc (x-h) x, f a)^2 := by
    by_cases hp : 0 ≤ D h x
    · rw [abs_of_nonneg hp, ← sq]
      apply pow_le_pow_left₀ hp _ 2
      exact Finset.sum_le_sum fun a _ => sub_le_self (f a) zero_le_one
    · exact le_trans (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hp) (abs_nonneg _)) (sq_nonneg _)
  rw [← Finset.sum_div, show (2:ℝ)^i = (h : ℝ) by simp [h]]
  apply (div_le_iff₀ hhR).mpr
  refine le_trans (Finset.sum_le_sum (fun x _ => hpt x)) ?_
  refine (zxWindow f hf N h).trans ?_
  refine (mul_le_mul_of_nonneg_left (add_le_add hdiag
    (mul_le_mul_of_nonneg_left hpair (by norm_num : (0:ℝ) ≤ 2))) hhR.le).trans ?_
  exact le_of_eq (by ring)
