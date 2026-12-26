import Conjectures.Bsd.ClosureErFoundW28Reserve.G2BV_02Average
import Conjectures.Bsd.ClosureErFoundW28Reserve.G2BV_03Restrict

/- SPDX-License-Identifier: Apache-2.0
   Based on openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2,
   OAI.NumberTheory.RankCircuits.Assembly.{Register,Price,Ledger,Sink}.
   Uses the canonical Assembly.Layout, Gear, Tracks and AirBudgetV4. -/
noncomputable section
namespace Conjectures.Bsd.ClosureErArithmeticRoot.G2BV
open Real
open OAI.NumberTheory.RankCircuits.Assembly
open Conjectures.Bsd.SeedTests.Window

/- Apply Budget to an induced sublayout. For a fixed n, retain a pair
   with probability 1/n, multiplying both weights by a*n. The construction
   may discard edges with a negative individual contribution. -/

section Sample

variable {I : Type} [Fintype I] [DecidableEq I] {n : ℕ} [NeZero n]

theorem avg_hits (v : I → ℝ) :
    avg (fun f : I → Fin n => ∑ i, if f i = 0 then v i else 0) =
      (∑ i, v i) / (n : ℝ) := by
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast (NeZero.ne n)
  rw [avg_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  have t (f : I → Fin n) :
      (if f i = 0 then v i else 0) = pick f i * (v i / n) := by
    unfold pick
    split
    · rw [mul_div_cancel₀ _ hn]
    · rw [zero_mul]
  simp_rw [t]
  rw [avg_mul, avg_pick, one_mul]

theorem avg_edge (i j : I) (a b : ℝ) :
    a ^ 2 * b ≤ avg (fun f : I → Fin n =>
      if f i = 0 ∧ f j = 0 ∧ 0 ≤ b then (a * n)^2 * b else 0) := by
  have hn : (1 : ℝ) ≤ n := by exact_mod_cast (Nat.pos_of_ne_zero (NeZero.ne n))
  by_cases h : 0 ≤ b
  · have t (f : I → Fin n) :
        (if f i = 0 ∧ f j = 0 ∧ 0 ≤ b then (a * n)^2 * b else 0) =
          pick f i * pick f j * (a^2 * b) := by
      by_cases x : f i = 0 <;> by_cases y : f j = 0 <;>
        simp [pick, x, y, h] <;> ring
    simp_rw [t]
    rw [avg_mul]
    by_cases e : j = i
    · subst j
      rw [avg_square]
      exact le_mul_of_one_le_left (by positivity) hn
    · rw [avg_pair i j e, one_mul]
  · simp only [h, and_false, if_false, avg_const]
    exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (le_of_not_ge h)

theorem hit_weight (a : ℝ) (v : I → ℝ) (f : I → Fin n) :
    (∑ i, if f i = 0 then a * n * v i else 0) = a * ∑ i, pick f i * v i := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold pick
  split <;> simp [mul_assoc]

end Sample

variable {I E : Type} [Fintype I] [Fintype E] {r : ℝ}
    {S : Set Nat.Primes} {θ : Nat.Primes → ℝ}
    (L : Layout I E) (G : Gear r) (R : Tracks S θ) (χ : Color)

def pairCost :=
  ∑ i, block L (fun q => q.moment (-1/2)) i * block L (fun q => q.moment (1/2)) i

def rate (d : Recipe) := if d.rank then (2 - 2/(d.N : ℝ)) * G.g else 0

variable [DecidableEq I]

set_option maxHeartbeats 1400000 in
theorem sampled_budget {K : ℝ} (h : Budget G R χ K) (legal : L.Legal S)
    (color : L.d.rank = true → χ = clear) (d : Recipe)
    (rank : d.rank = L.d.rank) (eta : d.η = L.d.η)
    (a : ℝ) (ha : 0 < a) (n : ℕ) [NeZero n] :
    a^2 * L.reward R χ - a^2 * (L.cover + ((n:ℝ)-1) * pairCost L) ≤
      G.charge * (1 + 30 / d.N) - rate G d * (a * L.mass) +
        K * ((∑ i, expense d (a * n) (L.slot i)) / n +
          L.ret.error L.d θ * (a^2 * (L.cover + ((n:ℝ)-1) * pairCost L))) := by
  classical
  let p (f : I → Fin n) (i : I) := f i = 0
  have hn : 0 < (n : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero (NeZero.ne n))
  have t : 0 < a * n := mul_pos ha hn
  let total (f : I → Fin n) :=
    ∑ e, if kept L R χ (p f) e then (a * n)^2 * item L R χ e else 0
  let curve (f : I → Fin n) (v : ℝ) :=
    ∑ i, if f i = 0 then a * n * block L (fun q => q.moment v) i else 0
  let area (f : I → Fin n) := curve f (-1/2) * curve f (1/2)
  let w (f : I → Fin n) := ∑ i, if f i = 0 then a * n * block L Strip.mass i else 0
  let cost (f : I → Fin n) := ∑ i, if f i = 0 then block L (expense d (a*n)) i else 0
  have one (f : I → Fin n) :
      total f - area f ≤ G.charge * (1+30/d.N) - rate G d * w f +
        K * (cost f + L.ret.error L.d θ * area f) := by
    let U := restrictLayout L R χ (p f) (a*n) t d
    have hU : U.Legal S := restrict_legal L R χ (p f) (a*n) t d rank legal
    have B := h U hU (fun e => color (rank.symm.trans e))
    have rwrd : U.reward R χ = total f := restrict_reward L R χ (p f) (a*n) t d eta
    have cover : U.cover = area f := congrArg₂ (· * ·)
      (restrict_moment L R χ (p f) (a*n) t d (-1/2))
      (restrict_moment L R χ (p f) (a*n) t d (1/2))
    have debit : U.debit G = rate G d * w f := by
      have mass : U.mass = w f := restrict_mass L R χ (p f) (a*n) t d
      unfold Layout.debit
      rw [mass, show U.d = d from rfl]
      unfold rate
      rw [ite_mul, zero_mul]
    have err : U.ret.error U.d θ = L.ret.error L.d θ := by
      change L.ret.error d θ = _
      unfold Return.error
      rw [eta]
    have co : U.cost = cost f := restrict_cost L R χ (p f) (a*n) t d
    unfold Layout.Bound at B
    rw [rwrd, cover, debit, co, err] at B
    exact B
  have reward : a^2 * L.reward R χ ≤ avg total := by
    unfold total
    rw [avg_sum, Layout.reward, Finset.mul_sum]
    refine Finset.sum_le_sum fun e _ => ?_
    refine (avg_edge (n := n) (L.step e).low.1 (L.step e).high.1 a
      (item L R χ e)).trans_eq ?_
    congr 1
    all_goals (funext f; exact if_congr Iff.rfl rfl rfl)
  have cov : avg area = a^2 * (L.cover + ((n:ℝ)-1) * pairCost L) := by
    let x := block L (fun q => q.moment (-1/2))
    let y := block L (fun q => q.moment (1/2))
    have eq (f : I → Fin n) :
        area f = a^2 * ((∑ i, pick f i * x i) * (∑ j, pick f j * y j)) := by
      unfold area curve x y
      rw [hit_weight, hit_weight]
      ring
    have same : area = fun f => a^2 * ((∑ i, pick f i * x i) * (∑ j, pick f j * y j)) :=
      funext eq
    rw [same, avg_smul, avg_product]
    unfold x y
    rw [split_sum, split_sum]
    rfl
  have mass : avg w = a * L.mass := by
    unfold w
    simp_rw [hit_weight]
    rw [avg_smul, avg_sum]
    simp_rw [avg_mul, avg_pick, one_mul]
    rw [split_sum]
    rfl
  have co : avg cost = (∑ i, expense d (a * n) (L.slot i)) / n := by
    unfold cost
    rw [avg_hits, split_sum]
  have H := avg_mono one
  rw [avg_sub, avg_add, avg_sub, avg_const, avg_smul, mass, avg_smul, avg_add, co,
    avg_smul, cov] at H
  exact (sub_le_sub reward le_rfl).trans H

end Conjectures.Bsd.ClosureErArithmeticRoot.G2BV
