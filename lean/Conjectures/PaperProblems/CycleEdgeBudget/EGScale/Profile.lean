import Conjectures.PaperProblems.CycleEdgeBudget.EGScale.Thresholds
import Conjectures.PaperProblems.CycleEdgeBudget.EGScale.Closing
import Conjectures.PaperProblems.CycleEdgeBudget.PrefixSelection.Routing

namespace CyclePartitionProof

/-!
The reverse schedule and the sole local piece interface.
The same interface may be applied after removing a set of lifted paths.
-/

namespace EGScale

open EGReview Finset SimpleGraph PrefixSelection.Routing.Growth
open scoped Classical

universe u

/-- Smaller orders, in the same universe as the original graph. -/
def Smaller (n : ℕ) : Prop :=
  ∀ (W : Type u) [Fintype W] [DecidableEq W], Fintype.card W < n →
    ∀ G : SimpleGraph W, Parts G (38 * Fintype.card W)

/-- A local splitting theorem with explicit degree and count for spares. -/
def PieceRule (n : ℕ) : Prop :=
  ∀ (W : Type u) [Fintype W] [DecidableEq W], Fintype.card W ≤ n →
    ∀ (G : SimpleGraph W) [DecidableRel G.Adj] {p H : ℝ},
      Expands G H → PieceBounds p H (size W) →
        ∃ E : SimpleGraph W, E ≤ G ∧ E.edgeSet.ncard ≤ Fintype.card W ∧
          (∀ v, ((E.neighborSet v).ncard : ℝ) ≤ H / 4) ∧
          ∃ k : ℕ, Parts (G \ E) k ∧ (k : ℝ) ≤ (1 + 119 * p) * size W

noncomputable def standard (n : ℕ) (V : Type*) (i : ℕ) : Scale V where
  D := 2 ^ exponent (depth n - i)
  e := (1/2) ^ (depth n - (i+1))
  h := 2 ^ expandExp (depth n - (i+1))
  rate := price (depth n - (i+1))
  reserve _ E := ∀ v, ((E.neighborSet v).ncard : ℝ) ≤ 2 ^ expandExp (depth n - (i+1)) / 4

theorem profile_limit (n i j : ℕ) (hi : i + j + 1 = depth n) (V : Type*) :
    (standard n V i).limit = (2 : ℝ) ^ sizeExp j := by
  change 512 * (2 : ℝ) ^ exponent (depth n - i) /
    ((1 / 2 : ℝ) ^ (depth n - (i+1))) ^ 2 = _
  rw [show depth n - i = j + 1 by omega, show depth n - (i+1) = j by omega]
  unfold sizeExp
  rw [one_div, inv_pow, inv_pow, div_inv_eq_mul, ← pow_mul, Nat.mul_comm j 2,
    pow_add 2 (9 + exponent (j + 1)), pow_add 2 9]
  norm_num

private theorem cut_margin (j : ℕ) :
    (2 : ℝ) ^ expandExp j * (2 + Real.logb 2 (2 ^ sizeExp j / 2 ^ expandExp j)) + 2 ≤
      2 ^ exponent j := by
  obtain ⟨hl, _, he, hsum, hw, _⟩ := scale_exponents j
  have h₁ : (2:ℝ) ≤ 2 ^ expandExp j := by
    simpa only [pow_one] using (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
      (by omega : 1 ≤ expandExp j))
  have hx : ((sizeExp j - expandExp j : ℕ) : ℝ) + 3 ≤ 2 ^ slackExp j := by
    exact_mod_cast hw
  rw [show (2:ℝ)^sizeExp j / 2^expandExp j = 2^(sizeExp j - expandExp j) by
      rw [div_eq_iff (by positivity), ← pow_add, Nat.sub_add_cancel he], Real.logb_pow,
    Real.logb_self_eq_one (by norm_num), mul_one, ← hsum, pow_add]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hx (by positivity : (0:ℝ) ≤ 2^expandExp j))
  linarith only [h₁]

private theorem depth_bound (n : ℕ) : n ≤ 2 ^ exponent (depth n) := by
  unfold depth
  apply Nat.find_spec (p := fun i : ℕ => n ≤ 2 ^ exponent i)

variable {V : Type u} [Fintype V] [DecidableEq V]

theorem schedule (piece : PieceRule.{u} (Fintype.card V)) :
    Schedule (standard (Fintype.card V) V) (depth (Fintype.card V)) := by
  let n := Fintype.card V
  refine ⟨?_, ?_, fun _ _ => rfl, ?_, ?_⟩
  · change (n : ℝ) ≤ 2 ^ exponent (depth n - 0)
    rw [Nat.sub_zero]
    exact_mod_cast (show n ≤ 2 ^ exponent (depth n) from depth_bound n)
  · change (2:ℝ) ^ exponent (depth n - depth n) ≤ 2 ^ 76
    rw [Nat.sub_self]
    exact le_rfl
  · intro i hi
    let j := depth n - (i + 1)
    have he : depth n - i = j + 1 := by unfold j n; omega
    have hy := profile_limit n i j (by unfold j n; omega) V
    have hs : (standard n V i).D = 2 ^ exponent (j + 1) := by
      change (2:ℝ) ^ exponent (depth n - i) = _
      rw [he]
    have hδ : 0 < (standard n V i).e := by change 0 < (1/2:ℝ)^j; positivity
    have hu : (standard n V i).e ≤ 1 := by
      change (1/2:ℝ)^j ≤ 1
      exact pow_le_one₀ (by norm_num) (by norm_num)
    obtain ⟨hl, _, hh, _, _, _⟩ := scale_exponents j
    refine ⟨by rw [hs]; positivity, hδ, hu, ?_, ?_, ?_, ?_, ?_⟩
    · rw [le_div_iff₀ hδ, hs]
      have hmin : 8 ≤ exponent (j+1) := by
        have := exponent_inc j
        unfold expandExp at hl
        omega
      have hd : (2:ℝ)^8 ≤ 2 ^ exponent (j+1) := pow_le_pow_right₀ (by norm_num) hmin
      linarith only [hd, hu]
    · change 0 < (2:ℝ)^expandExp j
      positivity
    · rw [hy]
      exact pow_le_pow_right₀ (by norm_num) hh
    · rw [hy]
      exact cut_margin j
    · intro G A ha hlow hex
      rw [hy] at ha
      let J := G.induce (A : Set V)
      have hc : Fintype.card (A : Set V) = A.card := Fintype.card_coe _
      have hr : size (A : Set V) = A.card := by rw [size, hc]
      have hb : PieceBounds (sample j) (2 ^ expandExp j) (size (A : Set V)) := by
        rw [hr]
        exact scale_piece j hlow ha
      have hx : Expands J (2 ^ expandExp j) := hex.induced
      obtain ⟨E, hE, hcnt, hdeg, k, hk, hp⟩ := piece _ (hc.le.trans (card_le_univ _)) J hx hb
      rw [hc] at hcnt
      rw [hr] at hp
      exact ⟨E,hE,hcnt,hdeg,k,hk,hp⟩
  · intro i hi
    change i + 1 < depth n at hi
    change (1/2:ℝ) ^ (depth n - (i+1)) ≤ (1/2) * (1/2:ℝ) ^ (depth n - (i+1+1))
    rw [show depth n - (i+1) = depth n - (i+1+1) + 1 by omega, pow_succ, mul_comm]

end EGScale

end CyclePartitionProof
