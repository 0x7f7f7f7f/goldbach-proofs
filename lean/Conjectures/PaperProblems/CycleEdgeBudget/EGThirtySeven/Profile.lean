import Conjectures.PaperProblems.CycleEdgeBudget.EGThirtySeven.Scales
import Conjectures.PaperProblems.CycleEdgeBudget.EGThirtySeven.Plan
import Conjectures.PaperProblems.CycleEdgeBudget.EGPiece.Low
import Conjectures.PaperProblems.CycleEdgeBudget.EGScale.Profile

namespace CyclePartitionProof

/-!
Combine the seven rational bottom rows and the integral upper sequence.
The rule for one expanding piece is reused at its previously checked cost.
-/

namespace EGThirtySeven
open EGScale (PieceBounds PieceRule)
open EGReview (Parts)
open PrefixSelection.Routing.Growth
open SimpleGraph Finset
open scoped Classical

universe u

def Smaller (n : ℕ) : Prop :=
  ∀ (W : Type u) [Fintype W] [DecidableEq W], Fintype.card W < n →
    ∀ G : SimpleGraph W, Parts G (37 * Fintype.card W)

theorem margin (i : ℕ) : Margin i := by
  by_cases hi : i < 7
  · have he : sizeExp i = lowSize i := by
      unfold sizeExp lowSize
      rw [bottom_index (by omega : i+1 ≤ 7)]
    unfold Margin height
    rw [ite_eq_left hi, he, bottom_index hi.le]
    exact low i hi
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt hi)
  rw [Nat.add_comm 7]
  exact tail_margin j

variable {V : Type u} [Fintype V] [DecidableEq V]

theorem schedule (piece : PieceRule.{u} (Fintype.card V)) :
    Plan (standard (Fintype.card V) V) (depth (Fintype.card V)) := by
  let n := Fintype.card V
  refine ⟨?_, ?_, fun _ _ => rfl, ?_, fun _ _ => rfl, ?_⟩
  · change (n : ℝ) ≤ 2 ^ exponent (depth n - 0)
    rw [Nat.sub_zero]
    exact_mod_cast (show n ≤ 2 ^ exponent (depth n) from depth_bound n)
  · change (2:ℝ) ^ exponent (depth n - depth n) ≤ 2 ^ 74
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
    obtain ⟨hpos, hh, hcut, hpiece⟩ := margin j
    refine ⟨by rw [hs]; positivity, hδ, hu, ?_, ?_, ?_, ?_, ?_⟩
    · rw [le_div_iff₀ hδ, hs]
      have hmin : 8 ≤ exponent (j+1) := by
        have := exponent_mono.monotone (Nat.zero_le (j+1))
        exact (show 8 ≤ exponent 0 by decide).trans this
      have hd : (2:ℝ)^8 ≤ 2 ^ exponent (j+1) := pow_le_pow_right₀ (by norm_num) hmin
      linarith only [hd, hu]
    · exact hpos
    · rw [hy]
      exact hh
    · rw [hy]
      exact hcut
    · intro G A ha hlow hex
      rw [hy] at ha
      let J := G.induce (A : Set V)
      have hc : Fintype.card (A : Set V) = A.card := Fintype.card_coe _
      have hr : size (A : Set V) = A.card := by rw [size, hc]
      have hb : PieceBounds (sample j) (height j) (size (A : Set V)) := by
        rw [hr]
        exact hpiece _ hlow ha
      have hx : Expands J (height j) := hex.induced
      obtain ⟨E, hE, hcnt, hdeg, k, hk, hp⟩ := piece _ (hc.le.trans (card_le_univ _)) J hx hb
      rw [hc] at hcnt
      rw [hr] at hp
      exact ⟨E,hE,hcnt,hdeg,k,hk,hp⟩
  · intro i hi
    change i + 1 < depth n at hi
    change (1/2:ℝ) ^ (depth n - (i+1)) ≤ (1/2) * (1/2:ℝ) ^ (depth n - (i+1+1))
    rw [show depth n - (i+1) = depth n - (i+1+1) + 1 by omega, pow_succ, mul_comm]

end EGThirtySeven

end CyclePartitionProof
