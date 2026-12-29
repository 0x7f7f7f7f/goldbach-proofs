import Conjectures.PaperProblems.CycleEdgeBudget.EGPiece.Core
import Conjectures.PaperProblems.CycleEdgeBudget.EGDynamic.Pack

namespace CyclePartitionProof

/-!
# Variable-density expanding piece

Apply the sampling and packing theorems to the two closures and use
the third sample for adjusting the first parity partition.
-/

open Finset SimpleGraph PrefixSelection.Routing PrefixSelection.Routing.Growth

namespace EGSharp

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {p H L : ℝ} {S : Finset V} {k : ℕ}

theorem Sample.joins (s : Sample G p H S) (E : Expands G H)
    (hn : 2 ≤ Fintype.card V) (hh : 0 < H) (hp : 0 < p)
    (budget : PieceBudget (size V) H p k L) : Joins G S k := by
  intro I T _ _ _ req F hm hload hF ha hi
  have hmin (v : V) : p*H/8 ≤ ((G.neighborFinset v ∩ S).card : ℝ) := by
    rw [inter_comm]
    linarith only [s.row E hn hh hp v, mul_pos hp hh]
  have harea : 48*((univ : Finset I).card*L) ≤ (p*H/8)^2 := by
    rw [card_univ]
    have hsize : (Fintype.card I : ℝ) ≤ size V := Nat.cast_le.mpr hm
    exact (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hsize budget.positive.le) (by norm_num : (0:ℝ) ≤ 48)).trans
      budget.area
  obtain ⟨Q,hQ,_⟩ := Dynamic.pack s.expand hmin (by positivity)
    (budget.length _ (by positivity) s.small) req univ F
    (k := k) (Δ := k) (z := 0) (b := 1)
    (by simpa using budget.width) harea hload hF (by simp [ha]) (by
      intro i _
      exact card_le_one.mpr (fun j hj l hl =>
        hi ((mem_filter.mp hj).2.symm.trans (mem_filter.mp hl).2)))
  exact ⟨Q,_,_,hQ⟩

theorem pieceFromTriple (E : Expands G H) (hn : 2 ≤ Fintype.card V)
    (hH : 2^60 ≤ H) (hr : H ≤ size V) (hp : 0 < p) (small : p ≤ 1/256)
    (power : 2^16 * size V * Real.sqrt (size V) ≤ p^2 * H^2 * Real.sqrt H)
    (triple : ∃ Z : Fin 3 → Finset V, Pairwise (fun i j => Disjoint (Z i) (Z j)) ∧
      ∀ i, Sample G p H (Z i)) :
    ∃ k X S C D a b, Result G X k S C D a b ∧ (k:ℝ) ≤ H/4 ∧
      (univ \ X).card < Fintype.card V ∧
      (a:ℝ)+b+38*(univ \ X).card ≤ (1+119*p)*size V := by
  have hh : 0 < H := by linarith only [hH]
  obtain ⟨k,L,budget⟩ := pieceBudget hH hr hp small power
  obtain ⟨Z,hsep,hZ⟩ := triple
  have routes (i : Fin 3) : Joins G (Z i) k := (hZ i).joins E hn hh hp budget
  obtain ⟨X,S,C,D,a,b,result,lt,cost⟩ :=
    pieceOf E hn hh hp small budget Z hsep hZ (routes 0) (routes 1)
  exact ⟨k,X,S,C,D,a,b,result,budget.spare,lt,cost⟩

end EGSharp

end CyclePartitionProof
