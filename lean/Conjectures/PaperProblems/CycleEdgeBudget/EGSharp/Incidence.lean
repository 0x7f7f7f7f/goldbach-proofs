import Conjectures.PaperProblems.CycleEdgeBudget.EGSharp.SampleSpec

namespace CyclePartitionProof

/-!
# Cut arithmetic on the ambient vertex type

All counts are taken in the original graph, including those between
two parts of a sample.
-/

open Finset SimpleGraph
open PrefixSelection.Routing.Growth

namespace EGSharp

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj]

def hit (S : Finset V) (v : V) : ℝ := (G.neighborFinset v ∩ S).card

def flow (X Y : Finset V) : ℝ := ∑ v ∈ X, hit G Y v

theorem hit_nonneg (Y : Finset V) (v : V) : 0 ≤ hit G Y v := by
  unfold hit
  positivity

theorem hit_le (Y : Finset V) (v : V) : hit G Y v ≤ Y.card :=
  Nat.cast_le.mpr (card_le_card inter_subset_right)

theorem hit_mono {X Y : Finset V} (h : X ⊆ Y) (v : V) :
    hit G X v ≤ hit G Y v :=
  Nat.cast_le.mpr (card_le_card (inter_subset_inter subset_rfl h))

theorem hit_split (S X : Finset V) (v : V) :
    hit G (S ∩ X) v + hit G (S \ X) v = hit G S v := by
  have hi : Disjoint (G.neighborFinset v ∩ (S ∩ X)) (G.neighborFinset v ∩ (S \ X)) :=
    Finset.disjoint_left.mpr fun _ ha hb =>
      (mem_sdiff.mp (mem_inter.mp hb).2).2 (mem_inter.mp (mem_inter.mp ha).2).2
  have he : (G.neighborFinset v ∩ (S ∩ X)) ∪ (G.neighborFinset v ∩ (S \ X)) =
      G.neighborFinset v ∩ S := by ext; simp; tauto
  unfold hit
  rw [← Nat.cast_add,← card_union_of_disjoint hi,he]

theorem flow_nonneg (X Y : Finset V) : 0 ≤ flow G X Y :=
  sum_nonneg fun v _ => hit_nonneg G Y v

theorem flow_comm (X Y : Finset V) : flow G X Y = flow G Y X := by
  have eq (v) (S : Finset V) : hit G S v = ∑ w ∈ S, if G.Adj v w then 1 else 0 := by
    have h : G.neighborFinset v ∩ S = S.filter (G.Adj v) := by ext; simp [and_comm]
    simp [hit,h]
  simp only [flow,eq]
  rw [sum_comm]
  exact sum_congr rfl fun v _ => sum_congr rfl fun w _ => by
    by_cases hv : G.Adj v w
    · simp [hv,hv.symm]
    · simp [hv,show ¬ G.Adj w v from fun h => hv h.symm]

theorem flow_union {A B : Finset V} (h : Disjoint A B) (T : Finset V) :
    flow G (A ∪ B) T = flow G A T + flow G B T := sum_union h

theorem flow_add {A B : Finset V} (h : Disjoint A B) (T : Finset V) :
    flow G T (A ∪ B) = flow G T A + flow G T B := by
  rw [flow_comm G T,flow_union G h,flow_comm G A,flow_comm G B]

theorem flow_mono {A B : Finset V} (h : A ⊆ B) (T : Finset V) :
    flow G A T ≤ flow G B T :=
  sum_le_sum_of_subset_of_nonneg h (fun v _ _ => hit_nonneg G T v)

theorem flow_split (X T S : Finset V) :
    flow G (X ∩ S) T + flow G (X \ S) T = flow G X T := by
  have hd : Disjoint (X ∩ S) (X \ S) := Finset.disjoint_left.mpr fun _ ha hb =>
    (mem_sdiff.mp hb).2 (mem_inter.mp ha).2
  rw [← flow_union G hd,show X ∩ S ∪ (X \ S) = X from by ext; simp]

theorem change_cut {X Y S : Finset V} (h : Disjoint X Y) (hs : S = X ∪ Y)
    (U : Finset V) :
    flow G (S ∩ U) (S \ U) ≤
      flow G X Y + flow G (X \ U) X + flow G (Y ∩ U) Y := by
  have h₁ : S ∩ U = (X ∩ U) ∪ (Y ∩ U) := by rw [hs,union_inter_distrib_right]
  have h₂ : S \ U = (X \ U) ∪ (Y \ U) := by rw [hs,union_sdiff_distrib]
  have hd₁ : Disjoint (X ∩ U) (Y ∩ U) := h.mono inter_subset_left inter_subset_left
  have hd₂ : Disjoint (X \ U) (Y \ U) := h.mono sdiff_subset sdiff_subset
  rw [h₁,h₂,flow_union G hd₁,flow_add G hd₂,flow_add G hd₂,
    flow_comm G (X ∩ U) (X \ U),flow_comm G (X ∩ U) (Y \ U),
    flow_comm G (Y ∩ U) (Y \ U),flow_comm G (X \ U) X,flow_comm G (Y ∩ U) Y]
  have p := flow_mono G (show X ∩ U ⊆ X from inter_subset_left) (X \ U)
  have q := flow_mono G (show Y \ U ⊆ Y from sdiff_subset) (X ∩ U)
  have r := flow_mono G (show Y ∩ U ⊆ Y from inter_subset_left) (X \ U)
  have s := flow_mono G (show Y \ U ⊆ Y from sdiff_subset) (Y ∩ U)
  rw [flow_comm G Y (X ∩ U)] at q
  rw [flow_comm G Y (X \ U)] at r
  rw [flow_comm G (X \ U) (X ∩ U)]
  linarith only [p,q,r,s,flow_split G X Y U]

end
end EGSharp

end CyclePartitionProof
