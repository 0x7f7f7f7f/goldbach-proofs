import Conjectures.PaperProblems.CycleEdgeBudget.PrefixSelection.Piece

namespace CyclePartitionProof

/-!
# Stability of the selected expanding graph

A prescribed spare set and the edges used to lift cycles are charged
separately. In each cut, charge a deleted edge to its endpoint on the
smaller side. The order of vertices never changes.
-/

open Finset SimpleGraph

namespace PrefixSelection.Routing.Growth

variable {V : Type*} [DecidableEq V] [Fintype V]
  {G K : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel K.Adj]
  {h δ : ℝ} {E : Finset (Sym2 V)}

noncomputable section

def cut (G : SimpleGraph V) [DecidableRel G.Adj] (S T : Finset V) : ℝ :=
  ∑ v ∈ T, ((G.neighborFinset v ∩ S).card : ℝ)

lemma cut_swap (G : SimpleGraph V) [DecidableRel G.Adj] (S T : Finset V) :
    cut G S T = cut G T S := by
  have row (v : V) (A : Finset V) : ((G.neighborFinset v ∩ A).card : ℝ) =
      ∑ w ∈ A, if G.Adj v w then (1:ℝ) else 0 := by
    have eq : G.neighborFinset v ∩ A = A.filter (G.Adj v) := by
      ext; simp [and_comm]
    rw [eq,← sum_filter]
    simp
  unfold cut
  simp only [row]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun w _ => sum_congr rfl fun v _ => ?_
  by_cases h : G.Adj v w
  · simp [h,h.symm]
  · simp [h,show ¬ G.Adj w v from fun a => h a.symm]

lemma cut_loss (keep : ∀ x y, G.Adj x y → K.Adj x y ∨ s(x,y) ∈ E)
    (cap : ∀ v, ((adjacentIn E v).card : ℝ) ≤ δ) (S T : Finset V) :
    cut G S T ≤ cut K S T + δ*T.card := by
  unfold cut
  rw [mul_comm δ, ← nsmul_eq_mul, ← sum_const, ← sum_add_distrib]
  refine sum_le_sum fun v _ => ?_
  have sub : G.neighborFinset v ∩ S ⊆ (K.neighborFinset v ∩ S) ∪ adjacentIn E v := by
    intro w hw
    obtain ⟨hadj,hs⟩ := mem_inter.mp hw
    rcases keep _ _ ((G.mem_neighborFinset v w).mp hadj) with h|h
    · exact mem_union_left _ (mem_inter.mpr ⟨(K.mem_neighborFinset v w).mpr h,hs⟩)
    · exact mem_union_right _ (mem_adjacentIn.mpr h)
  apply le_trans _ (add_le_add_right (cap v) _)
  exact_mod_cast (card_le_card sub).trans (card_union_le _ _)

/-- An incidence cap of δ reduces every cut expansion by at most δ.
Extra edges in the surviving graph are harmless. -/
theorem Expands.retain (H : Expands G h)
    (keep : ∀ x y, G.Adj x y → K.Adj x y ∨ s(x,y) ∈ E)
    (cap : ∀ v, ((adjacentIn E v).card : ℝ) ≤ δ) : Expands K (h-δ) := by
  intro S
  let T := missing S
  change (h-δ) * min (S.card : ℝ) (T.card : ℝ) ≤ cut K S T
  have base : h * min (S.card : ℝ) (T.card : ℝ) ≤ cut G S T := H S
  rw [sub_mul]
  apply sub_le_iff_le_add.mpr
  apply base.trans
  rcases le_total (S.card : ℝ) (T.card : ℝ) with hst|hts
  · rw [min_eq_left hst,cut_swap G,cut_swap K]
    exact cut_loss keep cap T S
  · rw [min_eq_right hts]
    exact cut_loss keep cap S T

theorem Expands.after_spares (H : Expands G h) {S : Finset (Sym2 V)}
    {X : Finset V} {k a b : ℕ} {C D : Finset (Sym2 V)}
    (res : Result G X k S C D a b) (hk : (k:ℝ) ≤ h/4)
    (keep : ∀ x y, G.Adj x y → K.Adj x y ∨ s(x,y) ∈ S) : Expands K (h/2) := by
  rw [show h/2 = h-h/2 by ring]
  apply H.retain keep
  intro v
  have h0 : (0:ℝ) ≤ k := by positivity
  exact (Nat.cast_le.mpr (res.degree v)).trans (by linarith)

theorem Expands.after_routes (H : Expands G (h/2)) (hh : 0 < h) (hr : h ≤ size V)
    {d k : ℕ} (hd : (d:ℝ) ≤ (h/2)^2/(4*size V)) (hmin : 32 ≤ d) (hk : 16*k ≤ d)
    (load : ∀ v, 4*(adjacentIn E v).card ≤ d+8+4*k)
    (keep : ∀ x y, G.Adj x y → K.Adj x y ∨ s(x,y) ∈ E) : Expands K (h/4) := by
  have hp := hh.trans_le hr
  have dd : (d:ℝ) ≤ h/16 := by
    apply hd.trans
    apply (div_le_iff₀ (by positivity)).mpr
    nlinarith [mul_le_mul_of_nonneg_left hr hh.le]
  rw [show h/4 = h/2-h/4 by ring]
  apply H.retain keep
  intro v
  have hc : (adjacentIn E v).card ≤ d := by
    have := load v
    omega
  exact (Nat.cast_le.mpr hc).trans (by linarith)

end
end PrefixSelection.Routing.Growth

end CyclePartitionProof
