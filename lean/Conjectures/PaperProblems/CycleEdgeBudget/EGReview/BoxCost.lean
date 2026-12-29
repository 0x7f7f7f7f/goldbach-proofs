import Mathlib
import Conjectures.PaperProblems.CycleEdgeBudget.EGReview.Boxes

namespace CyclePartitionProof

/-! Integer rounding and real cost estimates for one hierarchy step. -/

namespace EGReview
open SimpleGraph Finset

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {S : Finset V}
  {B : List (Box V)} {Y : ℕ}

private theorem cover_size (B : List (Box V)) (S : Finset V)
    (h : ∀ v ∈ S, ∃ b ∈ B, v ∈ b.1) : S.card ≤ boxOrder B := by
  induction B generalizing S with
  | nil =>
    have hs : S = ∅ := eq_empty_iff_forall_notMem.mpr fun v hv => by simpa using h v hv
    rw [hs, card_empty]
    exact Nat.zero_le _
  | cons a B ih =>
    have hr : (S \ a.1).card ≤ boxOrder B := by
      apply ih
      intro v hv
      obtain ⟨b, hb, hmem⟩ := h v (mem_sdiff.mp hv).1
      rcases List.mem_cons.mp hb with rfl | hb
      · exact ((mem_sdiff.mp hv).2 hmem).elim
      · exact ⟨b, hb, hmem⟩
    change S.card ≤ a.1.card + boxOrder B
    rw [Nat.add_comm]
    exact card_le_card_sdiff_add_card.trans (Nat.add_le_add_right hr _)

/-- Multiplicity can only increase the assigned order. -/
theorem Boxes.order_le (h : Boxes G S Y B) : S.card ≤ boxOrder B :=
  cover_size B S h.cover

/-- The rounded stack size is at most e / 250 times the deletion threshold. -/
theorem box_rounding {T Y e : ℝ} (hT : 46 ≤ T) (he : 0 < e) (he1 : e ≤ 1)
    (hscale : 512 * T ≤ e * Y) :
    ∃ L : ℕ, 0 < L ∧ 2 * L + ⌈T⌉₊ ≤ ⌊Y⌋₊ + 1 ∧
      250 * (⌈T⌉₊ : ℝ) ≤ L * e := by
  let t := ⌈T⌉₊
  let y := ⌊Y⌋₊
  have ht : (t : ℝ) < T + 1 := Nat.ceil_lt_add_one (by linarith)
  have ht' : T ≤ (t : ℝ) := Nat.le_ceil _
  have hy : Y < (y : ℝ) + 1 := Nat.lt_floor_add_one _
  have hgap : 500 * (t : ℝ) ≤ ((y : ℝ) - t) * e := by
    have hte : (t : ℝ) * e ≤ t := mul_le_of_le_one_right (by positivity) he1
    linarith only [hscale, hte, hT, he1, ht, mul_lt_mul_of_pos_right hy he]
  have hy' : t < y := by
    have hpos : 0 < (y : ℝ) - t :=
      pos_of_mul_pos_left (show 0 < ((y : ℝ) - t) * e by linarith) he.le
    exact_mod_cast sub_pos.mp hpos
  let L := (y - t + 1) / 2
  have hL : (y : ℝ) - t ≤ 2 * L := by
    have hnat : y ≤ 2 * L + t := by unfold L; omega
    exact sub_le_iff_le_add.mpr (by exact_mod_cast hnat)
  refine ⟨L, by unfold L; omega, ?_, ?_⟩
  · change 2 * L + t ≤ y + 1
    unfold L
    omega
  · change 250 * (t : ℝ) ≤ (L : ℝ) * e
    linarith only [hgap, mul_le_mul_of_nonneg_right hL he.le]

/-- Rounded depth-first splitting, with all isolated vertices retained. -/
theorem small_boxes (G : SimpleGraph V) (S : Finset V) (hs : G.support ⊆ (S : Set V))
    {T Y e : ℝ} (hT : 46 ≤ T) (he : 0 < e) (he1 : e ≤ 1) (hscale : 512 * T ≤ e * Y)
    (hcy : ∀ z (c : G.Walk z z), c.IsCycle → (c.length : ℝ) < T) :
    ∃ B, Boxes G S ⌊Y⌋₊ B ∧ (boxOrder B : ℝ) ≤ (1 + 0.004 * e) * S.card := by
  obtain ⟨L, hl, hfit, hcost⟩ := box_rounding hT he he1 hscale
  have ht : 2 ≤ ⌈T⌉₊ := by
    exact_mod_cast (show (2 : ℝ) ≤ ⌈T⌉₊ from (by linarith : (2 : ℝ) ≤ T).trans (Nat.le_ceil _))
  have hc (z : V) (c : G.Walk z z) (h : c.IsCycle) : c.length ≤ ⌈T⌉₊ := by
    exact_mod_cast (hcy z c h).le.trans (Nat.le_ceil T)
  obtain ⟨B, hb, hsum⟩ := dfs_boxes G ht hl hfit hc S hs
  refine ⟨B, hb, ?_⟩
  have hsum' : (L : ℝ) * boxOrder B ≤ (S.card : ℝ) * ((L : ℝ) + ⌈T⌉₊) := by
    exact_mod_cast hsum
  apply (mul_le_mul_iff_right₀ (show 0 < (L : ℝ) by positivity)).mp
  linarith only [hsum', mul_le_mul_of_nonneg_right hcost (Nat.cast_nonneg (α := ℝ) S.card)]

/-- One stripping and splitting step on any assigned set of vertices.
The last implication restores the stripped cycles after the box partitions. -/
theorem scale_boxes_realized [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) (hs : G.support ⊆ (S : Set V)) {D e : ℝ}
    (hD : 0 < D) (he : 0 < e) (he1 : e ≤ 1) (hT : 46 ≤ 2 * D / e)
    (havg : 2 * (G.edgeFinset.card : ℝ) ≤ D * S.card) :
    ∃ (H : SimpleGraph V) (k : ℕ) (B : List (Box V)), H ≤ G ∧
      (k : ℝ) ≤ S.card * e / 4 ∧ Boxes H S ⌊1024 * D / e ^ 2⌋₊ B ∧
      (boxOrder B : ℝ) ≤ (1 + 0.004 * e) * S.card ∧
      Parts (G \ H) k ∧ (∀ n, Parts H n → Parts G (n + k)) := by
  obtain ⟨H, k, hle, hshort, hcost, hpaid, hlift⟩ := strip_realized G (2 * D / e)
  have hscale : 512 * (2 * D / e) ≤ e * (1024 * D / e ^ 2) := by
    apply le_of_eq
    field_simp
    ring
  obtain ⟨B, hb, hsize⟩ := small_boxes H S ((support_mono hle).trans hs) hT he he1 hscale hshort
  refine ⟨H, k, B, hle, ?_, hb, hsize, hpaid, hlift⟩
  rw [← mul_div_assoc, div_le_iff₀ he] at hcost
  apply (mul_le_mul_iff_right₀ hD).mp
  linarith only [hcost, mul_le_mul_of_nonneg_right havg he.le]

/-- One stripping and splitting step on any assigned set of vertices.
The last implication restores the stripped cycles after the box partitions. -/
theorem scale_boxes [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) (hs : G.support ⊆ (S : Set V)) {D e : ℝ}
    (hD : 0 < D) (he : 0 < e) (he1 : e ≤ 1) (hT : 46 ≤ 2 * D / e)
    (havg : 2 * (G.edgeFinset.card : ℝ) ≤ D * S.card) :
    ∃ (H : SimpleGraph V) (k : ℕ) (B : List (Box V)), H ≤ G ∧
      (k : ℝ) ≤ S.card * e / 4 ∧ Boxes H S ⌊1024 * D / e ^ 2⌋₊ B ∧
      (boxOrder B : ℝ) ≤ (1 + 0.004 * e) * S.card ∧
      (∀ n, Parts H n → Parts G (n + k)) := by
  obtain ⟨H, k, B, hle, hc, hb, hsize, _, hl⟩ :=
    scale_boxes_realized G S hs hD he he1 hT havg
  exact ⟨H, k, B, hle, hc, hb, hsize, hl⟩

end EGReview

end CyclePartitionProof
