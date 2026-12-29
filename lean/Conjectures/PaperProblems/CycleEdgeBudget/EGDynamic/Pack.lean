import Conjectures.PaperProblems.CycleEdgeBudget.EGDynamic.Route

namespace CyclePartitionProof

/-!
# Simultaneous routing with real expansion and length parameters

Use the greedy extension and team accounting of PrefixSelection.Routing.
The threshold for declaring a vertex busy uses the floor of q. A joint
estimate for busy vertices and residual degrees absorbs the rounding.
-/

open Finset SimpleGraph PrefixSelection.Routing

namespace EGSharp.Dynamic

variable {V : Type*} [DecidableEq V] [Fintype V] {q L : ℝ}

/-- Charge the busy set and the degree threshold together. -/
private theorem busy_joint (E : Finset (Sym2 V)) (hq : 3 ≤ q)
    (he : 48*(E.card:ℝ) ≤ q^2) :
    12*((busy E ⌊q⌋₊).card : ℝ) + 3*(⌊q⌋₊:ℝ) ≤ 5*q := by
  let d := ⌊q⌋₊
  have count : (busy E d).card*d ≤ 8*E.card := by
    calc
      _ = ∑ _ ∈ busy E d, d := by simp
      _ ≤ ∑ v ∈ busy E d, 4*(adjacentIn E v).card :=
        sum_le_sum fun _ hv => (mem_filter.mp hv).2
      _ ≤ ∑ v, 4*(adjacentIn E v).card :=
        sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _)
      _ ≤ _ := by rw [← Finset.mul_sum]; linarith [sum_adjacent E]
  have hc : ((busy E d).card : ℝ)*d ≤ 8*(E.card:ℝ) := by exact_mod_cast count
  have hd : (d:ℝ) ≤ q := Nat.floor_le (by linarith)
  have hu : q < (d:ℝ)+1 := Nat.lt_floor_add_one q
  have hr : 0 ≤ (q-d)*(3*(d:ℝ)-2*q) :=
    mul_nonneg (sub_nonneg.mpr hd) (by linarith only [hu,hq])
  have hp : 0 < (d:ℝ) := by linarith only [hu,hq]
  apply (mul_le_mul_iff_left₀ hp).mp
  linarith only [hc,he,hr]

private theorem mul_floor_bound {u m : ℕ} (h : u ≤ m*⌊L⌋₊) (hL : 0 ≤ L) :
    (u:ℝ) ≤ m*L :=
  calc
    _ ≤ (m:ℝ)*⌊L⌋₊ := by exact_mod_cast h
    _ ≤ _ := mul_le_mul_of_nonneg_left (Nat.floor_le hL) (Nat.cast_nonneg _)

variable {I T : Type*} [DecidableEq I] [DecidableEq T]
    {G : SimpleGraph V} [DecidableRel G.Adj] {S : Finset V}

/-- Greedy routing with the improved two-layer growth estimate. -/
theorem pack_four (he : ExpandsOn G S q)
    (hmin : ∀ v, q ≤ ((G.neighborFinset v ∩ S).card : ℝ))
    (hq : 0 < q) (hL : 4*Real.sqrt ((S.card:ℝ)/q)+4 ≤ L)
    (req : I → Demand V T) (R : Finset I) (F : Finset (Sym2 V)) {k Δ z b : ℕ}
    (hwidth : 12*((k:ℝ)+Δ+z+b*L+4) ≤ q)
    (harea : 48*(R.card*L) ≤ q^2)
    (hload : ∀ v, hits req R v ≤ k)
    (hF : ∀ v, (adjacentIn F v).card ≤ Δ)
    (havoid : ∀ i ∈ R, (req i).avoid.card ≤ z)
    (hteam : ∀ i ∈ R, (R.filter fun j => (req i).team = (req j).team).card ≤ b) :
    ∃ Q : Paths G req, Packed req S F ⌊q⌋₊ ⌊L⌋₊ R Q ∧
      ∀ v, 4*((adjacentIn (edges R Q) v).card : ℝ) ≤ q+8+4*k := by
  have hL0 : 0 ≤ L := le_trans (by positivity) hL
  have hq48 : 48 ≤ q := by
    have hr : 0 ≤ (k:ℝ) + Δ + z + b*L := by positivity
    linarith only [hr,hwidth]
  have aux : ∀ U : Finset I, U ⊆ R →
      ∃ Q : Paths G req, Packed req S F ⌊q⌋₊ ⌊L⌋₊ U Q := by
    intro U
    induction U using Finset.induction_on with
    | empty =>
      intro _
      have hp (i : I) := route he hmin hq hL ∅ ∅ (req i).ne (by
        intro v
        simp [adjacentIn]
        linarith only [hq48])
      choose Q _ using hp
      exact ⟨Q,by constructor <;> simp [edges,adjacentIn]⟩
    | @insert i U hi ih =>
      intro hU
      have hiR := hU (mem_insert_self i U)
      have hs := (insert_subset_iff.mp hU).2
      obtain ⟨Q,h⟩ := ih hs
      have hec := mul_floor_bound
        (h.cost.trans (Nat.mul_le_mul_right _ (card_le_card hs))) hL0
      have hb := busy_joint (edges U Q) (show 3 ≤ q by linarith only [hq48])
        (by linarith only [hec,harea])
      have hget := card_le_card (filter_subset_filter
        (fun j => (req i).team = (req j).team) hs)
      have ht := mul_floor_bound
        ((h.team_cost i).trans (Nat.mul_le_mul_right _ (hget.trans (hteam i hiR)))) hL0
      let W := (req i).avoid ∪ others U Q i ∪ busy (edges U Q) ⌊q⌋₊
      have sw : (W.card:ℝ) ≤ (z:ℝ) + (others U Q i).card +
          (busy (edges U Q) ⌊q⌋₊).card := by
        have hx := card_union_le (req i).avoid (others U Q i)
        have hy := card_union_le ((req i).avoid ∪ others U Q i) (busy (edges U Q) ⌊q⌋₊)
        have hz := havoid i hiR
        exact_mod_cast (show W.card ≤ z + (others U Q i).card +
          (busy (edges U Q) ⌊q⌋₊).card by unfold W; omega)
      have deg (v : V) :
          4*((adjacentIn (F ∪ edges U Q) v).card : ℝ) ≤
            4*(Δ:ℝ) + ⌊q⌋₊ + 8 + 4*k := by
        have hv : hits req U v ≤ k :=
          (card_le_card (filter_subset_filter _ hs)).trans (hload v)
        have hx := hF v
        have hy := h.bound v
        have hu := card_adjacent_union F (edges U Q) v
        exact_mod_cast (show 4*(adjacentIn (F ∪ edges U Q) v).card ≤
          4*Δ + ⌊q⌋₊ + 8 + 4*k by omega)
      obtain ⟨p,hp⟩ := route he hmin hq hL W (F ∪ edges U Q) (req i).ne (by
        intro v
        linarith only [deg v,sw,ht,hb,hwidth])
      exact ⟨_,h.extend hi p hp⟩
  obtain ⟨Q,h⟩ := aux R Subset.rfl
  refine ⟨Q,h,fun v => ?_⟩
  have hn := (h.bound v).trans (Nat.add_le_add_left (Nat.mul_le_mul_left 4 (hload v)) _)
  have hr : 4*((adjacentIn (edges R Q) v).card : ℝ) ≤ (⌊q⌋₊:ℝ)+8+4*k := by
    exact_mod_cast hn
  linarith only [hr,Nat.floor_le hq.le]

/-- Simultaneous routing under length, width and area constraints. -/
theorem pack (he : ExpandsOn G S q)
    (hmin : ∀ v, q ≤ ((G.neighborFinset v ∩ S).card : ℝ))
    (hq : 0 < q) (hL : 6*Real.sqrt ((S.card:ℝ)/q)+4 ≤ L)
    (req : I → Demand V T) (R : Finset I) (F : Finset (Sym2 V)) {k Δ z b : ℕ}
    (hwidth : 12*((k:ℝ)+Δ+z+b*L+4) ≤ q)
    (harea : 48*(R.card*L) ≤ q^2)
    (hload : ∀ v, hits req R v ≤ k)
    (hF : ∀ v, (adjacentIn F v).card ≤ Δ)
    (havoid : ∀ i ∈ R, (req i).avoid.card ≤ z)
    (hteam : ∀ i ∈ R, (R.filter fun j => (req i).team = (req j).team).card ≤ b) :
    ∃ Q : Paths G req, Packed req S F ⌊q⌋₊ ⌊L⌋₊ R Q ∧
      ∀ v, 4*((adjacentIn (edges R Q) v).card : ℝ) ≤ q+8+4*k := by
  exact pack_four he hmin hq (L := L)
    (by linarith only [hL, Real.sqrt_nonneg ((S.card:ℝ)/q)])
    req R F hwidth harea hload hF havoid hteam


end EGSharp.Dynamic

end CyclePartitionProof
