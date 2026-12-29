import Conjectures.PaperProblems.CycleEdgeBudget.EGSharp.Prediction
import Conjectures.PaperProblems.CycleEdgeBudget.EGSharp.Landmark

namespace CyclePartitionProof

/-!
# Decoding an approximate cut prediction

Each error vertex pays at least 7/16 of its scaled degree to the old
cut. Charging in both directions separately controls the two new side
sizes and all newly crossing edges.
-/

open Finset SimpleGraph
open PrefixSelection.Routing.Growth

namespace EGSharp

variable {V : Type*} [DecidableEq V] [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {p H : ℝ}

private theorem decode_error {A B E : Finset V} (hp : 0 < p)
    (deg : ∀ v, H ≤ (G.degree v : ℝ)) (sub : E ⊆ A)
    (cross : ∀ v ∈ E, 7/16*p*(G.degree v : ℝ) ≤ hit G B v)
    (total : ∀ v, hit G A v + hit G B v ≤ 33/32*p*(G.degree v : ℝ)) :
    7/16*(p*H)*(E.card : ℝ) ≤ flow G A B ∧
    14*flow G E A ≤ 19*flow G A B := by
  have hm := flow_mono G sub B
  constructor
  · apply le_trans _ hm
    calc
      _ = ∑ _ ∈ E, 7/16*(p*H) := by rw [sum_const,nsmul_eq_mul,mul_comm]
      _ ≤ _ := sum_le_sum fun v hv => by
        linarith only [cross v hv,mul_le_mul_of_nonneg_left (deg v) hp.le]
  apply le_trans _ (mul_le_mul_of_nonneg_left hm (by norm_num : (0:ℝ) ≤ 19))
  unfold flow
  rw [Finset.mul_sum,Finset.mul_sum]
  exact sum_le_sum fun v hv => by linarith only [cross v hv,total v]

theorem decode {S X Y U : Finset V} (hp : 0 < p) (hh : 0 < H)
    (deg : ∀ v, H ≤ (G.degree v : ℝ))
    (lower : ∀ v, 31/32*p*(G.degree v : ℝ) ≤ hit G S v)
    (upper : ∀ v, hit G S v ≤ 33/32*p*(G.degree v : ℝ))
    (disj : Disjoint X Y) (union : S = X ∪ Y) (le : X.card ≤ Y.card)
    (sparse : flow G X Y < p*H/8*(X.card : ℝ)) (classify : Classifies G p X U) :
    5/7*(X.card : ℝ) < minor S U ∧
    flow G (U ∩ S) (missing U ∩ S) < 13/28*(p*H)*X.card := by
  have split (v : V) : hit G X v + hit G Y v = hit G S v := by
    have hx : X ⊆ S := by rw [union]; exact subset_union_left
    have hy : S \ X = Y := by
      ext w
      rw [union,mem_sdiff,mem_union]
      exact ⟨fun hw => hw.1.resolve_left hw.2,
        fun hw => ⟨Or.inr hw,fun h => Finset.disjoint_left.mp disj h hw⟩⟩
    have hs := hit_split G S X v
    rwa [inter_eq_right.mpr hx,hy] at hs
  have crossX (v : V) (hv : v ∈ X \ U) : 7/16*p*(G.degree v : ℝ) ≤ hit G Y v := by
    have h := lt_of_not_ge (mt (classify v).1 (mem_sdiff.mp hv).2)
    linarith only [h,lower v,split v]
  have crossY (v : V) (hv : v ∈ Y ∩ U) : 7/16*p*(G.degree v : ℝ) ≤ hit G X v := by
    have h := lt_of_not_ge (fun hn => (classify v).2 hn (mem_inter.mp hv).2)
    linarith only [h]
  obtain ⟨hx,hfx⟩ := decode_error hp deg sdiff_subset crossX
    (fun v => (split v).le.trans (upper v))
  obtain ⟨hy,hfy⟩ := decode_error hp deg inter_subset_left crossY
    (fun v => by rw [add_comm,split]; exact upper v)
  rw [flow_comm G Y X] at hy hfy
  have keep (A B E : Finset V) (ha : X.card ≤ A.card) (sub : A ⊆ B ∪ E)
      (cost : 7/16*(p*H)*(E.card : ℝ) ≤ flow G X Y) :
      5/7*(X.card : ℝ) < B.card := by
    have count : (X.card:ℝ) ≤ (B.card:ℝ) + E.card := by
      exact_mod_cast ha.trans ((card_le_card sub).trans (card_union_le _ _))
    have small : (E.card:ℝ) < 2/7*(X.card:ℝ) := by
      apply (mul_lt_mul_iff_right₀ (mul_pos hp hh)).mp
      linarith only [cost,sparse]
    linarith only [count,small]
  have hm : missing U ∩ S = S \ U := by ext; simp [missing,and_comm]
  unfold minor
  rw [hm,inter_comm U S]
  refine ⟨lt_min ?_ ?_,?_⟩
  · apply keep X _ _ le_rfl _ hx
    intro v hv
    simp only [union,mem_union,mem_inter,mem_sdiff]
    tauto
  · apply keep Y _ _ le _ hy
    intro v hv
    simp only [union,mem_union,mem_inter,mem_sdiff]
    tauto
  linarith only [change_cut G disj union U,hfx,hfy,sparse]

end EGSharp

end CyclePartitionProof
