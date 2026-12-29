import Conjectures.PaperProblems.CycleEdgeBudget.EGSharp.Rows
import Conjectures.PaperProblems.CycleEdgeBudget.EGDynamic.Decode

namespace CyclePartitionProof

/-!
# Simultaneous expansion-preserving vertex samples

Sparse predictions may be selected from the
observed cut, because the probability estimate covers all predictions
before the sample is chosen.
-/

open Finset SimpleGraph Real
open PrefixSelection.Routing.Growth

namespace EGSharp

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {p H : ℝ} {S X Y : Finset V}

private lemma substantial (hp : 0 < p)
    (deg : ∀ v, H ≤ (G.degree v : ℝ))
    (lower : ∀ v, 31/32*p*(G.degree v : ℝ) ≤ hit G S v)
    (disj : Disjoint X Y) (union : S = X ∪ Y)
    (sparse : flow G X Y < p*H/8*(X.card : ℝ)) :
    27/32*p*H ≤ X.card := by
  have hx : X ⊆ S := by rw [union]; exact subset_union_left
  have hy : S \ X = Y := by
    rw [union]; ext v
    have : v ∈ X → v ∉ Y := fun hv => Finset.disjoint_left.mp disj hv
    simp
    tauto
  have split (v) : hit G X v + hit G Y v = hit G S v := by
    simpa only [inter_eq_right.mpr hx,hy] using hit_split G S X v
  have row (v : V) (_ : v ∈ X) : 31/32*p*H - X.card ≤ hit G Y v := by
    have hv := mul_le_mul_of_nonneg_left (deg v) (by positivity : 0 ≤ 31/32*p)
    linarith only [hv,lower v,split v,hit_le G X v]
  have total : (X.card : ℝ)*(31/32*p*H - X.card) < p*H/8*X.card := by
    apply lt_of_le_of_lt _ sparse
    simpa only [sum_const,nsmul_eq_mul,flow] using sum_le_sum row
  by_contra! h
  linarith only [total, mul_le_mul_of_nonneg_left h.le (Nat.cast_nonneg (α := ℝ) X.card)]

lemma Ready.boundary (hS : Ready G p H S) (h : Budget (size V) p H)
    (deg : ∀ v, H ≤ (G.degree v : ℝ))
    (disj : Disjoint X Y) (union : S = X ∪ Y) (le : X.card ≤ Y.card) :
    p*H/8*(X.card : ℝ) ≤ flow G X Y := by
  by_contra! sparse
  have hx := substantial h.pos deg hS.lower disj union sparse
  obtain ⟨L,hl,correct⟩ := landmark h deg X hx
  obtain ⟨hm,low⟩ := decode h.pos h.height deg hS.lower hS.upper disj union le sparse correct
  let U := predicted G p H L
  have hp := mul_pos h.pos h.height
  have hlim : limit (size V) p H L.card < minor S U := by
    apply max_lt
    · change p*H/2 < minor S (predicted G p H L)
      linarith only [hm,hx,hp]
    · apply (div_lt_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 3) h.positive)).mpr
      change (L.card : ℝ) < minor S (predicted G p H L) * _
      linarith only [hl,mul_lt_mul_of_pos_right hm h.positive,
        mul_nonneg h.positive.le (Nat.cast_nonneg (α := ℝ) X.card)]
  have test := hS.tests L hS.small hlim
  linarith only [test,low,mul_lt_mul_of_pos_left hm hp]

theorem Ready.sample (hS : Ready G p H S) (h : Budget (size V) p H)
    (deg : ∀ v, H ≤ (G.degree v : ℝ)) : Sample G p H S := by
  refine ⟨hS.small,hS.lower,hS.upper,?_⟩
  intro X hx
  have hd : Disjoint X (S \ X) :=
    Finset.disjoint_left.mpr fun _ hx hy => (mem_sdiff.mp hy).2 hx
  have he : S = X ∪ (S \ X) := (union_sdiff_of_subset hx).symm
  change _ ≤ flow G (S \ X) X
  rcases le_total X.card (S \ X).card with hl|hl
  · rw [min_eq_left (Nat.cast_le.mpr hl),flow_comm]
    exact hS.boundary h deg hd he hl
  · rw [min_eq_right (Nat.cast_le.mpr hl)]
    exact hS.boundary h deg hd.symm (by rw [union_comm,← he]) hl

/-- Three vertex-disjoint samples each preserve all cuts up to a factor
of p/8, and have every original vertex's sample-neighbour count within
one thirty-second of its mean. -/
theorem samples (E : Expands G H) (hn : 2 ≤ Fintype.card V)
    (hh : 0 < H) (hp : 0 < p) (small : p ≤ 1/256)
    (room : 2^22 * Real.log (2*size V)^2 ≤ p*H^2/size V) :
    ∃ S : Fin 3 → Finset V, (Pairwise fun i j => Disjoint (S i) (S j)) ∧
      ∀ i, Sample G p H (S i) := by
  obtain ⟨x⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card V by omega)
  have deg := E.degree hn
  have below : H ≤ size V := (deg x).trans
    (Nat.cast_le.mpr (G.degree_lt_card_verts x).le)
  have h : Budget (size V) p H := ⟨by unfold size; exact_mod_cast hn,hp,hh,below,room⟩
  obtain ⟨S,hs,ready⟩ := ready_samples h E deg small
  exact ⟨S,hs,fun i => (ready i).sample h deg⟩

end EGSharp

end CyclePartitionProof
