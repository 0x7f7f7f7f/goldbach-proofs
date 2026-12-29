import Conjectures.ArxivProblems.ScaledRainbowCover.Prices
import Mathlib.Data.Fintype.BigOperators

open Finset
open scoped Classical
namespace PartitionCuts.Cover.Scaled

lemma count_hits {J X : Type} [Fintype J] [Fintype X] [DecidableEq X] (E : J → Finset X) :
    (∑ i, (E i).card) = ∑ x, #{i | x ∈ E i} := by
  simp_rw [card_filter]
  rw [sum_comm]
  simp

variable {I V : Type} [LinearOrder V] {F : I → Finset (Finset V)} {d z : ℕ}

/- Charge a column if an unavailable packet is small by either criterion.
   The second criterion guarantees a large packet for use as a reserve. -/
def Short (F : I → Finset (Finset V)) (d : ℕ) (i : I) : Prop :=
  ∃ A ∈ F i, (3*A.card+(F i).card ≤ d+6 ∨ 16*A.card ≤ d) ∧
    ¬ Ready F d (quota F d i) A

lemma long_first {i : I} (x : Pair F d i) (hn : ¬ Gain F d) (hs : ¬ Short F d i) :
    d/16+1 ≤ x.first.card := by
  by_contra h
  have hready : Ready F d (quota F d i) x.first := by
    by_contra h'
    exact hs ⟨_,x.left,.inr (by omega),h'⟩
  refine hn (single_anchor x.row x.right (show (F i).card ≤ quota F d i from
    Nat.le_add_right _ _) ?_)
  intro B hb hne
  by_cases he : B = x.first
  · exact he.symm ▸ hready
  exact x.rich B hb he hne

lemma long_pair {i : I} (ht : Row (F i) d) (hd : 0 < d) (hn : ¬ Gain F d)
    (hs : ¬ Short F d i) : Nonempty (Pair F d i) := by
  apply row_cases hd ht hn
  rintro ⟨A,ha,hb,hc⟩
  exact hs ⟨A,ha,.inl hb,hc⟩

variable [Fintype V]

private lemma mark_price {A W : Finset V} {b : ℕ} (hd : 224 ≤ d) (hz : z^2 ≤ d+1)
    (hb : b ≤ d) (h : Disjoint A W) (ha : 3*A.card+b ≤ d+6 ∨ 16*A.card ≤ d)
    (hw : A.card + W.card ≤ d + (b + d/12)) :
    z*(d+d/12) * Fintype.card (V → Fin 4) ≤ (markEvent A W).card * (2340*2^d) := by
  have ht : A.card + W.card ≤ Fintype.card V := by
    rw [← card_union_of_disjoint h]
    exact card_le_univ _
  have hc : (markEvent A W).card = 3^W.card * 4^(Fintype.card V - (A.card+W.card)) := by
    unfold markEvent
    rw [error_fiber (A ∪ W) W _ subset_union_right,card_union_of_disjoint h]
    simp
  rw [hc,Fintype.card_fun,Fintype.card_fin]
  let u := Fintype.card V - (A.card+W.card)
  calc
    _ = z*(d+d/12)*4^(A.card+W.card)*4^u := by
      rw [mul_assoc (z*(d+d/12)),← pow_add,Nat.add_sub_of_le ht]
    _ ≤ 2340*2^d*3^W.card*4^u := Nat.mul_le_mul_right _ (short_price d z _ _ _ hd hz hb ha hw)
    _ = _ := by unfold u; ring

theorem short_bound (hd : 224 ≤ d) (hz : z^2 ≤ d+1)
    (ht : ∀ i, Row (F i) d) (J : Finset I) (hm : ∀ i ∈ J, Short F d i) :
    z*J.card ≤ 2340*2^d := by
  have ex (i : ↥J) : ∃ A W : Finset V, A ∈ F i ∧ Disjoint A W ∧
      (3*A.card+(F i).card ≤ d+6 ∨ 16*A.card ≤ d) ∧ A.card+W.card ≤ d+quota F d i ∧
      ∀ C : Finset I, (∀ j ∈ C, ∃ B ∈ F j, A.card ≤ B.card ∧ Disjoint B W) →
        C.card < d+d/12 := by
    obtain ⟨A,ha,hs,h⟩ := hm i i.property
    unfold Ready at h
    push Not at h
    obtain ⟨W,hD,hw,hN⟩ := h
    refine ⟨A,W,ha,hD,hs,hw,?_⟩
    intro C hC
    by_contra! hg
    obtain ⟨j,hj,hbad⟩ := hN C ((Nat.add_le_add (ht i).length (le_refl _)).trans hg)
    obtain ⟨B,hb,hb',hdb⟩ := hC j hj
    exact hbad B hb hb' hdb
  choose A W hA hD hS hW hN using ex
  let E := fun i => markEvent (A i) (W i)
  let X := V → Fin 4
  have hsum : ∑ i, (E i).card ≤ Fintype.card X * (d+d/12) := by
    rw [count_hits]
    refine (sum_le_sum (g:=fun _ => d+d/12) ?_).trans_eq (by simp [X])
    intro x _
    let Y := univ.filter fun i => x ∈ E i
    change Y.card ≤ _
    by_cases h : Y.Nonempty
    · obtain ⟨i,hi,hmin⟩ := exists_min_image Y (fun i => (A i).card) h
      have hsmall : (Y.image Subtype.val).card < d+d/12 := by
        apply hN i
        intro j hj
        obtain ⟨k,hk,rfl⟩ := mem_image.mp hj
        exact ⟨A k,hA k,hmin k hk,
          mark_cross (hD k) (mem_filter.mp hk).2 (mem_filter.mp hi).2⟩
      rw [card_image_of_injective _ Subtype.val_injective] at hsmall
      exact hsmall.le
    rw [not_nonempty_iff_eq_empty.mp h,card_empty]
    exact Nat.zero_le _
  apply Nat.le_of_mul_le_mul_right _ (show 0 < (d+d/12)*Fintype.card X by
    exact Nat.mul_pos (by omega) Fintype.card_pos)
  calc
    _ = ∑ _i : ↥J, z*(d+d/12)*Fintype.card X := by simp; ring
    _ ≤ ∑ i, (E i).card * (2340*2^d) := sum_le_sum fun i _ =>
      mark_price hd hz (ht i).length (hD i) (hS i) (hW i)
    _ = (∑ i, (E i).card) * (2340*2^d) := (sum_mul _ _ _).symm
    _ ≤ Fintype.card X * (d+d/12) * (2340*2^d) := Nat.mul_le_mul_right _ hsum
    _ = _ := by ring

end PartitionCuts.Cover.Scaled
