import Conjectures.TriangleLogSaving.Ek04.QBase

open Finset ArithmeticFunction Filter
noncomputable section
namespace EK04.Q

def collisions (R : ℕ) (X : Parts) (p : ℕ) : Finset (Parts × Parts) :=
  (X.powerset ×ˢ X.powerset).filter fun z =>
    num z.1 * p ≤ num z.2 * R^10 ∧ num z.2 ≤ num z.1 * p * R^10

def witnesses (R : ℕ) (X : Parts) (p : ℕ) : Finset Parts :=
  ((collisions R X p).image fun z => insert p z.1) ∪ ((collisions R X p).image Prod.snd)

variable {R : ℕ} {S T A B : Parts}

private theorem diverge {p : ℕ} (ha : A ⊆ S ∪ T) (hb : B ⊆ S ∪ T)
    (hpa : p ∈ A) (hpb : p ∉ B) (hc : close R (num A) (num B)) :
    A ∈ witnesses R (S ∪ T.erase p) p ∧ B ∈ witnesses R (S ∪ T.erase p) p := by
  have ha' : A.erase p ⊆ S ∪ T.erase p := by
    intro x hx
    obtain ⟨hne,hx⟩ := mem_erase.mp hx
    exact mem_union.mpr ((mem_union.mp (ha hx)).imp_right fun h => mem_erase.mpr ⟨hne,h⟩)
  have hb' : B ⊆ S ∪ T.erase p := by
    intro x hx
    have hne : x ≠ p := fun h => hpb (h ▸ hx)
    exact mem_union.mpr ((mem_union.mp (hb hx)).imp_right fun h => mem_erase.mpr ⟨hne,h⟩)
  have hn : num (A.erase p) * p = num A := by
    rw [mul_comm, ← num_insert (notMem_erase p A),insert_erase hpa]
  have hh : (A.erase p, B) ∈ collisions R (S ∪ T.erase p) p := by
    refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_powerset.mpr ha',mem_powerset.mpr hb'⟩,?_⟩
    change num (A.erase p) * p ≤ num B * R^10 ∧ num B ≤ num (A.erase p) * p * R^10
    rw [hn, mul_comm (num B), mul_comm (num A)]
    exact hc
  exact ⟨mem_union.mpr (.inl (mem_image.mpr ⟨_,hh,insert_erase hpa⟩)),
    mem_union.mpr (.inr (mem_image.mpr ⟨_,hh,rfl⟩))⟩

private theorem split_num (hd : Disjoint S T) (ha : A ⊆ S ∪ T) :
    A = A ∩ S ∪ A ∩ T ∧ num A = num (A ∩ S) * num (A ∩ T) := by
  have he : A = A ∩ S ∪ A ∩ T := by
    ext x
    simp only [mem_union,mem_inter]
    constructor
    · intro hx
      rcases mem_union.mp (ha hx) with h|h
      · exact .inl ⟨hx,h⟩
      · exact .inr ⟨hx,h⟩
    · exact fun h => h.elim And.left And.left
  exact ⟨he,(congrArg num he).trans (num_union
    (hd.mono (inter_subset_right) (inter_subset_right)))⟩

private theorem same_layer (ht : Pr T) (hd : Disjoint S T)
    (ha : A ⊆ S ∪ T) (hb : B ⊆ S ∪ T) (hne : B ≠ A)
    (hc : close R (num A) (num B)) (he : A ∩ T = B ∩ T) :
    A ∩ S ∈ bad R S := by
  obtain ⟨ha1,ha2⟩ := split_num hd ha
  obtain ⟨hb1,hb2⟩ := split_num hd hb
  refine mem_bad.mpr ⟨inter_subset_right, B ∩ S, inter_subset_right, ?_, ?_⟩
  · intro h
    apply hne
    exact hb1.trans ((congrArg₂ (· ∪ ·) h he.symm).trans ha1.symm)
  · have hpos : 0 < num (B ∩ T) := (ht.sub inter_subset_right).pos
    rw [close, ha2, hb2, he, ← mul_assoc, ← mul_assoc] at hc
    exact ⟨Nat.le_of_mul_le_mul_right hc.1 hpos, Nat.le_of_mul_le_mul_right hc.2 hpos⟩

theorem bad_card (R : ℕ) (ht : Pr T) (hd : Disjoint S T) :
    (bad R (S ∪ T)).card ≤ (bad R S).card * 2^T.card +
      ∑ p ∈ T, 2 * (collisions R (S ∪ T.erase p) p).card := by
  let old := ((bad R S) ×ˢ T.powerset).image fun z => z.1 ∪ z.2
  let fresh (p : ℕ) := witnesses R (S ∪ T.erase p) p
  have hsub : bad R (S ∪ T) ⊆ old ∪ T.biUnion fresh := by
    intro A hA
    obtain ⟨ha,B,hb,hne,hc⟩ := mem_bad.mp hA
    by_cases he : A ∩ T = B ∩ T
    · have ha' := same_layer ht hd ha hb hne hc he
      exact mem_union.mpr (.inl (mem_image.mpr ⟨(A ∩ S,A ∩ T),mem_product.mpr
        ⟨ha',mem_powerset.mpr inter_subset_right⟩,(split_num hd ha).1.symm⟩))
    refine mem_union.mpr (.inr (mem_biUnion.mpr ?_))
    by_contra hn
    apply he
    ext p
    rw [mem_inter,mem_inter]
    constructor
    · rintro ⟨hpa,hpt⟩
      refine ⟨?_,hpt⟩
      exact Classical.byContradiction fun hpb => hn ⟨p,hpt,(diverge ha hb hpa hpb hc).1⟩
    · rintro ⟨hpb,hpt⟩
      refine ⟨?_,hpt⟩
      exact Classical.byContradiction fun hpa => hn ⟨p,hpt,(diverge hb ha hpb hpa
        (show close R (num B) (num A) from ⟨hc.2,hc.1⟩)).2⟩
  refine ((card_le_card hsub).trans (card_union_le _ _)).trans (Nat.add_le_add ?_ ?_)
  · exact card_image_le.trans (by rw [card_product,card_powerset])
  · refine card_biUnion_le.trans (sum_le_sum fun p _ => ?_)
    rw [two_mul]
    exact (card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le)

end EK04.Q
