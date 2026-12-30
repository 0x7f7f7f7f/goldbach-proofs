import Conjectures.CaccettaHaggkvist.LinearWedgeSparseCommonArrivalElimination.Sub

noncomputable section
open Finset
open scoped Classical
namespace SparseD
variable {V : Type} [Fintype V] {D : V → V → Prop} {q r s T H C i : ℕ}
  {M : Finset (Finset V)} {w : Finset V → ℕ → Option (Finset V)}

/- Work separately for each destination. Each reverse step can lose
   one internal neighbour plus the excess size of the next layer.
   Allowing one extra step recovers all the previous direct arrivals. -/
variable {B : Finset V} {z : V}

def good (D : V → V → Prop) (B : Finset V) (z : V) (j t : ℕ) :=
  (G D j B).filter (fun x => reach D x z t)

theorem gl (D : V → V → Prop) (j : ℕ) (B : Finset V) :
    G D j B ⊆ L D j B := sdiff_subset

theorem gb (D : V → V → Prop) (B : Finset V) (z : V) (j t : ℕ) :
    good D B z j t ⊆ G D j B := filter_subset _ _

theorem extendGood {j a b : ℕ} (h : a ≤ b) : good D B z j a ⊆ good D B z j b := by
  intro x hx
  obtain ⟨hx,n,hn,hw⟩ := mem_filter.mp hx
  exact mem_filter.mpr ⟨hx,n,mem_Icc.mpr ⟨(mem_Icc.mp hn).1,(mem_Icc.mp hn).2.trans h⟩,hw⟩

omit [Fintype V] in
theorem reach_step {x y z : V} {t : ℕ} (h : D x y) (hr : reach D y z t) :
    reach D x z (t+1) := by
  obtain ⟨n,hn,hw⟩ := hr
  have hop : walk D 1 x y := by
    refine ⟨fun a => if a=0 then x else y,by simp,by simp,?_⟩
    intro k hk
    have : k=0 := by omega
    subst k
    simpa
  exact ⟨1+n,mem_Icc.mpr (by have := mem_Icc.mp hn; omega),extendWalk hop hw⟩

private theorem row_cost {X Y A A' T : Finset V} {x : V}
    (h : row D x ⊆ X ∪ Y) (ha : A ⊆ A') (ht : T ⊆ Y)
    (he : (row D x ∩ (X \ A')).card ≤ 1)
    (hn : ∀ y ∈ row D x, y ∉ A ∧ y ∉ T) :
    (row D x).card + A.card + T.card ≤ A'.card + Y.card + 1 := by
  have sub : row D x ⊆ (row D x ∩ (X \ A')) ∪ (A' \ A) ∪ (Y \ T) := by
    intro y hy
    obtain ⟨ha',ht'⟩ := hn y hy
    rcases mem_union.mp (h hy) with hx|hx
    · apply mem_union.mpr
      left
      by_cases hya : y ∈ A'
      · exact mem_union_right _ (mem_sdiff.mpr ⟨hya,ha'⟩)
      · exact mem_union_left _ (mem_inter.mpr ⟨hy,mem_sdiff.mpr ⟨hx,hya⟩⟩)
    · exact mem_union_right _ (mem_sdiff.mpr ⟨hx,ht'⟩)
  have hh := (card_le_card sub).trans ((card_union_le ..).trans
    (Nat.add_le_add_right (card_union_le ..) _))
  rw [card_sdiff_of_subset ha,card_sdiff_of_subset ht] at hh
  have := card_le_card ha
  have := card_le_card ht
  omega

theorem push_row (hq : 10^9 ≤ q) (_hr : q ≤ r) (hrs : 20000*r ≤ 20001*q) (hH : 2500*H ≤ q)
    (hs : Safe D q) (hd : ∀ x, r ≤ (row D x).card) (hl : checkLayers D r H B i)
    {j : ℕ} (hj : j ∈ Icc 1 i) (z : V) (t : ℕ) :
    good D B z j (t+1) = G D j B ∨
    (good D B z j t).card + (good D B z (j+1) t).card ≤
      (good D B z j (t+1)).card + ((L D (j+1) B).card - r) + 1 := by
  by_cases he : good D B z j (t+1) = G D j B
  · exact .inl he
  right
  have h1 := mem_Icc.mp hj
  have hsize := (card_le_card (gl D j B)).trans (hl.1 j (mem_Icc.mpr (by omega)))
  let U := G D j B \ good D B z j (t+1)
  have hu : U.Nonempty := sdiff_nonempty.mpr (fun sub => he (Subset.antisymm (gb ..) sub))
  have hp : ∃ x ∈ U, (row D x ∩ U).card ≤ 1 := by
    by_contra! hh
    have maxu : U.card ≤ (G D j B).card := card_le_card sdiff_subset
    have ho := hs U hu 2 (by omega) (by omega) (fun x hx => hh x hx)
    omega
  obtain ⟨x,hx,hc⟩ := hp
  obtain ⟨hx,hx'⟩ := mem_sdiff.mp hx
  have hn (y) (hy : y ∈ row D x) (j' : ℕ) : y ∉ good D B z j' t :=
    fun h => hx' (mem_filter.mpr ⟨hx,reach_step (mem_filter.mp hy).2 (mem_filter.mp h).2⟩)
  have hy := row_cost ((hl.2.1 j hj).2.1 x hx) (extendGood (show t ≤ t+1 by omega))
    ((gb D B z (j+1) t).trans (gl ..)) hc (fun y h => ⟨hn y h j,hn y h (j+1)⟩)
  have := hd x
  omega
