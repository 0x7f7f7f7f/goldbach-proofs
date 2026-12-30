import Conjectures.CaccettaHaggkvist.LinearWedgeSparseCommonArrivalElimination.Defs

noncomputable section
open Finset
open scoped Classical
namespace SparseD
variable {V : Type} [Fintype V] {D : V → V → Prop} {q r s T H C i : ℕ}
  {M : Finset (Finset V)} {w : Finset V → ℕ → Option (Finset V)}

-- The task description motivated the use of sparse common arrivals.
-- Remove the rows with few internal heads all at once. If there are too few
-- of them, the remaining set has minimum internal outdegree at least two.
private theorem sparse_rows {A : Finset V} {m : ℕ} (hs : Safe D q) (hq : 1 ≤ q)
    (hlo : 2*m ≤ A.card) (hhi : A.card ≤ 2*q) :
    ∃ S ⊆ A, S.card = 2*m ∧ ∀ x ∈ S, (row D x ∩ A).card ≤ 2*m+1 := by
  let E := A.filter (fun x => (row D x ∩ A).card ≤ 2*m+1)
  have hE : E ⊆ A := filter_subset _ _
  have hsize : 2*m ≤ E.card := by
    by_contra! hsmall
    have hn : (A \ E).Nonempty := sdiff_nonempty_of_card_lt_card (hsmall.trans_le hlo)
    have hsafe := hs (A \ E) hn 2 (by omega) (by omega)
    have hdeg : ∀ x ∈ A \ E, 2 ≤ (row D x ∩ (A \ E)).card := by
      intro x hx
      obtain ⟨hxa, hxe⟩ := mem_sdiff.mp hx
      have hlarge : ¬ (row D x ∩ A).card ≤ 2*m+1 :=
        fun h => hxe (mem_filter.mpr ⟨hxa, h⟩)
      have hc : row D x ∩ A ⊆ (row D x ∩ (A \ E)) ∪ E := by
        intro y hy
        obtain ⟨hyr, hya⟩ := mem_inter.mp hy
        by_cases he : y ∈ E
        · exact mem_union.mpr (.inr he)
        · exact mem_union.mpr (.inl (mem_inter.mpr ⟨hyr, mem_sdiff.mpr ⟨hya, he⟩⟩))
      have := (card_le_card hc).trans (card_union_le _ _)
      omega
    have := (hsafe hdeg).trans (card_le_card sdiff_subset)
    omega
  obtain ⟨S, hS, hcard⟩ := exists_subset_card_eq hsize
  exact ⟨S, hS.trans hE, hcard, fun _ hx => (mem_filter.mp (hS hx)).2⟩

theorem targets (hq : 10^9 ≤ q) (hr : q ≤ r) (hrs : 20000*r ≤ 20001*q) (hH : 2500*H ≤ q)
    (hs : Safe D q) (hd : ∀ x, r ≤ (row D x).card) {A B : Finset V}
    (ha : r ≤ A.card + 9) (ha' : A.card ≤ r+H)
    (hb : r-1 ≤ B.card) (hb' : B.card ≤ r) (hout : ∀ x ∈ A, row D x ⊆ A ∪ B) :
    ∃ Z ⊆ B, q/2 ≤ Z.card ∧ ∀ z ∈ Z, q/10 ≤ (A.filter (fun x => D x z)).card := by
  let m := q/10
  have hm : 0 < m := by unfold m; omega
  obtain ⟨S, hSA, hS, hsparse⟩ := sparse_rows (A := A) (m := m) hs (by omega)
    (by unfold m; omega) (by omega)
  let Z := B.filter (fun z => m ≤ (A.filter (fun x => D x z)).card)
  have hZ : Z ⊆ B := filter_subset _ _
  refine ⟨Z, hZ, ?_, fun _ hz => (mem_filter.mp hz).2⟩
  have hmiss : ∀ x ∈ S, ((B \ Z).filter (fun z => ¬ D x z)).card ≤ 2*m+1 := by
    intro x hx
    have hc : row D x ⊆ (row D x ∩ A) ∪ B.filter (D x) := by
      intro y hy
      rcases mem_union.mp (hout x (hSA hx) hy) with ha | hb
      · exact mem_union.mpr (.inl (mem_inter.mpr ⟨hy, ha⟩))
      · exact mem_union.mpr (.inr (mem_filter.mpr ⟨hb, (mem_filter.mp hy).2⟩))
    have hl := (hd x).trans ((card_le_card hc).trans (card_union_le _ _))
    have hp := card_filter_add_card_filter_not (s := B) (D x)
    have hsx := hsparse x hx
    have hsub : (B \ Z).filter (fun z => ¬ D x z) ⊆ B.filter (fun z => ¬ D x z) := by
      intro z hz
      exact mem_filter.mpr ⟨(mem_sdiff.mp (mem_filter.mp hz).1).1, (mem_filter.mp hz).2⟩
    exact (card_le_card hsub).trans (by omega)
  have hbad : ∀ z ∈ B \ Z, m ≤ (S.filter (fun x => ¬ D x z)).card := by
    intro z hz
    obtain ⟨hzb, hzn⟩ := mem_sdiff.mp hz
    have ht : ¬ m ≤ (A.filter (fun x => D x z)).card :=
      fun h => hzn (mem_filter.mpr ⟨hzb, h⟩)
    have hsub : S.filter (fun x => D x z) ⊆ A.filter (fun x => D x z) := by
      intro x hx
      exact mem_filter.mpr ⟨hSA (mem_filter.mp hx).1, (mem_filter.mp hx).2⟩
    have hc := card_le_card hsub
    have hp := card_filter_add_card_filter_not (s := S) (fun x => D x z)
    omega
  have hc : (B \ Z).card * m ≤ S.card * (2*m+1) :=
    Finset.card_mul_le_card_mul' (fun x z => ¬ D x z) hbad hmiss
  rw [hS] at hc
  have hbound : (B \ Z).card ≤ 2*(2*m+1) := by
    apply Nat.le_of_mul_le_mul_right _ hm
    exact hc.trans_eq (by ring)
  have := card_sdiff_add_card_eq_card hZ
  unfold m at hbound
  omega

end SparseD
