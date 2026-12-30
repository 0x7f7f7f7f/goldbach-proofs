import Conjectures.CaccettaHaggkvist.LinearWedgeSparseCommonArrivalElimination.Push

noncomputable section
open Finset
open scoped Classical
namespace SparseD
variable {V : Type} [Fintype V] {D : V → V → Prop} {q r s T H C i : ℕ}
  {M : Finset (Finset V)} {w : Finset V → ℕ → Option (Finset V)}

/- Backward expansion for one destination at a time. -/
variable {B : Finset V} {z : V}

private theorem initial {i : ℕ} (z : V) (B : Finset V) :
    (G D i B).filter (fun x => D x z) ⊆ good D B z i 1 := by
  intro x hx
  obtain ⟨hx,he⟩ := mem_filter.mp hx
  refine mem_filter.mpr ⟨hx,1,by simp,fun t => if t = 0 then x else z,by simp,by simp,?_⟩
  intro j hj
  have : j = 0 := by omega
  subst j
  simpa

theorem direct (hq : 10^9 ≤ q) (hr : q ≤ r) (hrs : 20000*r ≤ 20001*q) (hH : 2500*H ≤ q) (_hi : q/100 ≤ i) (hi' : i ≤ q/50)
    (hs : Safe D q) (hd : ∀ x, r ≤ (row D x).card) (hl : checkLayers D r H B i)
    (hz : q/10 ≤ ((G D i B).filter (fun x => D x z)).card) :
    ∀ j ∈ Icc 1 i, q/15 ≤ (good D B z j (i+1-j)).card := by
  let f (l : ℕ) := (L D (l+1) B).card - r
  have bound {j} (hj : 1 ≤ j) : ∑ l ∈ Icc j i, f l ≤ H :=
    (sum_le_sum_of_subset (show Icc j i ⊆ Icc 1 i from Icc_subset_Icc hj le_rfl)).trans hl.2.2
  have seed (j) (hj : j ≤ i) : 1 ≤ j →
      q/10 ≤ (good D B z j (i+1-j)).card + (∑ l ∈ Icc j i, f l) + (i-j) := by
    induction hj using Nat.decreasingInduction with
    | self =>
      intro _
      have h := hz.trans (card_le_card (initial z B))
      rw [show i+1-i = 1 by omega]
      omega
    | of_succ j hj ih =>
      intro h1
      have hji := mem_Icc.mpr ⟨h1,le_of_lt hj⟩
      rcases push_row hq hr hrs hH hs hd hl hji z (i-j) with he|he
      · rw [show i+1-j=i-j+1 by omega,he]
        have := (hl.2.1 j hji).1
        omega
      specialize ih (by omega)
      rw [show i+1-(j+1)=i-j by omega] at ih
      have hi' : Icc j i = insert j (Icc (j+1) i) := by
        ext l
        simp only [mem_Icc,mem_insert]
        omega
      rw [show i+1-j=i-j+1 by omega, hi', sum_insert (by simp)]
      change _ + _ ≤ _ + f j + 1 at he
      omega
  intro j hj
  have h := seed j (mem_Icc.mp hj).2 (mem_Icc.mp hj).1
  have := bound (mem_Icc.mp hj).1
  omega

theorem arrive (hq : 10^9 ≤ q) (hr : q ≤ r) (hrs : 20000*r ≤ 20001*q) (hH : 2500*H ≤ q) (hi : q/100 ≤ i) (hi' : i ≤ q/50)
    (hs : Safe D q) (hd : ∀ x, r ≤ (row D x).card) (hl : checkLayers D r H B i)
    (hz : q/10 ≤ ((G D i B).filter (fun x => D x z)).card)
    (hall : ∀ x ∈ G D i B, reach D x z (q/200)) :
    (∀ j ∈ Icc 1 i, ∀ x ∈ G D j B, reach D x z (i+1)) ∧
    ∃ x ∈ G D 1 B, reach D x z i := by
  have d := direct hq hr hrs hH hi hi' hs hd hl hz
  have simp_g (j : ℕ) (hj : j ∈ Icc 1 i) (t : ℕ) :
      (good D B z j t).card ≤ r+H :=
    (card_le_card ((gb ..).trans (gl ..))).trans (hl.1 j
      (mem_Icc.mpr (by have := mem_Icc.mp hj; omega)))
  have step (j : ℕ) (h1 : j ∈ Icc 1 i) (t : ℕ) (ht : i+1-j ≤ t)
      (hfail : good D B z j (t+1) ≠ G D j B) :
      q + 20 * (good D B z (j+1) t).card ≤ 20 * (good D B z j (t+1)).card := by
    have e := (push_row hq hr hrs hH hs hd hl h1 z t).resolve_left hfail
    have h := (d j h1).trans (card_le_card (extendGood ht))
    have := hl.1 (j+1) (mem_Icc.mpr (by have := mem_Icc.mp h1; omega))
    omega
  have fill (j : ℕ) (hj : j ≤ i) : 1 ≤ j →
      good D B z j (i+2-j) = G D j B ∨
      (i-j)*q ≤ 20 * (good D B z j (i+2-j)).card := by
    induction hj using Nat.decreasingInduction with
    | self => simp
    | of_succ j hj ih =>
      intro h1
      rw [show i+2-j=i+1-j+1 by omega]
      apply or_iff_not_imp_left.mpr
      intro h
      have hj' := mem_Icc.mpr ⟨h1,le_of_lt hj⟩
      have he := step j hj' (i+1-j) le_rfl h
      specialize ih (by omega)
      rw [show i+2-(j+1)=i+1-j by omega] at ih
      rcases ih with ih|ih
      · rw [ih] at he
        have hh := (hl.2.1 (j+1) (mem_Icc.mpr (by omega))).1
        have := simp_g j hj' (i+1-j+1)
        omega
      rw [show i-j=i-(j+1)+1 by omega, add_mul,one_mul]
      omega
  have late (j : ℕ) (hj : j ≤ i) : 1 ≤ j →
      good D B z j (q/200+(i-j)) = G D j B := by
    induction hj using Nat.decreasingInduction with
    | self =>
      intro _
      rw [Nat.sub_self,add_zero]
      exact filter_true_of_mem hall
    | of_succ j hj ih =>
      intro h1
      have hj' := mem_Icc.mpr ⟨h1,le_of_lt hj⟩
      rw [show q/200+(i-j) = q/200+(i-(j+1))+1 by omega]
      by_contra h
      have he := step j hj' _ (by omega) h
      rw [ih (by omega)] at he
      have hh := (hl.2.1 (j+1) (mem_Icc.mpr (by omega))).1
      have := simp_g j hj' (q/200+(i-(j+1))+1)
      omega
  constructor
  · intro j hj x hx
    obtain ⟨h1,h2⟩ := mem_Icc.mp hj
    suffices hh : x ∈ good D B z j (i+1) from (mem_filter.mp hh).2
    rcases fill j h2 h1 with h|h
    · exact extendGood (show i+2-j ≤ i+1 by omega) (h.symm ▸ hx)
    have hle : i-j < 21 := by
      by_contra! hn
      have he := Nat.mul_le_mul_right q hn
      have := simp_g j hj (i+2-j)
      omega
    exact extendGood (show q/200+(i-j) ≤ i+1 by omega) ((late j h2 h1).symm ▸ hx)
  · have h := d 1 (mem_Icc.mpr (by omega))
    rw [Nat.add_sub_cancel] at h
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (good D B z 1 i).card by omega)
    exact ⟨x,mem_filter.mp hx⟩
end SparseD
