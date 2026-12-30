import Conjectures.CaccettaHaggkvist.LinearWedgeSparseCommonArrivalElimination.Defs

noncomputable section
open Finset
open scoped Classical
namespace SparseD
variable {V : Type} [Fintype V] {D : V → V → Prop} {q r s T H C i : ℕ}
  {M : Finset (Finset V)} {w : Finset V → ℕ → Option (Finset V)}

omit [Fintype V] in
private theorem close_edge {x z : V} (e : D x z) : reach D x z 1 := by
  refine ⟨1, mem_Icc.mpr ⟨le_rfl, le_rfl⟩, fun i => if i = 0 then x else z, rfl, ?_, ?_⟩
  · simp
  · intro i hi
    have : i = 0 := by omega
    subst i
    exact e

omit [Fintype V] in
private theorem close_step {x y z : V} {t : ℕ} (e : D x y) (h : reach D y z t) :
    reach D x z (t+1) := by
  obtain ⟨n, hn, f, h0, he, hw⟩ := h
  refine ⟨n+1, mem_Icc.mpr ⟨by omega, Nat.succ_le_succ (mem_Icc.mp hn).2⟩,
    fun i => Nat.casesOn i x f, rfl, he, ?_⟩
  rintro (_ | i) hi
  · change D x (f 0)
    rw [h0]
    exact e
  · exact hw i (Nat.lt_of_succ_lt_succ hi)

private def late (D : V → V → Prop) (A : Finset V) (z : V) (t : ℕ) :=
  A.filter fun x => ¬reach D x z t

omit [Fintype V] in
private theorem late_anti {A : Finset V} {z : V} {t u : ℕ} (h : t ≤ u) :
    late D A z u ⊆ late D A z t := by
  intro x hx
  obtain ⟨ha, hn⟩ := mem_filter.mp hx
  refine mem_filter.mpr ⟨ha, fun ⟨n, hi, hw⟩ => hn ⟨n, ?_, hw⟩⟩
  exact mem_Icc.mpr ⟨(mem_Icc.mp hi).1, (mem_Icc.mp hi).2.trans h⟩

private theorem late_heads {A : Finset V} {z x : V} {t : ℕ}
    (hx : x ∈ late D A z (t+1)) : row D x ∩ A ⊆ late D A z t := by
  intro y hy
  obtain ⟨hr, ha⟩ := mem_inter.mp hy
  exact mem_filter.mpr ⟨ha, fun h =>
    (mem_filter.mp hx).2 (close_step (mem_filter.mp hr).2 h)⟩

private theorem close_misses {A B : Finset V} {x : V} (hb : B.card ≤ r)
    (hd : r ≤ (row D x).card) (ho : row D x ⊆ A ∪ B) :
    (B \ row D x).card ≤ (row D x ∩ A).card := by
  have h : row D x ⊆ (row D x ∩ A) ∪ (row D x ∩ B) := by
    intro y hy
    rcases mem_union.mp (ho hy) with ha | ha
    · exact mem_union_left _ (mem_inter.mpr ⟨hy, ha⟩)
    · exact mem_union_right _ (mem_inter.mpr ⟨hy, ha⟩)
  have h1 := (card_le_card h).trans (card_union_le _ _)
  rw [card_sdiff]
  omega

private def cheap (D : V → V → Prop) (A : Finset V) :=
  A.filter fun x => (row D x ∩ A).card ≤ 2000

private def fuel (D : V → V → Prop) (A : Finset V) (z : V) (t : ℕ) :=
  (late D A z t).card + 2000 * (cheap D A ∩ late D A z (t+1)).card

private theorem fuel_drop (hs : Safe D q) (hd : ∀ x, r ≤ (row D x).card)
    {A B : Finset V} (hb : B.card ≤ r) (ho : ∀ x ∈ A, row D x ⊆ A ∪ B)
    {z : V} (hz : z ∈ B) {t : ℕ} (hsmall : (late D A z (t+1)).card ≤ q)
    (hne : (late D A z (t+1)).Nonempty) :
    fuel D A z (t+1) + 2000 ≤ fuel D A z t := by
  have hex : ∃ x ∈ late D A z (t+1), (row D x ∩ late D A z (t+1)).card < 1 := by
    by_contra! hall
    have := hs _ hne 1 le_rfl (by omega) hall
    omega
  obtain ⟨x, hx, hnone⟩ := hex
  have ha := (mem_filter.mp hx).1
  have miss : z ∈ B \ row D x := by
    refine mem_sdiff.mpr ⟨hz, fun he => ?_⟩
    exact (mem_filter.mp (late_anti (by omega : 1 ≤ t+1) hx)).2
      (close_edge (mem_filter.mp he).2)
  have hpos := (card_pos.mpr ⟨z, miss⟩).trans_le (close_misses hb (hd x) (ho x ha))
  have hsub : late D A z (t+1) ⊆ late D A z t := late_anti (by omega)
  have hsub' : cheap D A ∩ late D A z (t+1+1) ⊆ cheap D A ∩ late D A z (t+1) :=
    inter_subset_inter (Subset.refl _) (late_anti (by omega))
  unfold fuel
  by_cases h : (row D x ∩ A).card ≤ 2000
  · have he : x ∉ late D A z (t+1+1) := by
      intro hxx
      have hh := card_le_card (show row D x ∩ A ⊆ row D x ∩ late D A z (t+1) from
        fun _ hy => mem_inter.mpr ⟨(mem_inter.mp hy).1, late_heads hxx hy⟩)
      omega
    have hlt := card_lt_card (show cheap D A ∩ late D A z (t+1+1) ⊂
        cheap D A ∩ late D A z (t+1) from
      ⟨hsub', fun rev => he (mem_inter.mp
        (rev (mem_inter.mpr ⟨mem_filter.mpr ⟨ha, h⟩, hx⟩))).2⟩)
    have := card_le_card hsub
    omega
  · have hi : row D x ∩ A ⊆ late D A z t \ late D A z (t+1) := by
      intro y hy
      refine mem_sdiff.mpr ⟨late_heads hx hy, fun hyy => ?_⟩
      have : 0 < (row D x ∩ late D A z (t+1)).card :=
        card_pos.mpr ⟨y, mem_inter.mpr ⟨(mem_inter.mp hy).1, hyy⟩⟩
      omega
    have := card_le_card hi
    have := card_sdiff_add_card_eq_card hsub
    have := card_le_card hsub'
    omega

private theorem many_misses (hq : 10^9 ≤ q) (hs : Safe D q)
    (hd : ∀ x, r ≤ (row D x).card) {A B : Finset V} (hsize : A.card ≤ q + q/10)
    (hb : B.card ≤ r) (ho : ∀ x ∈ A, row D x ⊆ A ∪ B)
    {z : V} (hz : z ∈ B) (hh : q/10 ≤ (A.filter (fun x => D x z)).card)
    (hbad : (late D A z (q/200)).Nonempty) :
    q/500 ≤ ((cheap D A).filter (fun x => ¬D x z)).card := by
  have h1 : (late D A z 1).card ≤ q := by
    have hi : late D A z 1 ⊆ A.filter (fun x => ¬D x z) := by
      intro x hx
      exact mem_filter.mpr ⟨(mem_filter.mp hx).1, fun h => (mem_filter.mp hx).2 (close_edge h)⟩
    have := card_le_card hi
    have := A.card_filter_add_card_filter_not (fun x => D x z)
    omega
  have htel : ∀ n : ℕ, n+1 ≤ q/200 →
      fuel D A z (n+1) + 2000*n ≤ fuel D A z 1 := by
    intro n
    induction n with
    | zero => intro _; simp
    | succ n ih =>
      intro hn
      have hsmall := (card_le_card
        (late_anti (by omega : 1 ≤ n+1+1) (D := D) (A := A) (z := z))).trans h1
      have hstep := fuel_drop hs hd hb ho hz hsmall (hbad.mono (late_anti hn))
      rw [Nat.mul_succ, Nat.add_comm (2000 * n), ← Nat.add_assoc]
      exact (Nat.add_le_add_right hstep _).trans (ih (by omega))
  have h2 : cheap D A ∩ late D A z (1+1) ⊆ (cheap D A).filter (fun x => ¬D x z) := by
    intro x hx
    obtain ⟨hc, hl⟩ := mem_inter.mp hx
    exact mem_filter.mpr ⟨hc, fun h =>
      (mem_filter.mp (late_anti (by decide : 1 ≤ 1+1) hl)).2 (close_edge h)⟩
  have hc := card_le_card h2
  have hf := htel (q/200 - 1) (by omega)
  unfold fuel at hf
  omega

theorem fast (hq : 10^9 ≤ q) (hr : q ≤ r) (hrs : 20000*r ≤ 20001*q) (hH : 2500*H ≤ q) (hs : Safe D q)
    (hd : ∀ x, r ≤ (row D x).card) {A B Z : Finset V} (ha : A.card ≤ r+H)
    (hb : B.card ≤ r) (hout : ∀ x ∈ A, row D x ⊆ A ∪ B) (hz : Z ⊆ B) (hz' : q/2 ≤ Z.card)
    (hh : ∀ z ∈ Z, q/10 ≤ (A.filter (fun x => D x z)).card) :
    ∃ Y ⊆ Z, q/3 ≤ Y.card ∧ ∀ z ∈ Y, ∀ x ∈ A, reach D x z (q/200)
    := by
  let bad := Z.filter fun z => (late D A z (q/200)).Nonempty
  have hsize : A.card ≤ q + q/10 := by
    have := hH.trans hr
    omega
  have hcount : bad.card * (q/500) ≤ (cheap D A).card * 2000 := by
    refine card_mul_le_card_mul (fun z x => ¬D x z) ?_ ?_
    · intro z hzbad
      obtain ⟨hzZ, hbad⟩ := mem_filter.mp hzbad
      exact many_misses hq hs hd hsize hb hout (hz hzZ) (hh z hzZ) hbad
    · intro x hx
      obtain ⟨hxa, hc⟩ := mem_filter.mp hx
      refine (card_le_card ?_).trans ((close_misses hb (hd x) (hout x hxa)).trans hc)
      intro z hm
      obtain ⟨hzbad, hn⟩ := (mem_bipartiteBelow _).mp hm
      exact mem_sdiff.mpr ⟨hz (mem_filter.mp hzbad).1, fun he => hn (mem_filter.mp he).2⟩
  have hbad : bad.card ≤ 2000000 := by
    by_contra! h
    have hl := (Nat.mul_le_mul_right (q/500) h.le).trans hcount
    have hc : (cheap D A).card ≤ A.card := card_le_card (filter_subset _ _)
    omega
  refine ⟨Z \ bad, sdiff_subset, ?_, ?_⟩
  · have := card_le_card_sdiff_add_card (s := Z) (t := bad)
    omega
  · intro z hzY x hx
    by_contra hn
    obtain ⟨hzZ, hnb⟩ := mem_sdiff.mp hzY
    exact hnb (mem_filter.mpr ⟨hzZ, x, mem_filter.mpr ⟨hx, hn⟩⟩)

end SparseD
