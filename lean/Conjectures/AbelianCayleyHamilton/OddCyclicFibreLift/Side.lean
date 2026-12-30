import Mathlib

open Finset
namespace Fibre
theorem side {A Q : Type} [Fintype A] [Nonempty A] [DecidableEq A] [DecidableEq Q] {g m : ℕ}
    (hm : 28 ≤ m) (odd : Odd m) (hg : 0 < g) (hd : g ∣ m)
    (E R : Finset Q) (he : E.card = g-1) (hr : R ⊆ E) (hrc : g=m → R.card=4)
    (π : A → Q) (z : A → Fin g) (bad : Q → Finset A)
    (hz : ∀ q c, g * (Finset.univ.filter (fun x => π x = q ∧ z x = c)).card = m)
    (hb : ∀ q, (bad q).card ≤ 4)
    (sep : g=m → ∀ q ∈ R, ∀ r ∈ R, q ≠ r →
      ∀ x ∈ bad q, π x = q → ∀ y ∈ bad r, π y = r → z x ≠ z y) :
    ∃ w : Q → A, (∀ q ∈ E, π (w q) = q ∧ w q ∉ bad q) ∧
      Set.InjOn (fun q => z (w q)) (E : Set Q)
    := by
  classical
  obtain ⟨k, hk⟩ := hd
  have ko : Odd k := odd.of_dvd_nat ⟨g, hk.trans (Nat.mul_comm _ _)⟩
  have kp : 0 < k := by
    by_contra! h
    rw [show k = 0 by omega, Nat.mul_zero] at hk
    omega
  let cell (q : Q) (c : Fin g) := univ.filter (fun x : A => π x = q ∧ z x = c)
  have size (q : Q) (c : Fin g) : (cell q c).card = k :=
    Nat.mul_left_cancel hg ((hz q c).trans hk)
  let t (q : E) := univ.filter (fun c : Fin g => ∃ x : A, π x = q.val ∧ x ∉ bad q.val ∧ z x = c)
  have hall (s : Finset E) : s.card ≤ (s.biUnion t).card := by
    by_contra! h
    let B := univ \ s.biUnion t
    have bc : B.card + (s.biUnion t).card = g := by
      simpa only [B, card_univ, Fintype.card_fin] using
        card_sdiff_add_card_eq_card (subset_univ (s.biUnion t))
    let S := s.image (fun q : E => q.val)
    have sc : S.card = s.card := card_image_of_injective s Subtype.val_injective
    have sub : S ⊆ E := by
      intro q hq
      obtain ⟨a, _, rfl⟩ := mem_image.mp hq
      exact a.property
    have sle := card_le_card sub
    have blocked (q : Q) (hq : q ∈ S) : B.biUnion (cell q) ⊆ bad q := by
      obtain ⟨a, ha, rfl⟩ := mem_image.mp hq
      intro x hx
      obtain ⟨c, hc, hx⟩ := mem_biUnion.mp hx
      obtain ⟨hπ, hz'⟩ := (mem_filter.mp hx).2
      by_contra hn
      exact (mem_sdiff.mp hc).2 (mem_biUnion.mpr
        ⟨a, ha, mem_filter.mpr ⟨mem_univ _, x, hπ, hn, hz'⟩⟩)
    obtain ⟨q, hq⟩ := card_pos.mp (show 0 < S.card by omega)
    have dis : (↑B : Set (Fin g)).PairwiseDisjoint (cell q) := by
      intro a _ b _ hab
      apply disjoint_left.mpr
      intro x hx hy
      exact hab ((mem_filter.mp hx).2.2.symm.trans (mem_filter.mp hy).2.2)
    have cap := (card_le_card (blocked q hq)).trans (hb q)
    rw [card_biUnion dis] at cap
    simp only [size, sum_const, smul_eq_mul] at cap
    have k2 : 2 * k ≤ 4 := (Nat.mul_le_mul_right k (show 2 ≤ B.card by omega)).trans cap
    have k1 : k = 1 := by obtain ⟨i, hi⟩ := ko; omega
    rw [k1, Nat.mul_one] at cap hk
    have rc := hrc hk.symm
    have su := card_le_card (union_subset sub hr)
    have ci := card_union_add_card_inter S R
    obtain ⟨a, ha, b, hb', hab⟩ := one_lt_card.mp (show 1 < (S ∩ R).card by omega)
    obtain ⟨c, hc⟩ := card_pos.mp (show 0 < B.card by omega)
    obtain ⟨x, hx⟩ := card_pos.mp (kp.trans_eq (size a c).symm)
    obtain ⟨y, hy⟩ := card_pos.mp (kp.trans_eq (size b c).symm)
    exact sep hk.symm a (mem_inter.mp ha).2 b (mem_inter.mp hb').2 hab
      x (blocked a (mem_inter.mp ha).1 (mem_biUnion.mpr ⟨c, hc, hx⟩)) (mem_filter.mp hx).2.1
      y (blocked b (mem_inter.mp hb').1 (mem_biUnion.mpr ⟨c, hc, hy⟩)) (mem_filter.mp hy).2.1
      ((mem_filter.mp hx).2.2.trans (mem_filter.mp hy).2.2.symm)
  obtain ⟨f, hf, ht⟩ := (all_card_le_biUnion_card_iff_existsInjective' t).mp hall
  choose v hv using fun q : E => (mem_filter.mp (ht q)).2
  let w (q : Q) := if h : q ∈ E then v ⟨q, h⟩ else Classical.arbitrary A
  have hw (q : Q) (h : q ∈ E) : w q = v ⟨q, h⟩ := dite_eq_left h
  refine ⟨w, ?_, ?_⟩
  · intro q h
    rw [hw q h]
    exact ⟨(hv _).1, (hv _).2.1⟩
  · intro q hq r hr' eq
    change z (w q) = z (w r) at eq
    rw [hw q hq, hw r hr', (hv _).2.2, (hv _).2.2] at eq
    exact congrArg Subtype.val (hf eq)

end Fibre
