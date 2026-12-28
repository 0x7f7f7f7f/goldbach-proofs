import Mathlib

open Finset
namespace BX

theorem tail (R : Finset ℕ) (h : 2 ≤ R.card) :
    (R.filter fun q => (R.filter fun r => q < r).card < 2).card = 2 := by
  have ne : R.Nonempty := card_pos.mp (by omega)
  let x := R.max' ne
  have hx : x ∈ R := max'_mem R ne
  have le (y) (hy : y ∈ R) : y ≤ x := le_max' R y hy
  have ner : (R.erase x).Nonempty := card_pos.mp (by rw [card_erase_of_mem hx]; omega)
  let y := (R.erase x).max' ner
  have hy := mem_erase.mp (show y ∈ R.erase x from max'_mem _ ner)
  have hyx : y < x := lt_of_le_of_ne (le y hy.2) hy.1
  have le' (z) (hz : z ∈ R) (h' : z ≠ x) : z ≤ y :=
    le_max' (R.erase x) z (mem_erase.mpr ⟨h',hz⟩)
  refine card_eq_two.mpr ⟨y,x,hy.1,?_⟩
  ext z
  rw [mem_filter, mem_insert, mem_singleton]
  constructor
  · rintro ⟨hz,hr⟩
    by_contra! bad
    have hzy := lt_of_le_of_ne (le' z hz bad.2) bad.1
    have ss : ({y,x} : Finset ℕ) ⊆ R.filter (fun r => z < r) := by
      simp only [insert_subset_iff,singleton_subset_iff,mem_filter]
      exact ⟨⟨hy.2,hzy⟩,hx,hzy.trans hyx⟩
    have k := card_le_card ss
    rw [card_pair hy.1] at k
    omega
  · intro e
    have hzy : y ≤ z := by rcases e with rfl|rfl <;> omega
    refine ⟨by rcases e with rfl|rfl; exact hy.2; exact hx, Nat.lt_succ_of_le ?_⟩
    apply card_le_one.mpr
    have oe (w) (hw : w ∈ R.filter fun r => z < r) : w = x := by
      obtain ⟨h₁,h₂⟩ := mem_filter.mp hw
      by_contra ha
      exact (h₂.not_ge ((le' w h₁ ha).trans hzy))
    exact fun a ha b hb => (oe a ha).trans (oe b hb).symm

theorem balanced
    (count : ∀ (R I : Finset ℕ) (A : ℕ → ℕ → ℕ)
    (z : ℕ → ℕ) (_hk : ((R.powerset.filter fun U =>
      ∀ j ∈ I, (∑ q ∈ U, A q j) % 2 = 0) = {∅})),
    (R.powerset.card) * ((I.powerset.filter fun X =>
        ∀ q ∈ R, (z q + ∑ j ∈ X, A q j) % 2 = 0).card) = I.powerset.card)
    (R I : Finset ℕ) (last : ℕ → Prop) [DecidablePred last]
    (A : ℕ → ℕ → ℕ) (z : ℕ → ℕ)
    (hc : (R.filter last).card = 2)
    (hk : ∀ U : Finset ℕ, U ⊆ R → (∀ j ∈ I, (∑ q ∈ U, A q j) % 2 = 0) →
      U.Nonempty → R.filter last ⊆ U) :
    let Y := fun (X : Finset ℕ) (q : ℕ) => (z q + ∑ j ∈ X, A q j) % 2
    let H := I.powerset.filter fun X => ∀ q ∈ R, ¬last q → Y X q = 0
    H.Nonempty ∧ (∀ q ∈ R.filter last, 2*(H.filter fun X => Y X q = 1).card = H.card) := by
  intro Y H
  let E := R.filter fun q => ¬last q
  have ct (S : Finset ℕ) (hs : S ⊆ R) (hn : ¬ R.filter last ⊆ S) :
      2^S.card * (I.powerset.filter fun X => ∀ q ∈ S, Y X q = 0).card = 2^I.card := by
    simp only [← card_powerset]
    apply count S I A z
    ext U
    rw [mem_filter,mem_powerset,mem_singleton]
    constructor
    · rintro ⟨h,h'⟩
      exact eq_empty_of_forall_notMem fun x hx =>
        hn (Subset.trans (hk U (Subset.trans h hs) h' ⟨x,hx⟩) h)
    · rintro rfl
      simp
  have ne : ¬R.filter last ⊆ E := by
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (R.filter last).card by omega)
    exact fun h => (mem_filter.mp (h hx)).2 (mem_filter.mp hx).2
  have cc : 2^E.card * H.card = 2^I.card := by
    simpa only [E, H, mem_filter, and_imp] using ct E (filter_subset _ _) ne
  refine ⟨card_pos.mp (Nat.pos_of_ne_zero fun he => ?_),?_⟩
  · rw [he,mul_zero] at cc
    exact (by positivity : (2:ℕ)^I.card ≠ 0) cc.symm
  intro q hq
  have he : q ∉ E := fun eq => (mem_filter.mp eq).2 (mem_filter.mp hq).2
  have ns : ¬R.filter last ⊆ insert q E := by
    intro h
    have ss : R.filter last ⊆ ({q} : Finset ℕ) := by
      intro x hx
      apply mem_singleton.mpr
      exact (mem_insert.mp (h hx)).resolve_right fun he' =>
        (mem_filter.mp he').2 (mem_filter.mp hx).2
    have := card_le_card ss
    simp [hc] at this
  have cq := ct (insert q E) (insert_subset (mem_filter.mp hq).1 (filter_subset _ _)) ns
  have sets : (I.powerset.filter fun X => ∀ r ∈ insert q E, Y X r = 0) =
      H.filter (fun X => Y X q = 0) := by
    ext X
    simp only [H,E,mem_filter,forall_mem_insert, and_imp]
    tauto
  rw [sets,card_insert_of_notMem he,pow_succ,mul_assoc,← cc] at cq
  have ct0 := Nat.mul_left_cancel (by positivity : 0 < 2^E.card) cq
  have tot := card_filter_add_card_filter_not (s := H) (fun X => Y X q = 0)
  have sub : (H.filter fun X => ¬ Y X q = 0) = (H.filter fun X => Y X q = 1) := by
    ext X
    have hy : Y X q < 2 := Nat.mod_lt _ (by decide)
    simp only [mem_filter]
    exact and_congr_right fun _ => by omega
  rw [sub] at tot
  omega
end BX
