import Conjectures.CaccettaHaggkvist.LinearWedgeSparseCommonArrivalElimination.Defs
import Conjectures.CaccettaHaggkvist.FirstSubdiagonalOrder

-- Subgraph order bound from FirstSubdiagonalOrder by louvyu.

noncomputable section
open Finset
open scoped Classical
/- Adapted from our dense four-target proof. -/
namespace SparseD
variable {V : Type} [Fintype V] {D : V → V → Prop} {q r T H K : ℕ}
  {M : Finset (Finset V)} {w : Finset V → ℕ → Option (Finset V)}
theorem sub_order (hs : ∀ x, ¬ D x x)
    (hc : ∀ n, 2 ≤ n → n ≤ q → ¬ cycle D n) (hq : 1 ≤ q) :
    ∀ U : Finset V, U.Nonempty → ∀ d : ℕ, 1 ≤ d → d ≤ q+1 →
      (∀ x ∈ U, d ≤ (row D x ∩ U).card) → q*d+1 ≤ U.card := by
  intro U hU d hd hdq hdeg
  let : Nonempty ↥U := ⟨⟨hU.choose, hU.choose_spec⟩⟩
  rw [← Fintype.card_coe]
  refine Conjectures.CaccettaHaggkvist.FirstSubdiagonalOrder ↥U
    (fun x y => D x.val y.val) q d hq hd hdq (fun x => hs x.val) ?_ ?_
  · intro x
    refine (hdeg x.val x.property).trans ?_
    let R := Finset.univ.filter (fun y : ↥U => D x.val y.val)
    have hsub : row D x.val ∩ U ⊆ R.image Subtype.val := by
      intro y hy
      obtain ⟨hr, hm⟩ := mem_inter.mp hy
      exact mem_image.mpr ⟨⟨y, hm⟩, mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hr).2⟩, rfl⟩
    exact (card_le_card hsub).trans card_image_le
  · rintro n hn hnq ⟨f, hi, he⟩
    exact hc n hn hnq ⟨fun i => (f i).val, Subtype.val_injective.comp hi, he⟩

omit [Fintype V] in
theorem extendWalk {a b : ℕ} {x y z : V} (h : walk D a x y) (k : walk D b y z) :
    walk D (a+b) x z := by
  obtain ⟨f, hfx, hfy, hf⟩ := h
  obtain ⟨g, hgy, hgz, hg⟩ := k
  let u (i : ℕ) := if i < a then f i else g (i-a)
  have left (i : ℕ) (hi : i ≤ a) : u i = f i := by
    rcases hi.eq_or_lt with rfl | hl
    · simp [u, hgy, hfy]
    · exact ite_eq_left hl
  have right (i : ℕ) (hi : a ≤ i) : u i = g (i-a) := ite_eq_right (not_lt.mpr hi)
  refine ⟨u, (left 0 (by omega)).trans hfx, ?_, ?_⟩
  · rw [right _ (by omega), Nat.add_sub_cancel_left, hgz]
  · intro i hi
    by_cases hia : i < a
    · rw [left _ hia.le, left _ hia]
      exact hf i hia
    · rw [right _ (by omega), right _ (by omega), show i + 1 - a = i - a + 1 by omega]
      exact hg _ (by omega)

end SparseD

open SparseD
variable {V : Type} [Fintype V] {D : V → V → Prop} {q : ℕ}
omit [Fintype V] in
theorem SparseD.over (hs : ∀ x, ¬ D x x)
    (hc : ∀ n, 2 ≤ n → n ≤ q → ¬ cycle D n)
    {a : ℕ} {x : V} (h : walk D a x x) (ha : 1 ≤ a) : q < a := by
  have hex : ∃ n : ℕ, 1 ≤ n ∧ ∃ y : V, walk D n y y := ⟨a, ha, x, h⟩
  let n := Nat.find hex
  have hna : n ≤ a := Nat.find_min' hex ⟨ha, x, h⟩
  obtain ⟨hn, y, f, hf0, hfn, hf⟩ : 1 ≤ n ∧ ∃ y : V, walk D n y y := Nat.find_spec hex
  have hn2 : 2 ≤ n := by
    by_contra! hlt
    have hone : n = 1 := by omega
    rw [hone] at hfn
    exact hs y (by simpa only [hf0, hfn] using hf 0 hn)
  have sep (i j : ℕ) (hij : i < j) (hj : j < n) (he : f i = f j) : False := by
    apply Nat.find_min hex (show j-i < n by omega)
    refine ⟨by omega, f i, fun l => f (i+l), rfl, ?_, ?_⟩
    · exact (congrArg f (Nat.add_sub_of_le hij.le)).trans he.symm
    · intro l hl
      exact hf (i+l) (by omega)
  by_contra! hle
  apply hc n hn2 (hna.trans hle)
  refine ⟨fun i => f i.val, ?_, ?_⟩
  · intro i j hij
    apply Fin.ext
    rcases lt_trichotomy i.val j.val with hlt | he | hgt
    · exact (sep _ _ hlt j.isLt hij).elim
    · exact he
    · exact (sep _ _ hgt i.isLt hij.symm).elim
  · intro i
    change D (f i.val) (f ((i.val + 1) % n))
    rcases (show i.val + 1 ≤ n from i.isLt).eq_or_lt with he | hl
    · rw [he, Nat.mod_self, hf0]
      exact (show D (f i.val) y by simpa only [he, hfn] using hf i.val i.isLt)
    · rw [Nat.mod_eq_of_lt hl]
      exact hf i.val i.isLt
