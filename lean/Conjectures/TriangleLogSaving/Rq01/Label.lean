import Conjectures.TriangleLogSaving.Rq01.Base
import Conjectures.TriangleLogSaving.Rg08.Struct

/- Uses congge114's Rq09 digit formula, reaxel's Rg08.Struct classMap and
   pair_gd argument, and fyyyaug's Rg02 twoCosts for the edge cap of 73. -/
noncomputable section
open Finset PhaseRows JR11Code JG11
open scoped Classical
namespace Mend

private theorem edge_iff (σ : ℕ → ℕ) {i x y : ℕ}
    (hxy : row i = {x,y}) (hne : x ≠ y) :
    RQ.price σ i ≤ 73 ↔ edgeCost (σ x) (σ y) := by
  have hr : RQ.raw σ i = tag (σ x) ^^^ tag (σ y) := by
    apply Nat.eq_of_testBit_eq
    intro j
    have hd : dig (RQ.raw σ i) j = dig (tag (σ x) ^^^ tag (σ y)) j := by
      rw [RQ.raw_digits, hxy, sum_insert (by simp [hne]), sum_singleton, digit_xor]
    cases ha : (RQ.raw σ i).testBit j <;>
      cases hb : (tag (σ x) ^^^ tag (σ y)).testBit j <;>
      simp [dig, ha, hb] at hd ⊢
  rw [RQ.price, hr, min_le_iff, edgeCost]

theorem pairCheap {σ : ℕ → ℕ} (h : low σ) {i x y : ℕ} (he : i ∈ RQ.E)
    (hxy : row i = {x,y}) (hne : x ≠ y) : edgeCost (σ x) (σ y) :=
  (edge_iff σ hxy hne).mp (h i he)

private theorem param {f : ℕ → ℕ} (hf : RG8.BijD f) :
    ∃ σ : ℕ → ℕ, D.image σ = D ∧ ∀ x ∈ D, f x = q (σ x) := by
  have ex : ∀ x, ∃ y, x ∈ D → y ∈ D ∧ f x = q y := by
    intro x
    by_cases hx : x ∈ D
    · have h : f x ∈ D.image q := by
        rw [imageQ, ← hf.1]
        exact mem_image_of_mem f hx
      obtain ⟨y, hy, e⟩ := mem_image.mp h
      exact ⟨y, fun _ => ⟨hy, e.symm⟩⟩
    · exact ⟨0, fun h => (hx h).elim⟩
  choose σ hσ using ex
  refine ⟨σ, ?_, fun x hx => (hσ x hx).2⟩
  apply Subset.antisymm
  · intro z hz
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hz
    exact (hσ x hx).1
  · intro z hz
    have h : q z ∈ D.image f := by
      rw [hf.1, ← imageQ]
      exact mem_image_of_mem q hz
    obtain ⟨x, hx, e⟩ := mem_image.mp h
    exact mem_image.mpr ⟨x, hx, distinct (hσ x hx).1 hz ((hσ x hx).2.symm.trans e)⟩

private theorem flip_swap (x : ℕ) : RQ.flip true x = RG8.swp (RGTwo.code x) := by
  unfold RQ.flip RGTwo.code
  cases RGTwo.v0.testBit x <;> cases RGTwo.v1.testBit x <;> rfl

private theorem label_low {σ f : ℕ → ℕ} {m : ℕ → Finset ℕ}
    (hm : RG8.EncM f m) (hcap : ∀ i ∈ RQ.E, (m i).card ≤ 73)
    (hp : D.image σ = D) (eq : ∀ x ∈ D, f x = q (σ x)) : low σ := by
  intro i hi
  obtain ⟨hi', hcard⟩ := mem_filter.mp hi
  obtain ⟨x, y, hne, hr⟩ := Finset.card_eq_two.mp hcard
  have sub : row i ⊆ D := filter_subset _ _
  have hx : x ∈ D := sub (by rw [hr]; simp)
  have hy : y ∈ D := sub (by rw [hr]; simp)
  have hn : σ x ≠ σ y := fun e => hne (RQ.perm_inj hp hx hy e)
  obtain ⟨hs, hc⟩ := hm.2.1 i hi'
  rw [hr, image_insert, image_singleton, eq x hx, eq y hy] at hc
  have h2 := RGTwo.twoCosts (RQ.moved hp hx) (RQ.moved hp hy) hn (mem_powerset.mp hs) hc
  have hb := hcap i hi
  apply (edge_iff σ hr hne).mpr
  rcases h2 with he | he
  · rw [he] at hb
    exact Or.inl hb
  · rw [he] at hb
    exact Or.inr hb

theorem label {f : ℕ → ℕ} (hf : RQ.short f RQ.E) :
    ∃ (σ : ℕ → ℕ) (s : Bool), D.image σ = D ∧ tones σ s ∧ low σ ∧ ∀ x ∈ D, f x = q (σ x) := by
  obtain ⟨m, hm, hcap⟩ := hf
  have enc : RG8.EncM f m := hm
  obtain ⟨σ, hp, eq⟩ := param enc.1
  have hl := label_low enc hcap hp eq
  rcases RG8.classMap enc.1 ⟨m, enc⟩ with h | h
  · exact ⟨σ, false, hp, fun x hx => h x hx _ (RQ.moved hp hx) (eq x hx).symm, hl, eq⟩
  · refine ⟨σ, true, hp, ?_, hl, eq⟩
    intro x hx
    rw [flip_swap]
    exact h x hx _ (RQ.moved hp hx) (eq x hx).symm

end Mend
