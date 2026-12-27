import Conjectures.Erdos.P787
import Mathlib.Order.Lattice.Nat

/- Ben Green, Open Problem 2.
Apply the real-set estimate proved in the verified community module P787.
https://www.goldbach.tech/api/v1/submissions/sub_f71a2ab50a45af6c1dbcf61207a8da80
The underlying sum-avoiding argument is by Samuel Korsky,
https://hexagonmath.org/abs/2612.09193v1 .
We attain the natural supremum before pulling the witness back along
the injective inclusion of integers in the reals. -/

theorem Conjectures.BenGreen.RestrictedSums : (by
  classical
  exact
    ∀ᶠ n : ℕ in Filter.atTop, ∀ A : Finset ℤ, A.card = n → ∃ S : Finset ℤ, S ⊆ A ∧ (Real.log n)^100 ≤ (S.card : ℝ) ∧ ∀ x ∈ S, ∀ y ∈ S, x ≠ y → x+y ∉ A) := by
  classical
  have h := Conjectures.Erdos.P787
  dsimp only at h
  filter_upwards [h] with n hn
  intro A hA
  let f : ℤ → ℝ := fun z => z
  have inj : Function.Injective f := Int.cast_injective
  have hcard : (A.image f).card = n := (Finset.card_image_of_injective _ inj).trans hA
  let G := {k : ℕ | ∀ D : Finset ℝ, D.card = n →
    ∃ C : Finset ℝ, C ⊆ D ∧ k ≤ C.card ∧
      ∀ a ∈ C, ∀ b ∈ C, a ≠ b → a+b ∉ D}
  have hb : BddAbove G := by
    refine ⟨n, ?_⟩
    intro k hk
    obtain ⟨C, hc, hkc, _⟩ := hk (A.image f) hcard
    exact hkc.trans ((Finset.card_le_card hc).trans_eq hcard)
  have he : G.Nonempty := by
    refine ⟨0, ?_⟩
    intro D _
    exact ⟨∅, by simp⟩
  obtain ⟨C, hc, hge, hfree⟩ := (Nat.sSup_mem he hb) (A.image f) hcard
  let S := A.filter fun z => f z ∈ C
  have hSC : S.image f = C := by
    ext t
    constructor
    · intro ht
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ht
      exact (Finset.mem_filter.mp hx).2
    · intro ht
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp (hc ht)
      exact Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨hx,ht⟩, rfl⟩
  refine ⟨S, Finset.filter_subset _ _, ?_, ?_⟩
  · have hs : S.card = C.card := (Finset.card_image_of_injective S inj).symm.trans (congrArg Finset.card hSC)
    rw [hs]
    exact hn.trans (Nat.cast_le.mpr hge)
  · intro x hx y hy hxy hsum
    apply hfree (f x) (Finset.mem_filter.mp hx).2 (f y) (Finset.mem_filter.mp hy).2 (inj.ne hxy)
    exact Finset.mem_image.mpr ⟨x+y, hsum, Int.cast_add x y⟩
