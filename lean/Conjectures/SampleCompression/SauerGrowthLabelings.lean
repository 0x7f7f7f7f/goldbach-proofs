import Mathlib.Combinatorics.SetFamily.Shatter
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.GCongr

theorem Conjectures.SampleCompression.SauerGrowthLabelings : (((∀ (X : Type) [Fintype X] (H : Set (X → Bool)) (d : ℕ), (∀ D : Finset X, (∀ f : X → Bool, ∃ h ∈ H, ∀ x ∈ D, h x = f x) → D.card ≤ d) → ∀ D : Finset X, Nat.card {f : D → Bool // ∃ h ∈ H, ∀ x : D, h (x : X) = f x} ≤ ∑ k ∈ Finset.Iic d, D.card.choose k) ∧ (∀ (m d : ℕ), (∑ k ∈ Finset.Iic d, m.choose k) ≤ (d + 1) * (m + 1) ^ d) ∧ (∀ (X : Type) [Fintype X] (H : Set (X → Bool)) (d : ℕ), (∀ D : Finset X, (∀ f : X → Bool, ∃ h ∈ H, ∀ x ∈ D, h x = f x) → D.card ≤ d) → ∀ D : Finset X, Nat.card {f : D → Bool // ∃ h ∈ H, ∀ x : D, h (x : X) = f x} ≤ (d + 1) * (D.card + 1) ^ d))) := by
  classical
  suffices h : ∀ (X : Type) [Fintype X] (H : Set (X → Bool)) (d : ℕ),
      (∀ D : Finset X, (∀ f : X → Bool, ∃ h ∈ H, ∀ x ∈ D, h x = f x) → D.card ≤ d) →
      ∀ D : Finset X, Nat.card {f : D → Bool // ∃ h ∈ H, ∀ x : D, h (x : X) = f x} ≤
        ∑ k ∈ Finset.Iic d, D.card.choose k by
    have e (m d : ℕ) : (∑ k ∈ Finset.Iic d, m.choose k) ≤ (d+1)*(m+1)^d := by
      calc
        _ ≤ ∑ _k ∈ Finset.Iic d, (m+1)^d := by
          apply Finset.sum_le_sum
          intro k hk
          exact (Nat.choose_le_pow m k).trans ((Nat.pow_le_pow_left (Nat.le_succ m) k).trans
            (Nat.pow_le_pow_right (by omega) (Finset.mem_Iic.mp hk)))
        _ = _ := by simp
    exact ⟨h, e, fun X _ H d hd D => (h X H d hd D).trans (e _ _)⟩
  intro X _ H d hd D
  let Y := {f : D → Bool // ∃ h ∈ H, ∀ x : D, h (x : X) = f x}
  let F (f : Y) := Finset.univ.filter (fun x : D => f.val x = true)
  let A := Finset.univ.image F
  have hf : Function.Injective F := by
    intro f g h
    apply Subtype.ext
    funext x
    have e : f.val x = true ↔ g.val x = true := by
      simpa [F] using (show x ∈ F f ↔ x ∈ F g by rw [h])
    exact Bool.eq_iff_iff.mpr e
  have b : A.vcDim ≤ d := by
    apply Finset.sup_le
    intro I hi
    have sh := Finset.mem_shatterer.mp hi
    have v := hd (I.image Subtype.val) (by
      intro f
      obtain ⟨U,hu,e⟩ := sh (Finset.filter_subset (fun x : D => f x = true) I)
      obtain ⟨g,_,rfl⟩ := Finset.mem_image.mp hu
      obtain ⟨h,hh,hg⟩ := g.property
      refine ⟨h,hh,?_⟩
      intro x hx
      obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx
      rw [hg y]
      apply Bool.eq_iff_iff.mpr
      simpa [F,hy] using (show y ∈ I ∩ F g ↔ y ∈ I.filter (fun x : D => f x = true) by rw [e]))
    rwa [Finset.card_image_of_injective _ Subtype.val_injective] at v
  have ha : Nat.card Y = A.card := by
    unfold A
    rw [Finset.card_image_of_injective _ hf, Finset.card_univ, Nat.card_eq_fintype_card]
  refine ha.le.trans ((Finset.card_le_card_shatterer A).trans
    (Finset.card_shatterer_le_sum_vcDim.trans ?_))
  rw [Fintype.card_coe]
  exact Finset.sum_le_sum_of_subset (Finset.Iic_subset_Iic.mpr b)
