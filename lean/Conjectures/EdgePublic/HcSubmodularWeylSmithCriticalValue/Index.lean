import Mathlib

noncomputable section
open Finset
open scoped Classical
namespace Weyl

private theorem index_product {A : Type} [CommGroup A] (H K : Subgroup A) :
    (H ⊓ K).index * (H ⊔ K).index = H.index * K.index := by
  rw [Subgroup.index_inf, mul_right_comm, ← Subgroup.relIndex_sup_left K H,
    Subgroup.relIndex_mul_index (show H ≤ H ⊔ K from le_sup_left)]

theorem idx (I G : Type) [Fintype I] [Nonempty I] [Group G] [Fintype G] [MulAction G I]
    (q : ℕ) (hq:1 < q) (W : (I → ℕ) → ℕ)
    (h : ∀ l : ℕ, ∃ (A : Type) (_ : CommGroup A) (_ : Fintype A)
        (z : A → I → ℕ) (K : (I → ℕ) → Subgroup A),
        (∀ g : G, ∃ σ : Equiv.Perm A, ∀ a i, z (σ a) i = z a (g • i)) ∧
        ∀ n : I → ℕ, (∀ i, n i ≤ l) →
        (∀ a, a ∈ K n ↔ ∀ i, n i ≤ z a i) ∧
        Nat.card A = Nat.card (K n) * q ^ W n) :
    (∀ x y : I → ℕ, W (x ⊔ y) + W (x ⊓ y) ≤ W x + W y) ∧
    ∀ (g:G) (x:I → ℕ), W (fun i => x (g • i)) = W x := by
  constructor
  · intro x y
    let l := univ.sup (x ⊔ y)
    obtain ⟨A, _, _, z, K, _, hk⟩ := h l
    have hu : ∀ i, (x ⊔ y) i ≤ l := fun i => Finset.le_sup (mem_univ i)
    have hx : ∀ i, x i ≤ l := fun i => le_trans le_sup_left (hu i)
    have hy : ∀ i, y i ≤ l := fun i => le_trans le_sup_right (hu i)
    have hd : ∀ i, (x ⊓ y) i ≤ l := fun i => le_trans inf_le_left (hx i)
    have hi (n : I → ℕ) (hn : ∀ i, n i ≤ l) : q ^ W n = (K n).index :=
      Nat.eq_of_mul_eq_mul_left Nat.card_pos
        ((hk n hn).2.symm.trans (K n).card_mul_index.symm)
    have he : K (x ⊔ y) = K x ⊓ K y := by
      ext a
      simp only [Subgroup.mem_inf, (hk _ hu).1, (hk _ hx).1, (hk _ hy).1,
        Pi.sup_apply, sup_le_iff, forall_and]
    have hs : K x ⊔ K y ≤ K (x ⊓ y) := by
      apply sup_le
      · intro a ha
        exact ((hk _ hd).1 a).2 fun i => le_trans inf_le_left (((hk _ hx).1 a).1 ha i)
      · intro a ha
        exact ((hk _ hd).1 a).2 fun i => le_trans inf_le_right (((hk _ hy).1 a).1 ha i)
    apply (Nat.pow_le_pow_iff_right hq).mp
    rw [pow_add, pow_add, hi _ hu, hi _ hd, hi _ hx, hi _ hy, he, ← index_product (K x) (K y)]
    exact Nat.mul_le_mul_left _ (Nat.le_of_dvd Subgroup.index_pos
      (Subgroup.index_dvd_of_le hs))
  · intro g x
    obtain ⟨A, _, _, z, K, hperm, hk⟩ := h (univ.sup x)
    obtain ⟨σ, hσ⟩ := hperm g
    have hx : ∀ i, x i ≤ univ.sup x := fun i => Finset.le_sup (mem_univ i)
    let y : I → ℕ := fun i => x (g • i)
    have hy : ∀ i, y i ≤ univ.sup x := fun i => hx (g • i)
    have he : Nat.card (K x) = Nat.card (K y) := by
      apply Nat.card_congr
      refine Equiv.subtypeEquiv σ ?_
      intro a
      change a ∈ K x ↔ σ a ∈ K y
      rw [(hk _ hx).1, (hk _ hy).1]
      simp only [y, hσ]
      exact (MulAction.toPerm g : Equiv.Perm I).surjective.forall
    apply Nat.pow_right_injective hq
    apply Nat.eq_of_mul_eq_mul_left (Nat.card_pos (α := K y))
    exact (hk _ hy).2.symm.trans (he ▸ (hk _ hx).2)

end Weyl
