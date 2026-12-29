import Mathlib

/-- Stable sorting intertwines any strictly order-reversing symmetry with index reversal. -/
theorem sortDesc_commutes_rev {A : Type*} [LinearOrder A] {n : ℕ} (x : Fin n → A)
    (s : A → A) (hs : StrictAnti s) (hx : ∀ i, x i.rev = s (x i)) (i : Fin n) :
    Tuple.sortDesc x i.rev = (Tuple.sortDesc x i).rev := by
  let p := Tuple.sortDesc x
  let q := Fin.revPerm * p * Fin.revPerm
  have hp := (Tuple.eq_sortDesc_iff (σ := p) (f := x)).mp rfl
  have he : q = p := by
    apply Tuple.eq_sortDesc_iff.mpr
    constructor
    · intro i j hij
      change x (p j.rev).rev ≤ x (p i.rev).rev
      rw [hx, hx]
      exact hs.antitone (hp.1 (Fin.rev_le_rev.mpr hij))
    · intro i j hij ht
      change x (p i.rev).rev = x (p j.rev).rev at ht
      rw [hx, hx] at ht
      exact Fin.rev_le_rev.mpr (hp.2 (Fin.rev_le_rev.mpr hij) (hs.injective ht.symm))
  have h : (p i.rev).rev = p i := DFunLike.congr_fun he i
  exact Fin.rev_eq_iff.mp h

theorem Conjectures.Liuxiv.FoldedChamberSort : (∀ (n : ℕ),
  let fixed := fun x : Fin n → ℤ => ∀ i, x (Fin.rev i) = -x i
  let W := fun p : Equiv.Perm (Fin n) => ∀ i, p (Fin.rev i) = Fin.rev (p i)
  (∀ p, W p → (∀ x, fixed x → ∀ i, x (p i) = x i) → p = 1) ∧
  ∀ x, fixed x → ∃! y : Fin n → ℤ,
    fixed y ∧ Antitone y ∧ ∃ p, W p ∧ ∀ i, y i = x (p i)) := by
  intro n fixed W
  constructor
  · intro p _ hp
    let f (i : Fin n) : ℤ := (i.val:ℤ) - i.rev.val
    have hf : fixed f := by
      intro i
      simp only [f, Fin.rev_rev, neg_sub]
    ext i
    have he := hp f hf i
    simp only [f, Fin.val_rev] at he
    change (p i).val = i.val
    omega
  · intro x hx
    let p := Tuple.sortDesc x
    have hW : W p := sortDesc_commutes_rev x Neg.neg (fun _ _ => neg_lt_neg) hx
    have hp : Antitone (x ∘ p) := Tuple.antitone_sortDesc x
    refine ⟨x ∘ p, ⟨?_, hp, p, hW, fun _ => rfl⟩, ?_⟩
    · intro i
      exact (congrArg x (hW i)).trans (hx _)
    · rintro y ⟨_, hy, q, _, he⟩
      have h : y = x ∘ q := funext he
      rw [h] at hy ⊢
      exact Tuple.unique_antitone hy hp
