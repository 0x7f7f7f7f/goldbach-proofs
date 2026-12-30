import Conjectures.AbelianCayleyHamilton.OddCyclicFibreLift.Stitch

open Equiv
namespace Fibre
theorem distinct {A Q : Type} [AddCommGroup A] [DecidableEq A]
    (a : A) (π : A → Q) (p : Perm A) (B : Finset Q) (w : Q → A)
    (hp : ∀ x, π (x+a) = π x) (hc : ∀ x, p x + a = p (x+a))
    (hn : ∀ x, π (p x) ≠ π x)
    (hw : ∀ q ∈ B, π (w q) = q) (hj : joined a p (B.image w)) :
    ∀ x y z, x ∈ B → y ∈ B →
      (w x=z ∨ p (w x)=z) → (w y=z ∨ p (w y)=z) → x=y
    := by
  let hit (b t : A) := if t = b ∨ t = b+a then (1 : ℤ) else 0
  have off (b t : A) (h : π t ≠ π b) : hit b t = 0 := by
    have ne : t ≠ b := fun e => h (congrArg π e)
    have na : t ≠ b+a := fun e => h ((congrArg π e).trans (hp b))
    simp [hit, ne, na]
  have kept (b : A) (hb : b ∈ B.image w) (t : A)
      (ht : t ∉ B.image w) (ha : t-a ∉ B.image w) : hit b t = 0 := by
    have ne : t ≠ b := fun e => ht (e.symm ▸ hb)
    have na : t ≠ b+a := fun e => ha ((sub_eq_iff_eq_add.mpr e).symm ▸ hb)
    simp [hit, ne, na]
  have pair (i : Q) (hi : i ∈ B) (t : A) (ht : t ∈ B.image w) :
      hit (w i) t = hit (w i) (t+a) := by
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp ht
    by_cases e : j = i
    · subst j
      simp [hit]
    have h : π (w j) ≠ π (w i) := by rw [hw j hj, hw i hi]; exact e
    rw [off _ _ h, off _ _ (by rw [hp]; exact h)]
  have avoid (i j : Q) (hi : i ∈ B) (hj' : j ∈ B) : p (w i) ≠ w j := by
    intro e
    have pull (t : A) : hit (w j) (p t) = hit (w i) t := by
      simp only [hit, ← e, hc, p.injective.eq_iff]
    have same := hj (hit (w j))
      (fun t ht ha => by
        rw [pull, kept _ (Finset.mem_image_of_mem w hj') t ht ha,
          kept _ (Finset.mem_image_of_mem w hi) t ht ha])
      (fun t ht => ⟨pair j hj' t ht, by rw [pull, pull, pair i hi t ht]⟩)
      (w j) (p (w j))
    rw [off _ _ (hn (w j))] at same
    simp [hit] at same
  intro x y z hx hy h₁ h₂
  have inj (e : w x = w y) : x = y :=
    (hw x hx).symm.trans ((congrArg π e).trans (hw y hy))
  rcases h₁ with h | h <;> rcases h₂ with k | k
  · exact inj (h.trans k.symm)
  · exact (avoid y x hy hx (k.trans h.symm)).elim
  · exact (avoid x y hx hy (h.trans k.symm)).elim
  · exact inj (p.injective (h.trans k.symm))

end Fibre
