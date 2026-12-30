import Mathlib

open Equiv
namespace Fibre
theorem vertical {A Q : Type} [AddCommGroup A] [Fintype A] [DecidableEq A]
    [Fintype Q] [DecidableEq Q] {t : ℕ} (a : A) (π : A → Q)
    (b : Fin t → Perm Q) (p : Fin t → Perm A)
    (ho : Function.Surjective π)
    (hs : ∀ x y, π x = π y ↔ ∃ n : ℕ, x + n • a = y)
    (hp : ∀ i x, π (p i x) = b i (π x)) (_hc : ∀ i x, p i x + a = p i (x+a))
    (hn : ∀ i x, b i x ≠ x)
    (F : Fin t → Finset Q)
    (hl : ∀ f : Q → ℤ, (∀ i, ∀ q ∈ F i, f q = f (b i q)) → ∀ x y, f x = f y)
    (ht : ∀ w : Fin t → Q → ZMod 2, (∀ q, (∑ i, ∑ x ∈ F i,
          ((if x = q then w i x else 0) + (if b i x = q then w i x else 0))) = 0) →
        ∀ i, ∀ x ∈ F i, w i x = 0)
    (w : Fin t → Q → A) (hw : ∀ i, ∀ q ∈ F i, π (w i q) = q)
    (hsep : ∀ i j x y z, x ∈ F i → y ∈ F j →
      (w i x=z ∨ p i (w i x)=z) → (w j y=z ∨ p j (w j y)=z) → i=j ∧ x=y)
    (f : A → ℤ)
    (keep : ∀ z, (∀ i, ∀ q ∈ F i, w i q ≠ z ∧ p i (w i q) ≠ z) → f z = f (z+a))
    (lo : ∀ i, ∀ q ∈ F i, f (w i q) = f (p i (w i q)))
    (hi : ∀ i, ∀ q ∈ F i, f (w i q+a) = f (p i (w i q)+a)) :
    ∀ x y, f x = f y
    := by
  have hπ (z : A) : π z = π (z+a) := (hs _ _).mpr ⟨1, by simp⟩
  have diff (z₀ : A) : f z₀ = f (z₀+a) := by
    let φ (z : A) : ZMod 2 := if f z = f z₀ then 1 else 0
    let D (z : A) := φ z - φ (z+a)
    have same (i) (x) (hx : x ∈ F i) : D (p i (w i x)) = D (w i x) := by
      simp only [D, φ, lo i x hx, hi i x hx]
    have expand (c : A → ZMod 2) (z : A) :
        c z * D z = ∑ i, ∑ x ∈ F i,
          ((if w i x = z then c (w i x) * D (w i x) else 0) +
           (if p i (w i x) = z then c (p i (w i x)) * D (w i x) else 0)) := by
      by_cases h : ∃ i, ∃ x ∈ F i, w i x = z ∨ p i (w i x) = z
      · obtain ⟨i, x, hx, hz⟩ := h
        have dis (j) (y) (hy : y ∈ F j) (hne : ¬ (i = j ∧ x = y)) :
            w j y ≠ z ∧ p j (w j y) ≠ z :=
          ⟨fun e => hne (hsep i j x y z hx hy hz (.inl e)),
           fun e => hne (hsep i j x y z hx hy hz (.inr e))⟩
        have ne : p i (w i x) ≠ w i x := by
          intro e
          exact hn i _ ((hp i _).symm.trans (congrArg π e))
        rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
        · rw [Finset.sum_eq_single_of_mem x hx]
          · rcases hz with rfl | rfl
            · simp [ne]
            · simp [ne.symm, same i x hx]
          · intro y hy hne
            obtain ⟨h1,h2⟩ := dis i y hy (fun e => hne e.2.symm)
            simp [h1,h2]
        · intro j _ hne
          apply Finset.sum_eq_zero
          intro y hy
          obtain ⟨h1,h2⟩ := dis j y hy (fun e => hne e.1.symm)
          simp [h1,h2]
      · push Not at h
        have hz := keep z h
        have hd : D z = 0 := by simp [D, φ, hz]
        rw [hd, mul_zero]
        symm
        apply Finset.sum_eq_zero
        intro i _
        apply Finset.sum_eq_zero
        intro x hx
        obtain ⟨h1,h2⟩ := h i x hx
        simp [h1,h2]
    have balance (c : A → ZMod 2) :
        ∑ z, c z * D z = ∑ i, ∑ x ∈ F i,
          (c (w i x) * D (w i x) + c (p i (w i x)) * D (w i x)) := by
      conv_lhs => arg 2; ext z; rw [expand c z]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro x _
      simp [Finset.sum_add_distrib]
    have vanish := ht (fun i x => D (w i x)) (by
      intro q
      let c (z : A) : ZMod 2 := if π z = q then 1 else 0
      have htelescope : ∑ z, c z * D z = 0 := by
        have hshift (z : A) : c z * D z = c z * φ z - c (z+a) * φ (z+a) := by
          have he : c (z+a) = c z := by simp only [c, ← hπ z]
          rw [he, ← mul_sub]
        simp_rw [hshift]
        rw [Finset.sum_sub_distrib, sub_eq_zero]
        exact (Equiv.sum_comp (Equiv.addRight a) (fun z => c z * φ z)).symm
      rw [balance] at htelescope
      refine Eq.trans ?_ htelescope
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro x hx
      simp [c, hp, hw i x hx, ite_mul])
    have hzero : D z₀ = 0 := by
      have he := expand (fun _ => 1) z₀
      rw [one_mul] at he
      rw [he]
      apply Finset.sum_eq_zero
      intro i _
      apply Finset.sum_eq_zero
      intro x hx
      simp [vanish i x hx]
    by_contra h
    simp [D, φ, Ne.symm h] at hzero
  have fibre (x y : A) (h : π x = π y) : f x = f y := by
    obtain ⟨n, rfl⟩ := (hs x y).mp h
    clear h
    induction n with
    | zero => simp
    | succ n ih => rw [succ_nsmul, ← add_assoc, ← diff, ih]
  choose s hsec using ho
  have descend (z : A) : f (s (π z)) = f z := fibre _ _ (hsec _)
  have connected := hl (fun q => f (s q)) (by
    intro i q hq
    exact (fibre _ (w i q) ((hsec q).trans (hw i q hq).symm)).trans
      ((lo i q hq).trans (fibre _ _ (by rw [hp, hw i q hq, hsec]))))
  intro x y
  exact (descend x).symm.trans ((connected (π x) (π y)).trans (descend y))

end Fibre
