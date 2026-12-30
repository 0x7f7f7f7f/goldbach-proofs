import Mathlib

set_option maxHeartbeats 1600000 in
theorem Conjectures.Liuxiv.CrossAuxGluingCharacterIdempotents : (∀ (X I J A : Type) [Fintype I] [Fintype J] [DecidableEq J]
    [CommRing A] [Algebra ℂ A] (U : Set X) (S : I → Finset X)
    (f : ∀ i, ∀ x : U, x.val ∉ S i → J) (χ : J → A →ₐ[ℂ] ℂ),
  (∀ x : U, ∃ i, x.val ∉ S i) → Function.Injective χ →
  ((∀ i k (x : U) (hi : x.val ∉ S i) (hk : x.val ∉ S k), f i x hi = f k x hk) ↔
    ∃! F : U → J, ∀ i x h, F x = f i x h) ∧
  ∃ b : J → J → A, (∀ i j, i ≠ j → χ i (b i j) ≠ χ j (b i j)) ∧
    let e := fun j => ∏ i ∈ Finset.univ.erase j,
      (χ j (b i j) - χ i (b i j))⁻¹ • (b i j - algebraMap ℂ A (χ i (b i j)))
    (∀ i j, χ i (e j) = if i = j then 1 else 0) ∧
    ∀ (V : Type) [AddCommGroup V] [Module ℂ V] (ρ : A →ₐ[ℂ] Module.End ℂ V),
      (∀ a, (∀ i, χ i a = 0) → ρ a = 0) →
      (∑ j, ρ (e j)) = 1 ∧
      (∀ i j, ρ (e i) * ρ (e j) = if i = j then ρ (e i) else 0) ∧
      ∀ j v, ρ (e j) v = v ↔ ∀ a, ρ a v = χ j a • v) := by
  classical
  intro X I J A _ _ _ _ _ U S f χ hU hχ
  constructor
  · choose i hi using hU
    constructor
    · intro H
      refine ⟨fun x => f (i x) x (hi x), fun k x h => H _ _ _ _ _, ?_⟩
      intro F hF
      funext x
      exact hF _ x (hi x)
    · rintro ⟨F,hF,_⟩ i k x hi hk
      exact (hF i x hi).symm.trans (hF k x hk)
  have hb : ∀ i j, ∃ a, i ≠ j → χ i a ≠ χ j a := by
    intro i j
    by_cases h : i = j
    · exact ⟨0,fun e => (e h).elim⟩
    have : ∃ a, χ i a ≠ χ j a := by
      by_contra! he
      exact h (hχ (AlgHom.ext he))
    exact this.imp fun a ha _ => ha
  choose b hb using hb
  refine ⟨b,hb,?_⟩
  intro e
  have he : ∀ i j, χ i (e j) = if i = j then 1 else 0 := by
    intro i j
    dsimp [e]
    rw [map_prod]
    split_ifs with h
    · subst i
      apply Finset.prod_eq_one
      intro k hk
      simp [Algebra.smul_def,
        sub_ne_zero.mpr (hb k j (Finset.mem_erase.mp hk).1).symm]
    · apply Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨h,Finset.mem_univ i⟩)
      simp
  refine ⟨he,?_⟩
  intro V _ _ ρ hρ
  have eq : ∀ a b, (∀ i, χ i a = χ i b) → ρ a = ρ b := by
    intro a b h
    rw [← sub_eq_zero, ← map_sub]
    exact hρ _ fun i => by rw [map_sub, h, sub_self]
  refine ⟨?_,?_,?_⟩
  · rw [← map_sum, ← map_one ρ]
    apply eq
    intro i
    simp [map_sum, he]
  · intro i j
    rw [← map_mul]
    by_cases hi : i = j
    · subst j
      rw [if_pos rfl]
      apply eq
      intro k
      by_cases hk : k = i <;> simp [hk,he]
    · rw [if_neg hi, ← map_zero ρ]
      apply eq
      intro k
      by_cases hk : k = i <;> simp [hk,hi,he]
  · intro j v
    constructor
    · intro h a
      have hh : ρ (a * e j) = ρ (χ j a • e j) := by
        apply eq
        intro i
        by_cases hi : i = j <;> simp [hi,he]
      rw [map_mul, map_smul] at hh
      simpa [h] using DFunLike.congr_fun hh v
    · intro h
      simpa [he] using h (e j)
