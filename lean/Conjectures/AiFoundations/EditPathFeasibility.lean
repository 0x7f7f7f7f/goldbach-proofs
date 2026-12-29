import Mathlib

theorem Conjectures.AiFoundations.EditPathFeasibility : (by
  classical
  exact ∀ (V : Type) (E : V → V → Prop) (q : V → V → ℕ) (e : V → ℕ),
    (∃ x z : V → ℕ, (∀ a, x a + z a ≤ e a) ∧
      ∀ a b, E a b → q a b ≤ x a + z b) ↔
    ∀ (n : ℕ) (p : ℕ → V), (∀ i < n, E (p i) (p (i+1))) →
      (∑ i ∈ Finset.range n, q (p i) (p (i+1))) ≤
        e (p 0) + ∑ i ∈ Finset.range n, e (p (i+1))) := by
  classical
  intro V E q e
  constructor
  · rintro ⟨x, z, hV, hE⟩ n p h
    suffices (∑ i ∈ Finset.range n, q (p i) (p (i+1))) + x (p n) ≤
        e (p 0) + ∑ i ∈ Finset.range n, e (p (i+1)) by omega
    induction n with
    | zero =>
      simp only [Finset.range_zero, Finset.sum_empty, zero_add, add_zero]
      have := hV (p 0)
      omega
    | succ n ih =>
      specialize ih (fun i hi => h i (by omega))
      have hq := hE _ _ (h n (by omega))
      have hv := hV (p (n+1))
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      omega
  · intro h
    let W : V → ℕ → Prop := fun a k =>
      ∀ (n : ℕ) (p : ℕ → V), p 0 = a → (∀ i < n, E (p i) (p (i+1))) →
        (∑ i ∈ Finset.range n, q (p i) (p (i+1))) ≤
          k + ∑ i ∈ Finset.range n, e (p (i+1))
    have he (a : V) : W a (e a) := by
      intro n p hp hw
      rw [← hp]
      exact h n p hw
    have ex (a : V) : ∃ k, W a k := ⟨e a, he a⟩
    let x := fun a => Nat.find (ex a)
    have hx (a : V) : W a (x a) := Nat.find_spec (ex a)
    have hle (a : V) : x a ≤ e a := Nat.find_min' (ex a) (he a)
    refine ⟨x, fun a => e a - x a, fun a => (Nat.add_sub_of_le (hle a)).le, ?_⟩
    intro a b hab
    change q a b ≤ x a + (e b - x b)
    have step (n : ℕ) (p : ℕ → V) (hp : p 0 = b)
        (hw : ∀ i < n, E (p i) (p (i+1))) :
        q a b + (∑ i ∈ Finset.range n, q (p i) (p (i+1))) ≤
          x a + (e b + ∑ i ∈ Finset.range n, e (p (i+1))) := by
      let f : ℕ → V := fun i => Nat.casesOn i a p
      have hf : ∀ i < n+1, E (f i) (f (i+1)) := by
        intro i hi
        cases i with
        | zero => exact show E a (p 0) from hp.symm ▸ hab
        | succ i => exact hw i (by omega)
      have hs := hx a (n+1) f rfl hf
      rw [Finset.sum_range_succ', Finset.sum_range_succ'] at hs
      have h0 : f 0 = a := rfl
      have h1 (i : ℕ) : f (i+1) = p i := rfl
      simp only [h0, h1, hp] at hs
      omega
    have hq := step 0 (fun _ => b) rfl (fun i hi => by omega)
    simp at hq
    have hxb : x b ≤ x a + e b - q a b := by
      apply Nat.find_min' (ex b)
      intro n p hp hw
      have := step n p hp hw
      omega
    omega

