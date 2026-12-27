import Mathlib

theorem Conjectures.GeneralizedRamanujan.WeightSpanBracket : (by
  classical
  exact ∀ (A : Type) [Ring A] [Algebra ℂ A] (h : A), let D := fun m : ℕ => Submodule.span ℂ {x : A | ∃ k : ℕ, m ≤ k ∧ h*x-x*h = (k : ℂ) • x}; ∀ (i j : ℕ) (x y : A), x ∈ D i → y ∈ D j → x*y-y*x ∈ D (i+j)) := by
  intro A _ _ h D
  have prod (i j : ℕ) (x y : A) (hx : x ∈ D i) (hy : y ∈ D j) : x*y ∈ D (i+j) := by
    induction hx using Submodule.span_induction with
    | zero => simpa only [zero_mul] using (D (i+j)).zero_mem
    | add a b _ _ ha hb => rw [add_mul]; exact (D _).add_mem ha hb
    | smul c a _ ha => rw [smul_mul_assoc]; exact (D _).smul_mem c ha
    | mem a ha =>
      obtain ⟨k,hk,he⟩ := ha
      induction hy using Submodule.span_induction with
      | zero => simpa only [mul_zero] using (D (i+j)).zero_mem
      | add a b _ _ ha hb => rw [mul_add]; exact (D _).add_mem ha hb
      | smul c b _ hb => rw [mul_smul_comm]; exact (D _).smul_mem c hb
      | mem b hb =>
        obtain ⟨l,hl,hf⟩ := hb
        apply Submodule.subset_span
        refine ⟨k+l,Nat.add_le_add hk hl,?_⟩
        rw [Nat.cast_add, add_smul, ← smul_mul_assoc, ← mul_smul_comm, ← he, ← hf]
        noncomm_ring
  intro i j x y hx hy
  apply (D _).sub_mem (prod i j x y hx hy)
  rw [Nat.add_comm]
  exact prod j i y x hy hx
