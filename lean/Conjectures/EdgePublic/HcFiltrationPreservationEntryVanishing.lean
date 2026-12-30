import Mathlib

theorem Conjectures.EdgePublic.HcFiltrationPreservationEntryVanishing : (∀ (F : Type*) [NontriviallyNormedField F] (n : ℕ)
    (A : (Matrix (Fin n) (Fin n) F)ˣ) (w : Fin n → ℤ)
    (g : Matrix (Fin n) (Fin n) F),
    (∀ k x, x ∈ Submodule.span F {y : Fin n → F | ∃ i, k ≤ w i ∧ y = fun j => (A : Matrix (Fin n) (Fin n) F) j i} →
      g.mulVec x ∈ Submodule.span F {y : Fin n → F | ∃ i, k ≤ w i ∧ y = fun j => (A : Matrix (Fin n) (Fin n) F) j i}) ↔
    ∀ i j, w i < w j →
      ((↑A⁻¹ : Matrix (Fin n) (Fin n) F) * g * (A : Matrix (Fin n) (Fin n) F)) i j = 0) := by
  classical
  intro F _ n A w g
  let M : Matrix (Fin n) (Fin n) F := A.val
  let N : Matrix (Fin n) (Fin n) F := A.inv
  let S (k : ℤ) := {y : Fin n → F | ∃ i, k ≤ w i ∧ y = fun j => M j i}
  have coord (k : ℤ) (x : Fin n → F) :
      x ∈ Submodule.span F (S k) ↔ ∀ i, w i < k → N.mulVec x i = 0 := by
    have hNM : N * M = 1 := A.inv_val
    have hMN : M * N = 1 := A.val_inv
    constructor
    · intro h i hi
      induction h using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨j,hj,rfl⟩ := hy
        have hn : i ≠ j := by rintro rfl; omega
        change (N * M) i j = 0
        rw [hNM, Matrix.one_apply,if_neg hn]
      | zero => simp
      | add a b _ _ ha hb => simp [Matrix.mulVec_add,ha,hb]
      | smul t a _ ha => simp [Matrix.mulVec_smul,ha]
    · intro h
      have he : x = ∑ i, N.mulVec x i • (fun j => M j i) := by
        calc
          x = M.mulVec (N.mulVec x) := by rw [Matrix.mulVec_mulVec,hMN,Matrix.one_mulVec]
          _ = _ := by
            funext j
            rw [Finset.sum_apply]
            simp only [Matrix.mulVec,dotProduct,Pi.smul_apply,smul_eq_mul]
            exact Finset.sum_congr rfl (fun _ _ => mul_comm _ _)
      rw [he]
      refine Submodule.sum_mem _ (fun i _ => ?_)
      by_cases hi : k ≤ w i
      · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i,hi,rfl⟩)
      · rw [h i (lt_of_not_ge hi),zero_smul]
        exact Submodule.zero_mem _
  have col (i j : Fin n) :
      (N * g * M) i j = N.mulVec (g.mulVec (fun t => M t j)) i := by
    rw [Matrix.mulVec_mulVec]
    rfl
  change (∀ k x, x ∈ Submodule.span F (S k) → g.mulVec x ∈ Submodule.span F (S k)) ↔
    ∀ i j, w i < w j → (N * g * M) i j = 0
  constructor
  · intro h i j hij
    rw [col]
    exact (coord _ _).mp (h (w j) _ (Submodule.subset_span ⟨j,le_rfl,rfl⟩)) i hij
  · intro h k x hx
    induction hx using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨j,hj,rfl⟩ := hy
      apply (coord _ _).mpr
      intro i hi
      rw [← col]
      exact h i j (lt_of_lt_of_le hi hj)
    | zero => simp
    | add a b _ _ ha hb => rw [Matrix.mulVec_add]; exact Submodule.add_mem _ ha hb
    | smul t a _ ha => rw [Matrix.mulVec_smul]; exact Submodule.smul_mem _ t ha
