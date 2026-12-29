import Conjectures.LanglandsBridges.V26Part2TwistedInductionAndBothKernels.SpinBlock

/-!
Order the basis in three groups. The two outer diagonal blocks are
inverse transposes, by the polar pairing. Their determinants cancel
and the middle block has the determinant of the whole matrix.
-/

namespace TJ.Spin
open LiuInert LiuInert.Inert

variable {n : ℕ} {k G : Type}

private abbrev Outer (hn : 2 ≤ n) := {i : J n // i ≠ hi hn}

private def parts (hn : 2 ≤ n) : Outer hn ⊕ (Fin 3 ⊕ Outer hn) ≃ I n where
  toFun := Sum.elim (fun i => e i.val) (Sum.elim (idx hn) (fun i => f i.val))
  invFun := Sum.elim
    (fun i => if h : i = hi hn then Sum.inr (Sum.inl 0) else Sum.inl ⟨i, h⟩)
    (Sum.elim
      (fun i => if h : i = hi hn then Sum.inr (Sum.inl 1) else Sum.inr (Sum.inr ⟨i, h⟩))
      (fun _ => Sum.inr (Sum.inl 2)))
  left_inv := by
    rintro (i | j | i)
    · simp [e, i.property]
    · fin_cases j <;> simp [idx, e, f, Inert.z]
    · simp [f, i.property]
  right_inv := by
    rintro (i | i | ⟨⟩)
    · by_cases h : i = hi hn <;> simp [h, idx, e]
    · by_cases h : i = hi hn <;> simp [h, idx, f]
    · rfl

private theorem triangular_det {α β : Type} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] [Field k] (A : Matrix (α ⊕ β) (α ⊕ β) k)
    (h : ∀ i j, A (Sum.inr i) (Sum.inl j) = 0) :
    A.det = A.toBlocks₁₁.det * A.toBlocks₂₂.det := by
  have hz : A.toBlocks₂₁ = 0 := Matrix.ext h
  have he := Matrix.fromBlocks_toBlocks A
  rw [hz] at he
  exact (congrArg Matrix.det he).symm.trans (Matrix.det_fromBlocks_zero₂₁ _ _ _)

private def outerE (hn : 2 ≤ n) (A : M k n) :=
  A.submatrix (fun i : Outer hn => e i.val) (fun i : Outer hn => e i.val)

private def outerF (hn : 2 ≤ n) (A : M k n) :=
  A.submatrix (fun i : Outer hn => f i.val) (fun i : Outer hn => f i.val)

variable [NontriviallyNormedField k] [Group G] {g : G →* M k n} {a : G}

private theorem outer_inverse (hn : 2 ≤ n) (hg : model g) (ha : Par g a) :
    (outerF hn (g a)).transpose * outerE hn (g a) = 1 := by
  ext i j
  rw [Matrix.mul_apply]
  have he : Function.Injective (fun l : Outer hn => e l.val) := by
    intro l m h
    exact Subtype.ext (Sum.inl.inj h)
  calc
    _ = ∑ l : I n, g a⁻¹ (e i.val) l * g a l (e j.val) := by
      refine Fintype.sum_of_injective _ he _ _ ?_ ?_
      · intro l hl
        have hlevel : n ≤ level n l := by
          rcases l with t | t | ⟨⟩
          · by_cases ht : t = hi hn
            · subst t
              exact (level_hi hn).ge
            · exact (hl ⟨⟨t, ht⟩, rfl⟩).elim
          · by_cases ht : t = hi hn
            · subst t
              exact (idx_level hn 1).ge
            · exact (above_level hn ht).le
          · exact le_rfl
        rw [ha ((below_level hn j.property).trans_le hlevel), mul_zero]
      · intro l
        change g a (f l.val) (f i.val) * _ = _
        rw [padj hg a l.val (f i.val), fpol, Matrix.mulVec_single_one]
        rfl
    _ = (1 : M k n) (e i.val) (e j.val) := by
      rw [← Matrix.mul_apply, ← map_mul, inv_mul_cancel, map_one]
    _ = _ := by simp [Matrix.one_apply, e, Subtype.ext_iff]

theorem block_det (hn : 2 ≤ n) (hg : model g) (ha : Par g a) :
    (block hn (g a)).det = 1 := by
  let A := (g a).submatrix (parts hn) (parts hn)
  have hA : A.det = 1 :=
    (Matrix.det_submatrix_equiv_self (parts hn) (g a)).trans (md hg a)
  have hl : ∀ i j, A (Sum.inr i) (Sum.inl j) = 0 := by
    rintro (i | i) j
    · exact ha ((below_level hn j.property).trans_eq (idx_level hn i).symm)
    · exact ha ((below_level hn j.property).trans (above_level hn i.property))
  have hr : ∀ i j, A.toBlocks₂₂ (Sum.inr i) (Sum.inl j) = 0 := by
    intro i j
    exact ha ((idx_level hn j).trans_lt (above_level hn i.property))
  rw [triangular_det A hl, triangular_det _ hr] at hA
  change (outerE hn (g a)).det * ((block hn (g a)).det * (outerF hn (g a)).det) = 1 at hA
  have he := congrArg Matrix.det (outer_inverse hn hg ha)
  rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at he
  calc
    _ = (block hn (g a)).det * ((outerF hn (g a)).det * (outerE hn (g a)).det) := by
      rw [he, mul_one]
    _ = _ := by rw [← hA]; ring

theorem block_so (hn : 2 ≤ n) (hg : model g) (ha : Par g a) :
    (block hn (g a)).det = 1 ∧ ∀ x, Q 1 ((block hn (g a)).mulVec x) = Q 1 x :=
  ⟨block_det hn hg ha, block_Q hn hg ha⟩

end TJ.Spin
