import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

open Matrix

theorem Conjectures.Liuxiv.ParabolicLeviFactor : (∀ (R I : Type) [CommRing R] [Fintype I] [DecidableEq I]
  (r : ℕ) (b : I → Fin r) (g : Matrix.GeneralLinearGroup I R),
  g.val.BlockTriangular b →
  ∃! p : Matrix.GeneralLinearGroup I R × Matrix.GeneralLinearGroup I R,
    g = p.1 * p.2 ∧
    (∀ i j, b i ≠ b j → p.1.val i j = 0) ∧
    (∀ i j, b j ≤ b i → p.2.val i j = (1 : Matrix I I R) i j)) := by
  intro R I _ _ _ r b g hg
  let P := fun M : Matrix I I R => Matrix.of fun i j => if b i = b j then M i j else 0
  have hp (M : Matrix I I R) (i j) : P M i j = if b i = b j then M i j else 0 := rfl
  have h1 : P 1 = 1 := by
    ext i j
    by_cases h : i = j
    · subst j; simp [hp]
    · simp [hp,h]
  have hid (M : Matrix I I R) : P (P M) = P M := by
    ext i j
    rw [hp,hp]
    split <;> rfl
  have htri (M : Matrix I I R) : (P M).BlockTriangular b := by
    intro i j h
    rw [hp,ite_eq_right h.ne']
  have hmul {M N : Matrix I I R} (hm : M.BlockTriangular b) (hn : N.BlockTriangular b) :
      P M * P N = P (M*N) := by
    ext i j
    have hsum : (if b i = b j then ∑ k, M i k * N k j else 0) =
        ∑ k, if b i = b j then M i k * N k j else 0 := by
      by_cases h : b i = b j <;> simp [h]
    rw [hp (M*N),Matrix.mul_apply,Matrix.mul_apply,hsum]
    apply Finset.sum_congr rfl
    intro k _
    rw [hp,hp]
    by_cases hik : b i = b k
    · rw [ite_eq_left hik,hik];split <;> simp_all only [ite_eq_left,ite_eq_right,mul_zero]
    rw [ite_eq_right hik,zero_mul]
    by_cases hij : b i = b j
    · rw [ite_eq_left hij]
      rcases lt_or_gt_of_ne hik with h|h
      · rw [hn (show b j < b k by rwa [← hij]),mul_zero]
      · rw [hm h,zero_mul]
    · rw [ite_eq_right hij]
  have hi : (g⁻¹).val.BlockTriangular b := by
    let := g.invertible
    rw [Matrix.GeneralLinearGroup.coe_inv]
    exact Matrix.blockTriangular_inv_of_blockTriangular hg
  let L : Matrix.GeneralLinearGroup I R :=
    ⟨P g.val, P (g⁻¹).val,by rw [hmul hg hi,Units.mul_inv,h1],
      by rw [hmul hi hg,Units.inv_mul,h1]⟩
  have hU : (L⁻¹ * g).val.BlockTriangular b := (htri (g⁻¹).val).mul hg
  have hu : P (L⁻¹ * g).val = 1 := by
    change P (P (g⁻¹).val * g.val) = 1
    rw [← hmul (htri _) hg,hid,hmul hi hg,Units.inv_mul,h1]
  refine ⟨(L,L⁻¹*g),⟨(mul_inv_cancel_left L g).symm,?_,?_⟩,?_⟩
  · intro i j h
    exact (hp g.val i j).trans (ite_eq_right h)
  · intro i j h
    rcases h.eq_or_lt with he|he
    · have h' := congrArg (fun M : Matrix I I R => M i j) hu
      change P (L⁻¹*g).val i j = _ at h'
      rwa [hp,ite_eq_left he.symm] at h'
    · exact (hU he).trans (Matrix.blockTriangular_one (b := b) he).symm
  · rintro ⟨X,Y⟩ ⟨h,hx,hy⟩
    change g = X*Y at h
    have hx' : X.val.BlockTriangular b := fun _ _ he => hx _ _ he.ne'
    have hy' : Y.val.BlockTriangular b := by
      intro i j he
      exact (hy i j he.le).trans (Matrix.blockTriangular_one (b := b) he)
    have hpx : P X.val = X.val := by
      ext i j
      rw [hp]
      split
      · rfl
      · exact (hx i j ‹_›).symm
    have hpy : P Y.val = 1 := by
      ext i j
      rw [hp]
      split
      · exact hy i j (le_of_eq (Eq.symm ‹_›))
      · exact (Matrix.one_apply_ne (fun e => ‹b i ≠ b j› (congrArg b e))).symm
    have he : L = X := by
      apply Units.ext
      change P g.val = X.val
      rw [h,Units.val_mul,← hmul hx' hy',hpx,hpy,mul_one]
    change (X,Y) = (L,L⁻¹*g)
    rw [he,h,inv_mul_cancel_left]
