import Mathlib
open Polynomial Matrix

set_option maxHeartbeats 400000 in
theorem Conjectures.Liuxiv.EulerOneMultiplicity : (∀ (I : Type) [Fintype I] (n : ℕ) (d : I → ℕ)
  (A : I → Matrix (Fin n) (Fin n) ℂ), (∀ i, 0 < d i) →
  (∀ i, ∃ P : Matrix.GeneralLinearGroup (Fin n) ℂ,
    ∃ a : Fin n → ℂ, (A i) * P.val = P.val * Matrix.diagonal a) →
  let D := ∏ i, (1 - ((Polynomial.X : Polynomial ℂ) ^ d i) • ((A i).map Polynomial.C)).det
  D ≠ 0 ∧ Polynomial.rootMultiplicity 1 D =
    ∑ i, Module.finrank ℂ (LinearMap.ker ((A i - 1).mulVecLin))) := by
  classical
  intro I _ n d A hd ha D
  have prods {J : Type} (f : J → Polynomial ℂ) (r : J → ℕ)
      (hf : ∀ j, f j ≠ 0 ∧ rootMultiplicity 1 (f j) = r j) (s : Finset J) :
      (∏ j ∈ s, f j) ≠ 0 ∧ rootMultiplicity 1 (∏ j ∈ s, f j) = ∑ j ∈ s, r j := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert j s hj ih =>
      rw [Finset.prod_insert hj, Finset.sum_insert hj]
      have hn := mul_ne_zero (hf j).1 ih.1
      exact ⟨hn, by rw [rootMultiplicity_mul hn, (hf j).2, ih.2]⟩
  unfold D
  apply prods
  intro i
  obtain ⟨P, a, ha⟩ := ha i
  have hp : IsUnit P.val.det := (Matrix.isUnit_iff_isUnit_det _).mp P.isUnit
  let b := fun j => 1 - (X : Polynomial ℂ) ^ d i * C (a j)
  have he : (1 - (X : Polynomial ℂ) ^ d i • (A i).map C).det = ∏ j, b j := by
    have hu : IsUnit (P.val.map C).det := by
      change IsUnit (Polynomial.C.mapMatrix P.val).det
      rw [← RingHom.map_det]
      exact hp.map Polynomial.C
    have hc : (A i).map C * P.val.map C = P.val.map C * (diagonal a).map C := by
      rw [← Matrix.map_mul, ← Matrix.map_mul, ha]
    have hc' : (1 - (X : Polynomial ℂ) ^ d i • (diagonal a).map C) = diagonal b := by
      ext j k
      by_cases h : j = k
      · subst k
        simp [b]
      · simp [Matrix.one_apply, diagonal_apply_ne _ h, h]
    rw [← det_diagonal]
    apply mul_right_cancel₀ hu.ne_zero
    rw [mul_comm (diagonal b).det, ← det_mul, ← det_mul, ← hc', sub_mul, mul_sub,
      one_mul, mul_one, Matrix.smul_mul, Matrix.mul_smul, hc]
  rw [he]
  have hb (j : Fin n) : b j ≠ 0 ∧ rootMultiplicity 1 (b j) = if a j = 1 then 1 else 0 := by
    have hn : b j ≠ 0 := by
      intro hz
      have h := congrArg (Polynomial.eval (0 : ℂ)) hz
      simp [b, zero_pow (hd i).ne'] at h
    refine ⟨hn, ?_⟩
    split
    · rename_i hy
      have pos : 0 < rootMultiplicity 1 (b j) :=
        (rootMultiplicity_pos hn).mpr (by simp [Polynomial.IsRoot, b, hy])
      have hnot : ¬ (derivative (b j)).IsRoot 1 := by
        simp [Polynomial.IsRoot, b, hy, derivative_X_pow, (hd i).ne']
      have hh : ¬ 1 < rootMultiplicity 1 (b j) :=
        fun h => hnot ((one_lt_rootMultiplicity_iff_isRoot hn).mp h).2
      omega
    · rename_i hy
      exact rootMultiplicity_eq_zero (by simp [Polynomial.IsRoot, b, sub_eq_zero, Ne.symm hy])
  have hl := prods b (fun j => if a j = 1 then 1 else 0) hb Finset.univ
  refine ⟨hl.1, hl.2.trans ?_⟩
  have hr : (A i - 1).rank = (diagonal (fun j => a j - 1)).rank := by
    rw [← rank_mul_eq_left_of_isUnit_det P.val _ hp, ← rank_mul_eq_right_of_isUnit_det P.val (diagonal _) hp]
    congr 1
    rw [sub_mul, one_mul, ha]
    have de : diagonal (fun j => a j - 1) = diagonal a - 1 := by
      exact (diagonal_sub a (fun _ => 1)).symm
    rw [de, mul_sub, mul_one]
  have hdim := LinearMap.finrank_range_add_finrank_ker (A i - 1).mulVecLin
  change (A i - 1).rank + _ = _ at hdim
  rw [hr, rank_diagonal, Fintype.card_subtype, Module.finrank_fintype_fun_eq_card] at hdim
  simp only [Ne, sub_eq_zero] at hdim
  have hc := Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun j => a j = 1)
  simp only [Finset.sum_boole, Nat.cast_id, Finset.card_univ] at *
  omega
