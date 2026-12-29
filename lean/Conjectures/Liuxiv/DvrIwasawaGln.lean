import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.LinearAlgebra.Matrix.Transvection
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

theorem Conjectures.Liuxiv.DvrIwasawaGln : (∀ (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] (n : ℕ)
  (g : Matrix.GeneralLinearGroup (Fin n) (FractionRing O)),
  ∃ b : Matrix.GeneralLinearGroup (Fin n) (FractionRing O),
    ∃ k : Matrix.GeneralLinearGroup (Fin n) O,
      (∀ i j, j < i → b.val i j = 0) ∧
      g = b * Matrix.GeneralLinearGroup.map (algebraMap O (FractionRing O)) k) := by
  intro O _ _ _ n g
  let φ := algebraMap O (FractionRing O)
  have coeff (x y : FractionRing O) : ∃ a b : O, y + φ b * (x + φ a * y) = 0 := by
    by_cases hx : x = 0
    · exact ⟨1, -1, by simp [hx]⟩
    by_cases hy : y = 0
    · exact ⟨0, 0, by simp [hy]⟩
    obtain ⟨c, hc⟩ | ⟨c, hc⟩ := ValuationRing.isInteger_or_isInteger O (y / x)
    · change φ c = y / x at hc
      exact ⟨0, -c, by simp [hc, hx]⟩
    · change φ c = (y / x)⁻¹ at hc
      rw [inv_div, eq_div_iff hy] at hc
      refine ⟨1-c, -1, ?_⟩
      rw [map_neg, map_one, map_sub, map_one, sub_mul, one_mul, hc, add_sub_cancel, neg_one_mul]
      simp
  let ψ := Matrix.GeneralLinearGroup.map (n := Fin n) φ
  let M := fun k : Matrix.GeneralLinearGroup (Fin n) O => (g * ψ k).val
  let T := fun (i j : Fin n) (h : i ≠ j) (a : O) =>
    let t : Matrix.TransvectionStruct (Fin n) O := ⟨i,j,h,a⟩
    (⟨t.toMatrix, t.inv.toMatrix, t.mul_inv, t.inv_mul⟩ : Matrix.GeneralLinearGroup (Fin n) O)
  have step (k : Matrix.GeneralLinearGroup (Fin n) O) (i j : Fin n) (h : i ≠ j) (a : O) :
      M (k * T i j h a) = M k * Matrix.transvection i j (φ a) := by
    unfold M
    rw [map_mul, ← mul_assoc, Units.val_mul]
    change _ * φ.mapMatrix (Matrix.transvection i j a) = _
    rw [Matrix.transvection, map_add, map_one, RingHom.mapMatrix_apply, Matrix.map_single]
    rfl
  have aux (p : ℕ) (hp : p ≤ n) : ∃ k : Matrix.GeneralLinearGroup (Fin n) O,
      ∀ i j : Fin n, p ≤ i.val → j < i → M k i j = 0 := by
    induction hp using Nat.decreasingInduction with
    | self => exact ⟨1, fun i _ hi => False.elim ((Nat.not_le_of_lt i.isLt) hi)⟩
    | of_succ p hp ih =>
      let i : Fin n := ⟨p, hp⟩
      have row (q : ℕ) (hq : q ≤ p) : ∃ k : Matrix.GeneralLinearGroup (Fin n) O,
          (∀ u v : Fin n, i < u → v < u → M k u v = 0) ∧
          (∀ v : Fin n, v.val < q → M k i v = 0) := by
        induction q with
        | zero =>
          obtain ⟨k,hk⟩ := ih
          exact ⟨k, hk, fun v hv => False.elim (Nat.not_lt_zero _ hv)⟩
        | succ q rec =>
          obtain ⟨k, hk, hr⟩ := rec (Nat.le_of_succ_le hq)
          let j : Fin n := ⟨q, lt_trans hq hp⟩
          have hji : j < i := hq
          obtain ⟨a,b,hab⟩ := coeff (M k i i) (M k i j)
          refine ⟨k * T j i hji.ne a * T i j hji.ne' b, ?_, ?_⟩
          · intro u v hi hv
            rw [step, step]
            have hj := hji.trans hi
            by_cases h : v = j
            · subst v
              rw [Matrix.mul_transvection_apply_same, Matrix.mul_transvection_apply_same,
                Matrix.mul_transvection_apply_of_ne _ _ _ _ hji.ne, hk u j hi hj, hk u i hi hi]
              simp
            rw [Matrix.mul_transvection_apply_of_ne _ _ _ _ h]
            by_cases h' : v = i
            · subst v
              rw [Matrix.mul_transvection_apply_same, hk u i hi hi, hk u j hi hj]
              simp
            rw [Matrix.mul_transvection_apply_of_ne _ _ _ _ h', hk u v hi hv]
          · intro v hv
            rw [step, step]
            rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hv) with hv'|hv'
            · have hvj : v < j := hv'
              rw [Matrix.mul_transvection_apply_of_ne _ _ _ _ hvj.ne,
                Matrix.mul_transvection_apply_of_ne _ _ _ _ (hvj.trans hji).ne, hr v hv']
            · have he : v = j := Fin.ext hv'
              subst v
              rw [Matrix.mul_transvection_apply_same, Matrix.mul_transvection_apply_same,
                Matrix.mul_transvection_apply_of_ne _ _ _ _ hji.ne]
              exact hab
      obtain ⟨k, hk, hr⟩ := row p le_rfl
      refine ⟨k, ?_⟩
      intro u v hu hv
      rcases (show i ≤ u from hu).eq_or_lt with h|h
      · subst u
        exact hr v hv
      exact hk u v h hv
  obtain ⟨k, hk⟩ := aux 0 (Nat.zero_le n)
  refine ⟨g * ψ k, k⁻¹, fun i j => hk i j (Nat.zero_le _), ?_⟩
  change g = g * ψ k * ψ k⁻¹
  rw [map_inv, mul_inv_cancel_right]
