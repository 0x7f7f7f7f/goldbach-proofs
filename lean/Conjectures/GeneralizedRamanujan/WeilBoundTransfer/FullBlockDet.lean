import Mathlib
import Conjectures.GeneralizedRamanujan.CompactDeterminantTest

namespace ResearchSupport.Defs.Ramanujan
noncomputable section

abbrev DeligneSL := Matrix.SpecialLinearGroup (Fin 2) ℂ
abbrev SqC (n : ℕ) := Matrix (Fin n) (Fin n) ℂ

variable {W H : Type} [Group W] [Group H] [TopologicalSpace H]
  [IsTopologicalGroup H] [T2Space H] {n r : ℕ}

theorem slDetTrivial (D : DeligneSL →* SqC r) (s : DeligneSL) :
    (D s).det = 1 := by
  let f := (Matrix.detMonoidHom.comp D).toHomUnits
  have h := Group.Abelianization.commutator_le_ker f
  unfold DeligneSL at h
  rw [Matrix.SL2.commutator_eq_top (a := (2 : ℂ))
    (by norm_num) (by norm_num)] at h
  have hs : f s = 1 := h (Subgroup.mem_top s)
  exact congrArg Units.val hs

/-- Only relative compactness of the Weil factor is required. The block
must be invariant for the full product, including the Deligne group. -/
theorem fullBlockDet (φ : W × DeligneSL →* H) (A : H →* SqC n)
    (D : W × DeligneSL →* SqC r)
    (i : Matrix (Fin n) (Fin r) ℂ) (p : Matrix (Fin r) (Fin n) ℂ)
    (hc : IsCompact (closure (Set.range fun w : W => φ (w, 1))))
    (ha : Continuous A) (hi : p * i = 1)
    (hd : ∀ t, A (φ t) * i = i * D t) (w : W) (s : DeligneSL) :
    ‖(D (w, s)).det‖ = 1 := by
  let ρ := φ.comp (MonoidHom.inl W DeligneSL)
  let f := fun h : H => (p * (A h * i)).det
  let δ := (Matrix.detMonoidHom.comp (D.comp (MonoidHom.inl W DeligneSL))).toHomUnits
  have hf : Continuous f := by
    unfold f
    apply Continuous.matrix_det
    fun_prop
  have he (v : W) : f (ρ v) = (δ v : ℂ) := by
    change (p * (A (φ (v, 1)) * i)).det = (D (v, 1)).det
    rw [hd, ← Matrix.mul_assoc, hi, Matrix.one_mul]
  have hp (m : ℤ) : f (ρ (w ^ m)) = f (ρ w) ^ m := by
    rw [he, he, map_zpow]
    simp
  have hn : f (ρ w) ≠ 0 := by rw [he]; exact Units.ne_zero _
  have hu := Conjectures.GeneralizedRamanujan.CompactDeterminantTest H W ρ w f hf hc hp hn
  rw [he] at hu
  have hs : (D (1, s)).det = 1 := slDetTrivial (D.comp (MonoidHom.inr W DeligneSL)) s
  rw [show (w, s) = (w, (1 : DeligneSL)) * ((1 : W), s) by simp, map_mul,
      Matrix.det_mul, hs, mul_one]
  exact hu

end
end ResearchSupport.Defs.Ramanujan
