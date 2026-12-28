import Mathlib

theorem Conjectures.Liuxiv.Oai158WeylColumn : (∀ (K : Type) [Field K] (W : Type) [Group W] [Fintype W] (r n : ℕ) (σ : Fin r → W) (ρ : W →* Matrix (Fin n) (Fin n) ℤ) (U : Matrix (Fin r) (Fin n) ℤ) (V : Matrix (Fin n) (Fin r) ℤ) (B : Matrix (Fin n) (Fin n) K) (s : Fin n → K), let R := fun w => (ρ w).map (Int.castRingHom K); let T := ∑ w : W, ρ w; (Fintype.card W : K) ≠ 0 → Submonoid.closure (Set.range σ) = ⊤ → (∀ i, V.col i ≠ 0) → (∀ i (x : Fin n → ℤ), (ρ (σ i)).mulVec x = x - (U.mulVec x i) • V.col i) → B.det ≠ 0 → (∀ i, (R (σ i)).transpose * B * R (σ i) = B) → s ≠ 0 → (U.map (Int.castRingHom K)).mulVec s = 0 → ∃ j : Fin n, U.mulVec (T.col j) = 0 ∧ dotProduct s (B.mulVec (fun i => (T i j : K))) ≠ 0) := by
  classical
  intro K _ W _ _ r n σ ρ U V B s R T hw hgen hv hr hdet hb hs hus
  let f : Matrix (Fin n) (Fin n) ℤ →+* Matrix (Fin n) (Fin n) K :=
    (Int.castRingHom K).mapMatrix
  have ht (w : W) : ρ w * T = T := by
    unfold T
    rw [Finset.mul_sum]
    simp_rw [← map_mul]
    exact Equiv.sum_comp (Equiv.mulLeft w) ρ
  have hau (j : Fin n) : U.mulVec (T.col j) = 0 := by
    funext i
    have h := hr i (T.col j)
    rw [← Matrix.col_mul_eq_mulVec_col, ht] at h
    have hh : U.mulVec (T.col j) i • V.col i = 0 :=
      sub_eq_self.mp h.symm
    exact (smul_eq_zero.mp hh).resolve_right (hv i)
  have hfix (i : Fin r) : (R (σ i)).mulVec s = s := by
    have entry (k j : Fin n) :
        ρ (σ i) k j = (if k = j then 1 else 0) - U i j * V k i := by
      have h := congrFun (hr i (Pi.single j 1)) k
      simpa [Matrix.mulVec_single_one, Pi.single_apply, Matrix.col_apply] using h
    funext k
    have hi := congrFun hus i
    simp only [Matrix.mulVec, dotProduct,Matrix.map_apply,Int.coe_castRingHom,Pi.zero_apply] at hi
    change (∑ j, (ρ (σ i) k j : K) * s j) = s k
    simp_rw [entry, Int.cast_sub, Int.cast_mul, sub_mul, Finset.sum_sub_distrib]
    have hh : (∑ j, (U i j : K) * (V k i : K) * s j) = 0 := by
      calc
        _ = (V k i : K) * ∑ j, (U i j : K) * s j := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ => by ring
        _ = 0 := by rw [hi,mul_zero]
    simp [hh,ite_mul]
  let q := Matrix.vecMul s B
  have hqin (w : W) : Matrix.vecMul q (R w) = q := by
    have hmem : w ∈ Submonoid.closure (Set.range σ) := by rw [hgen]; trivial
    refine Submonoid.closure_induction (motive := fun x _ => Matrix.vecMul q (R x) = q)
      ?_ ?_ ?_ hmem
    · rintro _ ⟨i,rfl⟩
      change Matrix.vecMul (Matrix.vecMul s B) (R (σ i)) = Matrix.vecMul s B
      calc
        _ = Matrix.vecMul (Matrix.vecMul ((R (σ i)).mulVec s) B) (R (σ i)) := by rw [hfix]
        _ = _ := by rw [Matrix.vecMul_mulVec, Matrix.vecMul_vecMul,hb]
    · change Matrix.vecMul q (f (ρ 1)) = q
      rw [map_one,map_one, Matrix.vecMul_one]
    · intro x y _ _ hx hy
      change Matrix.vecMul q (f (ρ (x*y))) = q
      rw [map_mul,map_mul,← Matrix.vecMul_vecMul]
      change Matrix.vecMul (Matrix.vecMul q (R x)) (R y) = q
      rw [hx,hy]
  have hqt : Matrix.vecMul q (f T) = Fintype.card W • q := by
    unfold T
    rw [map_sum,Matrix.vecMul_sum]
    change (∑ w : W, Matrix.vecMul q (R w)) = _
    simp [hqin]
  have hq : q ≠ 0 := by
    intro h
    apply hs
    apply Matrix.vecMul_injective_of_isUnit (B.isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr hdet))
    exact h.trans (Matrix.zero_vecMul B).symm
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hq
  refine ⟨j,hau j,?_⟩
  rw [Matrix.dotProduct_mulVec]
  change Matrix.vecMul q (f T) j ≠ 0
  rw [hqt,Pi.smul_apply,nsmul_eq_mul]
  exact mul_ne_zero hw hj
