import Conjectures.LanglandsBridges.MinusculeCubicVolumeSaturation.Common

noncomputable section
open scoped Classical
namespace MCV

variable {K : Type} [CommRing K] {a b k : ℕ}

private theorem alt_expand (x : Word 27) :
    alt K x = ∑ σ : Equiv.Perm I,
      if x = (σ : I → I) then (((Equiv.Perm.sign σ : ℤˣ) : ℤ) : K) else 0 := by
  rw [alt, ← Matrix.det_transpose, Matrix.det_apply']
  refine Finset.sum_congr rfl fun σ _ => ?_
  simp only [Matrix.transpose_apply, Matrix.of_apply]
  by_cases h : x = (σ : I → I)
  · subst x
    simp
  · obtain ⟨j, hj⟩ := Function.ne_iff.mp h
    rw [ite_eq_right h, Finset.prod_eq_zero (Finset.mem_univ j) (ite_eq_right hj), mul_zero]

private theorem row_det (A : Mat K) (r : Word 27) :
    (Matrix.of fun i j : I => A (r i) j).det = A.det * alt K r := by
  have h : (Matrix.of fun i j : I => A (r i) j) =
      (Matrix.of fun i j : I => if r i = j then (1 : K) else 0) * A := by
    ext i j
    simp [Matrix.mul_apply, ite_mul]
  rw [h, Matrix.det_mul, mul_comm]
  rfl

theorem act_alt (A : Mat K) (r : Word 27) :
    (∑ x, alt K x * liftMat A r x) = A.det * alt K r := by
  rw [← row_det, ← Matrix.det_transpose, Matrix.det_apply']
  simp only [alt_expand, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ _ => ?_
  simp [ite_mul, liftMat]

private def headWord (p : (Fin a ⊕ (Fin k × I)) ≃ Fin (a+k*27)) (x : Word (a+k*27)) :
    Word a := fun i => x (p (.inl i))

private def blockWord (p : (Fin a ⊕ (Fin k × I)) ≃ Fin (a+k*27)) (x : Word (a+k*27))
    (j : Fin k) : Word 27 := fun i => x (p (.inr (j,i)))

private def splitWord (p : (Fin a ⊕ (Fin k × I)) ≃ Fin (a+k*27)) :
    Word (a+k*27) ≃ Word a × (Fin k → Word 27) :=
  (p.symm.arrowCongr (Equiv.refl I)).trans
    ((Equiv.sumArrowEquivProdArrow _ _ _).trans
      (Equiv.prodCongr (Equiv.refl _) (Equiv.curry _ _ _)))

private theorem split_sum (p : (Fin a ⊕ (Fin k × I)) ≃ Fin (a+k*27))
    (G : Word a → K) (H : Fin k → Word 27 → K) :
    (∑ x, G (headWord p x) * ∏ j, H j (blockWord p x j)) =
      (∑ z, G z) * ∏ j, ∑ t, H j t := by
  calc
    _ = ∑ v : Word a × (Fin k → Word 27), G v.1 * ∏ j, H j (v.2 j) :=
      Fintype.sum_equiv (splitWord p) _ _ fun _ => rfl
    _ = _ := by
      rw [Fintype.sum_prod_type, Fintype.prod_sum, Finset.sum_mul]
      simp only [Finset.mul_sum]

private theorem split_lift (A : Mat K) (p : (Fin a ⊕ (Fin k × I)) ≃ Fin (a+k*27))
    (r x : Word (a+k*27)) :
    liftMat A r x = liftMat A (headWord p r) (headWord p x) *
      ∏ j, liftMat A (blockWord p r j) (blockWord p x j) := by
  unfold liftMat
  rw [← p.prod_comp, Fintype.prod_sum_type, Fintype.prod_prod_type]
  rfl

private def padFactor (p : (Fin a ⊕ (Fin k × I)) ≃ Fin (a+k*27)) (c : K)
    (x : Word (a+k*27)) : K := ∏ j, c * alt K (blockWord p x j)

private theorem pad_sum (A : Mat K) (p : (Fin a ⊕ (Fin k × I)) ≃ Fin (a+k*27))
    (c : K) (r : Word (a+k*27)) (G : Word a → K) :
    (∑ x, G (headWord p x) * padFactor p c x * liftMat A r x) =
      (∑ z, G z * liftMat A (headWord p r) z) * padFactor p (c*A.det) r := by
  let H (j : Fin k) (t : Word 27) := c * alt K t * liftMat A (blockWord p r j) t
  have hH (j : Fin k) : (∑ t, H j t) = c * A.det * alt K (blockWord p r j) := by
    simp only [H, mul_assoc, ← Finset.mul_sum, act_alt]
  let G' (z : Word a) := G z * liftMat A (headWord p r) z
  calc
    _ = ∑ x, G' (headWord p x) * ∏ j, H j (blockWord p x j) := by
      refine Finset.sum_congr rfl fun x _ => ?_
      dsimp only [G', H, padFactor]
      rw [split_lift A p]
      simp only [Finset.prod_mul_distrib]
      ac_rfl
    _ = _ := by
      rw [split_sum]
      simp only [hH, padFactor, G']

theorem act_padded (A B : Mat K) (F : Ten K a b) (k l : ℕ)
    (p : (Fin a ⊕ (Fin k × I)) ≃ Fin (a+k*27))
    (q : (Fin b ⊕ (Fin l × I)) ≃ Fin (b+l*27)) (c d : K) :
    act A B (padded F k l p q c d) =
      padded (act A B F) k l p q (c*A.det) (d*B.det) := by
  funext r s
  let G (z : Word a) := ∑ t, F z t * liftMat B (headWord q s) t
  have hG : (∑ z, G z * liftMat A (headWord p r) z) = act A B F (headWord p r) (headWord q s) := by
    simp only [G, act, Finset.sum_mul]
    refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun t _ => ?_
    ac_rfl
  change (∑ x, ∑ y, F (headWord p x) (headWord q y) * padFactor p c x *
    padFactor q d y * liftMat A r x * liftMat B s y) =
    act A B F (headWord p r) (headWord q s) * padFactor p (c*A.det) r * padFactor q (d*B.det) s
  rw [← hG, ← pad_sum A p c r G, Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ => ?_
  calc
    _ = (∑ y, F (headWord p x) (headWord q y) * padFactor q d y * liftMat B s y) *
        padFactor p c x * liftMat A r x := by
      rw [Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun y _ => ?_
      ac_rfl
    _ = _ := by
      rw [pad_sum B q d s (F (headWord p x))]
      dsimp only [G]
      ac_rfl

end MCV
