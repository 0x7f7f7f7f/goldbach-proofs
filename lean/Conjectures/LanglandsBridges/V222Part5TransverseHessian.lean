import Mathlib

theorem Conjectures.LanglandsBridges.V222Part5TransverseHessian : (by
  classical
  exact
    ∀ (n : ℕ) (P Q : Matrix (Fin n) (Fin n) ℂ),
      P.transpose * Q = Q.transpose * P →
      (∀ x, P.mulVec x = 0 → Q.mulVec x = 0 → x = 0) →
      ∃ H : Matrix (Fin n) (Fin n) ℂ, H.transpose = H ∧ (Q - H*P).det ≠ 0 ∧
        ∀ v : Fin n → ℂ, ∃! x : Fin n → ℂ, Q.mulVec x - H.mulVec (P.mulVec x) = v) := by
  classical
  intro n P Q hPQ hker
  -- Symmetry identity from Pᵀ * Q = Qᵀ * P
  have hsym : ∀ x y : Fin n → ℂ,
      dotProduct (P.mulVec x) (Q.mulVec y) = dotProduct (Q.mulVec x) (P.mulVec y) := by
    intro x y
    calc dotProduct (P.mulVec x) (Q.mulVec y)
        = dotProduct (Matrix.vecMul x P.transpose) (Q.mulVec y) := by
            rw [Matrix.vecMul_transpose]
      _ = dotProduct x (P.transpose.mulVec (Q.mulVec y)) :=
            (Matrix.dotProduct_mulVec x P.transpose (Q.mulVec y)).symm
      _ = dotProduct x ((P.transpose * Q).mulVec y) := by
            rw [Matrix.mulVec_mulVec]
      _ = dotProduct x ((Q.transpose * P).mulVec y) := by
            rw [hPQ]
      _ = dotProduct x (Q.transpose.mulVec (P.mulVec y)) := by
            rw [Matrix.mulVec_mulVec]
      _ = dotProduct (Matrix.vecMul x Q.transpose) (P.mulVec y) :=
            Matrix.dotProduct_mulVec x Q.transpose (P.mulVec y)
      _ = dotProduct (Q.mulVec x) (P.mulVec y) := by
            rw [Matrix.vecMul_transpose]
  let p : (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ) := P.mulVecLin
  let W : Submodule ℂ (Fin n → ℂ) := LinearMap.range p
  obtain ⟨U, hU⟩ := Submodule.exists_isCompl W
  let π : (Fin n → ℂ) →ₗ[ℂ] W := Submodule.projectionOnto W U hU
  have hπ : ∀ w : W, π w.1 = w := Submodule.projectionOnto_apply_left hU
  obtain ⟨s, hs⟩ := LinearMap.exists_rightInverse_of_surjective p.rangeRestrict
    (LinearMap.range_rangeRestrict p)
  have hps : ∀ w : W, P.mulVec (s w) = w.1 := by
    intro w
    have := congrArg (fun f : W →ₗ[ℂ] W => (f w).1) hs
    exact this
  -- Induced symmetric bilinear form on W
  let B₀ : W → W → ℂ := fun u v => dotProduct u.1 (Q.mulVec (s v))
  have hB₀_sym : ∀ u v : W, B₀ u v = B₀ v u := by
    intro u v
    change dotProduct u.1 (Q.mulVec (s v)) = dotProduct v.1 (Q.mulVec (s u))
    rw [← hps u, hsym (s u) (s v), dotProduct_comm, hps v]
  have hB₀_eq : ∀ y x : Fin n → ℂ,
      B₀ ⟨P.mulVec y, ⟨y, rfl⟩⟩ ⟨P.mulVec x, ⟨x, rfl⟩⟩ =
        dotProduct (P.mulVec y) (Q.mulVec x) := by
    intro y x
    change dotProduct (P.mulVec y) (Q.mulVec (s ⟨P.mulVec x, ⟨x, rfl⟩⟩)) =
      dotProduct (P.mulVec y) (Q.mulVec x)
    rw [hsym y (s ⟨P.mulVec x, ⟨x, rfl⟩⟩), hps, hsym y x]
  -- Nondegenerate symmetric bilinear form on W via a finite basis
  let b := Module.finBasis ℂ W
  let β : W → W → ℂ := fun u v => ∑ i, b.repr u i * b.repr v i
  have hβ_sym : ∀ u v : W, β u v = β v u := by
    intro u v
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  have hβ_nondeg : ∀ v : W, (∀ u : W, β u v = 0) → v = 0 := by
    intro v hv
    apply b.repr.injective
    ext i
    have hi : ∑ j, b.repr (b i) j * b.repr v j = 0 := hv (b i)
    have hsum : ∑ j, b.repr (b i) j * b.repr v j = b.repr v i := by
      rw [Finset.sum_eq_single i]
      · simp [b.repr_self]
      · intro j _ hj
        rw [b.repr_self, Finsupp.single_eq_of_ne hj, zero_mul]
      · intro h; exact absurd (Finset.mem_univ i) h
    rw [map_zero, Finsupp.zero_apply]
    exact hsum.symm.trans hi
  -- Combined symmetric bilinear form on V
  let B : (Fin n → ℂ) → (Fin n → ℂ) → ℂ := fun u v => B₀ (π u) (π v) + β (π u) (π v)
  have hB_sym : ∀ u v, B u v = B v u := by
    intro u v
    change B₀ (π u) (π v) + β (π u) (π v) = B₀ (π v) (π u) + β (π v) (π u)
    rw [hB₀_sym, hβ_sym]
  have hB_add_left : ∀ u₁ u₂ v, B (u₁ + u₂) v = B u₁ v + B u₂ v := by
    intro u₁ u₂ v
    have h1 : B₀ (π (u₁ + u₂)) (π v) = B₀ (π u₁) (π v) + B₀ (π u₂) (π v) := by
      change dotProduct (π (u₁ + u₂)).1 (Q.mulVec (s (π v))) =
        dotProduct (π u₁).1 (Q.mulVec (s (π v))) + dotProduct (π u₂).1 (Q.mulVec (s (π v)))
      rw [map_add, Submodule.coe_add, add_dotProduct]
    have h2 : β (π (u₁ + u₂)) (π v) = β (π u₁) (π v) + β (π u₂) (π v) := by
      change ∑ i, b.repr (π (u₁ + u₂)) i * b.repr (π v) i =
        ∑ i, b.repr (π u₁) i * b.repr (π v) i + ∑ i, b.repr (π u₂) i * b.repr (π v) i
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_add, map_add, Finsupp.add_apply, add_mul]
    change B₀ (π (u₁ + u₂)) (π v) + β (π (u₁ + u₂)) (π v) =
      (B₀ (π u₁) (π v) + β (π u₁) (π v)) + (B₀ (π u₂) (π v) + β (π u₂) (π v))
    rw [h1, h2]; ring
  have hB_smul_left : ∀ (c : ℂ) u v, B (c • u) v = c * B u v := by
    intro c u v
    have h1 : B₀ (π (c • u)) (π v) = c * B₀ (π u) (π v) := by
      change dotProduct (π (c • u)).1 (Q.mulVec (s (π v))) =
        c * dotProduct (π u).1 (Q.mulVec (s (π v)))
      rw [map_smul, Submodule.coe_smul, smul_dotProduct, smul_eq_mul]
    have h2 : β (π (c • u)) (π v) = c * β (π u) (π v) := by
      change ∑ i, b.repr (π (c • u)) i * b.repr (π v) i =
        c * ∑ i, b.repr (π u) i * b.repr (π v) i
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul, map_smul, Finsupp.smul_apply, smul_eq_mul, mul_assoc]
    change B₀ (π (c • u)) (π v) + β (π (c • u)) (π v) =
      c * (B₀ (π u) (π v) + β (π u) (π v))
    rw [h1, h2]; ring
  have hB_add_right : ∀ u v₁ v₂, B u (v₁ + v₂) = B u v₁ + B u v₂ := by
    intro u v₁ v₂
    rw [hB_sym, hB_add_left, hB_sym _ u, hB_sym _ u]
  have hB_smul_right : ∀ (c : ℂ) u v, B u (c • v) = c * B u v := by
    intro c u v
    rw [hB_sym, hB_smul_left, hB_sym _ u]
  -- Represent B by a symmetric matrix H
  let H : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun i j => B (Pi.single i 1) (Pi.single j 1)
  have hH_sym : H.transpose = H := by
    ext i j
    exact hB_sym (Pi.single j 1) (Pi.single i 1)
  have hH_dot : ∀ u v : Fin n → ℂ, dotProduct u (H.mulVec v) = B u v := by
    have hsum_add : ∀ (t : Finset (Fin n)) (f : Fin n → Fin n → ℂ) (v : Fin n → ℂ),
        B (∑ i ∈ t, f i) v = ∑ i ∈ t, B (f i) v := by
      intro t f v
      induction t using Finset.induction_on with
      | empty =>
          have h0 : B 0 v = 0 := by
            simpa using hB_smul_left 0 0 v
          simpa using h0
      | @insert a t ha ih =>
          rw [Finset.sum_insert ha, hB_add_left, ih, Finset.sum_insert ha]
    have hsum_add_r : ∀ (t : Finset (Fin n)) (u : Fin n → ℂ) (f : Fin n → Fin n → ℂ),
        B u (∑ i ∈ t, f i) = ∑ i ∈ t, B u (f i) := by
      intro t u f
      rw [hB_sym, hsum_add]
      exact Finset.sum_congr rfl fun i _ => hB_sym _ _
    intro u v
    have hu : u = ∑ i : Fin n, u i • Pi.single i (1 : ℂ) := by
      ext k; simp [Pi.single_apply]
    have hv : v = ∑ j : Fin n, v j • Pi.single j (1 : ℂ) := by
      ext k; simp [Pi.single_apply]
    calc dotProduct u (H.mulVec v)
        = ∑ i, u i * ∑ j, H i j * v j := by rfl
      _ = ∑ i, ∑ j, u i * (v j * B (Pi.single i 1) (Pi.single j 1)) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => ?_
            change u i * (B (Pi.single i 1) (Pi.single j 1) * v j) =
              u i * (v j * B (Pi.single i 1) (Pi.single j 1))
            ring
      _ = ∑ i, u i * B (Pi.single i 1) (∑ j, v j • Pi.single j 1) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [hsum_add_r, Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [hB_smul_right]
      _ = B (∑ i, u i • Pi.single i 1) (∑ j, v j • Pi.single j 1) := by
            rw [hsum_add]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [hB_smul_left]
      _ = B u v := by rw [← hu, ← hv]
  -- Injectivity of Q - H * P
  have hinj : Function.Injective (Q - H * P).mulVecLin := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    have hqx : Q.mulVec x = H.mulVec (P.mulVec x) := by
      have : Q.mulVec x - H.mulVec (P.mulVec x) = 0 := by
        simpa [Matrix.mulVecLin_apply, Matrix.sub_mulVec, Matrix.mulVec_mulVec] using hx
      exact sub_eq_zero.mp this
    have hβ_zero : ∀ w : W, β w ⟨P.mulVec x, ⟨x, rfl⟩⟩ = 0 := by
      intro w
      obtain ⟨y, hy⟩ := w.2
      have h1 : dotProduct (P.mulVec y) (Q.mulVec x) = B (P.mulVec y) (P.mulVec x) := by
        rw [hqx, hH_dot]
      have hπy : π (P.mulVec y) = ⟨P.mulVec y, ⟨y, rfl⟩⟩ := hπ ⟨P.mulVec y, ⟨y, rfl⟩⟩
      have hπx : π (P.mulVec x) = ⟨P.mulVec x, ⟨x, rfl⟩⟩ := hπ ⟨P.mulVec x, ⟨x, rfl⟩⟩
      have h2 : B (P.mulVec y) (P.mulVec x) =
          dotProduct (P.mulVec y) (Q.mulVec x) +
            β ⟨P.mulVec y, ⟨y, rfl⟩⟩ ⟨P.mulVec x, ⟨x, rfl⟩⟩ := by
        change B₀ (π (P.mulVec y)) (π (P.mulVec x)) + β (π (P.mulVec y)) (π (P.mulVec x)) = _
        rw [hπy, hπx, hB₀_eq]
      have hw : w = ⟨P.mulVec y, ⟨y, rfl⟩⟩ := Subtype.ext hy.symm
      rw [hw]
      exact (add_eq_left.mp (h1.trans h2).symm)
    have hpx : P.mulVec x = 0 := by
      have := hβ_nondeg ⟨P.mulVec x, ⟨x, rfl⟩⟩ hβ_zero
      exact congrArg Subtype.val this
    have hqx0 : Q.mulVec x = 0 := by
      rw [hqx, hpx, Matrix.mulVec_zero]
    exact hker x hpx hqx0
  have hdet : (Q - H * P).det ≠ 0 := by
    intro h0
    obtain ⟨x, hx0, hxeq⟩ := (Matrix.exists_mulVec_eq_zero_iff).mpr h0
    exact hx0 (hinj (by change (Q - H * P).mulVec x = (Q - H * P).mulVec 0; rw [hxeq, Matrix.mulVec_zero]))
  have hsurj : Function.Surjective (Q - H * P).mulVecLin :=
    LinearMap.injective_iff_surjective.mp hinj
  refine ⟨H, hH_sym, hdet, fun v => ?_⟩
  obtain ⟨x, hx⟩ := hsurj v
  refine ⟨x, ?_, fun y hy => ?_⟩
  · simpa [Matrix.mulVecLin_apply, Matrix.sub_mulVec, Matrix.mulVec_mulVec] using hx
  · apply hinj
    have hy' : (Q - H * P).mulVecLin y = v := by
      simpa [Matrix.mulVecLin_apply, Matrix.sub_mulVec, Matrix.mulVec_mulVec] using hy
    exact hy'.trans hx.symm
