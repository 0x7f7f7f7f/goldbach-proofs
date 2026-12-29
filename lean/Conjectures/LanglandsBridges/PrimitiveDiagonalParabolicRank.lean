import Mathlib

set_option maxHeartbeats 400000 in
theorem Conjectures.LanglandsBridges.PrimitiveDiagonalParabolicRank : (by
  classical
  exact
    ∀ (k : Type) [Field k] [CharZero k] (g d c o u v : ℕ)
      (S : Subalgebra k (Matrix (Fin d) (Fin d) k))
      (p f : S)
      (C : S →ₐ[k] Matrix (Fin c) (Fin c) k)
      (O : S →ₐ[k] Matrix (Fin o) (Fin o) k)
      (B : Matrix (Fin o) (Fin c) k)
      (D : Matrix (Fin u) (Fin o) k)
      (E : Matrix (Fin c) (Fin v) k)
      (K : Matrix (Fin u) (Fin v) k),
      let P := (p : Matrix (Fin d) (Fin d) k)
      let F := (f : Matrix (Fin d) (Fin d) k)
      let decomp := fun r : ℕ =>
        ∃ (x : Fin r → Fin u → k) (y : Fin r → Fin v → k),
          ∀ i j, K i j = ∑ a, x a i * y a j
      let par := (B * C p).rank
      1 < g → p * p = p → f ≠ 0 → f * p = f → p * f = 0 →
      (∀ s : S, O s * B = B * C s) →
      (∀ e : S, e * e = e → p * e = e → e * p = e →
        ∃ h₀ h₂ cond : ℕ,
          (B * C e).rank =
            (2 * g - 2) * (e : Matrix (Fin d) (Fin d) k).rank + h₀ + h₂ + cond) →
      D * O (1 - p) = D → C p * E = E →
      (∃ (U : Matrix (Fin o) (Fin u) k) (V : Matrix (Fin v) (Fin c) k),
        U * D = O (1 - p) ∧ E * V = C p ∧ D * U = 1 ∧ V * E = 1) →
      (∀ i j, K i j =
        ∑ a, ∑ b, ∑ t, D i a * O f a b * B b t * E t j) →
      (∃ r : ℕ, decomp r) ∧
      ((∀ s : S, ∃ t : S, s * t * s = s) →
        ∀ r : ℕ, decomp r → 2 * g - 2 ≤ r) ∧
      (P.rank = 133 →
        ∀ J : Matrix (Fin d) (Fin d) k, IsUnit J.det →
          Matrix.transpose P * J = J * P →
          Matrix.transpose F * J * F = J * P →
          (∀ s : S, J⁻¹ * Matrix.transpose (s : Matrix (Fin d) (Fin d) k) * J ∈ S) →
          decomp par ∧ (∀ r : ℕ, decomp r → par ≤ r) ∧
            266 * (g - 1) ≤ par)) := by
  classical
  intro k _ _ g d c o u v S p f C O B D E K P F decomp par hg hpp hf hfp hpf hB hEuler _ _ hsplit hK
  have dc {a b : ℕ} (M : Matrix (Fin a) (Fin b) k) :
      ∃ (x : Fin M.rank → Fin a → k) (y : Fin M.rank → Fin b → k),
        ∀ i j, M i j = ∑ t, x t i * y t j := by
    rw [M.rank_eq_finrank_span_cols]
    let W := Submodule.span k (Set.range M.col)
    let e := Module.finBasis k W
    let w (j : Fin b) : W := ⟨M.col j, Submodule.subset_span (Set.mem_range_self j)⟩
    refine ⟨fun t => (e t).val, fun t j => e.repr (w j) t, ?_⟩
    intro i j
    have eq := congrArg W.subtype (e.sum_repr (w j))
    simp only [map_sum, map_smul] at eq
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm, Submodule.subtype_apply,
      w, Matrix.col_apply] using (congrFun eq i).symm
  have low (r : ℕ) (h : decomp r) : K.rank ≤ r := by
    obtain ⟨x, y, he⟩ := h
    let M := Matrix.of (fun i a => x a i)
    let N := Matrix.of (fun a j => y a j)
    have hh : K = M * N := Matrix.ext fun i j => he i j
    exact hh ▸ (Matrix.rank_mul_le_left M N).trans M.rank_le_width
  have hK' : K = D * (O f * B) * E := by
    rw [Matrix.mul_assoc, Matrix.mul_assoc]
    ext i j
    rw [hK]
    simp only [Matrix.mul_apply, Finset.mul_sum, mul_assoc]
  obtain ⟨U,V,hUD,hEV,_,_⟩ := hsplit
  have back : U * K * V = O f * B := by
    rw [hK', ← Matrix.mul_assoc, ← Matrix.mul_assoc, hUD, ← Matrix.mul_assoc,
      ← map_mul, sub_mul, one_mul, hpf, sub_zero, Matrix.mul_assoc, hEV,
      Matrix.mul_assoc, ← hB, ← Matrix.mul_assoc, ← map_mul, hfp]
  have bot (a : S) : (B * C (a * f)).rank ≤ K.rank := by
    rw [← hB, map_mul, Matrix.mul_assoc, ← back]
    exact (Matrix.rank_mul_le_right _ _).trans
      ((Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _))
  refine ⟨⟨K.rank, dc K⟩, ?_, ?_⟩
  · intro hreg r hdec
    obtain ⟨t, ht⟩ := hreg f
    let e := p * t * f
    have hfe : f * e = f := by
      unfold e
      rw [← mul_assoc, ← mul_assoc, hfp, ht]
    have he : e * e = e := by
      change p * t * f * e = p * t * f
      rw [mul_assoc, hfe]
    have hp : p * e = e := by unfold e; rw [← mul_assoc, ← mul_assoc, hpp]
    have hq : e * p = e := by unfold e; rw [mul_assoc, hfp]
    have hne : (e : Matrix (Fin d) (Fin d) k).rank ≠ 0 := by
      intro hz
      apply hf
      have he0 : e = 0 := by
        apply Subtype.ext
        have h := dc (e : Matrix (Fin d) (Fin d) k)
        rw [hz] at h
        obtain ⟨x,y,h⟩ := h
        ext a b
        simpa using h a b
      rw [he0, mul_zero] at hfe
      exact hfe.symm
    obtain ⟨i,j,l,eq⟩ := hEuler e he hp hq
    have hr := (bot (p*t)).trans (low r hdec)
    change (B * C e).rank ≤ r at hr
    rw [eq] at hr
    have hh := Nat.mul_le_mul_left (2*g-2) (Nat.one_le_iff_ne_zero.mpr hne)
    rw [mul_one] at hh
    omega
  · intro hP J hJ _ hF hstar
    let a : S := ⟨J⁻¹ * Matrix.transpose F * J, hstar f⟩
    have haf : a * f = p := by
      apply Subtype.ext
      change J⁻¹ * Matrix.transpose F * J * F = P
      rw [Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc (Matrix.transpose F),
        hF, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hJ, Matrix.one_mul]
    have sub := bot a
    rw [haf] at sub
    have sup : K.rank ≤ par := by
      have eq : O f * B = O f * (B * C p) := by
        rw [← hB, ← Matrix.mul_assoc, ← map_mul, hfp]
      rw [hK', eq]
      exact (Matrix.rank_mul_le_left _ _).trans ((Matrix.rank_mul_le_right _ _).trans
        (Matrix.rank_mul_le_right _ _))
    have ee : par = K.rank := le_antisymm sub sup
    refine ⟨ee.symm ▸ (show decomp K.rank from dc K), fun r h => sub.trans (low r h), ?_⟩
    obtain ⟨i,j,l,eq⟩ := hEuler p hpp hpp hpp
    change (B * C p).rank = (2*g-2)*P.rank + i + j + l at eq
    rw [hP] at eq
    unfold par
    omega
