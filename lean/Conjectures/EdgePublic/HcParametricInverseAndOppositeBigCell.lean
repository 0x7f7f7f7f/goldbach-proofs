import Conjectures.EdgePublic.HcParametricInverseAndOppositeBigCell.Compact
import Conjectures.EdgePublic.HcParametricInverseAndOppositeBigCell.Contract
import Conjectures.EdgePublic.HcParametricInverseAndOppositeBigCell.Budget
import Conjectures.EdgePublic.HcParametricInverseAndOppositeBigCell.Series
import Conjectures.EdgePublic.HcParametricInverseAndOppositeBigCell.Uniform
import Conjectures.EdgePublic.HcParametricInverseAndOppositeBigCell.Big

theorem Conjectures.EdgePublic.HcParametricInverseAndOppositeBigCell : (by
  classical
  exact ((∀ (F : Type) [NontriviallyNormedField F] [IsUltrametricDist F]
      (a h : ℕ) (P Q : Fin h → MvPolynomial (Fin a) F)
      (K : Set (Fin a → F)) (density : (Fin a → F) → F) (ε : ℝ),
      IsCompact K → 0 < ε → ContinuousOn density K →
      (∀ x ∈ K, density x ≠ 0) →
      (∀ i x, x ∈ K → ε ≤ ‖MvPolynomial.eval x (Q i)‖) →
      ∃ C δ : ℝ, 1 ≤ C ∧ 0 < δ ∧
        (∀ i x, x ∈ K → ∀ y ∈ K,
          ‖MvPolynomial.eval x (P i)/MvPolynomial.eval x (Q i)-
            MvPolynomial.eval y (P i)/MvPolynomial.eval y (Q i)‖ ≤ C*‖x-y‖) ∧
        (∀ x ∈ K, C⁻¹ ≤ ‖density x‖ ∧ ‖density x‖ ≤ C) ∧
        (∀ x ∈ K, ∀ y ∈ K, ‖x-y‖ < δ → ‖density x‖=‖density y‖)) ∧
    (∀ (F : Type) [NontriviallyNormedField F] [CompleteSpace F]
      [IsUltrametricDist F] (a C₀ : ℕ) (q : ℝ),
      1 < q →
      ∃ C₁ : ℕ, ∀ (n : ℕ) (f : (Fin a → F) → (Fin a → F))
        (s : FormalMultilinearSeries F (Fin a → F) (Fin a → F))
        (B : (Fin a → F) ≃L[F] (Fin a → F)),
      HasFPowerSeriesOnBall f s 0 1 →
      (∀ k, ‖s k‖ ≤ q^(C₀:ℝ)) →
      fderiv F f 0=B.toContinuousLinearMap →
      q^(-((n+C₀:ℕ):ℝ)) ≤ ‖LinearMap.det B.toLinearMap‖ →
      ∀ m : ℕ, n+C₁ ≤ m →
      let ball := {z : Fin a → F | ‖z‖ ≤ q^(-(m:ℝ))}
      let image := {y : Fin a → F | ∃ z ∈ ball, y=f 0+B z}
      Set.BijOn f ball image ∧
      {y : Fin a → F | ‖y-f 0‖ ≤ q^(-((m+n+C₁:ℕ):ℝ))} ⊆ image ∧
      (∀ z ∈ ball, DifferentiableAt F f z ∧
        ‖LinearMap.det (fderiv F f z).toLinearMap‖=‖LinearMap.det B.toLinearMap‖) ∧
      ∀ z ∈ ball, ∀ w ∈ ball,
        ‖B.symm (f z-f 0)-z-(B.symm (f w-f 0)-w)‖ ≤ q⁻¹*‖z-w‖) ∧
    ∀ (F G : Type) [NontriviallyNormedField F] [IsUltrametricDist F]
      [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
      (a : ℕ) (ρ : G →* (Matrix (Fin a) (Fin a) F)ˣ)
      (ord : Fin a → ℕ) (P N : Subgroup G) (K : Set G),
    let Mat := Matrix (Fin a) (Fin a) F
    let r := fun g : G => (↑(ρ g):Mat)
    let mn := fun M : Mat => ‖fun i j => M i j‖
    Topology.IsClosedEmbedding (fun g : G => (r g,r g⁻¹)) →
    (∀ g, (g ∈ P ↔ (∀ i j, ord i < ord j → r g i j=0)) ∧
      (g ∈ N ↔ (∀ i j, ord j ≤ ord i → r g i j=if i=j then 1 else 0))) →
    IsOpen {g : G | ∃ p ∈ P, ∃ u ∈ N, g=p*u} →
    IsCompact K →
    ∃ C ε : ℝ, 1 ≤ C ∧ 0 < ε ∧
      ∀ z ∈ K, (∀ i j, ord i < ord j → ‖r z i j‖ ≤ ε) →
      ∃ p ∈ P, ∃ u ∈ N, z=p*u ∧
        mn (r u-1) ≤ C*(Finset.univ.sup' (by simp : (Finset.univ : Finset (Option (Fin a × Fin a))).Nonempty)
          (fun ij => match ij with
            | none => (0:ℝ)
            | some (i,j) => if ord i < ord j then ‖r z i j‖ else 0)) ∧
        mn (r p) ≤ C ∧ mn (r p⁻¹) ≤ C ∧ mn (r u) ≤ C ∧ mn (r u⁻¹) ≤ C)) := by
  classical
  refine ⟨OpCell.compact,?_,OpCell.big⟩
  intro F _ _ _ a C₀ q hq
  let D := q^C₀
  have hq0 : 0 < q := by linarith
  have hD : 1 ≤ D := one_le_pow₀ hq.le
  obtain ⟨C,hC,hun⟩ := OpCell.uniform F a D hD
  obtain ⟨j,_,hj⟩ := exists_nat_pow_near
    (show 1 ≤ q * (C * (8*D)) * D by
      apply one_le_mul_of_one_le_of_one_le _ hD
      exact one_le_mul_of_one_le_of_one_le hq.le (one_le_mul_of_one_le_of_one_le hC (by linarith))) hq
  refine ⟨j+1,?_⟩
  intro n f s B hf hs he hdet m hm
  simp only [Real.rpow_neg hq0.le,Real.rpow_natCast] at hs hdet ⊢
  have hb := (OpCell.series F a D hD f s B hf hs he (1/4) (by norm_num) (by norm_num)).1
  obtain ⟨hc,hu⟩ := hun B hb
  have hx := one_le_pow₀ (n:=n) hq.le
  have hy : q^n * q^(j+1) ≤ q^m := by
    rw [← pow_add]
    exact pow_le_pow_right₀ hq.le hm
  obtain ⟨hR,hsmall,hder,hcon,hball⟩ := OpCell.budget hq hD hC hx hj hy
    (show (q^n*D)⁻¹ ≤ ‖LinearMap.det B.toLinearMap‖ by simpa only [D,← pow_add] using hdet)
    hc (norm_nonneg _)
  let R := (q^m)⁻¹
  have hR0 : 0 < R := by unfold R; positivity
  obtain ⟨_,df,lip⟩ := OpCell.series F a D hD f s B hf hs he R hR0 (by linarith)
  let e := fun z => B.symm (f z-f 0) - z
  have hfix : e 0 = 0 := by simp [e]
  have bound (z : Fin a → F) (hz : ‖z‖ ≤ R) (w : Fin a → F) (hw : ‖w‖ ≤ R) : ‖e z-e w‖ ≤ q⁻¹ * ‖z-w‖ := by
    have eq : e z-e w = B.symm (f z-f w-B (z-w)) := by
      simp only [e,map_sub,B.symm_apply_apply]
      abel
    rw [eq]
    exact (B.symm.toContinuousLinearMap.le_opNorm _).trans
      ((mul_le_mul_of_nonneg_left (lip z hz w hw) (norm_nonneg _)).trans
        (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hcon (norm_nonneg _)))
  have hbije := OpCell.onto e hfix (inv_nonneg.mpr hq0.le) (inv_lt_one_of_one_lt₀ hq) hR0.le bound
  have hz (z) : z+e z = B.symm (f z-f 0) := by simp [e]
  refine ⟨⟨?_,?_,?_⟩,?_,?_,bound⟩
  · intro z h
    refine ⟨z+e z,hbije.mapsTo h,?_⟩
    rw [hz,B.apply_symm_apply]
    abel
  · intro z h w hw hzw
    apply hbije.injOn h hw
    simp only [hz,hzw]
  · rintro y ⟨z,hz',rfl⟩
    obtain ⟨w,hw,heq⟩ := hbije.surjOn hz'
    refine ⟨w,hw,?_⟩
    change w+e w=z at heq
    rw [← heq,hz,B.apply_symm_apply]
    abel
  · intro y h
    refine ⟨B.symm (y-f 0),?_,by rw [B.apply_symm_apply]; abel⟩
    apply (B.symm.toContinuousLinearMap.le_opNorm _).trans
    apply le_trans _ hball
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    simpa only [Set.mem_ofPred_eq,pow_add] using h
  · intro z h
    obtain ⟨ha,hb'⟩ := df z h
    exact ⟨ha, OpCell.same (lt_of_le_of_lt
      ((hu _ (hb'.trans hsmall)).trans (mul_le_mul_of_nonneg_left hb' (by linarith))) hder)⟩
