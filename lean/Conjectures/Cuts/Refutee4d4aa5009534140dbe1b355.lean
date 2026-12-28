import Mathlib

theorem Conjectures.Cuts.Refutee4d4aa5009534140dbe1b355 : ¬ (by
  classical
  exact ((∀ (G : Type) [Group G] (t k x m : G) (a : G ≃* G) (X I U : Subgroup G)
      (r : ℕ) (v : Fin r → G → ℝ) (l : Fin r → ℕ) (C L R : ℝ)
      (p F : G → G) (f : G → ℂ),
      let w := fun h => t*a.symm h*t⁻¹
      let z := a (t⁻¹*(k⁻¹*x*k)*t)
      2*R ≤ L → C ≤ R → (∀ i, 0 < l i) →
      (∀ h ∈ X, ∀ i, (l i:ℝ)*(L-R) ≤ v i (w h)) →
      (∀ h ∈ X, (∀ i, C ≤ v i (w h)) → w h ∈ I) →
      (∀ h ∈ X, h⁻¹*z*h = p h * F h ∧ a.symm (p h)*m⁻¹ ∈ U) →
      (∀ u ∈ U, ∀ y, f (u*y)=f y) →
      (w '' (X:Set G) ⊆ I) ∧ ∀ h ∈ X,
        t⁻¹*((k*w h)⁻¹*x*(k*w h))*t = a.symm (h⁻¹*z*h) ∧
        f (t⁻¹*((k*w h)⁻¹*x*(k*w h))*t)=f (m*a.symm (F h))) ∧
    (∀ (F : Type) [NontriviallyNormedField F] [IsUltrametricDist F] [CompleteSpace F]
      (r s : ℕ) (C δ : ℝ) (h : ℕ → (Fin r → F) → (Fin s → F))
      (b : ℕ → F) (X : Set (Fin r → F)),
      0 ≤ C → 0 ≤ δ → (∀ n, ‖b n‖ ≤ δ) →
      (∀ n, ∀ x ∈ X, ‖h n x‖ ≤ C ∧ ∀ y ∈ X, ‖h n x-h n y‖ ≤ C*‖x-y‖) →
      (∀ x ∈ X, Summable (fun n => b n • h n x)) →
      let E := fun x => ∑' n, b n • h n x
      ∀ x ∈ X, ‖E x‖ ≤ C*δ ∧ ∀ y ∈ X, ‖E x-E y‖ ≤ C*δ*‖x-y‖) ∧
    (∀ (F : Type) [NontriviallyNormedField F] [CompleteSpace F]
      (r d : ℕ) (w : Fin r → F) (a : Fin d → F) (ι : (Fin d → F) →ₗ[F] (Fin r → F))
      (g : (Fin d → F) → (Fin r → F)),
      let X := Fin d → F
      let Y := Fin r → F
      let A := fun x : X => fun i => a i * x i
      let W := fun y : Y => fun j => w j * y j
      Function.Injective ι → (∀ x, ι (A x)=W (ι x)) →
      HasStrictFDerivAt g ι.toContinuousLinearMap 0 → g 0=0 →
      ∃ p : Y →ₗ[F] X, (∀ x, p (ι x)=x) ∧ (∀ y, p (W y)=A (p y)) ∧
        HasStrictFDerivAt (fun x => p (g x)) (ContinuousLinearMap.id F X) 0 ∧
        ∃ U V : Set X, IsOpen U ∧ IsOpen V ∧ 0 ∈ U ∧ 0 ∈ V ∧
          Set.BijOn (fun x => p (g x)) U V) ∧
    (∀ (F : Type) [NontriviallyNormedField F] (r : ℕ) (M : ℝ),
      1 ≤ M → ∃ C : ℝ, 1 ≤ C ∧ ∀ (A : (Fin r → F) ≃L[F] (Fin r → F)),
        ‖A.toContinuousLinearMap‖ ≤ M →
        ‖A.symm.toContinuousLinearMap‖ ≤ C / ‖LinearMap.det A.toLinearMap‖) ∧
    (∀ (F : Type) [NontriviallyNormedField F] (r j : ℕ) (π c : F)
      (d k : Fin r → ℕ),
      0<‖π‖ → ‖π‖<1 → 0<j → (∀ i, 0<d i) → c ≠ 0 →
      π^(∑ i, d i*k i)*c=π^j*c →
      (∑ i, d i*k i)=j ∧
      ((∃ i, j ≤ d i ∧ 0 < k i) → ∃ i, d i=j ∧ k i=1 ∧ ∀ l, l≠i → k l=0)) ∧
    (∀ (r : ℕ) (b : Fin r → ℝ) (n C : ℝ),
      0 ≤ C → (∑ i, b i) ≤ n/2+C → (∀ i, -C ≤ b i) →
        (∑ i, max 0 (b i)) ≤ n/2+(r+1)*C) ∧
    (∀ (F : Type) [NontriviallyNormedField F] [IsUltrametricDist F]
      (r d : ℕ) (q M : ℝ), 1 < q → 1 ≤ M →
      let V := Fin d → F
      let E := Fin r → V
      ∃ C : ℝ, 1≤C ∧ ∀ (A : Fin r → V ≃L[F] V)
        (B : Fin r → E → V) (b : Fin r → ℝ),
        let T := fun x : E => fun j => A j (x j)+B j x
        (∀ j, 0 ≤ b j ∧ ‖(A j).symm.toContinuousLinearMap‖ ≤ M*q^(b j) ∧ B j 0=0) →
        (∀ j x y, (∀ i, i < j → x i=y i) → B j x=B j y) →
        (∀ j x y, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 → ‖B j x-B j y‖ ≤ M*‖x-y‖) →
        ∃ inv : E → E, Function.LeftInverse inv T ∧ Function.RightInverse inv T ∧
          ∀ y z, C*q^(∑ j, b j)*‖y‖ < 1 → C*q^(∑ j, b j)*‖z‖ < 1 →
          ‖inv y‖ < 1 ∧ ∀ j, ‖inv y j - inv z j‖ ≤
            C*q^(∑ i ∈ Finset.univ.filter (fun i => i ≤ j), b i)*‖y-z‖) ∧
    ∀ (F : Type) [NontriviallyNormedField F] [CompleteSpace F] [IsUltrametricDist F]
      [ProperSpace F] [MeasurableSpace F] [BorelSpace F] (d : ℕ) (q M : ℝ),
      let E := Fin d → F
      let X := {x : E | ‖x‖ ≤ 1}
      1<q → 1≤M → ∀ B : ℝ, 1≤B →
      ∃ C : ℕ, ∀ (n R : ℕ), (n+1)/2+C ≤ R →
      ∀ (S : Set E) (T inv err : E → E) (u : ℝ),
      let r := q^(-(R:ℝ))
      let f := fun x => T x + err x
      let ball := {y : E | ‖y‖ ≤ max B M*r}
      IsCompact S → (∀ y ∈ S, ‖y‖ ≤ B*r) →
      (∀ x ∈ X, ‖err x‖ ≤ M*r ∧ ∀ z ∈ X, ‖err x-err z‖ ≤ M*r*‖x-z‖) →
      (∀ y ∈ ball, inv y ∈ X ∧ T (inv y)=y ∧
        (∀ x ∈ X, T x=y → inv y=x) ∧
        ∀ z ∈ ball, ‖inv y-inv z‖ ≤ M*q^((n:ℝ)/2)*‖y-z‖) →
      Continuous f → q^(-((n:ℝ)/2))/M ≤ u →
      (∀ x ∈ X, HasStrictFDerivAt f (fderiv F f x) x ∧
        ‖LinearMap.det (fderiv F T x).toLinearMap‖=u ∧
        ‖fderiv F T x‖ ≤ M ∧ ‖fderiv F f x-fderiv F T x‖ ≤ M*r) →
      (∀ y ∈ S, ∃! x, x ∈ X ∧ f x=y) ∧
      (∀ x ∈ X, ‖LinearMap.det (fderiv F f x).toLinearMap‖=u) ∧
      ∀ (μ : MeasureTheory.Measure E) [μ.IsAddHaarMeasure],
        ∃ c : NNReal, 0<c ∧
          MeasureTheory.Measure.map f (μ.restrict (X ∩ f ⁻¹' S)) = c • μ.restrict S)) := by
  intro H
  -- The intermediate-scale hypotheses allow negative R. Multiplication by two
  -- then weakens the bound on the valuation instead of forcing membership.
  have h := H.1 (Multiplicative ℤ) 1 1 1 1 (MulEquiv.refl _) ⊤ ⊥ ⊤
    1 (fun _ _ => -2) (fun _ => 2) (-1) (-2) (-1)
    (fun _ => 1) (fun _ => 1) (fun _ => 0)
    (by norm_num) le_rfl (by simp) (by norm_num)
    (by
      intro x hx hv
      have hbad := hv 0
      norm_num at hbad)
    (by simp) (by simp)
  obtain ⟨g,hg⟩ := exists_ne (1 : Multiplicative ℤ)
  have hw := h.1 (Set.mem_image_of_mem _ (show g ∈ (⊤ : Subgroup (Multiplicative ℤ)) from trivial))
  exact hg (by simpa using hw)
