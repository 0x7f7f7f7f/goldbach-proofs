import Mathlib

theorem Conjectures.Liuxiv.CramerPoleJet : (∀ (K I : Type) [Field K] [Fintype I] [DecidableEq I]
  (A : Matrix I I (Polynomial K)) (b : I → Polynomial K)
  (m : ℕ) (u : Polynomial K),
  A.det = Polynomial.X ^ m * u → u.eval 0 ≠ 0 →
  let C := A.adjugate.mulVec b
  let B := A.map Polynomial.toPowerSeries
  ∀ k : ℕ,
    let sol := fun v : I → PowerSeries K =>
      B.mulVec v = fun i => PowerSeries.X ^ k * (b i).toPowerSeries
    ((∃! v, sol v) ↔ ∀ i, Polynomial.X ^ m ∣ Polynomial.X ^ k * C i) ∧
    ∀ v, sol v → ∀ i,
      u.toPowerSeries * v i = ((Polynomial.X ^ k * C i).divByMonic (Polynomial.X ^ m)).toPowerSeries ∧
      PowerSeries.constantCoeff (v i) = (Polynomial.X ^ k * C i).coeff m / u.eval 0) := by
  intro K I _ _ _ A b m u hdet hu C B k sol
  let f : Polynomial K →+* PowerSeries K := Polynomial.coeToPowerSeries.ringHom
  have hBmap : B = f.mapMatrix A := by ext i j; rfl
  have hf_toPS : ∀ p : Polynomial K, f p = p.toPowerSeries := fun _ => rfl
  have hu_cc : PowerSeries.constantCoeff u.toPowerSeries = u.eval 0 := by
    change PowerSeries.constantCoeff (u : PowerSeries K) = u.eval 0
    simp [Polynomial.coeff_zero_eq_eval_zero]
  have hu_unit : IsUnit u.toPowerSeries :=
    PowerSeries.isUnit_iff_constantCoeff.mpr (by rw [hu_cc]; exact isUnit_iff_ne_zero.mpr hu)
  have hu_ne : u.toPowerSeries ≠ 0 := hu_unit.ne_zero
  have hXm_ne : (PowerSeries.X : PowerSeries K) ^ m ≠ 0 := pow_ne_zero m PowerSeries.X_ne_zero
  have hBdet : B.det = PowerSeries.X ^ m * u.toPowerSeries := by
    rw [hBmap, ← RingHom.map_det, hdet, map_mul, map_pow]
    simp [f]
  have hBdet_ne : B.det ≠ 0 := by rw [hBdet]; exact mul_ne_zero hXm_ne hu_ne
  have hBadj : B.adjugate = A.adjugate.map Polynomial.toPowerSeries := by
    rw [hBmap, ← RingHom.map_adjugate]
    ext i j; rfl
  have hmul : ∀ v, sol v → ∀ i,
      PowerSeries.X ^ m * (u.toPowerSeries * v i) = (Polynomial.X ^ k * C i).toPowerSeries := by
    intro v hv i
    have h1 : (B.adjugate.mulVec (B.mulVec v)) i =
        (B.adjugate.mulVec (fun j => PowerSeries.X ^ k * (b j).toPowerSeries)) i := by
      rw [hv]
    rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec] at h1
    simp only [Pi.smul_apply, smul_eq_mul, hBdet, mul_assoc] at h1
    rw [h1, hBadj]
    have : ∀ j, (A.adjugate i j).toPowerSeries * (PowerSeries.X ^ k * (b j).toPowerSeries) =
        PowerSeries.X ^ k * ((A.adjugate i j * b j).toPowerSeries) := fun j => by
      rw [← hf_toPS, ← hf_toPS, ← hf_toPS, map_mul]; ring
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, this, ← Finset.mul_sum, C]
    rw [← hf_toPS, map_mul, map_pow, map_sum]
    simp [f]
  have hdiv_iff : ∀ p : Polynomial K,
      PowerSeries.X ^ m ∣ p.toPowerSeries → Polynomial.X ^ m ∣ p := by
    intro p hp
    rw [Polynomial.X_pow_dvd_iff]
    rw [PowerSeries.X_pow_dvd_iff] at hp
    intro d hd
    have h := hp d hd
    rwa [Polynomial.coeff_coe] at h
  have huniq : ∀ v₁ v₂, sol v₁ → sol v₂ → v₁ = v₂ := by
    intro v₁ v₂ h1 h2
    funext i
    have hd : (B.adjugate.mulVec (B.mulVec (v₁ - v₂))) i = 0 := by
      rw [Matrix.mulVec_sub, h1, h2, sub_self, Matrix.mulVec_zero, Pi.zero_apply]
    rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec] at hd
    simp only [Pi.smul_apply, smul_eq_mul, Pi.sub_apply] at hd
    exact sub_eq_zero.mp ((mul_eq_zero.mp hd).resolve_left hBdet_ne)
  have hdiv_of_sol : ∀ v, sol v → ∀ i, Polynomial.X ^ m ∣ Polynomial.X ^ k * C i := by
    intro v hv i
    apply hdiv_iff
    exact ⟨u.toPowerSeries * v i, (hmul v hv i).symm⟩
  constructor
  · constructor
    · rintro ⟨v, hv, _⟩
      exact hdiv_of_sol v hv
    · intro hdiv
      obtain ⟨uu, huu⟩ := hu_unit
      let v : I → PowerSeries K := fun i =>
        (↑uu⁻¹ : PowerSeries K) * ((Polynomial.X ^ k * C i).divByMonic (Polynomial.X ^ m)).toPowerSeries
      have hv_sol : sol v := by
        funext i
        have hv_eq : ∀ j, PowerSeries.X ^ m * (u.toPowerSeries * v j) =
            PowerSeries.X ^ k * (C j).toPowerSeries := by
          intro j
          have hq : Polynomial.X ^ k * C j =
              Polynomial.X ^ m * (Polynomial.X ^ k * C j).divByMonic (Polynomial.X ^ m) := by
            have hm := Polynomial.modByMonic_add_div (Polynomial.X ^ k * C j) (Polynomial.X ^ m)
            rw [(Polynomial.modByMonic_eq_zero_iff_dvd (Polynomial.monic_X_pow m)).mpr (hdiv j),
              zero_add] at hm
            exact hm.symm
          have huv : u.toPowerSeries * v j =
              ((Polynomial.X ^ k * C j).divByMonic (Polynomial.X ^ m)).toPowerSeries := by
            simp [v, ← huu, ← mul_assoc]
          rw [huv]
          have := congrArg f hq
          simpa [map_mul, map_pow, hf_toPS] using this.symm
        have hstep : B.det * (B.mulVec v i) =
            (B.mulVec (fun j => PowerSeries.X ^ m * (u.toPowerSeries * v j))) i := by
          simp only [Matrix.mulVec, dotProduct, hBdet, Finset.mul_sum]
          congr 1; ext j; ring
        have hrhs : (fun j => PowerSeries.X ^ m * (u.toPowerSeries * v j)) =
            B.adjugate.mulVec (fun j => PowerSeries.X ^ k * (b j).toPowerSeries) := by
          ext j
          rw [hv_eq j, hBadj]
          have : ∀ l, (A.adjugate j l).toPowerSeries * (PowerSeries.X ^ k * (b l).toPowerSeries) =
              PowerSeries.X ^ k * (A.adjugate j l * b l).toPowerSeries := fun l => by
            rw [← hf_toPS, ← hf_toPS, ← hf_toPS, map_mul]; ring
          simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, this, ← Finset.mul_sum, C]
          rw [← hf_toPS, map_sum]; rfl
        rw [hrhs, Matrix.mulVec_mulVec, Matrix.mul_adjugate, Matrix.smul_mulVec,
          Matrix.one_mulVec] at hstep
        exact mul_left_cancel₀ hBdet_ne hstep
      exact ⟨v, hv_sol, fun w hw => huniq w v hw hv_sol⟩
  · intro v hv i
    have hdiv := hdiv_of_sol v hv i
    have hq : Polynomial.X ^ k * C i =
        Polynomial.X ^ m * (Polynomial.X ^ k * C i).divByMonic (Polynomial.X ^ m) := by
      have hm := Polynomial.modByMonic_add_div (Polynomial.X ^ k * C i) (Polynomial.X ^ m)
      rw [(Polynomial.modByMonic_eq_zero_iff_dvd (Polynomial.monic_X_pow m)).mpr hdiv,
        zero_add] at hm
      exact hm.symm
    have hqv : u.toPowerSeries * v i =
        ((Polynomial.X ^ k * C i).divByMonic (Polynomial.X ^ m)).toPowerSeries := by
      apply mul_left_cancel₀ hXm_ne
      rw [hmul v hv i]
      have := congrArg f hq
      simpa [map_mul, map_pow, hf_toPS] using this
    refine ⟨hqv, ?_⟩
    have hcc := congrArg PowerSeries.constantCoeff hqv
    rw [map_mul, hu_cc] at hcc
    have hcc_rhs : PowerSeries.constantCoeff
        ((Polynomial.X ^ k * C i).divByMonic (Polynomial.X ^ m)).toPowerSeries =
        ((Polynomial.X ^ k * C i).divByMonic (Polynomial.X ^ m)).coeff 0 := by
      change PowerSeries.constantCoeff (((Polynomial.X ^ k * C i).divByMonic (Polynomial.X ^ m)) : PowerSeries K) = _
      simp [Polynomial.coeff_zero_eq_eval_zero]
    rw [hcc_rhs] at hcc
    have hcoeff : ((Polynomial.X ^ k * C i).divByMonic (Polynomial.X ^ m)).coeff 0 =
        (Polynomial.X ^ k * C i).coeff m := by
      have h1 := congrArg (fun p : Polynomial K => p.coeff (0 + m)) hq
      rw [Polynomial.coeff_X_pow_mul] at h1
      simpa using h1.symm
    rw [hcoeff] at hcc
    exact (eq_div_iff hu).mpr (by rw [mul_comm]; exact hcc)
