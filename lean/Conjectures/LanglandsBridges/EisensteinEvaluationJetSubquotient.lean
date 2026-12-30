import Mathlib

theorem Conjectures.LanglandsBridges.EisensteinEvaluationJetSubquotient : (by
  classical
  exact
    ∀ (R X J : Type) [CommRing R] [Algebra ℂ R] (n : ℕ)
      (ev : R →ₐ[ℂ] ℂ) (γ : R →ₐ[ℂ] PowerSeries ℂ)
      (F : (Fin n → ℂ) →ₗ[ℂ] (X → R)) (B : Submodule ℂ (X → ℂ))
      (σ : J → Module.End ℂ (X → ℂ)) (H : J → ℕ → Module.End ℂ (Fin n → ℂ)),
      (∀ p, γ p = 0 → ev p = 0) →
      Function.Injective (fun u => fun x => ev (F u x)) →
      let C := fun (i : ℕ) (u : Fin n → ℂ) (x : X) => PowerSeries.coeff i (γ (F u x))
      (∀ i u, C i u ∈ B) →
      (∀ j i u, σ j (C i u) = ∑ a ∈ Finset.range (i+1), C (i-a) (H j a u)) →
      ∃ (d : ℕ) (x : Fin n → X),
        let A := Matrix.of fun i j : Fin n => γ (F (Pi.single j 1) (x i))
        PowerSeries.coeff d A.det ≠ 0 ∧ (∀ i < d, PowerSeries.coeff i A.det = 0) ∧
        ∃ (D : Submodule ℂ (Fin (d+1) → (X → ℂ))) (q : D →ₗ[ℂ] (Fin n → ℂ)),
          Function.Surjective q ∧ (∀ y : D, ∀ i, y.val i ∈ B) ∧
          (∀ y : D, ∃ u : ℕ → Fin n → ℂ, u 0 = q y ∧
            ∀ i, y.val i = ∑ a ∈ Finset.range (i.val+1), C (i.val-a) (u a)) ∧
          ∀ j (y : D), ∃ z : D, q z = H j 0 (q y) ∧
            ∀ i, z.val i = σ j (y.val i)) := by
  classical
  intro R X J _ _ n ev γ F B σ H hker hinj C hCB hσ
  have hsum : ∀ (w : Fin n → ℂ) (x : X), F w x = ∑ j, w j • F (Pi.single j 1) x := by
    intro w x
    have h : w = ∑ j, w j • (Pi.single j (1 : ℂ) : Fin n → ℂ) := by
      conv_lhs => rw [← Finset.univ_sum_single w]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Pi.single_smul, smul_eq_mul, mul_one]
    conv_lhs => rw [h]
    rw [map_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul]; rfl
  -- points with nonzero determinant after evaluation
  let row : X → Fin n → ℂ := fun x j => ev (F (Pi.single j 1) x)
  have hspan : Submodule.span ℂ (Set.range row) = ⊤ := by
    by_contra hne
    obtain ⟨f, hf0, hf⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.mpr hne)
    apply hf0
    have h1 : (fun j => f (Pi.single j 1)) = (0 : Fin n → ℂ) := by
      apply hinj
      funext x
      have h2 : f (row x) = 0 := hf (Submodule.subset_span ⟨x, rfl⟩)
      have h3 : f (row x) = ∑ j, row x j * f (Pi.single j 1) := by
        conv_lhs => rw [← Finset.univ_sum_single (row x)]
        rw [map_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← smul_eq_mul, ← map_smul, ← Pi.single_smul, smul_eq_mul, mul_one]
      change ev (F _ x) = ev (F 0 x)
      rw [map_zero, Pi.zero_apply, map_zero, hsum, map_sum, ← h2, h3]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_smul, smul_eq_mul, mul_comm]
    refine LinearMap.pi_ext' fun j => LinearMap.ext_ring ?_
    exact congrFun h1 j
  obtain ⟨f, hf, -, hli⟩ := Submodule.exists_fun_fin_finrank_span_eq ℂ (Set.range row)
  have hfr : Module.finrank ℂ (Submodule.span ℂ (Set.range row)) = n := by
    rw [hspan, finrank_top, Module.finrank_fin_fun]
  let g : Fin n → Fin n → ℂ := fun i => f (Fin.cast hfr.symm i)
  have hg : LinearIndependent ℂ g := hli.comp _ (Fin.cast_injective hfr.symm)
  choose x hx using fun i : Fin n => hf (Fin.cast hfr.symm i)
  let A := Matrix.of fun i j : Fin n => γ (F (Pi.single j 1) (x i))
  let A0 : Matrix (Fin n) (Fin n) R := Matrix.of fun i j : Fin n => F (Pi.single j 1) (x i)
  have hA : A.det = γ A0.det := (RingHom.map_det (γ : R →+* PowerSeries ℂ) A0).symm
  have hdet : A.det ≠ 0 := by
    intro h
    rw [hA] at h
    have h1 := hker _ h
    have h2 : ev A0.det = (Matrix.of g).det := by
      have h3 : (ev : R →+* ℂ).mapMatrix A0 = Matrix.of g := by
        ext i j
        exact congrFun (hx i) j
      rw [← h3]; exact RingHom.map_det (ev : R →+* ℂ) A0
    rw [h2] at h1
    have h4 : IsUnit (Matrix.of g) := Matrix.linearIndependent_rows_iff_isUnit.mp hg
    exact ((Matrix.isUnit_iff_isUnit_det _).mp h4).ne_zero h1
  have hex : ∃ i, PowerSeries.coeff i A.det ≠ 0 := by
    by_contra h
    push Not at h
    exact hdet (PowerSeries.ext fun i => by rw [h i, map_zero])
  let d := Nat.find hex
  have hd1 : PowerSeries.coeff d A.det ≠ 0 := Nat.find_spec hex
  have hd2 : ∀ i < d, PowerSeries.coeff i A.det = 0 := fun i hi => not_not.mp (Nat.find_min hex hi)
  let Cl : ℕ → (Fin n → ℂ) →ₗ[ℂ] (X → ℂ) := fun i =>
    { toFun := C i
      map_add' := fun u v => by
        funext y
        change PowerSeries.coeff i (γ (F (u + v) y)) = PowerSeries.coeff i (γ (F u y)) + PowerSeries.coeff i (γ (F v y))
        rw [map_add F, Pi.add_apply, map_add, map_add]
      map_smul' := fun c u => by
        funext y
        change PowerSeries.coeff i (γ (F (c • u) y)) = c • PowerSeries.coeff i (γ (F u y))
        rw [map_smul F, Pi.smul_apply, map_smul, map_smul] }
  let T : (ℕ → Fin n → ℂ) →ₗ[ℂ] (Fin (d+1) → X → ℂ) := LinearMap.pi fun i =>
    ∑ a ∈ Finset.range (i.val+1), (Cl (i.val-a)).comp (LinearMap.proj a)
  have hT : ∀ u i, T u i = ∑ a ∈ Finset.range (i.val+1), C (i.val-a) (u a) := by
    intro u i
    change (∑ a ∈ Finset.range (i.val+1), (Cl (i.val-a)).comp (LinearMap.proj a)) u = _
    rw [LinearMap.sum_apply]; rfl
  have hT0 : ∀ u, T u = 0 → u 0 = 0 := by
    intro u hu
    let U : Fin n → PowerSeries ℂ := fun j => PowerSeries.mk fun a => u a j
    have h1 : ∀ i, PowerSeries.X ^ (d+1) ∣ A.mulVec U i := by
      intro i
      rw [PowerSeries.X_pow_dvd_iff]
      intro m hm
      have h2 := congrFun (congrFun hu ⟨m, hm⟩) (x i)
      rw [hT, Finset.sum_apply] at h2
      change _ = (0 : ℂ) at h2
      rw [← h2]
      change PowerSeries.coeff m (∑ j, γ (F (Pi.single j 1) (x i)) * U j) = _
      rw [map_sum]
      have h3 : ∀ j, PowerSeries.coeff m (γ (F (Pi.single j 1) (x i)) * U j) =
          ∑ a ∈ Finset.range (m+1), u a j * PowerSeries.coeff (m-a) (γ (F (Pi.single j 1) (x i))) := by
        intro j
        rw [mul_comm, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
          (fun p q => PowerSeries.coeff p (U j) * PowerSeries.coeff q (γ (F (Pi.single j 1) (x i))))]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [PowerSeries.coeff_mk]
      rw [Finset.sum_congr rfl fun j _ => h3 j, Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => ?_
      change _ = PowerSeries.coeff (m-a) (γ (F (u a) (x i)))
      rw [hsum, map_sum, map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_smul, map_smul, smul_eq_mul]
    have h4 : ∀ j, PowerSeries.X ^ (d+1) ∣ A.det * U j := by
      intro j
      have h5 : A.adjugate.mulVec (A.mulVec U) j = A.det * U j := by
        rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]; rfl
      rw [← h5]
      change _ ∣ ∑ i, A.adjugate j i * A.mulVec U i
      exact Finset.dvd_sum fun i _ => Dvd.dvd.mul_left (h1 i) _
    funext j
    have h6 := (PowerSeries.X_pow_dvd_iff.mp (h4 j)) d (Nat.lt_succ_self d)
    rw [PowerSeries.coeff_mul, Finset.sum_eq_single (d, 0)] at h6
    · rw [PowerSeries.coeff_mk] at h6
      exact (mul_eq_zero.mp h6).resolve_left hd1
    · rintro ⟨p, q⟩ hpq hne
      have h7 : p + q = d := Finset.HasAntidiagonal.mem_antidiagonal.mp hpq
      have h8 : p < d := by
        rcases Nat.lt_or_ge p d with h | h
        · exact h
        · exact absurd (Prod.ext (show p = d by omega) (show q = 0 by omega)) hne
      change PowerSeries.coeff p A.det * _ = 0
      rw [hd2 p h8, zero_mul]
    · intro h; exact absurd (Finset.HasAntidiagonal.mem_antidiagonal.mpr (show d + 0 = d from rfl)) h
  have wd : ∀ u v, T u = T v → u 0 = v 0 := by
    intro u v h
    have h1 := hT0 (u - v) (by rw [map_sub, h, sub_self])
    exact sub_eq_zero.mp h1
  choose τ hτ using fun y : LinearMap.range T => y.2
  let q : LinearMap.range T →ₗ[ℂ] (Fin n → ℂ) :=
    { toFun := fun y => τ y 0
      map_add' := fun y z => wd _ (τ y + τ z) (by rw [map_add, hτ, hτ, hτ]; rfl)
      map_smul' := fun c y => wd _ (c • τ y) (by rw [map_smul, hτ, hτ]; rfl) }
  have hq : ∀ u (y : LinearMap.range T), T u = y.val → q y = u 0 := fun u y h => wd _ _ ((hτ y).trans h.symm)
  refine ⟨d, x, hd1, hd2, LinearMap.range T, q, ?_, ?_, ?_, ?_⟩
  · intro u
    exact ⟨⟨T fun _ => u, _, rfl⟩, hq (fun _ => u) _ rfl⟩
  · intro y i
    rw [← hτ y, hT]
    exact B.sum_mem fun a _ => hCB _ _
  · intro y
    exact ⟨τ y, rfl, fun i => by rw [← hT, hτ]⟩
  · intro j y
    let u' : ℕ → Fin n → ℂ := fun a => ∑ b ∈ Finset.range (a+1), H j b (τ y (a-b))
    refine ⟨⟨T u', _, rfl⟩, ?_, fun i => ?_⟩
    · rw [hq u' _ rfl]
      change ∑ b ∈ Finset.range (0+1), H j b (τ y (0-b)) = _
      rw [Finset.sum_range_one]; rfl
    · change T u' i = _
      rw [← hτ y, hT, hT, map_sum, Finset.sum_congr rfl fun a _ => hσ j (i.val-a) (τ y a)]
      have h1 : ∀ a, C (i.val-a) (u' a) = ∑ b ∈ Finset.range (a+1), C (i.val-a) (H j b (τ y (a-b))) := fun a =>
        map_sum (Cl (i.val-a)) _ _
      rw [Finset.sum_congr rfl fun a _ => h1 a, Finset.sum_sigma', Finset.sum_sigma']
      refine Finset.sum_bij' (fun s _ => ⟨s.1 - s.2, s.2⟩) (fun s _ => ⟨s.1 + s.2, s.2⟩) ?_ ?_ ?_ ?_ ?_
      · rintro ⟨a, b⟩ h
        simp only [Finset.mem_sigma, Finset.mem_range] at h ⊢
        omega
      · rintro ⟨a, b⟩ h
        simp only [Finset.mem_sigma, Finset.mem_range] at h ⊢
        omega
      · rintro ⟨a, b⟩ h
        simp only [Finset.mem_sigma, Finset.mem_range] at h
        simp only [Nat.sub_add_cancel (show b ≤ a by omega)]
      · rintro ⟨a, b⟩ h
        simp only [Nat.add_sub_cancel]
      · rintro ⟨a, b⟩ h
        simp only [Finset.mem_sigma, Finset.mem_range] at h
        change C (i.val - a) (H j b (τ y (a-b))) = C (i.val - (a-b) - b) (H j b (τ y (a-b)))
        rw [show i.val - (a-b) - b = i.val - a by omega]
