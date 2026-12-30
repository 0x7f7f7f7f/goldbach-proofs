import Mathlib

theorem Conjectures.LanglandsBridges.DanusJetImageDescent : (by
  classical
  exact
    ∀ (n d : ℕ) (X I : Type) (A : X → Fin n → PowerSeries ℂ)
      (s : Fin n → X) (u : PowerSeries ℂ)
      (B : Submodule ℂ (X → ℂ)) (T : I → Module.End ℂ (X → ℂ))
      (H : I → Matrix (Fin n) (Fin n) (PowerSeries ℂ)),
      let M := Matrix.of (fun i j => A (s i) j)
      let jet := fun (v : Fin n → PowerSeries ℂ) (l : Fin (d+1)) (x : X) =>
        PowerSeries.coeff l.val (∑ j, A x j * v j)
      let col := fun j l x => PowerSeries.coeff l (A x j)
      let action := fun i (w : Fin (d+1) → X → ℂ) (l : Fin (d+1)) => T i (w l)
      M.det = PowerSeries.X ^ d * u → PowerSeries.constantCoeff u ≠ 0 →
      (∀ j l, col j l ∈ B) →
      (∀ i j l x, T i (col j l) x =
        PowerSeries.coeff l (∑ k, A x k * H i k j)) →
      ∃ (D : Submodule ℂ (Fin (d+1) → X → ℂ))
        (p : (Fin (d+1) → X → ℂ) →ₗ[ℂ] (Fin n → ℂ)),
        (D : Set _) = Set.range jet ∧
        (∀ w ∈ D, ∀ l, w l ∈ B) ∧
        (∀ v, p (jet v) = fun j => PowerSeries.constantCoeff (v j)) ∧
        (∀ y, ∃ w ∈ D, p w = y) ∧
        ∀ i w, w ∈ D → action i w ∈ D ∧
          p (action i w) = ((H i).map PowerSeries.constantCoeff).mulVec (p w)) := by
  classical
  intro n d X I A s u B T H M jet col action hdet hu hB hT
  have hcoeff_mul : ∀ (f g : PowerSeries ℂ) (m : ℕ),
      PowerSeries.coeff m (f * g) =
        ∑ k ∈ Finset.range (m + 1), PowerSeries.coeff k f * PowerSeries.coeff (m - k) g := by
    intro f g m
    rw [PowerSeries.coeff_mul]
    exact Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun a b => PowerSeries.coeff a f * PowerSeries.coeff b g) m
  have hjet_eq : ∀ (v : Fin n → PowerSeries ℂ) (l : Fin (d + 1)),
      jet v l = ∑ j, ∑ k ∈ Finset.range (l.val + 1),
        PowerSeries.coeff (l.val - k) (v j) • col j k := by
    intro v l
    funext x
    simp only [jet, col, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hcoeff_mul]
    refine Finset.sum_congr rfl fun k _ => mul_comm _ _
  let jetLin : (Fin n → PowerSeries ℂ) →ₗ[ℂ] (Fin (d + 1) → X → ℂ) :=
    { toFun := jet
      map_add' := fun v w => by
        funext l x
        simp only [jet, Pi.add_apply, mul_add, Finset.sum_add_distrib, map_add]
      map_smul' := fun c v => by
        funext l x
        simp only [jet, Pi.smul_apply, RingHom.id_apply, Algebra.mul_smul_comm,
          ← Finset.smul_sum, map_smul] }
  have hker : ∀ v, jetLin v = 0 → ∀ j, PowerSeries.constantCoeff (v j) = 0 := by
    intro v hv j
    have hmv : ∀ i : Fin n, ∀ m ≤ d, PowerSeries.coeff m (M.mulVec v i) = 0 := by
      intro i m hm
      have h := congrFun (congrFun hv ⟨m, Nat.lt_succ_of_le hm⟩) (s i)
      simpa only [jetLin, LinearMap.coe_mk, AddHom.coe_mk, jet, Pi.zero_apply,
        Matrix.mulVec, dotProduct, M, Matrix.of_apply] using h
    have hadj : ∑ i, M.adjugate j i * M.mulVec v i = PowerSeries.X ^ d * (u * v j) := by
      have hmul := congrFun (congrArg (fun N => N.mulVec v) (Matrix.adjugate_mul M)) j
      rw [← Matrix.mulVec_mulVec] at hmul
      simp only [Matrix.mulVec, dotProduct, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
        mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
        ite_true, hdet, mul_assoc] at hmul
      exact hmul
    have hc := congrArg (PowerSeries.coeff d) hadj
    have hX : PowerSeries.coeff d (PowerSeries.X ^ d * (u * v j)) =
        PowerSeries.constantCoeff u * PowerSeries.constantCoeff (v j) := by
      rw [hcoeff_mul]
      rw [Finset.sum_eq_single d]
      · simp [PowerSeries.coeff_X_pow, PowerSeries.coeff_zero_eq_constantCoeff, map_mul]
      · intro k hk hne
        simp [PowerSeries.coeff_X_pow, hne]
      · intro hnot
        exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self d)) hnot
    rw [map_sum, hX] at hc
    have hlhs : ∑ i, PowerSeries.coeff d (M.adjugate j i * M.mulVec v i) = 0 := by
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [hcoeff_mul]
      refine Finset.sum_eq_zero fun k hk => ?_
      rw [hmv i (d - k) (Nat.sub_le d k), mul_zero]
    rw [hlhs] at hc
    exact (mul_eq_zero.mp hc.symm).resolve_left hu
  let D : Submodule ℂ (Fin (d + 1) → X → ℂ) := LinearMap.range jetLin
  have heval : ∀ v (w : D), jetLin v = w.1 →
      (fun j => PowerSeries.constantCoeff (w.2.choose j)) =
        fun j => PowerSeries.constantCoeff (v j) := by
    intro v w hv
    have hdiff : jetLin (w.2.choose - v) = 0 := by
      rw [map_sub, w.2.choose_spec, hv, sub_self]
    funext j
    have := hker (w.2.choose - v) hdiff j
    simp only [Pi.sub_apply, map_sub, sub_eq_zero] at this
    exact this
  let p₀ : D →ₗ[ℂ] (Fin n → ℂ) :=
    { toFun := fun w j => PowerSeries.constantCoeff (w.2.choose j)
      map_add' := fun w₁ w₂ => by
        have := heval (w₁.2.choose + w₂.2.choose) (w₁ + w₂) (by
          rw [map_add, w₁.2.choose_spec, w₂.2.choose_spec]; rfl)
        rw [this]
        funext j
        simp only [Pi.add_apply, map_add]
      map_smul' := fun c w => by
        have := heval (c • w.2.choose) (c • w) (by
          rw [map_smul, w.2.choose_spec]; rfl)
        rw [this]
        funext j
        simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul, PowerSeries.smul_eq_C_mul,
          map_mul, PowerSeries.constantCoeff_C] }
  obtain ⟨E, hcompl⟩ := Submodule.exists_isCompl D
  let p : (Fin (d + 1) → X → ℂ) →ₗ[ℂ] (Fin n → ℂ) :=
    p₀.comp (D.projectionOnto E hcompl)
  have hp_jet : ∀ v, p (jet v) = fun j => PowerSeries.constantCoeff (v j) := by
    intro v
    have hmem : jetLin v ∈ D := ⟨v, rfl⟩
    change p₀ (D.projectionOnto E hcompl (jetLin v)) = _
    rw [show D.projectionOnto E hcompl (jetLin v) = ⟨jetLin v, hmem⟩ from
      Submodule.projectionOnto_apply_left hcompl ⟨jetLin v, hmem⟩]
    exact heval v ⟨jetLin v, hmem⟩ rfl
  have hact_jet : ∀ i v, action i (jetLin v) = jetLin ((H i).mulVec v) := by
    intro i v
    funext l x
    change T i (jet v l) x = jet ((H i).mulVec v) l x
    rw [hjet_eq v l, map_sum, Finset.sum_apply]
    simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hT]
    simp only [jet, Matrix.mulVec, dotProduct]
    have hsum : ∑ k, A x k * ∑ j, H i k j * v j = ∑ j, (∑ k, A x k * H i k j) * v j := by
      simp_rw [Finset.mul_sum, Finset.sum_mul, mul_assoc]
      exact Finset.sum_comm
    rw [hsum, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hcoeff_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_sum, mul_comm]
  refine ⟨D, p, rfl, ?_, hp_jet, ?_, ?_⟩
  · rintro w ⟨v, rfl⟩ l
    change jet v l ∈ B
    rw [hjet_eq v l]
    exact Submodule.sum_mem _ fun j _ =>
      Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (hB j k)
  · intro y
    refine ⟨jet (fun j => PowerSeries.C (y j)), ⟨fun j => PowerSeries.C (y j), rfl⟩, ?_⟩
    rw [hp_jet]
    funext j
    exact PowerSeries.constantCoeff_C (y j)
  · rintro i w ⟨v, rfl⟩
    rw [hact_jet i v]
    refine ⟨⟨(H i).mulVec v, rfl⟩, ?_⟩
    change p (jet ((H i).mulVec v)) = ((H i).map PowerSeries.constantCoeff).mulVec (p (jet v))
    rw [hp_jet, hp_jet]
    funext k
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, map_sum, map_mul]
