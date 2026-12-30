import Mathlib

theorem Conjectures.LanglandsBridges.AssemblyRegularCoefficientField : (by
  classical
  exact
    ∀ (K L W : Type) [Field K] [Field L] [TopologicalSpace L] [IsTopologicalRing L]
      [Algebra K L] [Algebra.IsAlgebraic K L] [Group W] [TopologicalSpace W]
      [IsTopologicalGroup W] (m n : ℕ)
      (E : IntermediateField K L) [FiniteDimensional K E]
      (d : W →* Multiplicative ℤ)
      (r : W →* (Matrix (Fin m) (Fin m) L)ˣ)
      (a ρ : W →* (Matrix (Fin n) (Fin n) L)ˣ)
      (P : Fin n → Fin n → MvPolynomial (Bool × Fin m × Fin m) L),
      let f := fun x : (Matrix (Fin m) (Fin m) L)ˣ => Matrix.of
        (fun i j => MvPolynomial.eval
          (fun s => (if s.1 then x else x⁻¹).val s.2.1 s.2.2) (P i j))
      Function.Surjective d → IsOpen (a.ker : Set W) → Set.Finite (a '' (d.ker : Set W)) →
      (∀ w i j, (r w).val i j ∈ E) → (∀ i j, Continuous (fun w => (r w).val i j)) →
      (∀ w, (ρ w).val = f (r w) * (a w).val) →
      ∃ B : IntermediateField K L, E ≤ B ∧ FiniteDimensional K B ∧
        (∀ x : (Matrix (Fin m) (Fin m) L)ˣ, (∀ i j, x.val i j ∈ B) →
          ∀ i j, f x i j ∈ B) ∧
        ∃ (α β : W →* Matrix (Fin n) (Fin n) B),
          IsLocallyConstant α ∧ (∀ i j, Continuous (fun w => β w i j)) ∧
          ∀ w i j, (α w i j).val = (a w).val i j ∧ (β w i j).val = (ρ w).val i j) := by
  classical
  intro K L W _ _ _ _ _ _ _ _ _ m n E _ d r a ρ P f hd hao hafin hrE hrc hρ
  obtain ⟨w0, hw0⟩ := hd (Multiplicative.ofAdd 1)
  let S1 : Set L := ⋃ i : Fin n, ⋃ j : Fin n, (fun s => (P i j).coeff s) '' (↑(P i j).support : Set _)
  let S2 : Set L := ⋃ i : Fin n, ⋃ j : Fin n, (fun u : (Matrix (Fin n) (Fin n) L)ˣ => u.val i j) '' (a '' (d.ker : Set W))
  let S3 : Set L := ⋃ i : Fin n, ⋃ j : Fin n, {(a w0).val i j, (a w0)⁻¹.val i j}
  have hSfin : (S1 ∪ S2 ∪ S3).Finite := by
    refine Set.Finite.union (Set.Finite.union ?_ ?_) ?_
    · exact Set.finite_iUnion fun i => Set.finite_iUnion fun j => (Finset.finite_toSet _).image _
    · exact Set.finite_iUnion fun i => Set.finite_iUnion fun j => hafin.image _
    · exact Set.finite_iUnion fun i => Set.finite_iUnion fun j => Set.toFinite _
  haveI : Finite ↑(S1 ∪ S2 ∪ S3) := hSfin.to_subtype
  let A : IntermediateField K L := IntermediateField.adjoin K (S1 ∪ S2 ∪ S3)
  haveI hAfin : FiniteDimensional K A := IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  let B : IntermediateField K L := E ⊔ A
  have hBfin : FiniteDimensional K B := IntermediateField.finiteDimensional_sup E A
  have hEB : E ≤ B := le_sup_left
  have hSB : ∀ x ∈ S1 ∪ S2 ∪ S3, x ∈ B := fun x hx => (le_sup_right : A ≤ B) (IntermediateField.subset_adjoin K _ hx)
  have hP : ∀ i j s, s ∈ (P i j).support → (P i j).coeff s ∈ B := by
    intro i j s hs
    exact hSB _ (Or.inl (Or.inl (Set.mem_iUnion.2 ⟨i, Set.mem_iUnion.2 ⟨j, s, hs, rfl⟩⟩)))
  let φ : B →+* L := algebraMap B L
  have hφ : Function.Injective φ := φ.injective
  let M : ∀ N : ℕ, Subring (Matrix (Fin N) (Fin N) L) := fun N => (RingHom.mapMatrix φ : Matrix (Fin N) (Fin N) B →+* _).range
  have hM : ∀ N (x : Matrix (Fin N) (Fin N) L), x ∈ M N ↔ ∀ i j, x i j ∈ B := by
    intro N x
    constructor
    · rintro ⟨y, rfl⟩ i j
      exact (y i j).2
    · intro h
      exact ⟨Matrix.of fun i j => ⟨x i j, h i j⟩, rfl⟩
  have hinv : ∀ N (x : (Matrix (Fin N) (Fin N) L)ˣ), x.val ∈ M N → (x⁻¹).val ∈ M N := by
    rintro N x ⟨y, hy⟩
    have h1 : φ y.det = x.val.det := by
      rw [← hy, RingHom.map_det]
    have h2 : IsUnit y.det := by
      refine IsUnit.mk0 _ fun h => ?_
      rw [h, map_zero] at h1
      exact ((Matrix.isUnit_iff_isUnit_det _).1 x.isUnit).ne_zero h1.symm
    obtain ⟨u, hu⟩ := (Matrix.isUnit_iff_isUnit_det y).2 h2
    have h3 : Units.map (RingHom.mapMatrix φ : Matrix (Fin N) (Fin N) B →+* _).toMonoidHom u = x := by
      refine Units.ext ?_
      change RingHom.mapMatrix φ u.val = x.val
      rw [hu, hy]
    rw [← h3, ← map_inv]
    exact ⟨(u⁻¹).val, rfl⟩
  have haM : ∀ w, (a w).val ∈ M n := by
    have h0 : (a w0).val ∈ M n := (hM n _).2 fun i j =>
      hSB _ (Or.inr (Set.mem_iUnion.2 ⟨i, Set.mem_iUnion.2 ⟨j, Or.inl rfl⟩⟩))
    have hk : ∀ w ∈ d.ker, (a w).val ∈ M n := fun w hw => (hM n _).2 fun i j =>
      hSB _ (Or.inl (Or.inr (Set.mem_iUnion.2 ⟨i, Set.mem_iUnion.2 ⟨j, a w, ⟨w, hw, rfl⟩, rfl⟩⟩)))
    have hpow : ∀ (u : (Matrix (Fin n) (Fin n) L)ˣ) (N : ℕ), u.val ∈ M n → (u ^ N).val ∈ M n := by
      intro u N hu
      rw [Units.val_pow_eq_pow_val]
      exact (M n).pow_mem hu N
    have hz : ∀ z : ℤ, ((a w0) ^ z).val ∈ M n := by
      intro z
      cases z with
      | ofNat N =>
        change (a w0 ^ ((N : ℕ) : ℤ)).val ∈ M n
        rw [zpow_natCast]
        exact hpow _ N h0
      | negSucc N =>
        rw [zpow_negSucc]
        exact hinv n _ (hpow _ _ h0)
    intro w
    have h1 : (w0 ^ (d w).toAdd)⁻¹ * w ∈ d.ker := by
      change d _ = 1
      rw [map_mul, map_inv, map_zpow, hw0, ← ofAdd_zsmul, smul_eq_mul, mul_one, ofAdd_toAdd, inv_mul_cancel]
    have h2 : a w = a w0 ^ (d w).toAdd * a ((w0 ^ (d w).toAdd)⁻¹ * w) := by
      rw [← map_zpow, ← map_mul, mul_inv_cancel_left]
    rw [h2, Units.val_mul]
    exact (M n).mul_mem (hz _) (hk _ h1)
  have hfB : ∀ x : (Matrix (Fin m) (Fin m) L)ˣ, (∀ i j, x.val i j ∈ B) → ∀ i j, f x i j ∈ B := by
    intro x hx i j
    have hx' := (hM m _).1 (hinv m x ((hM m _).2 hx))
    change MvPolynomial.eval (fun s : Bool × Fin m × Fin m => (if s.1 then x else x⁻¹).val s.2.1 s.2.2) (P i j) ∈ B
    rw [MvPolynomial.eval_eq]
    refine B.sum_mem fun s hs => B.mul_mem (hP i j s hs) (B.prod_mem fun t _ => pow_mem ?_ _)
    split
    · exact hx _ _
    · exact hx' _ _
  have hρM : ∀ w, (ρ w).val ∈ M n := by
    intro w
    rw [hρ]
    exact (M n).mul_mem ((hM n _).2 (hfB _ fun i j => hEB (hrE w i j))) (haM w)
  have hlift : ∀ h : W →* (Matrix (Fin n) (Fin n) L)ˣ, (∀ w, (h w).val ∈ M n) →
      ∃ α : W →* Matrix (Fin n) (Fin n) B, ∀ w i j, (α w i j).val = (h w).val i j := by
    intro h hh
    choose α hα using hh
    have hi : Function.Injective (RingHom.mapMatrix φ : Matrix (Fin n) (Fin n) B →+* _) := by
      intro x y hxy
      refine Matrix.ext fun i j => hφ ?_
      exact congrFun (congrFun hxy i) j
    refine ⟨{ toFun := α, map_one' := hi ?_, map_mul' := fun x y => hi ?_ }, fun w i j => congrFun (congrFun (hα w) i) j⟩
    · rw [hα, map_one, map_one, Units.val_one]
    · rw [map_mul, hα, hα, hα, map_mul, Units.val_mul]
  have hal : IsLocallyConstant a := by
    refine (IsLocallyConstant.iff_exists_open _).2 fun g => ?_
    refine ⟨(fun h => g⁻¹ * h) ⁻¹' (a.ker : Set W), hao.preimage (continuous_const.mul continuous_id), ?_, ?_⟩
    · change a (g⁻¹ * g) = 1
      rw [inv_mul_cancel, map_one]
    · intro h hh
      have h1 : a (g⁻¹ * h) = 1 := hh
      rw [map_mul, map_inv, inv_mul_eq_one] at h1
      exact h1.symm
  obtain ⟨α, hα⟩ := hlift a haM
  obtain ⟨β, hβ⟩ := hlift ρ hρM
  refine ⟨B, hEB, hBfin, hfB, α, β, ?_, ?_, fun w i j => ⟨hα w i j, hβ w i j⟩⟩
  · refine (IsLocallyConstant.iff_exists_open _).2 fun g => ?_
    obtain ⟨U, hU, hg, h⟩ := (IsLocallyConstant.iff_exists_open _).1 hal g
    refine ⟨U, hU, hg, fun x hx => Matrix.ext fun i j => Subtype.ext ?_⟩
    rw [hα, hα, h x hx]
  · intro i j
    refine continuous_induced_rng.2 ?_
    have h1 : (Subtype.val ∘ fun w => β w i j) = fun w => ∑ l, f (r w) i l * (a w).val l j := by
      funext w
      change (β w i j).val = _
      rw [hβ, hρ]
      rfl
    rw [h1]
    refine continuous_finsetSum _ fun l _ => Continuous.mul ?_ ?_
    · change Continuous fun w => MvPolynomial.eval (fun s : Bool × Fin m × Fin m => (if s.1 then r w else (r w)⁻¹).val s.2.1 s.2.2) (P i l)
      refine (MvPolynomial.continuous_eval (P i l)).comp (continuous_pi fun s => ?_)
      rcases s with ⟨b, s⟩
      cases b
      · change Continuous fun w => (r w)⁻¹.val s.1 s.2
        have h2 : (fun w => (r w)⁻¹.val s.1 s.2) = (fun w => (r w).val s.1 s.2) ∘ fun w => w⁻¹ := by
          funext w
          change _ = (r w⁻¹).val s.1 s.2
          rw [map_inv]
        rw [h2]
        exact (hrc _ _).comp continuous_inv
      · exact hrc _ _
    · exact (hal.comp fun u : (Matrix (Fin n) (Fin n) L)ˣ => u.val l j).continuous
