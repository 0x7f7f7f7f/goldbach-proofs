import Mathlib

theorem Conjectures.LanglandsBridges.V216Part4ExtremeTriangularModification : (by
  classical
  exact
    ∀ (k : Type) [Field k] (n : ℕ)
      (A : Matrix (Fin n) (Fin n) (PowerSeries k))
      (ν μ : Fin n → ℕ) (u : Fin n → (PowerSeries k)ˣ),
      let tail := fun (v : Fin n → ℕ) (i : Fin n) => ∑ j ∈ Finset.Ici i, v j
      Antitone ν → (∀ i j, i < j → A i j = 0) →
      (∀ i, A i i = PowerSeries.X ^ μ i * (u i).val) →
      (∀ (i : Fin n) (c : Set.Ici i → Fin n), Function.Injective c →
        PowerSeries.X ^ tail ν i ∣
          (A.submatrix (fun j : Set.Ici i => j.val) c).det) →
      (∑ i, tail μ i) ≤ ∑ i, tail ν i →
      μ = ν ∧ ∃ h : (Matrix (Fin n) (Fin n) (PowerSeries k))ˣ,
        A = Matrix.diagonal (fun i => PowerSeries.X ^ ν i) * h.val) := by
  classical
  intro k _ n A ν μ u tail hν hlow hdiag hdet hsum
  have hX_dvd_le : ∀ {a b : ℕ},
      (PowerSeries.X : PowerSeries k) ^ a ∣ PowerSeries.X ^ b → a ≤ b := by
    intro a b hab
    by_contra hlt
    have hlt : b < a := lt_of_not_ge hlt
    rcases hab with ⟨q, hq⟩
    have hc := congrArg (PowerSeries.coeff (R := k) b) hq
    rw [PowerSeries.coeff_X_pow_self, PowerSeries.coeff_X_pow_mul'] at hc
    simp [not_le_of_gt hlt] at hc
  have h_prod_unit : ∀ (s : Finset (Fin n)),
      IsUnit (∏ j ∈ s, (u j).val) :=
    fun s => by simp
  have h_tail_le : ∀ i : Fin n, tail ν i ≤ tail μ i := by
    intro i
    have hd := hdet i Subtype.val Subtype.val_injective
    have htri : (A.submatrix (fun j : Set.Ici i => j.val) Subtype.val).BlockTriangular
        OrderDual.toDual := by
      intro x y hxy
      exact hlow x.val y.val (by exact hxy)
    rw [Matrix.det_of_isLowerTriangular _ (by intro x y hxy; exact hlow x.val y.val hxy)] at hd
    have hprod_eq :
        ∏ x : Set.Ici i, A x.val x.val =
          PowerSeries.X ^ tail μ i * ∏ x ∈ Finset.Ici i, (u x).val := by
      have h1 : ∏ x : Set.Ici i, A x.val x.val = ∏ x ∈ Finset.Ici i, A x x := by
        refine (Finset.prod_subtype (Finset.Ici i) (p := fun x => i ≤ x)
          (fun x => by simp) (fun x => A x x)).symm
      rw [h1]
      simp_rw [hdiag]
      rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
    simp only [Matrix.submatrix_apply] at hd
    rw [hprod_eq] at hd
    have hu_unit : IsUnit (∏ x ∈ Finset.Ici i, (u x).val) := h_prod_unit _
    have hd' : (PowerSeries.X : PowerSeries k) ^ tail ν i ∣ PowerSeries.X ^ tail μ i := by
      rcases hu_unit with ⟨w, hw⟩
      rw [← hw] at hd
      exact (w.dvd_mul_right (a := PowerSeries.X ^ tail ν i)
        (b := PowerSeries.X ^ tail μ i)).mp (by simpa [mul_comm] using hd)
    exact hX_dvd_le hd'
  have h_tail_eq : ∀ i : Fin n, tail μ i = tail ν i := by
    have h_eq := Finset.sum_eq_sum_iff_of_le (s := Finset.univ)
      (f := fun i => tail ν i) (g := fun i => tail μ i)
      (fun i _ => h_tail_le i)
    have hsum_eq : ∑ i : Fin n, tail ν i = ∑ i : Fin n, tail μ i :=
      le_antisymm (Finset.sum_le_sum fun i _ => h_tail_le i) hsum
    intro i
    exact (h_eq.mp hsum_eq i (Finset.mem_univ i)).symm
  have hμν : μ = ν := by
    funext i
    have hsplit : ∀ (v : Fin n → ℕ),
        tail v i = v i + ∑ j ∈ Finset.Ioi i, v j := by
      intro v
      change ∑ j ∈ Finset.Ici i, v j = v i + ∑ j ∈ Finset.Ioi i, v j
      have hsub : Finset.Ici i = insert i (Finset.Ioi i) := by
        ext j; simp [le_iff_eq_or_lt]
      rw [hsub, Finset.sum_insert (by simp)]
    have h1 := hsplit μ
    have h2 := hsplit ν
    have hi_eq := h_tail_eq i
    by_cases hlt : i.val + 1 < n
    · let i' : Fin n := ⟨i.val + 1, hlt⟩
      have hioi : Finset.Ioi i = Finset.Ici i' := by
        ext j
        simp only [Finset.mem_Ioi, Finset.mem_Ici, i', Fin.lt_def, Fin.le_def]
        omega
      have hi'_eq := h_tail_eq i'
      change ∑ j ∈ Finset.Ici i', μ j = ∑ j ∈ Finset.Ici i', ν j at hi'_eq
      rw [hioi] at h1 h2
      omega
    · have hioi : Finset.Ioi i = ∅ := by
        ext j
        simp only [Finset.mem_Ioi, Finset.notMem_empty, iff_false, not_lt, Fin.le_def]
        omega
      rw [hioi, Finset.sum_empty] at h1 h2
      omega
  refine ⟨hμν, ?_⟩
  subst hμν
  have h_dvd : ∀ i j : Fin n, PowerSeries.X ^ μ i ∣ A i j := by
    intro i j
    rcases lt_trichotomy i j with hij | rfl | hji
    · rw [hlow i j hij]; exact dvd_zero _
    · rw [hdiag i]; exact dvd_mul_right _ _
    · let c : Set.Ici i → Fin n := fun x => if x.val = i then j else x.val
      have hc_inj : Function.Injective c := by
        intro x y hxy
        dsimp [c] at hxy
        by_cases hx : x.val = i <;> by_cases hy : y.val = i
        · exact Subtype.ext (hx.trans hy.symm)
        · simp [hx, hy] at hxy
          have : i ≤ y.val := y.property
          rw [← hxy] at this
          exact absurd this (not_le_of_gt hji)
        · simp [hx, hy] at hxy
          have : i ≤ x.val := x.property
          rw [hxy] at this
          exact absurd this (not_le_of_gt hji)
        · simp [hx, hy] at hxy
          exact Subtype.ext hxy
      have hd := hdet i c hc_inj
      let B := A.submatrix (fun x : Set.Ici i => x.val) c
      have hB_low : ∀ x y : Set.Ici i, x < y → B x y = 0 := by
        intro x y hxy
        have hy_ne : y.val ≠ i := by
          intro hy
          have : i ≤ x.val := x.property
          have : x.val < y.val := hxy
          omega
        change A x.val (if y.val = i then j else y.val) = 0
        simp [hy_ne]
        exact hlow x.val y.val hxy
      rw [Matrix.det_of_isLowerTriangular _ hB_low] at hd
      let i₀ : Set.Ici i := ⟨i, le_refl i⟩
      rw [← Finset.mul_prod_erase Finset.univ (fun x => B x x) (Finset.mem_univ i₀)] at hd
      have hBi₀ : B i₀ i₀ = A i j := by
        simp [B, c, i₀]
      rw [hBi₀] at hd
      have hrest_eq :
          ∏ x ∈ Finset.univ.erase i₀, B x x =
            PowerSeries.X ^ (∑ x ∈ Finset.Ioi i, μ x) * ∏ x ∈ Finset.Ioi i, (u x).val := by
        have hB_diag : ∀ x ∈ Finset.univ.erase i₀, B x x = A x.val x.val := by
          intro x hx
          have hx_ne : x.val ≠ i := by
            intro hxi
            exact (Finset.mem_erase.mp hx).1 (Subtype.ext hxi)
          simp [B, c, hx_ne]
        rw [Finset.prod_congr rfl hB_diag]
        have hsub :
            ∏ x ∈ Finset.univ.erase i₀, A x.val x.val = ∏ x ∈ Finset.Ioi i, A x x := by
          refine Finset.prod_bij (fun x _ => x.val) ?_ ?_ ?_ ?_
          · intro x hx
            have hx_ne : x.val ≠ i := fun h => (Finset.mem_erase.mp hx).1 (Subtype.ext h)
            exact Finset.mem_Ioi.mpr (lt_of_le_of_ne x.property (Ne.symm hx_ne))
          · intro x _ y _ hxy; exact Subtype.ext hxy
          · intro y hy
            have hiy : i < y := Finset.mem_Ioi.mp hy
            refine ⟨⟨y, le_of_lt hiy⟩, Finset.mem_erase.mpr ?_, rfl⟩
            exact ⟨fun h => ne_of_gt hiy (congrArg Subtype.val h), Finset.mem_univ _⟩
          · intro x _; rfl
        rw [hsub]
        simp_rw [hdiag]
        rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
      rw [hrest_eq] at hd
      have htail_split : tail μ i = μ i + ∑ x ∈ Finset.Ioi i, μ x := by
        change ∑ x ∈ Finset.Ici i, μ x = μ i + ∑ x ∈ Finset.Ioi i, μ x
        have hsub : Finset.Ici i = insert i (Finset.Ioi i) := by
          ext x; simp [le_iff_eq_or_lt]
        rw [hsub, Finset.sum_insert (by simp)]
      rw [htail_split, pow_add] at hd
      have hu_unit : IsUnit (∏ x ∈ Finset.Ioi i, (u x).val) := h_prod_unit _
      have hd' :
          PowerSeries.X ^ μ i * PowerSeries.X ^ (∑ x ∈ Finset.Ioi i, μ x) ∣
            A i j * PowerSeries.X ^ (∑ x ∈ Finset.Ioi i, μ x) := by
        rcases hu_unit with ⟨w, hw⟩
        rw [← hw] at hd
        have hd2 :
            PowerSeries.X ^ μ i * PowerSeries.X ^ (∑ x ∈ Finset.Ioi i, μ x) ∣
              (A i j * PowerSeries.X ^ (∑ x ∈ Finset.Ioi i, μ x)) * w.val := by
          simpa [mul_assoc] using hd
        exact (w.dvd_mul_right).mp (by simpa [mul_comm] using hd2)
      rcases hd' with ⟨q, hq⟩
      have hXpow_ne : (PowerSeries.X : PowerSeries k) ^ (∑ x ∈ Finset.Ioi i, μ x) ≠ 0 :=
        pow_ne_zero _ PowerSeries.X_ne_zero
      refine ⟨q, ?_⟩
      apply mul_right_cancel₀ hXpow_ne
      calc
        A i j * PowerSeries.X ^ (∑ x ∈ Finset.Ioi i, μ x)
            = PowerSeries.X ^ μ i * PowerSeries.X ^ (∑ x ∈ Finset.Ioi i, μ x) * q := hq
        _ = PowerSeries.X ^ μ i * q * PowerSeries.X ^ (∑ x ∈ Finset.Ioi i, μ x) := by ring
  choose B0 hB using h_dvd
  let B : Matrix (Fin n) (Fin n) (PowerSeries k) := Matrix.of B0
  have hAB : A = Matrix.diagonal (fun i => PowerSeries.X ^ μ i) * B := by
    ext i j
    simp [Matrix.diagonal_mul, B, hB i j]
  have hX_ne : ∀ i : Fin n, (PowerSeries.X : PowerSeries k) ^ μ i ≠ 0 :=
    fun i => pow_ne_zero _ PowerSeries.X_ne_zero
  have hB_low : ∀ i j : Fin n, i < j → B i j = 0 := by
    intro i j hij
    have h0 : PowerSeries.X ^ μ i * B i j = 0 := by
      simpa [B, ← hB i j] using hlow i j hij
    exact (mul_eq_zero.mp h0).resolve_left (hX_ne i)
  have hB_diag : ∀ i : Fin n, B i i = (u i).val := by
    intro i
    apply mul_left_cancel₀ (hX_ne i)
    simpa [B, ← hB i i] using hdiag i
  have hB_unit : IsUnit B := by
    rw [Matrix.isUnit_iff_isUnit_det]
    rw [Matrix.det_of_isLowerTriangular _ hB_low]
    simp_rw [hB_diag]
    exact h_prod_unit Finset.univ
  rcases hB_unit with ⟨h, hh⟩
  exact ⟨h, by rw [hh, hAB]⟩
