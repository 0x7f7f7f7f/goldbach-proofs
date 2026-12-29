import Mathlib

namespace Conjectures.Liuxiv.DvrSmithCartanUniqueProof

private lemma not_isUnit_of_irreducible {O : Type} [CommRing O] [IsDomain O]
    {π : O} (hπ : Irreducible π) : ¬ IsUnit π :=
  hπ.not_isUnit

private lemma dvr_dvd_of_not_isUnit {O : Type} [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] {π : O} (hπ : Irreducible π) {x : O} (hx : ¬ IsUnit x) :
    π ∣ x := by
  by_cases hx0 : x = 0
  · subst hx0; exact dvd_zero π
  · obtain ⟨k, u, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hx0 hπ
    cases k with
    | zero =>
      exfalso
      apply hx
      simpa using u.isUnit
    | succ m =>
      refine ⟨(u : O) * π ^ m, ?_⟩
      rw [pow_succ]
      ring

private lemma zpow_eq_iff_of_irreducible {O : Type} [CommRing O] [IsDomain O]
    {π : O} (hπ : Irreducible π) {s₁ s₂ : ℤ} {u : Oˣ} {x : O}
    (h : algebraMap O (FractionRing O) π ^ s₁ * algebraMap O (FractionRing O) u.val =
      algebraMap O (FractionRing O) π ^ s₂ * algebraMap O (FractionRing O) x) :
    s₂ ≤ s₁ := by
  by_contra hlt
  push Not at hlt
  let ι := algebraMap O (FractionRing O)
  have hπ0 : ι π ≠ 0 := by
    intro h0
    have := (IsFractionRing.injective O (FractionRing O)) (by simpa [ι] using h0)
    exact hπ.ne_zero this
  let m : ℕ := (s₂ - s₁).toNat
  have hm_pos : 0 < m := by omega
  have hm_eq : (m : ℤ) = s₂ - s₁ := Int.toNat_of_nonneg (by omega)
  have hpow : ι π ^ s₂ = ι π ^ s₁ * ι π ^ (m : ℤ) := by
    rw [← zpow_add₀ hπ0]
    congr 1
    omega
  rw [hpow, mul_assoc] at h
  have hcancel : ι u.val = ι π ^ (m : ℤ) * ι x := mul_left_cancel₀ (zpow_ne_zero s₁ hπ0) h
  have hcast : ι π ^ (m : ℤ) * ι x = ι (π ^ m * x) := by
    rw [zpow_natCast, map_mul, map_pow]
  rw [hcast] at hcancel
  have hO : (u : O) = π ^ m * x := IsFractionRing.injective O (FractionRing O) hcancel
  have hdvd : π ∣ (u : O) := by
    cases hm_c : m with
    | zero => omega
    | succ m' =>
      refine ⟨π ^ m' * x, ?_⟩
      rw [hO, hm_c, pow_succ]
      ring
  exact hπ.not_isUnit (isUnit_of_dvd_unit hdvd u.isUnit)

private lemma minor_mul_left_divisible {O : Type} [CommRing O] [IsDomain O]
    {n k : ℕ} (A : Matrix (Fin n) (Fin n) O) (M : Matrix (Fin n) (Fin n) (FractionRing O))
    (c : FractionRing O)
    (hM : ∀ a b : Fin k ↪ Fin n, ∃ x : O, (M.submatrix a b).det = c * algebraMap O (FractionRing O) x) :
    ∀ a b : Fin k ↪ Fin n,
      ∃ x : O, ((A.map (algebraMap O (FractionRing O)) * M).submatrix a b).det =
        c * algebraMap O (FractionRing O) x := by
  intro a b
  let ι := algebraMap O (FractionRing O)
  let B : Matrix (Fin k) (Fin k) (FractionRing O) := (A.map ι * M).submatrix a b
  -- Expand det B using row permutations on M
  have hdet : B.det = ∑ f : Fin k → Fin n,
      (∏ i : Fin k, ι (A (a i) (f i))) * (Matrix.of fun i j : Fin k => M (f i) (b j)).det := by
    rw [← Matrix.det_transpose, Matrix.det_apply]
    have hterm : ∀ σ : Equiv.Perm (Fin k),
        ∏ i : Fin k, B.transpose (σ i) i =
          ∑ f : Fin k → Fin n, ∏ i : Fin k, (ι (A (a i) (f i)) * M (f i) (b (σ i))) := by
      intro σ
      have h1 : ∀ i : Fin k, B.transpose (σ i) i = ∑ r : Fin n, ι (A (a i) r) * M r (b (σ i)) := by
        intro i
        simp [B, Matrix.mul_apply, ι]
      simp_rw [h1]
      exact Fintype.prod_sum (fun i r => ι (A (a i) r) * M r (b (σ i)))
    simp_rw [hterm, Finset.smul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [← Matrix.det_transpose, Matrix.det_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    simp_rw [Finset.prod_mul_distrib]
    simp only [Matrix.transpose_apply, Matrix.of_apply, Units.smul_def, zsmul_eq_mul]
    ring
  have hterm_div : ∀ f : Fin k → Fin n,
      ∃ x : O, (∏ i : Fin k, ι (A (a i) (f i))) * (Matrix.of fun i j : Fin k => M (f i) (b j)).det =
        c * ι x := by
    intro f
    by_cases hf : Function.Injective f
    · let ef : Fin k ↪ Fin n := ⟨f, hf⟩
      obtain ⟨x, hx⟩ := hM ef b
      have hsub : (Matrix.of fun i j : Fin k => M (f i) (b j)) = M.submatrix ef b := rfl
      rw [hsub, hx]
      refine ⟨(∏ i : Fin k, A (a i) (f i)) * x, ?_⟩
      rw [map_mul, map_prod]
      ring
    · rw [Function.Injective] at hf
      push Not at hf
      obtain ⟨i₁, i₂, hfeq, hine⟩ := hf
      have hzero : (Matrix.of fun i j : Fin k => M (f i) (b j)).det = 0 :=
        Matrix.det_zero_of_row_eq hine (by ext j; simp [hfeq])
      rw [hzero, mul_zero]
      exact ⟨0, by simp⟩
  choose xf hxf using hterm_div
  refine ⟨∑ f : Fin k → Fin n, xf f, ?_⟩
  rw [hdet, map_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun f _ => hxf f

private lemma minor_mul_right_divisible {O : Type} [CommRing O] [IsDomain O]
    {n k : ℕ} (M : Matrix (Fin n) (Fin n) (FractionRing O)) (A : Matrix (Fin n) (Fin n) O)
    (c : FractionRing O)
    (hM : ∀ a b : Fin k ↪ Fin n, ∃ x : O, (M.submatrix a b).det = c * algebraMap O (FractionRing O) x) :
    ∀ a b : Fin k ↪ Fin n,
      ∃ x : O, ((M * A.map (algebraMap O (FractionRing O))).submatrix a b).det =
        c * algebraMap O (FractionRing O) x := by
  intro a b
  have hMT : ∀ a' b' : Fin k ↪ Fin n,
      ∃ x : O, (M.transpose.submatrix a' b').det = c * algebraMap O (FractionRing O) x := by
    intro a' b'
    have h1 : (M.transpose.submatrix a' b').det = (M.submatrix b' a').det := by
      rw [← Matrix.det_transpose]
      rfl
    rw [h1]
    exact hM b' a'
  obtain ⟨x, hx⟩ := minor_mul_left_divisible A.transpose M.transpose c hMT b a
  refine ⟨x, ?_⟩
  have h1 : ((M * A.map (algebraMap O (FractionRing O))).submatrix a b).det =
      ((A.transpose.map (algebraMap O (FractionRing O)) * M.transpose).submatrix b a).det := by
    rw [← Matrix.det_transpose]
    congr 1
    ext i j
    simp [Matrix.mul_apply, mul_comm]
  rw [h1, hx]

private lemma prod_zpow_eq {α F : Type*} [Field F] {a : F} (ha : a ≠ 0)
    (s : Finset α) (f : α → ℤ) :
    ∏ i ∈ s, a ^ f i = a ^ (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x t hx ih =>
    rw [Finset.prod_insert hx, Finset.sum_insert hx, ih, zpow_add₀ ha]

private lemma sum_sdiff_add_inter {α : Type*} [DecidableEq α] (A B : Finset α) (f : α → ℤ) :
    ∑ x ∈ A \ B, f x + ∑ x ∈ A ∩ B, f x = ∑ x ∈ A, f x := by
  rw [← Finset.sum_union (Finset.disjoint_sdiff_inter A B), Finset.sdiff_union_inter]

private lemma sum_tail_le_of_antitone {n k : ℕ} (hk : k ≤ n) (lam : Fin n → ℤ)
    (hanti : Antitone lam) (a : Fin k ↪ Fin n) :
    (∑ i : Fin n, if n - k ≤ i.val then lam i else 0) ≤ ∑ i : Fin k, lam (a i) := by
  let S : Finset (Fin n) := Finset.univ.image a
  let T : Finset (Fin n) := Finset.univ.filter fun i : Fin n => n - k ≤ i.val
  have hS_sum : ∑ i : Fin k, lam (a i) = ∑ j ∈ S, lam j :=
    (Finset.sum_image (fun x _ y _ h => a.injective h)).symm
  have hT_sum : (∑ i : Fin n, if n - k ≤ i.val then lam i else 0) = ∑ j ∈ T, lam j := by
    rw [Finset.sum_filter]
  rw [hS_sum, hT_sum]
  have hS_card : S.card = k := by
    rw [Finset.card_image_of_injective _ a.injective, Finset.card_univ, Fintype.card_fin]
  have hT_card : T.card = k := by
    let e : Fin k ↪ Fin n :=
      ⟨fun i => ⟨n - k + i.val, by omega⟩, fun i j h => by
        have hv : n - k + i.val = n - k + j.val := congr_arg Fin.val h
        exact Fin.ext (by omega)⟩
    have hT_eq : T = Finset.univ.image e := by
      ext j
      simp only [T, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, e]
      constructor
      · intro hj
        refine ⟨⟨j.val - (n - k), by omega⟩, Fin.ext (by change n - k + (j.val - (n - k)) = j.val; omega)⟩
      · rintro ⟨i, rfl⟩; change n - k ≤ n - k + i.val; omega
    rw [hT_eq, Finset.card_image_of_injective _ e.injective, Finset.card_univ, Fintype.card_fin]
  rcases Nat.eq_zero_or_pos k with rfl | hkpos
  · have hS0 : S = ∅ := Finset.card_eq_zero.mp hS_card
    have hT0 : T = ∅ := Finset.card_eq_zero.mp hT_card
    simp [hS0, hT0]
  · let pivot : Fin n := ⟨n - k, by omega⟩
    have hST_card : (S \ T).card = (T \ S).card := by
      have h1 : (S \ T).card + (S ∩ T).card = S.card := Finset.card_sdiff_add_card_inter S T
      have h2 : (T \ S).card + (S ∩ T).card = T.card := by
        rw [Finset.inter_comm]; exact Finset.card_sdiff_add_card_inter T S
      omega
    have h1 : ∑ j ∈ T \ S, lam j ≤ ∑ _j ∈ T \ S, lam pivot := by
      refine Finset.sum_le_sum fun j hj => ?_
      have hjT : n - k ≤ j.val := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hj).1).2
      exact hanti (show pivot ≤ j from hjT)
    have h2 : ∑ _j ∈ S \ T, lam pivot ≤ ∑ j ∈ S \ T, lam j := by
      refine Finset.sum_le_sum fun j hj => ?_
      have hjnotT : ¬ (n - k ≤ j.val) := by
        intro h
        exact (Finset.mem_sdiff.mp hj).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      have hle : j ≤ pivot := by change j.val ≤ n - k; omega
      exact hanti hle
    have hconst : ∑ _j ∈ T \ S, lam pivot = ∑ _j ∈ S \ T, lam pivot := by
      simp [Finset.sum_const, hST_card]
    have hdiff : ∑ j ∈ T \ S, lam j ≤ ∑ j ∈ S \ T, lam j := by
      linarith
    have hTsplit : ∑ j ∈ T, lam j = ∑ j ∈ T \ S, lam j + ∑ j ∈ S ∩ T, lam j := by
      rw [Finset.inter_comm]
      exact (sum_sdiff_add_inter T S lam).symm
    have hSsplit : ∑ j ∈ S, lam j = ∑ j ∈ S \ T, lam j + ∑ j ∈ S ∩ T, lam j :=
      (sum_sdiff_add_inter S T lam).symm
    linarith

private lemma main_proof (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    (π : O) (hπ : Irreducible π)
    (n : ℕ) (g : Matrix.GeneralLinearGroup (Fin n) (FractionRing O)) :
    let F := FractionRing O
    let ι := algebraMap O F
    let form := fun lam : Fin n → ℤ => Antitone lam ∧
      ∃ U V : Matrix.GeneralLinearGroup (Fin n) O,
        g.val = U.val.map ι * Matrix.diagonal (fun i => ι π ^ lam i) * V.val.map ι
    let minimum := fun (k : ℕ) (s : ℤ) =>
      let d := fun a b : Fin k ↪ Fin n => (g.val.submatrix a b).det
      (∀ a b, ∃ x : O, d a b = ι π ^ s * ι x) ∧
      ∃ a b, ∃ x : Oˣ, d a b = ι π ^ s * ι x.val
    ∀ lam, form lam →
      (∀ k : ℕ, k ≤ n → ∀ s, minimum k s ↔
        s = ∑ i : Fin n, if n - k ≤ i.val then lam i else 0) ∧
      ∀ ν, form ν → ν = lam := by
  intro F ι form minimum
  have hπ0 : ι π ≠ 0 := by
    intro h0
    exact hπ.ne_zero (IsFractionRing.injective O F (by simpa [ι] using h0))
  -- Core characterization: for ANY lam satisfying form lam and ANY k ≤ n, minimum k (tailSum lam k) holds
  have hmin_of_form : ∀ (lam : Fin n → ℤ), form lam → ∀ (k : ℕ), k ≤ n →
      minimum k (∑ i : Fin n, if n - k ≤ i.val then lam i else 0) := by
    rintro lam ⟨hanti, U, V, hg_eq⟩ k hk
    let s₀ : ℤ := ∑ i : Fin n, if n - k ≤ i.val then lam i else 0
    let D : Matrix (Fin n) (Fin n) F := Matrix.diagonal (fun i => ι π ^ lam i)
    -- Step 1: Every k × k minor of D is divisible by ι π ^ s₀
    have hD_minors : ∀ a b : Fin k ↪ Fin n, ∃ x : O, (D.submatrix a b).det = ι π ^ s₀ * ι x := by
      intro a b
      by_cases hab : ∀ i : Fin k, ∃ j : Fin k, a i = b j
      · -- Every entry D (a i) (b j) is 0 unless a i = b j; expand det
        -- Better: directly via Matrix.det_apply on D.submatrix a b!
        have hdet : (D.submatrix a b).det =
            ∑ σ : Equiv.Perm (Fin k),
              Equiv.Perm.sign σ • ∏ i : Fin k, D (a (σ i)) (b i) := Matrix.det_apply _
        have hterm : ∀ σ : Equiv.Perm (Fin k),
            ∃ x : O, Equiv.Perm.sign σ • ∏ i : Fin k, D (a (σ i)) (b i) = ι π ^ s₀ * ι x := by
          intro σ
          by_cases hmatch : ∀ i : Fin k, a (σ i) = b i
          · have hprod : (∏ i : Fin k, D (a (σ i)) (b i)) = ι π ^ (∑ i : Fin k, lam (b i)) := by
              have h1 : ∀ i : Fin k, D (a (σ i)) (b i) = ι π ^ lam (b i) := fun i => by
                simp [D, hmatch i]
              simp_rw [h1]
              exact prod_zpow_eq hπ0 Finset.univ (fun i => lam (b i))
            have hle : s₀ ≤ ∑ i : Fin k, lam (b i) := sum_tail_le_of_antitone hk lam hanti b
            let m : ℕ := (∑ i : Fin k, lam (b i) - s₀).toNat
            have hm : (m : ℤ) = ∑ i : Fin k, lam (b i) - s₀ := Int.toNat_of_nonneg (by omega)
            refine ⟨(Equiv.Perm.sign σ : ℤ) • π ^ m, ?_⟩
            rw [hprod]
            have hpow : ι π ^ (∑ i : Fin k, lam (b i)) = ι π ^ s₀ * ι (π ^ m) := by
              rw [map_pow, ← zpow_natCast, ← zpow_add₀ hπ0]
              congr 1; omega
            rw [hpow, Units.smul_def, zsmul_eq_mul, zsmul_eq_mul, map_mul, map_intCast]
            ring
          · push Not at hmatch
            obtain ⟨i₀, hi₀⟩ := hmatch
            have hprod0 : ∏ i : Fin k, D (a (σ i)) (b i) = 0 :=
              Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [D, Matrix.diagonal_apply_ne _ hi₀])
            rw [hprod0, Units.smul_def, zsmul_zero]
            exact ⟨0, by simp⟩
        choose xs hxs using hterm
        refine ⟨∑ σ : Equiv.Perm (Fin k), xs σ, ?_⟩
        rw [hdet, map_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun σ _ => hxs σ
      · push Not at hab
        obtain ⟨i₀, hi₀⟩ := hab
        have hzero : (D.submatrix a b).det = 0 := by
          apply Matrix.det_eq_zero_of_row_eq_zero i₀
          intro j
          simp [D, Matrix.diagonal_apply_ne _ (hi₀ j)]
        rw [hzero]
        exact ⟨0, by simp⟩
    -- Transfer divisibility through U and V to g = U * D * V
    have hUD_minors := minor_mul_left_divisible U.val D (ι π ^ s₀) hD_minors
    have hg_minors : ∀ a b : Fin k ↪ Fin n, ∃ x : O, (g.val.submatrix a b).det = ι π ^ s₀ * ι x := by
      rw [hg_eq]
      exact minor_mul_right_divisible (U.val.map ι * D) V.val (ι π ^ s₀) hUD_minors
    refine ⟨hg_minors, ?_⟩
    -- Step 2: By contradiction, some k × k minor has a unit factor
    by_contra hno_unit
    push Not at hno_unit
    have hg_div1 : ∀ a b : Fin k ↪ Fin n,
        ∃ y : O, (g.val.submatrix a b).det = ι π ^ (s₀ + 1) * ι y := by
      intro a b
      obtain ⟨x, hx⟩ := hg_minors a b
      have hnotu : ¬ IsUnit x := by
        intro hu
        obtain ⟨u, rfl⟩ := hu
        exact hno_unit a b u hx
      obtain ⟨y, rfl⟩ := dvr_dvd_of_not_isUnit hπ hnotu
      refine ⟨y, ?_⟩
      rw [hx, map_mul, zpow_add₀ hπ0, zpow_one]
      ring
    -- Recover D = (U⁻¹).map ι * g.val * (V⁻¹).map ι
    have hD_eq : D = (U⁻¹).val.map ι * g.val * (V⁻¹).val.map ι := by
      have hUinv : (U⁻¹).val.map ι * U.val.map ι = 1 := by
        rw [← Matrix.map_mul]
        have : (U⁻¹).val * U.val = 1 := by
          change (U⁻¹ * U).val = 1; simp
        rw [this, Matrix.map_one ι (map_zero ι) (map_one ι)]
      have hVinv : V.val.map ι * (V⁻¹).val.map ι = 1 := by
        rw [← Matrix.map_mul]
        have : V.val * (V⁻¹).val = 1 := by
          change (V * V⁻¹).val = 1; simp
        rw [this, Matrix.map_one ι (map_zero ι) (map_one ι)]
      calc D = 1 * D * 1 := by simp
        _ = ((U⁻¹).val.map ι * U.val.map ι) * D * (V.val.map ι * (V⁻¹).val.map ι) := by
          rw [hUinv, hVinv]
        _ = (U⁻¹).val.map ι * (U.val.map ι * D * V.val.map ι) * (V⁻¹).val.map ι := by
          simp only [Matrix.mul_assoc]
        _ = (U⁻¹).val.map ι * g.val * (V⁻¹).val.map ι := by rw [← hg_eq]
    have hUg_div1 := minor_mul_left_divisible (U⁻¹).val g.val (ι π ^ (s₀ + 1)) hg_div1
    have hD_div1 := minor_mul_right_divisible ((U⁻¹).val.map ι * g.val) (V⁻¹).val (ι π ^ (s₀ + 1)) hUg_div1
    rw [← hD_eq] at hD_div1
    -- Evaluate at the tail embedding e : Fin k ↪ Fin n
    let e : Fin k ↪ Fin n :=
      ⟨fun i => ⟨n - k + i.val, by omega⟩, fun i j h => by
        have hv : n - k + i.val = n - k + j.val := congr_arg Fin.val h
        exact Fin.ext (by omega)⟩
    obtain ⟨y, hy⟩ := hD_div1 e e
    have hD_ee : (D.submatrix e e).det = ι π ^ s₀ := by
      have hsub : D.submatrix e e = Matrix.diagonal (fun i : Fin k => ι π ^ lam (e i)) := by
        ext i j
        simp only [Matrix.submatrix_apply, D, Matrix.diagonal_apply]
        by_cases hij : i = j
        · subst hij; simp
        · have hne : e i ≠ e j := fun h => hij (e.injective h)
          simp [hij, hne]
      rw [hsub, Matrix.det_diagonal, prod_zpow_eq hπ0 Finset.univ (fun i => lam (e i))]
      congr 1
      -- Show ∑ i : Fin k, lam (e i) = s₀
      have hT : (Finset.univ.filter fun j : Fin n => n - k ≤ j.val) = Finset.univ.image e := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, e]
        constructor
        · intro hj; exact ⟨⟨j.val - (n - k), by omega⟩, Fin.ext (by change n - k + (j.val - (n - k)) = j.val; omega)⟩
        · rintro ⟨i, rfl⟩; change n - k ≤ n - k + i.val; omega
      dsimp only [s₀]
      rw [← Finset.sum_filter, hT, Finset.sum_image (fun x _ y _ h => e.injective h)]
    rw [hD_ee] at hy
    have hle := zpow_eq_iff_of_irreducible hπ (u := 1) (by simpa using hy)
    omega
  -- Now prove both parts of the theorem for any lam with form lam
  intro lam hlam
  have hiff : ∀ k : ℕ, k ≤ n → ∀ s : ℤ, minimum k s ↔
      s = ∑ i : Fin n, if n - k ≤ i.val then lam i else 0 := by
    intro k hk s
    have h0 := hmin_of_form lam hlam k hk
    constructor
    · intro hs
      obtain ⟨hs_all, a₁, b₁, u₁, hu₁⟩ := hs
      obtain ⟨h0_all, a₀, b₀, u₀, hu₀⟩ := h0
      obtain ⟨x₁, hx₁⟩ := h0_all a₁ b₁
      obtain ⟨x₀, hx₀⟩ := hs_all a₀ b₀
      have hle1 : (∑ i : Fin n, if n - k ≤ i.val then lam i else 0) ≤ s :=
        zpow_eq_iff_of_irreducible hπ (hu₁.symm.trans hx₁)
      have hle2 : s ≤ ∑ i : Fin n, if n - k ≤ i.val then lam i else 0 :=
        zpow_eq_iff_of_irreducible hπ (hu₀.symm.trans hx₀)
      omega
    · rintro rfl
      exact h0
  refine ⟨hiff, ?_⟩
  intro ν hν
  have hsums : ∀ k : ℕ, k ≤ n →
      (∑ i : Fin n, if n - k ≤ i.val then ν i else 0) =
      (∑ i : Fin n, if n - k ≤ i.val then lam i else 0) := by
    intro k hk
    exact (hiff k hk _).mp (hmin_of_form ν hν k hk)
  funext j
  have h1 := hsums (n - j.val) (by omega)
  have h2 := hsums (n - j.val - 1) (by omega)
  have hsplit : ∀ f : Fin n → ℤ,
      (∑ i : Fin n, if n - (n - j.val) ≤ i.val then f i else 0) =
      f j + ∑ i : Fin n, if n - (n - j.val - 1) ≤ i.val then f i else 0 := by
    intro f
    have hle1 : n - (n - j.val) = j.val := by omega
    have hle2 : n - (n - j.val - 1) = j.val + 1 := by omega
    rw [hle1, hle2]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
    simp only [le_refl, ↓reduceIte]
    congr 1
    have hj_not : ¬ (j.val + 1 ≤ j.val) := by omega
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
    simp only [hj_not, ↓reduceIte, zero_add]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hne : i.val ≠ j.val := fun h => (Finset.ne_of_mem_erase hi) (Fin.ext h)
    by_cases hji : j.val ≤ i.val
    · have hji1 : j.val + 1 ≤ i.val := by omega
      simp [hji, hji1]
    · have hji1 : ¬ (j.val + 1 ≤ i.val) := by omega
      simp [hji, hji1]
  rw [hsplit ν, hsplit lam, h2] at h1
  omega

end Conjectures.Liuxiv.DvrSmithCartanUniqueProof

theorem Conjectures.Liuxiv.DvrSmithCartanUnique : (∀ (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  (π : O), Irreducible π →
  let F := FractionRing O
  let ι := algebraMap O F
  ∀ (n : ℕ) (g : Matrix.GeneralLinearGroup (Fin n) F),
    let form := fun lam : Fin n → ℤ => Antitone lam ∧
      ∃ U V : Matrix.GeneralLinearGroup (Fin n) O,
        g.val = U.val.map ι * Matrix.diagonal (fun i => ι π ^ lam i) * V.val.map ι
    let minimum := fun (k : ℕ) (s : ℤ) =>
      let d := fun a b : Fin k ↪ Fin n => (g.val.submatrix a b).det
      (∀ a b, ∃ x : O, d a b = ι π ^ s * ι x) ∧
      ∃ a b, ∃ x : Oˣ, d a b = ι π ^ s * ι x.val
    ∀ lam, form lam →
      (∀ k : ℕ, k ≤ n → ∀ s, minimum k s ↔
        s = ∑ i : Fin n, if n - k ≤ i.val then lam i else 0) ∧
      ∀ ν, form ν → ν = lam) :=
  fun O _ _ _ π hπ n g =>
    Conjectures.Liuxiv.DvrSmithCartanUniqueProof.main_proof O π hπ n g
