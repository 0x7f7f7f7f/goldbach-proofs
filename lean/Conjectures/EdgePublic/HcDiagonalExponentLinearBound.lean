import Mathlib

theorem hc412b_triple_bound (F : Type*) [NontriviallyNormedField F]
    (n : ℕ) (X Y Z : Matrix (Fin n) (Fin n) F) (D E : ℝ)
    (hD : 0 ≤ D) (hE : 0 ≤ E)
    (hX : ∀ i j, ‖X i j‖ ≤ D) (hY : ∀ i j, ‖Y i j‖ ≤ E)
    (hZ : ∀ i j, ‖Z i j‖ ≤ D) (i j : Fin n) :
    ‖(X * Y * Z) i j‖ ≤ (n : ℝ) ^ 2 * D * E * D := by
  have hterm : ∀ l m : Fin n, ‖X i l * Y l m * Z m j‖ ≤ D * E * D := by
    intro l m
    rw [norm_mul, norm_mul]
    have h1 : ‖X i l‖ * ‖Y l m‖ ≤ D * E :=
      mul_le_mul (hX i l) (hY l m) (norm_nonneg _) hD
    exact mul_le_mul h1 (hZ m j) (norm_nonneg _)
      (mul_nonneg hD hE)
  have hexp : (X * Y * Z) i j =
      ∑ m, ∑ l, X i l * Y l m * Z m j := by
    simp [Matrix.mul_apply, Finset.sum_mul, mul_assoc]
  rw [hexp]
  calc ‖∑ m, ∑ l, X i l * Y l m * Z m j‖
      ≤ ∑ m, ‖∑ l, X i l * Y l m * Z m j‖ := norm_sum_le _ _
    _ ≤ ∑ m, ∑ l, ‖X i l * Y l m * Z m j‖ :=
        Finset.sum_le_sum fun m _ => norm_sum_le _ _
    _ ≤ ∑ m : Fin n, ∑ _l : Fin n, D * E * D :=
        Finset.sum_le_sum fun m _ =>
          Finset.sum_le_sum fun l _ => hterm l m
    _ = (n : ℝ) ^ 2 * D * E * D := by
        simp [Finset.sum_const, Finset.card_univ]
        ring

theorem hc412b_entry_bound (F : Type*) [NontriviallyNormedField F]
    (n : ℕ) (A : (Matrix (Fin n) (Fin n) F)ˣ)
    (K : Set (Matrix (Fin n) (Fin n) F)ˣ) (hK : IsCompact K) :
    ∃ D : ℝ, 1 ≤ D ∧
      (∀ u ∈ K, ∀ i j,
        ‖(u : Matrix (Fin n) (Fin n) F) i j‖ ≤ D ∧
        ‖(↑u⁻¹ : Matrix (Fin n) (Fin n) F) i j‖ ≤ D) ∧
      (∀ i j, ‖(A : Matrix (Fin n) (Fin n) F) i j‖ ≤ D ∧
        ‖(↑A⁻¹ : Matrix (Fin n) (Fin n) F) i j‖ ≤ D) := by
  have hcont_val : Continuous
      (fun u : (Matrix (Fin n) (Fin n) F)ˣ =>
        (u : Matrix (Fin n) (Fin n) F)) :=
    Units.continuous_val
  have hcont_inv : Continuous
      (fun u : (Matrix (Fin n) (Fin n) F)ˣ =>
        (↑u⁻¹ : Matrix (Fin n) (Fin n) F)) :=
    Units.continuous_val.comp continuous_inv
  have hex : ∀ i j : Fin n, ∃ C : ℝ, ∀ u ∈ K,
      ‖(u : Matrix (Fin n) (Fin n) F) i j‖ ≤ C ∧
      ‖(↑u⁻¹ : Matrix (Fin n) (Fin n) F) i j‖ ≤ C := by
    intro i j
    obtain ⟨C₁, hC₁⟩ := hK.exists_bound_of_continuousOn
      (f := fun u : (Matrix (Fin n) (Fin n) F)ˣ =>
        (u : Matrix (Fin n) (Fin n) F) i j)
      ((show Continuous (fun X : Matrix (Fin n) (Fin n) F => X i j) from
        (continuous_apply j).comp (continuous_apply i)).comp
        hcont_val).continuousOn
    obtain ⟨C₂, hC₂⟩ := hK.exists_bound_of_continuousOn
      (f := fun u : (Matrix (Fin n) (Fin n) F)ˣ =>
        (↑u⁻¹ : Matrix (Fin n) (Fin n) F) i j)
      ((show Continuous (fun X : Matrix (Fin n) (Fin n) F => X i j) from
        (continuous_apply j).comp (continuous_apply i)).comp
        hcont_inv).continuousOn
    exact ⟨|C₁| + |C₂|, fun u hu =>
      ⟨le_trans (hC₁ u hu) (le_trans (le_abs_self C₁)
          (by linarith [abs_nonneg C₂])),
       le_trans (hC₂ u hu) (le_trans (le_abs_self C₂)
          (by linarith [abs_nonneg C₁]))⟩⟩
  choose C hC using hex
  refine ⟨(∑ i, ∑ j, (|C i j| +
      ‖(A : Matrix (Fin n) (Fin n) F) i j‖ +
      ‖(↑A⁻¹ : Matrix (Fin n) (Fin n) F) i j‖)) + 1,
    by have hnn : (0 : ℝ) ≤ ∑ i, ∑ j, (|C i j| +
          ‖(A : Matrix (Fin n) (Fin n) F) i j‖ +
          ‖(↑A⁻¹ : Matrix (Fin n) (Fin n) F) i j‖) :=
        Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => by
          positivity
       linarith, ?_, ?_⟩
  · intro u hu i j
    have hsingle : |C i j| +
        ‖(A : Matrix (Fin n) (Fin n) F) i j‖ +
        ‖(↑A⁻¹ : Matrix (Fin n) (Fin n) F) i j‖ ≤
        ∑ i', ∑ j', (|C i' j'| +
          ‖(A : Matrix (Fin n) (Fin n) F) i' j'‖ +
          ‖(↑A⁻¹ : Matrix (Fin n) (Fin n) F) i' j'‖) := by
      apply le_trans _ (Finset.single_le_sum
        (f := fun i' => ∑ j', (|C i' j'| +
          ‖(A : Matrix (Fin n) (Fin n) F) i' j'‖ +
          ‖(↑A⁻¹ : Matrix (Fin n) (Fin n) F) i' j'‖))
        (fun i' _ => Finset.sum_nonneg fun j' _ => by positivity)
        (Finset.mem_univ i))
      exact Finset.single_le_sum
        (f := fun j' => |C i j'| +
          ‖(A : Matrix (Fin n) (Fin n) F) i j'‖ +
          ‖(↑A⁻¹ : Matrix (Fin n) (Fin n) F) i j'‖)
        (fun j' _ => by positivity) (Finset.mem_univ j)
    constructor
    · refine le_trans (hC i j u hu).1 ?_
      refine le_trans (le_abs_self (C i j)) ?_
      linarith [norm_nonneg ((A : Matrix (Fin n) (Fin n) F) i j),
        norm_nonneg ((↑A⁻¹ : Matrix (Fin n) (Fin n) F) i j)]
    · refine le_trans (hC i j u hu).2 ?_
      refine le_trans (le_abs_self (C i j)) ?_
      linarith [norm_nonneg ((A : Matrix (Fin n) (Fin n) F) i j),
        norm_nonneg ((↑A⁻¹ : Matrix (Fin n) (Fin n) F) i j)]
  · intro i j
    have hsingle : |C i j| +
        ‖(A : Matrix (Fin n) (Fin n) F) i j‖ +
        ‖(↑A⁻¹ : Matrix (Fin n) (Fin n) F) i j‖ ≤
        ∑ i', ∑ j', (|C i' j'| +
          ‖(A : Matrix (Fin n) (Fin n) F) i' j'‖ +
          ‖(↑A⁻¹ : Matrix (Fin n) (Fin n) F) i' j'‖) := by
      apply le_trans _ (Finset.single_le_sum
        (f := fun i' => ∑ j', (|C i' j'| +
          ‖(A : Matrix (Fin n) (Fin n) F) i' j'‖ +
          ‖(↑A⁻¹ : Matrix (Fin n) (Fin n) F) i' j'‖))
        (fun i' _ => Finset.sum_nonneg fun j' _ => by positivity)
        (Finset.mem_univ i))
      exact Finset.single_le_sum
        (f := fun j' => |C i j'| +
          ‖(A : Matrix (Fin n) (Fin n) F) i j'‖ +
          ‖(↑A⁻¹ : Matrix (Fin n) (Fin n) F) i j'‖)
        (fun j' _ => by positivity) (Finset.mem_univ j)
    constructor <;> linarith [abs_nonneg (C i j),
      norm_nonneg ((A : Matrix (Fin n) (Fin n) F) i j),
      norm_nonneg ((↑A⁻¹ : Matrix (Fin n) (Fin n) F) i j)]

theorem hc412b_zpow_anti_le (r : ℝ) (hr0 : 0 < r) (hr1 : r < 1)
    (m n : ℤ) (h : m ≤ n) : r ^ n ≤ r ^ m := by
  have h1 : (1 : ℝ) ≤ r⁻¹ := by
    rw [one_le_inv₀ hr0]
    exact hr1.le
  have h2 : (r⁻¹) ^ (-n) ≤ (r⁻¹) ^ (-m) :=
    zpow_le_zpow_right₀ h1 (by omega)
  rwa [inv_zpow, inv_zpow, zpow_neg, zpow_neg, inv_inv, inv_inv] at h2

theorem hc412b_zpow_anti_lt (r : ℝ) (hr0 : 0 < r) (hr1 : r < 1)
    (m n : ℤ) (h : m < n) : r ^ n < r ^ m := by
  have h1 : (1 : ℝ) < r⁻¹ := by
    rw [one_lt_inv₀ hr0]
    exact hr1
  have h2 : (r⁻¹) ^ (-n) < (r⁻¹) ^ (-m) :=
    zpow_lt_zpow_right₀ h1 (by omega)
  rwa [inv_zpow, inv_zpow, zpow_neg, zpow_neg, inv_inv, inv_inv] at h2

theorem Conjectures.EdgePublic.HcDiagonalExponentLinearBound :
(∀ (F : Type*) [NontriviallyNormedField F] [IsUltrametricDist F]
    (r n : ℕ) (χ : Fin n → Fin r → ℤ) (π : F),
    0 < ‖π‖ → ‖π‖ < 1 →
    ∀ (A : (Matrix (Fin n) (Fin n) F)ˣ) (w : Fin n → ℤ)
      (K : Set (Matrix (Fin n) (Fin n) F)ˣ), IsCompact K →
    ∀ (left right : ℕ → (Matrix (Fin n) (Fin n) F)ˣ)
      (lam : ℕ → Fin r → ℤ),
    (∀ k, 0 < k → left k ∈ K ∧ right k ∈ K ∧
      (A : Matrix (Fin n) (Fin n) F) *
        Matrix.diagonal (fun i => (π ^ (-(k : ℤ))) ^ w i) *
        (↑A⁻¹ : Matrix (Fin n) (Fin n) F) =
      (left k : Matrix (Fin n) (Fin n) F) *
        Matrix.diagonal (fun i => π ^ (∑ j, χ i j * lam k j)) *
        (right k : Matrix (Fin n) (Fin n) F)) →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k, 0 < k → ∀ i,
      |((∑ j, χ i j * lam k j : ℤ) : ℝ)| ≤ C * (k : ℝ)) := by
  intro F _ _ r n χ π hπ0 hπ1 A w K hK left right lam hfact
  obtain ⟨D, hD1, hDK, hDA⟩ := hc412b_entry_bound F n A K hK
  have hD0 : (0 : ℝ) ≤ D := by linarith
  set W : ℤ := ∑ t, |w t| with hWdef
  have hW0 : 0 ≤ W :=
    Finset.sum_nonneg fun t _ => abs_nonneg (w t)
  have hwle : ∀ t : Fin n, |w t| ≤ W :=
    fun t => Finset.single_le_sum
      (fun t' _ => abs_nonneg (w t')) (Finset.mem_univ t)
  set G : ℝ := (n : ℝ) ^ 4 * D ^ 4 + 1 with hGdef
  have hG1 : (1 : ℝ) ≤ G := by
    have : (0 : ℝ) ≤ (n : ℝ) ^ 4 * D ^ 4 := by positivity
    linarith
  have hG0 : (0 : ℝ) < G := by linarith
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one
    (inv_pos.mpr hG0) hπ1
  have hGN : G ≤ ‖π‖ ^ (-(N : ℤ)) := by
    have h1 : (G⁻¹)⁻¹ < (‖π‖ ^ N)⁻¹ :=
      (inv_lt_inv₀ (inv_pos.mpr hG0) (pow_pos hπ0 N)).mpr hN
    rw [inv_inv] at h1
    have h2 : ‖π‖ ^ (-(N : ℤ)) = (‖π‖ ^ N)⁻¹ := by
      rw [zpow_neg, zpow_natCast]
    rw [h2]
    exact h1.le
  refine ⟨(W : ℝ) + N, by positivity, fun k hk i => ?_⟩
  obtain ⟨hleftK, hrightK, hfac⟩ := hfact k hk
  set e : ℤ := ∑ j, χ i j * lam k j with hedef
  set E : ℝ := ‖π‖ ^ (-((k : ℤ) * W)) with hEdef
  have hE0 : 0 ≤ E := (zpow_pos hπ0 _).le
  have hkZ : (0 : ℤ) ≤ (k : ℤ) := by exact_mod_cast hk.le
  have hY1 : ∀ l m : Fin n,
      ‖Matrix.diagonal (fun i' => (π ^ (-(k : ℤ))) ^ w i') l m‖ ≤ E := by
    intro l m
    by_cases hlm : l = m
    · subst hlm
      rw [Matrix.diagonal_apply_eq, ← zpow_mul, norm_zpow]
      apply hc412b_zpow_anti_le ‖π‖ hπ0 hπ1
      have h1 : (k : ℤ) * w l ≤ (k : ℤ) * W :=
        mul_le_mul_of_nonneg_left
          (le_trans (le_abs_self (w l)) (hwle l)) hkZ
      have h2 : (-(k : ℤ)) * w l = -((k : ℤ) * w l) := by ring
      omega
    · rw [Matrix.diagonal_apply_ne _ hlm]
      simp [hE0]
  have hY2 : ∀ l m : Fin n,
      ‖Matrix.diagonal (fun i' => (π ^ (k : ℤ)) ^ w i') l m‖ ≤ E := by
    intro l m
    by_cases hlm : l = m
    · subst hlm
      rw [Matrix.diagonal_apply_eq, ← zpow_mul, norm_zpow]
      apply hc412b_zpow_anti_le ‖π‖ hπ0 hπ1
      have h1 : (k : ℤ) * (-W) ≤ (k : ℤ) * w l :=
        mul_le_mul_of_nonneg_left
          (by have := hwle l
              have := neg_abs_le (w l)
              omega) hkZ
      have h2 : -((k : ℤ) * W) = (k : ℤ) * (-W) := by ring
      omega
    · rw [Matrix.diagonal_apply_ne _ hlm]
      simp [hE0]
  have hmid1 : ∀ l m : Fin n,
      ‖((A : Matrix (Fin n) (Fin n) F) *
        Matrix.diagonal (fun i' => (π ^ (-(k : ℤ))) ^ w i') *
        (↑A⁻¹ : Matrix (Fin n) (Fin n) F)) l m‖ ≤
        (n : ℝ) ^ 2 * D * E * D :=
    fun l m => hc412b_triple_bound F n _ _ _ D E hD0 hE0
      (fun a b => (hDA a b).1) hY1 (fun a b => (hDA a b).2) l m
  have hmid2 : ∀ l m : Fin n,
      ‖((A : Matrix (Fin n) (Fin n) F) *
        Matrix.diagonal (fun i' => (π ^ (k : ℤ)) ^ w i') *
        (↑A⁻¹ : Matrix (Fin n) (Fin n) F)) l m‖ ≤
        (n : ℝ) ^ 2 * D * E * D :=
    fun l m => hc412b_triple_bound F n _ _ _ D E hD0 hE0
      (fun a b => (hDA a b).1) hY2 (fun a b => (hDA a b).2) l m
  have hmidE : (0 : ℝ) ≤ (n : ℝ) ^ 2 * D * E * D := by positivity
  have hGeq : (n : ℝ) ^ 2 * D * ((n : ℝ) ^ 2 * D * E * D) * D =
      ((n : ℝ) ^ 4 * D ^ 4) * E := by ring
  have hbound1 : ‖π‖ ^ e ≤ G * E := by
    have hident : Matrix.diagonal (fun i' => π ^ (∑ j, χ i' j * lam k j)) =
        (↑(left k)⁻¹ : Matrix (Fin n) (Fin n) F) *
          ((A : Matrix (Fin n) (Fin n) F) *
            Matrix.diagonal (fun i' => (π ^ (-(k : ℤ))) ^ w i') *
            (↑A⁻¹ : Matrix (Fin n) (Fin n) F)) *
          (↑(right k)⁻¹ : Matrix (Fin n) (Fin n) F) := by
      rw [hfac]
      simp [mul_assoc]
    have hentry := congrFun (congrFun hident i) i
    rw [Matrix.diagonal_apply_eq] at hentry
    have hnorm : ‖π‖ ^ e =
        ‖((↑(left k)⁻¹ : Matrix (Fin n) (Fin n) F) *
          ((A : Matrix (Fin n) (Fin n) F) *
            Matrix.diagonal (fun i' => (π ^ (-(k : ℤ))) ^ w i') *
            (↑A⁻¹ : Matrix (Fin n) (Fin n) F)) *
          (↑(right k)⁻¹ : Matrix (Fin n) (Fin n) F)) i i‖ := by
      rw [← hentry, norm_zpow]
    rw [hnorm]
    refine le_trans (hc412b_triple_bound F n _ _ _ D
      ((n : ℝ) ^ 2 * D * E * D) hD0 hmidE
      (fun a b => (hDK (left k) hleftK a b).2) hmid1
      (fun a b => (hDK (right k) hrightK a b).2) i i) ?_
    rw [hGeq, hGdef]
    have : ((n : ℝ) ^ 4 * D ^ 4) * E ≤
        ((n : ℝ) ^ 4 * D ^ 4 + 1) * E :=
      mul_le_mul_of_nonneg_right (by linarith) hE0
    exact this
  have hbound2 : ‖π‖ ^ (-e) ≤ G * E := by
    have hπne : π ≠ 0 := by
      intro h
      rw [h] at hπ0
      simp at hπ0
    have hY21 : Matrix.diagonal (fun i' => (π ^ (k : ℤ)) ^ w i') *
        Matrix.diagonal (fun i' => (π ^ (-(k : ℤ))) ^ w i') = 1 := by
      rw [Matrix.diagonal_mul_diagonal]
      ext a b
      by_cases hab : a = b
      · subst hab
        rw [Matrix.diagonal_apply_eq, Matrix.one_apply_eq,
          ← zpow_mul, ← zpow_mul,
          ← zpow_add₀ hπne]
        have hexp : (k : ℤ) * w a + (-(k : ℤ)) * w a = 0 := by ring
        rw [hexp]
        simp
      · simp [Matrix.diagonal_apply_ne _ hab, Matrix.one_apply_ne hab]
    have hLD : (left k : Matrix (Fin n) (Fin n) F) *
        Matrix.diagonal (fun i' => π ^ (∑ j, χ i' j * lam k j)) =
        ((A : Matrix (Fin n) (Fin n) F) *
          Matrix.diagonal (fun i' => (π ^ (-(k : ℤ))) ^ w i') *
          (↑A⁻¹ : Matrix (Fin n) (Fin n) F)) *
          (↑(right k)⁻¹ : Matrix (Fin n) (Fin n) F) := by
      have h := congrArg (fun X => X *
        (↑(right k)⁻¹ : Matrix (Fin n) (Fin n) F)) hfac.symm
      simpa [mul_assoc] using h
    set X2 : Matrix (Fin n) (Fin n) F :=
      (right k : Matrix (Fin n) (Fin n) F) *
        ((A : Matrix (Fin n) (Fin n) F) *
          Matrix.diagonal (fun i' => (π ^ (k : ℤ)) ^ w i') *
          (↑A⁻¹ : Matrix (Fin n) (Fin n) F)) *
        (left k : Matrix (Fin n) (Fin n) F) with hX2def
    have hX2D : X2 *
        Matrix.diagonal (fun i' => π ^ (∑ j, χ i' j * lam k j)) = 1 := by
      rw [hX2def]
      have step1 : (right k : Matrix (Fin n) (Fin n) F) *
          ((A : Matrix (Fin n) (Fin n) F) *
            Matrix.diagonal (fun i' => (π ^ (k : ℤ)) ^ w i') *
            (↑A⁻¹ : Matrix (Fin n) (Fin n) F)) *
          (left k : Matrix (Fin n) (Fin n) F) *
          Matrix.diagonal (fun i' => π ^ (∑ j, χ i' j * lam k j)) =
          (right k : Matrix (Fin n) (Fin n) F) *
            ((A : Matrix (Fin n) (Fin n) F) *
              Matrix.diagonal (fun i' => (π ^ (k : ℤ)) ^ w i') *
              (↑A⁻¹ : Matrix (Fin n) (Fin n) F)) *
            (((A : Matrix (Fin n) (Fin n) F) *
              Matrix.diagonal (fun i' => (π ^ (-(k : ℤ))) ^ w i') *
              (↑A⁻¹ : Matrix (Fin n) (Fin n) F)) *
              (↑(right k)⁻¹ : Matrix (Fin n) (Fin n) F)) := by
        rw [mul_assoc ((right k : Matrix (Fin n) (Fin n) F) *
          ((A : Matrix (Fin n) (Fin n) F) *
            Matrix.diagonal (fun i' => (π ^ (k : ℤ)) ^ w i') *
            (↑A⁻¹ : Matrix (Fin n) (Fin n) F)))
          (left k : Matrix (Fin n) (Fin n) F)
          (Matrix.diagonal (fun i' => π ^ (∑ j, χ i' j * lam k j))),
          hLD]
      rw [step1]
      have step2 : (right k : Matrix (Fin n) (Fin n) F) *
            ((A : Matrix (Fin n) (Fin n) F) *
              Matrix.diagonal (fun i' => (π ^ (k : ℤ)) ^ w i') *
              (↑A⁻¹ : Matrix (Fin n) (Fin n) F)) *
            (((A : Matrix (Fin n) (Fin n) F) *
              Matrix.diagonal (fun i' => (π ^ (-(k : ℤ))) ^ w i') *
              (↑A⁻¹ : Matrix (Fin n) (Fin n) F)) *
              (↑(right k)⁻¹ : Matrix (Fin n) (Fin n) F)) = 1 := by
        simp only [mul_assoc]
        rw [← mul_assoc (↑A⁻¹ : Matrix (Fin n) (Fin n) F)
          (A : Matrix (Fin n) (Fin n) F)]
        simp only [Units.inv_mul, Matrix.one_mul]
        rw [← mul_assoc
          (Matrix.diagonal (fun i' => (π ^ (k : ℤ)) ^ w i'))
          (Matrix.diagonal (fun i' => (π ^ (-(k : ℤ))) ^ w i'))
          ((↑A⁻¹ : Matrix (Fin n) (Fin n) F) *
            (↑(right k)⁻¹ : Matrix (Fin n) (Fin n) F)), hY21]
        simp [mul_assoc]
      rw [step2]
    have hentry : X2 i i * π ^ e = 1 := by
      have h := congrFun (congrFun hX2D i) i
      rw [Matrix.mul_apply] at h
      rw [Finset.sum_eq_single i] at h
      · rw [Matrix.diagonal_apply_eq, Matrix.one_apply_eq] at h
        exact h
      · intro b _ hb
        rw [Matrix.diagonal_apply_ne _ hb]
        simp
      · simp
    have hX2bound : ‖X2 i i‖ ≤ G * E := by
      refine le_trans (hc412b_triple_bound F n _ _ _ D
        ((n : ℝ) ^ 2 * D * E * D) hD0 hmidE
        (fun a b => (hDK (right k) hrightK a b).1) hmid2
        (fun a b => (hDK (left k) hleftK a b).1) i i) ?_
      rw [hGeq, hGdef]
      exact mul_le_mul_of_nonneg_right (by linarith) hE0
    have hnormprod : ‖X2 i i‖ * ‖π‖ ^ e = 1 := by
      have h := congrArg norm hentry
      rwa [norm_mul, norm_zpow, norm_one] at h
    have hge : (1 : ℝ) ≤ (G * E) * ‖π‖ ^ e := by
      rw [← hnormprod]
      exact mul_le_mul_of_nonneg_right hX2bound (zpow_pos hπ0 e).le
    have hpos : (0 : ℝ) < ‖π‖ ^ e := zpow_pos hπ0 e
    have hcalc : (‖π‖ ^ e)⁻¹ ≤ G * E := by
      calc (‖π‖ ^ e)⁻¹ = (‖π‖ ^ e)⁻¹ * 1 := by rw [mul_one]
        _ ≤ (‖π‖ ^ e)⁻¹ * ((G * E) * ‖π‖ ^ e) :=
            mul_le_mul_of_nonneg_left hge (inv_nonneg.mpr hpos.le)
        _ = G * E := by
            rw [mul_comm (G * E) (‖π‖ ^ e), ← mul_assoc,
              inv_mul_cancel₀ hpos.ne', one_mul]
    have hneg : ‖π‖ ^ (-e) = (‖π‖ ^ e)⁻¹ := zpow_neg ‖π‖ e
    rw [hneg]
    exact hcalc
  have hπne0 : ‖π‖ ≠ 0 := ne_of_gt hπ0
  have hfinal : ∀ f : ℤ, ‖π‖ ^ f ≤ G * E →
      -((N : ℤ) + (k : ℤ) * W) ≤ f := by
    intro f hf
    have hle : ‖π‖ ^ f ≤ ‖π‖ ^ (-((N : ℤ) + (k : ℤ) * W)) := by
      refine le_trans hf ?_
      have h1 : G * E ≤ ‖π‖ ^ (-(N : ℤ)) * ‖π‖ ^ (-((k : ℤ) * W)) :=
        mul_le_mul_of_nonneg_right hGN hE0
      refine le_trans h1 ?_
      rw [← zpow_add₀ hπne0]
      apply le_of_eq
      congr 1
      ring
    by_contra hcon
    push_neg at hcon
    have hlt : ‖π‖ ^ (-((N : ℤ) + (k : ℤ) * W)) < ‖π‖ ^ f :=
      hc412b_zpow_anti_lt ‖π‖ hπ0 hπ1 _ _ hcon
    linarith
  have he1 := hfinal e hbound1
  have he2 := hfinal (-e) hbound2
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hWreal : (0 : ℝ) ≤ (W : ℝ) := by exact_mod_cast hW0
  have hNreal : (0 : ℝ) ≤ (N : ℝ) := by positivity
  rw [abs_le]
  constructor
  · have h1 : -(((N : ℤ) + (k : ℤ) * W) : ℝ) ≤ (e : ℝ) := by
      exact_mod_cast he1
    push_cast at h1
    nlinarith [mul_le_mul_of_nonneg_left hk1 hWreal,
      mul_le_mul_of_nonneg_left hk1 hNreal]
  · have h2 : -(((N : ℤ) + (k : ℤ) * W) : ℝ) ≤ (-e : ℝ) := by
      exact_mod_cast he2
    push_cast at h2
    nlinarith [mul_le_mul_of_nonneg_left hk1 hWreal,
      mul_le_mul_of_nonneg_left hk1 hNreal]
