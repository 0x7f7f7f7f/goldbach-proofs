import Mathlib

open Finset Filter

private lemma hc628_norm_sum_le {ι α : Type*} [DecidableEq ι] [SeminormedAddCommGroup α]
    [IsUltrametricDist α] (s : Finset ι) (f : ι → α) (C : ℝ) (hC : 0 ≤ C)
    (h : ∀ i ∈ s, ‖f i‖ ≤ C) : ‖∑ i ∈ s, f i‖ ≤ C := by
  induction s using Finset.induction with
  | empty => simpa using hC
  | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      refine le_trans ?_ (max_le (h a (Finset.mem_insert_self a s))
        (ih (fun i hi => h i (Finset.mem_insert_of_mem hi))))
      simpa using IsUltrametricDist.dist_triangle_max
        (f a + ∑ i ∈ s, f i) (∑ i ∈ s, f i) 0

private lemma hc628_det_expand {F : Type*} [Field F] {m n : ℕ}
    (P : Matrix (Fin m) (Fin n) F) (Q : Matrix (Fin n) (Fin m) F) :
    (P * Q).det =
      ∑ g : Fin m → Fin n, (P.submatrix id g).det * ∏ i, Q (g i) i := by
  rw [Matrix.det_apply']
  simp_rw [Matrix.mul_apply, Fintype.prod_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [Matrix.det_apply', Finset.sum_mul]
  refine Finset.sum_congr rfl fun σ _ => ?_
  simp_rw [Matrix.submatrix_apply, id_eq, Finset.prod_mul_distrib]
  ring


private lemma hc628_compound {F : Type*} [NontriviallyNormedField F]
    [IsUltrametricDist F] {n m : ℕ} (hm : m ≤ n)
    (P Q : Matrix (Fin n) (Fin n) F) (S T : Fin m → Fin n) :
    ∃ g : Fin m → Fin n, Function.Injective g ∧
      ‖((P * Q).submatrix S T).det‖ ≤
        ‖(P.submatrix S g).det‖ * ∏ i, ‖Q (g i) (T i)‖ := by
  classical
  set f : (Fin m → Fin n) → ℝ :=
    fun g => ‖(P.submatrix S g).det‖ * ∏ i, ‖Q (g i) (T i)‖ with hf
  have hf_nonneg : ∀ g, 0 ≤ f g := fun g =>
    mul_nonneg (norm_nonneg _)
      (Finset.prod_nonneg fun i _ => norm_nonneg _)
  obtain ⟨g0, _, hg0⟩ := Finset.exists_max_image
    (Finset.univ : Finset (Fin m → Fin n)) f
    ⟨Fin.castLE hm, Finset.mem_univ (Fin.castLE hm)⟩
  have hexpand : ((P * Q).submatrix S T).det =
      ∑ g : Fin m → Fin n, (P.submatrix S g).det * ∏ i, Q (g i) (T i) := by
    have hsub : (P * Q).submatrix S T =
        (P.submatrix S id) * (Q.submatrix id T) := by
      ext a b
      simp [Matrix.submatrix_apply, Matrix.mul_apply]
    rw [hsub, hc628_det_expand]
    refine Finset.sum_congr rfl fun g _ => ?_
    simp [Matrix.submatrix_submatrix]
  have hbound : ‖((P * Q).submatrix S T).det‖ ≤ f g0 := by
    rw [hexpand]
    refine hc628_norm_sum_le Finset.univ _ (f g0) (hf_nonneg g0) ?_
    intro g _
    have hterm : ‖(P.submatrix S g).det * ∏ i, Q (g i) (T i)‖ = f g := by
      simp [hf, norm_mul, norm_prod]
    rw [hterm]
    exact hg0 g (Finset.mem_univ g)
  by_cases hinj : Function.Injective g0
  · exact ⟨g0, hinj, hbound⟩
  · obtain ⟨a, b, hab, hne⟩ : ∃ a b, g0 a = g0 b ∧ a ≠ b := by
      by_contra hcon
      push_neg at hcon
      exact hinj (fun a b h => by
        by_contra hne
        exact hne (hcon a b h))
    have hdet0 : (P.submatrix S g0).det = 0 :=
      Matrix.det_zero_of_column_eq hne (fun k => by
        simp [Matrix.submatrix_apply, hab])
    have hf0 : f g0 = 0 := by simp [hf, hdet0]
    refine ⟨Fin.castLE hm, ?_, ?_⟩
    · intro a b h
      exact Fin.ext (by simpa [Fin.castLE] using congrArg Fin.val h)
    · exact le_trans hbound (by rw [hf0]; exact hf_nonneg _)


private lemma hc628_prod_le_prod {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (f g : ι → ℝ) (h0 : ∀ i ∈ s, 0 ≤ f i)
    (h1 : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha]
      refine mul_le_mul (h1 a (Finset.mem_insert_self a s))
        (ih (fun i hi => h0 i (Finset.mem_insert_of_mem hi))
          (fun i hi => h1 i (Finset.mem_insert_of_mem hi)))
        (Finset.prod_nonneg fun i hi =>
          h0 i (Finset.mem_insert_of_mem hi))
        (le_trans (h0 a (Finset.mem_insert_self a s))
          (h1 a (Finset.mem_insert_self a s)))

private lemma hc628_prod_zpow {ι : Type*} [DecidableEq ι] (s : Finset ι)
    {q : ℝ} (hq : q ≠ 0) (f : ι → ℤ) :
    ∏ i ∈ s, q ^ f i = q ^ (∑ i ∈ s, f i) := by
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha, ih,
        zpow_add₀ hq]

private lemma hc628_det_norm_le {F : Type*} [NontriviallyNormedField F]
    [IsUltrametricDist F] {m : ℕ} (M : Matrix (Fin m) (Fin m) F)
    (C : ℝ) (hC : 0 ≤ C) (h : ∀ p q, ‖M p q‖ ≤ C) :
    ‖M.det‖ ≤ C ^ m := by
  rw [Matrix.det_apply']
  refine hc628_norm_sum_le Finset.univ _ (C ^ m) (pow_nonneg hC m) ?_
  intro σ _
  calc ‖↑↑(Equiv.Perm.sign σ) * ∏ i, M (σ i) i‖
      = ∏ i, ‖M (σ i) i‖ := by
          rw [norm_mul, norm_prod]
          rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;>
            simp [h]
    _ ≤ ∏ _i : Fin m, C :=
        hc628_prod_le_prod Finset.univ _ _
          (fun i _ => norm_nonneg _) (fun i _ => h (σ i) i)
    _ = C ^ m := by simp

private lemma hc628_diag_minor_norm {F : Type*}
    [NontriviallyNormedField F] {n m : ℕ} {π : F} (hπ : π ≠ 0)
    (a : Fin n → ℤ)
    (S : Fin m → Fin n) (hS : Function.Injective S) :
    ‖((Matrix.diagonal (fun p => π ^ a p)).submatrix S S).det‖ =
      ‖π‖ ^ (∑ i, a (S i)) := by
  have hsub : (Matrix.diagonal (fun p => π ^ a p)).submatrix S S =
      Matrix.diagonal (fun i => π ^ a (S i)) := by
    ext x y
    by_cases hxy : x = y
    · subst hxy
      simp [Matrix.submatrix_apply, Matrix.diagonal]
    · have hne : S x ≠ S y := fun he => hxy (hS he)
      simp [Matrix.submatrix_apply, Matrix.diagonal, hxy, hne]
  rw [hsub, Matrix.det_diagonal, norm_prod]
  calc ∏ i, ‖π ^ a (S i)‖ = ∏ i, ‖π‖ ^ a (S i) :=
        Finset.prod_congr rfl fun i _ => norm_zpow π (a (S i))
    _ = ‖π‖ ^ (∑ i, a (S i)) :=
        hc628_prod_zpow Finset.univ (norm_ne_zero_iff.mpr hπ) _

private lemma hc628_rate_of_pow_le {q C : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hC : 1 ≤ C) {n : ℕ} {X Y : ℤ}
    (h : q ^ X ≤ C ^ (2 * n) * q ^ Y) :
    (Y : ℝ) ≤ (X : ℝ) + (2 * n) * Real.log C / (-Real.log q) := by
  have hlogq : Real.log q < 0 := Real.log_neg hq0 hq1
  have hCpos : (0 : ℝ) < C := lt_of_lt_of_le zero_lt_one hC
  have hlog := Real.log_le_log (zpow_pos hq0 X) h
  rw [Real.log_zpow, Real.log_mul
    (pow_ne_zero _ (ne_of_gt hCpos)) (ne_of_gt (zpow_pos hq0 Y)),
    Real.log_pow, Real.log_zpow] at hlog
  have hstep : (Y : ℝ) - (X : ℝ) ≤
      (2 * n) * Real.log C / (-Real.log q) := by
    rw [le_div_iff₀ (by linarith : (0 : ℝ) < -Real.log q)]
    push_cast at hlog ⊢
    linarith
  linarith

private lemma hc628_minor_rate {F : Type*} [NontriviallyNormedField F]
    [IsUltrametricDist F] {n m : ℕ} {π : F} (hπ0 : 0 < ‖π‖)
    (hπ1 : ‖π‖ < 1) (hm : m ≤ n) (S : Fin m → Fin n)
    (hS : Function.Injective S) (P B : Matrix (Fin n) (Fin n) F)
    (a : Fin n → ℤ) (C : ℝ) (hC : 1 ≤ C)
    (hP : ∀ p q, ‖P p q‖ ≤ C) (hB : ∀ p q, ‖B p q‖ ≤ C)
    (X : ℤ)
    (hX : ‖((P * (Matrix.diagonal (fun p => π ^ a p) * B)).submatrix
        S S).det‖ = ‖π‖ ^ X) :
    ∃ g : Fin m → Fin n, Function.Injective g ∧
      ((∑ i, a (g i) : ℤ) : ℝ) ≤
        (X : ℝ) + (2 * n) * Real.log C / (-Real.log ‖π‖) := by
  obtain ⟨g, hg, hminor⟩ := hc628_compound hm P
    (Matrix.diagonal (fun p => π ^ a p) * B) S S
  refine ⟨g, hg, ?_⟩
  have hdet : ‖(P.submatrix S g).det‖ ≤ C ^ m :=
    hc628_det_norm_le _ C (le_trans zero_le_one hC)
      (fun p q => hP (S p) (g q))
  have hprod : (∏ i, ‖(Matrix.diagonal (fun p => π ^ a p) * B)
        (g i) (S i)‖) ≤ C ^ m * ‖π‖ ^ (∑ i, a (g i)) := by
    calc (∏ i, ‖(Matrix.diagonal (fun p => π ^ a p) * B)
          (g i) (S i)‖)
        ≤ ∏ i, (C * ‖π‖ ^ a (g i)) := by
          refine hc628_prod_le_prod Finset.univ _ _
            (fun i _ => norm_nonneg _) ?_
          intro i _
          have hentry : (Matrix.diagonal (fun p => π ^ a p) * B)
              (g i) (S i) = π ^ a (g i) * B (g i) (S i) := by
            simp [Matrix.diagonal_mul]
          rw [hentry, norm_mul, norm_zpow,
            mul_comm C (‖π‖ ^ a (g i))]
          exact mul_le_mul_of_nonneg_left (hB (g i) (S i))
            (zpow_pos hπ0 _).le
      _ = C ^ m * ‖π‖ ^ (∑ i, a (g i)) := by
          rw [Finset.prod_mul_distrib,
            hc628_prod_zpow Finset.univ (norm_ne_zero_iff.mpr
              (fun hπ => by rw [hπ] at hπ0; simp at hπ0)) _]
          simp
  have hpow : ‖π‖ ^ X ≤ C ^ (2 * n) * ‖π‖ ^ (∑ i, a (g i)) := by
    rw [← hX]
    refine le_trans hminor ?_
    calc ‖(P.submatrix S g).det‖ *
          ∏ i, ‖(Matrix.diagonal (fun p => π ^ a p) * B) (g i) (S i)‖
        ≤ (C ^ m) * (C ^ m * ‖π‖ ^ (∑ i, a (g i))) :=
          mul_le_mul hdet hprod
            (Finset.prod_nonneg fun i _ => norm_nonneg _)
            (pow_nonneg (le_trans zero_le_one hC) m)
      _ = C ^ (2 * m) * ‖π‖ ^ (∑ i, a (g i)) := by
          rw [show 2 * m = m + m from by ring, pow_add]
          ring
      _ ≤ C ^ (2 * n) * ‖π‖ ^ (∑ i, a (g i)) :=
          mul_le_mul_of_nonneg_right
            (pow_le_pow_right₀ hC (by omega)) (zpow_pos hπ0 _).le
  exact hc628_rate_of_pow_le hπ0 hπ1 hC hpow

theorem Conjectures.EdgePublic.HcDiagonalMinorRateBound :
    ((∀ (F : Type*) [NontriviallyNormedField F] [IsUltrametricDist F]
    (n r : ℕ) (χ : Fin n → Fin r → ℤ) (π : F),
    0 < ‖π‖ → ‖π‖ < 1 →
    ∀ (A : (Matrix (Fin n) (Fin n) F)ˣ) (w : Fin n → ℤ)
      (left right : ℕ → (Matrix (Fin n) (Fin n) F)ˣ)
      (lam : ℕ → Fin r → ℤ),
    (∀ k : ℕ, 0 < k → (A : Matrix (Fin n) (Fin n) F) *
        Matrix.diagonal (fun p => (π ^ (-(k : ℤ))) ^ w p) *
        (↑A⁻¹ : Matrix (Fin n) (Fin n) F) =
      (left k : Matrix (Fin n) (Fin n) F) *
        Matrix.diagonal
          (fun u => π ^ (∑ j, χ u j * lam k j)) *
        (right k : Matrix (Fin n) (Fin n) F)) →
    (∃ C : ℝ, 1 ≤ C ∧ ∀ k : ℕ, 0 < k → ∀ p q,
      ‖((↑(left k)⁻¹ : Matrix (Fin n) (Fin n) F) *
        (A : Matrix (Fin n) (Fin n) F)) p q‖ ≤ C ∧
      ‖((↑A⁻¹ : Matrix (Fin n) (Fin n) F) *
        (↑(right k)⁻¹ : Matrix (Fin n) (Fin n) F)) p q‖ ≤ C ∧
      ‖((↑A⁻¹ : Matrix (Fin n) (Fin n) F) *
        (left k : Matrix (Fin n) (Fin n) F)) p q‖ ≤ C ∧
      ‖((right k : Matrix (Fin n) (Fin n) F) *
        (A : Matrix (Fin n) (Fin n) F)) p q‖ ≤ C) →
    ∃ C' : ℝ, ∀ k : ℕ, 0 < k → ∀ m : ℕ, m ≤ n →
      ∀ S : Fin m → Fin n, Function.Injective S →
      (∃ g : Fin m → Fin n, Function.Injective g ∧
        (k : ℝ) * (∑ i, -((w (g i) : ℤ) : ℝ)) ≤
          (∑ i, ((∑ j, χ (S i) j * lam k j : ℤ) : ℝ)) + C') ∧
      (∃ g : Fin m → Fin n, Function.Injective g ∧
        (∑ i, ((∑ j, χ (g i) j * lam k j : ℤ) : ℝ)) ≤
          (k : ℝ) * (∑ i, -((w (S i) : ℤ) : ℝ)) + C'))) := by
  intro F _ _ n r χ π hπ0 hπ1 A w left right lam hfact hbound
  obtain ⟨C, hC1, hC⟩ := hbound
  refine ⟨(2 * n) * Real.log C / (-Real.log ‖π‖), ?_⟩
  intro k hk m hm S hS
  have hfactk := hfact k hk
  have hWdiag : Matrix.diagonal (fun p => (π ^ (-(k : ℤ))) ^ w p) =
      Matrix.diagonal (fun p => π ^ (-((k : ℤ) * w p))) := by
    refine congrArg Matrix.diagonal (funext fun p => ?_)
    rw [← zpow_mul]
    congr 1
    ring
  have hE1 : ((↑(left k)⁻¹ : Matrix (Fin n) (Fin n) F) *
        (A : Matrix (Fin n) (Fin n) F)) *
      (Matrix.diagonal (fun p => π ^ (-((k : ℤ) * w p))) *
        ((↑A⁻¹ : Matrix (Fin n) (Fin n) F) *
          (↑(right k)⁻¹ : Matrix (Fin n) (Fin n) F))) =
      Matrix.diagonal (fun u => π ^ (∑ j, χ u j * lam k j)) := by
    calc ((↑(left k)⁻¹ : Matrix (Fin n) (Fin n) F) *
          (A : Matrix (Fin n) (Fin n) F)) *
        (Matrix.diagonal (fun p => π ^ (-((k : ℤ) * w p))) *
          ((↑A⁻¹ : Matrix (Fin n) (Fin n) F) *
            (↑(right k)⁻¹ : Matrix (Fin n) (Fin n) F)))
        = (↑(left k)⁻¹ : Matrix (Fin n) (Fin n) F) *
            (((A : Matrix (Fin n) (Fin n) F) *
              Matrix.diagonal (fun p => (π ^ (-(k : ℤ))) ^ w p) *
              (↑A⁻¹ : Matrix (Fin n) (Fin n) F)) *
              (↑(right k)⁻¹ : Matrix (Fin n) (Fin n) F)) := by
          rw [← hWdiag]
          simp only [mul_assoc]
      _ = (↑(left k)⁻¹ : Matrix (Fin n) (Fin n) F) *
            (((left k : Matrix (Fin n) (Fin n) F) *
              Matrix.diagonal (fun u => π ^ (∑ j, χ u j * lam k j)) *
              (right k : Matrix (Fin n) (Fin n) F)) *
              (↑(right k)⁻¹ : Matrix (Fin n) (Fin n) F)) := by
          rw [hfactk]
      _ = Matrix.diagonal (fun u => π ^ (∑ j, χ u j * lam k j)) := by
          simp only [mul_assoc]
          rw [Units.mul_inv, Matrix.mul_one,
            ← mul_assoc (↑(left k)⁻¹ : Matrix (Fin n) (Fin n) F)
              (left k : Matrix (Fin n) (Fin n) F)
              (Matrix.diagonal (fun u => π ^ (∑ j, χ u j * lam k j))),
            Units.inv_mul, Matrix.one_mul]
  have hE2 : ((↑A⁻¹ : Matrix (Fin n) (Fin n) F) *
        (left k : Matrix (Fin n) (Fin n) F)) *
      (Matrix.diagonal (fun u => π ^ (∑ j, χ u j * lam k j)) *
        ((right k : Matrix (Fin n) (Fin n) F) *
          (A : Matrix (Fin n) (Fin n) F))) =
      Matrix.diagonal (fun p => π ^ (-((k : ℤ) * w p))) := by
    calc ((↑A⁻¹ : Matrix (Fin n) (Fin n) F) *
          (left k : Matrix (Fin n) (Fin n) F)) *
        (Matrix.diagonal (fun u => π ^ (∑ j, χ u j * lam k j)) *
          ((right k : Matrix (Fin n) (Fin n) F) *
            (A : Matrix (Fin n) (Fin n) F)))
        = (↑A⁻¹ : Matrix (Fin n) (Fin n) F) *
            (((left k : Matrix (Fin n) (Fin n) F) *
              Matrix.diagonal (fun u => π ^ (∑ j, χ u j * lam k j)) *
              (right k : Matrix (Fin n) (Fin n) F)) *
              (A : Matrix (Fin n) (Fin n) F)) := by
          simp only [mul_assoc]
      _ = (↑A⁻¹ : Matrix (Fin n) (Fin n) F) *
            (((A : Matrix (Fin n) (Fin n) F) *
              Matrix.diagonal (fun p => (π ^ (-(k : ℤ))) ^ w p) *
              (↑A⁻¹ : Matrix (Fin n) (Fin n) F)) *
              (A : Matrix (Fin n) (Fin n) F)) := by
          rw [← hfactk]
      _ = Matrix.diagonal (fun p => π ^ (-((k : ℤ) * w p))) := by
          rw [← hWdiag]
          simp only [mul_assoc]
          rw [Units.inv_mul, Matrix.mul_one,
            ← mul_assoc (↑A⁻¹ : Matrix (Fin n) (Fin n) F)
              (A : Matrix (Fin n) (Fin n) F)
              (Matrix.diagonal (fun p => (π ^ (-(k : ℤ))) ^ w p)),
            Units.inv_mul, Matrix.one_mul]
  constructor
  · obtain ⟨g, hg, hrate⟩ := hc628_minor_rate hπ0 hπ1 hm S hS
      ((↑(left k)⁻¹ : Matrix (Fin n) (Fin n) F) *
        (A : Matrix (Fin n) (Fin n) F))
      ((↑A⁻¹ : Matrix (Fin n) (Fin n) F) *
        (↑(right k)⁻¹ : Matrix (Fin n) (Fin n) F))
      (fun p => -((k : ℤ) * w p)) C hC1
      (fun p q => (hC k hk p q).1)
      (fun p q => (hC k hk p q).2.1)
      (∑ i, ∑ j, χ (S i) j * lam k j)
      (by rw [hE1]
          exact hc628_diag_minor_norm
            (fun hπ => by rw [hπ] at hπ0; simp at hπ0)
            (fun u => ∑ j, χ u j * lam k j) S hS)
    refine ⟨g, hg, ?_⟩
    have hcast : ((∑ i, -((k : ℤ) * w (g i)) : ℤ) : ℝ) =
        (k : ℝ) * (∑ i, -((w (g i) : ℤ) : ℝ)) := by
      push_cast
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    rw [hcast] at hrate
    have hsum : ((∑ i, ∑ j, χ (S i) j * lam k j : ℤ) : ℝ) =
        ∑ i, ((∑ j, χ (S i) j * lam k j : ℤ) : ℝ) := by
      push_cast
      rfl
    rw [hsum] at hrate
    exact hrate
  · obtain ⟨g, hg, hrate⟩ := hc628_minor_rate hπ0 hπ1 hm S hS
      ((↑A⁻¹ : Matrix (Fin n) (Fin n) F) *
        (left k : Matrix (Fin n) (Fin n) F))
      ((right k : Matrix (Fin n) (Fin n) F) *
        (A : Matrix (Fin n) (Fin n) F))
      (fun u => ∑ j, χ u j * lam k j) C hC1
      (fun p q => (hC k hk p q).2.2.1)
      (fun p q => (hC k hk p q).2.2.2)
      (∑ i, -((k : ℤ) * w (S i)))
      (by rw [hE2]
          exact hc628_diag_minor_norm
            (fun hπ => by rw [hπ] at hπ0; simp at hπ0)
            (fun p => -((k : ℤ) * w p)) S hS)
    refine ⟨g, hg, ?_⟩
    have hcast : ((∑ i, -((k : ℤ) * w (S i)) : ℤ) : ℝ) =
        (k : ℝ) * (∑ i, -((w (S i) : ℤ) : ℝ)) := by
      push_cast
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    rw [hcast] at hrate
    have hsum : ((∑ i, ∑ j, χ (g i) j * lam k j : ℤ) : ℝ) =
        ∑ i, ((∑ j, χ (g i) j * lam k j : ℤ) : ℝ) := by
      push_cast
      rfl
    rw [hsum] at hrate
    linarith
