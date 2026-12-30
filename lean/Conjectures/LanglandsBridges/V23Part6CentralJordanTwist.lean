import Mathlib

theorem Conjectures.LanglandsBridges.V23Part6CentralJordanTwist : (by
  classical
  exact
    ∀ (k I : Type) [Field k] [CharZero k] [IsAlgClosed k] [Fintype I] [DecidableEq I]
      (A : Subgroup (Matrix I I k)ˣ) (s u z : (Matrix I I k)ˣ) (m : ℕ),
      m ≠ 0 → s ^ m ∈ A → u ∈ A → z ∈ (Subgroup.center A).map A.subtype →
      (∀ x ∈ A, s*x*s⁻¹ ∈ A ∧ s⁻¹*x*s ∈ A) →
      (∀ x ∈ A, (∀ y ∈ A, Commute x y) → Module.End.IsSemisimple x.val.toLin') →
      Commute s u → Module.End.IsSemisimple s.val.toLin' → IsNilpotent (u.val - 1) →
      Module.End.IsSemisimple (z*s).val.toLin' ∧ Commute (z*s) u ∧
      ∀ a b : (Matrix I I k)ˣ, Commute a b → Module.End.IsSemisimple a.val.toLin' →
        IsNilpotent (b.val - 1) → a*b = z*(s*u) → a = z*s ∧ b = u) := by
  classical
  intro k I _ _ _ _ _ A s u z m hm hsm hu hz hnorm hcent hsu hs hu_nil
  -- Unpack z ∈ Z(A)
  have hzA : z ∈ A ∧ ∀ y ∈ A, Commute z y := by
    rcases hz with ⟨z0, hz0, rfl⟩
    refine ⟨z0.2, fun y hy => ?_⟩
    have h := (Subgroup.mem_center_iff.mp hz0) ⟨y, hy⟩
    exact congrArg Subtype.val h.symm
  -- Conjugation by s preserves Z(A)
  have hconjZ : ∀ x : (Matrix I I k)ˣ, (x ∈ A ∧ ∀ y ∈ A, Commute x y) →
      (s * x * s⁻¹ ∈ A ∧ ∀ y ∈ A, Commute (s * x * s⁻¹) y) := by
    intro x ⟨hxA, hxC⟩
    refine ⟨(hnorm x hxA).1, fun y hy => ?_⟩
    have hc := hxC (s⁻¹ * y * s) (hnorm y hy).2
    show s * x * s⁻¹ * y = y * (s * x * s⁻¹)
    calc s * x * s⁻¹ * y
        = s * (x * (s⁻¹ * y * s)) * s⁻¹ := by group
      _ = s * ((s⁻¹ * y * s) * x) * s⁻¹ := by rw [hc.eq]
      _ = y * (s * x * s⁻¹) := by group
  -- Express (z * s)^n = c n * s^n with c n ∈ Z(A)
  let c : ℕ → (Matrix I I k)ˣ := fun n =>
    Nat.rec 1 (fun _ prev => z * (s * prev * s⁻¹)) n
  have hcZ : ∀ n, c n ∈ A ∧ ∀ y ∈ A, Commute (c n) y := by
    intro n
    induction n with
    | zero => exact ⟨A.one_mem, fun y _ => Commute.one_left y⟩
    | succ n ih =>
      have hsc := hconjZ (c n) ih
      refine ⟨A.mul_mem hzA.1 hsc.1, fun y hy => ?_⟩
      exact (hzA.2 y hy).mul_left (hsc.2 y hy)
  have hpow : ∀ n, (z * s) ^ n = c n * s ^ n := by
    intro n
    induction n with
    | zero => simp [c]
    | succ n ih =>
      calc (z * s) ^ (n + 1)
          = (z * s) * (z * s) ^ n := by rw [pow_succ']
        _ = (z * s) * (c n * s ^ n) := by rw [ih]
        _ = (z * (s * c n * s⁻¹)) * (s * s ^ n) := by group
        _ = c (n + 1) * s ^ (n + 1) := by rw [pow_succ']
  -- Helper: matrix unit to LinearMap is a monoid hom
  let toE : (Matrix I I k)ˣ → Module.End k (I → k) := fun g => g.val.toLin'
  have htoE_mul : ∀ g₁ g₂ : (Matrix I I k)ˣ, toE (g₁ * g₂) = toE g₁ * toE g₂ := by
    intro g₁ g₂
    ext v i
    simp [toE, Matrix.toLin'_apply]
  have htoE_one : toE 1 = 1 := by
    ext v i
    simp [toE]
  have htoE_pow : ∀ (g : (Matrix I I k)ˣ) (n : ℕ), toE (g ^ n) = (toE g) ^ n := by
    intro g n
    induction n with
    | zero => simp [htoE_one]
    | succ n ih => rw [pow_succ', htoE_mul, ih, pow_succ']
  -- Commutativity of z*s and u
  have hcomm_zsu : Commute (z * s) u := (hzA.2 u hu).mul_left hsu
  -- Semisimplicity of T = toE (z * s) via T^m = toE (c m) * (toE s)^m
  have hcm_ss : Module.End.IsSemisimple (toE (c m)) := hcent (c m) (hcZ m).1 (hcZ m).2
  have hsm_ss : Module.End.IsSemisimple (toE (s ^ m)) := by
    rw [htoE_pow]
    exact hs.pow m
  have hcomm_cm_sm : Commute (toE (c m)) (toE (s ^ m)) := by
    have hc := (hcZ m).2 (s ^ m) hsm
    show toE (c m) * toE (s ^ m) = toE (s ^ m) * toE (c m)
    rw [← htoE_mul, ← htoE_mul, hc.eq]
  have hTm_ss : Module.End.IsSemisimple ((toE (z * s)) ^ m) := by
    rw [← htoE_pow, hpow m, htoE_mul]
    exact hcm_ss.mul_of_commute hcomm_cm_sm hsm_ss
  -- Deduce IsSemisimple (toE (z * s)) from IsSemisimple ((toE (z * s))^m)
  have hzs_ss : Module.End.IsSemisimple (toE (z * s)) := by
    set T := toE (z * s)
    have hT_unit : IsUnit T := by
      refine ⟨⟨T, toE ((z * s)⁻¹), ?_, ?_⟩, rfl⟩
      · rw [← htoE_mul, mul_inv_cancel, htoE_one]
      · rw [← htoE_mul, inv_mul_cancel, htoE_one]
    have hTm_unit : IsUnit (T ^ m) := hT_unit.pow m
    -- minpoly k (T^m) is squarefree and has nonzero constant term
    set p := minpoly k (T ^ m)
    have hp_sq : Squarefree p := hTm_ss.minpoly_squarefree
    have hp_ne : p ≠ 0 := minpoly.ne_zero (Algebra.IsIntegral.isIntegral (T ^ m))
    have hp_sep : p.Separable :=
      PerfectField.separable_iff_squarefree.mpr hp_sq
    have hp_eval0 : p.eval 0 ≠ 0 := by
      intro h0
      have hdvd : Polynomial.X ∣ p := by
        rw [Polynomial.X_dvd_iff, Polynomial.coeff_zero_eq_eval_zero]
        exact h0
      rcases hdvd with ⟨q, hq⟩
      have hq_aeval : Polynomial.aeval (T ^ m) q = 0 := by
        have hzero : Polynomial.aeval (T ^ m) p = 0 := minpoly.aeval k (T ^ m)
        rw [hq, map_mul, Polynomial.aeval_X] at hzero
        rcases hTm_unit with ⟨U, hU⟩
        rw [← hU] at hzero
        have hmul := congrArg (fun x => (U⁻¹ : (Module.End k (I → k))ˣ).val * x) hzero
        rw [← hU]
        simpa [mul_assoc] using hmul
      have hp_dvd_q : p ∣ q := minpoly.dvd k (T ^ m) hq_aeval
      have hdeg_pos : 0 < p.natDegree := by
        have h1 : p.natDegree ≠ 0 := by
          intro hdeg0
          have hC := Polynomial.eq_C_of_natDegree_eq_zero hdeg0
          rw [hC, Polynomial.eval_C] at h0
          exact hp_ne (by rw [hC, h0, map_zero])
        omega
      have hq_ne : q ≠ 0 := by
        intro hq0
        rw [hq0, mul_zero] at hq
        exact hp_ne hq
      have hle : p.natDegree ≤ q.natDegree := Polynomial.natDegree_le_of_dvd hp_dvd_q hq_ne
      have heq : p.natDegree = q.natDegree + 1 := by
        rw [hq, Polynomial.natDegree_X_mul hq_ne]
      omega
    -- Let q = p.comp (X ^ m); then q(T) = 0 and q is separable
    set q := p.comp (Polynomial.X ^ m)
    have hq_aeval : Polynomial.aeval T q = 0 := by
      rw [show q = p.comp (Polynomial.X ^ m) from rfl, Polynomial.aeval_comp,
        map_pow, Polynomial.aeval_X]
      exact minpoly.aeval k (T ^ m)
    have hq_ne : q ≠ 0 := by
      intro hq0
      have h := congrArg (Polynomial.eval 0) hq0
      simp [q, Polynomial.eval_comp, zero_pow hm] at h
      exact hp_eval0 h
    have hq_sq : Squarefree q := by
      intro g hg
      by_contra hnu
      have hdeg_ne : g.degree ≠ 0 := by
        intro hd0
        exact hnu (Polynomial.isUnit_iff_degree_eq_zero.mpr hd0)
      obtain ⟨r, hr⟩ := IsAlgClosed.exists_root g hdeg_ne
      have hdvd_lin : Polynomial.X - Polynomial.C r ∣ g := Polynomial.dvd_iff_isRoot.mpr hr
      rcases hdvd_lin with ⟨g', hg'⟩
      have hsq_dvd : (Polynomial.X - Polynomial.C r) * (Polynomial.X - Polynomial.C r) ∣ q := by
        rcases hg with ⟨h, hh⟩
        exact ⟨g' * g' * h, by rw [hh, hg']; ring⟩
      rcases hsq_dvd with ⟨w, hw⟩
      have hpr : p.IsRoot (r ^ m) := by
        have hqr : q.eval r = 0 := by
          simp [hw, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
        simpa [Polynomial.IsRoot, q, Polynomial.eval_comp] using hqr
      have hr_ne : r ≠ 0 := by
        intro hr0
        rw [hr0, zero_pow hm] at hpr
        exact hp_eval0 hpr
      have hq_deriv_zero : q.derivative.eval r = 0 := by
        rw [hw, Polynomial.derivative_mul, Polynomial.derivative_mul]
        simp [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
          Polynomial.eval_add]
      have hderiv : q.derivative.eval r =
          p.derivative.eval (r ^ m) * ((m : k) * r ^ (m - 1)) := by
        simp [q, Polynomial.derivative_comp, Polynomial.derivative_X_pow,
          Polynomial.eval_mul, Polynomial.eval_comp, Polynomial.eval_pow,
          Polynomial.eval_X, mul_comm]
      rw [hderiv] at hq_deriv_zero
      have hne1 : p.derivative.eval (r ^ m) ≠ 0 := by
        intro hd0
        have := hp_sep.eval₂_derivative_ne_zero (RingHom.id k) (by simpa using hpr)
        exact this (by simpa using hd0)
      have hne2 : (m : k) * r ^ (m - 1) ≠ 0 :=
        mul_ne_zero (Nat.cast_ne_zero.mpr hm) (pow_ne_zero _ hr_ne)
      exact mul_ne_zero hne1 hne2 hq_deriv_zero
    exact Module.End.isSemisimple_of_squarefree_aeval_eq_zero hq_sq hq_aeval
  -- Uniqueness of multiplicative Jordan decomposition
  have huniq : ∀ (a b : (Matrix I I k)ˣ), Commute a b → Module.End.IsSemisimple a.val.toLin' →
      IsNilpotent (b.val - 1) → a * b = z * (s * u) → a = z * s ∧ b = u := by
    intro a b hab ha hb_nil heq
    have ha_eq : a = z * s := by
      suffices hE : toE a = toE (z * s) by
        apply Units.ext
        exact Matrix.toLin'.injective hE
      -- Helper: if T semisimple, M nilpotent, Commute T M, then on maxGenEigenspace (T+M) μ, T acts as μ • id
      have hact : ∀ (T M : Module.End k (I → k)), Module.End.IsSemisimple T →
          IsNilpotent M → Commute T M →
          ∀ (μ : k) (v : I → k), v ∈ Module.End.maxGenEigenspace (T + M) μ → T v = μ • v := by
        intro T M hT hM hTM μ v hv
        obtain ⟨n, hn⟩ := (Module.End.mem_maxGenEigenspace _ _ _).mp hv
        -- T is diagonalizable over algebraically closed field k
        have htop : (⨆ l : k, Module.End.eigenspace T l) = ⊤ :=
          hT.iSup_eigenspace_eq_top
        have hmem_top : v ∈ ⨆ l : k, Module.End.eigenspace T l := by
          rw [htop]; trivial
        rw [Submodule.mem_iSup_iff_exists_finsupp] at hmem_top
        rcases hmem_top with ⟨f, hf, hsum⟩
        have hpres : ∀ (l : k) (j : ℕ) (w : I → k), w ∈ Module.End.eigenspace T l →
            ((T + M - μ • (1 : Module.End k (I → k))) ^ j) w ∈ Module.End.eigenspace T l := by
          intro l j
          induction j with
          | zero => intro w hw; simpa using hw
          | succ j ih =>
            intro w hw
            rw [pow_succ', mul_apply_eq_comp]
            set w' := ((T + M - μ • (1 : Module.End k (I → k))) ^ j) w
            have hw' : w' ∈ Module.End.eigenspace T l := ih w hw
            have hMw' : M w' ∈ Module.End.eigenspace T l := by
              rw [Module.End.mem_eigenspace_iff] at hw' ⊢
              have hc : T (M w') = M (T w') := by
                have := congrArg (fun (E : Module.End k (I → k)) => E w') hTM.eq
                simpa [mul_apply_eq_comp] using this
              rw [hc, hw', map_smul]
            have hTw' : T w' = l • w' := Module.End.mem_eigenspace_iff.mp hw'
            rw [Module.End.mem_eigenspace_iff]
            have hstep : (T + M - μ • (1 : Module.End k (I → k))) w' = (l - μ) • w' + M w' := by
              simp [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply,
                hTw', sub_smul, add_sub_right_comm]
            rw [hstep, map_add, map_smul, hTw', Module.End.mem_eigenspace_iff.mp hMw',
              smul_add, smul_comm]
        have hpow_eq : ∀ (l : k) (j : ℕ) (w : I → k), w ∈ Module.End.eigenspace T l →
            ((T + M - μ • (1 : Module.End k (I → k))) ^ j) w =
              (((l - μ) • (1 : Module.End k (I → k)) + M) ^ j) w := by
          intro l j
          induction j with
          | zero => intro w _; simp
          | succ j ih =>
            intro w hw
            rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, ih w hw]
            have hmem := hpres l j w hw
            rw [ih w hw] at hmem
            have hTw := Module.End.mem_eigenspace_iff.mp hmem
            simp [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply,
              hTw, sub_smul, add_sub_right_comm]
        have hzero : f.sum (fun l w =>
            ((T + M - μ • (1 : Module.End k (I → k))) ^ n) w) = 0 := by
          rw [← hsum, map_finsuppSum] at hn
          exact hn
        have hind : iSupIndep (fun l : k => Module.End.eigenspace T l) :=
          Module.End.eigenspaces_iSupIndep T
        have heach : ∀ l : k, ((T + M - μ • (1 : Module.End k (I → k))) ^ n) (f l) = 0 := by
          intro l₀
          by_cases hl₀ : l₀ ∈ f.support
          · set φ := (T + M - μ • (1 : Module.End k (I → k))) ^ n
            have hsum_eq0 : φ (f l₀) + ∑ l ∈ f.support.erase l₀, φ (f l) = 0 :=
              (Finset.add_sum_erase f.support (fun l => φ (f l)) hl₀).trans hzero
            have hmem_l₀ : φ (f l₀) ∈ Module.End.eigenspace T l₀ := hpres l₀ n (f l₀) (hf l₀)
            have hmem_rest : φ (f l₀) ∈ ⨆ l ≠ l₀, Module.End.eigenspace T l := by
              have heq_neg : φ (f l₀) = - ∑ l ∈ f.support.erase l₀, φ (f l) :=
                eq_neg_of_add_eq_zero_left hsum_eq0
              rw [heq_neg]
              refine neg_mem (Submodule.sum_mem _ fun l hl => ?_)
              have hne : l ≠ l₀ := (Finset.mem_erase.mp hl).1
              exact Submodule.mem_iSup_of_mem l (Submodule.mem_iSup_of_mem hne (hpres l n (f l) (hf l)))
            have hdisj : Disjoint (Module.End.eigenspace T l₀) (⨆ l ≠ l₀, Module.End.eigenspace T l) :=
              (iSupIndep_def.mp hind) l₀
            exact (Submodule.mem_bot k).mp (hdisj.le_bot ⟨hmem_l₀, hmem_rest⟩)
          · have : f l₀ = 0 := Finsupp.notMem_support_iff.mp hl₀
            simp [this]
        -- For l ≠ μ, (l - μ) • 1 + M is a unit, so f l = 0
        have hvan : ∀ l : k, l ≠ μ → f l = 0 := by
          intro l hl
          have h0 : (((l - μ) • (1 : Module.End k (I → k)) + M) ^ n) (f l) = 0 := by
            rw [← hpow_eq l n (f l) (hf l)]
            exact heach l
          have hc : Commute ((l - μ) • (1 : Module.End k (I → k))) M :=
            (Commute.one_left M).smul_left (l - μ)
          have hunit_base : IsUnit ((l - μ) • (1 : Module.End k (I → k))) := by
            rw [← Algebra.algebraMap_eq_smul_one]
            exact (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hl)).map (algebraMap k _)
          have hunit : IsUnit ((l - μ) • (1 : Module.End k (I → k)) + M) :=
            hM.isUnit_add_left_of_commute hunit_base hc.symm
          rcases hunit.pow n with ⟨U, hU⟩
          rw [← hU] at h0
          have := congrArg (fun w => (U⁻¹ : (Module.End k (I → k))ˣ).val w) h0
          simpa [← mul_apply_eq_comp] using this
        have hTv : T v = f.sum (fun l w => T w) := by
          rw [← hsum, map_finsuppSum]
        have hμv : μ • v = f.sum (fun l w => μ • w) := by
          rw [← hsum, Finsupp.smul_sum]
        rw [hTv, hμv]
        refine Finset.sum_congr rfl fun l _ => ?_
        by_cases hl : l = μ
        · subst hl
          exact Module.End.mem_eigenspace_iff.mp (hf l)
        · simp [hvan l hl]
      -- Apply hact to both decompositions of g = toE (z * (s * u))
      set T₁ := toE a
      set N₁ := (b.val - 1).toLin'
      set M₁ := T₁ * N₁
      set T₂ := toE (z * s)
      set N₂ := (u.val - 1).toLin'
      set M₂ := T₂ * N₂
      have hcomm1 : Commute T₁ N₁ := by
        show T₁ * N₁ = N₁ * T₁
        have hc : toE a * toE b = toE b * toE a := by
          rw [← htoE_mul, ← htoE_mul, hab.eq]
        have hN1_eq : N₁ = toE b - 1 := by
          ext v i; simp [N₁, toE, map_sub]
        rw [hN1_eq]
        calc T₁ * (toE b - 1) = T₁ * toE b - T₁ := by rw [mul_sub, mul_one]
          _ = toE b * T₁ - T₁ := by rw [show T₁ = toE a from rfl, hc]
          _ = (toE b - 1) * T₁ := by rw [sub_mul, one_mul]
      have hcomm2 : Commute T₂ N₂ := by
        show T₂ * N₂ = N₂ * T₂
        have hc : toE (z * s) * toE u = toE u * toE (z * s) := by
          rw [← htoE_mul, ← htoE_mul, hcomm_zsu.eq]
        have hN2_eq : N₂ = toE u - 1 := by
          ext v i; simp [N₂, toE, map_sub]
        rw [hN2_eq]
        calc T₂ * (toE u - 1) = T₂ * toE u - T₂ := by rw [mul_sub, mul_one]
          _ = toE u * T₂ - T₂ := by rw [show T₂ = toE (z * s) from rfl, hc]
          _ = (toE u - 1) * T₂ := by rw [sub_mul, one_mul]
      have hN1_nil : IsNilpotent N₁ := by
        rcases hb_nil with ⟨n, hn⟩
        refine ⟨n, ?_⟩
        have hpow_lin : ∀ j, (b.val - 1).toLin' ^ j = ((b.val - 1) ^ j).toLin' := by
          intro j
          induction j with
          | zero => ext v i; simp
          | succ j ih =>
            rw [pow_succ', ih, pow_succ']
            ext v i; simp [Matrix.toLin'_apply]
        rw [hpow_lin n, hn, map_zero]
      have hN2_nil : IsNilpotent N₂ := by
        rcases hu_nil with ⟨n, hn⟩
        refine ⟨n, ?_⟩
        have hpow_lin : ∀ j, (u.val - 1).toLin' ^ j = ((u.val - 1) ^ j).toLin' := by
          intro j
          induction j with
          | zero => ext v i; simp
          | succ j ih =>
            rw [pow_succ', ih, pow_succ']
            ext v i; simp [Matrix.toLin'_apply]
        rw [hpow_lin n, hn, map_zero]
      have hM1_nil : IsNilpotent M₁ := by
        rcases hN1_nil with ⟨n, hn⟩
        refine ⟨n, ?_⟩
        rw [show M₁ = T₁ * N₁ from rfl, hcomm1.mul_pow, hn, mul_zero]
      have hM2_nil : IsNilpotent M₂ := by
        rcases hN2_nil with ⟨n, hn⟩
        refine ⟨n, ?_⟩
        rw [show M₂ = T₂ * N₂ from rfl, hcomm2.mul_pow, hn, mul_zero]
      have hTM1 : Commute T₁ M₁ := Commute.mul_right (Commute.refl T₁) hcomm1
      have hTM2 : Commute T₂ M₂ := Commute.mul_right (Commute.refl T₂) hcomm2
      have hsum_eq : T₁ + M₁ = T₂ + M₂ := by
        have h1 : T₁ + M₁ = toE (a * b) := by
          have hN1_eq : N₁ = toE b - 1 := by ext v i; simp [N₁, toE, map_sub]
          rw [htoE_mul, show M₁ = T₁ * N₁ from rfl, hN1_eq, mul_sub, mul_one, add_sub_cancel]
        have h2 : T₂ + M₂ = toE (z * (s * u)) := by
          have hN2_eq : N₂ = toE u - 1 := by ext v i; simp [N₂, toE, map_sub]
          rw [← mul_assoc, htoE_mul, show M₂ = T₂ * N₂ from rfl, hN2_eq, mul_sub, mul_one, add_sub_cancel]
        rw [h1, h2, heq]
      -- Agree on all generalized eigenspaces, whose iSup is ⊤
      have hagree : ∀ μ : k, ∀ v ∈ Module.End.maxGenEigenspace (T₁ + M₁) μ, T₁ v = T₂ v := by
        intro μ v hv
        rw [hact T₁ M₁ ha hM1_nil hTM1 μ v hv]
        rw [hsum_eq] at hv
        rw [hact T₂ M₂ hzs_ss hM2_nil hTM2 μ v hv]
      have hgen_top : (⨆ μ : k, Module.End.maxGenEigenspace (T₁ + M₁) μ) = ⊤ :=
        Module.End.iSup_maxGenEigenspace_eq_top (T₁ + M₁)
      apply LinearMap.ext
      intro v
      have hv_top : v ∈ ⨆ μ : k, Module.End.maxGenEigenspace (T₁ + M₁) μ := by
        rw [hgen_top]; trivial
      rw [Submodule.mem_iSup_iff_exists_finsupp] at hv_top
      rcases hv_top with ⟨f, hf, hsum⟩
      rw [← hsum, map_finsuppSum, map_finsuppSum]
      exact Finset.sum_congr rfl fun μ _ => hagree μ (f μ) (hf μ)
    refine ⟨ha_eq, ?_⟩
    rw [ha_eq, mul_assoc] at heq
    exact mul_left_cancel (mul_left_cancel heq)
  exact ⟨hzs_ss, hcomm_zsu, huniq⟩
