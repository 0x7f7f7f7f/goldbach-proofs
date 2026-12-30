import Mathlib

theorem Conjectures.LanglandsBridges.DanusNormExponentRestoration : (by
  classical
  exact
    ∀ (G I X Y : Type) [Group G] [TopologicalSpace G] [Fintype I]
      (ord : I → X → G →* Multiplicative ℤ) (d : X → ℕ)
      (b : I → ℂˣ) (R : Subgroup G) (u : X → Y → G) (pair : I → Y → ℤ)
      (q : ℕ),
      let deg := fun i g => ∑ᶠ x, (d x : ℤ) * (ord i x g).toAdd
      1 < q →
      (∀ i g, {x | ord i x g ≠ 1}.Finite) →
      (∀ i, Continuous (deg i)) →
      (∀ i, ∀ g ∈ R, deg i g = 0) →
      (∀ i x y z, (ord i z (u x y)).toAdd = if z = x then pair i y else 0) →
      ∃ (χ : G →* ℂˣ) (t : I → ℂ), Continuous χ ∧ R ≤ χ.ker ∧
        (∀ K : Subgroup G, IsCompact (K : Set G) → K ≤ χ.ker) ∧
        (∀ i, (q : ℂ) ^ (-t i) = (b i).val) ∧
        (∀ g, (χ g).val = ∏ i, ((q : ℂ) ^ (-(deg i g) : ℤ)) ^ (t i)) ∧
        ∀ x y, χ (u x y) = ∏ i, (b i ^ d x) ^ pair i y) := by
  intro G I X Y _ _ _ ord d b R u pair q deg hq hfin hc hR hpair
  classical
  have hsupp : ∀ i g, (Function.support fun x => (d x : ℤ) * (ord i x g).toAdd).Finite := by
    intro i g
    refine (hfin i g).subset fun x hx => ?_
    intro h; apply hx; simp [h]
  have hadd : ∀ i g h, deg i (g * h) = deg i g + deg i h := by
    intro i g h
    simp only [deg, map_mul, toAdd_mul, mul_add]
    exact finsum_add_distrib (hsupp i g) (hsupp i h)
  have hzero : ∀ i, deg i 1 = 0 := by intro i; simp [deg]
  let χ : G →* ℂˣ :=
    { toFun := fun g => ∏ i, b i ^ deg i g
      map_one' := by simp [hzero]
      map_mul' := fun g h => by simp [hadd, zpow_add, Finset.prod_mul_distrib] }
  have hχ : ∀ g, χ g = ∏ i, b i ^ deg i g := fun _ => rfl
  have hcont : Continuous χ := by
    change Continuous fun g => ∏ i, b i ^ deg i g
    refine continuous_finsetProd _ fun i _ => ?_
    exact (continuous_of_discreteTopology (f := fun n : ℤ => b i ^ n)).comp (hc i)
  have hR' : R ≤ χ.ker := fun g hg => by
    rw [MonoidHom.mem_ker, hχ]; simp [hR _ g hg]
  have hK : ∀ K : Subgroup G, IsCompact (K : Set G) → K ≤ χ.ker := by
    intro K hKc g hg
    have hpow : ∀ i (n : ℕ), deg i (g ^ n) = n * deg i g := by
      intro i n
      induction n with
      | zero => simp [hzero]
      | succ n ih => rw [pow_succ, hadd, ih]; push_cast; ring
    have h0 : ∀ i, deg i g = 0 := by
      intro i
      obtain ⟨M, hM⟩ := ((hKc.image (hc i)).finite_of_discrete.image Int.natAbs).bddAbove
      by_contra hne
      have h1 := hM ⟨_, ⟨g ^ (M + 1), K.pow_mem hg _, rfl⟩, rfl⟩
      rw [hpow, Int.natAbs_mul, Int.natAbs_natCast] at h1
      have := Int.natAbs_pos.2 hne
      nlinarith
    rw [MonoidHom.mem_ker, hχ]; simp [h0]
  have hu : ∀ x y, χ (u x y) = ∏ i, (b i ^ d x) ^ pair i y := by
    intro x y
    rw [hχ]
    refine Finset.prod_congr rfl fun i _ => ?_
    have : deg i (u x y) = d x * pair i y := by
      simp only [deg, hpair, mul_ite, mul_zero]
      rw [finsum_eq_single _ x fun z hz => if_neg hz, if_pos rfl]
    rw [this, zpow_mul, zpow_natCast]
  have hq1 : (1 : ℝ) < q := by exact_mod_cast hq
  have hL : 0 < Real.log q := Real.log_pos hq1
  have hLc : (Real.log q : ℂ) ≠ 0 := by exact_mod_cast hL.ne'
  have hq0 : (q : ℂ) ≠ 0 := by exact_mod_cast (show q ≠ 0 by omega)
  have hlogq : Complex.log q = (Real.log q : ℂ) := (Complex.natCast_log).symm
  let t : I → ℂ := fun i => -Complex.log (b i) / (Real.log q : ℂ)
  have ht : ∀ i, (q : ℂ) ^ (-t i) = (b i).val := by
    intro i
    rw [Complex.cpow_def_of_ne_zero hq0, hlogq]
    have : (Real.log q : ℂ) * -t i = Complex.log (b i) := by
      simp only [t]; field_simp
    rw [this, Complex.exp_log (b i).ne_zero]
  refine ⟨χ, t, hcont, hR', hK, ht, fun g => ?_, hu⟩
  rw [hχ, Units.coe_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Units.val_zpow_eq_zpow_val, ← ht i]
  set n := deg i g
  rcases eq_or_ne n 0 with h0 | hn
  · rw [h0]; simp
  have hqn : ((q : ℂ) ^ (-n)) ≠ 0 := zpow_ne_zero _ hq0
  rw [Complex.cpow_def_of_ne_zero hqn, Complex.cpow_def_of_ne_zero hq0, hlogq, ← Complex.exp_int_mul]
  congr 1
  have : Complex.log ((q : ℂ) ^ (-n)) = ((-n : ℤ) : ℂ) * (Real.log q : ℂ) := by
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_zpow, ← Complex.ofReal_log (by positivity),
      Real.log_zpow]
    push_cast; rfl
  rw [this]; push_cast; ring
