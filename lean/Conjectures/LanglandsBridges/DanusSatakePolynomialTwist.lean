import Mathlib

theorem Conjectures.LanglandsBridges.DanusSatakePolynomialTwist : (by
  classical
  exact
    ∀ (G I X Y : Type) [Group G] [TopologicalSpace G] [Fintype I]
      (ord : I → X → G →* Multiplicative ℤ) (d : X → ℕ)
      (b : I → ℂˣ) (R : Subgroup G) (u : X → Y → G) (pair : I → Y → ℤ)
      (K : X → Subgroup G) (s : X → I → ℂˣ),
      let deg := fun i g => ∑ᶠ x, (d x : ℤ) * (ord i x g).toAdd
      let ev := fun (t : I → ℂˣ) (y : Y) => (∏ i, t i ^ pair i y).val
      (∀ i g, {x | ord i x g ≠ 1}.Finite) →
      (∀ i, Continuous (deg i)) →
      (∀ i, ∀ g ∈ R, deg i g = 0) →
      (∀ i x y z, (ord i z (u x y)).toAdd = if z = x then pair i y else 0) →
      (∀ x, IsCompact (K x : Set G)) →
      ∃ χ : G →* ℂˣ, Continuous χ ∧ R ≤ χ.ker ∧
        (∀ g, χ g = ∏ i, b i ^ deg i g) ∧
        ∀ x (l r : Y → G) (h : Y →₀ ℂ),
          (∀ y, l y ∈ K x ∧ r y ∈ K x) →
          h.sum (fun y c => c * (χ (l y * u x y * r y)).val * ev (s x) y) =
          h.sum (fun y c => c * ev (fun i => b i ^ d x * s x i) y)) := by
  intro G I X Y _ _ _ ord d b R u pair K s deg ev hfin hc hR hpair hKc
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
  refine ⟨χ, hcont, hR', hχ, fun x l r h hlr => ?_⟩
  refine Finset.sum_congr rfl fun y _ => ?_
  have hl : χ (l y) = 1 := hK _ (hKc x) (hlr y).1
  have hr : χ (r y) = 1 := hK _ (hKc x) (hlr y).2
  simp only [map_mul, hl, hr, one_mul, mul_one, hu, ev, mul_zpow, Finset.prod_mul_distrib,
    Units.val_mul, mul_assoc]
