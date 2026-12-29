import Mathlib

section
namespace SatakeTwist

theorem character {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (rat : Subgroup G) {n : ℕ} (deg : Fin n → G →* Multiplicative ℤ) (a : Fin n → ℂˣ)
    (hop : ∀ j, IsOpen ((deg j).ker : Set G)) (hr : ∀ j x, x ∈ rat → deg j x = 1) :
    ∃ ν : G →* ℂˣ, (∀ g, ν g = ∏ j, a j ^ (deg j g).toAdd) ∧ rat ≤ ν.ker ∧
      IsOpen (ν.ker : Set G) ∧ (∀ P : Subgroup G, IsCompact (P : Set G) → P ≤ ν.ker) := by
  classical
  let ν : G →* ℂˣ :=
    { toFun := fun x => ∏ j, a j ^ (deg j x).toAdd
      map_one' := by simp
      map_mul' := by
        intro x y
        rw [← Finset.prod_mul_distrib]
        apply Finset.prod_congr rfl
        intro j _
        rw [map_mul]
        exact zpow_add _ _ _ }
  have hker (x : G) (hx : ∀ j, deg j x = 1) : x ∈ ν.ker := by
    rw [MonoidHom.mem_ker]
    simp [ν,hx]
  refine ⟨ν,fun _ => rfl,fun x hx => hker x (fun j => hr j x hx),?_,?_⟩
  · apply ν.ker.isOpen_of_mem_nhds (g := 1)
    have ho := isOpen_iInter_of_finite hop
    exact Filter.mem_of_superset (ho.mem_nhds (Set.mem_iInter.mpr fun j => (deg j).ker.one_mem))
      (fun x hx => hker x (Set.mem_iInter.mp hx))
  · intro P hP x hx
    apply hker
    intro j
    have hc : Continuous (deg j) := by
      rw [continuous_iff_continuousAt]
      intro y
      apply (continuousAt_const (y := deg j y)).congr
      have hu : IsOpen ((fun z => y⁻¹ * z) ⁻¹' ((deg j).ker : Set G)) :=
        (hop j).preimage (continuous_const.mul continuous_id)
      have hy : y ∈ (fun z => y⁻¹ * z) ⁻¹' ((deg j).ker : Set G) := by
        change y⁻¹ * y ∈ (deg j).ker
        rw [inv_mul_cancel]
        exact (deg j).ker.one_mem
      filter_upwards [hu.mem_nhds hy] with z hz
      change y⁻¹ * z ∈ (deg j).ker at hz
      rw [MonoidHom.mem_ker,map_mul,map_inv,inv_mul_eq_one] at hz
      exact hz
    have hf := (hP.image hc).finite_of_discrete
    by_contra hne
    have hd : (deg j x).toAdd ≠ 0 := hne
    have hinj : Function.Injective (fun m : ℕ => deg j x ^ m) := by
      intro l m he
      have he' := congrArg Multiplicative.toAdd he
      simp only [toAdd_pow] at he'
      exact_mod_cast mul_right_cancel₀ hd he'
    refine hf.not_infinite ((Set.infinite_range_of_injective hinj).mono ?_)
    rintro _ ⟨m,rfl⟩
    exact ⟨x^m,P.pow_mem hx m,map_pow (deg j) x m⟩

end SatakeTwist
end

section
namespace SatakeTwist

theorem commute_iff {H : Type} [Group H] {n N : ℕ} (b : (Fin n → ℂˣ) →* H)
    (mat : H →* Matrix (Fin N) (Fin N) ℂ) (weight : Fin N → Fin n → ℤ)
    (hmat : Function.Injective mat)
    (hd : ∀ a, mat (b a) = Matrix.diagonal (fun x => ((∏ j, a j ^ weight x j : ℂˣ) : ℂ)))
    (h : H) :
    (∀ a, Commute (b a) h) ↔ ∀ w : Fin n → ℤ, ∀ x y,
      ((∑ j, weight x j * w j) < (∑ j, weight y j * w j) → mat h x y = 0) := by
  constructor
  · intro hc w x y hlt
    by_contra hne
    have hw : weight x = weight y := by
      funext i
      let t := Units.mk0 ((2 : ℝ) : ℂ) (by norm_num)
      let a := fun j : Fin n => if j = i then t else 1
      have he := congrArg mat (hc a).eq
      rw [map_mul, map_mul, hd] at he
      have hh := congrArg (fun M : Matrix (Fin N) (Fin N) ℂ => M x y) he
      simp only [Matrix.diagonal_mul, Matrix.mul_diagonal] at hh
      rw [mul_comm (mat h x y)] at hh
      have hj := mul_right_cancel₀ hne hh
      have eval (u : Fin N) :
          ((∏ j, a j ^ weight u j : ℂˣ) : ℂ) = (((2:ℝ) ^ weight u i : ℝ) : ℂ) := by
        rw [Finset.prod_eq_single_of_mem i (Finset.mem_univ _)]
        · rw [show a i = t by simp [a], Units.val_zpow_eq_zpow_val, Complex.ofReal_zpow]
          rfl
        · intro j _ hji
          simp [a, hji]
      rw [eval x, eval y] at hj
      exact (zpow_right_strictMono₀ (show (1:ℝ) < 2 by norm_num)).injective
        (Complex.ofReal_injective hj)
    rw [hw] at hlt
    exact lt_irrefl _ hlt
  · intro hp a
    apply hmat
    rw [map_mul, map_mul, hd]
    ext x y
    rw [Matrix.diagonal_mul, Matrix.mul_diagonal]
    by_cases hz : mat h x y = 0
    · simp [hz]
    have hw : weight x = weight y := by
      funext i
      have hle (w : Fin n → ℤ) : (∑ j, weight y j * w j) ≤ ∑ j, weight x j * w j :=
        le_of_not_gt (fun hlt => hz (hp w x y hlt))
      have h₁ := hle (fun j => if j = i then 1 else 0)
      have h₂ := hle (fun j => if j = i then -1 else 0)
      simp [mul_ite] at h₁ h₂
      omega
    rw [hw, mul_comm]

end SatakeTwist
end

section
namespace SatakeTwist

theorem finite_torus {H : Type} [Group H] {n : ℕ} (b : (Fin n → ℂˣ) →* H)
    (hf : (Set.range b).Finite) (a : Fin n → ℂˣ) : b a = 1 := by
  let : Finite b.range := hf
  let d := Nat.card b.range
  have hd : 0 < d := Nat.card_pos
  have hroot (i : Fin n) : ∃ z : ℂˣ, z ^ d = a i := by
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (a i : ℂ) hd
    have hn : z ≠ 0 := by
      intro h
      rw [h, zero_pow hd.ne'] at hz
      exact (a i).ne_zero hz.symm
    refine ⟨Units.mk0 z hn, Units.ext ?_⟩
    rw [Units.val_pow_eq_pow_val]
    exact hz
  choose z hz using hroot
  have he : z ^ d = a := by funext i; exact hz i
  have hu : b.rangeRestrict a = 1 := by
    rw [← he, map_pow]
    exact pow_card_eq_one'
  exact congrArg Subtype.val hu

end SatakeTwist
end

section
namespace SatakeTwist

theorem group_weights {G W P D : Type} [AddCommGroup P] [Module ℂ P] [DecidableEq D]
    (S : Finset G) (T : Finset W) (E : G → D) (F : W → D) (f : G → ℂ)
    (c : W → ℂ) (v : G → P) (x : P) (z : D → ℂ)
    (he : ∀ d, (∑ g ∈ S.filter (fun g => E g = d), f g • v g) =
      (∑ w ∈ T.filter (fun w => F w = d), c w) • x) :
    (∑ g ∈ S, f g • (z (E g) • v g)) = (∑ w ∈ T, c w * z (F w)) • x := by
  let U := S.image E ∪ T.image F
  have hs : ∀ g ∈ S, E g ∈ U := fun g hg => Finset.mem_union_left _ (Finset.mem_image_of_mem E hg)
  have ht : ∀ w ∈ T, F w ∈ U := fun w hw => Finset.mem_union_right _ (Finset.mem_image_of_mem F hw)
  rw [← Finset.sum_fiberwise_of_maps_to hs, ← Finset.sum_fiberwise_of_maps_to ht, Finset.sum_smul]
  apply Finset.sum_congr rfl
  intro d _
  calc
    _ = z d • (∑ g ∈ S.filter (fun g => E g = d), f g • v g) := by
      rw [Finset.smul_sum]
      apply Finset.sum_congr rfl
      intro g hg
      rw [(Finset.mem_filter.mp hg).2, smul_comm]
    _ = _ := by
      rw [he d, ← mul_smul, mul_comm, Finset.sum_mul]
      congr 1
      exact Finset.sum_congr rfl fun w hw => by rw [(Finset.mem_filter.mp hw).2]

end SatakeTwist
end

theorem Conjectures.LanglandsBridges.CentralSatakeTwistRigidity : (by
  classical
  exact
    ∀ (G V H A Y W Γ : Type) [Group Γ] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
      [Group H] [CommGroup A] (rat : Subgroup G)
      (n : ℕ) (deg : Fin n → G →* Multiplicative ℤ)
      (d : V → ℕ) (K : V → Subgroup G)
      (L H₀ : Subgroup H) (Z : (Fin n → ℂˣ) →* A) (i : A →* H)
      (b : A) (t : V → A) (phi : V → H)
      (r δ : Γ → H) (N : ℕ)
      (mat : H →* Matrix (Fin N) (Fin N) ℂ) (weight : Fin N → Fin n → ℤ)
      (supp : V → Y → Finset G) (f : V → Y → G → ℂ)
      (weights : V → Y → Finset W) (c : V → Y → W → ℂ)
      (mu : V → W → A →* ℂˣ) (wt : V → W → Fin n → ℤ),
      let z := fun (a : Fin n → ℂˣ) (v : Fin n → ℤ) => ∏ j, a j ^ v j
      let E := fun (g : G) j => (deg j g).toAdd
      let F := fun v (w : W) j => (d v : ℤ) * wt v w j
      let sat := fun (s : V → A) v y =>
        ∑ w ∈ weights v y, c v y w * (mu v w (s v) : ℂ)
      (∀ j, IsOpen ((deg j).ker : Set G)) →
      (∀ j x, (x ∈ rat → deg j x = 1)) →
      (∀ v, IsCompact (K v : Set G)) →
      b ∈ Z.range →
      Function.Injective i → (∀ x, i x ∈ L) →
      (∀ (v : V) a w, mu v w (Z a) = z a (wt v w)) →
      (∀ a h, (h ∈ L → Commute (i (Z a)) h)) →
      (∀ a v, Commute (i (Z a)) (phi v)) →
      (∀ a g, Commute (i (Z a)) (δ g)) →
      (∀ g, ∃ x ∈ L, r g = x * δ g) →
      L ≤ H₀ → (L ≠ H₀ → ∃ a, i (Z a) ≠ 1) →
      Function.Injective mat →
      (∀ a, mat (i (Z a)) = Matrix.diagonal (fun x => (z a (weight x) : ℂ))) →
      let par := fun (w : Fin n → ℤ) (h : H) =>
        ∀ x y, ((∑ j, weight x j * w j) < (∑ j, weight y j * w j) → mat h x y = 0)
      ∃ (a : Fin n → ℂˣ) (ν : G →* ℂˣ), Z a = b ∧
        (∀ g, ν g = z a (E g)) ∧ rat ≤ ν.ker ∧ IsOpen (ν.ker : Set G) ∧
        (∀ P : Subgroup G, (IsCompact (P : Set G) → P ≤ ν.ker)) ∧
        (∀ v, i (b ^ d v * t v) * phi v = i b ^ d v * (i (t v) * phi v)) ∧
        ((∀ w, ((∀ g, par w (r g)) → ∀ h ∈ H₀, par w h)) →
          Set.Finite {c : H | c ∈ H₀ ∧ (∀ h ∈ H₀, Commute c h) ∧
            (∀ g, Commute c (δ g))} → L = H₀ ∧ b = 1) ∧
        ∀ (P : Type) [AddCommGroup P] [Module ℂ P]
          (π : G →* Module.End ℂ P),
          ∃ τ : G →* Module.End ℂ P,
            (∀ g x, τ g x = (ν g : ℂ) • π g x) ∧
            (∀ v x, ((∀ h ∈ K v, τ h x = x) ↔ ∀ h ∈ K v, π h x = x)) ∧
            ∀ v y (x : P), ((∀ h ∈ K v, π h x = x) →
              (∀ D : Fin n → ℤ,
                (∑ g ∈ (supp v y).filter (fun g => E g = D), f v y g • π g x) =
                  (∑ w ∈ (weights v y).filter (fun w => F v w = D),
                    c v y w * (mu v w (t v) : ℂ)) • x) →
              (∑ g ∈ supp v y, f v y g • τ g x) =
                sat (fun v => b ^ d v * t v) v y • x)) := by
  classical
  intro G V H A Y W Γ _ _ _ _ _ _ rat n deg d K L H₀ Z i b t phi r δ N mat weight
    supp f weights c mu wt z E F sat hop hrat hK hb hi hL hmu hc _hphi hδ hr hle hne hmat hd par
  obtain ⟨a, ha⟩ := hb
  obtain ⟨ν, hν, hker, hopen, hcompact⟩ := SatakeTwist.character rat deg a hop hrat
  have hn (g : G) : ν g = z a (E g) := hν g
  refine ⟨a,ν,ha,hn,hker,hopen,hcompact,fun v => by rw [map_mul, map_pow, mul_assoc],?_,?_⟩
  · intro hpar hfinite
    let B := i.comp Z
    have iffC (h : H) : (∀ a, Commute (B a) h) ↔ ∀ w, par w h :=
      SatakeTwist.commute_iff B mat weight hmat hd h
    have hpr (w : Fin n → ℤ) (g : Γ) : par w (r g) := by
      apply (iffC (r g)).mp _ w
      intro u
      obtain ⟨l, hl, he⟩ := hr g
      rw [he]
      exact (hc u l hl).mul_right (hδ u g)
    have hf : (Set.range B).Finite := by
      apply hfinite.subset
      rintro _ ⟨u,rfl⟩
      exact ⟨hle (hL _), fun h hh => (iffC h).mpr (fun w => hpar w (hpr w) h hh) u, hδ u⟩
    have hz := SatakeTwist.finite_torus B hf
    refine ⟨?_, hi ?_⟩
    · by_contra h
      obtain ⟨u, hu⟩ := hne h
      exact hu (hz u)
    · rw [← ha, map_one]
      exact hz a
  · intro P _ _ π
    let τ : G →* Module.End ℂ P :=
      { toFun := fun g => (ν g : ℂ) • π g
        map_one' := by simp
        map_mul' := by
          intro g g'
          apply LinearMap.ext
          intro x
          simp [mul_smul]
          exact smul_comm _ _ _ }
    have ht (g : G) (x : P) : τ g x = (ν g : ℂ) • π g x := rfl
    refine ⟨τ, ht, ?_, ?_⟩
    · intro v x
      have hk (g : G) (hg : g ∈ K v) : τ g x = π g x := by
        rw [ht, MonoidHom.mem_ker.mp (hcompact (K v) (hK v) hg)]
        simp
      exact forall_congr' fun g => forall_congr' fun hg => by rw [hk g hg]
    · intro v y x _hx hsum
      have hz (w : W) : z a (F v w) = (mu v w b) ^ d v := by
        rw [← ha, hmu, show z a (wt v w) = ∏ j, a j ^ wt v w j from rfl,
          ← Finset.prod_pow]
        apply Finset.prod_congr rfl
        intro j _
        change a j ^ ((d v : ℤ) * wt v w j) = _
        rw [mul_comm, zpow_mul, zpow_natCast]
      have he := SatakeTwist.group_weights (supp v y) (weights v y) E (F v) (f v y)
        (fun w => c v y w * (mu v w (t v) : ℂ)) (fun g => π g x) x
        (fun D => (z a D : ℂ)) hsum
      simp only [ht, hn]
      refine he.trans (congrArg (fun q : ℂ => q • x) ?_)
      unfold sat
      apply Finset.sum_congr rfl
      intro w _
      rw [hz, map_mul, map_pow, Units.val_mul]
      ring
