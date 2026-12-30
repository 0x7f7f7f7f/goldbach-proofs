import Mathlib

private theorem unitBalls {K : Type} [NormedField K] [IsUltrametricDist K]
    (ε : ℝ) (hp : 0 < ε) (hl : ε ≤ 1) :
    ∃ S : Subgroup Kˣ, ∀ x : Kˣ, x ∈ S ↔ ‖(x : K) - 1‖ < ε := by
  have unitNorm (x : Kˣ) (hx : ‖(x : K) - 1‖ < ε) : ‖(x : K)‖ = 1 := by
    have h : ‖(x : K) - 1‖ < ‖(1 : K)‖ := by rw [norm_one]; exact hx.trans_le hl
    simpa using (IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm h.ne).trans
      (max_eq_right h.le)
  refine ⟨{ carrier := {x : Kˣ | ‖(x : K) - 1‖ < ε}
            one_mem' := by simpa using hp
            mul_mem' := ?_
            inv_mem' := ?_ }, fun _ => Iff.rfl⟩
  · intro x y hx hy
    change ‖(x : K) * (y : K) - 1‖ < ε
    rw [show (x : K) * (y : K) - 1 = x.val * (y.val - 1) + (x.val - 1) by ring]
    apply lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _)
    rw [norm_mul, unitNorm x hx, one_mul]
    exact max_lt hy hx
  · intro x hx
    change ‖(↑x⁻¹ : K) - 1‖ < ε
    rw [show (↑x⁻¹ : K) - 1 = (↑x⁻¹ : K) * (1 - (x : K)) by
      rw [mul_sub, mul_one, Units.inv_mul]]
    rw [norm_mul, Units.val_inv_eq_inv_val, norm_inv, unitNorm x hx, inv_one, one_mul,
      norm_sub_rev]
    exact hx

private theorem noTorsion {K : Type} [NormedField K] (d : ℕ) (hd : 0 < d) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ ∀ x : Kˣ, x^d = 1 → ‖(x : K) - 1‖ < ε → x = 1 := by
  have : NeZero d := ⟨hd.ne'⟩
  let T := Set.range (fun x : rootsOfUnity d K => (x.val : K)) \ {1}
  have hf : T.Finite := (Set.finite_range _).sdiff
  have h1 : (1 : K) ∈ Tᶜ := fun h => h.2 rfl
  obtain ⟨r, hr, hs⟩ := Metric.isOpen_iff.mp hf.isClosed.isOpen_compl _ h1
  refine ⟨min r 1, lt_min hr zero_lt_one, min_le_right _ _, ?_⟩
  intro x he hx
  have hb : (x : K) ∈ Metric.ball (1 : K) r := by
    rw [Metric.mem_ball, dist_eq_norm]
    exact hx.trans_le (min_le_left _ _)
  by_contra h
  exact hs hb ⟨⟨⟨x, (mem_rootsOfUnity d x).mpr he⟩, rfl⟩, fun hx => h (Units.ext hx)⟩

private theorem extendRoot {K : Type} [NormedField K] [IsAlgClosed K]
    (S : Subgroup Kˣ) (f : S →* Kˣ) :
    ∃ g : Kˣ →* Kˣ, ∀ x : S, g x.val = f x := by
  let dn : DivisibleBy (Additive Kˣ) ℕ := divisibleByOfSMulRightSurj _ _ fun {n} hn x => by
    obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq x.toMul.val (Nat.pos_of_ne_zero hn)
    have hy0 : y ≠ 0 := by
      intro he
      rw [he, zero_pow hn] at hy
      exact x.toMul.ne_zero hy.symm
    refine ⟨Additive.ofMul (Units.mk0 y hy0), Additive.toMul.injective ?_⟩
    change (Units.mk0 y hy0) ^ n = x.toMul
    exact Units.ext hy
  let dz : DivisibleBy (Additive Kˣ) ℤ := AddGroup.divisibleByIntOfDivisibleByNat _
  obtain ⟨g, hg⟩ := (Module.Baer.of_divisible (Additive Kˣ)).extension_property_addMonoidHom
    S.subtype.toAdditive (fun _ _ h => Additive.toMul.injective (Subtype.ext
      (Additive.ofMul.injective h))) f.toAdditive
  refine ⟨MonoidHom.toAdditive.symm g, fun x => ?_⟩
  exact congrArg Additive.toMul (DFunLike.congr_fun hg (Additive.ofMul x))

open Polynomial in
private theorem nearby {K : Type} [NormedField K] [IsAlgClosed K] (d : ℕ) (hd : 0 < d)
    (ε : ℝ) (he : 0 < ε) (x : Kˣ) (h : ‖(x:K) - 1‖ < ε ^ d) :
    ∃ y : Kˣ, y ^ d = x ∧ ‖(y:K)-1‖ < ε := by
  let f : K[X] := X ^ d - C (x : K)
  have sp := IsAlgClosed.splits f
  have hcard : f.roots.card = d := sp.natDegree_eq_card_roots.symm.trans (natDegree_X_pow_sub_C _)
  have hprod : (f.roots.map fun z => ‖(1 : K) - z‖).prod < ε ^ d := by
    rw [← Multiset.norm_prod_map f.roots (fun z => (1 : K) - z),
      ← sp.eval_eq_prod_roots_of_monic (monic_X_pow_sub_C _ hd.ne') 1]
    simpa [f, norm_sub_rev (x : K) 1] using h
  obtain ⟨z, hz, hlt⟩ : ∃ z ∈ f.roots, ‖(1 : K) - z‖ < ε := by
    by_contra! no
    have lower := Multiset.prod_map_le_prod_map₀ (fun _ : K => ε)
      (fun z => ‖(1 : K) - z‖) (fun _ _ => he.le) no
    rw [Multiset.map_const', Multiset.prod_replicate, hcard] at lower
    exact hprod.not_ge lower
  have eq : z ^ d = (x : K) := (mem_nthRoots hd).mp hz
  have hn : z ≠ 0 := by
    rintro rfl
    exact x.ne_zero (eq.symm.trans (zero_pow hd.ne'))
  exact ⟨Units.mk0 z hn, Units.ext (by rw [Units.val_pow_eq_pow_val]; exact eq),
    (norm_sub_rev z 1).trans_lt hlt⟩

set_option maxHeartbeats 1000000 in

theorem Conjectures.GeneralizedRamanujan.CompactCharacterRoot : (by
  classical
  exact ∀ (K A : Type) [NormedField K] [IsAlgClosed K] [IsUltrametricDist K]
    [Group A] [TopologicalSpace A] [CompactSpace A]
    (δ : A →* Kˣ) (d : ℕ), 0 < d → Continuous (fun x => (δ x : K)) →
    ∃ χ : A →* Kˣ, Continuous (fun x => (χ x : K)) ∧
      Set.Finite (Set.range (fun x => δ x / χ x ^ d)) ∧
      ∀ x, δ x = 1 → χ x = 1) := by
  intro K A _ _ _ _ _ _ δ d hd hc
  classical
  obtain ⟨ε,he,hel,nt⟩ := noTorsion (K := K) d hd
  obtain ⟨U,hU⟩ := unitBalls (K := K) ε he hel
  obtain ⟨S,hS⟩ := unitBalls (K := K) (ε^d) (by positivity) (pow_le_one₀ he.le hel)
  have uniq (x y : Kˣ) (hx : x ∈ U) (hy : y ∈ U) (eq : x ^ d = y ^ d) : x = y := by
    apply div_eq_one.mp
    apply nt
    · rw [div_pow,eq,div_self']
    · exact (hU _).mp (U.div_mem hx hy)
  choose f hf hnear using (fun x : S => nearby d hd ε he x.val ((hS _).mp x.property))
  have inU (x : S) : f x ∈ U := (hU _).mpr (hnear _)
  let φ : S →* Kˣ :=
    { toFun := f
      map_one' := uniq _ _ (inU 1) U.one_mem (by rw [hf,one_pow];rfl)
      map_mul' := fun x y => uniq _ _ (inU _) (U.mul_mem (inU x) (inU y))
        (by rw [hf,mul_pow,hf,hf];rfl) }
  obtain ⟨g,hg⟩ := extendRoot S φ
  have around (x : Kˣ) (hx : ‖(x:K)-1‖ < ε ^ d) : g x ∈ U ∧ (g x)^d = x := by
    let y : S := ⟨x,(hS _).mpr hx⟩
    have w : g x = f y := hg y
    rw [w]
    exact ⟨inU y,hf y⟩
  let χ := g.comp δ
  let W (b : ℝ) (a : A) := {x : A | ‖(δ x : K) / (δ a : K) - 1‖ < b ^ d}
  have op (b : ℝ) (a : A) : IsOpen (W b a) :=
    isOpen_lt (((hc.div_const _).sub continuous_const).norm) continuous_const
  have mem (b : ℝ) (hb : 0 < b) (a : A) : a ∈ W b a := by
    simp [W, (δ a).ne_zero,pow_pos hb]
  refine ⟨χ,continuous_iff_continuousAt.mpr ?_,?_, fun x hx => by simp [χ,hx]⟩
  · intro a
    apply Metric.tendsto_nhds.mpr
    intro η heta
    have pn := norm_pos_iff.mpr (χ a).ne_zero
    let b := min ε (η / ‖(χ a : K)‖)
    have pb : 0 < b := lt_min he (div_pos heta pn)
    filter_upwards [(op b a).mem_nhds (mem b pb a)] with x hx
    let z := δ x / δ a
    have h : ‖(z : K)-1‖ < b^d := by unfold z;rw [Units.val_div_eq_div_val];exact hx
    have hz := around z (h.trans_le (pow_le_pow_left₀ pb.le (min_le_left _ _) d))
    obtain ⟨y,ey,hy⟩ := nearby d hd b pb z h
    have gy := uniq (g z) y hz.1 ((hU y).mpr (hy.trans_le (min_le_left _ _))) (hz.2.trans ey.symm)
    have gy' : (χ x : K) / (χ a : K) = (y : K) := by
      unfold z at gy
      rw [map_div] at gy
      rw [← Units.val_div_eq_div_val];exact congrArg Units.val gy
    have sm := hy.trans_le (min_le_right ε (η / ‖(χ a : K)‖))
    rw [← gy', div_sub_one (χ a).ne_zero,norm_div] at sm
    rw [dist_eq_norm]
    exact (div_lt_div_iff_of_pos_right pn).mp sm
  · obtain ⟨s,hs⟩ := isCompact_univ.elim_finite_subcover (W ε) (op ε)
      (fun x _ => Set.mem_iUnion.mpr ⟨x,mem ε he x⟩)
    refine (s.finite_toSet.image (fun a => δ a / χ a ^ d)).subset ?_
    rintro _ ⟨x,rfl⟩
    obtain ⟨a,ha⟩ := Set.mem_iUnion.mp (hs (Set.mem_univ x))
    obtain ⟨ha,hw⟩ := Set.mem_iUnion.mp ha
    have eq := (around (δ x / δ a) (by rw [Units.val_div_eq_div_val];exact hw)).2
    rw [map_div,div_pow] at eq
    refine ⟨a,ha,?_⟩
    change δ a / g (δ a) ^ d = δ x / g (δ x) ^ d
    exact div_eq_div_iff_mul_eq_mul.mpr (by
      have e := div_eq_div_iff_mul_eq_mul.mp eq
      simpa only [mul_comm,mul_left_comm,mul_assoc] using e)
