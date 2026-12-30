import Mathlib

theorem Conjectures.LanglandsBridges.AssemblyPowerTwistTransfer : (by
  classical
  exact
    ∀ (k : Type) [Field k] [Fintype k],
      let P := {p : Polynomial k // p.Monic ∧ Irreducible p}
      let I := Option P
      letI : DecidableEq I := Classical.typeDecidableEq _
      let ν : I → Valuation (RatFunc k) (WithZero (Multiplicative ℤ)) := fun i =>
        Option.elim i (RatFunc.inftyValuation k) fun p =>
          let m : IsDedekindDomain.HeightOneSpectrum (Polynomial k) :=
            ⟨Ideal.span {p.val}, (Ideal.span_singleton_prime p.2.2.ne_zero).mpr p.2.2.prime,
              mt Ideal.span_singleton_eq_bot.mp p.2.2.ne_zero⟩
          m.valuation (RatFunc k)
      let F := fun i => UniformSpace.Completion (WithVal (ν i))
      let L := fun i => (F i)ˣ
      ∃ v : ∀ i, L i →* Multiplicative ℤ, (∀ i g, (v i g).toAdd = -(Valued.v g.val).log) ∧
      let K : ∀ i, Subgroup (L i) := fun i => (v i).ker
      let A := RestrictedProduct L (fun i => (K i : Set (L i))) Filter.cofinite
      let d := fun i : I => Option.elim i 1 (fun p => p.val.natDegree)
      ∃ D : (RatFunc k)ˣ →* A, Function.Injective D ∧
        (∀ x i, (D x i).val = (↑(WithVal.toVal (ν i) x.val) : F i)) ∧
        (∀ i, ∃ g : L i, (v i g).toAdd = 1) ∧
        ∀ χ : A →* ℂˣ, (∀ y, χ (D y) = 1) → (∀ x : A, (∀ i, x i ∈ K i) → χ x = 1) →
          (∃! a : ℂˣ, ∀ i g, χ (RestrictedProduct.mulSingle K i g) =
            (a ^ d i) ^ (v i g).toAdd) ∧
          ∀ (n : ℤ) (b : ℂˣ), ∃ α : I → ℂˣ,
            (∃ V : Submodule ℂ (A → ℂ), Module.finrank ℂ V = 1 ∧
              ∃ ρ : Representation ℂ A V,
                (∀ g f x, (ρ g f).val x = f.val (x * g)) ∧
                (∀ f : V, IsLocallyConstant f.val ∧ ∀ y ∈ D.range, ∀ x, f.val (y * x) = f.val x) ∧
                (∀ f : V, f ≠ 0 → Submodule.span ℂ (Set.range (fun g => ρ g f)) = ⊤) ∧
                (∀ f : V, IsLocallyConstant (fun g => ρ g f)) ∧
                (∀ f : V, ∀ x : A, (∀ i, x i ∈ K i) → ρ x f = f) ∧
                (∀ i g f, ρ (RestrictedProduct.mulSingle K i g) f =
                  ((α i ^ (v i g).toAdd : ℂˣ) : ℂ) • f) ∧
                ∃ f : V, f ≠ 0 ∧ ∀ i g, (v i g).toAdd = 1 →
                  ρ (RestrictedProduct.mulSingle K i g) f = ((α i : ℂˣ) : ℂ) • f) ∧
            ∀ i g, α i ^ (v i g).toAdd = χ (RestrictedProduct.mulSingle K i g) ^ n *
              (b ^ d i) ^ (v i g).toAdd) := by
  classical
  intro k _ _ P I ν F L
  letI instI : DecidableEq I := Classical.typeDecidableEq _
  have core : ∀ (a : ℂˣ) (I X : Type) (L : I → Type) [DecidableEq I] [Group X] [∀ i, Group (L i)] [∀ i, TopologicalSpace (L i)] [∀ i, IsTopologicalGroup (L i)]
      (v : ∀ i, L i →* Multiplicative ℤ) (K : ∀ i, Subgroup (L i)) (hK : ∀ i, K i = (v i).ker) (hKo : ∀ i, IsOpen (K i : Set (L i))) (d : I → ℕ)
      (D : X →* RestrictedProduct L (fun i => (K i : Set (L i))) Filter.cofinite),
      (∀ x, ∃ s : Finset I, (∀ i ∉ s, (v i (D x i)).toAdd = 0) ∧ ∑ i ∈ s, (d i : ℤ) * (v i (D x i)).toAdd = 0) →
      ∃ V : Submodule ℂ (RestrictedProduct L (fun i => (K i : Set (L i))) Filter.cofinite → ℂ), Module.finrank ℂ V = 1 ∧
          ∃ ρ : Representation ℂ (RestrictedProduct L (fun i => (K i : Set (L i))) Filter.cofinite) V,
            (∀ g f x, (ρ g f).val x = f.val (x * g)) ∧
            (∀ f : V, IsLocallyConstant f.val ∧ ∀ y ∈ D.range, ∀ x, f.val (y * x) = f.val x) ∧
            (∀ f : V, f ≠ 0 → Submodule.span ℂ (Set.range (fun g => ρ g f)) = ⊤) ∧
            (∀ f : V, IsLocallyConstant (fun g => ρ g f)) ∧
            (∀ f : V, ∀ g : RestrictedProduct L (fun i => (K i : Set (L i))) Filter.cofinite, (∀ i, g i ∈ K i) → ρ g f = f) ∧
            (∀ i g f, ρ (RestrictedProduct.mulSingle K i g) f =
              (((a ^ d i) ^ (v i g).toAdd : ℂˣ) : ℂ) • f) ∧
            ∃ f : V, f ≠ 0 ∧ ∀ i g, (v i g).toAdd = 1 →
              ρ (RestrictedProduct.mulSingle K i g) f = ((a ^ d i : ℂˣ) : ℂ) • f := by
    intro a I X L _ _ _ _ _ v K hK hKo d D hD
    haveI : Fact (∀ i, IsOpen (K i : Set (L i))) := ⟨hKo⟩
    let e : ∀ i, L i →* ℂˣ := fun i => (zpowersHom ℂˣ (a ^ d i)).comp (v i)
    have he : ∀ i g, e i g = (a ^ d i) ^ (v i g).toAdd := fun i g => rfl
    have heK : ∀ i, ∀ g ∈ K i, e i g = 1 := by
      intro i g hg
      rw [hK] at hg
      have h1 : v i g = 1 := hg
      rw [he, h1, toAdd_one, zpow_zero]
    have hfin : ∀ g : RestrictedProduct L (fun i => (K i : Set (L i))) Filter.cofinite, (Function.mulSupport fun i => e i (g i)).Finite := by
      intro g
      refine (Filter.eventually_cofinite.1 g.2).subset ?_
      intro i hi hgi
      exact hi (heK i _ hgi)
    let χ : RestrictedProduct L (fun i => (K i : Set (L i))) Filter.cofinite →* ℂˣ := MonoidHom.mk' (fun g => ∏ᶠ i, e i (g i)) (by
      intro g h
      change ∏ᶠ i, e i (g i * h i) = _
      rw [← finprod_mul_distrib (hfin g) (hfin h)]
      exact finprod_congr fun i => map_mul _ _ _)
    have hχ : ∀ g, χ g = ∏ᶠ i, e i (g i) := fun g => rfl
    have hχK : ∀ g : RestrictedProduct L (fun i => (K i : Set (L i))) Filter.cofinite, (∀ i, g i ∈ K i) → χ g = 1 := by
      intro g hg
      rw [hχ, ← finprod_one (α := I)]
      exact finprod_congr fun i => heK i _ (hg i)
    have hχs : ∀ i g, χ (RestrictedProduct.mulSingle K i g) = (a ^ d i) ^ (v i g).toAdd := by
      intro i g
      rw [hχ, finprod_eq_single _ i, RestrictedProduct.mulSingle_eq_same, he]
      intro j hj
      rw [RestrictedProduct.mulSingle_eq_of_ne _ _ hj, map_one]
    have hzs : ∀ (t : Finset I) (f : I → ℤ), ∏ i ∈ t, a ^ f i = a ^ ∑ i ∈ t, f i := by
      intro t f
      induction t using Finset.induction_on with
      | empty => rw [Finset.prod_empty, Finset.sum_empty, zpow_zero]
      | insert i t hi ih => rw [Finset.prod_insert hi, Finset.sum_insert hi, zpow_add, ih]
    have hχD : ∀ x, χ (D x) = 1 := by
      intro x
      obtain ⟨s, hs, hs2⟩ := hD x
      rw [hχ, finprod_eq_prod_of_mulSupport_subset (s := s)]
      · have h1 : ∀ i ∈ s, e i (D x i) = a ^ ((d i : ℤ) * (v i (D x i)).toAdd) := by
          intro i _
          rw [he, zpow_mul, zpow_natCast]
        rw [Finset.prod_congr rfl h1, hzs, hs2, zpow_zero]
      · intro i hi
        by_contra h
        refine hi ?_
        change e i (D x i) = 1
        rw [he, hs i h, zpow_zero]
    have hχl : IsLocallyConstant χ := by
      refine (IsLocallyConstant.iff_exists_open _).2 fun g => ?_
      refine ⟨(fun h => g⁻¹ * h) ⁻¹' {f | ∀ i, f.1 i ∈ (K i : Set (L i))}, (RestrictedProduct.isOpen_forall_mem hKo).preimage (continuous_const.mul continuous_id), ?_, ?_⟩
      · intro i
        change (g⁻¹ * g) i ∈ K i
        rw [inv_mul_cancel]
        exact (K i).one_mem
      · intro h hh
        have h1 := hχK (g⁻¹ * h) hh
        rw [map_mul, map_inv, inv_mul_eq_one] at h1
        exact h1.symm
    let χ' : RestrictedProduct L (fun i => (K i : Set (L i))) Filter.cofinite → ℂ := fun g => (χ g : ℂ)
    have hχ0 : χ' ≠ 0 := by
      intro h
      exact (χ 1).ne_zero (congrFun h 1)
    let V : Submodule ℂ (RestrictedProduct L (fun i => (K i : Set (L i))) Filter.cofinite → ℂ) := Submodule.span ℂ {χ'}
    have hV : ∀ f : V, ∃ c : ℂ, ∀ x, f.val x = c * (χ x : ℂ) := by
      intro f
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 f.2
      exact ⟨c, fun x => by rw [← hc]; rfl⟩
    have hVr : Module.finrank ℂ V = 1 := finrank_span_singleton hχ0
    let ρ : Representation ℂ (RestrictedProduct L (fun i => (K i : Set (L i))) Filter.cofinite) V :=
      (algebraMap ℂ (Module.End ℂ V)).toMonoidHom.comp ((Units.coeHom ℂ).comp χ)
    have hρ : ∀ g f, ρ g f = (χ g : ℂ) • f := fun g f => rfl
    refine ⟨V, hVr, ρ, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro g f x
      obtain ⟨c, hc⟩ := hV f
      rw [hρ, hc, map_mul, Units.val_mul]
      change (χ g : ℂ) * f.val x = _
      rw [hc]
      ring
    · intro f
      obtain ⟨c, hc⟩ := hV f
      constructor
      · have h1 : f.val = (fun u : ℂˣ => c * (u : ℂ)) ∘ χ := funext hc
        rw [h1]
        exact hχl.comp _
      · rintro _ ⟨y, rfl⟩ x
        rw [hc, hc, map_mul, hχD, one_mul]
    · intro f hf
      refine eq_top_iff.2 fun z _ => ?_
      obtain ⟨c, hc⟩ := exists_smul_eq_of_finrank_eq_one hVr hf z
      rw [← hc]
      refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, ?_⟩)
      change ρ 1 f = f
      rw [map_one]
      rfl
    · intro f
      exact hχl.comp (fun u : ℂˣ => (u : ℂ) • f)
    · intro f g hg
      rw [hρ, hχK g hg, Units.val_one, one_smul]
    · intro i g f
      rw [hρ, hχs]
    · refine ⟨⟨χ', Submodule.mem_span_singleton_self _⟩, fun h => hχ0 (congrArg Subtype.val h), ?_⟩
      intro i g hg
      rw [hρ, hχs, hg, zpow_one]
  let d : I → ℕ := fun i => Option.elim i 1 (fun p => p.val.natDegree)
  let mk : P → IsDedekindDomain.HeightOneSpectrum (Polynomial k) := fun p =>
    ⟨Ideal.span {p.val}, (Ideal.span_singleton_prime p.2.2.ne_zero).mpr p.2.2.prime,
              mt Ideal.span_singleton_eq_bot.mp p.2.2.ne_zero⟩
  have hνp : ∀ (p : P) (q : Polynomial k), ν (some p) (algebraMap _ (RatFunc k) q) = (mk p).intValuation q := fun p q =>
    (mk p).valuation_of_algebraMap q
  have hνn : ∀ q : Polynomial k, q ≠ 0 → ν none (algebraMap _ (RatFunc k) q) = WithZero.exp (q.natDegree : ℤ) := fun q hq =>
    RatFunc.inftyValuation.polynomial k hq
  have hν0 : ∀ i (x : RatFunc k), x ≠ 0 → ν i x ≠ 0 := fun i x hx => (Valuation.ne_zero_iff _).2 hx
  have hνself : ∀ (p : P) (q : Polynomial k), q ≠ 0 → Ideal.span {p.val} = Ideal.span {q} → (ν (some p) (algebraMap _ (RatFunc k) q)).log = -1 := by
    intro p q hq h
    rw [hνp, (mk p).intValuation_singleton hq h, WithZero.log_exp]
  have hνnd : ∀ (p : P) (q : Polynomial k), ¬ p.val ∣ q → (ν (some p) (algebraMap _ (RatFunc k) q)).log = 0 := by
    intro p q h
    rw [hνp, (mk p).intValuation_eq_one_iff.2 (fun h2 => h (Ideal.mem_span_singleton.1 h2)), WithZero.log_one]
  let Q : RatFunc k → Prop := fun x => ∃ s : Finset I, (∀ i ∉ s, (ν i x).log = 0) ∧ ∑ i ∈ s, (d i : ℤ) * (ν i x).log = 0
  have Qmul : ∀ x y, x ≠ 0 → y ≠ 0 → Q x → Q y → Q (x * y) := by
    rintro x y hx hy ⟨s, hs, hs2⟩ ⟨t, ht, ht2⟩
    have hl : ∀ i, (ν i (x * y)).log = (ν i x).log + (ν i y).log := by
      intro i
      rw [map_mul, WithZero.log_mul (hν0 i x hx) (hν0 i y hy)]
    refine ⟨s ∪ t, ?_, ?_⟩
    · intro i hi
      rw [Finset.mem_union, not_or] at hi
      rw [hl, hs i hi.1, ht i hi.2, zero_add]
    · have h1 : ∑ i ∈ s ∪ t, (d i : ℤ) * (ν i x).log = 0 := by
        rw [← hs2]
        refine (Finset.sum_subset Finset.subset_union_left fun i _ hi => ?_).symm
        rw [hs i hi, mul_zero]
      have h2 : ∑ i ∈ s ∪ t, (d i : ℤ) * (ν i y).log = 0 := by
        rw [← ht2]
        refine (Finset.sum_subset Finset.subset_union_right fun i _ hi => ?_).symm
        rw [ht i hi, mul_zero]
      rw [Finset.sum_congr rfl fun i _ => by rw [hl, mul_add], Finset.sum_add_distrib, h1, h2, zero_add]
  have Qinv : ∀ x, Q x → Q x⁻¹ := by
    rintro x ⟨s, hs, hs2⟩
    have hl : ∀ i, (ν i x⁻¹).log = -(ν i x).log := by
      intro i
      rw [map_inv₀, WithZero.log_inv]
    refine ⟨s, fun i hi => by rw [hl, hs i hi, neg_zero], ?_⟩
    rw [Finset.sum_congr rfl fun i _ => by rw [hl, mul_neg], Finset.sum_neg_distrib, hs2, neg_zero]
  have hinj : ∀ q : Polynomial k, q ≠ 0 → algebraMap (Polynomial k) (RatFunc k) q ≠ 0 := fun q hq =>
    (map_ne_zero_iff _ (IsFractionRing.injective (Polynomial k) (RatFunc k))).2 hq
  have Qpoly : ∀ q : Polynomial k, q ≠ 0 → Q (algebraMap _ _ q) := by
    intro q
    refine WfDvdMonoid.induction_on_irreducible (motive := fun q => q ≠ 0 → Q (algebraMap _ _ q)) q (fun h => absurd rfl h) ?_ ?_
    · intro u hu hu0
      refine ⟨∅, ?_, Finset.sum_empty⟩
      intro i _
      cases i with
      | none => rw [hνn u hu0, WithZero.log_exp, Polynomial.natDegree_eq_zero_of_isUnit hu, Nat.cast_zero]
      | some p => exact hνnd p u fun h => p.2.2.not_isUnit (isUnit_of_dvd_unit h hu)
    · intro b q hb hq ih _
      rw [map_mul]
      refine Qmul _ _ (hinj q hq.ne_zero) (hinj b hb) ?_ (ih hb)
      let p : P := ⟨q * Polynomial.C q.leadingCoeff⁻¹, Polynomial.monic_mul_leadingCoeff_inv hq.ne_zero, Polynomial.irreducible_mul_leadingCoeff_inv.2 hq⟩
      have hu : IsUnit (Polynomial.C q.leadingCoeff⁻¹) :=
        Polynomial.isUnit_C.2 (IsUnit.mk0 _ (inv_ne_zero (Polynomial.leadingCoeff_ne_zero.2 hq.ne_zero)))
      have hspan : Ideal.span {p.val} = Ideal.span {q} := Ideal.span_singleton_mul_right_unit hu q
      have hdeg : p.val.natDegree = q.natDegree := Polynomial.natDegree_mul_leadingCoeff_inv q hq.ne_zero
      refine ⟨{none, some p}, ?_, ?_⟩
      · intro i hi
        cases i with
        | none => exact absurd (Finset.mem_insert_self _ _) hi
        | some p' =>
          refine hνnd p' q fun h => hi ?_
          have h1 : p' = p := by
            refine Subtype.ext (Polynomial.eq_of_monic_of_associated p'.2.1 p.2.1 ?_)
            exact p'.2.2.associated_of_dvd p.2.2 (h.trans (Dvd.intro _ rfl))
          rw [h1]
          exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      · rw [Finset.sum_pair (Option.some_ne_none p).symm, hνself p q hq.ne_zero hspan, hνn q hq.ne_zero, WithZero.log_exp]
        change ((1 : ℕ) : ℤ) * _ + ((p.val.natDegree : ℕ) : ℤ) * -1 = 0
        rw [hdeg]
        push_cast
        ring
  have Qall : ∀ x : RatFunc k, x ≠ 0 → Q x := by
    intro x hx
    obtain ⟨r, s, hs, rfl⟩ := IsFractionRing.div_surjective (A := Polynomial k) x
    have hs0 : s ≠ 0 := nonZeroDivisors.ne_zero hs
    have hr0 : r ≠ 0 := by
      rintro rfl
      exact hx (by rw [map_zero, zero_div])
    rw [div_eq_mul_inv]
    exact Qmul _ _ (hinj r hr0) (inv_ne_zero (hinj s hs0)) (Qpoly r hr0) (Qinv _ (Qpoly s hs0))
  let v : ∀ i, L i →* Multiplicative ℤ := fun i =>
    MonoidHom.mk' (fun g => Multiplicative.ofAdd (-(Valued.v g.val).log)) (by
      intro g h
      rw [Units.val_mul, map_mul, WithZero.log_mul ((Valuation.ne_zero_iff _).2 g.ne_zero) ((Valuation.ne_zero_iff _).2 h.ne_zero), neg_add, ofAdd_add])
  have hv : ∀ i g, (v i g).toAdd = -(Valued.v g.val).log := fun i g => rfl
  let δ : ∀ i, RatFunc k →+* F i := fun i => (UniformSpace.Completion.coeRingHom).comp (WithVal.equiv (ν i)).symm.toRingHom
  have hδ : ∀ i x, δ i x = (↑(WithVal.toVal (ν i) x) : F i) := fun i x => rfl
  let δu : ∀ i, (RatFunc k)ˣ →* L i := fun i => Units.map (δ i).toMonoidHom
  have hvδ : ∀ i x, (v i (δu i x)).toAdd = -(ν i x.val).log := by
    intro i x
    rw [hv]
    change -(Valued.v (↑(WithVal.toVal (ν i) x.val) : F i)).log = _
    rw [Valued.valuedCompletion_apply, WithVal.valued_toVal]
  refine ⟨v, fun i g => rfl, ?_⟩
  intro K A d'
  have hKo : ∀ i, IsOpen (K i : Set (L i)) := by
    intro i
    refine isOpen_iff_mem_nhds.2 fun g hg => ?_
    have h1 := Units.continuous_val.continuousAt.preimage_mem_nhds (Valued.locally_const ((Valuation.ne_zero_iff _).2 g.ne_zero))
    refine Filter.mem_of_superset h1 fun y hy => ?_
    have h2 : Valued.v y.val = Valued.v g.val := hy
    have h3 : v i g = 1 := hg
    change v i y = 1
    rw [← h3]
    change Multiplicative.ofAdd (-(Valued.v y.val).log) = Multiplicative.ofAdd (-(Valued.v g.val).log)
    rw [h2]
  let D : (RatFunc k)ˣ →* A := MonoidHom.mk' (fun x => ⟨fun i => δu i x, by
    obtain ⟨s, hs, _⟩ := Qall x.val x.ne_zero
    refine Filter.eventually_cofinite.2 (s.finite_toSet.subset ?_)
    intro i hi
    by_contra h
    refine hi ?_
    change v i (δu i x) = 1
    refine Multiplicative.toAdd.injective ?_
    rw [hvδ, hs i h, neg_zero, toAdd_one]⟩) (by
      intro x y
      refine Subtype.ext (funext fun i => ?_)
      exact map_mul (δu i) x y)
  have hD : ∀ x i, D x i = δu i x := fun x i => rfl
  have hDQ : ∀ x, ∃ s : Finset I, (∀ i ∉ s, (v i (D x i)).toAdd = 0) ∧ ∑ i ∈ s, (d i : ℤ) * (v i (D x i)).toAdd = 0 := by
    intro x
    obtain ⟨s, hs, hs2⟩ := Qall x.val x.ne_zero
    refine ⟨s, fun i hi => by rw [hD, hvδ, hs i hi, neg_zero], ?_⟩
    rw [Finset.sum_congr rfl fun i _ => by rw [hD, hvδ, mul_neg], Finset.sum_neg_distrib, hs2, neg_zero]
  have hunif : ∀ i, ∃ g : L i, (v i g).toAdd = 1 := by
    intro i
    cases i with
    | none =>
      refine ⟨δu none (Units.mk0 (algebraMap (Polynomial k) (RatFunc k) Polynomial.X)⁻¹ (inv_ne_zero (hinj _ Polynomial.X_ne_zero))), ?_⟩
      rw [hvδ, Units.val_mk0, map_inv₀, WithZero.log_inv, neg_neg, hνn _ Polynomial.X_ne_zero, WithZero.log_exp, Polynomial.natDegree_X, Nat.cast_one]
    | some p =>
      refine ⟨δu (some p) (Units.mk0 (algebraMap (Polynomial k) (RatFunc k) p.val) (hinj _ p.2.2.ne_zero)), ?_⟩
      rw [hvδ, Units.val_mk0, hνself p p.val p.2.2.ne_zero rfl, neg_neg]
  refine ⟨D, ?_, fun x i => rfl, hunif, ?_⟩
  · intro x y hxy
    have h1 : δu none x = δu none y := by rw [← hD, ← hD, hxy]
    exact Units.ext ((δ none).injective (congrArg Units.val h1))
  · intro χ hχD hχK
    have hsK : ∀ i, ∀ g ∈ K i, χ (RestrictedProduct.mulSingle K i g) = 1 := by
      intro i g hg
      refine hχK _ fun j => ?_
      by_cases hj : j = i
      · subst hj
        rw [RestrictedProduct.mulSingle_eq_same]; exact hg
      · rw [RestrictedProduct.mulSingle_eq_of_ne _ _ hj]; exact (K j).one_mem
    have hloc : ∀ i (w g : L i), (v i w).toAdd = 1 →
        χ (RestrictedProduct.mulSingle K i g) = χ (RestrictedProduct.mulSingle K i w) ^ (v i g).toAdd := by
      intro i w g hw
      have h1 : w ^ (-(v i g).toAdd) * g ∈ K i := by
        change v i (w ^ (-(v i g).toAdd) * g) = 1
        refine Multiplicative.toAdd.injective ?_
        rw [map_mul, map_zpow, toAdd_mul, toAdd_zpow, hw, toAdd_one, smul_eq_mul, mul_one, neg_add_cancel]
      have h2 : g = w ^ (v i g).toAdd * (w ^ (-(v i g).toAdd) * g) := by
        rw [zpow_neg, mul_inv_cancel_left]
      conv_lhs => rw [h2]
      rw [RestrictedProduct.mulSingle_mul, map_mul, hsK i _ h1, mul_one, RestrictedProduct.mulSingle_zpow, map_zpow]
    obtain ⟨g0, hg0⟩ := hunif none
    let a : ℂˣ := χ (RestrictedProduct.mulSingle K none g0)
    have hmain : ∀ i g, χ (RestrictedProduct.mulSingle K i g) = (a ^ d i) ^ (v i g).toAdd := by
      intro i g
      cases i with
      | none =>
        rw [hloc none g0 g hg0]
        change _ = (a ^ 1) ^ _
        rw [pow_one]
      | some p =>
        let x : (RatFunc k)ˣ := Units.mk0 (algebraMap (Polynomial k) (RatFunc k) p.val) (hinj _ p.2.2.ne_zero)
        have hp1 : (v (some p) (D x (some p))).toAdd = 1 := by
          rw [hD, hvδ, Units.val_mk0, hνself p p.val p.2.2.ne_zero rfl, neg_neg]
        have hp2 : (v none (D x none)).toAdd = -(p.val.natDegree : ℤ) := by
          rw [hD, hvδ, Units.val_mk0, hνn _ p.2.2.ne_zero, WithZero.log_exp]
        have hp3 : ∀ p' : P, p' ≠ p → D x (some p') ∈ K (some p') := by
          intro p' hne
          change v (some p') (D x (some p')) = 1
          refine Multiplicative.toAdd.injective ?_
          rw [hD, hvδ, Units.val_mk0, hνnd p' p.val, neg_zero, toAdd_one]
          intro h
          exact hne (Subtype.ext (Polynomial.eq_of_monic_of_associated p'.2.1 p.2.1 (p'.2.2.associated_of_dvd p.2.2 h)))
        let y : A := RestrictedProduct.mulSingle K (some p) (D x (some p)) * RestrictedProduct.mulSingle K none (D x none)
        have hr : ∀ i, (y⁻¹ * D x) i ∈ K i := by
          intro i
          change (RestrictedProduct.mulSingle K (some p) (D x (some p)) i * RestrictedProduct.mulSingle K none (D x none) i)⁻¹ * D x i ∈ K i
          cases i with
          | none =>
            rw [RestrictedProduct.mulSingle_eq_same, RestrictedProduct.mulSingle_eq_of_ne _ _ (Option.some_ne_none p).symm, one_mul, inv_mul_cancel]
            exact (K none).one_mem
          | some p' =>
            rw [RestrictedProduct.mulSingle_eq_of_ne K (i := none) _ (Option.some_ne_none p'), mul_one]
            by_cases hpp : p' = p
            · subst hpp
              rw [RestrictedProduct.mulSingle_eq_same, inv_mul_cancel]
              exact (K _).one_mem
            · rw [RestrictedProduct.mulSingle_eq_of_ne _ _ (fun h => hpp (Option.some_injective _ h)), inv_one, one_mul]
              exact hp3 p' hpp
        have h1 : χ y = 1 := by
          have h2 := hχK _ hr
          rw [map_mul, hχD, mul_one, map_inv, inv_eq_one] at h2
          exact h2
        have h3 : χ (RestrictedProduct.mulSingle K (some p) (D x (some p))) = a ^ p.val.natDegree := by
          have h4 : χ (RestrictedProduct.mulSingle K (some p) (D x (some p))) * χ (RestrictedProduct.mulSingle K none (D x none)) = 1 := by
            rw [← map_mul]; exact h1
          rw [hloc none g0 (D x none) hg0, hp2, zpow_neg, zpow_natCast, mul_inv_eq_one] at h4
          exact h4
        rw [hloc (some p) _ g hp1, h3]
        rfl
    refine ⟨⟨a, hmain, fun a' ha' => ?_⟩, fun n b => ?_⟩
    · have h1 := ha' none g0
      rw [hg0, zpow_one] at h1
      have h2 : χ (RestrictedProduct.mulSingle K none g0) = a' ^ 1 := h1
      rw [pow_one] at h2
      exact h2.symm
    · have hpw : ∀ (a b : ℂˣ) (n m : ℤ) (e : ℕ), ((a ^ n * b) ^ e) ^ m = ((a ^ e) ^ m) ^ n * (b ^ e) ^ m := by
        intro a b n m e
        rw [mul_pow, mul_zpow]
        congr 1
        rw [← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul, ← zpow_mul, ← zpow_mul]
        congr 1
        ring
      refine ⟨fun i => (a ^ n * b) ^ d i, core (a ^ n * b) I (RatFunc k)ˣ L v K (fun i => rfl) hKo d D hDQ, fun i g => ?_⟩
      rw [hmain]
      exact hpw a b n _ _
