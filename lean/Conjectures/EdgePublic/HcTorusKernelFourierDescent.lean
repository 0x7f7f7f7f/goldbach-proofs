import Mathlib

open MeasureTheory
set_option maxHeartbeats 8000000 in
theorem Conjectures.EdgePublic.HcTorusKernelFourierDescent : (by
  classical
  exact ((∀ (G H V:Type) [Group G] [Group H] [TopologicalSpace G] [IsTopologicalGroup G]
 [TopologicalSpace V] (q:H →* G) (d:V → G) (s:V → H) (v:V)
 (lift:G → H → H) (K:Set G) (r N:ℕ) (c:Multiplicative (Fin r → ℤ) →* G),
 Topology.IsOpenEmbedding d → d v=1 → (∀ x,q (s x)=d x) →
 (∀ g h,q (lift g h)=g*q h*g⁻¹) → IsCompact K → 0<N →
 (∀ g:G,∃ k∈K,∃ l∈K,∃ z:Multiplicative (Fin r → ℤ),g=k*c z*l) →
 (∀ z:Fin r → ℤ,∃ h:H,q h=c (Multiplicative.ofAdd (N • z))) →
 IsOpen (q.range:Set G) ∧ q.range.Normal ∧ q.range.FiniteIndex) ∧
(∀ (F E Z V:Type) [NontriviallyNormedField F] [ProperSpace F]
 [NormedAddCommGroup E] [NormedSpace F E] [FiniteDimensional F E]
 [NormedAddCommGroup Z] [NormedSpace F Z] [FiniteDimensional F Z]
 [NormedAddCommGroup V] [NormedSpace F V] [FiniteDimensional F V]
 (e:V ≃L[F] E×Z) (u:V →L[F] E),
 (∀ x,u x=(e x).1) → Function.Surjective u ∧
 ∃ j:(E →L[F] F) →L[F] (V →L[F] F),
 (∀ ξ,j ξ=ξ.comp u) ∧ Topology.IsClosedEmbedding j ∧
 ∃ sec:E →L[F] V,u.comp sec=ContinuousLinearMap.id F E) ∧
(∀ (F E Z:Type) [Field F] [AddCommGroup E] [Module F E]
 [FiniteDimensional F E] [AddCommGroup Z] [Module F Z] [FiniteDimensional F Z]
 (adE:E → Module.End F E) (adV:(E×Z) → Module.End F (E×Z)),
 (∀ x y,(adV x y).1=adE x.1 y.1) → (∀ x z,adV x (0,z)=0) →
 ∀ x,(adV x).charpoly=Polynomial.X^(Module.finrank F Z)*(adE x.1).charpoly ∧
 ∀ r:ℕ,(adV x).charpoly.coeff (r+Module.finrank F Z)=(adE x.1).charpoly.coeff r) ∧
(∀ (G H E V:Type) [Group G] [Group H] [TopologicalSpace G] [TopologicalSpace E] [TopologicalSpace V]
 [MulAction G E] [ContinuousSMul G E] [MulAction H V] (q:H →* G)
 (j:E → V) (C:Set E),
 Continuous j → (∀ h x,j (q h • x)=h • j x) → q.range.FiniteIndex → IsCompact C →
 ∃ (r:ℕ) (g:Fin r → G) (C':Set V), IsCompact C' ∧
 C'=⋃ i,j '' ((fun x => g i • x) '' C) ∧
 ∀ x:E,(∃ a:G,∃ y∈C,x=a • y) → ∃ h:H,∃ y∈C',j x=h • y) ∧
(∀ (F E Z:Type) [NontriviallyNormedField F] [ProperSpace F]
 [NormedAddCommGroup E] [NormedSpace F E] [FiniteDimensional F E]
 [NormedAddCommGroup Z] [NormedSpace F Z] [FiniteDimensional F Z]
 [MeasurableSpace E] [BorelSpace E] [MeasurableSpace Z] [BorelSpace Z]
 (μ:MeasureTheory.Measure E) (ν:MeasureTheory.Measure Z)
 [μ.IsAddHaarMeasure] [ν.IsAddHaarMeasure] (ψ:F → ℂ),
 let DE:=E →L[F] F
 let DZ:=Z →L[F] F
 ∀ (TE:Submodule ℂ (LocallyConstant E ℂ))
 (TZ:Submodule ℂ (LocallyConstant Z ℂ))
 (TP:Submodule ℂ (LocallyConstant (E×Z) ℂ))
 (TD:Submodule ℂ (LocallyConstant DE ℂ))
 (TDP:Submodule ℂ (LocallyConstant (DE×DZ) ℂ))
 (ft:TE →ₗ[ℂ] TD) (ftp:TP →ₗ[ℂ] TDP) (res:TDP →ₗ[ℂ] TD)
 (tensor:TE →ₗ[ℂ] TZ →ₗ[ℂ] TP),
 (∀ f,f∈TE ↔ HasCompactSupport (f:E → ℂ)) →
 (∀ f,f∈TZ ↔ HasCompactSupport (f:Z → ℂ)) →
 (∀ f,f∈TP ↔ HasCompactSupport (f:E×Z → ℂ)) →
 (∀ f,f∈TD ↔ HasCompactSupport (f:DE → ℂ)) →
 (∀ f,f∈TDP ↔ HasCompactSupport (f:DE×DZ → ℂ)) →
 IsLocallyConstant ψ → (∀ a,‖ψ a‖=1) → ψ 0=1 →
 (∀ a b,ψ (a+b)=ψ a*ψ b) →
 (∀ f ξ,(ft f).val ξ=∫ x,f.val x*ψ (ξ x) ∂μ) →
 (∀ f ξη,(ftp f).val ξη=∫ x:E×Z,f.val x*ψ (ξη.1 x.1+ξη.2 x.2) ∂(μ.prod ν)) →
 (∀ f ξ,(res f).val ξ=f.val (ξ,0)) →
 (∀ f h xz,(tensor f h).val xz=f.val xz.1*h.val xz.2) →
 (∀ f h,res (ftp (tensor f h))=(∫ z,h.val z ∂ν) • ft f) ∧
 (∀ (W:TD →ₗ[ℂ] ℂ) (f:TE) (h:TZ),
 W (res (ftp (tensor f h)))=(∫ z,h.val z ∂ν)*W (ft f)) ∧
 ∀ (I:Type) (W:I → TD →ₗ[ℂ] ℂ) (g:I → E×Z → ℂ)
 (h:TZ) (D:E → ℝ) (ε A δ:ℝ) (R:Submodule ℂ (E×Z → ℂ))
 (L:AddSubgroup E),
 0<ε → 0≤δ → (∀ z,0≤(h.val z).re ∧ (h.val z).im=0) →
 (∫ z,h.val z ∂ν)=1 → Measurable D →
 μ {x | D x=0}=0 → (∀ i,g i∈R) → FiniteDimensional ℂ R →
 (∀ i,MeasureTheory.AEStronglyMeasurable (g i) (μ.prod ν)) →
 (∀ i,∀ C:Set E,IsCompact C →
   MeasureTheory.IntegrableOn (fun x:E×Z => ‖g i x‖^(1+ε))
     (C×ˢtsupport h.val) (μ.prod ν)) →
 (∀ i x,D x≠0 → Continuous (fun z => g i (x,z))) →
 (∀ i (f:TE) (a:TZ),
   W i (res (ftp (tensor f a)))=
   ∫ x:E×Z,f.val x.1*a.val x.2*g i x ∂(μ.prod ν)) →
 (∀ i x y z,D x≠0 → y∈L → D (x+y)≠0 ∧ g i (x+y,z)=g i (x,z)) →
 (∀ i x z,D x≠0 → |D x|^δ*‖g i (x,z)‖≤A) →
 ∃ f:I → E → ℂ,
 (∀ i x,f i x=if D x=0 then 0 else ∫ z,h.val z*g i (x,z) ∂ν) ∧
 FiniteDimensional ℂ (Submodule.span ℂ (Set.range f)) ∧
 (∀ i,∀ C:Set E, IsCompact C → MeasureTheory.IntegrableOn
   (fun x => ‖f i x‖^(1+ε)) C μ) ∧
 (∀ i (b:TE),W i (ft b)=∫ x,b.val x*f i x ∂μ) ∧
 (∀ i x,D x≠0 → |D x|^δ*‖f i x‖≤A) ∧
 ∀ i x y,D x≠0 → y∈L → f i (x+y)=f i x))) := by
  classical
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  case refine_3 =>
    intro F E Z _ _ _ _ _ _ _ a b hb hz x
    let P : Module.End F (E × Z) := (LinearMap.id : Module.End F E).prodMap (0 : Module.End F Z)
    have ap : b x * P = b x := by
      apply LinearMap.ext
      rintro ⟨y,z⟩
      change b x (y,0) = b x (y,z)
      simpa [hz] using (map_add (b x) (y,0) (0,z)).symm
    have pa : P * b x = (a x.1).prodMap (0 : Module.End F Z) := by
      apply LinearMap.ext
      intro y
      exact Prod.ext (hb x y) rfl
    let B := Module.finBasis F (E × Z)
    have h : (b x).charpoly = Polynomial.X ^ Module.finrank F Z * (a x.1).charpoly := by
      calc
        _ = (b x * P).charpoly := by rw [ap]
        _ = (P * b x).charpoly := by
          rw [← LinearMap.charpoly_toMatrix _ B, ← LinearMap.charpoly_toMatrix (P * b x) B,
            Module.End.mul_eq_comp, Module.End.mul_eq_comp, LinearMap.toMatrix_comp _ B,
            LinearMap.toMatrix_comp _ B, Matrix.charpoly_mul_comm]
        _ = _ := by rw [pa, LinearMap.charpoly_prodMap, LinearMap.charpoly_zero, mul_comm]
    exact ⟨h, fun r => by rw [h, Polynomial.coeff_X_pow_mul]⟩
  case refine_2 =>
    intro F E Z V _ _ _ _ _ _ _ _ _ _ _ e u hu
    let t := e.symm.toContinuousLinearMap.comp (ContinuousLinearMap.inl F E Z)
    have ht (x : E) : u (t x) = x := by simp [hu, t]
    let j : (E →L[F] F) →L[F] (V →L[F] F) := u.precomp F
    refine ⟨fun x => ⟨t x, ht x⟩, j, fun _ => rfl, ?_, t, ?_⟩
    · apply LinearMap.isClosedEmbedding_of_injective (f := j.toLinearMap)
      apply LinearMap.ker_eq_bot.mpr
      intro a b h
      ext x
      have hh : a (u (t x)) = b (u (t x)) := DFunLike.congr_fun (show j a = j b from h) (t x)
      rwa [ht] at hh
    · exact ContinuousLinearMap.ext ht
  case refine_4 =>
    intro G H E V _ _ _ _ _ _ _ _ q j C hj he hi hc
    have := hi
    let e := (Finite.equivFin (G ⧸ q.range)).symm
    choose t ht using (QuotientGroup.mk_surjective (s := q.range))
    let g := fun i => (t (e i))⁻¹
    refine ⟨_, g, _, isCompact_iUnion (fun i => (hc.image (continuous_const_smul (g i))).image hj), rfl, ?_⟩
    rintro _ ⟨a,y,hy,rfl⟩
    obtain ⟨i,hi'⟩ := e.surjective (QuotientGroup.mk a⁻¹)
    have ha : a * (g i)⁻¹ ∈ q.range := by
      simpa [g] using (QuotientGroup.eq.mp (show QuotientGroup.mk a⁻¹ = (QuotientGroup.mk (t (e i)) : G ⧸ q.range) from by rw [ht, hi']))
    obtain ⟨h,hh⟩ := ha
    refine ⟨h, j (g i • y), Set.mem_iUnion.mpr ⟨i, _, ⟨y,hy,rfl⟩, rfl⟩, ?_⟩
    rw [← he, hh, ← mul_smul, inv_mul_cancel_right]
  case refine_1 =>
    intro G H V _ _ _ _ _ q d s v lift K r N c hd hv hs hl hk hn dec div
    have ho : IsOpen (q.range : Set G) := by
      apply q.range.isOpen_of_mem_nhds (g := 1)
      apply Filter.mem_of_superset (hd.isOpen_range.mem_nhds ⟨v,hv⟩)
      rintro _ ⟨x,rfl⟩
      exact ⟨s x,hs x⟩
    have hnrm : q.range.Normal := by
      constructor
      rintro _ ⟨h,rfl⟩ g
      exact ⟨lift g h,hl g h⟩
    refine ⟨ho,hnrm,?_⟩
    have := hnrm
    have := QuotientGroup.discreteTopology ho
    let π := QuotientGroup.mk' q.range
    have hf := (hk.image (show Continuous π from continuous_quot_mk)).finite_of_discrete
    have : Finite (π '' K) := hf
    let T := fun w : Fin r → Fin N => π (c (Multiplicative.ofAdd (fun i => (w i : ℤ))))
    let U := fun p : (π '' K) × (Fin r → Fin N) × (π '' K) => p.1.val * T p.2.1 * p.2.2.val
    have sur : Function.Surjective U := by
      intro y
      obtain ⟨x,rfl⟩ := QuotientGroup.mk_surjective y
      obtain ⟨k,hk',l,hl',z,rfl⟩ := dec x
      have np : (0:ℤ) < N := by exact_mod_cast hn
      let w : Fin r → Fin N := fun i => ⟨(z.toAdd i % N).toNat, by
        have := Int.emod_lt_of_pos (z.toAdd i) np
        omega⟩
      let b := fun i => z.toAdd i / (N:ℤ)
      have ez : z = Multiplicative.ofAdd (fun i => (w i : ℤ)) * Multiplicative.ofAdd (N • b) := by
        apply Multiplicative.toAdd.injective
        funext i
        change z.toAdd i = ((z.toAdd i % N).toNat : ℤ) + (N • b) i
        rw [Pi.smul_apply, nsmul_eq_mul, Int.toNat_of_nonneg (Int.emod_nonneg _ np.ne')]
        exact (Int.emod_add_mul_ediv _ _).symm
      have h0 : π (c (Multiplicative.ofAdd (N • b))) = 1 := (QuotientGroup.eq_one_iff _).mpr (div b)
      refine ⟨(⟨π k,k,hk',rfl⟩,w,⟨π l,l,hl',rfl⟩), ?_⟩
      change π k * T w * π l = π (k * c z * l)
      rw [ez, map_mul c, map_mul π, map_mul π, map_mul π, h0, mul_one]
    have := Finite.of_surjective U sur
    exact Subgroup.finiteIndex_of_finite_quotient
  case refine_5 =>
    intro F E Z _ _ _ _ _ _ _ _ _ _ _ _ μ ν _ _ ψ
    have : ProperSpace E := FiniteDimensional.proper F E
    have : ProperSpace Z := FiniteDimensional.proper F Z
    intro DE DZ TE TZ TP TD TDP ft ftp res tensor hE hZ hP hD hDP lc un z0 addψ hft hftp hr ht
    have tens (f : TE) (h : TZ) : res (ftp (tensor f h)) = (∫ z,h.val z ∂ν) • ft f := by
      apply Subtype.ext
      ext ξ
      change (res _).val ξ = (∫ z,h.val z ∂ν) * (ft f).val ξ
      rw [hr, hftp, hft, mul_comm, ← integral_prod_mul]
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun x => by simp [ht]; ring
    refine ⟨tens, fun W f h => by rw [tens, map_smul, smul_eq_mul], ?_⟩
    intro I W g h D ε A δ R L hε hδ pos mass md null gr fr mg lp cg pair inv bd
    have ch : Continuous (h.val : Z → ℂ) := h.val.continuous
    have kh := (hZ _).mp h.property
    have realh (z : Z) : ((h.val z).re : ℂ) = h.val z := by
      apply Complex.ext <;> simp [pos]
    let ρ := fun z => ENNReal.ofReal (h.val z).re
    let m := ν.withDensity ρ
    have mr : Measurable ρ := (Complex.continuous_re.comp ch).measurable.ennreal_ofReal
    have tr : ∀ᵐ z ∂ν, ρ z < ⊤ := Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
    have wr (z : Z) : (ρ z).toReal = (h.val z).re := ENNReal.toReal_ofReal (pos z).1
    have wi (u : Z → ℂ) : (∫ z,u z ∂m) = ∫ z,h.val z * u z ∂ν := by
      rw [integral_withDensity_eq_integral_toReal_smul mr tr]
      simp only [wr, Complex.real_smul, realh]
    have pm : IsProbabilityMeasure m := by
      have e := wi (fun _ => 1)
      simp only [integral_const, mul_one, mass, Complex.real_smul] at e
      have em : m.real Set.univ = 1 := by exact_mod_cast e
      exact ⟨(ENNReal.toReal_eq_one_iff _).mp em⟩
    have im (u : Z → ℝ) (hu : Continuous u) : Integrable u m := by
      rw [integrable_withDensity_iff_integrable_smul' mr tr]
      simp only [wr, smul_eq_mul]
      exact ((Complex.continuous_re.comp ch).mul hu).integrable_of_hasCompactSupport
        ((kh.comp_left (g := Complex.re) rfl).mul_right)
    let f := fun i x => if D x = 0 then (0:ℂ) else ∫ z,h.val z * g i (x,z) ∂ν
    have ef (i : I) (x : E) (hx : D x ≠ 0) : f i x = ∫ z,g i (x,z) ∂m := by
      rw [wi]; simp [f,hx]
    have reg : ∀ᵐ x ∂μ, D x ≠ 0 := ae_iff.mpr (by simpa using null)
    refine ⟨f, fun _ _ => rfl, ?_, ?_, ?_, ?_, ?_⟩
    · let S := Submodule.span ℂ (Set.range g)
      have hs : S ≤ R := Submodule.span_le.mpr (Set.range_subset_iff.mpr gr)
      have : FiniteDimensional ℂ S := Submodule.finiteDimensional_of_le hs
      have cont (u : S) (x : E) (hx : D x ≠ 0) : Continuous (fun z => u.val (x,z)) := by
        rcases u with ⟨u, hu⟩
        change Continuous (fun z => u (x,z))
        induction hu using Submodule.span_induction with
        | mem a ha => obtain ⟨i,rfl⟩ := ha; exact cg i x hx
        | zero => exact continuous_const
        | add a b _ _ ha hb => exact ha.add hb
        | smul c a _ ha => exact continuous_const.smul ha
      have ii (u : S) (x : E) (hx : D x ≠ 0) : Integrable (fun z => h.val z * u.val (x,z)) ν :=
        (ch.mul (cont u x hx)).integrable_of_hasCompactSupport kh.mul_right
      let J : S →ₗ[ℂ] (E → ℂ) :=
        { toFun := fun u x => if D x = 0 then 0 else ∫ z,h.val z * u.val (x,z) ∂ν
          map_add' := by
            intro a b
            funext x
            by_cases hx : D x = 0
            · simp [hx]
            simp only [hx, ite_false, Submodule.coe_add, Pi.add_apply, mul_add]
            exact integral_add (ii a x hx) (ii b x hx)
          map_smul' := by
            intro c a
            funext x
            by_cases hx : D x = 0
            · simp [hx]
            simp only [hx, ite_false, Submodule.coe_smul_of_tower, Pi.smul_apply, smul_eq_mul,
              RingHom.id_apply, mul_left_comm (h.val _) c, integral_const_mul] }
      apply Submodule.finiteDimensional_of_le (S₂ := LinearMap.range J)
      apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      exact ⟨⟨g i, Submodule.subset_span (Set.mem_range_self i)⟩,rfl⟩
    case refine_4 =>
      intro i x hx
      rw [ef i x hx]
      have nn := im _ (cg i x hx).norm
      apply le_trans (mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (by positivity))
      rw [← integral_const_mul]
      exact (integral_mono (nn.const_mul _) (integrable_const A) (bd i x · hx)).trans_eq
        (by simp)
    case refine_5 =>
      intro i x y hx hy
      have hxy := (inv i x y 0 hx hy).1
      simp only [f,hxy,hx,ite_false,fun z => (inv i x y z hx hy).2]
    · intro i C hc
      let p := 1 + ε
      have hp : 1 ≤ p := by unfold p; linarith
      have cp : Continuous (fun t : ℝ => t ^ p) := Real.continuous_rpow_const (by linarith)
      let B := fun x : E × Z => (h.val x.2).re * ‖g i x‖ ^ p
      have ks : IsCompact (tsupport h.val) := kh
      have ib : Integrable B ((μ.restrict C).prod ν) := by
        apply (integrableOn_iff_integrable_of_support_subset (s := Set.univ ×ˢ tsupport h.val) ?_).mp
        · rw [IntegrableOn, ← Measure.prod_restrict, Measure.restrict_univ, Measure.prod_restrict]
          exact IntegrableOn.continuousOn_mul
            (Complex.continuous_re.comp (ch.comp continuous_snd)).continuousOn (lp i C hc) (hc.prod ks)
        · intro x hx
          refine ⟨Set.mem_univ _, subset_tsupport _ ?_⟩
          intro hz
          apply hx
          simp [B, show h.val x.2 = 0 from hz]
      have mf : AEStronglyMeasurable (f i) μ := by
        have ma : AEStronglyMeasurable (fun x : E × Z => h.val x.2 * g i x) (μ.prod ν) :=
          (ch.comp continuous_snd).aestronglyMeasurable.mul (mg i)
        apply ma.integral_prod_right'.congr
        filter_upwards [reg] with x hx
        simp [f,hx]
      apply ib.integral_prod_left.mono' ((cp.comp_aestronglyMeasurable mf.norm).restrict)
      filter_upwards [ae_restrict_of_ae reg] with x hx
      rw [Real.norm_of_nonneg (by positivity : 0 ≤ ‖f i x‖ ^ (1+ε)), ef i x hx]
      have cn := (cg i x hx).norm
      have j := (convexOn_rpow hp).map_integral_le cp.continuousOn isClosed_Ici
        (Filter.Eventually.of_forall fun z => norm_nonneg (g i (x,z))) (im _ cn) (im _ (cp.comp cn))
      refine (Real.rpow_le_rpow (norm_nonneg _) (norm_integral_le_integral_norm _) (by linarith : 0 ≤ p)).trans
        (j.trans_eq ?_)
      rw [integral_withDensity_eq_integral_toReal_smul mr tr]
      simp only [wr, smul_eq_mul, B]
    · intro i b
      have kb : IsCompact (tsupport b.val) := (hE _).mp b.property
      have ks : IsCompact (tsupport h.val) := kh
      let K := tsupport b.val ×ˢ tsupport h.val
      have kc : IsCompact K := kb.prod ks
      have ig : IntegrableOn (g i) K (μ.prod ν) := by
        have : IsFiniteMeasure ((μ.prod ν).restrict K) := ⟨by
          rw [Measure.restrict_apply_univ]; exact kc.measure_lt_top⟩
        apply ((integrable_const (μ := (μ.prod ν).restrict K) (1:ℝ)).add
          (lp i _ kb)).mono' (mg i).restrict
        filter_upwards with x
        change ‖g i x‖ ≤ 1 + ‖g i x‖ ^ (1+ε)
        rcases le_total ‖g i x‖ 1 with h1|h1
        · exact h1.trans (le_add_of_nonneg_right (by positivity))
        · exact le_add_of_nonneg_of_le zero_le_one (by
            simpa using Real.rpow_le_rpow_of_exponent_le h1 (show (1:ℝ) ≤ 1 + ε by linarith))
      have ij : Integrable (fun x : E × Z => b.val x.1 * h.val x.2 * g i x) (μ.prod ν) := by
        apply (integrableOn_iff_integrable_of_support_subset (s := K) ?_).mp
        · exact ig.continuousOn_mul ((b.val.continuous.comp continuous_fst).mul
            (ch.comp continuous_snd)).continuousOn kc
        · intro x hx
          have ne := (mul_ne_zero_iff.mp hx).1
          exact ⟨subset_tsupport _ (mul_ne_zero_iff.mp ne).1, subset_tsupport _ (mul_ne_zero_iff.mp ne).2⟩
      have hh := pair i b h
      rw [tens,mass,one_smul,integral_prod _ ij] at hh
      rw [hh]
      apply integral_congr_ae
      filter_upwards [reg] with x hx
      simp only [f,hx,ite_false,mul_assoc,integral_const_mul]
