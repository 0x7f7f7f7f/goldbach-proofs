import Mathlib

import Conjectures.EdgePublic.HcWeightedShellTailsAndCutoffConvergence

namespace Twisted133

open Filter MeasureTheory Topology
open scoped ENNReal

theorem partNine : (∀ (G F:Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
 [NontriviallyNormedField F] (J:ℕ → Subgroup G) (Δ:G → F)
 (T:ℕ → G → ℂ) (f:G → ℂ) (q:ℝ) (c:ℕ),
 1<q → 0<c → (∀ k, IsOpen (J k:Set G)) →
 (∀ x, Δ x≠0 → ∃ N, ∀ H≥N, T H x=f x) →
 (∀ (n:ℕ) x, q^(-(n:ℝ))≤‖Δ x‖ → ∀ u∈J (c*(n+1)),
   ‖Δ (x*u)‖=‖Δ x‖ ∧ ∀ H, T H (x*u)=T H x) →
 (∀ x, Δ x≠0 → ∃ O:Set G, IsOpen O ∧ x∈O ∧ ∀ y∈O, f y=f x) ∧
 ∀ (n:ℕ) x, q^(-(n:ℝ))≤‖Δ x‖ → ∀ u∈J (c*(n+1)), f (x*u)=f x) := by
  intro G F _ _ _ _ J Δ T f q c hq hc hopen hstab hconst
  have hq0 := lt_trans zero_lt_one hq
  have hfix (n : ℕ) (x : G) (hx : q^(-(n:ℝ)) ≤ ‖Δ x‖) (u : G) (hu : u ∈ J (c*(n+1))) :
      f (x*u) = f x := by
    obtain ⟨he,ht⟩ := hconst n x hx u hu
    have hp : 0 < ‖Δ x‖ := lt_of_lt_of_le (by positivity) hx
    obtain ⟨N,hN⟩ := hstab x (norm_pos_iff.mp hp)
    obtain ⟨M,hM⟩ := hstab (x*u) (norm_pos_iff.mp (he.symm ▸ hp))
    rw [← hM (max N M) (le_max_right _ _), ht, hN _ (le_max_left _ _)]
  refine ⟨?_,hfix⟩
  intro x hx
  obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one (norm_pos_iff.mpr hx) (inv_lt_one_of_one_lt₀ hq)
  have hb : q^(-(n:ℝ)) ≤ ‖Δ x‖ := by
    rw [Real.rpow_neg hq0.le, Real.rpow_natCast, ← inv_pow]
    exact hn.le
  refine ⟨(fun y => x⁻¹*y) ⁻¹' (J (c*(n+1)) : Set G),
    (hopen _).preimage (continuous_const.mul continuous_id), by simp, ?_⟩
  intro y hy
  simpa only [mul_inv_cancel_left] using hfix n x hb (x⁻¹*y) hy

theorem partEleven : (∀ (G:Type) [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
 (μ:MeasureTheory.Measure G) (T:ℕ → G → ℂ) (f:G → ℂ)
 (τ:LocallyConstant G ℂ →ₗ[ℂ] ℂ) (R:LocallyConstant G ℂ →ₗ[ℂ] ℂ)
 (p:ENNReal), 1<p → p<⊤ →
 (∀ K:Set G, IsCompact K → μ K≠⊤ ∧ MeasureTheory.IntegrableOn f K μ ∧
   (∀ H, MeasureTheory.IntegrableOn (T H) K μ) ∧
   Filter.Tendsto (fun H => MeasureTheory.eLpNorm (T H-f) p (μ.restrict K))
     Filter.atTop (nhds 0)) →
 (∀ φ:LocallyConstant G ℂ, HasCompactSupport (φ:G → ℂ) →
   (∃ H₀, ∀ H≥H₀, (∫ x, φ x*T H x ∂μ)=τ φ) ∧
   τ φ=(∫ x, φ x*f x ∂μ)+R φ) →
 ∀ φ:LocallyConstant G ℂ, HasCompactSupport (φ:G → ℂ) →
 τ φ=(∫ x, φ x*f x ∂μ) ∧ R φ=0) := by
  intro G _ _ _ μ T f τ R p hp hfin hlim htest φ hφ
  obtain ⟨⟨N,hN⟩,hR⟩ := htest φ hφ
  let z := (φ : G → ℂ)
  let K := tsupport z
  let m := μ.restrict K
  have hK : IsCompact K := hφ
  obtain ⟨hm,hf,hT,hLp⟩ := hlim K hK
  let : IsFiniteMeasure m := isFiniteMeasure_restrict.mpr hm
  have hz : Continuous z := φ.continuous
  obtain ⟨B,hB⟩ := hK.exists_bound_of_continuousOn hz.continuousOn
  let C := max B 0
  have hC (x : G) : ‖z x‖ ≤ C := by
    by_cases hx : x ∈ K
    · exact (hB x hx).trans (le_max_left _ _)
    · have he : z x = 0 := by
        by_contra h
        exact hx (subset_tsupport z h)
      rw [he, norm_zero]
      exact le_max_right _ _
  have hrest (g : G → ℂ) : (∫ x, (z*g) x ∂m) = ∫ x, φ x*g x ∂μ := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    have he : φ x = 0 := by
      by_contra h
      exact hx (subset_tsupport z h)
    change φ x * g x = 0
    rw [he, zero_mul]
  have he : 1 ≤ p.toReal := by
    simpa using ENNReal.toReal_mono hfin.ne hp.le
  have hexp : 0 ≤ 1 / (1 : ℝ≥0∞).toReal - 1 / p.toReal := by
    rw [ENNReal.toReal_one]
    exact sub_nonneg.mpr (one_div_le_one_div_of_le zero_lt_one he)
  have hmeas (H : ℕ) : AEStronglyMeasurable (T H - f) m :=
    ((hT H).integrable.sub hf.integrable).aestronglyMeasurable
  have hmfin := ENNReal.rpow_ne_top_of_nonneg hexp (measure_ne_top m Set.univ)
  have hmul := ENNReal.Tendsto.mul_const hLp (Or.inr hmfin)
  rw [zero_mul] at hmul
  have hL1 : Tendsto (fun H => eLpNorm (T H - f) 1 m) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hmul
      (fun _ => zero_le) (fun H => eLpNorm_le_eLpNorm_mul_rpow_measure_univ hp.le (hmeas H))
  have hcmul := ENNReal.Tendsto.const_mul hL1 (Or.inr (ENNReal.ofReal_ne_top (r := C)))
  rw [mul_zero] at hcmul
  have hi (H : ℕ) : Integrable (z * T H) m :=
    (hT H).integrable.bdd_mul hz.aestronglyMeasurable (Eventually.of_forall hC)
  have hif : Integrable (z * f) m :=
    hf.integrable.bdd_mul hz.aestronglyMeasurable (Eventually.of_forall hC)
  have hzw : Tendsto (fun H => eLpNorm (z * T H - z * f) 1 m) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hcmul
      (fun _ => zero_le) ?_
    intro H
    apply eLpNorm_le_mul_eLpNorm_of_ae_le_mul ((hi H).sub hif).aestronglyMeasurable
    apply Eventually.of_forall
    intro x
    simp only [Pi.sub_apply, Pi.mul_apply, ← mul_sub, norm_mul]
    exact mul_le_mul_of_nonneg_right (hC x) (norm_nonneg _)
  have ht := tendsto_integral_of_L1' (z * f) (F := fun H => z * T H)
    (Eventually.of_forall hi) hzw
  have ht' : Tendsto (fun H => ∫ x, (z*T H) x ∂m) atTop (𝓝 (τ φ)) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop N] with H h
    rw [hrest, hN H h]
  have ha := tendsto_nhds_unique ht' ht
  rw [hrest] at ha
  exact ⟨ha, add_left_cancel (by rw [add_zero, ← hR, ha])⟩

end Twisted133

namespace Twisted133
open MeasureTheory

theorem partFour : (∀ (R V:Type) [Ring R] [Algebra ℂ R] [AddCommGroup V] [Module ℂ V]
 (θ:R ≃ₐ[ℂ] R) (ρ:R →ₐ[ℂ] Module.End ℂ V) (A:Module.End ℂ V),
 (∀ x, A*ρ x=ρ (θ x)*A) →
 ∀ q x:R, ρ q*ρ x*A*ρ q=ρ (q*x*θ q)*A ∧
   (q*x*θ q=0 → ρ q*ρ x*A*ρ q=0)) := by
  intro R V _ _ _ _ θ ρ A h q x
  have he : ρ q * ρ x * A * ρ q = ρ (q*x*θ q) * A := by
    simp only [map_mul, mul_assoc, h]
  refine ⟨he, fun hz => ?_⟩
  rw [he, hz, map_zero, zero_mul]

theorem partFive : (∀ (R:Type) [Ring R] (I:Type) [Fintype I]
 (q x e:R) (θ:R ≃+* R) (a b:I → R),
 e*q=0 → q*x*θ q=∑ i, a i*e*q*b i → q*x*θ q=0) := by
  intro R _ I _ q x e θ a b hq h
  rw [h]
  exact Finset.sum_eq_zero fun i _ => by rw [mul_assoc (a i) e q, hq, mul_zero, zero_mul]

theorem partSix : (∀ (G V W:Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
 [T2Space G] [MeasurableSpace G] [BorelSpace G]
 [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
 [Module.Finite ℂ W] (ρ:G →* Module.End ℂ V) (θ:G ≃* G)
 (A:Module.End ℂ V) (inc:W →ₗ[ℂ] V) (ret:V →ₗ[ℂ] W)
 (k:ℕ) (q:Fin k → Module.End ℂ V) (I:Subgroup G)
 (η:MeasureTheory.Measure I) [η.IsHaarMeasure] [MeasureTheory.IsProbabilityMeasure η],
 let P := inc.comp ret
 let τ := fun j x => LinearMap.trace ℂ W (ret.comp ((ρ x*A*q j).comp inc))
 ret.comp inc=1 → (∀ x, A*ρ x=ρ (θ x)*A) → (∑ j,q j)=P →
 (∀ j, P*q j=q j ∧ q j*P=q j) → IsCompact (I:Set G) →
 (∀ u:I, P*ρ u.val=ρ u.val*P) →
 (∀ j x, Continuous (fun u:I => τ j (u.val⁻¹*x*θ u.val))) →
 ∀ x, LinearMap.trace ℂ W (ret.comp ((ρ x*A).comp inc))=
   ∑ j, ∫ u:I, τ j (u.val⁻¹*x*θ u.val) ∂η) := by
  classical
  intro G V W _ _ _ _ _ _ _ _ _ _ _ ρ θ A inc ret k q I η _ _ P τ
    hret hA hsum _hq hI hcomm hcont x
  let : CompactSpace I := isCompact_iff_compactSpace.mp hI
  let T : Module.End ℂ V →ₗ[ℂ] Module.End ℂ W :=
    { toFun := fun X => ret.comp (X.comp inc)
      map_add' := by intro X Y; ext w; simp
      map_smul' := by intro c X; ext w; simp }
  have hri (w : W) : ret (inc w) = w := LinearMap.congr_fun hret w
  have hleft (X : Module.End ℂ V) : T (P*X) = T X := by
    ext w
    exact hri (ret (X (inc w)))
  have hright (X : Module.End ℂ V) : T (X*P) = T X := by
    ext w
    exact congrArg (fun z => ret (X (inc z))) (hri w)
  have hmul (X Y : Module.End ℂ V) : T X * T Y = T (X*P*Y) := rfl
  have htrace (u : I) (X : Module.End ℂ V) :
      LinearMap.trace ℂ W (T (ρ u.val⁻¹ * X * ρ u.val)) = LinearMap.trace ℂ W (T X) := by
    have hprod : T (ρ u.val⁻¹ * X) * T (ρ u.val) = T (ρ u.val⁻¹ * X * ρ u.val) := by
      rw [hmul, mul_assoc _ P, hcomm u, ← mul_assoc, hright]
    rw [← hprod, LinearMap.trace_mul_comm, hmul, ← hcomm u, ← mul_assoc, mul_assoc P,
      ← map_mul, mul_inv_cancel, map_one, mul_one, hleft]
  let f (j : Fin k) (u : I) := τ j (u.val⁻¹*x*θ u.val)
  have hconst (u : I) : ∑ j, f j u = LinearMap.trace ℂ W (T (ρ x*A)) := by
    change ∑ j, LinearMap.trace ℂ W (T (ρ (u.val⁻¹*x*θ u.val)*A*q j)) = _
    rw [← map_sum, ← map_sum, ← Finset.mul_sum, hsum, hright, map_mul ρ, map_mul ρ,
      mul_assoc _ (ρ (θ u.val)) A, ← hA, ← mul_assoc, mul_assoc _ (ρ x) A, htrace]
  have hint (j : Fin k) : Integrable (f j) η :=
    (hcont j x).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  change LinearMap.trace ℂ W (T (ρ x*A)) = ∑ j, ∫ u, f j u ∂η
  rw [← integral_finsetSum Finset.univ (fun j _ => hint j)]
  simp_rw [hconst]
  simp

theorem partSeven : (∀ (G V:Type) [Group G] [AddCommGroup V] [Module ℂ V]
 (ρ:G →* Module.End ℂ V) (θ:G ≃* G) (A q:Module.End ℂ V)
 (U:Subgroup G), (∀ g, A*ρ g=ρ (θ g)*A) →
 (∀ u:U, ρ u.val*q=q) → ∀ x:G, ∀ u:U,
 ρ (x*θ u.val)*A*q=ρ x*A*q) := by
  intro G V _ _ _ ρ θ A q U hA hq x u
  rw [map_mul, mul_assoc (ρ x), ← hA, mul_assoc (ρ x), mul_assoc A, hq,
    mul_assoc]

theorem partTen : (∀ (V:Type) [AddCommGroup V] [Module ℂ V]
 (W:Submodule ℂ V) [Module.Finite ℂ W]
 (L A P:Module.End ℂ V) (E F:Module.End ℂ W),
 LinearMap.range L≤W → P*L=L →
 (∀ w:W, (E w).val=L (A w.val)) →
 (∀ w:W, (F w).val=L (A (P w.val))) →
 E*E=F*E ∧ LinearMap.trace ℂ W F=LinearMap.trace ℂ W E) := by
  intro V _ _ W _ L A P E F _hr hPL hE hF
  have hp (v : V) : P (L v) = L v := LinearMap.congr_fun hPL v
  have he (w : W) : P (E w).val = (E w).val := by rw [hE, hp]
  have hf (w : W) : P (F w).val = (F w).val := by rw [hF, hp]
  have h₁ : E*E = F*E := by
    apply LinearMap.ext
    intro w
    apply Subtype.ext
    change (E (E w)).val = (F (E w)).val
    rw [hE, hF, he]
  have h₂ : E*F = F*F := by
    apply LinearMap.ext
    intro w
    apply Subtype.ext
    change (E (F w)).val = (F (F w)).val
    rw [hE (F w), hF (F w), hf]
  have hnil : IsNilpotent (F-E) := by
    refine ⟨2, ?_⟩
    rw [pow_two, sub_mul, mul_sub, mul_sub, h₁, h₂, sub_self]
  have hz := (LinearMap.isNilpotent_trace_of_isNilpotent hnil).eq_zero
  rw [map_sub] at hz
  exact ⟨h₁, sub_eq_zero.mp hz⟩

end Twisted133

namespace Twisted133

open MeasureTheory Filter
open scoped Topology ENNReal

theorem partOne :
(∀ (G:Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
 [T2Space G] [MeasurableSpace G] [BorelSpace G]
 (μ:MeasureTheory.Measure G) [μ.IsHaarMeasure]
 (A B:Subgroup G) (D:Set G) (m n:ℕ) (x:Fin m → G) (y:Fin n → G),
 (∀ g∈D, (∃ i, g∈{z | ∃ a∈A, z=x i*a}) ∧
   (∃ j, g∈{z | ∃ b∈B, z=y j*b})) →
 μ D≤(m*n:ℕ)*μ (A⊓B:Set G)) := by
  classical
  intro G _ _ _ _ _ _ μ _ A B D m n x y h
  let T := fun p : Fin m × Fin n =>
    {z : G | (∃ a ∈ A, z = x p.1 * a) ∧ (∃ b ∈ B, z = y p.2 * b)}
  have hcover : D ⊆ ⋃ p, T p := by
    intro g hg
    obtain ⟨⟨i, hi⟩, ⟨j, hj⟩⟩ := h g hg
    exact Set.mem_iUnion.mpr ⟨(i,j), hi, hj⟩
  have hcell (p : Fin m × Fin n) : μ (T p) ≤ μ (A ⊓ B : Set G) := by
    rcases (T p).eq_empty_or_nonempty with he | ⟨z, hz⟩
    · simp [he]
    obtain ⟨⟨a, ha, hza⟩, ⟨b, hb, hzb⟩⟩ := hz
    have hsub : T p ⊆ (fun g => z⁻¹ * g) ⁻¹' (A ⊓ B : Set G) := by
      intro g hg
      obtain ⟨⟨u, hu, hgu⟩, ⟨v, hv, hgv⟩⟩ := hg
      change z⁻¹ * g ∈ A ∧ z⁻¹ * g ∈ B
      constructor
      · rw [hza, hgu, mul_inv_rev, mul_assoc, inv_mul_cancel_left]
        exact A.mul_mem (A.inv_mem ha) hu
      · rw [hzb, hgv, mul_inv_rev, mul_assoc, inv_mul_cancel_left]
        exact B.mul_mem (B.inv_mem hb) hv
    exact (measure_mono hsub).trans_eq (measure_preimage_mul μ z⁻¹ _)
  calc
    μ D ≤ μ (⋃ p, T p) := measure_mono hcover
    _ ≤ ∑ p, μ (T p) := measure_iUnion_fintype_le μ T
    _ ≤ ∑ _p : Fin m × Fin n, μ (A ⊓ B : Set G) := Finset.sum_le_sum (fun p _ => hcell p)
    _ = _ := by simp [nsmul_eq_mul]

theorem partTwo :
(∀ (G F:Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
 [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
 [NontriviallyNormedField F] (μ:MeasureTheory.Measure G) [μ.IsHaarMeasure]
 [MeasureTheory.SigmaFinite μ] (H:Subgroup G) [MeasurableSpace H] [BorelSpace H]
 (η:MeasureTheory.Measure H) [η.IsHaarMeasure] [MeasureTheory.IsProbabilityMeasure η]
 (Ω D:Set G) (Δ:G → F) (q κ C V:ℝ),
 IsCompact (H:Set G) → MeasurableSet Ω → MeasurableSet D →
 Continuous Δ → μ D≠⊤ → 1<q → 0<κ → 0<C → 0≤V →
 (∀ h:H, MeasureTheory.Measure.map (fun g:G => g*h.val) μ=μ) →
 Ω⊆D → (∀ h:H, (fun g:G => g*h.val) '' D=D) → (μ D).toReal≤V →
 (∀ n:ℕ, ∀ g∈D,
   (η {h:H | ‖Δ (g*h.val)‖≤q^(-(n:ℝ))}).toReal≤C*q^(-κ*n)) →
 (∀ n:ℕ, (μ (Ω ∩ {g | ‖Δ g‖≤q^(-(n:ℝ))})).toReal≤C*V*q^(-κ*n)) ∧
 μ (Ω ∩ {g | Δ g=0})=0) := by
  classical
  intro G F _ _ _ _ _ _ _ _ μ _ _ H _ _ η _ _ Ω D Δ q κ C V
    _ _ hD hΔ hfin hq hκ hC hV hmap hΩ hstable hvol htest
  have hq0 : 0 < q := zero_lt_one.trans hq
  let A := fun n : ℕ => {g : G | ‖Δ g‖ ≤ q^(-(n:ℝ))}
  have hbound (n : ℕ) : μ (Ω ∩ A n) ≤ ENNReal.ofReal (C * V * q ^ (-κ*n)) := by
    have ha : MeasurableSet (A n) := (isClosed_le hΔ.norm continuous_const).measurableSet
    let T : Set (G × H) := (fun p => p.1 * p.2.val) ⁻¹' A n
    have ht : MeasurableSet T :=
      ha.preimage (continuous_fst.mul (continuous_subtype_val.comp continuous_snd)).measurable
    have hsec (h : H) :
        μ.restrict D ((fun g : G => (g,h)) ⁻¹' T) = μ (D ∩ A n) := by
      let R := fun g : G => g*h.val
      have hr : Measurable R := (continuous_id.mul continuous_const).measurable
      have hd : R ⁻¹' D = D := by
        have hi : Function.Injective R := fun _ _ he => mul_right_cancel he
        exact (congrArg (fun s => R ⁻¹' s) (hstable h).symm).trans
          (Set.preimage_image_eq D hi)
      change μ.restrict D (R ⁻¹' A n) = _
      calc
        _ = μ (R ⁻¹' A n ∩ D) := Measure.restrict_apply (ha.preimage hr)
        _ = μ (R ⁻¹' (D ∩ A n)) := by rw [Set.preimage_inter, hd, Set.inter_comm]
        _ = Measure.map R μ (D ∩ A n) := (Measure.map_apply hr (hD.inter ha)).symm
        _ = μ (D ∩ A n) := by rw [show Measure.map R μ = μ from hmap h]
    have hprod : ((μ.restrict D).prod η) T = μ (D ∩ A n) := by
      rw [Measure.prod_apply_symm ht]
      simp only [hsec, lintegral_const, measure_univ, mul_one]
    have hr0 : 0 ≤ C * q^(-κ*n) := mul_nonneg hC.le (Real.rpow_nonneg hq0.le _)
    have hm : μ D ≤ ENNReal.ofReal V := (ENNReal.le_ofReal_iff_toReal_le hfin hV).mpr hvol
    calc
      μ (Ω ∩ A n) ≤ μ (D ∩ A n) := measure_mono (Set.inter_subset_inter_left _ hΩ)
      _ = ((μ.restrict D).prod η) T := hprod.symm
      _ = ∫⁻ g in D, η (Prod.mk g ⁻¹' T) ∂μ := Measure.prod_apply ht
      _ ≤ ∫⁻ _g in D, ENNReal.ofReal (C*q^(-κ*n)) ∂μ := by
        apply setLIntegral_mono measurable_const
        intro g hg
        exact (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top η _) hr0).mpr (htest n g hg)
      _ = ENNReal.ofReal (C*q^(-κ*n)) * μ D := setLIntegral_const _ _
      _ ≤ ENNReal.ofReal (C*q^(-κ*n)) * ENNReal.ofReal V := mul_le_mul_right hm _
      _ = _ := by rw [← ENNReal.ofReal_mul hr0, mul_right_comm]
  constructor
  · intro n
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) (hbound n)
  · have ht : Tendsto (fun n : ℕ => C * V * q^(-κ*n)) atTop (𝓝 0) := by
      have hr := tendsto_pow_atTop_nhds_zero_of_lt_one (Real.rpow_nonneg hq0.le (-κ))
        (Real.rpow_lt_one_of_one_lt_of_neg hq (neg_neg_of_pos hκ))
      simpa only [Real.rpow_mul_natCast hq0.le, mul_zero] using hr.const_mul (C * V)
    have hlim := ENNReal.tendsto_ofReal ht
    rw [ENNReal.ofReal_zero] at hlim
    apply le_bot_iff.mp
    apply ge_of_tendsto' hlim
    intro n
    refine (measure_mono ?_).trans (hbound n)
    intro g hg
    refine ⟨hg.1, ?_⟩
    change ‖Δ g‖ ≤ q^(-(n:ℝ))
    rw [show Δ g = 0 from hg.2, norm_zero]
    exact Real.rpow_nonneg hq0.le _

theorem partThree :
(∀ (X:Type) [MeasurableSpace X] (μ:MeasureTheory.Measure X)
 (Ω:ℕ → Set X) (Z:Set X), (⋃ n,Ω n)=Set.univ →
 (∀ n, μ (Ω n∩Z)=0) → μ Z=0) := by
  intro X _ μ Ω Z hcov hnull
  have he : Z = ⋃ n, Ω n ∩ Z := by rw [← Set.iUnion_inter, hcov, Set.univ_inter]
  rw [he]
  exact measure_iUnion_null hnull

end Twisted133

namespace Twisted133
open MeasureTheory Set
set_option maxHeartbeats 2400000 in
theorem partEight : (∀ (X:Type) [MeasurableSpace X] (μ:MeasureTheory.Measure X)
 (K:Set X) (I:Type) (ht:I → ℕ) (S:ℕ → Finset I)
 (N:X → ℕ) (term:I → X → ℂ) (T:ℕ → X → ℂ)
 (vol:ℕ → I → ℝ) (q κ c C:ℝ) (b d:ℕ),
 MeasurableSet K → (∀ n, MeasurableSet {x | N x=n}) →
 1<q → 0<κ → 0≤c → 0<C → 0<b →
 (∀ H i, i∈S H ↔ ht i≤H) →
 (∀ H x, x∈K → T H x=∑ i∈S H, term i x) →
 (∀ n i x, x∈K → N x=n → b*(n+1)<ht i → term i x=0) →
 (∀ n x, x∈K → N x=n →
   (∑ i∈S (b*(n+1)), ‖term i x‖)≤C*q^(c*n)) →
 (∀ n i, 0≤vol n i) →
 (∀ n, (∑ i∈S (b*(n+1)), vol n i)≤C*(1+(n:ℝ))^d) →
 (∀ n i, i∈S (b*(n+1)) →
   MeasureTheory.IntegrableOn (term i) (K∩{x | N x=n}) μ ∧
   (∫ x in K∩{x | N x=n}, ‖term i x‖ ∂μ)≤
      C*q^(-κ*n)*vol n i) →
 let f := fun x => T (b*(N x+1)) x
 (∀ n H x, x∈K → N x=n → b*(n+1)≤H → T H x=f x) ∧
 ∃ ε C':ℝ, 0<ε ∧ (c+1)*ε<κ ∧ 0<C' ∧
 MeasureTheory.IntegrableOn f K μ ∧
 MeasureTheory.IntegrableOn (fun x => ‖f x‖^(1+ε)) K μ ∧
 (∀ H x, x∈K → ‖T H x‖≤C*q^(c*N x)) ∧
 (∀ n H, (∫ x in K∩{x | N x=n}, ‖T H x‖ ∂μ)≤
   C^2*(1+(n:ℝ))^d*q^(-κ*n)) ∧
 ∀ H, MeasureTheory.IntegrableOn (fun x => ‖T H x-f x‖^(1+ε)) K μ ∧
 (∫ x in K, ‖T H x-f x‖^(1+ε) ∂μ)≤C'*q^(-κ/(4*b)*H)) := by
  classical
  intro X _ μ K I ht S N term T vol q κ c C b d mK mN hq hk hc hC hb hS hT hz hpoint hv hvsum hmass f
  have qp : 0 < q := by linarith
  let B (n : ℕ) := b*(n+1)
  let D (n : ℕ) := K ∩ {x | N x = n}
  have mD (n) : MeasurableSet (D n) := mK.inter (mN n)
  have dk : (⋃ n, D n) = K := by ext x; simp [D]
  have dd : Pairwise (Function.onFun Disjoint D) := by
    intro i j hij
    exact Set.disjoint_left.mpr fun x hx hy => hij (Eq.trans (Eq.symm hx.2) hy.2)
  have ss {H H' : ℕ} (h : H ≤ H') : S H ⊆ S H' :=
    fun i hi => (hS _ _).mpr (((hS _ _).mp hi).trans h)
  have stab (n H x) (hx : x ∈ K) (hn : N x = n) (hl : B n ≤ H) : T H x = f x := by
    change T H x = T (B (N x)) x
    rw [hn,hT _ _ hx,hT _ _ hx]
    exact (Finset.sum_subset (ss hl) fun i _ hi => hz n i x hx hn
      (lt_of_not_ge fun hi' => hi ((hS _ _).mpr hi'))).symm
  refine ⟨stab, ?_⟩
  let P (n : ℕ) := C*q^(c*(n:ℝ))
  let L (n : ℕ) := C^2*(1+(n:ℝ))^d*q^(-κ*(n:ℝ))
  have cut (n : ℕ) (g : X → ℂ) (H : ℕ) (hl : H ≤ B n)
      (he : EqOn (T H) g (D n)) :
      IntegrableOn g (D n) μ ∧ (∀ x ∈ D n, ‖g x‖ ≤ P n) ∧
      (∫ x in D n, ‖g x‖ ∂μ) ≤ L n := by
    have hm (i) (hi : i ∈ S H) : Integrable (term i) (μ.restrict (D n)) :=
      (hmass n i (ss hl hi)).1
    have hg : IntegrableOn g (D n) μ := by
      refine IntegrableOn.congr_fun (integrable_finsetSum _ hm) ?_ (mD n)
      exact fun x hx => (hT H x hx.1).symm.trans (he hx)
    have le (x) (hx : x ∈ D n) : ‖g x‖ ≤ ∑ i ∈ S H, ‖term i x‖ := by
      rw [← he hx, hT H x hx.1]
      exact norm_sum_le _ _
    refine ⟨hg, fun x hx => (le x hx).trans ?_, ?_⟩
    · exact (Finset.sum_le_sum_of_subset_of_nonneg (ss hl) fun i _ _ =>
        norm_nonneg (term i x)).trans (hpoint n x hx.1 hx.2)
    have hm' (i) (hi : i ∈ S H) : Integrable (fun x => ‖term i x‖) (μ.restrict (D n)) :=
      (hm i hi).norm
    refine (setIntegral_mono_on hg.norm (integrable_finsetSum _ hm') (mD n) le).trans ?_
    rw [integral_finsetSum _ hm']
    refine (Finset.sum_le_sum fun i hi => (hmass n i (ss hl hi)).2).trans ?_
    rw [← Finset.mul_sum]
    refine (mul_le_mul_of_nonneg_left ((Finset.sum_le_sum_of_subset_of_nonneg (ss hl)
      fun i _ _ => hv n i).trans (hvsum n)) (by positivity : 0 ≤ C*q^(-κ*(n:ℝ)))).trans_eq ?_
    unfold L
    ring
  have ce (n H : ℕ) : IntegrableOn (T H) (D n) μ ∧
      (∀ x ∈ D n, ‖T H x‖ ≤ P n) ∧ (∫ x in D n, ‖T H x‖ ∂μ) ≤ L n := by
    rcases le_total H (B n) with h | h
    · exact cut n (T H) H h (fun _ _ => rfl)
    · exact cut n (T H) (B n) le_rfl fun x hx =>
        (stab n _ x hx.1 hx.2 le_rfl).trans (stab n H x hx.1 hx.2 h).symm
  have cf (n : ℕ) := cut n f (B n) le_rfl fun x hx => stab n _ x hx.1 hx.2 le_rfl
  have hsum : Summable L := by
    have hw := (Tails.sums (a := (d:ℝ)) hq hk).mul_left (C^2)
    exact hw.congr fun n => by simp only [L,Tails.wt,Real.rpow_natCast,mul_assoc]
  have fi : IntegrableOn f K μ := by
    rw [← dk]
    exact integrableOn_iUnion_of_summable_integral_norm (fun n => (cf n).1)
      (Summable.of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _)
        (fun n => (cf n).2.2) hsum)
  let ε := κ / (2*(c+1))
  have ep : 0 < ε := by unfold ε; positivity
  have ee : (c+1)*ε = κ/2 := by unfold ε; field_simp
  have ec : c*ε ≤ κ/2 := by nlinarith only [ep,ee]
  let A := (2*C)^ε*(2*C^2)
  let W := Tails.wt q (d:ℝ) (κ/4)
  have ws : Summable W := Tails.sums hq (by positivity)
  have wn (n) : 0 ≤ W n := Tails.wt0 qp _ _ _
  let Z := q^(κ/4)*A * (∑' n, W n) + 1
  have zp : 0 < Z := by
    have h : 0 ≤ ∑' n,W n := tsum_nonneg wn
    unfold Z A
    positivity
  let R (H : ℕ) := q^(-κ/(4*b)*(H:ℝ))
  have cutPow (n H : ℕ) (hH : H < B n) :
      (2*P n)^ε*(2*L n) ≤ (q^(κ/4)*A * R H)*W n := by
    have hb' : 0 < (b:ℝ) := by exact_mod_cast hb
    have hn : (H:ℝ) ≤ (b:ℝ)*(n+1) := by exact_mod_cast hH.le
    have hc' : -κ*(n:ℝ)+c*n*ε ≤ κ/4 + (-κ/(4*b)*H) + (-(κ/4)*n) := by
      have hu : κ/(4*b)*H ≤ κ/4*(n+1) :=
        (mul_le_mul_of_nonneg_left hn (by positivity : 0 ≤ κ/(4*b))).trans_eq (by field_simp)
      rw [neg_div]
      nlinarith only [hu,mul_le_mul_of_nonneg_right ec (Nat.cast_nonneg (α:=ℝ) n)]
    have hp := Real.rpow_le_rpow_of_exponent_le hq.le hc'
    rw [Real.rpow_add qp,Real.rpow_add qp,Real.rpow_add qp,Real.rpow_mul qp.le (c*n) ε] at hp
    dsimp [P,L,R,A,W,Tails.wt]
    rw [Real.rpow_natCast,← mul_assoc 2 C,Real.mul_rpow (by positivity) (by positivity)]
    convert! mul_le_mul_of_nonneg_left hp
      (by positivity : 0 ≤ (2*C)^ε*(2*C^2)*(1+(n:ℝ))^d) using 1 <;> ring
  have power (g : X → ℂ) (H : ℕ) (ig : ∀ n, IntegrableOn g (D n) μ)
      (pg : ∀ n, ∀ x ∈ D n, ‖g x‖ ≤ 2*P n)
      (lg : ∀ n, (∫ x in D n, ‖g x‖ ∂μ) ≤ 2*L n)
      (zg : ∀ n, B n ≤ H → ∀ x ∈ D n, g x = 0) :
      IntegrableOn (fun x => ‖g x‖^(1+ε)) K μ ∧
      (∫ x in K, ‖g x‖^(1+ε) ∂μ) ≤ Z*R H := by
    let u (x) := ‖g x‖^(1+ε)
    have un (x) : 0 ≤ u x := by unfold u; positivity
    have pp (n) : 0 ≤ (2*P n)^ε := by unfold P; positivity
    have ui (n) : IntegrableOn u (D n) μ ∧
        (∫ x in D n, u x ∂μ) ≤ (q^(κ/4)*A*R H)*W n := by
      have h (x) (hx : x ∈ D n) : u x ≤ (2*P n)^ε * ‖g x‖ := by
        unfold u
        rw [Real.rpow_add' (norm_nonneg _) (by positivity),Real.rpow_one,mul_comm]
        exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (norm_nonneg _)
          (pg n x hx) ep.le) (norm_nonneg _)
      have mu : AEStronglyMeasurable u (μ.restrict (D n)) :=
        ((ig n).aestronglyMeasurable.norm.aemeasurable.pow aemeasurable_const).aestronglyMeasurable
      have Im := Integrable.const_mul ((ig n).norm) ((2*P n)^ε)
      have iu : IntegrableOn u (D n) μ := Im.mono' mu
        (ae_restrict_of_forall_mem (mD n) fun x hx => by
          rw [Real.norm_eq_abs,abs_of_nonneg (un x)]
          exact h x hx)
      refine ⟨iu, ?_⟩
      rcases lt_or_ge H (B n) with hh | hh
      · refine (setIntegral_mono_on iu Im (mD n) h).trans ?_
        rw [integral_const_mul]
        exact (mul_le_mul_of_nonneg_left (lg n) (pp n)).trans (cutPow n H hh)
      · have hu : (∫ x in D n, u x ∂μ) = 0 := by
          apply setIntegral_eq_zero_of_forall_eq_zero
          intro x hx
          simp [u,zg n hh x hx,Real.zero_rpow (by positivity : (1+ε) ≠ 0)]
        rw [hu]
        exact mul_nonneg (by unfold A R; positivity) (wn n)
    have ts := ws.mul_left (q^(κ/4)*A*R H)
    have ss' : Summable (fun n => ∫ x in D n, u x ∂μ) :=
      Summable.of_nonneg_of_le (fun _ => integral_nonneg un) (fun n => (ui n).2) ts
    have iu : IntegrableOn u (⋃ n, D n) μ := by
      apply integrableOn_iUnion_of_summable_integral_norm (fun n => (ui n).1)
      simpa only [Real.norm_eq_abs,abs_of_nonneg (un _)] using ss'
    change IntegrableOn u K μ ∧ (∫ x in K, u x ∂μ) ≤ _
    rw [← dk,integral_iUnion mD dd iu]
    refine ⟨iu,(ss'.tsum_le_tsum (fun n => (ui n).2) ts).trans ?_⟩
    rw [tsum_mul_left]
    dsimp [Z]
    nlinarith only [show 0 < R H by unfold R; positivity]
  refine ⟨ε, Z, ep, by linarith, zp, fi, ?_, fun H x hx =>
    (ce (N x) H).2.1 x ⟨hx,rfl⟩, fun n H => (ce n H).2.2, ?_⟩
  · refine (power f 0 (fun n => (cf n).1) (fun n x hx => ((cf n).2.1 x hx).trans ?_)
      (fun n => (cf n).2.2.trans ?_) ?_).1
    · have := (norm_nonneg _).trans ((cf n).2.1 x hx)
      linarith
    · have := (integral_nonneg fun x => norm_nonneg (f x)).trans (cf n).2.2
      linarith
    · intro n hn
      exact absurd hn (not_le.mpr (Nat.mul_pos hb (Nat.succ_pos n)))
  intro H
  refine power (fun x => T H x - f x) H (fun n => (ce n H).1.sub (cf n).1) ?_ ?_ ?_
  · intro n x hx
    exact (norm_sub_le _ _).trans (by linarith only [(ce n H).2.1 x hx,(cf n).2.1 x hx])
  · intro n
    have h₁ := (ce n H).1
    have h₂ := (cf n).1
    refine (setIntegral_mono_on (h₁.sub h₂).norm (h₁.norm.add h₂.norm)
      (mD n) (fun x _ => norm_sub_le _ _)).trans ?_
    simp only [Pi.add_apply]
    rw [integral_add h₁.norm h₂.norm]
    linarith only [(ce n H).2.2,(cf n).2.2]
  · exact fun n hn x hx => sub_eq_zero.mpr (stab n H x hx.1 hx.2 hn)
end Twisted133

open Twisted133

theorem Conjectures.EdgePublic.HcTwistedVolumeShellsAndFullTrace : (by
  classical
  exact ((∀ (G:Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
 [T2Space G] [MeasurableSpace G] [BorelSpace G]
 (μ:MeasureTheory.Measure G) [μ.IsHaarMeasure]
 (A B:Subgroup G) (D:Set G) (m n:ℕ) (x:Fin m → G) (y:Fin n → G),
 (∀ g∈D, (∃ i, g∈{z | ∃ a∈A, z=x i*a}) ∧
   (∃ j, g∈{z | ∃ b∈B, z=y j*b})) →
 μ D≤(m*n:ℕ)*μ (A⊓B:Set G)) ∧
(∀ (G F:Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
 [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
 [NontriviallyNormedField F] (μ:MeasureTheory.Measure G) [μ.IsHaarMeasure]
 [MeasureTheory.SigmaFinite μ] (H:Subgroup G) [MeasurableSpace H] [BorelSpace H]
 (η:MeasureTheory.Measure H) [η.IsHaarMeasure] [MeasureTheory.IsProbabilityMeasure η]
 (Ω D:Set G) (Δ:G → F) (q κ C V:ℝ),
 IsCompact (H:Set G) → MeasurableSet Ω → MeasurableSet D →
 Continuous Δ → μ D≠⊤ → 1<q → 0<κ → 0<C → 0≤V →
 (∀ h:H, MeasureTheory.Measure.map (fun g:G => g*h.val) μ=μ) →
 Ω⊆D → (∀ h:H, (fun g:G => g*h.val) '' D=D) → (μ D).toReal≤V →
 (∀ n:ℕ, ∀ g∈D,
   (η {h:H | ‖Δ (g*h.val)‖≤q^(-(n:ℝ))}).toReal≤C*q^(-κ*n)) →
 (∀ n:ℕ, (μ (Ω ∩ {g | ‖Δ g‖≤q^(-(n:ℝ))})).toReal≤C*V*q^(-κ*n)) ∧
 μ (Ω ∩ {g | Δ g=0})=0) ∧
(∀ (X:Type) [MeasurableSpace X] (μ:MeasureTheory.Measure X)
 (Ω:ℕ → Set X) (Z:Set X), (⋃ n,Ω n)=Set.univ →
 (∀ n, μ (Ω n∩Z)=0) → μ Z=0) ∧
(∀ (R V:Type) [Ring R] [Algebra ℂ R] [AddCommGroup V] [Module ℂ V]
 (θ:R ≃ₐ[ℂ] R) (ρ:R →ₐ[ℂ] Module.End ℂ V) (A:Module.End ℂ V),
 (∀ x, A*ρ x=ρ (θ x)*A) →
 ∀ q x:R, ρ q*ρ x*A*ρ q=ρ (q*x*θ q)*A ∧
   (q*x*θ q=0 → ρ q*ρ x*A*ρ q=0)) ∧
(∀ (R:Type) [Ring R] (I:Type) [Fintype I]
 (q x e:R) (θ:R ≃+* R) (a b:I → R),
 e*q=0 → q*x*θ q=∑ i, a i*e*q*b i → q*x*θ q=0) ∧
(∀ (G V W:Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
 [T2Space G] [MeasurableSpace G] [BorelSpace G]
 [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
 [Module.Finite ℂ W] (ρ:G →* Module.End ℂ V) (θ:G ≃* G)
 (A:Module.End ℂ V) (inc:W →ₗ[ℂ] V) (ret:V →ₗ[ℂ] W)
 (k:ℕ) (q:Fin k → Module.End ℂ V) (I:Subgroup G)
 (η:MeasureTheory.Measure I) [η.IsHaarMeasure] [MeasureTheory.IsProbabilityMeasure η],
 let P := inc.comp ret
 let τ := fun j x => LinearMap.trace ℂ W (ret.comp ((ρ x*A*q j).comp inc))
 ret.comp inc=1 → (∀ x, A*ρ x=ρ (θ x)*A) → (∑ j,q j)=P →
 (∀ j, P*q j=q j ∧ q j*P=q j) → IsCompact (I:Set G) →
 (∀ u:I, P*ρ u.val=ρ u.val*P) →
 (∀ j x, Continuous (fun u:I => τ j (u.val⁻¹*x*θ u.val))) →
 ∀ x, LinearMap.trace ℂ W (ret.comp ((ρ x*A).comp inc))=
   ∑ j, ∫ u:I, τ j (u.val⁻¹*x*θ u.val) ∂η) ∧
(∀ (G V:Type) [Group G] [AddCommGroup V] [Module ℂ V]
 (ρ:G →* Module.End ℂ V) (θ:G ≃* G) (A q:Module.End ℂ V)
 (U:Subgroup G), (∀ g, A*ρ g=ρ (θ g)*A) →
 (∀ u:U, ρ u.val*q=q) → ∀ x:G, ∀ u:U,
 ρ (x*θ u.val)*A*q=ρ x*A*q) ∧
(∀ (X:Type) [MeasurableSpace X] (μ:MeasureTheory.Measure X)
 (K:Set X) (I:Type) (ht:I → ℕ) (S:ℕ → Finset I)
 (N:X → ℕ) (term:I → X → ℂ) (T:ℕ → X → ℂ)
 (vol:ℕ → I → ℝ) (q κ c C:ℝ) (b d:ℕ),
 MeasurableSet K → (∀ n, MeasurableSet {x | N x=n}) →
 1<q → 0<κ → 0≤c → 0<C → 0<b →
 (∀ H i, i∈S H ↔ ht i≤H) →
 (∀ H x, x∈K → T H x=∑ i∈S H, term i x) →
 (∀ n i x, x∈K → N x=n → b*(n+1)<ht i → term i x=0) →
 (∀ n x, x∈K → N x=n →
   (∑ i∈S (b*(n+1)), ‖term i x‖)≤C*q^(c*n)) →
 (∀ n i, 0≤vol n i) →
 (∀ n, (∑ i∈S (b*(n+1)), vol n i)≤C*(1+(n:ℝ))^d) →
 (∀ n i, i∈S (b*(n+1)) →
   MeasureTheory.IntegrableOn (term i) (K∩{x | N x=n}) μ ∧
   (∫ x in K∩{x | N x=n}, ‖term i x‖ ∂μ)≤
      C*q^(-κ*n)*vol n i) →
 let f := fun x => T (b*(N x+1)) x
 (∀ n H x, x∈K → N x=n → b*(n+1)≤H → T H x=f x) ∧
 ∃ ε C':ℝ, 0<ε ∧ (c+1)*ε<κ ∧ 0<C' ∧
 MeasureTheory.IntegrableOn f K μ ∧
 MeasureTheory.IntegrableOn (fun x => ‖f x‖^(1+ε)) K μ ∧
 (∀ H x, x∈K → ‖T H x‖≤C*q^(c*N x)) ∧
 (∀ n H, (∫ x in K∩{x | N x=n}, ‖T H x‖ ∂μ)≤
   C^2*(1+(n:ℝ))^d*q^(-κ*n)) ∧
 ∀ H, MeasureTheory.IntegrableOn (fun x => ‖T H x-f x‖^(1+ε)) K μ ∧
 (∫ x in K, ‖T H x-f x‖^(1+ε) ∂μ)≤C'*q^(-κ/(4*b)*H)) ∧
(∀ (G F:Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
 [NontriviallyNormedField F] (J:ℕ → Subgroup G) (Δ:G → F)
 (T:ℕ → G → ℂ) (f:G → ℂ) (q:ℝ) (c:ℕ),
 1<q → 0<c → (∀ k, IsOpen (J k:Set G)) →
 (∀ x, Δ x≠0 → ∃ N, ∀ H≥N, T H x=f x) →
 (∀ (n:ℕ) x, q^(-(n:ℝ))≤‖Δ x‖ → ∀ u∈J (c*(n+1)),
   ‖Δ (x*u)‖=‖Δ x‖ ∧ ∀ H, T H (x*u)=T H x) →
 (∀ x, Δ x≠0 → ∃ O:Set G, IsOpen O ∧ x∈O ∧ ∀ y∈O, f y=f x) ∧
 ∀ (n:ℕ) x, q^(-(n:ℝ))≤‖Δ x‖ → ∀ u∈J (c*(n+1)), f (x*u)=f x) ∧
(∀ (V:Type) [AddCommGroup V] [Module ℂ V]
 (W:Submodule ℂ V) [Module.Finite ℂ W]
 (L A P:Module.End ℂ V) (E F:Module.End ℂ W),
 LinearMap.range L≤W → P*L=L →
 (∀ w:W, (E w).val=L (A w.val)) →
 (∀ w:W, (F w).val=L (A (P w.val))) →
 E*E=F*E ∧ LinearMap.trace ℂ W F=LinearMap.trace ℂ W E) ∧
(∀ (G:Type) [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
 (μ:MeasureTheory.Measure G) (T:ℕ → G → ℂ) (f:G → ℂ)
 (τ:LocallyConstant G ℂ →ₗ[ℂ] ℂ) (R:LocallyConstant G ℂ →ₗ[ℂ] ℂ)
 (p:ENNReal), 1<p → p<⊤ →
 (∀ K:Set G, IsCompact K → μ K≠⊤ ∧ MeasureTheory.IntegrableOn f K μ ∧
   (∀ H, MeasureTheory.IntegrableOn (T H) K μ) ∧
   Filter.Tendsto (fun H => MeasureTheory.eLpNorm (T H-f) p (μ.restrict K))
     Filter.atTop (nhds 0)) →
 (∀ φ:LocallyConstant G ℂ, HasCompactSupport (φ:G → ℂ) →
   (∃ H₀, ∀ H≥H₀, (∫ x, φ x*T H x ∂μ)=τ φ) ∧
   τ φ=(∫ x, φ x*f x ∂μ)+R φ) →
 ∀ φ:LocallyConstant G ℂ, HasCompactSupport (φ:G → ℂ) →
 τ φ=(∫ x, φ x*f x ∂μ) ∧ R φ=0))) := by
  exact ⟨partOne, partTwo, partThree, partFour, partFive, partSix, partSeven, partEight, partNine, partTen, partEleven⟩
