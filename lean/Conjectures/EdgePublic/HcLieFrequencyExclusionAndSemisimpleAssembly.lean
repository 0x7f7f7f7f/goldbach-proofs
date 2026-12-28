import Mathlib

theorem Conjectures.EdgePublic.HcLieFrequencyExclusionAndSemisimpleAssembly : (by
  classical
  exact ((∀ (F:Type) [NontriviallyNormedField F] [CompleteSpace F] [ProperSpace F]
 [IsUltrametricDist F] [MeasurableSpace F] [BorelSpace F] (r d:ℕ)
 (ψ:F →+ Additive ℂˣ) (π:F) (q:ℝ)
 (μ:MeasureTheory.Measure (Fin r → F)) [μ.IsAddHaarMeasure]
 (ζ:Fin d → Fin r → F) (Z:Fin r → F) (c:Fin d → F) (a:Fin d → ℂ)
 (k b:ℕ),
 let dot:=fun u v:Fin r → F => ∑ i,u i*v i
 let ball:={x:Fin r → F | ‖x‖≤q^(-(b:ℝ))}
 1<q → π≠0 → ‖π‖=q⁻¹ → Continuous ψ →
 (∀ (u:Fin r → F) (l:ℤ),
   (∀ x:Fin r → F,‖x‖≤q^(-(l:ℝ)) → ψ (dot u x)=0) ↔ ‖u‖≤q^(l:ℝ)) →
 (∑ j:Fin d,a j*(∫ x in ball,
   ((ψ (c j+dot (π^(-(k:ℤ)) • ζ j+Z) x)).toMul:ℂ) ∂μ))≠0 →
 ∃ j:Fin d,‖π^k • Z+ζ j‖≤q^((b:ℝ)-k)) ∧
(∀ (F E:Type) [NontriviallyNormedField F]
 [NormedAddCommGroup E] [NormedSpace F E] [FiniteDimensional F E] [ProperSpace E]
 (NG K K'':Set E) (A:ℕ → Set E) (π:F) (q:ℝ) (c:ℕ),
 1<q → π≠0 → ‖π‖=q⁻¹ →
 IsClosed NG → (∀ x,x∈NG ↔ -x∈NG) →
 IsCompact K → Disjoint K NG → IsCompact K'' →
 (∀ C:Set E,IsCompact C → Disjoint C NG →
   ∃ d:ℕ,∀ j≥d,Disjoint (A j) C) →
 ∃ C:ℕ,∀ (k m:ℕ) (ζ Z:E),m+C<k → ζ∈K → π^k • Z∈A (k-m) →
 π^k • Z+ζ∉(fun x:E => π^((k:ℤ)-((k+1)/2+c)) • x) '' K'') ∧
(∀ (X T:Type) [AddCommGroup T] [Module ℂ T]
 (value:T →ₗ[ℂ] (X → ℂ)) (S:Set X) (D:T →ₗ[ℂ] ℂ) (a:T),
 (∀ f:T,(∀ x∈S,value f x=0) → D f=0) →
 (∀ x∈S,value a x=0) → D a=0) ∧
∀ (T W O Ξ P:Type) [AddCommGroup T] [Module ℂ T] [Fintype O]
 (ball:ℕ → Submodule ℂ T) (τ:O → T →ₗ[ℂ] ℂ)
 (D:ℕ → W → T →ₗ[ℂ] ℂ) (n d:ℕ) (test:Fin n → ℕ → Ξ → T)
 (regular:ℕ → Set P) (valueD:ℕ → W → P → ℂ) (valueτ:O → P → ℂ),
 (∀ j,LinearIndependent ℂ (fun o => (τ o).comp (ball j).subtype)) →
 (∀ (L:T →ₗ[ℂ] ℂ) j,(∀ i ξ,L (test i j ξ)=0) →
   L.comp (ball (j+d)).subtype∈Submodule.span ℂ
     (Set.range (fun o => (τ o).comp (ball (j+d)).subtype))) →
 (∀ i,∃ c:ℕ,∀ m w k,m+c<k → ∀ ξ,D m w (test i k ξ)=0) →
 (∀ m w j x,x∈regular j → ∃ (a:T) (mass:ℂ),a∈ball j ∧ mass≠0 ∧
   D m w a=mass*valueD m w x ∧ ∀ o,τ o a=mass*valueτ o x) →
 ∃ C:ℕ,∀ m w,∃! coeff:O → ℂ,
   (∀ a:ball (m+C),D m w a.val=∑ o,coeff o*τ o a.val) ∧
   ∀ x∈regular (m+C),valueD m w x=∑ o,coeff o*valueτ o x)) := by
  classical
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro F _ _ _ _ _ _ r d ψ π q μ _ ζ Z c a k b dot ball hq hπ hn hψ hd hsum
    obtain ⟨j,_,hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum
    let u := π^(-(k:ℤ)) • ζ j + Z
    let f := fun x => ((ψ (c j+dot u x)).toMul:ℂ)
    have hne : (∫ x in ball, f x ∂μ) ≠ 0 := right_ne_zero_of_mul hj
    have hball : MeasurableSet ball := measurableSet_le measurable_norm measurable_const
    rw [← MeasureTheory.integral_indicator hball] at hne
    have hchar (y : Fin r → F) (hy : ‖y‖ ≤ q^(-(b:ℝ))) : ψ (dot u y) = 0 := by
      let t := ((ψ (dot u y)).toMul:ℂ)
      have htrans (x : Fin r → F) : ball.indicator f (x + y) = ball.indicator f x * t := by
        have hb : x+y ∈ ball ↔ x ∈ ball := by
          constructor
          · intro h
            have hh := (IsUltrametricDist.norm_add_le_max (x+y) (-y)).trans
              (max_le (show ‖x+y‖ ≤ q^(-(b:ℝ)) from h) (by simpa using hy))
            simpa [ball] using hh
          · intro h
            exact (IsUltrametricDist.norm_add_le_max x y).trans (max_le h hy)
        by_cases hx : x ∈ ball
        · rw [Set.indicator_of_mem (hb.mpr hx),Set.indicator_of_mem hx]
          have he : dot u (x+y) = dot u x + dot u y := by
            simp only [dot, Pi.add_apply, mul_add, Finset.sum_add_distrib]
          unfold f t
          rw [he, ← add_assoc, map_add ψ (c j + dot u x)]
          rfl
        · rw [Set.indicator_of_notMem (mt hb.mp hx), Set.indicator_of_notMem hx, zero_mul]
      have he := MeasureTheory.integral_add_right_eq_self (μ := μ) (ball.indicator f) y
      simp_rw [htrans] at he
      rw [MeasureTheory.integral_mul_const] at he
      have he' : t = 1 := mul_left_cancel₀ hne (he.trans (mul_one _).symm)
      exact Additive.toMul.injective (Units.ext he')
    have hu : ‖u‖ ≤ q^(b:ℝ) := by
      simpa using (hd u (b:ℤ)).mp (by simpa using hchar)
    have he : π^k • Z + ζ j = π^k • u := by
      simp only [u, smul_add, zpow_neg, zpow_natCast, smul_inv_smul₀ (pow_ne_zero _ hπ)]
      exact add_comm _ _
    refine ⟨j, ?_⟩
    rw [he, norm_smul, norm_pow, hn, Real.rpow_sub (by linarith : 0 < q), Real.rpow_natCast,
      div_eq_mul_inv, inv_pow, mul_comm]
    have hq0 : 0 < q := one_pos.trans hq
    rw [Real.rpow_natCast] at hu ⊢
    exact mul_le_mul_of_nonneg_right hu (inv_nonneg.mpr (pow_nonneg hq0.le k))
  · intro F E _ _ _ _ _ NG K K'' A π q c hq hπ hn hclosed hneg hK hdis hK' hA
    let S := (fun x : E => -x) '' K
    have hS : IsCompact S := hK.image continuous_neg
    have hsub : S ⊆ NGᶜ := by
      rintro _ ⟨x,hx,rfl⟩ h
      exact Set.disjoint_left.mp hdis hx ((hneg x).mpr h)
    obtain ⟨δ,hδ,ht⟩ := hS.exists_cthickening_subset_open hclosed.isOpen_compl hsub
    obtain ⟨d,hd⟩ := hA (Metric.cthickening δ S) hS.cthickening
      (Set.disjoint_left.mpr fun _ hx hy => ht hx hy)
    obtain ⟨M,hM⟩ := isBounded_iff_forall_norm_le.mp hK'.isBounded
    have hlt : ‖π‖ < 1 := by rw [hn]; exact inv_lt_one_of_one_lt₀ hq
    have htend := (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) hlt).mul_const M
    rw [zero_mul] at htend
    obtain ⟨N,hN⟩ := Filter.eventually_atTop.1 (htend.eventually (gt_mem_nhds hδ))
    refine ⟨d + 2 * (N+c+1), ?_⟩
    intro k m ζ Z hkm hζ hz
    rintro ⟨x,hx,he⟩
    refine Set.disjoint_left.mp (hd (k-m) (by omega)) hz
      (Metric.mem_cthickening_of_dist_le _ (-ζ) _ _ ⟨ζ,hζ,rfl⟩ ?_)
    rw [dist_eq_norm, sub_neg_eq_add, ← he]
    let l : ℤ := (k:ℤ)-((k+1)/2+c)
    change ‖π^l • x‖ ≤ δ
    have hnl : (N:ℤ) ≤ l := by unfold l; omega
    have hel : (l.toNat:ℤ) = l := by omega
    rw [← hel, zpow_natCast, norm_smul, norm_pow]
    exact le_trans (mul_le_mul_of_nonneg_left (hM x hx) (by positivity))
      (le_of_lt (hN l.toNat (by omega)))
  · intro X T _ _ value S D a h ha
    exact h a ha
  intro T W O Ξ P _ _ _ ball τ D n d test regular valueD valueτ hlin hspan hc hprobe
  choose c hc using hc
  let t := Finset.univ.sup c + 1
  refine ⟨t+d, ?_⟩
  intro m w
  have hmem := hspan (D m w) (m+t) (fun i ξ =>
    hc i m w _ (by
      have : c i ≤ Finset.univ.sup c := Finset.le_sup (Finset.mem_univ i)
      unfold t
      omega) ξ)
  rw [Nat.add_assoc] at hmem
  obtain ⟨a,ha⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hmem
  have hmain (x : ball (m+(t+d))) : D m w x.val = ∑ o, a o * τ o x.val := by
    simpa only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply,
      Submodule.subtype_apply, smul_eq_mul] using (DFunLike.congr_fun ha x).symm
  refine ⟨a, ⟨hmain, ?_⟩, ?_⟩
  · intro x hx
    obtain ⟨y,b,hy,hb,he,ho⟩ := hprobe m w _ x hx
    apply mul_left_cancel₀ hb
    rw [← he, Finset.mul_sum]
    refine (hmain ⟨y,hy⟩).trans ?_
    apply Finset.sum_congr rfl
    intro o _
    change a o * τ o y = _
    rw [ho]
    ring
  · intro a' ha'
    apply funext
    apply Fintype.linearIndependent_iffₛ.mp (hlin (m+(t+d))) a' a
    rw [ha]
    ext x
    simpa only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply,
      Submodule.subtype_apply, smul_eq_mul] using (ha'.1 x).symm
