import Mathlib

namespace IsoDesc

private theorem dist_scale {q L : ℝ} (hq : 1 < q) (hL : 1 ≤ L)
    (b t : ℝ) (ht : 1 ≤ t) :
    L * q ^ (-(b + Real.logb q L) * t) ≤ q ^ (-b * t) := by
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hl : 0 ≤ Real.logb q L := Real.logb_nonneg hq hL
  calc
    _ = q ^ (Real.logb q L + -(b + Real.logb q L) * t) := by
      rw [Real.rpow_add hq0, Real.rpow_logb hq0 hq.ne' (zero_lt_one.trans_le hL)]
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hq.le (by nlinarith)

theorem transfer : ∀ (F A:Type) [NontriviallyNormedField F] [ProperSpace F] [Infinite F]
 [CommRing A] [Algebra F A] (n:ℕ)
 (ad:Matrix (Fin n) (Fin n) A) (Q:Matrix (Fin n) (Fin n) F),
 Q.det ≠ 0 → Q.transpose = Q →
 ad.transpose*(Q.map (algebraMap F A))*ad=Q.map (algebraMap F A) →
 ∀ (E:Type) [NormedAddCommGroup E] [NormedSpace F E]
 [FiniteDimensional F E] [MeasurableSpace E] [BorelSpace E]
 [MeasurableSpace (Fin n → F)] [BorelSpace (Fin n → F)]
 (u:(Fin n → F) ≃L[F] E) (J:Type)
 (TV:Submodule ℂ (LocallyConstant (Fin n → F) ℂ))
 (TE:Submodule ℂ (LocallyConstant E ℂ))
 (DV:Submodule ℂ (LocallyConstant ((Fin n → F) →L[F] F) ℂ))
 (DE:Submodule ℂ (LocallyConstant (E →L[F] F) ℂ))
 (pull:TE →ₗ[ℂ] TV) (dual:DV →ₗ[ℂ] DE)
 (fv:TV →ₗ[ℂ] DV) (fe:TE →ₗ[ℂ] DE)
 (WV:J → DV →ₗ[ℂ] ℂ) (WE:J → DE →ₗ[ℂ] ℂ)
 (ν:MeasureTheory.Measure (Fin n → F)) [ν.IsAddHaarMeasure]
 (μ:MeasureTheory.Measure E) [μ.IsAddHaarMeasure] (ψ:F → ℂ)
 (D:E → F) (v:E → ℕ) (q ε δ b:ℝ) (m:ℕ),
 1<q → 0<ε → 0≤δ → 0<b → Continuous ψ → (∀ a,‖ψ a‖=1) →
 μ=MeasureTheory.Measure.map u ν →
 (∀ t x,(pull t).val x=t.val (u x)) →
 (∀ t ξ,(dual t).val ξ=t.val (ξ.comp u.toContinuousLinearMap)) →
 (∀ i t,WV i t=WE i (dual t)) →
 (∀ t ξ,(fv t).val ξ=∫ x,t.val x*ψ (ξ x) ∂ν) →
 (∀ t ξ,(fe t).val ξ=∫ x,t.val x*ψ (ξ x) ∂μ) →
 (∀ T:Matrix (Fin n) (Fin n) F,Matrix.det T≠0 → T.transpose=T →
   ad.transpose*(T.map (algebraMap F A))*ad=T.map (algebraMap F A) →
   ∀ K:Set (Fin n → F),IsCompact K →
   ∃ R:Submodule ℂ ((Fin n → F) → ℂ),FiniteDimensional ℂ R ∧
   ∀ i:J,∃ h:R,
   MeasureTheory.IntegrableOn (fun x => ‖h.val x‖^(1+ε)) K ν ∧
   (∀ t:TV,tsupport t.val⊆K → WV i (fv t)=∫ x in K,t.val x*h.val x ∂ν) ∧
   (∃ a:ℝ,∀ x∈K,D (u x)≠0 → ‖D (u x)‖^δ*‖h.val x‖≤a) ∧
   ∀ x∈K,∀ y∈K,D (u x)≠0 → D (u y)≠0 →
     dist y x≤q^(-b*(1+(m:ℝ)+(v (u x):ℝ))) → h.val y=h.val x) →
 (∀ t:TE,dual (fv (pull t))=fe t) ∧
 ∃ b':ℝ,0<b' ∧ ∀ C:Set E,IsCompact C →
 ∃ R:Submodule ℂ (E → ℂ),FiniteDimensional ℂ R ∧
 ∀ i:J,∃ f:R,
 MeasureTheory.IntegrableOn (fun x => ‖f.val x‖^(1+ε)) C μ ∧
 (∀ t:TE,tsupport t.val⊆C → WE i (fe t)=∫ x in C,t.val x*f.val x ∂μ) ∧
 (∃ a:ℝ,∀ x∈C,D x≠0 → ‖D x‖^δ*‖f.val x‖≤a) ∧
 ∀ x∈C,∀ y∈C,D x≠0 → D y≠0 →
   dist y x≤q^(-b'*(1+(m:ℝ)+(v x:ℝ))) → f.val y=f.val x := by

  intro F A _ _ _ _ _ n ad Q hdet hsym had E _ _ _ _ _ _ _ u J TV TE DV DE
    pull dual fv fe WV WE ν _ μ _ ψ D v q ε δ b m hq _ _ hb _ _ hμ hp hd hw hv he hQ
  have hu : MeasurableEmbedding u := u.toHomeomorph.measurableEmbedding
  have hFourier : ∀ t : TE, dual (fv (pull t)) = fe t := by
    intro t
    apply Subtype.ext
    apply LocallyConstant.ext
    intro ξ
    rw [hd, hv, he, hμ, hu.integral_map]
    simp only [hp, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe]
  let L := max 1 ‖u.symm.toContinuousLinearMap‖
  have hL : 1 ≤ L := le_max_left _ _
  refine ⟨hFourier, b + Real.logb q L, add_pos_of_pos_of_nonneg hb
    (Real.logb_nonneg hq hL), ?_⟩
  intro C hC
  obtain ⟨R, hR, hrep⟩ := hQ Q hdet hsym had (u ⁻¹' C)
    (u.toHomeomorph.isCompact_preimage.mpr hC)
  let P := LinearMap.funLeft ℂ ℂ u.symm
  refine ⟨R.map P, Module.Finite.map R P, ?_⟩
  intro i
  obtain ⟨h, hh, hi, ⟨a, ha⟩, hc⟩ := hrep i
  have hs : ∀ x ∈ C, u.symm x ∈ u ⁻¹' C := by
    intro x hx
    exact Set.mem_preimage.mpr (by simpa only [u.apply_symm_apply] using hx)
  refine ⟨⟨P h.val, Submodule.mem_map.mpr ⟨h.val, h.property, rfl⟩⟩, ?_, ?_, ⟨a, ?_⟩, ?_⟩
  · change MeasureTheory.IntegrableOn (fun x => ‖h.val (u.symm x)‖^(1+ε)) C μ
    rw [hμ, hu.integrableOn_map_iff]
    simpa only [Function.comp_def, u.symm_apply_apply] using hh
  · intro t ht
    have ht' : tsupport (pull t).val ⊆ u ⁻¹' C := by
      have heq : ⇑(pull t).val = t.val ∘ u := funext (hp t)
      rw [heq]
      exact (tsupport_comp_subset_preimage t.val u.continuous).trans (Set.preimage_mono ht)
    change WE i (fe t) = ∫ x in C, t.val x * h.val (u.symm x) ∂μ
    rw [← hFourier, ← hw, hi (pull t) ht', hμ, hu.setIntegral_map]
    simp only [hp, u.symm_apply_apply]
  · intro x hx hdx
    change ‖D x‖^δ * ‖h.val (u.symm x)‖ ≤ a
    have hax := ha (u.symm x) (hs x hx)
    rw [u.apply_symm_apply] at hax
    exact hax hdx
  · intro x hx y hy hdx hdy hdist
    have hloc := hc (u.symm x) (hs x hx) (u.symm y) (hs y hy)
    rw [u.apply_symm_apply, u.apply_symm_apply] at hloc
    apply hloc hdx hdy
    calc
      dist (u.symm y) (u.symm x) ≤ ‖u.symm.toContinuousLinearMap‖ * dist y x :=
        u.symm.toContinuousLinearMap.lipschitzWith.dist_le_mul y x
      _ ≤ L * q ^ (-(b + Real.logb q L) * (1 + (m : ℝ) + (v x : ℝ))) :=
        mul_le_mul (le_max_right _ _) hdist dist_nonneg (zero_le_one.trans hL)
      _ ≤ _ := dist_scale hq hL _ _
        (le_trans (le_add_of_nonneg_right (Nat.cast_nonneg m))
          (le_add_of_nonneg_right (Nat.cast_nonneg (v x))))

end IsoDesc
