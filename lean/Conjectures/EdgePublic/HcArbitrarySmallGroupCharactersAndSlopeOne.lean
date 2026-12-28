import Mathlib

theorem Conjectures.EdgePublic.HcArbitrarySmallGroupCharactersAndSlopeOne : (by
  classical
  exact ((∀ (G V:Type) [Group G] [AddCommGroup V] [Module ℂ V]
 (ρ:G →* (V ≃ₗ[ℂ] V)) (H K:Subgroup G) [Fintype K] (χ:K →* ℂˣ) (P:Module.End ℂ V),
 let eχ:Module.End ℂ V:=(Fintype.card K:ℂ)⁻¹ •
   ∑ h:K,(χ h:ℂ)⁻¹ • (ρ h.val).toLinearMap
 LinearMap.range P≤Submodule.span ℂ {v | ∃ (g:G) (u:V),
   (∀ h∈H,ρ h u=u) ∧ v=ρ g u} →
 (∃ v:V,eχ (P v)≠0) →
 ∃ g:G,∀ h:K,g⁻¹*h.val*g∈H → χ h=1) ∧
(∀ (G V:Type) [Group G] [AddCommGroup V] [Module ℂ V]
 (ρ:G →* (V ≃ₗ[ℂ] V)) (H K:Subgroup G) (χ:K →* ℂˣ)
 (P eχ:Module.End ℂ V),
 (∀ (h:K) v,eχ (ρ h.val v)=(χ h:ℂ) • eχ v) →
 LinearMap.range P≤Submodule.span ℂ {v | ∃ (g:G) (u:V),
   (∀ h∈H,ρ h u=u) ∧ v=ρ g u} →
 (∃ v:V,eχ (P v)≠0) →
 ∃ g:G,∀ h:K,g⁻¹*h.val*g∈H → χ h=1) ∧
(∀ (F:Type) [NontriviallyNormedField F] (ψ:F →+ Additive ℂˣ)
 (π:F) (q:ℝ) (C k b:ℕ) (lin R:F),
 1<q → π≠0 → ‖π‖=q⁻¹ →
 (∀ x:F,‖x‖≤1 → ψ x=0) →
 ‖R‖≤q^((C:ℝ)-2*b) → k+C≤2*b →
 ψ (π^(-(k:ℤ))*(lin+R))=ψ (π^(-(k:ℤ))*lin)) ∧
(∀ C:ℕ,∃ c:ℕ,∀ k:ℕ,k+C≤2*((k+1)/2+c)) ∧
(∀ (F:Type) [NontriviallyNormedField F] (ψ:F →+ Additive ℂˣ)
 (π:F) (q:ℝ) (w r:ℕ) (β:Fin w → Fin r → ℤ)
 (d:Fin r → ℤ) (ζ:Fin w → F) (k b m C:ℕ),
 1<q → π≠0 → ‖π‖=q⁻¹ →
 (∀ (a:F) (l:ℤ),(∀ x:F,‖x‖≤q^(-(l:ℝ)) → ψ (a*x)=0) ↔ ‖a‖≤q^(l:ℝ)) →
 (∀ i,∀ x:F,‖x‖≤q^(-((max (b:ℤ) ((m:ℤ)+∑ j,β i j*d j)+C:ℤ):ℝ)) →
   ψ (π^(-(k:ℤ))*ζ i*x)=0) →
 ∀ i,‖ζ i‖≤q^((max (b:ℤ) ((m:ℤ)+∑ j,β i j*d j):ℤ)-k+C:ℝ)) ∧
∀ (F:Type) [NontriviallyNormedField F] (w r:ℕ)
 (β:Fin w → Fin r → ℤ) (K:Set (Fin w → F)) (q:ℝ) (C c:ℕ),
 1<q → IsCompact K →
 (∀ ζ∈K,¬∃ d:Fin r → ℤ,∀ i,ζ i≠0 → 0<∑ j,β i j*d j) →
 ∃ A:ℕ,∀ (k m:ℕ) (d:Fin r → ℤ) (ζ:Fin w → F),ζ∈K → m+A<k →
 ∃ i, q^((max (((k+1)/2+c:ℕ):ℤ) ((m:ℤ)+∑ j,β i j*d j):ℤ)-k+C:ℝ)<‖ζ i‖)) := by
  classical
  have core : ∀ (G V:Type) [Group G] [AddCommGroup V] [Module ℂ V]
     (ρ:G →* (V ≃ₗ[ℂ] V)) (H K:Subgroup G) (χ:K →* ℂˣ)
     (P eχ:Module.End ℂ V),
     (∀ (h:K) v,eχ (ρ h.val v)=(χ h:ℂ) • eχ v) →
     LinearMap.range P≤Submodule.span ℂ {v | ∃ (g:G) (u:V),
       (∀ h∈H,ρ h u=u) ∧ v=ρ g u} →
     (∃ v:V,eχ (P v)≠0) →
     ∃ g:G,∀ h:K,g⁻¹*h.val*g∈H → χ h=1 := by
    intro G V _ _ _ ρ H K χ P eχ he hP hv
    obtain ⟨v,hv⟩ := hv
    by_contra! hn
    apply hv
    change P v ∈ LinearMap.ker eχ
    refine (Submodule.span_le.mpr ?_ : Submodule.span ℂ {x : V | ∃ (g:G) (u:V), (∀ h∈H,ρ h u=u) ∧ x=ρ g u} ≤ LinearMap.ker eχ) (hP ⟨v,rfl⟩)
    rintro _ ⟨g,u,hu,rfl⟩
    obtain ⟨h,hh,hne⟩ := hn g
    have hg : ρ h.val (ρ g u) = ρ g u := by
      calc
        _ = ρ (h.val*g) u := by rw [map_mul]; rfl
        _ = ρ (g*(g⁻¹*h.val*g)) u := by rw [show g*(g⁻¹*h.val*g)=h.val*g by group]
        _ = ρ g u := by rw [map_mul]; exact congrArg (ρ g) (hu _ hh)
    have ht := he h (ρ g u)
    rw [hg] at ht
    have hz : ((χ h : ℂ)-1) • eχ (ρ g u) = 0 := by rw [sub_smul, one_smul, ← ht, sub_self]
    exact (smul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr fun e => hne (Units.ext e))
  refine ⟨?_, core, ?_, ?_, ?_, ?_⟩
  · intro G V _ _ _ ρ H K _ χ P eχ
    apply core G V ρ H K χ P eχ
    intro h v
    simp only [eχ, LinearMap.smul_apply, LinearMap.sum_apply, LinearEquiv.coe_coe]
    rw [smul_comm (χ h:ℂ)]
    apply congrArg (fun y : V => (Fintype.card K:ℂ)⁻¹ • y)
    rw [Finset.smul_sum]
    refine Fintype.sum_equiv (Equiv.mulRight h)
      (fun j : K => (χ j:ℂ)⁻¹ • ρ j.val (ρ h.val v))
      (fun j : K => (χ h:ℂ) • ((χ j:ℂ)⁻¹ • ρ j.val v)) ?_
    intro j
    change (χ j:ℂ)⁻¹ • ρ j.val (ρ h.val v) = (χ h:ℂ) • ((χ (j*h):ℂ)⁻¹ • ρ (j.val*h.val) v)
    rw [map_mul χ, map_mul ρ, Units.val_mul, smul_smul,
      show (χ h:ℂ) * ((χ j:ℂ) * (χ h:ℂ))⁻¹ = (χ j:ℂ)⁻¹ by
        rw [mul_inv_rev, ← mul_assoc, mul_inv_cancel₀ (χ h).ne_zero, one_mul]]
    rfl
  · intro F _ ψ π q C k b lin R hq _ hp hψ hR hk
    have hq0 := zero_lt_one.trans hq
    rw [mul_add, map_add, hψ (π^(-(k:ℤ))*R) ?_, add_zero]
    rw [norm_mul, zpow_neg, zpow_natCast, norm_inv, norm_pow, hp, inv_pow, inv_inv,
      ← Real.rpow_natCast]
    refine (mul_le_mul_of_nonneg_left hR (Real.rpow_nonneg hq0.le _)).trans ?_
    rw [← Real.rpow_add hq0]
    have hx : (k:ℝ)+C ≤ 2*b := by exact_mod_cast hk
    exact Real.rpow_le_one_of_one_le_of_nonpos hq.le (by linarith)
  · exact fun C => ⟨C,fun k => by omega⟩
  · intro F _ ψ π q w r β d ζ k b m C hq _ hp ha hζ i
    let u := max (b:ℤ) ((m:ℤ)+∑ j,β i j*d j)
    have ht := (ha (π^(-(k:ℤ))*ζ i) (u+C)).mp (hζ i)
    rw [norm_mul, zpow_neg, zpow_natCast, norm_inv, norm_pow, hp, inv_pow, inv_inv,
      ← Real.rpow_natCast, Int.cast_add, Int.cast_natCast] at ht
    have hq0 := zero_lt_one.trans hq
    apply (mul_le_mul_iff_right₀ (Real.rpow_pos_of_pos hq0 (k:ℝ))).mp
    rw [← Real.rpow_add hq0, show (k:ℝ)+((u:ℝ)-k+C) = (u:ℝ)+C by ring]
    exact ht
  · intro F _ w r β K q C c hq hK havoid
    have hq0 : 0 < q := by linarith
    have hlim := tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.mpr hq0.le)
      (inv_lt_one_of_one_lt₀ hq)
    let U := fun n : ℕ => interior {ζ : Fin w → F | ∀ d : Fin r → ℤ, ∃ i,
      (∑ j, β i j * d j) ≤ 0 ∧ q⁻¹ ^ n < ‖ζ i‖}
    have hmono : Monotone U := by
      intro a b hab
      apply interior_mono
      intro ζ hζ d
      obtain ⟨i, hi, hlt⟩ := hζ d
      exact ⟨i, hi, lt_of_le_of_lt
        (pow_le_pow_of_le_one (inv_nonneg.mpr hq0.le) (inv_lt_one_of_one_lt₀ hq).le hab) hlt⟩
    have hcov : K ⊆ ⋃ n, U n := by
      intro ζ hζ
      have hsmall : ∀ᶠ n : ℕ in Filter.atTop, ∀ i, ζ i ≠ 0 → q⁻¹ ^ n < ‖ζ i‖ := by
        apply Filter.eventually_all.mpr
        intro i
        by_cases hi : ζ i = 0
        · simp [hi]
        · exact (hlim.eventually (gt_mem_nhds (norm_pos_iff.mpr hi))).mono
            (fun n hn _ => hn)
      obtain ⟨n, hn⟩ := hsmall.exists
      refine Set.mem_iUnion.mpr ⟨n, mem_interior_iff_mem_nhds.mpr ?_⟩
      have hnear : ∀ᶠ η : Fin w → F in nhds ζ, ∀ i, ζ i ≠ 0 → q⁻¹ ^ n < ‖η i‖ := by
        apply Filter.eventually_all.mpr
        intro i
        by_cases hi : ζ i = 0
        · simp [hi]
        · have hcont : Continuous (fun η : Fin w → F => ‖η i‖) := (continuous_apply i).norm
          exact ((hcont.continuousAt (x := ζ)).eventually
            (lt_mem_nhds (hn i hi))).mono (fun η h _ => h)
      apply Filter.mem_of_superset hnear
      intro η hη d
      have bad := not_forall.mp (not_exists.mp (havoid ζ hζ) d)
      obtain ⟨i, hi⟩ := bad
      obtain ⟨hne, hle⟩ := not_imp.mp hi
      exact ⟨i, le_of_not_gt hle, hη i hne⟩
    obtain ⟨n, hn⟩ := hK.elim_directed_cover U (fun _ => isOpen_interior) hcov hmono.directed_le
    refine ⟨2 * (n+C+c+1), ?_⟩
    intro k m d ζ hζ hk
    obtain ⟨i, hi, hlt⟩ := interior_subset (hn hζ) d
    refine ⟨i, lt_of_le_of_lt ?_ hlt⟩
    rw [inv_pow, ← Real.rpow_natCast, ← Real.rpow_neg hq0.le]
    apply Real.rpow_le_rpow_of_exponent_le hq.le
    have hbound : max (((k+1)/2+c:ℕ):ℤ) ((m:ℤ)+∑ j, β i j*d j) - (k:ℤ) + C ≤ -(n:ℤ) := by
      omega
    exact_mod_cast hbound
