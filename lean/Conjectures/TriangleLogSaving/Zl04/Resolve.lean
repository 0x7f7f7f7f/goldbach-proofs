import Mathlib

/- Uses Mathlib's Riesz extension theorem (Yury Kudryashov and Frédéric Dupuis)
and the real Riesz–Markov–Kakutani representation theorem (Yoh Tanimoto and Oliver Butterley). -/

namespace PhiCone
open MeasureTheory Filter
open scoped Real Topology CompactlySupported

private theorem resolve_ext (W : Submodule ℝ (ℝ → ℝ)) (L : W →ₗ[ℝ] ℝ)
    (hc : ∀ f : W, Continuous (f : ℝ → ℝ))
    (hl : ∀ f : W, (∀ x : ℝ, 0 ≤ f.val x) → 0 ≤ L f)
    (hp : ∃ f : W, ∀ x : ℝ, 0 < f.val x) :
    ∃ μ : Measure ℝ, IsLocallyFiniteMeasure μ ∧
      ∀ (u : C_c(ℝ, ℝ)) (f : W), (∀ x, u x ≤ f.val x) → (∫ x, u x ∂μ) ≤ L f := by
  obtain ⟨p, hp⟩ := hp
  let S : PointedCone ℝ (W × C_c(ℝ, ℝ)) :=
    { carrier := {z | ∀ x, z.2 x ≤ z.1.val x}
      zero_mem' := fun _ => le_rfl
      smul_mem' := fun ⟨_, ht⟩ _ h x => mul_le_mul_of_nonneg_left (h x) ht, add_mem' := fun h k x => add_le_add (h x) (k x) }
  let B := LinearMap.ker (LinearMap.snd ℝ W C_c(ℝ, ℝ))
  let F := (L.comp (LinearMap.fst ℝ W C_c(ℝ, ℝ))).toPMap B
  have hF : ∀ z : F.domain, z.val ∈ S → 0 ≤ F z := by
    rintro ⟨⟨w, u⟩, hu⟩ h
    change u = 0 at hu
    subst u
    exact hl w h
  have hs : ∀ y, ∃ z : F.domain, z.val + y ∈ S := by
    rintro ⟨w, u⟩
    have hu : Continuous (fun x => u x / p.val x) :=
      (map_continuous u).div (hc p) fun x => (hp x).ne'
    obtain ⟨C, hC⟩ := IsCompact.exists_bound_of_continuousOn u.hasCompactSupport hu.continuousOn
    refine ⟨⟨(max C 0 • p - w, 0), rfl⟩, ?_⟩
    intro x
    change 0 + u x ≤ (max C 0 * p.val x - w.val x) + w.val x
    rw [zero_add, sub_add_cancel]
    by_cases hx : x ∈ tsupport u
    · apply (div_le_iff₀ (hp x)).mp
      exact (le_abs_self _).trans ((hC x hx).trans (le_max_left _ _))
    · rw [image_eq_zero_of_notMem_tsupport hx]
      exact mul_nonneg (le_max_right _ _) (hp x).le
  obtain ⟨g, hge, hgp⟩ := riesz_extension S F hF hs
  have he (f : W) : g (f, 0) = L f := hge ⟨(f, 0), rfl⟩
  let Λ : C_c(ℝ, ℝ) →ₚ[ℝ] ℝ :=
    PositiveLinearMap.mk₀ (-(g.comp (LinearMap.inr ℝ W C_c(ℝ, ℝ)))) (by
      intro u hu
      change 0 ≤ -g (0, u)
      rw [← map_neg]
      exact hgp _ fun x => neg_nonpos.mpr (hu x))
  refine ⟨RealRMK.rieszMeasure Λ, inferInstance, ?_⟩
  intro u f huf
  rw [RealRMK.integral_rieszMeasure]
  change -g (0, u) ≤ L f
  have h := hgp (f, u) huf
  rw [show (f, u) = (f, (0 : C_c(ℝ, ℝ))) + (0, u) by simp, map_add, he] at h
  linarith

private theorem resolve_cut (K : Set ℝ) (hK : IsCompact K) (f : ℝ → ℝ) (hf : Continuous f) :
    ∃ u : C_c(ℝ, ℝ), Set.EqOn u f K ∧
      ∀ x, ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ u x = t * f x := by
  obtain ⟨v, hv, _, hs, hb⟩ :=
    exists_continuous_one_zero_of_isCompact hK isClosed_empty (Set.disjoint_empty K)
  refine ⟨⟨⟨fun x => v x * f x, (map_continuous v).mul hf⟩, hs.mul_right (f' := f)⟩, ?_,
    fun x => ⟨v x, (hb x).1, (hb x).2, rfl⟩⟩
  intro x hx
  change v x * f x = f x
  rw [show v x = 1 from hv hx, one_mul]

theorem resolve (W : Submodule ℝ (ℝ → ℝ)) (L : W →ₗ[ℝ] ℝ)
    (hc : ∀ f : W, Continuous (f : ℝ → ℝ))
    (hl : ∀ f : W, (∀ x : ℝ, 0 ≤ f.val x) → 0 ≤ L f)
    (hp : ∃ f : W, ∀ x : ℝ, 0 < f.val x)
    (hd : ∀ f : W, ∃ g : W, (∀ x : ℝ, |f.val x| ≤ g.val x) ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ x : ℝ in cocompact ℝ, |f.val x| ≤ ε * g.val x) :
    ∃ μ : Measure ℝ, IsLocallyFiniteMeasure μ ∧
      ∀ f : W, Integrable f.val μ ∧ (∫ x, f.val x ∂μ) = L f := by
  obtain ⟨μ, hμ, hub⟩ := resolve_ext W L hc hl hp
  have hi (f : W) : Integrable f.val μ := by
    obtain ⟨g, hg, _⟩ := hd f
    refine (aecover_closedBall (x := (0 : ℝ)) (μ := μ) (tendsto_id (α := ℝ) (x := atTop))).integrable_of_integral_norm_bounded
      (L g) (fun i => (hc f).continuousOn.integrableOn_compact (isCompact_closedBall _ _)) ?_
    filter_upwards with i
    obtain ⟨u, hu, hb⟩ := resolve_cut _ (isCompact_closedBall (0 : ℝ) i) _ (hc f).norm
    have hnn (x : ℝ) : 0 ≤ u x := by
      obtain ⟨t, ht, _, hx⟩ := hb x
      rw [hx]
      exact mul_nonneg ht (norm_nonneg _)
    refine (setIntegral_congr_fun (μ := μ) measurableSet_closedBall hu.symm).le.trans ?_
    refine (setIntegral_le_integral
      ((map_continuous u).integrable_of_hasCompactSupport u.hasCompactSupport)
      (ae_of_all _ hnn)).trans (hub u g ?_)
    intro x
    obtain ⟨t, _, ht, hx⟩ := hb x
    rw [hx]
    exact (mul_le_of_le_one_left (norm_nonneg _) ht).trans (hg x)
  refine ⟨μ, hμ, fun f => ⟨hi f, ?_⟩⟩
  obtain ⟨g, hg, he⟩ := hd f
  have hgn (x : ℝ) : 0 ≤ g.val x := (abs_nonneg _).trans (hg x)
  have lower (w : W)
      (hw : ∀ ε : ℝ, 0 < ε → ∀ᶠ x : ℝ in cocompact ℝ, |w.val x| ≤ ε * g.val x) :
      (∫ x, w.val x ∂μ) ≤ L w := by
    have hbound (ε : ℝ) (hε : 0 < ε) :
        (∫ x, w.val x ∂μ) ≤ L w + ε * (L g + ∫ x, g.val x ∂μ) := by
      obtain ⟨K, hK, hk⟩ := mem_cocompact.mp (hw ε hε)
      obtain ⟨u, hu, hb⟩ := resolve_cut K hK _ (hc w)
      have hdiff (x : ℝ) : |w.val x - u x| ≤ ε * g.val x := by
        by_cases hx : x ∈ K
        · rw [hu hx, sub_self, abs_zero]
          exact mul_nonneg hε.le (hgn x)
        obtain ⟨t, ht, ht', hu'⟩ := hb x
        rw [hu', ← one_sub_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr ht')]
        exact (mul_le_of_le_one_left (abs_nonneg _) (sub_le_self _ ht)).trans (hk hx)
      have h1 := hub u (w + ε • g) (by
        intro x
        change u x ≤ w.val x + ε * g.val x
        linarith [(abs_le.mp (hdiff x)).1])
      rw [map_add, map_smul, smul_eq_mul] at h1
      have h2 := norm_integral_le_of_norm_le (f := fun x => w.val x - u x)
        ((hi g).const_mul ε) (ae_of_all _ hdiff)
      rw [integral_sub (hi w) ((map_continuous u).integrable_of_hasCompactSupport
        u.hasCompactSupport), integral_const_mul, Real.norm_eq_abs] at h2
      linarith [(abs_le.mp h2).2]
    have hlim : Tendsto (fun ε : ℝ => L w + ε * (L g + ∫ x, g.val x ∂μ))
        (𝓝[>] 0) (𝓝 (L w)) := by
      simpa using (tendsto_const_nhds (x := L w) |>.add
        (((tendsto_id.mono_left nhdsWithin_le_nhds) : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0)).mul_const (L g + ∫ x, g.val x ∂μ)) :
        Tendsto _ (𝓝[>] (0 : ℝ)) _)
    exact ge_of_tendsto hlim (eventually_mem_nhdsWithin.mono fun ε hε => hbound ε hε)
  refine (lower f he).antisymm ?_
  have hn := lower (-f) (by simpa using he)
  simpa [integral_neg] using hn

end PhiCone
