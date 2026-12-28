import Mathlib

theorem Conjectures.CenterManuscripts.RankEntireFromHalfPlaneMeromorphicDerivBoundsNonneg : ((∀ (E : WeierstrassCurve ℚ) [E.IsElliptic], ∃ L : ℂ → ℂ, MeromorphicOn L {s : ℂ | 1 / 2 < s.re} ∧ (∀ s : ℂ, 3 / 2 < s.re → L s = E.LSeries s) ∧ ContinuousAt L 1 ∧ ∀ k : ℕ, k < Module.finrank ℤ E.toAffine.Point → iteratedDeriv k L 1 = 0) → (∀ (E : WeierstrassCurve ℚ) [E.IsElliptic], ∃ L : ℂ → ℂ, Meromorphic L ∧ (∀ s : ℂ, 3 / 2 < s.re → L s = E.LSeries s) ∧ (∀ s : ℂ, 3 / 2 < s.re → ContinuousAt L s) ∧ ContinuousAt L 1 ∧ (∀ z : ℂ, 0 ≤ meromorphicOrderAt L z) ∧ iteratedDeriv (Module.finrank ℤ E.toAffine.Point) L 1 ≠ 0) → ((∀ (E : WeierstrassCurve ℚ) [E.IsElliptic], ∃ L : ℂ → ℂ, Differentiable ℂ L ∧ (∀ s : ℂ, 3 / 2 < s.re → L s = E.LSeries s) ∧ analyticOrderAt L 1 = (Module.finrank ℤ E.toAffine.Point : ℕ∞)))) := by
  intro f g E _
  obtain ⟨L,a,b,l,c⟩ := f E
  obtain ⟨M,p,q,j,o,v,r⟩ := g E
  have e (s : ℂ) (u : 3 / 2 < s.re) := (b s u).trans (q s u).symm
  have k (x : ℂ) (hx : 1/2 < x.re) : L =ᶠ[nhdsWithin x {x}ᶜ] M := by
    have f : MeromorphicOn (L - M) {s : ℂ | 1 / 2 < s.re} := fun y hy => (a y hy).sub (p y)
    have t : meromorphicOrderAt (L - M) (2 : ℂ) = ⊤ := by
      apply meromorphicOrderAt_eq_top_iff.mpr
      filter_upwards [Filter.Eventually.filter_mono nhdsWithin_le_nhds (Complex.continuous_re.continuousAt.eventually (lt_mem_nhds (show (3:ℝ)/2 < (2:ℂ).re by norm_num)))] with y hy
      exact sub_eq_zero.mpr (e y hy)
    have z := f.meromorphicOrderAt_eq_top_of_isPreconnected (convex_halfSpace_gt Complex.reLm.isLinear (1/2)).isPreconnected (by change (1:ℝ)/2 < (2:ℂ).re; norm_num) hx t
    exact (meromorphicOrderAt_eq_top_iff.mp z).mono (fun _ h => sub_eq_zero.mp h)
  have m : MeromorphicOn M Set.univ := fun y _ => p y
  let H := toMeromorphicNFOn M Set.univ
  have h (x : ℂ) : AnalyticAt ℂ H x := by
    apply (show MeromorphicNFAt H x from meromorphicNFOn_toMeromorphicNFOn M Set.univ (Set.mem_univ x)).meromorphicOrderAt_nonneg_iff_analyticAt.mp
    rw [show meromorphicOrderAt H x = _ from meromorphicOrderAt_toMeromorphicNFOn m (Set.mem_univ x)]
    exact v x
  refine ⟨H,fun x => (h x).differentiableAt,?_,?_⟩
  · intro s hs
    exact (tendsto_nhds_unique ((h s).continuousAt.continuousWithinAt (s:={s}ᶜ)) ((j s hs).continuousWithinAt.congr' (m.toMeromorphicNFOn_eq_self_on_nhdsNE (Set.mem_univ s)).symm)).trans (q s hs)
  · have aux (G : ℂ → ℂ) (d : ContinuousAt G 1) (e : H =ᶠ[nhdsWithin 1 {1}ᶜ] G) : H =ᶠ[nhds 1] G := by
      have w : H 1 = G 1 := tendsto_nhds_unique ((h 1).continuousAt.continuousWithinAt (s:={1}ᶜ)) (d.continuousWithinAt.congr' e.symm)
      filter_upwards [eventually_nhdsWithin_iff.mp e] with x hx
      by_cases t : x = 1
      · exact t ▸ w
      exact hx t
    have u : H =ᶠ[nhdsWithin 1 {1}ᶜ] M := m.toMeromorphicNFOn_eq_self_on_nhdsNE (Set.mem_univ _)
    apply (analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero (h 1)).mpr
    constructor
    · intro i hi
      exact ((aux L l (u.trans (k 1 (by norm_num)).symm)).iteratedDeriv i).eq_of_nhds.trans (c i hi)
    · rw [((aux M o u).iteratedDeriv _).eq_of_nhds]
      exact r
