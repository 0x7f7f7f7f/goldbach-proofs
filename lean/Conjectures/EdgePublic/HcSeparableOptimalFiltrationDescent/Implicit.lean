import Mathlib

open Filter Topology

namespace OptDesc

private theorem analytic_pair {F : Type} [NontriviallyNormedField F] {n : ℕ}
    (f : Polynomial (MvPolynomial (Fin n) F)) (z : (Fin n → F) × F) :
    AnalyticAt F (fun p : (Fin n → F) × F =>
      Polynomial.eval₂ (MvPolynomial.eval p.1) p.2 f) z := by
  induction f using Polynomial.induction_on' with
  | add p q hp hq =>
    simp_rw [Polynomial.eval₂_add]
    exact hp.add hq
  | monomial k c =>
    simp_rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.eval₂_mul, Polynomial.eval₂_C,
      Polynomial.eval₂_pow, Polynomial.eval₂_X]
    exact (AnalyticOnNhd.eval_continuousLinearMap
      (ContinuousLinearMap.fst F (Fin n → F) F) c z (Set.mem_univ _)).mul
      (((ContinuousLinearMap.snd F (Fin n → F) F).analyticAt z).pow k)

theorem implicit : ∀ (F : Type) [NontriviallyNormedField F] [CompleteSpace F] (n : ℕ)
 (f g : Polynomial (MvPolynomial (Fin n) F)) (x : Fin n → F) (a : F),
 Polynomial.eval₂ (MvPolynomial.eval x) a f = 0 →
 Polynomial.eval₂ (MvPolynomial.eval x) a (Polynomial.derivative f) ≠ 0 →
 Polynomial.eval₂ (MvPolynomial.eval x) a g ≠ 0 →
 ∀ᶠ y in nhds x, ∃ b : F, Polynomial.eval₂ (MvPolynomial.eval y) b f = 0 ∧
   Polynomial.eval₂ (MvPolynomial.eval y) b g ≠ 0 := by
  intro F _ _ n f g x a hf hd hg
  let H := fun p : (Fin n → F) × F => Polynomial.eval₂ (MvPolynomial.eval p.1) p.2 f
  let D := fderiv F H (x, a)
  have hH : HasStrictFDerivAt H D (x, a) := (analytic_pair f (x, a)).hasStrictFDerivAt
  have hD : D (0, 1) ≠ 0 := by
    have hv : HasDerivAt (fun t => H (x, t)) (D (0, 1)) a :=
      hH.hasFDerivAt.comp_hasDerivAt a ((hasDerivAt_const a x).prodMk (hasDerivAt_id' a))
    have hu := (f.map (MvPolynomial.eval x)).hasDerivAt a
    simp only [Polynomial.derivative_map, Polynomial.eval_map] at hu
    rw [hv.unique hu]
    exact hd
  have hsurj : ((ContinuousLinearMap.fst F (Fin n → F) F).prod D).toLinearMap.range = ⊤ := by
    rw [LinearMap.range_eq_top]
    rintro ⟨y, t⟩
    let c := (t - D (y, 0)) / D (0, 1)
    refine ⟨(y, 0) + c • ((0, 1) : (Fin n → F) × F), ?_⟩
    change ((y, 0).1 + c • (0 : Fin n → F), D ((y, 0) + c • (0, 1))) = (y, t)
    rw [map_add D, map_smul D, smul_eq_mul, smul_zero, add_zero]
    dsimp only [c]
    rw [div_mul_cancel₀ _ hD, add_sub_cancel]
  have hmap := (hasStrictFDerivAt_fst.prodMk hH).map_nhds_eq_of_surj hsurj
  have hex : ∀ᶠ z : (Fin n → F) × F in 𝓝 (x, (0 : F)),
      ∃ b : F, H (z.1, b) = z.2 ∧ Polynomial.eval₂ (MvPolynomial.eval z.1) b g ≠ 0 := by
    have hzero : H (x, a) = 0 := hf
    rw [show (x, (0 : F)) = (x, H (x, a)) from congrArg (Prod.mk x) hzero.symm,
      ← hmap, eventually_map]
    filter_upwards [(analytic_pair g (x, a)).continuousAt.eventually_ne hg] with p hp
    exact ⟨p.2, rfl, hp⟩
  have ht : Tendsto (fun y => (y, (0 : F))) (𝓝 x) (𝓝 (x, (0 : F))) :=
    tendsto_id.prodMk_nhds tendsto_const_nhds
  exact ht.eventually hex

end OptDesc
