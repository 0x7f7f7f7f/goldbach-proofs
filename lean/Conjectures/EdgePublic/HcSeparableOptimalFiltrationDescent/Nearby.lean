import Conjectures.EdgePublic.HcSeparableOptimalFiltrationDescent.Implicit

open Filter Topology

namespace OptDesc

private theorem avoid_zero {F : Type} [NontriviallyNormedField F] {n : ℕ}
    (g : MvPolynomial (Fin n) F) (hg : g ≠ 0) (x : Fin n → F)
    {W : (Fin n → F) → Prop} (h : ∀ᶠ y in 𝓝 x, W y) :
    ∃ y, W y ∧ MvPolynomial.eval y g ≠ 0 := by
  obtain ⟨ε, hε, hw⟩ := Metric.eventually_nhds_iff.mp h
  by_contra! hn
  apply hg
  apply MvPolynomial.funext_set (fun i => Metric.ball (x i) ε)
    (fun i => infinite_of_mem_nhds (x i) (Metric.ball_mem_nhds _ hε))
  intro y hy
  rw [map_zero]
  exact hn y (hw ((dist_pi_lt_iff hε).mpr fun i => hy i (Set.mem_univ i)))

theorem nearby (F T : Type) [NontriviallyNormedField F] [CompleteSpace F] [CommRing T]
    [Algebra F T] (n : ℕ) [Algebra (MvPolynomial (Fin n) F) T]
    [IsScalarTower F (MvPolynomial (Fin n) F) T]
    [Algebra.IsStandardEtale (MvPolynomial (Fin n) F) T]
    (p : T →ₐ[F] F) (g : MvPolynomial (Fin n) F) (hg : g ≠ 0) :
    ∃ x : T →ₐ[F] F, x (algebraMap (MvPolynomial (Fin n) F) T g) ≠ 0 := by
  let B := MvPolynomial (Fin n) F
  let P : StandardEtalePresentation B T :=
    Algebra.IsStandardEtale.nonempty_standardEtalePresentation.some
  let φ := p.comp (IsScalarTower.toAlgHom F B T)
  let x : Fin n → F := φ ∘ MvPolynomial.X
  have hx : MvPolynomial.eval x = p.toRingHom.comp (algebraMap B T) := by
    apply RingHom.ext
    intro c
    change MvPolynomial.eval x c = φ c
    rw [← MvPolynomial.aeval_eq_eval]
    exact congrArg (fun ψ : B →ₐ[F] F => ψ c) (MvPolynomial.aeval_unique φ).symm
  have he (u : Polynomial B) :
      Polynomial.eval₂ (MvPolynomial.eval x) (p P.x) u = p (Polynomial.aeval P.x u) := by
    rw [hx, Polynomial.aeval_def]
    exact (Polynomial.hom_eval₂ u (algebraMap B T) p.toRingHom P.x).symm
  have hevent := implicit F n P.f P.g x (p P.x)
    (by rw [he, P.hasMap.1, map_zero])
    (by rw [he]; exact (P.hasMap.isUnit_derivative_f.map p).ne_zero)
    (by rw [he]; exact (P.hasMap.2.map p).ne_zero)
  obtain ⟨y, ⟨b, hb, hu⟩, hy⟩ := avoid_zero g hg x hevent
  let : Algebra B F := (MvPolynomial.aeval y).toAlgebra
  let : IsScalarTower F B F := IsScalarTower.of_algHom (MvPolynomial.aeval y)
  have hmap : P.P.HasMap b := by
    exact ⟨hb, isUnit_iff_ne_zero.mpr hu⟩
  let q : T →ₐ[B] F := (P.P.lift b hmap).comp P.equivRing.toAlgHom
  refine ⟨q.restrictScalars F, ?_⟩
  rw [AlgHom.restrictScalars_apply, q.commutes]
  exact hy

end OptDesc
