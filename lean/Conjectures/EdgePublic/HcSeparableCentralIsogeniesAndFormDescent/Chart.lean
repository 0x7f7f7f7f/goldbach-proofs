import Mathlib

open scoped TensorProduct
namespace IsoDesc

theorem chart (F R S : Type) [Field F] [CommRing R] [CommRing S] [Algebra F R] [Algebra F S]
    [Algebra R S] [IsScalarTower F R S] [Algebra.Etale R S] [Module.FaithfullyFlat R S]
    [Algebra.Smooth F S] (p : Ideal R) [hp : p.IsPrime] :
    ∃ (T : Type) (_ : CommRing T) (_ : Algebra F T) (_ : Algebra R T) (_ : IsScalarTower F R T),
      Algebra.IsStandardEtale R T ∧ Algebra.Smooth F T ∧
      ∃ q : Ideal T, q.IsPrime ∧ q.under R = p := by
  obtain ⟨x,hx⟩ := PrimeSpectrum.comap_surjective_of_faithfullyFlat
    (A := R) (B := S) ⟨p,hp⟩
  have hp' : x.asIdeal.under R = p := congrArg PrimeSpectrum.asIdeal hx
  obtain ⟨f,hfx,ht⟩ := Algebra.IsEtaleAt.exists_isStandardEtale (R := R) x.asIdeal
  have hd := (Ideal.disjoint_powers_iff_notMem f x.isPrime.isRadical).mpr hfx
  refine ⟨Localization.Away f, inferInstance, inferInstance, inferInstance, inferInstance, ht,
    Algebra.Smooth.comp F S _, Ideal.map (algebraMap S (Localization.Away f)) x.asIdeal,
    IsLocalization.isPrime_of_isPrime_disjoint _ _ _ x.isPrime hd, ?_⟩
  rw [← Ideal.under_under (B := S),
    IsLocalization.under_map_of_isPrime_disjoint _ _ x.isPrime hd, hp']

theorem vanish (R M : Type) [CommRing R] [AddCommGroup M] [Module R M]
    (h : ∀ p : Ideal R, p.IsPrime →
      ∃ (T : Type) (_ : CommRing T) (_ : Algebra R T) (_ : Module.Flat R T)
        (q : Ideal T), q.IsPrime ∧ q.under R = p ∧ Subsingleton (T ⊗[R] M)) :
    Subsingleton M := by
  suffices ∀ x : M, x = 0 from ⟨fun x y => (this x).trans (this y).symm⟩
  intro x
  let g := LinearMap.toSpanSingleton R M x
  by_contra hne
  have hn : (g.ker : Ideal R) ≠ ⊤ := by
    intro he
    have hm : (1 : R) ∈ g.ker := by rw [show g.ker = ⊤ from he]; trivial
    exact hne (by simpa [g, LinearMap.mem_ker] using hm)
  obtain ⟨p,hp,hle⟩ := Ideal.exists_le_maximal _ hn
  obtain ⟨T, _, _, _, q, hq, hqp, _⟩ := h p hp.isPrime
  have he := Module.Flat.lTensor_exact T (LinearMap.exact_subtype_ker_map g)
  obtain ⟨y, hy⟩ := (he ((1 : T) ⊗ₜ[R] (1 : R))).mp (Subsingleton.elim _ _)
  have hmem : TensorProduct.rid R T (g.ker.subtype.lTensor T y) ∈ q := by
    clear hy
    induction y using TensorProduct.inductionOn with
    | tmul a b =>
      rw [LinearMap.lTensor_tmul, TensorProduct.rid_tmul, Algebra.smul_def]
      exact Ideal.mul_mem_right _ _ (show b.val ∈ q.under R from hqp.symm ▸ hle b.property)
    | add a b ha hb => rw [map_add, map_add]; exact q.add_mem ha hb
  rw [hy, TensorProduct.rid_tmul, one_smul] at hmem
  exact hq.ne_top ((Ideal.eq_top_iff_one _).mpr hmem)

end IsoDesc
