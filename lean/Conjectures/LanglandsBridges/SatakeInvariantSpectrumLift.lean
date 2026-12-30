import Mathlib

namespace DanSpec

theorem extend (R : Type) [CommRing R] [Algebra ℂ R] (A : Subalgebra ℂ R)
    [Algebra.IsIntegral A R] (χ : A →ₐ[ℂ] ℂ) :
    ∃ f : R →ₐ[ℂ] ℂ, ∀ p : A, χ p = f p.val := by
  have hk : (⊥ : Ideal R).under A ≤ RingHom.ker χ := by
    intro a ha
    have hv : a.val = 0 := Ideal.mem_bot.mp ((Ideal.mem_under A _).mp ha)
    have he : a = 0 := Subtype.ext hv
    simp [he]
  have hprime := RingHom.ker_isPrime χ
  obtain ⟨Q,_,hQ,hker⟩ := Ideal.exists_ideal_over_prime_of_isIntegral (RingHom.ker χ) ⊥ hk
  let j := Ideal.Quotient.mk Q
  have hj (p : A) : algebraMap ℂ (R ⧸ Q) (χ p) = j p.val := by
    have hmem : p - algebraMap ℂ A (χ p) ∈ Q.under A := by
      rw [hker, RingHom.mem_ker,map_sub, χ.commutes]
      simp
    have hm : p.val - algebraMap ℂ R (χ p) ∈ Q := (Ideal.mem_under A Q).mp hmem
    have h := (Ideal.Quotient.eq_zero_iff_mem.mpr hm)
    rw [map_sub,sub_eq_zero] at h
    exact h.symm
  have hi : Algebra.IsIntegral ℂ (R ⧸ Q) := by
    constructor
    intro x
    obtain ⟨r,rfl⟩ := Ideal.Quotient.mk_surjective x
    exact IsIntegral.map_of_comp_eq χ.toRingHom j (RingHom.ext hj)
      (Algebra.IsIntegral.isIntegral (R := A) r)
  let e := AlgEquiv.ofBijective (Algebra.ofId ℂ (R ⧸ Q))
    IsAlgClosed.algebraMap_bijective_of_isIntegral
  refine ⟨e.symm.toAlgHom.comp (Ideal.Quotient.mkₐ ℂ Q),fun p => ?_⟩
  change χ p = e.symm (j p.val)
  exact (e.symm_apply_eq.mpr (hj p).symm).symm

end DanSpec

theorem Conjectures.LanglandsBridges.SatakeInvariantSpectrumLift : (by
  classical
  exact
    ∀ (X W : Type) [CommGroup X] [Group W] [Fintype W]
      (σ : W →* MulAut X) (A : Subalgebra ℂ (MonoidAlgebra ℂ X)),
      (∀ p : MonoidAlgebra ℂ X, Iff (p ∈ A)
        (∀ w, MonoidAlgebra.mapDomainAlgHom ℂ ℂ (σ w).toMonoidHom p = p)) →
      let ev := fun t : X →* ℂˣ =>
        MonoidAlgebra.lift ℂ ℂ X ((Units.coeHom ℂ).comp t)
      ∀ χ : A →ₐ[ℂ] ℂ, ∃ t : X →* ℂˣ,
        (∀ p : A, χ p = ev t p.val) ∧
        ∀ u : X →* ℂˣ,
          Iff (∀ p : A, χ p = ev u p.val) (∃ w : W, ∀ m : X, u m = t (σ w m))) := by
  classical
  intro X W _ _ _ σ A hA ev χ
  let ρ : W →* (MonoidAlgebra ℂ X ≃ₐ[ℂ] MonoidAlgebra ℂ X) :=
    MonoidAlgebra.domCongrAut.comp σ
  let _ : MulSemiringAction W (MonoidAlgebra ℂ X) := MulSemiringAction.compHom _ ρ
  have ha (w : W) (a : A) : ρ w a.val = a.val := (hA a.val).mp a.property w
  have hi : Algebra.IsInvariant A (MonoidAlgebra ℂ X) W :=
    ⟨fun p h => ⟨⟨p,(hA p).mpr h⟩,rfl⟩⟩
  have hc : SMulCommClass W A (MonoidAlgebra ℂ X) := by
    constructor
    intro w a p
    change ρ w (a.val * p) = a.val * ρ w p
    rw [map_mul,ha]
  have hint := Algebra.IsInvariant.isIntegral A (MonoidAlgebra ℂ X) W
  obtain ⟨f,hf⟩ := DanSpec.extend _ A χ
  let t := (f.toMonoidHom.comp (MonoidAlgebra.of ℂ X)).toHomUnits
  have ht : ev t = f := by
    apply MonoidAlgebra.algHom_ext
    · intro x
      simp only [ev,MonoidAlgebra.lift_single,one_smul]
      rfl
    · exact Subsingleton.elim _ _
  refine ⟨t,fun p => by rw [ht,hf],fun u => ?_⟩
  constructor
  · intro hu
    have hk : (RingHom.ker (ev u)).under A = (RingHom.ker f).under A := by
      ext a
      rw [Ideal.mem_under,Ideal.mem_under,RingHom.mem_ker,RingHom.mem_ker]
      change ev u a.val = 0 ↔ f a.val = 0
      rw [← hu,← hf]
    have hpu := RingHom.ker_isPrime (ev u)
    have hpf := RingHom.ker_isPrime f
    obtain ⟨w,hw⟩ := Algebra.IsInvariant.exists_smul_of_under_eq A _ W _ _ hk
    refine ⟨w,fun m => ?_⟩
    let p := MonoidAlgebra.single m (1 : ℂ)
    have hm : p - algebraMap ℂ (MonoidAlgebra ℂ X) (ev u p) ∈ RingHom.ker (ev u) := by
      rw [RingHom.mem_ker,map_sub,AlgHom.commutes]
      simp
    have hn := Ideal.smul_mem_pointwise_smul w _ _ hm
    rw [← hw,RingHom.mem_ker] at hn
    change f (ρ w (p - algebraMap ℂ (MonoidAlgebra ℂ X) (ev u p))) = 0 at hn
    rw [map_sub,AlgEquiv.commutes,map_sub,AlgHom.commutes,sub_eq_zero] at hn
    change f (MonoidAlgebra.domCongr ℂ ℂ (σ w) (MonoidAlgebra.single m 1)) =
      ev u (MonoidAlgebra.single m 1) at hn
    rw [MonoidAlgebra.domCongr_single] at hn
    apply Units.ext
    simp only [ev,MonoidAlgebra.lift_single,one_smul] at hn
    exact hn.symm
  · rintro ⟨w,hw⟩ p
    have he : ev u = (ev t).comp (ρ w).toAlgHom := by
      apply MonoidAlgebra.algHom_ext
      · intro m
        change ev u _ = ev t (MonoidAlgebra.domCongr ℂ ℂ (σ w) (MonoidAlgebra.single m 1))
        rw [MonoidAlgebra.domCongr_single]
        simp [ev,hw]
      · exact Subsingleton.elim _ _
    rw [he,ht]
    change χ p = f (ρ w p.val)
    rw [ha,hf]
