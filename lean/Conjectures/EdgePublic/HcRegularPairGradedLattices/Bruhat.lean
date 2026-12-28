import Mathlib

noncomputable section
open Finset
open scoped Classical TensorProduct
namespace RegPair

private theorem etale_reduced (P S : Type) [CommRing P] [IsDomain P] [CommRing S]
    [Algebra P S] [Algebra.Etale P S] : IsReduced S := by
  have := Algebra.Smooth.flat P S
  have := Algebra.FormallyUnramified.isReduced_of_field (FractionRing P)
    (FractionRing P ⊗[P] S)
  exact isReduced_of_injective (Algebra.TensorProduct.includeRight
    (R := P) (A := FractionRing P) (B := S))
    (Algebra.TensorProduct.includeRight_injective (IsFractionRing.injective P (FractionRing P)))

private theorem smooth_reduced (F S : Type) [Field F] [CommRing S] [Algebra F S]
    [Algebra.Smooth F S] : IsReduced S := by
  constructor
  intro x hx
  apply eq_zero_of_localization
  intro p hp
  obtain ⟨f, hf, n, alg, tower, h⟩ :=
    Algebra.IsSmoothAt.exists_isStandardEtale_mvPolynomial (R := F) (p := p)
  have := etale_reduced (MvPolynomial (Fin n) F) (Localization.Away f)
  have hu : IsUnit (algebraMap S (Localization.AtPrime p) f) :=
    IsLocalization.map_units (M := p.primeCompl) _ ⟨f, hf⟩
  rw [← IsLocalization.Away.lift_eq (S := Localization.Away f) f hu,
    IsReduced.eq_zero _ (hx.map (algebraMap S (Localization.Away f))), map_zero]

private theorem points_mem (F R : Type) [Field F] [IsAlgClosed F] [CommRing R]
    [Algebra F R] [Algebra.FiniteType F R] (L : Ideal R) [Algebra.Smooth F (R ⧸ L)]
    (x : R) (hx : ∀ u : R →ₐ[F] F, (∀ y ∈ L, u y = 0) → u x = 0) : x ∈ L := by
  have : IsJacobsonRing R := isJacobsonRing_of_finiteType (A := F)
  have hr := (Ideal.isRadical_iff_quotient_reduced L).mpr (smooth_reduced F (R ⧸ L))
  rw [← hr.radical, L.radical_eq_jacobson]
  apply Ideal.mem_sInf.mpr
  intro p hp
  obtain ⟨hle, hmax⟩ := hp
  let := Ideal.Quotient.field p
  have := finite_of_finite_type_of_isJacobsonRing F (R ⧸ p)
  let φ : (R ⧸ p) →ₐ[F] F := IsAlgClosed.lift
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  apply φ.injective
  rw [map_zero]
  apply hx (φ.comp (Ideal.Quotient.mkₐ F p))
  intro y hy
  change φ (Ideal.Quotient.mk p y) = 0
  rw [Ideal.Quotient.eq_zero_iff_mem.mpr (hle hy), map_zero]

theorem bruhat : ∀ (F G W E R:Type) [Field F] [IsAlgClosed F] [Group G] [Group W]
  [AddCommGroup E] [Module F E] [CommRing R] [Algebra F R] [Algebra.FiniteType F R]
  (A:G →* (E ≃ₗ[F] E)) (br:E →ₗ[F] E →ₗ[F] E) (e:E)
  (B:Subgroup G) (q b:Submodule F E) (dot:W → G)
  (r:ℕ) (w:W →* ((Fin r → ℤ) ≃ₗ[ℤ] (Fin r → ℤ)))
  (pos:Fin r → E →ₗ[F] F) (pt:G → R →ₐ[F] F) (J:Ideal R)
  (f:(E →ₗ[F] F) → R) (D:E → R →ₗ[F] F),
  let L:=Ideal.span (Set.range f)
  (∀ g,∃ h∈B,∃ k∈B,∃ t,g=h*dot t*k) → dot 1=1 → e∈q →
  (∀ h∈B,∀ y∈q,A h y∈q) → (∀ h∈B,∀ i,pos i (A h e)≠0) →
  (∀ t,(∀ i j,0≤w t (Pi.single i 1) j) → t=1) →
  (∀ t i j,w t (Pi.single i 1) j<0 →
    ∃ m:E →ₗ[F] F,(∀ y∈q,m y=0) ∧
    ∃ c:F,c≠0 ∧ ∀ y,m (A (dot t) y)=c*pos i y) →
  Function.Surjective pt → Algebra.Smooth F (R ⧸ L) →
  (∀ h∈B,∀ x∈J,pt h x=0) →
  (∀ g v,pt g (f v)=v (A g e-e)) →
  (∀ z x y,D z (x*y)=pt 1 x*D z y+pt 1 y*D z x) →
  (∀ z v,D z (f v)=v (br z e)) →
  (∀ z,(∀ x∈J,D z x=0) → z∈b) →
  (∀ g,A g e∈q → g∈B) ∧ (∀ g,A g e=e → g∈B) ∧
  J≤L ∧ LinearMap.ker (br.flip e)≤b := by
  intro F G W E R _ _ _ _ _ _ _ _ _ A br e B q b dot r w pos pt J f D L
    dec hd he stable regular detect neg surj hs hJ hf deriv df test
  have first : ∀ g, A g e ∈ q → g ∈ B := by
    intro g hg
    obtain ⟨h, hh, k, hk, t, rfl⟩ := dec g
    have hq := stable h⁻¹ (B.inv_mem hh) _ hg
    rw [← mul_apply_eq_comp, ← map_mul, ← mul_assoc, inv_mul_cancel_left,
      map_mul, mul_apply_eq_comp] at hq
    have ht : t = 1 := by
      apply detect
      intro i j
      by_contra! hlt
      obtain ⟨m, hm, c, hc, hc'⟩ := neg t i j hlt
      have hz := hm _ hq
      rw [hc'] at hz
      exact mul_ne_zero hc (regular k hk i) hz
    rw [ht, hd, mul_one]
    exact B.mul_mem hh hk
  have fix : ∀ g, A g e = e → g ∈ B := fun g hg => first g (hg.symm ▸ he)
  have inc : J ≤ L := by
    intro x hx
    apply points_mem F R L x
    intro u hu
    obtain ⟨g, rfl⟩ := surj u
    apply hJ g _ x hx
    apply fix
    apply sub_eq_zero.mp
    apply (Module.forall_dual_apply_eq_zero_iff F _).mp
    intro v
    rw [← hf]
    exact hu _ (Ideal.subset_span (Set.mem_range_self v))
  refine ⟨first, fix, inc, ?_⟩
  intro z hz
  change br z e = 0 at hz
  apply test
  intro x hx
  have hx' : x ∈ Submodule.span R (Set.range f) := inc hx
  suffices pt 1 x = 0 ∧ D z x = 0 from this.2
  clear hx
  induction hx' using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨v, rfl⟩ := hy
    simp [hf, df, hz]
  | zero => simp
  | add a b _ _ ha hb => simp [ha.1, ha.2, hb.1, hb.2]
  | smul a y _ hy => simp [smul_eq_mul, deriv, hy.1, hy.2]

end RegPair
