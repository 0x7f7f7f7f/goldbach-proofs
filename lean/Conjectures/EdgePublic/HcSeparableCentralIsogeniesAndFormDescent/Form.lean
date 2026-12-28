import Mathlib

namespace IsoDesc

private theorem form_map {R S : Type} [CommRing R] [CommRing S] {n r : ℕ}
    (φ : R →+* S) (c : Fin r → R) (B : Fin r → Matrix (Fin n) (Fin n) R) :
    (∑ i, c i • B i).map φ = ∑ i, φ (c i) • (B i).map φ := by
  ext j k
  simp [Matrix.sum_apply, Matrix.smul_apply]

private theorem form_exists {F K : Type} [Field F] [Infinite F] [Field K] [Algebra F K]
    {n r : ℕ} (B : Fin r → Matrix (Fin n) (Fin n) F)
    (h : ∃ c : Fin r → K, Matrix.det (∑ i, c i • (B i).map (algebraMap F K)) ≠ 0) :
    ∃ c : Fin r → F, Matrix.det (∑ i, c i • B i) ≠ 0 := by
  obtain ⟨d, hd⟩ := h
  let M : Matrix (Fin n) (Fin n) (MvPolynomial (Fin r) F) :=
    ∑ i, (MvPolynomial.X i : MvPolynomial (Fin r) F) • (B i).map (MvPolynomial.C (σ := Fin r))
  by_contra! hzero
  have hz : M.det = 0 := by
    apply MvPolynomial.funext
    intro c
    rw [map_zero, RingHom.map_det, RingHom.mapMatrix_apply]
    convert hzero c using 2
    ext j k
    simp [M, Matrix.sum_apply]
  apply hd
  have hv := congrArg (MvPolynomial.aeval d (R := F)).toRingHom hz
  rw [map_zero, RingHom.map_det, RingHom.mapMatrix_apply] at hv
  convert hv using 2
  ext j k
  simp [M, Matrix.sum_apply]

theorem form : (∀ (F K A:Type) [NontriviallyNormedField F] [ProperSpace F] [Infinite F] [Field K] [Algebra F K]
 [CommRing A] [Algebra F A] (n r:ℕ)
 (ad:Matrix (Fin n) (Fin n) A) (B:Fin r → Matrix (Fin n) (Fin n) F),
 (∀ i,(B i).transpose=B i ∧
   ad.transpose*((B i).map (algebraMap F A))*ad=(B i).map (algebraMap F A)) →
 (∃ c:Fin r → K,Matrix.det (∑ i,c i • (B i).map (algebraMap F K))≠0) →
 ∃ c:Fin r → F,
 let Q:=∑ i,c i • B i
 Matrix.det Q≠0 ∧ Q.transpose=Q ∧
 ad.transpose*(Q.map (algebraMap F A))*ad=Q.map (algebraMap F A) ∧
 (∀ (H W:Submodule F (Fin n → F))
 (br:(Fin n → F) →ₗ[F] (Fin n → F) →ₗ[F] (Fin n → F))
 (e f:Fin n → F) (h:H) (α:H →ₗ[F] F),
 let pair:=fun x y:Fin n → F => ∑ i,∑ j,Q i j*x i*y j
 IsCompl H W → (∀ x∈H,∀ y∈W,pair x y=0) →
 (∀ x y z,pair (br x y) z=pair x (br y z)) →
 br e f=h.val → h≠0 → (∀ x:H,br f x.val=-(α x) • f) → α≠0)) := by

  intro F K A _ _ _ _ _ _ _ n r ad B hB hK
  obtain ⟨c, hc⟩ := form_exists B hK
  refine ⟨c, hc, ?_, ?_, ?_⟩
  · simp only [Matrix.transpose_sum, Matrix.transpose_smul, fun i => (hB i).1]
  · rw [form_map]
    simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul,
      fun i => (hB i).2]
  · intro H W br e f h α pair hHW horth hinv hef hne hf hα
    have hz : ∀ x ∈ H, pair h.val x = 0 := by
      intro x hx
      have hf0 : br f x = 0 := by
        simpa [hα] using hf ⟨x, hx⟩
      rw [← hef, hinv, hf0]
      simp [pair]
    have hall (x : Fin n → F) : pair h.val x = 0 := by
      have hx : x ∈ H ⊔ W := by rw [hHW.sup_eq_top]; exact Submodule.mem_top
      obtain ⟨y, hy, z, hz', rfl⟩ := Submodule.mem_sup.mp hx
      calc
        _ = pair h.val y + pair h.val z := by simp [pair, mul_add, Finset.sum_add_distrib]
        _ = 0 := by rw [hz y hy, horth _ h.property _ hz', add_zero]
    apply hne
    apply Subtype.ext
    apply Matrix.vecMul_injective_of_isUnit
      ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hc))
    funext j
    simpa [pair, Matrix.vecMul, dotProduct, Pi.single_apply, mul_comm] using
      hall (Pi.single j 1)

end IsoDesc
