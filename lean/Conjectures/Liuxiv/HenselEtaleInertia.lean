import Mathlib

namespace HE
open scoped TensorProduct
noncomputable section

theorem interpolate {S A I : Type} [CommRing S] [CommRing A] [Algebra S A] [Fintype I]
    (F : A →ₐ[S] (I → S)) (hs : ∀ i j : I, i ≠ j → ∃ z : A, IsUnit (F z i - F z j)) :
    Function.Surjective F := by
  classical
  have h : ∀ i j : I, ∃ z : A, F z i = 1 ∧ (i ≠ j → F z j = 0) := by
    intro i j
    by_cases hij : i = j
    · exact ⟨1, by rw [map_one]; rfl, fun hn => False.elim (hn hij)⟩
    obtain ⟨z, hz⟩ := hs i j hij
    obtain ⟨u, hu⟩ := hz.exists_left_inv
    refine ⟨u • (z - algebraMap S A (F z j)), ?_, ?_⟩
    · rw [map_smul, map_sub, F.commutes]
      exact hu
    · intro _
      rw [map_smul, map_sub, F.commutes]
      change u * (F z j - F z j) = 0
      rw [sub_self, mul_zero]
  choose w hw hw' using h
  let B (i : I) := ∏ j : I, w i j
  have hb (i : I) : F (B i) i = 1 := by
    unfold B
    rw [map_prod, Finset.prod_apply]
    exact Finset.prod_eq_one (fun j _ => hw i j)
  have hb' (i j : I) (hij : i ≠ j) : F (B i) j = 0 := by
    unfold B
    rw [map_prod, Finset.prod_apply]
    exact Finset.prod_eq_zero (Finset.mem_univ j) (hw' i j hij)
  intro f
  refine ⟨∑ i : I, f i • B i, ?_⟩
  funext j
  rw [map_sum, Finset.sum_apply, Finset.sum_eq_single j]
  · rw [map_smul, Pi.smul_apply, hb, smul_eq_mul, mul_one]
  · intro i _ hij
    rw [map_smul, Pi.smul_apply, hb' i j hij, smul_zero]
  · exact fun hnot => False.elim (hnot (Finset.mem_univ j))

theorem back (R S : Type) [CommRing R] [CommRing S] [IsLocalRing S] [Algebra R S]
    [Module.Finite R S] [Module.Free R S]
    (hcard : Nat.card (S ≃ₐ[R] S) = Module.finrank R S)
    (hin : ∀ σ : S ≃ₐ[R] S, (∀ s, Ideal.Quotient.mk (IsLocalRing.maximalIdeal S) (σ s) =
      Ideal.Quotient.mk (IsLocalRing.maximalIdeal S) s) → σ = 1) : Algebra.Etale R S := by
  classical
  have hR : Nontrivial R := by
    refine ⟨0, 1, fun h => ?_⟩
    exact zero_ne_one (show (0 : S) = 1 by simpa using congrArg (algebraMap R S) h)
  let I := S ≃ₐ[R] S
  have hpos : 0 < Module.finrank R S :=
    (Module.finrank_pos_iff_of_free R S).mpr inferInstance
  have hfin : Finite I := Nat.finite_of_card_ne_zero (hcard.symm ▸ hpos.ne')
  let _ := Fintype.ofFinite I
  let F : S ⊗[R] S →ₐ[S] (I → S) := Algebra.TensorProduct.lift
    (Algebra.ofId S (I → S)) (AlgHom.pi (R := R) (A := fun _ : I => S) (fun σ => σ.toAlgHom))
    (fun _ _ => Commute.all _ _)
  have hl (σ : I) (s : S) : F (1 ⊗ₜ[R] s) σ = σ s := by
    change 1 * σ s = σ s
    rw [one_mul]
  have hsurj : Function.Surjective F := by
    apply interpolate
    intro σ τ hne
    by_contra h
    apply hne
    have hid : σ * τ⁻¹ = 1 := by
      apply hin
      intro s
      change Ideal.Quotient.mk (IsLocalRing.maximalIdeal S) (σ (τ.symm s)) = _
      have hu : ¬ IsUnit (σ (τ.symm s) - τ (τ.symm s)) := by
        intro hu
        apply h
        exact ⟨1 ⊗ₜ[R] τ.symm s, by rw [hl, hl]; exact hu⟩
      rw [AlgEquiv.apply_symm_apply] at hu
      exact Ideal.Quotient.eq.mpr (not_not.mp (fun he => hu (IsLocalRing.notMem_maximalIdeal.mp he)))
    exact mul_inv_eq_one.mp hid
  have he : Module.finrank S (S ⊗[R] S) ≤ Module.finrank S (I → S) := by
    rw [Module.finrank_baseChange, Module.finrank_pi, ← Nat.card_eq_fintype_card]
    exact hcard.ge
  have bij : Function.Bijective F :=
    OrzechProperty.bijective_of_surjective_of_finrank_le F.toLinearMap hsurj he
  have het : Algebra.Etale S (S ⊗[R] S) :=
    Algebra.Etale.of_equiv (AlgEquiv.ofBijective F bij).symm
  exact Algebra.Etale.of_etale_tensorProduct_of_faithfullyFlat S

end
end HE


namespace HE

-- The powers of I^d are cofinal among the powers of I for d positive.
private theorem powerComplete {R : Type} [CommRing R] (I : Ideal R) [IsAdicComplete I R]
    (d : ℕ) (hd : 0 < d) : IsAdicComplete (I ^ d) R where
  haus' x h := by
    apply IsHausdorff.haus' (I := I)
    intro n
    apply SModEq.mono (Submodule.pow_smul_top_le I R (Nat.le_mul_of_pos_left n hd))
    rw [pow_mul]
    exact h n
  prec' f h := by
    have h' : ∀ {m n : ℕ}, m ≤ n → f m ≡ f n [SMOD (I ^ m • ⊤ : Submodule R R)] := by
      intro m n hmn
      apply SModEq.mono (Submodule.pow_smul_top_le I R (Nat.le_mul_of_pos_left m hd))
      rw [pow_mul]
      exact h hmn
    obtain ⟨L,hL⟩ := IsPrecomplete.prec' (I := I) f h'
    refine ⟨L, fun n => (h (Nat.le_mul_of_pos_left n hd)).trans ?_⟩
    rw [← pow_mul]
    exact hL _

private theorem separated {S : Type} [CommRing S] (I : Ideal S) [IsAdicComplete I S] :
    (⨅ i : ℕ, I ^ i) = ⊥ := by
  apply eq_bot_iff.mpr
  intro x hx
  change x = 0
  apply IsHausdorff.haus' (I := I)
  intro n
  rw [SModEq.sub_mem, sub_zero]
  change x ∈ (I ^ n * ⊤ : Ideal S)
  rw [Ideal.mul_top]
  exact (Submodule.mem_iInf _).mp hx n

theorem smoothLift {R A : Type} [CommRing R] [CommRing A] [Algebra R A] [Algebra.Smooth R A]
    (I : Ideal R) [IsAdicComplete I R] (d : ℕ) (hd : 0 < d) (x : A →ₐ[R] (R ⧸ I ^ d)) :
    ∃ X : A →ₐ[R] R, ∀ a, Ideal.Quotient.mk (I ^ d) (X a) = x a := by
  let : IsAdicComplete (I ^ d) R := powerComplete I d hd
  obtain ⟨X,hX⟩ := Algebra.FormallySmooth.exists_mkₐ_comp_eq_of_isAdicComplete x
  exact ⟨X, fun a => AlgHom.congr_fun hX a⟩

theorem inertia {R S : Type} [CommRing R] [CommRing S] [Algebra R S]
    (I : Ideal S) [IsAdicComplete I S] (he : Algebra.Etale R S)
    (σ : S ≃ₐ[R] S) (hσ : ∀ s, Ideal.Quotient.mk I (σ s) = Ideal.Quotient.mk I s) :
    σ = 1 := by
  have h := Algebra.FormallyUnramified.ext_of_iInf I (separated I)
    (g₁ := σ.toAlgHom) (g₂ := AlgHom.id R S) hσ
  exact AlgEquiv.ext fun s => AlgHom.congr_fun h s

theorem fiberLift {R A B S : Type} [CommRing R] [CommRing A] [Algebra R A]
    [CommRing B] [Algebra R B] [Algebra A B] [IsScalarTower R A B] [Algebra.Etale A B]
    [CommRing S] [Algebra R S] (I : Ideal S) [IsAdicComplete I S] (X : A →ₐ[R] R)
    (y : B →ₐ[R] (S ⧸ I))
    (hy : ∀ a, y (algebraMap A B a) = Ideal.Quotient.mk I (algebraMap R S (X a))) :
    ∃! Y : B →ₐ[R] S, (∀ a, Y (algebraMap A B a) = algebraMap R S (X a)) ∧
      ∀ b, Ideal.Quotient.mk I (Y b) = y b := by
  let : Algebra A S := ((algebraMap R S).comp X.toRingHom).toAlgebra
  let : IsScalarTower R A S := IsScalarTower.of_algebraMap_eq fun r => by
    change algebraMap R S r = algebraMap R S (X (algebraMap R A r))
    rw [X.commutes]
    rfl
  let yA : B →ₐ[A] (S ⧸ I) := { y.toRingHom with commutes' := hy }
  obtain ⟨Y,hY⟩ := Algebra.FormallySmooth.exists_mkₐ_comp_eq_of_isAdicComplete yA
  refine ⟨Y.restrictScalars R, ⟨fun a => Y.commutes a, fun b => AlgHom.congr_fun hY b⟩, ?_⟩
  rintro Z ⟨hZ,hz⟩
  let ZA : B →ₐ[A] S := { Z.toRingHom with commutes' := hZ }
  have h : ZA = Y := by
    apply Algebra.FormallyUnramified.ext_of_iInf I (separated I)
    intro b
    exact (hz b).trans (AlgHom.congr_fun hY b).symm
  exact AlgHom.ext fun b => AlgHom.congr_fun h b

theorem fiberFixed {R A B S : Type} [CommRing R] [CommRing A] [Algebra R A]
    [CommRing B] [Algebra R B] [Algebra A B] [IsScalarTower R A B] [Algebra.Etale A B]
    [CommRing S] [Algebra R S] (I : Ideal S) [IsAdicComplete I S] (X : A →ₐ[R] R)
    (σ : S ≃ₐ[R] S) (Y : B →ₐ[R] S)
    (hY : ∀ a, Y (algebraMap A B a) = algebraMap R S (X a))
    (hσ : ∀ b, Ideal.Quotient.mk I (σ (Y b)) = Ideal.Quotient.mk I (Y b)) :
    ∀ b, σ (Y b) = Y b := by
  let y := (Ideal.Quotient.mkₐ R I).comp Y
  have hy (a : A) : y (algebraMap A B a) = Ideal.Quotient.mk I (algebraMap R S (X a)) :=
    congrArg (Ideal.Quotient.mk I) (hY a)
  have he : σ.toAlgHom.comp Y = Y := by
    apply (fiberLift I X y hy).unique
    · refine ⟨?_, hσ⟩
      intro a
      change σ (Y (algebraMap A B a)) = _
      rw [hY, σ.commutes]
    · exact ⟨hY, fun _ => rfl⟩
  exact fun b => AlgHom.congr_fun he b

end HE

theorem Conjectures.Liuxiv.HenselEtaleInertia : (∀ (R A B : Type) [CommRing R] [IsLocalRing R]
      [IsAdicComplete (IsLocalRing.maximalIdeal R) R]
      [CommRing A] [Algebra R A] [Algebra.Smooth R A]
      [CommRing B] [Algebra R B] [Algebra A B] [IsScalarTower R A B]
      [Module.Finite A B] [Algebra.Etale A B],
    let m := IsLocalRing.maximalIdeal R
    ∀ (d : ℕ), 0 < d →
    ∀ x : A →ₐ[R] (R ⧸ m ^ d),
    (∃ X : A →ₐ[R] R, ∀ a, Ideal.Quotient.mk (m ^ d) (X a) = x a) ∧
    ∀ (X : A →ₐ[R] R), (∀ a, Ideal.Quotient.mk (m ^ d) (X a) = x a) →
    ∀ (S : Type) [CommRing S] [IsLocalRing S]
      [Algebra R S] [IsLocalHom (algebraMap R S)]
      [IsAdicComplete (IsLocalRing.maximalIdeal S) S],
    let red := Ideal.Quotient.mk (IsLocalRing.maximalIdeal S)
    let F := fun Y : B →ₐ[R] S => ∀ a, Y (algebraMap A B a) = algebraMap R S (X a)
    (∀ y : B →ₐ[R] (S ⧸ IsLocalRing.maximalIdeal S),
      (∀ a, y (algebraMap A B a) = red (algebraMap R S (X a))) →
      ∃! Y : B →ₐ[R] S, F Y ∧ ∀ b, red (Y b) = y b) ∧
    (∀ σ : S ≃ₐ[R] S, (∀ Y, F Y → ∀ b, σ (Y b) = Y b) ↔
      (∀ Y, F Y → ∀ b, red (σ (Y b)) = red (Y b))) ∧
    ∀ [Module.Finite R S] [Module.Free R S],
      Nat.card (S ≃ₐ[R] S) = Module.finrank R S →
      (Algebra.Etale R S ↔ ∀ σ : S ≃ₐ[R] S, (∀ s, red (σ s) = red s) → σ = 1)) := by
  intro R A B _ _ _ _ _ _ _ _ _ _ _ _ m d hd x
  refine ⟨HE.smoothLift m d hd x, ?_⟩
  intro X _ S _ _ _ _ _ red F
  refine ⟨HE.fiberLift (IsLocalRing.maximalIdeal S) X, ?_, ?_⟩
  · intro σ
    constructor
    · exact fun h Y hY b => congrArg red (h Y hY b)
    · exact fun h Y hY => HE.fiberFixed (IsLocalRing.maximalIdeal S) X σ Y hY (h Y hY)
  · intro _ _ hcard
    exact ⟨HE.inertia (IsLocalRing.maximalIdeal S), HE.back R S hcard⟩

