import Mathlib

theorem rank_split_of_column_span {E X : Type} [Field E] [AddCommGroup X] [Module E X]
    [FiniteDimensional E X] {u v : ℕ} (K : Matrix (Fin u) (Fin v) E)
    (F : X →ₗ[E] (Fin u → E)) (f : Fin v → X)
    (hF : ∀ i j, F (f j) i = K i j) (W : Submodule E X) (hW : ∀ j, f j ∈ W) :
    ∃ (x : Fin (Module.finrank E W) → (Fin u → E)) (y : Fin (Module.finrank E W) → (Fin v → E)),
      ∀ i j, K i j = ∑ t, x t i * y t j := by
  let bW := Module.finBasis E W
  refine ⟨fun t => F (bW t : X), fun t j => bW.repr ⟨f j, hW j⟩ t, ?_⟩
  intro i j
  have h1 : f j = ∑ t, bW.repr ⟨f j, hW j⟩ t • (bW t : X) := by
    have h2 := congrArg Subtype.val (bW.sum_repr ⟨f j, hW j⟩)
    rw [Submodule.coe_sum] at h2
    simpa using h2.symm
  rw [← hF i j, h1, map_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl ?_
  intro t _
  rw [map_smul, Pi.smul_apply, smul_eq_mul, mul_comm]

theorem independent_columns_of_span {E X : Type} [Field E] [AddCommGroup X] [Module E X]
    {v h : ℕ} (f : Fin v → X) (hh : h ≤ Module.finrank E (Submodule.span E (Set.range f))) :
    ∃ J : Fin h → Fin v, Function.Injective J ∧ LinearIndependent E (fun i => f (J i)) := by
  obtain ⟨κ, a, ha, hspan, hli⟩ := exists_linearIndependent' E f
  haveI : Finite κ := Finite.of_injective a ha
  letI : Fintype κ := Fintype.ofFinite κ
  have hcard : Module.finrank E (Submodule.span E (Set.range (f ∘ a))) = Fintype.card κ :=
    finrank_span_eq_card hli
  rw [hspan] at hcard
  have hle : h ≤ Fintype.card κ := hcard ▸ hh
  let e : Fin h → κ := fun i => (Fintype.equivFin κ).symm (Fin.castLE hle i)
  have he : Function.Injective e :=
    (Fintype.equivFin κ).symm.injective.comp (Fin.castLE_injective hle)
  exact ⟨a ∘ e, ha.comp he, hli.comp e he⟩

theorem Conjectures.LanglandsBridges.IntegratedPrimitiveGenericSelfExtensions : (by
  classical
  exact
    ∀ (E A B L G D X : Type) [Field E] [CharZero E]
      [AddCommGroup A] [Module E A] [AddCommGroup B] [Module E B]
      [AddCommGroup L] [Module E L] [AddCommGroup G] [Module E G]
      [AddCommGroup D] [Module E D] [AddCommGroup X] [Module E X] [FiniteDimensional E X]
      (g u v w : ℕ),
      let V := fun n => Fin n → E
      ∀ (sp : B →ₗ[E] V v) (natMap : V v →ₗ[E] V w)
        (gen : L →ₗ[E] X) (genA : A →ₗ[E] G) (genB : B →ₗ[E] D)
        (cut : L →ₗ[E] V u) (mixed : A →ₗ[E] Matrix (Fin u) (Fin v) E)
        (intS : A →ₗ[E] B →ₗ[E] L) (intG : G →ₗ[E] D →ₗ[E] X)
        (a : A),
        let h := Module.finrank E ↥(LinearMap.range natMap)
        let K := mixed a
        let ext := (intG (genA a)).comp genB
        let dec := fun r : ℕ => ∃ (x : Fin r → V u) (y : Fin r → V v),
          ∀ i j, K i j = ∑ t, x t i * y t j
        1 < g → Function.Surjective sp → Function.Injective gen →
        (∀ z b, gen (intS z b) = intG (genA z) (genB b)) →
        (∀ z b i, cut (intS z b) i = ∑ j, mixed z i j * sp b j) →
        dec h → (∀ r : ℕ, (dec r → h ≤ r)) → 266 * (g-1) ≤ h →
        (∃ lift : V v →ₗ[E] B, ∀ b, sp (lift b) = b) ∧
        h ≤ Module.finrank E ↥(LinearMap.range ext) ∧ h ≤ Module.finrank E X ∧
        266 * (g-1) ≤ Module.finrank E X ∧
        (∀ lift : V v →ₗ[E] B, ((∀ b, sp (lift b) = b) →
          h ≤ Module.finrank E ↥(LinearMap.range (ext.comp lift)) ∧
          ∃ J : Fin h → Fin v, Function.Injective J ∧
            LinearIndependent E (fun i => ext (lift (Pi.single (J i) 1))))) ∧
        (∀ (P Q : Type) [AddCommGroup P] [Module E P] [AddCommGroup Q] [Module E Q]
          (pullA : P →ₗ[E] G) (pull : Q →ₗ[E] X) (intP : P →ₗ[E] D →ₗ[E] Q),
          ((∀ z b, pull (intP z b) = intG (pullA z) b) →
            ∀ z : P, (pullA z = genA a →
              LinearMap.range ext ≤ LinearMap.range pull ∧
              h ≤ Module.finrank E ↥(LinearMap.range pull) ∧
              266 * (g-1) ≤ Module.finrank E ↥(LinearMap.range pull))))) := by
  intro E A B L G D X _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ g u v w V sp natMap gen genA genB cut mixed
    intS intG a h K ext dec hg hsp hgen hgi hcut hdec hmin hh
  obtain ⟨genInv, hinv⟩ :=
    LinearMap.exists_leftInverse_of_injective gen (LinearMap.ker_eq_bot.mpr hgen)
  have hinv' : ∀ y, genInv (gen y) = y := fun y => LinearMap.congr_fun hinv y
  have hcol : ∀ (lift : (Fin v → E) →ₗ[E] B), (∀ b, sp (lift b) = b) →
      ∀ i j, (cut ∘ₗ genInv) (ext (lift (Pi.single j 1))) i = K i j := by
    intro lift hlift i j
    have e1 : ext (lift (Pi.single j 1)) = gen (intS a (lift (Pi.single j 1))) := by
      rw [hgi]
      rfl
    rw [LinearMap.comp_apply, e1, hinv', hcut, hlift]
    simp [K, Pi.single_apply]
  have hmain : ∀ (lift : (Fin v → E) →ₗ[E] B), (∀ b, sp (lift b) = b) →
      h ≤ Module.finrank E
        (Submodule.span E (Set.range (fun j => ext (lift (Pi.single j 1))))) := by
    intro lift hlift
    apply hmin
    exact rank_split_of_column_span K (cut ∘ₗ genInv) (fun j => ext (lift (Pi.single j 1)))
      (hcol lift hlift) _ (fun j => Submodule.subset_span ⟨j, rfl⟩)
  obtain ⟨lift0, hlift0⟩ :=
    LinearMap.exists_rightInverse_of_surjective sp (LinearMap.range_eq_top.mpr hsp)
  have hl0 : ∀ b, sp (lift0 b) = b := fun b => LinearMap.congr_fun hlift0 b
  have hspan_le : ∀ (lift : (Fin v → E) →ₗ[E] B),
      Submodule.span E (Set.range (fun j => ext (lift (Pi.single j 1)))) ≤
        LinearMap.range (ext ∘ₗ lift) := by
    intro lift
    rw [Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    exact ⟨Pi.single j 1, rfl⟩
  have hR : ∀ (lift : (Fin v → E) →ₗ[E] B), (∀ b, sp (lift b) = b) →
      h ≤ Module.finrank E (LinearMap.range (ext ∘ₗ lift)) := by
    intro lift hlift
    exact (hmain lift hlift).trans (Submodule.finrank_mono (hspan_le lift))
  have hExt : h ≤ Module.finrank E (LinearMap.range ext) :=
    (hR lift0 hl0).trans (Submodule.finrank_mono (LinearMap.range_comp_le_range lift0 ext))
  have hX : h ≤ Module.finrank E X := hExt.trans (Submodule.finrank_le _)
  refine ⟨⟨lift0, hl0⟩, hExt, hX, hh.trans hX, ?_, ?_⟩
  · intro lift hlift
    exact ⟨hR lift hlift,
      independent_columns_of_span (fun j => ext (lift (Pi.single j 1))) (hmain lift hlift)⟩
  · intro P Q _ _ _ _ pullA pull intP hpull z hz
    have hle : LinearMap.range ext ≤ LinearMap.range pull := by
      rintro _ ⟨b, rfl⟩
      refine ⟨intP z (genB b), ?_⟩
      rw [hpull, hz]
      rfl
    have h2 : h ≤ Module.finrank E (LinearMap.range pull) :=
      hExt.trans (Submodule.finrank_mono hle)
    exact ⟨hle, h2, hh.trans h2⟩
