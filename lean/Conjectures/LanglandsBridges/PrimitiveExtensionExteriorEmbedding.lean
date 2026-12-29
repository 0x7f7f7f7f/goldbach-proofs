import Mathlib

private theorem pexInj {k R : Type} [Field k] [Ring R] [Algebra k R] {h : ℕ}
    (f : ExteriorAlgebra k (Fin h → k) →ₐ[k] R)
    (ht : f (List.ofFn (fun i : Fin h => ExteriorAlgebra.ι k (Pi.single i (1 : k)))).prod ≠ 0) :
    Function.Injective f := by
  classical
  let b := Pi.basisFun k (Fin h)
  let B := b.ExteriorAlgebra
  have hB : f (B Finset.univ) ≠ 0 := by
    let c : (Finset.univ : Finset (Fin h)).card = h := by simp
    have he : Set.powersetCard.ofFinEmbEquiv.symm (Set.powersetCard.ofCard c) =
        (OrderIso.refl (Fin h)).toOrderEmbedding := by
      apply Set.powersetCard.ofFinEmbEquiv.injective
      rw [Equiv.apply_symm_apply]
      apply Subtype.ext
      symm
      apply Finset.eq_univ_of_card
      rw [Fintype.card_fin]
      exact Set.powersetCard.mem_iff.mp (Subtype.property _)
    unfold B
    rw [ExteriorAlgebra.basis_apply_ofCard b c, ExteriorAlgebra.ιMulti_family,
      he, ExteriorAlgebra.ιMulti_apply]
    simpa [b, Pi.basisFun_apply] using ht
  apply (injective_iff_map_eq_zero f).mpr
  intro z hz
  by_contra hn
  let S := (B.repr z).support
  have hs : S.Nonempty := Finsupp.support_nonempty_iff.mpr (by simpa using hn)
  obtain ⟨s, hs, hmin⟩ := Finset.exists_min_image S Finset.card hs
  have hcoef : B.repr z s ≠ 0 := Finsupp.mem_support_iff.mp hs
  have hep := B.linearCombination_repr z
  have hx : z * B sᶜ = (B.repr z s) • (B s * B sᶜ) := by
    conv_lhs => rw [← hep, Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_mul]
    rw [Finset.sum_eq_single_of_mem s hs]
    · rw [smul_mul_assoc]
    intro t ht hts
    have hh : ¬Disjoint t sᶜ := by
      intro hdis
      exact hts (Finset.eq_of_subset_of_card_le (fun i hi => by by_contra hn; exact Finset.disjoint_left.mp hdis hi (Finset.mem_compl.mpr hn))
        (hmin t ht))
    have hzero := ExteriorAlgebra.basis_mul_of_not_disjoint b
      (Set.powersetCard.ofCard (s := t) rfl) (Set.powersetCard.ofCard (s := sᶜ) rfl) hh
    rw [smul_mul_assoc, show B t * B sᶜ = 0 from hzero, smul_zero]
  have hzz := congrArg f hx
  rw [map_mul, hz, zero_mul, map_smul] at hzz
  have ht0 := (smul_eq_zero.mp hzz.symm).resolve_left hcoef
  let a := Set.powersetCard.ofCard (s := s) rfl
  let a' := Set.powersetCard.ofCard (s := sᶜ) rfl
  have hd : Disjoint a.val a'.val := disjoint_compl_right
  have he := ExteriorAlgebra.basis_mul_of_disjoint b a a' hd
  have huni : (Set.powersetCard.disjUnion hd).val = Finset.univ := by
    rw [Set.powersetCard.coe_disjUnion, Finset.disjUnion_eq_union]
    exact sup_compl_eq_top
  rw [huni] at he
  change f (b.ExteriorAlgebra a * b.ExteriorAlgebra a') = 0 at ht0
  rw [he] at ht0
  rcases Int.units_eq_one_or (Set.powersetCard.permOfDisjoint hd).sign with h|h <;>
    rw [h] at ht0 <;> apply hB <;> simpa [B] using ht0

theorem Conjectures.LanglandsBridges.PrimitiveExtensionExteriorEmbedding : (by
  classical
  exact
    ∀ (k A R : Type) [Field k] [CharZero k] [Ring A] [Algebra k A]
      [Ring R] [Algebra k R] (h : ℕ)
      (U L M D Z : Type)
      [AddCommGroup U] [Module k U] [AddCommGroup L] [Module k L]
      [AddCommGroup M] [Module k M] [AddCommGroup D] [Module k D]
      [AddCommGroup Z] [Module k Z]
      (lift : (Fin h → k) →ₗ[k] U) (ord : U →ₗ[k] L)
      (α : U →ₗ[k] A) (pull : A →ₐ[k] R)
      (pre post hecke : U →ₗ[k] M) (ad : L →ₗ[k] M)
      (integrate : U →ₗ[k] M →ₗ[k] A)
      (cup : U →ₗ[k] L →ₗ[k] D) (trace : D →ₗ[k] A)
      (dual : D →ₗ[k] Module.Dual k Z) (s : k),
      let B := Fin h → k
      let e := fun i : Fin h => (Pi.single i (1 : k) : B)
      let gen := fun b : B => α (lift b)
      let ext := fun b : B => ExteriorAlgebra.ι k b
      let words := fun {T : Type} [Ring T] [Algebra k T] (f : B → T) (n : ℕ) =>
        Submodule.span k (Set.range fun v : Fin n → B => (List.ofFn fun i => f (v i)).prod)
      s ≠ 0 → (∀ z : Z, z = 0) → Function.Injective dual →
      (∀ u, hecke u = pre u) →
      (∀ u, hecke u = post u + s • ad (ord u)) →
      (∀ u v, integrate v (post u) = α u * α v) →
      (∀ u v, integrate v (pre u) = -(α v * α u)) →
      (∀ v l, integrate v (ad l) = trace (cup v l)) →
      pull (List.ofFn fun i : Fin h => gen (e i)).prod ≠ 0 →
      ∃ Φ : ExteriorAlgebra k B →ₐ[k] A,
        (∀ b, Φ (ext b) = gen b) ∧
        Function.Injective Φ ∧ Function.Injective (pull.comp Φ) ∧
        (∀ n, Submodule.map Φ.toLinearMap (words ext n) = words gen n ∧
          Submodule.map (pull.comp Φ).toLinearMap (words ext n) =
            words (fun b => pull (gen b)) n) ∧
        (∀ b c, gen b * gen c + gen c * gen b = 0)) := by
  classical
  intro k A R _ _ _ _ _ _ h U L M D Z _ _ _ _ _ _ _ _ _ _ lift ord α pull pre post
    hecke ad integrate cup trace dual s B e gen ext words _ hZ hdual hpre hpost hi hj hl ht
  have anti (b c : B) : gen b * gen c + gen c * gen b = 0 := by
    have hz : cup (lift c) (ord (lift b)) = 0 := by
      apply hdual
      rw [map_zero]
      ext z
      rw [hZ z]
      simp
    have h := hj (lift b) (lift c)
    rw [← hpre, hpost, map_add, map_smul, hi, hl, hz, map_zero, smul_zero, add_zero] at h
    exact eq_neg_iff_add_eq_zero.mp h
  have hsq (b : B) : (α.comp lift) b * (α.comp lift) b = 0 := by
    have hz : (2:k) • (gen b * gen b) = 0 := by rw [two_smul]; exact anti b b
    exact (smul_eq_zero.mp hz).resolve_left (by norm_num)
  let Φ := ExteriorAlgebra.lift k ⟨α.comp lift, hsq⟩
  have hf (b : B) : Φ (ext b) = gen b := ExteriorAlgebra.lift_ι_apply _ _ _ _
  have hinj : Function.Injective (pull.comp Φ) := by
    apply pexInj
    change pull (Φ (List.ofFn (fun i => ext (e i))).prod) ≠ 0
    rw [map_list_prod, List.map_ofFn]
    simpa only [Function.comp_def, hf] using ht
  refine ⟨Φ, hf, fun _ _ he => hinj (congrArg pull he), hinj, ?_, anti⟩
  intro n
  have wordmap {T : Type} [Ring T] [Algebra k T] (f : ExteriorAlgebra k B →ₐ[k] T) :
      Submodule.map f.toLinearMap (words ext n) = words (fun b => f (ext b)) n := by
    unfold words
    rw [Submodule.map_span, ← Set.range_comp]
    simp only [Function.comp_def, AlgHom.toLinearMap_apply, map_list_prod, List.map_ofFn]
  constructor
  · simpa only [hf] using wordmap Φ
  · simpa only [AlgHom.comp_apply, hf] using wordmap (pull.comp Φ)
