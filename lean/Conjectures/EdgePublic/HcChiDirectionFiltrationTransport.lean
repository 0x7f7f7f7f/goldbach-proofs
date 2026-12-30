import Mathlib

theorem hc510b_finrank_fil (F : Type*) [NontriviallyNormedField F] (n : ℕ)
    (U : (Matrix (Fin n) (Fin n) F)ˣ) (t : Fin n → ℤ) (k : ℤ) :
    Module.finrank F (Submodule.span F {x : Fin n → F | ∃ i, k ≤ t i ∧
      x = fun j => (U : Matrix (Fin n) (Fin n) F) j i}) =
    (Finset.univ.filter (fun i => k ≤ t i)).card := by
  have hcol : ∀ i : Fin n, (fun j => (U : Matrix (Fin n) (Fin n) F) j i) =
      Matrix.mulVecLin (U : Matrix (Fin n) (Fin n) F) (Pi.single i 1) := by
    intro i
    funext j
    simp [Matrix.mulVec, dotProduct, Pi.single_apply]
  have hmul : (U : Matrix (Fin n) (Fin n) F) *
      ((U⁻¹ : (Matrix (Fin n) (Fin n) F)ˣ) : Matrix (Fin n) (Fin n) F) = 1 :=
    Units.mul_inv U
  have hinv : ((U⁻¹ : (Matrix (Fin n) (Fin n) F)ˣ) : Matrix (Fin n) (Fin n) F) *
      (U : Matrix (Fin n) (Fin n) F) = 1 :=
    Units.inv_mul U
  set e : (Fin n → F) ≃ₗ[F] (Fin n → F) :=
    LinearEquiv.ofLinearMap (Matrix.mulVecLin (U : Matrix (Fin n) (Fin n) F))
      (Matrix.mulVecLin
        ((U⁻¹ : (Matrix (Fin n) (Fin n) F)ˣ) : Matrix (Fin n) (Fin n) F))
      (by
        refine LinearMap.ext fun x => ?_
        simp only [LinearMap.comp_apply, Matrix.mulVecLin_apply,
          LinearMap.id_apply]
        rw [Matrix.mulVec_mulVec, hmul, Matrix.one_mulVec])
      (by
        refine LinearMap.ext fun x => ?_
        simp only [LinearMap.comp_apply, Matrix.mulVecLin_apply,
          LinearMap.id_apply]
        rw [Matrix.mulVec_mulVec, hinv, Matrix.one_mulVec]) with he
  have hbasis : ⇑(Pi.basisFun F (Fin n)) =
      fun i : Fin n => Pi.single i (1 : F) := by
    funext i
    simp [Pi.basisFun]
  have hcols : LinearIndependent F
      (fun i : Fin n => fun j => (U : Matrix (Fin n) (Fin n) F) j i) := by
    have h := ((Pi.basisFun F (Fin n)).map e).linearIndependent
    have hfam : ⇑((Pi.basisFun F (Fin n)).map e) =
        fun i : Fin n => fun j => (U : Matrix (Fin n) (Fin n) F) j i := by
      funext i
      have hi := congrFun hbasis i
      simp only [Module.Basis.map_apply]
      rw [hi, he]
      exact (hcol i).symm
    rwa [hfam] at h
  have hset : {x : Fin n → F | ∃ i, k ≤ t i ∧
        x = fun j => (U : Matrix (Fin n) (Fin n) F) j i} =
      Set.range (fun i : {i // k ≤ t i} =>
        fun j => (U : Matrix (Fin n) (Fin n) F) j i.val) := by
    ext x
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact ⟨⟨i, hi⟩, rfl⟩
    · rintro ⟨⟨i, hi⟩, rfl⟩
      exact ⟨i, hi, rfl⟩
  rw [hset]
  have hsub : LinearIndependent F
      ((fun i : Fin n => fun j => (U : Matrix (Fin n) (Fin n) F) j i) ∘
        (fun i : {i // k ≤ t i} => i.val)) :=
    hcols.comp _ Subtype.val_injective
  have hcard := linearIndependent_iff_card_eq_finrank_span.mp hsub
  calc Module.finrank F (Submodule.span F
        (Set.range (fun i : {i // k ≤ t i} =>
          fun j => (U : Matrix (Fin n) (Fin n) F) j i.val)))
      = Fintype.card {i // k ≤ t i} := hcard.symm
    _ = (Finset.univ.filter (fun i => k ≤ t i)).card :=
        Fintype.card_subtype _

theorem hc510b_filtration_transport :
(∀ (F : Type*) [NontriviallyNormedField F] (n : ℕ)
    (A I : (Matrix (Fin n) (Fin n) F)ˣ) (w d : Fin n → ℤ),
    (∀ u, (fun j => (I : Matrix (Fin n) (Fin n) F) j u) ∈
      Submodule.span F {x : Fin n → F | ∃ i, d u ≤ w i ∧
        x = fun j => (A : Matrix (Fin n) (Fin n) F) j i}) →
    (∀ k : ℤ,
      (Finset.univ.filter (fun u => k ≤ d u)).card =
      (Finset.univ.filter (fun i => k ≤ w i)).card) →
    ∀ k : ℤ,
      Submodule.span F {x : Fin n → F | ∃ i, k ≤ d i ∧
          x = fun j => (I : Matrix (Fin n) (Fin n) F) j i} =
      Submodule.span F {x : Fin n → F | ∃ i, k ≤ w i ∧
          x = fun j => (A : Matrix (Fin n) (Fin n) F) j i}) := by
  intro F instF n A I w d hcolmem hcount k
  letI := instF
  have hle : Submodule.span F {x : Fin n → F | ∃ i, k ≤ d i ∧
        x = fun j => (I : Matrix (Fin n) (Fin n) F) j i} ≤
      Submodule.span F {x : Fin n → F | ∃ i, k ≤ w i ∧
        x = fun j => (A : Matrix (Fin n) (Fin n) F) j i} := by
    apply Submodule.span_le.mpr
    rintro x ⟨i, hi, rfl⟩
    have hmem := hcolmem i
    refine Submodule.span_le.mpr ?_ hmem
    rintro y ⟨j, hj, rfl⟩
    exact Submodule.subset_span ⟨j, le_trans hi hj, rfl⟩
  have hfin : Module.finrank F (Submodule.span F
        {x : Fin n → F | ∃ i, k ≤ d i ∧
          x = fun j => (I : Matrix (Fin n) (Fin n) F) j i}) =
      Module.finrank F (Submodule.span F
        {x : Fin n → F | ∃ i, k ≤ w i ∧
          x = fun j => (A : Matrix (Fin n) (Fin n) F) j i}) := by
    rw [hc510b_finrank_fil F n I d k, hc510b_finrank_fil F n A w k, hcount k]
  exact Submodule.eq_of_le_of_finrank_eq hle hfin

theorem Conjectures.EdgePublic.HcChiDirectionFiltrationTransport :
(∀ (F : Type*) [NontriviallyNormedField F] (r n : ℕ)
    (χ : Fin n → Fin r → ℤ)
    (A I : (Matrix (Fin n) (Fin n) F)ˣ)
    (w : Fin n → ℤ) (d : Fin r → ℤ),
    (∀ u, (fun j => (I : Matrix (Fin n) (Fin n) F) j u) ∈
      Submodule.span F {x : Fin n → F | ∃ i,
        (∑ j, χ u j * d j) ≤ w i ∧
        x = fun j => (A : Matrix (Fin n) (Fin n) F) j i}) →
    (∃ e : Equiv.Perm (Fin n), ∀ u, ∑ j, χ u j * d j = w (e u)) →
    ∀ k : ℤ,
      Submodule.span F {x : Fin n → F | ∃ i,
          k ≤ ∑ j, χ i j * d j ∧
          x = fun j => (I : Matrix (Fin n) (Fin n) F) j i} =
      Submodule.span F {x : Fin n → F | ∃ i, k ≤ w i ∧
          x = fun j => (A : Matrix (Fin n) (Fin n) F) j i}) := by
  intro F instF r n χ A I w d hcol hperm k
  letI := instF
  obtain ⟨e, he⟩ := hperm
  refine hc510b_filtration_transport F n A I w
    (fun u => ∑ j, χ u j * d j) hcol ?_ k
  intro k
  have hfil : (Finset.univ.filter
        (fun u => k ≤ (fun u => ∑ j, χ u j * d j) u)) =
      Finset.univ.filter (fun u => k ≤ w (e u)) := by
    refine Finset.filter_congr fun u _ => ?_
    show (k ≤ ∑ j, χ u j * d j) ↔ k ≤ w (e u)
    rw [he u]
  rw [hfil, ← Fintype.card_subtype, ← Fintype.card_subtype]
  exact Fintype.card_congr
    (Equiv.subtypeEquiv e (fun u => Iff.rfl))
