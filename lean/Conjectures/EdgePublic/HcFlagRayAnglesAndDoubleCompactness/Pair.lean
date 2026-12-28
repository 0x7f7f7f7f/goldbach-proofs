import Mathlib

-- Reused from the verified Jordan flags proof by allezgavin (GPT-6.3-Astra, Codex).
namespace RayJFlag

open Matrix

private theorem matching {F : Type*} [Field F] {I J : Type*} [Fintype I] [Fintype J]
    [DecidableEq I] (u : (I → F) ≃ₗ[F] (J → F)) :
    ∃ e : I ≃ J, ∀ i : I, u (Pi.single i 1) (e i) ≠ 0 := by
  classical
  have hc := u.finrank_eq
  rw [Module.finrank_pi, Module.finrank_pi] at hc
  let e := Fintype.equivOfCardEq hc
  let v : (I → F) ≃ₗ[F] (I → F) :=
    u.trans (LinearEquiv.piCongrLeft' F (fun _ : J => F) e.symm)
  have hd := (v.isUnit_det (Pi.basisFun F I) (Pi.basisFun F I)).ne_zero
  rw [Matrix.det_apply'] at hd
  obtain ⟨p, _, hp⟩ := Finset.exists_ne_zero_of_sum_ne_zero hd
  refine ⟨p.trans e, fun i => ?_⟩
  have hi := Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul hp) i (Finset.mem_univ i)
  simpa [LinearMap.toMatrix_apply, v] using hi

private theorem power_bound {F : Type*} [Field F] {a : ℕ}
    (E : Matrix (Fin a) (Fin a) F) (C : (Matrix (Fin a) (Fin a) F)ˣ)
    (t : Fin a → ℤ) (δ : ℤ)
    (h : ∀ i j, ((C⁻¹).val * E * C.val) i j ≠ 0 → δ ≤ t i - t j)
    (s : ℕ) : ∀ i j, ((C⁻¹).val * E^s * C.val) i j ≠ 0 → δ * s ≤ t i - t j := by
  induction s with
  | zero =>
    intro i j hij
    by_cases h' : i = j
    · simp [h']
    · simp [h'] at hij
  | succ s ih =>
    intro i j hij
    have he : (C⁻¹).val * E^(s+1) * C.val =
        ((C⁻¹).val * E^s * C.val) * ((C⁻¹).val * E * C.val) := by
      simp [pow_succ, ← mul_assoc]
    rw [he, Matrix.mul_apply] at hij
    obtain ⟨k, _, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero hij
    push_cast
    linarith [ih i k (left_ne_zero_of_mul hk), h k j (right_ne_zero_of_mul hk)]

section
variable {F : Type*} [Field F] {a : ℕ} (C : (Matrix (Fin a) (Fin a) F)ˣ)
    (w : Fin a → ℤ)

private abbrev stage (k : ℤ) : Submodule F (Fin a → F) :=
  Submodule.span F {v | ∃ i, k ≤ w i ∧ v = fun l => C.val l i}

private theorem col_coord (i : Fin a) :
    (C⁻¹).val *ᵥ C.val.col i = Pi.single i 1 := by
  rw [← Matrix.mulVec_single_one, Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec]

private theorem stage_iff (k : ℤ) (x : Fin a → F) :
    x ∈ stage C w k ↔ ∀ i, w i < k → ((C⁻¹).val *ᵥ x) i = 0 := by
  constructor
  · intro hx i hi
    induction hx using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨j, hj, rfl⟩ := hy
      have hij : i ≠ j := by rintro rfl; omega
      change ((C⁻¹).val *ᵥ C.val.col j) i = 0
      rw [col_coord, Pi.single_apply, ite_eq_right hij]
    | zero => simp
    | add x y _ _ hx hy => simp only [Matrix.mulVec_add, Pi.add_apply, hx, hy, add_zero]
    | smul r x _ hx => simp only [Matrix.mulVec_smul, Pi.smul_apply, hx, smul_zero]
  · intro hx
    have hd : x = ∑ i, ((C⁻¹).val *ᵥ x) i • C.val.col i := by
      calc
        x = C.val *ᵥ (C⁻¹).val *ᵥ x := by rw [Matrix.mulVec_mulVec, Units.mul_inv, Matrix.one_mulVec]
        _ = _ := by
          ext j
          simp [Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]
    rw [hd]
    apply Submodule.sum_mem
    intro i _
    by_cases hi : k ≤ w i
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, hi, rfl⟩)
    · rw [hx i (lt_of_not_ge hi), zero_smul]; exact Submodule.zero_mem _

private theorem graded_coord (k : ℤ) :
    ∃ f : ((stage C w k) ⧸ Submodule.comap (stage C w k).subtype (stage C w (k+1))) ≃ₗ[F]
        ({i // w i = k} → F), ∀ x : stage C w k, ∀ i : {i // w i = k},
          f (Submodule.Quotient.mk x) i = ((C⁻¹).val *ᵥ x.val) i.val := by
  let f : stage C w k →ₗ[F] ({i // w i = k} → F) :=
    LinearMap.pi fun i => (LinearMap.proj i.val).comp
      ((C⁻¹).val.mulVecLin.comp (stage C w k).subtype)
  have hs : Function.Surjective f := by
    intro y
    let z := fun i => if h : w i = k then y ⟨i, h⟩ else 0
    have hm : C.val *ᵥ z ∈ stage C w k := by
      rw [stage_iff]
      intro i hi
      rw [Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec]
      exact dite_eq_right hi.ne
    refine ⟨⟨_, hm⟩, ?_⟩
    ext i
    change ((C⁻¹).val *ᵥ C.val *ᵥ z) i.val = y i
    rw [Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec]
    exact dite_eq_left i.property
  have hk : Submodule.comap (stage C w k).subtype (stage C w (k+1)) = LinearMap.ker f := by
    ext x
    change x.val ∈ stage C w (k+1) ↔ f x = 0
    rw [stage_iff]
    constructor
    · intro hx
      ext i
      exact hx i (by rw [i.property]; omega)
    · intro hx i hi
      by_cases h : w i = k
      · exact congrFun hx ⟨i,h⟩
      · exact (stage_iff C w k x.val).mp x.property i (by omega)
  refine ⟨(Submodule.quotEquivOfEq _ _ hk).trans (f.quotKerEquivOfSurjective hs), ?_⟩
  intro x i
  rw [LinearEquiv.trans_apply, Submodule.quotEquivOfEq_mk,
    LinearMap.quotKerEquivOfSurjective_apply_mk]
  rfl

end

theorem pair : ∀ (F : Type*) [Field F] (a : ℕ) (E : Matrix (Fin a) (Fin a) F)
    (C : (Matrix (Fin a) (Fin a) F)ˣ) (w t : Fin a → ℤ) (δ : ℤ),
  let fil := fun k : ℤ => Submodule.span F {v | ∃ i, k ≤ w i ∧ v = fun l => (C : Matrix (Fin a) (Fin a) F) l i}
  let gr := fun k : ℤ => (fil k) ⧸ Submodule.comap (fil k).subtype (fil (k+1))
  (∀ s : ℕ, 0 < s → ∃ u : gr (-(s:ℤ)) ≃ₗ[F] gr s,
    ∀ v : fil (-(s:ℤ)), ∃ z : fil s,
      z.val = (E^s).mulVec v.val ∧ u (Submodule.Quotient.mk v) = Submodule.Quotient.mk z) →
  (∀ i j, ((C⁻¹ : (Matrix (Fin a) (Fin a) F)ˣ).val * E * C.val) i j ≠ 0 → δ ≤ t i - t j) →
  ∀ s : ℕ, 0 < s →
    (δ:ℝ) * s * ((Finset.univ.filter fun i => w i = (s:ℤ)).card : ℝ) ≤
      (∑ i : Fin a with w i = (s:ℤ), (t i : ℝ)) - (∑ i : Fin a with w i = -(s:ℤ), (t i : ℝ)) := by
  classical
  intro F _ a E C w t δ fil gr hu hδ s hs
  obtain ⟨u, hu⟩ := hu s hs
  obtain ⟨f, hf⟩ := graded_coord C w (-(s:ℤ))
  obtain ⟨g, hg⟩ := graded_coord C w (s:ℤ)
  let v := (f.symm.trans u).trans g
  obtain ⟨e, he⟩ := matching v
  have point : ∀ j : {i // w i = -(s:ℤ)}, (δ : ℝ) * s ≤ (t (e j) : ℝ) - t j := by
    intro j
    let x : fil (-(s:ℤ)) :=
      ⟨C.val.col j.val, Submodule.subset_span ⟨j.val, j.property.ge, rfl⟩⟩
    have hx : f.symm (Pi.single j 1) = Submodule.Quotient.mk x := by
      apply f.injective
      rw [LinearEquiv.apply_symm_apply]
      ext i
      rw [hf]
      change (Pi.single j 1 : {l // w l = -(s:ℤ)} → F) i = ((C⁻¹).val *ᵥ C.val.col j.val) i.val
      simp only [col_coord, Pi.single_apply, Subtype.val_inj]
    obtain ⟨z, hz, huz⟩ := hu x
    have h := he j
    change g (u (f.symm (Pi.single j 1))) (e j) ≠ 0 at h
    rw [hx, huz, hg, hz] at h
    change ((C⁻¹).val *ᵥ (E^s) *ᵥ C.val.col j.val) (e j).val ≠ 0 at h
    rw [Matrix.mulVec_mulVec] at h
    have hm : ((C⁻¹).val * E^s * C.val) (e j).val j.val ≠ 0 := h
    exact_mod_cast power_bound E C t δ hδ s (e j).val j.val hm
  have hp := Finset.sum_le_sum (s := Finset.univ) (fun j _ => point j)
  rw [Finset.sum_sub_distrib, e.sum_comp (fun i => (t i.val : ℝ)),
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm,
    Fintype.card_congr e, Fintype.card_subtype] at hp
  rw [Finset.sum_subtype (p := fun i => w i = (s:ℤ)) _ (by simp),
      Finset.sum_subtype (p := fun i => w i = -(s:ℤ)) _ (by simp)]
  exact hp

end RayJFlag
