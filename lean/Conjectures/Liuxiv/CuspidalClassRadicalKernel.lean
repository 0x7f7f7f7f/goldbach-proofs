import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RepresentationTheory.Character
import Mathlib.RepresentationTheory.Maschke
import Mathlib.Algebra.MonoidAlgebra.Module

open scoped MonoidAlgebra

private lemma trace_lmul_single {G : Type} [Group G] [Fintype G] [DecidableEq G] (a : G) :
    LinearMap.trace ℂ ℂ[G] (Algebra.lmul ℂ ℂ[G] (MonoidAlgebra.single a (1 : ℂ))) =
      if a = 1 then (Fintype.card G : ℂ) else 0 := by
  let b := MonoidAlgebra.basis G ℂ
  rw [LinearMap.trace_eq_matrix_trace ℂ b, Matrix.trace]
  have hdiag : ∀ y : G,
      LinearMap.toMatrix b b (Algebra.lmul ℂ ℂ[G] (MonoidAlgebra.single a (1 : ℂ))) y y =
        if a = 1 then (1 : ℂ) else 0 := fun y => by
    rw [LinearMap.toMatrix_apply]
    change b.repr (MonoidAlgebra.single a (1 : ℂ) * b y) y = _
    rw [MonoidAlgebra.basis_apply, MonoidAlgebra.single_mul_single, one_mul]
    have h1 : MonoidAlgebra.single (a * y) (1 : ℂ) = b (a * y) := rfl
    rw [h1, b.repr_self, Finsupp.single_apply]
    by_cases ha : a = 1
    · simp [ha]
    · have hne : a * y ≠ y := fun h => ha (mul_right_cancel (h.trans (one_mul y).symm))
      simp [ha, hne]
  simp only [Matrix.diag_apply, hdiag]
  split_ifs <;> simp

private def conj_equiv_subgroup {G : Type} [Group G] (U : Subgroup G) (h : G) :
    U ≃ U.map (MulAut.conj h).toMonoidHom where
  toFun u := ⟨h * u.val * h⁻¹, ⟨u.val, u.2, rfl⟩⟩
  invFun u' := ⟨h⁻¹ * u'.val * h, by
    rcases u'.2 with ⟨u, hu, hEq⟩
    change h * u * h⁻¹ = u'.val at hEq
    rw [← hEq]
    simpa [mul_assoc] using hu⟩
  left_inv u := by
    ext
    simp [mul_assoc]
  right_inv u' := by
    ext
    simp [mul_assoc]

private lemma central_of_comm_single {G : Type} [Group G] (z : ℂ[G])
    (hz : ∀ h : G, MonoidAlgebra.single h (1 : ℂ) * z = z * MonoidAlgebra.single h (1 : ℂ)) :
    z ∈ Submonoid.center ℂ[G] := by
  rw [Submonoid.mem_center_iff]
  intro y
  induction y using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x₁ x₂ hx₁ hx₂ => simp [mul_add, add_mul, hx₁, hx₂]
  | single g r =>
    have hr : MonoidAlgebra.single g r = r • MonoidAlgebra.single g (1 : ℂ) := by
      simp [MonoidAlgebra.smul_single]
    rw [hr, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, hz g]

private noncomputable def repOfSubmodule {G : Type} [Group G] (N : Submodule ℂ[G] ℂ[G]) :
    Representation ℂ G N where
  toFun g :=
    { toFun := fun v => MonoidAlgebra.single g (1 : ℂ) • v
      map_add' := fun x y => smul_add _ x y
      map_smul' := fun r x => by
        change MonoidAlgebra.single g (1 : ℂ) • (r • x) =
          r • (MonoidAlgebra.single g (1 : ℂ) • x)
        rw [smul_comm] }
  map_one' := by
    apply LinearMap.ext
    intro v
    change MonoidAlgebra.single (1 : G) (1 : ℂ) • v = v
    rw [← MonoidAlgebra.one_def, one_smul]
  map_mul' g h := by
    apply LinearMap.ext
    intro v
    change MonoidAlgebra.single (g * h) (1 : ℂ) • v =
      MonoidAlgebra.single g (1 : ℂ) • (MonoidAlgebra.single h (1 : ℂ) • v)
    rw [← mul_smul, MonoidAlgebra.single_mul_single, one_mul]

private lemma repOfSubmodule_asAlgebraHom_apply {G : Type} [Group G]
    (N : Submodule ℂ[G] ℂ[G]) (w : ℂ[G]) (v : N) :
    (repOfSubmodule N).asAlgebraHom w v = w • v := by
  induction w using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x₁ x₂ hx₁ hx₂ =>
    simp [map_add, add_smul, hx₁, hx₂]
  | single g r =>
    have hr : MonoidAlgebra.single g r = r • MonoidAlgebra.single g (1 : ℂ) := by
      simp [MonoidAlgebra.smul_single]
    rw [hr, map_smul, LinearMap.smul_apply, Representation.asAlgebraHom_single_one, smul_assoc]
    rfl

private lemma repOfSubmodule_isIrreducible {G : Type} [Group G]
    (N : Submodule ℂ[G] ℂ[G]) [IsSimpleModule ℂ[G] N] :
    Representation.IsIrreducible (repOfSubmodule N) := by
  rw [Representation.irreducible_iff_isSimpleModule_asModule]
  let e : (repOfSubmodule N).asModule ≃ₗ[ℂ[G]] N :=
    { (repOfSubmodule N).asModuleEquiv.toAddEquiv with
      map_smul' := fun w v => by
        change (repOfSubmodule N).asAlgebraHom w ((repOfSubmodule N).asModuleEquiv v) =
          w • (repOfSubmodule N).asModuleEquiv v
        exact repOfSubmodule_asAlgebraHom_apply N w _ }
  exact (e.isSimpleModule_iff).mpr inferInstance

private lemma exists_scalar_of_central {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (ρ : Representation ℂ G V) [Representation.IsIrreducible ρ]
    {z : ℂ[G]} (hz : z ∈ Submonoid.center ℂ[G]) :
    ∃ c : ℂ, ρ.asAlgebraHom z = c • LinearMap.id := by
  have hbij := Representation.IsIrreducible.algebraMap_intertwiningMap_bijective_of_isAlgClosed
    (ρ := ρ)
  obtain ⟨c, hc⟩ := hbij.2 (Representation.IntertwiningMap.centralAlgebraMul ρ hz)
  refine ⟨c, ?_⟩
  apply LinearMap.ext
  intro v
  have h := congr_arg (fun f : Representation.IntertwiningMap ρ ρ => f v) hc.symm
  simpa [Representation.IntertwiningMap.algebraMap_apply] using h

private lemma sum_char_mul_eq_zero_of_sum_char_eq_zero {G V : Type} [Group G]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ G V) (U : Subgroup G) [Fintype U]
    (hU : ∑ u : U, ρ.character u.val = 0) (g : G) :
    ∑ u : U, ρ.character (g * u.val) = 0 := by
  let ρU : Representation ℂ U V := ρ.comp U.subtype
  have hcard_ne : (Nat.card U : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.card_pos.ne')
  have : Invertible (Nat.card U : ℂ) := invertibleOfNonzero hcard_ne
  have hcard_fin_ne : (Fintype.card U : ℂ) ≠ 0 := by
    rwa [Fintype.card_eq_nat_card]
  have : Invertible (Fintype.card U : ℂ) := invertibleOfNonzero hcard_fin_ne
  have hfin : (Module.finrank ℂ (Representation.invariants ρU) : ℂ) = 0 := by
    rw [← Representation.card_inv_mul_sum_char_eq_finrank ρU]
    have hsum : ∑ u : U, ρU.character u = 0 := hU
    rw [hsum, mul_zero]
  have hfin0 : Module.finrank ℂ (Representation.invariants ρU) = 0 :=
    Nat.cast_eq_zero.mp hfin
  have hbot : Representation.invariants ρU = ⊥ :=
    Submodule.finrank_eq_zero.mp hfin0
  have havg : ρU.averageMap = 0 := by
    ext v
    have hv : ρU.averageMap v ∈ Representation.invariants ρU := ρU.averageMap_invariant v
    rw [hbot, Submodule.mem_bot] at hv
    exact hv
  have hsum_op : ∑ u : U, ρ u.val = 0 := by
    have havg' : ⅟(Fintype.card U : ℂ) • ∑ u : U, ρ u.val = 0 := by
      simpa [Representation.averageMap, GroupAlgebra.average, map_sum, ρU] using havg
    have hinv_ne : (⅟(Fintype.card U : ℂ)) ≠ 0 := by
      intro h0
      have h1 := invOf_mul_self (Fintype.card U : ℂ)
      rw [h0, zero_mul] at h1
      exact zero_ne_one h1
    exact (smul_eq_zero.mp havg').resolve_left hinv_ne
  calc
    ∑ u : U, ρ.character (g * u.val)
        = ∑ u : U, LinearMap.trace ℂ V (ρ g * ρ u.val) := by
          simp [Representation.character, map_mul]
    _ = LinearMap.trace ℂ V (ρ g * ∑ u : U, ρ u.val) := by
          rw [Finset.mul_sum, map_sum]
    _ = 0 := by rw [hsum_op, mul_zero, map_zero]

theorem Conjectures.Liuxiv.CuspidalClassRadicalKernel : (∀ (G : Type) [Group G] [Fintype G] (S : Set (Subgroup G)) [∀ U : Subgroup G, Fintype U],
  (∀ U ∈ S, ∀ h : G, U.map (MulAut.conj h).toMonoidHom ∈ S) →
  let cusp := {χ : G → ℂ |
    (∃ (V : Type) (_ : AddCommGroup V) (_ : Module ℂ V) (_ : FiniteDimensional ℂ V)
      (ρ : Representation ℂ G V), Representation.IsIrreducible ρ ∧ ρ.character = χ) ∧
    ∀ U ∈ S, ∑ u : U, χ u.val = 0}
  ∀ f : G → ℂ,
    (∀ h g, f (h * g * h⁻¹) = f g) ∧
    (∀ U ∈ S, ∀ g : G, ∑ u : U, f (g * u.val) = 0) ↔
    f ∈ Submodule.span ℂ cusp) := by
  intro G _ _ S _ hS cusp f
  classical
  constructor
  · rintro ⟨hf_conj, hf_cusp⟩
    have hf_comm : ∀ a b : G, f (a * b) = f (b * a) := fun a b => by
      have h := hf_conj b (a * b)
      simpa [mul_assoc] using h.symm
    let zf : ℂ[G] := ∑ x : G, f x⁻¹ • MonoidAlgebra.single x (1 : ℂ)
    have hzf_center : zf ∈ Submonoid.center ℂ[G] := by
      apply central_of_comm_single
      intro h
      simp only [zf, Finset.mul_sum, Finset.sum_mul, Algebra.mul_smul_comm,
        Algebra.smul_mul_assoc, MonoidAlgebra.single_mul_single, mul_one]
      refine Fintype.sum_equiv (MulAut.conj h).toEquiv _ _ fun x => ?_
      have hfx : f (h * x * h⁻¹)⁻¹ = f x⁻¹ := by
        have h1 : (h * x * h⁻¹)⁻¹ = h * x⁻¹ * h⁻¹ := by group
        rw [h1, hf_conj]
      have hmul : h * x = h * x * h⁻¹ * h := by group
      change f x⁻¹ • MonoidAlgebra.single (h * x) (1 : ℂ) =
        f (h * x * h⁻¹)⁻¹ • MonoidAlgebra.single (h * x * h⁻¹ * h) (1 : ℂ)
      rw [hfx, ← hmul]
    have hcardG_ne : (Nat.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.card_pos.ne')
    have : NeZero (Nat.card G : ℂ) := ⟨hcardG_ne⟩
    have hcardG_fin_ne : (Fintype.card G : ℂ) ≠ 0 := by
      rwa [Fintype.card_eq_nat_card]
    have : FiniteDimensional ℂ ℂ[G] := Module.Finite.of_basis (MonoidAlgebra.basis G ℂ)
    obtain ⟨n, M, e, hM_simple⟩ :=
      IsSemisimpleModule.exists_linearEquiv_fin_dfinsupp ℂ[G] ℂ[G]
    let ρ : ∀ i : Fin n, Representation ℂ G (M i) := fun i => repOfSubmodule (M i)
    have hρ_irred : ∀ i : Fin n, Representation.IsIrreducible (ρ i) := fun i => by
      have := hM_simple i
      exact repOfSubmodule_isIrreducible (M i)
    have hV_fd : ∀ i : Fin n, FiniteDimensional ℂ (M i) := fun i =>
      Module.Finite.of_injective ((M i).subtype.restrictScalars ℂ) Subtype.val_injective
    let ι : ∀ i : Fin n, M i →ₗ[ℂ] ℂ[G] := fun i =>
      (e.symm.toLinearMap.restrictScalars ℂ) ∘ₗ
        ((DirectSum.lof ℂ[G] (Fin n) (fun j => M j) i).restrictScalars ℂ)
    let π : ∀ i : Fin n, ℂ[G] →ₗ[ℂ] M i := fun i =>
      ((DirectSum.component ℂ[G] (Fin n) (fun j => M j) i).restrictScalars ℂ) ∘ₗ
        (e.toLinearMap.restrictScalars ℂ)
    have hsum_id : ∑ i : Fin n, ι i ∘ₗ π i = LinearMap.id := by
      apply LinearMap.ext
      intro x
      simp only [LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.id_apply, ι, π,
        LinearEquiv.coe_toLinearMap, LinearMap.coe_restrictScalars]
      rw [← map_sum]
      have hdecomp : ∑ i : Fin n, DirectSum.lof ℂ[G] (Fin n) (fun j => M j) i
          (DirectSum.component ℂ[G] (Fin n) (fun j => M j) i (e x)) = e x := by
        apply DirectSum.ext_component ℂ[G]
        intro j
        rw [map_sum, Finset.sum_eq_single j]
        · rw [DirectSum.component.lof_self]
        · intro i _ hij
          rw [DirectSum.component.of]
          simp [hij]
        · intro hj; exact absurd (Finset.mem_univ j) hj
      rw [hdecomp, LinearEquiv.symm_apply_apply]
    have hπ_lmul_ι : ∀ (i : Fin n) (w : ℂ[G]),
        π i ∘ₗ Algebra.lmul ℂ ℂ[G] w ∘ₗ ι i = (ρ i).asAlgebraHom w := by
      intro i w
      apply LinearMap.ext
      intro v
      change DirectSum.component ℂ[G] (Fin n) (fun j => M j) i
        (e (w • e.symm (DirectSum.lof ℂ[G] (Fin n) (fun j => M j) i v))) =
        (ρ i).asAlgebraHom w v
      rw [← LinearEquiv.map_smul e.symm,
        ← LinearMap.map_smul (DirectSum.lof ℂ[G] (Fin n) (fun j => M j) i),
        LinearEquiv.apply_symm_apply, DirectSum.component.lof_self]
      exact (repOfSubmodule_asAlgebraHom_apply (M i) w v).symm
    have htrace_decomp : ∀ w : ℂ[G],
        LinearMap.trace ℂ ℂ[G] (Algebra.lmul ℂ ℂ[G] w) =
          ∑ i : Fin n, LinearMap.trace ℂ (M i) ((ρ i).asAlgebraHom w) := by
      intro w
      have hsum_comp : (∑ i : Fin n, ι i ∘ₗ π i) ∘ₗ Algebra.lmul ℂ ℂ[G] w =
          ∑ i : Fin n, ι i ∘ₗ (π i ∘ₗ Algebra.lmul ℂ ℂ[G] w) := by
        apply LinearMap.ext
        intro x
        simp
      calc
        LinearMap.trace ℂ ℂ[G] (Algebra.lmul ℂ ℂ[G] w)
            = LinearMap.trace ℂ ℂ[G] ((∑ i : Fin n, ι i ∘ₗ π i) ∘ₗ Algebra.lmul ℂ ℂ[G] w) := by
              rw [hsum_id, LinearMap.id_comp]
        _ = ∑ i : Fin n, LinearMap.trace ℂ ℂ[G] (ι i ∘ₗ (π i ∘ₗ Algebra.lmul ℂ ℂ[G] w)) := by
              rw [hsum_comp, map_sum]
        _ = ∑ i : Fin n, LinearMap.trace ℂ (M i)
              ((π i ∘ₗ Algebra.lmul ℂ ℂ[G] w) ∘ₗ ι i) := by
              refine Finset.sum_congr rfl fun i _ => ?_
              exact (LinearMap.trace_comp_comm' (ι i) (π i ∘ₗ Algebra.lmul ℂ ℂ[G] w)).symm
        _ = ∑ i : Fin n, LinearMap.trace ℂ (M i) ((ρ i).asAlgebraHom w) := by
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [LinearMap.comp_assoc, hπ_lmul_ι i w]
    have hc_exists : ∀ i : Fin n, ∃ c : ℂ, (ρ i).asAlgebraHom zf = c • LinearMap.id := fun i => by
      have := hρ_irred i
      have := hV_fd i
      exact exists_scalar_of_central (ρ i) hzf_center
    choose c hc using hc_exists
    have hf_expand : f = ∑ i : Fin n, ((Fintype.card G : ℂ)⁻¹ * c i) • (ρ i).character := by
      ext g
      have hlhs : LinearMap.trace ℂ ℂ[G]
          (Algebra.lmul ℂ ℂ[G] (MonoidAlgebra.single g (1 : ℂ) * zf)) =
          (Fintype.card G : ℂ) * f g := by
        have hmul : MonoidAlgebra.single g (1 : ℂ) * zf =
            ∑ x : G, f x⁻¹ • MonoidAlgebra.single (g * x) (1 : ℂ) := by
          simp only [zf, Finset.mul_sum, Algebra.mul_smul_comm, MonoidAlgebra.single_mul_single,
            one_mul]
        rw [hmul, map_sum, map_sum]
        simp_rw [map_smul, smul_eq_mul, trace_lmul_single]
        rw [Finset.sum_eq_single g⁻¹]
        · simp [mul_comm]
        · intro x _ hx
          have hne : g * x ≠ 1 := fun h => hx (eq_inv_of_mul_eq_one_right h)
          simp [hne]
        · intro h; exact absurd (Finset.mem_univ g⁻¹) h
      have hrhs : LinearMap.trace ℂ ℂ[G]
          (Algebra.lmul ℂ ℂ[G] (MonoidAlgebra.single g (1 : ℂ) * zf)) =
          ∑ i : Fin n, c i * (ρ i).character g := by
        rw [htrace_decomp]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_mul, Representation.asAlgebraHom_single_one, hc i, Module.End.mul_eq_comp,
          LinearMap.comp_smul, LinearMap.comp_id, map_smul, smul_eq_mul]
        rfl
      have heq : (Fintype.card G : ℂ) * f g = ∑ i : Fin n, c i * (ρ i).character g :=
        hlhs.symm.trans hrhs
      calc
        f g = (Fintype.card G : ℂ)⁻¹ * ((Fintype.card G : ℂ) * f g) := by
              rw [inv_mul_cancel_left₀ hcardG_fin_ne]
        _ = (Fintype.card G : ℂ)⁻¹ * ∑ i : Fin n, c i * (ρ i).character g := by rw [heq]
        _ = ∑ i : Fin n, ((Fintype.card G : ℂ)⁻¹ * c i) * (ρ i).character g := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ => by ring
        _ = (∑ i : Fin n, ((Fintype.card G : ℂ)⁻¹ * c i) • (ρ i).character) g := by
              simp
    rw [hf_expand]
    refine Submodule.sum_mem _ fun i _ => ?_
    by_cases hcusp_i : ∀ U ∈ S, ∑ u : U, (ρ i).character u.val = 0
    · refine Submodule.smul_mem _ _ (Submodule.subset_span ?_)
      exact ⟨⟨M i, inferInstance, inferInstance, hV_fd i, ρ i, hρ_irred i, rfl⟩, hcusp_i⟩
    · push Not at hcusp_i
      rcases hcusp_i with ⟨U, hU_mem, hU_ne⟩
      let zU : ℂ[G] := ∑ h : G, ∑ u : U, MonoidAlgebra.single (h * u.val * h⁻¹) (1 : ℂ)
      have hzU_center : zU ∈ Submonoid.center ℂ[G] := by
        apply central_of_comm_single
        intro g
        simp only [zU, Finset.mul_sum, Finset.sum_mul, MonoidAlgebra.single_mul_single, mul_one]
        refine Fintype.sum_bijective (fun h => g * h) (Group.mulLeft_bijective g) _ _ fun h => ?_
        refine Finset.sum_congr rfl fun u _ => ?_
        congr 1
        group
      have := hρ_irred i
      have := hV_fd i
      obtain ⟨lam, hlam⟩ := exists_scalar_of_central (ρ i) hzU_center
      have hlam_ne : lam ≠ 0 := by
        intro hlam0
        have htr0 : LinearMap.trace ℂ (M i) ((ρ i).asAlgebraHom zU) = 0 := by
          rw [hlam, hlam0, zero_smul, map_zero]
        have htr1 : LinearMap.trace ℂ (M i) ((ρ i).asAlgebraHom zU) =
            (Fintype.card G : ℂ) * ∑ u : U, (ρ i).character u.val := by
          simp only [zU, map_sum, Representation.asAlgebraHom_single_one]
          have hconj : ∀ h : G, ∀ u : U,
              LinearMap.trace ℂ (M i) (ρ i (h * u.val * h⁻¹)) = (ρ i).character u.val :=
            fun h u => (ρ i).char_conj u.val h
          simp_rw [hconj]
          simp [Finset.sum_const, nsmul_eq_mul]
        rw [htr1] at htr0
        exact mul_ne_zero hcardG_fin_ne hU_ne htr0
      have hprod0 : zf * zU = 0 := by
        simp only [zf, zU]
        rw [Finset.mul_sum]
        refine Finset.sum_eq_zero fun h _ => ?_
        rw [Finset.mul_sum]
        simp_rw [Finset.sum_mul, Algebra.smul_mul_assoc, MonoidAlgebra.single_mul_single, one_mul]
        have hshift : ∀ u : U,
            ∑ x : G, f x⁻¹ • MonoidAlgebra.single (x * (h * u.val * h⁻¹)) (1 : ℂ) =
              ∑ y : G, f (y⁻¹ * (h * u.val * h⁻¹)) • MonoidAlgebra.single y (1 : ℂ) := by
          intro u
          let t : G := h * u.val * h⁻¹
          refine (Fintype.sum_bijective (fun y => y * t⁻¹) (Group.mulRight_bijective t⁻¹) _ _
            fun y => ?_).symm
          have h1 : (y * t⁻¹) * t = y := by group
          have h2 : f (y * t⁻¹)⁻¹ = f (y⁻¹ * t) := by
            have hinv : (y * t⁻¹)⁻¹ = t * y⁻¹ := by group
            rw [hinv, hf_comm]
          rw [h1, h2]
        simp_rw [hshift]
        rw [Finset.sum_comm]
        refine Finset.sum_eq_zero fun y _ => ?_
        rw [← Finset.sum_smul]
        have hsum0 : ∑ u : U, f (y⁻¹ * (h * u.val * h⁻¹)) = 0 := by
          let U' := U.map (MulAut.conj h).toMonoidHom
          have hU'_mem : U' ∈ S := hS U hU_mem h
          have heq : ∑ u : U, f (y⁻¹ * (h * u.val * h⁻¹)) = ∑ u' : U', f (y⁻¹ * u'.val) :=
            Fintype.sum_equiv (conj_equiv_subgroup U h) _ _ (fun _ => rfl)
          rw [heq]
          exact hf_cusp U' hU'_mem y⁻¹
        rw [hsum0, zero_smul]
      have hci0 : c i = 0 := by
        have hact0 : (c i * lam) • (LinearMap.id : M i →ₗ[ℂ] M i) = 0 := by
          have h0 : (ρ i).asAlgebraHom (zf * zU) = 0 := by rw [hprod0, map_zero]
          rw [map_mul, hc i, hlam, Module.End.mul_eq_comp, LinearMap.smul_comp,
            LinearMap.comp_smul, LinearMap.comp_id, smul_smul] at h0
          exact h0
        have hnt : Nontrivial (M i) := IsSimpleModule.nontrivial ℂ[G] (M i)
        have hid_ne : (LinearMap.id : M i →ₗ[ℂ] M i) ≠ 0 := by
          intro hid0
          obtain ⟨v, hv⟩ := exists_ne (0 : M i)
          have := LinearMap.congr_fun hid0 v
          exact hv this
        have hmul0 : c i * lam = 0 := (smul_eq_zero.mp hact0).resolve_right hid_ne
        exact (mul_eq_zero.mp hmul0).resolve_right hlam_ne
      rw [hci0, mul_zero, zero_smul]
      exact Submodule.zero_mem _
  · intro hf
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hf
    · rintro χ ⟨⟨V, _, _, _, ρ, _, rfl⟩, hcusp⟩
      refine ⟨fun h g => ρ.char_conj g h, fun U hU g => ?_⟩
      exact sum_char_mul_eq_zero_of_sum_char_eq_zero ρ U (hcusp U hU) g
    · exact ⟨fun _ _ => rfl, fun _ _ _ => by simp⟩
    · rintro x y _ _ ⟨hx1, hx2⟩ ⟨hy1, hy2⟩
      refine ⟨fun h g => by simp [hx1 h g, hy1 h g], fun U hU g => ?_⟩
      simp [Finset.sum_add_distrib, hx2 U hU g, hy2 U hU g]
    · rintro a x _ ⟨hx1, hx2⟩
      refine ⟨fun h g => by simp [hx1 h g], fun U hU g => ?_⟩
      simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, hx2 U hU g, mul_zero]
