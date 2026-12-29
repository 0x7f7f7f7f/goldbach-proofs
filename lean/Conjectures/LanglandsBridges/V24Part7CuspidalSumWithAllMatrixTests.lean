import Mathlib

namespace CuspidalSteps

theorem sublattice {C : Type} [CommGroup C] (r : ℕ)
    (δ : C →* Multiplicative (Fin r → ℤ)) (H : Subgroup C)
    (hf : ∃ m : ℕ, 0 < m ∧ ∀ a : Fin r → ℤ, ∃ z ∈ H, (δ z).toAdd = m • a) :
    ∃ D : Subgroup C, D ≤ H ∧
      (∃ m : ℕ, 0 < m ∧ ∀ a : Fin r → ℤ, ∃ z ∈ D, (δ z).toAdd = m • a) ∧
      Set.InjOn δ (D : Set C) := by
  classical
  obtain ⟨m,hm,h⟩ := hf
  choose w hw he using fun i : Fin r => h (Pi.single i 1)
  let W := fun a : Fin r → ℤ => ∏ i, w i ^ a i
  have hW (a) : (δ (W a)).toAdd = m • a := by
    simp only [W, map_prod, map_zpow, toAdd_prod, toAdd_zpow, he]
    ext j
    rw [Finset.sum_apply, Finset.sum_eq_single j]
    · simp [mul_comm]
    · intro i _ hi
      simp [Pi.single_eq_of_ne hi.symm]
    · simp
  let D : Subgroup C :=
    { carrier := Set.range W
      one_mem' := ⟨0, by simp [W]⟩
      mul_mem' := by
        rintro _ _ ⟨a,rfl⟩ ⟨b,rfl⟩
        exact ⟨a+b, by simp [W, zpow_add, Finset.prod_mul_distrib]⟩
      inv_mem' := by
        rintro _ ⟨a,rfl⟩
        exact ⟨-a, by simp [W, zpow_neg]⟩ }
  refine ⟨D, ?_, ⟨m,hm,fun a => ⟨W a, ⟨a,rfl⟩, hW a⟩⟩, ?_⟩
  · rintro _ ⟨a,rfl⟩
    exact H.prod_mem fun i _ => H.zpow_mem (hw i) _
  · rintro _ ⟨a,rfl⟩ _ ⟨b,rfl⟩ h
    have heq := congrArg Multiplicative.toAdd h
    rw [hW, hW] at heq
    apply congrArg W
    ext i
    have hh := congrFun heq i
    simp only [Pi.smul_apply, nsmul_eq_mul] at hh
    exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr hm.ne') hh

end CuspidalSteps

namespace CuspidalSteps

theorem eigen {k V : Type} [Field k] [AddCommGroup V] [Module k V]
    (f : V) (p t : Module.End k V) (x y : k)
    (hn : ∃ m : ℕ, 0 < m ∧ ((t - x • (1 : Module.End k V))^m) f = 0)
    (hp : Commute p t) (hv : t (p f) = y • p f) (hf : p f ≠ 0) : x = y := by
  let a := t - x • (1 : Module.End k V)
  obtain ⟨m, _, hm⟩ := hn
  have hc : Commute p a := hp.sub_right ((Commute.one_right p).smul_right x)
  have ha : a (p f) = (y-x) • p f := by
    simp [a, hv, sub_smul]
  have hev (n : ℕ) : (a^n) (p f) = (y-x)^n • p f := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', mul_apply_eq_comp, ih, map_smul, ha, smul_smul, pow_succ]
  have hz : (y-x)^m • p f = 0 := by
    rw [← hev m, ← mul_apply_eq_comp, ← (hc.pow_right m).eq, mul_apply_eq_comp]
    exact (congrArg p hm).trans (map_zero _)
  exact (sub_eq_zero.mp (eq_zero_of_pow_eq_zero ((smul_eq_zero.mp hz).resolve_right hf))).symm

theorem traces {k Γ Y : Type} [Field k] [TopologicalSpace k] [IsTopologicalRing k]
    [T2Space k] [Group Γ] [TopologicalSpace Γ]
    {d : ℕ} (U A : Γ →* Matrix (Fin d) (Fin d) k) (F : Y → Γ)
    (hu : Continuous U) (ha : Continuous A)
    (hs : Dense {x : Γ | ∃ (y : Y) (g : Γ), x = g * F y * g⁻¹})
    (he : ∀ y a, a ≤ d → (U (F y)).charpoly.coeff a = (A (F y)).charpoly.coeff a) :
    ∀ x, (U x).trace = (A x).trace := by
  have h : (fun g => (U g).trace) = (fun g => (A g).trace) := by
    refine Continuous.ext_on hs hu.matrix_trace ha.matrix_trace ?_
    rintro _ ⟨y, g, rfl⟩
    have hchar : (U (F y)).charpoly = (A (F y)).charpoly := by
      ext a
      by_cases h : a ≤ d
      · exact he _ _ h
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by
              simpa [Matrix.charpoly_natDegree_eq_dim] using Nat.lt_of_not_ge h),
            Polynomial.coeff_eq_zero_of_natDegree_lt (by
              simpa [Matrix.charpoly_natDegree_eq_dim] using Nat.lt_of_not_ge h)]
    simp only [map_mul]
    rw [Matrix.trace_mul_cycle, Matrix.trace_mul_cycle (A g) (A (F y)) (A g⁻¹),
        ← map_mul U g⁻¹ g, ← map_mul A g⁻¹ g, inv_mul_cancel, map_one, map_one, one_mul, one_mul,
        Matrix.trace_eq_neg_charpoly_nextCoeff, Matrix.trace_eq_neg_charpoly_nextCoeff, hchar]
  exact fun x => congrFun h x

end CuspidalSteps

namespace CuspidalSteps

open Module

section
variable (k R M N : Type) [Field k] [Ring R] [Algebra k R]
    [AddCommGroup M] [Module k M] [Module R M] [IsScalarTower k R M]
    [AddCommGroup N] [Module k N] [Module R N] [IsScalarTower k R N]

private theorem trace_split (U : Type) [AddCommGroup U] [Module k U] [Module R U]
    [IsScalarTower k R U] [FiniteDimensional k N] [FiniteDimensional k U]
    (e : M ≃ₗ[R] N × U) (r : R) :
    LinearMap.trace k M (Algebra.lsmul k k M r) =
      LinearMap.trace k N (Algebra.lsmul k k N r) +
      LinearMap.trace k U (Algebra.lsmul k k U r) := by
  rw [← LinearMap.trace_conj' _ (e.restrictScalars k), ← LinearMap.trace_prodMap']
  congr 1
  apply LinearMap.ext
  intro x
  change e (r • e.symm x) = r • x
  rw [map_smul, e.apply_symm_apply]

variable [CharZero k] [FiniteDimensional k M] [FiniteDimensional k N]
    [IsSemisimpleModule R M] [IsSemisimpleModule R N]

private theorem some_hom [Nontrivial M]
    (htr : ∀ r : R, LinearMap.trace k M (Algebra.lsmul k k M r) =
      LinearMap.trace k N (Algebra.lsmul k k N r)) :
    (∃ f : M →ₗ[R] N, f ≠ 0) ∨ (∃ f : N →ₗ[R] M, f ≠ 0) := by
  classical
  by_contra! h
  have htop := IsSemisimpleModule.sup (IsSemisimpleModule.range (LinearMap.inl R M N))
    (IsSemisimpleModule.range (LinearMap.inr R M N))
  rw [LinearMap.sup_range_inl_inr] at htop
  let et : (⊤ : Submodule R (M × N)) ≃ₗ[R] (M × N) := Submodule.topEquiv
  have : IsSemisimpleModule R (M × N) :=
    IsSemisimpleModule.of_surjective et.toLinearMap et.surjective
  -- With no maps between the summands the first projection is in the bicommutant.
  let P : End (End R (M × N)) (M × N) :=
    { toFun := fun x => (x.1,0)
      map_add' := by intro x y; simp
      map_smul' := by
        intro c x
        change ((c x).1, (0:N)) = c (x.1,0)
        have hm := h.1 ((LinearMap.snd R M N).comp (c.comp (LinearMap.inl R M N)))
        have hn := h.2 ((LinearMap.fst R M N).comp (c.comp (LinearMap.inr R M N)))
        have hm' : (c (x.1,0)).2 = 0 := LinearMap.congr_fun hm x.1
        have hn' : (c (0,x.2)).1 = 0 := LinearMap.congr_fun hn x.2
        have hcx : c x = c (x.1,0) + c (0,x.2) := by rw [← map_add]; simp
        exact Prod.ext (by simp only [hcx,Prod.fst_add,hn',add_zero]) hm'.symm }
  let b := finBasis k (M × N)
  obtain ⟨r, hr⟩ := jacobson_density P (Finset.univ.image b)
  have he : (LinearMap.id : M →ₗ[k] M).prodMap (0 : N →ₗ[k] N) =
      Algebra.lsmul k k (M × N) r :=
    b.ext fun i => hr (b i) (Finset.mem_image_of_mem b (Finset.mem_univ i))
  have hm : Algebra.lsmul k k M r = LinearMap.id :=
    LinearMap.ext fun x => congrArg Prod.fst (LinearMap.congr_fun he (x,0)).symm
  have hn : Algebra.lsmul k k N r = 0 :=
    LinearMap.ext fun y => congrArg Prod.snd (LinearMap.congr_fun he (0,y)).symm
  have heq := htr r
  rw [hm, hn, LinearMap.trace_id, map_zero] at heq
  exact (Nat.cast_ne_zero.mpr (Module.finrank_pos (R := k) (M := M)).ne') heq

end

private def traceMatch (k R : Type) [Field k] [Ring R] [Algebra k R] (n : ℕ) : Prop :=
  ∀ (M N : Type) [AddCommGroup M] [Module k M] [Module R M] [IsScalarTower k R M]
      [FiniteDimensional k M] [IsSemisimpleModule R M]
      [AddCommGroup N] [Module k N] [Module R N] [IsScalarTower k R N]
      [FiniteDimensional k N] [IsSemisimpleModule R N],
    finrank k M = n →
    (∀ r : R, LinearMap.trace k M (Algebra.lsmul k k M r) =
      LinearMap.trace k N (Algebra.lsmul k k N r)) → Nonempty (M ≃ₗ[R] N)

private theorem removeRange (k R M N : Type) [Field k] [Ring R] [Algebra k R]
    [AddCommGroup M] [Module k M] [Module R M] [IsScalarTower k R M]
    [FiniteDimensional k M] [IsSemisimpleModule R M]
    [AddCommGroup N] [Module k N] [Module R N] [IsScalarTower k R N]
    [FiniteDimensional k N] [IsSemisimpleModule R N]
    (f : M →ₗ[R] N) (hf : f ≠ 0)
    (htr : ∀ r : R, LinearMap.trace k M (Algebra.lsmul k k M r) =
      LinearMap.trace k N (Algebra.lsmul k k N r))
    (ih : ∀ m < finrank k M, traceMatch k R m) : Nonempty (M ≃ₗ[R] N) := by
  obtain ⟨M', hm⟩ := exists_isCompl (LinearMap.ker f)
  obtain ⟨N', hn⟩ := exists_isCompl (LinearMap.range f)
  let eU : M' ≃ₗ[R] LinearMap.range f :=
    (Submodule.quotientEquivOfIsCompl (LinearMap.ker f) M' hm).symm.trans f.quotKerEquivRange
  let eM : M ≃ₗ[R] (LinearMap.range f) × (LinearMap.ker f) :=
    (Submodule.prodEquivOfIsCompl M' (LinearMap.ker f) hm.symm).symm.trans
      (eU.prodCongr (LinearEquiv.refl _ _))
  let eN := (Submodule.prodEquivOfIsCompl (LinearMap.range f) N' hn).symm
  have : FiniteDimensional k (LinearMap.range f) :=
    inferInstanceAs (FiniteDimensional k ((LinearMap.range f).restrictScalars k))
  have : FiniteDimensional k (LinearMap.ker f) :=
    inferInstanceAs (FiniteDimensional k ((LinearMap.ker f).restrictScalars k))
  have : FiniteDimensional k N' :=
    inferInstanceAs (FiniteDimensional k (N'.restrictScalars k))
  have : Nontrivial ↥(LinearMap.range f) :=
    Submodule.nontrivial_iff_ne_bot.mpr (mt LinearMap.range_eq_bot.mp hf)
  have hp := Module.finrank_pos (R := k) (M := ↥(LinearMap.range f))
  have hr := (eM.restrictScalars k).finrank_eq
  rw [Module.finrank_prod] at hr
  have lt : finrank k (LinearMap.ker f) < finrank k M := by omega
  obtain ⟨e⟩ := ih _ lt (LinearMap.ker f) N' rfl (fun r => by
    have heq := htr r
    rw [trace_split k R _ _ _ eM, trace_split k R _ _ _ eN] at heq
    exact add_left_cancel heq)
  exact ⟨eM.trans (((LinearEquiv.refl R _).prodCongr e).trans eN.symm)⟩

theorem trace_equiv (k R M N : Type) [Field k] [CharZero k] [Ring R] [Algebra k R]
    [AddCommGroup M] [Module k M] [Module R M] [IsScalarTower k R M]
    [FiniteDimensional k M] [IsSemisimpleModule R M]
    [AddCommGroup N] [Module k N] [Module R N] [IsScalarTower k R N]
    [FiniteDimensional k N] [IsSemisimpleModule R N]
    (htr : ∀ r : R, LinearMap.trace k M (Algebra.lsmul k k M r) =
      LinearMap.trace k N (Algebra.lsmul k k N r)) : Nonempty (M ≃ₗ[R] N) := by
  suffices aux : ∀ n, traceMatch k R n from aux _ M N rfl htr
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro P Q _ _ _ _ _ _ _ _ _ _ _ _ hn ht
    have hd : finrank k P = finrank k Q := by
      have h := ht 1
      rw [map_one (Algebra.lsmul k (A := R) k P), map_one (Algebra.lsmul k (A := R) k Q)] at h
      change LinearMap.trace k P LinearMap.id = LinearMap.trace k Q LinearMap.id at h
      rw [LinearMap.trace_id, LinearMap.trace_id] at h
      exact_mod_cast h
    rcases subsingleton_or_nontrivial P with hP | hP
    · have : Subsingleton Q := Module.finrank_zero_iff.mp
        (hd.symm.trans Module.finrank_zero_of_subsingleton)
      exact ⟨LinearEquiv.ofSubsingleton P Q⟩
    rcases some_hom k R P Q ht with ⟨f,hf⟩ | ⟨f,hf⟩
    · exact removeRange k R P Q f hf ht (hn.symm ▸ ih)
    · have hq := hd.symm.trans hn
      obtain ⟨e⟩ := removeRange k R Q P f hf (fun r => (ht r).symm) (hq.symm ▸ ih)
      exact ⟨e.symm⟩

end CuspidalSteps

namespace CuspidalSteps

variable {k Γ : Type} [Field k] [Group Γ] {d : ℕ}

private noncomputable def matAct (U : Γ →* Matrix (Fin d) (Fin d) k) :
    Representation k Γ (Fin d → k) :=
  Matrix.toLinAlgEquiv'.toMonoidHom.comp U

private lemma matSS (U : Γ →* Matrix (Fin d) (Fin d) k)
    (hU : ∀ W : Submodule k (Fin d → k),
      (∀ g x, x ∈ W → (U g).mulVec x ∈ W) →
      ∃ W' : Submodule k (Fin d → k), (∀ g x, x ∈ W' → (U g).mulVec x ∈ W') ∧ IsCompl W W') :
    IsSemisimpleModule (MonoidAlgebra k Γ) (matAct U).asModule := by
  apply (Representation.isSemisimpleRepresentation_iff_isSemisimpleModule_asModule _).mp
  constructor
  intro W
  obtain ⟨V,hV,hc⟩ := hU W.toSubmodule (fun g _ hx => W.apply_mem_toSubmodule g hx)
  refine ⟨⟨V, fun g {_} => hV g _⟩, ?_⟩
  exact ⟨disjoint_iff.mpr (Subrepresentation.toSubmodule_injective hc.inf_eq_bot),
    codisjoint_iff.mpr (Subrepresentation.toSubmodule_injective hc.sup_eq_top)⟩

private lemma matTr (U A : Γ →* Matrix (Fin d) (Fin d) k)
    (htr : ∀ g, Matrix.trace (U g) = Matrix.trace (A g)) (r : MonoidAlgebra k Γ) :
    LinearMap.trace k (matAct U).asModule (Algebra.lsmul k k (matAct U).asModule r) =
    LinearMap.trace k (matAct A).asModule (Algebra.lsmul k k (matAct A).asModule r) := by
  change LinearMap.trace k (Fin d → k) ((matAct U).asAlgebraHom r) =
    LinearMap.trace k (Fin d → k) ((matAct A).asAlgebraHom r)
  induction r using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add,hx,hy]
  | single g z =>
    simp only [Representation.asAlgebraHom_single, map_smul]
    change z • LinearMap.trace k (Fin d → k) (Matrix.toLin' (U g)) =
      z • LinearMap.trace k (Fin d → k) (Matrix.toLin' (A g))
    rw [Matrix.trace_toLin'_eq, Matrix.trace_toLin'_eq, htr]

private lemma matBridge (U A : Γ →* Matrix (Fin d) (Fin d) k)
    (e : (matAct U).asModule ≃ₗ[MonoidAlgebra k Γ] (matAct A).asModule) :
    ∃ P : Matrix (Fin d) (Fin d) k, IsUnit P ∧ ∀ g, P * U g = A g * P := by
  let f := (matAct U).asModuleEquiv.symm.trans
    ((e.restrictScalars k).trans (matAct A).asModuleEquiv)
  have hf (g : Γ) : f.toLinearMap * matAct U g = matAct A g * f.toLinearMap := by
    apply LinearMap.ext
    intro x
    change (matAct A).asModuleEquiv (e ((matAct U).asModuleEquiv.symm (matAct U g x))) =
      matAct A g ((matAct A).asModuleEquiv (e ((matAct U).asModuleEquiv.symm x)))
    rw [Representation.asModuleEquiv_symm_map_rho, map_smul,
      Representation.asModuleEquiv_map_smul, Representation.asAlgebraHom_of]
  have hunit : IsUnit f.toLinearMap :=
    ⟨⟨f.toLinearMap, f.symm.toLinearMap,
      LinearMap.ext (fun x => f.apply_symm_apply x),
      LinearMap.ext (fun x => f.symm_apply_apply x)⟩, rfl⟩
  refine ⟨LinearMap.toMatrixAlgEquiv' f.toLinearMap, hunit.map _, fun g => ?_⟩
  have ht := congrArg LinearMap.toMatrixAlgEquiv' (hf g)
  change LinearMap.toMatrixAlgEquiv' (f.toLinearMap * Matrix.toLinAlgEquiv' (U g)) =
    LinearMap.toMatrixAlgEquiv' (Matrix.toLinAlgEquiv' (A g) * f.toLinearMap) at ht
  simpa only [map_mul, LinearMap.toMatrixAlgEquiv'_toLinAlgEquiv'] using ht

lemma matrix_equiv [CharZero k]
    (trace_equiv : ∀ (k R M N : Type) [Field k] [CharZero k] [Ring R] [Algebra k R]
      [AddCommGroup M] [Module k M] [Module R M] [IsScalarTower k R M]
      [FiniteDimensional k M] [IsSemisimpleModule R M]
      [AddCommGroup N] [Module k N] [Module R N] [IsScalarTower k R N]
      [FiniteDimensional k N] [IsSemisimpleModule R N]
      (_ : ∀ r : R, LinearMap.trace k M (Algebra.lsmul k k M r) =
        LinearMap.trace k N (Algebra.lsmul k k N r)), Nonempty (M ≃ₗ[R] N))
    (U A : Γ →* Matrix (Fin d) (Fin d) k)
    (hU : ∀ W : Submodule k (Fin d → k),
      (∀ g x, x ∈ W → (U g).mulVec x ∈ W) →
      ∃ W' : Submodule k (Fin d → k), (∀ g x, x ∈ W' → (U g).mulVec x ∈ W') ∧ IsCompl W W')
    (hA : ∀ W : Submodule k (Fin d → k),
      (∀ g x, x ∈ W → (A g).mulVec x ∈ W) →
      ∃ W' : Submodule k (Fin d → k), (∀ g x, x ∈ W' → (A g).mulVec x ∈ W') ∧ IsCompl W W')
    (htr : ∀ g, Matrix.trace (U g) = Matrix.trace (A g)) :
    ∃ P : Matrix (Fin d) (Fin d) k, IsUnit P ∧ ∀ g, P * U g = A g * P := by
  let := matSS U hU
  let := matSS A hA
  obtain ⟨e⟩ := trace_equiv k (MonoidAlgebra k Γ) (matAct U).asModule
    (matAct A).asModule (matTr U A htr)
  exact matBridge U A e

end CuspidalSteps

theorem Conjectures.LanglandsBridges.V24Part7CuspidalSumWithAllMatrixTests : (by
  classical
  exact
    ∀ (k Γ J I C Y V : Type) [Field k] [CharZero k] [IsAlgClosed k]
      [TopologicalSpace k] [IsTopologicalRing k] [T2Space k]
      [Group Γ] [TopologicalSpace Γ] [CommGroup C]
      [AddCommGroup V] [Module k V] (r : ℕ)
      (δ : C →* Multiplicative (Fin r → ℤ)) (H : Subgroup C)
      (R : C →* Module.End k V) (f : V)
      (n : J → ℕ) (F : Y → Γ)
      (U : ∀ j, Γ →* Matrix (Fin (n j)) (Fin (n j)) k)
      (A : ∀ i : I, ∀ j, Γ →* Matrix (Fin (n j)) (Fin (n j)) k)
      (B : I → Submodule k V) (T : Y → J → ℕ → Module.End k V),
      let fin := fun D : Subgroup C =>
        ∃ m : ℕ, 0 < m ∧ ∀ a : Fin r → ℤ,
          ∃ z ∈ D, (δ z).toAdd = m • a
      let lattice := fun D : Subgroup C =>
        fin D ∧ Set.InjOn δ (D : Set C)
      let prop := fun (d : ℕ) (t : Γ →* Matrix (Fin d) (Fin d) k) =>
        let stable := fun W : Submodule k (Fin d → k) =>
          ∀ g x, x ∈ W → (t g).mulVec x ∈ W
        Continuous t ∧ ∀ W, stable W → ∃ W', stable W' ∧ IsCompl W W'
      let coef := fun (d : ℕ) (t : Γ →* Matrix (Fin d) (Fin d) k) y a =>
        (t (F y)).charpoly.coeff a
      let cmp := fun i => ∀ j, ∃ P : Matrix (Fin (n j)) (Fin (n j)) k,
        IsUnit P ∧ ∀ g, P * U j g = A i j g * P
      fin H → (∀ z ∈ H, R z f = f) → f ≠ 0 →
      Dense {x : Γ | ∃ (y : Y) (g : Γ), x = g * F y * g⁻¹} →
      (∀ j, prop (n j) (U j)) → (∀ i j, prop (n j) (A i j)) →
      (∀ y j a, a ≤ n j → ∃ m : ℕ, 0 < m ∧
        ((T y j a - coef (n j) (U j) y a • (1 : Module.End k V)) ^ m) f = 0) →
      (∀ D, lattice D → (∀ z ∈ D, R z f = f) →
        ∃ (S : Finset I) (p : I → Module.End k V),
          f = ∑ i ∈ S, p i f ∧
          ∀ i ∈ S, p i f ∈ B i ∧
            ∀ y j a, a ≤ n j →
              Commute (p i) (T y j a) ∧
              T y j a (p i f) = coef (n j) (A i j) y a • p i f) →
      (∃ D, D ≤ H ∧ lattice D) ∧
        ∃ (S : Finset I) (x : I → V), S.Nonempty ∧
          f = ∑ i ∈ S, x i ∧ ∀ i ∈ S, x i ≠ 0 ∧ x i ∈ B i ∧ cmp i) := by
  classical
  intro k Γ J I C Y V _ _ _ _ _ _ _ _ _ _ _ r δ H R f n F U A B T
    fin lattice prop coef cmp hf hfix hn hd hu ha hnil hsp
  obtain ⟨D,hDH,hD⟩ := CuspidalSteps.sublattice r δ H hf
  refine ⟨⟨D,hDH,hD⟩, ?_⟩
  obtain ⟨S,p,hs,hp⟩ := hsp D hD (fun z hz => hfix z (hDH hz))
  let W := S.filter (fun i => p i f ≠ 0)
  have he : f = ∑ i ∈ W, p i f := by
    refine hs.trans ?_
    exact (Finset.sum_subset (Finset.filter_subset _ _) (by
      intro i hi h
      exact not_not.mp (fun h' => h (Finset.mem_filter.mpr ⟨hi,h'⟩)))).symm
  have hw : W.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty.mp h, Finset.sum_empty] at he
    exact hn he
  refine ⟨W,fun i => p i f, hw, he, ?_⟩
  intro i hi
  obtain ⟨hsi,hne⟩ := Finset.mem_filter.mp hi
  obtain ⟨hb,hc⟩ := hp i hsi
  refine ⟨hne,hb,?_⟩
  intro j
  apply CuspidalSteps.matrix_equiv CuspidalSteps.trace_equiv _ _ (hu j).2 (ha i j).2
  apply CuspidalSteps.traces _ _ F (hu j).1 (ha i j).1 hd
  intro y a h
  obtain ⟨hcomm, hval⟩ := hc y j a h
  exact CuspidalSteps.eigen f (p i) (T y j a) _ _ (hnil y j a h) hcomm hval hne
