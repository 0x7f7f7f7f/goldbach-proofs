import Mathlib

section
namespace Params69

variable {B : Type} [CommRing B] [Algebra ℂ B] [Algebra.FiniteType ℂ B]
  {A : Type} [Ring A] [Algebra ℂ A] [Algebra B A] [IsScalarTower ℂ B A]
  {M : Type} [AddCommGroup M] [Module ℂ M] [Module B M] [Module A M]
  [IsScalarTower ℂ B M] [IsScalarTower B A M] [IsScalarTower ℂ A M]
  [IsNoetherian A M]

theorem finite_thickening (J I : Ideal B) (hi : I.IsMaximal) (hle : I ≤ J.radical)
    (hj : J.radical ≠ ⊤) : FiniteDimensional ℂ (B ⧸ J) := by
  have hji : J ≤ I := Ideal.le_radical.trans (hi.eq_of_le hj hle).ge
  let := Ideal.Quotient.field I
  let := finite_of_finite_type_of_isJacobsonRing ℂ (B ⧸ I)
  let := Algebra.FiniteType.isNoetherianRing ℂ (B ⧸ J)
  refine Module.finite_of_surjective_of_ker_le_nilradical (Ideal.Quotient.factorₐ ℂ hji)
    (Ideal.Quotient.factor_surjective hji) ?_ (IsNoetherian.noetherian _)
  intro x hx
  obtain ⟨b,rfl⟩ := Ideal.Quotient.mk_surjective x
  have hb : b ∈ I := Ideal.Quotient.eq_zero_iff_mem.mp hx
  obtain ⟨n,hn⟩ := hle hb
  refine mem_nilradical.mpr ⟨n,?_⟩
  rw [← map_pow,Ideal.Quotient.eq_zero_iff_mem]
  exact hn

theorem essential_quotient (A : Type) [Ring A] {M : Type} [AddCommGroup M]
    [Module A M] [IsNoetherian A M] (v : M) (hv : v ≠ 0) :
    ∃ L : Submodule A M, L.mkQ v ≠ 0 ∧
      ∀ S : Submodule A (M ⧸ L), S ≠ ⊥ → L.mkQ v ∈ S := by
  obtain ⟨L,hl,hm⟩ := set_has_maximal_iff_noetherian.mpr
    (inferInstance : IsNoetherian A M) {L | v ∉ L} ⟨⊥,hv⟩
  refine ⟨L,fun h => hl ((Submodule.Quotient.mk_eq_zero L).mp h),?_⟩
  intro S hs
  by_contra hn
  apply hm (S.comap L.mkQ) hn
  refine lt_of_le_of_ne (fun x hx => ?_) ?_
  · change L.mkQ x ∈ S
    rw [Submodule.mkQ_apply,(Submodule.Quotient.mk_eq_zero L).mpr hx]
    exact S.zero_mem
  · intro he
    apply hs
    apply (Submodule.eq_bot_iff S).mpr
    intro x hx
    obtain ⟨y,rfl⟩ := L.mkQ_surjective x
    exact (Submodule.Quotient.mk_eq_zero L).mpr (he.ge hx)

theorem annihilator_radical (A : Type) [Ring A] {B : Type} [CommRing B] [Algebra B A]
    {M : Type} [AddCommGroup M] [Module A M] [Module B M] [IsScalarTower B A M]
    [IsNoetherian A M] (v : M) (hv : v ≠ 0)
    (hess : ∀ S : Submodule A M, S ≠ ⊥ → v ∈ S) (b : B) (hb : b • v = 0) :
    b ∈ (Module.annihilator B M).radical := by
  let : SMulCommClass A B M := ⟨fun a t x => by
    rw [← IsScalarTower.algebraMap_smul A t x,
      ← IsScalarTower.algebraMap_smul A t (a • x),← mul_smul,← mul_smul,Algebra.commutes]⟩
  let f := algebraMap B (Module.End A M) b
  obtain ⟨n,hn,hd⟩ := ((Filter.eventually_ge_atTop 1).and
    f.eventually_disjoint_ker_pow_range_pow).exists
  have hk : v ∈ LinearMap.ker (f ^ n) := by
    change (f ^ n) v = 0
    obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
    rw [pow_succ,mul_apply_eq_comp,show f v = 0 from hb,map_zero]
  have hr : LinearMap.range (f ^ n) = ⊥ := by
    by_contra h
    exact hv (Submodule.disjoint_def.mp hd v hk (hess _ h))
  refine ⟨n,Module.mem_annihilator.mpr fun x => ?_⟩
  rw [← Module.algebraMap_end_apply B A M,map_pow]
  exact (Submodule.eq_bot_iff _).mp hr _ ⟨x,rfl⟩

theorem annihilator_radical_of_not_top (A : Type) [Ring A] {B : Type} [CommRing B] [Algebra B A]
    {M : Type} [AddCommGroup M] [Module A M] [Module B M] [IsScalarTower B A M]
    [IsNoetherian A M] (v : M) (hv : v ≠ 0)
    (hess : ∀ S : Submodule A M, S ≠ ⊥ → v ∈ S) (I : Ideal B)
    (hI : I • (⊤ : Submodule B ↥(Submodule.span A {v})) ≠ ⊤) :
    I ≤ (Module.annihilator B M).radical := by
  intro b hb
  apply annihilator_radical A v hv hess b
  by_contra hne
  have hn : Submodule.span A {b • v} ≠ ⊥ :=
    fun h => hne ((Submodule.eq_bot_iff _).mp h _ (Submodule.mem_span_singleton_self _))
  obtain ⟨a,ha⟩ := Submodule.mem_span_singleton.mp (hess _ hn)
  apply hI
  refine Submodule.eq_top_iff'.mpr fun x => ?_
  obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp x.property
  let w : ↥(Submodule.span A {v}) := ⟨(c*a) • v,Submodule.mem_span_singleton.mpr ⟨_,rfl⟩⟩
  have he : b • w = x := by
    apply Subtype.ext
    change b • ((c*a) • v) = x.val
    rw [← IsScalarTower.algebraMap_smul A,← mul_smul,Algebra.commutes,mul_smul,
      IsScalarTower.algebraMap_smul,mul_smul,ha,hc]
  rw [← he]
  exact Submodule.smul_mem_smul hb Submodule.mem_top

omit [Algebra ℂ B] [Algebra.FiniteType ℂ B] in
theorem part_eq (I : Ideal B) (M : Type) [AddCommGroup M] [Module B M] :
    Submodule.span B {z : M | ∃ b : B, b ∈ I ∧ ∃ w : M, z = b • w}
      = I • (⊤ : Submodule B M) := by
  apply le_antisymm
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨b,hb,w,rfl⟩
    exact Submodule.smul_mem_smul hb Submodule.mem_top
  · exact Submodule.smul_le.mpr fun b hb w _ => Submodule.subset_span ⟨b,hb,w,rfl⟩

end Params69
end

section
noncomputable section

namespace Params69

private theorem center_surj (C : Type) [Field C] [Algebra ℂ C]
    (hr : Module.rank ℂ C < Cardinal.mk ℂ) :
    Function.Surjective (algebraMap ℂ C) := by
  have : Algebra.IsIntegral ℂ C := by
    constructor
    intro x
    apply IsAlgebraic.isIntegral
    by_contra hx
    exact hr.not_ge (Transcendental.linearIndependent_sub_inv hx).cardinal_le_rank
  exact IsAlgClosed.algebraMap_bijective_of_isIntegral.2

private theorem simple_max (B : Type) [CommRing B] [Algebra ℂ B]
    (A : Type) [Ring A] [Algebra ℂ A] [Algebra B A] [IsScalarTower ℂ B A]
    (V : Type) [AddCommGroup V] [Module ℂ V] [Module B V] [Module A V]
    [IsScalarTower ℂ B V] [IsScalarTower B A V] [IsScalarTower ℂ A V] [IsSimpleModule A V]
    (hr : Module.rank ℂ V < Cardinal.mk ℂ) :
    ∃ I : Ideal B, I.IsMaximal ∧ ∀ b ∈ I, ∀ x : V, b • x = 0 := by
  classical
  let C := Subalgebra.center ℂ (Module.End A V)
  let _ : Field (Subalgebra.center ℂ (Module.End A V)) := inferInstanceAs (Field (Subring.center (Module.End A V)))
  have := IsSimpleModule.nontrivial A V
  obtain ⟨v,hv⟩ := exists_ne (0 : V)
  let ev : C →ₗ[ℂ] V := {
    toFun := fun c => c.val v
    map_add' := by intros; rfl
    map_smul' := by intros; rfl
  }
  have inj : Function.Injective ev := by
    apply (injective_iff_map_eq_zero ev).mpr
    intro c hc
    by_contra h
    have hn : c.val ≠ 0 := fun h0 => h (Subtype.ext h0)
    apply hv
    exact LinearMap.injective_of_ne_zero hn (hc.trans (map_zero c.val).symm)
  have hs := center_surj C (lt_of_le_of_lt (LinearMap.rank_le_of_injective ev inj) hr)
  let f : B →+* C := (algebraMap B (Module.End A V)).codRestrict C.toSubring
    (fun b => Set.algebraMap_mem_center b)
  have hf : Function.Surjective f := by
    intro c
    obtain ⟨z,rfl⟩ := hs c
    refine ⟨algebraMap ℂ B z,Subtype.ext ?_⟩
    apply LinearMap.ext
    intro x
    change (algebraMap ℂ B z) • x = z • x
    exact IsScalarTower.algebraMap_smul B z x
  refine ⟨RingHom.ker f,RingHom.ker_isMaximal_of_surjective f hf,?_⟩
  intro b hb x
  have h0 := congrArg (fun c : C => c.val x) (RingHom.mem_ker.mp hb)
  exact h0

theorem exists_max (B : Type) [CommRing B] [Algebra ℂ B] [Algebra.FiniteType ℂ B]
    (A : Type) [Ring A] [Algebra ℂ A] [Algebra B A] [IsScalarTower ℂ B A]
    (M : Type) [AddCommGroup M] [Module ℂ M] [Module B M] [Module A M]
    [IsScalarTower ℂ B M] [IsScalarTower B A M] [IsScalarTower ℂ A M]
    [IsNoetherian A M] [Nontrivial M] (hr : Module.rank ℂ M < Cardinal.mk ℂ) :
    ∃ I : Ideal B, I.IsMaximal ∧ I • (⊤ : Submodule B M) ≠ ⊤ := by
  obtain ⟨S,hS⟩ := IsCoatomic.exists_coatom (Submodule A M)
  have : IsSimpleModule A (M ⧸ S) := isSimpleModule_iff_isCoatom.mpr hS
  have hq : Module.rank ℂ (M ⧸ S) < Cardinal.mk ℂ :=
    lt_of_le_of_lt ((S.mkQ.restrictScalars ℂ).rank_le_of_surjective S.mkQ_surjective) hr
  obtain ⟨I,hI,hi⟩ := simple_max B A (M ⧸ S) hq
  refine ⟨I,hI,?_⟩
  have hle : I • (⊤ : Submodule B M) ≤ S.restrictScalars B := by
    apply Submodule.smul_le.mpr
    intro b hb x _
    change b • x ∈ S
    rw [← Submodule.Quotient.mk_eq_zero]
    exact hi b hb (S.mkQ x)
  intro he
  rw [he] at hle
  exact hS.1 (top_unique fun x _ => hle (Submodule.mem_top (R := B) (x := x)))

end Params69



end
end

theorem Conjectures.LanglandsBridges.V217Part7FiniteParameterQuotientDetection : (by
  classical
  exact
    ∀ (B : Type) [CommRing B] [Algebra ℂ B] [Algebra.FiniteType ℂ B]
      (A : Type) [Ring A] [Algebra ℂ A] [Algebra B A] [IsScalarTower ℂ B A]
      (M : Type) [AddCommGroup M] [Module ℂ M] [Module B M] [Module A M]
      [IsScalarTower ℂ B M] [IsScalarTower B A M] [IsScalarTower ℂ A M]
      [IsNoetherian A M],
      Module.rank ℂ M < Cardinal.mk ℂ →
      let part := fun I : Ideal B =>
        Submodule.span B {z : M | ∃ b : B, b ∈ I ∧ ∃ w : M, z = b • w}
      (∀ v : M, v ≠ 0 →
        ∃ I : Ideal B, FiniteDimensional ℂ (B ⧸ I) ∧ v ∉ part I) ∧
      ((∀ I : Ideal B, I.IsMaximal → part I = ⊤) → Subsingleton M)) := by
  classical
  intro B _ _ _ A _ _ _ _ M _ _ _ _ _ _ _ _ hr
  dsimp only
  constructor
  · intro v hv
    obtain ⟨L,hl,he⟩ := Params69.essential_quotient A v hv
    let S : Submodule A (M ⧸ L) := Submodule.span A {L.mkQ v}
    have hs : Nontrivial ↥S := Submodule.nontrivial_iff_ne_bot.mpr
      (fun h => hl ((Submodule.eq_bot_iff _).mp h _ (Submodule.mem_span_singleton_self _)))
    have hrs : Module.rank ℂ ↥S < Cardinal.mk ℂ :=
      ((S.subtype.restrictScalars ℂ).rank_le_of_injective S.subtype_injective).trans_lt
        (((L.mkQ.restrictScalars ℂ).rank_le_of_surjective L.mkQ_surjective).trans_lt hr)
    obtain ⟨I,hi,hn⟩ := Params69.exists_max B A ↥S hrs
    let J := Module.annihilator B (M ⧸ L)
    have hj : J.radical ≠ ⊤ := by
      intro h
      have h1 : (1 : B) ∈ J.radical := h.symm ▸ Submodule.mem_top
      obtain ⟨n,hn⟩ := h1
      rw [one_pow] at hn
      exact hl ((one_smul B _).symm.trans (Module.mem_annihilator.mp hn (L.mkQ v)))
    refine ⟨J,Params69.finite_thickening J I hi
      (Params69.annihilator_radical_of_not_top A _ hl he I hn) hj,?_⟩
    rw [Params69.part_eq]
    have hle : J • (⊤ : Submodule B M) ≤ L.restrictScalars B := by
      apply Submodule.smul_le.mpr
      intro b hb w _
      exact (Submodule.Quotient.mk_eq_zero L).mp (Module.mem_annihilator.mp hb (L.mkQ w))
    exact fun h => hl ((Submodule.Quotient.mk_eq_zero L).mpr (hle h))
  · intro h
    by_contra! hn
    obtain ⟨I,hi,ht⟩ := Params69.exists_max B A M hr
    exact ht ((Params69.part_eq I M).symm.trans (h I hi))
