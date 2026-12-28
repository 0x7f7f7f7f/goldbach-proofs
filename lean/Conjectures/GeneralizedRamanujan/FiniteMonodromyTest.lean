import Mathlib
import Conjectures.GeneralizedRamanujan.OpenWeilParameterComparison.LocalWD
import Conjectures.GeneralizedRamanujan.TangentLinearSpace

theorem Conjectures.GeneralizedRamanujan.FiniteMonodromyTest : (by
  classical
  exact ∀ (W V : Type) [Group W] [TopologicalSpace W] [NormedAddCommGroup V] [NormedSpace ℂ V]
    [FiniteDimensional ℂ V] (D : ResearchSupport.Defs.Ramanujan.C3.WeilFrame W) (B : ResearchSupport.Defs.Ramanujan.C3.DualFrame W V) (P : ResearchSupport.Defs.Ramanujan.C3.LocalWD D B),
    let I := ResearchSupport.Defs.Ramanujan.Integration.inertiaImage P.r D.degree.ker
    Finite I ∧ ∃ s : Finset (Module.End ℂ V),
      (∀ X, (ResearchSupport.Defs.Ramanujan.Integration.Tangent B.J X ∧ ∀ w, ResearchSupport.Defs.Ramanujan.Integration.conjMap (P.r w).val X = (D.half w : ℂ)^2 • X) ↔
        X ∈ Submodule.span ℂ (s : Set (Module.End ℂ V))) ∧
      ((∀ X : Module.End ℂ V, ResearchSupport.Defs.Ramanujan.Integration.Tangent B.J X →
        (∀ w, ResearchSupport.Defs.Ramanujan.Integration.conjMap (P.r w).val X = (D.half w : ℂ)^2 • X) →
        ∃ Y, ResearchSupport.Defs.Ramanujan.Integration.Tangent B.J Y ∧ (∀ w, Commute (P.r w).val.val Y) ∧ Y * P.N - P.N * Y = X) ↔
      ∀ X ∈ s, ∃ Y, ResearchSupport.Defs.Ramanujan.Integration.Tangent B.J Y ∧ Commute (P.r D.frob).val.val Y ∧
        (∀ a : I, Commute a.val.val.val Y) ∧ Y * P.N - P.N * Y = X)) := by
  classical
  open ResearchSupport.Defs.Ramanujan.Integration in
    intro W V _ _ _ _ _ D B P I
    obtain ⟨T,ht⟩ := Conjectures.GeneralizedRamanujan.TangentLinearSpace _ B.J
    have ht' (X) : X ∈ T ↔ Tangent B.J X := ht X
    let U : Submodule ℂ (Module.End ℂ V) := T ⊓ ⨅ w : W,
      LinearMap.ker (conjMap (P.r w).val - (D.half w : ℂ)^2 • LinearMap.id)
    obtain ⟨s,hs⟩ := IsNoetherian.noetherian U
    refine ⟨P.inertiaFinite,s,?_,?_⟩
    · intro X
      rw [hs]
      simp only [U,Submodule.mem_inf,Submodule.mem_iInf,LinearMap.mem_ker,
        LinearMap.sub_apply,LinearMap.smul_apply,LinearMap.id_apply,sub_eq_zero,ht']
    constructor
    · intro h X hx
      have hu : X ∈ U := hs ▸ (Submodule.subset_span (R := ℂ) (s := (s : Set (Module.End ℂ V))) hx)
      simp only [U,Submodule.mem_inf,Submodule.mem_iInf,LinearMap.mem_ker,
        LinearMap.sub_apply,LinearMap.smul_apply,LinearMap.id_apply,sub_eq_zero,ht'] at hu
      obtain ⟨Y,hy,hc,he⟩ := h X hu.1 hu.2
      refine ⟨Y,hy,hc _,?_,he⟩
      rintro ⟨a,⟨w,rfl⟩⟩
      exact hc w.val
    · intro h X hx hw
      have hu : X ∈ Submodule.span ℂ (s : Set (Module.End ℂ V)) := by
        rw [hs]
        simp only [U,Submodule.mem_inf,Submodule.mem_iInf,LinearMap.mem_ker,
          LinearMap.sub_apply,LinearMap.smul_apply,LinearMap.id_apply,sub_eq_zero,ht']
        exact ⟨hx,hw⟩
      clear hx hw
      induction hu using Submodule.span_induction with
      | mem X hx =>
        obtain ⟨Y,hy,hf,hi,he⟩ := h X hx
        refine ⟨Y,hy,?_,he⟩
        intro w
        let n := (D.degree w).toAdd
        have hd : D.degree (D.frob ^ n) = D.degree w := by
          rw [map_zpow]
          apply Multiplicative.toAdd.injective
          simp [D.degree_frob,n]
        have hk : (D.frob ^ n)⁻¹ * w ∈ D.degree.ker := by
          rw [MonoidHom.mem_ker,map_mul,map_inv,hd,inv_mul_cancel]
        have ha : Commute (P.r ((D.frob ^ n)⁻¹ * w)).val.val Y :=
          hi ⟨_,⟨⟨_,hk⟩,rfl⟩⟩
        have hb : Commute (P.r (D.frob ^ n)).val.val Y := by
          rw [map_zpow]
          exact hf.units_zpow_left n
        have hh := hb.mul_left ha
        rw [← inv_mul_cancel_left (D.frob ^ n)⁻¹ w, inv_inv, map_mul]
        exact hh
      | zero =>
        refine ⟨0,(ht' _).mp T.zero_mem,fun w => Commute.zero_right _,by simp⟩
      | add X Z _ _ h1 h2 =>
        obtain ⟨Y,hy,cy,ey⟩ := h1
        obtain ⟨A,ha,ca,ea⟩ := h2
        refine ⟨Y+A,(ht' _).mp (T.add_mem ((ht' _).mpr hy) ((ht' _).mpr ha)),
          fun w => (cy w).add_right (ca w),?_⟩
        rw [add_mul,mul_add,← ey,← ea]
        abel
      | smul a X _ h1 =>
        obtain ⟨Y,hy,cy,ey⟩ := h1
        refine ⟨a • Y,(ht' _).mp (T.smul_mem _ ((ht' _).mpr hy)),?_,?_⟩
        · intro w
          show _ * (a • Y) = (a • Y) * _
          rw [mul_smul_comm,smul_mul_assoc,(cy w).eq]
        · rw [smul_mul_assoc,mul_smul_comm,← smul_sub,ey]
