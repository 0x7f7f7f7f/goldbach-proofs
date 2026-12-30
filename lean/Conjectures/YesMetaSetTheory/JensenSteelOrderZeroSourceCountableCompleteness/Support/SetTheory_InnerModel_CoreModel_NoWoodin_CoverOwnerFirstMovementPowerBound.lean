import Conjectures.YesMetaSetTheory.JensenSteelOrderZeroSourceCountableCompleteness.Support.SetTheory_InnerModel_CoreModel_NoWoodin_CoverOwnerFirstDisagreementCriticalRank
import Conjectures.YesMetaSetTheory.JensenSteelOrderZeroSourceCountableCompleteness.Support.SetTheory_InnerModel_CoreModel_NoWoodin_CoverOwnerFirstDisagreementRankNumberings
import Conjectures.YesMetaSetTheory.JensenSteelOrderZeroSourceCountableCompleteness.Support.SetTheory_InnerModel_CoreModel_NoWoodin_CoverOwnerRelativePowersetLocalEnumeration

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal FilterZF

universe u
variable {M : Structure.{u}} (V : M.Models ZFC)

theoremₛ js_cover_critical_power_injection_of_enumeration_l
    {ω μ K W R P β b : M.Domain}
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω μ K W R)
    (hμord : M.IsOrdinal μ) (hPW : M.mem P W)
    (hβμ : M.mem β μ) (hbW : M.mem b W)
    (number : Fn0_d β P b) (onto : M.IsSetSurjectiveOnto (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) b β P) :
    ∃ g, M.mem g W ∧ M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) g P μ := by
  obtain_dep ⟨c, model⟩ := source.code
  have hβW : M.mem β W := source.transitive μ source.cardinal_mem β hβμ
  let ρ : Env M 3 := ⟨Fin.cases b (Fin.cases β (fun _ => μ)), fun _ => μ⟩
  let φ : BinarySchema 3 := { code := closedₛ (.conj
    (.mem .newest (.bound 3)) (rd_entry0_m .newest (.bound 1) (.bound 2))) }
  have sat x y : φ.denote ρ x y ↔ M.mem y β ∧ Rd_entry_d y x b := by
    simp only [φ, schema_eval, Formula.satisfies_conj_iff,
      Formula.satisfies_mem_iff, rd_entry0_sat_l (ZFC.models_zf_l V).1]
    rfl
  have total : ∀ x, M.mem x P → ∃ y, M.mem y μ ∧ φ.denote ρ x y := by
    intro x hx
    obtain_dep ⟨y, hyβ, hyx⟩ := onto x hx
    exact ⟨y, hμord.transitive β hβμ y hyβ, (sat x y).mpr ⟨hyβ, hyx⟩⟩
  obtain_dep ⟨g, hgW, hgn, select⟩ :=
    sc_uniform_source_l (ZFC.models_zf_l V) source.omega source.transitive model source.theory φ
      (by
        simp only [schema_read, φ]
        exact .conj (.mem ..) (rd_entry0_delta_l ..))
      ρ (Fin.cases hbW (Fin.cases hβW (fun _ => source.cardinal_mem)))
      hPW source.cardinal_mem total
  have numbered := fn0_function_l (ZF.modelsKP (ZFC.models_zf_l V)) number
  refine ⟨g, hgW, ⟨fn0_function_l (ZF.modelsKP (ZFC.models_zf_l V)) hgn, ?_⟩⟩
  intro x z y hxy hzy
  have hx := (sat x y).mp (select x y hxy)
  have hz := (sat z y).mp (select z y hzy)
  exact numbered.1.2 y x z hx.2 hz.2

theoremₛ js_owner_relative_power_default_enumeration_at_l
    {ω μ K W R δ α U γ e A empty : M.Domain}
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω μ K W R)
    (hU : M.mem U W) (rankU : Vr_d W α U)
    (hγW : M.mem γ W) (heW : M.mem e W)
    (numbered : M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) e γ U)
    (hAU : M.mem A U) (power : Source_d W δ A) (emptyA : M.mem empty A) :
    ∃ b, M.mem A W ∧ Source_d U δ A ∧ M.mem b W ∧
      M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) b γ A ∧ M.IsSetSurjectiveOnto (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) b γ A := by
  obtain_dep ⟨c, model⟩ := source.code
  have hUW : M.TransitiveSet U := rankU.transitive_l source.transitive hU
  have hAU_sub : M.MemberSubset A U := fun C hC => hUW A hAU C hC
  have hAW : M.mem A W := source.transitive U hU A hAU
  have hemptyW : M.mem empty W := source.transitive A hAW empty emptyA
  have layerPower : Source_d U δ A := by
    intro C
    constructor
    · intro hC
      exact ⟨hAU_sub C hC, ((power C).mp hC).2⟩
    · rintro ⟨hCU, hCδ⟩
      exact (power C).mpr ⟨source.transitive U hU C hCU, hCδ⟩
  let ρ : Env M 4 :=
    ⟨Fin.cases e (Fin.cases U (Fin.cases A (fun _ => empty))), fun _ => A⟩
  let φ : BinarySchema 4 := { code := closedₛ (Formula.existsMem (.bound 3)
    (.conj (rd_entry0_m (.bound 2) .newest (.bound 3))
      (.disj (Formula.extensionalEq .newest (.bound 1))
        (.conj (Formula.extensionalEq (.bound 1) (.bound 6))
          (.neg (.mem .newest (.bound 5))))))) }
  have sat x y : φ.denote ρ x y ↔ ∃ p, M.mem p U ∧ Rd_entry_d x p e ∧
      (p = y ∨ (y = empty ∧ ¬ M.mem p A)) := by
    simp only [φ, schema_eval, Formula.satisfies_existsMem_iff,
      Formula.satisfies_conj_iff, Formula.satisfies_disj_iff,
      Formula.satisfies_extensionalEq_iff_eq (ZFC.models_zf_l V).1, Formula.satisfies_neg_iff,
      Formula.satisfies_mem_iff, rd_entry0_sat_l (ZFC.models_zf_l V).1]
    rfl
  have total : ∀ x, M.mem x γ → ∃ y, M.mem y A ∧ φ.denote ρ x y := by
    intro x hx
    obtain_dep ⟨p, hpU, hxp⟩ := numbered.1.1.2.2 x hx
    by_cases hpA : M.mem p A
    · exact ⟨p, hpA, (sat x p).mpr ⟨p, hpU, hxp, Or.inl rfl⟩⟩
    · exact ⟨empty, emptyA, (sat x empty).mpr ⟨p, hpU, hxp, Or.inr ⟨rfl, hpA⟩⟩⟩
  obtain_dep ⟨b, hbW, hbn, select⟩ :=
    sc_uniform_source_l (ZFC.models_zf_l V) source.omega source.transitive model source.theory φ
      (by
        simp only [schema_read, φ]
        exact .existsMem _ (.conj (rd_entry0_delta_l ..)
          (.disj (.atom ..) (.conj (.atom ..) (.neg (.mem ..))))))
      ρ (Fin.cases heW (Fin.cases hU (Fin.cases hAW (fun _ => hemptyW))))
      hγW hAW total
  have unique : ∀ x y z, M.mem y A → M.mem z A →
      φ.denote ρ x y → φ.denote ρ x z → y = z := by
    intro x y z hyA hzA hy hz
    obtain_dep ⟨p, _, hxp, hp⟩ := (sat x y).mp hy
    obtain_dep ⟨q, _, hxq, hq⟩ := (sat x z).mp hz
    have hpq : p = q := numbered.1.1.1.2 x p q hxp hxq
    subst q
    rcases hp with hpy | ⟨hyempty, hnot⟩
    · rcases hq with hqz | ⟨_, hnot⟩
      · exact hpy.symm.trans hqz
      · exact (hnot (hpy.symm ▸ hyA)).elim
    · rcases hq with hqz | ⟨hzempty, _⟩
      · exact (hnot (hqz.symm ▸ hzA)).elim
      · exact hyempty.trans hzempty.symm
  have onto : M.IsSetSurjectiveOnto (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) b γ A := by
    intro C hCA
    obtain_dep ⟨i, hiγ, hiC⟩ := numbered.2 C (hAU_sub C hCA)
    obtain_dep ⟨y, hyA, hiy⟩ := hbn.2.1 i hiγ
    have hsatC := (sat i C).mpr ⟨C, hAU_sub C hCA, hiC, Or.inl rfl⟩
    have hyC : y = C := unique i y C hyA hCA (select i y hiy) hsatC
    exact ⟨i, hiγ, hyC ▸ hiy⟩
  exact ⟨b, hAW, layerPower, hbW, fn0_function_l (ZF.modelsKP (ZFC.models_zf_l V)) hbn, onto⟩

theoremₛ js_cover_critical_no_lower_power_surjection_l
    {ω μ K W R c d Y S j χ δ P β b e : M.Domain}
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω μ K W R)
    (sourceModel : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) c W R) (target : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) d Y S) (ty : M.TransitiveSet Y)
    (compare : Smap_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω c d W Y j)
    (critical : Wd_crit_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) W j μ χ)
    (hδμ : M.mem δ μ) (hβμ : M.mem β μ)
    (hPW : M.mem P W) (power : Source_d W δ P)
    (hbW : M.mem b W) (number : Fn0_d β P b)
    (onto : M.IsSetSurjectiveOnto (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) b β P)
    (heW : M.mem e W) (surjective : Fn0_d P μ e)
    (ontoCritical : M.IsSetSurjectiveOnto (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) e P μ) : False := by
  obtain_dep ⟨_, _, hPj, _, _⟩ := compare.enumerated_power_fixed_l (ZFC.models_zf_l V) source.omega
    source.transitive ty sourceModel target
    (critical.fixed δ hδμ)
    (fun x hx => critical.fixed x (critical.ordinal.transitive δ hδμ x hx))
    (critical.fixed β hβμ)
    (fun i hi => critical.fixed i (critical.ordinal.transitive β hβμ i hi))
    hPW power hbW number onto
  have point (C : M.Domain) (hC : M.mem C P) : Rd_entry_d C C j := by
    obtain_dep ⟨hCW, hCδ⟩ := (power C).mp hC
    exact compare.fixed_subset_l (ZFC.models_zf_l V) source.omega source.transitive ty sourceModel target
      (critical.fixed δ hδμ)
      (fun x hx => critical.fixed x (critical.ordinal.transitive δ hδμ x hx))
      hCW hCδ
  have hEj : Rd_entry_d e e j :=
    compare.fixed_function_l (ZFC.models_zf_l V) source.omega source.transitive ty sourceModel target
      hPj point source.cardinal_mem heW surjective
      (fun x y hxy => critical.fixed y ((surjective.bound_l hxy).2))
  let φ : Formula 1 3 := .forallMem (.bound 1)
    (.existsMem (.bound 3) (rd_entry0_m .newest (.bound 1) (.bound 2)))
  let ρ (A f : M.Domain) : Env M 3 :=
    ⟨Fin.cases f (Fin.cases A (fun _ => P)), fun _ => P⟩
  have readρ : Formula.satisfies (ρ μ e) φ ↔
      ∀ y, M.mem y μ → ∃ x, M.mem x P ∧ Rd_entry_d x y e := by
    simp only [schema_read, φ, Formula.satisfies_forallMem_iff,
      Formula.satisfies_existsMem_iff, rd_entry0_sat_l (ZFC.models_zf_l V).1] <;> rfl
  have readη : Formula.satisfies (ρ χ e) φ ↔
      ∀ y, M.mem y χ → ∃ x, M.mem x P ∧ Rd_entry_d x y e := by
    simp only [schema_read, φ, Formula.satisfies_forallMem_iff,
      Formula.satisfies_existsMem_iff, rd_entry0_sat_l (ZFC.models_zf_l V).1] <;> rfl
  have transfer := smap_delta_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (ZFC.models_zf_l V) source.omega source.transitive ty sourceModel target
    compare φ (by dsimp only [φ]; decide)
    (.forallMem _ (.existsMem _ (rd_entry0_delta_l ..)))
    (ρ μ e) (ρ χ e)
    (Fin.cases hEj (Fin.cases critical.image (fun _ => hPj)))
  have targetOnto := (readη).mp (transfer.mp ((readρ).mpr ontoCritical))
  have hμχ : M.mem μ χ := by
    have le := compare.ordinal_le_l (ZFC.models_zf_l V) source.omega source.transitive ty sourceModel target
      critical.image critical.ordinal
    rcases KP.ordinal_trichotomy_l (ZF.modelsKP (ZFC.models_zf_l V)) critical.ordinal critical.ordinal_image with eq | lt | gt
    · exact (critical.moved eq).elim
    · exact lt
    · exact (KP.mem_irrefl_d (ZF.modelsKP (ZFC.models_zf_l V)) χ (le χ gt)).elim
  obtain_dep ⟨x, _, hxμ⟩ := targetOnto μ hμχ
  exact KP.mem_irrefl_d (ZF.modelsKP (ZFC.models_zf_l V)) μ ((surjective.bound_l hxμ).2)

theoremₛ js_cover_critical_numbered_power_no_surjection_l
    {ω μ K W R c d Y S j χ δ α U γ e A empty f : M.Domain}
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω μ K W R)
    (sourceModel : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) c W R) (target : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) d Y S) (ty : M.TransitiveSet Y)
    (compare : Smap_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω c d W Y j)
    (critical : Wd_crit_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) W j μ χ)
    (hδμ : M.mem δ μ) (hγμ : M.mem γ μ)
    (hU : M.mem U W) (rankU : Vr_d W α U)
    (hγW : M.mem γ W) (heW : M.mem e W)
    (numbered : M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) e γ U)
    (hAU : M.mem A U) (power : Source_d W δ A) (emptyA : M.mem empty A)
    (hfW : M.mem f W) (surjective : Fn0_d A μ f)
    (ontoCritical : M.IsSetSurjectiveOnto (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) f A μ) : False := by
  obtain_dep ⟨b, hAW, _, hbW, number, onto⟩ :=
    js_owner_relative_power_default_enumeration_at_l V source hU rankU hγW heW
      numbered hAU power emptyA
  exact js_cover_critical_no_lower_power_surjection_l V source sourceModel target ty compare critical
    hδμ hγμ hAW power hbW (fn0_of_function_l (ZF.modelsKP (ZFC.models_zf_l V)) number) onto hfW surjective ontoCritical

theoremₛ js_cover_critical_strong_limit_of_power_enumerations_l
    {ω μ K W R c d Y S j χ Δ : M.Domain}
    (hω : M.IsOmega ω) (hΔ : M.IsLimitOrdinal Δ) (hW : V_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) Δ W)
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω μ K W R)
    (sourceModel : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) c W R) (target : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) d Y S) (ty : M.TransitiveSet Y)
    (compare : Smap_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω c d W Y j)
    (critical : Wd_crit_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) W j μ χ)
    (regular : M.IsRegularCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) μ)
    (enumerated : ∀ δ, M.mem δ μ → ∃ P β b,
      M.mem P W ∧ Source_d W δ P ∧ M.mem β μ ∧ M.mem b W ∧
      Fn0_d β P b ∧ M.IsSetSurjectiveOnto (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) b β P) :
    M.IsStrongLimitCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) μ := by
  let hZF := (ZFC.models_zf_l V)
  have hμW : M.mem μ W := source.cardinal_mem
  have hμΔ : M.mem μ Δ := ZF.v_ordinal_height_l hZF hW regular.1.1 hμW
  obtain_dep ⟨K, hK⟩ := ZF.v_exists_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) hZF regular.1.1
  have hKW : M.mem K W := ZF.v_mem_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) hZF hK hW hμΔ
  have ht : M.TransitiveSet W := v_transitive_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) hW
  refine ⟨regular.1, ?_⟩
  intro δ hδ P hP
  have hδK : M.mem δ K := ZF.v_ordinal_mem_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) hZF hK hδ
  have hPK : M.mem P K := v_power_mem_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) hK regular.isLimitOrdinal hδK hP
  have hPW : M.mem P W := ht K hKW P hPK
  have power : Source_d W δ P := by
    intro B
    constructor
    · intro hB
      exact ⟨ht P hPW B hB, (hP B).mp hB⟩
    · rintro ⟨hBW, hBδ⟩
      exact (hP B).mpr hBδ
  obtain_dep ⟨P₀, β, b, hP₀W, power₀, hβμ, hbW, number, onto⟩ := enumerated δ hδ
  have same : P₀ = P := hZF.1.eq_of_same_members P₀ P fun B =>
    ⟨fun hB => (power B).mpr ((power₀ B).mp hB),
      fun hB => (power₀ B).mpr ((power B).mp hB)⟩
  subst P₀
  obtain_dep ⟨g, hgW, injection⟩ :=
    js_cover_critical_power_injection_of_enumeration_l V source regular.1.1 hPW hβμ hbW number onto
  refine ⟨⟨g, injection⟩, ?_⟩
  rintro ⟨g, bijection⟩
  have hgW : M.mem g W := sc_rank_graph_l hZF hW hμW regular.isLimitOrdinal hK
    (v_transitive_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) hK P hPK) (ZF.v_ordinal_subset_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) hZF hK)
    bijection.1.1
  exact js_cover_critical_no_lower_power_surjection_l V source sourceModel target ty compare critical
    hδ hβμ hPW power hbW number onto hgW
    (fn0_of_function_l (ZF.modelsKP (ZFC.models_zf_l V)) bijection.1.1) bijection.2

theoremₛ js_cover_critical_rank_size_of_power_enumerations_l
    {ω μ K W R c d Y S j χ Δ : M.Domain}
    (hω : M.IsOmega ω) (hΔ : M.IsLimitOrdinal Δ) (hW : V_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) Δ W)
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω μ K W R)
    (sourceModel : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) c W R) (target : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) d Y S) (ty : M.TransitiveSet Y)
    (compare : Smap_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω c d W Y j)
    (critical : Wd_crit_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) W j μ χ)
    (regular : M.IsRegularCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) μ) (hωμ : M.mem ω μ)
    (enumerated : ∀ δ, M.mem δ μ → ∃ P β b,
      M.mem P W ∧ Source_d W δ P ∧ M.mem β μ ∧ M.mem b W ∧
      Fn0_d β P b ∧ M.IsSetSurjectiveOnto (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) b β P) :
    Sc_rank_size_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) W μ := by
  have strong := js_cover_critical_strong_limit_of_power_enumerations_l V hω hΔ hW
    source sourceModel target ty compare critical regular enumerated
  have inaccessible := sc_v_inaccessible_l (ZFC.models_zf_l V) hW source.cardinal_mem hωμ regular strong
  exact sc_v_rank_size_l V hω hΔ hW inaccessible

theoremₛ js_cover_critical_power_bound_l
    {ω μ K W R c d Y S j χ Δ : M.Domain}
    (hω : M.IsOmega ω) (hΔ : M.IsLimitOrdinal Δ) (hW : V_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) Δ W)
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω μ K W R)
    (sourceModel : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) c W R) (target : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) d Y S) (ty : M.TransitiveSet Y)
    (compare : Smap_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω c d W Y j)
    (critical : Wd_crit_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) W j μ χ)
    (regular : M.IsRegularCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) μ) (hωμ : M.mem ω μ)
    (enumerated : ∀ δ, M.mem δ μ → ∃ P β b,
      M.mem P W ∧ Source_d W δ P ∧ M.mem β μ ∧ M.mem b W ∧
      Fn0_d β P b ∧ M.IsSetSurjectiveOnto (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) b β P) :
    Sc_regular_d W μ ∧ Sc_rank_size_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) W μ := by
  exact ⟨js_cover_critical_regular_l (ZFC.models_zf_l V) source sourceModel target ty compare critical,
    js_cover_critical_rank_size_of_power_enumerations_l V hω hΔ hW source sourceModel
      target ty compare critical regular hωμ enumerated⟩

theoremₛ js_cover_first_movement_critical_power_bound_l
    {ω a β T Q G E A K N L D r t g s i p e h c W R d Y S μ μImage ν Δ : M.Domain}
    (hΔ : M.IsLimitOrdinal Δ) (hW : V_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) Δ W)
    (start : Js_cover_branch_start_d a β T G E r t s i p e h)
    (tree : Js_phalanx_tables_d (ZFC.models_zf_l V) a β T Q G E A K N L D)
    (maps : Js_phalanx_actual_maps_d (ZFC.models_zf_l V) ω a T Q G D)
    (steps : ∀ i s, M.mem s β → M.mem a s → M.SuccessorOf s i → It_step_d (ZFC.models_zf_l V) ω T Q G E i s)
    (limits : ∀ s, M.mem s β → M.mem a s → M.IsLimitOrdinal s → It_limit_d T Q G s)
    (sources : ∀ i b, Rd_entry_d i b Q → It_source_d (ZFC.models_zf_l V) ω b)
    (literal : ∀ i b, Rd_entry_d i b Q → It_mem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) b)
    (isRoot : M.mem r a ∨ r = a) (terminal : It_map_d G r t g)
    (rootRow : Rd_entry_d r c Q) (root : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) c W R) (tw : M.TransitiveSet W)
    (tipRow : Rd_entry_d t d Q) (target : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) d Y S) (ty : M.TransitiveSet Y)
    (critical : Wd_crit_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) W g μ μImage)
    (first : Js_first_exchange_d T E N) (exchange : Rd_entry_d r ν N) (below : M.mem μ ν)
    (regular : M.IsRegularCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) μ) (hωμ : M.mem ω μ)
    (enumerated : ∀ δ, M.mem δ μ → ∃ P β b,
      M.mem P W ∧ Source_d W δ P ∧ M.mem β μ ∧ M.mem b W ∧
      Fn0_d β P b ∧ M.IsSetSurjectiveOnto (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) b β P) :
    Sc_regular_d W μ ∧ Sc_rank_size_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) W μ := by
  obtain_dep ⟨ℓ, F, K₀, b, U, S₀, y, payload, μℓ, source, tipRow', tipModel, tU, ultra, edgeCritical⟩ :=
    Js_cover_branch_start_d.payload_at_terminal_critical_l (ZFC.models_zf_l V) start tree maps steps limits sources
      literal isRoot terminal rootRow root tw tipRow target ty critical first exchange below
  have compare := ultra.elementary_l (ZFC.models_zf_l V) root.1 tipModel.1
  exact js_cover_critical_power_bound_l V maps.omega hΔ hW source root tipModel tU compare
    edgeCritical regular hωμ enumerated

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
