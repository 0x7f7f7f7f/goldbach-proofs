import Conjectures.YesMetaSetTheory.JensenSteelOrderZeroSourceCountableCompleteness.Support.SetTheory_InnerModel_CoreModel_NoWoodin_CoverOwnerFirstMovementPowerBound

/-! # Critical rank bounds from source-local orders

The producer below keeps three kinds of data separate.  Actual relative
powersets and their local bijective orders are source-owned.  The ordinal
collapse used only in the contradiction argument is also source-owned.  The
ambient ZFC hypotheses are used solely by the existing rank-size consumer.
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal FilterZF

universe u
variable {M : Structure.{u}} (V : M.Models ZFC)

private theoremₛ js_cover_critical_mem_image_l
    {ω μ K W R c d Y S j χ : M.Domain}
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω μ K W R)
    (sourceModel : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) c W R) (target : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) d Y S) (ty : M.TransitiveSet Y)
    (compare : Smap_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω c d W Y j)
    (critical : Wd_crit_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) W j μ χ) : M.mem μ χ := by
  have le := compare.ordinal_le_l (ZFC.models_zf_l V) source.omega source.transitive ty sourceModel target
    critical.image critical.ordinal
  rcases KP.ordinal_trichotomy_l (ZF.modelsKP (ZFC.models_zf_l V)) critical.ordinal critical.ordinal_image with eq | lt | gt
  · exact (critical.moved eq).elim
  · exact lt
  · exact (KP.mem_irrefl_d (ZF.modelsKP (ZFC.models_zf_l V)) χ (le χ gt)).elim

/-- A fixed source-owned subset of a fixed ordinal has no source-owned
    surjection onto the moved critical point. -/
theoremₛ js_cover_critical_fixed_power_no_surjection_l
    {ω μ K W R c d Y S j χ δ P f : M.Domain}
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω μ K W R)
    (sourceModel : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) c W R) (target : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) d Y S) (ty : M.TransitiveSet Y)
    (compare : Smap_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω c d W Y j)
    (critical : Wd_crit_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) W j μ χ)
    (hδμ : M.mem δ μ) (power : Source_d W δ P)
    (hPj : Rd_entry_d P P j)
    (hfW : M.mem f W) (surjective : Fn0_d P μ f)
    (ontoCritical : M.IsSetSurjectiveOnto (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) f P μ) : False := by
  have point (C : M.Domain) (hC : M.mem C P) : Rd_entry_d C C j := by
    obtain_dep ⟨hCW, hCδ⟩ := (power C).mp hC
    exact compare.fixed_subset_l (ZFC.models_zf_l V) source.omega source.transitive ty sourceModel target
      (critical.fixed δ hδμ)
      (fun x hx => critical.fixed x (critical.ordinal.transitive δ hδμ x hx))
      hCW hCδ
  have hEj : Rd_entry_d f f j :=
    compare.fixed_function_l (ZFC.models_zf_l V) source.omega source.transitive ty sourceModel target
      hPj point source.cardinal_mem hfW surjective
      (fun x y hxy => critical.fixed y ((surjective.bound_l hxy).2))
  let φ : Formula 1 3 := .forallMem (.bound 1)
    (.existsMem (.bound 3) (rd_entry0_m .newest (.bound 1) (.bound 2)))
  let ρ (A f : M.Domain) : Env M 3 :=
    ⟨Fin.cases f (Fin.cases A (fun _ => P)), fun _ => P⟩
  have readρ : Formula.satisfies (ρ μ f) φ ↔
      ∀ y, M.mem y μ → ∃ x, M.mem x P ∧ Rd_entry_d x y f := by
    simp only [schema_read, φ, Formula.satisfies_forallMem_iff,
      Formula.satisfies_existsMem_iff, rd_entry0_sat_l (ZFC.models_zf_l V).1] <;> rfl
  have readη : Formula.satisfies (ρ χ f) φ ↔
      ∀ y, M.mem y χ → ∃ x, M.mem x P ∧ Rd_entry_d x y f := by
    simp only [schema_read, φ, Formula.satisfies_forallMem_iff,
      Formula.satisfies_existsMem_iff, rd_entry0_sat_l (ZFC.models_zf_l V).1] <;> rfl
  have transfer := smap_delta_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (ZFC.models_zf_l V) source.omega source.transitive ty sourceModel target
    compare φ (by dsimp only [φ]; decide)
    (.forallMem _ (.existsMem _ (rd_entry0_delta_l ..)))
    (ρ μ f) (ρ χ f)
    (Fin.cases hEj (Fin.cases critical.image (fun _ => hPj)))
  have targetOnto := (readη).mp (transfer.mp ((readρ).mpr ontoCritical))
  have hμχ : M.mem μ χ :=
    js_cover_critical_mem_image_l V source sourceModel target ty compare critical
  obtain_dep ⟨x, _, hxμ⟩ := targetOnto μ hμχ
  exact KP.mem_irrefl_d (ZF.modelsKP (ZFC.models_zf_l V)) μ ((surjective.bound_l hxμ).2)

/-- Source uniformization gives the actual inverse graph of a source-owned
    bijection. -/
theoremₛ js_owner_bijection_inverse_l
    {ω μ K W R A B f : M.Domain}
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω μ K W R)
    (hA : M.mem A W) (hB : M.mem B W) (hf : M.mem f W)
    (bf : M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) f A B) :
    ∃ g, M.mem g W ∧ M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) g B A := by
  obtain_dep ⟨c, model⟩ := source.code
  let ρ : Env M 3 := ⟨Fin.cases f (Fin.cases A (fun _ => B)), fun _ => B⟩
  let φ : BinarySchema 3 := { code := closedₛ (.conj
    (.mem .newest (.bound 3)) (rd_entry0_m .newest (.bound 1) (.bound 2))) }
  have sat x y : φ.denote ρ x y ↔ M.mem y A ∧ Rd_entry_d y x f := by
    simp only [φ, schema_eval, Formula.satisfies_conj_iff,
      Formula.satisfies_mem_iff, rd_entry0_sat_l (ZFC.models_zf_l V).1]
    rfl
  have total : ∀ x, M.mem x B → ∃ y, M.mem y A ∧ φ.denote ρ x y := by
    intro x hx
    obtain_dep ⟨y, hyA, hyx⟩ := bf.2 x hx
    exact ⟨y, hyA, (sat x y).mpr ⟨hyA, hyx⟩⟩
  obtain_dep ⟨g, hgW, hgn, select⟩ :=
    sc_uniform_source_l (ZFC.models_zf_l V) source.omega source.transitive model source.theory φ
      (by
        simp only [schema_read, φ]
        exact .conj (.mem ..) (rd_entry0_delta_l ..))
      ρ (Fin.cases hf (Fin.cases hA (fun _ => hB))) hB hA total
  have fn := bf.1.1
  refine ⟨g, hgW, ⟨fn0_function_l (ZF.modelsKP (ZFC.models_zf_l V)) hgn, ?_⟩, ?_⟩
  · intro x z y hxy hzy
    have hx := (sat x y).mp (select x y hxy)
    have hz := (sat z y).mp (select z y hzy)
    exact fn.1.2 y x z hx.2 hz.2
  · intro y hy
    obtain_dep ⟨x, hx, hxy⟩ := bf.1.1.2.2 y hy
    obtain_dep ⟨z, hz, hzx⟩ := hgn.2.1 x hx
    have hzxOriginal := ((sat x z).mp (select x z hzx)).2
    have hzY : z = y := bf.1.2 z y x hzxOriginal hxy
    exact ⟨x, hx, hzY ▸ hzx⟩

/-- Compose two source-owned functions and retain source ownership of the
    resulting surjection. -/
theoremₛ js_owner_composition_surjection_l
    {ω μ K W R P β s q : M.Domain}
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω μ K W R)
    (hPW : M.mem P W) (hβW : M.mem β W)
    (hsW : M.mem s W) (hqW : M.mem q W)
    (sFn : Fn0_d P β s) (sOnto : M.IsSetSurjectiveOnto (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) s P β)
    (qFn : Fn0_d β μ q) (qOnto : M.IsSetSurjectiveOnto (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) q β μ) :
    ∃ f, M.mem f W ∧ Fn0_d P μ f ∧ M.IsSetSurjectiveOnto (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) f P μ := by
  obtain_dep ⟨c, model⟩ := source.code
  let ρ : Env M 3 := ⟨Fin.cases s (Fin.cases q (fun _ => β)), fun _ => β⟩
  let φ : BinarySchema 3 := { code := closedₛ (Formula.existsMem (.bound 4)
    (.conj (rd_entry0_m (.bound 2) .newest (.bound 3))
      (rd_entry0_m .newest (.bound 1) (.bound 4)))) }
  have sat x y : φ.denote ρ x y ↔ ∃ p, M.mem p β ∧
      Rd_entry_d x p s ∧ Rd_entry_d p y q := by
    simp only [φ, schema_eval, Formula.satisfies_existsMem_iff,
      Formula.satisfies_conj_iff, rd_entry0_sat_l (ZFC.models_zf_l V).1]
    rfl
  have total : ∀ x, M.mem x P → ∃ y, M.mem y μ ∧ φ.denote ρ x y := by
    intro x hx
    obtain_dep ⟨p, hpβ, hxp⟩ := sFn.2.1 x hx
    obtain_dep ⟨y, hyμ, hpy⟩ := qFn.2.1 p hpβ
    exact ⟨y, hyμ, (sat x y).mpr ⟨p, hpβ, hxp, hpy⟩⟩
  obtain_dep ⟨f, hfW, hfn, select⟩ :=
    sc_uniform_source_l (ZFC.models_zf_l V) source.omega source.transitive model source.theory φ
      (by
        simp only [schema_read, φ]
        exact .existsMem _ (.conj (rd_entry0_delta_l ..) (rd_entry0_delta_l ..)))
      ρ (Fin.cases hsW (Fin.cases hqW (fun _ => hβW))) hPW source.cardinal_mem total
  have qFunction := fn0_function_l (ZF.modelsKP (ZFC.models_zf_l V)) qFn
  refine ⟨f, hfW, hfn, ?_⟩
  intro y hy
  obtain_dep ⟨p, hpβ, hpy⟩ := qOnto y hy
  obtain_dep ⟨x, hxP, hxp⟩ := sOnto p hpβ
  obtain_dep ⟨z, hzμ, hxz⟩ := hfn.2.1 x hxP
  obtain_dep ⟨p', _, hxp', hp'z⟩ := (sat x z).mp (select x z hxz)
  have hpp' : p = p' := (fn0_function_l (ZF.modelsKP (ZFC.models_zf_l V)) sFn).1.2 x p p' hxp hxp'
  subst p'
  have hzY : z = y := qFunction.1.2 p z y hp'z hpy
  exact ⟨x, hxP, hzY ▸ hxz⟩

/-- Retract a larger source-owned ordinal onto the critical point. The
    source uniformization theorem constructs the actual graph in the source. -/
theoremₛ js_owner_ordinal_retraction_l
    {ω μ K W R γ o : M.Domain} (source : Ep_source_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω μ K W R)
    (hγW : M.mem γ W) (hγ : M.IsOrdinal γ) (hμγ : M.mem μ γ) (ho : M.mem o μ) :
    ∃ q, M.mem q W ∧ Fn0_d γ μ q ∧ M.IsSetSurjectiveOnto (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) q γ μ := by
  obtain_dep ⟨modelCode, model⟩ := source.code
  let ρ : Env M 2 := ⟨Fin.cases o (fun _ => μ), fun _ => μ⟩
  let φ : BinarySchema 2 := { code := closedₛ (.disj
    (.conj (.mem (.bound 1) (.bound 3)) (Formula.extensionalEq .newest (.bound 1)))
    (.conj (.neg (.mem (.bound 1) (.bound 3))) (Formula.extensionalEq .newest (.bound 2)))) }
  have read x y : φ.denote ρ x y ↔ (M.mem x μ ∧ y = x) ∨ (¬ M.mem x μ ∧ y = o) := by
    simp only [φ, schema_eval, Formula.satisfies_disj_iff, Formula.satisfies_conj_iff,
      Formula.satisfies_neg_iff, Formula.satisfies_mem_iff, Formula.satisfies_extensionalEq_iff_eq (ZFC.models_zf_l V).1]
    rfl
  have hoW := source.transitive μ source.cardinal_mem o ho
  obtain_dep ⟨q, hqW, hq, select⟩ :=
    sc_uniform_source_l (ZFC.models_zf_l V) source.omega source.transitive model source.theory φ
      (by
        simp only [schema_read, φ]
        exact .disj (.conj (.mem ..) (.atom ..)) (.conj (.neg (.mem ..)) (.atom ..)))
      ρ (Fin.cases hoW (fun _ => source.cardinal_mem)) hγW source.cardinal_mem
      (fun x _ => by
        by_cases hx : M.mem x μ
        · exact ⟨x, hx, (read x x).mpr (Or.inl ⟨hx, rfl⟩)⟩
        · exact ⟨o, ho, (read x o).mpr (Or.inr ⟨hx, rfl⟩)⟩)
  refine ⟨q, hqW, hq, fun y hy => ?_⟩
  have hyγ := hγ.transitive μ hμγ y hy
  obtain_dep ⟨z, _, yz⟩ := hq.2.1 y hyγ
  rcases (read y z).mp (select y z yz) with ⟨_, eq⟩ | ⟨hn, _⟩
  · exact ⟨y, hyγ, eq ▸ yz⟩
  · exact (hn hy).elim

/-- A source-local bijective order type for a fixed relative power is
    below the critical point. The opposite case produces a forbidden
    source-owned surjection onto the critical point. -/
theoremₛ js_cover_critical_local_order_type_below_l
    {ω μ K W R c d Y S j χ δ P γ n o : M.Domain}
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω μ K W R)
    (sourceModel : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) c W R) (target : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) d Y S) (ty : M.TransitiveSet Y)
    (compare : Smap_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω c d W Y j)
    (critical : Wd_crit_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) W j μ χ)
    (hδμ : M.mem δ μ) (hPW : M.mem P W) (power : Source_d W δ P)
    (noNewSubsets : ∀ C, M.mem C Y → M.MemberSubset C δ → M.mem C W)
    (hγord : M.IsOrdinal γ)
    (hγW : M.mem γ W) (hnW : M.mem n W) (ho : M.mem o μ)
    (number : M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) n γ P) :
    M.mem γ μ := by
  obtain_dep ⟨Q, _, hPQ⟩ := compare.1.1.2.2 P hPW
  have fixδ := critical.fixed δ hδμ
  have powerQ := compare.power_l (ZFC.models_zf_l V) source.omega source.transitive ty sourceModel target
    fixδ hPQ power
  have hEq : P = Q := (ZFC.models_zf_l V).1.eq_of_same_members P Q fun C => by
    constructor
    · intro hCP
      obtain_dep ⟨hCW, sub⟩ := (power C).mp hCP
      have fixed := compare.fixed_subset_l (ZFC.models_zf_l V) source.omega source.transitive ty
        sourceModel target fixδ
        (fun x hx => critical.fixed x (critical.ordinal.transitive δ hδμ x hx))
        hCW sub
      exact (compare.member_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (ZFC.models_zf_l V) source.omega sourceModel target fixed hPQ).mp hCP
    · intro hCQ
      obtain_dep ⟨hCY, sub⟩ := (powerQ C).mp hCQ
      exact (power C).mpr ⟨noNewSubsets C hCY sub, sub⟩
  have hPj : Rd_entry_d P P j := hEq.symm ▸ hPQ
  rcases KP.ordinal_trichotomy_l (ZF.modelsKP (ZFC.models_zf_l V)) hγord critical.ordinal with eq | lt | gt
  · subst γ
    obtain_dep ⟨g, hgW, hg⟩ := js_owner_bijection_inverse_l V source hγW hPW hnW number
    exact (js_cover_critical_fixed_power_no_surjection_l V source sourceModel target ty compare
      critical hδμ power hPj hgW (fn0_of_function_l (ZF.modelsKP (ZFC.models_zf_l V)) hg.1.1) hg.2).elim
  · exact lt
  · obtain_dep ⟨g, hgW, hg⟩ := js_owner_bijection_inverse_l V source hγW hPW hnW number
    obtain_dep ⟨q, hqW, hqFn, hqOnto⟩ := js_owner_ordinal_retraction_l V source hγW hγord gt ho
    obtain_dep ⟨f, hfW, hfFn, hfOnto⟩ :=
      js_owner_composition_surjection_l V source hPW hγW hgW hqW
        (fn0_of_function_l (ZF.modelsKP (ZFC.models_zf_l V)) hg.1.1) hg.2 hqFn hqOnto
    exact (js_cover_critical_fixed_power_no_surjection_l V source sourceModel target ty compare
      critical hδμ power hPj hfW hfFn hfOnto).elim

/-- Build the lower-power enumerations required by the critical rank bound
    from actual source powersets and source-local bijective orders.  The only
    ordinal-bound conclusion is proved by the source no-surjection argument;
    it is not an input. -/
theoremₛ js_cover_critical_power_enumerations_of_local_orders_l
    {ω μ K W R c d Y S j χ o : M.Domain}
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω μ K W R)
    (sourceModel : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) c W R) (target : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) d Y S) (ty : M.TransitiveSet Y)
    (compare : Smap_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω c d W Y j)
    (critical : Wd_crit_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) W j μ χ)
    (ho : M.mem o μ) (sourcePower : Sc_power_d W)
    (noNewSubsets : ∀ δ C, M.mem δ μ → M.mem C Y → M.MemberSubset C δ → M.mem C W)
    (localOrders : ∀ δ P, M.mem δ μ → Source_d W δ P →
      ∃ γ n, M.IsOrdinal γ ∧ M.mem γ W ∧ M.mem n W ∧
        M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) n γ P) :
    ∀ δ, M.mem δ μ → ∃ P β b,
      M.mem P W ∧ Source_d W δ P ∧ M.mem β μ ∧ M.mem b W ∧
      Fn0_d β P b ∧ M.IsSetSurjectiveOnto (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) b β P := by
    intro δ hδ
    have hδW : M.mem δ W := source.transitive μ source.cardinal_mem δ hδ
    obtain_dep ⟨P, hPW, power⟩ := sourcePower δ hδW
    obtain_dep ⟨γ, n, hγord, hγW, hnW, number⟩ := localOrders δ P hδ power
    have hγμ : M.mem γ μ :=
      js_cover_critical_local_order_type_below_l V source sourceModel target ty compare critical
        hδ hPW power (fun C => noNewSubsets δ C hδ) hγord hγW hnW ho number
    exact ⟨P, γ, n, hPW, power, hγμ, hnW,
      fn0_of_function_l (ZF.modelsKP (ZFC.models_zf_l V)) number.1.1, number.2⟩

/-- Feed the source-local enumeration producer to the existing critical rank
    bound. -/
theoremₛ js_cover_critical_power_bound_of_local_orders_l
    {ω μ K W R c d Y S j χ Δ : M.Domain}
    (hω : M.IsOmega ω) (hΔ : M.IsLimitOrdinal Δ) (hW : V_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) Δ W)
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω μ K W R)
    (sourceModel : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) c W R) (target : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) d Y S) (ty : M.TransitiveSet Y)
    (compare : Smap_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω c d W Y j)
    (critical : Wd_crit_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) W j μ χ)
    (regular : M.IsRegularCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) μ) (hωμ : M.mem ω μ)
    (localOrders : ∀ δ P, M.mem δ μ → Source_d W δ P →
      ∃ γ n, M.IsOrdinal γ ∧ M.mem γ W ∧ M.mem n W ∧
        M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) n γ P) :
    Sc_regular_d W μ ∧ Sc_rank_size_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) W μ := by
  obtain_dep ⟨o, _, ho⟩ := hω.1.1
  have hoμ := critical.ordinal.transitive ω hωμ o ho
  have ht := v_transitive_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) hW
  have sourcePower : Sc_power_d W := by
    intro δ hδW
    obtainₛ P, hP := ⟪𝒫(δ)⟫ via (ZFC.models_zf_l V)
    have hPW := v_power_mem_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) hW hΔ hδW hP
    exact ⟨P, hPW, fun C => ⟨fun hCP => ⟨ht P hPW C hCP, (hP C).mp hCP⟩,
      fun h => (hP C).mpr h.2⟩⟩
  have noNewSubsets δ C (hδ : M.mem δ μ) (_ : M.mem C Y)
      (hC : M.MemberSubset C δ) : M.mem C W := by
    have hδW := ht μ source.cardinal_mem δ hδ
    obtainₛ P, hP := ⟪𝒫(δ)⟫ via (ZFC.models_zf_l V)
    exact ht P (v_power_mem_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) hW hΔ hδW hP) C ((hP C).mpr hC)
  have enumerated := js_cover_critical_power_enumerations_of_local_orders_l V source
    sourceModel target ty compare critical hoμ sourcePower noNewSubsets localOrders
  exact js_cover_critical_power_bound_l V hω hΔ hW source sourceModel target ty compare critical
    regular hωμ enumerated

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
