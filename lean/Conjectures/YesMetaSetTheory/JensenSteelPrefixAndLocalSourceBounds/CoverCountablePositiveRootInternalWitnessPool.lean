import Conjectures.YesMetaSetTheory.JensenSteelPositiveRootBoundedWitnessCollection.CoverCountablePositiveRootMatrixMeasure
import YesMetaZFC.Model.SetTheory.Source.CollectionBasis
import YesMetaZFC.Model.SetTheory.Internal.UniformizationSource

/-! # 正度归约的目标层内部见证收集

把实际真值集上的闭 Δ₀ 成员公式编译为目标内部的二元程序。目标
扩张子源的有限幂统一化产生源内共同值域界和选择图，随后用目标
分离得到该界内的真见证关系。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

theoremₛ js_cover_positive_degree_reduct_witness_pool_l
    {ω κ κ' K₀ K₁ KO KO' C C' R R' c c' π A B A' B' H H' ρ p Y Q d S α β
      O O' V V' b b' σ L L' F F' n D a : M.Domain}
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ K₀ C R) (target : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ K₁ C' R')
    (mc : Smem_d (kp_pair_l (ZF.modelsKP Z)) c C R) (mc' : Smem_d (kp_pair_l (ZF.modelsKP Z)) c' C' R')
    (root : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c c' C C' π) (critical : Wd_crit_d (kp_pair_l (ZF.modelsKP Z)) C π κ κ')
    (pred : Spred_d (kp_pair_l (ZF.modelsKP Z)) H C A B) (pred' : Spred_d (kp_pair_l (ZF.modelsKP Z)) H' C' A' B')
    (lift : Spred_s1map_d (kp_pair_l (ZF.modelsKP Z)) H B H' B' π pred.1 pred'.1)
    (oa : M.IsOrdinal α) (level : Ja_value_d A α C)
    (stage : Ra_r1_d (ZF.modelsKP Z) ω A α H C ρ p β Y Q d S)
    (closed : Ra_closed_d Q Y) (projectum : Ra_pr1_d (ZF.modelsKP Z) ω H C ρ)
    (pC : M.mem p C) (generated : Ra_r1_gen_d (ZF.modelsKP Z) ω H C ρ p)
    (κρ : M.mem κ ρ) (lim : M.IsLimitOrdinal κ)
    (owner : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ KO O V) (owner' : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ KO' O' V')
    (mo : Smem_d (kp_pair_l (ZF.modelsKP Z)) b O V) (mo' : Smem_d (kp_pair_l (ZF.modelsKP Z)) b' O' V')
    (map : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω b b' O O' σ) (κfixed : Rd_entry_d κ κ σ)
    (low : ∀ x, M.mem x κ → Rd_entry_d x x σ)
    (length : Rd_entry_d L L' σ) (extender : Rd_entry_d F F' σ)
    (agree : Ea_agree_d ω κ C O) (agree' : Ea_agree_d ω κ C' O')
    (family : Em_source_d ω κ L O F) (family' : Em_source_d ω κ L' O' F')
    (nw : M.mem n ω) (space : Ep_space_d κ n D) (support : Ei_d ω L a)
    (supportFn : Fn0_d n L a)
    {m : Nat} (χ : Formula 1 (m + 2))
    (hχ : χ.FreeClosed) (hδ : χ.IsDelta0)
    (η : Env (smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := B) pred.1.2.1) m)
    (η' : Env (smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := B') pred'.1.2.1) m)
    (parameters : ∀ j, Rd_entry_d (η.bound j).val (η'.bound j).val π) :
    ∃ dC' : M.MemberSubset D C', ∃ a' U U' T e,
      Rd_entry_d a a' σ ∧ Ei_d ω L' a' ∧ Rd_entry_d a U F ∧ Rd_entry_d a' U' F' ∧
      M.mem T Y ∧ M.mem T C ∧ M.mem T C' ∧ M.MemberSubset T D ∧ Rd_entry_d T T σ ∧
      (M.mem T U ↔ M.mem T U') ∧ (∀ x, M.mem x T → Rd_entry_d x x π) ∧
      (∀ x, M.mem x T ↔ ∃ hx : M.mem x D,
        Formula.satisfies (η'.push ⟨x, dC' x hx⟩) (.existsE (pr_base_m χ))) ∧
      M.mem e Y ∧ M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) e D κ ∧
      (∀ x, M.mem x T ↔ ∃ (hx : M.mem x D) (z : M.Domain),
        Rd_entry_d x z e ∧
        Formula.satisfies (η'.push ⟨x, dC' x hx⟩) (.existsE (pr_base_m χ))) ∧
      (∀ x, M.mem x T →
        ∃ (hx : M.mem x D) (hxY : M.mem x Y) (hxC : M.mem x C)
          (w : M.Domain) (hw : M.mem w C)
          (w' : M.Domain) (hw' : M.mem w' C')
          (code z E f : M.Domain),
          Rd_entry_d w w' π ∧
          Formula.satisfies ((η.push ⟨x, stage.initial x hxY⟩).push ⟨w, hw⟩) (pr_base_m χ) ∧
          Formula.satisfies ((η'.push ⟨x, dC' x hx⟩).push ⟨w', hw'⟩) (pr_base_m χ) ∧
          M.mem z ω ∧ Sc_num_d (kp_pair_l (ZF.modelsKP Z)) ω code z ∧
          M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) f ω C' ∧ M.mem f E ∧
          M.IsFunctionSpace (kp_pair_l (ZF.modelsKP Z)) E ω C' ∧ Satisfies_d (kp_pair_l (ZF.modelsKP Z)) ω H' code f ∧
          ∃ zTruth : M.Domain, Rd_entry_d x zTruth e) ∧
      ∃ W WitnessFunction,
        M.mem W C' ∧ M.mem WitnessFunction C' ∧ Fn0_d T W WitnessFunction ∧
        (∀ x, M.mem x T → ∃ y, M.mem y W ∧ Rd_entry_d x y WitnessFunction) ∧
        ∀ x y, Rd_entry_d x y WitnessFunction →
          ∃ (hx : M.mem x T) (hxC' : M.mem x C') (hy : M.mem y W) (hyC' : M.mem y C'),
            Formula.satisfies
              ((η'.push ⟨x, hxC'⟩).push
                ⟨y, hyC'⟩) (pr_base_m χ) := by
  obtain_dep ⟨dC', a', U, U', T, e, aa', support', aU, aU', tY, tC, tC', sub, tt,
      measure, fixed, read, eY, index, codedRead, witness⟩ :=
    js_cover_positive_degree_reduct_coded_matrix_l Z source target mc mc' root critical pred pred' lift
      oa level stage closed projectum pC generated κρ lim owner owner' mo mo' map κfixed low
      length extender agree agree' family family' nw space support supportFn
      (.bounded (.pure hδ)) (pr_base_closed_l χ hχ) (pr_base_closed_l χ hχ)
      η η' parameters
  obtain_dep ⟨code, n, F, k, v, hform, hv, hcompile⟩ :=
    source_compile_l (kp_pair_l (ZF.modelsKP Z)) Z target.omega χ hχ
  obtain_dep ⟨dummy, hdummy⟩ := mc'.1.2.1
  have hinj : Function.Injective v := by
    intro left right heq
    have hright : Num_d right.val (v left) := heq.symm ▸ hv right
    exact Fin.ext (num_injective_l (ZF.modelsKP Z) (hv left) hright)
  have hvω : ∀ i, M.mem (v i) ω := fun i => num_mem_l (ZF.modelsKP Z).1 target.omega (hv i)
  let vals : Fin (m + 2) → M.Domain :=
    Fin.cases dummy (Fin.cases dummy (fun param => (η'.bound param).val))
  have hvals : ∀ i, M.mem (vals i) C' := by
    intro slot
    refine Fin.cases ?_ (Fin.cases ?_ (fun param => ?_)) slot
    · exact hdummy
    · exact hdummy
    · exact (η'.bound param).property
  obtain_dep ⟨E, hE, _⟩ := senv_space_l (kp_pair_l (ZF.modelsKP Z)) Z ω mc'.1.2.1
  obtain_dep ⟨f, hfAssign, hparams⟩ :=
    senv_params_l (kp_pair_l (ZF.modelsKP Z)) Z hE mc'.1.2.1 v vals hinj hvω hvals
  let ix := v 1
  let iy := v 0
  have hix : M.mem ix ω := hvω 1
  have hiy : M.mem iy ω := hvω 0
  have hixiy : ix ≠ iy := by
    intro heq
    have hindex := hinj heq
    have hvalue := congrArg Fin.val hindex
    simp at hvalue
  let assignmentOf (point value : M.Domain) : Env M (m + 2) :=
    ⟨Fin.cases value (Fin.cases point (fun param => (η'.bound param).val)), fun _ => value⟩
  have predicateRead (point value : M.Domain)
      (hpoint : M.mem point C') (hvalue : M.mem value C') :
      Formula.satisfies ((η'.push ⟨point, hpoint⟩).push ⟨value, hvalue⟩) (pr_base_m χ) ↔
        Formula.satisfies (assignmentOf point value) χ := by
    let actual := (η'.push ⟨point, hpoint⟩).push ⟨value, hvalue⟩
    have base := pr_base_sat_l (kp_pair_l (ZF.modelsKP Z)) (ZF.modelsKP Z) pred' target.transitive actual χ hδ
    have boundEq : (pr_env_l (kp_pair_l (ZF.modelsKP Z)) (hs := pred') actual).bound =
        (assignmentOf point value).bound := by
      funext slot
      refine Fin.cases ?_ (Fin.cases ?_ (fun param => ?_)) slot <;> rfl
    exact base.trans (Formula.closed_env_l χ hχ boundEq)
  have hparamIy (param : Fin m) : v param.succ.succ ≠ iy := by
    intro heq
    exact (Fin.succ_ne_zero param.succ) (hinj heq)
  have hparamIx (param : Fin m) : v param.succ.succ ≠ ix := by
    intro heq
    exact Fin.succ_ne_zero param (Fin.succ_inj.mp (hinj heq))
  have readUpdates (point value : M.Domain)
      (hpoint : M.mem point C') (hvalue : M.mem value C')
      (mid last : M.Domain)
      (updateX : Senv_update_d (kp_pair_l (ZF.modelsKP Z)) f ix point mid)
      (updateY : Senv_update_d (kp_pair_l (ZF.modelsKP Z)) mid iy value last) :
      Ssat_d (kp_pair_l (ZF.modelsKP Z)) C' R' E F n k last ↔
        Formula.satisfies (assignmentOf point value) χ := by
    have hparamsLast : ∀ i, M.PairMember (kp_pair_l (ZF.modelsKP Z)) (v i) ((assignmentOf point value).bound i) last := by
      intro slot
      refine Fin.cases ?_ (Fin.cases ?_ (fun param => ?_)) slot
      · exact (updateY.2 iy value).mpr (Or.inl ⟨rfl, rfl⟩)
      · exact (updateY.2 ix point).mpr (Or.inr ⟨hixiy,
          (updateX.2 ix point).mpr (Or.inl ⟨rfl, rfl⟩)⟩)
      · exact (updateY.2 _ _).mpr (Or.inr ⟨hparamIy param,
          (updateX.2 _ _).mpr (Or.inr ⟨hparamIx param, hparams param.succ.succ⟩)⟩)
    have hmidFn := updateX.function_l (kp_pair_l (ZF.modelsKP Z)) ((hE f).mp hfAssign) hix hpoint
    have hlastFn := updateY.function_l (kp_pair_l (ZF.modelsKP Z)) hmidFn hiy hvalue
    exact hcompile.delta_l (kp_pair_l (ZF.modelsKP Z)) hχ hδ (assignmentOf point value) target.transitive mc' hE
      ((hE last).mpr hlastFn) hparamsLast
  have rowRead (point value : M.Domain)
      (hpoint : M.mem point C') (hvalue : M.mem value C') :
      Sbin_d (kp_pair_l (ZF.modelsKP Z)) C' R' E F n k ix iy f point value ↔
        Formula.satisfies (assignmentOf point value) χ := by
    constructor
    · intro hbin
      obtain_dep ⟨mid, updateX, hmidFn⟩ :=
        senv_update_exists_l (kp_pair_l (ZF.modelsKP Z)) Z ((hE f).mp hfAssign) hix hpoint
      obtain_dep ⟨last, updateY, hsat⟩ := (sbin_update_l (kp_pair_l (ZF.modelsKP Z)) Z.1 updateX).mp hbin
      exact (readUpdates point value hpoint hvalue mid last updateX updateY).mp hsat
    · intro truth
      obtain_dep ⟨mid, updateX, hmidFn⟩ :=
        senv_update_exists_l (kp_pair_l (ZF.modelsKP Z)) Z ((hE f).mp hfAssign) hix hpoint
      obtain_dep ⟨last, updateY, hlastFn⟩ := senv_update_exists_l (kp_pair_l (ZF.modelsKP Z)) Z hmidFn hiy hvalue
      exact (sbin_value_l (kp_pair_l (ZF.modelsKP Z)) Z.1 updateX updateY).mpr
        ((readUpdates point value hpoint hvalue mid last updateX updateY).mpr truth)
  have total : Scollect_d (kp_pair_l (ZF.modelsKP Z)) C' R' E F n k ix iy f T C' := by
    intro point hpoint
    obtain_dep ⟨_, _, _, _, _, value, hvalue, _, _, _, _, _, _, targetMatrix, _⟩ := witness point hpoint
    have hpointC' := target.transitive T tC' point hpoint
    exact ⟨value, hvalue, (rowRead point value hpointC' hvalue).mpr
      ((predicateRead point value hpointC' hvalue).mp targetMatrix)⟩
  have uniform :=
    (sc_uniform_mem_l (kp_pair_l (ZF.modelsKP Z)) Z.1 target.transitive mc'
      (target.space_mem_l Z nw space)).mp (target.uniform_l Z nw space)
  obtain_dep ⟨WitnessFunction, W, hFunction, hW, hfunction, select⟩ :=
    uniform E F n k ix iy f T hE hform.2.1 hform.2.2 hix hiy hixiy hfAssign tC' sub total
  refine ⟨dC', a', U, U', T, e, aa', support', aU, aU', tY, tC, tC', sub, tt,
    measure, fixed, read, eY, index, codedRead, witness, W, WitnessFunction,
    hW, hFunction, hfunction, ?_, ?_⟩
  · intro point hpoint
    obtain_dep ⟨value, hvalue, edge⟩ := hfunction.2.1 point hpoint
    exact ⟨value, hvalue, edge⟩
  · intro point value edge
    have hpoint := (hfunction.bound_l edge).1
    have hvalue := (hfunction.bound_l edge).2
    have hpointC' := target.transitive T tC' point hpoint
    have hvalueC' := target.transitive W hW value hvalue
    exact ⟨hpoint, hpointC', hvalue, hvalueC',
      (predicateRead point value hpointC' hvalueC').mpr
        ((rowRead point value hpointC' hvalueC').mp (select point value edge))⟩

theoremₛ js_cover_positive_degree_reduct_witness_relation_collection_l
    {ω κ κ' K₀ K₁ KO KO' C C' R R' c c' π A B A' B' H H' ρ p Y Q d S α β
      O O' V V' b b' σ L L' F F' n D a : M.Domain}
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ K₀ C R) (target : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ K₁ C' R')
    (mc : Smem_d (kp_pair_l (ZF.modelsKP Z)) c C R) (mc' : Smem_d (kp_pair_l (ZF.modelsKP Z)) c' C' R')
    (root : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c c' C C' π) (critical : Wd_crit_d (kp_pair_l (ZF.modelsKP Z)) C π κ κ')
    (pred : Spred_d (kp_pair_l (ZF.modelsKP Z)) H C A B) (pred' : Spred_d (kp_pair_l (ZF.modelsKP Z)) H' C' A' B')
    (lift : Spred_s1map_d (kp_pair_l (ZF.modelsKP Z)) H B H' B' π pred.1 pred'.1)
    (oa : M.IsOrdinal α) (level : Ja_value_d A α C)
    (stage : Ra_r1_d (ZF.modelsKP Z) ω A α H C ρ p β Y Q d S)
    (closed : Ra_closed_d Q Y) (projectum : Ra_pr1_d (ZF.modelsKP Z) ω H C ρ)
    (pC : M.mem p C) (generated : Ra_r1_gen_d (ZF.modelsKP Z) ω H C ρ p)
    (κρ : M.mem κ ρ) (lim : M.IsLimitOrdinal κ)
    (owner : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ KO O V) (owner' : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ KO' O' V')
    (mo : Smem_d (kp_pair_l (ZF.modelsKP Z)) b O V) (mo' : Smem_d (kp_pair_l (ZF.modelsKP Z)) b' O' V')
    (map : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω b b' O O' σ) (κfixed : Rd_entry_d κ κ σ)
    (low : ∀ x, M.mem x κ → Rd_entry_d x x σ)
    (length : Rd_entry_d L L' σ) (extender : Rd_entry_d F F' σ)
    (agree : Ea_agree_d ω κ C O) (agree' : Ea_agree_d ω κ C' O')
    (family : Em_source_d ω κ L O F) (family' : Em_source_d ω κ L' O' F')
    (nw : M.mem n ω) (space : Ep_space_d κ n D) (support : Ei_d ω L a)
    (supportFn : Fn0_d n L a)
    {m : Nat} (χ : Formula 1 (m + 2))
    (hχ : χ.FreeClosed) (hδ : χ.IsDelta0)
    (η : Env (smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := B) pred.1.2.1) m)
    (η' : Env (smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := B') pred'.1.2.1) m)
    (parameters : ∀ j, Rd_entry_d (η.bound j).val (η'.bound j).val π) :
    ∃ dC' : M.MemberSubset D C', ∃ T W WitnessRelation WitnessFunction,
      M.mem T C' ∧ M.MemberSubset T D ∧
      (∀ x, M.mem x T ↔ ∃ hx : M.mem x D,
        Formula.satisfies (η'.push ⟨x, dC' x hx⟩) (.existsE (pr_base_m χ))) ∧
      M.mem W C' ∧ M.mem WitnessRelation C' ∧ M.IsSetRelation (kp_pair_l (ZF.modelsKP Z)) WitnessRelation ∧
      (∀ x y, Rd_entry_d x y WitnessRelation ↔
        ∃ (hx : M.mem x T) (hxC' : M.mem x C') (hy : M.mem y W) (hyC' : M.mem y C'),
          Formula.satisfies
            ((η'.push ⟨x, hxC'⟩).push ⟨y, hyC'⟩) (pr_base_m χ)) ∧
      M.mem WitnessFunction C' ∧ Fn0_d T W WitnessFunction ∧
      (∀ x, M.mem x T → ∃ y, M.mem y W ∧ Rd_entry_d x y WitnessFunction) ∧
      ∀ x y, Rd_entry_d x y WitnessFunction →
        ∃ (hx : M.mem x T) (hxC' : M.mem x C') (hy : M.mem y W) (hyC' : M.mem y C'),
          Formula.satisfies
            ((η'.push ⟨x, hxC'⟩).push ⟨y, hyC'⟩) (pr_base_m χ) := by
  obtain_dep ⟨dC', a', U, U', T, e, aa', support', aU, aU', tY, tC, tC', sub, tt,
      measure, fixed, read, eY, index, codedRead, witness,
      W, WitnessFunction, hW, hFunction, hfunction, hfunctionTotal, hfunctionTruth⟩ :=
    js_cover_positive_degree_reduct_witness_pool_l Z source target mc mc' root critical pred pred' lift
      oa level stage closed projectum pC generated κρ lim owner owner' mo mo' map κfixed low
      length extender agree agree' family family' nw space support supportFn χ hχ hδ
      η η' parameters
  let ρ : Env M m := ⟨fun i => (η'.bound i).val, fun _ => W⟩
  have hρ : ∀ i, M.mem (ρ.bound i) C' := fun i => (η'.bound i).property
  let φ : BinarySchema m := { code := closedₛ[by exact hχ] χ }
  have hd : Formula.IsDelta0 φ.code.erase := by
    simpa only [φ, schema_read] using hδ
  obtain_dep ⟨WitnessRelation, hRelation, relation, spec⟩ :=
    sc_relation_source_l Z source.omega target.transitive mc' target.theory φ hd ρ hρ tC' hW
  have point (x y : M.Domain) (hx : M.mem x C') (hy : M.mem y C') :
      φ.denote ρ x y ↔
        Formula.satisfies ((η'.push ⟨x, hx⟩).push ⟨y, hy⟩) (pr_base_m χ) := by
    let assignment := (η'.push ⟨x, hx⟩).push ⟨y, hy⟩
    have boundEq : ((ρ.push x).push y).bound = (pr_env_l (kp_pair_l (ZF.modelsKP Z)) (hs := pred') assignment).bound :=
      funext (Fin.cases rfl (Fin.cases rfl (fun _ => rfl)))
    have pureRead := pr_base_sat_l (kp_pair_l (ZF.modelsKP Z)) (ZF.modelsKP Z) pred' target.transitive assignment χ hδ
    rw [BinarySchema.denote_iff]
    simp only [φ, schema_read]
    exact (Formula.closed_env_l χ hχ boundEq).trans pureRead.symm
  have relationRead (x y : M.Domain) : Rd_entry_d x y WitnessRelation ↔
      ∃ (hx : M.mem x T) (hxC' : M.mem x C') (hy : M.mem y W) (hyC' : M.mem y C'),
        Formula.satisfies ((η'.push ⟨x, hxC'⟩).push ⟨y, hyC'⟩) (pr_base_m χ) := by
    rw [spec x y]
    constructor
    · rintro ⟨hx, hy, truth⟩
      exact ⟨hx, target.transitive T tC' x hx, hy, target.transitive W hW y hy,
        (point x y (target.transitive T tC' x hx) (target.transitive W hW y hy)).mp truth⟩
    · rintro ⟨hx, hxC', hy, hyC', truth⟩
      exact ⟨hx, hy, (point x y hxC' hyC').mpr truth⟩
  refine ⟨dC', T, W, WitnessRelation, WitnessFunction, tC', sub, read,
    hW, hRelation, relation, relationRead, hFunction, hfunction, hfunctionTotal, ?_⟩
  intro x y hxy
  obtain_dep ⟨hx, hxC', hy, hyC', truth⟩ := hfunctionTruth x y hxy
  exact ⟨hx, hxC', hy, hyC', truth⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
