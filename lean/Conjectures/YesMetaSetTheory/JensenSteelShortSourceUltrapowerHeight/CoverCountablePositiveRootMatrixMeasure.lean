import Conjectures.YesMetaSetTheory.JensenSteelPositiveRootBoundedWitnessCollection.CoverCountablePositiveRootReductWitness
import Conjectures.YesMetaSetTheory.JensenSteelShortSourceUltrapowerHeight.CoverCountableMeasureRows
import Conjectures.YesMetaSetTheory.JensenSteelCoverCountableSavedActiveRow.CoverPositiveDegreeFormula

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

theoremₛ Ra_r1_d.cover_positive_support_code_l
    {ω A α c C R ρ p β Y Q d S κ n D : M.Domain}
    (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (level : Ja_value_d A α C)
    (pred : Spred_d (kp_pair_l (ZF.modelsKP Z)) c C A R)
    (stage : Ra_r1_d (ZF.modelsKP Z) ω A α c C ρ p β Y Q d S)
    (closed : Ra_closed_d Q Y) (projectum : Ra_pr1_d (ZF.modelsKP Z) ω c C ρ)
    (pC : M.mem p C) (generated : Ra_r1_gen_d (ZF.modelsKP Z) ω c C ρ p)
    (κρ : M.mem κ ρ) (lim : M.IsLimitOrdinal κ)
    (nw : M.mem n ω) (space : Ep_space_d κ n D)
    {m : Nat} {φ : Formula 1 (m + 1)} (hφ : Pr_sigma1_d φ) (cφ : φ.FreeClosed)
    (η : Env (smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := R) pred.1.2.1) m) :
    ∃ dY : M.mem D Y, ∃ e : M.Domain, M.mem e Y ∧ M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) e D κ ∧
      ∃ T : M.Domain, M.mem T Y ∧ ∀ x, M.mem x T ↔
        ∃ hx : M.mem x D, Formula.satisfies
          (η.push ⟨x, ja_value_trans_l (ZF.models_kpi_l Z) level D (stage.initial D dY) x hx⟩) φ := by
  let N := smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := R) pred.1.2.1
  have trans := ja_value_trans_l (ZF.models_kpi_l Z) level
  have lowC x (hx : M.mem x ρ) := stage.initial x ((stage.height x).mp hx).1
  have limρ := ja_pr1_limit_l Z hw oa level lowC projectum
  obtain_dep ⟨e, dY, eY, index, tests⟩ :=
    Ra_r1_d.cover_positive_support_tests_l Z hw stage closed projectum κρ lim nw space
  have dC := stage.initial D dY
  have eC := stage.initial e eY
  let ρ₀ : Env N (m + 2) := ⟨Fin.cases ⟨D, dC⟩ (Fin.cases ⟨e, eC⟩ η.bound), η.free⟩
  let guard : Formula 1 (m + 4) := .conj (.mem .newest (.bound 2))
    (rd_entry0_m .newest (.bound 1) (.bound 3))
  let arg : Fin (m + 1) → Term (m + 4) := Fin.cases .newest (fun j => .bound j.succ.succ.succ.succ)
  have dg : guard.IsDelta0 := .conj (.mem ..) (rd_entry0_delta_l ..)
  have cg : guard.FreeClosed := ⟨⟨rfl, rfl⟩, rd_entry0_m_freeClosed _ _ _ rfl rfl rfl⟩
  obtain_dep ⟨ψ, hψ, cψ, read⟩ := pr_s1_guard_l (.pure dg) (pr_base_closed_l guard cg) (hφ.bind_l arg)
    ((Definitional.Formula.freeClosed_bind_iff_of_closed arg (Fin.cases rfl (fun _ => rfl)) φ).mpr cφ)
  obtain_dep ⟨a, l, F, r, i, b, f, ha, iw, bw, ff, query⟩ := pr_s1_query_l Z hw pred trans
    (fun _ h => h) pC (.existsE hψ) cψ ρ₀ (fun j => (ρ₀.bound j).property)
  have fC := rd_finite_seq_mem_l Z hw (ja_value_closed_l (ZF.models_kpi_l Z) oa level).1 pC bw ff
  obtain_dep ⟨a', l', F', r', i', b', f', ha', iw', bw', ff', replay⟩ :=
    generated.recode_l Z hw oa level pred limρ lowC pC pC ha iw fC
  obtain_dep ⟨T, tY, result⟩ := tests a' l' F' r' i' b' f' ha' iw' bw' ff'
  have row (z x : N.Domain) : Formula.satisfies ((ρ₀.push z).push x) ψ ↔
      (M.mem x.val D ∧ Rd_entry_d x.val z.val e) ∧ Formula.satisfies (η.push x) φ := by
    have base : Formula.satisfies ((ρ₀.push z).push x) (pr_base_m guard) ↔
        M.mem x.val D ∧ Rd_entry_d x.val z.val e := by
      rw [pr_base_sat_l (kp_pair_l (ZF.modelsKP Z)) (ZF.modelsKP Z) pred trans _ _ dg]
      simp only [guard, Formula.satisfies_conj_iff, Formula.satisfies_mem_iff, rd_entry0_sat_l Z.1, pr_eval_l] <;> rfl
    have truth : Formula.satisfies ((ρ₀.push z).push x) (φ.bind arg) ↔ Formula.satisfies (η.push x) φ := by
      refine (Formula.satisfies_bind_closed_l ⟨φ, cφ⟩ _ .newest arg).trans ?_
      apply Formula.closed_env_l _ cφ
      funext j
      exact Fin.cases rfl (fun _ => rfl) j
    exact (read ((ρ₀.push z).push x)).trans (and_congr base truth)
  have test (z : N.Domain) : Ssk_wit_d (kp_pair_l (ZF.modelsKP Z)) ω c C p a' i' f' z.val ↔
      ∃ x : N.Domain, (M.mem x.val D ∧ Rd_entry_d x.val z.val e) ∧ Formula.satisfies (η.push x) φ :=
    (replay z.val z.property).trans ((query z).trans ((Formula.satisfies_exists_iff ..).trans
      (exists_congr fun x => row z x)))
  have zC {x z : M.Domain} (xz : Rd_entry_d x z e) :=
    lowC z (projectum.1.transitive κ κρ z (index.1.output_mem_of_pairMember xz))
  refine ⟨dY, e, eY, index, T, tY, fun x => (result x).trans ⟨?_, ?_⟩⟩
  · rintro ⟨xD, z, xz, yes⟩
    obtain_dep ⟨y, ⟨_, yz⟩, truth⟩ := (test ⟨z, zC xz⟩).mp yes
    have eq := index.2 y.val x z yz xz
    have same : y = ⟨x, trans D dC x xD⟩ := Subtype.ext eq
    exact ⟨xD, same ▸ truth⟩
  · rintro ⟨xD, truth⟩
    obtain_dep ⟨z, _, xz⟩ := index.1.2.2 x xD
    exact ⟨xD, z, xz, (test ⟨z, zC xz⟩).mpr
      ⟨⟨x, trans D dC x xD⟩, ⟨xD, xz⟩, truth⟩⟩

theoremₛ positive_root_code_output_l
    {κ D e x z : M.Domain} (hfn : M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) e D κ)
    (hxz : Rd_entry_d x z e) : M.mem z κ := by
  exact hfn.1.output_mem_of_pairMember hxz

theoremₛ positive_root_code_injective_l
    {κ D e x y z : M.Domain} (hfn : M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) e D κ)
    (hxz : Rd_entry_d x z e) (hyz : Rd_entry_d y z e) : x = y := by
  exact hfn.2 x y z hxz hyz

theoremₛ js_cover_positive_degree_reduct_coded_matrix_l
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
    {m : Nat} {ψ : Formula 1 (m + 2)}
    (hψ : Pr_sigma1_d ψ) (cψ : ψ.FreeClosed)
    (cφ : (Definitional.Formula.existsE ψ).FreeClosed)
    (η : Env (smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := B) pred.1.2.1) m)
    (η' : Env (smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := B') pred'.1.2.1) m)
    (parameters : ∀ j, Rd_entry_d (η.bound j).val (η'.bound j).val π) :
    ∃ dC' : M.MemberSubset D C', ∃ a' U U' T e,
      Rd_entry_d a a' σ ∧ Ei_d ω L' a' ∧ Rd_entry_d a U F ∧ Rd_entry_d a' U' F' ∧
      M.mem T Y ∧ M.mem T C ∧ M.mem T C' ∧ M.MemberSubset T D ∧ Rd_entry_d T T σ ∧
      (M.mem T U ↔ M.mem T U') ∧ (∀ x, M.mem x T → Rd_entry_d x x π) ∧
      (∀ x, M.mem x T ↔ ∃ hx : M.mem x D,
        Formula.satisfies (η'.push ⟨x, dC' x hx⟩) (.existsE ψ)) ∧
      M.mem e Y ∧ M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) e D κ ∧
      (∀ x, M.mem x T ↔ ∃ (hx : M.mem x D) (z : M.Domain),
        Rd_entry_d x z e ∧
        Formula.satisfies (η'.push ⟨x, dC' x hx⟩) (.existsE ψ)) ∧
      ∀ x, M.mem x T →
        ∃ (hx : M.mem x D) (hxY : M.mem x Y) (hxC : M.mem x C)
          (w : M.Domain) (hw : M.mem w C)
          (w' : M.Domain) (hw' : M.mem w' C')
          (code z E f : M.Domain),
          Rd_entry_d w w' π ∧
          Formula.satisfies ((η.push ⟨x, stage.initial x hxY⟩).push ⟨w, hw⟩) ψ ∧
          Formula.satisfies ((η'.push ⟨x, dC' x hx⟩).push ⟨w', hw'⟩) ψ ∧
          M.mem z ω ∧ Sc_num_d (kp_pair_l (ZF.modelsKP Z)) ω code z ∧
          M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) f ω C' ∧ M.mem f E ∧
          M.IsFunctionSpace (kp_pair_l (ZF.modelsKP Z)) E ω C' ∧ Satisfies_d (kp_pair_l (ZF.modelsKP Z)) ω H' code f ∧
          ∃ zTruth : M.Domain, Rd_entry_d x zTruth e := by
  obtain_dep ⟨dC', a', U, U', T, aa', support', aU, aU', tY, tC, tC', sub, tt,
      measure, fixed, read, witness⟩ :=
    js_cover_positive_degree_reduct_witness_l Z source target mc mc' root critical pred pred' lift
      oa level stage closed projectum pC generated κρ lim owner owner' mo mo' map κfixed low
      length extender agree agree' family family' nw space support supportFn hψ cψ cφ
      η η' parameters
  obtain_dep ⟨dY, e, eY, index, T₀, tY₀, read₀⟩ :=
    Ra_r1_d.cover_positive_support_code_l Z source.omega oa level pred stage closed projectum
      pC generated κρ lim nw space (.existsE hψ) cφ η
  have fixedD := js_cover_positive_degree_space_fixed_l Z source target mc mc' root critical nw space
  have hread (x : M.Domain) : M.mem x T ↔ M.mem x T₀ := by
    constructor
    · intro hxT
      have hxD := sub x hxT
      have hxY : M.mem x Y :=
        ja_value_trans_l (ZF.models_kpi_l Z) stage.level D dY x hxD
      have targetTruth := ((read x).mp hxT).2
      have sourceTruth : Formula.satisfies (η.push ⟨x, stage.initial x hxY⟩) (.existsE ψ) :=
        (lift.source (.existsE ψ) cφ (.existsE hψ)
          (η.push ⟨x, stage.initial x hxY⟩) (η'.push ⟨x, dC' x hxD⟩)
          (Fin.cases (fixedD x hxD) parameters)).mpr targetTruth
      exact (read₀ x).mpr ⟨hxD, sourceTruth⟩
    · intro hxT₀
      obtain_dep ⟨hxD, sourceTruth⟩ := (read₀ x).mp hxT₀
      have hxY : M.mem x Y :=
        ja_value_trans_l (ZF.models_kpi_l Z) stage.level D dY x hxD
      have targetTruth : Formula.satisfies (η'.push ⟨x, dC' x hxD⟩) (.existsE ψ) :=
        (lift.source (.existsE ψ) cφ (.existsE hψ)
          (η.push ⟨x, stage.initial x hxY⟩) (η'.push ⟨x, dC' x hxD⟩)
          (Fin.cases (fixedD x hxD) parameters)).mp sourceTruth
      exact (read x).mpr ⟨hxD, targetTruth⟩
  have codedRead : ∀ x, M.mem x T ↔ ∃ (hx : M.mem x D) (z : M.Domain),
      Rd_entry_d x z e ∧
      Formula.satisfies (η'.push ⟨x, dC' x hx⟩) (.existsE ψ) := by
    intro x
    constructor
    · intro hxT
      have hxT₀ := (hread x).mp hxT
      obtain_dep ⟨hxD, sourceTruth⟩ := (read₀ x).mp hxT₀
      obtain_dep ⟨z, _, hxz⟩ := index.1.2.2 x hxD
      have hxY : M.mem x Y :=
        ja_value_trans_l (ZF.models_kpi_l Z) stage.level D dY x hxD
      have targetTruth : Formula.satisfies (η'.push ⟨x, dC' x hxD⟩) (.existsE ψ) :=
        (lift.source (.existsE ψ) cφ (.existsE hψ)
          (η.push ⟨x, stage.initial x hxY⟩) (η'.push ⟨x, dC' x hxD⟩)
          (Fin.cases (fixedD x hxD) parameters)).mp sourceTruth
      exact ⟨hxD, z, hxz, targetTruth⟩
    · rintro ⟨hxD, z, hxz, targetTruth⟩
      have hxY : M.mem x Y :=
        ja_value_trans_l (ZF.models_kpi_l Z) stage.level D dY x hxD
      have sourceTruth : Formula.satisfies (η.push ⟨x, stage.initial x hxY⟩) (.existsE ψ) :=
        (lift.source (.existsE ψ) cφ (.existsE hψ)
          (η.push ⟨x, stage.initial x hxY⟩) (η'.push ⟨x, dC' x hxD⟩)
          (Fin.cases (fixedD x hxD) parameters)).mpr targetTruth
      exact (hread x).mpr ((read₀ x).mpr ⟨hxD, sourceTruth⟩)
  refine ⟨dC', a', U, U', T, e, aa', support', aU, aU', tY, tC, tC', sub, tt,
    measure, fixed, read, eY, index, codedRead, ?_⟩
  intro x hxT
  obtain_dep ⟨hxD, hxY, hxC, w, hw, w', hw', code, z, E, f, hww', sourceMatrix,
      targetMatrix, hz, hnum, hfC', hfE, hE, hsat⟩ := witness x hxT
  obtain_dep ⟨zTruth, _, hxzTruth⟩ := index.1.2.2 x hxD
  exact ⟨hxD, hxY, hxC, w, hw, w', hw', code, z, E, f, hww', sourceMatrix,
    targetMatrix, hz, hnum, hfC', hfE, hE, hsat, zTruth, hxzTruth⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
