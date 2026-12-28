import Conjectures.YesMetaSetTheory.JensenSteelCoverCountableSavedActiveRow.CoverPositiveDegreeFormula
import Conjectures.YesMetaSetTheory.JensenSteelEarlyRootShift.CoverEarlyRootAtoms

/-! # 正度真值集沿两腿进入同一支撑的测度

Jensen–Steel 5.16，MSS 3.17。所属腿实际搬运支撑和测度行。
施加腿只使用原有限幂上的固定坐标以及带谓词的 Σ₁ 保持。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 正度查询的真值集同时属于两侧施加模型，并在其真实测度分量上同取测度一。 -/
theoremₛ js_cover_positive_degree_copy_test_l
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
    {m : Nat} {φ : Formula 1 (m + 1)} (hφ : Pr_sigma1_d φ) (cφ : φ.FreeClosed)
    (η : Env (smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := B) pred.1.2.1) m)
    (η' : Env (smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := B') pred'.1.2.1) m)
    (parameters : ∀ j, Rd_entry_d (η.bound j).val (η'.bound j).val π) :
    ∃ dC' : M.MemberSubset D C', ∃ a' U U' T,
      Rd_entry_d a a' σ ∧ Ei_d ω L' a' ∧ Rd_entry_d a U F ∧ Rd_entry_d a' U' F' ∧
      M.mem T Y ∧ M.mem T C' ∧ Rd_entry_d T T σ ∧ (M.mem T U ↔ M.mem T U') ∧
      ∀ x, M.mem x T ↔ ∃ hx : M.mem x D, Formula.satisfies (η'.push ⟨x, dC' x hx⟩) φ := by
  have fixed x (hx : M.mem x D) := js_cover_fixed_critical_tuple_l Z source target mc mc' root
    critical.image critical.fixed nw space hx
  have inside x (hx : M.mem x D) := lift.inject.1.output_mem_of_pairMember (fixed x hx)
  obtain_dep ⟨dY, T, tY, read⟩ := Ra_r1_d.cover_positive_support_formula_l Z source.omega oa level
    pred stage closed projectum pC generated κρ lim nw space hφ cφ η
  have sub : M.MemberSubset T D := by
    intro x hx
    obtain ⟨hxD, _⟩ := (read x).mp hx
    exact hxD
  have tO := (agree n D T nw space sub).mp (stage.initial T tY)
  have algebra := owner.algebra_l (ZF.modelsKP Z)
  have aO := sc_finite_function_l (ZF.modelsKP Z) owner.omega owner.transitive algebra.pair algebra.union
    owner.omega_mem (owner.transitive L (map.1.1.input_mem_of_pairMember length)) nw supportFn
  obtain_dep ⟨a', _, aa'⟩ := map.1.1.2.2 a aO
  have support' := ec_support_image_l Z owner.omega owner.transitive owner'.transitive mo mo' map
    owner.omega_mem length aa' support
  obtain_dep ⟨U, aU⟩ := family.total n a nw supportFn
  have uO := (rd_entry_transitive_l owner.transitive (map.1.1.input_mem_of_pairMember extender) aU).2
  obtain_dep ⟨U', _, uU'⟩ := map.1.1.2.2 U uO
  have aU' := (map.entry_l Z owner.omega owner.transitive owner'.transitive mo mo' aa' uU' extender).mp aU
  obtain_dep ⟨tt, measure⟩ := js_cover_early_root_measure_l Z owner owner' mo mo' map κfixed low
    nw space extender aa' family' aU aU' tO sub
  have tC' := (agree' n D T nw space sub).mpr (map.1.1.output_mem_of_pairMember tt)
  refine ⟨inside, a', U, U', T, aa', support', aU, aU', tY, tC', tt, measure, ?_⟩
  intro x
  exact (read x).trans (exists_congr fun hx =>
    lift.source φ cφ hφ
      (η.push ⟨x, ja_value_trans_l (ZF.models_kpi_l Z) level D (stage.initial D dY) x hx⟩) (η'.push ⟨x, inside x hx⟩)
      (Fin.cases (fixed x hx) parameters))

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
