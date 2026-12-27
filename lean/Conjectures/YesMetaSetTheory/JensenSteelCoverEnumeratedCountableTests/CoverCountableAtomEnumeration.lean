import Conjectures.YesMetaSetTheory.JensenSteelCoverEnumeratedCountableTests.CoverCountableQueryPool
import YesMetaZFC.Model.SetTheory.Internal.UniformizationSource

/-! # 从普通代表图构造可数测度原子表

查询使用两根中的三个原对象。代表图的实际定义域由源内分离获得，
其图、定义域和值域界的像从同一个反射嵌入读取。背景中按查询收集定宽码。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

private set_predicate Jca_rep_d / jca_rep_m (ω L π E A G x i m a D D' h h' R) in M :=
  ⟪rd_entry0_sat_l(x, i, E) ∧ rd_entry0_sat_l(i, a, A) ∧ rd_entry0_sat_l(i, h, G) ∧
    m ∈ ω ∧ Fn0_d(m, L, a) ∧ Fn0_d(D, R, h) ∧ rd_entry0_sat_l(D, D', π) ∧ rd_entry0_sat_l(h, h', π)⟫

private set_predicate Jca_atom_row_d / jca_atom_row_m (ω L π E₀ E₁ A G R₀ R₁ R₂ U q p) in M using Z.1 :=
  ⟪∃ x₀ x₁ x₂, Js_countable_query_d(q, x₀, x₁, x₂) ∧
    ∃ v : 26, rt_tuple_sat_l(v, p) ∧
      (∃ i₀, Jca_rep_d(ω, L, π, E₀, A, G, x₀, i₀, v[0] , v[3] , v[6] , v[7] , v[12] , v[13] , v[18] )) ∧
      (∃ i₁, Jca_rep_d(ω, L, π, E₀, A, G, x₁, i₁, v[1] , v[4] , v[8] , v[9] , v[14] , v[15] , v[20] )) ∧
      (∃ i₂, Jca_rep_d(ω, L, π, E₁, A, G, x₂, i₂, v[2] , v[5] , v[10] , v[11] , v[16] , v[17] , v[22] )) ∧
      rd_entry0_sat_l(v[18] , v[19] , π) ∧ rd_entry0_sat_l(v[20] , v[21] , π) ∧
      rd_entry0_sat_l(v[22] , v[23] , π) ∧ rd_entry0_sat_l(v[24] , v[25] , π) ∧
      Formula.satisfies_extensionalEq_iff_eq(v[18] , R₀) ∧ Formula.satisfies_extensionalEq_iff_eq(v[20] , R₁) ∧
      Formula.satisfies_extensionalEq_iff_eq(v[22] , R₂) ∧ Formula.satisfies_extensionalEq_iff_eq(v[24] , U)⟫

/-- 一条码记录保留原根编号上的同一支撑及同一代表。 -/
structure Js_countable_atom_edges_d (E₀ E₁ A G x₀ x₁ x₂ : M.Domain) (v : Fin 26 → M.Domain) : Prop where
  support : ∃ i, Rd_entry_d x₀ i E₀ ∧ Rd_entry_d i (v 3) A ∧ Rd_entry_d i (v 12) G
  family : ∃ i, Rd_entry_d x₁ i E₀ ∧ Rd_entry_d i (v 4) A ∧ Rd_entry_d i (v 14) G
  subset : ∃ i, Rd_entry_d x₂ i E₁ ∧ Rd_entry_d i (v 5) A ∧ Rd_entry_d i (v 16) G

private theoremₛ jca_rep_l {ω N V c R L S U A G X E x Y π : M.Domain}
    (hw : M.IsOmega ω) (tn : M.TransitiveSet N) (mem : Smem_d (kp_pair_l (ZF.modelsKP Z)) c N R) (theory : Sc_theory_d (kp_pair_l (ZF.modelsKP Z)) ω N R)
    (map : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) π N V) (support : Fseq_space_d (kp_pair_l (ZF.modelsKP Z)) ω L S)
    (indices : Fn0_d X ω E) (fA : Fn0_d ω S A) (fG : Fn0_d ω U G) (hx : M.mem x X)
    (typed : ∀ i h, Rd_entry_d x i E → Rd_entry_d i h G → M.mem h N ∧ ∃ D, Fn0_d D Y h) :
    ∃ i m a D D' h h', Jca_rep_d ω L π E A G x i m a D D' h h' Y := by
  obtain_dep ⟨i, hi, xi⟩ := indices.2.1 x hx
  obtain_dep ⟨a, aS, ia⟩ := fA.2.1 i hi
  obtain_dep ⟨h, _, ih⟩ := fG.2.1 i hi
  obtain_dep ⟨hN, D, hD⟩ := typed i h xi ih
  obtain_dep ⟨m, hm, fa⟩ := (support a).mp aS
  have dN := sc_function_domain_mem_l Z hw tn mem theory hN hD
  obtain_dep ⟨D', _, dD'⟩ := map.2.2 D dN
  obtain_dep ⟨h', _, hh'⟩ := map.2.2 h hN
  exact ⟨i, m, a, D, D', h, h', xi, ia, ih, hm, fn0_of_function_l (ZF.modelsKP Z) fa, hD, dD', hh'⟩

/-- 从原代表图构造查询到原子码的实际函数，值域精确由查询产生。 -/
theoremₛ js_cover_countable_original_atoms_l (CM : M.Models ZFC)
    {ω N V c R L S U Q X₀ X₁ H E₀ E₁ A G π R₀ R₁ R₂ W : M.Domain}
    (hw : M.IsOmega ω) (tn : M.TransitiveSet N) (mem : Smem_d (kp_pair_l (ZF.modelsKP Z)) c N R) (theory : Sc_theory_d (kp_pair_l (ZF.modelsKP Z)) ω N R)
    (map : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) π N V) (support : Fseq_space_d (kp_pair_l (ZF.modelsKP Z)) ω L S)
    (index₀ : Fn0_d X₀ ω E₀) (index₁ : Fn0_d X₁ ω E₁) (fA : Fn0_d ω S A) (fG : Fn0_d ω U G)
    (query : ∀ q, M.mem q Q → ∃ x₀ x₁ x₂, M.mem x₀ X₀ ∧ M.mem x₁ X₀ ∧ M.mem x₂ H ∧
      Js_countable_query_d q x₀ x₁ x₂)
    (overlap : M.MemberSubset H X₁)
    (indexTypes₀ : ∀ x i h, Rd_entry_d x i E₀ → Rd_entry_d i h G → M.mem h N ∧ ∃ D, Fn0_d D R₀ h)
    (indexTypes₁ : ∀ x i h, Rd_entry_d x i E₀ → Rd_entry_d i h G → M.mem h N ∧ ∃ D, Fn0_d D R₁ h)
    (indexTypes₂ : ∀ x, M.mem x H → ∀ i h, Rd_entry_d x i E₁ → Rd_entry_d i h G → M.mem h N ∧ ∃ D, Fn0_d D R₂ h)
    (r₀N : M.mem R₀ N) (r₁N : M.mem R₁ N) (r₂N : M.mem R₂ N) (wN : M.mem W N) :
    ∃ Atoms Raw, Fn0_d Q Atoms Raw ∧
      (∀ p, M.mem p Atoms → ∃ v : Fin 26 → M.Domain, Rt_tuple_d v p ∧ Js_countable_measure_atom_d ω L π v) ∧
      ∀ q p x₀ x₁ x₂, Rd_entry_d q p Raw → Js_countable_query_d q x₀ x₁ x₂ →
        ∃ v : Fin 26 → M.Domain, Rt_tuple_d v p ∧ Js_countable_atom_edges_d E₀ E₁ A G x₀ x₁ x₂ v ∧
          v 18 = R₀ ∧ v 20 = R₁ ∧ v 22 = R₂ ∧ v 24 = W := by
  let ρ : Env M 11 := ⟨fun i => [ω, L, π, E₀, E₁, A, G, R₀, R₁, R₂, W].get i, fun _ => ω⟩
  let φ : BinarySchema 11 := {
    code := closedₛ (jca_atom_row_m
      (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 6) (.bound 7)
      (.bound 8) (.bound 9) (.bound 10) (.bound 11) (.bound 12) (.bound 1) .newest) }
  have sat q p : φ.denote ρ q p ↔ Jca_atom_row_d ω L π E₀ E₁ A G R₀ R₁ R₂ W q p :=
    readₛ jca_atom_row_sat_l Z ..
  obtain_dep ⟨R₀', _, rr₀⟩ := map.2.2 R₀ r₀N
  obtain_dep ⟨R₁', _, rr₁⟩ := map.2.2 R₁ r₁N
  obtain_dep ⟨R₂', _, rr₂⟩ := map.2.2 R₂ r₂N
  obtain_dep ⟨W', _, ww⟩ := map.2.2 W wN
  obtain_dep ⟨Pool, Raw, raw, read⟩ := ZFC.collect_choice_l (kp_pair_l (ZF.modelsKP Z)) CM φ ρ Q (by
    intro q hq
    obtain_dep ⟨x₀, x₁, x₂, hx₀, hx₁, hx₂, code⟩ := query q hq
    obtain_dep ⟨i₀, m₀, a₀, D₀, D₀', h₀, h₀', left₀⟩ := jca_rep_l Z hw tn mem theory map
      support index₀ fA fG hx₀ (indexTypes₀ x₀)
    obtain_dep ⟨i₁, m₁, a₁, D₁, D₁', h₁, h₁', left₁⟩ := jca_rep_l Z hw tn mem theory map
      support index₀ fA fG hx₁ (indexTypes₁ x₁)
    obtain_dep ⟨i₂, m₂, a₂, D₂, D₂', h₂, h₂', right₂⟩ := jca_rep_l Z hw tn mem theory map
      support index₁ fA fG (overlap x₂ hx₂) (indexTypes₂ x₂ hx₂)
    let v : Fin 26 → M.Domain := fun i => [m₀, m₁, m₂, a₀, a₁, a₂, D₀, D₀', D₁, D₁', D₂, D₂',
      h₀, h₀', h₁, h₁', h₂, h₂', R₀, R₀', R₁, R₁', R₂, R₂', W, W'].get i
    obtain_dep ⟨p, pack⟩ := rt_tuple_exists_l (ZF.modelsKP Z) v
    exact ⟨p, (sat q p).mpr ⟨x₀, x₁, x₂, code, v, pack, ⟨i₀, left₀⟩, ⟨i₁, left₁⟩,
      ⟨i₂, right₂⟩, rr₀, rr₁, rr₂, ww, rfl, rfl, rfl, rfl⟩⟩)
  obtainₛ Atoms, ran := ⟪ranₛ(Raw)⟫ using (kp_pair_l (ZF.modelsKP Z)) via raw
  refine ⟨Atoms, Raw, (fn0_of_function_l (ZF.modelsKP Z) raw).retarget_l (fun q p qp => (ran p).mpr ⟨q, qp⟩), ?_, ?_⟩
  · intro p hp
    obtain_dep ⟨q, qp⟩ := (ran p).mp hp
    obtain_dep ⟨_, _, _, _, v, pack, left₀, left₁, right₂, b₀, b₁, b₂, bU, _, _, _, _⟩ :=
      (sat q p).mp (read q p qp)
    obtain_dep ⟨_, _, _, _, hm₀, fa₀, fh₀, d₀, h₀⟩ := left₀
    obtain_dep ⟨_, _, _, _, hm₁, fa₁, fh₁, d₁, h₁⟩ := left₁
    obtain_dep ⟨_, _, _, _, hm₂, fa₂, fh₂, d₂, h₂⟩ := right₂
    exact ⟨v, pack, ⟨hm₀, hm₁, hm₂, fa₀, fa₁, fa₂, d₀, d₁, d₂, h₀, h₁, h₂, fh₀, fh₁, fh₂, b₀, b₁, b₂, bU⟩⟩
  · intro q p x₀ x₁ x₂ qp code
    obtain_dep ⟨y₀, y₁, y₂, code', v, pack, left₀, left₁, right₂, _, _, _, _, e₀, e₁, e₂, eW⟩ :=
      (sat q p).mp (read q p qp)
    obtain ⟨rfl, rfl, rfl⟩ := code'.unique_l code
    obtain_dep ⟨i₀, xi₀, ia₀, ih₀, _, _, _, _, _⟩ := left₀
    obtain_dep ⟨i₁, xi₁, ia₁, ih₁, _, _, _, _, _⟩ := left₁
    obtain_dep ⟨i₂, xi₂, ia₂, ih₂, _, _, _, _, _⟩ := right₂
    exact ⟨v, pack, ⟨⟨i₀, xi₀, ia₀, ih₀⟩, ⟨i₁, xi₁, ia₁, ih₁⟩, ⟨i₂, xi₂, ia₂, ih₂⟩⟩,
      e₀, e₁, e₂, eW⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
