import Conjectures.YesMetaSetTheory.JensenSteelStackAmbientReductAndOmission.StackAmbientReduct
import Conjectures.YesMetaSetTheory.JensenSteelStackSecondProjectum.StackProjectum
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateBoundedFinite

/-! # 同一环境逆坍塌恢复实际第二遗漏集

在固定序数截口以下搬运原生查询。程序码和空列由环境图固定，实际打包参数
沿同一图取原像。共同层若含坍塌的载体和主码，可用这两个集合实际分离，
得到原来的遗漏集。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

private theoremₛ js_stack_reduct_trace_separation_l
    {E w W B P e T δ D : M.Domain}
    (ow : M.IsOrdinal w) (base : Ja_value_d E w W) (bw : M.mem B W) (pw : M.mem P W)
    (tb : M.TransitiveSet B) (src : Spred_d (kp_pair_l (ZF.modelsKP Z)) e B P T) (dB : M.mem δ B)
    {n : Nat} {p : Formula 1 (n + 1)} (hp : Pr_sigma1_d p) (cp : p.FreeClosed)
    (ρ : Env (smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := T) src.1.2.1) n)
    (read : ∀ x, M.mem x D ↔ ∃ hx : M.mem x δ,
      Formula.satisfies (ρ.push ⟨x, tb δ dB x hx⟩) p) : M.mem D W := by
  let slot : Fin (n + 1) → Fin (n + 3) := Fin.cases 0 (fun i => i.succ.succ.succ)
  let carrierTerm : Term (n + 3) := .bound 1
  let predicateTerm : Term (n + 3) := .bound 2
  obtain ⟨q, dq, cq, trace⟩ := pr_trace_sigma_l (kp_pair_l (ZF.modelsKP Z)) hp cp slot carrierTerm predicateTerm rfl rfl
  let φ : Delta0UnarySchema (n + 2) := { code := closedₛ[cq] q, delta0 := dq.of_open_l cq }
  let η : Env M (n + 2) := ⟨Fin.cases B (Fin.cases P (fun i => (ρ.bound i).val)), fun _ => B⟩
  have tw := ja_value_trans_l (ZF.models_kpi_l Z) base
  have parameters : ∀ i, M.mem (η.bound i) W :=
    Fin.cases bw (Fin.cases pw (fun i => tw B bw (ρ.bound i).val (ρ.bound i).property))
  have sat x (hx : M.mem x δ) : φ.toUnarySchema.denote η x ↔
      Formula.satisfies (ρ.push ⟨x, tb δ dB x hx⟩) p := by
    let y : {v // M.mem v B} := ⟨x, tb δ dB x hx⟩
    let θ := ρ.push y
    have context : Pr_trace_env_d (kp_pair_l (ZF.modelsKP Z)) (hs := src) slot carrierTerm predicateTerm θ (η.push x) :=
      ⟨tb, fun _ h => h, Fin.cases ⟨rfl, y.property⟩ (fun i => ⟨rfl, (ρ.bound i).property⟩),
        fun _ _ => Iff.rfl⟩
    have query := trace (ZF.modelsKP Z) src tb θ
    rw [UnarySchema.denote_iff]
    change Formula.satisfies (η.push x) (Definitional.ClosedFormula.of_open q cq).erase ↔ _
    rw [Definitional.ClosedFormula.erase_of_open]
    refine ⟨query.1 _ context, ?_⟩
    intro h
    obtain ⟨L, witnesses⟩ := query.2 h
    exact witnesses _ context (fun v _ => v.property)
  obtain_dep ⟨D', dW, separated⟩ := ja_separation_l Z ow base (tw B bw δ dB) φ η parameters
  have eq : D = D' := Z.1.eq_of_same_members D D' fun x => by
    rw [read x, separated x]
    exact ⟨fun ⟨hx, h⟩ => ⟨hx, (sat x hx).mpr h⟩, fun ⟨hx, h⟩ => ⟨hx, (sat x hx).mp h⟩⟩
  exact eq.symm ▸ dW

/-- 在原第一主码上读取原查询。经同一环境逆坍塌下拉参数和有界真值，
    可用坍塌后的载体与主码在共同 Jensen 层内分离出同一集合。 -/
theoremₛ js_stack_native_sigma1_mem_of_ambient_l
    {ω H U c d R S π A α e C Ω p t X Q f V B P E w W
      δ D u₀ a₀ i₀ s₀ u a i s n G r : M.Domain}
    (hw : M.IsOmega ω) (th : M.TransitiveSet H) (tu : M.TransitiveSet U)
    (source : Smem_d (kp_pair_l (ZF.modelsKP Z)) c H R) (target : Smem_d (kp_pair_l (ZF.modelsKP Z)) d U S) (ambient : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c d H U π)
    (first : Ra_r1_d (ZF.modelsKP Z) ω A α e C Ω p t X Q f V) (amen : Ra_closed_d Q X)
    (bx : Rd_entry_d B X π) (pq : Rd_entry_d P Q π)
    (ow : M.IsOrdinal w) (base : Ja_value_d E w W) (bw : M.mem B W) (pw : M.mem P W)
    (dx : M.mem δ X) (dd : Rd_entry_d δ δ π)
    (fixed : ∀ x, M.mem x δ → Rd_entry_d x x π)
    (uu : Rd_entry_d u₀ u π) (aa : Rd_entry_d a₀ a π)
    (ii : Rd_entry_d i₀ i π) (ss : Rd_entry_d s₀ s π)
    (ux : M.mem u X) (ax : M.mem a X) (ix : M.mem i X) (sx : M.mem s X)
    (program : Ss1_formula_d (kp_pair_l (ZF.modelsKP Z)) ω a n G r) (iw : M.mem i ω)
    (read : ∀ x, M.mem x D ↔ M.mem x δ ∧ Ssk_wit_d (kp_pair_l (ZF.modelsKP Z)) ω f X u a i s x) :
    M.mem D W := by
  have tx := ja_value_trans_l (ZF.models_kpi_l Z) first.level
  obtain_dep ⟨g, T, j, Y, F, tb, small, elem, graph, values, iso, inverse, mark⟩ :=
    js_stack_ambient_reduct_collapse_l Z hw th tu source target ambient tx first.model bx pq
  have pull {x y : M.Domain} (xy : Rd_entry_d x y π) (hy : M.mem y X) : M.mem x B :=
    (ambient.member_l (kp_pair_l (ZF.modelsKP Z)) Z hw source target xy bx).mpr hy
  have lift {x y : M.Domain} (xy : Rd_entry_d x y π) (hy : M.mem y X) : Rd_entry_d x y j :=
    (graph x y).mpr ⟨pull xy hy, xy⟩
  have db := pull dd dx
  let ρ : Env (smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := T) small.1.2.1) 4 :=
    ⟨Fin.cases ⟨u₀, pull uu ux⟩ (Fin.cases ⟨a₀, pull aa ax⟩
      (Fin.cases ⟨i₀, pull ii ix⟩ (fun _ => ⟨s₀, pull ss sx⟩))), fun _ => ⟨u₀, pull uu ux⟩⟩
  let η : Env (smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := V) first.model.1.2.1) 4 :=
    ⟨Fin.cases ⟨u, ux⟩ (Fin.cases ⟨a, ax⟩ (Fin.cases ⟨i, ix⟩ (fun _ => ⟨s, sx⟩))),
      fun _ => ⟨u, ux⟩⟩
  have same : ∀ v, Rd_entry_d (ρ.bound v).val (η.bound v).val j :=
    Fin.cases (lift uu ux) (Fin.cases (lift aa ax) (Fin.cases (lift ii ix) (fun _ => lift ss sx)))
  have witness x (hx : M.mem x δ) :
      Formula.satisfies (ρ.push ⟨x, tb δ db x hx⟩) pr_swt_m ↔ Ssk_wit_d (kp_pair_l (ZF.modelsKP Z)) ω f X u a i s x :=
    (elem.source _ pr_swt_closed_l pr_swt_sigma1_l (ρ.push ⟨x, tb δ db x hx⟩)
      (η.push ⟨x, tx δ dx x hx⟩) (Fin.cases (lift (fixed x hx) (tx δ dx x hx)) same)).trans
      (pr_swt_read_of_cuts_l Z hw first.index.1 first.level first.model
        (fun C cX _ D cut => amen.2 C cX D cut) (η.push ⟨x, tx δ dx x hx⟩) program iw)
  refine js_stack_reduct_trace_separation_l Z (D := D) ow base bw pw tb small db pr_swt_sigma1_l
    pr_swt_closed_l ρ (fun x => (read x).trans ?_)
  exact ⟨fun ⟨hx, yes⟩ => ⟨hx, (witness x hx).mpr yes⟩,
    fun ⟨hx, yes⟩ => ⟨hx, (witness x hx).mp yes⟩⟩

private theoremₛ js_stack_ambient_formula_fixed_l
    {ω H U c d R S π a n G r : M.Domain}
    (hw : M.IsOmega ω) (th : M.TransitiveSet H) (tu : M.TransitiveSet U)
    (source : Smem_d (kp_pair_l (ZF.modelsKP Z)) c H R) (target : Smem_d (kp_pair_l (ZF.modelsKP Z)) d U S) (ambient : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c d H U π)
    (rud : Rd_closed_d H) (wh : M.mem ω H) (program : Ss1_formula_d (kp_pair_l (ZF.modelsKP Z)) ω a n G r) :
    Rd_entry_d a a π := by
  obtainₛ z, empty := ⟪∅[M]⟫
  have left := source.empty_pred_l (kp_pair_l (ZF.modelsKP Z)) empty
  have right := target.empty_pred_l (kp_pair_l (ZF.modelsKP Z)) empty
  have map : Spred_s0map_d (kp_pair_l (ZF.modelsKP Z)) c R d S π left.1 right.1 :=
    ⟨ambient.1, fun p closed _ ρ η same => smap_source_l (kp_pair_l (ZF.modelsKP Z)) Z hw source.1 target.1 ambient p closed ρ η same⟩
  obtain_dep ⟨V, rank⟩ := ZF.v_exists_l (kp_pair_l (ZF.modelsKP Z)) Z (hw.isOrdinal (ZF.modelsKP Z))
  have av := rd_sformula_mem_l Z hw (rd_v_limit_closed_l Z (hw.isLimitOrdinal (ZF.modelsKP Z)) rank)
    (fun i iw => ZF.v_ordinal_mem_l (kp_pair_l (ZF.modelsKP Z)) Z rank iw) program.1
  exact map.hf_fixed_l Z hw rank left right th tu rud (fun i iw => th ω wh i iw) a av

/-- 一个反射环境排除其固定截口以下的实际第二遗漏点。只需捕获真正的
    单一打包参数。公式码、更新槽和空赋值在同一图上自动固定。 -/
theoremₛ js_stack_second_reduct_beyond_ambient_cut_l
    {ω H U c d R S π A α e C Ω p t X Q f V B P E w W ξ : M.Domain}
    (hw : M.IsOmega ω) (th : M.TransitiveSet H) (tu : M.TransitiveSet U)
    (source : Smem_d (kp_pair_l (ZF.modelsKP Z)) c H R) (target : Smem_d (kp_pair_l (ZF.modelsKP Z)) d U S) (ambient : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c d H U π)
    (rud : Rd_closed_d H) (wh : M.mem ω H)
    (first : Ra_r1_d (ZF.modelsKP Z) ω A α e C Ω p t X Q f V) (amen : Ra_closed_d Q X)
    (bx : Rd_entry_d B X π) (pq : Rd_entry_d P Q π)
    (ow : M.IsOrdinal w) (base : Ja_value_d E w W) (bw : M.mem B W) (pw : M.mem P W)
    (inside : M.MemberSubset W X) (oξ : M.IsOrdinal ξ) (ξΩ : M.MemberSubset ξ Ω)
    (fixed : ∀ x, M.mem x ξ → Rd_entry_d x x π)
    (capture : ∀ {δ u D}, Ra_pr1_d (ZF.modelsKP Z) ω f X δ → M.mem δ ξ →
      Ra_s1_p_subset_d (ZF.modelsKP Z) ω f X δ u D → ¬ M.mem D X → ∃ u₀, Rd_entry_d u₀ u π) :
    ∃ σ u γ Y L b N D, Ra_pr1_d (ZF.modelsKP Z) ω f X σ ∧ M.MemberSubset ξ σ ∧ M.MemberSubset σ Ω ∧
      Ra_r1_d (ZF.modelsKP Z) ω A t f X σ u γ Y L b N ∧ ¬ M.mem L X ∧
      Ra_s1_p_subset_d (ZF.modelsKP Z) ω f X σ u D ∧ ¬ M.mem D X := by
  obtain_dep ⟨σ, u, γ, Y, L, b, N, D, projectum, bound, second, missing, packed, absent⟩ :=
    first.second_reduct_of_amenable_l Z hw amen
  have lower : M.MemberSubset ξ σ := by
    rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z) projectum.1 oξ with eq | lt | gt
    · exact fun x hx => eq.symm ▸ hx
    · exfalso
      obtain_dep ⟨u₀, uu⟩ := capture projectum lt packed absent
      obtain_dep ⟨ux, a, n, G, r, i, iw, z, zw, _, program, read⟩ := packed
      have aa := js_stack_ambient_formula_fixed_l Z hw th tu source target ambient rud wh program
      have numbers := ambient.natural_l Z hw th tu source target wh
      have ax := ja_sformula_mem_l Z hw first.index.1 first.level ux program.1
      obtain_dep ⟨ω', hw', nat⟩ := KPi.exists_omega_l (ZF.models_kpi_l Z)
      have numberIn x (hx : M.mem x ω) : M.mem x X :=
        ja_natural_mem_l Z first.level ux ((nat x).mp ((hw'.eq_l Z.1 hw).symm ▸ hx))
      have σX := ((first.height σ).mp (ξΩ σ lt)).1
      exact absent (inside D (js_stack_native_sigma1_mem_of_ambient_l Z hw th tu source target
        ambient first amen bx pq ow base bw pw σX (fixed σ lt)
        (fun x hx => fixed x (oξ.transitive σ lt x hx)) uu aa (numbers i iw) (numbers z zw)
        ux ax (numberIn i iw) (numberIn z zw) program iw read))
    · exact projectum.1.transitive ξ gt
  exact ⟨σ, u, γ, Y, L, b, N, D, projectum, lower, bound, second, missing, packed, absent⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
