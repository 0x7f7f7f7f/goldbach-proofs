import Conjectures.YesMetaSetTheory.JensenSteelStationaryActiveCollapseAndRawValues.StackStationaryActivePool

/-! # 平稳壳中有界主动短超幂的回拉

节点集、代表关系、传递载体与求值图作为同一个 Σ₁ 存在式的见证回拉。
坍塌唯一性将这四个见证的像识别为目标初段中原有的四个对象。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- The target bounded collapse suffices to obtain the source collapse
    on the same extender and bounded function pool carried by the factor.
    Each of its four fields has the specified target field as its image. -/
theoremₛ js_active_pool_pullback_l
    {c d X P R Y T S f ω κ ℓ K₀ N B E U ω' κ' ℓ' K₁ N' B' E' U' D' Q' Γ' v' : M.Domain}
    (sx : Spred_d (kp_pair_l (ZF.modelsKP Z)) c X P R) (sy : Spred_d (kp_pair_l (ZF.modelsKP Z)) d Y T S)
    (map : Spred_s1map_d (kp_pair_l (ZF.modelsKP Z)) c R d S f sx.1 sy.1)
    (tx : M.TransitiveSet X) (ty : M.TransitiveSet Y)
    (params : ∀ i : Fin 8, Rd_entry_d
      ([ω, κ, ℓ, K₀, N, B, E, U].get i) ([ω', κ', ℓ', K₁, N', B', E', U'].get i) f)
    (seq : Fseq_space_d (kp_pair_l (ZF.modelsKP Z)) ω ℓ U) (seq' : Fseq_space_d (kp_pair_l (ZF.modelsKP Z)) ω' ℓ' U')
    (target : Eb_collapse_d ω' κ' ℓ' K₁ N' B' E' D' Q' Γ' v')
    (dY : M.mem D' Y) (qY : M.mem Q' Y) (gY : M.mem Γ' Y) (vY : M.mem v' Y) :
    ∃ D Q Γ v, Eb_collapse_d ω κ ℓ K₀ N B E D Q Γ v ∧ Wf_rel_d D Q ∧
      Rd_entry_d D D' f ∧ Rd_entry_d Q Q' f ∧ Rd_entry_d Γ Γ' f ∧ Rd_entry_d v v' f ∧
      ∀ u u' x x', Rd_entry_d u u' f → Rd_entry_d x x' f →
        (Rd_entry_d u x Q ↔ Rd_entry_d u' x' Q') ∧
        (Rd_entry_d u x v ↔ Rd_entry_d u' x' v') := by
  let matrix : Formula 1 12 := eb_collapse_m (.bound 4) (.bound 5) (.bound 6) (.bound 7)
    (.bound 8) (.bound 9) (.bound 10) (.bound 3) (.bound 2) (.bound 1) .newest (.bound 11)
  let sentence : Formula 1 8 := .existsE (.existsE (.existsE (.existsE (pr_base_m matrix))))
  have mdelta : matrix.IsDelta0 := eb_collapse_delta_l ..
  have mclosed : matrix.FreeClosed :=
    eb_collapse_m_freeClosed _ _ _ _ _ _ _ _ _ _ _ _
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  have closed : sentence.FreeClosed := pr_base_closed_l matrix mclosed
  have fields {b H A L : M.Domain} (s : Spred_d (kp_pair_l (ZF.modelsKP Z)) b H A L) (th : M.TransitiveSet H)
      (η : Env (smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := L) s.1.2.1) 8)
      (D Q Γ v : {x // M.mem x H})
      (sequences : Fseq_space_d (kp_pair_l (ZF.modelsKP Z)) (η.bound 0).val (η.bound 2).val (η.bound 7).val) :
      Formula.satisfies ((((η.push D).push Q).push Γ).push v) (pr_base_m matrix) ↔
        Eb_collapse_d (η.bound 0).val (η.bound 1).val (η.bound 2).val (η.bound 3).val
          (η.bound 4).val (η.bound 5).val (η.bound 6).val D.val Q.val Γ.val v.val := by
    rw [pr_base_sat_l (kp_pair_l (ZF.modelsKP Z)) (ZF.modelsKP Z) s th _ _ mdelta]
    exact eb_collapse_sat_l (ZF.modelsKP Z) _ (.bound 4) (.bound 5) (.bound 6) (.bound 7)
      (.bound 8) (.bound 9) (.bound 10) (.bound 3) (.bound 2) (.bound 1) .newest (.bound 11) sequences
  have read {b H A L : M.Domain} (s : Spred_d (kp_pair_l (ZF.modelsKP Z)) b H A L) (th : M.TransitiveSet H)
      (η : Env (smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := L) s.1.2.1) 8)
      (sequences : Fseq_space_d (kp_pair_l (ZF.modelsKP Z)) (η.bound 0).val (η.bound 2).val (η.bound 7).val) :
      Formula.satisfies η sentence ↔ ∃ D Q Γ v : {x // M.mem x H},
        Eb_collapse_d (η.bound 0).val (η.bound 1).val (η.bound 2).val (η.bound 3).val
          (η.bound 4).val (η.bound 5).val (η.bound 6).val D.val Q.val Γ.val v.val := by
    simp only [sentence, Formula.satisfies_exists_iff]
    constructor
    · rintro ⟨D, Q, Γ, v, h⟩
      exact ⟨D, Q, Γ, v, (fields s th η D Q Γ v sequences).mp h⟩
    · rintro ⟨D, Q, Γ, v, h⟩
      exact ⟨D, Q, Γ, v, (fields s th η D Q Γ v sequences).mpr h⟩
  let ρ : Env (smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := R) sx.1.2.1) 8 :=
    ⟨fun i => ⟨[ω, κ, ℓ, K₀, N, B, E, U].get i, map.inject.1.input_mem_of_pairMember (params i)⟩,
      fun _ => ⟨ω, map.inject.1.input_mem_of_pairMember (params 0)⟩⟩
  let η : Env (smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := S) sy.1.2.1) 8 :=
    ⟨fun i => ⟨[ω', κ', ℓ', K₁, N', B', E', U'].get i, map.inject.1.output_mem_of_pairMember (params i)⟩,
      fun _ => ⟨ω', map.inject.1.output_mem_of_pairMember (params 0)⟩⟩
  have move := map.source sentence closed (.existsE (.existsE (.existsE (.existsE (.bounded (.pure mdelta))))))
    ρ η params
  obtain_dep ⟨D, Q, Γ, v, owned⟩ := (read sx tx ρ seq).mp
    (move.mpr ((read sy ty η seq').mpr ⟨⟨D', dY⟩, ⟨Q', qY⟩, ⟨Γ', gY⟩, ⟨v', vY⟩, target⟩))
  obtain_dep ⟨D₁, d₁, dd⟩ := map.inject.1.2.2 D.val D.property
  obtain_dep ⟨Q₁, q₁, qq⟩ := map.inject.1.2.2 Q.val Q.property
  obtain_dep ⟨Γ₁, g₁, gg⟩ := map.inject.1.2.2 Γ.val Γ.property
  obtain_dep ⟨v₁, h₁, vv⟩ := map.inject.1.2.2 v.val v.property
  have moved := (map.s0_l (kp_pair_l (ZF.modelsKP Z))).source (pr_base_m matrix) (pr_base_closed_l matrix mclosed) (.pure mdelta)
    ((((ρ.push D).push Q).push Γ).push v)
    ((((η.push ⟨D₁, d₁⟩).push ⟨Q₁, q₁⟩).push ⟨Γ₁, g₁⟩).push ⟨v₁, h₁⟩)
    (Fin.cases vv (Fin.cases gg (Fin.cases qq (Fin.cases dd params))))
  have arrived : Eb_collapse_d ω' κ' ℓ' K₁ N' B' E' D₁ Q₁ Γ₁ v₁ :=
    (fields sy ty η ⟨D₁, d₁⟩ ⟨Q₁, q₁⟩ ⟨Γ₁, g₁⟩ ⟨v₁, h₁⟩ seq').mp
      (moved.mp ((fields sx tx ρ D Q Γ v seq).mpr owned))
  obtain ⟨eqD, eqQ, eqΓ, eqv⟩ := Eb_collapse_d.unique_l Z arrived target
  have nodes : Rd_entry_d D.val D' f := eqD ▸ dd
  have relation : Rd_entry_d Q.val Q' f := eqQ ▸ qq
  have carrier : Rd_entry_d Γ.val Γ' f := eqΓ ▸ gg
  have values : Rd_entry_d v.val v' f := eqv ▸ vv
  have wf : Wf_rel_d D.val Q.val := by
    obtain_dep ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, collapse, _⟩ := owned
    exact collapse.well_founded_l (ZF.modelsKP Z)
  refine ⟨D.val, Q.val, Γ.val, v.val, owned, wf, nodes, relation, carrier, values, ?_⟩
  intro u u' x x' uu xx
  exact ⟨(map.s0_l (kp_pair_l (ZF.modelsKP Z))).entry_l (ZF.modelsKP Z) sx sy tx ty uu xx relation,
    (map.s0_l (kp_pair_l (ZF.modelsKP Z))).entry_l (ZF.modelsKP Z) sx sy tx ty uu xx values⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
