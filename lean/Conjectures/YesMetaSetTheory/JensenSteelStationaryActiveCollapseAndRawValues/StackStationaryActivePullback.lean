import Conjectures.YesMetaSetTheory.JensenSteelStationaryActiveCollapseAndRawValues.StackActivePoolPullback

/-! # 同一个平稳壳对主动有界超幂的回拉

壳由原可数图的像选择，有限支撑空间沿同一个因子送往目标。目标初段已有的
有界坍塌在源端产生实际证书及良基关系。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin
open Definitional.Project Internal Ideal LargeCardinal
universe u
variable {M : Structure.{u}}

variable (V : M.Models ZFC)

/-- Select the original stationary hull and reflect each target collapse
    for the specified bounded pool through its factor. The target collapse
    can be supplied after the hull is chosen. -/
theoremₛ js_stack_stationary_active_pullback_l
    {ω Ω S A a C c R p T β L F w W X P e κ ℓ K₀ N B₀ E U₀ : M.Domain}
    (hw : M.IsOmega ω) (wΩ : M.mem ω Ω) (regular : M.IsRegularCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) Ω)
    (stationary : Oc_stationary_d Ω S)
    (oa : M.IsOrdinal a) (level : Ja_value_d A a C) (model : Spred_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) c C A R)
    (oβ : M.IsOrdinal β) (order : Ra_order_value_d A β C L)
    (seed : ∀ z, M.mem z T ↔ M.mem z Ω ∨ z = p)
    (generated : Ra_sw_hull_d (ZF.modelsKP (ZFC.models_zf_l V)) ω A C L T C)
    (base : Ja_value_d F w W)
    (good : ∀ γ H B D j b, M.mem γ S → Ra_c1_d (ZF.modelsKP (ZFC.models_zf_l V)) ω A a C γ p H B D j b →
      M.mem b w ∧ Ra_cut_d F B D)
    (count : M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) X ω) (embed : Spred_s1_emb_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) X P C A e)
    (trans : M.TransitiveSet X) (closed : Rd_closed_d X) (fix : Rd_entry_d ω ω e)
    (objects : ∀ i : Fin 7, M.mem ([κ, ℓ, K₀, N, B₀, E, U₀].get i) X)
    (sequences : Fseq_space_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω ℓ U₀) :
    ∃ γ H B D j b f, ∃ image : Fin 7 → M.Domain,
      M.mem γ S ∧ Ra_c1_d (ZF.modelsKP (ZFC.models_zf_l V)) ω A a C γ p H B D j b ∧ M.mem b w ∧ Ja_value_d F b B ∧
      M.mem B W ∧ Ra_cut_d F B D ∧ Spred_s1_emb_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) X P B D f ∧
      (∀ x y, Rd_entry_d x y e ↔ ∃ z, Rd_entry_d x z f ∧ Rd_entry_d z y j) ∧
      (∀ i : Fin 7, Rd_entry_d ([κ, ℓ, K₀, N, B₀, E, U₀].get i) (image i) f) ∧
      Fseq_space_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω (image 1) (image 6) ∧
      ∀ D' Q' Γ' v', M.mem D' B → M.mem Q' B → M.mem Γ' B → M.mem v' B →
        Eb_collapse_d ω (image 0) (image 1) (image 2) (image 3) (image 4) (image 5) D' Q' Γ' v' →
        ∃ A₀ Q₀ Γ₀ v₀, Eb_collapse_d ω κ ℓ K₀ N B₀ E A₀ Q₀ Γ₀ v₀ ∧ Wf_rel_d A₀ Q₀ ∧
          Rd_entry_d A₀ D' f ∧ Rd_entry_d Q₀ Q' f ∧ Rd_entry_d Γ₀ Γ' f ∧ Rd_entry_d v₀ v' f ∧
          ∀ u u' x x', Rd_entry_d u u' f → Rd_entry_d x x' f →
            (Rd_entry_d u x Q₀ ↔ Rd_entry_d u' x' Q') ∧
            (Rd_entry_d u x v₀ ↔ Rd_entry_d u' x' v') := by
  obtain_dep ⟨γ, H, B, D, j, b, f, γS, wγ, core, bw, segment, inside, trace, factor, graph, compose⟩ :=
    js_stack_stationary_initial_factor_l V hw wΩ regular stationary wΩ oa level model oβ order
      seed generated base good count embed
  have ffω : Rd_entry_d ω ω f := (graph ω ω).mpr ⟨ω, fix, core.fixed ω wγ⟩
  obtain_dep ⟨sx, RX, sb, RB, mx, mb, map⟩ := factor
  let original : Fin 7 → M.Domain := fun i => [κ, ℓ, K₀, N, B₀, E, U₀].get i
  have points (i : Fin 7) := map.inject.1.2.2 (original i) (objects i)
  let image (i : Fin 7) := Classical.choose (points i)
  have images (i : Fin 7) : Rd_entry_d (original i) (image i) f := (Classical.choose_spec (points i)).2
  have tb := ja_value_trans_l (ZF.models_kpi_l (ZFC.models_zf_l V)) segment
  have cb := (ja_value_closed_l (ZF.models_kpi_l (ZFC.models_zf_l V)) core.level.1 segment).1
  have seq' : Fseq_space_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω (image 1) (image 6) :=
    (js_s1_fseq_map_l (ZFC.models_zf_l V) mx mb map trans tb closed cb hw ffω (images 1) (images 6)).mp sequences
  refine ⟨γ, H, B, D, j, b, f, image, γS, core, bw, segment, inside, trace,
    ⟨sx, RX, sb, RB, mx, mb, map⟩, compose, images, seq', ?_⟩
  intro D' Q' Γ' v' dB qB gB vB target
  have params : ∀ i : Fin 8,
      Rd_entry_d ([ω, κ, ℓ, K₀, N, B₀, E, U₀].get i)
        ([ω, image 0, image 1, image 2, image 3, image 4, image 5, image 6].get i) f := by
    refine Fin.cases ffω (fun i => ?_)
    refine Fin.cases (images 0) (fun i => ?_) i
    refine Fin.cases (images 1) (fun i => ?_) i
    refine Fin.cases (images 2) (fun i => ?_) i
    refine Fin.cases (images 3) (fun i => ?_) i
    refine Fin.cases (images 4) (fun i => ?_) i
    refine Fin.cases (images 5) (fun i => ?_) i
    exact Fin.cases (images 6) (fun j => Fin.elim0 j) i
  exact js_active_pool_pullback_l (ZFC.models_zf_l V) mx mb map trans tb params sequences seq' target dB qB gB vB

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
