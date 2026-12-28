import Conjectures.YesMetaSetTheory.JensenSteelCoverCommonCountableTests.CoverCountableTestRootReadback
import Conjectures.YesMetaSetTheory.JensenSteelCoverCountableSavedActiveRow.CoverReflectedCofinalityPullback

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

structure Js_countable_test_root_cofinality_bridge_d
    (ω N V π L K K' Slots Rows Sroot A₀ B₀ A B Pool Saved f g j₀ j₁
      E₀ E₁ X₀ X₁ Y₀ Y₁ G Hr η ν η' Wbar : M.Domain)
    (tbar : M.TransitiveSet Wbar) (abar : Sc_algebra_d Wbar) (ηWbar : M.mem η Wbar) : Prop where
  table : Js_countable_test_tables_d ω N L K K' π Slots Rows Sroot A₀ B₀ A B Pool Saved
  injection : M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) f ω L
  graph_mem : M.mem g N
  graph : Fn0_d ω K g
  order : ∀ i k x y s t, Rd_entry_d i x f → Rd_entry_d k y f →
    Rd_entry_d i s g → Rd_entry_d k t g → M.mem x y → M.mem s t
  realizes : ∀ i a T, Rd_entry_d i a A → Rd_entry_d i T B →
    ∃ r, M.mem r T ∧ Ec_eval_d ω K L f g a r
  left : Fn0_d X₀ Y₀ j₀
  right : Fn0_d X₁ Y₁ j₁
  read₀ : ∀ x y, Rd_entry_d x y j₀ ↔ M.mem x X₀ ∧ Jcr_value_d ω K L f g E₀ A B G x y
  read₁ : ∀ x y, Rd_entry_d x y j₁ ↔ M.mem x X₁ ∧ Jcr_value_d ω K L f g E₁ A B G x y
  agree : ∀ x, M.mem x Hr → ∀ y, Rd_entry_d x y j₀ ↔ Rd_entry_d x y j₁
  measured : ∀ i p W, Rd_entry_d i p Rows → Rd_entry_d i W Saved →
    ∀ v : Fin 26 → M.Domain, Rt_tuple_d v p →
    ∀ x₀ x₁ x₂ i₀ i₁ i₂ a F x,
      Rd_entry_d x₀ i₀ E₀ → Rd_entry_d x₁ i₁ E₀ → Rd_entry_d x₂ i₂ E₁ →
      Rd_entry_d i₀ (v 3) A₀ → Rd_entry_d i₁ (v 4) A₀ → Rd_entry_d i₂ (v 5) A₀ →
      Rd_entry_d i₀ (v 12) G → Rd_entry_d i₁ (v 14) G → Rd_entry_d i₂ (v 16) G →
      Rd_entry_d x₀ a j₀ → Rd_entry_d x₁ F j₀ → Rd_entry_d x₂ x j₁ →
      M.mem x₂ Hr → Fn0_d (v 18) (v 24) F →
      ∃ w : Fin 8 → M.Domain, ∃ T, Rt_tuple_d w W ∧
        Rd_entry_d x₂ x j₀ ∧ Rd_entry_d a T F ∧
        (M.mem x T ↔ Js_countable_measure_upper_d K' v w)
  reflected_cf : M.IsCofinality (kp_pair_l (ZF.modelsKP Z)) ν η'
  reflected_pointwise : ∀ y, M.mem y η' → ∃ x z, M.mem x η ∧ Rd_entry_d x z π ∧ M.mem y z
  reflected_sequences : ∃ s t, M.IsCofinalOrdinalSequence (kp_pair_l (ZF.modelsKP Z)) s ν η ∧
    M.IsCofinalOrdinalSequence (kp_pair_l (ZF.modelsKP Z)) t ν η' ∧ Rd_entry_d s t π ∧
    ∀ q y, Rd_entry_d q y t ↔ ∃ x, Rd_entry_d q x s ∧ Rd_entry_d x y π
  measurable_excluded : ¬ Measurable_d (rt_pair_l tbar ⟨⟨η, ηWbar⟩⟩ Z.1 abar.pair) ⟨η, ηWbar⟩

theoremₛ js_cover_countable_test_root_cofinality_bridge_l (CM : M.Models ZFC)
    {ω N V V₀ δ Proot Proot' π L K K' Atoms Slots Rows Sroot C U A₀ B₀ G E₀ E₁ X₀ X₁ Y₀ Y₁ Hr
      Wbar W P c d R Sc i η₀ η ν Ae Be Hc κ κ' η' cut cut' : M.Domain}
    (hw : M.IsOmega ω) (tN : M.TransitiveSet N) (tV : M.TransitiveSet V)
    (embRoot : Spred_emb_d (kp_pair_l (ZF.modelsKP Z)) ω N Proot V Proot' π) (rud : Rd_closed_d N)
    (closedRoot : Ec_closed_d ω N)
    (rank : V_d (kp_pair_l (ZF.modelsKP Z)) δ V₀) (limit : M.IsLimitOrdinal δ) (power : M.IsPowerSetOf V V₀)
    (ωL : M.MemberSubset ω L) (low : M.MemberSubset L V₀) (upper : M.MemberSubset L K')
    (fixedω : Rd_entry_d ω ω π) (fixed : ∀ i, M.mem i ω → Rd_entry_d i i π)
    (imageK : Rd_entry_d K K' π)
    (spaces : ∀ n, M.mem n ω → ∃ D, M.mem D N ∧ Ep_space_d K n D)
    (atoms : ∀ p, M.mem p Atoms → ∃ v, Rt_tuple_d v p ∧ Js_countable_measure_atom_d ω L π v)
    (sub : M.MemberSubset Slots ω) (rows : Fn0_d Slots Atoms Rows)
    (supports : Fseq_space_d (kp_pair_l (ZF.modelsKP Z)) ω L Sroot) (baseA : Fn0_d ω Sroot A₀) (baseB : Fn0_d ω C B₀)
    (baseHits : ∀ i a T, Rd_entry_d i a A₀ → Rd_entry_d i T B₀ →
      ∃ T', Rd_entry_d T T' π ∧ M.mem a T')
    (fG : Fn0_d ω U G) (index₀ : Fn0_d X₀ ω E₀) (index₁ : Fn0_d X₁ ω E₁)
    (outside₀ : ∀ x i, Rd_entry_d x i E₀ → ¬ M.mem i Slots)
    (outside₁ : ∀ x i, Rd_entry_d x i E₁ → ¬ M.mem i Slots)
    (types₀ : ∀ x i T h, Rd_entry_d x i E₀ → Rd_entry_d i T B₀ → Rd_entry_d i h G →
      ∃ Dom, Fn0_d Dom Y₀ h ∧ M.MemberSubset T Dom)
    (types₁ : ∀ x i T h, Rd_entry_d x i E₁ → Rd_entry_d i T B₀ → Rd_entry_d i h G →
      ∃ Dom, Fn0_d Dom Y₁ h ∧ M.MemberSubset T Dom)
    (overlap₀ : M.MemberSubset Hr X₀) (overlap₁ : M.MemberSubset Hr X₁)
    (sameRows : ∀ x, M.mem x Hr → ∀ i k a b h e,
      Rd_entry_d x i E₀ → Rd_entry_d x k E₁ → Rd_entry_d i a A₀ → Rd_entry_d k b A₀ →
      Rd_entry_d i h G → Rd_entry_d k e G → a = b ∧ h = e)
    (tw : M.TransitiveSet W) (tp : M.TransitiveSet P)
    (cw : Smem_d (kp_pair_l (ZF.modelsKP Z)) c W R) (cp : Smem_d (kp_pair_l (ZF.modelsKP Z)) d P Sc) (iteration : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c d W P i)
    (initialImage : Rd_entry_d η₀ η i) (initialCf : M.IsCofinality (kp_pair_l (ZF.modelsKP Z)) ν η₀)
    (iterationContinuous : ∀ y, M.mem y η →
      ∃ x z, M.mem x η₀ ∧ Rd_entry_d x z i ∧ M.mem y z)
    (embCof : Spred_emb_d (kp_pair_l (ZF.modelsKP Z)) ω N Ae V Be π) (crit : Wd_crit_d (kp_pair_l (ZF.modelsKP Z)) N π κ κ')
    (hull : M.IsRangeOf (kp_pair_l (ZF.modelsKP Z)) Hc π)
    (contains : ∀ a, (a = ν ∨ M.mem a ν) → M.mem a Hc) (closedCof : Ec_closed_d ν Hc)
    (tbar : M.TransitiveSet Wbar) (abar : Sc_algebra_d Wbar) (aw : Sc_algebra_d W)
    (weaselImage : Rd_entry_d Wbar W π) (reflectionImage : Rd_entry_d η η' π)
    (cutImage : Rd_entry_d cut cut' π) (lowCof : M.mem η cut) (ηWbar : M.mem η Wbar)
    (stable : ∀ μ (μW : M.mem μ W), M.mem μ cut' → M.IsCofinality (kp_pair_l (ZF.modelsKP Z)) ν μ →
      ¬ Measurable_d (rt_pair_l tw ⟨⟨μ, μW⟩⟩ Z.1 aw.pair) ⟨μ, μW⟩) :
    ∃ A B Pool Saved f g j₀ j₁,
      Js_countable_test_root_cofinality_bridge_d Z
        ω N V π L K K' Slots Rows Sroot A₀ B₀ A B Pool Saved f g j₀ j₁
        E₀ E₁ X₀ X₁ Y₀ Y₁ G Hr η ν η' Wbar tbar abar ηWbar := by
  obtain_dep ⟨A, B, Pool, Saved, f, g, j₀, j₁, table, ff, gN, fg, order, realizes,
    fj₀, fj₁, read₀, read₁, agree, measured⟩ :=
    js_cover_countable_test_roots_l Z CM hw tN tV embRoot rud closedRoot rank limit power ωL low upper
      fixedω fixed imageK spaces atoms sub rows supports baseA baseB baseHits fG index₀ index₁
      outside₀ outside₁ types₀ types₁ overlap₀ overlap₁ sameRows
  obtain_dep ⟨reflectedCf, pointwise, sequences, excluded⟩ :=
    js_cover_reflected_cofinal_pullback_measurable_excluded_l Z hw tw tp cw cp iteration initialImage
      initialCf iterationContinuous tN tV embCof crit hull contains closedCof tbar abar aw weaselImage
      reflectionImage cutImage lowCof ηWbar stable
  exact ⟨A, B, Pool, Saved, f, g, j₀, j₁,
    ⟨table, ff, gN, fg, order, realizes, fj₀, fj₁, read₀, read₁, agree, measured,
      reflectedCf, pointwise, sequences, excluded⟩⟩

theoremₛ js_cover_countable_test_root_cofinality_row_l
    {ω N V π L K K' Slots Rows Sroot A₀ B₀ A B Pool Saved f g j₀ j₁
      E₀ E₁ X₀ X₁ Y₀ Y₁ G Hr η ν η' Wbar : M.Domain}
    (tbar : M.TransitiveSet Wbar) (abar : Sc_algebra_d Wbar) (ηWbar : M.mem η Wbar)
    (bridge : Js_countable_test_root_cofinality_bridge_d Z
      ω N V π L K K' Slots Rows Sroot A₀ B₀ A B Pool Saved f g j₀ j₁
      E₀ E₁ X₀ X₁ Y₀ Y₁ G Hr η ν η' Wbar tbar abar ηWbar)
    {slot p Wrow x₀ x₁ x₂ i₀ i₁ i₂ a F x : M.Domain}
    (v : Fin 26 → M.Domain)
    (ip : Rd_entry_d slot p Rows) (iW : Rd_entry_d slot Wrow Saved) (pack : Rt_tuple_d v p)
    (xi₀ : Rd_entry_d x₀ i₀ E₀) (xi₁ : Rd_entry_d x₁ i₁ E₀) (xi₂ : Rd_entry_d x₂ i₂ E₁)
    (a₀ : Rd_entry_d i₀ (v 3) A₀) (a₁ : Rd_entry_d i₁ (v 4) A₀) (a₂ : Rd_entry_d i₂ (v 5) A₀)
    (h₀ : Rd_entry_d i₀ (v 12) G) (h₁ : Rd_entry_d i₁ (v 14) G) (h₂ : Rd_entry_d i₂ (v 16) G)
    (val₀ : Rd_entry_d x₀ a j₀) (val₁ : Rd_entry_d x₁ F j₀) (val₂ : Rd_entry_d x₂ x j₁)
    (common : M.mem x₂ Hr) (family : Fn0_d (v 18) (v 24) F) :
    ∃ w : Fin 8 → M.Domain, ∃ T, Rt_tuple_d w Wrow ∧
      Js_countable_measure_record_d ω L K K' π v w ∧
      Rd_entry_d x₂ x j₀ ∧ Rd_entry_d a T F ∧
      (M.mem x T ↔ Js_countable_measure_upper_d K' v w) ∧
      M.IsCofinality (kp_pair_l (ZF.modelsKP Z)) ν η' ∧
      (∀ y, M.mem y η' → ∃ q z, M.mem q η ∧ Rd_entry_d q z π ∧ M.mem y z) ∧
      (∃ s t, M.IsCofinalOrdinalSequence (kp_pair_l (ZF.modelsKP Z)) s ν η ∧ M.IsCofinalOrdinalSequence (kp_pair_l (ZF.modelsKP Z)) t ν η' ∧
        Rd_entry_d s t π ∧
        ∀ q y, Rd_entry_d q y t ↔ ∃ r, Rd_entry_d q r s ∧ Rd_entry_d r y π) ∧
      ¬ Measurable_d (rt_pair_l tbar ⟨⟨η, ηWbar⟩⟩ Z.1 abar.pair) ⟨η, ηWbar⟩ := by
  obtain_dep ⟨w, cw, layout, _, _⟩ := bridge.table.row slot p Wrow ip iW v pack
  obtain_dep ⟨w', T, cw', both, comp, correct⟩ :=
    bridge.measured slot p Wrow ip iW v pack x₀ x₁ x₂ i₀ i₁ i₂ a F x
      xi₀ xi₁ xi₂ a₀ a₁ a₂ h₀ h₁ h₂ val₀ val₁ val₂ common family
  have eq := rt_tuple_inj_l cw' cw
  exact ⟨w, T, cw, layout, both, comp, eq ▸ correct, bridge.reflected_cf,
    bridge.reflected_pointwise, bridge.reflected_sequences, bridge.measurable_excluded⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
