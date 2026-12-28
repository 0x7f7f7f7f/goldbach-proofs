import Conjectures.YesMetaSetTheory.JensenSteelGeneratedFinitaryHullImage.LocalCoreGeneratedRowCommutation

/-! # Lemma 6.1：函数性 Skolem 见证的行交换

原赋值的逐点运输延伸到填充和见证更新。由初等性和目标见证的唯一性
识别原两张选择图的取值。唯一性只用于所选规则集，允许全表中有多值公式。
无见证支使用原公式存在性的反射。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

private theoremₛ js_skolem_witness_image_on_l
    {ω c d X Y e u u' C a i n s s' x y : M.Domain}
    (arrow : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c d X Y e) (codes : Scode_d (kp_pair_l (ZF.modelsKP Z)) ω C)
    (ha : M.mem a C) (hi : M.mem i ω) (hn : M.mem n ω)
    (hs : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) s n X) (hs' : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) s' n Y)
    (align : ∀ j p q, Rd_entry_d j p s → Rd_entry_d p q e → Rd_entry_d j q s')
    (uu' : Rd_entry_d u u' e) (xy : Rd_entry_d x y e)
    (witness : Ssk_wit_d (kp_pair_l (ZF.modelsKP Z)) ω c X u a i s x) :
    Ssk_wit_d (kp_pair_l (ZF.modelsKP Z)) ω d Y u' a i s' y := by
  obtain_dep ⟨m, f, g, _, hm, hf, hg, sat⟩ := witness
  have same := hm.2.1.eq Z.1 hs.2.1
  subst m
  have fnf := Senv_fill_d.function_l (kp_pair_l (ZF.modelsKP Z)) hf hs (arrow.1.1.input_mem_of_pairMember uu')
  have fng := Senv_update_d.function_l (kp_pair_l (ZF.modelsKP Z)) hg fnf hi (arrow.1.1.input_mem_of_pairMember xy)
  obtain_dep ⟨f', hf', fnf'⟩ :=
    senv_fill_exists_l (kp_pair_l (ZF.modelsKP Z)) Z hs' (arrow.1.1.output_mem_of_pairMember uu')
  obtain_dep ⟨g', hg', fng'⟩ :=
    senv_update_exists_l (kp_pair_l (ZF.modelsKP Z)) Z fnf' hi (arrow.1.1.output_mem_of_pairMember xy)
  have moved : Smap_assign_d (kp_pair_l (ZF.modelsKP Z)) ω e g g' := by
    intro j hj p q jp pq
    rcases (hg.2 j p).mp jp with ⟨ji, px⟩ | ⟨different, jf⟩
    · exact (hg'.2 j q).mpr (Or.inl ⟨ji, arrow.1.1.1.2 x q y (px ▸ pq) xy⟩)
    · apply (hg'.2 j q).mpr
      refine Or.inr ⟨different, (hf'.2 j q).mpr ⟨hj, ?_⟩⟩
      rcases ((hf.2 j p).mp jf).2 with ⟨jn, js⟩ | ⟨jn, pu⟩
      · exact Or.inl ⟨jn, align j p q js pq⟩
      · exact Or.inr ⟨jn, arrow.1.1.1.2 u q u' (pu ▸ pq) uu'⟩
  obtain_dep ⟨D, codeD, element⟩ := arrow.2
  exact ⟨n, f', g', hn, hs', hf', hg',
    (element a g g' ((codeD a).mpr ((codes a).mp ha)) fng fng' moved).mp sat⟩

/-- A functional witness rule commutes with the leg on actual tuples. The
existence-reflection premise is only used for the default branch. -/
theoremₛ js_skolem_hull_rows_on_unique_l
    {ω c d X Y e u u' C V V' All T D D' K K' A : M.Domain}
    (arrow : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c d X Y e)
    (sourceRule : Ssk_d (kp_pair_l (ZF.modelsKP Z)) ω c X u C V All D K)
    (targetRule : Ssk_d (kp_pair_l (ZF.modelsKP Z)) ω d Y u' C V' All D' K')
    (labels : M.MemberSubset T All)
    (subA : M.MemberSubset A X) (baseImage : Rd_entry_d u u' e)
    (functional : ∀ {t a i s y z : M.Domain}, M.mem t T → KPair_d M t a i →
      Ssk_wit_d (kp_pair_l (ZF.modelsKP Z)) ω d Y u' a i s y → Ssk_wit_d (kp_pair_l (ZF.modelsKP Z)) ω d Y u' a i s z → y = z)
    (witnessReflect : ∀ {a i n s s' : M.Domain}, M.mem a C → M.mem i ω →
      M.mem n ω → M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) s n X → M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) s' n Y →
      (∀ j p q, Rd_entry_d j p s → Rd_entry_d p q e → Rd_entry_d j q s') →
      (∃ y, M.mem y Y ∧ Ssk_wit_d (kp_pair_l (ZF.modelsKP Z)) ω d Y u' a i s' y) →
      ∃ x, M.mem x X ∧ Ssk_wit_d (kp_pair_l (ZF.modelsKP Z)) ω c X u a i s x) :
    Js_hull_rows_on_d (kp_pair_l (ZF.modelsKP Z)) ω X Y T K K' e A Y := by
  intro n t s s' p x y hn ht hs hs' align hp px xy
  have hsX := hs.mono_target_l (kp_pair_l (ZF.modelsKP Z)) subA
  obtain_dep ⟨q, hq⟩ := (kp_pair_l (ZF.modelsKP Z)).total t s'
  have qD' := (targetRule.domain q).mpr
    ⟨t, labels t ht, s', (targetRule.params s').mpr ⟨n, hn, hs'⟩, hq⟩
  obtain_dep ⟨z, hzY, qz⟩ := targetRule.graph.2.2 q qD'
  obtain_dep ⟨a, i, t₀, s₀, hti, hps, choice⟩ := sourceRule.select p x px
  obtain ⟨rfl, rfl⟩ := kpair_injective_l M hp hps
  obtain_dep ⟨a', i', t₁, s₁, hti', hqs', choice'⟩ := targetRule.select q z qz
  obtain ⟨rfl, rfl⟩ := kpair_injective_l M hq hqs'
  obtain ⟨rfl, rfl⟩ := kpair_injective_l M hti hti'
  obtain_dep ⟨b, hb, j, hj, labelCode⟩ := (sourceRule.labels t).mp (labels t ht)
  obtain ⟨ab, ij⟩ := kpair_injective_l M hti labelCode
  have ha : M.mem a C := ab.symm ▸ hb
  have hi : M.mem i ω := ij.symm ▸ hj
  rcases choice with real | ⟨absent, default⟩
  · have moved := js_skolem_witness_image_on_l Z arrow sourceRule.codes ha hi hn hsX hs'
      align baseImage xy real
    rcases choice' with actual | ⟨none, _⟩
    · have same := functional ht hti moved actual
      exact ⟨q, hq, same.symm ▸ qz⟩
    · exact (none ⟨y, arrow.1.1.output_mem_of_pairMember xy, moved⟩).elim
  · have yEq := arrow.1.1.1.2 u y u' (default ▸ xy) baseImage
    rcases choice' with actual | ⟨_, default'⟩
    · exact (absent (witnessReflect ha hi hn hsX hs' align ⟨z, hzY, actual⟩)).elim
    · exact ⟨q, hq, (default'.trans yEq.symm) ▸ qz⟩

private theoremₛ js_skolem_value_on_restricted_rules_l
    {ω X T V D K K₀ B x : M.Domain}
    (tuples : Fseq_space_d (kp_pair_l (ZF.modelsKP Z)) ω X V)
    (domain : M.IsCartesianProduct (kp_pair_l (ZF.modelsKP Z)) D T V)
    (restriction : M.IsRestrictionOf (kp_pair_l (ZF.modelsKP Z)) K₀ K D) (inside : M.MemberSubset B X) :
    Fc_value_d (kp_pair_l (ZF.modelsKP Z)) ω T K₀ B x ↔ Fc_value_d (kp_pair_l (ZF.modelsKP Z)) ω T K B x := by
  constructor
  · rintro ⟨n, s, t, p, hn, hs, ht, code, row⟩
    exact ⟨n, s, t, p, hn, hs, ht, code, ((restriction.2 p x).mp row).2⟩
  · rintro ⟨n, s, t, p, hn, hs, ht, code, row⟩
    have hp := (domain p).mpr ⟨t, ht, s, (tuples s).mpr ⟨n, hn, hs.mono_target_l (kp_pair_l (ZF.modelsKP Z)) inside⟩, code⟩
    exact ⟨n, s, t, p, hn, hs, ht, code, (restriction.2 p x).mpr ⟨hp, row⟩⟩

/-- Transport the hull under a family of functional labels selected from the
actual rule table. The source operation graph is internally restricted to the
selected labels; its hull is identified by minimality. -/
theoremₛ js_skolem_finitary_hull_iteration_image_on_unique_l
    {ω c d X Y e u u' C V V' All T D D' K K' A B H : M.Domain}
    (arrow : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c d X Y e)
    (sourceRule : Ssk_d (kp_pair_l (ZF.modelsKP Z)) ω c X u C V All D K)
    (targetRule : Ssk_d (kp_pair_l (ZF.modelsKP Z)) ω d Y u' C V' All D' K')
    (labels : M.MemberSubset T All)
    (subH : M.MemberSubset H X) (baseImage : Rd_entry_d u u' e)
    (functional : ∀ {t a i s y z : M.Domain}, M.mem t T → KPair_d M t a i →
      Ssk_wit_d (kp_pair_l (ZF.modelsKP Z)) ω d Y u' a i s y → Ssk_wit_d (kp_pair_l (ZF.modelsKP Z)) ω d Y u' a i s z → y = z)
    (witnessReflect : ∀ {a i n s s' : M.Domain}, M.mem a C → M.mem i ω →
      M.mem n ω → M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) s n X → M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) s' n Y →
      (∀ j p q, Rd_entry_d j p s → Rd_entry_d p q e → Rd_entry_d j q s') →
      (∃ y, M.mem y Y ∧ Ssk_wit_d (kp_pair_l (ZF.modelsKP Z)) ω d Y u' a i s' y) →
      ∃ x, M.mem x X ∧ Ssk_wit_d (kp_pair_l (ZF.modelsKP Z)) ω c X u a i s x)
    (seedImage : Ev_image_d (kp_pair_l (ZF.modelsKP Z)) e A B) (hull : Fc_hull_d (kp_pair_l (ZF.modelsKP Z)) ω X T K A H) :
    ∃ J, Ev_image_d (kp_pair_l (ZF.modelsKP Z)) e H J ∧ Fc_hull_d (kp_pair_l (ZF.modelsKP Z)) ω Y T K' B J := by
  obtainₛ D₀, domain := ⟪T × V⟫ using (kp_pair_l (ZF.modelsKP Z))
  have subD : M.MemberSubset D₀ D := by
    intro p hp
    obtain_dep ⟨t, ht, s, hs, code⟩ := (domain p).mp hp
    exact (sourceRule.domain p).mpr ⟨t, labels t ht, s, hs, code⟩
  obtainₛ K₀, cut := ⟪K ↾ D₀⟫ using (kp_pair_l (ZF.modelsKP Z))
  have K₀Fn := cut.isSetFunctionFromTo sourceRule.graph subD
  have hull₀ : Fc_hull_d (kp_pair_l (ZF.modelsKP Z)) ω X T K₀ A H := by
    refine ⟨hull.1, hull.2.1, ?_, ?_⟩
    · intro x hx
      exact hull.2.2.1 x
        ((js_skolem_value_on_restricted_rules_l Z sourceRule.params domain cut subH).mp hx)
    · intro J AJ closed
      obtainₛ J₀, read := ⟪x ∈ J | x ∈ X⟫
      have J₀X : M.MemberSubset J₀ X := fun x hx => ((read x).mp hx).2
      have AJ₀ : M.MemberSubset A J₀ := fun x hx =>
        (read x).mpr ⟨AJ x hx, subH x (hull.1 x hx)⟩
      have closed₀ : Fc_closed_d (kp_pair_l (ZF.modelsKP Z)) ω T K J₀ := by
        intro x hx
        have hxCut := (js_skolem_value_on_restricted_rules_l Z sourceRule.params
          domain cut J₀X).mpr hx
        have hxJ := closed x (fc_value_mono_l (kp_pair_l (ZF.modelsKP Z)) (fun z hz => ((read z).mp hz).1) hxCut)
        obtain_dep ⟨_, _, _, p, _, _, _, _, row⟩ := hx
        exact (read x).mpr ⟨hxJ, sourceRule.graph.output_mem_of_pairMember row⟩
      exact fun x hx => ((read x).mp (hull.2.2.2 J₀ AJ₀ closed₀ x hx)).1
  have rows : Js_hull_rows_on_d (kp_pair_l (ZF.modelsKP Z)) ω X Y T K K' e H Y :=
    js_skolem_hull_rows_on_unique_l Z arrow sourceRule targetRule labels
      subH baseImage functional witnessReflect
  have rows₀ : Js_hull_rows_on_d (kp_pair_l (ZF.modelsKP Z)) ω X Y T K₀ K' e H Y := by
    intro n t s s' p x y hn ht hs hs' align hp px xy
    exact rows hn ht hs hs' align hp ((cut.2 p x).mp px).2 xy
  exact js_finitary_hull_iteration_image_on_l Z arrow.1 K₀Fn targetRule.graph
    sourceRule.params domain rows₀ seedImage hull₀

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
