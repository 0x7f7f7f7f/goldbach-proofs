import Conjectures.YesMetaSetTheory.JensenSteelInternalCardinalsAndSkolemValues.LocalCoreSkolemCanonicalLabels
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSkolemImage
import Conjectures.YesMetaSetTheory.JensenSteelPrefixAndLocalSourceBounds.LocalCoreSkolemExistenceReflection

/-! # Lemma 6.1：规范最小 Skolem 见证的比较图搬运

实际 Jensen 微层上的规范良序给出同一 Σ₁ 选值图的绝对性。源侧实际选中
见证的规范最小性因此沿比较图保持；目标侧同一实际见证的规范最小性再由
目标良序唯一性识别。有限参数列的像由完整初等性逐坐标确定，不要求先给出
整张参数空间或选择图的像。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 逐坐标对齐的有限参数列就是比较图下的实际像。 -/
theoremₛ js_skolem_fseq_image_of_align_l
    {ω c d X R Y S e n s s' : M.Domain}
    (hω : M.IsOmega ω) (hX : M.TransitiveSet X) (hY : M.TransitiveSet Y)
    (source : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R) (target : Smem_d (kp_pair_l (ZF.modelsKP Z)) d Y S)
    (arrow : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c d X Y e)
    (hωX : M.mem ω X) (hn : M.mem n ω) (hsX : M.mem s X)
    (hs : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) s n X) (hs' : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) s' n Y)
    (align : ∀ j p q, Rd_entry_d j p s → Rd_entry_d p q e → Rd_entry_d j q s') :
    Rd_entry_d s s' e := by
  obtain_dep ⟨s₀, hs₀Y, hs₀⟩ := arrow.1.1.2.2 s hsX
  have hnfix := arrow.natural_l Z hω hX hY source target hωX n hn
  let nx : Nonempty {x // M.mem x X} := ⟨⟨s, hsX⟩⟩
  let ny : Nonempty {y // M.mem y Y} := ⟨⟨s₀, hs₀Y⟩⟩
  let ρ : Env (rt_model_l X nx) 2 := ⟨Fin.cases ⟨s, hsX⟩
    (fun _ => ⟨n, arrow.1.1.input_mem_of_pairMember hnfix⟩), fun _ => ⟨s, hsX⟩⟩
  let η : Env (rt_model_l Y ny) 2 := ⟨Fin.cases ⟨s₀, hs₀Y⟩
    (fun _ => ⟨n, arrow.1.1.output_mem_of_pairMember hnfix⟩), fun _ => ⟨s₀, hs₀Y⟩⟩
  let ψ : Formula 1 2 := .conj (Formula.isFunction kpair_convention_l (.bound 0))
    (Formula.isDomain kpair_convention_l (.bound 1) (.bound 0))
  have transfer := smap_source_l (kp_pair_l (ZF.modelsKP Z)) Z hω source.1 target.1 arrow ψ
    (by simp -implicitDefEqProofs [ψ, Definitional.Formula.FreeClosed])
    ⟨ρ.bound, ρ.free⟩ ⟨η.bound, η.free⟩ (Fin.cases hs₀ (fun _ => hnfix))
  have sourceRead : Formula.satisfies ρ ψ ↔ M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) s ∧ M.IsDomainOf (kp_pair_l (ZF.modelsKP Z)) n s :=
    (Formula.satisfies_conj_iff ..).trans
      (and_congr (rt_function_formula_l hX nx Z.1 (KP.exists_pair (ZF.modelsKP Z)) ρ (.bound 0))
        (rt_domain_formula_l hX nx Z.1 (KP.exists_pair (ZF.modelsKP Z)) ρ (.bound 1) (.bound 0)))
  have targetRead : Formula.satisfies η ψ ↔ M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) s₀ ∧ M.IsDomainOf (kp_pair_l (ZF.modelsKP Z)) n s₀ :=
    (Formula.satisfies_conj_iff ..).trans
      (and_congr (rt_function_formula_l hY ny Z.1 (KP.exists_pair (ZF.modelsKP Z)) η (.bound 0))
        (rt_domain_formula_l hY ny Z.1 (KP.exists_pair (ZF.modelsKP Z)) η (.bound 1) (.bound 0)))
  have moved := targetRead.mp ((smem_formula_l (kp_pair_l (ZF.modelsKP Z)) target ny ψ η).mpr
    (transfer.mp ((smem_formula_l (kp_pair_l (ZF.modelsKP Z)) source nx ψ ρ).mp (sourceRead.mpr ⟨hs.1, hs.2.1⟩))))
  have hs₀' : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) s₀ n Y := ⟨moved.1, moved.2, by
    intro i hi
    obtain_dep ⟨a, ha⟩ := (moved.2 i).mp hi
    exact ⟨a, (rd_entry_transitive_l hY hs₀Y ha).2, ha⟩⟩
  have same : s₀ = s' := Fn0_d.ext_l Z.1
    (fn0_of_function_l (ZF.modelsKP Z) hs₀') (fn0_of_function_l (ZF.modelsKP Z) hs') (by
      intro i hi
      obtain_dep ⟨a, ha, hia⟩ := hs.2.2 i hi
      obtain_dep ⟨a₀, _, ha₀⟩ := arrow.1.1.2.2 a ha
      have hiω := hω.transitive (ZF.modelsKP Z) n hn i hi
      have hii := arrow.natural_l Z hω hX hY source target hωX i hiω
      have hia₀ := (arrow.entry_l Z hω hX hY source target hii ha₀ hs₀).mp hia
      exact ⟨a₀, hia₀, align i a a₀ hia ha₀⟩)
  exact same ▸ hs₀

private theoremₛ js_skolem_canonical_witness_image_on_l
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

/-- 用两侧实际规范最小性替换任意见证函数性，得到规范标签上的行交换。 -/
theoremₛ js_skolem_hull_rows_on_canonical_minimum_l
    {ω c d X R Y S e u u' C C' V V' T T' D D' K K' A
      Aₚ Bₚ α β γ δ L P Selected : M.Domain}
    (hω : M.IsOmega ω) (hX : M.TransitiveSet X) (hY : M.TransitiveSet Y)
    (source : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R) (target : Smem_d (kp_pair_l (ZF.modelsKP Z)) d Y S)
    (arrow : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c d X Y e)
    (sourceRule : Ssk_d (kp_pair_l (ZF.modelsKP Z)) ω c X u C V T D K)
    (targetRule : Ssk_d (kp_pair_l (ZF.modelsKP Z)) ω d Y u' C' V' T' D' K')
    (selected : M.MemberSubset Selected T)
    (subA : M.MemberSubset A X) (baseImage : Rd_entry_d u u' e)
    (hωX : M.mem ω X)
    (pair : ∀ a b, M.mem a X → M.mem b X →
      ∃ code, M.mem code X ∧ Pair_d M code a b)
    (union : ∀ value, M.mem value X →
      ∃ code, M.mem code X ∧ M.IsUnionOf code value)
    (oa : M.IsOrdinal α) (sourceLevel : Ja_value_d Aₚ α X)
    (ob : M.IsOrdinal β) (targetLevel : Ja_value_d Bₚ β Y)
    (og : M.IsOrdinal γ) (sourceOrder : Ra_order_value_d Aₚ γ X L)
    (od : M.IsOrdinal δ) (targetOrder : Ra_order_value_d Bₚ δ Y P)
    (sx : Spred_d (kp_pair_l (ZF.modelsKP Z)) c X Aₚ R) (sy : Spred_d (kp_pair_l (ZF.modelsKP Z)) d Y Bₚ S)
    (f : Spred_s1map_d (kp_pair_l (ZF.modelsKP Z)) c R d S e sx.1 sy.1)
    (sourceCanonical : ∀ {t a i s p x : M.Domain}, M.mem t Selected →
      KPair_d M t a i → (kp_pair_l (ZF.modelsKP Z)).Codes p t s → M.PairMember (kp_pair_l (ZF.modelsKP Z)) p x K →
      Ssk_wit_d (kp_pair_l (ZF.modelsKP Z)) ω c X u a i s x → Ra_sw_val_d (ZF.modelsKP Z) Aₚ X L u a i s x)
    (targetCanonical : ∀ {t a i s p x : M.Domain}, M.mem t Selected →
      KPair_d M t a i → (kp_pair_l (ZF.modelsKP Z)).Codes p t s → M.PairMember (kp_pair_l (ZF.modelsKP Z)) p x K' →
      Ssk_wit_d (kp_pair_l (ZF.modelsKP Z)) ω d Y u' a i s x → Ra_sw_val_d (ZF.modelsKP Z) Bₚ Y P u' a i s x) :
    Js_hull_rows_on_d (kp_pair_l (ZF.modelsKP Z)) ω X Y Selected K K' e A Y := by
  have codes : C = C' := scode_unique_l (kp_pair_l (ZF.modelsKP Z)) Z.1 sourceRule.codes targetRule.codes
  have labelsEq := js_skolem_canonical_labels_eq_l Z sourceRule targetRule
  subst C'
  subst T'
  obtain ⟨finiteMem, codeMem, _⟩ :=
    js_skolem_finite_source_inputs_of_pair_union_l Z hω hX pair union hωX sourceRule
  have ruleFixed := js_skolem_rule_fixed_of_syntax_pair_union_l Z hω hX hY
    source target arrow sourceRule hωX pair union
  intro n t s s' p x y hn ht hs hs' align hp px xy
  have hsX := hs.mono_target_l (kp_pair_l (ZF.modelsKP Z)) subA
  have hsMem := finiteMem hn hsX
  have htT := selected t ht
  have hpX := codeMem hn htT hsX hp
  have htX := (hp.mem_l M hX hpX).1
  have tupleImage := js_skolem_fseq_image_of_align_l Z hω hX hY source target arrow
    hωX hn hsMem hsX hs' align
  obtain_dep ⟨q, hq⟩ := (kp_pair_l (ZF.modelsKP Z)).total t s'
  have qD' := (targetRule.domain q).mpr
    ⟨t, selected t ht, s', (targetRule.params s').mpr ⟨n, hn, hs'⟩, hq⟩
  obtain_dep ⟨z, hzY, qz⟩ := targetRule.graph.2.2 q qD'
  obtain_dep ⟨a, i, t₀, s₀, hti, hps, choice⟩ := sourceRule.select p x px
  obtain ⟨rfl, rfl⟩ := kpair_injective_l M hp hps
  obtain_dep ⟨a', i', t₁, s₁, hti', hqs', choice'⟩ := targetRule.select q z qz
  obtain ⟨rfl, rfl⟩ := kpair_injective_l M hq hqs'
  obtain ⟨rfl, rfl⟩ := kpair_injective_l M hti hti'
  obtain_dep ⟨b, hb, j, hj, labelCode⟩ := (sourceRule.labels t).mp htT
  obtain ⟨ab, ij⟩ := kpair_injective_l M hti labelCode
  have ha : M.mem a C := ab.symm ▸ hb
  have hi : M.mem i ω := ij.symm ▸ hj
  have ii := arrow.natural_l Z hω hX hY source target hωX i hi
  have aa : Rd_entry_d a a e := by
    obtain_dep ⟨a₀, i₀, _, _, pair₀, ha₀, _⟩ :=
      arrow.kpair_preimage_l Z hω hX hY source target (ruleFixed t htT) hti
    obtain ⟨rfl, rfl⟩ := kpair_injective_l M pair₀ hti
    exact ha₀
  have graph := Spred_s1map_d.sw_graph_l Z oa sourceLevel ob targetLevel
    og sourceOrder od targetOrder sx sy f baseImage aa ii tupleImage
  rcases choice with real | ⟨absent, default⟩
  · have moved := js_skolem_canonical_witness_image_on_l Z arrow sourceRule.codes
      ha hi hn hsX hs' align baseImage xy real
    have xCanonical := sourceCanonical ht hti hp px real
    have yCanonical := (graph.1 x y xy).mp xCanonical
    rcases choice' with actual | ⟨none, _⟩
    · have zCanonical := targetCanonical ht hti hq qz actual
      have same := Ra_sw_val_d.unique_l yCanonical zCanonical
        (ra_order_coherence_l (ZF.models_kpi_l Z) od targetOrder).2.1
      exact ⟨q, hq, same.symm ▸ qz⟩
    · exact (none ⟨y, arrow.1.1.output_mem_of_pairMember xy, moved⟩).elim
  · have yEq := arrow.1.1.1.2 u y u' (default ▸ xy) baseImage
    rcases choice' with actual | ⟨_, default'⟩
    · exact (absent (js_skolem_witness_exists_reflect_l Z hω source target arrow
        sourceRule.codes baseImage ha hi hn hsX hs' align ⟨z, hzY, actual⟩)).elim
    · exact ⟨q, hq, (default'.trans yEq.symm) ▸ qz⟩

private theoremₛ js_skolem_canonical_value_on_restricted_rules_l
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

/-- 规范最小行交换直接供应有限厚壳像消费者。 -/
theoremₛ js_skolem_finitary_hull_iteration_image_on_canonical_minimum_l
    {ω c d X R Y S e u u' C C' V V' T T' D D' K K' A B H
      Aₚ Bₚ α β γ δ L P Selected : M.Domain}
    (hω : M.IsOmega ω) (hX : M.TransitiveSet X) (hY : M.TransitiveSet Y)
    (source : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R) (target : Smem_d (kp_pair_l (ZF.modelsKP Z)) d Y S)
    (arrow : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c d X Y e)
    (sourceRule : Ssk_d (kp_pair_l (ZF.modelsKP Z)) ω c X u C V T D K)
    (targetRule : Ssk_d (kp_pair_l (ZF.modelsKP Z)) ω d Y u' C' V' T' D' K')
    (selected : M.MemberSubset Selected T)
    (subH : M.MemberSubset H X) (baseImage : Rd_entry_d u u' e)
    (hωX : M.mem ω X)
    (pair : ∀ a b, M.mem a X → M.mem b X →
      ∃ code, M.mem code X ∧ Pair_d M code a b)
    (union : ∀ value, M.mem value X →
      ∃ code, M.mem code X ∧ M.IsUnionOf code value)
    (oa : M.IsOrdinal α) (sourceLevel : Ja_value_d Aₚ α X)
    (ob : M.IsOrdinal β) (targetLevel : Ja_value_d Bₚ β Y)
    (og : M.IsOrdinal γ) (sourceOrder : Ra_order_value_d Aₚ γ X L)
    (od : M.IsOrdinal δ) (targetOrder : Ra_order_value_d Bₚ δ Y P)
    (sx : Spred_d (kp_pair_l (ZF.modelsKP Z)) c X Aₚ R) (sy : Spred_d (kp_pair_l (ZF.modelsKP Z)) d Y Bₚ S)
    (f : Spred_s1map_d (kp_pair_l (ZF.modelsKP Z)) c R d S e sx.1 sy.1)
    (sourceCanonical : ∀ {t a i s p x : M.Domain}, M.mem t Selected →
      KPair_d M t a i → (kp_pair_l (ZF.modelsKP Z)).Codes p t s → M.PairMember (kp_pair_l (ZF.modelsKP Z)) p x K →
      Ssk_wit_d (kp_pair_l (ZF.modelsKP Z)) ω c X u a i s x → Ra_sw_val_d (ZF.modelsKP Z) Aₚ X L u a i s x)
    (targetCanonical : ∀ {t a i s p x : M.Domain}, M.mem t Selected →
      KPair_d M t a i → (kp_pair_l (ZF.modelsKP Z)).Codes p t s → M.PairMember (kp_pair_l (ZF.modelsKP Z)) p x K' →
      Ssk_wit_d (kp_pair_l (ZF.modelsKP Z)) ω d Y u' a i s x → Ra_sw_val_d (ZF.modelsKP Z) Bₚ Y P u' a i s x)
    (seedImage : Ev_image_d (kp_pair_l (ZF.modelsKP Z)) e A B)
    (hull : Fc_hull_d (kp_pair_l (ZF.modelsKP Z)) ω X Selected K A H) :
    ∃ J, Ev_image_d (kp_pair_l (ZF.modelsKP Z)) e H J ∧ Fc_hull_d (kp_pair_l (ZF.modelsKP Z)) ω Y Selected K' B J := by
  have codes : C = C' := scode_unique_l (kp_pair_l (ZF.modelsKP Z)) Z.1 sourceRule.codes targetRule.codes
  have labelsEq := js_skolem_canonical_labels_eq_l Z sourceRule targetRule
  subst C'
  subst T'
  obtainₛ D₀, domain := ⟪Selected × V⟫ using (kp_pair_l (ZF.modelsKP Z))
  have subD : M.MemberSubset D₀ D := by
    intro p hp
    obtain_dep ⟨t, ht, s, hs, code⟩ := (domain p).mp hp
    exact (sourceRule.domain p).mpr ⟨t, selected t ht, s, hs, code⟩
  obtainₛ K₀, cut := ⟪K ↾ D₀⟫ using (kp_pair_l (ZF.modelsKP Z))
  have K₀Fn := cut.isSetFunctionFromTo sourceRule.graph subD
  have hull₀ : Fc_hull_d (kp_pair_l (ZF.modelsKP Z)) ω X Selected K₀ A H := by
    refine ⟨hull.1, hull.2.1, ?_, ?_⟩
    · intro x hx
      exact hull.2.2.1 x
        ((js_skolem_canonical_value_on_restricted_rules_l Z sourceRule.params
          domain cut subH).mp hx)
    · intro J AJ closed
      obtainₛ J₀, read := ⟪x ∈ J | x ∈ X⟫
      have J₀X : M.MemberSubset J₀ X := fun x hx => ((read x).mp hx).2
      have AJ₀ : M.MemberSubset A J₀ := fun x hx =>
        (read x).mpr ⟨AJ x hx, subH x (hull.1 x hx)⟩
      have closed₀ : Fc_closed_d (kp_pair_l (ZF.modelsKP Z)) ω Selected K J₀ := by
        intro x hx
        have hxCut := (js_skolem_canonical_value_on_restricted_rules_l Z sourceRule.params
          domain cut J₀X).mpr hx
        have hxJ := closed x (fc_value_mono_l (kp_pair_l (ZF.modelsKP Z)) (fun z hz => ((read z).mp hz).1) hxCut)
        obtain_dep ⟨_, _, _, p, _, _, _, _, row⟩ := hx
        exact (read x).mpr ⟨hxJ, sourceRule.graph.output_mem_of_pairMember row⟩
      exact fun x hx => ((read x).mp (hull.2.2.2 J₀ AJ₀ closed₀ x hx)).1
  have rows : Js_hull_rows_on_d (kp_pair_l (ZF.modelsKP Z)) ω X Y Selected K K' e H Y :=
    js_skolem_hull_rows_on_canonical_minimum_l Z hω hX hY source target arrow
      sourceRule targetRule selected subH baseImage hωX pair union
      oa sourceLevel ob targetLevel og sourceOrder od targetOrder sx sy f
      sourceCanonical targetCanonical
  have rows₀ : Js_hull_rows_on_d (kp_pair_l (ZF.modelsKP Z)) ω X Y Selected K₀ K' e H Y := by
    intro n t s s' p x y hn ht hs hs' align hp px xy
    exact rows hn ht hs hs' align hp ((cut.2 p x).mp px).2 xy
  exact js_finitary_hull_iteration_image_on_l Z arrow.1 K₀Fn targetRule.graph
    sourceRule.params domain rows₀ seedImage hull₀

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
