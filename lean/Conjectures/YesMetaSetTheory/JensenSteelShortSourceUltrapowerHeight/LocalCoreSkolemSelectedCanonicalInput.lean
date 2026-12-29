import Conjectures.YesMetaSetTheory.JensenSteelShortSourceUltrapowerHeight.LocalCoreSkolemCanonicalMinimum
import Conjectures.YesMetaSetTheory.JensenSteelInternalCardinalsAndSkolemValues.CoverEarlyRootInternalJensenOrder

/-! # Lemma 6.1：指定标签上的实际规范证书输入

源侧实际 Skolem 行只读回已经执行的有界最小式，再由源内 Jensen 候选域和
精确局部化读成规范最小值。目标侧使用 R1 反射表的实际行读回：有见证行
由源规范最小值与同一初等图识别；默认行若出现目标见证，则由存在反射矛盾。
终端定理因此不再接受第 59 轮的 `sourceCanonical` 与 `targetCanonical` 合同。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 实际源表上的有见证行若由有界最小式选出，则它就是原 Jensen 规范最小值。

`readback` 只读取实际构造时已经执行的有界最小式；默认行没有 `Ssk_wit_d`，
不会进入本证书。`localize` 与传递候选域把有界最小性精确提升为全局最小性。 -/
theoremₛ js_skolem_source_canonical_of_bounded_minimum_readback_l
    {ω c X u C V T D K A Cw L t a i s p x : M.Domain}
    (sourceRule : Ssk_d (kp_pair_l (ZF.modelsKP Z)) ω c X u C V T D K)
    (sub : M.MemberSubset Cw X) (trCw : M.TransitiveSet Cw)
    (localize : ∀ w, Js_early_skolem_witness_pack_d (ZF.modelsKP Z) A X u a i s w → M.mem w Cw)
    (hp : (kp_pair_l (ZF.modelsKP Z)).Codes p t s) (hpx : M.PairMember (kp_pair_l (ZF.modelsKP Z)) p x K)
    (witness : Ssk_wit_d (kp_pair_l (ZF.modelsKP Z)) ω c X u a i s x)
    (readback : ∀ n, M.mem n ω → M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) s n X →
      Ssk_wit_d (kp_pair_l (ZF.modelsKP Z)) ω c X u a i s x →
      js_early_skolem_bounded_minimum_schema.toBinarySchema.denote
        (js_early_skolem_bounded_minimum_env A Cw L u a i) s x) :
    Ra_sw_val_d (ZF.modelsKP Z) A X L u a i s x := by
  have hpD := sourceRule.graph.input_mem_of_pairMember hpx
  obtain_dep ⟨t₀, ht₀, s₀, hs₀, hps⟩ := (sourceRule.domain p).mp hpD
  have ht : t₀ = t := (kpair_injective_l M hps hp).1
  have hs : s₀ = s := (kpair_injective_l M hps hp).2
  subst t₀
  subst s₀
  obtain_dep ⟨n, hn, hsn⟩ := (sourceRule.params s).mp hs₀
  exact (js_early_skolem_bounded_minimum_read_l Z sub trCw localize).mp
    (readback n hn hsn witness)

/-- R1 反射表的实际行读回把源规范最小值变成目标实际见证的规范最小值。

读回同时给出参数码与有限参数列的像。源默认支不可能承载目标见证：完整
初等性会把该目标见证反射回源，违背源默认支的无见证结论。 -/
theoremₛ js_skolem_target_canonical_of_reflected_rows_l
    {ω c d X R Y S e u u' C C' V V' T T' D D' K K'
      Aₚ Bₚ α β γ δ L P Selected t a i s q z : M.Domain}
    (hω : M.IsOmega ω) (hX : M.TransitiveSet X) (hY : M.TransitiveSet Y)
    (source : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R) (target : Smem_d (kp_pair_l (ZF.modelsKP Z)) d Y S)
    (arrow : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c d X Y e)
    (sourceRule : Ssk_d (kp_pair_l (ZF.modelsKP Z)) ω c X u C V T D K)
    (targetRule : Ssk_d (kp_pair_l (ZF.modelsKP Z)) ω d Y u' C' V' T' D' K')
    (selected : M.MemberSubset Selected T)
    (hωX : M.mem ω X) (baseImage : Rd_entry_d u u' e)
    (valueBound : ∀ {n s}, M.mem n ω → M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) s n X →
      ∃ A, M.mem A X ∧ Fn0_d n A s)
    (ruleFixed : ∀ t, M.mem t T → Rd_entry_d t t e)
    (oa : M.IsOrdinal α) (sourceLevel : Ja_value_d Aₚ α X)
    (ob : M.IsOrdinal β) (targetLevel : Ja_value_d Bₚ β Y)
    (og : M.IsOrdinal γ) (sourceOrder : Ra_order_value_d Aₚ γ X L)
    (od : M.IsOrdinal δ) (targetOrder : Ra_order_value_d Bₚ δ Y P)
    (sx : Spred_d (kp_pair_l (ZF.modelsKP Z)) c X Aₚ R) (sy : Spred_d (kp_pair_l (ZF.modelsKP Z)) d Y Bₚ S)
    (f : Spred_s1map_d (kp_pair_l (ZF.modelsKP Z)) c R d S e sx.1 sy.1)
    (sourceCertificate : ∀ {t a i s p x : M.Domain}, M.mem t Selected →
      KPair_d M t a i → (kp_pair_l (ZF.modelsKP Z)).Codes p t s → M.PairMember (kp_pair_l (ZF.modelsKP Z)) p x K →
      Ssk_wit_d (kp_pair_l (ZF.modelsKP Z)) ω c X u a i s x → Ra_sw_val_d (ZF.modelsKP Z) Aₚ X L u a i s x)
    (rowReadback : ∀ q y, M.PairMember (kp_pair_l (ZF.modelsKP Z)) q y K' →
      ∃ p x, M.mem p D ∧ M.mem x X ∧ M.PairMember (kp_pair_l (ZF.modelsKP Z)) p x K ∧
        Rd_entry_d p q e ∧ Rd_entry_d x y e)
    (ht : M.mem t Selected) (hti : KPair_d M t a i)
    (hq : (kp_pair_l (ZF.modelsKP Z)).Codes q t s) (hz : M.PairMember (kp_pair_l (ZF.modelsKP Z)) q z K')
    (witness : Ssk_wit_d (kp_pair_l (ZF.modelsKP Z)) ω d Y u' a i s z) :
    Ra_sw_val_d (ZF.modelsKP Z) Bₚ Y P u' a i s z := by
  have labelsEq := js_skolem_canonical_labels_eq_l Z sourceRule targetRule
  have codesEq : C = C' := scode_unique_l (kp_pair_l (ZF.modelsKP Z)) Z.1 sourceRule.codes targetRule.codes
  have htT : M.mem t T := selected t ht
  have htT' : M.mem t T' := labelsEq ▸ htT
  obtain_dep ⟨p, x, hpD, hxX, hpx, hpq, hxz⟩ := rowReadback q z hz
  obtain_dep ⟨t₀, ht₀, s₀, hs₀, hp₀⟩ := (sourceRule.domain p).mp hpD
  obtain_dep ⟨a₀, b₀, ha₀, hb₀, hpab, hat, hbs⟩ :=
    arrow.kpair_preimage_l Z hω hX hY source target hpq hq
  have ht_eq : t₀ = a₀ := (kpair_injective_l M hp₀ hpab).1
  have hs_eq : s₀ = b₀ := (kpair_injective_l M hp₀ hpab).2
  subst t₀
  subst s₀
  have aEq : a₀ = t := arrow.1.2 a₀ t t hat (ruleFixed t htT)
  subst a₀
  obtain_dep ⟨a₁, haC', i₁, hi, hti₁⟩ := (targetRule.labels t).mp htT'
  obtain ⟨rfl, rfl⟩ := kpair_injective_l M hti hti₁
  have haC : M.mem a C := codesEq.symm ▸ haC'
  obtain_dep ⟨n, hn, hsn⟩ := (sourceRule.params b₀).mp hs₀
  have hsImage : Rd_entry_d b₀ s e := hbs
  obtain_dep ⟨A, hA, hbound⟩ := valueBound hn hsn
  obtain_dep ⟨B, hB, hAB⟩ := arrow.1.1.2.2 A hA
  have hsn' : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) s n Y := by
    have moved := (arrow.function_l Z hω hX hY source target
      (arrow.natural_l Z hω hX hY source target hωX n hn) hAB hsImage).mp hbound
    exact (fn0_function_l (ZF.modelsKP Z) moved).mono_target_l (kp_pair_l (ZF.modelsKP Z)) (hY B hB)
  have align : ∀ j p₀ q₀, Rd_entry_d j p₀ b₀ → Rd_entry_d p₀ q₀ e →
      Rd_entry_d j q₀ s := by
    intro j p₀ q₀ hjp hpq
    have hjω := hω.transitive (ZF.modelsKP Z) n hn j (hsn.input_mem_of_pairMember hjp)
    have natural := arrow.natural_l Z hω hX hY source target hωX j hjω
    obtain_dep ⟨p₁, _, hp₁⟩ := arrow.1.1.2.2 p₀ (hsn.output_mem_of_pairMember hjp)
    have moved := (arrow.entry_l Z hω hX hY source target natural hp₁ hsImage).mp hjp
    have same : p₁ = q₀ := arrow.1.1.1.2 p₀ p₁ q₀ hp₁ hpq
    exact same ▸ moved
  obtain_dep ⟨a₂, i₂, t₂, s₂, hti₂, hps₂, choice⟩ := sourceRule.select p x hpx
  obtain ⟨rfl, rfl⟩ := kpair_injective_l M hp₀ hps₂
  obtain ⟨rfl, rfl⟩ := kpair_injective_l M hti hti₂
  rcases choice with real | ⟨absent, _⟩
  · have xCanonical := sourceCertificate ht hti hp₀ hpx real
    have aa : Rd_entry_d a a e := by
      obtain_dep ⟨a₃, i₃, _, _, pair₀, ha₀, _⟩ :=
        arrow.kpair_preimage_l Z hω hX hY source target (ruleFixed t htT) hti
      obtain ⟨rfl, rfl⟩ := kpair_injective_l M pair₀ hti
      exact ha₀
    have ii := arrow.natural_l Z hω hX hY source target hωX i hi
    have graph := Spred_s1map_d.sw_graph_l Z oa sourceLevel ob targetLevel
      og sourceOrder od targetOrder sx sy f baseImage aa ii hsImage
    exact (graph.1 x z hxz).mp xCanonical
  · exact (absent (js_skolem_witness_exists_reflect_l Z hω source target arrow
      sourceRule.codes baseImage haC hi hn hsn hsn' align
      ⟨z, arrow.1.1.output_mem_of_pairMember hxz, witness⟩)).elim

/-- 指定标签的有限厚壳像：两张实际规则都由构造读回供应规范证书。

`sourceReadback` 是源表已经执行的有界最小行读回，`rowReadback` 是 R1
反射表的实际行读回。两者都不要求调用者预先写出 `Ra_sw_val_d` 证书。 -/
theoremₛ js_skolem_finitary_hull_iteration_image_on_selected_canonical_input_l
    {ω c d X R Y S e u u' C C' V V' T T' D D' K K' A B H
      Aₚ Bₚ α β γ δ L P Selected Cw : M.Domain}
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
    (subCw : M.MemberSubset Cw X) (trCw : M.TransitiveSet Cw)
    (localize : ∀ {a i s w}, Js_early_skolem_witness_pack_d (ZF.modelsKP Z) Aₚ X u a i s w →
      M.mem w Cw)
    (sourceReadback : ∀ {t a i s p x n}, M.mem t Selected → KPair_d M t a i →
      (kp_pair_l (ZF.modelsKP Z)).Codes p t s → M.PairMember (kp_pair_l (ZF.modelsKP Z)) p x K → Ssk_wit_d (kp_pair_l (ZF.modelsKP Z)) ω c X u a i s x →
      M.mem n ω → M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) s n X →
      js_early_skolem_bounded_minimum_schema.toBinarySchema.denote
        (js_early_skolem_bounded_minimum_env Aₚ Cw L u a i) s x)
    (rowReadback : ∀ q y, M.PairMember (kp_pair_l (ZF.modelsKP Z)) q y K' →
      ∃ p x, M.mem p D ∧ M.mem x X ∧ M.PairMember (kp_pair_l (ZF.modelsKP Z)) p x K ∧
        Rd_entry_d p q e ∧ Rd_entry_d x y e)
    (seedImage : Ev_image_d (kp_pair_l (ZF.modelsKP Z)) e A B)
    (hull : Fc_hull_d (kp_pair_l (ZF.modelsKP Z)) ω X Selected K A H) :
    ∃ J, Ev_image_d (kp_pair_l (ZF.modelsKP Z)) e H J ∧ Fc_hull_d (kp_pair_l (ZF.modelsKP Z)) ω Y Selected K' B J := by
  have sourceCertificate : ∀ {t a i s p x : M.Domain}, M.mem t Selected →
      KPair_d M t a i → (kp_pair_l (ZF.modelsKP Z)).Codes p t s → M.PairMember (kp_pair_l (ZF.modelsKP Z)) p x K →
      Ssk_wit_d (kp_pair_l (ZF.modelsKP Z)) ω c X u a i s x → Ra_sw_val_d (ZF.modelsKP Z) Aₚ X L u a i s x := by
    intro t a i s p x ht hti hp hpx witness
    exact js_skolem_source_canonical_of_bounded_minimum_readback_l Z sourceRule
      subCw trCw (fun w => localize (a := a) (i := i) (s := s))
      hp hpx witness (fun _ hn hsn hw => sourceReadback ht hti hp hpx hw hn hsn)
  have valueBound {n s : M.Domain} (hn : M.mem n ω)
      (hs : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) s n X) : ∃ A, M.mem A X ∧ Fn0_d n A s :=
    (js_skolem_finite_source_inputs_of_pair_union_l Z hω hX pair union hωX sourceRule).2.2 hn hs
  have ruleFixed := js_skolem_rule_fixed_of_syntax_pair_union_l Z hω hX hY
    source target arrow sourceRule hωX pair union
  have targetCertificate : ∀ {t a i s q z : M.Domain}, M.mem t Selected →
      KPair_d M t a i → (kp_pair_l (ZF.modelsKP Z)).Codes q t s → M.PairMember (kp_pair_l (ZF.modelsKP Z)) q z K' →
      Ssk_wit_d (kp_pair_l (ZF.modelsKP Z)) ω d Y u' a i s z → Ra_sw_val_d (ZF.modelsKP Z) Bₚ Y P u' a i s z := by
    intro t a i s q z ht hti hq hz witness
    exact js_skolem_target_canonical_of_reflected_rows_l Z hω hX hY source target arrow
      sourceRule targetRule selected hωX baseImage valueBound ruleFixed
      oa sourceLevel ob targetLevel og sourceOrder od targetOrder sx sy f
      sourceCertificate rowReadback ht hti hq hz witness
  exact js_skolem_finitary_hull_iteration_image_on_canonical_minimum_l Z hω hX hY
    source target arrow sourceRule targetRule selected subH baseImage hωX pair union
    oa sourceLevel ob targetLevel og sourceOrder od targetOrder sx sy f
    sourceCertificate targetCertificate seedImage hull

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
