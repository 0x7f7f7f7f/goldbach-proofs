import Conjectures.YesMetaSetTheory.JensenSteelMiniUniverseAndSkolemWitnesses.LocalCoreSkolemFixedSyntaxLabels

/-! # Lemma 6.1：Skolem 标签集的规范识别

两侧公式池都是同一个 `ω` 上的实际 `Scode_d`，故由规范码唯一性相等。
标签集是公式池与 `ω` 的实际 Cartesian 积，因而也相等。源内配对与并集
固定每个源标签；比较图的单射性随即给出标签关系的精确像，无需外给双射。

实际目标 Skolem 图的使用仍要求目标见证在所选标签上函数性。
任意可选的 `Ssk_choice_d` 只要求输出某个见证，不能自行保证沿比较图相容。
这一条件只用于选定的标签，随后接回行交换与有限厚壳像。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 同一 `ω` 上的两个实际公式池相同，故其规范标签集 `C × ω` 相同。 -/
theoremₛ js_skolem_canonical_labels_eq_l
    {ω c d X Y u u' C C' V V' T T' D D' K K' : M.Domain}
    (sourceRule : Ssk_d (kp_pair_l (ZF.modelsKP Z)) ω c X u C V T D K)
    (targetRule : Ssk_d (kp_pair_l (ZF.modelsKP Z)) ω d Y u' C' V' T' D' K') :
    T = T' := by
  have codes : C = C' := scode_unique_l (kp_pair_l (ZF.modelsKP Z)) Z.1 sourceRule.codes targetRule.codes
  subst C'
  exact Z.1.eq_of_same_members T T'
    (fun label => (sourceRule.labels label).trans (targetRule.labels label).symm)

/-- 实际比较图在源标签上逐点固定；其标签关系因此是目标标签集的精确像，
且每个源标签的像唯一且等于自身。 -/
theoremₛ js_skolem_canonical_label_image_l
    {ω c d X R Y S e u u' C C' V V' T T' D D' K K' : M.Domain}
    (hω : M.IsOmega ω) (hX : M.TransitiveSet X) (hY : M.TransitiveSet Y)
    (source : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R) (target : Smem_d (kp_pair_l (ZF.modelsKP Z)) d Y S)
    (arrow : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c d X Y e)
    (sourceRule : Ssk_d (kp_pair_l (ZF.modelsKP Z)) ω c X u C V T D K)
    (targetRule : Ssk_d (kp_pair_l (ZF.modelsKP Z)) ω d Y u' C' V' T' D' K')
    (hωX : M.mem ω X)
    (pair : ∀ a b, M.mem a X → M.mem b X →
      ∃ code, M.mem code X ∧ Pair_d M code a b)
    (union : ∀ value, M.mem value X →
      ∃ code, M.mem code X ∧ M.IsUnionOf code value) :
    (∀ a b, M.mem a T →
      (Rd_entry_d a b e ↔ M.mem b T' ∧ b = a)) ∧
    (∀ b, M.mem b T' ↔ ∃ a, M.mem a T ∧ Rd_entry_d a b e) := by
  have labelsEq := js_skolem_canonical_labels_eq_l Z sourceRule targetRule
  have fixed := js_skolem_rule_fixed_of_syntax_pair_union_l Z hω hX hY
    source target arrow sourceRule hωX pair union
  constructor
  · intro a b ha
    constructor
    · intro hab
      have ab : a = b := arrow.1.1.1.2 a a b (fixed a ha) hab
      exact ⟨ab ▸ (labelsEq ▸ ha), ab.symm⟩
    · intro hb
      simpa only [hb.2] using fixed a ha
  · intro b
    constructor
    · intro hb
      have ha : M.mem b T := labelsEq.symm ▸ hb
      exact ⟨b, ha, fixed b ha⟩
    · rintro ⟨a, ha, hab⟩
      have ab : a = b := arrow.1.1.1.2 a a b (fixed a ha) hab
      exact ab ▸ (labelsEq ▸ ha)

/-- 规范识别两侧标签后，目标见证函数性给出实际目标 Skolem 图上的行交换。
这里不再要求调用者先提供源标签集与目标标签集的外给识别。 -/
theoremₛ js_skolem_hull_rows_on_canonical_labels_unique_existence_l
    {ω c d X R Y S e u u' C C' V V' T T' D D' K K' A Selected : M.Domain}
    (hω : M.IsOmega ω)
    (source : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R) (target : Smem_d (kp_pair_l (ZF.modelsKP Z)) d Y S)
    (arrow : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c d X Y e)
    (sourceRule : Ssk_d (kp_pair_l (ZF.modelsKP Z)) ω c X u C V T D K)
    (targetRule : Ssk_d (kp_pair_l (ZF.modelsKP Z)) ω d Y u' C' V' T' D' K')
    (selected : M.MemberSubset Selected T)
    (subA : M.MemberSubset A X) (baseImage : Rd_entry_d u u' e)
    (functional : ∀ {t a i s y z : M.Domain}, M.mem t Selected → KPair_d M t a i →
      Ssk_wit_d (kp_pair_l (ZF.modelsKP Z)) ω d Y u' a i s y → Ssk_wit_d (kp_pair_l (ZF.modelsKP Z)) ω d Y u' a i s z → y = z) :
    Js_hull_rows_on_d (kp_pair_l (ZF.modelsKP Z)) ω X Y Selected K K' e A Y := by
  have codes : C = C' := scode_unique_l (kp_pair_l (ZF.modelsKP Z)) Z.1 sourceRule.codes targetRule.codes
  have labelsEq := js_skolem_canonical_labels_eq_l Z sourceRule targetRule
  subst C'
  subst T'
  intro n t s s' p x y hn ht hs hs' align hp px xy
  exact js_skolem_hull_rows_on_unique_existence_l Z hω source target arrow
    sourceRule targetRule selected subA baseImage functional hn ht hs hs' align hp px xy

/-- 直接消费实际目标 `Ssk_d` 的有限厚壳像。标签识别由规范码唯一性完成；
保留的前提仅是目标见证在所选标签集上的函数性，而非整张选择图的运输。 -/
theoremₛ js_skolem_finitary_hull_iteration_image_on_canonical_labels_unique_existence_l
    {ω c d X R Y S e u u' C C' V V' T T' D D' K K' A B H Selected : M.Domain}
    (hω : M.IsOmega ω)
    (source : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R) (target : Smem_d (kp_pair_l (ZF.modelsKP Z)) d Y S)
    (arrow : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c d X Y e)
    (sourceRule : Ssk_d (kp_pair_l (ZF.modelsKP Z)) ω c X u C V T D K)
    (targetRule : Ssk_d (kp_pair_l (ZF.modelsKP Z)) ω d Y u' C' V' T' D' K')
    (selected : M.MemberSubset Selected T)
    (subH : M.MemberSubset H X) (baseImage : Rd_entry_d u u' e)
    (functional : ∀ {t a i s y z : M.Domain}, M.mem t Selected → KPair_d M t a i →
      Ssk_wit_d (kp_pair_l (ZF.modelsKP Z)) ω d Y u' a i s y → Ssk_wit_d (kp_pair_l (ZF.modelsKP Z)) ω d Y u' a i s z → y = z)
    (seedImage : Ev_image_d (kp_pair_l (ZF.modelsKP Z)) e A B)
    (hull : Fc_hull_d (kp_pair_l (ZF.modelsKP Z)) ω X Selected K A H) :
    ∃ J, Ev_image_d (kp_pair_l (ZF.modelsKP Z)) e H J ∧ Fc_hull_d (kp_pair_l (ZF.modelsKP Z)) ω Y Selected K' B J := by
  have codes : C = C' := scode_unique_l (kp_pair_l (ZF.modelsKP Z)) Z.1 sourceRule.codes targetRule.codes
  have labelsEq := js_skolem_canonical_labels_eq_l Z sourceRule targetRule
  subst C'
  subst T'
  exact js_skolem_finitary_hull_iteration_image_on_unique_existence_l Z hω source target arrow
    sourceRule targetRule selected subH baseImage functional seedImage hull

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
