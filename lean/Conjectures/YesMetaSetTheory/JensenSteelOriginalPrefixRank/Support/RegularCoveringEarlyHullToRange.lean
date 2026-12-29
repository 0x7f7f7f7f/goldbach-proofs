import Conjectures.YesMetaSetTheory.JensenSteelOriginalPrefixRank.Support.RegularCoveringSecondFamilyCapture
import Conjectures.YesMetaSetTheory.JensenSteelOriginalPrefixRank.Support.RegularCoveringSelectedCollapse
import Conjectures.YesMetaSetTheory.JensenSteelOriginalPrefixRank.Support.RegularCoveringSkolemRange

/-! # Stacking 3.4 的真阶段查询到原转移值域

第 77 轮的第二族给出实际 `N_i` 与标准参数原像的原转移边；所选行的实际
坍塌则保留返回 `ξ` 的规范查询，并固定 `ξ` 及其每个元素。这里把两者接成
一个可消费的接口：真阶段查询沿原 `π_{αβ}` 回拉为源层查询，且源查询的
实际返回值仍是 `ξ`。不假设整个壳等于原转移值域。
-/

namespace YesMetaZFC.SetTheory.InnerModel.Stacking
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 一个真 Jensen 阶段中的规范查询，以及该查询返回值的完整序数段。

`fixed` 记录同一实际逆坍塌同时固定 `ξ` 与每个 `z ∈ ξ`；`valueMem` 与
`segment` 则把这些固定点读回真阶段本身。 -/
structure Stacking_covering_true_stage_query_d
    (k : M.Models KP) (ω ξ : M.Domain) where
  layer : M.Domain
  predicate : M.Domain
  height : M.Domain
  order : M.Domain
  orderHeight : M.Domain
  param : M.Domain
  form : M.Domain
  slot : M.Domain
  length : M.Domain
  args : M.Domain
  level : Ja_value_d predicate height layer
  orderValue : Ra_order_value_d predicate orderHeight layer order
  slotOmega : M.mem slot ω
  lengthOmega : M.mem length ω
  argsFn : M.IsSetFunctionFromTo (kp_pair_l k) args length layer
  valueMem : M.mem ξ layer
  segment : ∀ z, M.mem z ξ → M.mem z layer
  query : Ra_sw_val_d k predicate layer order param form slot args ξ
  fixed : ∃ j, Rd_entry_d ξ ξ j ∧ ∀ z, M.mem z ξ → Rd_entry_d z z j

/-- 从所选行的实际坍塌中提取真阶段查询。

除了保留第 77 轮所选行号与高度，这里把纸面使用的 `ξ + 1` 固定性打包成
`valueMem`、`segment` 与 `fixed`，并保留坍塌回拉后的真实公式、槽号和有限
实参列。 -/
theoremₛ stacking_covering_selected_collapse_true_stage_l
    {ω A ρ C γ L η heights allowed T p f : M.Domain} {n : Nat}
    (hw : M.IsOmega ω) (lev : Ja_value_d A ρ C)
    (og : M.IsOrdinal γ) (ord : Ra_order_value_d A γ C L)
    (seq : M.IsCofinalOrdinalSequence (kp_pair_l (ZF.modelsKP Z)) heights η ρ) (sel : M.IsCofinalSubset allowed η)
    (b₀ x₀ : Fin n) (form slot args value length codeLength program root : Fin n → M.Domain)
    (oβ : M.IsOrdinal (value b₀)) (oξ : M.IsOrdinal (value x₀))
    (seed : ∀ y, M.mem y T ↔ M.mem y (value b₀) ∨ y = p)
    (input : ∀ k, M.mem (value k) C ∧ M.mem p C ∧ M.mem (form k) C ∧
      M.mem (slot k) C ∧ M.mem (args k) C)
    (code : ∀ k, Ss1_formula_d (kp_pair_l (ZF.modelsKP Z)) ω (form k) (codeLength k) (program k) (root k))
    (slotω : ∀ k, M.mem (slot k) ω) (lenω : ∀ k, M.mem (length k) ω)
    (arguments : ∀ k, M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) (args k) (length k) T)
    (evaluations : ∀ k, Ra_sw_val_d (ZF.modelsKP Z) A C L p (form k) (slot k) (args k) (value k))
    (fC : M.mem f C) (surjFn : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) f (value b₀) (value x₀))
    (onto : M.IsSetSurjectiveOnto (kp_pair_l (ZF.modelsKP Z)) f (value b₀) (value x₀)) :
    ∃ i d, ∃ _q : Stacking_covering_true_stage_query_d (ZF.modelsKP Z) ω (value x₀),
      M.mem i allowed ∧ Rd_entry_d i d heights ∧ M.mem d ρ := by
  obtain ⟨i, d, D, g, Ld, E, H, G, N, B, F, j, b, h, L', p', t,
    isel, id', dρ, levD, ogh, ordD, cut, fD, hull, GH, gFn, gOnto,
    ob, levN, iso, emb, bij, inv, mark, fixβ, fixξ, fixLow, pp, oh, ordN,
    tFn, aa, qq, ts, readN⟩ :=
    stacking_covering_selected_collapse_l Z hw lev og ord seq sel b₀ x₀ form slot args
      value length codeLength program root oβ oξ seed input code slotω lenω arguments
      evaluations fC surjFn onto
  have valueMem : M.mem (value x₀) N := bij.1.1.input_mem_of_pairMember fixξ
  have segment : ∀ z, M.mem z (value x₀) → M.mem z N := fun z hz =>
    bij.1.1.input_mem_of_pairMember (fixLow z hz)
  refine ⟨i, d, {
    layer := N
    predicate := B
    height := b
    order := L'
    orderHeight := h
    param := p'
    form := form x₀
    slot := slot x₀
    length := length x₀
    args := t
    level := levN
    orderValue := ordN
    slotOmega := slotω x₀
    lengthOmega := lenω x₀
    argsFn := tFn
    valueMem := valueMem
    segment := segment
    query := readN
    fixed := ⟨j, fixξ, fixLow⟩
  }, isel, id', dρ⟩

/-- 真阶段查询沿原转移回拉，保持实际返回值并给出源层查询。

这是第 77 轮 `rightCombined` 值域边的直接消费者：目标层的谓词、层、良序、
标准参数、公式码、槽号与有限实参都已有原像时，规范选值的唯一性给出同一
返回值 `y` 的源查询。 -/
theoremₛ stacking_covering_true_stage_query_preimage_l
    {ω p Rp n Rn P N j A C L u a i s y : M.Domain}
    (hw : M.IsOmega ω) (trP : M.TransitiveSet P) (trN : M.TransitiveSet N)
    (src : Smem_d (kp_pair_l (ZF.modelsKP Z)) p P Rp) (dst : Smem_d (kp_pair_l (ZF.modelsKP Z)) n N Rn) (map : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω p n P N j)
    (q : Stacking_covering_true_stage_query_d (ZF.modelsKP Z) ω y)
    (pred : Rd_entry_d A q.predicate j) (row : Rd_entry_d C q.layer j)
    (order : Rd_entry_d L q.order j) (param : Rd_entry_d u q.param j)
    (formula : Rd_entry_d a q.form j) (index : Rd_entry_d i q.slot j)
    (args : Rd_entry_d s q.args j) (wo : M.IsSetCodedWellOrder (kp_pair_l (ZF.modelsKP Z)) q.order q.layer) :
    ∃ x, M.mem x C ∧ Rd_entry_d x y j ∧ Ra_sw_val_d (ZF.modelsKP Z) A C L u a i s x := by
  exact stacking_covering_skolem_value_preimage_l Z hw trP trN src dst map
    pred row order param formula index args wo q.valueMem q.query

/-- 用第 77 轮共尾第二族的实际 `N_i` 与标准参数原像边，将真阶段查询送回
    原 `π_{αβ}` 的值域。

`rightCombined` 正是 `stacking_regular_covering_two_family_early_capture_l`
给出的第二族接口。这里只消费 `q.layer` 与 `q.param` 两条边，再把它们改写为
原转移边；其余代码与有限赋值边显式保留，未假设整个壳与值域相等。 -/
theoremₛ stacking_covering_second_family_query_preimage_l
    {ω p Rp n Rn P N j A L a i s y : M.Domain}
    {V Nseq rightParams transition : M.Domain}
    (hw : M.IsOmega ω) (trP : M.TransitiveSet P) (trN : M.TransitiveSet N)
    (src : Smem_d (kp_pair_l (ZF.modelsKP Z)) p P Rp) (dst : Smem_d (kp_pair_l (ZF.modelsKP Z)) n N Rn) (map : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω p n P N j)
    (q : Stacking_covering_true_stage_query_d (ZF.modelsKP Z) ω y)
    (idx : M.Domain) (idxV : M.mem idx V)
    (stageEntry : Rd_entry_d idx q.layer Nseq)
    (paramEntry : Rd_entry_d idx q.param rightParams)
    (rightCombined : ∀ k B r, M.mem k V → Rd_entry_d k B Nseq →
      Rd_entry_d k r rightParams →
      ∃ x z, Rd_entry_d x B transition ∧ Rd_entry_d z r transition)
    (transitionOriginal : ∀ x z, Rd_entry_d x z transition → Rd_entry_d x z j)
    (pred : Rd_entry_d A q.predicate j) (order : Rd_entry_d L q.order j)
    (formula : Rd_entry_d a q.form j) (index : Rd_entry_d i q.slot j)
    (args : Rd_entry_d s q.args j) (wo : M.IsSetCodedWellOrder (kp_pair_l (ZF.modelsKP Z)) q.order q.layer) :
    ∃ C u x, Rd_entry_d C q.layer j ∧ Rd_entry_d u q.param j ∧
      M.mem x C ∧ Rd_entry_d x y j ∧ Ra_sw_val_d (ZF.modelsKP Z) A C L u a i s x := by
  obtain ⟨xStage, xParam, stageEdge, paramEdge⟩ :=
    rightCombined idx q.layer q.param idxV stageEntry paramEntry
  have row := transitionOriginal _ _ stageEdge
  have param := transitionOriginal _ _ paramEdge
  obtain ⟨x, xC, xy, query⟩ :=
    stacking_covering_true_stage_query_preimage_l Z hw trP trN src dst map q
      pred row order param formula index args wo
  exact ⟨xStage, xParam, x, row, param, xC, xy, query⟩

/-- 端到端消费者：实际所选坍塌产生真阶段查询，第二族桥接给出 `N_i` 与
    标准参数原像边，最后沿原 `π_{αβ}` 回拉同一实际查询值。

`bridge` 与 `rangeData` 是尚未完成的两项纸面桥接的精确接口：前者把真阶段
识别为第二族对象，后者提供原转移下的代码与有限赋值原像。 -/
theoremₛ stacking_covering_selected_second_family_query_preimage_l
    {ω A ρ C γ L η heights allowed T p f : M.Domain} {n : Nat}
    (hw : M.IsOmega ω) (lev : Ja_value_d A ρ C)
    (og : M.IsOrdinal γ) (ord : Ra_order_value_d A γ C L)
    (seq : M.IsCofinalOrdinalSequence (kp_pair_l (ZF.modelsKP Z)) heights η ρ) (sel : M.IsCofinalSubset allowed η)
    (b₀ x₀ : Fin n) (form slot args value length codeLength program root : Fin n → M.Domain)
    (oβ : M.IsOrdinal (value b₀)) (oξ : M.IsOrdinal (value x₀))
    (seed : ∀ y, M.mem y T ↔ M.mem y (value b₀) ∨ y = p)
    (input : ∀ k, M.mem (value k) C ∧ M.mem p C ∧ M.mem (form k) C ∧
      M.mem (slot k) C ∧ M.mem (args k) C)
    (code : ∀ k, Ss1_formula_d (kp_pair_l (ZF.modelsKP Z)) ω (form k) (codeLength k) (program k) (root k))
    (slotω : ∀ k, M.mem (slot k) ω) (lenω : ∀ k, M.mem (length k) ω)
    (arguments : ∀ k, M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) (args k) (length k) T)
    (evaluations : ∀ k, Ra_sw_val_d (ZF.modelsKP Z) A C L p (form k) (slot k) (args k) (value k))
    (fC : M.mem f C) (surjFn : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) f (value b₀) (value x₀))
    (onto : M.IsSetSurjectiveOnto (kp_pair_l (ZF.modelsKP Z)) f (value b₀) (value x₀))
    {p₀ Rp₀ n₀ Rn₀ P₀ N₀ j₀ V Nseq rightParams transition : M.Domain}
    (trP₀ : M.TransitiveSet P₀) (trN₀ : M.TransitiveSet N₀)
    (src₀ : Smem_d (kp_pair_l (ZF.modelsKP Z)) p₀ P₀ Rp₀) (dst₀ : Smem_d (kp_pair_l (ZF.modelsKP Z)) n₀ N₀ Rn₀)
    (map₀ : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω p₀ n₀ P₀ N₀ j₀)
    (bridge : ∀ (i d : M.Domain)
      (q : Stacking_covering_true_stage_query_d (ZF.modelsKP Z) ω (value x₀)),
      M.mem i allowed → Rd_entry_d i d heights → M.mem d ρ →
      ∃ idx, M.mem idx V ∧ Rd_entry_d idx q.layer Nseq ∧
        Rd_entry_d idx q.param rightParams)
    (rightCombined : ∀ k B r, M.mem k V → Rd_entry_d k B Nseq →
      Rd_entry_d k r rightParams →
      ∃ x z, Rd_entry_d x B transition ∧ Rd_entry_d z r transition)
    (transitionOriginal : ∀ x z, Rd_entry_d x z transition → Rd_entry_d x z j₀)
    (rangeData : ∀ q : Stacking_covering_true_stage_query_d (ZF.modelsKP Z) ω (value x₀),
      ∃ Asrc Lsrc asrc isrc ssrc,
        Rd_entry_d Asrc q.predicate j₀ ∧ Rd_entry_d Lsrc q.order j₀ ∧
        Rd_entry_d asrc q.form j₀ ∧ Rd_entry_d isrc q.slot j₀ ∧
        Rd_entry_d ssrc q.args j₀ ∧ M.IsSetCodedWellOrder (kp_pair_l (ZF.modelsKP Z)) q.order q.layer) :
    ∃ idx x Asrc Csrc Lsrc usrc asrc isrc ssrc,
      M.mem idx V ∧ M.mem x Csrc ∧ Rd_entry_d x (value x₀) j₀ ∧
      Ra_sw_val_d (ZF.modelsKP Z) Asrc Csrc Lsrc usrc asrc isrc ssrc x := by
  obtain ⟨i, d, q, isel, id', dρ⟩ :=
    stacking_covering_selected_collapse_true_stage_l Z hw lev og ord seq sel b₀ x₀
      form slot args value length codeLength program root oβ oξ seed input code slotω
      lenω arguments evaluations fC surjFn onto
  obtain ⟨idx, idxV, stageEntry, paramEntry⟩ := bridge i d q isel id' dρ
  obtain ⟨Asrc, Lsrc, asrc, isrc, ssrc, pred, order, formula, index, argsEdge, wo⟩ := rangeData q
  obtain ⟨Csrc, usrc, x, _, _, xC, xy, sourceQuery⟩ :=
    stacking_covering_second_family_query_preimage_l Z hw trP₀ trN₀ src₀ dst₀ map₀ q
      idx idxV stageEntry paramEntry rightCombined transitionOriginal pred order formula
      index argsEdge wo
  exact ⟨idx, x, Asrc, Csrc, Lsrc, usrc, asrc, isrc, ssrc,
    idxV, xC, xy, sourceQuery⟩

end YesMetaZFC.SetTheory.InnerModel.Stacking
