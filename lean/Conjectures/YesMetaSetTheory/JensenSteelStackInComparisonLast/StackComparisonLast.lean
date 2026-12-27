import YesMetaZFC.Model.SetTheory.Embedding.RankFixed
import Conjectures.YesMetaSetTheory.JensenSteelStackLimitCarrier.StackLimitCarrier
import YesMetaZFC.SetTheory.LargeCardinal.Iteration.AttemptMember

/-! # Jensen–Steel 4.24 Claim 1 的候选回升与并栈

沿原比较的模型表识别反射早行的像。再从这些原候选的载体并和序列并
恢复末模型的一个被动 Jensen 层，并比较它和末模型的实际高度。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal Stacking
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 单个候选的反射数据。早期模型必须取自搬运前的原模型表；
    两个 Jensen 层和各自的序列截取在共同反射序列中验证。 -/
def Js_stack_candidate_reflection_d (ω Ω Q θ G B X η P A : M.Domain) : Prop :=
  ∃ H V c d R S π Q₀ α earlyCode earlyRel N₀ E a b X₀ η₀ θ₀ P₀ A₀ G₀ B₀,
    M.TransitiveSet H ∧ M.TransitiveSet V ∧ Smem_d (kp_pair_l (ZF.modelsKP Z)) c H R ∧ Smem_d (kp_pair_l (ZF.modelsKP Z)) d V S ∧
    Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c d H V π ∧ Rd_entry_d Q₀ Q π ∧ Rd_entry_d α Ω π ∧
    Rd_entry_d α earlyCode Q₀ ∧ KPair_d M earlyCode N₀ earlyRel ∧
    M.IsOrdinal a ∧ M.IsOrdinal b ∧ M.IsOrdinal η₀ ∧ M.IsOrdinal θ₀ ∧
    M.MemberSubset η₀ θ₀ ∧ Ja_value_d E a X₀ ∧ Ja_value_d E b N₀ ∧
    Ra_height_d η₀ X₀ ∧ Ra_height_d θ₀ N₀ ∧
    Je_seq_passive_cut_d E η₀ P₀ ∧ Je_seq_passive_cut_d E θ₀ G₀ ∧
    Js_stack_top_rows_d E η₀ A₀ ∧ Js_stack_top_rows_d E θ₀ B₀ ∧
    Rd_entry_d X₀ X π ∧ Rd_entry_d η₀ η π ∧ Rd_entry_d θ₀ θ π ∧
    Rd_entry_d P₀ P π ∧ Rd_entry_d G₀ G π ∧ Rd_entry_d A₀ A π ∧ Rd_entry_d B₀ B π

/-- 由反射早行的表项识别末模型的载体。在同一逆坍塌中搬运候选的初段关系，
    保留同层的可能性及严格较小时的实际被动序列与主动顶行。 -/
theoremₛ js_stack_candidate_in_comparison_last_l
    {ω Ω len T Q J lastCode lastRel N θ G B X η P A : M.Domain}
    (hw : M.IsOmega ω) (diagram : It_diagram_d (kp_pair_l (ZF.modelsKP Z)) ω len T Q J)
    (lastRow : Rd_entry_d Ω lastCode Q) (lastTag : KPair_d M lastCode N lastRel)
    (reflected : Js_stack_candidate_reflection_d Z ω Ω Q θ G B X η P A) :
    (X = N ∧ η = θ ∧ P = G ∧ A = B) ∨
      (M.mem X N ∧ M.mem η θ ∧ Je_seq_passive_cut_d G η P ∧ Js_stack_top_rows_d G η A) := by
  obtain_dep ⟨H, V, c, d, R, S, π, Q₀, α, earlyCode, earlyRel, N₀, E, a, b,
    X₀, η₀, θ₀, P₀, A₀, G₀, B₀, trH, trV, source, target, map, tableImage, nodeImage,
    earlyRow, earlyTag, oa, ob, oη₀, oθ₀, heightLe, candidateLevel, earlyLevel, candidateHeight,
    earlyHeight, candidatePassive, earlyPassive, candidateTop, earlyTop, candidateImage,
    heightImage, lastHeightImage, passiveImage, lastPassiveImage, topImage, lastTopImage⟩ := reflected
  have tableH := map.1.1.input_mem_of_pairMember tableImage
  have codeH := (rd_entry_transitive_l trH tableH earlyRow).2
  obtain_dep ⟨code, _, codeImage⟩ := map.1.1.2.2 earlyCode codeH
  have row := (map.entry_l Z hw trH trV source target nodeImage codeImage tableImage).mp earlyRow
  have lastCodeImage : Rd_entry_d earlyCode lastCode π :=
    (diagram.model_function.2 Ω code lastCode row lastRow) ▸ codeImage
  obtain_dep ⟨Y₀, _, _, _, tag, carrierImage, _⟩ :=
    map.kpair_preimage_l Z hw trH trV source target lastCodeImage lastTag
  have lastImage : Rd_entry_d N₀ N π := (kpair_injective_l M tag earlyTag).1 ▸ carrierImage
  rcases js_stack_compare_sequence_collapse_l Z hw trH trV source target map oa ob oη₀ oθ₀
      candidateLevel earlyLevel candidateHeight earlyHeight candidatePassive earlyPassive candidateTop earlyTop
      candidateImage lastImage heightImage lastHeightImage passiveImage lastPassiveImage topImage lastTopImage with
    same | proper | reverse
  · exact Or.inl same
  · exact Or.inr proper
  · have back := (Smap_d.member_l (kp_pair_l (ZF.modelsKP Z)) Z hw source target map lastHeightImage heightImage).mpr reverse.2.1
    exact (KP.mem_irrefl_d (ZF.modelsKP Z) θ₀ (heightLe θ₀ back)).elim

include Z in
private theoremₛ js_stack_jensen_value_under_passive_cut_l
    {G P a X η : M.Domain} (oa : M.IsOrdinal a) (level : Ja_value_d P a X)
    (height : Ra_height_d η X) (indexed : Je_seq_indexed_d G)
    (cut : Je_seq_passive_cut_d G η P) : Ja_value_d G a X := by
  have trX := ja_value_trans_l (ZF.models_kpi_l Z) level
  apply ja_value_congr_l (ZF.models_kpi_l Z) oa level
  intro p pX
  refine ⟨fun hp => ((cut p).mp hp).1, fun hp => ?_⟩
  obtain_dep ⟨i, κ, F, oi, tag⟩ := indexed p hp
  have iX : M.mem i X := by
    obtain_dep ⟨_, _, outer⟩ := tag
    exact (outer.mem_l M trX pX).1
  exact (cut p).mpr ⟨hp, i, (height i).mpr ⟨iX, oi⟩, κ, F, tag⟩

include Z in
private theoremₛ js_stack_strict_level_and_height_l
    {G a b X Y η ζ : M.Domain} (ob : M.IsOrdinal b) (oη : M.IsOrdinal η)
    (ab : M.mem a b) (lx : Ja_value_d G a X) (ly : Ja_value_d G b Y)
    (hx : Ra_height_d η X) (hy : Ra_height_d ζ Y) : M.mem X Y ∧ M.mem η ζ := by
  have xY := ja_value_mem_l (ZF.models_kpi_l Z) ab lx ly
  obtain_dep ⟨μ, μY, read⟩ := ja_ordinal_part_l Z ob ly xY
  have eq := Z.1.eq_of_same_members μ η fun i => (read i).trans (hx i).symm
  exact ⟨xY, (hy η).mpr ⟨eq ▸ μY, oη⟩⟩

include Z in
private theoremₛ js_stack_levels_on_last_compare_l
    {G a b X η P A Y ζ Q B : M.Domain}
    (oa : M.IsOrdinal a) (ob : M.IsOrdinal b) (oη : M.IsOrdinal η) (oζ : M.IsOrdinal ζ)
    (lx : Ja_value_d G a X) (ly : Ja_value_d G b Y)
    (hx : Ra_height_d η X) (hy : Ra_height_d ζ Y)
    (px : Je_seq_passive_cut_d G η P) (py : Je_seq_passive_cut_d G ζ Q)
    (tx : Js_stack_top_rows_d G η A) (ty : Js_stack_top_rows_d G ζ B) :
    Js_stack_sequence_comparison_d X η P A Y ζ Q B := by
  rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z) oa ob with eq | ab | ba
  · subst b
    have carriers := ja_value_unique_l (ZF.models_kpi_l Z) lx ly
    subst Y
    have heights := Z.1.eq_of_same_members η ζ fun i => (hx i).trans (hy i).symm
    subst ζ
    exact Or.inl ⟨rfl, rfl, Z.1.eq_of_same_members P Q (fun p => (px p).trans (py p).symm),
      Z.1.eq_of_same_members A B (fun p => (tx p).trans (ty p).symm)⟩
  · obtain ⟨xY, ηζ⟩ := js_stack_strict_level_and_height_l Z ob oη ab lx ly hx hy
    exact Or.inr (Or.inl ⟨xY, ηζ, js_stack_passive_cut_nested_l (oζ.transitive η ηζ) px py,
      js_stack_top_rows_of_passive_cut_l ηζ tx py⟩)
  · obtain ⟨yX, ζη⟩ := js_stack_strict_level_and_height_l Z oa oζ ba ly lx hy hx
    exact Or.inr (Or.inr ⟨yX, ζη, js_stack_passive_cut_nested_l (oη.transitive ζ ζη) py px,
      js_stack_top_rows_of_passive_cut_l ζη ty px⟩)

/-- 从原候选集构造末模型的实际被动 Jensen 初段。候选之间的比较从末模型
    的同一被动序列得出。若候选高度有严格低于末模型高度的共同上界，
    并栈载体属于末模型。 -/
theoremₛ js_stack_union_in_comparison_last_l
    {ω Ω len T Q J lastCode lastRel N n θ G B C : M.Domain}
    (hw : M.IsOmega ω) (diagram : It_diagram_d (kp_pair_l (ZF.modelsKP Z)) ω len T Q J)
    (lastRow : Rd_entry_d Ω lastCode Q) (lastTag : KPair_d M lastCode N lastRel)
    (oLast : M.IsOrdinal n) (lastLevel : Ja_value_d G n N) (lastHeight : Ra_height_d θ N)
    (indexed : Je_seq_indexed_d G)
    (seed : ∃ r X η P A, M.mem r C ∧ Rd_quad_d r X η P A)
    (ordinal : ∀ {r X η P A}, M.mem r C → Rd_quad_d r X η P A → M.IsOrdinal η)
    (layers : ∀ {r X η P A}, M.mem r C → Rd_quad_d r X η P A →
      Ra_level_d P X ∧ Ra_height_d η X)
    (higher : ∀ {r X η P A}, M.mem r C → Rd_quad_d r X η P A →
      ∃ s Y ζ Q' B', M.mem s C ∧ Rd_quad_d s Y ζ Q' B' ∧ M.mem η ζ)
    (reflected : ∀ {r X η P A}, M.mem r C → Rd_quad_d r X η P A →
      Js_stack_candidate_reflection_d Z ω Ω Q θ G B X η P A) :
    ∃ E U b δ, M.IsLimitOrdinal b ∧ M.IsLimitOrdinal δ ∧
      Ja_value_d E b U ∧ Ja_value_d G b U ∧ Ra_height_d δ U ∧ Je_seq_passive_cut_d G δ E ∧
      (∀ x, M.mem x U ↔ ∃ r X η P A, M.mem r C ∧ Rd_quad_d r X η P A ∧ M.mem x X) ∧
      M.MemberSubset U N ∧ ((U = N ∧ δ = θ) ∨ (M.mem U N ∧ M.mem δ θ)) ∧
      (∀ {r X η P A}, M.mem r C → Rd_quad_d r X η P A →
        M.mem X U ∧ M.mem η δ ∧ M.mem X N ∧ M.mem η θ ∧
        Je_seq_passive_cut_d G η P ∧ Js_stack_top_rows_d G η A) ∧
      ∀ χ, M.mem χ θ →
        (∀ {r X η P A}, M.mem r C → Rd_quad_d r X η P A → M.MemberSubset η χ) → M.mem U N := by
  have trN := ja_value_trans_l (ZF.models_kpi_l Z) lastLevel
  obtain_dep ⟨μ, oμ, cutμ⟩ := KP.ordinal_part_l (ZF.modelsKP Z) trN
  have oθ : M.IsOrdinal θ := (Z.1.eq_of_same_members μ θ
    (fun i => (cutμ i).trans (lastHeight i).symm)) ▸ oμ
  have aligned {r X η P A : M.Domain} (hr : M.mem r C) (code : Rd_quad_d r X η P A) :=
    js_stack_candidate_in_comparison_last_l Z hw diagram lastRow lastTag (reflected hr code)
  have bounded {r X η P A : M.Domain} (hr : M.mem r C) (code : Rd_quad_d r X η P A) :
      M.MemberSubset η θ := by
    rcases aligned hr code with same | proper
    · exact fun i hi => same.2.1 ▸ hi
    · exact oθ.transitive η proper.2.1
  have strict {r X η P A : M.Domain} (hr : M.mem r C) (code : Rd_quad_d r X η P A) :
      M.mem X N ∧ M.mem η θ ∧ Je_seq_passive_cut_d G η P ∧ Js_stack_top_rows_d G η A := by
    rcases aligned hr code with same | proper
    · obtain_dep ⟨s, Y, ζ, Q', B', hs, nextCode, lt⟩ := higher hr code
      have below := bounded hs nextCode η lt
      exact (KP.mem_irrefl_d (ZF.modelsKP Z) θ (same.2.1 ▸ below)).elim
    · exact proper
  have comparable {r s X η P A Y ζ Q' B' : M.Domain}
      (hr : M.mem r C) (hs : M.mem s C) (cr : Rd_quad_d r X η P A) (cs : Rd_quad_d s Y ζ Q' B') :
      Js_stack_sequence_comparison_d X η P A Y ζ Q' B' := by
    obtain ⟨_, _, px, tx⟩ := strict hr cr
    obtain ⟨_, _, py, ty⟩ := strict hs cs
    obtain ⟨⟨a, oa, lx⟩, hx⟩ := layers hr cr
    obtain ⟨⟨b, ob, ly⟩, hy⟩ := layers hs cs
    exact js_stack_levels_on_last_compare_l Z oa ob (ordinal hr cr) (ordinal hs cs)
      (js_stack_jensen_value_under_passive_cut_l Z oa lx hx indexed px)
      (js_stack_jensen_value_under_passive_cut_l Z ob ly hy indexed py) hx hy px py tx ty
  obtain_dep ⟨E, U, b, δ, _, lim, limHeight, stack, height, _, _, members, rows, rowBelow,
    _, original, _⟩ := js_stack_limit_carrier_l Z seed ordinal layers higher comparable
  have passive : Je_seq_passive_cut_d G δ E := by
    intro p
    constructor
    · intro hp
      obtain_dep ⟨r, X, η, P, A, hr, code, pP⟩ := (rows p).mp hp
      exact ⟨(((strict hr code).2.2.1 p).mp pP).1, rowBelow p hp⟩
    · rintro ⟨pG, i, iδ, κ, F, tag⟩
      obtain ⟨iU, oi⟩ := (height i).mp iδ
      obtain_dep ⟨r, X, η, P, A, hr, code, iX⟩ := (members i).mp iU
      have iη := ((layers hr code).2 i).mpr ⟨iX, oi⟩
      have pP := ((strict hr code).2.2.1 p).mpr ⟨pG, i, iη, κ, F, tag⟩
      exact (rows p).mpr ⟨r, X, η, P, A, hr, code, pP⟩
  have levU := js_stack_jensen_value_under_passive_cut_l Z lim.1 stack height indexed passive
  have sub : M.MemberSubset U N := by
    intro x hx
    obtain_dep ⟨r, X, η, P, A, hr, code, xX⟩ := (members x).mp hx
    exact trN X (strict hr code).1 x xX
  have leIndex := ja_index_le_of_ordinals_l Z hw lim.1 oLast levU lastLevel (fun x hx _ => sub x hx)
  have relation : (U = N ∧ δ = θ) ∨ (M.mem U N ∧ M.mem δ θ) := by
    rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z) lim.1 oLast with eq | lt | gt
    · have atLastIndex : Ja_value_d G n U := eq ▸ levU
      have eqU : U = N := ja_value_unique_l (ZF.models_kpi_l Z) atLastIndex lastLevel
      have eqHeight : δ = θ := by
        subst N
        exact Z.1.eq_of_same_members δ θ fun i => (height i).trans (lastHeight i).symm
      exact Or.inl ⟨eqU, eqHeight⟩
    · exact Or.inr (js_stack_strict_level_and_height_l Z oLast limHeight.1 lt levU lastLevel height lastHeight)
    · exact (KP.mem_irrefl_d (ZF.modelsKP Z) n (leIndex n gt)).elim
  refine ⟨E, U, b, δ, lim, limHeight, stack, levU, height, passive, members, sub, relation, ?_, ?_⟩
  · intro r X η P A hr code
    exact ⟨(original hr code).1, (original hr code).2.1, strict hr code⟩
  · intro χ χθ below
    rcases relation with same | strictU
    · have χδ : M.mem χ δ := same.2.symm ▸ χθ
      obtain ⟨χU, oχ⟩ := (height χ).mp χδ
      obtain_dep ⟨r, X, η, P, A, hr, code, χX⟩ := (members χ).mp χU
      have χη := ((layers hr code).2 χ).mpr ⟨χX, oχ⟩
      exact (KP.mem_irrefl_d (ZF.modelsKP Z) χ (below hr code χ χη)).elim
    · exact strictU.1

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
