import Conjectures.YesMetaSetTheory.JensenSteelStackLimitCarrier
import Conjectures.YesMetaSetTheory.JensenSteelStackInComparisonLast.StackComparisonLast

theorem Conjectures.YesMetaSetTheory.JensenSteelStackInComparisonLast :
  ∀ {M : YesMetaZFC.SetTheory.Structure} (Z : M.Models YesMetaZFC.SetTheory.ZF),
  let I := YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z)
  let entry := YesMetaZFC.SetTheory.InnerModel.Rd_entry_d (M := M)
  let quad := YesMetaZFC.SetTheory.InnerModel.Rd_quad_d (M := M)
  let pair := YesMetaZFC.SetTheory.KPair_d M
  let diagram := YesMetaZFC.SetTheory.LargeCardinal.It_diagram_d I
  let level := YesMetaZFC.SetTheory.InnerModel.Ja_value_d (M := M)
  let isLayer := YesMetaZFC.SetTheory.InnerModel.Ra_level_d (M := M)
  let height := YesMetaZFC.SetTheory.InnerModel.Ra_height_d (M := M)
  let indexed := YesMetaZFC.SetTheory.InnerModel.Stacking.Je_seq_indexed_d (M := M)
  let cut := YesMetaZFC.SetTheory.InnerModel.Stacking.Je_seq_passive_cut_d (M := M)
  let topRows := YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_stack_top_rows_d (M := M)
  let reflects := fun (ω Ω Q θ G B X η P A : M.Domain) =>
    ∃ H V c d R S π Q₀ α earlyCode earlyRel N₀ E a b X₀ η₀ θ₀ P₀ A₀ G₀ B₀,
      M.TransitiveSet H ∧ M.TransitiveSet V ∧
      YesMetaZFC.SetTheory.Internal.Smem_d I c H R ∧
      YesMetaZFC.SetTheory.Internal.Smem_d I d V S ∧
      YesMetaZFC.SetTheory.Internal.Smap_d I ω c d H V π ∧
      entry Q₀ Q π ∧ entry α Ω π ∧ entry α earlyCode Q₀ ∧ pair earlyCode N₀ earlyRel ∧
      M.IsOrdinal a ∧ M.IsOrdinal b ∧ M.IsOrdinal η₀ ∧ M.IsOrdinal θ₀ ∧
      M.MemberSubset η₀ θ₀ ∧ level E a X₀ ∧ level E b N₀ ∧ height η₀ X₀ ∧ height θ₀ N₀ ∧
      cut E η₀ P₀ ∧ cut E θ₀ G₀ ∧ topRows E η₀ A₀ ∧ topRows E θ₀ B₀ ∧
      entry X₀ X π ∧ entry η₀ η π ∧ entry θ₀ θ π ∧ entry P₀ P π ∧
      entry G₀ G π ∧ entry A₀ A π ∧ entry B₀ B π
  (∀ {ω Ω len T Q J lastCode lastRel N θ G B X η P A : M.Domain}
    (hw : M.IsOmega ω) (orig : diagram ω len T Q J)
    (lastRow : entry Ω lastCode Q) (lastTag : pair lastCode N lastRel)
    (reflected : reflects ω Ω Q θ G B X η P A),
    (X = N ∧ η = θ ∧ P = G ∧ A = B) ∨
      (M.mem X N ∧ M.mem η θ ∧ cut G η P ∧ topRows G η A)) ∧
  (∀ {ω Ω len T Q J lastCode lastRel N n θ G B C : M.Domain}
    (hw : M.IsOmega ω) (orig : diagram ω len T Q J)
    (lastRow : entry Ω lastCode Q) (lastTag : pair lastCode N lastRel)
    (oLast : M.IsOrdinal n) (lastLevel : level G n N) (lastHeight : height θ N)
    (onSequence : indexed G)
    (seed : ∃ r X η P A, M.mem r C ∧ quad r X η P A)
    (ordinal : ∀ {r X η P A}, M.mem r C → quad r X η P A → M.IsOrdinal η)
    (layers : ∀ {r X η P A}, M.mem r C → quad r X η P A → isLayer P X ∧ height η X)
    (higher : ∀ {r X η P A}, M.mem r C → quad r X η P A →
      ∃ s Y ζ Q' B', M.mem s C ∧ quad s Y ζ Q' B' ∧ M.mem η ζ)
    (reflected : ∀ {r X η P A}, M.mem r C → quad r X η P A → reflects ω Ω Q θ G B X η P A),
    ∃ E U b δ, M.IsLimitOrdinal b ∧ M.IsLimitOrdinal δ ∧
      level E b U ∧ level G b U ∧ height δ U ∧ cut G δ E ∧
      (∀ x, M.mem x U ↔ ∃ r X η P A, M.mem r C ∧ quad r X η P A ∧ M.mem x X) ∧
      M.MemberSubset U N ∧ ((U = N ∧ δ = θ) ∨ (M.mem U N ∧ M.mem δ θ)) ∧
      (∀ {r X η P A}, M.mem r C → quad r X η P A →
        M.mem X U ∧ M.mem η δ ∧ M.mem X N ∧ M.mem η θ ∧ cut G η P ∧ topRows G η A) ∧
      ∀ χ, M.mem χ θ →
        (∀ {r X η P A}, M.mem r C → quad r X η P A → M.MemberSubset η χ) → M.mem U N) := by
  intro M Z
  dsimp only
  constructor
  · intro ω Ω len T Q J lastCode lastRel N θ G B X η P A
    intro hw orig lastRow lastTag reflected
    exact YesMetaZFC.SetTheory.InnerModel.NoWoodin.js_stack_candidate_in_comparison_last_l Z
      hw orig lastRow lastTag reflected
  · intro ω Ω len T Q J lastCode lastRel N n θ G B C
    intro hw orig lastRow lastTag oLast lastLevel lastHeight onSequence seed ordinal layers higher reflected
    exact YesMetaZFC.SetTheory.InnerModel.NoWoodin.js_stack_union_in_comparison_last_l Z
      hw orig lastRow lastTag oLast lastLevel lastHeight onSequence seed ordinal layers higher reflected
