import Conjectures.YesMetaSetTheory.SteelIndexedCutAndComparisonBottom.IndexedTreeCut
import Conjectures.YesMetaSetTheory.JensenSteelPhalanxFirstOverflowMeasure.PhalanxMeasureEndpoint
import Conjectures.YesMetaSetTheory.JensenSteelComparisonExcludesOldRoot.CoverComparisonShorter
import Conjectures.YesMetaSetTheory.JensenSteelComparisonDisagreement.CoverComparisonDisagreementIndex
import Conjectures.YesMetaSetTheory.JensenSteelComparisonDisagreement.CoverComparisonSynchronous

theorem Conjectures.YesMetaSetTheory.JensenSteelComparisonDisagreement :
  ∀ {M : YesMetaZFC.SetTheory.Structure} (Z : M.Models YesMetaZFC.SetTheory.ZF),
  let kp := YesMetaZFC.SetTheory.ZF.modelsKP Z
  let I := YesMetaZFC.SetTheory.InnerModel.kp_pair_l kp
  let entry := YesMetaZFC.SetTheory.InnerModel.Rd_entry_d (M := M)
  let triple := YesMetaZFC.SetTheory.InnerModel.Rd_triple_d (M := M)
  let payload := YesMetaZFC.SetTheory.LargeCardinal.It_payload_d (M := M)
  let completed := YesMetaZFC.SetTheory.LargeCardinal.Steel_indexed_application_d (M := M)
  let family := YesMetaZFC.SetTheory.LargeCardinal.Em_source_d (M := M)
  let space := YesMetaZFC.SetTheory.Fseq_space_d I
  let tables := YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_phalanx_tables_d Z
  let membership := YesMetaZFC.SetTheory.Internal.Smem_d I
  let levelAt := YesMetaZFC.SetTheory.InnerModel.Ja_value_d (M := M)
  let stepAt := YesMetaZFC.SetTheory.InnerModel.Ja_step_d (M := M)
  let acceptable := YesMetaZFC.SetTheory.InnerModel.Ra_acceptable_d kp
  let finiteMap := YesMetaZFC.SetTheory.InnerModel.Fn0_d (M := M)
  let move (ω Q E N S P i A p κ ν l F : M.Domain) : Prop :=
    entry i A S ∧ entry i p E ∧ payload p κ ν F ∧ entry i ν N ∧ completed ω Q E S P i l
  let single (A l : M.Domain) : Prop :=
    ∀ r r' κ κ' F F', M.mem r A → M.mem r' A → triple r l κ F → triple r' l κ' F' → r = r'
  let differsAt (A B l : M.Domain) : Prop :=
    ∃ r κ F, triple r l κ F ∧ ((M.mem r A ∧ ¬ M.mem r B) ∨ (M.mem r B ∧ ¬ M.mem r A))
  let firstDiff (A B l : M.Domain) : Prop :=
    differsAt A B l ∧ (∀ i r κ F, M.mem i l → triple r i κ F → (M.mem r A ↔ M.mem r B))
  let heads (H s i j : M.Domain) : Prop :=
    ∃ p, entry s p H ∧ YesMetaZFC.SetTheory.KPair_d M p i j
  let clocked (β H J : M.Domain) : Prop :=
    M.IsSequenceOfLength I H β ∧ M.IsSetFunction I J ∧
    (∀ s t l l', M.mem s t → entry s l J → entry t l' J → M.mem l l') ∧
    (∀ s t i j i' j', M.mem s t → heads H s i j → heads H t i' j' → M.mem i i' ∧ M.mem j j')
  (∀ {ω Q E N S P i A p F Q' E' N' S' P' j B p' F' κ l X X' supports : M.Domain}
    (left : move ω Q E N S P i A p κ l l F)
    (right : move ω Q' E' N' S' P' j B p' κ l l F')
    (leftMoves : M.IsSetFunction I E) (rightMoves : M.IsSetFunction I E')
    (leftSequences : M.IsSetFunction I S) (rightSequences : M.IsSetFunction I S')
    (differs : firstDiff A B l)
    (leftSingle : single A l) (rightSingle : single B l)
    (leftGraph : M.IsSetRelation I F) (rightGraph : M.IsSetRelation I F')
    (leftFamily : family ω κ l X F) (rightFamily : family ω κ l X' F')
    (supportSpace : space ω l supports),
    p ≠ p' ∧ ¬ (M.IsRestrictionOf I F F' supports ∨ M.IsRestrictionOf I F' F supports)) ∧
  (∀ {ω β H J s t i j i' j' a α T Q G E Applied Degree N L D a' α' T' Q' G' E' Applied' Degree' N' L' D'
      S S' P P' A₀ A₁ A₀' A₁' p p' κ κ' ν ν' l l' F F' c X R b bound supports : M.Domain}
    (clock : clocked β H J)
    (early : heads H s i j) (late : heads H t i' j')
    (earlyIndex : entry s l J) (lateIndex : entry t l' J) (lengthOrder : M.mem l l')
    (leftTree : tables a α T Q G E Applied Degree N L D)
    (rightTree : tables a' α' T' Q' G' E' Applied' Degree' N' L' D')
    (leftSequences : M.IsSetFunction I S) (rightSequences : M.IsSetFunction I S')
    (oldMove : move ω Q E N S P i A₀ p κ ν l F)
    (nextMove : move ω Q' E' N' S' P' j' A₁' p' κ' ν' l' F')
    (oldRight : entry j A₀' S') (lateLeft : entry i' A₁ S)
    (oldDiff : firstDiff A₀ A₀' l)
    (boundOrdinal : M.IsOrdinal bound)
    (candidate : ∃ k, M.mem k bound ∧ differsAt A₁ A₁' k)
    (lateSelection : ∀ k, M.mem k bound → firstDiff A₁ A₁' k → entry t k J)
    (oldSingle : single A₀ l) (oldSingle' : single A₀' l)
    (nextSingle : single A₁ l') (nextSingle' : single A₁' l')
    (lateRow : entry i' c Q) (lateModel : membership c X R)
    (ob : M.IsOrdinal b) (level : levelAt A₁ b X) (accept : acceptable A₁ b)
    (normalCardinal : M.mem i i' → completed ω Q E S P i l →
      entry i' c Q → membership c X R →
      M.mem l X ∧ ∀ μ f, M.mem μ l → M.mem f X → ¬ M.IsSetInjectionFromTo I f l μ)
    (initialSegment : ∀ r K₀ r' K₁, entry i r P → triple r l κ K₀ →
      M.mem r A₀ → ¬ M.mem r A₀' → entry j' r' P' → triple r' l' κ' K₁ →
      M.mem r' A₁' → ¬ M.mem r' A₁ → entry j A₀' S' → entry i' A₁ S →
      entry i ν N → entry j' ν' N' →
      ((ν = l ∧ F = K₀) ∨ (M.mem ν l ∧ ∀ a U, entry a U F ↔
        (∃ n, M.mem n ω ∧ finiteMap n ν a) ∧ entry a U K₀)) →
      ((ν' = l' ∧ F' = K₁) ∨ (M.mem ν' l' ∧ ∀ a U, entry a U F' ↔
        (∃ n, M.mem n ω ∧ finiteMap n ν' a) ∧ entry a U K₁)) →
      ((space ω ν supports ∧ M.IsRestrictionOf I F F' supports) ∨
        (space ω ν' supports ∧ M.IsRestrictionOf I F' F supports)) → M.mem r A₁')
    (indexBirth : ∀ r K₀, M.mem r A₁ → triple r l κ K₀ →
      ∃ a U W μ Z₀, M.mem a b ∧ levelAt A₁ a U ∧ stepAt A₁ U W ∧ M.MemberSubset l U ∧
        M.mem μ l ∧ M.mem Z₀ W ∧ ¬ M.mem Z₀ U ∧ M.MemberSubset Z₀ μ),
    ¬ ((space ω ν supports ∧ M.IsRestrictionOf I F F' supports) ∨
      (space ω ν' supports ∧ M.IsRestrictionOf I F' F supports))) := by
  intro M Z
  dsimp only
  constructor
  · intro ω Q E N S P i A p F Q' E' N' S' P' j B p' F' κ l X X' supports
    intro left right leftMoves rightMoves leftSequences rightSequences differs leftSingle rightSingle
    intro leftGraph rightGraph leftFamily rightFamily supportSpace
    exact YesMetaZFC.SetTheory.InnerModel.NoWoodin.js_cover_same_step_full_support_excluded_l Z
      ⟨left.1, left.2.1, left.2.2.1, left.2.2.2.1, left.2.2.2.2⟩
      ⟨right.1, right.2.1, right.2.2.1, right.2.2.2.1, right.2.2.2.2⟩
      leftMoves rightMoves leftSequences rightSequences ⟨differs.1, differs.2⟩
      leftSingle rightSingle leftGraph rightGraph leftFamily rightFamily supportSpace
  · intro ω β H J s t i j i' j' a α T Q G E Applied Degree N L D a' α' T' Q' G' E' Applied' Degree' N' L' D'
    intro S S' P P' A₀ A₁ A₀' A₁' p p' κ κ' ν ν' l l' F F' c X R b bound supports
    intro clock early late earlyIndex lateIndex lengthOrder leftTree rightTree leftSequences rightSequences
    intro oldMove nextMove oldRight lateLeft oldDiff boundOrdinal candidate lateSelection
    intro oldSingle oldSingle' nextSingle nextSingle' lateRow lateModel ob level accept normalCardinal initialSegment indexBirth
    exact YesMetaZFC.SetTheory.InnerModel.NoWoodin.js_cover_asynchronous_short_restriction_excluded_l Z
      ⟨clock.1, clock.2.1, clock.2.2.1, clock.2.2.2⟩ early late earlyIndex lateIndex lengthOrder
      leftTree rightTree leftSequences rightSequences
      ⟨oldMove.1, oldMove.2.1, oldMove.2.2.1, oldMove.2.2.2.1, oldMove.2.2.2.2⟩
      ⟨nextMove.1, nextMove.2.1, nextMove.2.2.1, nextMove.2.2.2.1, nextMove.2.2.2.2⟩
      oldRight lateLeft ⟨oldDiff.1, oldDiff.2⟩ boundOrdinal candidate
      (fun k hk h => lateSelection k hk ⟨h.differs, h.below⟩)
      oldSingle oldSingle' nextSingle nextSingle' lateRow lateModel ob level accept normalCardinal initialSegment indexBirth
