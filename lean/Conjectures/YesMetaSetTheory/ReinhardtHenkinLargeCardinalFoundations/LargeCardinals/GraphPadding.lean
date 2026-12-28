import Conjectures.YesMetaSetTheory.ReinhardtHenkinLargeCardinalFoundations.LargeCardinals.ProtoOmegaHuge

namespace Reinhardt
namespace LargeCardinals
namespace ClosureCardinals

open YesMetaZFC.SetTheory
open YesMetaZFC.SetTheory.Definitional.Project
open Reinhardt.SetTheory.NBG
open Reinhardt.LargeCardinals.ProtoOmegaHuge

universe u

noncomputable def paddedValue (𝒞 : OrderedPairConvention) :
    BinarySchema 3 where
  code := closedₛ .disj
    (.conj (.mem (.bound 1) (.bound 3))
      (Formula.orderedPairMem 𝒞 (.bound 1) (.bound 0) (.bound 2)))
    (.conj (.neg (.mem (.bound 1) (.bound 3)))
      (Formula.extensionalEq (.bound 0) (.bound 4)))

theorem denote_paddedValue_iff
    {V : Structure.{u}} {𝒞 : OrderedPairConvention}
    (I : 𝒞.Interpretation V) (hExt : Extensional V)
    (env : Env V 3) (input output : V.Domain) :
    (paddedValue 𝒞).denote env input output ↔
      (V.mem input (env.bound 1) ∧
        V.PairMember I input output (env.bound 0)) ∨
      (¬ V.mem input (env.bound 1) ∧ output = env.bound 2) := by
  simp only [paddedValue, schema_eval, Formula.satisfies_disj_iff,
    Formula.satisfies_conj_iff, Formula.satisfies_neg_iff,
    Formula.satisfies_mem_iff, Formula.satisfies_orderedPairMem_iff I,
    Formula.satisfies_extensionalEq_iff_eq hExt,
    Term.eval_bound_zero_push, Term.eval_bound_one_push,
    Term.eval_bound_two_push, Term.eval_bound_three_push,
    Term.eval_bound_four_push]
  rfl

theorem exists_paddedFunction
    {V : Structure.{u}} (hZF : V.Models ZF)
    {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation V)
    {graph source target length filler : V.Domain}
    (hGraph : V.IsSetFunctionFromTo I graph source target)
    (hFiller : V.mem filler target) :
    ∃ padded,
      V.IsSetFunctionFromTo I padded length target ∧
        ∀ input output,
          V.PairMember I input output padded ↔
            V.mem input length ∧
              ((V.mem input source ∧
                  V.PairMember I input output graph) ∨
                (¬ V.mem input source ∧ output = filler)) := by
  let env : Env V 3 := {
    bound := Fin.cases graph <| Fin.cases source <| Fin.cases filler Fin.elim0
    free := fun _ => filler
  }
  have hDenote := denote_paddedValue_iff I hZF.1 env
  rcases ZF.exists_setFunctionFromTo_of_denote
      hZF I (paddedValue 𝒞) env
      (by
        intro input hInput
        by_cases hInputSource : V.mem input source
        · rcases hGraph.2.2 input hInputSource with ⟨output, _, hPair⟩
          refine ⟨output, ?_⟩
          rw [hDenote input output]
          exact Or.inl ⟨hInputSource, hPair⟩
        · refine ⟨filler, ?_⟩
          rw [hDenote input filler]
          exact Or.inr ⟨hInputSource, rfl⟩)
      (by
        intro input _ first second hFirst hSecond
        rw [hDenote input first] at hFirst
        rw [hDenote input second] at hSecond
        rcases hFirst with ⟨hFirstSource, hFirstPair⟩ | ⟨hFirstNot, hFirstEq⟩
        · rcases hSecond with ⟨_, hSecondPair⟩ | ⟨hSecondNot, _⟩
          · exact hGraph.1.2 input first second hFirstPair hSecondPair
          · exact False.elim <| hSecondNot hFirstSource
        · rcases hSecond with ⟨hSecondSource, _⟩ | ⟨_, hSecondEq⟩
          · exact False.elim <| hFirstNot hSecondSource
          · exact hFirstEq.trans hSecondEq.symm)
      (by
        intro input output _ hValue
        rw [hDenote input output] at hValue
        rcases hValue with ⟨_, hPair⟩ | ⟨_, rfl⟩
        · exact hGraph.output_mem_of_pairMember hPair
        · exact hFiller) with
    ⟨padded, hPadded, hPairs⟩
  refine ⟨padded, hPadded, fun input output => ?_⟩
  rw [hPairs input output, hDenote input output]
  rfl

theorem exists_paddedFunction_mem
    {V : Structure.{u}} {C : Class V}
    (hZF : V.Models ZF)
    {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation V)
    {graph source target length filler : V.Domain}
    (hClosure : ExternalFunctionClosure V C I length)
    (hGraph : V.IsSetFunctionFromTo I graph source target)
    (hFiller : V.mem filler target)
    (hTarget : ∀ value, V.mem value target → C value) :
    ∃ padded,
      C padded ∧
      V.IsSetFunctionFromTo I padded length target ∧
        ∀ input output,
          V.PairMember I input output padded ↔
            V.mem input length ∧
              ((V.mem input source ∧
                  V.PairMember I input output graph) ∨
                (¬ V.mem input source ∧ output = filler)) := by
  rcases exists_paddedFunction hZF I hGraph hFiller with
    ⟨padded, hPadded, hPairs⟩
  refine ⟨padded, ?_, hPadded, hPairs⟩
  apply hClosure padded target hPadded
  intro index value hPair
  rcases (hPairs index value).mp hPair with ⟨_, hValue⟩
  rcases hValue with ⟨_, hGraphPair⟩ | ⟨_, rfl⟩
  · exact hTarget value (hGraph.output_mem_of_pairMember hGraphPair)
  · exact hTarget _ hFiller

theorem exists_ambientTruncation
    {V : Structure.{u}} (hZF : V.Models ZF)
    {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation V)
    {graph source target length filler padded : V.Domain}
    (hGraph : V.IsSetFunctionFromTo I graph source target)
    (hPadded : V.IsSetFunctionFromTo I padded length target)
    (hPairs :
      ∀ input output,
        V.PairMember I input output padded ↔
          V.mem input length ∧
            ((V.mem input source ∧
                V.PairMember I input output graph) ∨
              (¬ V.mem input source ∧ output = filler)))
    (hSource : ∀ input, V.mem input source → V.mem input length) :
    ∃ truncated,
      V.IsSetFunctionFromTo I truncated source target ∧
      truncated = graph := by
  rcases ZF.exists_restriction hZF I padded source with
    ⟨truncated, hRestriction⟩
  have hTruncated : V.IsSetFunctionFromTo I truncated source target :=
    hRestriction.isSetFunctionFromTo hPadded hSource
  refine ⟨truncated, hTruncated, ?_⟩
  apply hZF.1.eq_of_same_members
  intro pair
  constructor
  · intro hPair
    rcases hRestriction.1 pair hPair with ⟨input, output, hCode⟩
    have hTruncatedPair : V.PairMember I input output truncated :=
      ⟨pair, hCode, hPair⟩
    rcases (hRestriction.2 input output).mp hTruncatedPair with
      ⟨hInput, hPaddedPair⟩
    rcases (hPairs input output).mp hPaddedPair with ⟨_, hValue⟩
    rcases hValue with ⟨_, hGraphPair⟩ | ⟨hNot, _⟩
    · rcases hGraphPair with ⟨pair', hCode', hPair'⟩
      have hPairEq : pair' = pair := I.unique hCode' hCode
      subst pair'
      exact hPair'
    · exact False.elim <| hNot hInput
  · intro hPair
    rcases hGraph.1.1 pair hPair with ⟨input, output, hCode⟩
    have hGraphPair : V.PairMember I input output graph :=
      ⟨pair, hCode, hPair⟩
    have hInput : V.mem input source :=
      hGraph.input_mem_of_pairMember hGraphPair
    have hPaddedPair : V.PairMember I input output padded :=
      (hPairs input output).mpr
        ⟨hSource input hInput, Or.inl ⟨hInput, hGraphPair⟩⟩
    have hTruncatedPair : V.PairMember I input output truncated :=
      (hRestriction.2 input output).mpr ⟨hInput, hPaddedPair⟩
    rcases hTruncatedPair with ⟨pair', hCode', hPair'⟩
    have hPairEq : pair' = pair := I.unique hCode' hCode
    subst pair'
    exact hPair'

end ClosureCardinals
end LargeCardinals
end Reinhardt
