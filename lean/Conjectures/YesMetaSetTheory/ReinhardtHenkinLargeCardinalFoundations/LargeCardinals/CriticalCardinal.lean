import Conjectures.YesMetaSetTheory.ReinhardtHenkinLargeCardinalFoundations.LargeCardinals.OrdinalTransport
import Conjectures.YesMetaSetTheory.ReinhardtHenkinLargeCardinalFoundations.LargeCardinals.ProtoOmegaHugeSupremum

namespace Reinhardt.LargeCardinals.CriticalCardinal

open YesMetaZFC.SetTheory
open YesMetaZFC.SetTheory.Definitional.Project
open Reinhardt.SetTheory.NBG
open Reinhardt.LargeCardinals.ProtoOmegaHuge
open Reinhardt.LargeCardinals.ProtoOmegaHugeSupremum
open Reinhardt.LargeCardinals.OrdinalTransport

universe u

private def anchoredEnv {S : Structure.{u}} (anchor : S.Domain) : Env S 0 where
  bound := Fin.elim0
  free := fun _ => anchor

private theorem anchoredEnvRel {S : Structure.{u}} {T : Structure.{u}}
    (embedding : ClassEmbedding S T) {source : S.Domain} {target : T.Domain}
    (hSource : embedding.relation source target) :
    EnvRel embedding (anchoredEnv source) (anchoredEnv target) :=
  ⟨fun index => Fin.elim0 index, fun _ => hSource⟩

theorem setSurjectiveOnto_iff_of_relation
    {V : Structure.{u}} {C : Class V} {hC : ∃ value, C value}
    (embedding : VToMEmbedding V C hC)
    (hElementary : embedding.Elementary)
    {𝒞 : OrderedPairConvention}
    (I : 𝒞.Interpretation V)
    (J : 𝒞.Interpretation (Target V C hC))
    {function source target : V.Domain}
    {functionImage sourceImage targetImage : (Target V C hC).Domain}
    (hFunction : embedding.relation function functionImage)
    (hSource : embedding.relation source sourceImage)
    (hTarget : embedding.relation target targetImage) :
    V.IsSetSurjectiveOnto I function source target ↔
      (Target V C hC).IsSetSurjectiveOnto J functionImage sourceImage targetImage := by
  let sourceEnv := anchoredEnv function
  let targetEnv := anchoredEnv functionImage
  have hEnv : EnvRel embedding
      (((sourceEnv.push function).push source).push target)
      (((targetEnv.push functionImage).push sourceImage).push targetImage) :=
    (((anchoredEnvRel embedding hFunction).push hFunction).push hSource).push hTarget
  have hFormula :=
    hElementary
      (Formula.isSurjectiveOnto 𝒞 (.bound 2) (.bound 1) (.bound 0))
      (((sourceEnv.push function).push source).push target)
      (((targetEnv.push functionImage).push sourceImage).push targetImage)
      hEnv
  simpa only [Formula.satisfies_isSurjectiveOnto_iff I,
    Formula.satisfies_isSurjectiveOnto_iff J,
    Term.eval_bound_zero_push, Term.eval_bound_one_push,
    Term.eval_bound_two_push] using hFormula

theorem isCardinal_iff_of_relation
    {V : Structure.{u}} {C : Class V} {hC : ∃ value, C value}
    (embedding : VToMEmbedding V C hC)
    (hElementary : embedding.Elementary)
    (hExtV : Extensional V)
    (hExtC : Extensional (Target V C hC))
    {𝒞 : OrderedPairConvention}
    (I : 𝒞.Interpretation V)
    (J : 𝒞.Interpretation (Target V C hC))
    {value : V.Domain} {image : (Target V C hC).Domain}
    (hImage : embedding.relation value image) :
    V.IsCardinal I value ↔ (Target V C hC).IsCardinal J image := by
  have hFormula := hElementary (Formula.isCardinal 𝒞 (.bound 0))
    ((anchoredEnv value).push value) ((anchoredEnv image).push image)
    ((anchoredEnvRel embedding hImage).push hImage)
  simpa only [Formula.satisfies_isCardinal_iff I hExtV,
    Formula.satisfies_isCardinal_iff J hExtC, Term.eval_bound_zero_push] using hFormula

theorem critical_isCardinal
    {V : Structure.{u}} {C : Class V} {hC : ∃ value, C value}
    {𝒞 : OrderedPairConvention}
    (I : 𝒞.Interpretation V)
    (J : 𝒞.Interpretation (Target V C hC))
    {embedding : VToMEmbedding V C hC}
    {κ : V.Domain}
    (hV : V.Models KP)
    (hTargetZF : (Target V C hC).Models ZF)
    (hTransitive : ClassTransitive V C)
    (hElementary : embedding.Elementary)
    (hCritical : IsCriticalPoint V C hC embedding κ) :
    V.IsCardinal I κ := by
  refine ⟨hCritical.ordinal, ?_⟩
  intro beta hBeta hEquinumerous
  rcases hEquinumerous with ⟨function, hBijection⟩
  have hFunction : V.IsSetFunctionFromTo I function beta κ := hBijection.1.1
  obtain ⟨criticalImage, hCriticalImage⟩ := embedding.isFunction.total κ
  obtain ⟨functionImage, hFunctionImage⟩ := embedding.isFunction.total function
  obtain ⟨betaImage, hBetaImage⟩ := embedding.isFunction.total beta
  have hCriticalMem : V.mem κ criticalImage.val :=
    criticalPoint_mem_image embedding hElementary hTransitive hV hCritical hCriticalImage
  have hCriticalC : C κ :=
    hTransitive κ criticalImage.val criticalImage.property hCriticalMem
  let criticalTarget : (Target V C hC).Domain := ⟨κ, hCriticalC⟩
  have hBetaOrdinal : V.IsOrdinal beta := hCritical.ordinal.mem hBeta
  have hBetaFixed : betaImage.val = beta :=
    hCritical.fixesBelow beta hBetaOrdinal hBeta betaImage hBetaImage
  have hImageFunction :
      (Target V C hC).IsSetFunctionFromTo J functionImage betaImage criticalImage :=
    (setFunctionFromTo_iff_of_relation embedding hElementary hV.1 hTargetZF I J
      hFunctionImage hBetaImage hCriticalImage).mp hFunction
  have hImageSurjective :
      (Target V C hC).IsSetSurjectiveOnto J functionImage betaImage criticalImage :=
    (setSurjectiveOnto_iff_of_relation embedding hElementary I J
      hFunctionImage hBetaImage hCriticalImage).mp hBijection.2
  have hCriticalTargetMem : (Target V C hC).mem criticalTarget criticalImage := hCriticalMem
  obtain ⟨input, hInput, hPair⟩ :=
    hImageSurjective criticalTarget hCriticalTargetMem
  have hInputBeta : V.mem input.val beta := by
    change V.mem input.val betaImage.val at hInput
    rw [hBetaFixed] at hInput
    exact hInput
  have hInputOrdinal : V.IsOrdinal input.val := hBetaOrdinal.mem hInputBeta
  have hInputCritical : V.mem input.val κ :=
    hCritical.ordinal.transitive beta hBeta input.val hInputBeta
  obtain ⟨sourceOutput, hSourceOutputCritical, hSourcePair⟩ :=
    hFunction.2.2 input.val hInputBeta
  have hSourceOutputOrdinal : V.IsOrdinal sourceOutput :=
    hCritical.ordinal.mem hSourceOutputCritical
  obtain ⟨selectedInput, hSelectedInput⟩ :=
    embedding.isFunction.total input.val
  have hSelectedInputVal : selectedInput.val = input.val :=
    hCritical.fixesBelow input.val hInputOrdinal hInputCritical
      selectedInput hSelectedInput
  have hSelectedInputEq : selectedInput = input :=
    Subtype.ext hSelectedInputVal
  have hInputImage : embedding.relation input.val input := by
    exact (congrArg (embedding.relation input.val) hSelectedInputEq).mp hSelectedInput
  obtain ⟨selectedOutput, hSelectedOutput⟩ :=
    embedding.isFunction.total sourceOutput
  have hSelectedOutputVal : selectedOutput.val = sourceOutput :=
    hCritical.fixesBelow sourceOutput hSourceOutputOrdinal hSourceOutputCritical
      selectedOutput hSelectedOutput
  have hSelectedPair :
      (Target V C hC).PairMember J input selectedOutput functionImage :=
    (pairMember_iff_of_relation embedding hElementary I J
      hInputImage hSelectedOutput hFunctionImage).mp hSourcePair
  have hOutputEq : criticalTarget = selectedOutput :=
    hImageFunction.1.2 input criticalTarget selectedOutput hPair hSelectedPair
  have hCriticalEq : κ = sourceOutput :=
    (congrArg Subtype.val hOutputEq).trans hSelectedOutputVal
  have hSelf : V.mem sourceOutput sourceOutput := by
    simpa only [hCriticalEq] using hSourceOutputCritical
  exact False.elim (KP.mem_irrefl_d hV sourceOutput hSelf)

end Reinhardt.LargeCardinals.CriticalCardinal
